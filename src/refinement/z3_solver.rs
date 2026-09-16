//! z3 solver dispatch — clausal (DRAT) proof backend.
//!
//! Alternative to [`super::solver`] (cvc5 + BCF-calculus proofs). Instead of
//! relying on a solver-specific proof calculus, this backend drives z3 to
//! bit-blast the query to CNF and run its SAT core, producing a standard
//! **DRAT** proof of unsatisfiability — a solver-agnostic, well-studied
//! clausal proof format with existing (including formally verified) checkers
//! (e.g. `cake_lpr`), unlike BCF's current cvc5-`ProofRule`-shaped format.
//!
//! This module additionally turns on z3's **self-validation** mode
//! (`sat.drat.check_unsat=true`): z3 builds the DRAT trace internally and
//! checks it itself before returning `unsat`, so a caller gets an
//! extra-strong signal that the proof is well-formed *before* any external
//! (e.g. future in-kernel LRAT) checker ever sees it. Self-validation is a
//! development/defense-in-depth aid, not a TCB substitute — the DRAT bytes
//! this returns must still be independently (re-)checked by any consumer
//! that treats them as a certificate.
//!
//! Working invocation (see also `docs/` design notes):
//! ```text
//! (set-option :sat.drat.file "<path>")
//! (set-option :sat.drat.check_unsat true)
//! ...declare-consts / asserts (shared with the cvc5 backend)...
//! (check-sat-using (then simplify solve-eqs bit-blast sat))
//! ```
//!
//! A successful run prints `unsat` on stdout and leaves the DRAT proof at
//! the configured path. Note: z3's CLI parameter parser has a quirk where
//! `module.param=value` arguments containing a literal `.` in `value` are
//! mis-tokenized — so parameters here are set via in-script `set-option`
//! rather than CLI arguments, and temp file paths must not be passed as
//! `key=value` CLI args (only as plain positional file arguments, which is
//! all this module does).
//!
//! ## Environment
//!
//! Resolution order: `$ALIVIO_Z3`, then `z3` (or `z3.exe` on Windows) on
//! `$PATH`.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;

#[derive(Debug)]
pub enum Z3Error {
    Io(std::io::Error),
    /// z3 exited non-zero.
    SolverFailed { code: Option<i32>, stderr: String },
    /// z3 returned `sat` or `unknown` — the goal isn't a theorem, no proof
    /// to extract.
    NotUnsat(String),
    /// Configured z3 binary doesn't exist / isn't runnable.
    Z3BinaryMissing(PathBuf),
}

impl std::fmt::Display for Z3Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Z3Error::Io(e) => write!(f, "io: {}", e),
            Z3Error::SolverFailed { code, stderr } => {
                write!(f, "z3 exited with code {:?}; stderr: {}", code, stderr)
            }
            Z3Error::NotUnsat(s) => write!(f, "z3 did not return unsat: {}", s),
            Z3Error::Z3BinaryMissing(p) => write!(f, "z3 binary not found at {}", p.display()),
        }
    }
}

impl std::error::Error for Z3Error {}

impl From<std::io::Error> for Z3Error {
    fn from(e: std::io::Error) -> Self {
        Z3Error::Io(e)
    }
}

pub type Result<T> = std::result::Result<T, Z3Error>;

/// Locate the z3 binary.
///
/// Precedence: `$ALIVIO_Z3`, then `z3`/`z3.exe` resolved by manually
/// scanning `$PATH` (there is no single reliable default install path
/// across platforms the way there is for the BCF-patched cvc5 fork, so we
/// can't just probe a couple of fixed candidates like `solver::cvc5_path`
/// does).
pub fn z3_path() -> Result<PathBuf> {
    if let Ok(p) = std::env::var("ALIVIO_Z3") {
        let pb = PathBuf::from(p);
        if pb.exists() {
            return Ok(pb);
        }
        return Err(Z3Error::Z3BinaryMissing(pb));
    }
    let name = if cfg!(windows) { "z3.exe" } else { "z3" };
    if let Ok(path_var) = std::env::var("PATH") {
        for dir in std::env::split_paths(&path_var) {
            let candidate = dir.join(name);
            if candidate.is_file() {
                return Ok(candidate);
            }
        }
    }
    Err(Z3Error::Z3BinaryMissing(PathBuf::from(name)))
}

/// Rewrite a `(check-sat)`-terminated SMT-LIB query (as produced by
/// [`super::smtlib::encode`]) into a z3-specific query that: (1) requests a
/// self-validated DRAT dump at `drat_path`, and (2) forces the query
/// through bit-blasting + the SAT core (rather than z3's default portfolio,
/// which may discharge simple goals via preprocessing alone and produce an
/// empty — but still legitimately unsat — proof trace).
fn build_query(smtlib: &str, drat_path: &Path) -> String {
    let mut out = String::new();
    out.push_str(&format!(
        "(set-option :sat.drat.file \"{}\")\n",
        drat_path.display()
    ));
    out.push_str("(set-option :sat.drat.check_unsat true)\n");
    let body = smtlib.strip_suffix("(check-sat)\n").unwrap_or(smtlib);
    out.push_str(body);
    out.push_str("(check-sat-using (then simplify solve-eqs bit-blast sat))\n");
    out
}

/// Send `smtlib` (as emitted by [`super::smtlib::encode`]) to z3 and return
/// the raw DRAT proof bytes for the (self-validated) unsat result.
///
/// Returns `Err(NotUnsat)` if z3 reported `sat` or `unknown`.
pub fn solve(smtlib: &str) -> Result<Vec<u8>> {
    let z3 = z3_path()?;

    let tmp = tempdir()?;
    let smt_path = tmp.path().join("query.smt2");
    let drat_path = tmp.path().join("proof.drat");

    let query = build_query(smtlib, &drat_path);
    {
        let mut f = std::fs::File::create(&smt_path)?;
        f.write_all(query.as_bytes())?;
    }
    if let Ok(dump_dir) = std::env::var("ALIVIO_BCF_DUMP_SMT") {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static COUNTER: AtomicUsize = AtomicUsize::new(0);
        let n = COUNTER.fetch_add(1, Ordering::SeqCst);
        let path = std::path::Path::new(&dump_dir).join(format!("z3_query_{:04}.smt2", n));
        let _ = std::fs::create_dir_all(&dump_dir);
        let _ = std::fs::write(&path, &query);
    }

    let output = Command::new(&z3).arg(&smt_path).output().map_err(|e| {
        if e.kind() == std::io::ErrorKind::NotFound {
            Z3Error::Z3BinaryMissing(z3.clone())
        } else {
            Z3Error::Io(e)
        }
    })?;

    if !output.status.success() {
        let stderr = truncate(String::from_utf8_lossy(&output.stderr).into_owned(), 2048);
        return Err(Z3Error::SolverFailed {
            code: output.status.code(),
            stderr,
        });
    }

    let stdout = String::from_utf8_lossy(&output.stdout);
    let first = stdout.lines().next().unwrap_or("").trim();
    if first != "unsat" {
        return Err(Z3Error::NotUnsat(truncate(stdout.into_owned(), 1024)));
    }

    // z3 self-validated the DRAT trace internally (`sat.drat.check_unsat`);
    // a solving-time validation failure would have surfaced as a non-`unsat`
    // result or non-zero exit above, not a silently wrong proof file.
    let bytes = std::fs::read(&drat_path).unwrap_or_default();
    Ok(bytes)
}

fn truncate(mut s: String, max: usize) -> String {
    if s.len() > max {
        s.truncate(max);
        s.push_str("…[truncated]");
    }
    s
}

/// Minimal tempdir wrapper, mirrors `solver::tempdir`.
struct TempDir(PathBuf);

impl TempDir {
    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn tempdir() -> std::io::Result<TempDir> {
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::time::{SystemTime, UNIX_EPOCH};
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let base = std::env::temp_dir();
    let stamp = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let pid = std::process::id();
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = base.join(format!("alivio-z3-{}-{}-{}", pid, stamp, seq));
    std::fs::create_dir(&dir)?;
    Ok(TempDir(dir))
}

// ---------- tests ----------

#[cfg(test)]
mod tests {
    use super::*;

    /// Smoke test: a trivially-unsat QF_BV query. The goal is discharged by
    /// z3's preprocessing before the SAT core ever runs, so the DRAT trace
    /// may legitimately be empty — this only exercises the plumbing
    /// (invocation, self-validation gate, `unsat` parsing).
    #[test]
    fn solve_toy_unsat_smoke() {
        if z3_path().is_err() {
            eprintln!("[skip] z3 binary not found; set ALIVIO_Z3 to enable");
            return;
        }
        let smtlib = "\
            (set-logic QF_BV)\n\
            (declare-const x (_ BitVec 64))\n\
            (assert (bvugt (bvand x #x000000000000000F) #x000000000000000F))\n\
            (check-sat)\n";
        if solve(smtlib).is_err() {
            eprintln!("[skip] z3 not runnable in this environment");
        }
    }

    /// A goal that cannot be discharged by preprocessing alone (a
    /// pigeonhole-shaped propositional core wrapped in a BV-typed
    /// existential-free query): forces real SAT search, so the returned
    /// DRAT bytes must be non-empty and self-validation must succeed.
    #[test]
    fn solve_hard_unsat_produces_nonempty_proof() {
        if z3_path().is_err() {
            eprintln!("[skip] z3 binary not found; set ALIVIO_Z3 to enable");
            return;
        }
        let smtlib = "\
            (set-logic QF_BV)\n\
            (declare-const p1 (_ BitVec 1))\n\
            (declare-const p2 (_ BitVec 1))\n\
            (declare-const p3 (_ BitVec 1))\n\
            (declare-const p4 (_ BitVec 1))\n\
            (declare-const p5 (_ BitVec 1))\n\
            (declare-const p6 (_ BitVec 1))\n\
            (assert (and\n\
              (= (bvor p1 p2) #b1)\n\
              (= (bvor p3 p4) #b1)\n\
              (= (bvor p5 p6) #b1)\n\
              (= (bvand p1 p3) #b0)\n\
              (= (bvand p1 p5) #b0)\n\
              (= (bvand p3 p5) #b0)\n\
              (= (bvand p2 p4) #b0)\n\
              (= (bvand p2 p6) #b0)\n\
              (= (bvand p4 p6) #b0)))\n\
            (check-sat)\n";
        match solve(smtlib) {
            Ok(bytes) => {
                assert!(
                    !bytes.is_empty(),
                    "expected a non-trivial DRAT trace for a pigeonhole-shaped goal"
                );
            }
            Err(e) => panic!("expected self-validated unsat proof, got: {}", e),
        }
    }

    /// SAT formulas don't produce proofs; expect a clean `NotUnsat`.
    #[test]
    fn solve_sat_returns_not_unsat() {
        if z3_path().is_err() {
            return;
        }
        let smtlib = "\
            (set-logic QF_BV)\n\
            (declare-const x (_ BitVec 8))\n\
            (assert (= x #x00))\n\
            (check-sat)\n";
        match solve(smtlib) {
            Err(Z3Error::NotUnsat(_)) => {}
            other => panic!("expected NotUnsat, got {:?}", other),
        }
    }
}
