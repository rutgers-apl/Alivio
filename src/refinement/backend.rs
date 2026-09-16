//! Solver backend dispatch.
//!
//! Single choke point for "which solver proves refinement goals, and what
//! bundle `kind` do its proof bytes get tagged with". Two backends today:
//!
//! * **cvc5** (default) — [`super::solver`]. Produces BCF-calculus proof
//!   bytes (cvc5's own `ProofRule` steps, serialized); bundle entries use
//!   [`super::bundle::BCF_BUNDLE_KIND_REFINE`] /
//!   [`super::bundle::BCF_BUNDLE_KIND_UNREACHABLE`]. This is what the
//!   kernel-side `bcf_checker.c` (external BCF repo) understands today.
//!
//! * **z3** — [`super::z3_solver`]. Produces a self-validated DRAT clausal
//!   proof from bit-blasting + z3's SAT core; bundle entries use
//!   [`super::bundle::BCF_BUNDLE_KIND_CLAUSAL`]. **No kernel checker for
//!   this kind exists yet** (see the BCF/z3 migration report) — selecting
//!   this backend produces bundles a real kernel cannot discharge. It
//!   exists so the round-trip (goal → z3 → self-validated proof → bundle
//!   entry) can be exercised and tested end-to-end ahead of the kernel-side
//!   LRAT checker work.
//!
//! Selected via `$ALIVIO_BCF_BACKEND`: `"z3"` selects z3/clausal, anything
//! else (including unset) keeps the default cvc5/BCF-calculus path.

use super::bundle::BCF_BUNDLE_KIND_CLAUSAL;
use super::{solver, z3_solver};

/// Outcome of a backend solve: proof bytes plus the bundle `kind` they
/// must be tagged with (the two are never mixed — a `kind` implies which
/// checker calculus the bytes are shaped for).
pub struct SolveOk {
    pub proof_bytes: Vec<u8>,
    pub kind: u32,
}

#[derive(Debug)]
pub enum BackendError {
    Cvc5(solver::SolverError),
    Z3(z3_solver::Z3Error),
}

impl std::fmt::Display for BackendError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            BackendError::Cvc5(e) => write!(f, "{}", e),
            BackendError::Z3(e) => write!(f, "{}", e),
        }
    }
}

impl std::error::Error for BackendError {}

/// Which backend `$ALIVIO_BCF_BACKEND` currently selects.
pub fn selected() -> Backend {
    match std::env::var("ALIVIO_BCF_BACKEND") {
        Ok(v) if v.eq_ignore_ascii_case("z3") => Backend::Z3Clausal,
        _ => Backend::Cvc5Bcf,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Backend {
    Cvc5Bcf,
    Z3Clausal,
}

/// Solve `smt` with the backend selected by `$ALIVIO_BCF_BACKEND`.
///
/// `cvc5_kind` is the bundle `kind` this call site would use with the cvc5
/// backend (e.g. `BCF_BUNDLE_KIND_REFINE` or `BCF_BUNDLE_KIND_UNREACHABLE`
/// — the two are NOT interchangeable, the kernel discharges them via
/// different mechanisms). It is passed through unchanged when cvc5 is
/// selected; the z3 backend always tags its output
/// `BCF_BUNDLE_KIND_CLAUSAL` regardless of `cvc5_kind`, since the proof
/// shape (raw DRAT, not a BCF-calculus proof) — not the site — determines
/// how a (future) kernel checker must interpret the bytes.
pub fn solve(smt: &str, cvc5_kind: u32) -> Result<SolveOk, BackendError> {
    match selected() {
        Backend::Cvc5Bcf => solver::solve(smt)
            .map(|bytes| SolveOk {
                proof_bytes: bytes,
                kind: cvc5_kind,
            })
            .map_err(BackendError::Cvc5),
        Backend::Z3Clausal => z3_solver::solve(smt)
            .map(|bytes| SolveOk {
                proof_bytes: bytes,
                kind: BCF_BUNDLE_KIND_CLAUSAL,
            })
            .map_err(BackendError::Z3),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn defaults_to_cvc5() {
        // SAFETY: test-only env mutation; std::env::remove_var is
        // deprecated-unsafe on newer toolchains only under `unsafe fn`
        // gating in some editions, but this crate's MSRV/edition here
        // allows the safe form.
        unsafe {
            std::env::remove_var("ALIVIO_BCF_BACKEND");
        }
        assert_eq!(selected(), Backend::Cvc5Bcf);
    }

    #[test]
    fn z3_backend_selected_case_insensitive() {
        unsafe {
            std::env::set_var("ALIVIO_BCF_BACKEND", "Z3");
        }
        assert_eq!(selected(), Backend::Z3Clausal);
        unsafe {
            std::env::remove_var("ALIVIO_BCF_BACKEND");
        }
    }
}
