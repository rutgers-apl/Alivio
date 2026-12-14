#!/usr/bin/env python3
"""Interactive, step-by-step demo of Proof-Carrying BPF (PCB) with alivio.

Walks one BPF object through the PCB pipeline, pausing between steps:

  1. The program          C source and the BPF bytecode clang produced
  2. Where it goes wrong  the kernel verifier rejects it (alivio, which
                          mirrors the kernel, and the real kernel agree)
  3. What gets proved     the refinement condition alivio hands to cvc5
  4. The certificate      the .bcf-bundle: one (goal, proof) entry per site
  5. Shipping the proof   one BPF_PROG_LOAD carries bytecode + bundle; the
                          kernel checks the proofs and accepts the program
  6. Trust                what the kernel has to trust, and what it doesn't
  7. (--tamper only)      a proof with one byte flipped: the kernel refuses it

See demo/README.md. Run demo/check_env.sh first.

Kernel modes (steps 2 and 5 talk to the patched-kernel VM):
  (default)       the VM runs on this Linux host (SETUP.md tier 3)
  --remote HOST   alivio runs here (e.g. a Mac); the VM runs on HOST,
                  reached over ssh
  --no-kernel     skip the kernel; print the commands instead
  --replay FILE   show kernel output recorded earlier with --record
  --record FILE   run the kernel steps (local or --remote) and save them
"""

import argparse
import base64
import datetime
import json
import os
import re
import shlex
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path

DEMO = Path(__file__).resolve().parent
REPO = DEMO.parent
DEFAULT_OBJ = DEMO / "examples" / "shift_constraint.bpf.o"

# The VM shares the host's ~/BCF at /root/bcf over virtiofs (SETUP.md 3.5).
BCF_DIR = os.environ.get("PCB_DEMO_BCF_DIR", "BCF")  # relative to $HOME
SHARE_VM = "/root/bcf"
STAGE_SUBDIR = "sweep/pcb_demo"
VM_PORT = os.environ.get("PCB_DEMO_VM_PORT", "10023")
LOADER = os.environ.get("PCB_DEMO_LOADER", "/root/bcf/sweep/test_loader")
SSH_OPTS = ["-o", "BatchMode=yes", "-o", "ConnectTimeout=10"]
VM_SSH_OPTS = SSH_OPTS + ["-o", "StrictHostKeyChecking=no",
                          "-o", "UserKnownHostsFile=/dev/null", "-o", "LogLevel=ERROR"]

KIND_NAMES = {1: "REFINE", 2: "UNREACHABLE"}

# Extra narration for the built-in example, keyed by object file name.
# Generic text is used for any other object.
NOTES = {
    "shift_constraint.bpf.o": {
        "program": [
            "r0 is a random 32-bit value, masked to 0..255. r2 points 16 bytes",
            "below the frame pointer and then moves up by r0. r1 = r0 >> 1, and",
            "the load at pc 9 only runs when r1 <= 4, i.e. when r0 <= 9, so",
            "r2 stays inside the 16-byte stack slot. The program is safe.",
        ],
        "reject": [
            "The kernel tracks each register on its own (intervals + tnums).",
            "It knows r0 is in [0, 255], so r2 is somewhere in fp-16 .. fp+239.",
            "`w1 = w0` tells it r1 equals r0, but the shift `r1 >>= 1` breaks",
            "that link: it cannot record r1 = r0 >> 1. So when the branch",
            "narrows r1 to [0, 4], r0 and r2 stay wide, and the load at pc 9",
            "looks out of bounds. A false alarm: the kernel rejects a safe",
            "program.",
        ],
        "goal": [
            "sym0 is the helper's return value. The first conjunct is the path",
            "condition (we took the fall-through, so (r0 & 0xff) >> 1 <= 4).",
            "The second is the violation: the offset added to fp-16 is > 15,",
            "which would leave the 16-byte slot. UNSAT means no value of sym0",
            "satisfies both, so the access is safe on every execution.",
        ],
    },
}

# --------------------------------------------------------------------------
# terminal helpers
# --------------------------------------------------------------------------

USE_COLOR = sys.stdout.isatty() and os.environ.get("NO_COLOR") is None


def c(code, s):
    return f"\033[{code}m{s}\033[0m" if USE_COLOR else s


def bold(s):
    return c("1", s)


def dim(s):
    return c("2", s)


def red(s):
    return c("31;1", s)


def green(s):
    return c("32;1", s)


def yellow(s):
    return c("33;1", s)


def cyan(s):
    return c("36", s)


NO_PAUSE = False


def pause():
    if NO_PAUSE:
        print()
        return
    try:
        ans = input(dim("\n  [Enter] next step · q quit ")).strip().lower()
    except EOFError:
        ans = ""
    if ans == "q":
        sys.exit(0)
    print()


def banner(n, title, subtitle=""):
    w = 74
    print()
    print(cyan("━" * w))
    head = f"  STEP {n}  ·  {title}" if n else f"  {title}"
    print(bold(head))
    if subtitle:
        print(dim(f"  {subtitle}"))
    print(cyan("━" * w))
    print()


def say(lines, indent="  "):
    for ln in lines:
        print(indent + ln)


def show_cmd(argv, env_note=""):
    s = " ".join(shlex.quote(str(a)) for a in argv)
    print(dim(f"  $ {env_note}{s}"))
    print()


def box(lines, indent="    "):
    for ln in lines:
        print(indent + ln)


def die(msg):
    print(red(f"error: {msg}"), file=sys.stderr)
    sys.exit(1)


# --------------------------------------------------------------------------
# alivio runs
# --------------------------------------------------------------------------


def alivio_bin():
    p = Path(os.environ.get("ALIVIO_BIN", REPO / "target" / "release" / "alivio"))
    if not p.exists():
        die(f"alivio not found at {p}; build it with `cargo build --release`")
    return p


DEFAULT_CVC5 = Path.home() / "BCF" / "output" / "cvc5-libs" / "bin" / "cvc5"


def run(argv, env_extra=None, timeout=600):
    env = dict(os.environ)
    if "ALIVIO_CVC5" not in env and DEFAULT_CVC5.exists():
        env["ALIVIO_CVC5"] = str(DEFAULT_CVC5)   # where demo/setup.sh builds it
    if env_extra:
        env.update(env_extra)
    t0 = time.monotonic()
    p = subprocess.run(
        [str(a) for a in argv],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        env=env,
        timeout=timeout,
    )
    return p.returncode, p.stdout, time.monotonic() - t0


def find_objdump():
    for name in ("llvm-objdump",):
        p = shutil.which(name)
        if p:
            return p
    for p in ("/opt/homebrew/opt/llvm/bin/llvm-objdump", "/usr/local/opt/llvm/bin/llvm-objdump"):
        if Path(p).exists():
            return p
    return None


def bytecode_listing(obj):
    """Return {section: [(pc, text)]} from llvm-objdump, or {} if unavailable."""
    od = find_objdump()
    if not od:
        return {}
    rc, out, _ = run([od, "-d", "--no-show-raw-insn", obj])
    if rc != 0:
        return {}
    listing, sec = {}, None
    for ln in out.splitlines():
        m = re.match(r"^Disassembly of section (.+):$", ln)
        if m:
            sec = m.group(1)
            listing[sec] = []
            continue
        m = re.match(r"^\s*(\d+):\s+(.*\S)\s*$", ln)
        if m and sec is not None:
            listing[sec].append((int(m.group(1)), m.group(2)))
    return listing


def alivio_listing(alivio, obj):
    """Fallback when llvm-objdump is missing: alivio's own lowered listing."""
    rc, out, _ = run([alivio, "verify", obj])
    listing, sec = {}, None
    for ln in out.splitlines():
        m = re.match(r"^Analyzing Section: '(.+)'", ln)
        if m and m.group(1) in listing:
            continue
        m = re.match(r"^Test 'prog: .*, section: (.+)': Lowered Program AST:", ln)
        if m:
            sec = m.group(1)
            listing[sec] = []
            continue
        m = re.match(r"^\s+(\d{4}): (.*\S)\s*$", ln)
        if m and sec is not None:
            listing[sec].append((int(m.group(1)), m.group(2)))
    return listing


# --------------------------------------------------------------------------
# SMT-LIB pretty printing
# --------------------------------------------------------------------------


def sexp_parse(s):
    toks = re.findall(r"\(|\)|\|[^|]*\||[^\s()]+", s)
    pos = 0

    def parse():
        nonlocal pos
        t = toks[pos]
        pos += 1
        if t == "(":
            lst = []
            while toks[pos] != ")":
                lst.append(parse())
            pos += 1
            return lst
        return t

    out = []
    while pos < len(toks):
        out.append(parse())
    return out


def bv_const(t):
    if isinstance(t, str):
        if t.startswith("#x"):
            return int(t[2:], 16)
        if t.startswith("#b"):
            return int(t[2:], 2)
    if isinstance(t, list) and len(t) == 3 and t[0] == "_" and str(t[1]).startswith("bv"):
        return int(t[1][2:])
    return None


INFIX = {
    "bvand": "&", "bvor": "|", "bvxor": "^", "bvadd": "+", "bvsub": "-",
    "bvmul": "*", "bvudiv": "/u", "bvurem": "%u", "bvshl": "<<",
    "bvlshr": ">>", "bvashr": "s>>", "bvule": "<=u", "bvult": "<u",
    "bvuge": ">=u", "bvugt": ">u", "bvsle": "<=s", "bvslt": "<s",
    "bvsge": ">=s", "bvsgt": ">s", "=": "==", "and": "∧", "or": "∨",
    "=>": "⇒",
}


def infix(e, top=True):
    """Readable rendering of common QF_BV terms; falls back to s-exprs."""
    k = bv_const(e)
    if k is not None:
        return str(k) if k < 16 else hex(k)
    if isinstance(e, str):
        return e
    if not e:
        return "()"
    head = e[0]
    if isinstance(head, list) and len(head) >= 3 and head[0] == "_":
        op = head[1]
        if op == "extract":
            return f"{infix(e[1], False)}[{head[2]}:{head[3]}]"
        if op == "zero_extend":
            return f"zext({infix(e[1])})"
        if op == "sign_extend":
            return f"sext({infix(e[1])})"
    if head == "let":
        binds = ", ".join(f"{b[0]} = {infix(b[1])}" for b in e[1])
        return f"let {binds} in {infix(e[2])}"
    if head == "not":
        return f"¬{infix(e[1], False)}"
    if head in INFIX and len(e) >= 3:
        s = f" {INFIX[head]} ".join(infix(a, False) for a in e[1:])
        return s if top else f"({s})"
    return "(" + " ".join(infix(a, False) if isinstance(a, list) else a for a in e) + ")"


def sexp_str(e):
    if isinstance(e, str):
        return e
    return "(" + " ".join(sexp_str(a) for a in e) + ")"


def sexp_pretty(e, indent=0, width=68):
    flat = sexp_str(e)
    if isinstance(e, str) or len(flat) + indent <= width:
        return [" " * indent + flat]
    head = sexp_str(e[0])
    lines = [" " * indent + "(" + head]
    for a in e[1:]:
        lines += sexp_pretty(a, indent + 2, width)
    lines[-1] += ")"
    return lines


def explain_goal(smt):
    """Return (asserted conjuncts as infix strings, pretty SMT lines)."""
    forms = sexp_parse(smt)
    conj, pretty = [], []
    for f in forms:
        if isinstance(f, list) and f and f[0] == "assert":
            body = f[1]
            if isinstance(body, list) and body and body[0] == "and":
                conj += [infix(a) for a in body[1:]]
            else:
                conj.append(infix(body))
        if isinstance(f, list) and f and f[0] in ("declare-const", "declare-fun", "assert", "set-logic", "check-sat"):
            pretty += sexp_pretty(f)
    return conj, pretty


# --------------------------------------------------------------------------
# bundle parsing (wire format: src/refinement/bundle.rs)
# --------------------------------------------------------------------------


def parse_bundle(path):
    b = Path(path).read_bytes()
    magic, count, total, _ = struct.unpack_from("<IIII", b, 0)
    entries = []
    for i in range(count):
        h, gof, gln, pof, pln, kind = struct.unpack_from("<QIIIII", b, 16 + i * 28)
        root, nexpr = struct.unpack_from("<II", b, gof) if gln >= 8 else (0, 0)
        entries.append(dict(hash=h, kind=kind, goal_size=gln, proof_size=pln,
                            proof_off=pof, root=root, nexpr=nexpr))
    return dict(magic=magic, count=count, size=len(b), entries=entries)


# --------------------------------------------------------------------------
# kernel side (VM)
# --------------------------------------------------------------------------


class Kernel:
    """Runs (locally or on a remote host), records, or replays the kernel steps."""

    def __init__(self, mode, obj, prog_type, remote=None, record_path=None, replay_path=None):
        self.mode = mode  # "off" | "live" | "replay"
        self.obj = Path(obj)
        self.prog_type = prog_type
        self.remote = remote
        self.record_path = record_path
        self.rec = {}
        self.stage_vm = f"{SHARE_VM}/{STAGE_SUBDIR}"
        if mode == "replay":
            data = json.loads(Path(replay_path).read_text())
            if data.get("object") != self.obj.name:
                die(f"{replay_path} is a recording of {data.get('object')}, not {self.obj.name}")
            self.rec = data
        if mode == "live":
            rc, out = self.vm(f"test -x {LOADER} && uname -r")
            if rc != 0:
                where = f"on {remote}" if remote else "on this host"
                die(f"cannot reach the VM {where}, or {LOADER} is missing in it.\n"
                    + "".join(f"       | {ln}\n" for ln in out.strip().splitlines()) +
                    "       Run demo/check_env.sh to see what is missing, or use\n"
                    "       --no-kernel / --replay demo/recordings/<obj>.json.")
            self.rec = {"object": self.obj.name, "vm_kernel": out.strip().splitlines()[-1],
                        "recorded": datetime.datetime.now().isoformat(timespec="seconds"),
                        "host": "remote" if remote else "local"}

    # -- transport ---------------------------------------------------------
    def vm(self, cmd, timeout=900):
        """Run a shell command inside the VM; returns (rc, combined output)."""
        if self.remote:
            inner = (f"ssh -n -i $HOME/{BCF_DIR}/imgs/bookworm.id_rsa -p {VM_PORT} "
                     + " ".join(VM_SSH_OPTS) + " root@localhost " + shlex.quote(cmd))
            argv = ["ssh", "-n"] + SSH_OPTS + [self.remote, inner]
        else:
            key = Path.home() / BCF_DIR / "imgs" / "bookworm.id_rsa"
            argv = ["ssh", "-n", "-i", str(key), "-p", VM_PORT] + VM_SSH_OPTS + ["root@localhost", cmd]
        p = subprocess.run(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           text=True, timeout=timeout)
        return p.returncode, p.stdout

    def stage(self, files):
        """Put files where the VM sees them: <host>:~/BCF/sweep/pcb_demo/."""
        if self.remote:
            d = f"{BCF_DIR}/{STAGE_SUBDIR}"
            subprocess.run(["ssh", "-n"] + SSH_OPTS + [self.remote, f"mkdir -p {d}"], check=True)
            subprocess.run(["scp", "-q"] + SSH_OPTS + [str(f) for f in files]
                           + [f"{self.remote}:{d}/"], check=True)
        else:
            d = Path.home() / BCF_DIR / STAGE_SUBDIR
            d.mkdir(parents=True, exist_ok=True)
            for f in files:
                shutil.copyfile(f, d / Path(f).name)

    # -- steps ---------------------------------------------------------------
    def loader_cmd(self, bundle_name=None):
        t = f"--type {self.prog_type} " if self.prog_type else ""
        cmd = f"{LOADER} {t}{self.stage_vm}/{self.obj.name}"
        return cmd + (f" {self.stage_vm}/{bundle_name}" if bundle_name else "")

    def step(self, key, cmd):
        """Run `cmd` in the VM (live) or fetch it from the recording."""
        if self.mode == "live":
            self.vm("dmesg -C")
            rc, out = self.vm(cmd)
            _, dmesg = self.vm("dmesg")
            self.rec[key] = {"cmd": cmd, "rc": rc, "out": out, "dmesg": dmesg}
            if self.record_path:
                Path(self.record_path).write_text(json.dumps(self.rec, indent=1) + "\n")
            return self.rec[key]
        if self.mode == "replay":
            return self.rec.get(key)
        return None

    def label(self):
        if self.mode == "replay":
            return yellow(f"  [RECORDED {self.rec.get('recorded', '?')} on kernel "
                          f"{self.rec.get('vm_kernel', '?')}; replayed, not run now]")
        where = f" via {self.remote}" if self.remote else ""
        return green(f"  [LIVE: kernel {self.rec.get('vm_kernel', '?')}{where}]")


def verifier_log_tail(out, n=14):
    m = re.search(r"-- BEGIN PROG LOAD LOG --\n(.*?)-- END PROG LOAD LOG --", out, re.S)
    if not m:
        return out.strip().splitlines()[-n:]
    # drop the kernel's own debug instrumentation lines ("[ZK ...]")
    lines = [ln for ln in m.group(1).splitlines() if ln.strip() and "[ZK" not in ln]
    return lines[-n:]


def bcf_dmesg(dmesg):
    """The kernel's BCF lines, shortened: no timestamps, no hex dumps, no repeats."""
    out, seen = [], set()
    for ln in dmesg.splitlines():
        ln = re.sub(r"^\[\s*\d+\.\d+\]\s?", "", ln)
        if not re.search(r"bcf_bundle_prevalidate|bcf_check_proof|bcf_canonical_hash|try_discharge", ln):
            continue
        m = re.match(r"(bcf_canonical_hash):.*?(hash=0x[0-9a-f]+)", ln)
        if m:
            ln = f"{m.group(1)}: {m.group(2)}"
        if ln not in seen:
            seen.add(ln)
            out.append(ln)
    return out


# --------------------------------------------------------------------------
# the demo
# --------------------------------------------------------------------------


def main():
    global NO_PAUSE, USE_COLOR
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("obj", nargs="?", default=str(DEFAULT_OBJ))
    ap.add_argument("--src", help="C source to show in step 1")
    ap.add_argument("--type", dest="prog_type", help="libbpf prog type for test_loader")
    ap.add_argument("--no-pause", action="store_true")
    ap.add_argument("--no-color", action="store_true")
    ap.add_argument("--remote", metavar="HOST",
                    help="run the kernel steps in the VM on HOST (user@host), over ssh")
    g = ap.add_mutually_exclusive_group()
    g.add_argument("--no-kernel", action="store_true", help="skip the kernel steps")
    g.add_argument("--record", metavar="FILE", help="save the kernel output to FILE")
    g.add_argument("--replay", metavar="FILE", help="replay kernel output saved with --record")
    ap.add_argument("--tamper", action="store_true",
                    help="also load a bundle with one proof byte flipped")
    a = ap.parse_args()
    NO_PAUSE = a.no_pause
    if a.no_color:
        USE_COLOR = False

    obj = Path(a.obj).resolve()
    if not obj.is_file():
        die(f"not a file: {obj}")
    if a.src:
        src = Path(a.src)
    else:
        stem = obj.name[:-2] if obj.name.endswith(".o") else obj.name
        cands = [obj.parent / f"{stem}.c", obj.parent / "src" / f"{stem}.c"]
        src = next((c_ for c_ in cands if c_.is_file()), cands[0])
    notes = NOTES.get(obj.name, {})
    mode = "off" if a.no_kernel else ("replay" if a.replay else "live")
    kern = Kernel(mode, obj, a.prog_type, remote=a.remote,
                  record_path=a.record, replay_path=a.replay)
    # --record also saves alivio's side, so --replay needs only python3
    # (a backup for a stage without network or without alivio installed).
    replayed = kern.rec.get("alivio") if mode == "replay" else None
    recorded = kern.rec.setdefault("alivio", {}) if a.record else None
    alivio = Path("alivio") if replayed else alivio_bin()

    def arun(key, argv, env_extra=None):
        if replayed and key in replayed:
            d = replayed[key]
            return d["rc"], d["out"], d["dt"]
        rc_, out_, dt_ = run(argv, env_extra=env_extra)
        if recorded is not None:
            recorded[key] = {"rc": rc_, "out": out_, "dt": dt_}
        return rc_, out_, dt_

    # Work on a copy so the bundle lands next to it, not in the repo.
    work = Path(tempfile.gettempdir()) / "pcb_demo"
    work.mkdir(parents=True, exist_ok=True)
    wobj = work / obj.name
    shutil.copyfile(obj, wobj)
    bundle = Path(str(wobj) + ".bcf-bundle")
    bundle.unlink(missing_ok=True)

    # ── title ────────────────────────────────────────────────────────────
    banner(0, "Proof-Carrying BPF (PCB) with alivio")
    say([
        "The kernel's eBPF verifier rejects some safe programs: its abstract",
        "domains are fast but imprecise. In PCB the compiler side runs a",
        "userspace mirror of the kernel verifier (alivio). Wherever the",
        "kernel would reject, alivio proves the check safe with an SMT",
        "solver and ships the proof with the program. The kernel only checks",
        "the proof; it never runs a solver.",
        "",
        f"Program : {os.path.relpath(obj, REPO) if str(obj).startswith(str(REPO) + os.sep) else obj}",
        f"Kernel  : {dict(off='skipped (--no-kernel): kernel steps print their commands', live='patched kernel in the VM' + (f' on {a.remote}' if a.remote else ''), replay='recorded run, replayed (' + a.replay + ')' if a.replay else '')[mode]}",
    ])
    pause()

    # ── 1. the program ───────────────────────────────────────────────────
    banner(1, "The program", "what the developer wrote, and what clang emitted")
    if src.is_file():
        text = src.read_text()
        text = re.sub(r"/\*.*?\*/\s*", "", text, flags=re.S)  # drop block comments
        text = re.sub(r"^// SPDX.*\n", "", text)
        lines = [ln for ln in text.strip().splitlines()]
        print(bold(f"  {src.name}"))
        box(lines[:40] + ([dim(f"... ({len(lines) - 40} more lines)")] if len(lines) > 40 else []))
        print()
    if replayed and "listing" in replayed:
        listing = {k: [tuple(x) for x in v] for k, v in replayed["listing"].items()}
    else:
        listing = bytecode_listing(wobj) or alivio_listing(alivio, wobj)
        if recorded is not None:
            recorded["listing"] = listing
    prog_secs = {s: l for s, l in listing.items() if l}
    for sec, insns in list(prog_secs.items())[:1]:
        print(bold(f"  BPF bytecode, section {sec}  ({len(insns)} instructions)"))
        box([f"{pc:>4}: {t}" for pc, t in insns[:40]])
        if len(insns) > 40:
            box([dim(f"... ({len(insns) - 40} more)")])
    if notes.get("program"):
        print()
        say(notes["program"])
    pause()

    # ── 2. where it goes wrong ───────────────────────────────────────────
    banner(2, "Where it goes wrong", "the kernel verifier, mirrored by alivio, rejects")
    say(["alivio by default mirrors the kernel verifier: same interval + tnum",
         "domains, same exploration order, same pruning. Without proofs it",
         "reaches the same verdict the kernel would.", ""])
    argv = [alivio, "verify", wobj]
    show_cmd(["alivio", "verify", obj.name])
    rc, out, dt = arun("verify", argv)
    errs = [ln for ln in out.splitlines()
            if ln.startswith("[Verifier] FAILURE:") or re.search(r"\.\.\. (PASS|FAIL)$", ln)]
    reject_pc = None
    rejected = False
    for ln in errs:
        m = re.search(r"\bpc (\d+)", ln)
        if m and reject_pc is None:
            reject_pc = int(m.group(1))
        bad = "FAIL" in ln
        rejected |= bad
        print("    " + (red if bad else green)(ln.replace("[Verifier] FAILURE: ", "rejected: ").strip()))
    if reject_pc is not None and len(prog_secs) == 1:
        insns = next(iter(prog_secs.values()))
        print()
        for pc, t in insns:
            if abs(pc - reject_pc) <= 3:
                mark = red(" ◀ rejected here") if pc == reject_pc else ""
                print(f"    {pc:>4}: {t}{mark}")
    if not rejected:
        print(green("    alivio found nothing to reject: this program needs no proof."))
    if notes.get("reject"):
        print()
        say(notes["reject"])

    if mode != "off":
        print()
        print(bold("  The real kernel, without a proof:"))
        print(kern.label())
        if mode == "live":
            kern.stage([wobj])
        r = kern.step("no_bundle", kern.loader_cmd())
        if r:
            print(dim(f"  $ {r['cmd']}"))
            box(verifier_log_tail(r["out"]))
            ok = "SUCCESS" in r["out"]
            print("    " + (green("→ loaded") if ok else red(f"→ rejected (exit {r['rc']})")))
    else:
        print()
        print(dim("  With the kernel VM, this step also loads it into the real kernel:"))
        print(dim(f"  $ {kern.loader_cmd()}"))
    pause()

    # ── 3. what gets proved ──────────────────────────────────────────────
    banner(3, "What gets proved", "alivio turns each rejection into an SMT query")
    say(["At each site where the kernel would reject, alivio builds the",
         "refinement condition: the path condition that got us here AND the",
         "safety violation. cvc5 must show it is UNSAT (no execution reaches",
         "the site and violates safety). The UNSAT proof is the certificate.", ""])
    argv = [alivio, "--bcf", "verify", wobj]
    show_cmd(["alivio", "--bcf", "verify", obj.name])
    # alivio also writes each query to $ALIVIO_BCF_DUMP_SMT/query_NNNN.smt2
    smt_dir = work / "smt"
    shutil.rmtree(smt_dir, ignore_errors=True)
    rc, out, dt = arun("verify_bcf", argv, env_extra={"ALIVIO_BCF_DUMP_SMT": str(smt_dir)})
    if replayed and "bundle_b64" in replayed:
        bundle.write_bytes(base64.b64decode(replayed["bundle_b64"]))
    elif recorded is not None and bundle.exists():
        recorded["bundle_b64"] = base64.b64encode(bundle.read_bytes()).decode()
    goals = re.findall(r"---- \[bcf\] SMT-LIB to cvc5[^\n]*\n(.*?)\n---- end ----", out, re.S)
    proved = [re.sub(r"\S*/pcb_demo/", "", ln.split("[bcf] ", 1)[1]) for ln in out.splitlines()
              if "[bcf]" in ln and "proof" in ln]
    if not goals:
        print(dim("    (no refinement conditions: nothing to prove)"))
    else:
        conj, pretty = explain_goal(goals[0])
        print(bold(f"  Refinement condition #1 of {len(goals)}, as sent to cvc5 (SMT-LIB, QF_BV):"))
        box(pretty[:30] + ([dim("...")] if len(pretty) > 30 else []))
        print()
        print(bold("  Read as: can all of these hold at once?"))
        for i, cj in enumerate(conj):
            print(f"    {i + 1}. {cj}")
        if notes.get("goal"):
            print()
            say(notes["goal"])
    print()
    for ln in proved[:6]:
        print("    " + green("✓ " + ln))
    if len(proved) > 6:
        print(dim(f"    ... {len(proved) - 6} more proofs"))
    print(dim(f"\n  alivio + cvc5 took {dt:.2f}s"))
    if rc != 0 or not bundle.exists():
        if not bundle.exists():
            print(yellow("\n  No bundle written: alivio found nothing the kernel would reject."))
        else:
            print(red(f"\n  alivio exited {rc}; output follows"))
            box(out.splitlines()[-15:])
        if not bundle.exists():
            return
    pause()

    # ── 4. the certificate ───────────────────────────────────────────────
    banner(4, "The certificate", f"{bundle.name}: a sidecar file next to the bytecode")
    bd = parse_bundle(bundle)
    say([f"magic 0x{bd['magic']:08x} ('BCFB'), {bd['count']} entr{'y' if bd['count'] == 1 else 'ies'}, "
         f"{bd['size']:,} bytes total", ""])
    print(bold(f"    {'#':>3}  {'cond_hash':<18}  {'kind':<11}  {'goal':>12}  {'proof':>9}"))
    for i, e in enumerate(bd["entries"][:10]):
        print(f"    {i:>3}  0x{e['hash']:016x}  {KIND_NAMES.get(e['kind'], '?'):<11}  "
              f"{e['nexpr']:>4} exprs  {e['proof_size']:>7,} B")
    if bd["count"] > 10:
        print(dim(f"    ... {bd['count'] - 10} more"))
    print()
    say(["Each entry is one rejection site:",
         "  cond_hash  canonical hash of the refinement condition; the kernel",
         "             recomputes it from its own state to find the entry",
         "  goal       the condition itself, in the kernel's BCF expression format",
         "  proof      cvc5's UNSAT proof in BCF format, for the in-kernel checker",
         "  kind       REFINE (tighten a register's bounds) or UNREACHABLE",
         "             (the path cannot happen)"])
    pause()

    # ── 5. shipping the proof ────────────────────────────────────────────
    banner(5, "Shipping the proof", "one BPF_PROG_LOAD carries bytecode + bundle")
    say(["The loader attaches the bundle to the program and makes a single",
         "bpf(BPF_PROG_LOAD) call. Inside the kernel:",
         "  1. before verification, every proof in the bundle is checked against",
         "     its goal by the in-kernel BCF proof checker; one bad proof fails",
         "     the whole load",
         "  2. the verifier runs as usual; at the site it would reject, it builds",
         "     the refinement condition from its own state, hashes it, and looks",
         "     up the entry with that hash",
         "  3. on a hit, it applies the refinement and keeps going",
         "No solver in the kernel, no round trip to user space.", ""])
    print(dim("  (Prototype note: the kernel patch matches the site to its entry by the"))
    print(dim("   64-bit canonical hash; the structural goal comparison is marked TODO"))
    print(dim("   in linux-deltas/patches/0004.)"))
    print()
    if mode == "live":
        kern.stage([wobj, bundle])
    r = kern.step("with_bundle", kern.loader_cmd(bundle.name))
    if r:
        print(kern.label())
        print(dim(f"  $ {r['cmd']}"))
        for ln in r["out"].splitlines():
            if ln.startswith(("bundle:", "SUCCESS", "FAIL")) or "errno" in ln:
                print("    " + (green(ln) if "SUCCESS" in ln else ln))
        hits = bcf_dmesg(r["dmesg"])
        if hits:
            print()
            print(bold("  Kernel log (dmesg):"))
            box(hits[:12])
            ehash = {f"0x{e['hash']:016x}" for e in bd["entries"]}
            khash = set(re.findall(r"hash=(0x[0-9a-f]+)", " ".join(hits)))
            if khash & ehash:
                print(green(f"    ↑ the kernel computed {', '.join(sorted(khash & ehash))} from its own"
                            " state: the same hash as the bundle entry"))
        print()
        if "SUCCESS" in r["out"]:
            print(green("  → The kernel accepted the program it rejected in step 2."))
        else:
            print(red(f"  → Load failed (exit {r['rc']}). Output:"))
            box(r["out"].strip().splitlines()[-12:])
    else:
        print(dim("  With the kernel VM (SETUP.md tier 3), this step runs:"))
        print(dim(f"  $ {kern.loader_cmd(bundle.name)}"))
        print(dim("  Re-run without --no-kernel, or with --replay demo/recordings/<obj>.json."))

    pause()

    # ── 6. trust ─────────────────────────────────────────────────────────
    banner(6, "What the kernel trusts")
    say([f"  {bold('trusted')}     the kernel verifier and the in-kernel proof checker",
         f"  {bold('untrusted')}   clang, alivio, cvc5, the loader, the bundle file",
         "",
         "A bug in alivio or cvc5 can only make a load fail (a missing proof, a",
         "proof that doesn't check, a condition with no matching entry). It",
         "cannot make the kernel accept an unsafe program: the kernel rebuilds",
         "every condition from its own state and checks every proof itself.",
         dim("(In the prototype the site-to-entry match is the 64-bit hash; the"),
         dim(" structural goal comparison is the TODO noted in step 5.)"),
         "",
         "That is proof-carrying code (Necula & Lee) applied to the eBPF verifier."])
    if a.tamper and mode in ("live", "replay"):
        pause()
        banner(7, "Can someone forge a proof?", "flip one byte of the proof and load again")
        say(["Same program, same bundle, but one byte in the middle of the proof",
             "is flipped. The kernel checks every proof before it verifies.", ""])
        if mode == "live":
            e = bd["entries"][0]
            bad = bytearray(bundle.read_bytes())
            off = e["proof_off"] + e["proof_size"] // 2
            bad[off] ^= 0xFF
            badf = work / (obj.name + ".tampered.bcf-bundle")
            badf.write_bytes(bad)
            kern.stage([badf])
            print(dim(f"  flipped byte at offset {off} (middle of entry 0's proof)"))
        r = kern.step("tampered", kern.loader_cmd(f"{obj.name}.tampered.bcf-bundle"))
        if r:
            print(kern.label())
            print(dim(f"  $ {r['cmd']}"))
            box([ln for ln in r["out"].strip().splitlines() if "libbpf:" in ln or "errno" in ln][-4:])
            hits = bcf_dmesg(r["dmesg"])
            if hits:
                print()
                print(bold("  Kernel log (dmesg):"))
                box(hits[:6])
            print()
            print(red("  → rejected: the in-kernel proof checker refused the proof")
                  if "SUCCESS" not in r["out"] else yellow("  → loaded (unexpected)"))

    if a.record:
        print(dim(f"\n  kernel output recorded to {a.record}"))
    print()


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        print()
        sys.exit(130)
