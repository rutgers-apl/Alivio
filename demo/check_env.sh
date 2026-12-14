#!/usr/bin/env bash
# Pre-flight for the PCB demo. Checks every piece the demo needs, in the
# order SETUP.md builds them, and says which SETUP.md section fixes a miss.
#
# Usage:
#   demo/check_env.sh                 Linux host that runs the VM (default)
#   demo/check_env.sh --remote HOST   this machine runs alivio; the VM runs
#                                     on HOST (user@host), reached over ssh
#   demo/check_env.sh --no-kernel     only the alivio + cvc5 half (no VM)
#
# Exit status: 0 if everything the chosen mode needs is in place.

set -u

DEMO="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO="$(cd "$DEMO/.." && pwd)"
ALIVIO_BIN="${ALIVIO_BIN:-$REPO/target/release/alivio}"
BCF_DIR="${PCB_DEMO_BCF_DIR:-BCF}"            # relative to $HOME (local or remote)
VM_PORT="${PCB_DEMO_VM_PORT:-10023}"
LOADER="${PCB_DEMO_LOADER:-/root/bcf/sweep/test_loader}"
EXPECT_KERNEL="6.18.0-rc4-g47b3934f7ad8"      # SETUP.md 3.4 pin
EXAMPLE="$DEMO/examples/shift_constraint.bpf.o"
EXAMPLE_HASH="53bad2296570f686"               # canonical hash, cvc5-build independent

# setup.sh builds cvc5 here; use it unless the caller points elsewhere.
if [[ -z "${ALIVIO_CVC5:-}" && -x "$HOME/BCF/output/cvc5-libs/bin/cvc5" ]]; then
    export ALIVIO_CVC5="$HOME/BCF/output/cvc5-libs/bin/cvc5"
fi

REMOTE=""
NO_KERNEL=0
while [[ $# -gt 0 ]]; do
    case $1 in
        --remote)    REMOTE=$2; shift 2 ;;
        --no-kernel) NO_KERNEL=1; shift ;;
        -h|--help)   sed -n '2,12p' "$0" | sed 's/^# \{0,1\}//'; exit 0 ;;
        *) echo "unknown argument: $1" >&2; exit 2 ;;
    esac
done

if [[ -t 1 ]]; then G=$'\e[32;1m'; R=$'\e[31;1m'; Y=$'\e[33;1m'; D=$'\e[2m'; N=$'\e[0m'
else G=""; R=""; Y=""; D=""; N=""; fi
FAILS=0
ok()   { echo "  ${G}ok${N}    $1"; }
warn() { echo "  ${Y}warn${N}  $1"; [[ -n ${2:-} ]] && echo "        ${D}→ $2${N}"; }
fail() { echo "  ${R}FAIL${N}  $1"; [[ -n ${2:-} ]] && echo "        ${D}→ $2${N}"; FAILS=$((FAILS+1)); }
section() { echo; echo "$1"; }

WORK="$(mktemp -d "${TMPDIR:-/tmp}/pcb_demo_check.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

# ── 1. alivio + cvc5 (SETUP.md tiers 1-2) ──────────────────────────────
section "alivio and cvc5 (SETUP.md tiers 1-2)"

if command -v python3 >/dev/null && python3 -c 'import sys; sys.exit(sys.version_info < (3, 8))'; then
    ok "python3 $(python3 -c 'import platform; print(platform.python_version())')"
else
    fail "python3 >= 3.8 not found" "install python3 (Debian/Ubuntu: sudo apt install python3)"
fi

if [[ -x "$ALIVIO_BIN" ]]; then
    ok "alivio binary: $ALIVIO_BIN"
    newer=$(find "$REPO/src" -name '*.rs' -newer "$ALIVIO_BIN" 2>/dev/null | head -1)
    [[ -n "$newer" ]] && warn "alivio is older than its sources (e.g. ${newer#$REPO/})" \
        "rebuild: (cd $REPO && cargo build --release)"
else
    fail "alivio not built at $ALIVIO_BIN" "SETUP.md 1.1: (cd $REPO && cargo build --release)"
fi

if [[ -n "${ALIVIO_CVC5:-}" ]]; then
    if [[ -x "$ALIVIO_CVC5" ]]; then ok "ALIVIO_CVC5=$ALIVIO_CVC5"
    else fail "ALIVIO_CVC5=$ALIVIO_CVC5 is not an executable" "SETUP.md 2.1-2.2"; fi
else
    warn "no cvc5 at ~/BCF/output/cvc5-libs/bin/cvc5 and ALIVIO_CVC5 is not set; trying alivio's built-in default" \
         "run demo/setup.sh, or set ALIVIO_CVC5 to your BCF-patched cvc5"
fi

if [[ -x "$ALIVIO_BIN" ]]; then
    cp "$EXAMPLE" "$WORK/"
    out=$("$ALIVIO_BIN" --bcf verify "$WORK/$(basename "$EXAMPLE")" 2>&1)
    if grep -q "hash $EXAMPLE_HASH" <<<"$out" && [[ -s "$WORK/$(basename "$EXAMPLE").bcf-bundle" ]]; then
        ok "alivio + cvc5 prove the example (proof hash $EXAMPLE_HASH, bundle written)"
    elif grep -qi "cvc5" <<<"$out"; then
        fail "alivio --bcf ran but cvc5 produced no proof" \
             "SETUP.md 2.1: cvc5 must be the BCF-patched build, for THIS OS. alivio said: $(grep -i cvc5 <<<"$out" | head -1)"
    else
        fail "alivio --bcf did not prove the example" \
             "run: $ALIVIO_BIN --bcf verify $EXAMPLE   and see SETUP.md 2.3"
    fi
fi

if command -v llvm-objdump >/dev/null || [[ -x /opt/homebrew/opt/llvm/bin/llvm-objdump ]] \
   || [[ -x /usr/local/opt/llvm/bin/llvm-objdump ]]; then
    ok "llvm-objdump (nicer bytecode listing in step 1)"
else
    warn "llvm-objdump not found; step 1 falls back to alivio's own listing" \
         "optional: sudo apt install llvm"
fi

if [[ $NO_KERNEL == 1 ]]; then
    echo
    if [[ $FAILS == 0 ]]; then echo "${G}Ready${N} for: demo/pcb_demo.py --no-kernel"
    else echo "${R}$FAILS check(s) failed.${N}"; fi
    exit $((FAILS > 0))
fi

# ── 2. the kernel VM (SETUP.md tier 3) ─────────────────────────────────
VM_OPTS="-o BatchMode=yes -o ConnectTimeout=10 -o StrictHostKeyChecking=no -o UserKnownHostsFile=/dev/null -o LogLevel=ERROR"
if [[ -n "$REMOTE" ]]; then
    section "kernel VM on $REMOTE (SETUP.md tier 3, on that host)"
    on_host() { ssh -n -o BatchMode=yes -o ConnectTimeout=10 "$REMOTE" "$1" 2>&1; }
    in_vm()   { on_host "ssh -n -i \$HOME/$BCF_DIR/imgs/bookworm.id_rsa -p $VM_PORT $VM_OPTS root@localhost $(printf %q "$1")"; }
    put()     { ssh -n -o BatchMode=yes "$REMOTE" "mkdir -p $BCF_DIR/sweep/pcb_demo" &&
                scp -q -o BatchMode=yes "$@" "$REMOTE:$BCF_DIR/sweep/pcb_demo/"; }
    if on_host true >/dev/null; then ok "ssh $REMOTE"
    else fail "cannot ssh to $REMOTE non-interactively" \
              "check: ssh -o BatchMode=yes $REMOTE true   (key-based login needed)"; exit 1; fi
else
    section "kernel VM on this host (SETUP.md tier 3)"
    on_host() { bash -c "$1" 2>&1; }
    in_vm()   { ssh -n -i "$HOME/$BCF_DIR/imgs/bookworm.id_rsa" -p "$VM_PORT" $VM_OPTS root@localhost "$1" 2>&1; }
    put()     { mkdir -p "$HOME/$BCF_DIR/sweep/pcb_demo" && cp "$@" "$HOME/$BCF_DIR/sweep/pcb_demo/"; }
    [[ "$(uname -s)" == Linux ]] || warn "this host is $(uname -s); the VM needs Linux + KVM" \
        "on a Mac use: demo/check_env.sh --remote user@linux-host"
fi

if on_host "test -r \$HOME/$BCF_DIR/imgs/bookworm.id_rsa" >/dev/null; then ok "VM ssh key ~/$BCF_DIR/imgs/bookworm.id_rsa"
else fail "VM ssh key ~/$BCF_DIR/imgs/bookworm.id_rsa missing" "SETUP.md 3.2"; fi

kern=$(in_vm "uname -r")
if [[ $? == 0 ]]; then
    kern=$(tail -1 <<<"$kern")
    ok "VM is up (kernel $kern)"
    [[ "$kern" == "$EXPECT_KERNEL" ]] || warn "VM kernel is $kern, SETUP.md pins $EXPECT_KERNEL" \
        "SETUP.md 3.4: fetch the pinned bzImage, then reboot the VM (3.5)"
    VM_UP=1
else
    fail "VM not reachable on localhost:$VM_PORT" \
         "SETUP.md 3.5: boot it in tmux:  cd ~/$BCF_DIR && ./scripts/boot_vm.sh   ($(tail -1 <<<"$kern"))"
    VM_UP=0
fi

if [[ $VM_UP == 1 ]]; then
    if in_vm "test -x $LOADER" >/dev/null; then ok "loader $LOADER"
    else fail "loader $LOADER missing in the VM" "SETUP.md 3.6: build test_loader inside the VM"; fi

    marker="probe-$$-$RANDOM"
    echo "$marker" > "$WORK/share_probe.txt"
    if put "$WORK/share_probe.txt" >/dev/null 2>&1 && \
       [[ "$(in_vm "cat /root/bcf/sweep/pcb_demo/share_probe.txt" | tail -1)" == "$marker" ]]; then
        ok "~/$BCF_DIR is shared into the VM at /root/bcf (virtiofs)"
    else
        fail "a file put in ~/$BCF_DIR/sweep/pcb_demo/ is not visible in the VM at /root/bcf/sweep/pcb_demo/" \
             "SETUP.md 3.5: the VM must be booted with BCF's boot_vm.sh (virtiofs share)"
    fi

    # End-to-end: the kernel rejects the example alone and accepts it with the bundle.
    b="$WORK/$(basename "$EXAMPLE").bcf-bundle"
    if [[ -s "$b" ]] && put "$WORK/$(basename "$EXAMPLE")" "$b" >/dev/null 2>&1; then
        o="/root/bcf/sweep/pcb_demo/$(basename "$EXAMPLE")"
        no=$(in_vm "$LOADER $o; echo rc=\$?")
        yes=$(in_vm "$LOADER $o $o.bcf-bundle; echo rc=\$?")
        if ! grep -q "^rc=0" <<<"$no" && grep -q "SUCCESS" <<<"$yes"; then
            ok "kernel rejects the example alone and accepts it with alivio's bundle"
        else
            fail "end-to-end load did not behave as expected" \
                 "without bundle: $(grep -E 'rc=|SUCCESS|errno|invalid' <<<"$no" | tail -1); with bundle: $(grep -E 'rc=|SUCCESS|errno|invalid' <<<"$yes" | tail -1)"
        fi
    fi
fi

echo
if [[ $FAILS == 0 ]]; then
    echo "${G}Ready.${N} Run: demo/pcb_demo.py${REMOTE:+ --remote $REMOTE}"
else
    echo "${R}$FAILS check(s) failed.${N} Fix them, or run without the kernel: demo/pcb_demo.py --no-kernel"
fi
exit $((FAILS > 0))
