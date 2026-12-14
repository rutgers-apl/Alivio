#!/usr/bin/env bash
# One-command setup for the PCB demo on a fresh Linux machine
# (Ubuntu 22.04/24.04 or Debian 12, x86_64, with KVM and sudo).
#
#   demo/setup.sh                    set everything up under ~/BCF
#   demo/setup.sh --data-dir DIR     put the big files (VM image, cvc5 build)
#                                    in DIR/BCF instead; ~/BCF links to it
#   demo/setup.sh --artifacts DIR    take the kernel files (bzImage,
#                                    libbpf-alivio.tar.gz) from DIR instead of
#                                    downloading them
#
# Safe to re-run: every step checks whether it is already done and skips.
# Each step logs to demo/logs/<step>.log. On a failure the script stops,
# prints the end of that log, and names the README section to read.
# First run: about 30-60 minutes, mostly the cvc5 build and the 4.7 GB
# VM image download.

set -uo pipefail

DEMO="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO="$(cd "$DEMO/.." && pwd)"
LOGS="$DEMO/logs"
mkdir -p "$LOGS"

# ── pinned inputs ──────────────────────────────────────────────────────
BCF_REPO=https://github.com/SunHao-0/BCF
BCF_COMMIT=821ecc14809648cbf0a7866668bb0f776d77e779   # tested 2026-12-14
KERNEL_RELEASE=6.18.0-rc4-g47b3934f7ad8
RELEASE_URL=https://github.com/rutgers-apl/Alivio/releases/download/kernel-47b3934f7ad8
BZIMAGE_SHA256=0755cb22fd116733714dad663c80bfd122bfbe247cd565691f3385bfc5249d6a
LIBBPF_SHA256=3c4221b1d6275d2506d408c0f3d704a2d9b0a86b5a07f0b223810ffa93d844a9
IMG_URL='https://zenodo.org/records/17542583/files/imgs.zip?download=1'
IMG_MD5=d4d6aba0d731b48a73dd94309ae6a87f
# cvc5 downloads CLN 1.3.7 from ginac.de, which no longer serves it. Debian's
# copy is byte-identical (same SHA-256 that cvc5 pins).
CLN_URL=https://deb.debian.org/debian/pool/main/c/cln/cln_1.3.7.orig.tar.bz2
CLN_SHA256=7c7ed8474958337e4df5bb57ea5176ad0365004cbb98b621765bc4606a10d86b
MIN_RUST=1.85
NEED_GB=25

DATA_DIR=""
ARTIFACTS=""
while [[ $# -gt 0 ]]; do
    case $1 in
        --data-dir)  DATA_DIR=$(realpath -m "$2"); shift 2 ;;
        --artifacts) ARTIFACTS=$(realpath -m "$2"); shift 2 ;;
        -h|--help)   sed -n '2,18p' "$0" | sed 's/^# \{0,1\}//'; exit 0 ;;
        *) echo "unknown argument: $1 (see demo/setup.sh --help)" >&2; exit 2 ;;
    esac
done

BCF="$HOME/BCF"
CVC5="$BCF/output/cvc5-libs/bin/cvc5"
VM_SSH=(ssh -n -i "$BCF/imgs/bookworm.id_rsa" -p 10023 -o BatchMode=yes -o StrictHostKeyChecking=no
        -o UserKnownHostsFile=/dev/null -o LogLevel=ERROR -o ConnectTimeout=5 root@localhost)

if [[ -t 1 ]]; then G=$'\e[32;1m'; R=$'\e[31;1m'; B=$'\e[1m'; D=$'\e[2m'; N=$'\e[0m'
else G=""; R=""; B=""; D=""; N=""; fi

STEP=0
TOTAL=12
CUR_LOG=""
CUR_HELP=""

step() {   # step <name> <log> <readme-anchor-text>
    STEP=$((STEP + 1))
    CUR_LOG="$LOGS/$2.log"
    CUR_HELP="$3"
    printf '%s[%2d/%d]%s %-46s ' "$B" "$STEP" "$TOTAL" "$N" "$1"
    echo "=== $(date) : $1" >> "$CUR_LOG"
}
ok()   { echo "${G}ok${N}${1:+  ${D}$1${N}}"; }
skip() { echo "${G}ok${N}  ${D}already done${1:+, $1}${N}"; }
fail() {
    echo "${R}FAILED${N}"
    echo
    echo "  $1"
    if [[ -s "$CUR_LOG" ]]; then
        echo "  ${D}last lines of $CUR_LOG:${N}"
        tail -15 "$CUR_LOG" | sed 's/^/    /'
    fi
    echo
    echo "  Full log: $CUR_LOG"
    echo "  Help:     demo/README.md, section \"If a step fails\" → $CUR_HELP"
    echo "  Fix the cause and re-run demo/setup.sh; finished steps are skipped."
    exit 1
}
logrun() { "$@" >> "$CUR_LOG" 2>&1; }

version_ge() { [[ "$(printf '%s\n%s\n' "$2" "$1" | sort -V | head -1)" == "$2" ]]; }

echo "${B}PCB demo setup${N}  (logs in demo/logs/)"
echo

# ── 1. machine check ───────────────────────────────────────────────────
step "Check this machine" preflight "preflight"
[[ "$(uname -s)" == Linux ]] || fail "This needs Linux. On a Mac, ssh into a Linux machine and run it there."
[[ "$(uname -m)" == x86_64 ]] || fail "This needs an x86_64 machine (found $(uname -m))."
command -v apt-get >/dev/null || fail "This needs a Debian/Ubuntu machine (apt-get not found)."
[[ -e /dev/kvm ]] || fail "/dev/kvm is missing: this machine can't run VMs with KVM. Use a bare-metal machine (on Cloudlab: any physical node, not a VM)."
[[ $EUID -ne 0 ]] || fail "Run this as a normal user with sudo, not as root."
sudo -v || fail "This needs sudo (to install packages)."
if [[ -n "$DATA_DIR" ]]; then
    mkdir -p "$DATA_DIR" || fail "Cannot create $DATA_DIR."
    if [[ -e "$BCF" && "$(realpath "$BCF")" != "$DATA_DIR/BCF" ]]; then
        fail "$BCF already exists and is not a link to $DATA_DIR/BCF. Move it away, or drop --data-dir."
    fi
    mkdir -p "$DATA_DIR/BCF.tmp" && rmdir "$DATA_DIR/BCF.tmp"
    SPACE_DIR="$DATA_DIR"
else
    SPACE_DIR="$HOME"
fi
if [[ ! -f "$BCF/imgs/bookworm.img" ]]; then
    free_gb=$(( $(df --output=avail -k "$SPACE_DIR" | tail -1) / 1024 / 1024 ))
    if (( free_gb < NEED_GB )); then
        fail "Only ${free_gb} GB free on the disk holding $SPACE_DIR; setup needs ${NEED_GB} GB.
  Put the big files on a larger disk:  demo/setup.sh --data-dir /path/on/big/disk
  (On Cloudlab, the extra disk can be set up with: sudo /usr/local/etc/emulab/mkextrafs.pl /mydata
   and then: sudo chown \$USER /mydata && demo/setup.sh --data-dir /mydata)"
    fi
fi
mem_gb=$(( $(awk '/MemTotal/ {print $2}' /proc/meminfo) / 1024 / 1024 ))
(( mem_gb >= 8 )) || fail "Only ${mem_gb} GB of RAM; the VM and the cvc5 build need at least 8 GB."
ok "$(. /etc/os-release; echo "$PRETTY_NAME"), $(nproc) cores, ${mem_gb} GB RAM"

# ── 2. system packages ─────────────────────────────────────────────────
step "Install system packages (apt)" packages "packages"
PKGS=(build-essential git curl wget unzip ca-certificates tmux python3 pkg-config
      clang llvm libelf-dev zlib1g-dev
      cmake libgmp-dev libboost-all-dev libreadline-dev libedit-dev libffi-dev libssl-dev
      autoconf automake libtool
      libseccomp-dev libcap-ng-dev
      qemu-system-x86 qemu-utils openssh-client)
missing=()
for p in "${PKGS[@]}"; do dpkg -s "$p" >/dev/null 2>&1 || missing+=("$p"); done
if (( ${#missing[@]} == 0 )); then
    skip
else
    logrun sudo DEBIAN_FRONTEND=noninteractive apt-get update -q \
        || fail "apt-get update failed (network? a broken third-party apt source?)."
    logrun sudo DEBIAN_FRONTEND=noninteractive apt-get install -y -q "${missing[@]}" \
        || fail "apt-get install failed for: ${missing[*]}"
    ok "installed ${#missing[@]} packages"
fi

# ── 3. Rust ────────────────────────────────────────────────────────────
step "Install Rust >= $MIN_RUST (rustup)" rust "rust"
# Distro cargo is too old for alivio (edition 2024); always use rustup's.
if [[ ! -x "$HOME/.cargo/bin/rustup" ]]; then
    curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs -o "$LOGS/rustup-init.sh" >> "$CUR_LOG" 2>&1 \
        || fail "Could not download rustup."
    logrun sh "$LOGS/rustup-init.sh" -y --no-modify-path || fail "rustup install failed."
fi
export PATH="$HOME/.cargo/bin:$PATH"
rv=$(rustc --version 2>/dev/null | awk '{print $2}')
if ! version_ge "${rv:-0}" "$MIN_RUST"; then
    logrun rustup toolchain install stable && logrun rustup default stable || fail "Could not install a current Rust toolchain."
    rv=$(rustc --version | awk '{print $2}')
fi
version_ge "$rv" "$MIN_RUST" || fail "rustc $rv is older than $MIN_RUST."
ok "rustc $rv"

# ── 4. alivio ──────────────────────────────────────────────────────────
step "Build alivio" alivio "alivio"
( cd "$REPO" && cargo build --release ) >> "$CUR_LOG" 2>&1 || fail "cargo build --release failed in $REPO."
[[ -x "$REPO/target/release/alivio" ]] || fail "alivio binary missing after the build."
ok "target/release/alivio"

# ── 5. BCF checkout + virtiofsd ────────────────────────────────────────
step "Fetch BCF (VM scripts) + virtiofsd" bcf "bcf"
if [[ -n "$DATA_DIR" && ! -e "$BCF" ]]; then
    mkdir -p "$DATA_DIR/BCF" && ln -s "$DATA_DIR/BCF" "$BCF" || fail "Could not link $BCF to $DATA_DIR/BCF."
fi
if [[ ! -f "$BCF/scripts/boot_vm.sh" ]]; then
    if [[ -d "$BCF" ]] && [[ -n "$(ls -A "$BCF" 2>/dev/null)" ]]; then
        fail "$BCF exists but is not a BCF checkout. Move it away and re-run."
    fi
    tmp="$BCF.clone.$$"
    logrun git clone "$BCF_REPO" "$tmp" || fail "git clone $BCF_REPO failed."
    logrun git -C "$tmp" checkout -q "$BCF_COMMIT" || fail "BCF commit $BCF_COMMIT not found."
    shopt -s dotglob; mkdir -p "$BCF"; mv "$tmp"/* "$BCF"/; shopt -u dotglob; rmdir "$tmp"
fi
if [[ ! -x "$HOME/.cargo/bin/virtiofsd" ]]; then
    logrun cargo install virtiofsd || fail "cargo install virtiofsd failed."
fi
# virtiofsd normally sandboxes itself in a user namespace, which AppArmor
# blocks on Ubuntu 24.04. The share is only used by the demo VM, so run it
# without the sandbox. BCF's boot_vm.sh picks this wrapper up from PATH.
mkdir -p "$BCF/.pcb-bin"
cat > "$BCF/.pcb-bin/virtiofsd" <<EOF
#!/bin/sh
exec "$HOME/.cargo/bin/virtiofsd" --sandbox none "\$@"
EOF
chmod +x "$BCF/.pcb-bin/virtiofsd"
mkdir -p "$BCF/build" "$BCF/output" "$BCF/sweep"
ok "$BCF ($(git -C "$BCF" rev-parse --short HEAD 2>/dev/null))"

# ── 6. cvc5 ────────────────────────────────────────────────────────────
step "Build BCF-patched cvc5 (15-40 min)" cvc5 "cvc5"
if [[ -x "$CVC5" ]] && "$CVC5" --version >/dev/null 2>&1; then
    skip "$CVC5"
else
    SOLVER_COMMIT=$(sed -n 's/^export SOLVER_COMMIT=//p' "$BCF/scripts/vars.sh")
    [[ -n "$SOLVER_COMMIT" ]] || fail "Could not read SOLVER_COMMIT from $BCF/scripts/vars.sh."
    SRC="$BCF/build/cvc5-$SOLVER_COMMIT"
    rm -rf "$SRC"                       # a half-finished earlier attempt
    zip="$BCF/build/cvc5-$SOLVER_COMMIT.zip"
    [[ -s "$zip" ]] || logrun curl -fL --no-progress-meter --retry 3 -o "$zip" "https://github.com/cvc5/cvc5/archive/$SOLVER_COMMIT.zip" \
        || { rm -f "$zip"; fail "Could not download cvc5 source."; }
    logrun unzip -q "$zip" -d "$BCF/build" || fail "Could not unzip $zip."
    for p in "$BCF"/patches-solver/*.patch; do
        [[ "$(basename "$p")" == cvc5.patch ]] && continue      # BCF's build.sh skips it too
        ( cd "$SRC" && patch -p1 < "$p" ) >> "$CUR_LOG" 2>&1 || fail "BCF solver patch $(basename "$p") did not apply."
    done
    ( cd "$SRC" && ./configure.sh --best --static --gpl --auto-download --prefix="$BCF/output/cvc5-libs" ) \
        >> "$CUR_LOG" 2>&1 || fail "cvc5 configure failed."
    cln="$SRC/build/deps/src/cln.tar.bz2"
    mkdir -p "$(dirname "$cln")"
    logrun curl -fL --no-progress-meter --retry 3 -o "$cln" "$CLN_URL" || fail "Could not download CLN 1.3.7 from Debian."
    echo "$CLN_SHA256  $cln" | sha256sum -c - >> "$CUR_LOG" 2>&1 || fail "CLN tarball has the wrong checksum."
    logrun make -C "$SRC/build" -j"$(nproc)" || fail "cvc5 build failed."
    logrun make -C "$SRC/build" install || fail "cvc5 install failed."
    "$CVC5" --version >/dev/null 2>&1 || fail "cvc5 was built but does not run."
    ok "$("$CVC5" --version | head -1)"
fi

# ── 7. VM disk image ───────────────────────────────────────────────────
step "Get the VM disk image (4.7 GB download)" image "image"
if [[ -f "$BCF/imgs/bookworm.img" && -f "$BCF/imgs/bookworm.id_rsa" ]]; then
    skip
else
    zip="$BCF/imgs/imgs.zip"
    mkdir -p "$BCF/imgs"
    if ! { [[ -s "$zip" ]] && echo "$IMG_MD5  $zip" | md5sum -c - >/dev/null 2>&1; }; then
        logrun curl -fL --no-progress-meter --retry 3 -C - -o "$zip" "$IMG_URL" || fail "Download from Zenodo failed (re-running resumes it)."
    fi
    echo "$IMG_MD5  $zip" | md5sum -c - >> "$CUR_LOG" 2>&1 || { rm -f "$zip"; fail "imgs.zip checksum mismatch (deleted; re-run to download again)."; }
    ( cd "$BCF/imgs" && unzip -o -q "$zip" bookworm.id_rsa bookworm.id_rsa.pub ) >> "$CUR_LOG" 2>&1 || fail "Could not unzip the ssh key."
    chmod 600 "$BCF/imgs/bookworm.id_rsa"
    # The image is 68 GB but mostly zeros: write it sparse (about 15 GB on disk).
    unzip -p "$zip" bookworm.img | dd of="$BCF/imgs/bookworm.img.part" bs=1M iflag=fullblock conv=sparse status=none \
        2>> "$CUR_LOG" || { rm -f "$BCF/imgs/bookworm.img.part"; fail "Could not unpack bookworm.img (disk full?)."; }
    mv "$BCF/imgs/bookworm.img.part" "$BCF/imgs/bookworm.img"
    rm -f "$zip"
    ok "$(du -h "$BCF/imgs/bookworm.img" | cut -f1) on disk"
fi

# ── 8. patched kernel + libbpf ─────────────────────────────────────────
step "Get the patched kernel and libbpf" kernel "kernel"
fetch() {   # fetch <name> <dest> <sha256>
    if [[ -n "$ARTIFACTS" ]]; then
        local src="$ARTIFACTS/$1"
        [[ "$1" == libbpf-alivio.tar.gz && ! -f "$src" && -f "$ARTIFACTS/libbpf-zovia.tar.gz" ]] && src="$ARTIFACTS/libbpf-zovia.tar.gz"
        cp "$src" "$2" 2>> "$CUR_LOG" || return 1
    else
        curl -fL --no-progress-meter --retry 3 -o "$2" "$RELEASE_URL/$1" >> "$CUR_LOG" 2>&1 || return 1
    fi
    echo "$3  $2" | sha256sum -c - >> "$CUR_LOG" 2>&1
}
LIBBPF_DIR="$BCF/build/bpf-next/tools/lib"
if [[ -f "$BCF/output/bzImage" ]] && echo "$BZIMAGE_SHA256  $BCF/output/bzImage" | sha256sum -c - >/dev/null 2>&1 \
   && [[ -f "$LIBBPF_DIR/bpf/libbpf.a" ]]; then
    skip "$KERNEL_RELEASE"
else
    fetch bzImage "$BCF/output/bzImage" "$BZIMAGE_SHA256" \
        || fail "Could not get bzImage (from ${ARTIFACTS:-$RELEASE_URL}), or its checksum is wrong."
    fetch libbpf-alivio.tar.gz "$BCF/build/libbpf-alivio.tar.gz" "$LIBBPF_SHA256" \
        || fail "Could not get libbpf-alivio.tar.gz (from ${ARTIFACTS:-$RELEASE_URL}), or its checksum is wrong."
    mkdir -p "$LIBBPF_DIR"
    logrun tar -xzf "$BCF/build/libbpf-alivio.tar.gz" -C "$LIBBPF_DIR" || fail "Could not unpack libbpf."
    ok "$KERNEL_RELEASE"
fi

# ── 9. KVM access ──────────────────────────────────────────────────────
step "Check KVM access" kvm "kvm"
if [[ -r /dev/kvm && -w /dev/kvm ]]; then
    ok
elif id -nG | tr ' ' '\n' | grep -qx kvm || getent group kvm | grep -qw "$USER"; then
    ok "via the kvm group"
else
    logrun sudo usermod -aG kvm "$USER" || fail "Could not add $USER to the kvm group."
    ok "added $USER to the kvm group"
fi

# ── 10. boot the VM ────────────────────────────────────────────────────
step "Boot the VM" vm "vm"
"$DEMO/start_vm.sh" >> "$CUR_LOG" 2>&1 || fail "The VM did not come up."
kr=$("${VM_SSH[@]}" uname -r 2>> "$CUR_LOG")
[[ "$kr" == "$KERNEL_RELEASE" ]] || fail "The VM runs kernel '$kr', expected $KERNEL_RELEASE."
ok "kernel $kr (tmux session pcb-vm)"

# ── 11. loaders inside the VM ──────────────────────────────────────────
step "Build the loader inside the VM" loader "loader"
cp -p "$REPO/linux-deltas/test_loader.c" "$REPO/linux-deltas/ll2_loader.c" "$BCF/sweep/"
if "${VM_SSH[@]}" 'test -x /root/bcf/sweep/test_loader && test /root/bcf/sweep/test_loader -nt /root/bcf/sweep/test_loader.c' 2>/dev/null; then
    skip
else
    logrun "${VM_SSH[@]}" 'cd /root/bcf/sweep && L=/root/bcf/build/bpf-next/tools/lib &&
        gcc -O2 -I$L -o test_loader test_loader.c $L/bpf/libbpf.a -lelf -lz &&
        gcc -O2 -I$L -o ll2_loader  ll2_loader.c  $L/bpf/libbpf.a -lelf -lz' \
        || fail "Compiling test_loader in the VM failed."
    ok "/root/bcf/sweep/test_loader"
fi

# ── 12. end-to-end check ───────────────────────────────────────────────
step "End-to-end check (demo/check_env.sh)" check "check"
if "$DEMO/check_env.sh" > "$CUR_LOG.out" 2>&1; then
    cat "$CUR_LOG.out" >> "$CUR_LOG"; rm -f "$CUR_LOG.out"
    ok
else
    cat "$CUR_LOG.out" >> "$CUR_LOG"; rm -f "$CUR_LOG.out"
    fail "check_env.sh found a problem (its output is in the log)."
fi

echo
echo "${G}Setup complete.${N} Run the demo with:  demo/pcb_demo.py"
