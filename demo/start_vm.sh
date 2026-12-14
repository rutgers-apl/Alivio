#!/usr/bin/env bash
# Start the patched-kernel VM the demo loads programs into, if it isn't
# running already. demo/setup.sh calls this; run it yourself after the
# machine reboots (the VM does not survive a reboot).
#
#   demo/start_vm.sh          start (or confirm) the VM
#   demo/start_vm.sh --stop   shut it down
#
# The VM runs in a detached tmux session named "pcb-vm"
# (look at its console with: tmux attach -t pcb-vm, detach with Ctrl-b d).
# Its boot log is in ~/BCF/output/vm.log.

set -uo pipefail

BCF="$HOME/BCF"
PORT=10023
SESSION=pcb-vm
VM_MEM="${VM_MEM:-4G}"
KEY="$BCF/imgs/bookworm.id_rsa"
SSH_VM=(ssh -n -i "$KEY" -p "$PORT" -o BatchMode=yes -o StrictHostKeyChecking=no
        -o UserKnownHostsFile=/dev/null -o LogLevel=ERROR -o ConnectTimeout=3 root@localhost)

vm_up() { "${SSH_VM[@]}" true >/dev/null 2>&1; }
say()   { echo "[start_vm] $*"; }
die()   { echo "[start_vm] ERROR: $*" >&2; exit 1; }

if [[ "${1:-}" == "--stop" ]]; then
    if vm_up; then "${SSH_VM[@]}" poweroff >/dev/null 2>&1; fi
    for _ in $(seq 30); do vm_up || break; sleep 1; done
    tmux kill-session -t "$SESSION" 2>/dev/null
    say "VM stopped."
    exit 0
fi

if vm_up; then
    say "VM already running (kernel $("${SSH_VM[@]}" uname -r))."
    exit 0
fi

[[ -f "$BCF/imgs/bookworm.img" && -f "$BCF/output/bzImage" ]] \
    || die "VM image or kernel missing under $BCF. Run demo/setup.sh first."
command -v tmux >/dev/null || die "tmux not installed. Run demo/setup.sh first."

# A dead session from an earlier boot would block the new one.
tmux kill-session -t "$SESSION" 2>/dev/null
rm -f "$BCF/output/bpf-test.sock" "$BCF/output/bpf-test.sock.pid"

# BCF's boot_vm.sh starts virtiofsd from PATH; ours (in $BCF/.pcb-bin) runs it
# without its sandbox, which Ubuntu 24.04's AppArmor policy would block.
# qemu needs /dev/kvm; if this login doesn't have the kvm group yet
# (setup.sh just added it), run qemu under `sg kvm`.
BOOT="cd $BCF && export PATH=$BCF/.pcb-bin:\$HOME/.cargo/bin:\$PATH VM_MEM=$VM_MEM && ./scripts/boot_vm.sh"
if [[ -r /dev/kvm && -w /dev/kvm ]]; then
    CMD="$BOOT"
else
    CMD="sg kvm -c $(printf %q "$BOOT")"
fi
tmux new-session -d -s "$SESSION" "$CMD; echo; echo '[boot_vm.sh exited; the VM keeps running while this shell is open]'; exec bash"

say "Booting the VM (takes about 30 s)..."
for i in $(seq 180); do
    if vm_up; then
        # boot_vm.sh mounts the share right after ssh comes up
        for _ in $(seq 20); do
            "${SSH_VM[@]}" "test -d /root/bcf/scripts" 2>/dev/null && break
            sleep 1
        done
        say "VM is up (kernel $("${SSH_VM[@]}" uname -r))."
        exit 0
    fi
    sleep 1
done
die "VM did not come up within 3 minutes. See ~/BCF/output/vm.log and ~/BCF/output/virtiofsd.log, or: tmux attach -t $SESSION"
