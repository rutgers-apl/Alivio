# PCB demo: a proof-carrying BPF program, step by step

This folder demonstrates Proof-Carrying BPF (PCB) on one small program.
The Linux kernel's eBPF verifier wrongly rejects the program, which is
actually safe. alivio (a userspace copy of the kernel verifier) finds the
spot where the kernel will give up, proves with an SMT solver that the
program is safe there, and ships that proof next to the program. The
kernel checks the proof and accepts the program. The kernel never runs a
solver; it only checks the proof.

The demo is a script that walks through this in six steps and pauses
after each one, so you can explain it as you go:

| Step | What it shows |
| --- | --- |
| 1. The program | The C source and the BPF bytecode clang made from it |
| 2. Where it goes wrong | alivio rejects the program at instruction 9, and so does the real kernel |
| 3. What gets proved | The formula alivio sends to the SMT solver (cvc5), which shows it is unsatisfiable |
| 4. The certificate | The proof bundle: one entry per place the kernel would reject |
| 5. Shipping the proof | The kernel loads the program together with the bundle and accepts it |
| 6. What the kernel trusts | Trusted: the kernel verifier and its proof checker. Not trusted: the compiler, alivio, cvc5 |
| 7. *(optional)* Forging a proof | With one byte of the proof changed, the kernel refuses the program |

Everything runs on one Linux machine. The kernel part runs inside a small
virtual machine (VM) with the patched kernel; the scripts start it for you.

---

## What you need

A Linux machine with:

- Ubuntu 24.04 on x86_64 (tested). Ubuntu 22.04 and Debian 12 are
  untested but use the same packages.
- a physical machine (not a VM), so it can run the demo VM with KVM
- `sudo` rights, internet access, at least 8 GB of RAM and 25 GB of free disk

A Cloudlab node with the Ubuntu 24.04 image is a good fit. If you're on a
Mac, ssh into the Linux machine and run every command below there.

## Step 1: get the code

```bash
git clone https://github.com/rutgers-apl/Alivio.git
cd Alivio
```

All commands below are run from this `Alivio` directory.

## Step 2: set everything up (once, about 45 minutes)

```bash
demo/setup.sh
```

This installs and builds everything the demo needs: system packages,
Rust, alivio, the cvc5 solver, the VM disk image, and the patched kernel.
It then boots the VM and runs an end-to-end check. It may ask for your
sudo password. Most of the time goes into building cvc5 and downloading
the 4.7 GB VM image.

**Expected output** (from a run on a Cloudlab node; your machine details,
package count and paths will differ):

```
PCB demo setup  (logs in demo/logs/)

[ 1/12] Check this machine                             ok  Ubuntu 24.04.5 LTS, 32 cores, 125 GB RAM
[ 2/12] Install system packages (apt)                  ok  installed <N> packages
[ 3/12] Install Rust >= 1.85 (rustup)                  ok  rustc 1.100.1
[ 4/12] Build alivio                                   ok  target/release/alivio
[ 5/12] Fetch BCF (VM scripts) + virtiofsd             ok  /users/you/BCF (821ecc1)
[ 6/12] Build BCF-patched cvc5 (15-40 min)             ok  This is cvc5 version 1.3.0
[ 7/12] Get the VM disk image (4.7 GB download)        ok  16G on disk
[ 8/12] Get the patched kernel and libbpf              ok  6.18.0-rc4-g47b3934f7ad8
[ 9/12] Check KVM access                               ok
[10/12] Boot the VM                                    ok  kernel 6.18.0-rc4-g47b3934f7ad8 (tmux session pcb-vm)
[11/12] Build the loader inside the VM                 ok  /root/bcf/sweep/test_loader
[12/12] End-to-end check (demo/check_env.sh)           ok

Setup complete. Run the demo with:  demo/pcb_demo.py
```

What matters is that every line ends in `ok` and the last line says
`Setup complete`.

It is safe to run `demo/setup.sh` again at any time: finished steps say
`ok  already done`, and a second run takes about ten seconds. If a step
says `FAILED`, see [If something goes wrong](#if-something-goes-wrong).

## Step 3: run the demo

```bash
demo/pcb_demo.py
```

Press **Enter** to go to the next step, and **q** then Enter to quit. Each
step prints its explanation on screen, so you can read it out or put it in
your own words. Below is what each step shows (excerpts from a real run).

**Step 1, the program.** The C source (a tracepoint program with inline
BPF assembly, taken from the kernel's own BPF selftests), then the bytecode:

```
       7: r1 >>= 0x1
       8: if r1 > 0x4 goto +0x1 <shift_constraint+0x50>
       9: r0 = *(u8 *)(r2 + 0x0)
```

r0 is a random byte (0 to 255), r2 points 16 bytes below the stack frame
and then moves up by r0, and r1 = r0 >> 1. The load at instruction 9 only
runs when r1 <= 4, so r0 <= 9 and the load stays inside the stack. The
program is safe.

**Step 2, where it goes wrong.** alivio, which mirrors the kernel's
verifier, rejects it:

```
    rejected: Stack out of bounds at pc 9: offset 0, size 1
       9: r0 = *(u8 *)(r2 + 0x0) ◀ rejected here
```

Then the real kernel, without a proof, rejects it at the same instruction:

```
    9: (71) r0 = *(u8 *)(r2 +0)
    invalid variable-offset read from stack R2 var_off=(0x0; 0xff) off=-16 size=1
    → rejected (exit 1)
```

Why: the kernel tracks each register separately, as a range. It knows the
two registers are equal after `w1 = w0`, but after the shift `r1 >>= 1` it
can no longer relate them. So when the branch narrows r1 to [0, 4], r0
(and with it r2) is still anywhere in [0, 255]. This is a false alarm.

**Step 3, what gets proved.** The formula alivio sends to cvc5, shown in
SMT-LIB and in readable form:

```
  Read as: can all of these hold at once?
    1. zext((sym0[31:0] & 0xff) >> 1) <=u 4
    2. (0 + zext(sym0[31:0] & 0xff))[31:0] >s 15

    ✓ refined stack-OOB at base=R2 off=0 size=1: cvc5 proof 11688 bytes (hash 53bad2296570f686)
```

`sym0` is the random value. Line 1 says "we took the branch to
instruction 9". Line 2 says "the load leaves the 16-byte stack slot".
cvc5 shows that no value makes both true (the formula is unsatisfiable),
and produces a proof of that.

**Step 4, the certificate.** The bundle file that travels next to the
program:

```
      #  cond_hash           kind                 goal      proof
      0  0x53bad2296570f686  REFINE         19 exprs   11,688 B
```

There is one entry per place the kernel would reject. The hash lets the
kernel find the entry; the goal is the formula; the proof is cvc5's.

**Step 5, shipping the proof.** The same program is loaded again, this
time with the bundle attached:

```
    SUCCESS: loaded 1/1 program(s)

  Kernel log (dmesg):
    bcf_bundle_prevalidate: enter entry_cnt=1 total_size=11920
        bcf_check_proof: ret=0
    bcf_bundle_prevalidate: all entries OK
    bcf_canonical_hash: hash=0x53bad2296570f686
    ↑ the kernel computed 0x53bad2296570f686 from its own state: the same hash as the bundle entry

  → The kernel accepted the program it rejected in step 2.
```

The kernel first checks every proof (`bcf_check_proof: ret=0` means the
proof is valid). Then it runs its verifier. At instruction 9 it builds
the formula from its own state, hashes it, and finds the matching entry.

**Step 6, what the kernel trusts.** Only the kernel verifier and its proof
checker. A bug in alivio or cvc5 can only make a load fail; it cannot get
an unsafe program accepted.

## Step 4 (optional): show that a proof can't be forged

After the main walkthrough, to make the point that nobody can slip a fake
proof past the kernel, run the demo with `--tamper`:

```bash
demo/pcb_demo.py --tamper
```

This adds a step 7 at the end. One byte in the middle of the proof is
flipped and the program is loaded again:

```
    bpf_object__load: Invalid argument (errno=22)

  Kernel log (dmesg):
        bcf_check_proof: ret=-22

  → rejected: the in-kernel proof checker refused the proof
```

---

## After the machine reboots

The VM doesn't survive a reboot. Start it again (takes about 30 seconds):

```bash
demo/start_vm.sh
```

Expected output:

```
[start_vm] Booting the VM (takes about 30 s)...
[start_vm] VM is up (kernel 6.18.0-rc4-g47b3934f7ad8).
```

If the VM is already running, it says `VM already running` and does
nothing. To shut the VM down: `demo/start_vm.sh --stop`.

## Backup: if the network fails during the talk

The demo needs the network only to reach the Linux machine. As a backup,
`recordings/shift_constraint.json` holds a complete run (including the
optional step 7), recorded on 2026-12-14. It replays on any computer with
Python 3, a Mac included, with nothing else installed:

```bash
python3 demo/pcb_demo.py --replay demo/recordings/shift_constraint.json
```

Add `--tamper` to include step 7. The demo looks the same, but every
kernel block is marked
`[RECORDED <date> on kernel <version>; replayed, not run now]`, so the
audience knows it is a recording. To make a fresh recording on your
machine, run this there and copy the file to your laptop:

```bash
demo/pcb_demo.py --record demo/recordings/my_run.json --tamper --no-pause
```

---

## If something goes wrong

### A step of `demo/setup.sh` says `FAILED`

The script stops and prints the last lines of that step's log and the
log's full path. Fix the cause, then run `demo/setup.sh` again; it picks
up where it stopped.

| Step | Log file | Usual cause and fix |
| --- | --- | --- |
| <a id="preflight"></a>1 Check this machine | `demo/logs/preflight.log` | The message says what is missing. **Not enough disk:** put the large files on a bigger disk with `demo/setup.sh --data-dir /path/to/big/disk` (on Cloudlab: `sudo /usr/local/etc/emulab/mkextrafs.pl /mydata`, then `sudo chown $USER /mydata`, then `demo/setup.sh --data-dir /mydata`). **No /dev/kvm:** the machine is itself a VM; use a physical machine. |
| <a id="packages"></a>2 System packages | `demo/logs/packages.log` | apt could not download or install. Usually network trouble, or another apt process holding the lock (wait and re-run). |
| <a id="rust"></a>3 Rust | `demo/logs/rust.log` | Could not download rustup (network). |
| <a id="alivio"></a>4 Build alivio | `demo/logs/alivio.log` | A Rust compile error. Make sure the checkout is complete (`git status`). |
| <a id="bcf"></a>5 BCF + virtiofsd | `demo/logs/bcf.log` | `git clone` of github.com/SunHao-0/BCF or `cargo install virtiofsd` failed (network). If it says `~/BCF exists but is not a BCF checkout`, move that directory away. |
| <a id="cvc5"></a>6 cvc5 | `demo/logs/cvc5.log` | A download of cvc5 or one of its dependencies failed (re-run), or a compile error. Re-running starts the cvc5 build from scratch. |
| <a id="image"></a>7 VM disk image | `demo/logs/image.log` | The Zenodo download failed or was cut off; re-running resumes it. `disk full`: see step 1 (`--data-dir`). |
| <a id="kernel"></a>8 Kernel and libbpf | `demo/logs/kernel.log` | The download failed or the file's checksum didn't match. |
| <a id="kvm"></a>9 KVM access | `demo/logs/kvm.log` | Could not add you to the `kvm` group (sudo). |
| <a id="vm"></a>10 Boot the VM | `demo/logs/vm.log`, then `~/BCF/output/vm.log` and `~/BCF/output/virtiofsd.log` | To watch the VM's console: `tmux attach -t pcb-vm` (leave it with Ctrl-b then d). Then run `demo/start_vm.sh --stop` and `demo/setup.sh` again. |
| <a id="loader"></a>11 Loader | `demo/logs/loader.log` | A compile error inside the VM. Check that step 8 succeeded. |
| <a id="check"></a>12 End-to-end check | `demo/logs/check.log` | Lists the failing check (see "Anything else" below). |

### The demo stops with `cannot reach the VM`

The VM isn't running, usually because the machine rebooted. Run
`demo/start_vm.sh` and start the demo again.

### Anything else

Run the check script. It tests every piece the demo uses, in order, and
says what to do about any failure:

```bash
demo/check_env.sh
```

Expected output when all is well:

```
alivio and cvc5 (SETUP.md tiers 1-2)
  ok    python3 3.12.3
  ok    alivio binary: /users/you/Alivio/target/release/alivio
  ok    ALIVIO_CVC5=/users/you/BCF/output/cvc5-libs/bin/cvc5
  ok    alivio + cvc5 prove the example (proof hash 53bad2296570f686, bundle written)
  ok    llvm-objdump (nicer bytecode listing in step 1)

kernel VM on this host (SETUP.md tier 3)
  ok    VM ssh key ~/BCF/imgs/bookworm.id_rsa
  ok    VM is up (kernel 6.18.0-rc4-g47b3934f7ad8)
  ok    loader /root/bcf/sweep/test_loader
  ok    ~/BCF is shared into the VM at /root/bcf (virtiofs)
  ok    kernel rejects the example alone and accepts it with alivio's bundle

Ready. Run: demo/pcb_demo.py
```

The repository's [`SETUP.md`](../SETUP.md) describes every piece in more
depth, if you need to dig further.

---

## Notes for the presenter

- **The hash match in step 5 is a prototype shortcut.** The kernel finds
  a bundle entry by the 64-bit hash of the formula. The design also
  compares the two formulas term by term; in the current kernel patch that
  comparison is still a TODO (see
  [`linux-deltas/patches/0004`](../linux-deltas/patches/0004-bpf-bundle-prevalidate-per-site-discharge-hook.patch)).
  The demo says this on screen, in case someone asks.
- **Speed.** alivio and cvc5 take well under a second on this program, so
  steps 1 to 4 always run live.
- **The kernel's own log in step 2** is the real verifier output. The
  line to point at is `invalid variable-offset read from stack`.

## What is in this folder

| File | What it is |
| --- | --- |
| `setup.sh` | One-time setup (step 2) |
| `pcb_demo.py` | The demo (Python 3, no extra packages) |
| `start_vm.sh` | Starts the VM after a reboot; `--stop` shuts it down |
| `check_env.sh` | Checks that everything the demo needs is in place |
| `examples/shift_constraint.bpf.c` | The example program |
| `examples/shift_constraint.bpf.o` | The same program, compiled (so you don't need clang for it) |
| `recordings/shift_constraint.json` | A recorded run, for `--replay` |
| `logs/` | Created by `setup.sh`: one log per setup step |

`setup.sh` puts its large files in `~/BCF` (about 20 GB): the VM image,
the kernel, and the cvc5 build. To remove everything later, stop the VM
(`demo/start_vm.sh --stop`) and delete `~/BCF` and this checkout.
