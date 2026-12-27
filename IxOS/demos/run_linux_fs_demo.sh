#!/usr/bin/env bash
set -euo pipefail

# Stage 1 Capability-Confined Linux Filesystem SIP Demo (`run_linux_fs_demo.sh`)
#
# Demonstrates the complete Stage 1 Linux FS architecture end-to-end on 4-core `ixosd`:
#   1. Isolated 100% pure-Ix Linux FS Driver SIP (`IxFsSrvMod.linuxFsStep`) holding the Monitor's
#      UNIQUE `fsMountHolder` `IoCap`, operating strictly beneath `--mount <host_dir>` via Linux
#      `openat2(RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS | RESOLVE_NO_MAGICLINKS)`:
#      mkdir, atomic CoW write, stat, deterministic sorted readdir, read, rename, unlink.
#   2. Nested attenuated `DirCap` minting (`/` -> `alice` RW -> `alice/src` RO) using
#      `ixos_open_chan_peer` (zero `SipId` disclosure!) and `ixos_ipc_recv_any` multi-client
#      multiplexing.
#   3. Hardware zero-copy `PF_R` FrozenArena Page Cache: Alice and the isolated RO Worker SIP
#      receive the EXACT SAME physical `PF_R` slab pointer (`worker_ptr == alice_ptr`).
#   4. Adversarial security controls (all MUST fail closed!):
#      - Path traversal (`../secret.txt`, `../../bob/secret.txt`, `/etc/hostname`) -> rejected;
#      - Real Linux symlink escape (`alice/src/evil_link -> /etc/hostname`) -> blocked by
#        `RESOLVE_NO_SYMLINKS` and hidden from `readdir`;
#      - Read-only enforcement & escalation (`write`, `mkdir`, `unlink`, `mint_subdir writable=1`,
#        `quit` on RO `DirCap`) -> `-EACCES (-13)`;
#      - Rogue SIP attempting direct `ixos_io(IXOS_IO_FS_*)` without `fsMountHolder` -> `-EPERM`;
#      - Second `ixosctl spawn-fs` while another SIP holds `fsMountHolder` -> Monitor rejects!
#   5. Per-process FS virtualization (zero kernel code!):
#      Exact same `fs_worker_main` binary wired via `spawn-bidir` to the unprivileged pure-Ix
#      Overlay/Mock FS SIP (`IxFsSrvMod.mockFsStep`, ZERO `IoCap`!) reads virtual
#      `"from-overlay-mock-fs!"`.

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
REPO_ROOT="$(cd "$ROOT/.." && pwd)"
BIN="$ROOT/.lake/build/bin"
IX="$REPO_ROOT/.lake/build/bin/ix"
DAEMON="${IXOSD_BIN:-$BIN/ixosd}"
CTL="$BIN/ixosctl"

if [[ -n "${IXCC_BIN:-}" ]]; then
    IXCC="$IXCC_BIN"
elif [[ -x "$BIN/ixcc-native" ]]; then
    IXCC="$BIN/ixcc-native"
else
    IXCC="$REPO_ROOT/IxCC/.lake/build/bin/ixcc"
fi

if [[ -n "${IXOS_COMPILE_BIN:-}" ]]; then
    PACK="$IXOS_COMPILE_BIN"
elif [[ -x "$BIN/ixos-compile-native" ]]; then
    PACK="$BIN/ixos-compile-native"
else
    PACK="$BIN/ixos-compile"
fi

if [[ ! -x "$IX" || ! -x "$IXCC" ]]; then
    echo "error: build ix and ixcc first (IX_NATIVE_EXECUTORS=0 lake build ix && lake -d IxCC build ixcc)" >&2
    exit 1
fi
if [[ ! -x "$PACK" || ! -x "$CTL" || ! -x "$DAEMON" ]]; then
    echo "error: missing IxOS binary ($PACK, $CTL, or $DAEMON)" >&2
    exit 1
fi

TMP="$(mktemp -d /tmp/ixos-linux-fs.XXXXXX)"
DAEMON_PID=""

cleanup() {
    if [[ -n "$DAEMON_PID" ]] && kill -0 "$DAEMON_PID" 2>/dev/null; then
        "$CTL" --socket "$TMP/ixosd.sock" shutdown >/dev/null 2>&1 || kill "$DAEMON_PID" 2>/dev/null || true
        wait "$DAEMON_PID" 2>/dev/null || true
    fi
    rm -rf "$TMP"
}
trap cleanup EXIT

CFLAGS="-O2 -ffreestanding -fno-builtin -fno-stack-protector -mno-red-zone \
  -fno-asynchronous-unwind-tables -fno-optimize-sibling-calls -fno-jump-tables -fPIE \
  -Wall -Wextra -I$ROOT/tender"

echo "=== 1. Compile 100% Pure-Ix Linux FS & Overlay MockFS SIPs + Demo Client SIPs -> .ixsip ==="
lake -d "$ROOT" env "$IX" compile --no-build \
    --consts IxFsSrvMod.linuxFsStep,IxFsSrvMod.mockFsStep \
    --equations --out "$TMP/ix_fs_srv.ixe" "$ROOT/demos/IxFsServerApps.lean" >/dev/null
PIDS=()
( "$IXCC" compile --ixos --replay-only "$TMP/ix_fs_srv.ixe" --root IxFsSrvMod.linuxFsStep -o "$TMP/ix_linux_fs.o" >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ix_fs_srv.ixe" --root IxFsSrvMod.mockFsStep  -o "$TMP/ix_mock_fs.o"  >/dev/null ) & PIDS+=($!)
( cc -c $CFLAGS "$ROOT/demos/linux_fs_demo_sips.c" -o "$TMP/fs_clients.o" ) & PIDS+=($!)
for p in "${PIDS[@]}"; do wait "$p"; done

# Real α-invariant 256-bit Ixon v5 hashes matching `IxFsMod.FsReq` / `IxFsMod.FsResp`
FS_REQ_T="1cfa2f781a7bf19205370d8303a0c0794306d6294b9cc4ee8e58e2b487d65935"
FS_RESP_T="46155eca05af60ed123f23ddddcd2762abcf0decfb826702b028a62dbfc42cf4"
NAT_WORD_T="000000000000f503000000000000000000000000000000000000000000000003"

FS_SERVER_ADDR="000000000000f500000000000000000000000000000000000000000000000001"
FS_WORKER_ADDR="000000000000f500000000000000000000000000000000000000000000000002"
MOCK_FS_ADDR="000000000000f500000000000000000000000000000000000000000000000003"
ROGUE_FS_ADDR="000000000000f500000000000000000000000000000000000000000000000004"
FS_SHELL_ADDR="000000000000f500000000000000000000000000000000000000000000000005"
FS_WORKER_MOCK_ADDR="000000000000f500000000000000000000000000000000000000000000000006"
HOLD_FS_ADDR="000000000000f500000000000000000000000000000000000000000000000007"

"$PACK" pack "$TMP/ix_linux_fs.o" -o "$TMP/linux_fs.ixsip" --init cx_init \
    --entry "cx_IxFsSrvMod_linuxFsStep.placed=${FS_SERVER_ADDR}:actor"

"$PACK" pack "$TMP/ix_mock_fs.o" -o "$TMP/mock_fs.ixsip" --init cx_init \
    --entry "cx_IxFsSrvMod_mockFsStep.placed=${MOCK_FS_ADDR}:actor"

"$PACK" pack "$TMP/fs_clients.o" -o "$TMP/fs_clients.ixsip" \
    --entry "fs_worker_main=${FS_WORKER_ADDR}:monadic" \
    --param "chan-send:${FS_REQ_T}" --param "chan-recv:${FS_RESP_T}" \
    --param "word:${NAT_WORD_T}" --param "chan-send:${NAT_WORD_T}" \
    --entry "fs_worker_main=${FS_WORKER_MOCK_ADDR}:monadic" \
    --entry "rogue_fs_main=${ROGUE_FS_ADDR}:monadic" \
    --entry "fs_shell_root_main=${FS_SHELL_ADDR}:monadic" \
    --entry "hold_fs_main=${HOLD_FS_ADDR}:monadic"

echo ""
echo "=== 2. Prepare Linux --mount host directory + adversarial symlink trap ==="
MNT="$TMP/host_mount"
mkdir -p "$MNT/alice/src"
# Plant a real Linux symlink pointing OUTSIDE `--mount` to verify `RESOLVE_NO_SYMLINKS`!
ln -s /etc/hostname "$MNT/alice/src/evil_link"

SOCK="$TMP/ixosd.sock"
LOG="$TMP/ixosd.log"
"$DAEMON" --cores 4 --slabs 64 --mount "$MNT" --socket "$SOCK" --dev-allow-unsigned >"$LOG" 2>&1 &
DAEMON_PID=$!
for _ in $(seq 1 50); do [[ -S "$SOCK" ]] && break; sleep 0.1; done

"$CTL" --socket "$SOCK" account 1000 48 100 >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/linux_fs.ixsip"   >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/mock_fs.ixsip"    >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/fs_clients.ixsip" >/dev/null

echo ""
echo "=== 3. Test A: Spawn unique Linux FS SIP + Root/Alice Shell + Attenuated RO Worker ==="
"$CTL" --socket "$SOCK" spawn-fs-bidir 0 "$FS_SHELL_ADDR" "$FS_SERVER_ADDR" "$FS_REQ_T" "$FS_RESP_T" 4

# Adversarial Monitor check: launching a SECOND host-mount FS SIP while one holds `fsMountHolder`
# MUST be rejected fail-closed!
echo ""
echo "=== 4. Test B: Adversarial controls (duplicate spawn-fs + Rogue direct ixos_io) ==="
"$CTL" --socket "$SOCK" spawn 0 "$ROGUE_FS_ADDR"

for _ in $(seq 1 100); do
    if grep -q "SHELL_FS_OK" "$LOG" && grep -q "ROGUE_DIRECT_IO_BLOCKED" "$LOG"; then
        break
    fi
    sleep 0.1
done

# Wait until Test A's FS SIP finishes & revokes `fsMountHolder`, then verify unique holder lock!
for _ in $(seq 1 50); do
    if "$CTL" --socket "$SOCK" memstat | grep -q "free=64 private=0"; then break; fi
    sleep 0.05
done
SP_FS1="$("$CTL" --socket "$SOCK" spawn-fs 0 "$HOLD_FS_ADDR")"
echo "  first spawn-fs (after clean exit revoked old holder): $SP_FS1"
echo "$SP_FS1" | grep -q "^OK SPAWNFS "
FS1_SID="$(echo "$SP_FS1" | sed -n 's/.*sip=\([0-9]*\).*/\1/p')"
SP_FS2="$("$CTL" --socket "$SOCK" spawn-fs 0 "$HOLD_FS_ADDR" || true)"
echo "  second concurrent spawn-fs (MUST fail closed):        $SP_FS2"
echo "$SP_FS2" | grep -q "^ERR grantFsMount rejected"
"$CTL" --socket "$SOCK" kill "$FS1_SID" >/dev/null

echo ""
echo "=== 5. Test C: Per-process FS virtualization (swap Worker to unprivileged Mock FS SIP!) ==="
# Spawn the EXACT SAME worker binary wired via `spawn-bidir` to pure-Ix `IxFsSrvMod.mockFsStep`
# (0 IoCap!), passing account=2 (which `fs_worker_main` reads in `a2` as mode=2).
"$CTL" --socket "$SOCK" account 2000 16 100 >/dev/null
"$CTL" --socket "$SOCK" account 3000 16 100 >/dev/null
"$CTL" --socket "$SOCK" spawn-bidir 2 "$FS_WORKER_MOCK_ADDR" "$MOCK_FS_ADDR" "$FS_REQ_T" "$FS_RESP_T" 4 >/dev/null

for _ in $(seq 1 100); do
    if grep -q "WORKER_MOCK_OK data=from-overlay-mock-fs!" "$LOG"; then
        break
    fi
    sleep 0.1
done
for _ in $(seq 1 50); do
    if "$CTL" --socket "$SOCK" memstat | grep -q "free=64 private=0"; then break; fi
    sleep 0.05
done

echo ""
echo "=== 6. Daemon log, PS, MEMSTAT & Real Linux Host Disk Verification ==="
cat "$LOG"
PS_OUT="$("$CTL" --socket "$SOCK" ps)"
MEM_OUT="$("$CTL" --socket "$SOCK" memstat)"
echo "$PS_OUT"
echo "$MEM_OUT"

grep -q "WORKER_RO_OK ptr=0x.* sym_blocked=true traversal_blocked=true ro_enforced=true" "$LOG"
grep -q "SHELL_FS_OK cache_hit_ptr=0x.* exact_match=true" "$LOG"
grep -q "ROGUE_DIRECT_IO_BLOCKED all_eperm=true" "$LOG"
grep -q "WORKER_MOCK_OK data=from-overlay-mock-fs!" "$LOG"
echo "$MEM_OUT" | grep -q "totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0"

# Verify real Linux host files persisted cleanly on `--mount` (and no pwn.txt / renamed.txt)!
[[ "$(cat "$MNT/alice/src/hello.txt")" == "Hello from IxOS Linux FS!" ]]
[[ "$(cat "$MNT/alice/secret.txt")"    == "ALICE_PRIVATE" ]]
[[ "$(cat "$MNT/bob/secret.txt")"      == "BOB_TOP_SECRET" ]]
[[ ! -e "$MNT/alice/src/pwn.txt" ]]
[[ ! -e "$MNT/alice/src/bad_dir" ]]
[[ ! -e "$MNT/alice/renamed.txt" ]]
[[ ! -e "$MNT/rogue.txt" ]]

echo ""
echo "=== STAGE 1 LINUX FS INTERFACE, ATTENUATED DIRCAP, PAGE CACHE & OVERLAY-FS DEMO PASSED ==="
