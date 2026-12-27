#!/usr/bin/env bash
set -euo pipefail

# 100% Pure-Ix Filesystem SIP Suite Live E2E Demo (`run_pure_sip_fs_demo.sh`)
#
# Usage:
#   bash IxOS/demos/run_pure_sip_fs_demo.sh                   # defaults to ixosd (or IXOSD_BIN)
#   IXOSD_BIN=IxOS/.lake/build/bin/ixosd-native bash IxOS/demos/run_pure_sip_fs_demo.sh
#
# ZERO C IN ANY FS, STORE, OR CLIENT SIP!
# Compiles pure-Ix actors from `IxFsServerApps.lean` via `ix` -> `ixcc --ixos --replay-only` ->
# `ixos-compile pack` and verifies live on 4-core `ixosd` / `ixosd-native`:
#   1. Real α-invariant 256-bit Ixon v5 hash pins for `StoreReq` & `StoreResp`.
#   2. Test A — Full Writable Zero-Syscall Pure-SIP In-Memory VFS (`memFsStep` + `memFsDemoClientStep`):
#      - ZERO `IoCap` / ZERO `--mount`!
#      - Exercises mkdir, atomic CoW write, stat, rename, unlink, deterministic sorted readdir,
#        hardware zero-copy `PF_R` page-cache sharing (`ptr1 == ptr2` on root AND `ptr3 == ptr1`
#        across parent & attenuated RO child `DirCap`!), and 6/6 adversarial rejections (`EACCES`).
#   3. Test B — §2.7 BLAKE3 Content-Addressed `StoreCap` & Typed-Object `PF_R` Persistence
#      (`storeDemoClientStep` + dynamic `objectStoreStep` + 100% pure-Ix `linuxFsStep` over `--mount`):
#      - Dynamic `mintSubdir` + `openChan` + `spawnTyped` of `objectStoreStep`;
#      - `putBlob` encodes canonical `IXOB` envelope, hashes via pure-Ix BLAKE3-256, persists
#        atomically (CoW) to `<hex64>.ixob` on `--mount`, and warm-caches `PF_R`;
#      - Repeat `getBlob` hits warm `PF_R` cache with IDENTICAL physical slab pointer (`ptr1 == ptr2`);
#      - Schema mismatch (`demoTypeB`) fails closed with `errTypeMismatch (71)`;
#      - `evictCache` drops warm `PF_R` arenas; next `getBlob` cold-reads from disk & re-verifies BLAKE3;
#      - LIVE 1-bit disk corruption on `<hex64>.ixob` + `evictCache` -> `getBlob` catches tampering
#        fail-closed with `errCorrupt (74)`;
#      - Clean shutdown with 64/64 slabs reclaimed (`free=64 private=0 frozen=0 inTransit=0 arenas=0`).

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

TMP="$(mktemp -d /tmp/ixos-pure-sip-fs.XXXXXX)"
SOCK="$TMP/ixosd.sock"
MNT="$TMP/host_mount"
LOG="$TMP/daemon.log"
DAEMON_PID=""

cleanup() {
    if [[ -n "$DAEMON_PID" ]] && kill -0 "$DAEMON_PID" 2>/dev/null; then
        "$CTL" --socket "$SOCK" shutdown >/dev/null 2>&1 || kill "$DAEMON_PID" 2>/dev/null || true
        wait "$DAEMON_PID" 2>/dev/null || true
    fi
    rm -rf "$TMP"
}
trap cleanup EXIT

mkdir -p "$MNT"

# Real α-invariant 256-bit Ixon v5 type hashes (matching `IxOS.Abi` & `ixos_fs_abi.h`)
FS_REQ_T="1cfa2f781a7bf19205370d8303a0c0794306d6294b9cc4ee8e58e2b487d65935"
FS_RESP_T="46155eca05af60ed123f23ddddcd2762abcf0decfb826702b028a62dbfc42cf4"
STORE_REQ_T="dc39e0be1c95e421346fad0773c5f65330a23184f2e3c8dc5d1868f697d0bc97"
STORE_RESP_T="17d4e4d54f073d68f446eec2685c1f753af9d887fe0c1cb9893c526ab884b66e"

# Well-known entrypoint addresses (matching `IxOS.Abi`)
LINUX_FS_ADDR="000000000000f500000000000000000000000000000000000000000000000001"
MEM_FS_ADDR="000000000000f500000000000000000000000000000000000000000000000008"
OBJ_STORE_ADDR="000000000000f500000000000000000000000000000000000000000000000009"
STORE_CLIENT_ADDR="000000000000f50000000000000000000000000000000000000000000000000a"
MEM_CLIENT_ADDR="000000000000f50000000000000000000000000000000000000000000000000b"

extract_root_hex() {
    tr -d '\n\r ' < "$1" | sed -n 's/.*"root":"\([0-9a-f]\{64\}\)[0-9a-f]*".*/\1/p' | head -n 1
}

wait_all() {
    local rc=0
    for p in "$@"; do
        wait "$p" || rc=1
    done
    return "$rc"
}

echo "=== 1. Verify α-invariant 256-bit Ixon v5 hashes for StoreReq & StoreResp ==="
lake -d "$ROOT" env "$IX" compile --no-build --consts IxOS.Abi.StoreReq --no-equations \
    --out "$TMP/ty_sreq.ixe" --report "$TMP/ty_sreq.json" "$ROOT/demos/IxFsServerApps.lean" >/dev/null
lake -d "$ROOT" env "$IX" compile --no-build --consts IxOS.Abi.StoreResp --no-equations \
    --out "$TMP/ty_sresp.ixe" --report "$TMP/ty_sresp.json" "$ROOT/demos/IxFsServerApps.lean" >/dev/null

GOT_SREQ="$(extract_root_hex "$TMP/ty_sreq.json")"
GOT_SRESP="$(extract_root_hex "$TMP/ty_sresp.json")"
echo "  StoreReq  = $GOT_SREQ"
echo "  StoreResp = $GOT_SRESP"
[[ "$GOT_SREQ" == "$STORE_REQ_T" ]]   || { echo "FAIL: StoreReq hash mismatch!" >&2; exit 1; }
[[ "$GOT_SRESP" == "$STORE_RESP_T" ]] || { echo "FAIL: StoreResp hash mismatch!" >&2; exit 1; }

echo ""
echo "=== 2. Parallel Compile: 100% Pure-Ix LinuxFS, MemFS, ObjectStore & Clients (ZERO C!) ==="
lake -d "$ROOT" env "$IX" compile --no-build \
    --consts IxFsSrvMod.linuxFsStep,IxFsSrvMod.memFsStep,IxFsSrvMod.objectStoreStep,IxFsSrvMod.storeDemoClientStep,IxFsSrvMod.memFsDemoClientStep \
    --equations --out "$TMP/ix_pure_fs.ixe" "$ROOT/demos/IxFsServerApps.lean" >/dev/null

PIDS=()
( "$IXCC" compile --ixos --replay-only "$TMP/ix_pure_fs.ixe" --root IxFsSrvMod.linuxFsStep        -o "$TMP/ix_linux_fs.o"     >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ix_pure_fs.ixe" --root IxFsSrvMod.memFsStep          -o "$TMP/ix_mem_fs.o"       >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ix_pure_fs.ixe" --root IxFsSrvMod.objectStoreStep    -o "$TMP/ix_obj_store.o"    >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ix_pure_fs.ixe" --root IxFsSrvMod.storeDemoClientStep -o "$TMP/ix_store_cli.o"   >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ix_pure_fs.ixe" --root IxFsSrvMod.memFsDemoClientStep -o "$TMP/ix_mem_cli.o"     >/dev/null ) & PIDS+=($!)
wait_all "${PIDS[@]}"

"$PACK" pack "$TMP/ix_linux_fs.o" -o "$TMP/ix_linux_fs.ixsip" --init cx_init \
    --entry "cx_IxFsSrvMod_linuxFsStep.placed=$LINUX_FS_ADDR:actor" >/dev/null
"$PACK" pack "$TMP/ix_mem_fs.o" -o "$TMP/ix_mem_fs.ixsip" --init cx_init \
    --entry "cx_IxFsSrvMod_memFsStep.placed=$MEM_FS_ADDR:actor" >/dev/null
"$PACK" pack "$TMP/ix_obj_store.o" -o "$TMP/ix_obj_store.ixsip" --init cx_init \
    --entry "cx_IxFsSrvMod_objectStoreStep.placed=$OBJ_STORE_ADDR:actor" \
    --param "chan-recv:$STORE_REQ_T" --param "chan-send:$STORE_RESP_T" \
    --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" >/dev/null
"$PACK" pack "$TMP/ix_store_cli.o" -o "$TMP/ix_store_cli.ixsip" --init cx_init \
    --entry "cx_IxFsSrvMod_storeDemoClientStep.placed=$STORE_CLIENT_ADDR:actor" >/dev/null
"$PACK" pack "$TMP/ix_mem_cli.o" -o "$TMP/ix_mem_cli.ixsip" --init cx_init \
    --entry "cx_IxFsSrvMod_memFsDemoClientStep.placed=$MEM_CLIENT_ADDR:actor" >/dev/null

echo "Packed 5 pure-Ix .ixsip images (ZERO C):"
ls -lh "$TMP"/*.ixsip

echo ""
echo "=== 3. Start 4-core $(basename "$DAEMON") (--mount $MNT) & Load Pure-Ix FS/Store SIPs ==="
"$DAEMON" --cores 4 --slabs 64 --mount "$MNT" --socket "$SOCK" --dev-allow-unsigned > >(tee "$LOG") 2>&1 &
DAEMON_PID=$!
for _ in $(seq 1 50); do [[ -S "$SOCK" ]] && break; sleep 0.05; done
[[ -S "$SOCK" ]] || { echo "FAIL: daemon socket not created" >&2; exit 1; }

"$CTL" --socket "$SOCK" account 1000 56 100 >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/ix_linux_fs.ixsip"  >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/ix_mem_fs.ixsip"    >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/ix_obj_store.ixsip" >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/ix_store_cli.ixsip" >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/ix_mem_cli.ixsip"   >/dev/null

wait_idle() {
    for _ in $(seq 1 150); do
        if ! "$CTL" --socket "$SOCK" ps 2>/dev/null | grep -Eq 'running|runnable|blocked'; then
            return 0
        fi
        sleep 0.1
    done
    return 1
}

echo ""
echo "=== 4. Test A: Zero-Syscall Pure-SIP Writable MemFS + Attenuated DirCap + PF_R Page Cache ==="
"$CTL" --socket "$SOCK" spawn-bidir 0 \
    "$MEM_CLIENT_ADDR" "$MEM_FS_ADDR" "$FS_REQ_T" "$FS_RESP_T" 4
wait_idle

MEM_A="$("$CTL" --socket "$SOCK" memstat)"
echo "  After Test A: $MEM_A"
[[ "$MEM_A" == *"OK MEMSTAT totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0"* ]] \
    || { echo "FAIL: slab leak after Test A: $MEM_A" >&2; exit 1; }

echo ""
echo "=== 5. Test B: §2.7 BLAKE3 StoreCap + Typed-Object PF_R Cache + Disk Bit-Flip Detection ==="
"$CTL" --socket "$SOCK" spawn-fs-bidir 0 \
    "$STORE_CLIENT_ADDR" "$LINUX_FS_ADDR" "$FS_REQ_T" "$FS_RESP_T" 4
wait_idle

echo ""
echo "=== 6. Final PS, MEMSTAT, Disk Artifact & Assertion Checks ==="
"$CTL" --socket "$SOCK" ps
MEM_B="$("$CTL" --socket "$SOCK" memstat)"
echo "$MEM_B"
[[ "$MEM_B" == *"OK MEMSTAT totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0"* ]] \
    || { echo "FAIL: slab leak after Test B: $MEM_B" >&2; exit 1; }

"$CTL" --socket "$SOCK" shutdown
wait "$DAEMON_PID"
DAEMON_PID=""

if grep -Eq "actor-log tag=(799|899)" "$LOG"; then
    echo "FAIL: Pure-Ix FS/Store client reported an assertion failure!" >&2
    grep -E "actor-log tag=(799|899)" "$LOG" >&2
    exit 1
fi

for expected in \
    "actor-log tag=701 v0=28 v1=1" \
    "actor-log tag=702 v0=1 v1=28" \
    "actor-log tag=703 v0=6 v1=0" \
    "actor-log tag=801 v0=24" \
    "actor-log tag=802 v0=1 v1=24" \
    "actor-log tag=803 v0=71 v1=0" \
    "actor-log tag=804 v0=1 v1=24" \
    "actor-log tag=805 v0=74 v1=0" \
    "actor-log tag=800 v0=1 v1=5"; do
    if ! grep -Fq "$expected" "$LOG"; then
        echo "FAIL: missing expected output: $expected" >&2
        exit 1
    fi
done

# Verify real content-addressed `<hex64>.ixob` file exists on `--mount` with exact 68B size (44B header + 24B payload)!
IXOB_FILES=("$MNT"/*.ixob)
[[ -f "${IXOB_FILES[0]}" ]] || { echo "FAIL: missing persisted .ixob file on $MNT!" >&2; exit 1; }
IXOB_SZ="$(stat -c%s "${IXOB_FILES[0]}")"
echo "Verified persisted content-addressed blob: $(basename "${IXOB_FILES[0]}") (${IXOB_SZ} bytes)"
[[ "$IXOB_SZ" -eq 68 ]] || { echo "FAIL: expected 68B IXOB envelope, got $IXOB_SZ!" >&2; exit 1; }

echo ""
echo "=== 100% PURE-IX SIP FS (MEMFS + LINUXFS + §2.7 BLAKE3 STORECAP) DEMO PASSED ==="
