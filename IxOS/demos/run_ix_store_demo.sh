#!/usr/bin/env bash
set -euo pipefail

# 100% Pure-Ix Typed JJ-Like `PreIxon` `IxStore` SIP Inside `ixFS` E2E Demo (`run_ix_store_demo.sh`)
#
# Usage:
#   bash IxOS/demos/run_ix_store_demo.sh
#
# ZERO C IN ANY SIP!
# Compiles 4 pure-Ix SIPs (`memFsStep`, `linuxFsStep`, `ixStoreStep`, `ixStoreDemoClientStep`)
# from `IxStoreApps.lean` via `ix` -> `ixcc-native --ixos --no-opt` -> `ixos-compile-native pack`,
# and runs live on 4-core static zero-libc `ixosd-native`:
#   1. Verifies exact α-invariant 256-bit Ixon v6 hashes for `IxStoreReq` & `IxStoreResp`.
#   2. Suite A — Zero-Syscall Pure-SIP `IxStore` running inside `MemFS` (ZERO `--mount`, ZERO `IoCap`):
#      - Dynamic `mkdir ixstore` + `mintSubdir` + `openChan` + `spawnTyped` of `ixStoreStep`;
#      - 9-stage JJ semantic VCS workflow over live typed `PreIxon` ADTs (ZERO serialization across SIPs!):
#        putDecl, α-equivalence dedup, zero-copy `PF_R` typed `PreDecl` pointer invariance (`ptr1 == ptr2`),
#        parallel non-overlapping edits + automatic descendant rebasing with stable `changeId`,
#        first-class semantic conflict + resolution, reverse dependency lookup + cascading semantic
#        rename (`helperA -> computeA`), JJ Operation Log `undo`, `materializeView` + `exportModule`;
#      - Asserts 64/64 free slabs (0 leaks).
#   3. Suite B — Persistent `IxStore` inside host-mounted `LinuxFS` (`--mount $MNT`) +
#      Direct Zero-Host-Lean Compilation of Materialized `views/default.ixp`:
#      - Verifies natural `ixFS` directory tree (`decls/*.ixp`, `commits/*.ixc`, `bookmarks/`,
#        `workspaces/`, `views/default.ixp` — zero monolithic packfile!);
#      - Feeds `$MNT/ixstore/views/default.ixp` directly into `lean-frontend-native --from-pre`
#        -> `ixcc-native --exe` -> executes the resulting static zero-libc seccomp ELF and asserts `115`!

export PATH="${HOME}/.local/share/lean-4.37.1-linux/bin:${HOME}/.local/bin:$PATH"

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
REPO_ROOT="$(cd "$ROOT/.." && pwd)"
BIN="$ROOT/.lake/build/bin"
IX="$REPO_ROOT/.lake/build/bin/ix"
CTL="$BIN/ixosctl"
FE="$BIN/lean-frontend-native"

if [[ -n "${IXOSD_BIN:-}" ]]; then
    DAEMON="$IXOSD_BIN"
elif [[ -x "$BIN/ixosd-native" ]]; then
    DAEMON="$BIN/ixosd-native"
else
    DAEMON="$BIN/ixosd"
fi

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

for tool in "$IX" "$IXCC" "$PACK" "$CTL" "$DAEMON" "$FE"; do
    if [[ ! -x "$tool" ]]; then
        echo "FAIL: missing required executable $tool" >&2
        exit 1
    fi
done

TMP="$(mktemp -d /tmp/ixos-ixstore-demo.XXXXXX)"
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

# Real α-invariant 256-bit Ixon v6 type hashes (pinned in `IxOS.Abi`)
FS_REQ_T="1cfa2f781a7bf19205370d8303a0c0794306d6294b9cc4ee8e58e2b487d65935"
FS_RESP_T="46155eca05af60ed123f23ddddcd2762abcf0decfb826702b028a62dbfc42cf4"
IXSTORE_REQ_T="ffd05bbf29d658008b62b2facb14fc02c5f777ea9017d70187ce06079ed21c4f"
IXSTORE_RESP_T="81f12e55d26539de4d9238f01b52916df40d95efa2a60ea2b95433e25daad0d6"

# Well-known entrypoint addresses (matching `IxOS.Abi`)
LINUX_FS_ADDR="000000000000f500000000000000000000000000000000000000000000000001"
MEM_FS_ADDR="000000000000f500000000000000000000000000000000000000000000000008"
IXSTORE_ADDR="000000000000f50000000000000000000000000000000000000000000000000c"
IXSTORE_CLI_ADDR="000000000000f50000000000000000000000000000000000000000000000000d"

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

BASE_LP="$(cd "$REPO_ROOT" && lake env printenv LEAN_PATH)"
IXOS_LP="$(cd "$ROOT" && lake env printenv LEAN_PATH)"
MERGED_LP="${IXOS_LP}:${BASE_LP}"

echo "=== 1. Verify α-invariant 256-bit Ixon v6 hashes for IxStoreReq & IxStoreResp ==="
LEAN_PATH="$MERGED_LP" "$IX" compile --no-build --consts IxOS.IxStoreCore.IxStoreReq --no-equations \
    --out "$TMP/ty_ixsreq.ixe" --report "$TMP/ty_ixsreq.json" "$ROOT/demos/IxStoreApps.lean" >/dev/null
LEAN_PATH="$MERGED_LP" "$IX" compile --no-build --consts IxOS.IxStoreCore.IxStoreResp --no-equations \
    --out "$TMP/ty_ixsresp.ixe" --report "$TMP/ty_ixsresp.json" "$ROOT/demos/IxStoreApps.lean" >/dev/null

GOT_REQ="$(extract_root_hex "$TMP/ty_ixsreq.json")"
GOT_RESP="$(extract_root_hex "$TMP/ty_ixsresp.json")"
echo "  IxStoreReq  = $GOT_REQ"
echo "  IxStoreResp = $GOT_RESP"
[[ "$GOT_REQ" == "$IXSTORE_REQ_T" ]]   || { echo "FAIL: IxStoreReq hash mismatch!" >&2; exit 1; }
[[ "$GOT_RESP" == "$IXSTORE_RESP_T" ]] || { echo "FAIL: IxStoreResp hash mismatch!" >&2; exit 1; }

echo ""
echo "=== 2. Parallel Compile: 100% Pure-Ix MemFS, LinuxFS, IxStore & E2E Client (ZERO C!) ==="
LEAN_PATH="$MERGED_LP" "$IX" compile --no-build \
    --consts IxStoreMod.memFsStep,IxStoreMod.linuxFsStep,IxStoreMod.ixStoreStep,IxStoreMod.ixStoreDemoClientStep \
    --equations --out "$TMP/ix_store_all.ixe" "$ROOT/demos/IxStoreApps.lean" >/dev/null

PIDS=()
( "$IXCC" compile --ixos --no-opt --replay-only "$TMP/ix_store_all.ixe" --root IxStoreMod.memFsStep            -o "$TMP/ix_mem_fs.o"     >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --no-opt --replay-only "$TMP/ix_store_all.ixe" --root IxStoreMod.linuxFsStep          -o "$TMP/ix_linux_fs.o"   >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --no-opt --replay-only "$TMP/ix_store_all.ixe" --root IxStoreMod.ixStoreStep          -o "$TMP/ix_store.o"      >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --no-opt --replay-only "$TMP/ix_store_all.ixe" --root IxStoreMod.ixStoreDemoClientStep -o "$TMP/ix_store_cli.o" >/dev/null ) & PIDS+=($!)
wait_all "${PIDS[@]}"

"$PACK" pack "$TMP/ix_mem_fs.o" -o "$TMP/ix_mem_fs.ixsip" --init cx_init \
    --entry "cx_IxStoreMod_memFsStep.placed=$MEM_FS_ADDR:actor" >/dev/null
"$PACK" pack "$TMP/ix_linux_fs.o" -o "$TMP/ix_linux_fs.ixsip" --init cx_init \
    --entry "cx_IxStoreMod_linuxFsStep.placed=$LINUX_FS_ADDR:actor" >/dev/null
"$PACK" pack "$TMP/ix_store.o" -o "$TMP/ix_store.ixsip" --init cx_init \
    --entry "cx_IxStoreMod_ixStoreStep.placed=$IXSTORE_ADDR:actor" \
    --param "chan-recv:$IXSTORE_REQ_T" --param "chan-send:$IXSTORE_RESP_T" \
    --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" >/dev/null
"$PACK" pack "$TMP/ix_store_cli.o" -o "$TMP/ix_store_cli.ixsip" --init cx_init \
    --entry "cx_IxStoreMod_ixStoreDemoClientStep.placed=$IXSTORE_CLI_ADDR:actor" >/dev/null

echo "Packed 4 pure-Ix .ixsip images (ZERO C):"
ls -lh "$TMP"/*.ixsip

echo ""
echo "=== 3. Start 4-core $(basename "$DAEMON") (--mount $MNT) & Load Pure-Ix SIPs ==="
"$DAEMON" --cores 4 --slabs 64 --mount "$MNT" --socket "$SOCK" --dev-allow-unsigned > >(tee "$LOG") 2>&1 &
DAEMON_PID=$!
for _ in $(seq 1 50); do [[ -S "$SOCK" ]] && break; sleep 0.05; done
[[ -S "$SOCK" ]] || { echo "FAIL: daemon socket not created" >&2; exit 1; }

"$CTL" --socket "$SOCK" account 1000 56 100 >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/ix_mem_fs.ixsip"    >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/ix_linux_fs.ixsip"  >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/ix_store.ixsip"     >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/ix_store_cli.ixsip" >/dev/null

wait_idle() {
    for _ in $(seq 1 200); do
        if ! "$CTL" --socket "$SOCK" ps 2>/dev/null | grep -Eq 'running|runnable|blocked'; then
            return 0
        fi
        sleep 0.1
    done
    return 1
}

echo ""
echo "=== 4. Suite A: Zero-Syscall Pure-SIP IxStore Inside In-Memory MemFS (ZERO IoCap!) ==="
"$CTL" --socket "$SOCK" spawn-bidir 0 \
    "$IXSTORE_CLI_ADDR" "$MEM_FS_ADDR" "$FS_REQ_T" "$FS_RESP_T" 4
wait_idle

MEM_A="$("$CTL" --socket "$SOCK" memstat)"
echo "  After Suite A (MemFS): $MEM_A"
[[ "$MEM_A" == *"OK MEMSTAT totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0"* ]] \
    || { echo "FAIL: slab leak after Suite A: $MEM_A" >&2; exit 1; }

echo ""
echo "=== 5. Suite B: Persistent IxStore Inside Host-Mounted LinuxFS (--mount $MNT) ==="
"$CTL" --socket "$SOCK" spawn-fs-bidir 0 \
    "$IXSTORE_CLI_ADDR" "$LINUX_FS_ADDR" "$FS_REQ_T" "$FS_RESP_T" 4
wait_idle

MEM_B="$("$CTL" --socket "$SOCK" memstat)"
echo "  After Suite B (LinuxFS): $MEM_B"
[[ "$MEM_B" == *"OK MEMSTAT totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0"* ]] \
    || { echo "FAIL: slab leak after Suite B: $MEM_B" >&2; exit 1; }

"$CTL" --socket "$SOCK" shutdown
wait "$DAEMON_PID"
DAEMON_PID=""

if grep -Eq "actor-log tag=999" "$LOG"; then
    echo "FAIL: IxStore client reported an assertion failure!" >&2
    grep -E "actor-log tag=999" "$LOG" >&2
    exit 1
fi

for expected in \
    "actor-log tag=901 v0=4 v1=1" \
    "actor-log tag=902 v0=1 v1=0" \
    "actor-log tag=903 v0=1 v1=1" \
    "actor-log tag=904 v0=1 v1=0" \
    "actor-log tag=905 v0=1 v1=0" \
    "actor-log tag=906 v0=2 v1=1" \
    "actor-log tag=907 v0=1 v1=1" \
    "actor-log tag=908 v0=5 v1=1" \
    "actor-log tag=900 v0=1 v1=9"; do
    CNT="$(grep -Fc "$expected" "$LOG" || true)"
    if [[ "$CNT" -lt 2 ]]; then
        echo "FAIL: expected '$expected' at least twice (MemFS + LinuxFS), got $CNT" >&2
        exit 1
    fi
done
echo "  PASS all 9 JJ semantic VCS assertions on BOTH MemFS AND LinuxFS (0 slab leaks!)"

echo ""
echo "=== 6. Verify Natural ixFS Store Tree & Zero-Host-Lean Compilation of views/default.ixp ==="
for sub in decls commits bookmarks workspaces views; do
    [[ -d "$MNT/ixstore/$sub" ]] || { echo "FAIL: missing natural ixFS directory $MNT/ixstore/$sub" >&2; exit 1; }
done
DECL_COUNT="$(find "$MNT/ixstore/decls" -maxdepth 1 -name '*.ixp' | wc -l)"
COMMIT_COUNT="$(find "$MNT/ixstore/commits" -maxdepth 1 -name '*.ixc' | wc -l)"
[[ "$DECL_COUNT" -ge 7 ]]   || { echo "FAIL: expected >= 7 persisted decls/*.ixp, got $DECL_COUNT" >&2; exit 1; }
[[ "$COMMIT_COUNT" -ge 8 ]] || { echo "FAIL: expected >= 8 persisted commits/*.ixc, got $COMMIT_COUNT" >&2; exit 1; }
[[ -f "$MNT/ixstore/bookmarks/main" && -f "$MNT/ixstore/bookmarks/feat-b" ]] \
    || { echo "FAIL: missing persisted bookmarks (main / feat-b)" >&2; exit 1; }
[[ -f "$MNT/ixstore/workspaces/default" && -f "$MNT/ixstore/views/default.ixp" ]] \
    || { echo "FAIL: missing persisted workspace pointer or views/default.ixp" >&2; exit 1; }
echo "  PASS natural ixFS store tree: ${DECL_COUNT} decls/*.ixp, ${COMMIT_COUNT} commits/*.ixc, bookmarks/{main,feat-b}, workspaces/default, views/default.ixp ($(stat -c%s "$MNT/ixstore/views/default.ixp")B)"

# Compile the materialized PreIxon workspace directly with ZERO host Lean!
unset LEAN_PATH || true
unset LAKE_HOME || true
"$FE" "$MNT/ixstore/views/default.ixp" --from-pre --main entry --stats -o "$TMP/store_ws.ixe"
"$IXCC" compile "$TMP/store_ws.ixe" --root entry --stats --exe "$TMP/store_ws.elf"
OUT_VAL="$("$TMP/store_ws.elf")"
if [[ "$OUT_VAL" != "115" ]]; then
    echo "FAIL: expected compiled IxStore workspace ELF output '115', got '$OUT_VAL'" >&2
    exit 1
fi
echo "  PASS zero-host-Lean compilation of ixFS-materialized views/default.ixp -> static ELF printed: $OUT_VAL"

echo ""
echo "=== 100% PURE-IX JJ-LIKE PREIXON IXSTORE SIP (MEMFS + LINUXFS + ZERO-LEAN ELF) DEMO PASSED! ==="
