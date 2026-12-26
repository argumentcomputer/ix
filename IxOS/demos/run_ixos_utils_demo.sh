#!/usr/bin/env bash
set -euo pipefail

# 100% Pure-Ix Shell Utilities End-to-End Verification Demo (`run_ixos_utils_demo.sh`)
#
# Compiles ALL 13 pure-Ix shell utilities (`IxUtilApps.lean` -> `ix` -> `ixcc --ixos --replay-only`
# -> 13 individual `.ixsip` packages in Store, ZERO C in any utility!), checks `nm -u` on every
# object file (only `ixos_slab_alloc` and `ixos_yield`), and runs a live 4-core `ixosd`
# walkthrough through the 100% pure-Ix Capability Shell exercising every utility, multi-stage
# concurrent pipelines (up to 5 stages), zero-copy `tee` fan-out, real disk verification,
# fail-closed RO/EINVAL/lock checks, and strict 0-leak `memstat`.

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
REPO_ROOT="$(cd "$ROOT/.." && pwd)"
BIN="$ROOT/.lake/build/bin"
IX="$REPO_ROOT/.lake/build/bin/ix"
IXCC="$REPO_ROOT/IxCC/.lake/build/bin/ixcc"
PACK="$BIN/ixos-compile"
DAEMON="${IXOSD_BIN:-$BIN/ixosd}"
CTL="$BIN/ixosctl"

if [[ ! -x "$IX" || ! -x "$IXCC" ]]; then
    echo "error: build ix and ixcc first (lake build ix && lake -d IxCC build ixcc)" >&2
    exit 1
fi

TMP="$(mktemp -d /tmp/ixos-utils-demo.XXXXXX)"
SOCK="$TMP/ixosd.sock"
MNT="$TMP/host_mount"
STORE="$TMP/store"
DAEMON_LOG="$TMP/daemon.log"
DAEMON_PID=""

cleanup() {
    if [[ -n "$DAEMON_PID" ]] && kill -0 "$DAEMON_PID" 2>/dev/null; then
        "$CTL" --socket "$SOCK" shutdown >/dev/null 2>&1 || kill "$DAEMON_PID" 2>/dev/null || true
        wait "$DAEMON_PID" 2>/dev/null || true
    fi
    rm -rf "$TMP"
}
trap cleanup EXIT

mkdir -p "$MNT" "$STORE"

CFLAGS="-O2 -ffreestanding -fno-builtin -fno-stack-protector -mno-red-zone \
  -fno-asynchronous-unwind-tables -fno-optimize-sibling-calls -fno-jump-tables -fPIE \
  -Wall -Wextra -I$ROOT/tender"

# Real α-invariant 256-bit Ixon v5 type hashes (matching `IxOS.Abi` & `ixos_fs_abi.h`)
FS_REQ_T="0f22d48242134e756cd13da950e3dd121464c03bff1d9573bf884d990321a644"
FS_RESP_T="cf4df866a540dd59515d77fa53174b505d133c0dd60d5a052e2e609b9e5bcd45"
STREAM_T="eab94a63694bc85d240ece19ee722e0605ab8620a55a0536eaa18a70c5ae3c70"
STREAM_CFG_T="c07b29da2364d64b5ecd7cf91edff62f6d6e68ea5d6ba0b7301ba7d88f5b8879"
CAT_REQ_T="5657dd6fde7f875d5259f17ceedb842db3ad60a7f16f6351bc55038b6aa5c7bd"
CAT_RESP_T="480cc6ce109e29bad8badf628cea734700283816636ae686896b0fc64a9cc5c6"
NAT_T="000000000000f503000000000000000000000000000000000000000000000003"

FS_SRV_ADDR="000000000000f500000000000000000000000000000000000000000000000001"
MOCK_FS_ADDR="000000000000f500000000000000000000000000000000000000000000000003"
SHELL_ADDR="4444444444444444444444444444444444444444444444444444444444440001"
CATALOG_ADDR="4444444444444444444444444444444444444444444444444444444444440002"

IX_SRC_HELLO_ADDR="000000000000a601000000000000000000000000000000000000000000000001"
IX_SRC_BIG_ADDR="000000000000a601000000000000000000000000000000000000000000000002"
IX_UPPER_ADDR="000000000000a601000000000000000000000000000000000000000000000003"
IX_PASS_ADDR="000000000000a601000000000000000000000000000000000000000000000004"
IX_WC_ADDR="000000000000a601000000000000000000000000000000000000000000000005"
IX_SAVE_ADDR="000000000000a601000000000000000000000000000000000000000000000006"
IX_CAT_ADDR="000000000000a601000000000000000000000000000000000000000000000007"
IX_GREP_ADDR="000000000000a601000000000000000000000000000000000000000000000008"
IX_SAVETO_ADDR="000000000000a601000000000000000000000000000000000000000000000009"
IX_TEE_ADDR="000000000000a60100000000000000000000000000000000000000000000000a"

IX_PRINT_ADDR="000000000000a701000000000000000000000000000000000000000000000001"
IX_NL_ADDR="000000000000a701000000000000000000000000000000000000000000000002"
IX_HEAD_ADDR="000000000000a701000000000000000000000000000000000000000000000003"
IX_TAIL_ADDR="000000000000a701000000000000000000000000000000000000000000000004"
IX_LINES_ADDR="000000000000a701000000000000000000000000000000000000000000000005"
IX_GREPN_ADDR="000000000000a701000000000000000000000000000000000000000000000006"
IX_GREPV_ADDR="000000000000a701000000000000000000000000000000000000000000000007"
IX_LOWER_ADDR="000000000000a701000000000000000000000000000000000000000000000008"
IX_REPLACE_ADDR="000000000000a701000000000000000000000000000000000000000000000009"
IX_CUT_ADDR="000000000000a70100000000000000000000000000000000000000000000000a"
IX_UNIQ_ADDR="000000000000a70100000000000000000000000000000000000000000000000b"
IX_CKSUM_ADDR="000000000000a70100000000000000000000000000000000000000000000000c"
IX_TREE_ADDR="000000000000a70100000000000000000000000000000000000000000000000d"

wait_all() {
    local rc=0
    for p in "$@"; do
        wait "$p" || rc=1
    done
    return "$rc"
}

echo "=== 1. Parallel Compile: Pure-Ix Shell, Catalog, Streams & ALL 13 Pure-Ix Utilities ==="
PIDS=()
( lake -d "$ROOT" env "$IX" compile --no-build \
    --consts IxStreamMod.srcHelloStep,IxStreamMod.srcBigStep,IxStreamMod.upperStep,IxStreamMod.passStep,IxStreamMod.wcStep,IxStreamMod.saveStep,IxStreamMod.catStep,IxStreamMod.grepStep,IxStreamMod.saveDynStep,IxStreamMod.teeStep \
    --equations --out "$TMP/ix_streams.ixe" "$ROOT/demos/IxStreamApps.lean" >/dev/null ) & PIDS+=($!)
( lake -d "$ROOT" env "$IX" compile --no-build \
    --consts IxShellMod.ixCatalogStep,IxShellMod.ixShellStep \
    --equations --out "$TMP/ix_shell.ixe" "$ROOT/demos/IxShellApps.lean" >/dev/null ) & PIDS+=($!)
( lake -d "$ROOT" env "$IX" compile --no-build \
    --consts IxUtilMod.printStep,IxUtilMod.nlStep,IxUtilMod.headStep,IxUtilMod.tailStep,IxUtilMod.linesStep,IxUtilMod.grepnStep,IxUtilMod.grepvStep,IxUtilMod.lowerStep,IxUtilMod.replaceStep,IxUtilMod.cutStep,IxUtilMod.uniqStep,IxUtilMod.cksumStep,IxUtilMod.treeStep \
    --equations --out "$TMP/ix_utils.ixe" "$ROOT/demos/IxUtilApps.lean" >/dev/null ) & PIDS+=($!)
( cc -c $CFLAGS "$ROOT/demos/linux_fs_sip.c"       -o "$TMP/linux_fs.o" ) & PIDS+=($!)
( cc -c $CFLAGS "$ROOT/demos/linux_fs_demo_sips.c" -o "$TMP/mock_fs.o" ) & PIDS+=($!)
wait_all "${PIDS[@]}"

PIDS=()
( "$IXCC" compile --ixos --replay-only "$TMP/ix_streams.ixe" \
    --root IxStreamMod.srcHelloStep --root IxStreamMod.srcBigStep \
    --root IxStreamMod.upperStep    --root IxStreamMod.passStep \
    --root IxStreamMod.wcStep       --root IxStreamMod.saveStep \
    --root IxStreamMod.catStep      --root IxStreamMod.grepStep \
    --root IxStreamMod.saveDynStep  --root IxStreamMod.teeStep \
    -o "$TMP/ix_streams.o" >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ix_shell.ixe" --root IxShellMod.ixCatalogStep -o "$TMP/ix_catalog.o" >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ix_shell.ixe" --root IxShellMod.ixShellStep   -o "$TMP/ix_shell.o"   >/dev/null ) & PIDS+=($!)
for u in print nl head tail lines grepn grepv lower replace cut uniq cksum tree; do
    ( "$IXCC" compile --ixos --replay-only "$TMP/ix_utils.ixe" \
        --root "IxUtilMod.${u}Step" -o "$TMP/ix_${u}.o" >/dev/null ) & PIDS+=($!)
done
wait_all "${PIDS[@]}"

echo "=== 2. Verify Zero-NatLib / Zero-Libc Symbols & Pack All 13 Utility .ixsip Packages ==="
for u in print nl head tail lines grepn grepv lower replace cut uniq cksum tree; do
    UNDEFS="$(nm -u "$TMP/ix_${u}.o" | awk '{print $NF}' | sort | tr '\n' ' ')"
    if [[ "$UNDEFS" != "ixos_slab_alloc ixos_yield " ]]; then
        echo "FAIL: unexpected undefined symbols in ix_${u}.o: $UNDEFS" >&2
        exit 1
    fi
done

"$PACK" pack "$TMP/ix_streams.o" -o "$STORE/ix_streams.ixsip" --init cx_init \
    --entry "cx_IxStreamMod_srcHelloStep.placed=$IX_SRC_HELLO_ADDR:actor" \
      --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "chan-send:$STREAM_T" --param "chan-send:$NAT_T" --ret "$NAT_T" \
    --entry "cx_IxStreamMod_srcBigStep.placed=$IX_SRC_BIG_ADDR:actor" \
      --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "chan-send:$STREAM_T" --param "chan-send:$NAT_T" --ret "$NAT_T" \
    --entry "cx_IxStreamMod_upperStep.placed=$IX_UPPER_ADDR:actor" \
      --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "chan-send:$NAT_T" --ret "$NAT_T" \
    --entry "cx_IxStreamMod_passStep.placed=$IX_PASS_ADDR:actor" \
      --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "chan-send:$NAT_T" --ret "$NAT_T" \
    --entry "cx_IxStreamMod_wcStep.placed=$IX_WC_ADDR:actor" \
      --param "chan-recv:$STREAM_T" --param "chan-send:$NAT_T" --ret "$NAT_T" \
    --entry "cx_IxStreamMod_saveStep.placed=$IX_SAVE_ADDR:actor" \
      --param "chan-recv:$STREAM_T" --param "chan-recv:$FS_RESP_T" --param "chan-send:$FS_REQ_T" --param "chan-send:$NAT_T" --ret "$NAT_T" \
    --entry "cx_IxStreamMod_catStep.placed=$IX_CAT_ADDR:actor" \
      --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" \
    --entry "cx_IxStreamMod_grepStep.placed=$IX_GREP_ADDR:actor" \
      --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" \
    --entry "cx_IxStreamMod_saveDynStep.placed=$IX_SAVETO_ADDR:actor" \
      --param "chan-recv:$STREAM_T" --param "chan-recv:$FS_RESP_T" --param "chan-send:$FS_REQ_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" \
    --entry "cx_IxStreamMod_teeStep.placed=$IX_TEE_ADDR:actor" \
      --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "chan-send:$STREAM_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null

# Pack all 13 pure-Ix utility SIPs individually into Store for lazy on-demand loading!
"$PACK" pack "$TMP/ix_print.o"   -o "$STORE/ix_print.ixsip"   --init cx_init \
    --entry "cx_IxUtilMod_printStep.placed=$IX_PRINT_ADDR:actor" \
    --param "chan-recv:$STREAM_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_nl.o"      -o "$STORE/ix_nl.ixsip"      --init cx_init \
    --entry "cx_IxUtilMod_nlStep.placed=$IX_NL_ADDR:actor" \
    --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_head.o"    -o "$STORE/ix_head.ixsip"    --init cx_init \
    --entry "cx_IxUtilMod_headStep.placed=$IX_HEAD_ADDR:actor" \
    --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_tail.o"    -o "$STORE/ix_tail.ixsip"    --init cx_init \
    --entry "cx_IxUtilMod_tailStep.placed=$IX_TAIL_ADDR:actor" \
    --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_lines.o"   -o "$STORE/ix_lines.ixsip"   --init cx_init \
    --entry "cx_IxUtilMod_linesStep.placed=$IX_LINES_ADDR:actor" \
    --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_grepn.o"   -o "$STORE/ix_grepn.ixsip"   --init cx_init \
    --entry "cx_IxUtilMod_grepnStep.placed=$IX_GREPN_ADDR:actor" \
    --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_grepv.o"   -o "$STORE/ix_grepv.ixsip"   --init cx_init \
    --entry "cx_IxUtilMod_grepvStep.placed=$IX_GREPV_ADDR:actor" \
    --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_lower.o"   -o "$STORE/ix_lower.ixsip"   --init cx_init \
    --entry "cx_IxUtilMod_lowerStep.placed=$IX_LOWER_ADDR:actor" \
    --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_replace.o" -o "$STORE/ix_replace.ixsip" --init cx_init \
    --entry "cx_IxUtilMod_replaceStep.placed=$IX_REPLACE_ADDR:actor" \
    --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_cut.o"     -o "$STORE/ix_cut.ixsip"     --init cx_init \
    --entry "cx_IxUtilMod_cutStep.placed=$IX_CUT_ADDR:actor" \
    --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_uniq.o"    -o "$STORE/ix_uniq.ixsip"    --init cx_init \
    --entry "cx_IxUtilMod_uniqStep.placed=$IX_UNIQ_ADDR:actor" \
    --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_cksum.o"   -o "$STORE/ix_cksum.ixsip"   --init cx_init \
    --entry "cx_IxUtilMod_cksumStep.placed=$IX_CKSUM_ADDR:actor" \
    --param "chan-recv:$STREAM_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_tree.o"    -o "$STORE/ix_tree.ixsip"    --init cx_init \
    --entry "cx_IxUtilMod_treeStep.placed=$IX_TREE_ADDR:actor" \
    --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null

echo "Packed 13 pure-Ix utility SIPs:"
for u in print nl head tail lines grepn grepv lower replace cut uniq cksum tree; do
    printf "  ix_%-8s %6d bytes\n" "${u}.ixsip" "$(stat -c%s "$STORE/ix_${u}.ixsip")"
done

"$PACK" pack "$TMP/ix_catalog.o" -o "$TMP/ix_catalog.ixsip" --init cx_init \
    --entry "cx_IxShellMod_ixCatalogStep.placed=$CATALOG_ADDR:actor" \
    --param "chan-recv:$CAT_REQ_T" --param "chan-send:$CAT_RESP_T" >/dev/null
"$PACK" pack "$TMP/ix_shell.o" -o "$TMP/ix_shell.ixsip" --init cx_init \
    --entry "cx_IxShellMod_ixShellStep.placed=$SHELL_ADDR:actor" >/dev/null
"$PACK" pack "$TMP/linux_fs.o" -o "$TMP/linux_fs.ixsip" \
    --entry "linux_fs_main=$FS_SRV_ADDR:monadic" >/dev/null
"$PACK" pack "$TMP/mock_fs.o" -o "$TMP/mock_fs.ixsip" \
    --entry "mock_fs_main=$MOCK_FS_ADDR:monadic" \
    --param "chan-recv:$FS_REQ_T" --param "chan-send:$FS_RESP_T" >/dev/null

# Prepare realistic fixture tree inside host mount
mkdir -p "$MNT/docs/sub" "$MNT/src"
printf 'line1 alpha\nline2 alpha beta\nline3 alpha gamma\nline4 delta\nline5 epsilon\n' > "$MNT/notes.txt"
printf 'INFO boot\nWARN disk 80pct\nINFO ready\nWARN retry 1\nERROR timeout\nWARN retry 2\n' > "$MNT/log.txt"
printf 'Alpha\nALPHA\nDEBUG noise\nBeta\nbeta\nAlpha\n' > "$MNT/dups.txt"
printf 'id,name,role\n1,alice,admin\n2,bob,agent\n3,carol,auditor\n' > "$MNT/data.csv"
printf 'foobar' > "$MNT/foobar.txt"
printf 'readme\n' > "$MNT/docs/README.md"
printf 'nested\n' > "$MNT/docs/sub/deep.txt"
printf 'fn main() {}\n' > "$MNT/src/main.rs"

echo "=== 3. Running Live 4-Core IxOS Walkthrough Exercising ALL 13 Pure-Ix Utilities ==="
mkfifo "$TMP/in.fifo"
"$DAEMON" --cores 4 --slabs 64 --mount "$MNT" --store-dir "$STORE" \
    --socket "$SOCK" --dev-allow-unsigned < "$TMP/in.fifo" > >(tee "$DAEMON_LOG") 2>&1 &
DAEMON_PID=$!
exec 3>"$TMP/in.fifo"

for _ in $(seq 1 50); do [[ -S "$SOCK" ]] && break; sleep 0.05; done
"$CTL" --socket "$SOCK" account 1000 56 100 >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/linux_fs.ixsip"   >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/mock_fs.ixsip"    >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/ix_catalog.ixsip" >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/ix_shell.ixsip"   >/dev/null
"$CTL" --socket "$SOCK" spawn-fs-bidir 0 \
    "$SHELL_ADDR" "$FS_SRV_ADDR" "$FS_REQ_T" "$FS_RESP_T" 8 >/dev/null
sleep 0.25

send_cmd() {
    echo "$1"
    printf '%s\n' "$1" >&3
    sleep 0.35
}

# 1. Catalog discovery of new utilities
send_cmd "find cksum"
send_cmd "find replace"
send_cmd "inspect ix-lines"
# 2. `ix-tree` on real RO LinuxFS tree + virtual MockFS
send_cmd "run ix-tree"
sleep 0.3
send_cmd "run ix-tree --mock"
sleep 0.25
# 3. `ix-nl` + `ix-print`
send_cmd "pipe ix-cat notes.txt -> ix-nl -> ix-print"
sleep 0.3
# 4. `ix-head` + `ix-tail` + `ix-print`
send_cmd "pipe ix-cat log.txt -> ix-head 3 -> ix-print"
sleep 0.3
send_cmd "pipe ix-cat log.txt -> ix-tail 2 -> ix-print"
sleep 0.3
# 5. `ix-grepn` + `ix-head` + `ix-print` (agent log/code search + slice!)
send_cmd "pipe ix-cat log.txt -> ix-grepn WARN -> ix-head 2 -> ix-print"
sleep 0.35
# 6. 2-arg `StreamConfig.pair` stages: `ix-lines` + `ix-replace` + `ix-save-to --rw`
send_cmd "pipe ix-cat notes.txt -> ix-lines 2 4 -> ix-replace alpha ALPHA -> ix-save-to edited.txt --rw"
sleep 0.45
#    Default RO refusal for write sink:
send_cmd "pipe ix-cat notes.txt -> ix-replace alpha ALPHA -> ix-save-to blocked.txt"
sleep 0.35
# 7. 5-stage concurrent pipeline: `ix-cat -> ix-lower -> ix-grepv -> ix-uniq -> ix-cksum`
send_cmd "pipe ix-cat dups.txt -> ix-lower -> ix-grepv debug -> ix-uniq -> ix-cksum"
sleep 0.5
#    Also save the exact transformed bytes to verify FNV-1a hash & content on disk:
send_cmd "pipe ix-cat dups.txt -> ix-lower -> ix-grepv debug -> ix-uniq -> ix-save-to cleaned.txt --rw"
sleep 0.5
# 8. Exact IETF FNV-1a 64-bit test vector ("foobar" -> 85944171f73967e8  6B  0L)
send_cmd "pipe ix-cat foobar.txt -> ix-cksum"
sleep 0.3
# 9. `ix-cut` + `ix-tail` + `ix-print` (CSV field 2 extraction)
send_cmd "pipe ix-cat data.csv -> ix-cut , 2 -> ix-tail 2 -> ix-print"
sleep 0.35
# 10. Zero-copy `tee` fan-out combining `ix-nl` -> `tee (ix-cksum, ix-save-to numbered.txt) --rw`
send_cmd "pipe ix-cat notes.txt -> ix-nl -> tee (ix-cksum, ix-save-to numbered.txt) --rw"
sleep 0.5
# 11. Adversarial fail-closed checks: missing 2nd arg, 0-indexed field, and `lock` RO refusal
send_cmd "pipe ix-cat notes.txt -> ix-lines 2 -> ix-print"
send_cmd "pipe ix-cat data.csv -> ix-cut , 0 -> ix-print"
sleep 0.3
send_cmd "lock"
send_cmd "pipe ix-cat notes.txt -> ix-replace alpha BETA -> ix-save-to denied.txt --rw"
send_cmd "wait"
send_cmd "quit"
exec 3>&-

for _ in $(seq 1 300); do
    if grep -Fq "IxOS Capability Shell exited cleanly." "$DAEMON_LOG" && \
       "$CTL" --socket "$SOCK" memstat | grep -q "free=64 private=0"; then
        break
    fi
    sleep 0.1
done

echo ""
echo "=== 4. Zero-Leak MEMSTAT & Real Host Disk Verification ==="
"$CTL" --socket "$SOCK" ps
MEM="$("$CTL" --socket "$SOCK" memstat)"
echo "$MEM"
if [[ "$MEM" != *"totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0"* ]]; then
    echo "FAIL: expected all 64 slabs reclaimed with 0 leaks! Got: $MEM" >&2
    exit 1
fi

"$CTL" --socket "$SOCK" shutdown
wait "$DAEMON_PID"
DAEMON_PID=""

# Verify real disk files produced by multi-stage pure-Ix pipelines
EXPECTED_EDITED=$'line2 ALPHA beta\nline3 ALPHA gamma\nline4 delta'
ACTUAL_EDITED="$(cat "$MNT/edited.txt")"
if [[ "$ACTUAL_EDITED" != "$EXPECTED_EDITED" ]]; then
    echo "FAIL: edited.txt mismatch: got [$ACTUAL_EDITED]" >&2
    exit 1
fi

EXPECTED_CLEANED=$'alpha\nbeta\nalpha'
ACTUAL_CLEANED="$(cat "$MNT/cleaned.txt")"
if [[ "$ACTUAL_CLEANED" != "$EXPECTED_CLEANED" ]]; then
    echo "FAIL: cleaned.txt mismatch: got [$ACTUAL_CLEANED]" >&2
    exit 1
fi

EXPECTED_NUMBERED=$'1: line1 alpha\n2: line2 alpha beta\n3: line3 alpha gamma\n4: line4 delta\n5: line5 epsilon'
ACTUAL_NUMBERED="$(cat "$MNT/numbered.txt")"
if [[ "$ACTUAL_NUMBERED" != "$EXPECTED_NUMBERED" ]]; then
    echo "FAIL: numbered.txt mismatch: got [$ACTUAL_NUMBERED]" >&2
    exit 1
fi

[[ ! -e "$MNT/blocked.txt" ]]
[[ ! -e "$MNT/denied.txt" ]]

# Compute exact expected FNV-1a 64-bit hash for cleaned.txt ("alpha\nbeta\nalpha\n") via python3
CLEANED_HASH="$(python3 -c '
data = open("'"$MNT/cleaned.txt"'", "rb").read()
h = 0xcbf29ce484222325
for b in data:
    h = ((h ^ b) * 0x00000100000001b3) & 0xffffffffffffffff
print(f"{h:016x}  {len(data)}B  {data.count(10)}L")
')"
NUMBERED_HASH="$(python3 -c '
data = open("'"$MNT/numbered.txt"'", "rb").read()
h = 0xcbf29ce484222325
for b in data:
    h = ((h ^ b) * 0x00000100000001b3) & 0xffffffffffffffff
print(f"{h:016x}  {len(data)}B  {data.count(10)}L")
')"

for expected in \
    "[ix:xfm-pair]" \
    "StreamIn + StreamConfig(pair) -> StreamOut" \
    "[store] fetching 'ix_tree.ixsip'" \
    "  +- docs/" \
    "    +- sub/" \
    "      +- deep.txt (7B)" \
    "    +- README.md (7B)" \
    "  +- src/" \
    "    +- main.rs (13B)" \
    "3 dirs, 8 files" \
    "actor-log tag=714 v0=3 v1=8" \
    "  +- hello.txt (21B)" \
    "0 dirs, 1 files" \
    "actor-log tag=714 v0=0 v1=1" \
    "[store] fetching 'ix_nl.ixsip'" \
    "[store] fetching 'ix_print.ixsip'" \
    "1: line1 alpha" \
    "5: line5 epsilon" \
    "[pipe-done] ix-cat=0 ix-nl=0 ix-print=0" \
    "[store] fetching 'ix_head.ixsip'" \
    "INFO boot" \
    "WARN disk 80pct" \
    "INFO ready" \
    "[pipe-done] ix-cat=0 ix-head=0 ix-print=0" \
    "[store] fetching 'ix_tail.ixsip'" \
    "ERROR timeout" \
    "WARN retry 2" \
    "[pipe-done] ix-cat=0 ix-tail=0 ix-print=0" \
    "[store] fetching 'ix_grepn.ixsip'" \
    "2:WARN disk 80pct" \
    "4:WARN retry 1" \
    "[pipe-done] ix-cat=0 ix-grepn=0 ix-head=0 ix-print=0" \
    "[store] fetching 'ix_lines.ixsip'" \
    "[store] fetching 'ix_replace.ixsip'" \
    "[pipe-done] ix-cat=0 ix-lines=0 ix-replace=0 ix-save-to=0" \
    "ix-save-to=13(EACCES)" \
    "[store] fetching 'ix_lower.ixsip'" \
    "[store] fetching 'ix_grepv.ixsip'" \
    "[store] fetching 'ix_uniq.ixsip'" \
    "[store] fetching 'ix_cksum.ixsip'" \
    "$CLEANED_HASH" \
    "[pipe-done] ix-cat=0 ix-lower=0 ix-grepv=0 ix-uniq=0 ix-cksum=0" \
    "[pipe-done] ix-cat=0 ix-lower=0 ix-grepv=0 ix-uniq=0 ix-save-to=0" \
    "85944171f73967e8  6B  0L" \
    "[pipe-done] ix-cat=0 ix-cksum=0" \
    "[store] fetching 'ix_cut.ixsip'" \
    "bob" \
    "carol" \
    "[pipe-done] ix-cat=0 ix-cut=0 ix-tail=0 ix-print=0" \
    "$NUMBERED_HASH" \
    "error: stage 'ix-lines' requires two arguments" \
    "denied: shell session is locked read-only (cannot grant --rw)"; do
    if ! grep -Fq "$expected" "$DAEMON_LOG"; then
        echo "FAIL: missing expected output in daemon log: $expected" >&2
        exit 1
    fi
done

# Adversarial `ix-cut , 0` either reports `ix-cut=22(EINVAL)` directly or fails closed during
# backwards pipeline spawn (`error: spawn_typed failed for pipeline stage`) if `ix-cut` exits 22
# before `ix-cat` attaches; verify one of the two fail-closed outcomes occurred.
if ! grep -Eq "ix-cut=22\(EINVAL\)|error: spawn_typed failed for pipeline stage" "$DAEMON_LOG"; then
    echo "FAIL: expected fail-closed rejection for invalid 'ix-cut , 0'" >&2
    exit 1
fi

echo ""
echo "=== ALL 13 PURE-IX IXOS SHELL UTILITIES E2E DEMO PASSED (0 LEAKS) ==="
