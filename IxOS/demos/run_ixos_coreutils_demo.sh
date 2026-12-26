#!/usr/bin/env bash
set -euo pipefail

# 100% Pure-Ix `ix-coreutils` Wave 2 + Wave 3 End-to-End Verification Demo
# (`run_ixos_coreutils_demo.sh`)
#
# Compiles ALL 18 new pure-Ix `ix-coreutils` (`IxUtilApps.lean` -> `ix` -> `ixcc --ixos --replay-only`
# -> 18 individual `.ixsip` packages in Store, ZERO C in any utility!), checks `nm -u` on EVERY
# compiled object file (strictly `ixos_slab_alloc` and `ixos_yield`), and runs a live 4-core `ixosd`
# walkthrough through the 100% pure-Ix Capability Shell exercising all 18 utilities, multi-stage
# concurrent pipelines, host RO/RW mounts, virtual MockFS, fail-closed RO/EACCES/EINVAL/lock checks,
# real host disk verification, and strict 0-leak `memstat`.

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

TMP="$(mktemp -d /tmp/ixos-coreutils-demo.XXXXXX)"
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
IX_UNIQ_ADDR="000000000000a70100000000000000000000000000000000000000000000000b"

IX_CONCAT_ADDR="000000000000a702000000000000000000000000000000000000000000000001"
IX_APPEND_ADDR="000000000000a702000000000000000000000000000000000000000000000002"
IX_ECHO_ADDR="000000000000a702000000000000000000000000000000000000000000000003"
IX_TOUCH_ADDR="000000000000a702000000000000000000000000000000000000000000000004"
IX_CP_ADDR="000000000000a702000000000000000000000000000000000000000000000005"
IX_MKDIRP_ADDR="000000000000a702000000000000000000000000000000000000000000000006"
IX_RMR_ADDR="000000000000a702000000000000000000000000000000000000000000000007"
IX_HEXDUMP_ADDR="000000000000a702000000000000000000000000000000000000000000000008"
IX_COUNT_ADDR="000000000000a702000000000000000000000000000000000000000000000009"
IX_DU_ADDR="000000000000a70200000000000000000000000000000000000000000000000a"
IX_RG_ADDR="000000000000a70200000000000000000000000000000000000000000000000b"
IX_FIND_ADDR="000000000000a70200000000000000000000000000000000000000000000000c"
IX_CMP_ADDR="000000000000a70200000000000000000000000000000000000000000000000d"
IX_DIFF_ADDR="000000000000a70200000000000000000000000000000000000000000000000e"
IX_DELLINES_ADDR="000000000000a70200000000000000000000000000000000000000000000000f"
IX_BYTES_ADDR="000000000000a702000000000000000000000000000000000000000000000010"
IX_TR_ADDR="000000000000a702000000000000000000000000000000000000000000000011"
IX_SORT_ADDR="000000000000a702000000000000000000000000000000000000000000000012"

wait_all() {
    local rc=0
    for p in "$@"; do
        wait "$p" || rc=1
    done
    return "$rc"
}

UTILS18=(concat append echo touch cp mkdirp rmr hexdump count du rg find cmp diff dellines bytes tr sort)
ALL_UTIL_STEPS="IxUtilMod.printStep,IxUtilMod.uniqStep"
for u in "${UTILS18[@]}"; do
    ALL_UTIL_STEPS="${ALL_UTIL_STEPS},IxUtilMod.${u}Step"
done

echo "=== 1. Parallel Compile: Pure-Ix Shell, Catalog, Streams & ALL 18 New ix-coreutils ==="
PIDS=()
( lake -d "$ROOT" env "$IX" compile --no-build \
    --consts IxStreamMod.srcHelloStep,IxStreamMod.srcBigStep,IxStreamMod.upperStep,IxStreamMod.passStep,IxStreamMod.wcStep,IxStreamMod.saveStep,IxStreamMod.catStep,IxStreamMod.grepStep,IxStreamMod.saveDynStep,IxStreamMod.teeStep \
    --equations --out "$TMP/ix_streams.ixe" "$ROOT/demos/IxStreamApps.lean" >/dev/null ) & PIDS+=($!)
( lake -d "$ROOT" env "$IX" compile --no-build \
    --consts IxShellMod.ixCatalogStep,IxShellMod.ixShellStep \
    --equations --out "$TMP/ix_shell.ixe" "$ROOT/demos/IxShellApps.lean" >/dev/null ) & PIDS+=($!)
( lake -d "$ROOT" env "$IX" compile --no-build \
    --consts "$ALL_UTIL_STEPS" \
    --equations --out "$TMP/ix_coreutils.ixe" "$ROOT/demos/IxUtilApps.lean" >/dev/null ) & PIDS+=($!)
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
for u in print uniq "${UTILS18[@]}"; do
    ( "$IXCC" compile --ixos --replay-only "$TMP/ix_coreutils.ixe" \
        --root "IxUtilMod.${u}Step" -o "$TMP/ix_${u}.o" >/dev/null ) & PIDS+=($!)
done
wait_all "${PIDS[@]}"

echo "=== 2. Verify Zero-NatLib / Zero-Libc Symbols & Pack ALL 18 Coreutils .ixsip Packages ==="
for u in print uniq "${UTILS18[@]}"; do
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

"$PACK" pack "$TMP/ix_print.o" -o "$STORE/ix_print.ixsip" --init cx_init \
    --entry "cx_IxUtilMod_printStep.placed=$IX_PRINT_ADDR:actor" \
    --param "chan-recv:$STREAM_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_uniq.o" -o "$STORE/ix_uniq.ixsip" --init cx_init \
    --entry "cx_IxUtilMod_uniqStep.placed=$IX_UNIQ_ADDR:actor" \
    --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null

# Wave 2a
"$PACK" pack "$TMP/ix_concat.o" -o "$STORE/ix_concat.ixsip" --init cx_init \
    --entry "cx_IxUtilMod_concatStep.placed=$IX_CONCAT_ADDR:actor" \
    --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_append.o" -o "$STORE/ix_append.ixsip" --init cx_init \
    --entry "cx_IxUtilMod_appendStep.placed=$IX_APPEND_ADDR:actor" \
    --param "chan-recv:$STREAM_T" --param "chan-recv:$FS_RESP_T" --param "chan-send:$FS_REQ_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_echo.o" -o "$STORE/ix_echo.ixsip" --init cx_init \
    --entry "cx_IxUtilMod_echoStep.placed=$IX_ECHO_ADDR:actor" \
    --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_touch.o" -o "$STORE/ix_touch.ixsip" --init cx_init \
    --entry "cx_IxUtilMod_touchStep.placed=$IX_TOUCH_ADDR:actor" \
    --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_cp.o" -o "$STORE/ix_cp.ixsip" --init cx_init \
    --entry "cx_IxUtilMod_cpStep.placed=$IX_CP_ADDR:actor" \
    --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null

# Wave 2b
"$PACK" pack "$TMP/ix_mkdirp.o" -o "$STORE/ix_mkdirp.ixsip" --init cx_init \
    --entry "cx_IxUtilMod_mkdirpStep.placed=$IX_MKDIRP_ADDR:actor" \
    --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_rmr.o" -o "$STORE/ix_rmr.ixsip" --init cx_init \
    --entry "cx_IxUtilMod_rmrStep.placed=$IX_RMR_ADDR:actor" \
    --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_hexdump.o" -o "$STORE/ix_hexdump.ixsip" --init cx_init \
    --entry "cx_IxUtilMod_hexdumpStep.placed=$IX_HEXDUMP_ADDR:actor" \
    --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_count.o" -o "$STORE/ix_count.ixsip" --init cx_init \
    --entry "cx_IxUtilMod_countStep.placed=$IX_COUNT_ADDR:actor" \
    --param "chan-recv:$STREAM_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_du.o" -o "$STORE/ix_du.ixsip" --init cx_init \
    --entry "cx_IxUtilMod_duStep.placed=$IX_DU_ADDR:actor" \
    --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null

# Wave 3a
"$PACK" pack "$TMP/ix_rg.o" -o "$STORE/ix_rg.ixsip" --init cx_init \
    --entry "cx_IxUtilMod_rgStep.placed=$IX_RG_ADDR:actor" \
    --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_find.o" -o "$STORE/ix_find.ixsip" --init cx_init \
    --entry "cx_IxUtilMod_findStep.placed=$IX_FIND_ADDR:actor" \
    --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_cmp.o" -o "$STORE/ix_cmp.ixsip" --init cx_init \
    --entry "cx_IxUtilMod_cmpStep.placed=$IX_CMP_ADDR:actor" \
    --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_diff.o" -o "$STORE/ix_diff.ixsip" --init cx_init \
    --entry "cx_IxUtilMod_diffStep.placed=$IX_DIFF_ADDR:actor" \
    --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null

# Wave 3b
"$PACK" pack "$TMP/ix_dellines.o" -o "$STORE/ix_dellines.ixsip" --init cx_init \
    --entry "cx_IxUtilMod_dellinesStep.placed=$IX_DELLINES_ADDR:actor" \
    --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_bytes.o" -o "$STORE/ix_bytes.ixsip" --init cx_init \
    --entry "cx_IxUtilMod_bytesStep.placed=$IX_BYTES_ADDR:actor" \
    --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_tr.o" -o "$STORE/ix_tr.ixsip" --init cx_init \
    --entry "cx_IxUtilMod_trStep.placed=$IX_TR_ADDR:actor" \
    --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_sort.o" -o "$STORE/ix_sort.ixsip" --init cx_init \
    --entry "cx_IxUtilMod_sortStep.placed=$IX_SORT_ADDR:actor" \
    --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null

echo "Packed 18 new pure-Ix ix-coreutils SIPs:"
for u in "${UTILS18[@]}"; do
    printf "  ix_%-10s %6d bytes\n" "${u}.ixsip" "$(stat -c%s "$STORE/ix_${u}.ixsip")"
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

# Prepare fixture tree inside host mount
mkdir -p "$MNT/src/sub" "$MNT/docs"
printf 'charlie\nalpha\nbravo\n' > "$MNT/partA.txt"
printf 'delta\nalpha\ncharlie\n' > "$MNT/partB.txt"
printf 'line1\nline2\nline3\nline4\nline5\n' > "$MNT/notes.txt"
printf 'alpha\nbeta\ngamma\ndelta\n' > "$MNT/v1.txt"
printf 'alpha\nBETA\ngamma\ninserted\ndelta\n' > "$MNT/v2.txt"
printf 'XXHello!\nYY' > "$MNT/bin.dat"
printf 'pub fn target() {}\n' > "$MNT/src/lib.rs"
printf 'let x = target();\n' > "$MNT/src/sub/use.rs"
printf 'IxOS guide\n' > "$MNT/docs/guide.md"

echo "=== 3. Running Live 4-Core IxOS Walkthrough Exercising ALL 18 New ix-coreutils ==="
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
    sleep 0.45
}

# 1. Catalog discovery of `coreutils` & new capability profile badges
send_cmd "find coreutils"
send_cmd "inspect ix-echo"
send_cmd "inspect ix-concat"
send_cmd "inspect ix-cp"

# 2. `ix-echo` (zero-FS literal source) -> `ix-save-to` & `ix-append` (--rw & RO refusal)
send_cmd 'pipe ix-echo first\sline\n -> ix-save-to log.txt --rw'
send_cmd 'pipe ix-echo second\sline\n -> ix-append log.txt --rw'
send_cmd 'pipe ix-echo denied\n -> ix-append log.txt'

# 3. `ix-concat` -> `ix-sort` -> `ix-uniq` -> `ix-count` & -> `ix-save-to`
send_cmd "pipe ix-concat partA.txt partB.txt -> ix-sort -> ix-uniq -> ix-count"
sleep 0.25
send_cmd "pipe ix-concat partA.txt partB.txt -> ix-sort -> ix-uniq -> ix-save-to sorted.txt --rw"
sleep 0.25

# 4. `ix-touch` (--rw create, non-destructive existing, RO refusal)
send_cmd "run ix-touch fresh.txt --rw"
send_cmd "run ix-touch log.txt --rw"
send_cmd "run ix-touch ro_blocked.txt"

# 5. `ix-cp` (--rw copy, 0-byte copy, self-copy EINVAL, RO refusal)
send_cmd "run ix-cp log.txt log_copy.txt --rw"
send_cmd "run ix-cp fresh.txt fresh_copy.txt --rw"
send_cmd "run ix-cp log.txt log.txt --rw"
send_cmd "run ix-cp log.txt ro_cp.txt"

# 6. `ix-mkdirp` (--rw nested create, idempotent existing, RO refusal)
send_cmd "run ix-mkdirp work/sub/leaf --rw"
send_cmd "run ix-mkdirp work/sub/leaf --rw"
send_cmd "run ix-mkdirp ro_dir/a"
send_cmd 'pipe ix-echo nested_payload\n -> ix-save-to work/sub/leaf/item.txt --rw'

# 7. `ix-du`, `ix-find`, `ix-rg` on default RO host mount AND virtual `--mock`
send_cmd "run ix-du"
send_cmd "run ix-du --mock"
send_cmd "run ix-find .rs"
send_cmd "run ix-find hello --mock"
send_cmd "run ix-rg target"
send_cmd "run ix-rg overlay --mock"

# 8. `ix-cmp` (identical exit 0, differ exit 1) & `ix-diff` (identical exit 0, differ exit 1)
send_cmd "run ix-cmp log.txt log_copy.txt"
send_cmd "run ix-cmp v1.txt v2.txt"
send_cmd "run ix-diff log.txt log_copy.txt"
send_cmd "run ix-diff v1.txt v2.txt"

# 9. `ix-dellines` (surgical line-range deletion -> save)
send_cmd "pipe ix-cat notes.txt -> ix-dellines 2 4 -> ix-save-to trimmed.txt --rw"

# 10. `ix-bytes` -> `ix-hexdump` -> `ix-print` (exact byte slice + canonical hex dump)
send_cmd "pipe ix-cat bin.dat -> ix-bytes 2 7 -> ix-hexdump -> ix-print"

# 11. `ix-echo` -> `ix-tr` -> `ix-print` (escape-aware transliteration)
send_cmd 'pipe ix-echo hello\sworld\n -> ix-tr \s _ -> ix-print'

# 12. `ix-rmr` (safe root refusal EINVAL, RO refusal EACCES, real --rw recursive post-order delete)
send_cmd "run ix-rmr . --rw"
send_cmd "run ix-rmr work"
send_cmd "run ix-rmr work --rw"

# 13. Session `lock` refusal & clean exit
send_cmd "lock"
send_cmd "run ix-touch locked.txt --rw"
send_cmd "wait"
send_cmd "quit"
exec 3>&-

for _ in $(seq 1 1800); do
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

# Verify real disk files produced by the pure-Ix utilities
EXPECTED_LOG=$'first line\nsecond line'
[[ "$(cat "$MNT/log.txt")" == "$EXPECTED_LOG" ]] || { echo "FAIL: log.txt mismatch"; exit 1; }
[[ "$(cat "$MNT/log_copy.txt")" == "$EXPECTED_LOG" ]] || { echo "FAIL: log_copy.txt mismatch"; exit 1; }

EXPECTED_SORTED=$'alpha\nbravo\ncharlie\ndelta'
[[ "$(cat "$MNT/sorted.txt")" == "$EXPECTED_SORTED" ]] || { echo "FAIL: sorted.txt mismatch"; exit 1; }

EXPECTED_TRIMMED=$'line1\nline5'
[[ "$(cat "$MNT/trimmed.txt")" == "$EXPECTED_TRIMMED" ]] || { echo "FAIL: trimmed.txt mismatch"; exit 1; }

[[ -f "$MNT/fresh.txt" && ! -s "$MNT/fresh.txt" ]] || { echo "FAIL: fresh.txt should exist and be 0B"; exit 1; }
[[ -f "$MNT/fresh_copy.txt" && ! -s "$MNT/fresh_copy.txt" ]] || { echo "FAIL: fresh_copy.txt should exist and be 0B"; exit 1; }
[[ ! -e "$MNT/work" ]] || { echo "FAIL: work/ should have been deleted by ix-rmr"; exit 1; }
[[ ! -e "$MNT/ro_blocked.txt" && ! -e "$MNT/ro_cp.txt" && ! -e "$MNT/ro_dir" && ! -e "$MNT/locked.txt" ]] || {
    echo "FAIL: RO-refused or locked-refused file unexpectedly exists" >&2
    exit 1
}

for expected in \
    "[ix:src-lit]" \
    "[ix:src-pair]" \
    "[ix:fs-pair]" \
    "[store] fetching 'ix_echo.ixsip'" \
    "[store] fetching 'ix_append.ixsip'" \
    "ix-append=13(EACCES)" \
    "[store] fetching 'ix_concat.ixsip'" \
    "[store] fetching 'ix_sort.ixsip'" \
    "[store] fetching 'ix_count.ixsip'" \
    "4L  4W  26B" \
    "[pipe-done] ix-concat=0 ix-sort=0 ix-uniq=0 ix-count=0" \
    "[store] fetching 'ix_touch.ixsip'" \
    "created: fresh.txt" \
    "exists: log.txt" \
    "[done] 'ix-touch' exited code=13 (EACCES)" \
    "[store] fetching 'ix_cp.ixsip'" \
    "copied 23B: log.txt -> log_copy.txt" \
    "copied 0B: fresh.txt -> fresh_copy.txt" \
    "[done] 'ix-cp' exited code=22 (EINVAL)" \
    "[done] 'ix-cp' exited code=13 (EACCES)" \
    "[store] fetching 'ix_mkdirp.ixsip'" \
    "created 3 dirs: work/sub/leaf" \
    "exists: work/sub/leaf" \
    "[done] 'ix-mkdirp' exited code=13 (EACCES)" \
    "[store] fetching 'ix_du.ixsip'" \
    "21B  ./" \
    "[store] fetching 'ix_find.ixsip'" \
    "src/lib.rs" \
    "src/sub/use.rs" \
    "hello.txt" \
    "[store] fetching 'ix_rg.ixsip'" \
    "src/lib.rs:1:pub fn target() {}" \
    "src/sub/use.rs:1:let x = target();" \
    "hello.txt:1:from-overlay-mock-fs!" \
    "[store] fetching 'ix_cmp.ixsip'" \
    "identical (23B)" \
    "differ: byte 7, line 2" \
    "[done] 'ix-cmp' exited code=1 (EPERM)" \
    "[store] fetching 'ix_diff.ixsip'" \
    "identical (2 lines)" \
    "-2:beta" \
    "+2:BETA" \
    "+4:inserted" \
    "[done] 'ix-diff' exited code=1 (EPERM)" \
    "[store] fetching 'ix_dellines.ixsip'" \
    "[pipe-done] ix-cat=0 ix-dellines=0 ix-save-to=0" \
    "[store] fetching 'ix_bytes.ixsip'" \
    "[store] fetching 'ix_hexdump.ixsip'" \
    "00000000  48 65 6c 6c 6f 21 0a                              |Hello!.|" \
    "[store] fetching 'ix_tr.ixsip'" \
    "hello_world" \
    "[pipe-done] ix-echo=0 ix-tr=0 ix-print=0" \
    "[store] fetching 'ix_rmr.ixsip'" \
    "[done] 'ix-rmr' exited code=22 (EINVAL)" \
    "[done] 'ix-rmr' exited code=13 (EACCES)" \
    "removed 1 files, 3 dirs: work" \
    "denied: shell session is locked read-only (cannot grant --rw)"; do
    if ! grep -Fq -- "$expected" "$DAEMON_LOG"; then
        echo "FAIL: missing expected output in daemon log: $expected" >&2
        exit 1
    fi
done

echo ""
echo "=== ALL 18 NEW PURE-IX IX-COREUTILS LIVE 4-CORE E2E DEMO PASSED (0 LEAKS) ==="
