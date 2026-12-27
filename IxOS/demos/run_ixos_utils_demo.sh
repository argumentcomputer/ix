#!/usr/bin/env bash
set -euo pipefail

# 100% Pure-Ix Shell Utilities End-to-End Verification Demo (`run_ixos_utils_demo.sh`)
#
# Compiles 100% pure-Ix LinuxFS & MockFS (`IxFsServerApps.lean`), Shell & Catalog
# (`IxShellApps.lean`), Streams (`IxStreamApps.lean`), and ALL 13 Wave-1 pure-Ix shell
# utilities (`IxUtilApps.lean` -> `ix` -> `ixcc --ixos --replay-only` -> 13 individual
# `.ixsip` packages in Store, ZERO C anywhere!), verifies per-symbol `nm -u` allowlist
# (`ixos_slab_alloc` / `ixos_yield` ONLY) on EVERY compiled object file, and runs a live
# 4-core `ixosd` walkthrough through the 100% pure-Ix Capability Shell exercising every
# utility, multi-stage concurrent pipelines (up to 5 stages), > 4,093B multi-chunk `PF_R`
# streaming, zero-copy `tee` fan-out, exact byte-for-byte disk verification (`cmp`),
# fail-closed RO/EINVAL/lock checks, and strict 0-leak `memstat`.

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
REPO_ROOT="$(cd "$ROOT/.." && pwd)"
BIN="$ROOT/.lake/build/bin"
IX="$REPO_ROOT/.lake/build/bin/ix"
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

if [[ -n "${IXOSD_BIN:-}" ]]; then
    DAEMON="$IXOSD_BIN"
elif [[ -x "$BIN/ixosd-native" ]]; then
    DAEMON="$BIN/ixosd-native"
else
    DAEMON="$BIN/ixosd"
fi

if [[ ! -x "$IX" || ! -x "$IXCC" ]]; then
    echo "error: build ix and ixcc first (lake build ix && lake -d IxCC build ixcc)" >&2
    exit 1
fi
if [[ ! -x "$PACK" || ! -x "$CTL" || ! -x "$DAEMON" ]]; then
    echo "error: missing IxOS binary ($PACK, $CTL, or $DAEMON)" >&2
    exit 1
fi

IXCC_EXTRA=()
if [[ -n "${IXCC_EXTRA_FLAGS:-}" ]]; then
    read -ra IXCC_EXTRA <<< "$IXCC_EXTRA_FLAGS"
fi
MAX_JOBS="${IXOS_DEMO_JOBS:-16}"
if (( MAX_JOBS < 1 )); then MAX_JOBS=1; fi

echo "=== Toolchain ==="
echo "  ix:           $IX"
echo "  ixcc:         $IXCC ${IXCC_EXTRA_FLAGS:-(default --opt)}"
echo "  ixos-compile: $PACK"
echo "  ixosd:        $DAEMON"
echo "  max jobs:     $MAX_JOBS"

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

# Helper: run `ix compile` with optional IXOS_EXTRA_LEAN_PATH prepended ahead of `lake env`.
run_ix_compile() {
    local lean_src="$1"
    shift
    if [[ -n "${IXOS_EXTRA_LEAN_PATH:-}" ]]; then
        local base_lp scratch_src
        base_lp="$(lake -d "$ROOT" env printenv LEAN_PATH)"
        scratch_src="$TMP/$(basename "$lean_src")"
        cp "$lean_src" "$scratch_src"
        (cd "$TMP" && LEAN_PATH="${IXOS_EXTRA_LEAN_PATH}:${base_lp}" "$IX" compile "$@" "$scratch_src" >/dev/null)
    else
        lake -d "$ROOT" env "$IX" compile "$@" "$lean_src" >/dev/null
    fi
}

# Verify `nm -u <obj>` contains ONLY `ixos_slab_alloc` and `ixos_yield` (ZERO NatLib, ZERO libc!).
check_zero_natlib_nm() {
    local obj="$1"
    local undef
    undef="$(nm -u "$obj" | awk '{print $NF}' | sort -u)"
    while IFS= read -r sym; do
        [[ -z "$sym" ]] && continue
        if [[ "$sym" != "ixos_slab_alloc" && "$sym" != "ixos_yield" ]]; then
            echo "FAIL: unexpected external symbol '$sym' in $obj (expected ONLY ixos_slab_alloc / ixos_yield)!" >&2
            exit 1
        fi
    done <<< "$undef"
}

# Throttled parallel job runner bounded by MAX_JOBS (bash 5 `wait -n`).
ACTIVE_JOBS=0
JOB_RC=0
run_bg() {
    while (( ACTIVE_JOBS >= MAX_JOBS )); do
        wait -n || JOB_RC=1
        ACTIVE_JOBS=$((ACTIVE_JOBS - 1))
    done
    "$@" &
    ACTIVE_JOBS=$((ACTIVE_JOBS + 1))
}
wait_all() {
    while (( ACTIVE_JOBS > 0 )); do
        wait -n || JOB_RC=1
        ACTIVE_JOBS=$((ACTIVE_JOBS - 1))
    done
    local rc="$JOB_RC"
    JOB_RC=0
    return "$rc"
}

# Real α-invariant 256-bit Ixon B2M16 type hashes (matching `IxOS.Abi` & `ixos_fs_abi.h`)
FS_REQ_T="1cfa2f781a7bf19205370d8303a0c0794306d6294b9cc4ee8e58e2b487d65935"
FS_RESP_T="46155eca05af60ed123f23ddddcd2762abcf0decfb826702b028a62dbfc42cf4"
STREAM_T="c65c047146d953c843359237a630fad3e3d8f21b65641f64efb4ee26fd04b024"
STREAM_CFG_T="6deaf21b6a778d7dfc76b0002d2241b9431dba8fad511b727e90712a1be81285"
CAT_REQ_T="17dea7a719efe59f0c0d43de131b88eb2d2432b4918639984ecfd88aa3245a0b"
CAT_RESP_T="a3bd6ee09ce5ae1b045bbe03e3c1a0babcdc7fbb1d3da231a128a563d19510f6"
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

UTILS13=(print nl head tail lines grepn grepv lower replace cut uniq cksum tree)

echo "=== 1. Parallel Compile (100% Pure-Ix, ZERO C): LinuxFS, MockFS, Shell, Catalog, Streams & ALL 13 Utilities ==="
run_bg run_ix_compile "$ROOT/demos/IxStreamApps.lean" --no-build \
    --consts IxStreamMod.srcHelloStep,IxStreamMod.srcBigStep,IxStreamMod.upperStep,IxStreamMod.passStep,IxStreamMod.wcStep,IxStreamMod.saveStep,IxStreamMod.catStep,IxStreamMod.grepStep,IxStreamMod.saveDynStep,IxStreamMod.teeStep \
    --equations --out "$TMP/ix_streams.ixe"
run_bg run_ix_compile "$ROOT/demos/IxShellApps.lean" --no-build \
    --consts IxShellMod.ixCatalogStep,IxShellMod.ixShellStep \
    --equations --out "$TMP/ix_shell.ixe"
run_bg run_ix_compile "$ROOT/demos/IxFsServerApps.lean" --no-build \
    --consts IxFsSrvMod.linuxFsStep,IxFsSrvMod.mockFsStep \
    --equations --out "$TMP/ix_fs_srv.ixe"
run_bg run_ix_compile "$ROOT/demos/IxUtilApps.lean" --no-build \
    --consts IxUtilMod.printStep,IxUtilMod.nlStep,IxUtilMod.headStep,IxUtilMod.tailStep,IxUtilMod.linesStep,IxUtilMod.grepnStep,IxUtilMod.grepvStep,IxUtilMod.lowerStep,IxUtilMod.replaceStep,IxUtilMod.cutStep,IxUtilMod.uniqStep,IxUtilMod.cksumStep,IxUtilMod.treeStep \
    --equations --out "$TMP/ix_utils.ixe"
wait_all

run_ixcc_obj() {
    "$IXCC" compile --ixos --replay-only ${IXCC_EXTRA[@]+"${IXCC_EXTRA[@]}"} "$@" >/dev/null
}

run_bg run_ixcc_obj "$TMP/ix_streams.ixe" \
    --root IxStreamMod.srcHelloStep --root IxStreamMod.srcBigStep \
    --root IxStreamMod.upperStep    --root IxStreamMod.passStep \
    --root IxStreamMod.wcStep       --root IxStreamMod.saveStep \
    --root IxStreamMod.catStep      --root IxStreamMod.grepStep \
    --root IxStreamMod.saveDynStep  --root IxStreamMod.teeStep \
    -o "$TMP/ix_streams.o"
run_bg run_ixcc_obj "$TMP/ix_shell.ixe"  --root IxShellMod.ixCatalogStep -o "$TMP/ix_catalog.o"
run_bg run_ixcc_obj "$TMP/ix_shell.ixe"  --root IxShellMod.ixShellStep   -o "$TMP/ix_shell.o"
run_bg run_ixcc_obj "$TMP/ix_fs_srv.ixe" --root IxFsSrvMod.linuxFsStep   -o "$TMP/ix_linux_fs.o"
run_bg run_ixcc_obj "$TMP/ix_fs_srv.ixe" --root IxFsSrvMod.mockFsStep    -o "$TMP/ix_mock_fs.o"
for u in "${UTILS13[@]}"; do
    run_bg run_ixcc_obj "$TMP/ix_utils.ixe" --root "IxUtilMod.${u}Step" -o "$TMP/ix_${u}.o"
done
wait_all

echo "=== 2. Verify Zero-NatLib / Zero-Libc Allowlist on EVERY .o & Pack All .ixsip Packages ==="
for obj in "$TMP/ix_streams.o" "$TMP/ix_catalog.o" "$TMP/ix_shell.o" \
           "$TMP/ix_linux_fs.o" "$TMP/ix_mock_fs.o"; do
    check_zero_natlib_nm "$obj"
done
for u in "${UTILS13[@]}"; do
    check_zero_natlib_nm "$TMP/ix_${u}.o"
done
echo "  PASS: all 18 pure-Ix ELF64 objects passed strict nm -u allowlist (ixos_slab_alloc / ixos_yield ONLY)"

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
for u in "${UTILS13[@]}"; do
    printf "  ix_%-8s %6d bytes\n" "${u}.ixsip" "$(stat -c%s "$STORE/ix_${u}.ixsip")"
done

"$PACK" pack "$TMP/ix_catalog.o" -o "$TMP/ix_catalog.ixsip" --init cx_init \
    --entry "cx_IxShellMod_ixCatalogStep.placed=$CATALOG_ADDR:actor" \
    --param "chan-recv:$CAT_REQ_T" --param "chan-send:$CAT_RESP_T" >/dev/null
"$PACK" pack "$TMP/ix_shell.o" -o "$TMP/ix_shell.ixsip" --init cx_init \
    --entry "cx_IxShellMod_ixShellStep.placed=$SHELL_ADDR:actor" >/dev/null
"$PACK" pack "$TMP/ix_linux_fs.o" -o "$TMP/linux_fs.ixsip" --init cx_init \
    --entry "cx_IxFsSrvMod_linuxFsStep.placed=$FS_SRV_ADDR:actor" >/dev/null
"$PACK" pack "$TMP/ix_mock_fs.o" -o "$TMP/mock_fs.ixsip" --init cx_init \
    --entry "cx_IxFsSrvMod_mockFsStep.placed=$MOCK_FS_ADDR:actor" \
    --param "chan-recv:$FS_REQ_T" --param "chan-send:$FS_RESP_T" >/dev/null
echo "Packed 100% pure-Ix LinuxFS & MockFS: linux_fs.ixsip ($(stat -c%s "$TMP/linux_fs.ixsip")B), mock_fs.ixsip ($(stat -c%s "$TMP/mock_fs.ixsip")B)"

# Prepare realistic fixture tree inside host mount (including 10,000B multi-chunk > 4,093B fixture!)
mkdir -p "$MNT/docs/sub" "$MNT/src"
printf 'line1 alpha\nline2 alpha beta\nline3 alpha gamma\nline4 delta\nline5 epsilon\n' > "$MNT/notes.txt"
printf 'INFO boot\nWARN disk 80pct\nINFO ready\nWARN retry 1\nERROR timeout\nWARN retry 2\n' > "$MNT/log.txt"
printf 'Alpha\nALPHA\nDEBUG noise\nBeta\nbeta\nAlpha\n' > "$MNT/dups.txt"
printf 'id,name,role\n1,alice,admin\n2,bob,agent\n3,carol,auditor\n' > "$MNT/data.csv"
printf 'foobar' > "$MNT/foobar.txt"
printf 'readme\n' > "$MNT/docs/README.md"
printf 'nested\n' > "$MNT/docs/sub/deep.txt"
printf 'fn main() {}\n' > "$MNT/src/main.rs"
for _ in $(seq 1 500); do printf 'IxOS Util Stream 42\n'; done > "$MNT/big_utils.txt"
for _ in $(seq 1 500); do printf 'ixos util stream 42\n'; done > "$TMP/expected_big_lower.txt"

echo "=== 3. Running Live 4-Core $(basename "$DAEMON") Walkthrough Exercising ALL 13 Pure-Ix Utilities (ZERO C!) ==="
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
# 2. `ix-tree` on real RO LinuxFS tree + virtual MockFS (100% pure-Ix FS drivers!)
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
#    Also save the exact transformed bytes to verify FNV-1a hash & exact bytes on disk:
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
# 11. Multi-chunk (> 4,093B) 10,000B streaming transform + disk save + streaming FNV-1a checksum
send_cmd "pipe ix-cat big_utils.txt -> ix-lower -> ix-save-to big_lower.txt --rw"
sleep 0.55
send_cmd "pipe ix-cat big_lower.txt -> ix-cksum"
sleep 0.45
# 12. Adversarial fail-closed checks: missing 2nd arg, 0-indexed field, and `lock` RO refusal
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
echo "=== 4. Zero-Leak MEMSTAT & Exact Real Host Disk Byte Verification ==="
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

# Verify exact disk bytes (including trailing '\n'!) produced by multi-stage pure-Ix pipelines
printf 'line2 ALPHA beta\nline3 ALPHA gamma\nline4 delta\n' | cmp -s - "$MNT/edited.txt" || {
    echo "FAIL: edited.txt exact byte mismatch" >&2
    exit 1
}
printf 'alpha\nbeta\nalpha\n' | cmp -s - "$MNT/cleaned.txt" || {
    echo "FAIL: cleaned.txt exact byte mismatch" >&2
    exit 1
}
printf '1: line1 alpha\n2: line2 alpha beta\n3: line3 alpha gamma\n4: line4 delta\n5: line5 epsilon\n' \
    | cmp -s - "$MNT/numbered.txt" || {
    echo "FAIL: numbered.txt exact byte mismatch" >&2
    exit 1
}
cmp -s "$TMP/expected_big_lower.txt" "$MNT/big_lower.txt" || {
    echo "FAIL: big_lower.txt exact 10,000B multi-chunk byte mismatch" >&2
    exit 1
}

[[ ! -e "$MNT/blocked.txt" ]]
[[ ! -e "$MNT/denied.txt" ]]

# Compute exact expected FNV-1a 64-bit hashes via python3
fnv64_summary() {
    python3 -c '
import sys
data = open(sys.argv[1], "rb").read()
h = 0xcbf29ce484222325
for b in data:
    h = ((h ^ b) * 0x00000100000001b3) & 0xffffffffffffffff
print(f"{h:016x}  {len(data)}B  {data.count(10)}L")
' "$1"
}

CLEANED_HASH="$(fnv64_summary "$MNT/cleaned.txt")"
NUMBERED_HASH="$(fnv64_summary "$MNT/numbered.txt")"
BIG_LOWER_HASH="$(fnv64_summary "$MNT/big_lower.txt")"

for expected in \
    "[ix:xfm-pair]" \
    "StreamIn + StreamConfig(pair) -> StreamOut" \
    "[store] fetching 'ix_tree.ixsip'" \
    "  +- big_utils.txt (10000B)" \
    "  +- docs/" \
    "    +- sub/" \
    "      +- deep.txt (7B)" \
    "    +- README.md (7B)" \
    "  +- src/" \
    "    +- main.rs (13B)" \
    "3 dirs, 9 files" \
    "actor-log tag=714 v0=3 v1=9" \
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
    "[pipe-done] ix-cat=0 ix-lower=0 ix-save-to=0" \
    "$BIG_LOWER_HASH" \
    "error: stage 'ix-lines' requires two arguments" \
    "denied: shell session is locked read-only (cannot grant --rw)"; do
    if ! grep -Fq -- "$expected" "$DAEMON_LOG"; then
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
echo "=== ALL 13 PURE-IX IXOS SHELL UTILITIES E2E DEMO PASSED (100% PURE IX, ZERO C, 0 LEAKS) ==="
