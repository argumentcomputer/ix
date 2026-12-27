#!/usr/bin/env bash
set -euo pipefail

# 100% Pure-Ix `ix-coreutils` Wave 2 + Wave 3 End-to-End Verification Demo
# (`run_ixos_coreutils_demo.sh`)
#
# Compiles 100% pure-Ix LinuxFS & MockFS (`IxFsServerApps.lean`), Shell & Catalog
# (`IxShellApps.lean`), Streams (`IxStreamApps.lean`), and ALL 18 Wave 2/3 pure-Ix
# `ix-coreutils` + `ix-print`/`ix-uniq` (`IxUtilApps.lean` -> `ix` -> `ixcc --ixos --replay-only`
# -> individual `.ixsip` packages in Store, ZERO C anywhere!), verifies per-symbol `nm -u`
# allowlist (`ixos_slab_alloc` / `ixos_yield` ONLY) on EVERY compiled object file, and runs a
# live 4-core `ixosd` walkthrough through the 100% pure-Ix Capability Shell exercising all 49
# paginated catalog entries (`apps`), all 18 coreutils, multi-stage concurrent pipelines,
# > 4,093B multi-chunk `PF_R` streaming/copy/cmp, host RO/RW mounts (including host `ix-du`),
# virtual MockFS, fail-closed RO/EACCES/EINVAL/lock checks, exact byte-for-byte disk
# verification (`cmp`), and strict 0-leak `memstat`.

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

UTILS18=(concat append echo touch cp mkdirp rmr hexdump count du rg find cmp diff dellines bytes tr sort)
ALL_UTIL_STEPS="IxUtilMod.printStep,IxUtilMod.uniqStep"
for u in "${UTILS18[@]}"; do
    ALL_UTIL_STEPS="${ALL_UTIL_STEPS},IxUtilMod.${u}Step"
done

echo "=== 1. Parallel Compile (100% Pure-Ix, ZERO C): LinuxFS, MockFS, Shell, Catalog, Streams & ALL 18 Coreutils ==="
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
    --consts "$ALL_UTIL_STEPS" \
    --equations --out "$TMP/ix_coreutils.ixe"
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
for u in print uniq "${UTILS18[@]}"; do
    run_bg run_ixcc_obj "$TMP/ix_coreutils.ixe" --root "IxUtilMod.${u}Step" -o "$TMP/ix_${u}.o"
done
wait_all

echo "=== 2. Verify Zero-NatLib / Zero-Libc Allowlist on EVERY .o & Pack All Coreutils .ixsip Packages ==="
for obj in "$TMP/ix_streams.o" "$TMP/ix_catalog.o" "$TMP/ix_shell.o" \
           "$TMP/ix_linux_fs.o" "$TMP/ix_mock_fs.o"; do
    check_zero_natlib_nm "$obj"
done
for u in print uniq "${UTILS18[@]}"; do
    check_zero_natlib_nm "$TMP/ix_${u}.o"
done
echo "  PASS: all 25 pure-Ix ELF64 objects passed strict nm -u allowlist (ixos_slab_alloc / ixos_yield ONLY)"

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
"$PACK" pack "$TMP/ix_linux_fs.o" -o "$TMP/linux_fs.ixsip" --init cx_init \
    --entry "cx_IxFsSrvMod_linuxFsStep.placed=$FS_SRV_ADDR:actor" >/dev/null
"$PACK" pack "$TMP/ix_mock_fs.o" -o "$TMP/mock_fs.ixsip" --init cx_init \
    --entry "cx_IxFsSrvMod_mockFsStep.placed=$MOCK_FS_ADDR:actor" \
    --param "chan-recv:$FS_REQ_T" --param "chan-send:$FS_RESP_T" >/dev/null
echo "Packed 100% pure-Ix LinuxFS & MockFS: linux_fs.ixsip ($(stat -c%s "$TMP/linux_fs.ixsip")B), mock_fs.ixsip ($(stat -c%s "$TMP/mock_fs.ixsip")B)"

# Prepare fixture tree inside host mount (including 10,000B multi-chunk > 4,093B fixture!)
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
for _ in $(seq 1 500); do printf 'IxOS Core Stream 99\n'; done > "$MNT/big_core.txt"

echo "=== 3. Running Live 4-Core $(basename "$DAEMON") Walkthrough Exercising ALL 49 Catalog Apps & 18 Coreutils (ZERO C!) ==="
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

# 1. Paginated 49-entry `apps` catalog listing + discovery of `coreutils` & profile badges
send_cmd "apps"
sleep 0.6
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

# 5. `ix-cp` (--rw copy, 0-byte copy, 10,000B multi-chunk > 4,093B copy, self-copy EINVAL, RO refusal)
send_cmd "run ix-cp log.txt log_copy.txt --rw"
send_cmd "run ix-cp fresh.txt fresh_copy.txt --rw"
send_cmd "run ix-cp big_core.txt big_core_copy.txt --rw"
sleep 0.35
send_cmd "run ix-cp log.txt log.txt --rw"
send_cmd "run ix-cp log.txt ro_cp.txt"

# 6. `ix-mkdirp` (--rw nested create, idempotent existing, RO refusal)
send_cmd "run ix-mkdirp work/sub/leaf --rw"
send_cmd "run ix-mkdirp work/sub/leaf --rw"
send_cmd "run ix-mkdirp ro_dir/a"
send_cmd 'pipe ix-echo nested_payload\n -> ix-save-to work/sub/leaf/item.txt --rw'

# 7. `ix-du`, `ix-find`, `ix-rg` on default RO host mount AND virtual `--mock`
send_cmd "run ix-du"
sleep 0.3
send_cmd "run ix-du --mock"
send_cmd "run ix-find .rs"
send_cmd "run ix-find hello --mock"
send_cmd "run ix-rg target"
sleep 0.3
send_cmd "run ix-rg overlay --mock"

# 8. `ix-cmp` (small + 10,000B multi-chunk identical exit 0, differ exit 1) & `ix-diff` + multi-chunk `ix-count`
send_cmd "run ix-cmp log.txt log_copy.txt"
send_cmd "run ix-cmp big_core.txt big_core_copy.txt"
sleep 0.25
send_cmd "run ix-cmp v1.txt v2.txt"
send_cmd "run ix-diff log.txt log_copy.txt"
send_cmd "run ix-diff v1.txt v2.txt"
send_cmd "pipe ix-cat big_core.txt -> ix-count"
sleep 0.25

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

# Verify exact disk bytes (including trailing '\n'!) produced by the pure-Ix utilities
printf 'first line\nsecond line\n' | cmp -s - "$MNT/log.txt" || {
    echo "FAIL: log.txt exact byte mismatch" >&2
    exit 1
}
cmp -s "$MNT/log.txt" "$MNT/log_copy.txt" || {
    echo "FAIL: log_copy.txt exact byte mismatch" >&2
    exit 1
}
cmp -s "$MNT/big_core.txt" "$MNT/big_core_copy.txt" || {
    echo "FAIL: big_core_copy.txt exact 10,000B multi-chunk byte mismatch" >&2
    exit 1
}
printf 'alpha\nbravo\ncharlie\ndelta\n' | cmp -s - "$MNT/sorted.txt" || {
    echo "FAIL: sorted.txt exact byte mismatch" >&2
    exit 1
}
printf 'line1\nline5\n' | cmp -s - "$MNT/trimmed.txt" || {
    echo "FAIL: trimmed.txt exact byte mismatch" >&2
    exit 1
}

[[ -f "$MNT/fresh.txt" && ! -s "$MNT/fresh.txt" ]] || { echo "FAIL: fresh.txt should exist and be 0B" >&2; exit 1; }
[[ -f "$MNT/fresh_copy.txt" && ! -s "$MNT/fresh_copy.txt" ]] || { echo "FAIL: fresh_copy.txt should exist and be 0B" >&2; exit 1; }
[[ ! -e "$MNT/work" ]] || { echo "FAIL: work/ should have been deleted by ix-rmr" >&2; exit 1; }
[[ ! -e "$MNT/ro_blocked.txt" && ! -e "$MNT/ro_cp.txt" && ! -e "$MNT/ro_dir" && ! -e "$MNT/locked.txt" ]] || {
    echo "FAIL: RO-refused or locked-refused file unexpectedly exists" >&2
    exit 1
}

for expected in \
    "ix-read" \
    "ix-head" \
    "ix-du" \
    "ix-bytes" \
    "ix-fib" \
    "sleeper" \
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
    "copied 10000B: big_core.txt -> big_core_copy.txt" \
    "[done] 'ix-cp' exited code=22 (EINVAL)" \
    "[done] 'ix-cp' exited code=13 (EACCES)" \
    "[store] fetching 'ix_mkdirp.ixsip'" \
    "created 3 dirs: work/sub/leaf" \
    "exists: work/sub/leaf" \
    "[done] 'ix-mkdirp' exited code=13 (EACCES)" \
    "[store] fetching 'ix_du.ixsip'" \
    "11B  docs/" \
    "18B  src/sub/" \
    "37B  src/" \
    "15B  work/sub/leaf/" \
    "20271B  ./" \
    "total: 20271B  6 dirs  17 files" \
    "actor-log tag=724 v0=20271 v1=17" \
    "21B  ./" \
    "total: 21B  0 dirs  1 files" \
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
    "identical (10000B)" \
    "differ: byte 7, line 2" \
    "[done] 'ix-cmp' exited code=1 (EPERM)" \
    "[store] fetching 'ix_diff.ixsip'" \
    "identical (2 lines)" \
    "-2:beta" \
    "+2:BETA" \
    "+4:inserted" \
    "[done] 'ix-diff' exited code=1 (EPERM)" \
    "500L  2000W  10000B" \
    "[pipe-done] ix-cat=0 ix-count=0" \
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
echo "=== ALL 18 NEW PURE-IX IX-COREUTILS LIVE 4-CORE E2E DEMO PASSED (100% PURE IX, ZERO C, 0 LEAKS) ==="
