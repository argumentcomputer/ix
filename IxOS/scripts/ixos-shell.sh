#!/usr/bin/env bash
set -euo pipefail

# Interactive IxOS Capability Shell Launcher (`ixos-shell.sh`)
#
# Builds and caches ALL 51 catalog `.ixsip` apps (pure-Ix Shell, Catalog/Store,
# LinuxFS/MockFS, 10 stream stages, all 31 `ix-coreutils`, compute apps, and TCP
# networking stages) once under `IxOS/.lake/build/shell-store/`, then launches
# `ixosd-native` (or `ixosd`) directly in the foreground attached to your TTY.
#
# Subsequent launches reuse the cached store and drop into `ixos [/:rw]>` in <1s.
#
# Usage:
#   IxOS/scripts/ixos-shell.sh [options]
#
# Options:
#   --mount <dir>           Host directory to mount as `/` (default: $HOME/.ixos/home)
#   --ro, --mount-ro        Mount host directory read-only (tender-enforced)
#   --net-loopback          Enable loopback IPv4/IPv6 NetCap (default)
#   --net-allow-all         Enable loopback + external internet NetCap
#   --net-port-range A:B    Restrict host network ports to [A..B]
#   --no-net                Disable NetCap (100% pure-Ix LinuxFS + Shell, zero C FS/Net)
#   --cores <N>             Worker threads / cores (default: 4)
#   --slabs <N>             64 KiB slab pool size (default: 96)
#   -c, --cmd <commands>    Run semicolon/newline-separated commands non-interactively
#   --rebuild               Force rebuild of the cached 51-app `.ixsip` store
#   --build-only            Build/refresh the cached store and exit without launching
#   -h, --help              Show this help text

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
REPO_ROOT="$(cd "$ROOT/.." && pwd)"
BIN="$ROOT/.lake/build/bin"
CACHE_DIR="$ROOT/.lake/build/shell-store"
STORE="$CACHE_DIR/store"
SYS="$CACHE_DIR/sys"
STAMP_FILE="$CACHE_DIR/.stamp"

MOUNT_DIR=""
MOUNT_RO=0
NET_MODE="loopback"   # loopback | allow-all | none
NET_PORT_RANGE=""
CORES=4
SLABS=96
REBUILD=0
BUILD_ONLY=0
CMD_SCRIPT=""

usage() {
    sed -n '3,28p' "$0" | sed 's/^# \{0,1\}//'
}

while [[ $# -gt 0 ]]; do
    case "$1" in
        --mount)
            [[ $# -ge 2 ]] || { echo "error: --mount requires a directory" >&2; exit 2; }
            MOUNT_DIR="$2"; shift 2 ;;
        --ro|--mount-ro)
            MOUNT_RO=1; shift ;;
        --net-loopback)
            NET_MODE="loopback"; shift ;;
        --net-allow-all)
            NET_MODE="allow-all"; shift ;;
        --net-port-range)
            [[ $# -ge 2 ]] || { echo "error: --net-port-range requires MIN:MAX" >&2; exit 2; }
            NET_PORT_RANGE="$2"; shift 2 ;;
        --no-net)
            NET_MODE="none"; shift ;;
        --cores)
            [[ $# -ge 2 ]] || { echo "error: --cores requires a number" >&2; exit 2; }
            CORES="$2"; shift 2 ;;
        --slabs)
            [[ $# -ge 2 ]] || { echo "error: --slabs requires a number" >&2; exit 2; }
            SLABS="$2"; shift 2 ;;
        -c|--cmd)
            [[ $# -ge 2 ]] || { echo "error: --cmd requires a command string" >&2; exit 2; }
            CMD_SCRIPT="$2"; shift 2 ;;
        --rebuild)
            REBUILD=1; shift ;;
        --build-only)
            BUILD_ONLY=1; shift ;;
        -h|--help)
            usage; exit 0 ;;
        *)
            echo "error: unknown option '$1' (run with --help)" >&2
            exit 2 ;;
    esac
done

if [[ -z "$MOUNT_DIR" ]]; then
    MOUNT_DIR="${IXOS_HOME:-$HOME/.ixos/home}"
fi
if ! [[ "$CORES" =~ ^[0-9]+$ ]] || (( CORES < 1 )); then
    echo "error: --cores must be a positive integer (got '$CORES')" >&2
    exit 2
fi
if ! [[ "$SLABS" =~ ^[0-9]+$ ]] || (( SLABS < 16 )); then
    echo "error: --slabs must be an integer >= 16 (got '$SLABS')" >&2
    exit 2
fi

# Resolve toolchain & runtime binaries (prefer self-hosted native binaries when built)
IX_BIN="$REPO_ROOT/.lake/build/bin/ix-compile"
IX_COMPILE_ARGS=()
if [[ ! -x "$IX_BIN" && -x "$REPO_ROOT/.lake/build/bin/ix" ]]; then
    IX_BIN="$REPO_ROOT/.lake/build/bin/ix"
    IX_COMPILE_ARGS=(compile)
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

if [[ -n "${IXOSD_BIN:-}" ]]; then
    DAEMON="$IXOSD_BIN"
elif [[ -x "$BIN/ixosd-native" ]]; then
    DAEMON="$BIN/ixosd-native"
else
    DAEMON="$BIN/ixosd"
fi
CTL="$BIN/ixosctl"

if [[ ! -x "$DAEMON" || ! -x "$CTL" ]]; then
    echo "error: missing $DAEMON or $CTL (build via 'lake -d IxOS build ixosd ixosctl' or 'bash IxOS/scripts/build_native_ixosd.sh')" >&2
    exit 1
fi

# Real α-invariant 256-bit Ix 0.6.0 B2M16 type hashes (matching `IxOS.Abi`)
FS_REQ_T="1cfa2f781a7bf19205370d8303a0c0794306d6294b9cc4ee8e58e2b487d65935"
FS_RESP_T="46155eca05af60ed123f23ddddcd2762abcf0decfb826702b028a62dbfc42cf4"
NET_REQ_T="dc9234b9a1ab177a8c5a941a6f14646ac76fcb88dd9931b34fe2ad72a202285f"
NET_RESP_T="224b5dd6a983ff28d37a814f41d728f7e93d0bf482a581d9c5c4b630175c6b60"
STREAM_T="c65c047146d953c843359237a630fad3e3d8f21b65641f64efb4ee26fd04b024"
STREAM_CFG_T="6deaf21b6a778d7dfc76b0002d2241b9431dba8fad511b727e90712a1be81285"
CAT_REQ_T="17dea7a719efe59f0c0d43de131b88eb2d2432b4918639984ecfd88aa3245a0b"
CAT_RESP_T="a3bd6ee09ce5ae1b045bbe03e3c1a0babcdc7fbb1d3da231a128a563d19510f6"
NAT_T="000000000000f503000000000000000000000000000000000000000000000003"

# Pinned 256-bit SIP entrypoint addresses (matching `IxOS.Abi`)
FS_SRV_ADDR="000000000000f500000000000000000000000000000000000000000000000001"
MOCK_FS_ADDR="000000000000f500000000000000000000000000000000000000000000000003"
FS_DEFERRED_ADDR="000000000000f500000000000000000000000000000000000000000000000011"
NET_DEFERRED_ADDR="0000000000007e00000000000000000000000000000000000000000000000011"
SHELL_ADDR="4444444444444444444444444444444444444444444444444444444444440001"
CATALOG_ADDR="4444444444444444444444444444444444444444444444444444444444440002"
LAUNCHER_ADDR="4444444444444444444444444444444444444444444444444444444444440099"

FIB_ADDR="3333333333333333333333333333333333333333333333333333333333330001"
PRIMES_ADDR="3333333333333333333333333333333333333333333333333333333333330002"
COUNT_ADDR="3333333333333333333333333333333333333333333333333333333333330003"
SLEEP_ADDR="3333333333333333333333333333333333333333333333333333333333330004"
IX_FIB_ADDR="5555555555555555555555555555555555555555555555555555555555550001"

IX_ANALYZE_ADDR="000000000000a501000000000000000000000000000000000000000000000001"
IX_READER_ADDR="000000000000a501000000000000000000000000000000000000000000000002"
IX_WRITER_ADDR="000000000000a501000000000000000000000000000000000000000000000003"
IX_BIGFILE_ADDR="000000000000a501000000000000000000000000000000000000000000000005"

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

IX_NET_STREAM_SRC_ADDR="000000000000a801000000000000000000000000000000000000000000000003"
IX_NET_STREAM_SINK_ADDR="000000000000a801000000000000000000000000000000000000000000000004"

UTILS31=(
    print nl head tail lines grepn grepv lower replace cut uniq cksum tree
    concat append echo touch cp mkdirp rmr hexdump count du rg find cmp diff dellines bytes tr sort
)

compute_stamp() {
    local files=(
        "$0"
        "$ROOT/demos/IxShellApps.lean"
        "$ROOT/demos/IxFsApps.lean"
        "$ROOT/demos/IxStreamApps.lean"
        "$ROOT/demos/IxUtilApps.lean"
        "$ROOT/demos/IxNetApps.lean"
        "$ROOT/demos/IxFsServerApps.lean"
        "$ROOT/demos/LeanStepApps.lean"
        "$ROOT/demos/linux_fs_sip.c"
        "$ROOT/demos/linux_net_sip.c"
        "$ROOT/demos/apps_sip.c"
        "$ROOT/IxOS/Shell.lean"
        "$ROOT/IxOS/Stream.lean"
        "$ROOT/IxOS/Fs.lean"
        "$ROOT/IxOS/FsCore.lean"
        "$ROOT/IxOS/FsServer.lean"
        "$ROOT/IxOS/Net.lean"
        "$ROOT/IxOS/Abi.lean"
    )
    local util_files=()
    for f in "$ROOT"/IxOS/Util/*.lean; do
        util_files+=("$f")
    done
    sha256sum "${files[@]}" "${util_files[@]}" 2>/dev/null | sha256sum | awk '{print $1}'
}

store_is_ready() {
    [[ -f "$STAMP_FILE" ]] || return 1
    [[ "$(cat "$STAMP_FILE")" == "$1" ]] || return 1
    local req
    for req in \
        "$SYS/ix_shell_net.ixsip" \
        "$SYS/ix_shell_nonet.ixsip" \
        "$SYS/ix_catalog.ixsip" \
        "$SYS/shell_net_launcher.ixsip" \
        "$SYS/linux_fs.ixsip" \
        "$SYS/linux_fs_boot.ixsip" \
        "$SYS/linux_net_boot.ixsip" \
        "$SYS/mock_fs.ixsip" \
        "$SYS/apps.ixsip" \
        "$STORE/ix_streams.ixsip" \
        "$STORE/ix_net_apps.ixsip" \
        "$STORE/ix_reader.ixsip" \
        "$STORE/ix_writer.ixsip" \
        "$STORE/ix_bigfile.ixsip" \
        "$STORE/ix_analyze.ixsip" \
        "$STORE/ix_fib.ixsip"; do
        [[ -f "$req" ]] || return 1
    done
    local u
    for u in "${UTILS31[@]}"; do
        [[ -f "$STORE/ix_${u}.ixsip" ]] || return 1
    done
    return 0
}

build_store() {
    local stamp="$1"
    if [[ ! -x "$IX_BIN" ]]; then
        echo "error: missing ix / ix-compile in $REPO_ROOT/.lake/build/bin (run 'lake build ix' from repo root)" >&2
        exit 1
    fi
    if [[ ! -x "$IXCC" ]]; then
        echo "error: missing $IXCC (build ixcc-native or run 'lake -d IxCC build ixcc')" >&2
        exit 1
    fi
    if [[ ! -x "$PACK" ]]; then
        echo "error: missing $PACK (run 'lake -d IxOS build ixos-compile')" >&2
        exit 1
    fi

    echo "[ixos-shell] Building & caching all 51 catalog .ixsip apps into $CACHE_DIR (one-time)..." >&2
    local STAGE
    STAGE="$(mktemp -d "$ROOT/.lake/build/shell-store.staging.XXXXXX")"
    trap 'rm -rf "${STAGE:-}"' RETURN
    local B_TMP="$STAGE/tmp"
    local B_STORE="$STAGE/store"
    local B_SYS="$STAGE/sys"
    mkdir -p "$B_TMP" "$B_STORE" "$B_SYS"

    export LEAN_PATH="$ROOT/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"

    local MAX_JOBS
    MAX_JOBS="$(nproc 2>/dev/null || echo 4)"
    (( MAX_JOBS > 16 )) && MAX_JOBS=16
    local ACTIVE=0
    local JRC=0

    run_bg() {
        while (( ACTIVE >= MAX_JOBS )); do
            wait -n || JRC=1
            ACTIVE=$((ACTIVE - 1))
        done
        "$@" &
        ACTIVE=$((ACTIVE + 1))
    }

    wait_bg() {
        while (( ACTIVE > 0 )); do
            wait -n || JRC=1
            ACTIVE=$((ACTIVE - 1))
        done
        local rc="$JRC"
        JRC=0
        return "$rc"
    }

    cat > "$B_TMP/ShellNetLauncher.lean" <<'EOF'
import IxOS.Abi
import IxOS.Steward

set_option autoImplicit false

namespace ShellNetLauncherMod

open IxOS.Abi
open IxOS.Steward

abbrev LaunchEvent := CapActorEvent UInt64 UInt64
abbrev LaunchStep (S : Type) := CapActorStep S UInt64 UInt64

inductive St where
  | kickNet
  | waitKickNet
  | kickFs
  | waitKickFs
  | waitSpawnShell
  | done (code : UInt64)

def shellNetLauncherStep (st : St) (ev : LaunchEvent) : LaunchStep St :=
  match st with
  | St.kickNet =>
    CapActorStep.sendChan 5 natWordHash 131075 St.waitKickNet
  | St.waitKickNet =>
    match ev with
    | CapActorEvent.okWord _ =>
      CapActorStep.sendChan 4 natWordHash 1 St.waitKickFs
    | _ => CapActorStep.yield St.kickNet
  | St.kickFs =>
    CapActorStep.sendChan 4 natWordHash 1 St.waitKickFs
  | St.waitKickFs =>
    match ev with
    | CapActorEvent.okWord _ =>
      let args : List DynSpawnArg :=
        [ DynSpawnArg.chanSend 0 fsReqHash
        , DynSpawnArg.chanRecv 1 fsRespHash
        , DynSpawnArg.chanSend 2 netReqHash
        , DynSpawnArg.chanRecv 3 netRespHash ]
      CapActorStep.spawnTypedCaps ixShellAddr capMaskRoot args St.waitSpawnShell
    | _ => CapActorStep.yield St.kickFs
  | St.waitSpawnShell =>
    match ev with
    | CapActorEvent.okWord _ => CapActorStep.exit 0
    | _ => CapActorStep.log 799 1 0 (St.done 1)
  | St.done c =>
    CapActorStep.exit c

end ShellNetLauncherMod
EOF

    cat > "$B_TMP/linux_fs_boot.c" <<'EOF'
#include "linux_fs_sip.c"
uint64_t linux_fs_deferred_main(void *region_base, uint64_t account) {
    struct ixos_msg m;
    for (;;) {
        m.kind = 0ULL; m.value = 0ULL; m.handle = 0ULL;
        int64_t rc = ixos_ipc_recv(4ULL, 4ULL, &m);
        if (rc == 0LL && m.kind == IXOS_MSG_INLINE_WORD) break;
        ixos_yield();
    }
    uint64_t fs_req  = (m.value >> 16) & 0xFFFFULL;
    uint64_t fs_resp = m.value & 0xFFFFULL;
    return linux_fs_main(region_base, fs_req, fs_resp, account);
}
EOF

    cat > "$B_TMP/linux_net_boot.c" <<'EOF'
#include "linux_net_sip.c"
void linux_net_deferred_main(void *region_base, uint64_t account) {
    (void)account;
    struct ixos_msg m;
    for (;;) {
        m.kind = 0ULL; m.value = 0ULL; m.handle = 0ULL;
        int64_t rc = ixos_ipc_recv(5ULL, 4ULL, &m);
        if (rc == 0LL && m.kind == IXOS_MSG_INLINE_WORD) break;
        ixos_yield();
    }
    uint64_t net_req  = (m.value >> 16) & 0xFFFFULL;
    uint64_t net_resp = m.value & 0xFFFFULL;
    linux_net_main(region_base, net_req, net_resp);
}
EOF

    local CFLAGS="-O2 -ffreestanding -fno-builtin -fno-stack-protector -mno-red-zone \
      -fno-asynchronous-unwind-tables -fno-optimize-sibling-calls -fno-jump-tables -fPIE \
      -Wall -Wextra -I$ROOT/tender -I$ROOT/demos"

    local ALL_UTIL_STEPS=""
    local u
    for u in "${UTILS31[@]}"; do
        ALL_UTIL_STEPS="${ALL_UTIL_STEPS:+${ALL_UTIL_STEPS},}IxUtilMod.${u}Step"
    done

    echo "[ixos-shell]   1/3 Compiling Ix modules -> Ixon..." >&2
    run_bg bash -c '"$1" "${@:2}" >/dev/null' _ "$IX_BIN" "${IX_COMPILE_ARGS[@]}" --no-build \
        --consts IxShellMod.ixCatalogStep,IxShellMod.ixShellStep \
        --equations --out "$B_TMP/ix_shell.ixe" "$ROOT/demos/IxShellApps.lean"
    run_bg bash -c '"$1" "${@:2}" >/dev/null' _ "$IX_BIN" "${IX_COMPILE_ARGS[@]}" --no-build \
        --consts IxFsSrvMod.linuxFsStep,IxFsSrvMod.mockFsStep \
        --equations --out "$B_TMP/ix_fs_srv.ixe" "$ROOT/demos/IxFsServerApps.lean"
    run_bg bash -c '"$1" "${@:2}" >/dev/null' _ "$IX_BIN" "${IX_COMPILE_ARGS[@]}" --no-build \
        --consts IxFsMod.analyzeResp,IxFsMod.ixReaderStep,IxFsMod.ixWriterStep,IxFsMod.ixBigFileStep \
        --equations --out "$B_TMP/ixfs.ixe" "$ROOT/demos/IxFsApps.lean"
    run_bg bash -c '"$1" "${@:2}" >/dev/null' _ "$IX_BIN" "${IX_COMPILE_ARGS[@]}" --no-build \
        --consts IxStreamMod.srcHelloStep,IxStreamMod.srcBigStep,IxStreamMod.upperStep,IxStreamMod.passStep,IxStreamMod.wcStep,IxStreamMod.saveStep,IxStreamMod.catStep,IxStreamMod.grepStep,IxStreamMod.saveDynStep,IxStreamMod.teeStep \
        --equations --out "$B_TMP/ix_streams.ixe" "$ROOT/demos/IxStreamApps.lean"
    run_bg bash -c '"$1" "${@:2}" >/dev/null' _ "$IX_BIN" "${IX_COMPILE_ARGS[@]}" --no-build \
        --consts IxNetMod.ixNetStreamSrcStep,IxNetMod.ixNetStreamSinkStep \
        --equations --out "$B_TMP/ix_net_apps.ixe" "$ROOT/demos/IxNetApps.lean"
    run_bg bash -c '"$1" "${@:2}" >/dev/null' _ "$IX_BIN" "${IX_COMPILE_ARGS[@]}" --no-build \
        --consts "$ALL_UTIL_STEPS" \
        --equations --out "$B_TMP/ix_utils.ixe" "$ROOT/demos/IxUtilApps.lean"
    run_bg bash -c '"$1" "${@:2}" >/dev/null' _ "$IX_BIN" "${IX_COMPILE_ARGS[@]}" --no-build \
        --consts LeanStepApps.fibStep \
        --equations --out "$B_TMP/ix_fib.ixe" "$ROOT/demos/LeanStepApps.lean"
    run_bg bash -c '"$1" "${@:2}" >/dev/null' _ "$IX_BIN" "${IX_COMPILE_ARGS[@]}" --no-build \
        --consts ShellNetLauncherMod.shellNetLauncherStep \
        --equations --out "$B_TMP/shell_net_launcher.ixe" "$B_TMP/ShellNetLauncher.lean"
    run_bg cc -c $CFLAGS "$B_TMP/linux_fs_boot.c"  -o "$B_TMP/linux_fs_boot.o"
    run_bg cc -c $CFLAGS "$B_TMP/linux_net_boot.c" -o "$B_TMP/linux_net_boot.o"
    run_bg cc -c $CFLAGS "$ROOT/demos/apps_sip.c"  -o "$B_TMP/apps.o"
    wait_bg

    echo "[ixos-shell]   2/3 Compiling x86-64 SIP objects via $(basename "$IXCC") (parallel x${MAX_JOBS})..." >&2
    run_bg bash -c '"$1" compile --ixos --replay-only "${@:2}" >/dev/null' _ "$IXCC" \
        "$B_TMP/ix_shell.ixe" --root IxShellMod.ixCatalogStep -o "$B_TMP/ix_catalog.o"
    run_bg bash -c '"$1" compile --ixos --replay-only "${@:2}" >/dev/null' _ "$IXCC" \
        "$B_TMP/ix_shell.ixe" --root IxShellMod.ixShellStep -o "$B_TMP/ix_shell.o"
    run_bg bash -c '"$1" compile --ixos --replay-only "${@:2}" >/dev/null' _ "$IXCC" \
        "$B_TMP/ix_fs_srv.ixe" --root IxFsSrvMod.linuxFsStep -o "$B_TMP/ix_linux_fs.o"
    run_bg bash -c '"$1" compile --ixos --replay-only "${@:2}" >/dev/null' _ "$IXCC" \
        "$B_TMP/ix_fs_srv.ixe" --root IxFsSrvMod.mockFsStep -o "$B_TMP/ix_mock_fs.o"
    run_bg bash -c '"$1" compile --ixos --replay-only "${@:2}" >/dev/null' _ "$IXCC" \
        "$B_TMP/shell_net_launcher.ixe" --root ShellNetLauncherMod.shellNetLauncherStep -o "$B_TMP/shell_net_launcher.o"
    run_bg bash -c '"$1" compile --ixos --replay-only "${@:2}" >/dev/null' _ "$IXCC" \
        "$B_TMP/ixfs.ixe" --root IxFsMod.analyzeResp -o "$B_TMP/ix_analyze.o"
    run_bg bash -c '"$1" compile --ixos --replay-only "${@:2}" >/dev/null' _ "$IXCC" \
        "$B_TMP/ixfs.ixe" --root IxFsMod.ixReaderStep -o "$B_TMP/ix_reader.o"
    run_bg bash -c '"$1" compile --ixos --replay-only "${@:2}" >/dev/null' _ "$IXCC" \
        "$B_TMP/ixfs.ixe" --root IxFsMod.ixWriterStep -o "$B_TMP/ix_writer.o"
    run_bg bash -c '"$1" compile --ixos --replay-only "${@:2}" >/dev/null' _ "$IXCC" \
        "$B_TMP/ixfs.ixe" --root IxFsMod.ixBigFileStep -o "$B_TMP/ix_bigfile.o"
    run_bg bash -c '"$1" compile --ixos --replay-only "${@:2}" >/dev/null' _ "$IXCC" \
        "$B_TMP/ix_streams.ixe" \
        --root IxStreamMod.srcHelloStep --root IxStreamMod.srcBigStep \
        --root IxStreamMod.upperStep    --root IxStreamMod.passStep \
        --root IxStreamMod.wcStep       --root IxStreamMod.saveStep \
        --root IxStreamMod.catStep      --root IxStreamMod.grepStep \
        --root IxStreamMod.saveDynStep  --root IxStreamMod.teeStep \
        -o "$B_TMP/ix_streams.o"
    run_bg bash -c '"$1" compile --ixos --replay-only "${@:2}" >/dev/null' _ "$IXCC" \
        "$B_TMP/ix_net_apps.ixe" \
        --root IxNetMod.ixNetStreamSrcStep --root IxNetMod.ixNetStreamSinkStep \
        -o "$B_TMP/ix_net_apps.o"
    run_bg bash -c '"$1" compile --ixos --replay-only "${@:2}" >/dev/null' _ "$IXCC" \
        "$B_TMP/ix_fib.ixe" --root LeanStepApps.fibStep -o "$B_TMP/ix_fib.o"
    for u in "${UTILS31[@]}"; do
        run_bg bash -c '"$1" compile --ixos --replay-only "${@:2}" >/dev/null' _ "$IXCC" \
            "$B_TMP/ix_utils.ixe" --root "IxUtilMod.${u}Step" -o "$B_TMP/ix_${u}.o"
    done
    wait_bg

    echo "[ixos-shell]   3/3 Packing all 51 catalog apps & system SIPs..." >&2
    # System SIPs
    "$PACK" pack "$B_TMP/ix_catalog.o" -o "$B_SYS/ix_catalog.ixsip" --init cx_init \
        --entry "cx_IxShellMod_ixCatalogStep.placed=$CATALOG_ADDR:actor" \
          --param "chan-recv:$CAT_REQ_T" --param "chan-send:$CAT_RESP_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_shell.o" -o "$B_SYS/ix_shell_net.ixsip" --init cx_init \
        --entry "cx_IxShellMod_ixShellStep.placed=$SHELL_ADDR:actor" \
          --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" \
          --param "chan-send:$NET_REQ_T" --param "chan-recv:$NET_RESP_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_shell.o" -o "$B_SYS/ix_shell_nonet.ixsip" --init cx_init \
        --entry "cx_IxShellMod_ixShellStep.placed=$SHELL_ADDR:actor" >/dev/null
    "$PACK" pack "$B_TMP/shell_net_launcher.o" -o "$B_SYS/shell_net_launcher.ixsip" --init cx_init \
        --entry "cx_ShellNetLauncherMod_shellNetLauncherStep.placed=$LAUNCHER_ADDR:actor" >/dev/null
    "$PACK" pack "$B_TMP/ix_linux_fs.o" -o "$B_SYS/linux_fs.ixsip" --init cx_init \
        --entry "cx_IxFsSrvMod_linuxFsStep.placed=$FS_SRV_ADDR:actor" >/dev/null
    "$PACK" pack "$B_TMP/ix_mock_fs.o" -o "$B_SYS/mock_fs.ixsip" --init cx_init \
        --entry "cx_IxFsSrvMod_mockFsStep.placed=$MOCK_FS_ADDR:actor" \
          --param "chan-recv:$FS_REQ_T" --param "chan-send:$FS_RESP_T" >/dev/null
    "$PACK" pack "$B_TMP/linux_fs_boot.o" -o "$B_SYS/linux_fs_boot.ixsip" \
        --entry "linux_fs_deferred_main=$FS_DEFERRED_ADDR:monadic" >/dev/null
    "$PACK" pack "$B_TMP/linux_net_boot.o" -o "$B_SYS/linux_net_boot.ixsip" \
        --entry "linux_net_deferred_main=$NET_DEFERRED_ADDR:monadic" >/dev/null
    "$PACK" pack "$B_TMP/apps.o" -o "$B_SYS/apps.ixsip" \
        --entry "fib=$FIB_ADDR:monadic" \
        --entry "primes=$PRIMES_ADDR:monadic" \
        --entry "countdown=$COUNT_ADDR:monadic" \
        --entry "sleeper=$SLEEP_ADDR:monadic" >/dev/null

    # Store SIPs (FS apps, 10 stream apps, 2 net stream apps, ix-fib, and all 31 ix-coreutils)
    "$PACK" pack "$B_TMP/ix_analyze.o" -o "$B_STORE/ix_analyze.ixsip" --init cx_init \
        --entry "cx_IxFsMod_analyzeResp.placed=$IX_ANALYZE_ADDR:pure" \
          --param "frozen:$FS_RESP_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_reader.o" -o "$B_STORE/ix_reader.ixsip" --init cx_init \
        --entry "cx_IxFsMod_ixReaderStep.placed=$IX_READER_ADDR:actor" \
          --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "chan-send:$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_writer.o" -o "$B_STORE/ix_writer.ixsip" --init cx_init \
        --entry "cx_IxFsMod_ixWriterStep.placed=$IX_WRITER_ADDR:actor" \
          --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "chan-send:$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_bigfile.o" -o "$B_STORE/ix_bigfile.ixsip" --init cx_init \
        --entry "cx_IxFsMod_ixBigFileStep.placed=$IX_BIGFILE_ADDR:actor" \
          --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "chan-send:$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_fib.o" -o "$B_STORE/ix_fib.ixsip" --init cx_init \
        --entry "cx_LeanStepApps_fibStep=$IX_FIB_ADDR:step" >/dev/null

    "$PACK" pack "$B_TMP/ix_streams.o" -o "$B_STORE/ix_streams.ixsip" --init cx_init \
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

    "$PACK" pack "$B_TMP/ix_net_apps.o" -o "$B_STORE/ix_net_apps.ixsip" --init cx_init \
        --entry "cx_IxNetMod_ixNetStreamSrcStep.placed=$IX_NET_STREAM_SRC_ADDR:actor" \
          --param "chan-send:$NET_REQ_T" --param "chan-recv:$NET_RESP_T" \
          --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" \
          --param "chan-send:$NAT_T" --ret "$NAT_T" \
        --entry "cx_IxNetMod_ixNetStreamSinkStep.placed=$IX_NET_STREAM_SINK_ADDR:actor" \
          --param "chan-send:$NET_REQ_T" --param "chan-recv:$NET_RESP_T" \
          --param "chan-recv:$STREAM_T" --param "frozen:$STREAM_CFG_T" \
          --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null

    # All 31 pure-Ix ix-coreutils (Wave 1 + Wave 2 + Wave 3)
    "$PACK" pack "$B_TMP/ix_print.o"    -o "$B_STORE/ix_print.ixsip"    --init cx_init --entry "cx_IxUtilMod_printStep.placed=$IX_PRINT_ADDR:actor"       --param "chan-recv:$STREAM_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_nl.o"       -o "$B_STORE/ix_nl.ixsip"       --init cx_init --entry "cx_IxUtilMod_nlStep.placed=$IX_NL_ADDR:actor"             --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_head.o"     -o "$B_STORE/ix_head.ixsip"     --init cx_init --entry "cx_IxUtilMod_headStep.placed=$IX_HEAD_ADDR:actor"         --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_tail.o"     -o "$B_STORE/ix_tail.ixsip"     --init cx_init --entry "cx_IxUtilMod_tailStep.placed=$IX_TAIL_ADDR:actor"         --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_lines.o"    -o "$B_STORE/ix_lines.ixsip"    --init cx_init --entry "cx_IxUtilMod_linesStep.placed=$IX_LINES_ADDR:actor"       --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_grepn.o"    -o "$B_STORE/ix_grepn.ixsip"    --init cx_init --entry "cx_IxUtilMod_grepnStep.placed=$IX_GREPN_ADDR:actor"       --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_grepv.o"    -o "$B_STORE/ix_grepv.ixsip"    --init cx_init --entry "cx_IxUtilMod_grepvStep.placed=$IX_GREPV_ADDR:actor"       --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_lower.o"    -o "$B_STORE/ix_lower.ixsip"    --init cx_init --entry "cx_IxUtilMod_lowerStep.placed=$IX_LOWER_ADDR:actor"       --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_replace.o"  -o "$B_STORE/ix_replace.ixsip"  --init cx_init --entry "cx_IxUtilMod_replaceStep.placed=$IX_REPLACE_ADDR:actor"   --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_cut.o"      -o "$B_STORE/ix_cut.ixsip"      --init cx_init --entry "cx_IxUtilMod_cutStep.placed=$IX_CUT_ADDR:actor"           --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_uniq.o"     -o "$B_STORE/ix_uniq.ixsip"     --init cx_init --entry "cx_IxUtilMod_uniqStep.placed=$IX_UNIQ_ADDR:actor"         --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_cksum.o"    -o "$B_STORE/ix_cksum.ixsip"    --init cx_init --entry "cx_IxUtilMod_cksumStep.placed=$IX_CKSUM_ADDR:actor"       --param "chan-recv:$STREAM_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_tree.o"     -o "$B_STORE/ix_tree.ixsip"     --init cx_init --entry "cx_IxUtilMod_treeStep.placed=$IX_TREE_ADDR:actor"         --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_concat.o"   -o "$B_STORE/ix_concat.ixsip"   --init cx_init --entry "cx_IxUtilMod_concatStep.placed=$IX_CONCAT_ADDR:actor"     --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_append.o"   -o "$B_STORE/ix_append.ixsip"   --init cx_init --entry "cx_IxUtilMod_appendStep.placed=$IX_APPEND_ADDR:actor"     --param "chan-recv:$STREAM_T" --param "chan-recv:$FS_RESP_T" --param "chan-send:$FS_REQ_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_echo.o"     -o "$B_STORE/ix_echo.ixsip"     --init cx_init --entry "cx_IxUtilMod_echoStep.placed=$IX_ECHO_ADDR:actor"         --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_touch.o"    -o "$B_STORE/ix_touch.ixsip"    --init cx_init --entry "cx_IxUtilMod_touchStep.placed=$IX_TOUCH_ADDR:actor"       --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_cp.o"       -o "$B_STORE/ix_cp.ixsip"       --init cx_init --entry "cx_IxUtilMod_cpStep.placed=$IX_CP_ADDR:actor"             --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_mkdirp.o"   -o "$B_STORE/ix_mkdirp.ixsip"   --init cx_init --entry "cx_IxUtilMod_mkdirpStep.placed=$IX_MKDIRP_ADDR:actor"     --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_rmr.o"      -o "$B_STORE/ix_rmr.ixsip"      --init cx_init --entry "cx_IxUtilMod_rmrStep.placed=$IX_RMR_ADDR:actor"           --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_hexdump.o"  -o "$B_STORE/ix_hexdump.ixsip"  --init cx_init --entry "cx_IxUtilMod_hexdumpStep.placed=$IX_HEXDUMP_ADDR:actor"   --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_count.o"    -o "$B_STORE/ix_count.ixsip"    --init cx_init --entry "cx_IxUtilMod_countStep.placed=$IX_COUNT_ADDR:actor"       --param "chan-recv:$STREAM_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_du.o"       -o "$B_STORE/ix_du.ixsip"       --init cx_init --entry "cx_IxUtilMod_duStep.placed=$IX_DU_ADDR:actor"             --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_rg.o"       -o "$B_STORE/ix_rg.ixsip"       --init cx_init --entry "cx_IxUtilMod_rgStep.placed=$IX_RG_ADDR:actor"             --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_find.o"     -o "$B_STORE/ix_find.ixsip"     --init cx_init --entry "cx_IxUtilMod_findStep.placed=$IX_FIND_ADDR:actor"         --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_cmp.o"      -o "$B_STORE/ix_cmp.ixsip"      --init cx_init --entry "cx_IxUtilMod_cmpStep.placed=$IX_CMP_ADDR:actor"           --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_diff.o"     -o "$B_STORE/ix_diff.ixsip"     --init cx_init --entry "cx_IxUtilMod_diffStep.placed=$IX_DIFF_ADDR:actor"         --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_dellines.o" -o "$B_STORE/ix_dellines.ixsip" --init cx_init --entry "cx_IxUtilMod_dellinesStep.placed=$IX_DELLINES_ADDR:actor" --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_bytes.o"    -o "$B_STORE/ix_bytes.ixsip"    --init cx_init --entry "cx_IxUtilMod_bytesStep.placed=$IX_BYTES_ADDR:actor"       --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_tr.o"       -o "$B_STORE/ix_tr.ixsip"       --init cx_init --entry "cx_IxUtilMod_trStep.placed=$IX_TR_ADDR:actor"             --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
    "$PACK" pack "$B_TMP/ix_sort.o"     -o "$B_STORE/ix_sort.ixsip"     --init cx_init --entry "cx_IxUtilMod_sortStep.placed=$IX_SORT_ADDR:actor"         --param "chan-recv:$STREAM_T" --param "chan-send:$STREAM_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null

    rm -rf "$B_TMP"
    printf '%s\n' "$stamp" > "$STAGE/.stamp"
    rm -rf "$CACHE_DIR"
    mv "$STAGE" "$CACHE_DIR"
    trap - RETURN
    echo "[ixos-shell] Cached 51 catalog apps + system SIPs in $CACHE_DIR." >&2
}

STAMP="$(compute_stamp)"
if [[ "$REBUILD" -eq 1 ]] || ! store_is_ready "$STAMP"; then
    build_store "$STAMP"
fi

if [[ "$BUILD_ONLY" -eq 1 ]]; then
    exit 0
fi

mkdir -p "$MOUNT_DIR"
MOUNT_ABS="$(cd "$MOUNT_DIR" && pwd)"

RUN_TMP="$(mktemp -d /tmp/ixos-shell-run.XXXXXX)"
SOCK="$RUN_TMP/ixosd.sock"
WATCHER_PID=""

cleanup() {
    if [[ -n "$WATCHER_PID" ]] && kill -0 "$WATCHER_PID" 2>/dev/null; then
        kill "$WATCHER_PID" 2>/dev/null || true
        wait "$WATCHER_PID" 2>/dev/null || true
    fi
    if [[ -S "$SOCK" ]]; then
        "$CTL" --socket "$SOCK" shutdown >/dev/null 2>&1 || true
    fi
    rm -rf "$RUN_TMP"
}
trap cleanup EXIT

ACCOUNT_QUOTA=$((SLABS - 8))

bootstrap_and_watch() {
    for _ in $(seq 1 100); do
        [[ -S "$SOCK" ]] && break
        sleep 0.05
    done
    [[ -S "$SOCK" ]] || return 1

    "$CTL" --socket "$SOCK" account 1000 "$ACCOUNT_QUOTA" 100 >/dev/null
    "$CTL" --socket "$SOCK" load "$SYS/mock_fs.ixsip" >/dev/null
    "$CTL" --socket "$SOCK" load "$SYS/apps.ixsip" >/dev/null
    "$CTL" --socket "$SOCK" load "$SYS/ix_catalog.ixsip" >/dev/null

    if [[ "$NET_MODE" == "none" ]]; then
        "$CTL" --socket "$SOCK" load "$SYS/linux_fs.ixsip" >/dev/null
        "$CTL" --socket "$SOCK" load "$SYS/ix_shell_nonet.ixsip" >/dev/null
        "$CTL" --socket "$SOCK" spawn-fs-bidir 0 \
            "$SHELL_ADDR" "$FS_SRV_ADDR" "$FS_REQ_T" "$FS_RESP_T" 8 >/dev/null
    else
        "$CTL" --socket "$SOCK" load "$SYS/linux_fs_boot.ixsip" >/dev/null
        "$CTL" --socket "$SOCK" load "$SYS/linux_net_boot.ixsip" >/dev/null
        "$CTL" --socket "$SOCK" load "$SYS/ix_shell_net.ixsip" >/dev/null
        "$CTL" --socket "$SOCK" load "$SYS/shell_net_launcher.ixsip" >/dev/null

        # sip=0: linux_net_boot (netHolder), sip=1: linux_fs_boot (fsMountHolder), sip=2: launcher
        "$CTL" --socket "$SOCK" spawn-net 0 "$NET_DEFERRED_ADDR" >/dev/null
        "$CTL" --socket "$SOCK" spawn-fs  0 "$FS_DEFERRED_ADDR"  >/dev/null
        "$CTL" --socket "$SOCK" spawn     0 "$LAUNCHER_ADDR"     >/dev/null

        "$CTL" --socket "$SOCK" open-chan 2 1 "$FS_REQ_T"  8 >/dev/null
        "$CTL" --socket "$SOCK" open-chan 1 2 "$FS_RESP_T" 8 >/dev/null
        "$CTL" --socket "$SOCK" open-chan 2 0 "$NET_REQ_T" 8 >/dev/null
        "$CTL" --socket "$SOCK" open-chan 0 2 "$NET_RESP_T" 8 >/dev/null
        "$CTL" --socket "$SOCK" open-chan 2 1 "$NAT_T"     1 >/dev/null
        "$CTL" --socket "$SOCK" open-chan 2 0 "$NAT_T"     1 >/dev/null
    fi

    # Wait until the Shell SIP actually appears in `ps`
    for _ in $(seq 1 100); do
        if "$CTL" --socket "$SOCK" ps 2>/dev/null | grep -Fq "entry=$SHELL_ADDR"; then
            break
        fi
        sleep 0.05
    done

    # Wait until all SIPs exit cleanly (after `quit` or stdin EOF), then shut down daemon
    while "$CTL" --socket "$SOCK" ps 2>/dev/null | grep -Eq 'running|runnable|blocked'; do
        sleep 0.15
    done
    "$CTL" --socket "$SOCK" shutdown >/dev/null 2>&1 || true
}

DAEMON_ARGS=(
    --cores "$CORES"
    --slabs "$SLABS"
    --mount "$MOUNT_ABS"
    --store-dir "$STORE"
    --socket "$SOCK"
    --dev-allow-unsigned
)
if [[ "$MOUNT_RO" -eq 1 ]]; then
    DAEMON_ARGS+=(--mount-ro)
fi
if [[ "$NET_MODE" == "loopback" ]]; then
    DAEMON_ARGS+=(--net-loopback)
elif [[ "$NET_MODE" == "allow-all" ]]; then
    DAEMON_ARGS+=(--net-allow-all)
fi
if [[ -n "$NET_PORT_RANGE" && "$NET_MODE" != "none" ]]; then
    DAEMON_ARGS+=(--net-port-range "$NET_PORT_RANGE")
fi

echo "[ixos-shell] daemon=$(basename "$DAEMON") cores=$CORES slabs=$SLABS mount=$MOUNT_ABS$( [[ $MOUNT_RO -eq 1 ]] && echo ' (ro)' ) net=$NET_MODE" >&2

bootstrap_and_watch &
WATCHER_PID=$!

if [[ -n "$CMD_SCRIPT" ]]; then
    # Convert `;` into newlines and append `quit` so scripted sessions exit cleanly
    {
        printf '%s\n' "$CMD_SCRIPT" | tr ';' '\n' | sed 's/^[[:space:]]*//'
        printf 'quit\n'
    } | "$DAEMON" "${DAEMON_ARGS[@]}"
else
    "$DAEMON" "${DAEMON_ARGS[@]}"
fi
wait "$WATCHER_PID" 2>/dev/null || true
WATCHER_PID=""
