#!/usr/bin/env bash
set -euo pipefail

# Stage 2C.4: 100% Pure-Ix Interactive Shell Networking & TCP Stream Pipelines E2E Demo
#
# Usage:
#   bash IxOS/demos/run_ixos_shell_net_demo.sh                # automated E2E walkthrough + assertions
#   bash IxOS/demos/run_ixos_shell_net_demo.sh --interactive  # live networked `ixos [/:rw]>` TTY prompt!
#   IXOSD_BIN=IxOS/.lake/build/bin/ixosd-native bash IxOS/demos/run_ixos_shell_net_demo.sh
#
# Demonstrates:
#   1. 100% pure-Ix Shell (`IxShellApps.lean`), `IxNetApps.lean` (`ix-tcp-src` / `ix-tcp-sink`),
#      `IxStreamApps.lean` (10 zero-copy stream stages), and `IxFsApps.lean` compiled directly
#      via `ix-compile` -> `ixcc compile --ixos --replay-only` -> `ixos-compile pack`.
#   2. Pure-Ix Shell booted with BOTH `FsCap` (`ch0=fsReq, ch1=fsResp` -> `linux_fs_sip`) AND
#      `NetCap` (`ch2=netReq, ch3=netResp` -> `linux_net_sip`) discovered via `getExtChans` (`tag 39`).
#   3. Live interactive Shell networking commands:
#      - `caps`, `net-caps` (inspecting both `DirCap` and `NetCap`)
#      - `http-get <port> /status` (live loopback HTTP/1.1 GET over `NetCap`)
#      - `dns ixos.local <dnsPort>` (valid A -> 127.0.0.42, ttl=60s via attenuated UDP-only NetCap)
#      - `dns evil-loop.local <dnsPort>` (RFC 1035 compression-loop rejection!)
#      - `fetch-run <fetchPort> <wrongHash> <entryHash>` (incremental BLAKE3 mismatch rejected BEFORE admit!)
#      - `fetch-run <fetchPort> <goodHash> <entryHash>` (BLAKE3 verified -> Monitor admit -> live exec!)
#      - `pipe ix-cat hello.txt -> ix-upper -> ix-tcp-sink <sinkPort>` (FS -> uppercase -> TCP)
#      - `pipe ix-tcp-src <srcPort> -> ix-grep HELLO -> ix-save-to net_out.txt --rw` (TCP -> grep -> disk!)
#   4. Clean `quit` shutting down Catalog, Linux FS, Linux Net & Shell with ZERO leaked slabs (`free=64/64`).

INTERACTIVE=0
if [[ "${1:-}" == "--interactive" ]]; then
    INTERACTIVE=1
fi

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
REPO_ROOT="$(cd "$ROOT/.." && pwd)"
BIN="$ROOT/.lake/build/bin"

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

if [[ ! -x "$IX_BIN" ]]; then
    echo "error: missing ix-compile or ix in $REPO_ROOT/.lake/build/bin" >&2
    exit 1
fi
if [[ ! -x "$IXCC" ]]; then
    echo "error: missing $IXCC" >&2
    exit 1
fi
if [[ ! -x "$PACK" || ! -x "$CTL" ]]; then
    echo "error: missing ixos-compile or ixosctl in $BIN" >&2
    exit 1
fi
if [[ ! -x "$DAEMON" ]]; then
    echo "error: missing daemon binary $DAEMON (set IXOSD_BIN or build ixosd)" >&2
    exit 1
fi

export LEAN_PATH="$ROOT/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"

TMP="$(mktemp -d /tmp/ixos-shell-net.XXXXXX)"
SOCK="$TMP/ixosd.sock"
MNT="$TMP/host_mount"
STORE="$TMP/store"
DAEMON_LOG="$TMP/daemon.log"
DAEMON_PID=""
MOCK_PID=""
SENDER_PID=""

cleanup() {
    if [[ -n "$SENDER_PID" ]] && kill -0 "$SENDER_PID" 2>/dev/null; then
        kill "$SENDER_PID" 2>/dev/null || true
        wait "$SENDER_PID" 2>/dev/null || true
    fi
    if [[ -n "$MOCK_PID" ]] && kill -0 "$MOCK_PID" 2>/dev/null; then
        kill "$MOCK_PID" 2>/dev/null || true
        wait "$MOCK_PID" 2>/dev/null || true
    fi
    if [[ -n "$DAEMON_PID" ]] && kill -0 "$DAEMON_PID" 2>/dev/null; then
        "$CTL" --socket "$SOCK" shutdown >/dev/null 2>&1 || kill "$DAEMON_PID" 2>/dev/null || true
        wait "$DAEMON_PID" 2>/dev/null || true
    fi
    rm -rf "$TMP"
}
trap cleanup EXIT

mkdir -p "$MNT" "$STORE"

wait_all() {
    local rc=0
    for p in "$@"; do
        wait "$p" || rc=1
    done
    return "$rc"
}

# Real α-invariant 256-bit prefix of Ix 0.6 B2M16 protocol type hashes (matching `IxOS.Abi`)
FS_REQ_T="1cfa2f781a7bf19205370d8303a0c0794306d6294b9cc4ee8e58e2b487d65935"
FS_RESP_T="46155eca05af60ed123f23ddddcd2762abcf0decfb826702b028a62dbfc42cf4"
NET_REQ_T="dc9234b9a1ab177a8c5a941a6f14646ac76fcb88dd9931b34fe2ad72a202285f"
NET_RESP_T="224b5dd6a983ff28d37a814f41d728f7e93d0bf482a581d9c5c4b630175c6b60"
STREAM_T="c65c047146d953c843359237a630fad3e3d8f21b65641f64efb4ee26fd04b024"
STREAM_CFG_T="6deaf21b6a778d7dfc76b0002d2241b9431dba8fad511b727e90712a1be81285"
CAT_REQ_T="17dea7a719efe59f0c0d43de131b88eb2d2432b4918639984ecfd88aa3245a0b"
CAT_RESP_T="a3bd6ee09ce5ae1b045bbe03e3c1a0babcdc7fbb1d3da231a128a563d19510f6"
NAT_T="000000000000f503000000000000000000000000000000000000000000000003"

# Well-known SIP entrypoint addresses (matching `IxOS.Abi`)
FS_DEFERRED_ADDR="000000000000f500000000000000000000000000000000000000000000000011"
NET_DEFERRED_ADDR="0000000000007e00000000000000000000000000000000000000000000000011"
LAUNCHER_ADDR="4444444444444444444444444444444444444444444444444444444444440099"
SHELL_ADDR="4444444444444444444444444444444444444444444444444444444444440001"
CATALOG_ADDR="4444444444444444444444444444444444444444444444444444444444440002"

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

IX_NET_STREAM_SRC_ADDR="000000000000a801000000000000000000000000000000000000000000000003"
IX_NET_STREAM_SINK_ADDR="000000000000a801000000000000000000000000000000000000000000000004"

REMOTE_SHELL_ENTRY_ADDR="0000000000007e55000000000000000000000000000000000000000000000001"

# Tiny pure-Ix bootstrapper actor: wires `ch0=fsReq, ch1=fsResp, ch2=netReq, ch3=netResp`
# atomically to `ix_shell.ixsip` via `spawnTypedCaps` (`capMaskRoot = 31`) with zero races!
cat > "$TMP/ShellNetLauncher.lean" <<'EOF'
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
    -- Channel 5 is opened LAST by ixosctl; once send succeeds, channels 0..5 all exist!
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

# Deferred-kickoff C wrappers for linux_fs_sip & linux_net_sip (zero libc, zero extra syscalls)
cat > "$TMP/linux_fs_boot.c" <<'EOF'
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

cat > "$TMP/linux_net_boot.c" <<'EOF'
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

# Remote `.ixsip` fetched dynamically over TCP by Shell `fetch-run` (NEVER preloaded!)
cat > "$TMP/remote_shell_hello.c" <<'EOF'
#include "ixos_abi.h"
static const uint64_t IX_NAT_WORD_T[4] = {
    0x000000000000f503ULL, 0ULL, 0ULL, 0x0000000000000003ULL
};
uint64_t remote_shell_hello_main(void *region_base, uint64_t done_cid) {
    (void)region_base;
    const char *msg = "REMOTE_SHELL_FETCH_RUN_OK\n";
    (void)ixos_io(IXOS_IO_WRITE, 1ULL, msg, 26ULL);
    (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 0ULL, 0ULL, IX_NAT_WORD_T);
    return 0ULL;
}
EOF

CFLAGS="-O2 -ffreestanding -fno-builtin -fno-stack-protector -mno-red-zone \
  -fno-asynchronous-unwind-tables -fno-optimize-sibling-calls -fno-jump-tables -fPIE \
  -Wall -Wextra -I$ROOT/tender -I$ROOT/demos"

echo "=== 1. Parallel Compile: 100% Pure-Ix Shell, Catalog, Net Streams, FS & Stream Stages ==="
PIDS=()
( "$IX_BIN" "${IX_COMPILE_ARGS[@]}" --no-build \
    --consts IxShellMod.ixCatalogStep,IxShellMod.ixShellStep \
    --equations --out "$TMP/ix_shell.ixe" "$ROOT/demos/IxShellApps.lean" >/dev/null ) & PIDS+=($!)
( "$IX_BIN" "${IX_COMPILE_ARGS[@]}" --no-build \
    --consts IxNetMod.ixNetStreamSrcStep,IxNetMod.ixNetStreamSinkStep \
    --equations --out "$TMP/ix_net_apps.ixe" "$ROOT/demos/IxNetApps.lean" >/dev/null ) & PIDS+=($!)
( "$IX_BIN" "${IX_COMPILE_ARGS[@]}" --no-build \
    --consts IxStreamMod.srcHelloStep,IxStreamMod.srcBigStep,IxStreamMod.upperStep,IxStreamMod.passStep,IxStreamMod.wcStep,IxStreamMod.saveStep,IxStreamMod.catStep,IxStreamMod.grepStep,IxStreamMod.saveDynStep,IxStreamMod.teeStep \
    --equations --out "$TMP/ix_streams.ixe" "$ROOT/demos/IxStreamApps.lean" >/dev/null ) & PIDS+=($!)
( "$IX_BIN" "${IX_COMPILE_ARGS[@]}" --no-build \
    --consts IxFsMod.analyzeResp,IxFsMod.ixReaderStep,IxFsMod.ixWriterStep,IxFsMod.ixBigFileStep \
    --equations --out "$TMP/ixfs.ixe" "$ROOT/demos/IxFsApps.lean" >/dev/null ) & PIDS+=($!)
( "$IX_BIN" "${IX_COMPILE_ARGS[@]}" --no-build \
    --consts ShellNetLauncherMod.shellNetLauncherStep \
    --equations --out "$TMP/shell_net_launcher.ixe" "$TMP/ShellNetLauncher.lean" >/dev/null ) & PIDS+=($!)
( cc -c $CFLAGS "$TMP/linux_fs_boot.c"      -o "$TMP/linux_fs_boot.o" ) & PIDS+=($!)
( cc -c $CFLAGS "$TMP/linux_net_boot.c"     -o "$TMP/linux_net_boot.o" ) & PIDS+=($!)
( cc -c $CFLAGS -Werror "$TMP/remote_shell_hello.c" -o "$TMP/remote_shell_hello.o" ) & PIDS+=($!)
wait_all "${PIDS[@]}"

PIDS=()
( "$IXCC" compile --ixos --replay-only "$TMP/ix_shell.ixe" --root IxShellMod.ixCatalogStep -o "$TMP/ix_catalog.o" >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ix_shell.ixe" --root IxShellMod.ixShellStep   -o "$TMP/ix_shell.o"   >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ix_net_apps.ixe" \
    --root IxNetMod.ixNetStreamSrcStep --root IxNetMod.ixNetStreamSinkStep \
    -o "$TMP/ix_net_apps.o" >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ix_streams.ixe" \
    --root IxStreamMod.srcHelloStep --root IxStreamMod.srcBigStep \
    --root IxStreamMod.upperStep    --root IxStreamMod.passStep \
    --root IxStreamMod.wcStep       --root IxStreamMod.saveStep \
    --root IxStreamMod.catStep      --root IxStreamMod.grepStep \
    --root IxStreamMod.saveDynStep  --root IxStreamMod.teeStep \
    -o "$TMP/ix_streams.o" >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ixfs.ixe" --root IxFsMod.analyzeResp   -o "$TMP/ix_analyze.o" >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ixfs.ixe" --root IxFsMod.ixReaderStep  -o "$TMP/ix_reader.o"  >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ixfs.ixe" --root IxFsMod.ixWriterStep  -o "$TMP/ix_writer.o"  >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ixfs.ixe" --root IxFsMod.ixBigFileStep -o "$TMP/ix_bigfile.o" >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/shell_net_launcher.ixe" \
    --root ShellNetLauncherMod.shellNetLauncherStep -o "$TMP/shell_net_launcher.o" >/dev/null ) & PIDS+=($!)
wait_all "${PIDS[@]}"

echo "=== 2. Pack .ixsip Modules (Shell, Catalog, Store Stream & TCP Stages, Drivers) ==="
"$PACK" pack "$TMP/ix_catalog.o" -o "$TMP/ix_catalog.ixsip" --init cx_init \
    --entry "cx_IxShellMod_ixCatalogStep.placed=$CATALOG_ADDR:actor" \
      --param "chan-recv:$CAT_REQ_T" --param "chan-send:$CAT_RESP_T" >/dev/null

"$PACK" pack "$TMP/ix_shell.o" -o "$TMP/ix_shell.ixsip" --init cx_init \
    --entry "cx_IxShellMod_ixShellStep.placed=$SHELL_ADDR:actor" \
      --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" \
      --param "chan-send:$NET_REQ_T" --param "chan-recv:$NET_RESP_T" >/dev/null

"$PACK" pack "$TMP/shell_net_launcher.o" -o "$TMP/shell_net_launcher.ixsip" --init cx_init \
    --entry "cx_ShellNetLauncherMod_shellNetLauncherStep.placed=$LAUNCHER_ADDR:actor" >/dev/null

"$PACK" pack "$TMP/ix_net_apps.o" -o "$STORE/ix_net_apps.ixsip" --init cx_init \
    --entry "cx_IxNetMod_ixNetStreamSrcStep.placed=$IX_NET_STREAM_SRC_ADDR:actor" \
      --param "chan-send:$NET_REQ_T" --param "chan-recv:$NET_RESP_T" \
      --param "chan-send:$STREAM_T" --param "frozen:$STREAM_CFG_T" \
      --param "chan-send:$NAT_T" --ret "$NAT_T" \
    --entry "cx_IxNetMod_ixNetStreamSinkStep.placed=$IX_NET_STREAM_SINK_ADDR:actor" \
      --param "chan-send:$NET_REQ_T" --param "chan-recv:$NET_RESP_T" \
      --param "chan-recv:$STREAM_T" --param "frozen:$STREAM_CFG_T" \
      --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null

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

"$PACK" pack "$TMP/ix_analyze.o" -o "$STORE/ix_analyze.ixsip" --init cx_init \
    --entry "cx_IxFsMod_analyzeResp.placed=$IX_ANALYZE_ADDR:pure" \
      --param "frozen:$FS_RESP_T" --param "chan-send:$NAT_T" --ret "$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_reader.o" -o "$STORE/ix_reader.ixsip" --init cx_init \
    --entry "cx_IxFsMod_ixReaderStep.placed=$IX_READER_ADDR:actor" \
      --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "chan-send:$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_writer.o" -o "$STORE/ix_writer.ixsip" --init cx_init \
    --entry "cx_IxFsMod_ixWriterStep.placed=$IX_WRITER_ADDR:actor" \
      --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "chan-send:$NAT_T" >/dev/null
"$PACK" pack "$TMP/ix_bigfile.o" -o "$STORE/ix_bigfile.ixsip" --init cx_init \
    --entry "cx_IxFsMod_ixBigFileStep.placed=$IX_BIGFILE_ADDR:actor" \
      --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" --param "chan-send:$NAT_T" >/dev/null

"$PACK" pack "$TMP/linux_fs_boot.o" -o "$TMP/linux_fs_boot.ixsip" \
    --entry "linux_fs_deferred_main=$FS_DEFERRED_ADDR:monadic" >/dev/null
"$PACK" pack "$TMP/linux_net_boot.o" -o "$TMP/linux_net_boot.ixsip" \
    --entry "linux_net_deferred_main=$NET_DEFERRED_ADDR:monadic" >/dev/null

# Pack the remote `.ixsip` served ONLY over TCP by our mock fetch server (NEVER in `$STORE`!)
"$PACK" pack "$TMP/remote_shell_hello.o" -o "$TMP/remote_shell_hello.ixsip" \
    --entry "remote_shell_hello_main=$REMOTE_SHELL_ENTRY_ADDR:monadic" \
      --param "chan-send:$NAT_T" >/dev/null

# Compute exact 64-hex BLAKE3-256 digest of `remote_shell_hello.ixsip` using tender's `blake3_mini.c`.
cat > "$TMP/b3hex_tool.c" <<'EOF'
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
extern void ixos_blake3_256(const uint8_t *input, size_t len, uint8_t out[32]);
int main(int argc, char **argv) {
    if (argc != 2) return 2;
    FILE *in = fopen(argv[1], "rb");
    if (!in) return 3;
    fseek(in, 0, SEEK_END);
    long sz = ftell(in);
    fseek(in, 0, SEEK_SET);
    if (sz <= 0) { fclose(in); return 4; }
    uint8_t *buf = (uint8_t *)malloc((size_t)sz);
    if (!buf) { fclose(in); return 5; }
    if (fread(buf, 1, (size_t)sz, in) != (size_t)sz) { free(buf); fclose(in); return 6; }
    fclose(in);
    uint8_t d[32];
    ixos_blake3_256(buf, (size_t)sz, d);
    free(buf);
    for (int i = 0; i < 32; i++) printf("%02x", d[i]);
    putchar('\n');
    return 0;
}
EOF
cc -O2 "$TMP/b3hex_tool.c" "$ROOT/tender/blake3_mini.c" -o "$TMP/b3hex_tool"
GOOD_HASH="$("$TMP/b3hex_tool" "$TMP/remote_shell_hello.ixsip")"
# Flip first hex nibble cleanly for adversarial BLAKE3 mismatch check
if [[ "${GOOD_HASH:0:1}" == "0" ]]; then
    WRONG_HASH="f${GOOD_HASH:1}"
else
    WRONG_HASH="0${GOOD_HASH:1}"
fi
echo "  ix_shell.ixsip       = $(stat -c%s "$TMP/ix_shell.ixsip") bytes"
echo "  ix_net_apps.ixsip    = $(stat -c%s "$STORE/ix_net_apps.ixsip") bytes"
echo "  remote_shell_hello   = $(stat -c%s "$TMP/remote_shell_hello.ixsip") bytes | blake3=${GOOD_HASH}"

echo ""
echo "=== 3. Start Local Loopback Mock HTTP/1.1 + DNS + Remote-.ixsip + TCP Sink Servers ==="
cat > "$TMP/mock_servers.py" <<'PY'
import socket, struct, sys, threading

remote_ixsip = open(sys.argv[1], "rb").read()
sink_out_path = sys.argv[2]
ports_env_path = sys.argv[3]

def extract_qname(pkt):
    pos = 12
    labels = []
    while pos < len(pkt):
        ll = pkt[pos]
        pos += 1
        if ll == 0:
            return ".".join(labels).lower(), pos
        if ll > 63 or pos + ll > len(pkt):
            return None, pos
        labels.append(pkt[pos:pos + ll].decode("ascii", errors="ignore"))
        pos += ll
    return None, pos

def serve_http(sock):
    body = b"IXOS-SHELL-HTTP-STATUS-OK!\n"
    resp = (
        b"HTTP/1.1 200 OK\r\n"
        + f"Content-Length: {len(body)}\r\n".encode("ascii")
        + b"Connection: close\r\n\r\n"
        + body
    )
    while True:
        try:
            conn, _ = sock.accept()
        except OSError:
            break
        with conn:
            conn.settimeout(2.0)
            try:
                conn.recv(2048)
            except OSError:
                pass
            conn.sendall(resp)

def serve_dns(sock):
    while True:
        try:
            pkt, addr = sock.recvfrom(1024)
        except OSError:
            break
        if len(pkt) < 16:
            continue
        qname, qend = extract_qname(pkt)
        if not qname or qend + 4 > len(pkt):
            continue
        qtype = struct.unpack("!H", pkt[qend:qend + 2])[0]
        txid = pkt[0:2]
        if qname == "evil-loop.local":
            # Adversarial RFC 1035 self-loop compression pointer [0xC0, 0x0C] at offset 12!
            reply = txid + struct.pack("!HHHHH", 0x8180, 1, 1, 0, 0) + b"\xC0\x0C" + struct.pack("!HH", 1, 1)
        elif qname == "ixos.local" and qtype == 1:
            qsec = pkt[12:qend + 4]
            ans = b"\xC0\x0C" + struct.pack("!HHIH", 1, 1, 60, 4) + bytes([127, 0, 0, 42])
            reply = txid + struct.pack("!HHHHH", 0x8180, 1, 1, 0, 0) + qsec + ans
        else:
            reply = txid + struct.pack("!HHHHH", 0x8183, 0, 0, 0, 0)
        sock.sendto(reply, addr)

def serve_fetch(sock):
    while True:
        try:
            conn, _ = sock.accept()
        except OSError:
            break
        with conn:
            conn.sendall(remote_ixsip)

def serve_sink(sock):
    while True:
        try:
            conn, _ = sock.accept()
        except OSError:
            break
        chunks = []
        with conn:
            while True:
                data = conn.recv(4096)
                if not data:
                    break
                chunks.append(data)
        with open(sink_out_path, "wb") as f:
            f.write(b"".join(chunks))

s_http = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
s_http.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
s_http.bind(("127.0.0.1", 0))
s_http.listen(8)

s_dns = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
s_dns.bind(("127.0.0.1", 0))

s_fetch = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
s_fetch.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
s_fetch.bind(("127.0.0.1", 0))
s_fetch.listen(8)

s_sink = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
s_sink.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
s_sink.bind(("127.0.0.1", 0))
s_sink.listen(8)

# Reserve a free ephemeral port for `ix-tcp-src` to bind on 127.0.0.1.
s_tmp = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
s_tmp.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
s_tmp.bind(("127.0.0.1", 0))
src_port = s_tmp.getsockname()[1]
s_tmp.close()

with open(ports_env_path, "w") as f:
    f.write(f"HTTP_PORT={s_http.getsockname()[1]}\n")
    f.write(f"DNS_PORT={s_dns.getsockname()[1]}\n")
    f.write(f"FETCH_PORT={s_fetch.getsockname()[1]}\n")
    f.write(f"SINK_PORT={s_sink.getsockname()[1]}\n")
    f.write(f"SRC_PORT={src_port}\n")

threads = [
    threading.Thread(target=serve_http, args=(s_http,), daemon=True),
    threading.Thread(target=serve_dns, args=(s_dns,), daemon=True),
    threading.Thread(target=serve_fetch, args=(s_fetch,), daemon=True),
    threading.Thread(target=serve_sink, args=(s_sink,), daemon=True),
]
for t in threads:
    t.start()
for t in threads:
    t.join()
PY

python3 "$TMP/mock_servers.py" "$TMP/remote_shell_hello.ixsip" "$TMP/tcp_sink_received.txt" "$TMP/ports.env" &
MOCK_PID=$!
for _ in $(seq 1 50); do [[ -s "$TMP/ports.env" ]] && break; sleep 0.05; done
if [[ ! -s "$TMP/ports.env" ]]; then
    echo "FAIL: mock servers did not bind ports" >&2
    exit 1
fi
# shellcheck source=/dev/null
source "$TMP/ports.env"
echo "  HTTP=$HTTP_PORT  DNS=$DNS_PORT  FETCH=$FETCH_PORT  TCP_SINK=$SINK_PORT  TCP_SRC=$SRC_PORT"

bootstrap_runtime() {
    for _ in $(seq 1 60); do [[ -S "$SOCK" ]] && break; sleep 0.05; done
    if [[ ! -S "$SOCK" ]]; then
        echo "FAIL: daemon did not open $SOCK" >&2
        return 1
    fi
    "$CTL" --socket "$SOCK" account 1000 56 100 >/dev/null
    "$CTL" --socket "$SOCK" load "$TMP/linux_fs_boot.ixsip"      >/dev/null
    "$CTL" --socket "$SOCK" load "$TMP/linux_net_boot.ixsip"     >/dev/null
    "$CTL" --socket "$SOCK" load "$TMP/ix_catalog.ixsip"         >/dev/null
    "$CTL" --socket "$SOCK" load "$TMP/ix_shell.ixsip"           >/dev/null
    "$CTL" --socket "$SOCK" load "$TMP/shell_net_launcher.ixsip" >/dev/null

    # sip=0: linux_net_sip (netHolder), sip=1: linux_fs_sip (fsMountHolder), sip=2: pure-Ix launcher
    "$CTL" --socket "$SOCK" spawn-net 0 "$NET_DEFERRED_ADDR"     >/dev/null
    "$CTL" --socket "$SOCK" spawn-fs  0 "$FS_DEFERRED_ADDR"      >/dev/null
    "$CTL" --socket "$SOCK" spawn     0 "$LAUNCHER_ADDR"         >/dev/null

    # Open all 6 typed channels deterministically (cid 5 opened LAST triggers launch!)
    "$CTL" --socket "$SOCK" open-chan 2 1 "$FS_REQ_T"  8         >/dev/null
    "$CTL" --socket "$SOCK" open-chan 1 2 "$FS_RESP_T" 8         >/dev/null
    "$CTL" --socket "$SOCK" open-chan 2 0 "$NET_REQ_T" 8         >/dev/null
    "$CTL" --socket "$SOCK" open-chan 0 2 "$NET_RESP_T" 8        >/dev/null
    "$CTL" --socket "$SOCK" open-chan 2 1 "$NAT_T"     1         >/dev/null
    "$CTL" --socket "$SOCK" open-chan 2 0 "$NAT_T"     1         >/dev/null
}

if [[ "$INTERACTIVE" -eq 1 ]]; then
    echo "=== Starting Interactive Networked IxOS Shell (mount=$MNT) ==="
    echo "  Try: caps | net-caps | http-get $HTTP_PORT /status | dns ixos.local $DNS_PORT | dns evil-loop.local $DNS_PORT"
    echo "       fetch-run $FETCH_PORT $GOOD_HASH $REMOTE_SHELL_ENTRY_ADDR"
    bootstrap_runtime &
    "$DAEMON" --cores 4 --slabs 64 --mount "$MNT" --net-loopback --store-dir "$STORE" \
        --socket "$SOCK" --dev-allow-unsigned &
    DAEMON_PID=$!
    sleep 0.5
    while "$CTL" --socket "$SOCK" ps 2>/dev/null | grep -Eq 'running|runnable|blocked'; do
        sleep 0.2
    done
    "$CTL" --socket "$SOCK" memstat
    "$CTL" --socket "$SOCK" shutdown
    wait "$DAEMON_PID"
    DAEMON_PID=""
    exit 0
fi

echo ""
echo "=== 4. Running Automated Networked Pure-Ix Shell Walkthrough on 4-Core $(basename "$DAEMON") ==="
mkfifo "$TMP/in.fifo"
"$DAEMON" --cores 4 --slabs 64 --mount "$MNT" --net-loopback --store-dir "$STORE" \
    --socket "$SOCK" --dev-allow-unsigned < "$TMP/in.fifo" > >(tee "$DAEMON_LOG") 2>&1 &
DAEMON_PID=$!
exec 3>"$TMP/in.fifo"

bootstrap_runtime
for _ in $(seq 1 100); do
    if grep -Fq "IxOS Capability Shell (100% Pure Ix) ready" "$DAEMON_LOG" 2>/dev/null; then
        break
    fi
    sleep 0.05
done

send_cmd() {
    echo "$1"
    printf '%s\n' "$1" >&3
    sleep 0.3
}

send_cmd "caps"
send_cmd "net-caps"
send_cmd "http-get $HTTP_PORT /status"
send_cmd "dns ixos.local $DNS_PORT"
send_cmd "dns evil-loop.local $DNS_PORT"
# Negative control: wrong BLAKE3 digest MUST be rejected BEFORE Monitor admission!
send_cmd "fetch-run $FETCH_PORT $WRONG_HASH $REMOTE_SHELL_ENTRY_ADDR"
# Positive control: exact BLAKE3 digest verified -> admitted -> executed live!
send_cmd "fetch-run $FETCH_PORT $GOOD_HASH $REMOTE_SHELL_ENTRY_ADDR"
sleep 0.4
# Write hello.txt on host --mount and stream FS -> ix-upper -> ix-tcp-sink <SINK_PORT>!
send_cmd "write hello.txt Hello from IxOS Networked Shell!"
send_cmd "pipe ix-cat hello.txt -> ix-upper -> ix-tcp-sink $SINK_PORT"
for _ in $(seq 1 600); do
    if grep -Fq "[pipe-done] ix-cat=0 ix-upper=0 ix-tcp-sink=0" "$DAEMON_LOG" 2>/dev/null; then
        break
    fi
    sleep 0.1
done

# Launch local TCP sender that connects to `ix-tcp-src $SRC_PORT` once it binds & listens!
python3 - "$SRC_PORT" <<'PY' &
import socket, sys, time
port = int(sys.argv[1])
payload = b"noise line one\nHELLO FROM IXOS TCP STREAM!\nnoise line two\n"
for _ in range(1500):
    try:
        s = socket.create_connection(("127.0.0.1", port), timeout=1.0)
        with s:
            s.sendall(payload)
        sys.exit(0)
    except OSError:
        time.sleep(0.02)
sys.exit(1)
PY
SENDER_PID=$!

send_cmd "pipe ix-tcp-src $SRC_PORT -> ix-grep HELLO -> ix-save-to net_out.txt --rw"
wait "$SENDER_PID"
SENDER_PID=""
for _ in $(seq 1 300); do
    if grep -Fq "[pipe-done] ix-tcp-src=0 ix-grep=0 ix-save-to=0" "$DAEMON_LOG" 2>/dev/null; then
        break
    fi
    sleep 0.1
done
send_cmd "read net_out.txt"
send_cmd "quit"
exec 3>&-

for _ in $(seq 1 200); do
    if grep -Fq "IxOS Capability Shell exited cleanly." "$DAEMON_LOG" && \
       "$CTL" --socket "$SOCK" memstat | grep -q "free=64 private=0"; then
        break
    fi
    sleep 0.05
done

echo ""
echo "=== 5. Final PS, MEMSTAT & Real Disk / TCP Output Assertions ==="
"$CTL" --socket "$SOCK" ps
MEM="$("$CTL" --socket "$SOCK" memstat)"
echo "$MEM"
if [[ "$MEM" != *"totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0"* || \
      "$MEM" != *"netDma=0"* ]]; then
    echo "FAIL: expected 0 leaked slabs and netDma=0! Got: $MEM" >&2
    exit 1
fi

"$CTL" --socket "$SOCK" shutdown
wait "$DAEMON_PID"
DAEMON_PID=""

# Verify TCP sink output received by loopback peer matches exact uppercased `hello.txt`!
SINK_GOT="$(cat "$TMP/tcp_sink_received.txt")"
echo "  tcp-sink received: $SINK_GOT"
[[ "$SINK_GOT" == "HELLO FROM IXOS NETWORKED SHELL!" ]]

# Verify `pipe ix-tcp-src -> ix-grep HELLO -> ix-save-to net_out.txt --rw` persisted cleanly on disk!
DISK_GOT="$(cat "$MNT/net_out.txt")"
echo "  net_out.txt on disk: $DISK_GOT"
[[ "$DISK_GOT" == "HELLO FROM IXOS TCP STREAM!" ]]

for expected in \
    "IxOS Capability Shell (100% Pure Ix) ready" \
    "net.cap  = chans=(2,3) proto=IxCC.NetReq/NetResp (use 'net-caps')" \
    "NetCap: backend=linux-sock allowMask=23 (tcp-connect,tcp-listen,udp,ipv6) ports=[1..65535]" \
    "IXOS-SHELL-HTTP-STATUS-OK!" \
    "[http-get 127.0.0.1:${HTTP_PORT} /status -> " \
    "dns ixos.local -> 127.0.0.42 (ttl=60s)" \
    "dns evil-loop.local rejected: malformed response or compression loop" \
    "[fetch-run] BLAKE3 mismatch: expected ${WRONG_HASH} got ${GOOD_HASH} (rejected before admit)" \
    "[fetch-run] BLAKE3 verified (" \
    "REMOTE_SHELL_FETCH_RUN_OK" \
    "[done] '<remote>' exited code=0" \
    "[pipe-done] ix-cat=0 ix-upper=0 ix-tcp-sink=0" \
    "[pipe-done] ix-tcp-src=0 ix-grep=0 ix-save-to=0" \
    "IxOS Capability Shell exited cleanly."; do
    if ! grep -Fq "$expected" "$DAEMON_LOG"; then
        echo "FAIL: missing expected Shell output: $expected" >&2
        exit 1
    fi
done

echo ""
echo "=== STAGE 2C.4 PURE-IX INTERACTIVE SHELL NETWORKING & TCP STREAM PIPELINES DEMO PASSED ==="
