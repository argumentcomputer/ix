#!/usr/bin/env bash
set -euo pipefail

# Capability-Native 100% Pure-Ix Shell + Linux FS + Typed Zero-Copy Streams Demo
#
# Usage:
#   bash IxOS/demos/run_ixos_shell_demo.sh                # automated E2E walkthrough + assertions
#   bash IxOS/demos/run_ixos_shell_demo.sh --interactive  # live `ixos [/:rw]>` TTY prompt!
#
# Demonstrates:
#   1. 100% pure Ix Shell & Catalog/Store SIPs (`IxShellApps.lean` importing `IxOS.Shell` ->
#      `ix` -> `ixcc --ixos` -> `ix_shell.ixsip` + `ix_catalog.ixsip`, ZERO C in Shell or Catalog!)
#      speaking native `IxCC` `FsReq`/`FsResp` and `CatalogReq`/`CatalogResp` (all pinned by
#      real α-invariant 256-bit Ixon v5 hashes!).
#   2. 100% pure Ix FS Server (`IxFsServerApps.lean`: `IxFsSrvMod.linuxFsStep` & `mockFsStep`),
#      FS App, & Typed Zero-Copy Stream Pipeline SIPs (`IxFsApps.lean`, `IxStreamApps.lean`):
#      - All 10 stream stages packed into one > 150 KiB `store/ix_streams.ixsip`, streamed
#        dynamically from the pure-Ix Catalog SIP in 4,093B chunks -> `loadCodeChunks`!
#      - Dynamic runtime parameterization via `PF_R` `StreamConfig` (`ix-cat <file>`,
#        `ix-grep <pattern>`, `ix-save-to <file>`) + zero-copy `PF_R` 1->2 fan-out (`ix-tee`)!
#   3. Strict real-disk verification + 0-leak `memstat` (`free=64 private=0 frozen=0`).

INTERACTIVE=0
if [[ "${1:-}" == "--interactive" ]]; then
    INTERACTIVE=1
fi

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
    echo "error: build ix and ixcc first (lake build ix && lake -d IxCC build ixcc)" >&2
    exit 1
fi
if [[ ! -x "$PACK" || ! -x "$CTL" || ! -x "$DAEMON" ]]; then
    echo "error: missing IxOS binary ($PACK, $CTL, or $DAEMON)" >&2
    exit 1
fi

TMP="$(mktemp -d /tmp/ixos-cap-shell.XXXXXX)"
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
FIB_ADDR="3333333333333333333333333333333333333333333333333333333333330001"
PRIMES_ADDR="3333333333333333333333333333333333333333333333333333333333330002"
COUNT_ADDR="3333333333333333333333333333333333333333333333333333333333330003"
SLEEP_ADDR="3333333333333333333333333333333333333333333333333333333333330004"

IX_ANALYZE_ADDR="000000000000a501000000000000000000000000000000000000000000000001"
IX_READER_ADDR="000000000000a501000000000000000000000000000000000000000000000002"
IX_WRITER_ADDR="000000000000a501000000000000000000000000000000000000000000000003"
IX_PIPE_ADDR="000000000000a501000000000000000000000000000000000000000000000004"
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
IX_FIB_ADDR="5555555555555555555555555555555555555555555555555555555555550001"

wait_all() {
    local rc=0
    for p in "$@"; do
        wait "$p" || rc=1
    done
    return "$rc"
}

echo "=== 1. Parallel Compile: 100% Pure-Ix Shell, Catalog, LinuxFS, MockFS, FS, Streams (10 stages) & Fib ==="
PIDS=()
( lake -d "$ROOT" env "$IX" compile --no-build \
    --consts IxFsMod.analyzeResp,IxFsMod.ixReaderStep,IxFsMod.ixWriterStep,IxFsMod.ixPipelineStep,IxFsMod.ixBigFileStep \
    --equations --out "$TMP/ixfs.ixe" "$ROOT/demos/IxFsApps.lean" >/dev/null ) & PIDS+=($!)
( lake -d "$ROOT" env "$IX" compile --no-build \
    --consts IxStreamMod.srcHelloStep,IxStreamMod.srcBigStep,IxStreamMod.upperStep,IxStreamMod.passStep,IxStreamMod.wcStep,IxStreamMod.saveStep,IxStreamMod.catStep,IxStreamMod.grepStep,IxStreamMod.saveDynStep,IxStreamMod.teeStep \
    --equations --out "$TMP/ix_streams.ixe" "$ROOT/demos/IxStreamApps.lean" >/dev/null ) & PIDS+=($!)
( lake -d "$ROOT" env "$IX" compile --no-build \
    --consts IxShellMod.ixCatalogStep,IxShellMod.ixShellStep \
    --equations --out "$TMP/ix_shell.ixe" "$ROOT/demos/IxShellApps.lean" >/dev/null ) & PIDS+=($!)
( lake -d "$ROOT" env "$IX" compile --no-build \
    --consts IxFsSrvMod.linuxFsStep,IxFsSrvMod.mockFsStep \
    --equations --out "$TMP/ix_fs_srv.ixe" "$ROOT/demos/IxFsServerApps.lean" >/dev/null ) & PIDS+=($!)
( "$IX" compile --no-build --consts LeanStepApps.fibStep --equations \
    --out "$TMP/ix_fib.ixe" "$ROOT/demos/LeanStepApps.lean" >/dev/null ) & PIDS+=($!)
( cc -c $CFLAGS "$ROOT/demos/apps_sip.c"           -o "$TMP/apps.o" ) & PIDS+=($!)
wait_all "${PIDS[@]}"

PIDS=()
( "$IXCC" compile --ixos --replay-only "$TMP/ixfs.ixe" --root IxFsMod.analyzeResp    -o "$TMP/ix_analyze.o" >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ixfs.ixe" --root IxFsMod.ixReaderStep   -o "$TMP/ix_reader.o"  >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ixfs.ixe" --root IxFsMod.ixWriterStep   -o "$TMP/ix_writer.o"  >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ixfs.ixe" --root IxFsMod.ixPipelineStep -o "$TMP/ix_pipe.o"    >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ixfs.ixe" --root IxFsMod.ixBigFileStep  -o "$TMP/ix_bigfile.o" >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ix_streams.ixe" \
    --root IxStreamMod.srcHelloStep --root IxStreamMod.srcBigStep \
    --root IxStreamMod.upperStep    --root IxStreamMod.passStep \
    --root IxStreamMod.wcStep       --root IxStreamMod.saveStep \
    --root IxStreamMod.catStep      --root IxStreamMod.grepStep \
    --root IxStreamMod.saveDynStep  --root IxStreamMod.teeStep \
    -o "$TMP/ix_streams.o" >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ix_shell.ixe" --root IxShellMod.ixCatalogStep -o "$TMP/ix_catalog.o" >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ix_shell.ixe" --root IxShellMod.ixShellStep   -o "$TMP/ix_shell.o"   >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ix_fs_srv.ixe" --root IxFsSrvMod.linuxFsStep  -o "$TMP/ix_linux_fs.o" >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ix_fs_srv.ixe" --root IxFsSrvMod.mockFsStep   -o "$TMP/ix_mock_fs.o"  >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos "$TMP/ix_fib.ixe" --root LeanStepApps.fibStep -o "$TMP/ix_fib.o" >/dev/null ) & PIDS+=($!)
wait_all "${PIDS[@]}"

echo "=== 2. Pack .ixsip Images (Pure-Ix Shell, Catalog, FS, Streams > 100 KiB & Drivers) ==="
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
"$PACK" pack "$TMP/ix_pipe.o" -o "$TMP/ix_pipe.ixsip" --init cx_init \
    --entry "cx_IxFsMod_ixPipelineStep.placed=$IX_PIPE_ADDR:actor" >/dev/null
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
STREAM_SZ="$(stat -c%s "$STORE/ix_streams.ixsip")"
echo "Packed multi-entry pure-Ix stream bundle: ix_streams.ixsip (${STREAM_SZ} bytes)"
if [[ "$STREAM_SZ" -le 65536 ]]; then
    echo "FAIL: expected ix_streams.ixsip > 65536 bytes to exercise > 64 KiB streamed Store loading!"
    exit 1
fi
"$PACK" pack "$TMP/ix_catalog.o" -o "$TMP/ix_catalog.ixsip" --init cx_init \
    --entry "cx_IxShellMod_ixCatalogStep.placed=$CATALOG_ADDR:actor" \
    --param "chan-recv:$CAT_REQ_T" --param "chan-send:$CAT_RESP_T" >/dev/null
"$PACK" pack "$TMP/ix_shell.o" -o "$TMP/ix_shell.ixsip" --init cx_init \
    --entry "cx_IxShellMod_ixShellStep.placed=$SHELL_ADDR:actor" >/dev/null
echo "Packed 100% pure-Ix Shell & Catalog: ix_shell.ixsip ($(stat -c%s "$TMP/ix_shell.ixsip")B), ix_catalog.ixsip ($(stat -c%s "$TMP/ix_catalog.ixsip")B)"
"$PACK" pack "$TMP/ix_fib.o" -o "$STORE/ix_fib.ixsip" \
    --entry "cx_LeanStepApps_fibStep=$IX_FIB_ADDR:step" --init cx_init >/dev/null
"$PACK" pack "$TMP/ix_linux_fs.o" -o "$TMP/linux_fs.ixsip" --init cx_init \
    --entry "cx_IxFsSrvMod_linuxFsStep.placed=$FS_SRV_ADDR:actor" >/dev/null
"$PACK" pack "$TMP/ix_mock_fs.o" -o "$TMP/mock_fs.ixsip" --init cx_init \
    --entry "cx_IxFsSrvMod_mockFsStep.placed=$MOCK_FS_ADDR:actor" \
    --param "chan-recv:$FS_REQ_T" --param "chan-send:$FS_RESP_T" >/dev/null
echo "Packed 100% pure-Ix LinuxFS & MockFS: linux_fs.ixsip ($(stat -c%s "$TMP/linux_fs.ixsip")B), mock_fs.ixsip ($(stat -c%s "$TMP/mock_fs.ixsip")B)"
"$PACK" pack "$TMP/apps.o" -o "$TMP/apps.ixsip" \
    --entry "fib=$FIB_ADDR:monadic" \
    --entry "primes=$PRIMES_ADDR:monadic" \
    --entry "countdown=$COUNT_ADDR:monadic" \
    --entry "sleeper=$SLEEP_ADDR:monadic" >/dev/null

bootstrap_runtime() {
    for _ in $(seq 1 50); do [[ -S "$SOCK" ]] && break; sleep 0.05; done
    "$CTL" --socket "$SOCK" account 1000 56 100 >/dev/null
    "$CTL" --socket "$SOCK" load "$TMP/linux_fs.ixsip"   >/dev/null
    "$CTL" --socket "$SOCK" load "$TMP/mock_fs.ixsip"    >/dev/null
    "$CTL" --socket "$SOCK" load "$TMP/apps.ixsip"       >/dev/null
    "$CTL" --socket "$SOCK" load "$TMP/ix_catalog.ixsip" >/dev/null
    "$CTL" --socket "$SOCK" load "$TMP/ix_shell.ixsip"   >/dev/null
    # Notice: all pure-Ix FS/Stream/Fib apps are NOT pre-loaded — the 100% pure-Ix Shell fetches
    # them dynamically from the 100% pure-Ix Catalog/Store SIP over typed zero-copy IPC!
    "$CTL" --socket "$SOCK" spawn-fs-bidir 0 \
        "$SHELL_ADDR" "$FS_SRV_ADDR" "$FS_REQ_T" "$FS_RESP_T" 8 >/dev/null
}

if [[ "$INTERACTIVE" -eq 1 ]]; then
    echo "=== Starting Interactive IxOS Capability Shell (mount=$MNT) ==="
    bootstrap_runtime &
    "$DAEMON" --cores 4 --slabs 64 --mount "$MNT" --store-dir "$STORE" \
        --socket "$SOCK" --dev-allow-unsigned &
    DAEMON_PID=$!
    sleep 0.5
    while "$CTL" --socket "$SOCK" ps 2>/dev/null | grep -q "sip=0 .*running\|sip=0 .*runnable\|sip=0 .*blocked"; do
        sleep 0.2
    done
    "$CTL" --socket "$SOCK" memstat
    "$CTL" --socket "$SOCK" shutdown
    wait "$DAEMON_PID"
    DAEMON_PID=""
    exit 0
fi

echo "=== 3. Running Automated Capability-Native Shell + 100% Pure Ix FS Walkthrough ==="
mkfifo "$TMP/in.fifo"
"$DAEMON" --cores 4 --slabs 64 --mount "$MNT" --store-dir "$STORE" \
    --socket "$SOCK" --dev-allow-unsigned < "$TMP/in.fifo" > >(tee "$DAEMON_LOG") 2>&1 &
DAEMON_PID=$!
exec 3>"$TMP/in.fifo"

bootstrap_runtime
sleep 0.2

send_cmd() {
    echo "$1"
    printf '%s\n' "$1" >&3
    sleep 0.25
}

send_cmd "caps"
send_cmd "apps"
send_cmd "mkdir docs"
send_cmd "enter docs"
send_cmd "where"
send_cmd "write hello.txt Hello from IxOS Capability Shell!"
send_cmd "write tmp.txt scratch"
send_cmd "mv tmp.txt kept.txt"
send_cmd "rm kept.txt"
send_cmd "ls"
send_cmd "info hello.txt"
send_cmd "read hello.txt"
# Repeat read to observe exact same PF_R page-cache slab pointer!
send_cmd "read hello.txt"
# Zero-copy PF_R handoff from FS page cache -> 100% pure Ix `analyzeResp`!
send_cmd "analyze hello.txt"
# 100% pure Ix reader actor with automatic default RO DirCap(/docs, ro)!
send_cmd "run ix-read"
# Least-privilege test: `run ix-write` without `--rw` gets RO DirCap -> EACCES (13)!
send_cmd "run ix-write"
# Explicit write grant: `run ix-write --rw` creates & verifies real host `docs/ix_note.txt`!
send_cmd "run ix-write --rw"
# Multi-chunk (> 4 KiB) pure Ix I/O: default RO fails closed (EACCES), --rw writes & streams 10KB (3 chunks)!
send_cmd "run ix-bigfile"
send_cmd "run ix-bigfile --rw"
sleep 0.35
send_cmd "ls"
send_cmd "info big_ix.txt"
send_cmd "read ix_note.txt"
# Concurrent Monitor-typed zero-copy streams (`Chan IxOS.Stream.StreamMsg`, cap=2 backpressure):
#   1. First `pipe` dynamically stream-loads > 64 KiB `ix_streams.ixsip` in chunks via `ixos_load_code_chunks`!
send_cmd "pipe ix-src-hello -> ix-upper -> ix-wc"
sleep 0.35
#   2. Zero-copy PF_R ArenaId passthrough over 10KB (3 chunks) with exact EOF checksum!
send_cmd "pipe ix-src-big -> ix-pass -> ix-wc"
sleep 0.35
#   3. Least-privilege default RO sink blocks write with EACCES (13) and tears down cleanly!
send_cmd "pipe ix-src-big -> ix-upper -> ix-save"
sleep 0.35
#   4. Explicit --rw 3-stage concurrent pipeline: Linux FS -> ix-upper -> Linux FS (`out_stream.txt`)!
send_cmd "pipe ix-src-big -> ix-upper -> ix-save --rw"
sleep 0.45
send_cmd "info out_stream.txt"
#   5. Dynamic PF_R StreamConfig parameterization (`ix-cat <file>`, `ix-grep <pat>`, `ix-save-to <file>`)!
send_cmd "pipe ix-cat hello.txt -> ix-upper -> ix-save-to hello_up.txt --rw"
sleep 0.4
send_cmd "read hello_up.txt"
send_cmd "pipe ix-cat big_ix.txt -> ix-grep chunk -> ix-upper -> ix-wc"
sleep 0.55
send_cmd "pipe ix-cat big_ix.txt -> ix-grep NO_SUCH_MATCH -> ix-wc"
sleep 0.45
#   6. Zero-copy PF_R 1->2 fan-out (`ix-tee`): exact same PF_R StreamMsg arena to BOTH `ix-wc` AND `ix-save-to`!
send_cmd "pipe ix-cat big_ix.txt -> ix-upper -> tee (ix-wc, ix-save-to tee_out.txt) --rw"
sleep 0.55
send_cmd "info tee_out.txt"
#   7. Default RO `tee` sink fails closed with EACCES (13) and zero leaks!
send_cmd "pipe ix-cat big_ix.txt -> tee (ix-wc, ix-save-to blocked_tee.txt)"
sleep 0.45
# Per-process FS virtualization: exact same 100% pure Ix `ix-read` wired to MockFS!
send_cmd "run ix-read --mock"
# Compute-only 100% Ix SIP (dynamically loaded from Store, ZERO FS capability)!
send_cmd "find math"
send_cmd "run ix-fib 20"
send_cmd "alias r ix-read"
send_cmd "run r"
# Attenuate the Shell session itself to read-only (`lock`) and confirm writes & --rw are denied!
send_cmd "lock"
send_cmd "write nope.txt blocked"
send_cmd "run ix-write --rw"
send_cmd "pipe ix-src-big -> ix-upper -> ix-save --rw"
send_cmd "up"
send_cmd "where"
send_cmd "wait"
send_cmd "quit"
exec 3>&-
# Wait cleanly for the pure-Ix Shell, Catalog & Linux FS Driver SIPs to finish & release all slabs!
for _ in $(seq 1 300); do
    if grep -Fq "IxOS Capability Shell exited cleanly." "$DAEMON_LOG" && \
       "$CTL" --socket "$SOCK" memstat | grep -q "free=64 private=0"; then
        break
    fi
    sleep 0.1
done

echo ""
echo "=== 4. Zero-C Pure Ix Pipeline (ixPipelineStep <-> IxFsSrvMod.linuxFsStep -> PF_R analyzeResp) ==="
"$CTL" --socket "$SOCK" load "$TMP/ix_pipe.ixsip" >/dev/null
"$CTL" --socket "$SOCK" spawn-fs-bidir 0 \
    "$IX_PIPE_ADDR" "$FS_SRV_ADDR" "$FS_REQ_T" "$FS_RESP_T" 4 \
    "slot=$IX_ANALYZE_ADDR:$FS_RESP_T:$NAT_T" >/dev/null
for _ in $(seq 1 50); do
    if grep -Fq "actor-log tag=402 v0=5 v1=1" "$DAEMON_LOG" && \
       "$CTL" --socket "$SOCK" memstat | grep -q "free=64 private=0"; then
        break
    fi
    sleep 0.05
done

echo ""
echo "=== 5. Final PS, MEMSTAT & Real Linux Host Disk Verification ==="
"$CTL" --socket "$SOCK" ps
MEM="$("$CTL" --socket "$SOCK" memstat)"
echo "$MEM"
if [[ "$MEM" != *"totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0"* ]]; then
    echo "FAIL: expected all 64 slabs reclaimed with 0 leaks! Got: $MEM"
    exit 1
fi

"$CTL" --socket "$SOCK" shutdown
wait "$DAEMON_PID"
DAEMON_PID=""

# Verify real Linux host files persisted cleanly on `--mount`!
[[ "$(cat "$MNT/docs/hello.txt")"   == "Hello from IxOS Capability Shell!" ]]
[[ "$(cat "$MNT/docs/ix_note.txt")" == "Written by 100% pure Ix SIP!" ]]
[[ "$(wc -c < "$MNT/docs/big_ix.txt")" -eq 10000 ]]
[[ "$(wc -l < "$MNT/docs/big_ix.txt")" -eq 500 ]]
[[ "$(wc -w < "$MNT/docs/big_ix.txt")" -eq 2000 ]]
[[ "$(wc -c < "$MNT/docs/out_stream.txt")" -eq 10000 ]]
[[ "$(wc -l < "$MNT/docs/out_stream.txt")" -eq 500 ]]
[[ "$(wc -w < "$MNT/docs/out_stream.txt")" -eq 2000 ]]
[[ "$(head -n 1 "$MNT/docs/out_stream.txt")" == "IXOS PF_R CHUNK 42!" ]]
[[ "$(grep -c '[a-z]' "$MNT/docs/out_stream.txt" || true)" -eq 0 ]]
[[ "$(cat "$MNT/docs/hello_up.txt")" == "HELLO FROM IXOS CAPABILITY SHELL!" ]]
cmp -s "$MNT/docs/out_stream.txt" "$MNT/docs/tee_out.txt"
[[ ! -e "$MNT/docs/blocked_tee.txt" ]]
[[ "$(cat "$MNT/ix_pipe.txt")"      == "IxOS zero-copy PF_R page cache!" ]]
[[ ! -e "$MNT/docs/kept.txt" ]]
[[ ! -e "$MNT/docs/nope.txt" ]]

# Verify exact page-cache hit (two identical PF_R slab pointers across `read` + `analyze`)!
SLAB_PTRS=$(grep -o 'PF_R slab=0x[0-9a-f]\{16\}' "$DAEMON_LOG" | head -n 3 | sort -u | wc -l)
if [[ "$SLAB_PTRS" -ne 1 ]]; then
    echo "FAIL: expected read, repeat read, and pure-Ix analyze to share the EXACT same PF_R slab!"
    grep 'PF_R slab=' "$DAEMON_LOG" || true
    exit 1
fi

for expected in \
    "IxOS Capability Shell (100% Pure Ix) ready" \
    "proto=IxCC.FsReq/FsResp" \
    "Store+Discovery SIP (100% Pure Ix)" \
    "[store] fetching 'ix_analyze.ixsip'" \
    "[store] fetching 'ix_reader.ixsip'" \
    "[store] fetching 'ix_writer.ixsip'" \
    "[store] fetching 'ix_bigfile.ixsip'" \
    "file       33B  hello.txt" \
    "file       28B  ix_note.txt" \
    "file    10000B  big_ix.txt" \
    "path=/docs/big_ix.txt kind=file size=10000B" \
    "bytes=33 words=5 lines=0 sum=2982" \
    "granted DirCap(/docs, ro)" \
    "actor-log tag=201 v0=33 v1=2982" \
    "actor-log tag=202 v0=5 v1=0" \
    "actor-log tag=313 v0=13 v1=0" \
    "'ix-write' exited code=13 (EACCES)" \
    "granted DirCap(/docs, rw)" \
    "actor-log tag=301 v0=28 v1=2216" \
    "'ix-write' exited code=0" \
    "actor-log tag=513 v0=13 v1=0" \
    "'ix-bigfile' exited code=13 (EACCES)" \
    "actor-log tag=501 v0=10000 v1=3" \
    "actor-log tag=502 v0=10000 v1=730000" \
    "actor-log tag=503 v0=2000 v1=500" \
    "'ix-bigfile' exited code=0" \
    "[store] fetching 'ix_streams.ixsip'" \
    "[admit] streamed 'ix_streams.ixsip'" \
    "chunks) -> code=" \
    "actor-log tag=610 v0=33 v1=1" \
    "actor-log tag=620 v0=33 v1=1" \
    "actor-log tag=631 v0=33 v1=2278" \
    "actor-log tag=632 v0=5 v1=0" \
    "actor-log tag=633 v0=1 v1=1" \
    "[pipe-done] ix-src-hello=0 ix-upper=0 ix-wc=0" \
    "actor-log tag=621 v0=10000 v1=3" \
    "actor-log tag=631 v0=10000 v1=730000" \
    "actor-log tag=632 v0=2000 v1=500" \
    "actor-log tag=633 v0=3 v1=1" \
    "[pipe-done] ix-src-big=0 ix-pass=0 ix-wc=0" \
    "actor-log tag=643 v0=13 v1=0" \
    "ix-save=13(EACCES)" \
    "actor-log tag=610 v0=10000 v1=3" \
    "actor-log tag=620 v0=10000 v1=3" \
    "actor-log tag=640 v0=10000 v1=3" \
    "[pipe-done] ix-src-big=0 ix-upper=0 ix-save=0" \
    "path=/docs/out_stream.txt kind=file size=10000B" \
    "HELLO FROM IXOS CAPABILITY SHELL!" \
    "[pipe-done] ix-cat=0 ix-upper=0 ix-save-to=0" \
    "actor-log tag=622 v0=10000" \
    "actor-log tag=631 v0=10000 v1=634000" \
    "[pipe-done] ix-cat=0 ix-grep=0 ix-upper=0 ix-wc=0" \
    "actor-log tag=622 v0=0 v1=0" \
    "actor-log tag=631 v0=0 v1=0" \
    "[pipe-done] ix-cat=0 ix-grep=0 ix-wc=0" \
    "actor-log tag=625 v0=10000 v1=3" \
    "path=/docs/tee_out.txt kind=file size=10000B" \
    "ix-save-to=13(EACCES)" \
    "granted MockFS(virtual-ram, ro)" \
    "actor-log tag=201 v0=21 v1=2017" \
    "fetching 'ix_fib.ixsip'" \
    "lean-fib = 6765" \
    "write denied: shell session is locked read-only" \
    "denied: shell session is locked read-only (cannot grant --rw)" \
    "actor-log tag=401 v0=32 v1=2702" \
    "actor-log tag=402 v0=5 v1=1"; do
    if ! grep -Fq "$expected" "$DAEMON_LOG"; then
        echo "FAIL: missing expected output: $expected"
        exit 1
    fi
done

echo ""
echo "=== CAPABILITY-NATIVE IXOS SHELL + 100% PURE IX FS DEMO PASSED ==="
