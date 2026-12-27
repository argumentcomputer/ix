#!/usr/bin/env bash
set -euo pipefail

# Interactive & Scripted IxOS Shell + Catalog SIP Demo (`run_shell_demo.sh`).
#
# Usage:
#   bash IxOS/demos/run_shell_demo.sh                # automated scripted walkthrough + 0-leak check
#   bash IxOS/demos/run_shell_demo.sh --interactive  # live interactive `ixos>` prompt in your terminal

INTERACTIVE=0
if [[ "${1:-}" == "--interactive" ]]; then
    INTERACTIVE=1
fi

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BIN="$ROOT/.lake/build/bin"
DAEMON="${IXOSD_BIN:-$BIN/ixosd}"
TMP="$(mktemp -d /tmp/ixos-shell.XXXXXX)"
SOCK="$TMP/ixosd.sock"
DAEMON_PID=""

cleanup() {
    if [[ -n "$DAEMON_PID" ]] && kill -0 "$DAEMON_PID" 2>/dev/null; then
        "$BIN/ixosctl" --socket "$SOCK" shutdown >/dev/null 2>&1 || kill "$DAEMON_PID" 2>/dev/null || true
        wait "$DAEMON_PID" 2>/dev/null || true
    fi
    rm -rf "$TMP"
}
trap cleanup EXIT

CFLAGS="-O2 -ffreestanding -fno-builtin -fno-stack-protector -mno-red-zone -fno-asynchronous-unwind-tables -fno-optimize-sibling-calls -fno-jump-tables -fPIE -I $ROOT/tender"

HELLO_ADDR="1111111111111111111111111111111111111111111111111111111111111111"
FIB_ADDR="3333333333333333333333333333333333333333333333333333333333330001"
PRIMES_ADDR="3333333333333333333333333333333333333333333333333333333333330002"
COUNT_ADDR="3333333333333333333333333333333333333333333333333333333333330003"
SLEEP_ADDR="3333333333333333333333333333333333333333333333333333333333330004"

SHELL_ADDR="4444444444444444444444444444444444444444444444444444444444440001"
CATALOG_ADDR="4444444444444444444444444444444444444444444444444444444444440002"
LEANFIB_ADDR="5555555555555555555555555555555555555555555555555555555555550001"
CAT_REQ_TYPE="000000000000c001000000000000000000000000000000000000000000000001"
CAT_RESP_TYPE="000000000000c002000000000000000000000000000000000000000000000002"

REPO_ROOT="$(cd "$ROOT/.." && pwd)"
IX_BIN="$REPO_ROOT/.lake/build/bin/ix"
IXCC_BIN="$REPO_ROOT/IxCC/.lake/build/bin/ixcc"
HAVE_LEANFIB=0

echo "=== Compiling hello.ixsip, apps.ixsip, and shell_demo.ixsip ==="
cc -c $CFLAGS "$ROOT/demos/hello_sip.c" -o "$TMP/hello.o"
"$BIN/ixos-compile" pack "$TMP/hello.o" -o "$TMP/hello.ixsip" \
    --entry "hello_main=$HELLO_ADDR:monadic" >/dev/null

cc -c $CFLAGS "$ROOT/demos/apps_sip.c" -o "$TMP/apps.o"
"$BIN/ixos-compile" pack "$TMP/apps.o" -o "$TMP/apps.ixsip" \
    --entry "fib=$FIB_ADDR:monadic" \
    --entry "primes=$PRIMES_ADDR:monadic" \
    --entry "countdown=$COUNT_ADDR:monadic" \
    --entry "sleeper=$SLEEP_ADDR:monadic" >/dev/null

cc -c $CFLAGS "$ROOT/demos/shell_demo_sip.c" -o "$TMP/shell_demo.o"
"$BIN/ixos-compile" pack "$TMP/shell_demo.o" -o "$TMP/shell_demo.ixsip" \
    --entry "shell=$SHELL_ADDR:monadic" \
    --entry "catalog=$CATALOG_ADDR:monadic" >/dev/null

mkdir -p "$TMP/store"
if [[ -x "$IX_BIN" && -x "$IXCC_BIN" ]]; then
    echo "=== Compiling LeanStepApps.fibStep directly via ix -> ixcc (ZERO C!) into Store dir ==="
    "$IX_BIN" compile --no-build --consts LeanStepApps.fibStep --equations \
        --out "$TMP/lean_fib.ixe" "$ROOT/demos/LeanStepApps.lean" >/dev/null
    "$IXCC_BIN" compile "$TMP/lean_fib.ixe" --root LeanStepApps.fibStep \
        -o "$TMP/lean_fib.o" >/dev/null
    "$BIN/ixos-compile" pack "$TMP/lean_fib.o" -o "$TMP/store/lean_fib.ixsip" \
        --entry "cx_LeanStepApps_fibStep=$LEANFIB_ADDR:step" --init cx_init >/dev/null
    HAVE_LEANFIB=1
fi

bootstrap_runtime() {
    for _ in $(seq 1 50); do [[ -S "$SOCK" ]] && break; sleep 0.05; done
    "$BIN/ixosctl" --socket "$SOCK" account 1000 48 100 >/dev/null
    "$BIN/ixosctl" --socket "$SOCK" load "$TMP/hello.ixsip" >/dev/null
    "$BIN/ixosctl" --socket "$SOCK" load "$TMP/apps.ixsip" >/dev/null
    "$BIN/ixosctl" --socket "$SOCK" load "$TMP/shell_demo.ixsip" >/dev/null
    # Deliberately do NOT pre-load lean_fib.ixsip: the Shell SIP fetches it on demand
    # from the Store SIP over zero-copy IPC and loads it via `ixos_load_code`!
    "$BIN/ixosctl" --socket "$SOCK" spawn-bidir 0 \
        "$SHELL_ADDR" "$CATALOG_ADDR" "$CAT_REQ_TYPE" "$CAT_RESP_TYPE" 8 >/dev/null
}

if [[ "$INTERACTIVE" -eq 1 ]]; then
    echo "=== Starting interactive 4-core IxOS runtime + Shell SIP + Catalog/Store SIP ==="
    bootstrap_runtime &
    "$DAEMON" --cores 4 --slabs 64 --socket "$SOCK" --store-dir "$TMP/store" --dev-allow-unsigned &
    DAEMON_PID=$!
    # Wait until the Shell SIP exits (`quit` or Ctrl-D), then shut down ixosd cleanly.
    sleep 0.5
    while "$BIN/ixosctl" --socket "$SOCK" ps 2>/dev/null | grep -q "sip=0 .*running\|sip=0 .*runnable\|sip=0 .*blocked"; do
        sleep 0.2
    done
    "$BIN/ixosctl" --socket "$SOCK" memstat
    "$BIN/ixosctl" --socket "$SOCK" shutdown
    wait "$DAEMON_PID"
    DAEMON_PID=""
    exit 0
fi

echo "=== Starting 4-core ixosd with Shell SIP (sip=0) + Catalog/Store SIP (sip=1) ==="
DAEMON_LOG="$TMP/daemon.log"
mkfifo "$TMP/in.fifo"
# Keep FIFO open for writing on fd 3 while ixosd reads from it as stdin.
"$DAEMON" --cores 4 --slabs 64 --socket "$SOCK" --store-dir "$TMP/store" --dev-allow-unsigned < "$TMP/in.fifo" > >(tee "$DAEMON_LOG") 2>&1 &
DAEMON_PID=$!
exec 3>"$TMP/in.fifo"

bootstrap_runtime
sleep 0.15

send_cmd() {
    echo "$1"
    printf '%s\n' "$1" >&3
    sleep 0.2
}

send_cmd "ls"
send_cmd "search math"
send_cmd "which fib"
send_cmd "fib 15"
send_cmd "pri 1000"
send_cmd "$FIB_ADDR 12"
send_cmd "hello"
if [[ "$HAVE_LEANFIB" -eq 1 ]]; then
    send_cmd "search certified"
    send_cmd "leanfib 50"
    send_cmd "leanfib 20"
fi
send_cmd "unloaded"
send_cmd "alias f fib"
send_cmd "f 20"
send_cmd "countdown 1 3"
send_cmd "countdown 2 3"
send_cmd "sleeper 42"
sleep 0.15
echo "--- Checking live sleeper slab usage before killing it from inside the Shell SIP ---"
"$BIN/ixosctl" --socket "$SOCK" memstat
SLEEPER_SID=$(( HAVE_LEANFIB == 1 ? 11 : 9 ))
send_cmd "kill $SLEEPER_SID"
send_cmd "wait"
send_cmd "quit"
exec 3>&-
sleep 0.25

echo ""
echo "=== Final PS & MEMSTAT after Shell + Catalog + all child SIPs exit ==="
"$BIN/ixosctl" --socket "$SOCK" ps
MEM=$("$BIN/ixosctl" --socket "$SOCK" memstat)
echo "$MEM"
if [[ "$MEM" != *"totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0"* ]]; then
    echo "FAIL: expected all 64 slabs reclaimed with 0 leaks! Got: $MEM"
    exit 1
fi

"$BIN/ixosctl" --socket "$SOCK" shutdown
wait "$DAEMON_PID"
DAEMON_PID=""

for expected in \
    "fib(15) = 610" \
    "primes(<= 1000) = 168" \
    "NOT loaded in the Monitor or Store" \
    "killed sip=$SLEEPER_SID"; do
    if ! grep -Fq "$expected" "$DAEMON_LOG"; then
        echo "FAIL: missing expected shell output: $expected"
        exit 1
    fi
done
if [[ "$HAVE_LEANFIB" -eq 1 ]]; then
    for expected in \
        "fetching 'lean_fib.ixsip' from Store SIP..." \
        "dynamically loaded 'leanfib'" \
        "lean-fib = 12586269025" \
        "lean-fib = 6765"; do
        if ! grep -Fq "$expected" "$DAEMON_LOG"; then
            echo "FAIL: missing expected dynamic leanfib output: $expected"
            exit 1
        fi
    done
fi
echo "=== SHELL + CATALOG SEARCH-AND-SPAWN DEMO PASSED ==="
