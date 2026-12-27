#!/usr/bin/env bash
set -euo pipefail

# Zero-C End-to-End Lean -> Ixon -> IxCC (Grounded) -> .ixsip -> 4-core ixosd Demo
#
# Compiles FIVE pure Lean `.monadicStep` programs directly to native x86-64 `.ixsip`
# binaries WITHOUT invoking any C compiler, loads them into the living 4-core `ixosd`
# daemon, and exercises:
#   1. `LeanStepApps.fibStep` & `echoStep` (grounded Lean arithmetic + arg parsing + yield)
#   2. `LeanIpcApps.producerStep` & `consumerStep` (two grounded Lean SIPs exchanging
#      zero-copy `PF_R` frozen pointers and unique `!` owned slabs over `Chan a_T`!)
#   3. `LeanIpcApps.launcherStep` (a grounded Lean SIP querying `ixos_lookup_entry` and
#      dynamically spawning `fibStep(30)` and `echoStep("spawned by grounded lean")`!)

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
REPO_ROOT="$(cd "$ROOT/.." && pwd)"
IX="$REPO_ROOT/.lake/build/bin/ix"
IXCC="$REPO_ROOT/IxCC/.lake/build/bin/ixcc"
PACK="$ROOT/.lake/build/bin/ixos-compile"
DAEMON="${IXOSD_BIN:-$ROOT/.lake/build/bin/ixosd}"
CTL="$ROOT/.lake/build/bin/ixosctl"

if [[ ! -x "$IX" ]]; then
    echo "error: missing $IX (build with: nix develop --command lake build ix)" >&2
    exit 1
fi
if [[ ! -x "$IXCC" ]]; then
    echo "error: missing $IXCC (build with: nix develop --command lake -d IxCC build ixcc)" >&2
    exit 1
fi

TMP="$(mktemp -d /tmp/ixos-lean-ixcc.XXXXXX)"
SOCK="$TMP/ixosd.sock"
DAEMON_PID=""

cleanup() {
    if [[ -n "$DAEMON_PID" ]] && kill -0 "$DAEMON_PID" 2>/dev/null; then
        "$CTL" --socket "$SOCK" shutdown >/dev/null 2>&1 || kill "$DAEMON_PID" 2>/dev/null || true
        wait "$DAEMON_PID" 2>/dev/null || true
    fi
    rm -rf "$TMP"
}
trap cleanup EXIT

FIB_ADDR="5555555555555555555555555555555555555555555555555555555555550001"
ECHO_ADDR="5555555555555555555555555555555555555555555555555555555555550002"
PROD_ADDR="5555555555555555555555555555555555555555555555555555555555550003"
CONS_ADDR="5555555555555555555555555555555555555555555555555555555555550004"
LAUNCH_ADDR="5555555555555555555555555555555555555555555555555555555555550005"
LEAN_IPC_TYPE="000000000000f001000000000000000000000000000000000000000000000001"
LEAN_ACK_TYPE="000000000000f002000000000000000000000000000000000000000000000002"
DAEMON_LOG="$TMP/daemon.log"

echo "=== 1. Lean -> Ixon (.ixe) via ix compile (ZERO C!) ==="
"$IX" compile --no-build \
    --consts LeanStepApps.fibStep,LeanStepApps.echoStep \
    --equations --out "$TMP/lean_step.ixe" \
    "$ROOT/demos/LeanStepApps.lean"
"$IX" compile --no-build \
    --consts LeanIpcApps.producerStep,LeanIpcApps.consumerStep,LeanIpcApps.launcherStep \
    --equations --out "$TMP/lean_ipc.ixe" \
    "$ROOT/demos/LeanIpcApps.lean"

echo ""
echo "=== 2. Ixon (.ixe) -> Grounded native x86-64 ELF64 (.o) via ixcc (ZERO C!) ==="
"$IXCC" compile "$TMP/lean_step.ixe" --root LeanStepApps.fibStep -o "$TMP/lean_fib.o" --stats
"$IXCC" compile "$TMP/lean_step.ixe" --root LeanStepApps.echoStep -o "$TMP/lean_echo.o" --stats
"$IXCC" compile "$TMP/lean_ipc.ixe"  --root LeanIpcApps.producerStep -o "$TMP/lean_prod.o" --stats
"$IXCC" compile "$TMP/lean_ipc.ixe"  --root LeanIpcApps.consumerStep -o "$TMP/lean_cons.o" --stats
"$IXCC" compile "$TMP/lean_ipc.ixe"  --root LeanIpcApps.launcherStep -o "$TMP/lean_launch.o" --stats

echo ""
echo "=== 3. Pack all 5 directly into validated .ixsip binaries ==="
"$PACK" pack "$TMP/lean_fib.o"    -o "$TMP/lean_fib.ixsip"    --entry "cx_LeanStepApps_fibStep=$FIB_ADDR:step"       --init cx_init
"$PACK" pack "$TMP/lean_echo.o"   -o "$TMP/lean_echo.ixsip"   --entry "cx_LeanStepApps_echoStep=$ECHO_ADDR:step"     --init cx_init
"$PACK" pack "$TMP/lean_prod.o"   -o "$TMP/lean_prod.ixsip"   --entry "cx_LeanIpcApps_producerStep=$PROD_ADDR:step"  --init cx_init
"$PACK" pack "$TMP/lean_cons.o"   -o "$TMP/lean_cons.ixsip"   --entry "cx_LeanIpcApps_consumerStep=$CONS_ADDR:step"  --init cx_init
"$PACK" pack "$TMP/lean_launch.o" -o "$TMP/lean_launch.ixsip" --entry "cx_LeanIpcApps_launcherStep=$LAUNCH_ADDR:step" --init cx_init

echo ""
echo "=== 4. Load & run all 5 grounded IxCC-compiled Lean SIPs in 4-core ixosd ==="
"$DAEMON" --cores 4 --slabs 64 --socket "$SOCK" --dev-allow-unsigned > >(tee "$DAEMON_LOG") 2>&1 &
DAEMON_PID=$!
for _ in $(seq 1 50); do [[ -S "$SOCK" ]] && break; sleep 0.05; done

"$CTL" --socket "$SOCK" account 1000 32 100
"$CTL" --socket "$SOCK" load "$TMP/lean_fib.ixsip"
"$CTL" --socket "$SOCK" load "$TMP/lean_echo.ixsip"
"$CTL" --socket "$SOCK" load "$TMP/lean_prod.ixsip"
"$CTL" --socket "$SOCK" load "$TMP/lean_cons.ixsip"
"$CTL" --socket "$SOCK" load "$TMP/lean_launch.ixsip"

echo ""
echo "--- (a) Pure-Lean fibStep(10, 20, 66) & echoStep ---"
"$CTL" --socket "$SOCK" spawn 0 "$FIB_ADDR" 10
"$CTL" --socket "$SOCK" spawn 0 "$FIB_ADDR" 20
"$CTL" --socket "$SOCK" spawn 0 "$FIB_ADDR" 66
"$CTL" --socket "$SOCK" spawn 0 "$ECHO_ADDR" hello from certified ixcc lean
sleep 0.3

echo ""
echo "--- (b) Two pure-Lean SIPs exchanging zero-copy FROZEN (PF_R) & OWNED (!) slabs ---"
"$CTL" --socket "$SOCK" spawn-bidir 0 "$PROD_ADDR" "$CONS_ADDR" "$LEAN_IPC_TYPE" "$LEAN_ACK_TYPE" 8
sleep 0.4

echo ""
echo "--- (c) Pure-Lean launcherStep looking up & dynamically spawning fibStep(30) & echoStep ---"
"$CTL" --socket "$SOCK" spawn 0 "$LAUNCH_ADDR"
sleep 0.4

echo ""
echo "=== 5. Final PS, output assertions & MEMSTAT (asserting 0 leaked slabs!) ==="
"$CTL" --socket "$SOCK" ps
MEM=$("$CTL" --socket "$SOCK" memstat)
echo "$MEM"
if [[ "$MEM" != *"totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0"* ]]; then
    echo "FAIL: expected all 64 slabs reclaimed with 0 leaks! Got: $MEM"
    exit 1
fi

"$CTL" --socket "$SOCK" shutdown
wait "$DAEMON_PID"
DAEMON_PID=""

for expected in \
    "lean-fib = 27777890035288" \
    "lean-fib = 832040" \
    'text="ZERO-COPY FROZEN FROM LEAN!"' \
    'text="UNIQUE OWNED FROM LEAN!"' \
    "lean-launcher: lookup OK, spawned fib(30) & echo!" \
    "lean-echo: SPAWNED BY GROUNDED LEAN"; do
    if ! grep -Fq "$expected" "$DAEMON_LOG"; then
        echo "FAIL: missing expected output: $expected"
        exit 1
    fi
done
echo "=== ZERO-C LEAN IPC + SPAWNING + ARITHMETIC DEMO PASSED ==="
