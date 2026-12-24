#!/usr/bin/env bash
set -euo pipefail

# Zero-C End-to-End Lean -> Ixon -> IxCC (Grounded) -> .ixsip -> 4-core ixosd Demo
#
# Compiles pure Lean `.monadicStep` programs (`IxOS/demos/LeanStepApps.lean`) directly to
# native x86-64 `.ixsip` binaries WITHOUT invoking any C compiler, loads them into the
# living multi-core `ixosd` daemon, and runs them concurrently across 4 CPU cores.

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
REPO_ROOT="$(cd "$ROOT/.." && pwd)"
IX="$REPO_ROOT/.lake/build/bin/ix"
IXCC="$REPO_ROOT/IxCC/.lake/build/bin/ixcc"
PACK="$ROOT/.lake/build/bin/ixos-compile"
DAEMON="$ROOT/.lake/build/bin/ixosd"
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

echo "=== 1. Lean -> Ixon (.ixe) via ix compile (ZERO C!) ==="
"$IX" compile --no-build \
    --consts LeanStepApps.fibStep,LeanStepApps.echoStep \
    --equations --out "$TMP/lean_step.ixe" \
    "$ROOT/demos/LeanStepApps.lean"

echo ""
echo "=== 2. Ixon (.ixe) -> Grounded native x86-64 ELF64 (.o) via ixcc (ZERO C!) ==="
"$IXCC" compile "$TMP/lean_step.ixe" --root LeanStepApps.fibStep -o "$TMP/lean_fib.o" --stats
"$IXCC" compile "$TMP/lean_step.ixe" --root LeanStepApps.echoStep -o "$TMP/lean_echo.o" --stats

echo ""
echo "=== 3. Pack directly into validated .ixsip binaries ==="
"$PACK" pack "$TMP/lean_fib.o" -o "$TMP/lean_fib.ixsip" \
    --entry "cx_LeanStepApps_fibStep=$FIB_ADDR:step" --init cx_init
"$PACK" pack "$TMP/lean_echo.o" -o "$TMP/lean_echo.ixsip" \
    --entry "cx_LeanStepApps_echoStep=$ECHO_ADDR:step" --init cx_init
"$PACK" inspect "$TMP/lean_fib.ixsip"
"$PACK" inspect "$TMP/lean_echo.ixsip"

echo ""
echo "=== 4. Load & run certified IxCC-compiled Lean SIPs in 4-core ixosd ==="
"$DAEMON" --cores 4 --slabs 64 --socket "$SOCK" --dev-allow-unsigned &
DAEMON_PID=$!
for _ in $(seq 1 50); do [[ -S "$SOCK" ]] && break; sleep 0.05; done

"$CTL" --socket "$SOCK" account 1000 32 100
"$CTL" --socket "$SOCK" load "$TMP/lean_fib.ixsip"
"$CTL" --socket "$SOCK" load "$TMP/lean_echo.ixsip"

"$CTL" --socket "$SOCK" spawn 0 "$FIB_ADDR" 10
"$CTL" --socket "$SOCK" spawn 0 "$FIB_ADDR" 20
"$CTL" --socket "$SOCK" spawn 0 "$FIB_ADDR" 50
"$CTL" --socket "$SOCK" spawn 0 "$FIB_ADDR" 66
"$CTL" --socket "$SOCK" spawn 0 "$ECHO_ADDR" hello from certified ixcc lean
sleep 0.5

echo ""
echo "=== 5. Final PS & MEMSTAT (asserting 0 leaked slabs!) ==="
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
echo "=== ZERO-C LEAN -> IX -> IXCC -> IXSIP -> IXOSD DEMO PASSED ==="
