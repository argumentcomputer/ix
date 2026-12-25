#!/usr/bin/env bash
set -euo pipefail

# Self-Hosted Verified IxOS Native Monitor (`ixosd-native`) End-to-End Verification Suite
#
# Proves that the living IxOS runtime daemon compiled directly via IxCC (`IxOS.Monitor` +
# `IxOS.Format` + `IxOS.NativeMonitor` -> `monitor_core.o`, linked with ZERO Lean C runtime,
# ZERO `libleanshared`, ZERO `libInit`, ZERO `mimalloc`) passes the FULL live E2E test suite:
#   1. Dynamic linkage gate (`ldd`): ZERO Lean/mimalloc/GMP/libuv/libstdc++ runtime libs!
#   2. `run_demos.sh`: fail-closed production rejection, multi-core IPC, deduplication, kill/reclaim
#   3. `run_linux_fs_demo.sh`: kernel-enforced `--mount` Linux FS SIP + MockFS capability swap
#   4. `run_lean_actors_demo.sh`: persistent-heap pure-Ix typed actors + FBIP pure calls
#   5. `run_lean_multislab_demo.sh`: multi-slab dynamic heap growth & boundary compaction
#   6. `run_lean_preempt_demo.sh`: weighted compiler fuel-safepoint preemption on 1 & 4 cores
#   7. `run_ixos_shell_demo.sh`: 100% pure-Ix Shell + Catalog + FS + 10-stage Streams v2 + `tee` fan-out!

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
NATIVE_DAEMON="$ROOT/.lake/build/bin/ixosd-native"

if [[ ! -x "$NATIVE_DAEMON" ]]; then
    echo "=== Building self-hosted ixosd-native ==="
    bash "$ROOT/scripts/build_native_ixosd.sh"
fi

echo "=== 1. Verifying ZERO Lean C Runtime Linkage (ldd) ==="
LDD_OUT="$(ldd "$NATIVE_DAEMON")"
echo "$LDD_OUT"
FILTERED="$(printf '%s\n' "$LDD_OUT" | sed -E 's|/nix/store/[a-z0-9]{32}-|/nix/store/<hash>-|g')"
if printf '%s\n' "$FILTERED" | grep -Eqi 'lean|mimalloc|libgmp|libuv|stdc\+\+'; then
    echo "FAIL: ixosd-native links forbidden runtime library!" >&2
    exit 1
fi
echo "OK: ixosd-native ($(stat -c%s "$NATIVE_DAEMON") bytes) links ZERO Lean runtime libraries!"

export IXOSD_BIN="$NATIVE_DAEMON"

echo ""
echo "=== 2. Running run_demos.sh on ixosd-native ==="
bash "$ROOT/demos/run_demos.sh"

echo ""
echo "=== 3. Running run_linux_fs_demo.sh on ixosd-native ==="
bash "$ROOT/demos/run_linux_fs_demo.sh"

echo ""
echo "=== 4. Running run_lean_actors_demo.sh on ixosd-native ==="
bash "$ROOT/demos/run_lean_actors_demo.sh"

echo ""
echo "=== 5. Running run_lean_multislab_demo.sh on ixosd-native ==="
bash "$ROOT/demos/run_lean_multislab_demo.sh"

echo ""
echo "=== 6. Running run_lean_preempt_demo.sh on ixosd-native ==="
bash "$ROOT/demos/run_lean_preempt_demo.sh"

echo ""
echo "=== 7. Running run_ixos_shell_demo.sh (100% Pure-Ix Shell + Catalog + Streams v2 + tee) on ixosd-native ==="
bash "$ROOT/demos/run_ixos_shell_demo.sh"

echo ""
echo "ALL 7 SELF-HOSTED NATIVE MONITOR SUITES PASSED ON ixosd-native (ZERO LEAN RUNTIME)!"
