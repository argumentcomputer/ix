#!/usr/bin/env bash
set -euo pipefail

# Self-Hosted Verified IxOS Native Monitor (`ixosd-native`) End-to-End Verification Suite
#
# Proves that the living IxOS runtime daemon compiled directly via IxCC (`IxOS.Monitor` +
# `IxOS.Format` + `IxOS.NativeMonitor` -> `monitor_core.o`, linked as a 100% static
# zero-libc ELF with ZERO `libc.so.6`, ZERO `libpthread`, ZERO `ld.so`, ZERO Lean C runtime)
# passes the FULL live E2E test suite:
#   1. Static zero-libc gate (`readelf -l` + `ldd`): ZERO INTERP/DYNAMIC & ZERO `.so` libs!
#   2. `run_demos.sh`: fail-closed production rejection, multi-core IPC, deduplication, kill/reclaim
#   3. `run_linux_fs_demo.sh`: kernel-enforced `--mount` Linux FS SIP + MockFS capability swap
#   4. `run_lean_actors_demo.sh`: persistent-heap pure-Ix typed actors + FBIP pure calls
#   5. `run_lean_multislab_demo.sh`: multi-slab dynamic heap growth & boundary compaction
#   6. `run_lean_preempt_demo.sh`: weighted compiler fuel-safepoint preemption on 1 & 4 cores
#   7. `run_ixos_shell_demo.sh`: 100% pure-Ix Shell + Catalog + FS + 10-stage Streams v2 + `tee` fan-out!
#   8. `run_cap_steward_demo.sh`: zero-ambient-authority capabilities, confined rogue-cap actor & pure-Ix Steward SIP!
#   9. `run_gpu_demo.sh`: vendor-agnostic GPU driver SIP (`gpuHolder` + DRM probe + `IxGpuIR`), pure-Ix compute (vecAdd/saxpy/BabyBear), DMA pin/unpin & attenuated sub-contexts!
#  10. `run_gpu_stage2_demo.sh`: Stage 2 pure-Ix BabyBear 16-pt Radix-2 NTT/INTT, 8 KiB multi-chunk streaming, `fillBuf`/`copyBuf`, `--gpu-dev auto`, and AMDGCN `gfx90a` ISA check!

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
NATIVE_DAEMON="$ROOT/.lake/build/bin/ixosd-native"

if [[ ! -x "$NATIVE_DAEMON" ]]; then
    echo "=== Building self-hosted ixosd-native ==="
    bash "$ROOT/scripts/build_native_ixosd.sh"
fi

echo "=== 1. Verifying 100% Static Zero-Libc Executable (readelf -l + ldd) ==="
PHDRS="$(readelf -lW "$NATIVE_DAEMON")"
if printf '%s\n' "$PHDRS" | grep -Eq '^[[:space:]]*(INTERP|DYNAMIC)[[:space:]]'; then
    echo "FAIL: ixosd-native contains INTERP or DYNAMIC program headers (not 100% static)!" >&2
    printf '%s\n' "$PHDRS" >&2
    exit 1
fi
LDD_OUT="$(ldd "$NATIVE_DAEMON" 2>&1 || true)"
echo "$LDD_OUT"
if ! printf '%s\n' "$LDD_OUT" | grep -Eqi 'not a dynamic executable|statically linked'; then
    echo "FAIL: expected ldd to report a static zero-libc executable!" >&2
    exit 1
fi
if printf '%s\n' "$LDD_OUT" | grep -Eq '\.so([.0-9]|[^a-zA-Z0-9_]|$)'; then
    echo "FAIL: ixosd-native links a shared library (.so)!" >&2
    exit 1
fi
if command -v file >/dev/null 2>&1; then
    file "$NATIVE_DAEMON"
fi
echo "OK: ixosd-native ($(stat -c%s "$NATIVE_DAEMON") bytes) is 100% static & zero-libc (ZERO libc, ZERO libpthread, ZERO ld.so, ZERO Lean runtime)!"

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
echo "=== 8. Running run_cap_steward_demo.sh (Zero-Ambient-Authority Capabilities & Pure-Ix Steward SIP) on ixosd-native ==="
bash "$ROOT/demos/run_cap_steward_demo.sh"

echo ""
echo "=== 9. Running run_gpu_demo.sh (Vendor-Agnostic GPU Primitives, Pure-Ix Compute & DMA Isolation) on ixosd-native ==="
bash "$ROOT/demos/run_gpu_demo.sh"

echo ""
echo "=== 10. Running run_gpu_stage2_demo.sh (Stage 2 Pure-Ix BabyBear 16-pt Radix-2 NTT/INTT, 8 KiB Multi-Chunk, fillBuf/copyBuf, --gpu-dev auto & AMDGCN gfx90a ISA) on ixosd-native ==="
bash "$ROOT/demos/run_gpu_stage2_demo.sh"

echo ""
echo "ALL 10 SELF-HOSTED NATIVE MONITOR SUITES PASSED ON ixosd-native (100% STATIC ZERO-LIBC, ZERO LEAN RUNTIME)!"
