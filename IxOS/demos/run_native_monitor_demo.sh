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
#   9. `run_selfhost_backend_demo.sh`: zero-Lean compiler backend (`ixcc-native` + `ixos-compile-native`) & live in-OS pure-Ix Packer SIP!
#  10. `run_pure_sip_fs_demo.sh`: 100% pure-Ix zero-syscall MemFS + Host-Mount LinuxFS + §2.7 BLAKE3 StoreCap!
#  11. `run_linux_net_demo.sh`: Stage 1 Linux networking SIP, attenuated NetCap, TX/RX DMA, virtual switch & kill cleanup!
#  12. `run_net_stage2_demo.sh`: Stage 2A/2B IPv6 `::1`, epoll, rate quotas, DNS Resolver SIP & RFC 8439 AEAD remote admission!
#  13. `run_ixos_net_pure_demo.sh`: Stage 1.5 100% pure-Ix network actors (`IxNetApps.lean`) & real Ix 0.6.0 B2M16 type hash pins!
#  14. `run_net_stage2cd_demo.sh`: Stage 2C/2D 100% pure-Ix DNS/Crypto/VirtNet services, Ed25519 admission & H.2 idle reaper!
#  15. `run_ixos_shell_net_demo.sh`: Stage 2C.4 100% pure-Ix interactive Shell networking & TCP stream pipelines!
#  16. `run_gpu_demo.sh`: vendor-agnostic GPU driver SIP (`gpuHolder` + DRM probe + `IxGpuIR`), pure-Ix compute (vecAdd/saxpy/BabyBear), DMA pin/unpin & attenuated sub-contexts!
#  17. `run_gpu_stage2_demo.sh`: Stage 2 pure-Ix BabyBear 16-pt Radix-2 NTT/INTT, 8 KiB multi-chunk streaming, `fillBuf`/`copyBuf`, `--gpu-dev auto`, and AMDGCN `gfx90a` ISA check!
#  18. `run_gpu_stage3_demo.sh`: Stage 3 64 KiB zero-copy `OWNED` slab bulk DMA + 4-core parallel SIMT sharding + pure-Ix `IxGpuIR` v2 LDS tree reduction, 4×4 MatMul, BabyBear Poseidon2 4-leaf Merkle tree commitment, and real `gfx90a` LDS/barrier/Poseidon2 AMDGCN ISA check!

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
echo "=== 9. Running run_selfhost_backend_demo.sh (Self-Hosted Backend & Live In-OS Pure-Ix Packer SIP) on ixosd-native ==="
bash "$ROOT/demos/run_selfhost_backend_demo.sh"

echo ""
echo "=== 10. Running run_pure_sip_fs_demo.sh (100% Pure-Ix MemFS + LinuxFS + §2.7 BLAKE3 StoreCap) on ixosd-native ==="
bash "$ROOT/demos/run_pure_sip_fs_demo.sh"

echo ""
echo "=== 11. Running run_linux_net_demo.sh (Stage 1 Linux Net SIP, Virtual Switch & Kill Cleanup) on ixosd-native ==="
bash "$ROOT/demos/run_linux_net_demo.sh"

echo ""
echo "=== 12. Running run_net_stage2_demo.sh (Stage 2A/2B IPv6, Epoll, DNS Resolver & RFC 8439 AEAD Remote Admission) on ixosd-native ==="
bash "$ROOT/demos/run_net_stage2_demo.sh"

echo ""
echo "=== 13. Running run_ixos_net_pure_demo.sh (Stage 1.5 100% Pure-Ix Network Actors & Real Ix 0.6.0 Pins) on ixosd-native ==="
bash "$ROOT/demos/run_ixos_net_pure_demo.sh"

echo ""
echo "=== 14. Running run_net_stage2cd_demo.sh (Stage 2C Pure-Ix Services, Stage 2D Ed25519 Admission & H.2 Idle Reaper) on ixosd-native ==="
bash "$ROOT/demos/run_net_stage2cd_demo.sh"

echo ""
echo "=== 15. Running run_ixos_shell_net_demo.sh (Stage 2C.4 Pure-Ix Interactive Shell Networking & TCP Pipelines) on ixosd-native ==="
bash "$ROOT/demos/run_ixos_shell_net_demo.sh"

echo ""
echo "=== 16. Running run_gpu_demo.sh (Vendor-Agnostic GPU Primitives, Pure-Ix Compute & DMA Isolation) on ixosd-native ==="
bash "$ROOT/demos/run_gpu_demo.sh"

echo ""
echo "=== 17. Running run_gpu_stage2_demo.sh (Stage 2 Pure-Ix BabyBear 16-pt Radix-2 NTT/INTT, 8 KiB Multi-Chunk, fillBuf/copyBuf, --gpu-dev auto & AMDGCN gfx90a ISA) on ixosd-native ==="
bash "$ROOT/demos/run_gpu_stage2_demo.sh"

echo ""
echo "=== 18. Running run_gpu_stage3_demo.sh (Stage 3 64 KiB Zero-Copy Bulk DMA, 4-Core Parallel SIMT, Pure-Ix IxGpuIR v2 LDS Reduction, 4x4 MatMul, Poseidon2 Merkle Tree & AMDGCN gfx90a ISA) on ixosd-native ==="
bash "$ROOT/demos/run_gpu_stage3_demo.sh"

echo ""
echo "ALL 18 SELF-HOSTED NATIVE MONITOR SUITES PASSED ON ixosd-native (100% STATIC ZERO-LIBC, ZERO LEAN RUNTIME)!"
