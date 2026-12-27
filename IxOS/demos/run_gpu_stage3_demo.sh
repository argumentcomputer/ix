#!/usr/bin/env bash
set -euo pipefail

# Stage 3 GPU Bulk DMA, 4-Core Parallel SIMT, Pure-Ix LDS/MatMul/Poseidon2 Merkle & AMDGCN ISA E2E Demo (`run_gpu_stage3_demo.sh`)
#
# Usage:
#   bash IxOS/demos/run_gpu_stage3_demo.sh                   # defaults to IxOS/.lake/build/bin/ixosd
#   IXOSD_BIN=IxOS/.lake/build/bin/ixosd-native bash IxOS/demos/run_gpu_stage3_demo.sh
#
# Proves end-to-end on the live 4-core IxOS Monitor (`ixosd` or static zero-libc `ixosd-native`)
# with `--gpu-dev auto`:
#   Part A (64 KiB Zero-Copy Bulk DMA + 4-Core Parallel SIMT):
#     - Pairs `gpu_bulk_dma.ixsip` + multi-entry `gpu_driver.ixsip` (`gpu_driver_main` +
#       `gpu_simt_worker_main`) via `spawn-gpu-bidir`.
#     - Asserts `BULK_DMA_64K_MULTICORE_SIMT_OK elems=16384 sum=134258688 workers=4`,
#       `totalSlabs=64 free=64 ... gpuDma=0`, and clean shutdown.
#   Part B (100% Pure-Ix Stage 3 GPU Compute Actor across 4-Core Parallel SIMT):
#     - Compiles `IxGpuStage3Apps.lean` (`IxGpuS3Mod.ixGpuStage3Step`) via `ix compile` ->
#       `ixcc compile --ixos --replay-only` -> `ixos-compile pack` (ZERO C, ZERO NatLib!).
#     - Stage 1: 4-core parallel SIMT LDS tree reduction (`reduceSumBytecode`, 4×64 lanes)
#                -> `actor-log tag=850 v0=4 v1=32896`
#     - Stage 2: bounded-loop 4×4 matrix multiplication (`matMulBytecode`)
#                -> `actor-log tag=851 v0=16 v1=928`
#     - Stage 3: live 2-layer BabyBear Poseidon2 Merkle tree commitment
#                (`poseidon2MerkleLayerBytecode` + `babyBearMontMulBytecode`)
#                -> `actor-log tag=852 v0=1512556351 v1=303208027`
#                -> `actor-log tag=853 v0=1 v1=0`
#     - Asserts ZERO `tag=859` errors and `totalSlabs=64 free=64 ... gpuDma=0`.
#   Part C (Real AMD CDNA2 `gfx90a` ISA Codegen Check via `clang -O2`):
#     - Lowers BOTH `IxOS.GpuIR.reduceSumKernel` AND `IxOS.GpuPoseidon2.poseidon2MerkleLayerKernel`
#       via `IxOS.GpuAmd.emitAmdgcnIr` to LLVM IR and compiles with `clang -nogpulib -target
#       amdgcn-amd-amdhsa -mcpu=gfx90a -S -O2`, verifying real hardware LDS/barrier/mul_hi ISA.

ROOT="${IXOS_ROOT:-$(cd "$(dirname "$0")/.." && pwd)}"
REPO_ROOT="$(cd "$ROOT/.." && pwd)"
STAGE3_LEAN="${IX_GPU_STAGE3_LEAN:-$ROOT/demos/IxGpuStage3Apps.lean}"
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
if [[ ! -x "$PACK" || ! -x "$CTL" ]]; then
    echo "error: build ixos-compile and ixosctl first (lake -d IxOS build ixos-compile ixosctl)" >&2
    exit 1
fi
if [[ ! -x "$DAEMON" ]]; then
    echo "error: missing daemon binary $DAEMON (build ixosd or set IXOSD_BIN)" >&2
    exit 1
fi
if ! command -v clang >/dev/null 2>&1; then
    echo "error: clang is required for the AMDGCN gfx90a ISA codegen check" >&2
    exit 1
fi

TMP="$(mktemp -d /tmp/ixos-gpu-stage3-demo.XXXXXX)"
SOCK_A="$TMP/ixosd_a.sock"
SOCK_B="$TMP/ixosd_b.sock"
LOG_A="$TMP/ixosd_a.log"
LOG_B="$TMP/ixosd_b.log"
DAEMON_PID=""
ACTIVE_SOCK=""

cleanup() {
    if [[ -n "$DAEMON_PID" ]] && kill -0 "$DAEMON_PID" 2>/dev/null; then
        if [[ -n "$ACTIVE_SOCK" && -S "$ACTIVE_SOCK" ]]; then
            "$CTL" --socket "$ACTIVE_SOCK" shutdown >/dev/null 2>&1 || true
        fi
        kill "$DAEMON_PID" 2>/dev/null || true
        wait "$DAEMON_PID" 2>/dev/null || true
    fi
    rm -rf "$TMP"
}
trap cleanup EXIT

# Real α-invariant 256-bit Ixon v5 type hashes (matching `IxOS.Gpu`, `IxOS.Abi`, `ixos_gpu_abi.h`)
GPU_REQ_T="aa503c497d4d1927a3d82be959c21348f0fdd7a12c30f3430ed41b8e33ca25b0"
GPU_RESP_T="da1ac33389461b0eb92e4019f1a9eccd80a98f357d4ec1aba193c9184b0c4185"

# Multi-core SIMT worker channel type hashes (`IXOS_GPU_WORKER_JOB_TYPE` / `IXOS_GPU_WORKER_DONE_TYPE`)
WORKER_JOB_T="000000000000690e000000000000000000000000000000000000000000000001"
WORKER_DONE_T="000000000000690e000000000000000000000000000000000000000000000002"

# Well-known Stage 3 GPU demo entrypoint addresses (64-hex digests)
GPU_DRIVER_ADDR="0000000000006903000000000000000000000000000000000000000000000001"
GPU_WORKER_ADDR="0000000000006900000000000000000000000000000000000000000000000006"
GPU_BULK_DMA_ADDR="0000000000006903000000000000000000000000000000000000000000000002"
GPU_S3_IX_ADDR="0000000000006903000000000000000000000000000000000000000000000003"

check_freestanding_c_nm() {
    local obj="$1"
    local bad
    bad="$(nm -u "$obj" | awk '{print $NF}' | grep -v '^ixos_' || true)"
    if [[ -n "$bad" ]]; then
        echo "FAIL: forbidden undefined symbols in $obj: $bad" >&2
        exit 1
    fi
}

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

wait_sips_idle() {
    local sock="$1"
    for _ in $(seq 1 200); do
        if ! "$CTL" --socket "$sock" ps 2>/dev/null | grep -Eq 'running|runnable|blocked'; then
            return 0
        fi
        sleep 0.1
    done
    echo "FAIL: timed out waiting for SIPs to become idle on $sock" >&2
    "$CTL" --socket "$sock" ps >&2 || true
    return 1
}

start_daemon() {
    local sock="$1"
    local log="$2"
    ACTIVE_SOCK="$sock"
    "$DAEMON" --cores 4 --slabs 64 --gpu-dev auto --socket "$sock" --dev-allow-unsigned >"$log" 2>&1 &
    DAEMON_PID=$!
    for _ in $(seq 1 50); do [[ -S "$sock" ]] && break; sleep 0.05; done
    if [[ ! -S "$sock" ]]; then
        cat "$log" >&2 || true
        echo "FAIL: daemon did not open control socket $sock" >&2
        exit 1
    fi
}

stop_daemon() {
    local sock="$1"
    "$CTL" --socket "$sock" shutdown >/dev/null
    wait "$DAEMON_PID"
    DAEMON_PID=""
    ACTIVE_SOCK=""
}

echo "=== 1. Compile Multi-Entry GPU Driver, Bulk DMA Client & 100% Pure-Ix Stage 3 Actor ==="
CFLAGS="-O2 -ffreestanding -fno-builtin -fno-stack-protector -mno-red-zone \
  -fno-asynchronous-unwind-tables -fno-optimize-sibling-calls -fno-jump-tables -fPIE \
  -Wall -Wextra -Werror -I$ROOT/tender"

cc -c $CFLAGS "$ROOT/demos/gpu_driver_sip.c"   -o "$TMP/gpu_driver.o"
cc -c $CFLAGS "$ROOT/demos/gpu_bulk_dma_sip.c" -o "$TMP/gpu_bulk_dma.o"
check_freestanding_c_nm "$TMP/gpu_driver.o"
check_freestanding_c_nm "$TMP/gpu_bulk_dma.o"

"$PACK" pack "$TMP/gpu_driver.o" -o "$TMP/gpu_driver.ixsip" \
    --entry "gpu_driver_main=${GPU_DRIVER_ADDR}:monadic" \
    --entry "gpu_simt_worker_main=${GPU_WORKER_ADDR}:monadic" \
      --param "chan-recv:${WORKER_JOB_T}" \
      --param "chan-send:${WORKER_DONE_T}"

"$PACK" pack "$TMP/gpu_bulk_dma.o" -o "$TMP/gpu_bulk_dma.ixsip" \
    --entry "bulk_dma_client_main=${GPU_BULK_DMA_ADDR}:monadic"

lake -d "$ROOT" env "$IX" compile --no-build \
    --consts IxGpuS3Mod.ixGpuStage3Step \
    --equations --out "$TMP/ix_gpu_s3.ixe" "$STAGE3_LEAN" >/dev/null

"$IXCC" compile --ixos --replay-only "$TMP/ix_gpu_s3.ixe" \
    --root IxGpuS3Mod.ixGpuStage3Step \
    -o "$TMP/ix_gpu_s3.o" --stats
check_zero_natlib_nm "$TMP/ix_gpu_s3.o"

"$PACK" pack "$TMP/ix_gpu_s3.o" -o "$TMP/ix_gpu_s3.ixsip" --init cx_init \
    --entry "cx_IxGpuS3Mod_ixGpuStage3Step.placed=${GPU_S3_IX_ADDR}:actor"

echo "Packed gpu_driver.ixsip   ($(stat -c%s "$TMP/gpu_driver.ixsip") bytes)"
echo "Packed gpu_bulk_dma.ixsip ($(stat -c%s "$TMP/gpu_bulk_dma.ixsip") bytes)"
echo "Packed ix_gpu_s3.ixsip    ($(stat -c%s "$TMP/ix_gpu_s3.ixsip") bytes)"

echo ""
echo "=== 2. Part A: Live 64 KiB Zero-Copy Bulk DMA + 4-Core Parallel SIMT ($(basename "$DAEMON")) ==="
start_daemon "$SOCK_A" "$LOG_A"

"$CTL" --socket "$SOCK_A" account 1000 56 100 >/dev/null
"$CTL" --socket "$SOCK_A" load "$TMP/gpu_driver.ixsip"   >/dev/null
"$CTL" --socket "$SOCK_A" load "$TMP/gpu_bulk_dma.ixsip" >/dev/null

"$CTL" --socket "$SOCK_A" spawn-gpu-bidir 0 \
    "$GPU_BULK_DMA_ADDR" "$GPU_DRIVER_ADDR" "$GPU_REQ_T" "$GPU_RESP_T" 4

wait_sips_idle "$SOCK_A"

"$CTL" --socket "$SOCK_A" ps
MEM_A="$("$CTL" --socket "$SOCK_A" memstat)"
echo "$MEM_A"

stop_daemon "$SOCK_A"
cat "$LOG_A"

if ! grep -Fq "BULK_DMA_64K_MULTICORE_SIMT_OK elems=16384 sum=134258688 workers=4" "$LOG_A"; then
    echo "FAIL: Part A missing expected BULK_DMA_64K_MULTICORE_SIMT_OK marker!" >&2
    exit 1
fi
if ! echo "$MEM_A" | grep -Eq "OK MEMSTAT totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0 .* gpuDma=0$"; then
    echo "FAIL: Part A expected 0 leaked slabs and gpuDma=0! Got: $MEM_A" >&2
    exit 1
fi

echo ""
echo "=== 3. Part B: Live 100% Pure-Ix LDS Reduction + 4x4 MatMul + Poseidon2 Merkle ($(basename "$DAEMON")) ==="
start_daemon "$SOCK_B" "$LOG_B"

"$CTL" --socket "$SOCK_B" account 1000 56 100 >/dev/null
"$CTL" --socket "$SOCK_B" load "$TMP/gpu_driver.ixsip" >/dev/null
"$CTL" --socket "$SOCK_B" load "$TMP/ix_gpu_s3.ixsip"  >/dev/null

"$CTL" --socket "$SOCK_B" spawn-gpu-bidir 0 \
    "$GPU_S3_IX_ADDR" "$GPU_DRIVER_ADDR" "$GPU_REQ_T" "$GPU_RESP_T" 4

wait_sips_idle "$SOCK_B"

"$CTL" --socket "$SOCK_B" ps
MEM_B="$("$CTL" --socket "$SOCK_B" memstat)"
echo "$MEM_B"

stop_daemon "$SOCK_B"
cat "$LOG_B"

if grep -Fq "actor-log tag=859" "$LOG_B"; then
    echo "FAIL: Part B Pure-Ix Stage 3 GPU actor reported an error (tag=859)!" >&2
    grep -F "actor-log tag=859" "$LOG_B" >&2
    exit 1
fi

for expected in \
    "actor-log tag=850 v0=4 v1=32896" \
    "actor-log tag=851 v0=16 v1=928" \
    "actor-log tag=852 v0=1512556351 v1=303208027" \
    "actor-log tag=853 v0=1 v1=0"; do
    if ! grep -Fq "$expected" "$LOG_B"; then
        echo "FAIL: Part B missing expected Stage 3 output: $expected" >&2
        exit 1
    fi
done

if ! echo "$MEM_B" | grep -Eq "OK MEMSTAT totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0 .* gpuDma=0$"; then
    echo "FAIL: Part B expected 0 leaked slabs and gpuDma=0! Got: $MEM_B" >&2
    exit 1
fi

echo ""
echo "=== 4. Part C: Real AMD CDNA2 gfx90a ISA Codegen Check (reduceSum + poseidon2MerkleLayer) ==="
cat > "$TMP/emit_reduce_amd.lean" <<'EOF'
import IxOS.GpuAmd
def main : IO Unit :=
  IO.print (IxOS.GpuAmd.emitAmdgcnIr IxOS.GpuIR.reduceSumKernel)
EOF

cat > "$TMP/emit_poseidon2_amd.lean" <<'EOF'
import IxOS.GpuAmd
import IxOS.GpuPoseidon2
def main : IO Unit :=
  IO.print (IxOS.GpuAmd.emitAmdgcnIr IxOS.GpuPoseidon2.poseidon2MerkleLayerKernel)
EOF

lake -d "$ROOT" env lean --run "$TMP/emit_reduce_amd.lean"    > "$TMP/reduce_amd.ll"
lake -d "$ROOT" env lean --run "$TMP/emit_poseidon2_amd.lean" > "$TMP/poseidon2_amd.ll"

AMD_CLANG="${AMD_CLANG:-}"
if [[ -z "$AMD_CLANG" ]]; then
    for c in $(which -a clang 2>/dev/null || true) /usr/bin/clang; do
        if [[ -x "$c" ]] && "$c" --print-targets 2>/dev/null | grep -q 'amdgcn'; then
            AMD_CLANG="$c"; break
        fi
    done
fi
AMD_CLANG="${AMD_CLANG:-clang}"

if ! "$AMD_CLANG" -nogpulib -target amdgcn-amd-amdhsa -mcpu=gfx90a -S -O2 \
        "$TMP/reduce_amd.ll" -o "$TMP/reduce_amd.s" 2>"$TMP/reduce_clang.err"; then
    cat "$TMP/reduce_clang.err" >&2
    echo "FAIL: clang AMDGCN gfx90a compilation failed on reduceSumKernel" >&2
    exit 1
fi

if ! "$AMD_CLANG" -nogpulib -target amdgcn-amd-amdhsa -mcpu=gfx90a -S -O2 \
        "$TMP/poseidon2_amd.ll" -o "$TMP/poseidon2_amd.s" 2>"$TMP/poseidon2_clang.err"; then
    cat "$TMP/poseidon2_clang.err" >&2
    echo "FAIL: clang AMDGCN gfx90a compilation failed on poseidon2MerkleLayerKernel" >&2
    exit 1
fi

for isa_sym in \
    "ds_write_b32" \
    "ds_read_b32" \
    "s_barrier" \
    ".amdhsa_group_segment_fixed_size 256"; do
    if ! grep -Fq "$isa_sym" "$TMP/reduce_amd.s"; then
        echo "FAIL: reduceSumKernel gfx90a ISA missing expected symbol: $isa_sym" >&2
        exit 1
    fi
done

for isa_sym in \
    ".amdhsa_kernel ix_kernel" \
    ".amdhsa_group_segment_fixed_size 512" \
    "v_mul_hi_u32" \
    "s_endpgm"; do
    if ! grep -Fq "$isa_sym" "$TMP/poseidon2_amd.s"; then
        echo "FAIL: poseidon2MerkleLayerKernel gfx90a ISA missing expected symbol: $isa_sym" >&2
        exit 1
    fi
done

echo "  reduceSumKernel:            $(wc -l < "$TMP/reduce_amd.ll") LLVM IR lines -> $(wc -l < "$TMP/reduce_amd.s") gfx90a ISA lines"
echo "  poseidon2MerkleLayerKernel: $(wc -l < "$TMP/poseidon2_amd.ll") LLVM IR lines -> $(wc -l < "$TMP/poseidon2_amd.s") gfx90a ISA lines"
echo "  Verified ds_write_b32, ds_read_b32, s_barrier, .amdhsa_group_segment_fixed_size 256/512, v_mul_hi_u32, s_endpgm!"

echo ""
echo "=== STAGE 3 GPU BULK DMA, 4-CORE SIMT, PURE-IX POSEIDON2 MERKLE & AMDGCN ISA DEMO PASSED ==="
