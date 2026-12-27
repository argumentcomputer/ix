#!/usr/bin/env bash
set -euo pipefail

# Stage 2 Pure-Ix GPU BabyBear NTT, Multi-Chunk Streaming & AMDGCN ISA E2E Demo (`run_gpu_stage2_demo.sh`)
#
# Usage:
#   bash IxOS/demos/run_gpu_stage2_demo.sh                   # defaults to IxOS/.lake/build/bin/ixosd
#   IXOSD_BIN=IxOS/.lake/build/bin/ixosd-native bash IxOS/demos/run_gpu_stage2_demo.sh
#
# Proves end-to-end on the live 4-core IxOS Monitor (`ixosd` or static zero-libc `ixosd-native`)
# with `--gpu-dev auto`:
#   1. 100% pure-Ix Stage 2 GPU actor (`IxGpuStage2Apps.lean` -> `ix compile` ->
#      `ixcc compile --ixos --replay-only` -> `ixos-compile pack`, ZERO C, ZERO NatLib!)
#      paired via `spawn-gpu-bidir` with isolated `gpu_driver_sip.c` (`gpuHolder`):
#      - Stage 1: device-side `fillBuf` + `copyBuf` + 2 RO `EACCES` rejections (`tag=800 v0=1 v1=2`)
#      - Stage 2: 8 KiB (> 4,093B) multi-chunk `writeBufAll` + `vecAdd` + `GpuReadAccum`
#                 (`tag=801 v0=2048 v1=2118656`)
#      - Stage 3: live 16-pt radix-2 BabyBear forward NTT (`tag=802 v0=1 v1=16`) and
#                 inverse NTT exact bit-for-bit round-trip (`tag=803 v0=1 v1=16`)
#      - Stage 4: attenuated sub-context BabyBear MontMul + parent buffer isolation
#                 (`tag=804 v0=1 v1=4`)
#      - Step 5: clean resource teardown & root shutdown (`tag=805 v0=1 v1=0`),
#                 ZERO `tag=809` errors, and `64/64` free slabs with `gpuDma=0`.
#   2. Real AMDGCN `gfx90a` ISA codegen check: lowers `IxOS.GpuIR.babyBearNttButterflyKernel`
#      via `IxOS.GpuAmd.emitAmdgcnIr` to LLVM IR and compiles with `clang -target amdgcn-amd-amdhsa
#      -mcpu=gfx90a -S -O2`, verifying `.amdhsa_kernel ix_kernel`, `v_mul_hi_u32`, and `s_endpgm`.

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
REPO_ROOT="$(cd "$ROOT/.." && pwd)"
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

TMP="$(mktemp -d /tmp/ixos-gpu-stage2-demo.XXXXXX)"
SOCK="$TMP/ixosd.sock"
DAEMON_LOG="$TMP/ixosd.log"
DAEMON_PID=""

cleanup() {
    if [[ -n "$DAEMON_PID" ]] && kill -0 "$DAEMON_PID" 2>/dev/null; then
        "$CTL" --socket "$SOCK" shutdown >/dev/null 2>&1 || kill "$DAEMON_PID" 2>/dev/null || true
        wait "$DAEMON_PID" 2>/dev/null || true
    fi
    rm -rf "$TMP"
}
trap cleanup EXIT

# Real α-invariant 256-bit Ixon v5 type hashes (matching `IxOS.Gpu`, `IxOS.Abi`, `ixos_gpu_abi.h`)
GPU_REQ_T="aa503c497d4d1927a3d82be959c21348f0fdd7a12c30f3430ed41b8e33ca25b0"
GPU_RESP_T="da1ac33389461b0eb92e4019f1a9eccd80a98f357d4ec1aba193c9184b0c4185"

# Well-known Stage 2 GPU demo entrypoint addresses (64-hex digests)
GPU_DRIVER_ADDR="0000000000006902000000000000000000000000000000000000000000000001"
GPU_NTT_ADDR="0000000000006902000000000000000000000000000000000000000000000002"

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
    for _ in $(seq 1 120); do
        if ! "$CTL" --socket "$sock" ps 2>/dev/null | grep -Eq 'running|runnable|blocked'; then
            return 0
        fi
        sleep 0.1
    done
    echo "FAIL: timed out waiting for SIPs to become idle on $sock" >&2
    "$CTL" --socket "$sock" ps >&2 || true
    return 1
}

echo "=== 1. Compile GPU Driver SIP & 100% Pure-Ix Stage 2 NTT Actor ==="
CFLAGS="-O2 -ffreestanding -fno-builtin -fno-stack-protector -mno-red-zone \
  -fno-asynchronous-unwind-tables -fno-optimize-sibling-calls -fno-jump-tables -fPIE \
  -Wall -Wextra -Werror -I$ROOT/tender"

cc -c $CFLAGS "$ROOT/demos/gpu_driver_sip.c" -o "$TMP/gpu_driver.o"
check_freestanding_c_nm "$TMP/gpu_driver.o"

"$PACK" pack "$TMP/gpu_driver.o" -o "$TMP/gpu_driver.ixsip" \
    --entry "gpu_driver_main=${GPU_DRIVER_ADDR}:monadic"

lake -d "$ROOT" env "$IX" compile --no-build \
    --consts IxGpuS2Mod.ixGpuNttStep \
    --equations --out "$TMP/ix_gpu_s2.ixe" "$ROOT/demos/IxGpuStage2Apps.lean" >/dev/null

"$IXCC" compile --ixos --replay-only "$TMP/ix_gpu_s2.ixe" \
    --root IxGpuS2Mod.ixGpuNttStep \
    -o "$TMP/ix_gpu_s2.o" --stats
check_zero_natlib_nm "$TMP/ix_gpu_s2.o"

"$PACK" pack "$TMP/ix_gpu_s2.o" -o "$TMP/ix_gpu_s2.ixsip" --init cx_init \
    --entry "cx_IxGpuS2Mod_ixGpuNttStep.placed=${GPU_NTT_ADDR}:actor"

echo "Packed gpu_driver.ixsip ($(stat -c%s "$TMP/gpu_driver.ixsip") bytes)"
echo "Packed ix_gpu_s2.ixsip  ($(stat -c%s "$TMP/ix_gpu_s2.ixsip") bytes)"

echo ""
echo "=== 2. Start 4-core $(basename "$DAEMON") (--gpu-dev auto) & Run Live Stage 2 GPU NTT ==="
"$DAEMON" --cores 4 --slabs 64 --gpu-dev auto --socket "$SOCK" --dev-allow-unsigned >"$DAEMON_LOG" 2>&1 &
DAEMON_PID=$!

for _ in $(seq 1 50); do [[ -S "$SOCK" ]] && break; sleep 0.05; done
if [[ ! -S "$SOCK" ]]; then
    cat "$DAEMON_LOG" >&2 || true
    echo "FAIL: daemon did not open control socket $SOCK" >&2
    exit 1
fi

"$CTL" --socket "$SOCK" account 1000 56 100 >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/gpu_driver.ixsip" >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/ix_gpu_s2.ixsip"  >/dev/null

"$CTL" --socket "$SOCK" spawn-gpu-bidir 0 \
    "$GPU_NTT_ADDR" "$GPU_DRIVER_ADDR" "$GPU_REQ_T" "$GPU_RESP_T" 4

wait_sips_idle "$SOCK"

echo ""
echo "=== 3. Final PS, MEMSTAT & Stage 2 Log Assertions (--gpu-dev auto) ==="
"$CTL" --socket "$SOCK" ps
MEM_OUT="$("$CTL" --socket "$SOCK" memstat)"
echo "$MEM_OUT"

"$CTL" --socket "$SOCK" shutdown >/dev/null
wait "$DAEMON_PID"
DAEMON_PID=""

cat "$DAEMON_LOG"

if grep -Fq "actor-log tag=809" "$DAEMON_LOG"; then
    echo "FAIL: Pure-Ix Stage 2 GPU actor reported an error (tag=809)!" >&2
    grep -F "actor-log tag=809" "$DAEMON_LOG" >&2
    exit 1
fi

for expected in \
    "actor-log tag=800 v0=1 v1=2" \
    "actor-log tag=801 v0=2048 v1=2118656" \
    "actor-log tag=802 v0=1 v1=16" \
    "actor-log tag=803 v0=1 v1=16" \
    "actor-log tag=804 v0=1 v1=4" \
    "actor-log tag=805 v0=1 v1=0"; do
    if ! grep -Fq "$expected" "$DAEMON_LOG"; then
        echo "FAIL: missing expected Stage 2 GPU demo output: $expected" >&2
        exit 1
    fi
done

if ! echo "$MEM_OUT" | grep -Eq "OK MEMSTAT totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0 .* gpuDma=0$"; then
    echo "FAIL: expected 0 leaked slabs and gpuDma=0! Got: $MEM_OUT" >&2
    exit 1
fi

echo ""
echo "=== 4. Real AMDGCN gfx90a ISA Codegen Check (IxOS.GpuAmd -> clang) ==="
cat > "$TMP/emit_amd.lean" <<'EOF'
import IxOS.GpuAmd
def main : IO Unit :=
  IO.print (IxOS.GpuAmd.emitAmdgcnIr IxOS.GpuIR.babyBearNttButterflyKernel)
EOF

lake -d "$ROOT" env lean --run "$TMP/emit_amd.lean" > "$TMP/ntt_amd.ll"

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
        "$TMP/ntt_amd.ll" -o "$TMP/ntt_amd.s" 2>"$TMP/amd_clang.err"; then
    cat "$TMP/amd_clang.err" >&2
    echo "FAIL: clang AMDGCN gfx90a compilation failed" >&2
    exit 1
fi

for isa_sym in \
    ".amdhsa_kernel ix_kernel" \
    "v_mul_hi_u32" \
    "s_endpgm"; do
    if ! grep -Fq "$isa_sym" "$TMP/ntt_amd.s"; then
        echo "FAIL: missing expected AMDGCN gfx90a ISA symbol: $isa_sym" >&2
        exit 1
    fi
done

echo "  Emitted $TMP/ntt_amd.ll ($(wc -l < "$TMP/ntt_amd.ll") lines) -> gfx90a ISA ($(wc -l < "$TMP/ntt_amd.s") lines)"
echo "  Verified .amdhsa_kernel ix_kernel, v_mul_hi_u32, s_endpgm!"

echo ""
echo "=== STAGE 2 PURE-IX GPU NTT, MULTI-CHUNK & AMDGCN ISA DEMO PASSED ==="
