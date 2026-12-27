#!/usr/bin/env bash
set -euo pipefail

# Capability-Confined GPU Compute, DMA Protection & Isolation E2E Demo (`run_gpu_demo.sh`)
#
# Usage:
#   bash IxOS/demos/run_gpu_demo.sh                   # defaults to IxOS/.lake/build/bin/ixosd
#   IXOSD_BIN=IxOS/.lake/build/bin/ixosd-native bash IxOS/demos/run_gpu_demo.sh
#
# Proves end-to-end on the live 4-core IxOS Monitor (`ixosd` or static zero-libc `ixosd-native`):
#   1. Live α-invariant 256-bit Ixon v5 type hash parity for `IxOS.Gpu.GpuReq` and
#      `IxOS.Gpu.GpuResp` against the pinned hashes in `IxOS/tender/ixos_gpu_abi.h`.
#   2. 100% pure-Ix GPU compute & isolation client (`IxGpuApps.lean` -> `ix compile` ->
#      `ixcc compile --ixos --replay-only` -> `ixos-compile pack`, ZERO C, ZERO NatLib!)
#      paired via `spawn-gpu-bidir` with the isolated `gpu_driver_sip.c` (`gpuHolder`):
#      - device probe (`actor-log tag=700`)
#      - `vecAdd` (`[10,20,30,40] + [1,2,3,4] = [11,22,33,44]`, `tag=701 v0=1 v1=110`)
#      - `saxpy` (`7*A + B = [71,142,213,284]`, `tag=702 v0=1 v1=710`)
#      - `babyBearAdd` (mod `0x78000001` wrap, `tag=703 v0=1 v1=4`)
#      - 6/6 adversarial kernel & attenuated sub-context isolation controls (`tag=704 v0=6 v1=0`)
#      - clean resource teardown & root shutdown (`tag=705 v0=1 v1=0`)
#   3. Unprivileged rogue SIP (`rogue_gpu_main`) calling `IXOS_IO_GPU_INFO`,
#      `IXOS_IO_GPU_DRM_GET_CAP`, `IXOS_IO_GPU_DRM_IOCTL`, and `IXOS_IO_GPU_UNPIN_SLAB`
#      fails closed with `-EPERM` on all 4 (`ROGUE_GPU_DIRECT_IO_BLOCKED all_eperm=true`).
#   4. Privileged `spawn-gpu` holder (`hold_gpu_main`) completes the live hardware `mprotect`
#      `IXOS_IO_GPU_PIN_SLAB` (`.gpuDma` + `PROT_NONE`) -> `IXOS_IO_GPU_UNPIN_SLAB`
#      (`.sipPrivate` + `PROT_RW`) sentinel round-trip (`GPU_DMA_PIN_UNPIN_OK`), while a
#      second concurrent `spawn-gpu` fails closed (`ERR grantGpuDevice rejected:`), and
#      `ixosctl kill` cleanly reclaims all 64/64 slabs with `gpuDma=0`.
#   5. Optional live Linux DRM hardware probe smoke check (`--gpu-dev /dev/dri/card0`)
#      when `/dev/dri/card0` is readable by the current user.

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

TMP="$(mktemp -d /tmp/ixos-gpu-demo.XXXXXX)"
SOCK="$TMP/ixosd.sock"
DAEMON_LOG="$TMP/ixosd.log"
ACTIVE_SOCK="$SOCK"
DAEMON_PID=""

cleanup() {
    if [[ -n "$DAEMON_PID" ]] && kill -0 "$DAEMON_PID" 2>/dev/null; then
        "$CTL" --socket "$ACTIVE_SOCK" shutdown >/dev/null 2>&1 || kill "$DAEMON_PID" 2>/dev/null || true
        wait "$DAEMON_PID" 2>/dev/null || true
    fi
    rm -rf "$TMP"
}
trap cleanup EXIT

# Real α-invariant 256-bit Ixon v5 type hashes (matching `IxOS.Gpu`, `IxOS.Abi`, `ixos_gpu_abi.h`)
GPU_REQ_T="aa503c497d4d1927a3d82be959c21348f0fdd7a12c30f3430ed41b8e33ca25b0"
GPU_RESP_T="da1ac33389461b0eb92e4019f1a9eccd80a98f357d4ec1aba193c9184b0c4185"

# Well-known GPU demo entrypoint addresses (64-hex digests)
GPU_DRIVER_ADDR="0000000000006900000000000000000000000000000000000000000000000001"
GPU_COMPUTE_ADDR="0000000000006900000000000000000000000000000000000000000000000002"
GPU_PROBE_ADDR="0000000000006900000000000000000000000000000000000000000000000003"
GPU_ROGUE_ADDR="0000000000006900000000000000000000000000000000000000000000000004"
GPU_HOLD_ADDR="0000000000006900000000000000000000000000000000000000000000000005"

extract_root_hex() {
    tr -d '\n\r ' < "$1" | sed -n 's/.*"root":"\([0-9a-f]\{64\}\)[0-9a-f]*".*/\1/p' | head -n 1
}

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

extract_c_hash() {
    awk -v sym="$1" '
        $0 ~ sym { inside = 1; next }
        inside {
            line = $0
            while (match(line, /0x[0-9a-fA-F]+/)) {
                w = tolower(substr(line, RSTART + 2, RLENGTH - 2))
                while (length(w) < 16) w = "0" w
                out = out w
                line = substr(line, RSTART + RLENGTH)
            }
            if ($0 ~ /\};/) { print out; exit }
        }
    ' "$2"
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

echo "=== 1. Verify α-invariant 256-bit Ixon v5 hashes for GpuReq & GpuResp ==="
lake -d "$ROOT" env "$IX" compile --no-build --consts IxOS.Gpu.GpuReq --no-equations \
    --out "$TMP/ty_greq.ixe" --report "$TMP/ty_greq.json" "$ROOT/demos/IxGpuApps.lean" >/dev/null
lake -d "$ROOT" env "$IX" compile --no-build --consts IxOS.Gpu.GpuResp --no-equations \
    --out "$TMP/ty_gresp.ixe" --report "$TMP/ty_gresp.json" "$ROOT/demos/IxGpuApps.lean" >/dev/null

GOT_REQ_T="$(extract_root_hex "$TMP/ty_greq.json")"
GOT_RESP_T="$(extract_root_hex "$TMP/ty_gresp.json")"
HDR_REQ_T="$(extract_c_hash "IXOS_GPU_REQ_TYPE" "$ROOT/tender/ixos_gpu_abi.h")"
HDR_RESP_T="$(extract_c_hash "IXOS_GPU_RESP_TYPE" "$ROOT/tender/ixos_gpu_abi.h")"

echo "  GpuReq  (ix) = $GOT_REQ_T"
echo "  GpuReq  (C)  = $HDR_REQ_T"
echo "  GpuResp (ix) = $GOT_RESP_T"
echo "  GpuResp (C)  = $HDR_RESP_T"

if [[ "$GOT_REQ_T" != "$GPU_REQ_T" || "$GOT_REQ_T" != "$HDR_REQ_T" ]]; then
    echo "FAIL: GpuReq hash mismatch! expected=$GPU_REQ_T got=$GOT_REQ_T hdr=$HDR_REQ_T" >&2
    exit 1
fi
if [[ "$GOT_RESP_T" != "$GPU_RESP_T" || "$GOT_RESP_T" != "$HDR_RESP_T" ]]; then
    echo "FAIL: GpuResp hash mismatch! expected=$GPU_RESP_T got=$GOT_RESP_T hdr=$HDR_RESP_T" >&2
    exit 1
fi

echo ""
echo "=== 2. Compile Freestanding GPU Driver, Rogue/DMA SIPs & 100% Pure-Ix GPU Actors ==="
CFLAGS="-O2 -ffreestanding -fno-builtin -fno-stack-protector -mno-red-zone \
  -fno-asynchronous-unwind-tables -fno-optimize-sibling-calls -fno-jump-tables -fPIE \
  -Wall -Wextra -Werror -I$ROOT/tender"

cc -c $CFLAGS "$ROOT/demos/gpu_driver_sip.c" -o "$TMP/gpu_driver.o"
cc -c $CFLAGS "$ROOT/demos/gpu_rogue_sip.c"  -o "$TMP/gpu_rogue.o"
check_freestanding_c_nm "$TMP/gpu_driver.o"
check_freestanding_c_nm "$TMP/gpu_rogue.o"

"$PACK" pack "$TMP/gpu_driver.o" -o "$TMP/gpu_driver.ixsip" \
    --entry "gpu_driver_main=${GPU_DRIVER_ADDR}:monadic"

"$PACK" pack "$TMP/gpu_rogue.o" -o "$TMP/gpu_rogue.ixsip" \
    --entry "rogue_gpu_main=${GPU_ROGUE_ADDR}:monadic" \
    --entry "hold_gpu_main=${GPU_HOLD_ADDR}:monadic"

lake -d "$ROOT" env "$IX" compile --no-build \
    --consts IxGpuMod.ixGpuComputeStep,IxGpuMod.ixGpuProbeStep \
    --equations --out "$TMP/ix_gpu.ixe" "$ROOT/demos/IxGpuApps.lean" >/dev/null

"$IXCC" compile --ixos --replay-only "$TMP/ix_gpu.ixe" \
    --root IxGpuMod.ixGpuComputeStep \
    --root IxGpuMod.ixGpuProbeStep \
    -o "$TMP/ix_gpu.o" --stats
check_zero_natlib_nm "$TMP/ix_gpu.o"

"$PACK" pack "$TMP/ix_gpu.o" -o "$TMP/ix_gpu_compute.ixsip" --init cx_init \
    --entry "cx_IxGpuMod_ixGpuComputeStep.placed=${GPU_COMPUTE_ADDR}:actor" \
    --entry "cx_IxGpuMod_ixGpuProbeStep.placed=${GPU_PROBE_ADDR}:actor"

echo "Packed gpu_driver.ixsip     ($(stat -c%s "$TMP/gpu_driver.ixsip") bytes)"
echo "Packed gpu_rogue.ixsip      ($(stat -c%s "$TMP/gpu_rogue.ixsip") bytes)"
echo "Packed ix_gpu_compute.ixsip ($(stat -c%s "$TMP/ix_gpu_compute.ixsip") bytes)"

echo ""
echo "=== 3. Start 4-core $(basename "$DAEMON") (--gpu-dev sw) & Run Pure-Ix Compute + Isolation ==="
ACTIVE_SOCK="$SOCK"
"$DAEMON" --cores 4 --slabs 64 --gpu-dev sw --socket "$SOCK" --dev-allow-unsigned >"$DAEMON_LOG" 2>&1 &
DAEMON_PID=$!

for _ in $(seq 1 50); do [[ -S "$SOCK" ]] && break; sleep 0.05; done
if [[ ! -S "$SOCK" ]]; then
    cat "$DAEMON_LOG" >&2 || true
    echo "FAIL: daemon did not open control socket $SOCK" >&2
    exit 1
fi

"$CTL" --socket "$SOCK" account 1000 56 100 >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/gpu_driver.ixsip"     >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/gpu_rogue.ixsip"      >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/ix_gpu_compute.ixsip" >/dev/null

"$CTL" --socket "$SOCK" spawn-gpu-bidir 0 \
    "$GPU_COMPUTE_ADDR" "$GPU_DRIVER_ADDR" "$GPU_REQ_T" "$GPU_RESP_T" 4

wait_sips_idle "$SOCK"

echo ""
echo "=== 4. Test Adversarial Rogue GPU SIP, DMA Pin/Unpin Round-Trip & Unique Holder Lock ==="
"$CTL" --socket "$SOCK" spawn 0 "$GPU_ROGUE_ADDR"
wait_sips_idle "$SOCK"

SP_GPU1="$("$CTL" --socket "$SOCK" spawn-gpu 0 "$GPU_HOLD_ADDR")"
echo "  first spawn-gpu: $SP_GPU1"
echo "$SP_GPU1" | grep -q "^OK SPAWNGPU "
GPU1_SID="$(echo "$SP_GPU1" | sed -n 's/.*sip=\([0-9]*\).*/\1/p')"

DMA_OK=0
for _ in $(seq 1 50); do
    if grep -Fq "GPU_DMA_PIN_UNPIN_OK" "$DAEMON_LOG"; then
        DMA_OK=1
        break
    fi
    sleep 0.1
done
if [[ "$DMA_OK" -ne 1 ]]; then
    cat "$DAEMON_LOG" >&2 || true
    echo "FAIL: timed out waiting for GPU_DMA_PIN_UNPIN_OK" >&2
    exit 1
fi

SP_GPU2="$("$CTL" --socket "$SOCK" spawn-gpu 0 "$GPU_HOLD_ADDR" || true)"
echo "  second concurrent spawn-gpu (MUST fail closed): $SP_GPU2"
echo "$SP_GPU2" | grep -q "^ERR grantGpuDevice rejected:"

# Also run rogue SIP CONCURRENTLY while `hold_gpu_main` actively holds `gpuHolder`,
# confirming `IXOS_IO_GPU_PIN_SLAB` on rogue's own slab (and MMAP_BO/MUNMAP_BO) fail closed with `-EPERM`.
"$CTL" --socket "$SOCK" spawn 0 "$GPU_ROGUE_ADDR" >/dev/null
ROGUE2_OK=0
for _ in $(seq 1 50); do
    if [[ "$(grep -Fc "ROGUE_GPU_DIRECT_IO_BLOCKED all_eperm=true" "$DAEMON_LOG" || true)" -ge 2 ]]; then
        ROGUE2_OK=1
        break
    fi
    sleep 0.1
done
if [[ "$ROGUE2_OK" -ne 1 ]]; then
    cat "$DAEMON_LOG" >&2 || true
    echo "FAIL: concurrent rogue GPU SIP did not report ROGUE_GPU_DIRECT_IO_BLOCKED while gpuHolder live" >&2
    exit 1
fi

"$CTL" --socket "$SOCK" kill "$GPU1_SID" >/dev/null
wait_sips_idle "$SOCK"

echo ""
echo "=== 5. Final PS, MEMSTAT & Log Assertions (--gpu-dev sw) ==="
"$CTL" --socket "$SOCK" ps
MEM_OUT="$("$CTL" --socket "$SOCK" memstat)"
echo "$MEM_OUT"

"$CTL" --socket "$SOCK" shutdown >/dev/null
wait "$DAEMON_PID"
DAEMON_PID=""

cat "$DAEMON_LOG"

if grep -Fq "actor-log tag=709" "$DAEMON_LOG"; then
    echo "FAIL: Pure-Ix GPU compute actor reported an assertion failure (tag=709)!" >&2
    grep -F "actor-log tag=709" "$DAEMON_LOG" >&2
    exit 1
fi

if ! grep -Eq "actor-log tag=700 v0=[1-9][0-9]* v1=[1-9][0-9]*" "$DAEMON_LOG"; then
    echo "FAIL: missing expected device info log (actor-log tag=700)" >&2
    exit 1
fi

for expected in \
    "actor-log tag=701 v0=1 v1=110" \
    "actor-log tag=702 v0=1 v1=710" \
    "actor-log tag=703 v0=1 v1=4" \
    "actor-log tag=704 v0=6 v1=0" \
    "actor-log tag=705 v0=1 v1=0" \
    "ROGUE_GPU_DIRECT_IO_BLOCKED all_eperm=true" \
    "GPU_DMA_PIN_UNPIN_OK"; do
    if ! grep -Fq "$expected" "$DAEMON_LOG"; then
        echo "FAIL: missing expected GPU demo output: $expected" >&2
        exit 1
    fi
done

if ! echo "$MEM_OUT" | grep -Eq "OK MEMSTAT totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0 .* gpuDma=0$"; then
    echo "FAIL: expected 0 leaked slabs and gpuDma=0! Got: $MEM_OUT" >&2
    exit 1
fi

if [[ -r /dev/dri/card0 ]]; then
    echo ""
    echo "=== 6. Hardware Linux DRM Probe Smoke Check (--gpu-dev /dev/dri/card0) ==="
    SOCK2="$TMP/ixosd-drm.sock"
    LOG2="$TMP/ixosd-drm.log"
    ACTIVE_SOCK="$SOCK2"
    "$DAEMON" --cores 4 --slabs 64 --gpu-dev /dev/dri/card0 --socket "$SOCK2" --dev-allow-unsigned >"$LOG2" 2>&1 &
    DAEMON_PID=$!

    for _ in $(seq 1 50); do [[ -S "$SOCK2" ]] && break; sleep 0.05; done
    if [[ ! -S "$SOCK2" ]]; then
        cat "$LOG2" >&2 || true
        echo "FAIL: DRM probe daemon did not open control socket $SOCK2" >&2
        exit 1
    fi

    "$CTL" --socket "$SOCK2" account 1000 56 100 >/dev/null
    "$CTL" --socket "$SOCK2" load "$TMP/gpu_driver.ixsip"     >/dev/null
    "$CTL" --socket "$SOCK2" load "$TMP/ix_gpu_compute.ixsip" >/dev/null
    "$CTL" --socket "$SOCK2" spawn-gpu-bidir 0 \
        "$GPU_PROBE_ADDR" "$GPU_DRIVER_ADDR" "$GPU_REQ_T" "$GPU_RESP_T" 4

    wait_sips_idle "$SOCK2"
    MEM2="$("$CTL" --socket "$SOCK2" memstat)"
    echo "$MEM2"

    "$CTL" --socket "$SOCK2" shutdown >/dev/null
    wait "$DAEMON_PID"
    DAEMON_PID=""

    cat "$LOG2"

    if grep -Fq "actor-log tag=709" "$LOG2"; then
        echo "FAIL: DRM probe actor reported an error (tag=709)!" >&2
        exit 1
    fi
    if ! grep -Eq "actor-log tag=706 v0=[1-9][0-9]* v1=[1-9][0-9]*" "$LOG2"; then
        echo "FAIL: missing expected DRM probe output (actor-log tag=706)" >&2
        exit 1
    fi
    if ! echo "$MEM2" | grep -Eq "OK MEMSTAT totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0 .* gpuDma=0$"; then
        echo "FAIL: expected 0 leaked slabs and gpuDma=0 after DRM probe! Got: $MEM2" >&2
        exit 1
    fi
    echo "  Hardware Linux DRM (/dev/dri/card0) probe OK!"
else
    echo ""
    echo "=== 6. Hardware Linux DRM Probe Smoke Check (skipped: /dev/dri/card0 not readable by $(id -un); join video group to enable) ==="
fi

echo ""
echo "=== CAPABILITY-CONFINED PURE-IX GPU COMPUTE, DMA & ISOLATION DEMO PASSED ==="
