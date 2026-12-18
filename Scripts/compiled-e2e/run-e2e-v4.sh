#!/usr/bin/env bash
set -euo pipefail
ulimit -s unlimited
cd /home/sam/repos/ix

NAME=${1:?usage: run-e2e-v4.sh <name> <ixe-path> <ixes-path>}
IXE=${2:?pass .ixe path}
IXES=${3:?pass .ixes path}

E2E=/opt/dlami/nvme/ix-bench/e2e-compiled
ART_PATH=${ART_PATH:-$E2E/ixvm-c/ixvm-c-v5.ixa}
AGGR_PATH=${AGGR_PATH:-$E2E/aggr-v11-fixed/envelope.ixa}
PIN_PATH="${ART_PATH}.pin.json"
BUNDLE_DIR=${BUNDLE_DIR:-$E2E/stage3/optb-u5/bundle-u5}
OUTER_KEYS=${OUTER_KEYS:-$E2E/stage3/optb-u5/outer-keys-u5}

MAX_RAM=${MAX_RAM:-234}
ADMISSION_BUFFER_RATIO=${IX_ADMISSION_BUFFER_RATIO:-0.10}
MAX_CELLS=${AIUR_TRACE_SHARD_MAX_CELLS:-}
WRAP_MAX_CELLS=${IX_WRAP_MAX_CELLS:-}
MAX_ROOT_WRAPS=${IX_MAX_ROOT_WRAPS:-2}
COMPRESS_PROFILE_FLAG=${COMPRESS_PROFILE_FLAG:---compact}
OUTER_VK_NAME=${OUTER_VK_NAME:-outer-stark-compact-lb5.vk}
STAGE3_RECOMPUTE_TREE_BYTES=${STAGE3_RECOMPUTE_TREE_BYTES:-4294967296}

for req in \
  "$IXE" "$IXES" "$ART_PATH" "$PIN_PATH" "$AGGR_PATH" \
  "$BUNDLE_DIR/bundle.json" "$OUTER_KEYS/$OUTER_VK_NAME" "$OUTER_KEYS/outer-meta.json"; do
  if [[ ! -f "$req" ]]; then
    echo "ERROR: missing required file: $req" >&2
    exit 1
  fi
done

OUT=${OUT:-$E2E/e2e-${NAME}}
if [[ "${RESUME:-0}" != "1" ]]; then
  rm -rf "$OUT"
fi
mkdir -p "$OUT/home/.ix"

read -r ART_DIGEST PIN_DIGEST <<< "$(lake env lean --stdin << EOF
import Ix.Address.Pure
#eval show IO Unit from do
  let a ← IO.FS.readBinFile "$ART_PATH"
  let p ← IO.FS.readBinFile "$PIN_PATH"
  IO.println s!"{Address.blake3Pure a} {Address.blake3Pure p}"
EOF
)"

IX=/home/sam/repos/ix/.lake/build/bin/ix
CPP_LIB=$(dirname "$(g++ -print-file-name=libstdc++.so.6)")
export LD_LIBRARY_PATH="$CPP_LIB:/opt/dlami/nvme/ix-bench/cuda-driver-libs:/home/sam/repos/ix/.lake/build/lib:${LD_LIBRARY_PATH:-}"
export CUDA_HOME=/usr/local/cuda-13.5

export IX_IXVM_COMPILED_ARTIFACT="$ART_PATH"
export IX_IXVM_COMPILED_PIN="$PIN_PATH"
export IX_IXVM_COMPILED_PIN_DIGEST="$PIN_DIGEST"
export IX_IXVM_COMPILED_DIGEST="$ART_DIGEST"
export IX_AGGR_COMPILED_ARTIFACT="$AGGR_PATH"
export IX_AGGR_ARTIFACT="$AGGR_PATH"
export IX_FORMAL_NATIVE=1
export AIUR_GPU_TRACE=compiled-or-cpu
if [[ -n "$MAX_CELLS" ]]; then
  export AIUR_TRACE_SHARD_MAX_CELLS="$MAX_CELLS"
else
  unset AIUR_TRACE_SHARD_MAX_CELLS
fi
if [[ -n "$WRAP_MAX_CELLS" ]]; then
  export IX_WRAP_MAX_CELLS="$WRAP_MAX_CELLS"
else
  unset IX_WRAP_MAX_CELLS
fi
export IX_MAX_ROOT_WRAPS="$MAX_ROOT_WRAPS"
export IX_ADMISSION_BUFFER_RATIO="$ADMISSION_BUFFER_RATIO"

RECOMPUTE_TREE_BYTES=${MULTI_STARK_RECOMPUTE_TREE_BYTES:-8589934592}

if [[ -n "${MULTI_STARK_LDE_STORAGE:-}" ]]; then
  export MULTI_STARK_LDE_STORAGE
else
  unset MULTI_STARK_LDE_STORAGE
fi
if [[ "$RECOMPUTE_TREE_BYTES" == "auto" ]]; then
  unset MULTI_STARK_RECOMPUTE_TREE_BYTES
else
  export MULTI_STARK_RECOMPUTE_TREE_BYTES="$RECOMPUTE_TREE_BYTES"
fi
export MULTI_STARK_CUDA_DEVICE=0
export IX_PROVER_SPILL_DIR=0
export MULTI_STARK_CUDA_HOST_SPILL=0
export IX_SHRINK_SPILL_DIR=none
export IX_SHRINK_PROVER_CACHE=${IX_SHRINK_PROVER_CACHE:-none}
export IX_PROVER_KEY_CACHE=none
export MULTI_STARK_QUOTIENT_JIT_CACHE_DIR=/opt/dlami/nvme/ix-bench/qjit-cache
export MULTI_STARK_PHASE_TIMERS=1
export MIMALLOC_PURGE_DELAY=0
export MIMALLOC_PURGE_DECOMMITS=1
export HOME="$OUT/home"

echo "=== Full 3-Stage Compiled E2E Prove: $NAME ==="
echo "IXE=$IXE"
echo "IXES=$IXES"
echo "ART_PATH=$ART_PATH"
echo "AGGR_PATH=$AGGR_PATH"
echo "BUNDLE_DIR=$BUNDLE_DIR"
echo "OUTER_KEYS=$OUTER_KEYS"
echo "MAX_RAM=$MAX_RAM  IX_ADMISSION_BUFFER_RATIO=$IX_ADMISSION_BUFFER_RATIO  AIUR_TRACE_SHARD_MAX_CELLS=${AIUR_TRACE_SHARD_MAX_CELLS:-<auto>}"
echo "IX_WRAP_MAX_CELLS=${IX_WRAP_MAX_CELLS:-<auto>}  IX_MAX_ROOT_WRAPS=${IX_MAX_ROOT_WRAPS:-<auto>}  MULTI_STARK_RECOMPUTE_TREE_BYTES=${MULTI_STARK_RECOMPUTE_TREE_BYTES:-<auto>}  STAGE3_RECOMPUTE_TREE_BYTES=$STAGE3_RECOMPUTE_TREE_BYTES"

T0=$(date +%s)
/usr/bin/time -v "$IX" prove env "$IXE" \
  --ixes "$IXES" \
  --aggregate --lanes 1 --max-ram "$MAX_RAM" --dev-keys --allow-uncertified-ixvm \
  > "$OUT/prove.out" 2> "$OUT/prove.err"
T1=$(date +%s)

echo "=== STAGE 1+2 PROVE COMPLETE in $((T1 - T0))s ==="
cat "$OUT/prove.out"
ROOT_ADDR=$(grep -oE '[0-9a-f]{64}' "$OUT/prove.out" | tail -n 1)
echo "ROOT_ADDR=$ROOT_ADDR"

echo "=== STAGE 1+2 LOG HIGHLIGHTS ==="
grep -E "active executors|executor |claim [0-9]+ (executed|proven)|aggregate proof:|root wrap|end to end|Maximum resident|Elapsed" "$OUT/prove.err" | tail -n 60 || true

echo "=== STAGE 3 COMPRESS (clean subprocess, Recompute 4 GiB trees, ZERO spill) ==="
T_C0=$(date +%s)
MULTI_STARK_LDE_STORAGE=recompute \
MULTI_STARK_RECOMPUTE_TREE_BYTES="$STAGE3_RECOMPUTE_TREE_BYTES" \
/usr/bin/time -v "$IX" compress \
  --mode stark --profile compact --dev-keys --allow-uncertified-ixvm \
  --gpu-device 0 \
  --tiling2-bundle "$BUNDLE_DIR" \
  "$ROOT_ADDR" \
  > "$OUT/compress.out" 2> "$OUT/compress.err"
T_C1=$(date +%s)

echo "=== STAGE 3 COMPRESS COMPLETE in $((T_C1 - T_C0))s ==="
cat "$OUT/compress.out"
PROOF_ADDR=$(grep -oE '[0-9a-f]{64}' "$OUT/compress.out" | tail -n 1)
echo "PROOF_ADDR=$PROOF_ADDR"

echo "=== STAGE 3 LOG HIGHLIGHTS ==="
grep -E "Shrinking aggregate|\[shrink\]|hop [0-9]|compact-v1|proved|Maximum resident|Elapsed" "$OUT/compress.err" | tail -n 40 || true

echo "=== VERIFYING FINAL PROOF ==="
T2=$(date +%s)
/usr/bin/time -v "$IX" verify \
  --aggregate --dev-keys --allow-uncertified-ixvm \
  --ixe "$IXE" \
  --ixes "$IXES" \
  --outer-vk "$OUTER_KEYS/$OUTER_VK_NAME" \
  --outer-meta "$OUTER_KEYS/outer-meta.json" \
  "$PROOF_ADDR" \
  > "$OUT/verify.out" 2> "$OUT/verify.err"
T3=$(date +%s)

echo "=== VERIFY OUT ==="
cat "$OUT/verify.out"

python3 - "$OUT" "$PROOF_ADDR" "$((T1 - T0))" "$((T_C1 - T_C0))" "$((T3 - T2))" << 'PY'
import glob, os, re, sys

out_dir, proof_addr, s12_wall_s, s3_wall_s, verify_s = (
    sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
)
prove_err = open(os.path.join(out_dir, "prove.err")).read()
compress_err = open(os.path.join(out_dir, "compress.err")).read()
verify_err = open(os.path.join(out_dir, "verify.err")).read()

m_s12 = re.search(r"end to end (\d+)s", prove_err)
s12_inproc_s = int(m_s12.group(1)) if m_s12 else None

def max_rss_gib(txt):
    m = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", txt)
    return int(m.group(1)) / (1024.0 * 1024.0) if m else None

def fmt_min(s):
    return f"{s}s ({s/60.0:.2f}m)" if s is not None else "n/a"

# Locate compressed proof blob in store
store_root = os.path.join(out_dir, "home", ".ix", "store")
matches = []
if proof_addr:
    for p in glob.glob(os.path.join(store_root, "**", "*"), recursive=True):
        if os.path.isfile(p) and proof_addr in p.replace(os.sep, ""):
            matches.append((os.path.getsize(p), p))

prove_total_s = s12_wall_s + s3_wall_s
print("\n=== E2E METRICS SUMMARY ===")
print(f"Stage 1+2 wall : {fmt_min(s12_wall_s)} (in-process {fmt_min(s12_inproc_s)})")
print(f"Stage 3 wall   : {fmt_min(s3_wall_s)}")
print(f"Prove+Cmp total: {fmt_min(prove_total_s)}")
print(f"Verify wall    : {fmt_min(verify_s)}")
print(f"Total E2E wall : {fmt_min(prove_total_s + verify_s)}")
prss = max_rss_gib(prove_err)
crss = max_rss_gib(compress_err)
vrss = max_rss_gib(verify_err)
print(f"Stage 1+2 RSS  : {prss:.2f} GiB" if prss is not None else "Stage 1+2 RSS  : n/a")
print(f"Stage 3 RSS    : {crss:.2f} GiB" if crss is not None else "Stage 3 RSS    : n/a")
print(f"Verify peak RSS: {vrss:.2f} GiB" if vrss is not None else "Verify peak RSS: n/a")
if matches:
    sz, path = matches[0]
    print(f"Proof blob     : {sz:,d} B ({sz/1024.0:.2f} KiB) [{path}]")
else:
    print(f"Proof blob     : not found in {store_root} for {proof_addr}")
PY
