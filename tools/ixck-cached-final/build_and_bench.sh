#!/usr/bin/env bash
# End-to-end link, `check-cert`, `--verify-mprotect`, and Phase-A/Phase-B
# benchmark runner for certified `IxCC --nat-cells` `CachedFinal` objects.
#
# Writes all build outputs under `${IXCK_CF_OUT:-/tmp/ixck-cached-final-out}`
# so the git worktree remains 100% clean.
#
# Usage:
#   ./tools/ixck-cached-final/build_and_bench.sh \
#       --obj /path/to/ixck_cached_final.o \
#       [--ixe /path/to/cached_final_4roots.ixe --cert /path/to/ixck_cached_final.cert] \
#       [--input /path/to/InitStd.cfkc] [-t 16] [--batch-size 256]
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
OUT_DIR="${IXCK_CF_OUT:-/tmp/ixck-cached-final-out}"
IXCC_BIN="${IXCC_BIN:-$REPO_ROOT/IxCC/.lake/build/bin/ixcc}"

OBJ=""
IXE_CLOSURE=""
CERT=""
INPUT=""
WORKERS="${IXCK_CF_WORKERS:-16}"
BATCH_SIZE="${IXCK_CF_BATCH_SIZE:-256}"
FUEL="${IXCK_CF_FUEL:-100000}"

while [[ $# -gt 0 ]]; do
  case "$1" in
    --obj)        OBJ="$2"; shift 2 ;;
    --ixe)        IXE_CLOSURE="$2"; shift 2 ;;
    --cert)       CERT="$2"; shift 2 ;;
    --input)      INPUT="$2"; shift 2 ;;
    -t|--workers) WORKERS="$2"; shift 2 ;;
    --batch-size) BATCH_SIZE="$2"; shift 2 ;;
    --fuel)       FUEL="$2"; shift 2 ;;
    *) echo "unknown arg: $1" >&2; exit 2 ;;
  esac
done

if [[ -z "$OBJ" ]]; then
  echo "error: --obj <ixck_cached_final.o> is required" >&2
  exit 2
fi

mkdir -p "$OUT_DIR"

if [[ -n "$IXE_CLOSURE" && -n "$CERT" ]]; then
  echo "=== [1/4] Verify IxCC --nat-cells certificate ==="
  "$IXCC_BIN" check-cert "$IXE_CLOSURE" \
    --root cached_final_env_empty \
    --root cached_final_env_add_batch \
    --root cached_final_check_batch \
    --root cached_final_selftest \
    --nat-cells --cert "$CERT" --stats
else
  echo "=== [1/4] Skipping check-cert (pass --ixe and --cert to verify) ==="
fi

echo "=== [2/4] Compile & link C11/pthread mprotect harness (-Wall -Wextra -Werror) ==="
cc -O3 -std=c11 -Wall -Wextra -Werror -pthread -DIXCC_NAT_CELLS \
  "$SCRIPT_DIR/ixck_cached_final_harness.c" \
  "$SCRIPT_DIR/ixe_loader.c" \
  "$OBJ" \
  -o "$OUT_DIR/ixck_cached_final_driver"

echo "=== [3/4] Run self-tests & hardware PROT_READ mprotect verification ==="
"$OUT_DIR/ixck_cached_final_driver" --selftest 0
"$OUT_DIR/ixck_cached_final_driver" --selftest 1
"$OUT_DIR/ixck_cached_final_driver" --verify-mprotect -t "$WORKERS" --reps 100 --fuel "$FUEL"

if [[ -n "$INPUT" ]]; then
  echo "=== [4/4] Run full Phase-A/Phase-B check on $INPUT (-t $WORKERS, batch=$BATCH_SIZE) ==="
  "$OUT_DIR/ixck_cached_final_driver" --env "$INPUT" \
    -t "$WORKERS" --batch-size "$BATCH_SIZE" --fuel "$FUEL"
else
  echo "=== [4/4] No --input supplied; driver ready at $OUT_DIR/ixck_cached_final_driver ==="
fi
