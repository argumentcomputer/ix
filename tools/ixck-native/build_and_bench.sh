#!/usr/bin/env bash
# Fail-closed replay-only compile, `check-cert --nat-cells` byte-replay, link, `--verify-mprotect`,
# and Phase-A/Phase-B benchmark runner for `ixck-native` (`Native`, uncertified `--replay-only` staging).
#
# Zero Python dependencies; zero untracked `.json` sidecars; writes all build
# outputs under `${IXCK_CF_OUT:-/tmp/ixck-native-out}`.
#
# Usage:
#   # Full compile -> check-cert -> link -> verify -> benchmark:
#   ./tools/ixck-native/build_and_bench.sh \
#       --closure /path/to/native_7roots.ixe [--isa modern|base] \
#       [--input /path/to/InitStd.cfkc] [-t 16] [--batch-size 16] [--worker-reset-mib M] [--stats]
#
#   # Link a prebuilt replay-only staging object (enforces check-cert byte-replay before linking):
#   ./tools/ixck-native/build_and_bench.sh \
#       --obj /path/to/ixck_native.o \
#       --closure /path/to/native_7roots.ixe \
#       --cert /path/to/ixck_native.cert [--isa modern|base] \
#       [--input /path/to/InitStd.cfkc] [-t 16] [--batch-size 16] [--worker-reset-mib M] [--stats]
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
OUT_DIR="${IXCK_CF_OUT:-/tmp/ixck-native-out}"
IXCC_BIN="${IXCC_BIN:-$REPO_ROOT/IxCC/.lake/build/bin/ixcc}"

OBJ=""
CLOSURE_IXE=""
CERT=""
INPUT=""
WORKERS="${IXCK_CF_WORKERS:-16}"
BATCH_SIZE="${IXCK_CF_BATCH_SIZE:-16}"
FUEL="${IXCK_CF_FUEL:-100000}"
IXCC_ISA="${IXCC_ISA:-modern}"
WORKER_RESET_MIB="${IXCK_CF_WORKER_RESET_MIB:-}"
STATS_FLAG=""
ALLOW_UNCERTIFIED=0

while [[ $# -gt 0 ]]; do
  case "$1" in
    --obj)                   OBJ="$2"; shift 2 ;;
    --closure|--ixe)         CLOSURE_IXE="$2"; shift 2 ;;
    --cert)                  CERT="$2"; shift 2 ;;
    --input)                 INPUT="$2"; shift 2 ;;
    --ixcc)                  IXCC_BIN="$2"; shift 2 ;;
    --isa)                   IXCC_ISA="$2"; shift 2 ;;
    -t|--workers)            WORKERS="$2"; shift 2 ;;
    --batch-size)            BATCH_SIZE="$2"; shift 2 ;;
    --fuel)                  FUEL="$2"; shift 2 ;;
    --worker-reset-mib)      WORKER_RESET_MIB="$2"; shift 2 ;;
    --stats)                 STATS_FLAG="--stats"; shift 1 ;;
    --allow-uncertified-obj) ALLOW_UNCERTIFIED=1; shift 1 ;;
    *) echo "unknown arg: $1" >&2; exit 2 ;;
  esac
done

mkdir -p "$OUT_DIR"

if [[ -n "$OBJ" ]]; then
  if [[ -n "$CLOSURE_IXE" && -n "$CERT" ]]; then
    echo "=== [1/3] Fail-closed check-cert --nat-cells (replay-only, isa=$IXCC_ISA) & link ixck-native ==="
    make -C "$SCRIPT_DIR" link-replay \
      OUT_DIR="$OUT_DIR" IXCC="$IXCC_BIN" IXCC_ISA="$IXCC_ISA" \
      CLOSURE_IXE="$CLOSURE_IXE" OBJ="$OBJ" CERT="$CERT"
  elif [[ "$ALLOW_UNCERTIFIED" -eq 1 ]]; then
    echo "=== [1/3] Linking uncertified object (--allow-uncertified-obj) ==="
    cc -O2 -std=c11 -Wall -Wextra -Werror -pthread -DIXCC_NAT_CELLS \
      "$SCRIPT_DIR/ixck_native_harness.c" \
      "$SCRIPT_DIR/ixe_loader.c" \
      "$OBJ" -o "$OUT_DIR/ixck-native"
  else
    echo "error: --obj requires --closure and --cert for fail-closed check-cert (or pass --allow-uncertified-obj)" >&2
    exit 2
  fi
elif [[ -n "$CLOSURE_IXE" ]]; then
  echo "=== [1/3] Replay-only staging compile (isa=$IXCC_ISA) -> check-cert --nat-cells -> link ixck-native ==="
  make -C "$SCRIPT_DIR" ixck-native \
    OUT_DIR="$OUT_DIR" IXCC="$IXCC_BIN" IXCC_ISA="$IXCC_ISA" CLOSURE_IXE="$CLOSURE_IXE"
else
  echo "error: specify --closure <native_7roots.ixe> (or --obj + --closure + --cert)" >&2
  exit 2
fi

echo "=== [2/3] Run self-tests (0..2) & hardware PROT_READ mprotect verification ==="
make -C "$SCRIPT_DIR" verify-native OUT_DIR="$OUT_DIR" WORKERS="$WORKERS"

if [[ -n "$INPUT" ]]; then
  echo "=== [3/3] Run Phase-A/Phase-B check on $INPUT (-t $WORKERS, batch=$BATCH_SIZE) ==="
  EXTRA_ARGS=()
  if [[ -n "$WORKER_RESET_MIB" ]]; then
    EXTRA_ARGS+=(--worker-reset-mib "$WORKER_RESET_MIB")
  fi
  if [[ -n "$STATS_FLAG" ]]; then
    EXTRA_ARGS+=("$STATS_FLAG")
  fi
  "$OUT_DIR/ixck-native" --env "$INPUT" \
    --workers "$WORKERS" --batch-size "$BATCH_SIZE" --fuel "$FUEL" "${EXTRA_ARGS[@]}"
else
  echo "=== [3/3] Replay-only staging binary ready at $OUT_DIR/ixck-native ==="
fi
