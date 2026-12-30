#!/usr/bin/env bash
# Parallel + Incremental Full-`Lir.Opt` `con-ix` Build & Verification Script (`Ix 0.7`)
#
# Compiles the 7-root `con-ix` kernel closure (`--nat-cells --replay-only --opt`) using
# parallel + HMAC-authenticated B2M16 incremental `ixcc`, optionally emits the standalone
# `con-ix` ELF64 binary (`emit-con-ix`), and verifies it fail-closed with `verify-con-ix`
# (including a 1-byte tamper negative control).
#
# Usage:
#   scripts/build-con-ix-07-inc.sh --ixe <con_ix_7roots_eq.ixe> [options]
#
# Options:
#   --ixe <path>         Input frozen `.ixe` artifact (required unless --export is set)
#   --export             Export `con_ix_7roots_eq.ixe` from `tools/con-ix-export/ExportEntry.lean`
#   --cache-dir <dir>    Incremental cache directory (default: <out-dir>/ixcc-cache)
#   --no-cache           Disable incremental cache (uncached parallel build)
#   --workers <N>        Worker thread count (default: nproc)
#   --out-dir <dir>      Output directory (default: temporary directory)
#   --obj-out <path>     Output `.o` path (default: <out-dir>/con_ix.o)
#   --elf-out <path>     Output ELF path (default: <out-dir>/con-ix)
#   --profile <name>     `emit-con-ix` profile: ref4|compact32|prod32 (default: compact32)
#   --verify             Run `emit-con-ix` + `verify-con-ix` + 1-byte tamper check
#   --skip-build         Skip `lake build` of `ixcc` / `emit-con-ix` / `verify-con-ix`
#   --stats              Print detailed per-stage timing and cache statistics (default: on)
#   --quiet-stats        Omit `--stats` from `ixcc compile`
#   -h, --help           Show this help

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
IXCC_DIR="${REPO_ROOT}/IxCC"

IXE_PATH=""
DO_EXPORT=0
CACHE_DIR=""
NO_CACHE=0
WORKERS="$(nproc 2>/dev/null || echo 4)"
OUT_DIR=""
OBJ_OUT=""
ELF_OUT=""
PROFILE="compact32"
DO_VERIFY=0
SKIP_BUILD=0
SHOW_STATS=1

while [[ $# -gt 0 ]]; do
  case "$1" in
    --ixe)          IXE_PATH="$2"; shift 2 ;;
    --export)       DO_EXPORT=1; shift ;;
    --cache-dir)    CACHE_DIR="$2"; shift 2 ;;
    --no-cache)     NO_CACHE=1; shift ;;
    --workers)      WORKERS="$2"; shift 2 ;;
    --out-dir)      OUT_DIR="$2"; shift 2 ;;
    --obj-out)      OBJ_OUT="$2"; shift 2 ;;
    --elf-out)      ELF_OUT="$2"; shift 2 ;;
    --profile)      PROFILE="$2"; shift 2 ;;
    --verify)       DO_VERIFY=1; shift ;;
    --skip-build)   SKIP_BUILD=1; shift ;;
    --stats)        SHOW_STATS=1; shift ;;
    --quiet-stats)  SHOW_STATS=0; shift ;;
    -h|--help)
      sed -n '2,25p' "$0"
      exit 0 ;;
    *)
      echo "build-con-ix-07-inc: unknown argument: $1" >&2
      exit 2 ;;
  esac
done

if [[ -z "${OUT_DIR}" ]]; then
  OUT_DIR="$(mktemp -d "${TMPDIR:-/tmp}/con-ix-07-inc.XXXXXX")"
else
  mkdir -p "${OUT_DIR}"
fi

if [[ -z "${OBJ_OUT}" ]]; then
  OBJ_OUT="${OUT_DIR}/con_ix.o"
fi
if [[ -z "${ELF_OUT}" ]]; then
  ELF_OUT="${OUT_DIR}/con-ix"
fi
if [[ "${NO_CACHE}" -eq 0 && -z "${CACHE_DIR}" ]]; then
  CACHE_DIR="${OUT_DIR}/ixcc-cache"
fi

if [[ "${DO_EXPORT}" -eq 1 ]]; then
  if [[ -z "${IXE_PATH}" ]]; then
    IXE_PATH="${OUT_DIR}/con_ix_7roots_eq.ixe"
  fi
  echo "=== Exporting con-ix 7-root .ixe -> ${IXE_PATH} ===" >&2
  IX_COMPILE_BIN="${IX_COMPILE_BIN:-ix-compile}"
  if ! command -v "${IX_COMPILE_BIN}" >/dev/null 2>&1; then
    echo "build-con-ix-07-inc: ix-compile not found in PATH (set IX_COMPILE_BIN)" >&2
    exit 1
  fi
  CONSTS_FILE="${OUT_DIR}/con_ix_7roots.consts"
  cat > "${CONSTS_FILE}" <<'EOF'
conix_env_empty
conix_env_add_batch
conix_check_batch
conix_self_test
conix_worker_cache_empty
conix_check_batch_cached
conix_env_task_count
IxCC.NatEntry.add
IxCC.NatEntry.sub
IxCC.NatEntry.mul
IxCC.NatEntry.div
IxCC.NatEntry.mod
IxCC.NatEntry.pow
IxCC.NatEntry.beq
IxCC.NatEntry.ble
IxCC.NatEntry.blt
IxCC.NatEntry.land
IxCC.NatEntry.lor
IxCC.NatEntry.xor
IxCC.NatEntry.shiftLeft
IxCC.NatEntry.shiftRight
IxCC.NatEntry.pred
IxCC.NatEntry.gcd
IxCC.NatEntry.add_eqn
IxCC.NatEntry.sub_eqn
IxCC.NatEntry.mul_eqn
IxCC.NatEntry.div_eqn
IxCC.NatEntry.mod_eqn
IxCC.NatEntry.pow_eqn
IxCC.NatEntry.beq_eqn
IxCC.NatEntry.ble_eqn
IxCC.NatEntry.blt_eqn
IxCC.NatEntry.land_eqn
IxCC.NatEntry.lor_eqn
IxCC.NatEntry.xor_eqn
IxCC.NatEntry.shiftLeft_eqn
IxCC.NatEntry.shiftRight_eqn
IxCC.NatEntry.pred_eqn
IxCC.NatEntry.gcd_eqn
IxCC.NatRep.toLimbs_zero_eqn
IxCC.NatRep.toLimbs_succ_eqn
IxCC.NatRep.ofLimbs_nil_eqn
IxCC.NatRep.ofLimbs_cons_eqn
EOF
  (
    cd "${IXCC_DIR}"
    lake env "${IX_COMPILE_BIN}" --no-build \
      --consts-file "${CONSTS_FILE}" \
      --equations \
      -o "${IXE_PATH}" \
      "${REPO_ROOT}/tools/con-ix-export/ExportEntry.lean"
  )
fi

if [[ -z "${IXE_PATH}" || ! -f "${IXE_PATH}" ]]; then
  echo "build-con-ix-07-inc: input .ixe not found (pass --ixe <path> or --export)" >&2
  exit 1
fi

if [[ "${SKIP_BUILD}" -eq 0 ]]; then
  TARGETS=(ixcc)
  if [[ "${DO_VERIFY}" -eq 1 ]]; then
    TARGETS+=(emit-con-ix verify-con-ix)
  fi
  echo "=== Building IxCC targets: ${TARGETS[*]} ===" >&2
  (
    cd "${IXCC_DIR}"
    lake build "${TARGETS[@]}" --wfail
  )
fi

IXCC_BIN="${IXCC_DIR}/.lake/build/bin/ixcc"
EMIT_BIN="${IXCC_DIR}/.lake/build/bin/emit-con-ix"
VERIFY_BIN="${IXCC_DIR}/.lake/build/bin/verify-con-ix"

if [[ ! -x "${IXCC_BIN}" ]]; then
  echo "build-con-ix-07-inc: missing executable ${IXCC_BIN}" >&2
  exit 1
fi

COMPILE_ARGS=(
  compile
  "${IXE_PATH}"
  --root conix_env_empty
  --root conix_env_add_batch
  --root conix_check_batch
  --root conix_self_test
  --root conix_worker_cache_empty
  --root conix_check_batch_cached
  --root conix_env_task_count
  --nat-cells
  --replay-only
  --opt
  --workers "${WORKERS}"
  --max-total-bytes 536870912
  --max-records 500000
  --max-blobs 262144
  --max-record-bytes 67108864
  --max-depth 65536
  -o "${OBJ_OUT}"
)

if [[ "${SHOW_STATS}" -eq 1 ]]; then
  COMPILE_ARGS+=(--stats)
fi

if [[ "${NO_CACHE}" -eq 1 ]]; then
  COMPILE_ARGS+=(--no-cache)
else
  mkdir -p "${CACHE_DIR}"
  COMPILE_ARGS+=(--cache-dir "${CACHE_DIR}")
fi

CACHE_DESC="${CACHE_DIR}"
if [[ "${NO_CACHE}" -eq 1 ]]; then
  CACHE_DESC="off"
fi
echo "=== Compiling full-Lir.Opt con-ix (${WORKERS} workers, cache=${CACHE_DESC}) ===" >&2
if command -v /usr/bin/time >/dev/null 2>&1; then
  /usr/bin/time -f "CONIX_COMPILE_WALL_S=%e CONIX_COMPILE_RSS_KB=%M" \
    "${IXCC_BIN}" "${COMPILE_ARGS[@]}"
else
  "${IXCC_BIN}" "${COMPILE_ARGS[@]}"
fi

OBJ_SHA="$(sha256sum "${OBJ_OUT}" | awk '{print $1}')"
OBJ_BYTES="$(wc -c < "${OBJ_OUT}")"
echo "CONIX_OBJ_PATH=${OBJ_OUT}"
echo "CONIX_OBJ_BYTES=${OBJ_BYTES}"
echo "CONIX_OBJ_SHA256=${OBJ_SHA}"

if [[ "${DO_VERIFY}" -eq 1 ]]; then
  if [[ ! -x "${EMIT_BIN}" || ! -x "${VERIFY_BIN}" ]]; then
    echo "build-con-ix-07-inc: missing emit-con-ix or verify-con-ix in ${IXCC_DIR}/.lake/build/bin" >&2
    exit 1
  fi
  echo "=== Emitting standalone ELF (${PROFILE}) -> ${ELF_OUT} ===" >&2
  "${EMIT_BIN}" --obj "${OBJ_OUT}" --profile "${PROFILE}" -o "${ELF_OUT}"
  ELF_SHA="$(sha256sum "${ELF_OUT}" | awk '{print $1}')"
  ELF_BYTES="$(wc -c < "${ELF_OUT}")"
  echo "CONIX_ELF_PATH=${ELF_OUT}"
  echo "CONIX_ELF_BYTES=${ELF_BYTES}"
  echo "CONIX_ELF_SHA256=${ELF_SHA}"

  echo "=== Verifying ELF via verify-con-ix (Route B) ===" >&2
  "${VERIFY_BIN}" "${ELF_OUT}"

  TAMPER_ELF="${OUT_DIR}/con-ix.tampered"
  cp "${ELF_OUT}" "${TAMPER_ELF}"
  python3 -c '
import sys
p = sys.argv[1]
with open(p, "r+b") as f:
    f.seek(0, 2)
    sz = f.tell()
    pos = max(0, sz - 64)
    f.seek(pos)
    b = f.read(1)
    f.seek(pos)
    f.write(bytes([b[0] ^ 0x01]))
' "${TAMPER_ELF}"
  if "${VERIFY_BIN}" "${TAMPER_ELF}" >/dev/null 2>&1; then
    echo "build-con-ix-07-inc: ERROR: tampered ELF was unexpectedly accepted!" >&2
    rm -f "${TAMPER_ELF}"
    exit 1
  fi
  rm -f "${TAMPER_ELF}"
  echo "CONIX_VERIFY_PASS=1 (positive + 1-byte tamper fail-closed)"
fi
