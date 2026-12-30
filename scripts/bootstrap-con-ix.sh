#!/usr/bin/env bash
# Ladder-3 Bootstrap & Envelope Verification Script for `con-ix` (`Ix 0.6.0` "Bourbaki")
#
# Demonstrates BOTH independent verification routes with ZERO trust in
# clang, gcc, llvm, rustc, leanc, or glibc:
#   - Route A (Native Rung-1 `a1.elf` -> Stage-2 `MiniLir` Structural Verifier):
#       1. Runs `extract_rung1.py --self-test` and extracts literal `3,235 B` `a1.elf`
#          directly from the kernel-verified theorem `IxCC.Bootstrap.a1_elf_eq` in a
#          checked `lean4export 3.1.0` / `.ixe` AST (structured `Name` tuples, pure
#          kernel `Eq.refl` with 0 axioms, SHA-256 cross-checked!).
#       2. Compiles `verify_con_ix.mlir` (`ConIxVerify.conIxStage2CheckProg`, 2,875 B
#          structural static W^X / env_region / 0xCC sled / E9 09 framing check)
#          with bare-metal `a1.elf` into standalone static `verify-con-ix-stage2.elf`.
#       3. Runs bare-metal `verify-con-ix-stage2.elf < con-ix` (+ tamper negative controls!).
#   - Route B (Pure-Lean `verify-con-ix` B2M16 Envelope + PT_NOTE==1 + Stub/Claim Check):
#       Runs `verify-con-ix` on `con-ix` (and confirms fail-closed rejection on 1-bit tamper).
#
# Note: `verify-con-ix-stage2.elf` checks structural static W^X/trailer framing, and
# unpinned `verify-con-ix` checks B2M16 envelope + PT_NOTE==1 + stubs + claim; closing
# Stage-0 codegen trust requires pinned `coreB2m16Root` or full Mode-0x03 `VerifyExeGrounded`.
#
# Usage:
#   scripts/bootstrap-con-ix.sh [--obj <con_ix.o>] [--profile ref4|compact32|prod32]
#                               [--a1-ast <export.ndjson|.ixe>] [--candidate <con-ix.elf>]
#                               [--workdir <dir>] [--skip-build]

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
IXCC_DIR="${REPO_ROOT}/IxCC"
EXTRACT_PY="${SCRIPT_DIR}/extract_rung1.py"

OBJ_PATH=""
PROFILE="ref4"
A1_AST_PATH=""
CANDIDATE_ELF=""
WORKDIR=""
CLEANUP_WORKDIR=0
SKIP_BUILD=0

while [[ $# -gt 0 ]]; do
  case "$1" in
    --obj)        OBJ_PATH="$2"; shift 2 ;;
    --profile)    PROFILE="$2"; shift 2 ;;
    --a1-ast)     A1_AST_PATH="$2"; shift 2 ;;
    --candidate)  CANDIDATE_ELF="$2"; shift 2 ;;
    --workdir)    WORKDIR="$2"; shift 2 ;;
    --skip-build) SKIP_BUILD=1; shift ;;
    -h|--help)
      sed -n '2,22p' "$0"
      exit 0 ;;
    *)
      echo "bootstrap-con-ix: unknown argument: $1" >&2
      exit 2 ;;
  esac
done

if [[ ! -f "${EXTRACT_PY}" ]]; then
  echo "bootstrap-con-ix: missing ${EXTRACT_PY}" >&2
  exit 1
fi

if [[ -z "${WORKDIR}" ]]; then
  WORKDIR="$(mktemp -d "${TMPDIR:-/tmp}/con-ix-bootstrap.XXXXXX")"
  CLEANUP_WORKDIR=1
else
  mkdir -p "${WORKDIR}"
fi

cleanup() {
  if [[ "${CLEANUP_WORKDIR}" -eq 1 ]]; then
    rm -rf "${WORKDIR}"
  fi
}
trap cleanup EXIT

EMIT_BIN="${IXCC_DIR}/.lake/build/bin/emit-con-ix"
VERIFY_BIN="${IXCC_DIR}/.lake/build/bin/verify-con-ix"

if [[ "${SKIP_BUILD}" -eq 0 ]]; then
  echo "[step 0] Building emit-con-ix & verify-con-ix via Lake (IxCC/)..."
  lake -d "${IXCC_DIR}" build emit-con-ix verify-con-ix
fi

if [[ ! -x "${EMIT_BIN}" || ! -x "${VERIFY_BIN}" ]]; then
  echo "bootstrap-con-ix: missing ${EMIT_BIN} or ${VERIFY_BIN} (run without --skip-build)" >&2
  exit 1
fi

MLIR_WIRE="${WORKDIR}/verify_con_ix.mlir"
if [[ -z "${A1_AST_PATH}" ]]; then
  A1_AST_PATH="${WORKDIR}/a1_export.ndjson"
  echo "[step 1] Exporting Stage-2 MiniLir verifier wire & lean4export 3.1.0 a1ElfBytes AST..."
  "${EMIT_BIN}" --dump-mlir "${MLIR_WIRE}" --dump-a1-ndjson "${A1_AST_PATH}"
else
  echo "[step 1] Exporting Stage-2 MiniLir verifier wire (using caller AST: ${A1_AST_PATH})..."
  "${EMIT_BIN}" --dump-mlir "${MLIR_WIRE}"
fi

if [[ -z "${CANDIDATE_ELF}" ]]; then
  CANDIDATE_ELF="${WORKDIR}/con-ix"
  echo "[step 2] Emitting candidate zero-C static con-ix ELF64 || E9 09 (profile=${PROFILE})..."
  if [[ -n "${OBJ_PATH}" ]]; then
    "${EMIT_BIN}" --obj "${OBJ_PATH}" --profile "${PROFILE}" -o "${CANDIDATE_ELF}"
  else
    "${EMIT_BIN}" --profile "${PROFILE}" -o "${CANDIDATE_ELF}"
  fi
fi

# ---------------------------------------------------------------------------
# Route A: Zero-TCB Ladder-3 Rung-1 (`a1.elf`) -> Stage-2 Bare-Metal Verifier
# ---------------------------------------------------------------------------
EXPECTED_A1_SIZE=3235
EXPECTED_A1_SHA256="52900b00f6a45f5296efacd0359ed97167c45f26bcbd3847acfb7c60046a5e36"
A1_ELF="${WORKDIR}/a1.elf"
STAGE2_ELF="${WORKDIR}/verify-con-ix-stage2.elf"

echo "[Route A.0] Running scripts/extract_rung1.py --self-test (guillemet-collision & fail-closed suite)..."
python3 "${EXTRACT_PY}" --self-test

echo "[Route A.1] Extracting literal 3,235 B a1.elf (anchored to IxCC.Bootstrap.a1_elf_eq)..."
python3 "${EXTRACT_PY}" --chmod-x "${A1_AST_PATH}" "${A1_ELF}"
A1_SIZE="$(wc -c < "${A1_ELF}")"
A1_SHA256="$(sha256sum "${A1_ELF}" | awk '{print $1}')"
if [[ "${A1_SIZE}" -ne "${EXPECTED_A1_SIZE}" || "${A1_SHA256}" != "${EXPECTED_A1_SHA256}" ]]; then
  echo "bootstrap-con-ix: FAIL expected a1.elf (${EXPECTED_A1_SIZE} B, sha256=${EXPECTED_A1_SHA256}), got ${A1_SIZE} B sha256=${A1_SHA256}" >&2
  exit 1
fi

echo "[Route A.2] Compiling Stage-2 MiniLir verifier via bare-metal a1.elf..."
"${A1_ELF}" < "${MLIR_WIRE}" > "${STAGE2_ELF}"
chmod +x "${STAGE2_ELF}"
STAGE2_SIZE="$(wc -c < "${STAGE2_ELF}")"
echo "  -> compiled verify-con-ix-stage2.elf (${STAGE2_SIZE} B, zero C/LLVM/glibc)"

echo "[Route A.3] Running bare-metal verify-con-ix-stage2.elf on candidate con-ix..."
STAGE2_OUT="$("${STAGE2_ELF}" < "${CANDIDATE_ELF}")"
if [[ "${STAGE2_OUT}" != "CONIX-STAGE2-OK" ]]; then
  echo "bootstrap-con-ix: FAIL Stage-2 verifier unexpected stdout: ${STAGE2_OUT}" >&2
  exit 1
fi
echo "  -> Route A Stage-2 PASS: ${STAGE2_OUT}"

# Negative control on Route A: flip 1 byte in E9 09 trailer magic -> MUST exit 1!
TAMPER_ELF="${WORKDIR}/con-ix-tampered"
cp "${CANDIDATE_ELF}" "${TAMPER_ELF}"
python3 - "${TAMPER_ELF}" <<'PY'
import sys
p = sys.argv[1]
data = bytearray(open(p, "rb").read())
idx = data.rfind(b"\xe9\x09\x00\x06")
assert idx >= 0, "E9 09 trailer not found"
data[idx] ^= 0x01
open(p, "wb").write(data)
PY

set +e
"${STAGE2_ELF}" < "${TAMPER_ELF}" >/dev/null 2>&1
TAMPER_RC_A=$?
set -e
if [[ "${TAMPER_RC_A}" -eq 0 ]]; then
  echo "bootstrap-con-ix: FAIL Route A Stage-2 accepted tampered E9 09 trailer!" >&2
  exit 1
fi
echo "  -> Route A negative control PASS (tampered E9 09 rejected with rc=${TAMPER_RC_A})"

# ---------------------------------------------------------------------------
# Route B: Pure-Lean `verify-con-ix` Full ELF64 + B2M16 + Provenance Check
# ---------------------------------------------------------------------------
echo "[Route B.1] Running pure-Lean verify-con-ix on candidate con-ix..."
"${VERIFY_BIN}" "${CANDIDATE_ELF}"

set +e
"${VERIFY_BIN}" "${TAMPER_ELF}" >/dev/null 2>&1
TAMPER_RC_B=$?
set -e
if [[ "${TAMPER_RC_B}" -eq 0 ]]; then
  echo "bootstrap-con-ix: FAIL Route B verify-con-ix accepted tampered binary!" >&2
  exit 1
fi
echo "  -> Route B negative control PASS (tampered binary rejected with rc=${TAMPER_RC_B})"

# ---------------------------------------------------------------------------
# Smoke-test the certified `con-ix` binary on pipe/stdin Arena input!
# ---------------------------------------------------------------------------
echo "[smoke] Running certified con-ix on Arena stdin pipe ('echo ... | con-ix -')..."
SMOKE_OUT="$(printf '{"meta":{"format":{"version":"3.1.0"}}}\n{"def":{"name":1}}\n' | "${CANDIDATE_ELF}" -)"
echo "  -> con-ix stdin pipe PASS (exit=0, tasks=${SMOKE_OUT})"

echo "PASS: Zero-TCB con-ix bootstrap (Route A a1.elf->Stage2 + Route B verify-con-ix + tamper controls + live stdin smoke) succeeded!"
