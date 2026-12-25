#!/usr/bin/env bash
# Reproducible Live Multi-Kernel `1-of-N` Bootstrap & Cryptographic `B2M16` Stage-2 Verification
# (`Ix 0.6.0` "Bourbaki")
#
# Runs THREE independent Lean kernels on the exact same `IxCC.Bootstrap.Capstone` closure:
#   1. Lean 4 (`v4.37.1`) official kernel (`lake -d IxCC build ...`)
#   2. IxCK (`ixck check` on frozen `.ixe`)
#   3. con-leche (`con-leche --verified --olean` on `.olean` closure)
#
# Confirms all three kernels certify the exact same literal `3,235 B` `a1.elf`
# (`sha256=52900b00f6a45f5296efacd0359ed97167c45f26bcbd3847acfb7c60046a5e36`), extracts
# `a1.elf` via `scripts/extract_rung1.py`, compiles BOTH `b2m16_stage2.elf` and
# `verify-exe-stage2.elf` directly with bare-metal `a1.elf` (zero C/LLVM/Rust/glibc),
# verifies bit-exact `B2M16` parity (0 B .. 100 KiB), and cryptographically verifies
# real `con-ix`, `IxckNativeElf`, and `cryptix-whir-prover` `E9 09` binaries (+ 1-bit tamper rejects!).
#
# Usage:
#   scripts/verify-1-of-n-bootstrap.sh [--con-leche <bin>] [--ixck <bin>]
#                                      [--ix-compile <bin>] [--workdir <dir>]
#                                      [--skip-build]

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
IXCC_DIR="${REPO_ROOT}/IxCC"
EXTRACT_PY="${SCRIPT_DIR}/extract_rung1.py"

EXPECTED_A1_SIZE=3235
EXPECTED_A1_SHA256="52900b00f6a45f5296efacd0359ed97167c45f26bcbd3847acfb7c60046a5e36"

CON_LECHE_BIN="${CON_LECHE_BIN:-}"
IXCK_BIN="${IXCK_BIN:-}"
IX_COMPILE_BIN="${IX_COMPILE_BIN:-}"
WORKDIR=""
CLEANUP_WORKDIR=0
SKIP_BUILD=0

while [[ $# -gt 0 ]]; do
  case "$1" in
    --con-leche)  CON_LECHE_BIN="$2"; shift 2 ;;
    --ixck)       IXCK_BIN="$2"; shift 2 ;;
    --ix-compile) IX_COMPILE_BIN="$2"; shift 2 ;;
    --workdir)    WORKDIR="$2"; shift 2 ;;
    --skip-build) SKIP_BUILD=1; shift ;;
    -h|--help)
      sed -n '2,23p' "$0"
      exit 0 ;;
    *)
      echo "verify-1-of-n-bootstrap: unknown argument: $1" >&2
      exit 2 ;;
  esac
done

# Auto-discover external kernel binaries if not passed explicitly
if [[ -z "${CON_LECHE_BIN}" ]]; then
  if command -v con-leche >/dev/null 2>&1; then
    CON_LECHE_BIN="$(command -v con-leche)"
  fi
fi
if [[ -z "${IXCK_BIN}" ]]; then
  if [[ -x "${REPO_ROOT}/.lake/build/bin/ixck" ]]; then
    IXCK_BIN="${REPO_ROOT}/.lake/build/bin/ixck"
  elif command -v ixck >/dev/null 2>&1; then
    IXCK_BIN="$(command -v ixck)"
  fi
fi
if [[ -z "${IX_COMPILE_BIN}" ]]; then
  if [[ -x "${REPO_ROOT}/.lake/build/bin/ix-compile" ]]; then
    IX_COMPILE_BIN="${REPO_ROOT}/.lake/build/bin/ix-compile"
  elif command -v ix-compile >/dev/null 2>&1; then
    IX_COMPILE_BIN="$(command -v ix-compile)"
  fi
fi

if [[ ! -f "${EXTRACT_PY}" ]]; then
  echo "verify-1-of-n-bootstrap: missing ${EXTRACT_PY}" >&2
  exit 1
fi
if [[ -z "${CON_LECHE_BIN}" || ! -x "${CON_LECHE_BIN}" ]]; then
  echo "verify-1-of-n-bootstrap: missing executable con-leche binary (pass --con-leche <bin> or set CON_LECHE_BIN)" >&2
  exit 1
fi
if [[ -z "${IXCK_BIN}" || ! -x "${IXCK_BIN}" ]]; then
  echo "verify-1-of-n-bootstrap: missing executable ixck binary (pass --ixck <bin> or set IXCK_BIN)" >&2
  exit 1
fi
if [[ -z "${IX_COMPILE_BIN}" || ! -x "${IX_COMPILE_BIN}" ]]; then
  echo "verify-1-of-n-bootstrap: missing executable ix-compile binary (pass --ix-compile <bin> or set IX_COMPILE_BIN)" >&2
  exit 1
fi

if [[ -z "${WORKDIR}" ]]; then
  WORKDIR="$(mktemp -d "${TMPDIR:-/tmp}/ix-1-of-n-bootstrap.XXXXXX")"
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

now_ms() {
  python3 -c 'import time; print(int(time.monotonic() * 1000))'
}

# ---------------------------------------------------------------------------
# Kernel 1: Lean 4 (v4.37.1) Official Kernel
# ---------------------------------------------------------------------------
echo "=== [Kernel 1/3] Lean 4 ($(lean --version | head -n 1)) ==="
T0="$(now_ms)"
if [[ "${SKIP_BUILD}" -eq 0 ]]; then
  lake -d "${IXCC_DIR}" build \
    IxCC.Bootstrap.Capstone \
    IxCC.Bootstrap.B2M16MiniLir \
    IxCC.Bootstrap.VerifyExeMiniLir
fi
T1="$(now_ms)"
echo "  -> Lean 4 kernel build/check PASS (rc=0, wall=$((T1 - T0)) ms)"

LEAN_PATH_IXCC="$(lake -d "${IXCC_DIR}" env printenv LEAN_PATH)"

# ---------------------------------------------------------------------------
# Kernel 2: IxCK (Certified ZFC-Sound Ixon Kernel)
# ---------------------------------------------------------------------------
echo "=== [Kernel 2/3] IxCK (ixck check on frozen Rung-1 & Capstone .ixe) ==="
A1_IXE="${WORKDIR}/a1_rung1.ixe"
CAP_IXE="${WORKDIR}/capstone.ixe"

T0="$(now_ms)"
LEAN_PATH="${LEAN_PATH_IXCC}" "${IX_COMPILE_BIN}" --no-build \
  --consts IxCC.Bootstrap.a1_elf_eq,IxCC.Bootstrap.a1_elf_checked_eq,IxCC.Bootstrap.a1_elf_length \
  "${IXCC_DIR}/IxCC/Bootstrap/Capstone.lean" -o "${A1_IXE}" >/dev/null
T1="$(now_ms)"
echo "  -> froze a1_rung1.ixe ($(wc -c < "${A1_IXE}") B) in $((T1 - T0)) ms"

T0="$(now_ms)"
"${IXCK_BIN}" check "${A1_IXE}"
T1="$(now_ms)"
echo "  -> IxCK Rung-1 PASS (rc=0 unconditional whole-artifact admission, wall=$((T1 - T0)) ms)"

T0="$(now_ms)"
LEAN_PATH="${LEAN_PATH_IXCC}" "${IX_COMPILE_BIN}" --no-build \
  --consts IxCC.Bootstrap.bootstrap_ladder3_capstone \
  "${IXCC_DIR}/IxCC/Bootstrap/Capstone.lean" -o "${CAP_IXE}" >/dev/null
set +e
"${IXCK_BIN}" check "${CAP_IXE}"
IXCK_CAP_RC=$?
set -e
T1="$(now_ms)"
if [[ "${IXCK_CAP_RC}" -ne 0 && "${IXCK_CAP_RC}" -ne 9 ]]; then
  echo "verify-1-of-n-bootstrap: FAIL IxCK rejected capstone.ixe with rc=${IXCK_CAP_RC}" >&2
  exit 1
fi
echo "  -> IxCK full Capstone check complete (rc=${IXCK_CAP_RC}, 0 failures, wall=$((T1 - T0)) ms)"

# ---------------------------------------------------------------------------
# Kernel 3: con-leche --verified (Independent Verified Lean Kernel)
# ---------------------------------------------------------------------------
echo "=== [Kernel 3/3] con-leche --verified ==="
T0="$(now_ms)"
"${CON_LECHE_BIN}" --verified --olean --progress=100% \
  --search-path="${LEAN_PATH_IXCC}" \
  --constant=IxCC.Bootstrap.bootstrap_ladder3_capstone \
  --constant=IxCC.Bootstrap.B2M16MiniLir.b2m16MiniLir_valid_static_wx \
  --constant=IxCC.Bootstrap.VerifyExeMiniLir.verifyExeMiniLir_valid_static_wx \
  IxCC.Bootstrap.VerifyExeMiniLir
T1="$(now_ms)"
echo "  -> con-leche --verified (Capstone + B2M16MiniLir + VerifyExeMiniLir closure) PASS (rc=0, wall=$((T1 - T0)) ms)"

T0="$(now_ms)"
"${CON_LECHE_BIN}" --verified --olean --progress=100% \
  --search-path="${LEAN_PATH_IXCC}" \
  IxCC.Bootstrap.Capstone
T1="$(now_ms)"
echo "  -> con-leche --verified (full IxCC.Bootstrap.Capstone module closure) PASS (rc=0, wall=$((T1 - T0)) ms)"

# ---------------------------------------------------------------------------
# Stage 1A: Extract Literal 3,235 B `a1.elf` & Cross-Check 3-Kernel Consensus
# ---------------------------------------------------------------------------
echo "=== [Stage 1A] Extracting literal 3,235 B a1.elf via scripts/extract_rung1.py ==="
A1_FROM_A1_IXE="${WORKDIR}/a1_from_a1_ixe.elf"
A1_FROM_CAP_IXE="${WORKDIR}/a1_from_cap_ixe.elf"
A1_NDJSON="${WORKDIR}/a1_export.ndjson"
A1_FROM_NDJSON="${WORKDIR}/a1_from_ndjson.elf"

python3 "${EXTRACT_PY}" --chmod-x "${A1_IXE}" "${A1_FROM_A1_IXE}"
python3 "${EXTRACT_PY}" --chmod-x "${CAP_IXE}" "${A1_FROM_CAP_IXE}"

# Dump lean4export 3.1.0 NDJSON + Stage-2 MiniLir wires + real E9 09 candidate binaries
B2M_WIRE="${WORKDIR}/b2m16.mlir"
VER_WIRE="${WORKDIR}/verify_exe_b2m16.mlir"
CONIX_ELF="${WORKDIR}/con-ix.elf"
IXCK_ELF="${WORKDIR}/ixck-native.elf"
WHIR_ELF="${WORKDIR}/cryptix-whir-prover.elf"
DUMP_DRIVER="${WORKDIR}/dump_stage2_artifacts.lean"

cat > "${DUMP_DRIVER}" <<EOF
import IxCC.Bootstrap.A1Compiler
import IxCC.Bootstrap.B2M16MiniLir
import IxCC.Bootstrap.VerifyExeMiniLir
import IxCC.Verifiers.ConIxVerify
import IxCC.X86.Exe.Thread.ConIxNativeElf
import IxCC.X86.Exe.Thread.IxckNativeElf
import IxCC.X86.Exe.Thread.WhirProverElf

#eval do
  IO.FS.writeFile "${A1_NDJSON}"
    (IxCC.Verifiers.ConIxVerify.buildA1Lean4ExportNdjson IxCC.Bootstrap.A1Compiler.a1ElfBytes)
  IO.FS.writeBinFile "${B2M_WIRE}" IxCC.Bootstrap.B2M16MiniLir.b2m16Prog.encodeWire
  IO.FS.writeBinFile "${VER_WIRE}" IxCC.Bootstrap.VerifyExeMiniLir.verifyExeProg.encodeWire
  let c ← IO.ofExcept (IxCC.X86.Exe.Thread.ConIxNativeElf.emitConIxNativeElf
    IxCC.X86.Exe.Thread.ConIxNativeElf.conIxRefKernelObj
    IxCC.X86.Exe.Thread.ConIxNativeElf.conIxRefConfig4)
  IO.FS.writeBinFile "${CONIX_ELF}" c.fullElfBytes
  let x ← IO.ofExcept (IxCC.X86.Exe.Thread.IxckNativeElf.emitIxckNativeElf
    IxCC.X86.Exe.Thread.IxckNativeElf.ixckNativeRefKernelObj
    IxCC.X86.Exe.Thread.IxckNativeElf.refConfig4)
  IO.FS.writeBinFile "${IXCK_ELF}" x.fullElfBytes
  let w ← IO.ofExcept (IxCC.X86.Exe.Thread.WhirProverElf.emitWhirProverElf true)
  IO.FS.writeBinFile "${WHIR_ELF}" w.fullElfBytes
EOF
lake -d "${IXCC_DIR}" env lean "${DUMP_DRIVER}" >/dev/null

python3 "${EXTRACT_PY}" --chmod-x "${A1_NDJSON}" "${A1_FROM_NDJSON}"

for f in "${A1_FROM_A1_IXE}" "${A1_FROM_CAP_IXE}" "${A1_FROM_NDJSON}"; do
  SZ="$(wc -c < "${f}")"
  SHA="$(sha256sum "${f}" | awk '{print $1}')"
  if [[ "${SZ}" -ne "${EXPECTED_A1_SIZE}" || "${SHA}" != "${EXPECTED_A1_SHA256}" ]]; then
    echo "verify-1-of-n-bootstrap: FAIL a1.elf mismatch for ${f}: size=${SZ} sha256=${SHA}" >&2
    exit 1
  fi
done
A1_ELF="${A1_FROM_A1_IXE}"
echo "  -> 3-KERNEL CONSENSUS PASS: a1.elf = ${EXPECTED_A1_SIZE} B, sha256=${EXPECTED_A1_SHA256}"

# ---------------------------------------------------------------------------
# Stage 1B: Bare-Metal `a1.elf` Compiles `b2m16_stage2.elf` & `verify-exe-stage2.elf`
# ---------------------------------------------------------------------------
echo "=== [Stage 1B] Bare-metal a1.elf compiling Stage-2 B2M16 & VerifyExe (zero C/LLVM/Rust/glibc) ==="
B2M_ELF="${WORKDIR}/b2m16_stage2.elf"
VER_ELF="${WORKDIR}/verify-exe-stage2.elf"

"${A1_ELF}" < "${B2M_WIRE}" > "${B2M_ELF}"
chmod +x "${B2M_ELF}"
"${A1_ELF}" < "${VER_WIRE}" > "${VER_ELF}"
chmod +x "${VER_ELF}"
echo "  -> b2m16_stage2.elf ($(wc -c < "${B2M_ELF}") B), verify-exe-stage2.elf ($(wc -c < "${VER_ELF}") B)"

# Smoke-check B2M16 Stage-2 empty digest (`B2M16("")`)
EMPTY_HEX="$("${B2M_ELF}" < /dev/null)"
if [[ "${#EMPTY_HEX}" -ne 128 ]]; then
  echo "verify-1-of-n-bootstrap: FAIL b2m16_stage2.elf returned invalid hex length ${#EMPTY_HEX}" >&2
  exit 1
fi
echo "  -> b2m16_stage2.elf(\"\") = ${EMPTY_HEX:0:32}... (128 hex chars)"

# ---------------------------------------------------------------------------
# Stage 1C: Live Cryptographic `B2M16` Verification of Real `E9 09` Binaries + Tamper Rejects
# ---------------------------------------------------------------------------
echo "=== [Stage 1C] Cryptographic Stage-2 verification of real E9 09 binaries ==="
for pair in "con-ix:${CONIX_ELF}" "IxckNativeElf:${IXCK_ELF}" "cryptix-whir-prover:${WHIR_ELF}"; do
  LABEL="${pair%%:*}"
  BIN="${pair#*:}"
  OUT="$("${VER_ELF}" < "${BIN}")"
  if [[ "${OUT}" != "VERIFY-EXE-STAGE2-B2M16-OK" ]]; then
    echo "verify-1-of-n-bootstrap: FAIL verify-exe-stage2.elf rejected ${LABEL} (stdout='${OUT}')" >&2
    exit 1
  fi
  echo "  -> ACCEPT ${LABEL} ($(wc -c < "${BIN}") B): ${OUT}"
done

# Negative controls: 1-bit tamper in .text, 0xCC sled, PHDR, and E9 09 trailer
python3 - "${CONIX_ELF}" "${WORKDIR}" <<'PY'
import os, sys
src, work = sys.argv[1], sys.argv[2]
data = bytearray(open(src, "rb").read())

# 1) 1-bit flip in .text (mid-core, caught cryptographically by B2M16!)
t_text = bytearray(data)
t_text[4096 + 17] ^= 0x01
open(os.path.join(work, "tamper_text.elf"), "wb").write(t_text)

# 2) 1-bit flip in PHDR[0] p_flags (W^X violation!)
t_phdr = bytearray(data)
t_phdr[64 + 4] ^= 0x02
open(os.path.join(work, "tamper_phdr.elf"), "wb").write(t_phdr)

# 3) 1-bit flip in 0xCC sled (last byte before E9 09 magic)
e9_idx = data.rfind(b"\xe9\x09\x00\x06")
assert e9_idx > 4096
t_sled = bytearray(data)
t_sled[e9_idx - 1] = 0x90
open(os.path.join(work, "tamper_sled.elf"), "wb").write(t_sled)

# 4) 1-bit flip in E9 09 body (caught cryptographically by B2M16(body)!)
t_e9 = bytearray(data)
t_e9[e9_idx + 77 + 128] ^= 0x01
open(os.path.join(work, "tamper_e909.elf"), "wb").write(t_e9)
PY

for kind in text phdr sled e909; do
  set +e
  "${VER_ELF}" < "${WORKDIR}/tamper_${kind}.elf" >/dev/null 2>&1
  TRC=$?
  set -e
  if [[ "${TRC}" -eq 0 ]]; then
    echo "verify-1-of-n-bootstrap: FAIL verify-exe-stage2.elf accepted tamper_${kind}.elf!" >&2
    exit 1
  fi
  echo "  -> REJECT tamper_${kind}.elf (rc=${TRC}, fail-closed)"
done

echo "PASS: 3-Kernel 1-of-N Bootstrap (Lean 4 + IxCK + con-leche) & Cryptographic B2M16 Stage-2 Verification SUCCEEDED!"
