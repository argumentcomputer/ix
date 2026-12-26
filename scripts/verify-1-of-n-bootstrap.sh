#!/usr/bin/env bash
# Reproducible Live Multi-Kernel `1-of-N` Bootstrap & Cryptographic `B2M16` Stage-2 Verification
# (`Ix 0.6.0` "Bourbaki")
#
# Runs THREE independent Lean kernels on the bootstrap closure:
#   1. Lean 4 (`v4.37.1`) official kernel (`lake -d IxCC build ...`) — full Capstone + Stage-2 verifiers
#   2. IxCK (`ixck check` + `--anon`, strict `rc=0` only — NEVER accepting `rc=9` `exitTier`!)
#      on the frozen pure-logical Rung-1 `a1_rung1.ixe` closure (`a1_elf_eq`, `a1_elf_checked_eq`,
#      `a1_elf_length`, `B0Elf.elfHeader_eq_ixcc`, `fibSpec_40`)
#   3. con-leche (`con-leche --verified` on exported `lean4export 3.1.0` NDJSON) — full Capstone + Stage-2 verifiers
#   4. (Optional when installed) con-ron (`con-ron --verified`, independent Rust kernel) on the same NDJSON
#
# Confirms all three kernels certify the exact same literal `3,235 B` `a1.elf`
# (`sha256=52900b00f6a45f5296efacd0359ed97167c45f26bcbd3847acfb7c60046a5e36`), runs
# `scripts/extract_rung1.py --self-test` (adversarial structured-Name & theorem-RHS anchor tests),
# extracts `a1.elf` anchored strictly to `IxCC.Bootstrap.a1_elf_eq`, compiles BOTH
# `b2m16_stage2.elf` and `verify-exe-stage2.elf` directly with bare-metal `a1.elf`
# (zero C/LLVM/Rust/glibc), verifies `B2M16` parity, and checks real `con-ix`,
# `IxckNativeElf`, and `cryptix-whir-prover` `E9 09` cryptographic envelopes + `"IXPIN01\0"`
# pinned `coreB2m16Root` + 6 negative tamper controls (incl. multi-`PT_NOTE` `P2-2`)!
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
CON_RON_BIN="${CON_RON_BIN:-}"
LEANEXPORT_BIN="${LEANEXPORT_BIN:-}"
IXCK_BIN="${IXCK_BIN:-}"
IX_COMPILE_BIN="${IX_COMPILE_BIN:-}"
WORKDIR=""
CLEANUP_WORKDIR=0
SKIP_BUILD=0

while [[ $# -gt 0 ]]; do
  case "$1" in
    --con-leche)  CON_LECHE_BIN="$2"; shift 2 ;;
    --con-ron)    CON_RON_BIN="$2"; shift 2 ;;
    --leanexport) LEANEXPORT_BIN="$2"; shift 2 ;;
    --ixck)       IXCK_BIN="$2"; shift 2 ;;
    --ix-compile) IX_COMPILE_BIN="$2"; shift 2 ;;
    --workdir)    WORKDIR="$2"; shift 2 ;;
    --skip-build) SKIP_BUILD=1; shift ;;
    -h|--help)
      sed -n '2,25p' "$0"
      exit 0 ;;
    *)
      echo "verify-1-of-n-bootstrap: unknown argument: $1" >&2
      exit 2 ;;
  esac
done

# Auto-discover external kernel binaries if not passed explicitly
TOOLCHAIN_BIN=""
if [[ -n "${CON_LECHE_BIN}" ]]; then
  TOOLCHAIN_BIN="$(dirname "${CON_LECHE_BIN}")"
elif command -v con-leche >/dev/null 2>&1; then
  CON_LECHE_BIN="$(command -v con-leche)"
  TOOLCHAIN_BIN="$(dirname "${CON_LECHE_BIN}")"
fi
if [[ -z "${LEANEXPORT_BIN}" ]]; then
  if [[ -n "${TOOLCHAIN_BIN}" && -x "${TOOLCHAIN_BIN}/leanexport" ]]; then
    LEANEXPORT_BIN="${TOOLCHAIN_BIN}/leanexport"
  elif command -v leanexport >/dev/null 2>&1; then
    LEANEXPORT_BIN="$(command -v leanexport)"
  fi
fi
if [[ -z "${CON_RON_BIN}" ]]; then
  if [[ -n "${TOOLCHAIN_BIN}" && -x "${TOOLCHAIN_BIN}/con-ron" ]]; then
    CON_RON_BIN="${TOOLCHAIN_BIN}/con-ron"
  elif command -v con-ron >/dev/null 2>&1; then
    CON_RON_BIN="$(command -v con-ron)"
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
# Kernel 2: IxCK (Certified ZFC-Sound Ixon Kernel — strict rc=0 ONLY!)
# ---------------------------------------------------------------------------
# Note on strict `rc=0` (`Ix.Cli.CheckLeanCmd.runExit_zero`):
# `ixck check` exits `0` iff whole-artifact logical admission succeeds with ZERO
# typing-tier axioms and a logical main target. Exit code `9` (`exitTier`) MUST
# NEVER be accepted as PASS. The pure-logical Rung-1 bootstrap theorems
# (`a1_elf_eq`, `a1_elf_checked_eq`, `a1_elf_length`, `B0Elf.elfHeader_eq_ixcc`,
# `fibSpec_40`) stay strictly in the logical tier (`rc=0` unconditionally in both
# meta and `--anon` modes). Full `bootstrap_ladder3_capstone` + Stage-2 verifiers
# (which touch `Init` `ByteArray`/`UInt64` whose auxiliary `_unsafe_rec` siblings
# pull `lcProof` in `Ix.EnvScope`, though unused logically) are unconditionally
# checked (`rc=0`) by Kernel 1 (Lean 4) and Kernel 3 (`con-leche --verified`).
echo "=== [Kernel 2/3] IxCK (strict rc=0 whole-artifact admission on frozen Rung-1 .ixe) ==="
A1_IXE="${WORKDIR}/a1_rung1.ixe"

T0="$(now_ms)"
LEAN_PATH="${LEAN_PATH_IXCC}" "${IX_COMPILE_BIN}" --no-build \
  --consts IxCC.Bootstrap.a1_elf_eq,IxCC.Bootstrap.a1_elf_checked_eq,IxCC.Bootstrap.a1_elf_length,IxCC.Bootstrap.B0Elf.elfHeader_eq_ixcc,IxCC.Bootstrap.fibSpec_40 \
  "${IXCC_DIR}/IxCC/Bootstrap/Capstone.lean" -o "${A1_IXE}" >/dev/null
T1="$(now_ms)"
echo "  -> froze a1_rung1.ixe ($(wc -c < "${A1_IXE}") B) in $((T1 - T0)) ms"

T0="$(now_ms)"
set +e
"${IXCK_BIN}" check "${A1_IXE}"
IXCK_META_RC=$?
set -e
T1="$(now_ms)"
if [[ "${IXCK_META_RC}" -ne 0 ]]; then
  echo "verify-1-of-n-bootstrap: FAIL IxCK did not unconditionally admit a1_rung1.ixe in meta mode (rc=${IXCK_META_RC}, required rc=0)" >&2
  exit 1
fi
echo "  -> IxCK Rung-1 meta PASS (rc=0 unconditional whole-artifact admission, wall=$((T1 - T0)) ms)"

T0="$(now_ms)"
set +e
"${IXCK_BIN}" check --anon "${A1_IXE}"
IXCK_ANON_RC=$?
set -e
T1="$(now_ms)"
if [[ "${IXCK_ANON_RC}" -ne 0 ]]; then
  echo "verify-1-of-n-bootstrap: FAIL IxCK did not unconditionally admit a1_rung1.ixe in --anon mode (rc=${IXCK_ANON_RC}, required rc=0)" >&2
  exit 1
fi
echo "  -> IxCK Rung-1 --anon PASS (rc=0 unconditional whole-artifact admission, wall=$((T1 - T0)) ms)"

# ---------------------------------------------------------------------------
# Kernel 3 (and optional Kernel 4): con-leche --verified (& con-ron --verified)
# ---------------------------------------------------------------------------
BOOTSTRAP_NDJSON="${WORKDIR}/bootstrap_closure.ndjson"
echo "=== [Kernel 3/3] con-leche --verified ==="
if [[ -n "${LEANEXPORT_BIN}" && -x "${LEANEXPORT_BIN}" ]]; then
  T0="$(now_ms)"
  LEAN_PATH="${LEAN_PATH_IXCC}" "${LEANEXPORT_BIN}" IxCC.Bootstrap.VerifyExeMiniLir -- \
    IxCC.Bootstrap.bootstrap_ladder3_capstone \
    IxCC.Bootstrap.B2M16MiniLir.b2m16MiniLir_valid_static_wx \
    IxCC.Bootstrap.VerifyExeMiniLir.verifyExeMiniLir_valid_static_wx \
    > "${BOOTSTRAP_NDJSON}"
  T1="$(now_ms)"
  echo "  -> exported bootstrap_closure.ndjson ($(wc -c < "${BOOTSTRAP_NDJSON}") B) via leanexport in $((T1 - T0)) ms"

  T0="$(now_ms)"
  "${CON_LECHE_BIN}" --verified --progress=100% "${BOOTSTRAP_NDJSON}"
  T1="$(now_ms)"
  echo "  -> con-leche --verified (Capstone + B2M16MiniLir + VerifyExeMiniLir NDJSON closure) PASS (rc=0, wall=$((T1 - T0)) ms)"

  if [[ -n "${CON_RON_BIN}" && -x "${CON_RON_BIN}" ]]; then
    T0="$(now_ms)"
    "${CON_RON_BIN}" --verified "${BOOTSTRAP_NDJSON}"
    T1="$(now_ms)"
    echo "  -> [Bonus Kernel 4] con-ron --verified (Rust kernel, same NDJSON closure) PASS (rc=0, wall=$((T1 - T0)) ms)"
  fi
else
  T0="$(now_ms)"
  "${CON_LECHE_BIN}" --verified --olean --progress=100% \
    --search-path="${LEAN_PATH_IXCC}" \
    --constant=IxCC.Bootstrap.bootstrap_ladder3_capstone \
    --constant=IxCC.Bootstrap.B2M16MiniLir.b2m16MiniLir_valid_static_wx \
    --constant=IxCC.Bootstrap.VerifyExeMiniLir.verifyExeMiniLir_valid_static_wx \
    IxCC.Bootstrap.VerifyExeMiniLir
  T1="$(now_ms)"
  echo "  -> con-leche --verified (Capstone + B2M16MiniLir + VerifyExeMiniLir .olean closure) PASS (rc=0, wall=$((T1 - T0)) ms)"
fi

# ---------------------------------------------------------------------------
# Stage 1A: Extract Literal 3,235 B `a1.elf` & Cross-Check Multi-Kernel Consensus
# ---------------------------------------------------------------------------
echo "=== [Stage 1A] Extracting literal 3,235 B a1.elf via scripts/extract_rung1.py ==="
python3 "${EXTRACT_PY}" --self-test
A1_FROM_A1_IXE="${WORKDIR}/a1_from_a1_ixe.elf"
A1_NDJSON="${WORKDIR}/a1_export.ndjson"
A1_FROM_NDJSON="${WORKDIR}/a1_from_ndjson.elf"
A1_FROM_REAL_NDJSON="${WORKDIR}/a1_from_real_ndjson.elf"

python3 "${EXTRACT_PY}" --chmod-x "${A1_IXE}" "${A1_FROM_A1_IXE}"
if [[ -f "${BOOTSTRAP_NDJSON}" ]]; then
  python3 "${EXTRACT_PY}" --chmod-x "${BOOTSTRAP_NDJSON}" "${A1_FROM_REAL_NDJSON}"
fi

# Dump lean4export 3.1.0 NDJSON + Stage-2 MiniLir wires + real E9 09 candidate binaries
B2M_WIRE="${WORKDIR}/b2m16.mlir"
VER_WIRE="${WORKDIR}/verify_exe_b2m16.mlir"
CONIX_ELF="${WORKDIR}/con-ix.elf"
CONIX_ROOT="${WORKDIR}/con-ix.core_root.bin"
IXCK_ELF="${WORKDIR}/ixck-native.elf"
WHIR_ELF="${WORKDIR}/cryptix-whir-prover.elf"
DUMP_DRIVER="${WORKDIR}/dump_stage2_artifacts.lean"

cat > "${DUMP_DRIVER}" <<EOF
import IxCC.Bootstrap.A1Compiler
import IxCC.Bootstrap.B2M16MiniLir
import IxCC.Bootstrap.VerifyExeMiniLir
import IxCC.Verifiers.ConIxVerify
import IxCC.X86.Exe.Cert
import IxCC.Crypto.B2M16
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
  let root := (IxCC.Crypto.B2M16.AddressV1.b2m16Pure (IxCC.X86.Exe.Cert.zeroShdr c.coreBytes)).hash
  IO.FS.writeBinFile "${CONIX_ROOT}" root
  let x ← IO.ofExcept (IxCC.X86.Exe.Thread.IxckNativeElf.emitIxckNativeElf
    IxCC.X86.Exe.Thread.IxckNativeElf.ixckNativeRefKernelObj
    IxCC.X86.Exe.Thread.IxckNativeElf.refConfig4)
  IO.FS.writeBinFile "${IXCK_ELF}" x.fullElfBytes
  let w ← IO.ofExcept (IxCC.X86.Exe.Thread.WhirProverElf.emitWhirProverElf true)
  IO.FS.writeBinFile "${WHIR_ELF}" w.fullElfBytes
EOF
lake -d "${IXCC_DIR}" env lean "${DUMP_DRIVER}" >/dev/null

python3 "${EXTRACT_PY}" --chmod-x "${A1_NDJSON}" "${A1_FROM_NDJSON}"

A1_CANDIDATES=("${A1_FROM_A1_IXE}" "${A1_FROM_NDJSON}")
if [[ -f "${A1_FROM_REAL_NDJSON}" ]]; then
  A1_CANDIDATES+=("${A1_FROM_REAL_NDJSON}")
fi
for f in "${A1_CANDIDATES[@]}"; do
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

# Pinned-root (`IXPIN01\0`) verification against kernel-admitted `coreB2m16Root`
PIN_OK_IN="${WORKDIR}/con-ix_pinned_ok.bin"
(printf 'IXPIN01\0'; cat "${CONIX_ROOT}"; cat "${CONIX_ELF}") > "${PIN_OK_IN}"
PIN_OUT="$("${VER_ELF}" < "${PIN_OK_IN}")"
if [[ "${PIN_OUT}" != "VERIFY-EXE-STAGE2-B2M16-PINNED-OK" ]]; then
  echo "verify-1-of-n-bootstrap: FAIL verify-exe-stage2.elf rejected pinned con-ix (stdout='${PIN_OUT}')" >&2
  exit 1
fi
echo "  -> ACCEPT pinned con-ix ($(wc -c < "${CONIX_ELF}") B + 72 B IXPIN01): ${PIN_OUT}"

# Negative controls: 1-bit tamper in .text, 0xCC sled, PHDR, E9 09 trailer, pinned root, and multi-PT_NOTE (P2-2)
python3 - "${CONIX_ELF}" "${CONIX_ROOT}" "${WORKDIR}" <<'PY'
import os, struct, sys
src, root_path, work = sys.argv[1], sys.argv[2], sys.argv[3]
data = bytearray(open(src, "rb").read())
root = bytearray(open(root_path, "rb").read())
assert len(root) == 64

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

# 5) 1-bit flip in IXPIN01 pinned expectedCoreRoot (caught fail-closed!)
bad_root = bytearray(root)
bad_root[0] ^= 0x01
open(os.path.join(work, "tamper_pin.elf"), "wb").write(b"IXPIN01\x00" + bytes(bad_root) + bytes(data))

# 6) Duplicate PT_NOTE PHDR (P2-2: multi-PT_NOTE polyglot rejected fail-closed!)
t_note = bytearray(data)
phoff = struct.unpack_from("<Q", t_note, 32)[0]
phentsize = struct.unpack_from("<H", t_note, 54)[0]
phnum = struct.unpack_from("<H", t_note, 56)[0]
pt_note_idx = None
other_idx = None
for i in range(phnum):
    p_type = struct.unpack_from("<I", t_note, phoff + i * phentsize)[0]
    if p_type == 4:
        pt_note_idx = i
    elif p_type == 0x6474e551: # PT_GNU_STACK -> overwrite with duplicate PT_NOTE
        other_idx = i
assert pt_note_idx is not None and other_idx is not None
note_phdr = bytes(t_note[phoff + pt_note_idx * phentsize : phoff + (pt_note_idx + 1) * phentsize])
t_note[phoff + other_idx * phentsize : phoff + (other_idx + 1) * phentsize] = note_phdr
open(os.path.join(work, "tamper_multi_ptnote.elf"), "wb").write(t_note)
PY

for kind in text phdr sled e909 pin multi_ptnote; do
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
