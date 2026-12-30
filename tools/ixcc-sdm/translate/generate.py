"""Generate `tools/ixcc-sdm/IxCCSdm/Generated/{Types,Code}.lean` from Intel's SDM XML spec.

Adapted from AeneasVerif/kraken `bugfinders/KrakenSDM/translate/generate.py` (MIT License,
commit `0ed346cb96b11324208bfecc55392edd8e5a25c7`) for IxCC's full x86-64 + SSE2/SSSE3/AES-NI/
PCLMULQDQ + BMI1/BMI2/ADX + AVX2 + AVX-512 + Avx512.Ext + LDMXCSR/STMXCSR instruction set.

Usage (after `tools/ixcc-sdm/tool/get-sdm.sh`):

    python3 tools/ixcc-sdm/translate/generate.py [--sdm DIR] [--out DIR]

The generated output is derived from Intel's SDM XML specification and MUST NOT be committed
(see `tools/ixcc-sdm/NOTICE` and `.gitignore`). Output is byte-for-byte deterministic.
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

import lean_emit
import sdm_data
from isa_ast import TranslateError

# Complete set of Intel SDM XML instruction files covering all 345 `IxCC.X86.Op.rows`,
# all 30 `IxCC.X86.Avx2.Avx2Instr`, all 32 `IxCC.X86.Avx2.Avx512.Avx512Instr`,
# all 8 `IxCC.X86.Avx2.Avx512.Ext.Avx512ExtInstr`, plus `LDMXCSR`/`STMXCSR` (GAP-12).
SPIKE_FILES = (
    # Scalar ALU / carry / logic / unary
    "ADD.xml", "ADC.xml", "OR.xml", "AND.xml", "SUB.xml", "SBB.xml", "XOR.xml",
    "CMP.xml", "TEST.xml", "NOT.xml", "NEG.xml", "DEC.xml",
    # Shift / rotate
    "SAL-SAR-SHL-SHR.xml", "RCL-RCR-ROL-ROR.xml",
    # Moves / sign-zero extend / LEA / CDQ / CQO
    "MOV.xml", "MOVZX.xml", "MOVSX-MOVSXD.xml", "LEA.xml", "CWD-CDQ-CQO" + ".xml",
    # Multiply / divide
    "MUL.xml", "IMUL.xml", "DIV.xml", "IDIV.xml",
    # Bit operations / ABM / BMI1 / BMI2 / ADX
    "BSWAP.xml", "BSR.xml", "LZCNT.xml", "TZCNT.xml", "POPCNT.xml",
    "RORX.xml", "SARX-SHLX-SHRX.xml", "MULX.xml", "ADCX.xml", "ADOX.xml",
    # Conditional / stack / control
    "SETcc.xml", "CMOVcc.xml", "PUSH.xml", "POP.xml",
    "CALL.xml", "JMP.xml", "Jcc.xml", "RET.xml",
    # Legacy SSE2 / SSSE3 / AES-NI / PCLMULQDQ / MXCSR
    "MOVDQU-VMOVDQU8-16-32-64.xml", "MOVDQA-VMOVDQA32-64.xml",
    "PXOR.xml", "POR.xml", "PAND.xml",
    "PADDB-PADDW-PADDD-PADDQ.xml", "PSUBB-PSUBW-PSUBD.xml", "PSUBQ.xml",
    "PSLLW-PSLLD-PSLLQ.xml", "PSRLW-PSRLD-PSRLQ.xml",
    "PUNPCKLBW-PUNPCKLWD-PUNPCKLDQ-PUNPCKLQDQ.xml",
    "PUNPCKHBW-PUNPCKHWD-PUNPCKHDQ-PUNPCKHQDQ.xml",
    "PSHUFD.xml", "PCMPEQB-PCMPEQW-PCMPEQD.xml", "PCMPGTB-PCMPGTW-PCMPGTD.xml",
    "PMOVMSKB.xml", "MOVD-MOVQ.xml", "PSHUFB.xml",
    "AESENC.xml", "AESENCLAST.xml", "AESDEC.xml", "AESDECLAST.xml",
    "AESIMC.xml", "AESKEYGENASSIST.xml", "PCLMULQDQ.xml",
    "LDMXCSR.xml", "STMXCSR.xml",
    # AVX2 + AVX-512 + Avx512.Ext
    "PMULLW.xml", "PMULLD-PMULLQ.xml",
    "VPERM2I128.xml", "VPBROADCAST.xml", "VPERMB.xml",
    "PMULUDQ.xml", "PMINUD-PMINUQ.xml",
    "VPERMT2W-D-Q-PS-PD.xml",
    "VSHUFF32x4-VSHUFF64x2-VSHUFI32x4-VSHUFI64x2.xml",
    "VINSERTI128-VINSERTI32x4-VINSERTI64x2-VINSERTI32x8-VINSERTI64x4.xml",
)

# Interim specs in Intel's XML format, MIT-licensed PDF transcriptions from KrakenSDM for
# instructions not yet published in the pinned intel/SDM release (intel/SDM#11).
# Generation fails automatically once upstream intel/SDM publishes any form listed here.
SDM_ROOT = Path(__file__).resolve().parent.parent
INTERIM_DIR = SDM_ROOT / "interim"
INTERIM_FILES = ("NOP.xml", "VZEROUPPER.xml", "VPRORQ.xml")

# Files whose legacy MMX forms are out of scope (only XMM legacy forms + selected VEX/EVEX).
SSE_FILES = (
    "PADD", "PSUB", "MOVDQA", "MOVDQU", "PSHUFD", "PSHUFB",
    "PAND", "POR", "PXOR", "PSRLW-", "PSLLW-", "PUNPCK", "MOVD-MOVQ",
    "PCMPEQ", "PCMPGT", "PMOVMSKB", "PMULL", "PMULUDQ", "PMINUD",
)

# Files where we only translate VEX/EVEX forms (no legacy SSE/MMX forms in IxCC).
VEX_EVEX_ONLY_FILES = ("PMULLW", "PMULLD-PMULLQ", "PMULUDQ", "PMINUD-PMINUQ")

# 256-bit VEX forms for `IxCC.X86.Avx2.Avx2Instr` (30 ops) + `VZEROUPPER`.
VEX_FORMS = re.compile(
    r"VZEROUPPER"
    r"|VMOVDQ[UA]_(YMMqq_(YMMqq_(6F|7F)|MEMqq)|MEMqq_YMMqq)"
    r"|VP(ADD[BWDQ]|SUB[BD]|XOR|AND|OR|CMPEQB|CMPGTB|SHUFB|MULLW)_YMMqq_YMMqq_YMMqq"
    r"|VP(SLL|SRL)[DQ]_YMMqq_YMMqq_IMMb"
    r"|VPSHUFD_YMMqq_YMMqq_IMMb"
    r"|VPERM2I128_YMMqq_YMMqq_YMMqq_IMMb"
    r"|VPBROADCAST[BD]_YMMqq_(XMM[bd]|MEM[bd])"
)

# 512-bit EVEX forms for `IxCC.X86.Avx2.Avx512.Avx512Instr` (32 ops) and
# `IxCC.X86.Avx2.Avx512.Ext.Avx512ExtInstr` (8 ops), merging masking (`_MASK`, unmasked `k0`).
EVEX_FORMS = re.compile(
    r"(VMOVDQU64|VMOVDQA64)_(ZMMu64_MASKmskw_(ZMMu64|MEMu64)|MEMu64_MASKmskw_ZMMu64)_AVX512_MASK(_0)?"
    r"|(VPADD[BDQ]|VPSUB[BDQ]|VPXORQ|VPANDQ|VPORQ|VPSHUFB|VPMULLQ|VPERMB"
    r"|VPMULUDQ|VPMINUQ|VPERMT2Q|VPUNPCK[LH]QDQ)_ZMMu(8|32|64)_MASKmskw_ZMMu(8|32|64)_ZMMu(8|32|64)_AVX512_MASK"
    r"|(VPSLL[DQ]|VPSRL[DQ]|VPRORQ)_ZMMu(32|64)_MASKmskw_ZMMu(32|64)_IMM8_AVX512_MASK"
    r"|VPBROADCAST[BDQ]_ZMMu(8|32|64)_MASKmskw_(XMMu(8|32|64)|MEMu(8|32|64))_AVX512_MASK"
    r"|VPBROADCASTQ_ZMMu64_MASKmskw_GPR64u64_AVX512_MASK"
    r"|VSHUFI64X2_ZMMu64_MASKmskw_ZMMu64_ZMMu64_IMM8_AVX512_MASK"
    r"|VINSERTI64X2_ZMMu64_MASKmskw_ZMMu64_MEMu64_IMM8_AVX512_MASK"
    r"|VAESENC_ZMMu128_ZMMu128_ZMMu128_AVX512"
    r"|VPCLMULQDQ_ZMMu128_ZMMu64_ZMMu64_IMM8_AVX512"
)


def in_scope(f: sdm_data.Form) -> bool:
    if f.valid64 != "V" or "LOCK" in f.encoding.split():
        return False
    # Reject XRELEASE/HLE F2/F3 variants where F2/F3 is not a mandatory prefix.
    if f.encoding.split()[0] in ("F2", "F3") and not f.file.startswith((
        "ADOX", "MOVDQU", "TZCNT", "LZCNT", "POPCNT", "MOVD-MOVQ",
    )):
        return False
    if "SEG" in f.name:
        return False
    if "_FAR" in f.name or f.name in ("RET_NEAR_IMMw", "PUSH_FS", "PUSH_GS", "POP_FS", "POP_GS"):
        return False
    # `CWD-CDQ-CQO`: keep 32-bit CDQ and 64-bit CQO only (no 16-bit CWD).
    if f.file == "CWD-CDQ-CQO" + ".xml" and not (f.name.startswith("CDQ") or f.name == "CQO"):
        return False
    # VEX / EVEX forms.
    if f.name.startswith("V"):
        if f.encoding.startswith("EVEX."):
            return EVEX_FORMS.fullmatch(f.name) is not None
        return f.encoding.startswith("VEX.") and VEX_FORMS.fullmatch(f.name) is not None
    if f.file.startswith(VEX_EVEX_ONLY_FILES):
        return False
    if f.file.startswith(SSE_FILES) and "MMX" in f.name:
        return False
    # Keep only legacy forms that IxCC's 345 rows actually use for SSE files to stay lean.
    if f.file == "PSUBQ.xml":
        return False
    if f.file == "PCMPGTB-PCMPGTW-PCMPGTD.xml":
        return False
    if f.file.startswith("PSLLW-") and not f.name.startswith("PSLLD_XMMdq_IMMb"):
        return False
    if f.file.startswith("PSRLW-") and not f.name.startswith("PSRLD_XMMdq_IMMb"):
        return False
    if f.file.startswith("PUNPCKL") and not f.name.startswith("PUNPCKLDQ_XMMdq_"):
        return False
    if f.file.startswith("PUNPCKH") and not f.name.startswith("PUNPCKHDQ_XMMdq_"):
        return False
    if f.file.startswith("PADDB-") and not f.name.startswith(("PADDB_XMMdq_XMMdq", "PADDD_XMMdq_XMMdq", "PADDQ_XMMdq_XMMdq")):
        return False
    if f.file.startswith("PSUBB-") and not f.name.startswith(("PSUBB_XMMdq_XMMdq", "PSUBD_XMMdq_XMMdq")):
        return False
    if f.file.startswith("PCMPEQ") and not f.name.startswith(("PCMPEQB_XMMdq_XMMdq", "PCMPEQD_XMMdq_XMMdq")):
        return False
    return True


def published_interim_forms(sdm_data_dir: Path, interim: list[Path]) -> list[str]:
    """The `xed_iform`s of the interim files that some instruction file of the spec also has."""
    attr = re.compile(r'xed_iform="([^"]+)"')
    ours = {m for p in interim for m in attr.findall(p.read_text())}
    upstream = {m for p in (sdm_data_dir / "instruction").glob("*.xml") for m in attr.findall(p.read_text())}
    return sorted(ours & upstream)


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--sdm", type=Path, default=SDM_ROOT / "tool" / "sdm")
    ap.add_argument("--out", type=Path, default=SDM_ROOT / "IxCCSdm" / "Generated")
    ap.add_argument("--check", action="store_true",
                    help="write nothing; fail if the files in --out differ from what would be generated")
    args = ap.parse_args(argv)
    published = published_interim_forms(args.sdm / "data", sorted(INTERIM_DIR.glob("*.xml")))
    if published:
        print(f"error: the spec now has {', '.join(published)}; delete the interim file and add Intel's "
              "to SPIKE_FILES", file=sys.stderr)
        return 1
    spec = sdm_data.load(args.sdm / "data", list(SPIKE_FILES), tuple(INTERIM_DIR / f for f in INTERIM_FILES))
    forms = [f for f in spec.forms if in_scope(f)]
    r = lean_emit.Resolver(lean_emit.Globals(spec))
    try:
        r.run(forms)
        types = lean_emit.emit_types(r)
        code = lean_emit.emit_code(r)
    except TranslateError as e:
        print(f"error: {e}", file=sys.stderr)
        return 1
    if args.check:
        stale = [n for n, text in (("Types.lean", types), ("Code.lean", code))
                 if not (args.out / n).exists() or (args.out / n).read_text() != text]
        if stale:
            print(f"error: stale generated files: {', '.join(stale)}; rerun without --check", file=sys.stderr)
            return 1
    else:
        args.out.mkdir(parents=True, exist_ok=True)
        (args.out / "Types.lean").write_text(types)
        (args.out / "Code.lean").write_text(code)
    print(f"{len(forms)} forms, {len(r.units) - len(forms)} definitions, {len(r.types)} types")
    print("state:", " ".join(sorted(r.state_used)))
    print("overrides:", " ".join(sorted(r.overrides_used)))
    conditions = sorted({n for f in forms for k, n, _ in f.steps if k == "check"})
    print(f"exception conditions ({len(conditions)}):", " ".join(conditions))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
