-- Copyright (c) 2016 Intel Corporation
-- Copyright (c) 2019 Intel Corporation
-- Copyright (c) 2020 Intel Corporation
-- Copyright (c) 2021 Intel Corporation
-- Copyright (c) 2022 Intel Corporation
-- Copyright (c) 2023 Intel Corporation
-- Copyright (c) 2024 Intel Corporation
--
--   Licensed under the Apache License, Version 2.0 (the "License");
--   you may not use this file except in compliance with the License.
--   You may obtain a copy of the License at
--
--       http://www.apache.org/licenses/LICENSE-2.0
--
--   Unless required by applicable law or agreed to in writing, software
--   distributed under the License is distributed on an "AS IS" BASIS,
--   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
--   See the License for the specific language governing permissions and
--   limitations under the License.
-- Modified by Anthropic, 2026-12-13
module

public import X86.Encode.SimdField

/-! Forms of conversions between number formats.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def floatRoundingTo : IeeePrecision → IeeePrecision → Rounding → Operands
  | .half, _ | .single, .double => sae
  | _, _ => er

def intRounding : Size16Up → IeeePrecision → Rounding → Operands
  | .b32, .double => ignoredEr
  | _, _ => er

def fractionRounding : Fraction → Rounding → Operands
  | .rounded => er
  | .truncated => sae

def byteRounding : Fraction → Precision → Rounding → Operands
  | .rounded, .bfloat16 => noEr
  | .truncated, .bfloat16 => bf16Sae
  | fraction, _ => fractionRounding fraction

def floatToFloat (x : List Operands) : IeeePrecision → IeeePrecision → List Form
  | .half, .single => vector .p66 0x0613 [evex [.avx512fp16] .w0 (.half 2)] x  -- VCVTPH2PSX
  | .half, .double => vector .np 0x055A [evex [.avx512fp16] .w0 (.quarter 2)] x  -- VCVTPH2PD
  | .single, .half => vector .p66 0x051D [evex [.avx512fp16] .w0 (.full 4)] x  -- VCVTPS2PHX
  | .single, .double =>  -- CVTPS2PD
    vector .np 0x0F5A [sse [.sse2], vexAvx, evex [] .w0 (.half 4)] x
  | .double, .half => vector .p66 0x055A [evex [.avx512fp16] .w1 (.full 8)] x  -- VCVTPD2PH
  | .double, .single => vector .p66 0x0F5A [sse [.sse2], vexAvx, evex64] x  -- CVTPD2PS
  | _, _ => []

def intToFloat (x : List Operands) : Sign → Size16Up → IeeePrecision → List Form
  | .unsigned, .b16, .half => vector .pF2 0x057D [evex16] x  -- VCVTUW2PH
  | .unsigned, .b32, .half => vector .pF2 0x057A [evex [.avx512fp16] .w0 (.full 4)] x  -- VCVTUDQ2PH
  | .unsigned, .b32, .single => vector .pF2 0x0F7A [evex32] x  -- VCVTUDQ2PS
  | .unsigned, .b32, .double => vector .pF3 0x0F7A [evex [] .w0 (.half 4)] x  -- VCVTUDQ2PD
  | .unsigned, .b64, .half => vector .pF2 0x057A [evex [.avx512fp16] .w1 (.full 8)] x  -- VCVTUQQ2PH
  | .unsigned, .b64, .single => vector .pF2 0x0F7A [evex [.avx512dq] .w1 (.full 8)] x  -- VCVTUQQ2PS
  | .unsigned, .b64, .double => vector .pF3 0x0F7A [evex [.avx512dq] .w1 (.full 8)] x  -- VCVTUQQ2PD
  | .signed, .b16, .half => vector .pF3 0x057D [evex16] x  -- VCVTW2PH
  | .signed, .b32, .half => vector .np 0x055B [evex [.avx512fp16] .w0 (.full 4)] x  -- VCVTDQ2PH
  | .signed, .b32, .single => vector .np 0x0F5B [sse [.sse2], vexAvx, evex32] x  -- CVTDQ2PS
  | .signed, .b32, .double =>  -- CVTDQ2PD
    vector .pF3 0x0FE6 [sse [.sse2], vexAvx, evex [] .w0 (.half 4)] x
  | .signed, .b64, .half => vector .np 0x055B [evex [.avx512fp16] .w1 (.full 8)] x  -- VCVTQQ2PH
  | .signed, .b64, .single => vector .np 0x0F5B [evex [.avx512dq] .w1 (.full 8)] x  -- VCVTQQ2PS
  | .signed, .b64, .double => vector .pF3 0x0FE6 [evex [.avx512dq] .w1 (.full 8)] x  -- VCVTQQ2PD
  | _, _, _ => []

def roundedToInt (x : List Operands) : IeeePrecision → Sign → Size16Up → List Form
  | .half, .unsigned, .b16 => vector .np 0x057D [evex16] x  -- VCVTPH2UW
  | .half, .unsigned, .b32 => vector .np 0x0579 [evex [.avx512fp16] .w0 (.half 2)] x  -- VCVTPH2UDQ
  | .half, .unsigned, .b64 =>  -- VCVTPH2UQQ
    vector .p66 0x0579 [evex [.avx512fp16] .w0 (.quarter 2)] x
  | .half, .signed, .b16 => vector .p66 0x057D [evex16] x  -- VCVTPH2W
  | .half, .signed, .b32 => vector .p66 0x055B [evex [.avx512fp16] .w0 (.half 2)] x  -- VCVTPH2DQ
  | .half, .signed, .b64 => vector .p66 0x057B [evex [.avx512fp16] .w0 (.quarter 2)] x  -- VCVTPH2QQ
  | .single, .unsigned, .b32 => vector .np 0x0F79 [evex32] x  -- VCVTPS2UDQ
  | .single, .unsigned, .b64 => vector .p66 0x0F79 [evex [.avx512dq] .w0 (.half 4)] x  -- VCVTPS2UQQ
  | .single, .signed, .b32 => vector .p66 0x0F5B [sse [.sse2], vexAvx, evex32] x  -- CVTPS2DQ
  | .single, .signed, .b64 => vector .p66 0x0F7B [evex [.avx512dq] .w0 (.half 4)] x  -- VCVTPS2QQ
  | .double, .unsigned, .b32 => vector .np 0x0F79 [evex64] x  -- VCVTPD2UDQ
  | .double, .unsigned, .b64 => vector .p66 0x0F79 [evex [.avx512dq] .w1 (.full 8)] x  -- VCVTPD2UQQ
  | .double, .signed, .b32 => vector .pF2 0x0FE6 [sse [.sse2], vexAvx, evex64] x  -- CVTPD2DQ
  | .double, .signed, .b64 => vector .p66 0x0F7B [evex [.avx512dq] .w1 (.full 8)] x  -- VCVTPD2QQ
  | _, _, _ => []

def truncatedToInt (x : List Operands) : IeeePrecision → Sign → Size16Up → List Form
  | .half, .unsigned, .b16 => vector .np 0x057C [evex16] x  -- VCVTTPH2UW
  | .half, .unsigned, .b32 => vector .np 0x0578 [evex [.avx512fp16] .w0 (.half 2)] x  -- VCVTTPH2UDQ
  | .half, .unsigned, .b64 =>  -- VCVTTPH2UQQ
    vector .p66 0x0578 [evex [.avx512fp16] .w0 (.quarter 2)] x
  | .half, .signed, .b16 => vector .p66 0x057C [evex16] x  -- VCVTTPH2W
  | .half, .signed, .b32 => vector .pF3 0x055B [evex [.avx512fp16] .w0 (.half 2)] x  -- VCVTTPH2DQ
  | .half, .signed, .b64 =>  -- VCVTTPH2QQ
    vector .p66 0x057A [evex [.avx512fp16] .w0 (.quarter 2)] x
  | .single, .unsigned, .b32 => vector .np 0x0F78 [evex32] x  -- VCVTTPS2UDQ
  | .single, .unsigned, .b64 =>  -- VCVTTPS2UQQ
    vector .p66 0x0F78 [evex [.avx512dq] .w0 (.half 4)] x
  | .single, .signed, .b32 => vector .pF3 0x0F5B [sse [.sse2], vexAvx, evex32] x  -- CVTTPS2DQ
  | .single, .signed, .b64 => vector .p66 0x0F7A [evex [.avx512dq] .w0 (.half 4)] x  -- VCVTTPS2QQ
  | .double, .unsigned, .b32 => vector .np 0x0F78 [evex64] x  -- VCVTTPD2UDQ
  | .double, .unsigned, .b64 =>  -- VCVTTPD2UQQ
    vector .p66 0x0F78 [evex [.avx512dq] .w1 (.full 8)] x
  | .double, .signed, .b32 => vector .p66 0x0FE6 [sse [.sse2], vexAvx, evex64] x  -- CVTTPD2DQ
  | .double, .signed, .b64 => vector .p66 0x0F7A [evex [.avx512dq] .w1 (.full 8)] x  -- VCVTTPD2QQ
  | _, _, _ => []

def avx10v2Op (p : MandatoryPrefix) (code : Nat) (w : WBit) (t : TupleType) :
    List Operands → List Form :=
  vectorIf [.avx10v2] p code [evex [.avx10] w t]

def toSaturated (x : List Operands) : SsePrecision → Sign → Size32Up → List Form
  | .single, .unsigned, .b32 => avx10v2Op .np 0x056C .w0 (.full 4) x  -- VCVTTPS2UDQS
  | .single, .unsigned, .b64 => avx10v2Op .p66 0x056C .w0 (.half 4) x  -- VCVTTPS2UQQS
  | .single, .signed, .b32 => avx10v2Op .np 0x056D .w0 (.full 4) x  -- VCVTTPS2DQS
  | .single, .signed, .b64 => avx10v2Op .p66 0x056D .w0 (.half 4) x  -- VCVTTPS2QQS
  | .double, .unsigned, .b32 => avx10v2Op .np 0x056C .w1 (.full 8) x  -- VCVTTPD2UDQS
  | .double, .unsigned, .b64 => avx10v2Op .p66 0x056C .w1 (.full 8) x  -- VCVTTPD2UQQS
  | .double, .signed, .b32 => avx10v2Op .np 0x056D .w1 (.full 8) x  -- VCVTTPD2DQS
  | .double, .signed, .b64 => avx10v2Op .p66 0x056D .w1 (.full 8) x  -- VCVTTPD2QQS

def toByte (x : List Operands) : Fraction → Precision → Sign → List Form
  | .rounded, .half, .unsigned => avx10v2Op .np 0x056B .w0 (.full 2) x  -- VCVTPH2IUBS
  | .rounded, .half, .signed => avx10v2Op .np 0x0569 .w0 (.full 2) x  -- VCVTPH2IBS
  | .rounded, .single, .unsigned => avx10v2Op .p66 0x056B .w0 (.full 4) x  -- VCVTPS2IUBS
  | .rounded, .single, .signed => avx10v2Op .p66 0x0569 .w0 (.full 4) x  -- VCVTPS2IBS
  | .rounded, .bfloat16, .unsigned => avx10v2Op .pF2 0x056B .w0 (.full 2) x  -- VCVTBF162IUBS
  | .rounded, .bfloat16, .signed => avx10v2Op .pF2 0x0569 .w0 (.full 2) x  -- VCVTBF162IBS
  | .truncated, .half, .unsigned => avx10v2Op .np 0x056A .w0 (.full 2) x  -- VCVTTPH2IUBS
  | .truncated, .half, .signed => avx10v2Op .np 0x0568 .w0 (.full 2) x  -- VCVTTPH2IBS
  | .truncated, .single, .unsigned => avx10v2Op .p66 0x056A .w0 (.full 4) x  -- VCVTTPS2IUBS
  | .truncated, .single, .signed => avx10v2Op .p66 0x0568 .w0 (.full 4) x  -- VCVTTPS2IBS
  | .truncated, .bfloat16, .unsigned => avx10v2Op .pF2 0x056A .w0 (.full 2) x  -- VCVTTBF162IUBS
  | .truncated, .bfloat16, .signed => avx10v2Op .pF2 0x0568 .w0 (.full 2) x  -- VCVTTBF162IBS
  | _, _, _ => []

def conversion (x : Unary FloatSource) : Conversion → List Form
  | .float src dst => floatToFloat [unary (floatSource (floatRoundingTo src dst)) x] src dst
  | .fromInt sign src dst => intToFloat [unary (floatSource (intRounding src dst)) x] sign src dst
  | .toInt .rounded src sign dst => roundedToInt [unary (floatSource er) x] src sign dst
  | .toInt .truncated src sign dst => truncatedToInt [unary (floatSource sae) x] src sign dst
  | .toSaturated src sign dst => toSaturated [unary (floatSource sae) x] src sign dst
  | .toByte fraction src sign =>
    toByte [unary (floatSource (byteRounding fraction src)) x] fraction src sign

def scalarToScalar (x : List Operands) : IeeePrecision → IeeePrecision → List Form
  | .half, .single => vector .np 0x0613 [evexScalar16] x  -- VCVTSH2SS
  | .half, .double => vector .pF3 0x055A [evexScalar16] x  -- VCVTSH2SD
  | .single, .half => vector .np 0x051D [evexScalar [.avx512fp16] .w0 (.bytes 4)] x  -- VCVTSS2SH
  | .single, .double => vector .pF3 0x0F5A [sse [.sse2], vexAvx, evexScalar32] x  -- CVTSS2SD
  | .double, .half => vector .pF2 0x055A [evexScalar [.avx512fp16] .w1 (.bytes 8)] x  -- VCVTSD2SH
  | .double, .single => vector .pF2 0x0F5A [sse [.sse2], vexAvx, evexScalar64] x  -- CVTSD2SS
  | _, _ => []

def evexInt32 (needs : List Feature) : Encodings := evexScalar needs .size32 (.bytes 4)
def evexInt64 (needs : List Feature) : Encodings := evexScalar needs .size64 (.bytes 8)

def fromGpr (x : List Operands) : Sign → IeeePrecision → List Form
  | .unsigned, .half =>  -- VCVTUSI2SH
    vector .pF3 0x057B [evexInt32 [.avx512fp16], evexInt64 [.avx512fp16]] x
  | .unsigned, .single => vector .pF3 0x0F7B [evexInt32 [], evexInt64 []] x  -- VCVTUSI2SS
  | .unsigned, .double => vector .pF2 0x0F7B [evexInt32 [], evexInt64 []] x  -- VCVTUSI2SD
  | .signed, .half =>  -- VCVTSI2SH
    vector .pF3 0x052A [evexInt32 [.avx512fp16], evexInt64 [.avx512fp16]] x
  | .signed, .single =>  -- CVTSI2SS
    vector .pF3 0x0F2A [sse [.sse], vexAvx, evexInt32 [], evexInt64 []] x
  | .signed, .double =>  -- CVTSI2SD
    vector .pF2 0x0F2A [sse [.sse2], vexAvx, evexInt32 [], evexInt64 []] x

def toGpr (x : List Operands) : Fraction → IeeePrecision → Sign → List Form
  | .rounded, .half, .unsigned =>  -- VCVTSH2USI
    vector .pF3 0x0579 [evexScalar [.avx512fp16] .wig (.bytes 2)] x
  | .rounded, .half, .signed =>  -- VCVTSH2SI
    vector .pF3 0x052D [evexScalar [.avx512fp16] .wig (.bytes 2)] x
  | .rounded, .single, .unsigned =>  -- VCVTSS2USI
    vector .pF3 0x0F79 [evexScalar [] .wig (.bytes 4)] x
  | .rounded, .single, .signed =>  -- CVTSS2SI
    vector .pF3 0x0F2D [sse [.sse], vexAvx, evexScalar [] .wig (.bytes 4)] x
  | .rounded, .double, .unsigned =>  -- VCVTSD2USI
    vector .pF2 0x0F79 [evexScalar [] .wig (.bytes 8)] x
  | .rounded, .double, .signed =>  -- CVTSD2SI
    vector .pF2 0x0F2D [sse [.sse2], vexAvx, evexScalar [] .wig (.bytes 8)] x
  | .truncated, .half, .unsigned =>  -- VCVTTSH2USI
    vector .pF3 0x0578 [evexScalar [.avx512fp16] .wig (.bytes 2)] x
  | .truncated, .half, .signed =>  -- VCVTTSH2SI
    vector .pF3 0x052C [evexScalar [.avx512fp16] .wig (.bytes 2)] x
  | .truncated, .single, .unsigned =>  -- VCVTTSS2USI
    vector .pF3 0x0F78 [evexScalar [] .wig (.bytes 4)] x
  | .truncated, .single, .signed =>  -- CVTTSS2SI
    vector .pF3 0x0F2C [sse [.sse], vexAvx, evexScalar [] .wig (.bytes 4)] x
  | .truncated, .double, .unsigned =>  -- VCVTTSD2USI
    vector .pF2 0x0F78 [evexScalar [] .wig (.bytes 8)] x
  | .truncated, .double, .signed =>  -- CVTTSD2SI
    vector .pF2 0x0F2C [sse [.sse2], vexAvx, evexScalar [] .wig (.bytes 8)] x

def toGprSaturated (x : List Operands) : SsePrecision → Sign → List Form
  | .single, .unsigned => vector .pF3 0x056C [evexWhen .avx10v2 .wig (.bytes 4)] x  -- VCVTTSS2USIS
  | .single, .signed => vector .pF3 0x056D [evexWhen .avx10v2 .wig (.bytes 4)] x  -- VCVTTSS2SIS
  | .double, .unsigned => vector .pF2 0x056C [evexWhen .avx10v2 .wig (.bytes 8)] x  -- VCVTTSD2USIS
  | .double, .signed => vector .pF2 0x056D [evexWhen .avx10v2 .wig (.bytes 8)] x  -- VCVTTSD2SIS

def loadSingles (x : List Operands) : Format16 → Elements → List Form
  | .half, .even => vector .p66 0x0F38B0 [vex [.avxNeConvert] .w0] x  -- VCVTNEEPH2PS
  | .half, .odd => vector .np 0x0F38B0 [vex [.avxNeConvert] .w0] x  -- VCVTNEOPH2PS
  | .half, .broadcast => vector .p66 0x0F38B1 [vex [.avxNeConvert] .w0] x  -- VBCSTNESH2PS
  | .bfloat16, .even => vector .pF3 0x0F38B0 [vex [.avxNeConvert] .w0] x  -- VCVTNEEBF162PS
  | .bfloat16, .odd => vector .pF2 0x0F38B0 [vex [.avxNeConvert] .w0] x  -- VCVTNEOBF162PS
  | .bfloat16, .broadcast => vector .pF3 0x0F38B1 [vex [.avxNeConvert] .w0] x  -- VBCSTNEBF162PS

def fp8Code : Format8 → TooLarge → Nat
  | .bf8, .notFinite => 0x0F3874  -- VCVTPH2BF8 VCVT2PH2BF8 VCVTBIASPH2BF8
  | .bf8, .largest => 0x0574  -- VCVTPH2BF8S VCVT2PH2BF8S VCVTBIASPH2BF8S
  | .hf8, .notFinite => 0x0518  -- VCVTPH2HF8 VCVT2PH2HF8 VCVTBIASPH2HF8
  | .hf8, .largest => 0x051B  -- VCVTPH2HF8S VCVT2PH2HF8S VCVTBIASPH2HF8S

def toFp8 (p : MandatoryPrefix) (format : Format8) (tooLarge : TooLarge) :
    List Operands → List Form :=
  vector p (fp8Code format tooLarge) [evexWhen .avx10Aux .w0 (.full 2)]

def toHalves (x : List Operands) : List Form :=
  vector .p66 0x0F3A1D [vex [.f16c] .w0, evex [] .w0 .halfMem] x

def simdConvertForms : SimdConvert → List Form
  | .packed k x => conversion x k
  | .scalar src dst x => scalarToScalar [scalar (floatScalar (floatRoundingTo src dst)) x] src dst
  | .fromGpr sign sz p x => fromGpr [opSize32or64 sz, mergeInto gprMem x] sign p
  | .fromGprStatic sign sz p mode dst left src =>
    fromGpr [opSize32or64 sz, fromGprRounding sz p (.static mode), vecReg dst, vvvvVec left,
      vectorGpr src] sign p
  | .toGpr fraction p sign sz dst src =>
    toGpr [opSize32or64 sz, regGpr dst, scalarSource (fractionRounding fraction) src]
      fraction p sign
  | .toGprSaturated p sign sz dst src =>
    toGprSaturated [opSize32or64 sz, regGpr dst, floatScalar sae src] p sign
  | .fromMmx .single dst src => vector .np 0x0F2A [sse [.sse]] [vecReg dst, mmxMem src]  -- CVTPI2PS
  | .fromMmx .double dst src =>  -- CVTPI2PD
    vector .p66 0x0F2A [sse [.sse2]] [vecReg dst, mmxMem src]
  | .toMmx .rounded .single dst src =>  -- CVTPS2PI
    vector .np 0x0F2D [sse [.sse]] [mmxReg dst, vecMem src]
  | .toMmx .rounded .double dst src =>  -- CVTPD2PI
    vector .p66 0x0F2D [sse [.sse2]] [mmxReg dst, vecMem src]
  | .toMmx .truncated .single dst src =>  -- CVTTPS2PI
    vector .np 0x0F2C [sse [.sse]] [mmxReg dst, vecMem src]
  | .toMmx .truncated .double dst src =>  -- CVTTPD2PI
    vector .p66 0x0F2C [sse [.sse2]] [mmxReg dst, vecMem src]
  | .vcvtph2ps x =>
    vector .p66 0x0F3813 [vex [.f16c] .w0, evex [] .w0 .halfMem] [unary (floatScalar sae) x]
  | .vcvtps2ph x mode => toHalves [vecDest x, imm8 (modeByte mode)]
  | .vcvtps2phSae k dst src mode =>
    toHalves [sae .sae, encoding .evex, length .v512, masking k, vecRm dst, vecReg src,
      imm8 (modeByte mode)]
  | .vcvtneps2bf16 x =>
    vector .pF3 0x0F3872 [vex [.avxNeConvert] .w0, evex [.avx512bf16] .w0 (.full 4)]
      [unary vecSource x]
  | .vcvtne2ps2bf16 x =>
    vector .pF2 0x0F3872 [evex [.avx512bf16] .w0 (.full 4)] [packed vecSource x]
  | .vcvt2ps2phx x =>
    vector .p66 0x0F3867 [evexWhen .avx10Aux .w0 (.full 4)] [packed (floatSource er) x]
  | .halfToFp8 format tooLarge x => toFp8 .pF3 format tooLarge [unary vecSource x]
  | .halfPairToFp8 format tooLarge x => toFp8 .pF2 format tooLarge [packed vecSource x]
  | .biasedToFp8 format tooLarge x => toFp8 .np format tooLarge [packed vecSource x]
  | .vcvthf82ph x => vector .pF2 0x051E [evexWhen .avx10Aux .w0 .halfMem] [unary vecMem x]
  | .loadSingles format elements l dst src =>
    loadSingles [vexLength l, vecReg dst, mem src] format elements

end X86.Encode
