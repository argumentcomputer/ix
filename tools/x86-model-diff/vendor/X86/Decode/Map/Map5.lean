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

public import X86.Decode.Line
public import X86.Decode.SimdField

/-! VEX and EVEX map 5.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Decode
open Insn DecodeM Field

def row051x : List Line :=
  [given [.register] <| vector .pF3 0x0510 [evexScalar16] do  -- VMOVSH
     return .simdMove (.movScalar .b16 (← merged masking vecReg vecRm)),
   given [.memory] <| vector .pF3 0x0510 [evexScalar16] do  -- VMOVSH
     return .simdMove (.movScalarLoad .b16 (← scalarForm masking) (← vecReg) (← mem)),
   given [.register] <| vector .pF3 0x0511 [evexScalar16] do  -- VMOVSH
     return .simdMove (.movScalar .b16 (← merged masking vecRm vecReg)),
   given [.memory] <| vector .pF3 0x0511 [evexScalar16] do  -- VMOVSH
     return .simdMove (.movScalarStore .b16 (← scalarForm mergeMask) (← mem) (← vecReg)),
   vector .np 0x0518 [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVTBIASPH2HF8
     return .simdConvert (.biasedToFp8 .hf8 .notFinite (← packed vecSource)),
   vector .pF3 0x0518 [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVTPH2HF8
     return .simdConvert (.halfToFp8 .hf8 .notFinite (← unary vecSource)),
   vector .pF2 0x0518 [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVT2PH2HF8
     return .simdConvert (.halfPairToFp8 .hf8 .notFinite (← packed vecSource)),
   vector .np 0x051B [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVTBIASPH2HF8S
     return .simdConvert (.biasedToFp8 .hf8 .largest (← packed vecSource)),
   vector .pF3 0x051B [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVTPH2HF8S
     return .simdConvert (.halfToFp8 .hf8 .largest (← unary vecSource)),
   vector .pF2 0x051B [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVT2PH2HF8S
     return .simdConvert (.halfPairToFp8 .hf8 .largest (← packed vecSource)),
   vector .np 0x051D [evexScalar [.avx512fp16] .w0 (.bytes 4)] do  -- VCVTSS2SH
     return .simdConvert (.scalar .single .half (← scalar (floatScalar er))),
   vector .p66 0x051D [evex [.avx512fp16] .w0 (.full 4)] do  -- VCVTPS2PHX
     return .simdConvert (.packed (.float .single .half) (← unary (floatSource er))),
   vector .pF2 0x051E [evexWhen .avx10Aux .w0 .halfMem] do  -- VCVTHF82PH
     return .simdConvert (.vcvthf82ph (← unary vecMem))]

def row052x : List Line :=
  [vector .pF3 0x052A  -- VCVTSI2SH
       [evexScalar [.avx512fp16] .size32 (.bytes 4), evexScalar [.avx512fp16] .size64 (.bytes 8)] do
     return .simdConvert (← convertFromGpr .signed .half),
   vector .pF3 0x052C [evexScalar [.avx512fp16] .wig (.bytes 2)] do  -- VCVTTSH2SI
     return .simdConvert
       (.toGpr .truncated .half .signed (← opSize32or64) (← regGpr) (← scalarSource sae)),
   vector .pF3 0x052D [evexScalar [.avx512fp16] .wig (.bytes 2)] do  -- VCVTSH2SI
     return .simdConvert
       (.toGpr .rounded .half .signed (← opSize32or64) (← regGpr) (← scalarSource er)),
   vector .np 0x052E [evexScalar16] do  -- VUCOMISH
     return .simdFloat (.comis .quiet .half (← vecReg) (← scalarSource sae)),
   vector .pF3 0x052E [evexWhen .avx10v2 .w0 (.bytes 2)] do  -- VUCOMXSH
     checkComxLength
     return .simdFloat (.vcomx .quiet .half (← vecReg) (← floatScalar sae)),
   vector .np 0x052F [evexScalar16] do  -- VCOMISH
     return .simdFloat (.comis .signaling .half (← vecReg) (← scalarSource sae)),
   vector .p66 0x052F [evexWhen .avx10v2 .w0 (.bytes 2)] do  -- VCOMISBF16
     return .simdFloat (.comis .signaling .bfloat16 (← vecReg) (← scalarSource noEr)),
   vector .pF3 0x052F [evexWhen .avx10v2 .w0 (.bytes 2)] do  -- VCOMXSH
     checkComxLength
     return .simdFloat (.vcomx .signaling .half (← vecReg) (← floatScalar sae))]

def row055x : List Line :=
  [vector .np 0x0551 [evex16] do  -- VSQRTPH
     return .simdFloat (.sqrtPacked .half (← unary (floatSource er))),
   bfloat16Op .p66 0x0551 do  -- VSQRTBF16
     return .simdFloat (.sqrtPacked .bfloat16 (← unary (floatSource er))),
   vector .pF3 0x0551 [evexScalar16] do  -- VSQRTSH
     return .simdFloat (.sqrtScalar .half (← scalar (floatScalar er))),
   vector .np 0x0558 [evex16] do  -- VADDPH
     return .simdFloat (.packed .add .half (← packed (floatSource er))),
   bfloat16Op .p66 0x0558 do  -- VADDBF16
     return .simdFloat (.packed .add .bfloat16 (← packed (floatSource er))),
   vector .pF3 0x0558 [evexScalar16] do  -- VADDSH
     return .simdFloat (.scalar .add .half (← scalar (floatScalar er))),
   vector .np 0x0559 [evex16] do  -- VMULPH
     return .simdFloat (.packed .mul .half (← packed (floatSource er))),
   bfloat16Op .p66 0x0559 do  -- VMULBF16
     return .simdFloat (.packed .mul .bfloat16 (← packed (floatSource er))),
   vector .pF3 0x0559 [evexScalar16] do  -- VMULSH
     return .simdFloat (.scalar .mul .half (← scalar (floatScalar er))),
   vector .np 0x055A [evex [.avx512fp16] .w0 (.quarter 2)] do  -- VCVTPH2PD
     return .simdConvert (.packed (.float .half .double) (← unary (floatSource sae))),
   vector .p66 0x055A [evex [.avx512fp16] .w1 (.full 8)] do  -- VCVTPD2PH
     return .simdConvert (.packed (.float .double .half) (← unary (floatSource er))),
   vector .pF3 0x055A [evexScalar16] do  -- VCVTSH2SD
     return .simdConvert (.scalar .half .double (← scalar (floatScalar sae))),
   vector .pF2 0x055A [evexScalar [.avx512fp16] .w1 (.bytes 8)] do  -- VCVTSD2SH
     return .simdConvert (.scalar .double .half (← scalar (floatScalar er))),
   vector .np 0x055B [evex [.avx512fp16] .w0 (.full 4)] do  -- VCVTDQ2PH
     return .simdConvert (.packed (.fromInt .signed .b32 .half) (← unary (floatSource er))),
   vector .np 0x055B [evex [.avx512fp16] .w1 (.full 8)] do  -- VCVTQQ2PH
     return .simdConvert (.packed (.fromInt .signed .b64 .half) (← unary (floatSource er))),
   vector .p66 0x055B [evex [.avx512fp16] .w0 (.half 2)] do  -- VCVTPH2DQ
     return .simdConvert (.packed (.toInt .rounded .half .signed .b32) (← unary (floatSource er))),
   vector .pF3 0x055B [evex [.avx512fp16] .w0 (.half 2)] do  -- VCVTTPH2DQ
     return .simdConvert
       (.packed (.toInt .truncated .half .signed .b32) (← unary (floatSource sae))),
   vector .np 0x055C [evex16] do  -- VSUBPH
     return .simdFloat (.packed .sub .half (← packed (floatSource er))),
   bfloat16Op .p66 0x055C do  -- VSUBBF16
     return .simdFloat (.packed .sub .bfloat16 (← packed (floatSource er))),
   vector .pF3 0x055C [evexScalar16] do  -- VSUBSH
     return .simdFloat (.scalar .sub .half (← scalar (floatScalar er))),
   vector .np 0x055D [evex16] do  -- VMINPH
     return .simdFloat (.packed .min .half (← packed (floatSource sae))),
   bfloat16Op .p66 0x055D do  -- VMINBF16
     return .simdFloat (.packed .min .bfloat16 (← packed (floatSource sae))),
   vector .pF3 0x055D [evexScalar16] do  -- VMINSH
     return .simdFloat (.scalar .min .half (← scalar (floatScalar sae))),
   vector .np 0x055E [evex16] do  -- VDIVPH
     return .simdFloat (.packed .div .half (← packed (floatSource er))),
   bfloat16Op .p66 0x055E do  -- VDIVBF16
     return .simdFloat (.packed .div .bfloat16 (← packed (floatSource er))),
   vector .pF3 0x055E [evexScalar16] do  -- VDIVSH
     return .simdFloat (.scalar .div .half (← scalar (floatScalar er))),
   vector .np 0x055F [evex16] do  -- VMAXPH
     return .simdFloat (.packed .max .half (← packed (floatSource sae))),
   bfloat16Op .p66 0x055F do  -- VMAXBF16
     return .simdFloat (.packed .max .bfloat16 (← packed (floatSource sae))),
   vector .pF3 0x055F [evexScalar16] do  -- VMAXSH
     return .simdFloat (.scalar .max .half (← scalar (floatScalar sae)))]

def row056x : List Line :=
  [given [.avx10v2] <| vector .np 0x0568 [evex [.avx10] .w0 (.full 2)] do  -- VCVTTPH2IBS
     return .simdConvert (.packed (.toByte .truncated .half .signed) (← unary (floatSource sae))),
   given [.avx10v2] <| vector .p66 0x0568 [evex [.avx10] .w0 (.full 4)] do  -- VCVTTPS2IBS
     return .simdConvert (.packed (.toByte .truncated .single .signed) (← unary (floatSource sae))),
   given [.avx10v2] <| vector .pF2 0x0568 [evex [.avx10] .w0 (.full 2)] do  -- VCVTTBF162IBS
     return .simdConvert
       (.packed (.toByte .truncated .bfloat16 .signed) (← unary (floatSource bf16Sae))),
   given [.avx10v2] <| vector .np 0x0569 [evex [.avx10] .w0 (.full 2)] do  -- VCVTPH2IBS
     return .simdConvert (.packed (.toByte .rounded .half .signed) (← unary (floatSource er))),
   given [.avx10v2] <| vector .p66 0x0569 [evex [.avx10] .w0 (.full 4)] do  -- VCVTPS2IBS
     return .simdConvert (.packed (.toByte .rounded .single .signed) (← unary (floatSource er))),
   given [.avx10v2] <| vector .pF2 0x0569 [evex [.avx10] .w0 (.full 2)] do  -- VCVTBF162IBS
     return .simdConvert
       (.packed (.toByte .rounded .bfloat16 .signed) (← unary (floatSource noEr))),
   given [.avx10v2] <| vector .np 0x056A [evex [.avx10] .w0 (.full 2)] do  -- VCVTTPH2IUBS
     return .simdConvert (.packed (.toByte .truncated .half .unsigned) (← unary (floatSource sae))),
   given [.avx10v2] <| vector .p66 0x056A [evex [.avx10] .w0 (.full 4)] do  -- VCVTTPS2IUBS
     return .simdConvert
       (.packed (.toByte .truncated .single .unsigned) (← unary (floatSource sae))),
   given [.avx10v2] <| vector .pF2 0x056A [evex [.avx10] .w0 (.full 2)] do  -- VCVTTBF162IUBS
     return .simdConvert
       (.packed (.toByte .truncated .bfloat16 .unsigned) (← unary (floatSource bf16Sae))),
   given [.avx10v2] <| vector .np 0x056B [evex [.avx10] .w0 (.full 2)] do  -- VCVTPH2IUBS
     return .simdConvert (.packed (.toByte .rounded .half .unsigned) (← unary (floatSource er))),
   given [.avx10v2] <| vector .p66 0x056B [evex [.avx10] .w0 (.full 4)] do  -- VCVTPS2IUBS
     return .simdConvert (.packed (.toByte .rounded .single .unsigned) (← unary (floatSource er))),
   given [.avx10v2] <| vector .pF2 0x056B [evex [.avx10] .w0 (.full 2)] do  -- VCVTBF162IUBS
     return .simdConvert
       (.packed (.toByte .rounded .bfloat16 .unsigned) (← unary (floatSource noEr))),
   given [.avx10v2] <| vector .np 0x056C [evex [.avx10] .w0 (.full 4)] do  -- VCVTTPS2UDQS
     return .simdConvert
       (.packed (.toSaturated .single .unsigned .b32) (← unary (floatSource sae))),
   given [.avx10v2] <| vector .np 0x056C [evex [.avx10] .w1 (.full 8)] do  -- VCVTTPD2UDQS
     return .simdConvert
       (.packed (.toSaturated .double .unsigned .b32) (← unary (floatSource sae))),
   given [.avx10v2] <| vector .p66 0x056C [evex [.avx10] .w0 (.half 4)] do  -- VCVTTPS2UQQS
     return .simdConvert
       (.packed (.toSaturated .single .unsigned .b64) (← unary (floatSource sae))),
   given [.avx10v2] <| vector .p66 0x056C [evex [.avx10] .w1 (.full 8)] do  -- VCVTTPD2UQQS
     return .simdConvert
       (.packed (.toSaturated .double .unsigned .b64) (← unary (floatSource sae))),
   vector .pF3 0x056C [evexWhen .avx10v2 .wig (.bytes 4)] do  -- VCVTTSS2USIS
     return .simdConvert
       (.toGprSaturated .single .unsigned (← opSize32or64) (← regGpr) (← floatScalar sae)),
   vector .pF2 0x056C [evexWhen .avx10v2 .wig (.bytes 8)] do  -- VCVTTSD2USIS
     return .simdConvert
       (.toGprSaturated .double .unsigned (← opSize32or64) (← regGpr) (← floatScalar sae)),
   given [.avx10v2] <| vector .np 0x056D [evex [.avx10] .w0 (.full 4)] do  -- VCVTTPS2DQS
     return .simdConvert (.packed (.toSaturated .single .signed .b32) (← unary (floatSource sae))),
   given [.avx10v2] <| vector .np 0x056D [evex [.avx10] .w1 (.full 8)] do  -- VCVTTPD2DQS
     return .simdConvert (.packed (.toSaturated .double .signed .b32) (← unary (floatSource sae))),
   given [.avx10v2] <| vector .p66 0x056D [evex [.avx10] .w0 (.half 4)] do  -- VCVTTPS2QQS
     return .simdConvert (.packed (.toSaturated .single .signed .b64) (← unary (floatSource sae))),
   given [.avx10v2] <| vector .p66 0x056D [evex [.avx10] .w1 (.full 8)] do  -- VCVTTPD2QQS
     return .simdConvert (.packed (.toSaturated .double .signed .b64) (← unary (floatSource sae))),
   vector .pF3 0x056D [evexWhen .avx10v2 .wig (.bytes 4)] do  -- VCVTTSS2SIS
     return .simdConvert
       (.toGprSaturated .single .signed (← opSize32or64) (← regGpr) (← floatScalar sae)),
   vector .pF2 0x056D [evexWhen .avx10v2 .wig (.bytes 8)] do  -- VCVTTSD2SIS
     return .simdConvert
       (.toGprSaturated .double .signed (← opSize32or64) (← regGpr) (← floatScalar sae)),
   vector .p66 0x056E [evex128 [.avx512fp16] .wig (.bytes 2)] do  -- VMOVW
     return .simdMove (.movFromInt (← encoding) .b16 (← vecReg) (← gprMem)),
   given [.register] <| vector .pF3 0x056E  -- VMOVW
       [needing .avx10v2 (evex128 [] .w0 (.bytes 2))] do
     return .simdMove (.movLowest (← encoding) .b16 (← vecReg) (← vecRm)),
   given [.memory] <| vector .pF3 0x056E [needing .avx10v2 (evex128 [] .w0 (.bytes 2))] do  -- VMOVW
     return .simdMove (.movFromInt (← encoding) .b16 (← vecReg) (← gprMem)),
   given [.only64] <| vector .pF3 0x056F [evex [.avx10, .movrs] .w0 .fullMem] do  -- VMOVRSD
     return .simdMove (.vmovrs .b32 (← length) (← masking) (← vecReg) (← mem)),
   given [.only64] <| vector .pF3 0x056F [evex [.avx10, .movrs] .w1 .fullMem] do  -- VMOVRSQ
     return .simdMove (.vmovrs .b64 (← length) (← masking) (← vecReg) (← mem)),
   given [.only64] <| vector .pF2 0x056F [evex [.avx10, .movrs] .w0 .fullMem] do  -- VMOVRSB
     return .simdMove (.vmovrs .b8 (← length) (← masking) (← vecReg) (← mem)),
   given [.only64] <| vector .pF2 0x056F [evex [.avx10, .movrs] .w1 .fullMem] do  -- VMOVRSW
     return .simdMove (.vmovrs .b16 (← length) (← masking) (← vecReg) (← mem))]

def row057x : List Line :=
  [vector .np 0x0574 [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVTBIASPH2BF8S
     return .simdConvert (.biasedToFp8 .bf8 .largest (← packed vecSource)),
   vector .pF3 0x0574 [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVTPH2BF8S
     return .simdConvert (.halfToFp8 .bf8 .largest (← unary vecSource)),
   vector .pF2 0x0574 [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVT2PH2BF8S
     return .simdConvert (.halfPairToFp8 .bf8 .largest (← packed vecSource)),
   vector .np 0x0578 [evex [.avx512fp16] .w0 (.half 2)] do  -- VCVTTPH2UDQ
     return .simdConvert
       (.packed (.toInt .truncated .half .unsigned .b32) (← unary (floatSource sae))),
   vector .p66 0x0578 [evex [.avx512fp16] .w0 (.quarter 2)] do  -- VCVTTPH2UQQ
     return .simdConvert
       (.packed (.toInt .truncated .half .unsigned .b64) (← unary (floatSource sae))),
   vector .pF3 0x0578 [evexScalar [.avx512fp16] .wig (.bytes 2)] do  -- VCVTTSH2USI
     return .simdConvert
       (.toGpr .truncated .half .unsigned (← opSize32or64) (← regGpr) (← scalarSource sae)),
   vector .np 0x0579 [evex [.avx512fp16] .w0 (.half 2)] do  -- VCVTPH2UDQ
     return .simdConvert
       (.packed (.toInt .rounded .half .unsigned .b32) (← unary (floatSource er))),
   vector .p66 0x0579 [evex [.avx512fp16] .w0 (.quarter 2)] do  -- VCVTPH2UQQ
     return .simdConvert
       (.packed (.toInt .rounded .half .unsigned .b64) (← unary (floatSource er))),
   vector .pF3 0x0579 [evexScalar [.avx512fp16] .wig (.bytes 2)] do  -- VCVTSH2USI
     return .simdConvert
       (.toGpr .rounded .half .unsigned (← opSize32or64) (← regGpr) (← scalarSource er)),
   vector .p66 0x057A [evex [.avx512fp16] .w0 (.quarter 2)] do  -- VCVTTPH2QQ
     return .simdConvert
       (.packed (.toInt .truncated .half .signed .b64) (← unary (floatSource sae))),
   vector .pF2 0x057A [evex [.avx512fp16] .w0 (.full 4)] do  -- VCVTUDQ2PH
     return .simdConvert (.packed (.fromInt .unsigned .b32 .half) (← unary (floatSource er))),
   vector .pF2 0x057A [evex [.avx512fp16] .w1 (.full 8)] do  -- VCVTUQQ2PH
     return .simdConvert (.packed (.fromInt .unsigned .b64 .half) (← unary (floatSource er))),
   vector .p66 0x057B [evex [.avx512fp16] .w0 (.quarter 2)] do  -- VCVTPH2QQ
     return .simdConvert (.packed (.toInt .rounded .half .signed .b64) (← unary (floatSource er))),
   vector .pF3 0x057B  -- VCVTUSI2SH
       [evexScalar [.avx512fp16] .size32 (.bytes 4), evexScalar [.avx512fp16] .size64 (.bytes 8)] do
     return .simdConvert (← convertFromGpr .unsigned .half),
   vector .np 0x057C [evex16] do  -- VCVTTPH2UW
     return .simdConvert
       (.packed (.toInt .truncated .half .unsigned .b16) (← unary (floatSource sae))),
   vector .p66 0x057C [evex16] do  -- VCVTTPH2W
     return .simdConvert
       (.packed (.toInt .truncated .half .signed .b16) (← unary (floatSource sae))),
   vector .np 0x057D [evex16] do  -- VCVTPH2UW
     return .simdConvert
       (.packed (.toInt .rounded .half .unsigned .b16) (← unary (floatSource er))),
   vector .p66 0x057D [evex16] do  -- VCVTPH2W
     return .simdConvert (.packed (.toInt .rounded .half .signed .b16) (← unary (floatSource er))),
   vector .pF3 0x057D [evex16] do  -- VCVTW2PH
     return .simdConvert (.packed (.fromInt .signed .b16 .half) (← unary (floatSource er))),
   vector .pF2 0x057D [evex16] do  -- VCVTUW2PH
     return .simdConvert (.packed (.fromInt .unsigned .b16 .half) (← unary (floatSource er))),
   vector .p66 0x057E [evex128 [.avx512fp16] .wig (.bytes 2)] do  -- VMOVW
     return .simdMove (.movToInt (← encoding) .b16 (← gprMem) (← vecReg)),
   given [.register] <| vector .pF3 0x057E  -- VMOVW
       [needing .avx10v2 (evex128 [] .w0 (.bytes 2))] do
     return .simdMove (.movLowest (← encoding) .b16 (← vecRm) (← vecReg)),
   given [.memory] <| vector .pF3 0x057E [needing .avx10v2 (evex128 [] .w0 (.bytes 2))] do  -- VMOVW
     return .simdMove (.movToInt (← encoding) .b16 (← gprMem) (← vecReg))]

def row05Fx : List Line :=
  [given [.only64] <| vector .np 0x05FD [vex128 [.amxFp8] .w0] do  -- TDPBF8PS
     return .amx (.multiplyAdd (.fp8 .bf8 .bf8) (← tileReg) (← tileRm) (← vvvvTile)),
   given [.only64] <| vector .p66 0x05FD [vex128 [.amxFp8] .w0] do  -- TDPHF8PS
     return .amx (.multiplyAdd (.fp8 .hf8 .hf8) (← tileReg) (← tileRm) (← vvvvTile)),
   given [.only64] <| vector .pF3 0x05FD [vex128 [.amxFp8] .w0] do  -- TDPHBF8PS
     return .amx (.multiplyAdd (.fp8 .hf8 .bf8) (← tileReg) (← tileRm) (← vvvvTile)),
   given [.only64] <| vector .pF2 0x05FD [vex128 [.amxFp8] .w0] do  -- TDPBHF8PS
     return .amx (.multiplyAdd (.fp8 .bf8 .hf8) (← tileReg) (← tileRm) (← vvvvTile))]

def map5Lines : List Line :=
  row051x ++ row052x ++ row055x ++ row056x ++ row057x ++ row05Fx

end X86.Decode
