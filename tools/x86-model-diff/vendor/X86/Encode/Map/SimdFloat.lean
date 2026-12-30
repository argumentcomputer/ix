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

/-! Forms of floating-point arithmetic and comparison. `code` is the last opcode byte.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def floatCode : FloatOp → Nat
  | .add => 0x58  -- ADDPS ADDPD ADDSS ADDSD VADDPH VADDSH VADDBF16
  | .sub => 0x5C  -- SUBPS SUBPD SUBSS SUBSD VSUBPH VSUBSH VSUBBF16
  | .mul => 0x59  -- MULPS MULPD MULSS MULSD VMULPH VMULSH VMULBF16
  | .div => 0x5E  -- DIVPS DIVPD DIVSS DIVSD VDIVPH VDIVSH VDIVBF16
  | .min => 0x5D  -- MINPS MINPD MINSS MINSD VMINPH VMINSH VMINBF16
  | .max => 0x5F  -- MAXPS MAXPD MAXSS MAXSD VMAXPH VMAXSH VMAXBF16

def floatRounding : FloatOp → Rounding → Operands
  | .min | .max => sae
  | _ => er

def floatLowest (code : Nat) (x : List Operands) : IeeePrecision → List Form
  | .half => vector .pF3 (0x0500 + code) [evexScalar16] x
  | .single => vector .pF3 (0x0F00 + code) [sse [.sse], vexAvx, evexScalar32] x
  | .double => vector .pF2 (0x0F00 + code) [sse [.sse2], vexAvx, evexScalar64] x

def floatLanes (code : Nat) (x : List Operands) : Precision → List Form
  | .half => vector .np (0x0500 + code) [evex16] x
  | .single => vector .np (0x0F00 + code) [sse [.sse], vexAvx, evex32] x
  | .double => vector .p66 (0x0F00 + code) [sse [.sse2], vexAvx, evex64] x
  | .bfloat16 => bfloat16Op .p66 (0x0500 + code) x

/-- VFMADD213PS has row A0 and column 8. The scalar VFMADD213SS is in the next column. -/
def fmaRow : FmaOrder → Nat
  | .o132 => 0x90
  | .o213 => 0xA0
  | .o231 => 0xB0

def fmaColumn : FmaOp → Nat
  | .fmadd => 0x8  -- VFMADD231PD and the other VFMADD forms
  | .fmsub => 0xA  -- VFMSUB231PD and the other VFMSUB forms
  | .fnmadd => 0xC  -- VFNMADD231PD and the other VFNMADD forms
  | .fnmsub => 0xE  -- VFNMSUB231PD and the other VFNMSUB forms

def alternatingColumn : AlternatingOp → Nat
  | .fmaddsub => 0x6  -- VFMADDSUB231PD and the other VFMADDSUB forms
  | .fmsubadd => 0x7  -- VFMSUBADD231PD and the other VFMSUBADD forms

def fmaLowest (code : Nat) (x : List Operands) : IeeePrecision → List Form
  | .half => vector .p66 (0x0600 + code) [evexScalar16] x
  | .single => vector .p66 (0x0F3800 + code) [vex [.avx, .fma] .w0, evexScalar32] x
  | .double => vector .p66 (0x0F3800 + code) [vex [.avx, .fma] .w1, evexScalar64] x

def fmaLanes (code : Nat) (x : List Operands) : Precision → List Form
  | .half => vector .p66 (0x0600 + code) [evex16] x
  | .single => vector .p66 (0x0F3800 + code) [vex [.avx, .fma] .w0, evex32] x
  | .double => vector .p66 (0x0F3800 + code) [vex [.avx, .fma] .w1, evex64] x
  | .bfloat16 => bfloat16Op .np (0x0600 + code) x

def dpp (x : List Operands) : SsePrecision → List Form
  | .single => vector .p66 0x0F3A40 [sse [.sse41], vexAvx] x  -- DPPS
  | .double => vector .p66 0x0F3A41 [sse [.sse41], vexAvx128] x  -- DPPD

def cmpScalarToMask (x : List Operands) : IeeePrecision → List Form
  | .half => vector .pF3 0x0F3AC2 [evexScalar16] x  -- VCMPSH
  | .single => vector .pF3 0x0FC2 [evexScalar32] x  -- VCMPSS
  | .double => vector .pF2 0x0FC2 [evexScalar64] x  -- VCMPSD

def complexScalar (x : List Operands) : ComplexOp → List Form
  | .vfmulc => vector .pF3 0x06D7 [evexScalar [.avx512fp16] .w0 (.bytes 4)] x  -- VFMULCSH
  | .vfcmulc => vector .pF2 0x06D7 [evexScalar [.avx512fp16] .w0 (.bytes 4)] x  -- VFCMULCSH
  | .vfmaddc => vector .pF3 0x0657 [evexScalar [.avx512fp16] .w0 (.bytes 4)] x  -- VFMADDCSH
  | .vfcmaddc => vector .pF2 0x0657 [evexScalar [.avx512fp16] .w0 (.bytes 4)] x  -- VFCMADDCSH

def complexPacked (x : List Operands) : ComplexOp → List Form
  | .vfmulc => vector .pF3 0x06D6 [evex [.avx512fp16] .w0 (.full 4)] x  -- VFMULCPH
  | .vfcmulc => vector .pF2 0x06D6 [evex [.avx512fp16] .w0 (.full 4)] x  -- VFCMULCPH
  | .vfmaddc => vector .pF3 0x0656 [evex [.avx512fp16] .w0 (.full 4)] x  -- VFMADDCPH
  | .vfcmaddc => vector .pF2 0x0656 [evex [.avx512fp16] .w0 (.full 4)] x  -- VFCMADDCPH

def cmpPackedToMask (x : List Operands) : Precision → List Form
  | .half => vector .np 0x0F3AC2 [evex16] x  -- VCMPPH
  | .single => vector .np 0x0FC2 [evex32] x  -- VCMPPS
  | .double => vector .p66 0x0FC2 [evex64] x  -- VCMPPD
  | .bfloat16 => bfloat16Op .pF2 0x0F3AC2 x  -- VCMPBF16

def comis (x : List Operands) : CompareKind → Precision → List Form
  | .quiet, .half => vector .np 0x052E [evexScalar16] x  -- VUCOMISH
  | .quiet, .single => vector .np 0x0F2E [sse [.sse], vexAvx, evexScalar32] x  -- UCOMISS
  | .quiet, .double => vector .p66 0x0F2E [sse [.sse2], vexAvx, evexScalar64] x  -- UCOMISD
  | .signaling, .half => vector .np 0x052F [evexScalar16] x  -- VCOMISH
  | .signaling, .single => vector .np 0x0F2F [sse [.sse], vexAvx, evexScalar32] x  -- COMISS
  | .signaling, .double => vector .p66 0x0F2F [sse [.sse2], vexAvx, evexScalar64] x  -- COMISD
  | _, _ => []

def vcomx (x : List Operands) : CompareKind → IeeePrecision → List Form
  | .quiet, .half => vector .pF3 0x052E [evexWhen .avx10v2 .w0 (.bytes 2)] x  -- VUCOMXSH
  | .quiet, .single => vector .pF3 0x0F2E [evexWhen .avx10v2 .w0 (.bytes 4)] x  -- VUCOMXSS
  | .quiet, .double => vector .pF2 0x0F2E [evexWhen .avx10v2 .w1 (.bytes 8)] x  -- VUCOMXSD
  | .signaling, .half => vector .pF3 0x052F [evexWhen .avx10v2 .w0 (.bytes 2)] x  -- VCOMXSH
  | .signaling, .single => vector .pF3 0x0F2F [evexWhen .avx10v2 .w0 (.bytes 4)] x  -- VCOMXSS
  | .signaling, .double => vector .pF2 0x0F2F [evexWhen .avx10v2 .w1 (.bytes 8)] x  -- VCOMXSD

def simdFloatForms : SimdFloat → List Form
  | .scalar o p x => floatLowest (floatCode o) [scalar (floatScalar (floatRounding o)) x] p
  | .packed o p x => floatLanes (floatCode o) [packed (floatSource (floatRounding o)) x] p
  | .sqrtScalar p x => floatLowest 0x51 [scalar (floatScalar er) x] p  -- SQRTSS SQRTSD VSQRTSH
  | .sqrtPacked p x =>  -- SQRTPS SQRTPD VSQRTPH VSQRTBF16
    floatLanes 0x51 [unary (floatSource er) x] p
  | .fmaScalar o order p x =>
    fmaLowest (fmaRow order + fmaColumn o + 1) [scalar (floatScalar er) x] p
  | .fmaPacked o order p x => fmaLanes (fmaRow order + fmaColumn o) [packed (floatSource er) x] p
  | .fmaAlternating o order p x =>
    fmaLanes (fmaRow order + alternatingColumn o) [packed (floatSource er) x] p.precision
  | .complexScalar o x => complexScalar [scalar (floatScalar er) x] o
  | .complexPacked o x => complexPacked [packed (floatSource er) x] o
  | .addsub .single x => vector .pF2 0x0FD0 [sse [.sse3], vexAvx] [packed invalid x]  -- ADDSUBPS
  | .addsub .double x => vector .p66 0x0FD0 [sse [.sse3], vexAvx] [packed invalid x]  -- ADDSUBPD
  | .horizontal .hadd .single x =>  -- HADDPS
    vector .pF2 0x0F7C [sse [.sse3], vexAvx] [packed invalid x]
  | .horizontal .hadd .double x =>  -- HADDPD
    vector .p66 0x0F7C [sse [.sse3], vexAvx] [packed invalid x]
  | .horizontal .hsub .single x =>  -- HSUBPS
    vector .pF2 0x0F7D [sse [.sse3], vexAvx] [packed invalid x]
  | .horizontal .hsub .double x =>  -- HSUBPD
    vector .p66 0x0F7D [sse [.sse3], vexAvx] [packed invalid x]
  | .dpp p x products results => dpp [packed invalid x, imm8 (products ++ results)] p
  | .dotPairs .half x =>  -- VDPPHPS
    vector .np 0x0F3852 [evexWhen .avx10v2 .w0 (.full 4)] [packed vecSource x]
  | .dotPairs .bfloat16 x =>  -- VDPBF16PS
    vector .pF3 0x0F3852 [evex [.avx512bf16] .w0 (.full 4)] [packed vecSource x]
  | .cmpScalar q .single x =>  -- CMPSS
    vector .pF3 0x0FC2 [sse [.sse], vexAvx] [scalar invalid x, floatPredicate q]
  | .cmpScalar q .double x =>  -- CMPSD
    vector .pF2 0x0FC2 [sse [.sse2], vexAvx] [scalar invalid x, floatPredicate q]
  | .cmpPacked q .single x =>  -- CMPPS
    vector .np 0x0FC2 [sse [.sse], vexAvx] [packed invalid x, floatPredicate q]
  | .cmpPacked q .double x =>  -- CMPPD
    vector .p66 0x0FC2 [sse [.sse2], vexAvx] [packed invalid x, floatPredicate q]
  | .cmpScalarToMask q p k dst left right =>
    cmpScalarToMask
      [mergeMask k, maskReg dst, vvvvVec left, floatScalar sae right, floatPredicate q] p
  | .cmpPackedToMask q p x => cmpPackedToMask [maskOperands (floatSource sae) x, floatPredicate q] p
  | .comis .signaling .bfloat16 left right =>  -- VCOMISBF16
    vector .p66 0x052F [evexWhen .avx10v2 .w0 (.bytes 2)] [vecReg left, scalarSource noEr right]
  | .comis kind p left right => comis [vecReg left, scalarSource sae right] kind p
  | .vcomx kind p left right => vcomx [vecReg left, floatScalar sae right] kind p

end X86.Encode
