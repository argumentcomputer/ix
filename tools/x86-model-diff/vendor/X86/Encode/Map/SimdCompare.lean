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

/-! Forms of comparisons of integer lanes and strings.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def pcmpeq (x : List Operands) : Size → List Form
  | .b8 => vector .p66 0x0F74 [sinceMmx] x  -- PCMPEQB
  | .b16 => vector .p66 0x0F75 [sinceMmx] x  -- PCMPEQW
  | .b32 => vector .p66 0x0F76 [sinceMmx] x  -- PCMPEQD
  | .b64 => vector .p66 0x0F3829 [sinceSse41] x  -- PCMPEQQ

def pcmpgt (x : List Operands) : Size → List Form
  | .b8 => vector .p66 0x0F64 [sinceMmx] x  -- PCMPGTB
  | .b16 => vector .p66 0x0F65 [sinceMmx] x  -- PCMPGTW
  | .b32 => vector .p66 0x0F66 [sinceMmx] x  -- PCMPGTD
  | .b64 => vector .p66 0x0F3837 [sse [.sse42], vexInt .wig] x  -- PCMPGTQ

def fixedTest (x : List Operands) : IntPredicate → Size → List Form
  | .equal, .b8 => vector .p66 0x0F74 [evexBw] x  -- VPCMPEQB
  | .equal, .b16 => vector .p66 0x0F75 [evexBw] x  -- VPCMPEQW
  | .equal, .b32 => vector .p66 0x0F76 [evex32] x  -- VPCMPEQD
  | .equal, .b64 => vector .p66 0x0F3829 [evex64] x  -- VPCMPEQQ
  | .greater, .b8 => vector .p66 0x0F64 [evexBw] x  -- VPCMPGTB
  | .greater, .b16 => vector .p66 0x0F65 [evexBw] x  -- VPCMPGTW
  | .greater, .b32 => vector .p66 0x0F66 [evex32] x  -- VPCMPGTD
  | .greater, .b64 => vector .p66 0x0F3837 [evex64] x  -- VPCMPGTQ
  | .overlap, .b8 => vector .p66 0x0F3826 [evex [.avx512bw] .w0 .fullMem] x  -- VPTESTMB
  | .overlap, .b16 => vector .p66 0x0F3826 [evex [.avx512bw] .w1 .fullMem] x  -- VPTESTMW
  | .overlap, .b32 => vector .p66 0x0F3827 [evex32] x  -- VPTESTMD
  | .overlap, .b64 => vector .p66 0x0F3827 [evex64] x  -- VPTESTMQ
  | .disjoint, .b8 => vector .pF3 0x0F3826 [evex [.avx512bw] .w0 .fullMem] x  -- VPTESTNMB
  | .disjoint, .b16 => vector .pF3 0x0F3826 [evex [.avx512bw] .w1 .fullMem] x  -- VPTESTNMW
  | .disjoint, .b32 => vector .pF3 0x0F3827 [evex32] x  -- VPTESTNMD
  | .disjoint, .b64 => vector .pF3 0x0F3827 [evex64] x  -- VPTESTNMQ
  | _, _ => []

def vpcmp (x : List Operands) : Size → List Form
  | .b8 => vector .p66 0x0F3A3F [evex [.avx512bw] .w0 .fullMem] x  -- VPCMPB
  | .b16 => vector .p66 0x0F3A3F [evex [.avx512bw] .w1 .fullMem] x  -- VPCMPW
  | .b32 => vector .p66 0x0F3A1F [evex32] x  -- VPCMPD
  | .b64 => vector .p66 0x0F3A1F [evex64] x  -- VPCMPQ

def vpcmpu (x : List Operands) : Size → List Form
  | .b8 => vector .p66 0x0F3A3E [evex [.avx512bw] .w0 .fullMem] x  -- VPCMPUB
  | .b16 => vector .p66 0x0F3A3E [evex [.avx512bw] .w1 .fullMem] x  -- VPCMPUW
  | .b32 => vector .p66 0x0F3A1E [evex32] x  -- VPCMPUD
  | .b64 => vector .p66 0x0F3A1E [evex64] x  -- VPCMPUQ

def indexBit : StrOutput → Nat
  | .bitMask | .charMask => 0  -- PCMPESTRM PCMPISTRM
  | .firstIndex | .lastIndex => 1  -- PCMPESTRI PCMPISTRI

def pcmpstr (x : List Operands) (c : StrCompare) : StrLength → List Form
  | .explicit sz =>
    vector .p66 (0x0F3A60 + indexBit c.output) [sse [.sse42], vexAvx128]
      (x ++ [opSize32or64 sz, strControl c])
  | .implicit =>
    vector .p66 (0x0F3A62 + indexBit c.output) [sse [.sse42], vexAvx128] (x ++ [strControl c])

def simdCompareForms : SimdCompare → List Form
  | .pcmpeq lane x => pcmpeq [orMmx (packed invalid) x] lane
  | .pcmpgt lane x => pcmpgt [orMmx (packed invalid) x] lane
  | .vpcmp q lane x =>
    fixedTest [maskOperands vecSource x] q lane ++
    vpcmp [maskOperands vecSource x, signedPredicate q] lane ++
    vpcmpu [maskOperands vecSource x, unsignedPredicate q] lane
  | .ptest f left right =>
    vector .p66 0x0F3817 [sse [.sse41], vexAvx] [form invalid f, vecReg left, vecMem right]
  | .vtest .b32 l left right =>  -- VTESTPS
    vector .p66 0x0F380E [vex [.avx] .w0] [vexLength l, vecReg left, vecMem right]
  | .vtest .b64 l left right =>  -- VTESTPD
    vector .p66 0x0F380F [vex [.avx] .w0] [vexLength l, vecReg left, vecMem right]
  | .vpconflict .b32 x =>  -- VPCONFLICTD
    vector .p66 0x0F38C4 [evex [.avx512cd] .w0 (.full 4)] [unary vecSource x]
  | .vpconflict .b64 x =>  -- VPCONFLICTQ
    vector .p66 0x0F38C4 [evex [.avx512cd] .w1 (.full 8)] [unary vecSource x]
  | .vp2intersect .b32 l pair left right =>  -- VP2INTERSECTD
    vector .pF2 0x0F3868 [evex [.avx512vp2intersect] .w0 (.full 4)]
      [length l, maskPair pair, vvvvVec left, vecSource right]
  | .vp2intersect .b64 l pair left right =>  -- VP2INTERSECTQ
    vector .pF2 0x0F3868 [evex [.avx512vp2intersect] .w1 (.full 8)]
      [length l, maskPair pair, vvvvVec left, vecSource right]
  | .pcmpstr e left right c => pcmpstr [encoding e, vecReg left, vecMem right] c c.length

end X86.Encode
