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

/-! Forms of instructions that rearrange lanes.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def punpck (x : List Operands) : Half → Lane → List Form
  | .low, .b8 => vector .p66 0x0F60 [sinceMmx, evexBw] x  -- PUNPCKLBW
  | .low, .b16 => vector .p66 0x0F61 [sinceMmx, evexBw] x  -- PUNPCKLWD
  | .low, .b32 => vector .p66 0x0F62 [sinceMmx, evex32] x  -- PUNPCKLDQ
  | .low, .b64 => vector .p66 0x0F6C [sse [.sse2], vexInt .wig, evex64] x  -- PUNPCKLQDQ
  | .high, .b8 => vector .p66 0x0F68 [sinceMmx, evexBw] x  -- PUNPCKHBW
  | .high, .b16 => vector .p66 0x0F69 [sinceMmx, evexBw] x  -- PUNPCKHWD
  | .high, .b32 => vector .p66 0x0F6A [sinceMmx, evex32] x  -- PUNPCKHDQ
  | .high, .b64 => vector .p66 0x0F6D [sse [.sse2], vexInt .wig, evex64] x  -- PUNPCKHQDQ
  | _, _ => []

def unpck (x : List Operands) : Half → Lane → List Form
  | .low, .single => vector .np 0x0F14 [sse [.sse], vexAvx, evex32] x  -- UNPCKLPS
  | .low, .double => vector .p66 0x0F14 [sse [.sse2], vexAvx, evex64] x  -- UNPCKLPD
  | .high, .single => vector .np 0x0F15 [sse [.sse], vexAvx, evex32] x  -- UNPCKHPS
  | .high, .double => vector .p66 0x0F15 [sse [.sse2], vexAvx, evex64] x  -- UNPCKHPD
  | _, _ => []

def blendv (x : List Operands) : Size → List Form
  | .b8 => vector .p66 0x0F3810 [sse [.sse41]] x  -- PBLENDVB
  | .b32 => vector .p66 0x0F3814 [sse [.sse41]] x  -- BLENDVPS
  | .b64 => vector .p66 0x0F3815 [sse [.sse41]] x  -- BLENDVPD
  | _ => []

def vblendv (x : List Operands) : Size → List Form
  | .b8 => vector .p66 0x0F3A4C [vexInt .w0] x  -- VPBLENDVB
  | .b32 => vector .p66 0x0F3A4A [vex [.avx] .w0] x  -- VBLENDVPS
  | .b64 => vector .p66 0x0F3A4B [vex [.avx] .w0] x  -- VBLENDVPD
  | _ => []

def pack (x : List Operands) : Sign → PackSize → List Form
  | .unsigned, .wb => vector .p66 0x0F67 [sinceMmx, evexBw] x  -- PACKUSWB
  | .unsigned, .dw =>  -- PACKUSDW
    vector .p66 0x0F382B [sinceSse41, evex [.avx512bw] .w0 (.full 4)] x
  | .signed, .wb => vector .p66 0x0F63 [sinceMmx, evexBw] x  -- PACKSSWB
  | .signed, .dw => vector .p66 0x0F6B [sinceMmx, evex [.avx512bw] .w0 (.full 4)] x  -- PACKSSDW

def shuffle (x : List Operands) : ShuffleOp → List Form
  | .pshuflw => vector .pF2 0x0F70 [sinceSse1, evexBw] x  -- PSHUFW PSHUFLW
  | .pshufhw => vector .pF3 0x0F70 [sse [.sse2], vexInt .wig, evexBw] x  -- PSHUFHW
  | .pshufd => vector .p66 0x0F70 [sse [.sse2], vexInt .wig, evex32] x  -- PSHUFD
  | .vpermilps => vector .p66 0x0F3A04 [vex [.avx] .w0, evex32] x  -- VPERMILPS
  | .vpermilpd => vector .p66 0x0F3A05 [vex [.avx] .w0, evex64] x  -- VPERMILPD
  | .vpermq => vector .p66 0x0F3A00 [vex256 [.avx2] .w1, evex256Up [] .w1 (.full 8)] x  -- VPERMQ
  | .vpermpd => vector .p66 0x0F3A01 [vex256 [.avx2] .w1, evex256Up [] .w1 (.full 8)] x  -- VPERMPD

def vshuf (x : List Operands) : Lane32Up → List Form
  | .b32 => vector .p66 0x0F3A43 [evex256Up [] .w0 (.full 4)] x  -- VSHUFI32X4
  | .b64 => vector .p66 0x0F3A43 [evex256Up [] .w1 (.full 8)] x  -- VSHUFI64X2
  | .single => vector .p66 0x0F3A23 [evex256Up [] .w0 (.full 4)] x  -- VSHUFF32X4
  | .double => vector .p66 0x0F3A23 [evex256Up [] .w1 (.full 8)] x  -- VSHUFF64X2

def vperm (x : List Operands) : VpermOp → Lane → List Form
  | .vperm, .b8 => vector .p66 0x0F388D [evex [.avx512vbmi] .w0 .fullMem] x  -- VPERMB
  | .vperm, .b16 => vector .p66 0x0F388D [evex [.avx512bw] .w1 .fullMem] x  -- VPERMW
  | .vperm, .b32 =>  -- VPERMD
    vector .p66 0x0F3836 [evex256Up [] .w0 (.full 4)] x ++
    vector .p66 0x0F3836 [vex256 [.avx2] .w0] x
  | .vperm, .b64 => vector .p66 0x0F3836 [evex256Up [] .w1 (.full 8)] x  -- VPERMQ
  | .vperm, .single =>  -- VPERMPS
    vector .p66 0x0F3816 [evex256Up [] .w0 (.full 4)] x ++
    vector .p66 0x0F3816 [vex256 [.avx2] .w0] x
  | .vperm, .double => vector .p66 0x0F3816 [evex256Up [] .w1 (.full 8)] x  -- VPERMPD
  | .vpermi2, .b8 => vector .p66 0x0F3875 [evex [.avx512vbmi] .w0 .fullMem] x  -- VPERMI2B
  | .vpermi2, .b16 => vector .p66 0x0F3875 [evex [.avx512bw] .w1 .fullMem] x  -- VPERMI2W
  | .vpermi2, .b32 => vector .p66 0x0F3876 [evex32] x  -- VPERMI2D
  | .vpermi2, .b64 => vector .p66 0x0F3876 [evex64] x  -- VPERMI2Q
  | .vpermi2, .single => vector .p66 0x0F3877 [evex32] x  -- VPERMI2PS
  | .vpermi2, .double => vector .p66 0x0F3877 [evex64] x  -- VPERMI2PD
  | .vpermt2, .b8 => vector .p66 0x0F387D [evex [.avx512vbmi] .w0 .fullMem] x  -- VPERMT2B
  | .vpermt2, .b16 => vector .p66 0x0F387D [evex [.avx512bw] .w1 .fullMem] x  -- VPERMT2W
  | .vpermt2, .b32 => vector .p66 0x0F387E [evex32] x  -- VPERMT2D
  | .vpermt2, .b64 => vector .p66 0x0F387E [evex64] x  -- VPERMT2Q
  | .vpermt2, .single => vector .p66 0x0F387F [evex32] x  -- VPERMT2PS
  | .vpermt2, .double => vector .p66 0x0F387F [evex64] x  -- VPERMT2PD

def blend (x : List Operands) : Lane → List Form
  | .b16 => vector .p66 0x0F3A0E [sinceSse41] x  -- PBLENDW
  | .b32 => vector .p66 0x0F3A02 [vex [.avx2] .w0] x  -- VPBLENDD
  | .single => vector .p66 0x0F3A0C [sse [.sse41], vexAvx] x  -- BLENDPS
  | .double => vector .p66 0x0F3A0D [sse [.sse41], vexAvx] x  -- BLENDPD
  | _ => []

def vblendm (x : List Operands) : Lane → List Form
  | .b8 => vector .p66 0x0F3866 [evex [.avx512bw] .w0 .fullMem] x  -- VPBLENDMB
  | .b16 => vector .p66 0x0F3866 [evex [.avx512bw] .w1 .fullMem] x  -- VPBLENDMW
  | .b32 => vector .p66 0x0F3864 [evex32] x  -- VPBLENDMD
  | .b64 => vector .p66 0x0F3864 [evex64] x  -- VPBLENDMQ
  | .single => vector .p66 0x0F3865 [evex32] x  -- VBLENDMPS
  | .double => vector .p66 0x0F3865 [evex64] x  -- VBLENDMPD

def vbroadcast (x : List Operands) : Lane → List Form
  | .b8 =>  -- VPBROADCASTB
    vector .p66 0x0F3878 [vex [.avx2] .w0, evex [.avx512bw] .w0 (.bytes 1)] x
  | .b16 =>  -- VPBROADCASTW
    vector .p66 0x0F3879 [vex [.avx2] .w0, evex [.avx512bw] .w0 (.bytes 2)] x
  | .b32 => vector .p66 0x0F3858 [vex [.avx2] .w0, evex [] .w0 (.bytes 4)] x  -- VPBROADCASTD
  | .b64 => vector .p66 0x0F3859 [vex [.avx2] .w0, evex [] .w1 (.bytes 8)] x  -- VPBROADCASTQ
  | .single =>  -- VBROADCASTSS
    vectorIf [.memory] .p66 0x0F3818 [vex [.avx] .w0] x ++
    vectorIf [.register] .p66 0x0F3818 [vex [.avx2] .w0] x ++
    vector .p66 0x0F3818 [evex [] .w0 (.bytes 4)] x
  | .double =>  -- VBROADCASTSD
    vectorIf [.memory] .p66 0x0F3819 [vex256 [.avx] .w0] x ++
    vectorIf [.register] .p66 0x0F3819 [vex256 [.avx2] .w0] x ++
    vector .p66 0x0F3819 [evex256Up [] .w1 (.bytes 8)] x

def vpbroadcastGpr (x : List Operands) : Size → List Form
  | .b8 => vector .p66 0x0F387A [evex [.avx512bw] .w0 .unscaled] x  -- VPBROADCASTB
  | .b16 => vector .p66 0x0F387B [evex [.avx512bw] .w0 .unscaled] x  -- VPBROADCASTW
  | .b32 => vector .p66 0x0F387C [evex [] .size32 .unscaled] x  -- VPBROADCASTD
  | .b64 => vector .p66 0x0F387C [evex [] .size64 .unscaled] x  -- VPBROADCASTQ

def vbroadcastBlock (x : List Operands) : Lane32Up → VexLength → List Form
  | .b32, .v128 => vector .p66 0x0F385A [evex256Up [] .w0 (.bytes 16)] x  -- VBROADCASTI32X4
  | .b32, .v256 => vector .p66 0x0F385B [evex512 [.avx512dq] .w0 (.bytes 32)] x  -- VBROADCASTI32X8
  | .b64, .v128 =>  -- VBROADCASTI128 VBROADCASTI64X2
    vector .p66 0x0F385A [vex256 [.avx2] .w0, evex256Up [.avx512dq] .w1 (.bytes 16)] x
  | .b64, .v256 => vector .p66 0x0F385B [evex512 [] .w1 (.bytes 32)] x  -- VBROADCASTI64X4
  | .single, .v128 => vector .p66 0x0F381A [evex256Up [] .w0 (.bytes 16)] x  -- VBROADCASTF32X4
  | .single, .v256 =>  -- VBROADCASTF32X8
    vector .p66 0x0F381B [evex512 [.avx512dq] .w0 (.bytes 32)] x
  | .double, .v128 =>  -- VBROADCASTF128 VBROADCASTF64X2
    vector .p66 0x0F381A [vex256 [.avx] .w0, evex256Up [.avx512dq] .w1 (.bytes 16)] x
  | .double, .v256 => vector .p66 0x0F381B [evex512 [] .w1 (.bytes 32)] x  -- VBROADCASTF64X4

def vcompress (x : List Operands) : Lane → List Form
  | .b8 => vector .p66 0x0F3863 [evex [.avx512vbmi2] .w0 (.bytes 1)] x  -- VPCOMPRESSB
  | .b16 => vector .p66 0x0F3863 [evex [.avx512vbmi2] .w1 (.bytes 2)] x  -- VPCOMPRESSW
  | .b32 => vector .p66 0x0F388B [evex [] .w0 (.bytes 4)] x  -- VPCOMPRESSD
  | .b64 => vector .p66 0x0F388B [evex [] .w1 (.bytes 8)] x  -- VPCOMPRESSQ
  | .single => vector .p66 0x0F388A [evex [] .w0 (.bytes 4)] x  -- VCOMPRESSPS
  | .double => vector .p66 0x0F388A [evex [] .w1 (.bytes 8)] x  -- VCOMPRESSPD

def vexpand (x : List Operands) : Lane → List Form
  | .b8 => vector .p66 0x0F3862 [evex [.avx512vbmi2] .w0 (.bytes 1)] x  -- VPEXPANDB
  | .b16 => vector .p66 0x0F3862 [evex [.avx512vbmi2] .w1 (.bytes 2)] x  -- VPEXPANDW
  | .b32 => vector .p66 0x0F3889 [evex [] .w0 (.bytes 4)] x  -- VPEXPANDD
  | .b64 => vector .p66 0x0F3889 [evex [] .w1 (.bytes 8)] x  -- VPEXPANDQ
  | .single => vector .p66 0x0F3888 [evex [] .w0 (.bytes 4)] x  -- VEXPANDPS
  | .double => vector .p66 0x0F3888 [evex [] .w1 (.bytes 8)] x  -- VEXPANDPD

def simdShuffleForms : SimdShuffle → List Form
  | .pack sign sz x => pack [orMmx (packed vecSource) x] sign sz
  | .unpck half lane (.vec x) =>
    punpck [orMmx (packed vecSource) (.vec x)] half lane ++ unpck [packed vecSource x] half lane
  | .unpck half lane x => punpck [orMmx (packed vecSource) x] half lane
  | .shuffle o x control => shuffle [orMmx (unary vecSource) x, imm8 control] o
  | .shufp .b32 x control =>  -- SHUFPS
    vector .np 0x0FC6 [sse [.sse], vexAvx, evex32] [packed vecSource x, imm8 control]
  | .shufp .b64 x control =>  -- SHUFPD
    vector .p66 0x0FC6 [sse [.sse2], vexAvx, evex64] [packed vecSource x, imm8 control]
  | .vshuf lane x control => vshuf [packed vecSource x, imm8 control] lane
  | .vperm2 .int dst left right control =>  -- VPERM2I128
    vector .p66 0x0F3A46 [vex256 [.avx2] .w0] [vecReg dst, vvvvVec left, vecMem right, imm8 control]
  | .vperm2 .float dst left right control =>  -- VPERM2F128
    vector .p66 0x0F3A06 [vex256 [.avx] .w0] [vecReg dst, vvvvVec left, vecMem right, imm8 control]
  | .pshufb x => vector .p66 0x0F3800 [sinceSsse3, evexBw] [orMmx (packed vecMem) x]
  | .vpermil .b32 x =>  -- VPERMILPS
    vector .p66 0x0F380C [vex [.avx] .w0, evex32] [packed vecSource x]
  | .vpermil .b64 x =>  -- VPERMILPD
    vector .p66 0x0F380D [vex [.avx] .w0, evex64] [packed vecSource x]
  | .vperm o lane x => vperm [packed vecSource x] o lane
  | .vpmultishiftqb x =>
    vector .p66 0x0F3883 [evex [.avx512vbmi] .w1 (.full 8)] [packed vecSource x]
  | .vpshufbitqmb x =>
    vector .p66 0x0F388F [evex [.avx512bitalg] .w0 .fullMem] [maskOperands vecMem x]
  | .palignr x count =>
    vector .p66 0x0F3A0F [sinceSsse3, evexBw] [orMmx (packed vecMem) x, imm8 count]
  | .valign .b32 x count =>  -- VALIGND
    vector .p66 0x0F3A03 [evex32] [packed vecSource x, imm8 count]
  | .valign .b64 x count =>  -- VALIGNQ
    vector .p66 0x0F3A03 [evex64] [packed vecSource x, imm8 count]
  | .shiftBytes .left x count =>  -- PSLLDQ
    vectorIf [.digit 7] .p66 0x0F73 [sse [.sse2], vexInt .wig, evexBw]
      [shiftedUnmasked x, imm8 count]
  | .shiftBytes .right x count =>  -- PSRLDQ
    vectorIf [.digit 3] .p66 0x0F73 [sse [.sse2], vexInt .wig, evexBw]
      [shiftedUnmasked x, imm8 count]
  | .blend lane x control => blend [packed invalid x, imm8 control] lane
  | .blendv lane (.legacy dst right) => blendv [vecReg dst, vecMem right] lane
  | .blendv lane (.vex l dst left right selector) =>
    vblendv [vexLength l, vecReg dst, vvvvVec left, vecMem right, is4 selector] lane
  | .vblendm lane x => vblendm [packed vecSource x] lane
  | .vbroadcast lane x => vbroadcast [unary vecMem x] lane
  | .vpbroadcastGpr lane l k dst src =>
    vpbroadcastGpr [length l, masking k, vecReg dst, vectorGpr src] lane
  | .vbroadcast32x2 .int l k dst src =>  -- VBROADCASTI32X2
    vector .p66 0x0F3859 [evex [.avx512dq] .w0 (.bytes 8)]
      [length l, masking k, vecReg dst, vecMem src]
  | .vbroadcast32x2 .float l k dst src =>  -- VBROADCASTF32X2
    vector .p66 0x0F3819 [evex256Up [.avx512dq] .w0 (.bytes 8)]
      [length l, masking k, vecReg dst, vecMem src]
  | .vbroadcastBlock lane block f dst src =>
    vbroadcastBlock [form masking f, vecReg dst, mem src] lane block
  | .vcompress lane x => vcompress [vecDest x] lane
  | .vexpand lane l k dst src => vexpand [length l, masking k, vecReg dst, vecMem src] lane

end X86.Encode
