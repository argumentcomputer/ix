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

/-! Forms of integer arithmetic and logic on lanes.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def packedBinary (x : List Operands) : PackedOp → Size → List Form
  | .padd, .b8 => vector .p66 0x0FFC [sinceMmx, evexBw] x  -- PADDB
  | .padd, .b16 => vector .p66 0x0FFD [sinceMmx, evexBw] x  -- PADDW
  | .padd, .b32 => vector .p66 0x0FFE [sinceMmx, evex32] x  -- PADDD
  | .padd, .b64 => vector .p66 0x0FD4 [sinceSse2, evex64] x  -- PADDQ
  | .psub, .b8 => vector .p66 0x0FF8 [sinceMmx, evexBw] x  -- PSUBB
  | .psub, .b16 => vector .p66 0x0FF9 [sinceMmx, evexBw] x  -- PSUBW
  | .psub, .b32 => vector .p66 0x0FFA [sinceMmx, evex32] x  -- PSUBD
  | .psub, .b64 => vector .p66 0x0FFB [sinceSse2, evex64] x  -- PSUBQ
  | .pand, .b32 => vector .p66 0x0FDB [evex32] x  -- VPANDD
  | .pand, .b64 => vector .p66 0x0FDB [sinceMmx, evex64] x  -- PAND VPANDQ
  | .pandn, .b32 => vector .p66 0x0FDF [evex32] x  -- VPANDND
  | .pandn, .b64 => vector .p66 0x0FDF [sinceMmx, evex64] x  -- PANDN VPANDNQ
  | .por, .b32 => vector .p66 0x0FEB [evex32] x  -- VPORD
  | .por, .b64 => vector .p66 0x0FEB [sinceMmx, evex64] x  -- POR VPORQ
  | .pxor, .b32 => vector .p66 0x0FEF [evex32] x  -- VPXORD
  | .pxor, .b64 => vector .p66 0x0FEF [sinceMmx, evex64] x  -- PXOR VPXORQ
  | .pmull, .b16 => vector .p66 0x0FD5 [sinceMmx, evexBw] x  -- PMULLW
  | .pmull, .b32 => vector .p66 0x0F3840 [sinceSse41, evex32] x  -- PMULLD
  | .pmull, .b64 => vector .p66 0x0F3840 [evex [.avx512dq] .w1 (.full 8)] x  -- VPMULLQ
  | .pavg, .b8 => vector .p66 0x0FE0 [sinceSse1, evexBw] x  -- PAVGB
  | .pavg, .b16 => vector .p66 0x0FE3 [sinceSse1, evexBw] x  -- PAVGW
  | .padds .unsigned, .b8 => vector .p66 0x0FDC [sinceMmx, evexBw] x  -- PADDUSB
  | .padds .unsigned, .b16 => vector .p66 0x0FDD [sinceMmx, evexBw] x  -- PADDUSW
  | .padds .signed, .b8 => vector .p66 0x0FEC [sinceMmx, evexBw] x  -- PADDSB
  | .padds .signed, .b16 => vector .p66 0x0FED [sinceMmx, evexBw] x  -- PADDSW
  | .psubs .unsigned, .b8 => vector .p66 0x0FD8 [sinceMmx, evexBw] x  -- PSUBUSB
  | .psubs .unsigned, .b16 => vector .p66 0x0FD9 [sinceMmx, evexBw] x  -- PSUBUSW
  | .psubs .signed, .b8 => vector .p66 0x0FE8 [sinceMmx, evexBw] x  -- PSUBSB
  | .psubs .signed, .b16 => vector .p66 0x0FE9 [sinceMmx, evexBw] x  -- PSUBSW
  | .pmin .unsigned, .b8 => vector .p66 0x0FDA [sinceSse1, evexBw] x  -- PMINUB
  | .pmin .unsigned, .b16 => vector .p66 0x0F383A [sinceSse41, evexBw] x  -- PMINUW
  | .pmin .unsigned, .b32 => vector .p66 0x0F383B [sinceSse41, evex32] x  -- PMINUD
  | .pmin .unsigned, .b64 => vector .p66 0x0F383B [evex64] x  -- VPMINUQ
  | .pmin .signed, .b8 => vector .p66 0x0F3838 [sinceSse41, evexBw] x  -- PMINSB
  | .pmin .signed, .b16 => vector .p66 0x0FEA [sinceSse1, evexBw] x  -- PMINSW
  | .pmin .signed, .b32 => vector .p66 0x0F3839 [sinceSse41, evex32] x  -- PMINSD
  | .pmin .signed, .b64 => vector .p66 0x0F3839 [evex64] x  -- VPMINSQ
  | .pmax .unsigned, .b8 => vector .p66 0x0FDE [sinceSse1, evexBw] x  -- PMAXUB
  | .pmax .unsigned, .b16 => vector .p66 0x0F383E [sinceSse41, evexBw] x  -- PMAXUW
  | .pmax .unsigned, .b32 => vector .p66 0x0F383F [sinceSse41, evex32] x  -- PMAXUD
  | .pmax .unsigned, .b64 => vector .p66 0x0F383F [evex64] x  -- VPMAXUQ
  | .pmax .signed, .b8 => vector .p66 0x0F383C [sinceSse41, evexBw] x  -- PMAXSB
  | .pmax .signed, .b16 => vector .p66 0x0FEE [sinceSse1, evexBw] x  -- PMAXSW
  | .pmax .signed, .b32 => vector .p66 0x0F383D [sinceSse41, evex32] x  -- PMAXSD
  | .pmax .signed, .b64 => vector .p66 0x0F383D [evex64] x  -- VPMAXSQ
  | .pmulh .unsigned, .b16 => vector .p66 0x0FE4 [sinceSse1, evexBw] x  -- PMULHUW
  | .pmulh .signed, .b16 => vector .p66 0x0FE5 [sinceMmx, evexBw] x  -- PMULHW
  | .pmulhrs, .b16 => vector .p66 0x0F380B [sinceSsse3, evexBw] x  -- PMULHRSW
  | .pmuldq .unsigned, .b64 => vector .p66 0x0FF4 [sinceSse2, evex64] x  -- PMULUDQ
  | .pmuldq .signed, .b64 => vector .p66 0x0F3828 [sinceSse41, evex64] x
  | .psign, .b8 => vector .p66 0x0F3808 [sinceSsse3] x  -- PSIGNB
  | .psign, .b16 => vector .p66 0x0F3809 [sinceSsse3] x  -- PSIGNW
  | .psign, .b32 => vector .p66 0x0F380A [sinceSsse3] x  -- PSIGND
  | .shiftv .shl, .b16 => vector .p66 0x0F3812 [evex [.avx512bw] .w1 .fullMem] x  -- VPSLLVW
  | .shiftv .shl, .b32 => vector .p66 0x0F3847 [vex [.avx2] .w0, evex32] x  -- VPSLLVD
  | .shiftv .shl, .b64 => vector .p66 0x0F3847 [vex [.avx2] .w1, evex64] x  -- VPSLLVQ
  | .shiftv .shr, .b16 => vector .p66 0x0F3810 [evex [.avx512bw] .w1 .fullMem] x  -- VPSRLVW
  | .shiftv .shr, .b32 => vector .p66 0x0F3845 [vex [.avx2] .w0, evex32] x  -- VPSRLVD
  | .shiftv .shr, .b64 => vector .p66 0x0F3845 [vex [.avx2] .w1, evex64] x  -- VPSRLVQ
  | .shiftv .sar, .b16 => vector .p66 0x0F3811 [evex [.avx512bw] .w1 .fullMem] x  -- VPSRAVW
  | .shiftv .sar, .b32 => vector .p66 0x0F3846 [vex [.avx2] .w0, evex32] x  -- VPSRAVD
  | .shiftv .sar, .b64 => vector .p66 0x0F3846 [evex64] x  -- VPSRAVQ
  | .shiftv .rol, .b32 => vector .p66 0x0F3815 [evex32] x  -- VPROLVD
  | .shiftv .rol, .b64 => vector .p66 0x0F3815 [evex64] x  -- VPROLVQ
  | .shiftv .ror, .b32 => vector .p66 0x0F3814 [evex32] x  -- VPRORVD
  | .shiftv .ror, .b64 => vector .p66 0x0F3814 [evex64] x  -- VPRORVQ
  | _, _ => []

def logicCode : LogicOp → Nat
  | .and => 0x0F54  -- ANDPS ANDPD
  | .andn => 0x0F55  -- ANDNPS ANDNPD
  | .or => 0x0F56  -- ORPS ORPD
  | .xor => 0x0F57  -- XORPS XORPD

def packedUnary (x : List Operands) : PackedUnaryOp → Size → List Form
  | .pabs, .b8 => vector .p66 0x0F381C [sinceSsse3, evexBw] x  -- PABSB
  | .pabs, .b16 => vector .p66 0x0F381D [sinceSsse3, evexBw] x  -- PABSW
  | .pabs, .b32 => vector .p66 0x0F381E [sinceSsse3, evex32] x  -- PABSD
  | .pabs, .b64 => vector .p66 0x0F381F [evex64] x  -- VPABSQ
  | .vplzcnt, .b32 => vector .p66 0x0F3844 [evex [.avx512cd] .w0 (.full 4)] x  -- VPLZCNTD
  | .vplzcnt, .b64 => vector .p66 0x0F3844 [evex [.avx512cd] .w1 (.full 8)] x  -- VPLZCNTQ
  | .vpopcnt, .b8 => vector .p66 0x0F3854 [evex [.avx512bitalg] .w0 .fullMem] x  -- VPOPCNTB
  | .vpopcnt, .b16 => vector .p66 0x0F3854 [evex [.avx512bitalg] .w1 .fullMem] x  -- VPOPCNTW
  | .vpopcnt, .b32 => vector .p66 0x0F3855 [evex [.avx512vpopcntdq] .w0 (.full 4)] x  -- VPOPCNTD
  | .vpopcnt, .b64 => vector .p66 0x0F3855 [evex [.avx512vpopcntdq] .w1 (.full 8)] x  -- VPOPCNTQ
  | _, _ => []

def pairwise (x : List Operands) : PairwiseOp → List Form
  | .phaddw => vector .p66 0x0F3801 [sinceSsse3] x
  | .phaddd => vector .p66 0x0F3802 [sinceSsse3] x
  | .phaddsw => vector .p66 0x0F3803 [sinceSsse3] x
  | .phsubw => vector .p66 0x0F3805 [sinceSsse3] x
  | .phsubd => vector .p66 0x0F3806 [sinceSsse3] x
  | .phsubsw => vector .p66 0x0F3807 [sinceSsse3] x

def laneShift (x : List Operands) : PlainShift → Size16Up → List Form
  | .shl, .b16 => vector .p66 0x0FF1 [sinceMmx, evex [.avx512bw] .wig (.bytes 16)] x  -- PSLLW
  | .shl, .b32 => vector .p66 0x0FF2 [sinceMmx, evex [] .w0 (.bytes 16)] x  -- PSLLD
  | .shl, .b64 => vector .p66 0x0FF3 [sinceMmx, evex [] .w1 (.bytes 16)] x  -- PSLLQ
  | .shr, .b16 => vector .p66 0x0FD1 [sinceMmx, evex [.avx512bw] .wig (.bytes 16)] x  -- PSRLW
  | .shr, .b32 => vector .p66 0x0FD2 [sinceMmx, evex [] .w0 (.bytes 16)] x  -- PSRLD
  | .shr, .b64 => vector .p66 0x0FD3 [sinceMmx, evex [] .w1 (.bytes 16)] x  -- PSRLQ
  | .sar, .b16 => vector .p66 0x0FE1 [sinceMmx, evex [.avx512bw] .wig (.bytes 16)] x  -- PSRAW
  | .sar, .b32 => vector .p66 0x0FE2 [sinceMmx, evex [] .w0 (.bytes 16)] x  -- PSRAD
  | .sar, .b64 => vector .p66 0x0FE2 [evex [] .w1 (.bytes 16)] x  -- VPSRAQ

def laneShiftImm (x : List Operands) : ShiftOp → Size16Up → List Form
  | .shl, .b16 => vectorIf [.digit 6] .p66 0x0F71 [sinceMmx, evexBw] x  -- PSLLW
  | .shl, .b32 => vectorIf [.digit 6] .p66 0x0F72 [sinceMmx, evex32] x  -- PSLLD
  | .shl, .b64 => vectorIf [.digit 6] .p66 0x0F73 [sinceMmx, evex64] x  -- PSLLQ
  | .shr, .b16 => vectorIf [.digit 2] .p66 0x0F71 [sinceMmx, evexBw] x  -- PSRLW
  | .shr, .b32 => vectorIf [.digit 2] .p66 0x0F72 [sinceMmx, evex32] x  -- PSRLD
  | .shr, .b64 => vectorIf [.digit 2] .p66 0x0F73 [sinceMmx, evex64] x  -- PSRLQ
  | .sar, .b16 => vectorIf [.digit 4] .p66 0x0F71 [sinceMmx, evexBw] x  -- PSRAW
  | .sar, .b32 => vectorIf [.digit 4] .p66 0x0F72 [sinceMmx, evex32] x  -- PSRAD
  | .sar, .b64 => vectorIf [.digit 4] .p66 0x0F72 [evex64] x  -- VPSRAQ
  | .rol, .b32 => vectorIf [.digit 1] .p66 0x0F72 [evex32] x  -- VPROLD
  | .rol, .b64 => vectorIf [.digit 1] .p66 0x0F72 [evex64] x  -- VPROLQ
  | .ror, .b32 => vectorIf [.digit 0] .p66 0x0F72 [evex32] x  -- VPRORD
  | .ror, .b64 => vectorIf [.digit 0] .p66 0x0F72 [evex64] x  -- VPRORQ
  | _, _ => []

def laneDoubleShift (x : List Operands) : Direction → Size16Up → List Form
  | .left, .b16 => vector .p66 0x0F3870 [evex [.avx512vbmi2] .w1 .fullMem] x  -- VPSHLDVW
  | .left, .b32 => vector .p66 0x0F3871 [evex [.avx512vbmi2] .w0 (.full 4)] x  -- VPSHLDVD
  | .left, .b64 => vector .p66 0x0F3871 [evex [.avx512vbmi2] .w1 (.full 8)] x  -- VPSHLDVQ
  | .right, .b16 => vector .p66 0x0F3872 [evex [.avx512vbmi2] .w1 .fullMem] x  -- VPSHRDVW
  | .right, .b32 => vector .p66 0x0F3873 [evex [.avx512vbmi2] .w0 (.full 4)] x  -- VPSHRDVD
  | .right, .b64 => vector .p66 0x0F3873 [evex [.avx512vbmi2] .w1 (.full 8)] x  -- VPSHRDVQ

def laneDoubleShiftImm (x : List Operands) : Direction → Size16Up → List Form
  | .left, .b16 => vector .p66 0x0F3A70 [evex [.avx512vbmi2] .w1 .fullMem] x  -- VPSHLDW
  | .left, .b32 => vector .p66 0x0F3A71 [evex [.avx512vbmi2] .w0 (.full 4)] x  -- VPSHLDD
  | .left, .b64 => vector .p66 0x0F3A71 [evex [.avx512vbmi2] .w1 (.full 8)] x  -- VPSHLDQ
  | .right, .b16 => vector .p66 0x0F3A72 [evex [.avx512vbmi2] .w1 .fullMem] x  -- VPSHRDW
  | .right, .b32 => vector .p66 0x0F3A73 [evex [.avx512vbmi2] .w0 (.full 4)] x  -- VPSHRDD
  | .right, .b64 => vector .p66 0x0F3A73 [evex [.avx512vbmi2] .w1 (.full 8)] x  -- VPSHRDQ

def slidingSum (x : List Operands) : SlidingSumOp → List Form
  | .mpsadbw =>
    vector .p66 0x0F3A42 [sinceSse41] x ++  -- MPSADBW
    vector .pF3 0x0F3A42 [evexWhen .avx10v2 .w0 .fullMem] x  -- VMPSADBW
  | .vdbpsadbw => vector .p66 0x0F3A42 [evex [.avx512bw] .w0 .fullMem] x  -- VDBPSADBW

def vnni : List Encodings := [vex [.avxVnni] .w0, evex [.avx512vnni] .w0 (.full 4)]
def vnniInt8 : List Encodings := [vex [.avxVnniInt8] .w0, evexWhen .avx10Aux .w0 (.full 4)]
def vnniInt16 : List Encodings := [vex [.avxVnniInt16] .w0, evexWhen .avx10Aux .w0 (.full 4)]

def vpdp (x : List Operands) : Size16Down → Sign → Sign → Overflow → List Form
  | .b8, .unsigned, .unsigned, .wrap => vector .np 0x0F3850 vnniInt8 x  -- VPDPBUUD
  | .b8, .unsigned, .unsigned, .saturate => vector .np 0x0F3851 vnniInt8 x  -- VPDPBUUDS
  | .b8, .unsigned, .signed, .wrap => vector .p66 0x0F3850 vnni x  -- VPDPBUSD
  | .b8, .unsigned, .signed, .saturate => vector .p66 0x0F3851 vnni x  -- VPDPBUSDS
  | .b8, .signed, .unsigned, .wrap => vector .pF3 0x0F3850 vnniInt8 x  -- VPDPBSUD
  | .b8, .signed, .unsigned, .saturate => vector .pF3 0x0F3851 vnniInt8 x  -- VPDPBSUDS
  | .b8, .signed, .signed, .wrap => vector .pF2 0x0F3850 vnniInt8 x  -- VPDPBSSD
  | .b8, .signed, .signed, .saturate => vector .pF2 0x0F3851 vnniInt8 x  -- VPDPBSSDS
  | .b16, .unsigned, .unsigned, .wrap => vector .np 0x0F38D2 vnniInt16 x  -- VPDPWUUD
  | .b16, .unsigned, .unsigned, .saturate => vector .np 0x0F38D3 vnniInt16 x  -- VPDPWUUDS
  | .b16, .unsigned, .signed, .wrap => vector .p66 0x0F38D2 vnniInt16 x  -- VPDPWUSD
  | .b16, .unsigned, .signed, .saturate => vector .p66 0x0F38D3 vnniInt16 x  -- VPDPWUSDS
  | .b16, .signed, .unsigned, .wrap => vector .pF3 0x0F38D2 vnniInt16 x  -- VPDPWSUD
  | .b16, .signed, .unsigned, .saturate => vector .pF3 0x0F38D3 vnniInt16 x  -- VPDPWSUDS
  | .b16, .signed, .signed, .wrap => vector .p66 0x0F3852 vnni x  -- VPDPWSSD
  | .b16, .signed, .signed, .saturate => vector .p66 0x0F3853 vnni x  -- VPDPWSSDS

def simdIntForms : SimdInt → List Form
  | .binary o lane x => packedBinary [orMmx (packed vecSource) x] o lane
  | .floatLogic o .single x =>
    vector .np (logicCode o) [sse [.sse], vexAvx, evex [.avx512dq] .w0 (.full 4)]
      [packed vecSource x]
  | .floatLogic o .double x =>
    vector .p66 (logicCode o) [sse [.sse2], vexAvx, evex [.avx512dq] .w1 (.full 8)]
      [packed vecSource x]
  | .unary .vbitrev .b8 (.vec x) =>  -- VBITREVB
    vector .np 0x0681 [evex [.avx512Bmm] .w0 .fullMem] [unary vecSource x]
  | .unary o lane x => packedUnary [orMmx (unary vecSource) x] o lane
  | .horizontal o x => pairwise [orMmx (packed invalid) x] o
  | .shift o lane x => laneShift [orMmx (packed vecMem) x] o lane
  | .shiftImm o lane x count => laneShiftImm [shifted x, imm8 count] o lane
  | .doubleShift o lane x => laneDoubleShift [packed vecSource x] o lane
  | .doubleShiftImm o lane x count => laneDoubleShiftImm [packed vecSource x, imm8 count] o lane
  | .pmadd .pmaddwd x => vector .p66 0x0FF5 [sinceMmx, evexBw] [orMmx (packed vecMem) x]
  | .pmadd .pmaddubsw x => vector .p66 0x0F3804 [sinceSsse3, evexBw] [orMmx (packed vecMem) x]
  | .psadbw x => vector .p66 0x0FF6 [sinceSse1, evexBw] [orMmx unmasked x]
  | .slidingSum o x control => slidingSum [packed vecMem x, imm8 control] o
  | .vpdp element left right overflow x => vpdp [packed vecSource x] element left right overflow
  | .vpmadd52 .low x =>  -- VPMADD52LUQ
    vector .p66 0x0F38B4 [vex [.avxIfma] .w1, evex [.avx512ifma] .w1 (.full 8)] [packed vecSource x]
  | .vpmadd52 .high x =>  -- VPMADD52HUQ
    vector .p66 0x0F38B5 [vex [.avxIfma] .w1, evex [.avx512ifma] .w1 (.full 8)] [packed vecSource x]
  | .vbmac .or x =>  -- VBMACOR16X16X16
    vector .np 0x0680 [evex256Up [.avx512Bmm] .w0 .fullMem] [unmasked x]
  | .vbmac .xor x =>  -- VBMACXOR16X16X16
    vector .np 0x0680 [evex256Up [.avx512Bmm] .w1 .fullMem] [unmasked x]
  | .vpternlog .b32 x table =>  -- VPTERNLOGD
    vector .p66 0x0F3A25 [evex32] [packed vecSource x, imm8 table]
  | .vpternlog .b64 x table =>  -- VPTERNLOGQ
    vector .p66 0x0F3A25 [evex64] [packed vecSource x, imm8 table]
  | .phminposuw e dst src =>
    vector .p66 0x0F3841 [sse [.sse41], vexAvx128] [encoding e, vecReg dst, vecMem src]

end X86.Encode
