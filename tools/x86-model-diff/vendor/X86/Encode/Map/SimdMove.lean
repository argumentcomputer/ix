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

/-! Forms of vector moves.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def wholeVector (legacy : Feature) (w : WBit) : List Encodings :=
  [sse [legacy], vexAvx, evex [] w .fullMem]

/-- A 128-bit instruction whose memory operand has `bytes` bytes. `wide` and `w` are for EVEX
only. -/
def only128 (legacy : Feature) (wide : List Feature) (w : WBit) (bytes : Nat) : List Encodings :=
  [sse [legacy], vexAvx128, evex128 wide w (.bytes bytes)]

def since10v2 (bytes : Nat) : List Encodings :=
  [Decode.needing .avx10v2 (evex128 [] .w0 (.bytes bytes))]

def vecLoad (x : List Operands) : Alignment → Lane → List Form
  | .unaligned, .b8 => vector .pF2 0x0F6F [evex [.avx512bw] .w0 .fullMem] x  -- VMOVDQU8
  | .unaligned, .b16 => vector .pF2 0x0F6F [evex [.avx512bw] .w1 .fullMem] x  -- VMOVDQU16
  | .unaligned, .b32 => vector .pF3 0x0F6F [evex [] .w0 .fullMem] x  -- VMOVDQU32
  | .unaligned, .b64 => vector .pF3 0x0F6F (wholeVector .sse2 .w1) x  -- MOVDQU VMOVDQU64
  | .unaligned, .single => vector .np 0x0F10 (wholeVector .sse .w0) x  -- MOVUPS
  | .unaligned, .double => vector .p66 0x0F10 (wholeVector .sse2 .w1) x  -- MOVUPD
  | .aligned, .b32 => vector .p66 0x0F6F [evex [] .w0 .fullMem] x  -- VMOVDQA32
  | .aligned, .b64 => vector .p66 0x0F6F (wholeVector .sse2 .w1) x  -- MOVDQA VMOVDQA64
  | .aligned, .single => vector .np 0x0F28 (wholeVector .sse .w0) x  -- MOVAPS
  | .aligned, .double => vector .p66 0x0F28 (wholeVector .sse2 .w1) x  -- MOVAPD
  | _, _ => []

def vecStore (c : When) (x : List Operands) : Alignment → Lane → List Form
  | .unaligned, .b8 => vectorIf [c] .pF2 0x0F7F [evex [.avx512bw] .w0 .fullMem] x  -- VMOVDQU8
  | .unaligned, .b16 => vectorIf [c] .pF2 0x0F7F [evex [.avx512bw] .w1 .fullMem] x  -- VMOVDQU16
  | .unaligned, .b32 => vectorIf [c] .pF3 0x0F7F [evex [] .w0 .fullMem] x  -- VMOVDQU32
  | .unaligned, .b64 => vectorIf [c] .pF3 0x0F7F (wholeVector .sse2 .w1) x  -- MOVDQU VMOVDQU64
  | .unaligned, .single => vectorIf [c] .np 0x0F11 (wholeVector .sse .w0) x  -- MOVUPS
  | .unaligned, .double => vectorIf [c] .p66 0x0F11 (wholeVector .sse2 .w1) x  -- MOVUPD
  | .aligned, .b32 => vectorIf [c] .p66 0x0F7F [evex [] .w0 .fullMem] x  -- VMOVDQA32
  | .aligned, .b64 => vectorIf [c] .p66 0x0F7F (wholeVector .sse2 .w1) x  -- MOVDQA VMOVDQA64
  | .aligned, .single => vectorIf [c] .np 0x0F29 (wholeVector .sse .w0) x  -- MOVAPS
  | .aligned, .double => vectorIf [c] .p66 0x0F29 (wholeVector .sse2 .w1) x  -- MOVAPD
  | _, _ => []

def vmovrs (x : List Operands) : Size → List Form
  | .b8 => vectorIf [.only64] .pF2 0x056F [evex [.avx10, .movrs] .w0 .fullMem] x  -- VMOVRSB
  | .b16 => vectorIf [.only64] .pF2 0x056F [evex [.avx10, .movrs] .w1 .fullMem] x  -- VMOVRSW
  | .b32 => vectorIf [.only64] .pF3 0x056F [evex [.avx10, .movrs] .w0 .fullMem] x  -- VMOVRSD
  | .b64 => vectorIf [.only64] .pF3 0x056F [evex [.avx10, .movrs] .w1 .fullMem] x  -- VMOVRSQ

def fromInt (x : List Operands) : Size16Up → List Form
  | .b16 => vector .p66 0x056E [evex128 [.avx512fp16] .wig (.bytes 2)] x  -- VMOVW
  | .b32 => vectorIf [.w .size32] .p66 0x0F6E (only128 .sse2 [] .wig 4) x  -- MOVD
  | .b64 => vectorIf [.w .size64] .p66 0x0F6E (only128 .sse2 [] .wig 8) x  -- MOVQ

def toInt (x : List Operands) : Size16Up → List Form
  | .b16 => vector .p66 0x057E [evex128 [.avx512fp16] .wig (.bytes 2)] x  -- VMOVW
  | .b32 => vectorIf [.w .size32] .p66 0x0F7E (only128 .sse2 [] .wig 4) x  -- MOVD
  | .b64 => vectorIf [.w .size64] .p66 0x0F7E (only128 .sse2 [] .wig 8) x  -- MOVQ

def lowestLoad (c : When) (x : List Operands) : Size16Up → List Form
  | .b16 => vectorIf [c] .pF3 0x056E (since10v2 2) x  -- VMOVW
  | .b32 => vectorIf [c] .pF3 0x0F7E (since10v2 4) x  -- VMOVD
  | .b64 => vectorIf [c] .pF3 0x0F7E (only128 .sse2 [] .w1 8) x  -- MOVQ

def lowestStore (c : When) (x : List Operands) : Size16Up → List Form
  | .b16 => vectorIf [c] .pF3 0x057E (since10v2 2) x  -- VMOVW
  | .b32 => vectorIf [c] .p66 0x0FD6 (since10v2 4) x  -- VMOVD
  | .b64 => vectorIf [c] .p66 0x0FD6 (only128 .sse2 [] .w1 8) x  -- MOVQ

/-- Loads have the last opcode byte 10 and stores 11. -/
def scalarMove (code : Nat) (c : When) (x : List Operands) : Size16Up → List Form
  | .b16 => vectorIf [c] .pF3 (0x0500 + code) [evexScalar16] x  -- VMOVSH
  | .b32 => vectorIf [c] .pF3 (0x0F00 + code) [sse [.sse], vexAvx, evexScalar32] x  -- MOVSS
  | .b64 => vectorIf [c] .pF2 (0x0F00 + code) [sse [.sse2], vexAvx, evexScalar64] x  -- MOVSD

def pextr (x : List Operands) : Size → List Form
  | .b8 => vector .p66 0x0F3A14 (only128 .sse41 [.avx512bw] .wig 1) x  -- PEXTRB
  | .b16 => vector .p66 0x0F3A15 (only128 .sse41 [.avx512bw] .wig 2) x  -- PEXTRW
  | .b32 => vectorIf [.w .size32] .p66 0x0F3A16 (only128 .sse41 [.avx512dq] .wig 4) x  -- PEXTRD
  | .b64 => vectorIf [.w .size64] .p66 0x0F3A16 (only128 .sse41 [.avx512dq] .wig 8) x  -- PEXTRQ

def pinsr (x : List Operands) : Size → List Form
  | .b8 => vector .p66 0x0F3A20 (only128 .sse41 [.avx512bw] .wig 1) x  -- PINSRB
  | .b16 => vector .p66 0x0FC4 (only128 .sse2 [.avx512bw] .wig 2) x  -- PINSRW
  | .b32 => vectorIf [.w .size32] .p66 0x0F3A22 (only128 .sse41 [.avx512dq] .wig 4) x  -- PINSRD
  | .b64 => vectorIf [.w .size64] .p66 0x0F3A22 (only128 .sse41 [.avx512dq] .wig 8) x  -- PINSRQ

def widen (x : List Operands) : Sign → Widths → List Form
  | .unsigned, .bw =>  -- PMOVZXBW
    vector .p66 0x0F3830 [sinceSse41, evex [.avx512bw] .wig .halfMem] x
  | .unsigned, .bd => vector .p66 0x0F3831 [sinceSse41, evex [] .wig .quarterMem] x  -- PMOVZXBD
  | .unsigned, .bq => vector .p66 0x0F3832 [sinceSse41, evex [] .wig .eighthMem] x  -- PMOVZXBQ
  | .unsigned, .wd => vector .p66 0x0F3833 [sinceSse41, evex [] .wig .halfMem] x  -- PMOVZXWD
  | .unsigned, .wq => vector .p66 0x0F3834 [sinceSse41, evex [] .wig .quarterMem] x  -- PMOVZXWQ
  | .unsigned, .dq => vector .p66 0x0F3835 [sinceSse41, evex [] .w0 .halfMem] x  -- PMOVZXDQ
  | .signed, .bw => vector .p66 0x0F3820 [sinceSse41, evex [.avx512bw] .wig .halfMem] x  -- PMOVSXBW
  | .signed, .bd => vector .p66 0x0F3821 [sinceSse41, evex [] .wig .quarterMem] x  -- PMOVSXBD
  | .signed, .bq => vector .p66 0x0F3822 [sinceSse41, evex [] .wig .eighthMem] x  -- PMOVSXBQ
  | .signed, .wd => vector .p66 0x0F3823 [sinceSse41, evex [] .wig .halfMem] x  -- PMOVSXWD
  | .signed, .wq => vector .p66 0x0F3824 [sinceSse41, evex [] .wig .quarterMem] x  -- PMOVSXWQ
  | .signed, .dq => vector .p66 0x0F3825 [sinceSse41, evex [] .w0 .halfMem] x  -- PMOVSXDQ

def narrow (x : List Operands) : Narrowing → Widths → List Form
  | .truncate, .bw => vector .pF3 0x0F3830 [evex [.avx512bw] .w0 .halfMem] x  -- VPMOVWB
  | .truncate, .bd => vector .pF3 0x0F3831 [evex [] .w0 .quarterMem] x  -- VPMOVDB
  | .truncate, .bq => vector .pF3 0x0F3832 [evex [] .w0 .eighthMem] x  -- VPMOVQB
  | .truncate, .wd => vector .pF3 0x0F3833 [evex [] .w0 .halfMem] x  -- VPMOVDW
  | .truncate, .wq => vector .pF3 0x0F3834 [evex [] .w0 .quarterMem] x  -- VPMOVQW
  | .truncate, .dq => vector .pF3 0x0F3835 [evex [] .w0 .halfMem] x  -- VPMOVQD
  | .saturate .unsigned, .bw => vector .pF3 0x0F3810 [evex [.avx512bw] .w0 .halfMem] x  -- VPMOVUSWB
  | .saturate .unsigned, .bd => vector .pF3 0x0F3811 [evex [] .w0 .quarterMem] x  -- VPMOVUSDB
  | .saturate .unsigned, .bq => vector .pF3 0x0F3812 [evex [] .w0 .eighthMem] x  -- VPMOVUSQB
  | .saturate .unsigned, .wd => vector .pF3 0x0F3813 [evex [] .w0 .halfMem] x  -- VPMOVUSDW
  | .saturate .unsigned, .wq => vector .pF3 0x0F3814 [evex [] .w0 .quarterMem] x  -- VPMOVUSQW
  | .saturate .unsigned, .dq => vector .pF3 0x0F3815 [evex [] .w0 .halfMem] x  -- VPMOVUSQD
  | .saturate .signed, .bw => vector .pF3 0x0F3820 [evex [.avx512bw] .w0 .halfMem] x  -- VPMOVSWB
  | .saturate .signed, .bd => vector .pF3 0x0F3821 [evex [] .w0 .quarterMem] x  -- VPMOVSDB
  | .saturate .signed, .bq => vector .pF3 0x0F3822 [evex [] .w0 .eighthMem] x  -- VPMOVSQB
  | .saturate .signed, .wd => vector .pF3 0x0F3823 [evex [] .w0 .halfMem] x  -- VPMOVSDW
  | .saturate .signed, .wq => vector .pF3 0x0F3824 [evex [] .w0 .quarterMem] x  -- VPMOVSQW
  | .saturate .signed, .dq => vector .pF3 0x0F3825 [evex [] .w0 .halfMem] x  -- VPMOVSQD

def vmaskmovLoad (x : List Operands) : Lane32Up → List Form
  | .b32 => vector .p66 0x0F388C [vex [.avx2] .w0] x  -- VPMASKMOVD
  | .b64 => vector .p66 0x0F388C [vex [.avx2] .w1] x  -- VPMASKMOVQ
  | .single => vector .p66 0x0F382C [vex [.avx] .w0] x  -- VMASKMOVPS
  | .double => vector .p66 0x0F382D [vex [.avx] .w0] x  -- VMASKMOVPD

def vmaskmovStore (x : List Operands) : Lane32Up → List Form
  | .b32 => vector .p66 0x0F388E [vex [.avx2] .w0] x  -- VPMASKMOVD
  | .b64 => vector .p66 0x0F388E [vex [.avx2] .w1] x  -- VPMASKMOVQ
  | .single => vector .p66 0x0F382E [vex [.avx] .w0] x  -- VMASKMOVPS
  | .double => vector .p66 0x0F382F [vex [.avx] .w0] x  -- VMASKMOVPD

def vgatherVex (x : List Operands) : Lane32Up → Size32Up → List Form
  | .b32, .b32 => vector .p66 0x0F3890 [vex [.avx2] .w0] x  -- VPGATHERDD
  | .b32, .b64 => vector .p66 0x0F3891 [vex [.avx2] .w0] x  -- VPGATHERQD
  | .b64, .b32 => vector .p66 0x0F3890 [vex [.avx2] .w1] x  -- VPGATHERDQ
  | .b64, .b64 => vector .p66 0x0F3891 [vex [.avx2] .w1] x  -- VPGATHERQQ
  | .single, .b32 => vector .p66 0x0F3892 [vex [.avx2] .w0] x  -- VGATHERDPS
  | .single, .b64 => vector .p66 0x0F3893 [vex [.avx2] .w0] x  -- VGATHERQPS
  | .double, .b32 => vector .p66 0x0F3892 [vex [.avx2] .w1] x  -- VGATHERDPD
  | .double, .b64 => vector .p66 0x0F3893 [vex [.avx2] .w1] x  -- VGATHERQPD

def vgather (x : List Operands) : Lane32Up → Size32Up → List Form
  | .b32, .b32 => vector .p66 0x0F3890 [evex [] .w0 (.bytes 4)] x  -- VPGATHERDD
  | .b32, .b64 => vector .p66 0x0F3891 [evex [] .w0 (.bytes 4)] x  -- VPGATHERQD
  | .b64, .b32 => vector .p66 0x0F3890 [evex [] .w1 (.bytes 8)] x  -- VPGATHERDQ
  | .b64, .b64 => vector .p66 0x0F3891 [evex [] .w1 (.bytes 8)] x  -- VPGATHERQQ
  | .single, .b32 => vector .p66 0x0F3892 [evex [] .w0 (.bytes 4)] x  -- VGATHERDPS
  | .single, .b64 => vector .p66 0x0F3893 [evex [] .w0 (.bytes 4)] x  -- VGATHERQPS
  | .double, .b32 => vector .p66 0x0F3892 [evex [] .w1 (.bytes 8)] x  -- VGATHERDPD
  | .double, .b64 => vector .p66 0x0F3893 [evex [] .w1 (.bytes 8)] x  -- VGATHERQPD

def vscatter (x : List Operands) : Lane32Up → Size32Up → List Form
  | .b32, .b32 => vector .p66 0x0F38A0 [evex [] .w0 (.bytes 4)] x  -- VPSCATTERDD
  | .b32, .b64 => vector .p66 0x0F38A1 [evex [] .w0 (.bytes 4)] x  -- VPSCATTERQD
  | .b64, .b32 => vector .p66 0x0F38A0 [evex [] .w1 (.bytes 8)] x  -- VPSCATTERDQ
  | .b64, .b64 => vector .p66 0x0F38A1 [evex [] .w1 (.bytes 8)] x  -- VPSCATTERQQ
  | .single, .b32 => vector .p66 0x0F38A2 [evex [] .w0 (.bytes 4)] x  -- VSCATTERDPS
  | .single, .b64 => vector .p66 0x0F38A3 [evex [] .w0 (.bytes 4)] x  -- VSCATTERQPS
  | .double, .b32 => vector .p66 0x0F38A2 [evex [] .w1 (.bytes 8)] x  -- VSCATTERDPD
  | .double, .b64 => vector .p66 0x0F38A3 [evex [] .w1 (.bytes 8)] x  -- VSCATTERQPD

def vinsert (x : List Operands) : Lane32Up → VexLength → List Form
  | .b32, .v128 => vector .p66 0x0F3A38 [evex256Up [] .w0 (.bytes 16)] x  -- VINSERTI32X4
  | .b32, .v256 => vector .p66 0x0F3A3A [evex512 [.avx512dq] .w0 (.bytes 32)] x  -- VINSERTI32X8
  | .b64, .v128 =>  -- VINSERTI128 VINSERTI64X2
    vector .p66 0x0F3A38 [vex256 [.avx2] .w0, evex256Up [.avx512dq] .w1 (.bytes 16)] x
  | .b64, .v256 => vector .p66 0x0F3A3A [evex512 [] .w1 (.bytes 32)] x  -- VINSERTI64X4
  | .single, .v128 => vector .p66 0x0F3A18 [evex256Up [] .w0 (.bytes 16)] x  -- VINSERTF32X4
  | .single, .v256 => vector .p66 0x0F3A1A [evex512 [.avx512dq] .w0 (.bytes 32)] x  -- VINSERTF32X8
  | .double, .v128 =>  -- VINSERTF128 VINSERTF64X2
    vector .p66 0x0F3A18 [vex256 [.avx] .w0, evex256Up [.avx512dq] .w1 (.bytes 16)] x
  | .double, .v256 => vector .p66 0x0F3A1A [evex512 [] .w1 (.bytes 32)] x  -- VINSERTF64X4

def vextract (x : List Operands) : Lane32Up → VexLength → List Form
  | .b32, .v128 => vector .p66 0x0F3A39 [evex256Up [] .w0 (.bytes 16)] x  -- VEXTRACTI32X4
  | .b32, .v256 => vector .p66 0x0F3A3B [evex512 [.avx512dq] .w0 (.bytes 32)] x  -- VEXTRACTI32X8
  | .b64, .v128 =>  -- VEXTRACTI128 VEXTRACTI64X2
    vector .p66 0x0F3A39 [vex256 [.avx2] .w0, evex256Up [.avx512dq] .w1 (.bytes 16)] x
  | .b64, .v256 => vector .p66 0x0F3A3B [evex512 [] .w1 (.bytes 32)] x  -- VEXTRACTI64X4
  | .single, .v128 => vector .p66 0x0F3A19 [evex256Up [] .w0 (.bytes 16)] x  -- VEXTRACTF32X4
  | .single, .v256 => vector .p66 0x0F3A1B [evex512 [.avx512dq] .w0 (.bytes 32)] x  -- VEXTRACTF32X8
  | .double, .v128 =>  -- VEXTRACTF128 VEXTRACTF64X2
    vector .p66 0x0F3A19 [vex256 [.avx] .w0, evex256Up [.avx512dq] .w1 (.bytes 16)] x
  | .double, .v256 => vector .p66 0x0F3A1B [evex512 [] .w1 (.bytes 32)] x  -- VEXTRACTF64X4

def simdMoveForms : SimdMove → List Form
  | .mov a lane f dst (.reg src) =>
    vecLoad [form masking f, vecReg dst, vecMem (.reg src)] a lane ++
    vecStore .register [form masking f, vecRm dst, vecReg src] a lane
  | .mov a lane f dst (.mem src) => vecLoad [form masking f, vecReg dst, vecMem (.mem src)] a lane
  | .movStore a lane f dst src => vecStore .memory [form mergeMask f, mem dst, vecReg src] a lane
  | .lddqu f dst src =>
    vector .pF2 0x0FF0 [sse [.sse3], vexAvx] [form invalid f, vecReg dst, mem src]
  | .vmovrs lane l k dst src => vmovrs [length l, masking k, vecReg dst, mem src] lane
  | .movntdq f dst src =>
    vector .p66 0x0FE7 (wholeVector .sse2 .w0) [form nothing f, mem dst, vecReg src]
  | .movntp .single f dst src =>  -- MOVNTPS
    vector .np 0x0F2B (wholeVector .sse .w0) [form nothing f, mem dst, vecReg src]
  | .movntp .double f dst src =>  -- MOVNTPD
    vector .p66 0x0F2B (wholeVector .sse2 .w1) [form nothing f, mem dst, vecReg src]
  | .movntdqa f dst src =>
    vector .p66 0x0F382A [sinceSse41, evex [] .w0 .fullMem] [form nothing f, vecReg dst, mem src]
  | .movntScalar .b32 dst src => vector .pF3 0x0F2B [sse [.sse4a]] [mem dst, vecReg src]  -- MOVNTSS
  | .movntScalar .b64 dst src => vector .pF2 0x0F2B [sse [.sse4a]] [mem dst, vecReg src]  -- MOVNTSD
  | .movFromInt e lane dst src =>
    let parts := [encoding e, vecReg dst, gprMem src]
    fromInt parts lane ++ lowestLoad .memory parts lane
  | .movToInt e lane dst src =>
    let parts := [encoding e, gprMem dst, vecReg src]
    toInt parts lane ++ lowestStore .memory parts lane
  | .movLowest e lane dst src =>
    lowestLoad .register [encoding e, vecReg dst, vecRm src] lane ++
    lowestStore .register [encoding e, vecRm dst, vecReg src] lane
  | .movScalar lane x =>
    scalarMove 0x10 .register [merged masking vecReg vecRm x] lane ++
    scalarMove 0x11 .register [merged masking vecRm vecReg x] lane
  | .movScalarLoad lane f dst src =>
    scalarMove 0x10 .memory [scalarForm masking f, vecReg dst, mem src] lane
  | .movScalarStore lane f dst src =>
    scalarMove 0x11 .memory [scalarForm mergeMask f, mem dst, vecReg src] lane
  | .movHalf .single .low x =>  -- MOVLPS MOVHLPS
    vector .np 0x0F12 (only128 .sse [] .w0 8) [mergeInto vecMem x]
  | .movHalf .double .low x =>  -- MOVLPD
    vectorIf [.memory] .p66 0x0F12 (only128 .sse2 [] .w1 8) [mergeInto vecMem x]
  | .movHalf .single .high x =>  -- MOVHPS MOVLHPS
    vector .np 0x0F16 (only128 .sse [] .w0 8) [mergeInto vecMem x]
  | .movHalf .double .high x =>  -- MOVHPD
    vectorIf [.memory] .p66 0x0F16 (only128 .sse2 [] .w1 8) [mergeInto vecMem x]
  | .movHalfStore .single .low e dst src =>  -- MOVLPS
    vector .np 0x0F13 (only128 .sse [] .w0 8) [encoding e, mem dst, vecReg src]
  | .movHalfStore .double .low e dst src =>  -- MOVLPD
    vector .p66 0x0F13 (only128 .sse2 [] .w1 8) [encoding e, mem dst, vecReg src]
  | .movHalfStore .single .high e dst src =>  -- MOVHPS
    vector .np 0x0F17 (only128 .sse [] .w0 8) [encoding e, mem dst, vecReg src]
  | .movHalfStore .double .high e dst src =>  -- MOVHPD
    vector .p66 0x0F17 (only128 .sse2 [] .w1 8) [encoding e, mem dst, vecReg src]
  | .movddup x => vector .pF2 0x0F12 [sse [.sse3], vexAvx, evex [] .w1 .movddup] [unary vecMem x]
  | .duplicateHalf .low x =>  -- MOVSLDUP
    vector .pF3 0x0F12 (wholeVector .sse3 .w0) [unary vecMem x]
  | .duplicateHalf .high x =>  -- MOVSHDUP
    vector .pF3 0x0F16 (wholeVector .sse3 .w0) [unary vecMem x]
  | .pinsr lane x index => pinsr [mergeInto gprMem x, imm8 index] lane
  | .pextr e .b16 (.reg dst) src index =>
    vector .p66 0x0FC5 (only128 .sse2 [.avx512bw] .wig 2)  -- PEXTRW
      [encoding e, regGpr dst, vecRm src, imm8 index] ++
    pextr [encoding e, gprMem (.reg dst), vecReg src, imm8 index] .b16
  | .pextr e lane dst src index => pextr [encoding e, gprMem dst, vecReg src, imm8 index] lane
  | .extractps e dst src index =>
    vector .p66 0x0F3A17 (only128 .sse41 [] .wig 4) [encoding e, gprMem dst, vecReg src, imm8 index]
  | .insertps x src dst zeroed =>
    vector .p66 0x0F3A21 (only128 .sse41 [] .w0 4) [mergeInto vecMem x, imm8 (src ++ dst ++ zeroed)]
  | .vinsert lane block x index => vinsert [packed vecMem x, imm8 index] lane block
  | .vextract lane block x index => vextract [vecDest x, imm8 index] lane block
  | .extrq dst control => vector .p66 0x0F79 [sse [.sse4a]] [vecReg dst, vecRm control]
  | .extrqImm dst width index =>  -- EXTRQ
    vectorIf [.digit 0] .p66 0x0F78 [sse [.sse4a]] [vecRm dst, imm6 width, imm6 index]
  | .insertq dst src => vector .pF2 0x0F79 [sse [.sse4a]] [vecReg dst, vecRm src]
  | .insertqImm dst src width index =>  -- INSERTQ
    vector .pF2 0x0F78 [sse [.sse4a]] [vecReg dst, vecRm src, imm6 width, imm6 index]
  | .widen sign widths x => widen [unary vecMem x] sign widths
  | .narrow how widths x => narrow [vecDest x] how widths
  | .movmsk .b32 f dst src =>  -- MOVMSKPS
    vector .np 0x0F50 [sse [.sse], vexAvx] [form invalid f, regGpr dst, vecRm src]
  | .movmsk .b64 f dst src =>  -- MOVMSKPD
    vector .p66 0x0F50 [sse [.sse2], vexAvx] [form invalid f, regGpr dst, vecRm src]
  | .pmovmskb f dst src =>
    vector .p66 0x0FD7 [sse [.sse2], vexInt .wig] [form invalid f, regGpr dst, vecRm src]
  | .maskmovdqu e s asz src mask =>
    vector .p66 0x0FF7 [sse [.sse2], vexAvx128]
      [encoding e, dataSeg s, addressSize asz, vecReg src, vecRm mask]
  | .vmaskmovLoad lane l dst mask src =>
    vmaskmovLoad [vexLength l, vecReg dst, vvvvVec mask, mem src] lane
  | .vmaskmovStore lane l dst mask src =>
    vmaskmovStore [vexLength l, mem dst, vvvvVec mask, vecReg src] lane
  | .vgatherVex lane index l dst src mask =>
    vgatherVex [vexLength l, vecReg dst, vsib src, vvvvVec mask] lane index
  | .vgather lane index l dst src k =>
    vgather [length l, vecReg dst, vsib src, neededMask k] lane index
  | .vscatter lane index l dst src k =>
    vscatter [length l, vsib dst, vecReg src, neededMask k] lane index

end X86.Encode
