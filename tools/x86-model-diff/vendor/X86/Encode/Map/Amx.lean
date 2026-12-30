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

/-! Forms of instructions on AMX tiles.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def tileOp (p : MandatoryPrefix) (code : Nat) (needs : List Feature) : List Operands → List Form :=
  vectorIf [.only64] p code [vex128 needs .w0]

def tileMove (p : MandatoryPrefix) (code : Nat) (f : Feature) : List Operands → List Form :=
  vectorIf [.only64, .memory] p code [vexOrApx [f] .w0]

def rowOp (p : MandatoryPrefix) (code : Nat) : List Operands → List Form :=
  vectorIf [.only64] p code [evex512 [.amxAvx512] .w0 .fullMem]

def multiplyAdd (x : List Operands) : TileProduct → List Form
  | .int8 .unsigned .unsigned => tileOp .np 0x0F385E [.amxTile, .amxInt8] x  -- TDPBUUD
  | .int8 .unsigned .signed => tileOp .p66 0x0F385E [.amxTile, .amxInt8] x  -- TDPBUSD
  | .int8 .signed .unsigned => tileOp .pF3 0x0F385E [.amxTile, .amxInt8] x  -- TDPBSUD
  | .int8 .signed .signed => tileOp .pF2 0x0F385E [.amxTile, .amxInt8] x  -- TDPBSSD
  | .tdpbf16ps => tileOp .pF3 0x0F385C [.amxTile, .amxBf16] x  -- TDPBF16PS
  | .tdpfp16ps => tileOp .pF2 0x0F385C [.amxTile, .amxFp16] x  -- TDPFP16PS
  | .tcmmrlfp16ps => tileOp .np 0x0F386C [.amxComplex] x  -- TCMMRLFP16PS
  | .tcmmimfp16ps => tileOp .p66 0x0F386C [.amxComplex] x  -- TCMMIMFP16PS
  | .fp8 .bf8 .bf8 => tileOp .np 0x05FD [.amxFp8] x  -- TDPBF8PS
  | .fp8 .bf8 .hf8 => tileOp .pF2 0x05FD [.amxFp8] x  -- TDPBHF8PS
  | .fp8 .hf8 .bf8 => tileOp .pF3 0x05FD [.amxFp8] x  -- TDPHBF8PS
  | .fp8 .hf8 .hf8 => tileOp .p66 0x05FD [.amxFp8] x  -- TDPHF8PS

def rowByReg (x : List Operands) : RowConversion → List Form
  | .tilemovrow => rowOp .p66 0x0F384A x  -- TILEMOVROW
  | .tcvtrowd2ps => rowOp .pF3 0x0F384A x  -- TCVTROWD2PS
  | .tcvtrowps2 .half .low => rowOp .p66 0x0F386D x  -- TCVTROWPS2PHL
  | .tcvtrowps2 .half .high => rowOp .np 0x0F386D x  -- TCVTROWPS2PHH
  | .tcvtrowps2 .bfloat16 .low => rowOp .pF3 0x0F386D x  -- TCVTROWPS2BF16L
  | .tcvtrowps2 .bfloat16 .high => rowOp .pF2 0x0F386D x  -- TCVTROWPS2BF16H

def rowByImm (x : List Operands) : RowConversion → List Form
  | .tilemovrow => rowOp .p66 0x0F3A07 x  -- TILEMOVROW
  | .tcvtrowd2ps => rowOp .pF3 0x0F3A07 x  -- TCVTROWD2PS
  | .tcvtrowps2 .half .low => rowOp .pF2 0x0F3A77 x  -- TCVTROWPS2PHL
  | .tcvtrowps2 .half .high => rowOp .np 0x0F3A07 x  -- TCVTROWPS2PHH
  | .tcvtrowps2 .bfloat16 .low => rowOp .pF3 0x0F3A77 x  -- TCVTROWPS2BF16L
  | .tcvtrowps2 .bfloat16 .high => rowOp .pF2 0x0F3A07 x  -- TCVTROWPS2BF16H

def amxForms : Amx → List Form
  | .ldtilecfg src =>
    vectorIf [.digit 0, .only64, .memory] .np 0x0F3849 [vexOrApx [.amxTile] .w0] [mem src]
  | .sttilecfg dst =>
    vectorIf [.digit 0, .only64, .memory] .p66 0x0F3849 [vexOrApx [.amxTile] .w0] [mem dst]
  | .tilerelease => vectorIf [.modrm 0xC0, .only64] .np 0x0F3849 [vex128 [.amxTile] .w0] []
  | .tilezero dst =>
    vectorIf [.register, .only64] .pF2 0x0F3849 [vex128 [.amxTile] .w0]
      [anyRegister, tileReg dst]
  | .tileloadd .none dst src =>  -- TILELOADD
    tileMove .pF2 0x0F384B .amxTile [tileReg dst, tileAddress src]
  | .tileloadd .t1 dst src =>  -- TILELOADDT1
    tileMove .p66 0x0F384B .amxTile [tileReg dst, tileAddress src]
  | .tileloadd .rs dst src =>  -- TILELOADDRS
    tileMove .pF2 0x0F384A .amxMovrs [tileReg dst, tileAddress src]
  | .tileloadd .rst1 dst src =>  -- TILELOADDRST1
    tileMove .p66 0x0F384A .amxMovrs [tileReg dst, tileAddress src]
  | .tilestored dst src => tileMove .pF3 0x0F384B .amxTile [tileAddress dst, tileReg src]
  | .multiplyAdd product dst left right =>
    multiplyAdd [tileReg dst, tileRm left, vvvvTile right] product
  | .rowToVector k dst src row =>
    rowByReg [evexTileRm src, vecReg dst, rowInReg row] k ++
    rowByImm [evexTileRm src, vecReg dst, rowInImm row] k

end X86.Encode
