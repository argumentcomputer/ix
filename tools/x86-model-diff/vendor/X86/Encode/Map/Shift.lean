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

public import X86.Encode.GeneralField

/-! Forms of shifts and rotates.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def shiftPlace : ShiftOp → Nat
  | .rol => 0
  | .ror => 1
  | .shl => 4
  | .shr => 5
  | .sar => 7

def carryRotatePlace : Direction → Nat
  | .left => 2  -- RCL
  | .right => 3  -- RCR

/-- By one, by a constant and by CL. `forms` takes the last opcode byte and the count. -/
def counted (forms : Nat → List Operands → List Form) : ShiftCount → List Form
  | .imm k => onlyIf (k == 1#8) (forms 0xD0 []) ++ forms 0xC0 [imm8 k]
  | .cl => forms 0xD2 []

def doubleShiftPlace : Direction → Nat
  | .left => 0  -- SHLD
  | .right => 8  -- SHRD

def shiftxPrefix : PlainShift → MandatoryPrefix
  | .shl => .p66  -- SHLX
  | .shr => .pF2  -- SHRX
  | .sar => .pF3  -- SARX

def legacyShift : Shift → List Form
  | .shift o sz (.inPlace dst) count .set =>
    counted (fun code k => op code [.digit (shiftPlace o)] (opSizeOrByte sz :: rm dst :: k)) count
  | .doubleShift o sz (.inPlace dst) fill (.imm k) .set =>
    op (0x0FA4 + doubleShiftPlace o) [] [opSize sz, rm dst, regGpr fill, imm8 k]
  | .doubleShift o sz (.inPlace dst) fill .cl .set =>
    op (0x0FA5 + doubleShiftPlace o) [] [opSize sz, rm dst, regGpr fill]
  | .carryRotate o sz (.inPlace dst) count =>
    counted (fun code k => op code [.digit (carryRotatePlace o)] (opSizeOrByte sz :: rm dst :: k))
      count
  | .shiftx o sz dst src count =>
    vector (shiftxPrefix o) 0x0F38F7 [vexOrApx [.bmi2] .wig]
      [opSize32or64 sz, regGpr dst, rm src, vvvvGpr count]
  | .rorx sz dst src count =>
    vector .pF2 0x0F3AF0 [vexOrApx [.bmi2] .wig] [opSize32or64 sz, regGpr dst, rm src, imm8 count]
  | _ => []

def promotedShift : Shift → List Form
  | .shift o sz x count e =>
    counted (fun code k => promoted (0x0400 + code) [.digit (shiftPlace o)]
      (opSizeOrByte sz :: ndd rm x :: k ++ [flagEffect e])) count
  | .doubleShift o sz x fill (.imm k) e =>
    promoted (0x0424 + doubleShiftPlace o) []
      [opSize sz, ndd rm x, regGpr fill, imm8 k, flagEffect e]
  | .doubleShift o sz x fill .cl e =>
    promoted (0x04A5 + doubleShiftPlace o) [] [opSize sz, ndd rm x, regGpr fill, flagEffect e]
  | .carryRotate o sz x count =>
    counted (fun code k => promoted (0x0400 + code) [.digit (carryRotatePlace o)]
      (opSizeOrByte sz :: ndd rm x :: k)) count
  | _ => []

def shiftForms (i : Shift) : List Form := legacyShift i ++ promotedShift i

end X86.Encode
