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

/-! Forms of exchanges and atomic updates.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

/-- Opcode 90 is NOP unless a prefix extends its register. -/
def exchangeWithRax : (sz : Size) → RegMem sz → Reg sz → List Form
  | sz, .reg left, .low right =>
    let conditions := if (register left).number % 8 == 0 then [When.noRep, .rexB] else []
    onlyIf (right == .rax) (wide (fun s => op 0x90 conditions [opSize s, opcodeReg left]) sz)
  | _, _, _ => []

def raoPrefix : RaoOp → MandatoryPrefix
  | .aadd => .np
  | .aand => .p66
  | .aor => .pF2
  | .axor => .pF3

def exchangeForms : Exchange → List Form
  | .xchg sz left right =>
    exchangeWithRax sz left right ++ op 0x86 [] [opSizeOrByte sz, exchanged left, reg right]
  | .xadd sz dst src => op 0x0FC0 [] [opSizeOrByte sz, rmwDest dst, reg src]
  | .cmpxchg sz dst src => op 0x0FB0 [] [opSizeOrByte sz, rmwDest dst, reg src]
  | .cmpxchg8b16b .b32 l dst => op 0x0FC7 [.w .size32, .digit 1] [lock l, mem dst]  -- CMPXCHG8B
  | .cmpxchg8b16b .b64 l dst => op 0x0FC7 [.w .size64, .digit 1] [lock l, mem dst]  -- CMPXCHG16B
  | .cmpccxadd c sz dst compared addend =>
    vectorIf [.only64] .p66 0x0F38E0 [vexOrApx [.cmpccxadd] .wig]
      [cond c, opSize32or64 sz, mem dst, regGpr compared, vvvvGpr addend]
  | .rao o sz dst src =>
    withApx 0x0F38FC 0x04FC [.mandatory (raoPrefix o), .has .raoInt]
      [opSize32or64 sz, mem dst, regGpr src]

end X86.Encode
