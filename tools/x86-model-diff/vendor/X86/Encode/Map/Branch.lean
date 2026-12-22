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

/-! Forms of near jumps, calls and returns.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

/-- On AMD, F3 turns LOOPNE into LOOPE and F2 does the reverse. -/
def loops (x : List Operands) : LoopOp → List Form
  | .loop => op 0xE2 [] x
  | .loope => op 0xE1 [] x ++ op 0xE0 [.amd, .mandatory .pF3] x
  | .loopne => op 0xE0 [] x ++ op 0xE1 [.amd, .mandatory .pF2] x

def branchForms : Branch → List Form
  | .jcc c sz offset =>
    op 0x70 [] [cond c, branchOpSize sz, signedFor .b8 offset] ++
    op 0x0F80 [] [branchOpSize sz, cond c, signedFor sz.size offset]
  | .jrcxz asz sz offset =>  -- JRCXZ JCXZ JECXZ
    op 0xE3 [] [addressSize asz, branchOpSize sz, signedFor .b8 offset]
  | .loop o asz sz offset => loops [addressSize asz, branchOpSize sz, signedFor .b8 offset] o
  | .jmp sz offset =>
    op 0xEB [] [branchOpSize sz, signedFor .b8 offset] ++
    op 0xE9 [] [branchOpSize sz, signedFor sz.size offset]
  | .jmpabs target => op 0xA1 [.mandatory .np, .rex2, .w .w0] [unsigned target]
  | .jmpIndirect t sz target => op 0xFF [.digit 4] [tracking t, branchOpSize sz, rm target]  -- JMP
  | .call sz offset => op 0xE8 [] [branchOpSize sz, signedFor sz.size offset]
  | .callIndirect t sz target =>  -- CALL
    op 0xFF [.digit 2] [tracking t, branchOpSize sz, rm target]
  | .ret sz popBytes =>
    onlyIf (popBytes == 0#16) (op 0xC3 [] [branchOpSize sz]) ++
    op 0xC2 [] [branchOpSize sz, unsigned popBytes]

end X86.Encode
