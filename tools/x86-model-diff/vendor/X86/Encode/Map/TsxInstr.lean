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

public import X86.Encode.SystemField

/-! Forms of transactions.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def rtmOp (code : Nat) (conditions : List When) (x : List Operands) : List Form :=
  op code (conditions ++ [.has .rtm]) x

def tsxForms : TsxInstr → List Form
  | .xbegin offset =>
    rtmOp 0xC7 [.modrm 0xF8] [opSize .b16, signedFor .b16 offset] ++
    rtmOp 0xC7 [.modrm 0xF8] [opSize .b32, signedFor .b32 offset]
  | .xabort reason => rtmOp 0xC6 [.modrm 0xF8] [imm8 reason]
  | .xend => rtmOp 0x0F01 [.mandatory .np, .modrm 0xD5] []
  | .xtest =>
    rtmOp 0x0F01 [.mandatory .np, .modrm 0xD6] [] ++
    op 0x0F01 [.mandatory .np, .modrm 0xD6, .has .hle] []
  | .xsusldtrk => op 0x0F01 [.mandatory .pF2, .modrm 0xE8, .has .tsxLdtrk] []
  | .xresldtrk => op 0x0F01 [.mandatory .pF2, .modrm 0xE9, .has .tsxLdtrk] []

end X86.Encode
