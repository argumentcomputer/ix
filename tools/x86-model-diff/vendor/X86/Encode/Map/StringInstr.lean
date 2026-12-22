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

/-! Forms of string instructions.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def stringOp (sizes : List Operands) : StringOp → List Form
  | .movs s n => op 0xA4 [] (dataSeg s :: times n :: sizes)
  | .stos n => op 0xAA [] (times n :: sizes)
  | .lods s n => op 0xAC [] (dataSeg s :: times n :: sizes)
  | .cmps s r => op 0xA6 [] (dataSeg s :: rep r :: sizes)
  | .scas r => op 0xAE [] (rep r :: sizes)

def stringForms (i : StringInstr) : List Form :=
  stringOp [opSizeOrByte i.size, addressSize i.addressSize] i.op

end X86.Encode
