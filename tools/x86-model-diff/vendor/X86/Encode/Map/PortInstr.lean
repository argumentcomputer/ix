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

/-! Forms of input and output.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def portForms : PortInstr → List Form
  | .inPort sz (some port) => op 0xE4 [] [portSize sz, imm8 port]  -- IN
  | .inPort sz none => op 0xEC [] [portSize sz]  -- IN
  | .outPort sz (some port) => op 0xE6 [] [portSize sz, imm8 port]  -- OUT
  | .outPort sz none => op 0xEE [] [portSize sz]  -- OUT
  | .ins sz asz n => op 0x6C [] [portSize sz, addressSize asz, times n]
  | .outs sz s asz n => op 0x6E [] [portSize sz, dataSeg s, addressSize asz, times n]

end X86.Encode
