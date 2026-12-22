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

/-! Forms of flag control.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def flagForms : FlagInstr → List Form
  | .clc => op 0xF8 [] []
  | .stc => op 0xF9 [] []
  | .cmc => op 0xF5 [] []
  | .cld => op 0xFC [] []
  | .std => op 0xFD [] []
  | .cli => op 0xFA [] []
  | .sti => op 0xFB [] []
  | .lahf => op 0x9F [.has .lahf] [] ++ op 0x9F [.not64] []
  | .sahf => op 0x9E [.has .lahf] [] ++ op 0x9E [.not64] []
  | .salc => op 0xD6 [.not64] []
  | .pushf sz => op 0x9C [] [stackOpSize sz]
  | .popf sz => op 0x9D [] [stackOpSize sz]

end X86.Encode
