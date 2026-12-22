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

/-! Forms of user interrupts.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def uintrForms : UintrInstr → List Form
  | .clui => op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xEE, .has .uintr] []
  | .stui => op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xEF, .has .uintr] []
  | .testui => op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xED, .has .uintr] []
  | .uiret => op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xEC, .has .uintr] []
  | .senduipi index =>
    op 0x0FC7 [.only64, .mandatory .pF3, .register, .digit 6, .has .uintr] [rmGpr index]

end X86.Encode
