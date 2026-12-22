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

/-! Forms of waiting.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def waitForms : WaitInstr → List Form
  | .monitor s asz =>
    op 0x0F01 [.mandatory .np, .modrm 0xC8, .has .monitor] [dataSeg s, addressSize asz]
  | .monitorx s asz =>
    op 0x0F01 [.mandatory .np, .modrm 0xFA, .has .monitorx] [dataSeg s, addressSize asz]
  | .umonitor s asz address =>
    op 0x0FAE [.mandatory .pF3, .register, .digit 6, .has .waitpkg]
      [dataSeg s, addressSize asz, rmGpr address]
  | .mwait =>
    op 0x0F01 [.mandatory .np, .modrm 0xC9, .has .monitor] [] ++
    op 0x0F01 [.mandatory .np, .modrm 0xC9, .has .mwait] []
  | .mwaitx => op 0x0F01 [.mandatory .np, .modrm 0xFB, .has .monitorx] []
  | .tpause control =>
    op 0x0FAE [.mandatory .p66, .register, .digit 6, .has .waitpkg] [rmGpr control]
  | .umwait control =>
    op 0x0FAE [.mandatory .pF2, .register, .digit 6, .has .waitpkg] [rmGpr control]

end X86.Encode
