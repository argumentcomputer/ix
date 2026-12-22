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

/-! Forms of the instructions that manage x87 and vector state.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def stateForms : StateInstr → List Form
  | .ldmxcsr src => vectorIf [.memory, .digit 2] .np 0x0FAE [sse [.sse]] [mem src]
  | .vldmxcsr src => vectorIf [.memory, .digit 2] .np 0x0FAE [vexAvx128] [mem src]
  | .stmxcsr dst => vectorIf [.memory, .digit 3] .np 0x0FAE [sse [.sse]] [mem dst]
  | .vstmxcsr dst => vectorIf [.memory, .digit 3] .np 0x0FAE [vexAvx128] [mem dst]
  | .vzeroupper => vector .np 0x0F77 [vexAvx128] []
  | .vzeroall => vector .np 0x0F77 [vex256 [.avx] .wig] []
  | .emms => vector .np 0x0F77 [mmx [.mmx]] []
  | .fxsave sz dst =>
    op 0x0FAE [.mandatory .np, .memory, .digit 0, .has .fxsave] [opSize32or64 sz, mem dst]
  | .fxrstor sz src =>
    op 0x0FAE [.mandatory .np, .memory, .digit 1, .has .fxsave] [opSize32or64 sz, mem src]
  | .xsave .xsave sz dst =>
    op 0x0FAE [.mandatory .np, .noRex2, .memory, .digit 4, .has .xsave] [opSize32or64 sz, mem dst]
  | .xsave .xsaveopt sz dst =>
    op 0x0FAE [.mandatory .np, .noRex2, .memory, .digit 6, .has .xsaveopt]
      [opSize32or64 sz, mem dst]
  | .xsave .xsavec sz dst =>
    op 0x0FC7 [.mandatory .np, .noRex2, .memory, .digit 4, .has .xsavec] [opSize32or64 sz, mem dst]
  | .xsave .xsaves sz dst =>
    op 0x0FC7 [.mandatory .np, .noRex2, .memory, .digit 5, .has .xsaves] [opSize32or64 sz, mem dst]
  | .xrstor .xrstor sz src =>
    op 0x0FAE [.mandatory .np, .noRex2, .memory, .digit 5, .has .xsave] [opSize32or64 sz, mem src]
  | .xrstor .xrstors sz src =>
    op 0x0FC7 [.mandatory .np, .noRex2, .memory, .digit 3, .has .xsaves] [opSize32or64 sz, mem src]
  | .xgetbv => op 0x0F01 [.mandatory .np, .modrm 0xD0, .has .xsave] []
  | .xsetbv => op 0x0F01 [.mandatory .np, .modrm 0xD1, .has .xsave] []

end X86.Encode
