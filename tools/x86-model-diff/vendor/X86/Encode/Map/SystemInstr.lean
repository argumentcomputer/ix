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

/-! Forms of system instructions that user code may be allowed to run, and RSM.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def userMsr (p : MandatoryPrefix) (r : Gpr) : RegImm .b64 → List Form
  | .imm index =>
    vectorIf [.register, .digit 0, .only64] p 0x07F8 [vexOrApx [.userMsr] .w0]
      [rmGpr r, narrowed 32 index]
  | index =>
    op 0x0F38F8 [.only64, .mandatory p, .register, .has .userMsr] [rmGpr r, regSource index] ++
    map4 0x04F8 [.only64, .mandatory p, .w .w0, .register, .has .userMsr] [rmGpr r, regSource index]

def systemForms : SystemInstr → List Form
  | .cpuid => op 0x0FA2 [] []
  | .rdtsc => op 0x0F31 [] []
  | .rdtscp => op 0x0F01 [.modrm 0xF9, .has .rdtscp] []
  | .rdpmc => op 0x0F33 [] []
  | .rdpru => op 0x0F01 [.noRep, .modrm 0xFD, .has .rdpru] []
  | .rdpkru => op 0x0F01 [.mandatory .np, .modrm 0xEE, .has .pku] []
  | .wrpkru => op 0x0F01 [.mandatory .np, .modrm 0xEF, .has .pku] []
  | .rdpid dst => op 0x0FC7 [.mandatory .pF3, .register, .digit 7, .has .rdpid] [rmGpr dst]
  | .random .rdrand sz dst =>
    op 0x0FC7 [.noRep, .register, .digit 6, .has .rdrand] [opSize sz, rmGpr dst]
  | .random .rdseed sz dst =>
    op 0x0FC7 [.noRep, .register, .digit 7, .has .rdseed] [opSize sz, rmGpr dst]
  | .smsw dst => op 0x0F01 [.digit 4] [regMem16 dst]
  | .sgdt sz dst => op 0x0F01 [.memory, .digit 0] [tableOpSize sz, mem dst]
  | .sidt sz dst => op 0x0F01 [.memory, .digit 1] [tableOpSize sz, mem dst]
  | .sldt dst => op 0x0F00 [.digit 0] [regMem16 dst]
  | .str dst => op 0x0F00 [.digit 1] [regMem16 dst]
  | .urdmsr dst index => userMsr .pF2 dst index
  | .uwrmsr index src => userMsr .pF3 src index
  | .ptwrite sz src =>
    op 0x0FAE [.mandatory .pF3, .digit 4, .has .ptwrite] [opSize32or64 sz, rm src]
  | .rsm => op 0x0FAA [] []

end X86.Encode
