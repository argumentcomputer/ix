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

/-! Forms of instructions that run only at privilege level 0.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def privilegedForms : Privileged → List Form
  | .sysret sz =>
    op 0x0F07 [.only64] [opSize32or64 sz] ++ onlyIf (sz == .b32) (op 0x0F07 [.amd, .not64] [])
  | .sysexit sz => op 0x0F35 [.has .sep] [opSize32or64 sz]
  | .erets => op 0x0F01 [.only64, .mandatory .pF2, .modrm 0xCA, .has .fred] []
  | .eretu => op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xCA, .has .fred] []
  | .swapgs => op 0x0F01 [.only64, .modrm 0xF8] []
  | .clac => op 0x0F01 [.mandatory .np, .modrm 0xCA, .has .smap] []
  | .stac => op 0x0F01 [.mandatory .np, .modrm 0xCB, .has .smap] []
  | .hlt => op 0xF4 [] []
  | .movToCr cr src =>
    op 0x0F22 [] [controlReg cr, rmGpr src] ++ op 0x0F22 [] [lockedControlReg cr, rmGpr src]  -- MOV
  | .movFromCr dst cr =>
    op 0x0F20 [] [rmGpr dst, controlReg cr] ++ op 0x0F20 [] [rmGpr dst, lockedControlReg cr]  -- MOV
  | .movToDr dr src => op 0x0F23 [] [debugReg dr, rmGpr src]  -- MOV
  | .movFromDr dst dr => op 0x0F21 [] [rmGpr dst, debugReg dr]  -- MOV
  | .lmsw src => op 0x0F01 [.digit 6] [rm src]
  | .clts => op 0x0F06 [] []
  | .rdmsr => op 0x0F32 [] []
  | .wrmsr => op 0x0F30 [] []
  | .wrmsrns => op 0x0F01 [.mandatory .np, .modrm 0xC6, .has .wrmsrns] []
  | .rdmsrlist => op 0x0F01 [.only64, .mandatory .pF2, .modrm 0xC6, .has .msrlist] []
  | .wrmsrlist => op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xC6, .has .msrlist] []
  | .rdmsrImm dst index =>  -- RDMSR
    vectorIf [.register, .digit 0, .only64] .pF2 0x07F6 [vexOrApx [.msrImm] .wig]
      [rmGpr dst, unsigned index]
  | .wrmsrnsImm index src =>  -- WRMSRNS
    vectorIf [.register, .digit 0, .only64] .pF3 0x07F6 [vexOrApx [.msrImm] .wig]
      [rmGpr src, unsigned index]
  | .lgdt sz src => op 0x0F01 [.memory, .digit 2] [tableOpSize sz, mem src]
  | .lidt sz src => op 0x0F01 [.memory, .digit 3] [tableOpSize sz, mem src]
  | .lldt selector => op 0x0F00 [.digit 2] [rm selector]
  | .ltr selector => op 0x0F00 [.digit 3] [rm selector]
  | .lkgs selector => op 0x0F00 [.only64, .mandatory .pF2, .digit 6, .has .lkgs] [rm selector]
  | .invlpg target => op 0x0F01 [.memory, .digit 7] [mem target]
  | .invlpga asz => op 0x0F01 [.mandatory .np, .modrm 0xDF, .has .svm] [addressSize asz]
  | .invlpgb asz => op 0x0F01 [.mandatory .np, .modrm 0xFE, .has .invlpgb] [addressSize asz]
  | .tlbsync => op 0x0F01 [.mandatory .np, .modrm 0xFF, .has .invlpgb] []
  | .invpcid kind descriptor =>
    let parts := [regGpr kind, mem descriptor]
    op 0x0F3882 [.mandatory .p66, .memory, .has .invpcid] parts ++
    map4 0x04F2 [.mandatory .pF3, .memory, .has .invpcid] parts
  | .invd => op 0x0F08 [] []
  | .wbinvd => op 0x0F09 [] []
  | .wbnoinvd => op 0x0F09 [.mandatory .pF3, .has .wbnoinvd] []
  | .repneWbinvd => op 0x0F09 [.mandatory .pF2, .has .wbnoinvd] []
  | .hreset => op 0x0F3AF0 [.mandatory .pF3, .has .hreset] [inReg (.plain 0), anyRegister, imm8 0#8]

end X86.Encode
