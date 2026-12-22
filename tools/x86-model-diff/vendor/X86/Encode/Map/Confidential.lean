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

/-! Forms for enclaves, trusted launch, memory encryption and wrapped keys.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def keyLockerOp (code : Nat) (conditions : List When) : List Operands → List Form :=
  op code (.mandatory .pF3 :: .has .keyLocker :: conditions)

def confidentialForms : Confidential → List Form
  | .encls => op 0x0F01 [.mandatory .np, .modrm 0xCF, .has .sgx] []
  | .enclu => op 0x0F01 [.mandatory .np, .modrm 0xD7, .has .sgx] []
  | .getsec => op 0x0F37 [.mandatory .np, .has .smx] []
  | .pconfig => op 0x0F01 [.mandatory .np, .modrm 0xC5, .has .pconfig] []
  | .pbndkb => op 0x0F01 [.only64, .mandatory .np, .modrm 0xC7, .has .pbndkb] []
  | .tdcall =>  -- Under a hypervisor Intel may reject it.
    op 0x0F01 [.mandatory .p66, .modrm 0xCC, .has .vmx] [needing (.fails (.has .hypervisor))] ++
    op 0x0F01 [.mandatory .p66, .modrm 0xCC, .has .vmx] [needing (.holds .amd)]
  | .snp .rmpadjust => op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xFE, .has .snp] []
  | .snp .rmpquery => op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xFD, .has .rmpquery] []
  | .snp .rmpread => op 0x0F01 [.only64, .mandatory .pF2, .modrm 0xFD, .has .rmpread] []
  | .snp .rmpupdate => op 0x0F01 [.mandatory .pF2, .modrm 0xFE, .has .snp] []
  | .snp .psmash => op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xFF, .has .snp] []
  | .pvalidate s asz =>
    op 0x0F01 [.mandatory .pF2, .modrm 0xFF, .has .snp] [dataSeg s, addressSize asz]
  | .keyLocker (.loadiwkey first second) =>
    keyLockerOp 0x0F38DC [.register] [vecReg first, vecRm second]
  | .keyLocker .encodekey128 => keyLockerOp 0x0F38FA [.register] [anyRegister]
  | .keyLocker .encodekey256 => keyLockerOp 0x0F38FB [.register] [anyRegister]
  | .keyLocker .aesenc128kl => keyLockerOp 0x0F38DC [.memory] [anyMemory]
  | .keyLocker .aesdec128kl => keyLockerOp 0x0F38DD [.memory] [anyMemory]
  | .keyLocker .aesenc256kl => keyLockerOp 0x0F38DE [.memory] [anyMemory]
  | .keyLocker .aesdec256kl => keyLockerOp 0x0F38DF [.memory] [anyMemory]
  | .keyLocker .aesencwide128kl => keyLockerOp 0x0F38D8 [.memory, .digit 0] [anyMemory]
  | .keyLocker .aesdecwide128kl => keyLockerOp 0x0F38D8 [.memory, .digit 1] [anyMemory]
  | .keyLocker .aesencwide256kl => keyLockerOp 0x0F38D8 [.memory, .digit 2] [anyMemory]
  | .keyLocker .aesdecwide256kl => keyLockerOp 0x0F38D8 [.memory, .digit 3] [anyMemory]

end X86.Encode
