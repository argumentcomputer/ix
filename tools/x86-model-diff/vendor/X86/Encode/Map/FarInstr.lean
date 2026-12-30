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

/-! Forms of far transfers, software interrupts and system calls.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def farForms : FarInstr → List Form
  | .jmpFar sz (.mem target) => op 0xFF [.digit 5] [opSize sz, mem target]
  | .jmpFar sz target => op 0xEA [.not64] [opSize sz, farConstant target]
  | .callFar sz (.mem target) => op 0xFF [.digit 3] [opSize sz, mem target]
  | .callFar sz target => op 0x9A [.not64] [opSize sz, farConstant target]
  | .retFar sz popBytes =>
    onlyIf (popBytes == 0#16) (op 0xCB [] [opSize sz]) ++ op 0xCA [] [opSize sz, unsigned popBytes]
  | .int n => op 0xCD [] [imm8 n]
  | .int3 => op 0xCC [] []
  | .int1 => op 0xF1 [] []
  | .into => op 0xCE [.not64] []
  | .bound sz index bounds => op 0x62 [.not64] [opSize16or32 sz, regGpr index, mem bounds]
  | .iret sz => op 0xCF [] [opSize sz]
  | .syscall => op 0x0F05 [.only64] [] ++ op 0x0F05 [.amd] []
  | .sysenter => op 0x0F34 [.has .sep] []

end X86.Encode
