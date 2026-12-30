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

/-! Forms of pushes, pops and stack frames.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def stackForms : StackInstr → List Form
  | .push sz (.reg src) =>
    op 0x50 [] [stackOpSize sz, opcodeReg src] ++
    op 0xFF [.digit 6] [stackOpSize sz, rmSource (.reg src)]
  | .push sz (.imm src) =>
    op 0x6A [] [stackOpSize sz, signedImm8 sz.size src] ++
    op 0x68 [] [stackOpSize sz, imm sz.size src]
  | .push sz src => op 0xFF [.digit 6] [stackOpSize sz, rmSource src]
  | .pop sz (.reg dst) =>
    op 0x58 [] [stackOpSize sz, opcodeReg dst] ++ op 0x8F [.digit 0] [stackOpSize sz, rm (.reg dst)]
  | .pop sz dst => op 0x8F [.digit 0] [stackOpSize sz, rm dst]
  | .push2 first second =>
    map4 0x04FF [.mandatory .np, .register, .digit 6] [registerPair first second]
  | .pop2 first second =>
    map4 0x048F [.mandatory .np, .register, .digit 0]
      [registerPair first second, require (first != second)]
  | .pusha sz => op 0x60 [.not64] [opSize16or32 sz]
  | .popa sz => op 0x61 [.not64] [opSize16or32 sz]
  | .enter sz frameSize level => op 0xC8 [] [stackOpSize sz, unsigned frameSize, imm8 level]
  | .leave sz => op 0xC9 [] [stackOpSize sz]

end X86.Encode
