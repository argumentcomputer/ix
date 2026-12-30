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

public import X86.Decode.Line
public import X86.Decode.SystemField

/-! VEX and EVEX map 7.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Decode
open Insn DecodeM Field

def map7Lines : List Line :=
  [given [.register, .digit 0, .only64] <| vector .pF3 0x07F6  -- WRMSRNS
       [vexOrApx [.msrImm] .wig] do
     checkMsrImmW
     let src ← rmGpr
     return .privileged (.wrmsrnsImm (← unsigned 32) src),
   given [.register, .digit 0, .only64] <| vector .pF2 0x07F6 [vexOrApx [.msrImm] .wig] do  -- RDMSR
     checkMsrImmW
     return .privileged (.rdmsrImm (← rmGpr) (← unsigned 32)),
   given [.register, .digit 0, .only64] <| vector .pF3 0x07F8  -- UWRMSR
       [vexOrApx [.userMsr] .w0] do
     let src ← rmGpr
     return .system (.uwrmsr (.imm (Bits.zext 64 (← unsigned 32))) src),
   given [.register, .digit 0, .only64] <| vector .pF2 0x07F8  -- URDMSR
       [vexOrApx [.userMsr] .w0] do
     return .system (.urdmsr (← rmGpr) (.imm (Bits.zext 64 (← unsigned 32))))]

end X86.Decode
