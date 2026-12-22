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

public import X86.Encode.SimdField

/-! Forms of MMX moves.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def mmxMoveForms : MmxMove → List Form
  | .movFromInt sz dst src =>  -- MOVD MOVQ
    onlyIf (sz == .b64) (vectorIf [.memory] .np 0x0F6F [mmx [.mmx]] [mmxReg dst, gprMem src]) ++
    vector .np 0x0F6E [mmx [.mmx]] [opSize32or64 sz, mmxReg dst, gprMem src]
  | .movToInt sz dst src =>  -- MOVD MOVQ
    onlyIf (sz == .b64) (vectorIf [.memory] .np 0x0F7F [mmx [.mmx]] [gprMem dst, mmxReg src]) ++
    vector .np 0x0F7E [mmx [.mmx]] [opSize32or64 sz, gprMem dst, mmxReg src]
  | .movq dst src =>
    vectorIf [.register] .np 0x0F6F [mmx [.mmx]] [mmxReg dst, mmxRm src] ++
    vectorIf [.register] .np 0x0F7F [mmx [.mmx]] [mmxRm dst, mmxReg src]
  | .movq2dq dst src => vector .pF3 0x0FD6 [sse [.sse2]] [vecReg dst, mmxRm src]
  | .movdq2q dst src => vector .pF2 0x0FD6 [sse [.sse2]] [mmxReg dst, vecRm src]
  | .movntq dst src => vector .np 0x0FE7 [mmxOfSse] [mem dst, mmxReg src]
  | .pinsrw dst src index => vector .np 0x0FC4 [mmxOfSse] [mmxReg dst, gprMem src, imm8 index]
  | .pextrw dst src index => vector .np 0x0FC5 [mmxOfSse] [regGpr dst, mmxRm src, imm8 index]
  | .pmovmskb dst src => vector .np 0x0FD7 [mmxOfSse] [regGpr dst, mmxRm src]
  | .maskmovq s asz src mask =>
    vector .np 0x0FF7 [mmxOfSse] [dataSeg s, addressSize asz, mmxReg src, mmxRm mask]

end X86.Encode
