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

/-! Forms of instructions on segment registers and descriptors.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def baseOp (n : Nat) (sz : Size32Up) (r : Gpr) : List Form :=
  op 0x0FAE [.only64, .mandatory .pF3, .register, .digit n, .has .fsgsbase]
    [opSize32or64 sz, rmGpr r]

def segmentForms : SegmentInstr → List Form
  | .movToSeg dst src => op 0x8E [] [loadableSeg dst, rm src]  -- MOV
  | .movFromSeg dst src => op 0x8C [] [regMem16 dst, segReg src]  -- MOV
  | .pushSeg sz .es => op 0x06 [.not64] [stackOpSize sz]  -- PUSH
  | .pushSeg sz .cs => op 0x0E [.not64] [stackOpSize sz]  -- PUSH
  | .pushSeg sz .ss => op 0x16 [.not64] [stackOpSize sz]  -- PUSH
  | .pushSeg sz .ds => op 0x1E [.not64] [stackOpSize sz]  -- PUSH
  | .pushSeg sz .fs => op 0x0FA0 [] [stackOpSize sz]  -- PUSH
  | .pushSeg sz .gs => op 0x0FA8 [] [stackOpSize sz]  -- PUSH
  | .popSeg sz .es => op 0x07 [.not64] [stackOpSize sz]  -- POP
  | .popSeg sz .ss => op 0x17 [.not64] [stackOpSize sz]  -- POP
  | .popSeg sz .ds => op 0x1F [.not64] [stackOpSize sz]  -- POP
  | .popSeg sz .fs => op 0x0FA1 [] [stackOpSize sz]  -- POP
  | .popSeg sz .gs => op 0x0FA9 [] [stackOpSize sz]  -- POP
  | .loadFar sz .es dst src => op 0xC4 [.not64] [opSize sz, regGpr dst, mem src]  -- LES
  | .loadFar sz .ss dst src => op 0x0FB2 [] [opSize sz, regGpr dst, mem src]  -- LSS
  | .loadFar sz .ds dst src => op 0xC5 [.not64] [opSize sz, regGpr dst, mem src]  -- LDS
  | .loadFar sz .fs dst src => op 0x0FB4 [] [opSize sz, regGpr dst, mem src]  -- LFS
  | .loadFar sz .gs dst src => op 0x0FB5 [] [opSize sz, regGpr dst, mem src]  -- LGS
  | .readBase sz dst .fs => baseOp 0 sz dst  -- RDFSBASE
  | .readBase sz dst .gs => baseOp 1 sz dst  -- RDGSBASE
  | .writeBase sz .fs src => baseOp 2 sz src  -- WRFSBASE
  | .writeBase sz .gs src => baseOp 3 sz src  -- WRGSBASE
  | .lar sz dst selector => op 0x0F02 [] [opSize sz, regGpr dst, rm selector]
  | .lsl sz dst selector => op 0x0F03 [] [opSize sz, regGpr dst, rm selector]
  | .verr selector => op 0x0F00 [.digit 4] [rm selector]
  | .verw selector => op 0x0F00 [.digit 5] [rm selector]
  | .arpl dst src => op 0x63 [.not64] [rm dst, regGpr src]

end X86.Encode
