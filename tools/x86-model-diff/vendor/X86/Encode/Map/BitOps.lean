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

/-! Forms of bit tests, scans, counts and fields, SETcc and CRC32.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

/-- `code` is the legacy opcode and `moved` the promoted one. -/
def count (code moved : Nat) (f : Feature) (x : List Operands) : FlagEffect → List Form
  | .set => op code [.mandatory .pF3, .has f] x ++ promoted moved [.has f] (x ++ [flagEffect .set])
  | .keep => promoted moved [.has f] (x ++ [flagEffect .keep])

def blsPlace : BlsOp → Nat
  | .blsr => 1
  | .blsmsk => 2
  | .blsi => 3

def bitOpsForms : BitOps → List Form
  | .bt sz base offset =>
    op 0x0FA3 [] [opSize sz, rm base, regSource offset] ++
    op 0x0FBA [.digit 4] [opSize sz, rm base, bitIndex offset]
  | .bitModify .bts sz base offset =>
    op 0x0FAB [] [opSize sz, rmwDest base, regSource offset] ++
    op 0x0FBA [.digit 5] [opSize sz, rmwDest base, bitIndex offset]
  | .bitModify .btr sz base offset =>
    op 0x0FB3 [] [opSize sz, rmwDest base, regSource offset] ++
    op 0x0FBA [.digit 6] [opSize sz, rmwDest base, bitIndex offset]
  | .bitModify .btc sz base offset =>
    op 0x0FBA [.digit 7] [opSize sz, rmwDest base, bitIndex offset] ++
    op 0x0FBB [] [opSize sz, rmwDest base, regSource offset]
  | .scan .low sz dst src => op 0x0FBC [] [opSize sz, regGpr dst, rm src]  -- BSF
  | .scan .high sz dst src => op 0x0FBD [] [opSize sz, regGpr dst, rm src]  -- BSR
  | .countZeros .low sz dst src e =>  -- TZCNT
    count 0x0FBC 0x04F4 .bmi1 [opSize sz, regGpr dst, rm src] e
  | .countZeros .high sz dst src e =>  -- LZCNT
    count 0x0FBD 0x04F5 .lzcnt [opSize sz, regGpr dst, rm src] e
  | .popcnt sz dst src e => count 0x0FB8 0x0488 .popcnt [opSize sz, regGpr dst, rm src] e
  | .bls o sz dst src e =>
    vectorIf [.digit (blsPlace o)] .np 0x0F38F3 [vexOrApx [.bmi1] .wig]
      [opSize32or64 sz, vvvvGpr dst, rm src, flagEffect e]
  | .andn sz dst left right e =>
    vector .np 0x0F38F2 [vexOrApx [.bmi1] .wig]
      [opSize32or64 sz, regGpr dst, vvvvGpr left, rm right, flagEffect e]
  | .bextr sz dst src control e =>
    vector .np 0x0F38F7 [vexOrApx [.bmi1] .wig]
      [opSize32or64 sz, regGpr dst, rm src, vvvvGpr control, flagEffect e]
  | .bzhi sz dst src index e =>
    vector .np 0x0F38F5 [vexOrApx [.bmi2] .wig]
      [opSize32or64 sz, regGpr dst, rm src, vvvvGpr index, flagEffect e]
  | .pdep sz dst src mask =>
    vector .pF2 0x0F38F5 [vexOrApx [.bmi2] .wig] [opSize32or64 sz, regGpr dst, vvvvGpr src, rm mask]
  | .pext sz dst src mask =>
    vector .pF3 0x0F38F5 [vexOrApx [.bmi2] .wig] [opSize32or64 sz, regGpr dst, vvvvGpr src, rm mask]
  | .setcc c dst =>
    op 0x0F90 [] [cond c, rm dst] ++
    map4 0x0440 [.mandatory .pF2, .has .apxNciNddNf] [cond c, rm dst]
  | .setzucc c dst =>
    map4 0x0440 [.mandatory .pF2, .has .apxNciNddNf] [nd, cond c, rmGpr dst]
  | .crc32 sz dst src =>
    let parts := [opSizeOrByte sz, regGpr dst, rm src]
    op 0x0F38F0 [.mandatory .pF2, .has .sse42] parts ++
    map4 0x04F0 [.noRep, .has .sse42] parts

end X86.Encode
