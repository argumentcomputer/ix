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

/-! Forms of data transfer.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

/-- The forms of MOV with a bare address or a register in the opcode. -/
def shortMov : (sz : Size) → TwoOperands sz → List Form
  | sz, .reg (.low r) (.mem a) => onlyIf (r == .rax) (op 0xA0 [.noRex2] [opSizeOrByte sz, moffs a])
  | sz, .mem a (.reg (.low r)) => onlyIf (r == .rax) (op 0xA2 [] [opSizeOrByte sz, moffs a])
  | sz, .reg r (.imm v) =>
    onlyIf (sz == .b8) (op 0xB0 [] [opcodeReg r, unsigned v]) ++
    wide (fun s => op 0xB8 [] [opSize s, opcodeReg r, unsigned v]) sz
  | _, _ => []

def load (sz : Size) : TwoOperands sz → List Form
  | .reg dst src => op 0x8A [] [opSizeOrByte sz, reg dst, rmSource src]
  | .mem _ _ => []

def movrs (sz : Size) (x : List Operands) : List Form :=
  op 0x0F388A [.only64, .noRep, .has .movrs] x ++
  onlyIf (sz == .b8) (map4 0x048A [.only64, .noRep, .w .w0, .has .movrs] x) ++
  wide (fun _ => map4 0x048A [.only64, .noRep, .has .movrs] x) sz

/-- CBW, CWDE and CDQE. -/
def extendRax (sz : Size16Up) (dst : Gpr) : (half : Size) → RegMem half → List Form
  | half, .reg (.low src) =>
    onlyIf (half == (halfOf sz).size && dst == .rax && src == .rax) (op 0x98 [] [opSize sz])
  | _, _ => []

def movsxd (x : List Operands) : List Form :=
  op 0x63 [.only64, .w .w0, .register] x ++ op 0x63 [.intel, .only64, .w .w0, .memory] x

/-- MOVSXD from 32 bits. From memory AMD reads 32 bits at every operand size. -/
def extendDouble (x : List Operands) : Size16Up → List Form
  | .b16 => op 0x63 [.amd, .only64, .w .w0, .memory] (opSize .b16 :: x)
  | sz =>
    onlyIf (sz == .b64) (op 0x63 [.only64, .w .w1] x) ++
    op 0x63 [.amd, .only64, .w .w0, .memory] (opSize sz :: x) ++ movsxd (opSize sz :: x)

def extend (sz : Size16Up) (x : List Operands) : Sign → Size32Down → List Form
  | .unsigned, .b8 => op 0x0FB6 [] (opSize sz :: x)  -- MOVZX
  | .unsigned, .b16 => op 0x0FB7 [] (opSize sz :: x)  -- MOVZX
  | .unsigned, .b32 => []
  | .signed, .b8 => op 0x0FBE [] (opSize sz :: x)  -- MOVSX
  | .signed, .b16 =>  -- MOVSX MOVSXD
    op 0x0FBF [] (opSize sz :: x) ++ onlyIf (sz == .b16) (movsxd (opSize sz :: x))
  | .signed, .b32 => extendDouble x sz

/-- The forms that apply when the operand is a register. -/
def ifGpr (forms : Gpr → List Form) : {sz : Size} → RegMem sz → List Form
  | _, .reg (.low r) => forms r
  | _, _ => []

def promotedMove (c : Cond) (sz : Size16Up) (x : List Operands) : List Form :=
  promoted 0x0440 [] (cond c :: opSize sz :: x)

/-- With each width of displacement, these pad from 1 to 9 bytes, or to 2 in 16-bit code. -/
def nops (conditions : List When) : List Form :=
  op 0x90 conditions [] ++ op 0x0F1F conditions [memoryAt (.regs (some .rax) none)] ++
  op 0x0F1F conditions [memoryAt (.regs (some .rax) (some ⟨.rax, .x1⟩))]

def moveForms : Move → List Form
  | .mov sz x =>
    shortMov sz x ++ op 0x88 [] [opSizeOrByte sz, rmOperands regSource x] ++ load sz x ++
    op 0xC6 [.digit 0] [opSizeOrByte sz, rmOperands fullImm x]
  | .extend .signed sz dst half src =>
    extendRax sz dst half.size src ++ extend sz [regGpr dst, rm src] .signed half
  | .extend .unsigned sz dst half src => extend sz [regGpr dst, rm src] .unsigned half
  | .cwd sz => op 0x99 [] [opSize sz]  -- CWD CDQ CQO
  | .movrs sz dst src => movrs sz [opSizeOrByte sz, reg dst, mem src]
  | .movbeLoad sz dst src =>
    op 0x0F38F0 [.noRep, .has .movbe, .memory] [opSize sz, regGpr dst, rm src] ++
    map4 0x0460 [.noRep, .has .movbe] [opSize sz, regGpr dst, rm src] ++
    ifGpr (fun r => map4 0x0461 [.noRep, .has .movbe] [opSize sz, regGpr r, rmGpr dst]) src
  | .movbeStore sz dst src =>
    let parts := [opSize sz, regGpr src, mem dst]
    op 0x0F38F1 [.noRep, .has .movbe, .memory] parts ++
    map4 0x0461 [.noRep, .has .movbe] parts
  | .bswap sz dst => op 0x0FC8 [] [opSize sz, opcodeGpr dst]
  | .xlat s asz => op 0xD7 [] [dataSeg s, addressSize asz]
  | .lea sz dst src => op 0x8D [] [opSize sz, regGpr dst, mem src]
  | .cmovcc c sz (.inPlace dst) src =>
    op 0x0F40 [.has .cmov] [cond c, opSize sz, regGpr dst, rm src]
  | .cmovcc c sz (.into dst other) src => promotedMove c sz [regGpr other, nd, vvvvGpr dst, rm src]
  | .cfcmovcc c sz (.toReg dst src) =>
    promotedMove c sz [regGpr dst, rm src] ++
    ifGpr (fun r => promotedMove c sz [regGpr r, nf, rmGpr dst]) src
  | .cfcmovcc c sz (.toMem dst src) => promotedMove c sz [regGpr src, nf, mem dst]
  | .cfcmovcc c sz (.select dst other src) =>
    promotedMove c sz [regGpr other, nd, nf, vvvvGpr dst, rm src]
  | .movnti sz dst src =>
    op 0x0FC3 [.mandatory .np, .has .sse2] [opSize32or64 sz, mem dst, regGpr src]
  | .movdiri sz dst src =>
    withApx 0x0F38F9 0x04F9 [.mandatory .np, .has .movdiri] [opSize32or64 sz, mem dst, regGpr src]
  | .movdir64b dst src =>
    withApx 0x0F38F8 0x04F8 [.mandatory .p66, .has .movdir64b] [regGpr dst, mem src]
  | .enqcmd .enqcmd dst src =>
    withApx 0x0F38F8 0x04F8 [.mandatory .pF2, .memory, .has .enqcmd] [regGpr dst, mem src]
  | .enqcmd .enqcmds dst src =>
    withApx 0x0F38F8 0x04F8 [.mandatory .pF3, .memory, .has .enqcmd] [regGpr dst, mem src]
  | .nop => nops [] ++ nops [.mandatory .p66]
  | .ud2 => op 0x0F0B [] []

end X86.Encode
