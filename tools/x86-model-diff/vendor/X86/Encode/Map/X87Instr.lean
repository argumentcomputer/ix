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

/-! Forms of x87 instructions. `bits` are the opcode bits that the x87 unit records.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def inMemory (bits : Bits 11) (code n : Nat) (a : Address) : List Form :=
  op code [.memory, .digit n] [x87Opcode bits, mem a]

def onStack (bits : Bits 11) (code n : Nat) (i : StackPos) : List Form :=
  op code [.register, .digit n] [x87Opcode bits, stackPos i]

def withCmov (bits : Bits 11) (code n : Nat) (i : StackPos) : List Form :=
  op code [.register, .digit n, .has .cmov, .has .fpu] [x87Opcode bits, stackPos i]

def fisttp (bits : Bits 11) (code : Nat) (a : Address) : List Form :=
  op code [.memory, .digit 1, .has .sse3] [x87Opcode bits, mem a]

def x87Fixed (bits : Bits 11) (code modrm : Nat) : List Form :=
  op code [.modrm modrm] [x87Opcode bits]

/-- The opcode of arithmetic on a memory format. Loads and stores use the next opcode. -/
def formatCode : ShortFormat → Nat
  | .single => 0xD8
  | .int32 => 0xDA
  | .double => 0xDC
  | .int16 => 0xDE

def st0Place : X87Op → Nat
  | .fadd => 0  -- FIADD
  | .fmul => 1  -- FIMUL
  | .fsub => 4  -- FISUB
  | .fsubr => 5  -- FISUBR
  | .fdiv => 6  -- FIDIV
  | .fdivr => 7  -- FIDIVR

def stiPlace : X87Op → Nat
  | .fadd => 0  -- FADDP
  | .fmul => 1  -- FMULP
  | .fsub => 5  -- FSUBP
  | .fsubr => 4  -- FSUBRP
  | .fdiv => 7  -- FDIVP
  | .fdivr => 6  -- FDIVRP

def numericForms (bits : Bits 11) : X87Numeric → List Form
  | .fld (.reg src) => onStack bits 0xD9 0 src
  | .fld (.mem (.short f) src) => inMemory bits (formatCode f + 1) 0 src  -- FILD
  | .fld (.mem .extended src) => inMemory bits 0xDB 5 src
  | .fld (.mem .int64 src) => inMemory bits 0xDF 5 src  -- FILD
  | .fld (.mem .bcd src) => inMemory bits 0xDF 4 src  -- FBLD
  | .fldConst .fldz => x87Fixed bits 0xD9 0xEE
  | .fldConst .fld1 => x87Fixed bits 0xD9 0xE8
  | .fldConst .fldpi => x87Fixed bits 0xD9 0xEB
  | .fldConst .fldl2t => x87Fixed bits 0xD9 0xE9
  | .fldConst .fldl2e => x87Fixed bits 0xD9 0xEA
  | .fldConst .fldlg2 => x87Fixed bits 0xD9 0xEC
  | .fldConst .fldln2 => x87Fixed bits 0xD9 0xED
  | .fst (.reg dst) => onStack bits 0xDD 2 dst
  | .fst (.mem f dst) => inMemory bits (formatCode f + 1) 2 dst  -- FIST
  | .fstp (.reg dst) =>
    onStack bits 0xDD 3 dst ++ onStack bits 0xDF 2 dst ++ onStack bits 0xDF 3 dst
  | .fstp (.mem (.short f) dst) => inMemory bits (formatCode f + 1) 3 dst  -- FISTP
  | .fstp (.mem .extended dst) => inMemory bits 0xDB 7 dst
  | .fstp (.mem .int64 dst) => inMemory bits 0xDF 7 dst  -- FISTP
  | .fstp (.mem .bcd dst) => inMemory bits 0xDF 6 dst  -- FBSTP
  | .fstpnce dst => onStack bits 0xD9 3 dst  -- FSTP
  | .fisttp .b16 dst => fisttp bits 0xDF dst
  | .fisttp .b32 dst => fisttp bits 0xDB dst
  | .fisttp .b64 dst => fisttp bits 0xDD dst
  | .fxch i => onStack bits 0xD9 1 i ++ onStack bits 0xDD 1 i ++ onStack bits 0xDF 1 i
  | .fcmov .below src => withCmov bits 0xDA 0 src  -- FCMOVB
  | .fcmov .equal src => withCmov bits 0xDA 1 src  -- FCMOVE
  | .fcmov .belowOrEqual src => withCmov bits 0xDA 2 src  -- FCMOVBE
  | .fcmov .unordered src => withCmov bits 0xDA 3 src  -- FCMOVU
  | .fcmov .notBelow src => withCmov bits 0xDB 0 src  -- FCMOVNB
  | .fcmov .notEqual src => withCmov bits 0xDB 1 src  -- FCMOVNE
  | .fcmov .notBelowOrEqual src => withCmov bits 0xDB 2 src  -- FCMOVNBE
  | .fcmov .notUnordered src => withCmov bits 0xDB 3 src  -- FCMOVNU
  | .arithSt0 o (.reg src) => onStack bits 0xD8 (st0Place o) src
  | .arithSt0 o (.mem f src) => inMemory bits (formatCode f) (st0Place o) src
  | .arithSti o dst .keep => onStack bits 0xDC (stiPlace o) dst
  | .arithSti o dst .pop => onStack bits 0xDE (stiPlace o) dst
  | .fcom (.reg src) .keep => onStack bits 0xD8 2 src ++ onStack bits 0xDC 2 src
  | .fcom (.reg src) .pop =>  -- FCOMP
    onStack bits 0xD8 3 src ++ onStack bits 0xDC 3 src ++ onStack bits 0xDE 2 src
  | .fcom (.mem f src) .keep => inMemory bits (formatCode f) 2 src  -- FICOM
  | .fcom (.mem f src) .pop => inMemory bits (formatCode f) 3 src  -- FCOMP FICOMP
  | .fucom src .keep => onStack bits 0xDD 4 src
  | .fucom src .pop => onStack bits 0xDD 5 src  -- FUCOMP
  | .fcompp .quiet => x87Fixed bits 0xDA 0xE9  -- FUCOMPP
  | .fcompp .signaling => x87Fixed bits 0xDE 0xD9
  | .fcomi .quiet src .keep => withCmov bits 0xDB 5 src  -- FUCOMI
  | .fcomi .quiet src .pop => withCmov bits 0xDF 5 src  -- FUCOMIP
  | .fcomi .signaling src .keep => withCmov bits 0xDB 6 src
  | .fcomi .signaling src .pop => withCmov bits 0xDF 6 src  -- FCOMIP
  | .fprem .fprem => x87Fixed bits 0xD9 0xF8
  | .fprem .fprem1 => x87Fixed bits 0xD9 0xF5
  | .trigonometric .fsin => x87Fixed bits 0xD9 0xFE
  | .trigonometric .fcos => x87Fixed bits 0xD9 0xFF
  | .trigonometric .fsincos => x87Fixed bits 0xD9 0xFB
  | .trigonometric .fptan => x87Fixed bits 0xD9 0xF2
  | .ffree target .keep => onStack bits 0xDD 0 target
  | .ffree target .pop => onStack bits 0xDF 0 target  -- FFREEP
  | .ftst => x87Fixed bits 0xD9 0xE4
  | .fxam => x87Fixed bits 0xD9 0xE5
  | .fabs => x87Fixed bits 0xD9 0xE1
  | .fchs => x87Fixed bits 0xD9 0xE0
  | .fsqrt => x87Fixed bits 0xD9 0xFA
  | .frndint => x87Fixed bits 0xD9 0xFC
  | .fscale => x87Fixed bits 0xD9 0xFD
  | .fxtract => x87Fixed bits 0xD9 0xF4
  | .f2xm1 => x87Fixed bits 0xD9 0xF0
  | .fyl2x => x87Fixed bits 0xD9 0xF1
  | .fyl2xp1 => x87Fixed bits 0xD9 0xF9
  | .fpatan => x87Fixed bits 0xD9 0xF3
  | .fincstp => x87Fixed bits 0xD9 0xF7
  | .fdecstp => x87Fixed bits 0xD9 0xF6
  | .fnop => x87Fixed bits 0xD9 0xD0

def x87Forms : X87Instr → List Form
  | .numeric bits i => numericForms bits i
  | .fldcw src => op 0xD9 [.memory, .digit 5] [mem src]
  | .fnstcw dst => op 0xD9 [.memory, .digit 7] [mem dst]
  | .fnstsw (some dst) => op 0xDD [.memory, .digit 7] [mem dst]
  | .fnstsw none => op 0xDF [.modrm 0xE0] []
  | .fldenv l src => op 0xD9 [.memory, .digit 4] [x87Layout l, mem src]
  | .fnstenv l dst => op 0xD9 [.memory, .digit 6] [x87Layout l, mem dst]
  | .frstor l src => op 0xDD [.memory, .digit 4] [x87Layout l, mem src]
  | .fnsave l dst => op 0xDD [.memory, .digit 6] [x87Layout l, mem dst]
  | .fninit => op 0xDB [.modrm 0xE3] []
  | .fnclex => op 0xDB [.modrm 0xE2] []
  | .fwait => op 0x9B [] []
  | .feni => op 0xDB [.modrm 0xE0] []
  | .fdisi => op 0xDB [.modrm 0xE1] []
  | .fsetpm => op 0xDB [.modrm 0xE4] []

end X86.Encode
