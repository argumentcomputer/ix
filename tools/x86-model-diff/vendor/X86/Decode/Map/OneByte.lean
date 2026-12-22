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
public import X86.Decode.GeneralField

/-! One-byte opcodes. SDM 2D Table A-2.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Decode
open Insn DecodeM Field

def row0x : List Line :=
  [ops 0x00 2 [] do  -- ADD
     return .arithmetic (.alu .add (← opSizeOrByte) (.inPlace (← rmwOperands regSource)) .set),
   ops 0x02 2 [] do  -- ADD
     return .arithmetic (.alu .add (← opSizeOrByte) (.inPlace (.reg (← reg) (← rmSource))) .set),
   ops 0x04 2 [] do  -- ADD
     let sz ← opSizeOrByte
     return .arithmetic (.alu .add sz (.inPlace (.reg (.low .rax) (.imm (← imm sz)))) .set),
   op 0x06 [.not64] do return .segment (.pushSeg (← stackOpSize) .es),  -- PUSH
   op 0x07 [.not64] do return .segment (.popSeg (← stackOpSize) .es),  -- POP
   ops 0x08 2 [] do  -- OR
     return .arithmetic (.alu .or (← opSizeOrByte) (.inPlace (← rmwOperands regSource)) .set),
   ops 0x0A 2 [] do  -- OR
     return .arithmetic (.alu .or (← opSizeOrByte) (.inPlace (.reg (← reg) (← rmSource))) .set),
   ops 0x0C 2 [] do  -- OR
     let sz ← opSizeOrByte
     return .arithmetic (.alu .or sz (.inPlace (.reg (.low .rax) (.imm (← imm sz)))) .set),
   op 0x0E [.not64] do return .segment (.pushSeg (← stackOpSize) .cs)]  -- PUSH

def row1x : List Line :=
  [ops 0x10 2 [] do  -- ADC
     return .arithmetic (.withCarry .adc (← opSizeOrByte) (.inPlace (← rmwOperands regSource))),
   ops 0x12 2 [] do  -- ADC
     return .arithmetic (.withCarry .adc (← opSizeOrByte) (.inPlace (.reg (← reg) (← rmSource)))),
   ops 0x14 2 [] do  -- ADC
     let sz ← opSizeOrByte
     return .arithmetic (.withCarry .adc sz (.inPlace (.reg (.low .rax) (.imm (← imm sz))))),
   op 0x16 [.not64] do return .segment (.pushSeg (← stackOpSize) .ss),  -- PUSH
   op 0x17 [.not64] do return .segment (.popSeg (← stackOpSize) .ss),  -- POP
   ops 0x18 2 [] do  -- SBB
     return .arithmetic (.withCarry .sbb (← opSizeOrByte) (.inPlace (← rmwOperands regSource))),
   ops 0x1A 2 [] do  -- SBB
     return .arithmetic (.withCarry .sbb (← opSizeOrByte) (.inPlace (.reg (← reg) (← rmSource)))),
   ops 0x1C 2 [] do  -- SBB
     let sz ← opSizeOrByte
     return .arithmetic (.withCarry .sbb sz (.inPlace (.reg (.low .rax) (.imm (← imm sz))))),
   op 0x1E [.not64] do return .segment (.pushSeg (← stackOpSize) .ds),  -- PUSH
   op 0x1F [.not64] do return .segment (.popSeg (← stackOpSize) .ds)]  -- POP

def row2x : List Line :=
  [ops 0x20 2 [] do  -- AND
     return .arithmetic (.alu .and (← opSizeOrByte) (.inPlace (← rmwOperands regSource)) .set),
   ops 0x22 2 [] do  -- AND
     return .arithmetic (.alu .and (← opSizeOrByte) (.inPlace (.reg (← reg) (← rmSource))) .set),
   ops 0x24 2 [] do  -- AND
     let sz ← opSizeOrByte
     return .arithmetic (.alu .and sz (.inPlace (.reg (.low .rax) (.imm (← imm sz)))) .set),
   op 0x27 [.not64] (pure (.arithmetic (.decimalAdjust .sum))),  -- DAA
   ops 0x28 2 [] do  -- SUB
     return .arithmetic (.alu .sub (← opSizeOrByte) (.inPlace (← rmwOperands regSource)) .set),
   ops 0x2A 2 [] do  -- SUB
     return .arithmetic (.alu .sub (← opSizeOrByte) (.inPlace (.reg (← reg) (← rmSource))) .set),
   ops 0x2C 2 [] do  -- SUB
     let sz ← opSizeOrByte
     return .arithmetic (.alu .sub sz (.inPlace (.reg (.low .rax) (.imm (← imm sz)))) .set),
   op 0x2F [.not64] (pure (.arithmetic (.decimalAdjust .difference)))]  -- DAS

def row3x : List Line :=
  [ops 0x30 2 [] do  -- XOR
     return .arithmetic (.alu .xor (← opSizeOrByte) (.inPlace (← rmwOperands regSource)) .set),
   ops 0x32 2 [] do  -- XOR
     return .arithmetic (.alu .xor (← opSizeOrByte) (.inPlace (.reg (← reg) (← rmSource))) .set),
   ops 0x34 2 [] do  -- XOR
     let sz ← opSizeOrByte
     return .arithmetic (.alu .xor sz (.inPlace (.reg (.low .rax) (.imm (← imm sz)))) .set),
   op 0x37 [.not64] (pure (.arithmetic (.asciiAdjust .sum))),  -- AAA
   ops 0x38 2 [] do return .arithmetic (.cmp (← opSizeOrByte) (← rmOperands regSource)),  -- CMP
   ops 0x3A 2 [] do return .arithmetic (.cmp (← opSizeOrByte) (.reg (← reg) (← rmSource))),  -- CMP
   ops 0x3C 2 [] do  -- CMP
     let sz ← opSizeOrByte
     return .arithmetic (.cmp sz (.reg (.low .rax) (.imm (← imm sz)))),
   op 0x3F [.not64] (pure (.arithmetic (.asciiAdjust .difference)))]  -- AAS

def row4x : List Line :=
  [ops 0x40 8 [.not64] do  -- INC
     return .arithmetic (.unary .inc (← opSize).size (.inPlace (.reg (← opcodeReg))) .set),
   ops 0x48 8 [.not64] do  -- DEC
     return .arithmetic (.unary .dec (← opSize).size (.inPlace (.reg (← opcodeReg))) .set)]

def row5x : List Line :=
  [ops 0x50 8 [] do return .stack (.push (← stackOpSize) (.reg (← opcodeReg))),  -- PUSH
   ops 0x58 8 [] do return .stack (.pop (← stackOpSize) (.reg (← opcodeReg)))]  -- POP

def row6x : List Line :=
  [op 0x60 [.not64] do return .stack (.pusha (← opSize16or32)),  -- PUSHA
   op 0x61 [.not64] do return .stack (.popa (← opSize16or32)),  -- POPA
   op 0x62 [.not64] do return .far (.bound (← opSize16or32) (← regGpr) (← mem)),  -- BOUND
   op 0x63 [.only64, .w .w1] do  -- MOVSXD
     return .move (.extend .signed .b64 (← regGpr) .b32 (← rm)),
   op 0x63 [.only64, .w .w0, .register] do  -- MOVSXD
     let sz ← opSize
     return .move (.extend .signed sz (← regGpr) (if sz == .b16 then .b16 else .b32) (← rm)),
   op 0x63 [.intel, .only64, .w .w0, .memory] do  -- MOVSXD
     let sz ← opSize
     return .move (.extend .signed sz (← regGpr) (if sz == .b16 then .b16 else .b32) (← rm)),
   -- From memory AMD reads 32 bits at every operand size.
   op 0x63 [.amd, .only64, .w .w0, .memory] do  -- MOVSXD
     return .move (.extend .signed (← opSize) (← regGpr) .b32 (← rm)),
   op 0x63 [.not64] do return .segment (.arpl (← rm) (← regGpr)),  -- ARPL
   op 0x68 [] do  -- PUSH
     let sz ← stackOpSize
     return .stack (.push sz (.imm (← imm sz.size))),
   op 0x69 [] do  -- IMUL
     let sz ← opSize
     return .arithmetic (.imulImm sz (← regGpr) (← rm) (← imm sz.size) .set),
   op 0x6A [] do  -- PUSH
     let sz ← stackOpSize
     return .stack (.push sz (.imm (← signedImm8 sz.size))),
   op 0x6B [] do  -- IMUL
     let sz ← opSize
     return .arithmetic (.imulImm sz (← regGpr) (← rm) (← signedImm8 sz.size) .set),
   ops 0x6C 2 [] do return .port (.ins (← portSize) (← addressSize) (← times)),  -- INS
   ops 0x6E 2 [] do  -- OUTS
     return .port (.outs (← portSize) (← dataSeg) (← addressSize) (← times))]

def row7x : List Line :=
  [ops 0x70 16 [] do return .branch (.jcc (← cond) (← branchOpSize) (← signedFor .b8))]  -- Jcc

def row8x : List Line :=
  [ops 0x80 2 [.digit 0] do  -- ADD
     return .arithmetic (.alu .add (← opSizeOrByte) (.inPlace (← rmwOperands fullImm)) .set),
   ops 0x80 2 [.digit 1] do  -- OR
     return .arithmetic (.alu .or (← opSizeOrByte) (.inPlace (← rmwOperands fullImm)) .set),
   ops 0x80 2 [.digit 2] do  -- ADC
     return .arithmetic (.withCarry .adc (← opSizeOrByte) (.inPlace (← rmwOperands fullImm))),
   ops 0x80 2 [.digit 3] do  -- SBB
     return .arithmetic (.withCarry .sbb (← opSizeOrByte) (.inPlace (← rmwOperands fullImm))),
   ops 0x80 2 [.digit 4] do  -- AND
     return .arithmetic (.alu .and (← opSizeOrByte) (.inPlace (← rmwOperands fullImm)) .set),
   ops 0x80 2 [.digit 5] do  -- SUB
     return .arithmetic (.alu .sub (← opSizeOrByte) (.inPlace (← rmwOperands fullImm)) .set),
   ops 0x80 2 [.digit 6] do  -- XOR
     return .arithmetic (.alu .xor (← opSizeOrByte) (.inPlace (← rmwOperands fullImm)) .set),
   ops 0x80 2 [.digit 7] do  -- CMP
     return .arithmetic (.cmp (← opSizeOrByte) (← rmOperands fullImm)),
   op 0x82 [.digit 0, .not64] do  -- ADD
     return .arithmetic (.alu .add .b8 (.inPlace (← rmwOperands fullImm)) .set),
   op 0x82 [.digit 1, .not64] do  -- OR
     return .arithmetic (.alu .or .b8 (.inPlace (← rmwOperands fullImm)) .set),
   op 0x82 [.digit 2, .not64] do  -- ADC
     return .arithmetic (.withCarry .adc .b8 (.inPlace (← rmwOperands fullImm))),
   op 0x82 [.digit 3, .not64] do  -- SBB
     return .arithmetic (.withCarry .sbb .b8 (.inPlace (← rmwOperands fullImm))),
   op 0x82 [.digit 4, .not64] do  -- AND
     return .arithmetic (.alu .and .b8 (.inPlace (← rmwOperands fullImm)) .set),
   op 0x82 [.digit 5, .not64] do  -- SUB
     return .arithmetic (.alu .sub .b8 (.inPlace (← rmwOperands fullImm)) .set),
   op 0x82 [.digit 6, .not64] do  -- XOR
     return .arithmetic (.alu .xor .b8 (.inPlace (← rmwOperands fullImm)) .set),
   op 0x82 [.digit 7, .not64] do return .arithmetic (.cmp .b8 (← rmOperands fullImm)),  -- CMP
   op 0x83 [.digit 0] do  -- ADD
     return .arithmetic (.alu .add (← opSize).size (.inPlace (← rmwOperands byteImm)) .set),
   op 0x83 [.digit 1] do  -- OR
     return .arithmetic (.alu .or (← opSize).size (.inPlace (← rmwOperands byteImm)) .set),
   op 0x83 [.digit 2] do  -- ADC
     return .arithmetic (.withCarry .adc (← opSize).size (.inPlace (← rmwOperands byteImm))),
   op 0x83 [.digit 3] do  -- SBB
     return .arithmetic (.withCarry .sbb (← opSize).size (.inPlace (← rmwOperands byteImm))),
   op 0x83 [.digit 4] do  -- AND
     return .arithmetic (.alu .and (← opSize).size (.inPlace (← rmwOperands byteImm)) .set),
   op 0x83 [.digit 5] do  -- SUB
     return .arithmetic (.alu .sub (← opSize).size (.inPlace (← rmwOperands byteImm)) .set),
   op 0x83 [.digit 6] do  -- XOR
     return .arithmetic (.alu .xor (← opSize).size (.inPlace (← rmwOperands byteImm)) .set),
   op 0x83 [.digit 7] do return .arithmetic (.cmp (← opSize).size (← rmOperands byteImm)),  -- CMP
   ops 0x84 2 [] do return .arithmetic (.test (← opSizeOrByte) (← rm) (← regSource)),  -- TEST
   ops 0x86 2 [] do return .exchange (.xchg (← opSizeOrByte) (← exchanged) (← reg)),  -- XCHG
   ops 0x88 2 [] do return .move (.mov (← opSizeOrByte) (← rmOperands regSource)),  -- MOV
   ops 0x8A 2 [] do return .move (.mov (← opSizeOrByte) (.reg (← reg) (← rmSource))),  -- MOV
   op 0x8C [] do return .segment (.movFromSeg (← regMem16) (← segReg)),  -- MOV
   op 0x8D [] do return .move (.lea (← opSize) (← regGpr) (← mem)),  -- LEA
   op 0x8E [] do return .segment (.movToSeg (← loadableSeg) (← rm)),  -- MOV
   op 0x8F [.digit 0] do return .stack (.pop (← stackOpSize) (← rm))]  -- POP

/-- On Intel F3 90 is PAUSE even with REX.B. -/
def row9x : List Line :=
  [reserved .pauseWithRexInvalid <| op 0x90 [.amd, .mandatory .pF3, .rexB] do  -- XCHG
     return .exchange (.xchg (← opSize).size (.reg (← opcodeReg)) (.low .rax)),
   op 0x90 [.noRep, .rexB] do  -- XCHG
     return .exchange (.xchg (← opSize).size (.reg (← opcodeReg)) (.low .rax)),
   op 0x90 [.mandatory .pF2, .rexB] do  -- XCHG
     return .exchange (.xchg (← opSize).size (.reg (← opcodeReg)) (.low .rax)),
   reserved .pauseWithRexInvalid <|
     op 0x90 [.mandatory .pF3, .rexB] (pure (.cache .pause)),  -- PAUSE
   op 0x90 [.mandatory .pF3] (pure (.cache .pause)),  -- PAUSE
   op 0x90 [] (pure (.move .nop)),  -- NOP
   ops 0x91 7 [] do  -- XCHG
     return .exchange (.xchg (← opSize).size (.reg (← opcodeReg)) (.low .rax)),
   op 0x98 [] do  -- CBW CWDE CDQE
     let sz ← opSize
     return .move (.extend .signed sz .rax (halfOf sz) (.reg (.low .rax))),
   op 0x99 [] do return .move (.cwd (← opSize)),  -- CWD CDQ CQO
   op 0x9A [.not64] do  -- CALL
     let sz ← opSize
     return .far (.callFar sz (← farConstant sz.size)),
   op 0x9B [] (pure (.x87 .fwait)),  -- FWAIT
   op 0x9C [] do return .flag (.pushf (← stackOpSize)),  -- PUSHF
   op 0x9D [] do return .flag (.popf (← stackOpSize)),  -- POPF
   -- Only 64-bit mode needs the feature.
   op 0x9E [.has .lahf] (pure (.flag .sahf)),  -- SAHF
   op 0x9E [.not64] (pure (.flag .sahf)),  -- SAHF
   op 0x9F [.has .lahf] (pure (.flag .lahf)),  -- LAHF
   op 0x9F [.not64] (pure (.flag .lahf))]  -- LAHF

def rowAx : List Line :=
  [ops 0xA0 2 [.noRex2] do  -- MOV
     return .move (.mov (← opSizeOrByte) (.reg (.low .rax) (.mem (← moffs)))),
   op 0xA1 [.mandatory .np, .rex2, .w .w0] do  -- JMPABS
     require (!(← head).prefix67)
     return .branch (.jmpabs (← unsigned 64)),
   ops 0xA2 2 [] do  -- MOV
     return .move (.mov (← opSizeOrByte) (.mem (← moffs) (.reg (.low .rax)))),
   ops 0xA4 2 [] do  -- MOVS
     return .string ⟨.movs (← dataSeg) (← times), ← opSizeOrByte, ← addressSize⟩,
   ops 0xA6 2 [] do  -- CMPS
     return .string ⟨.cmps (← dataSeg) (← rep), ← opSizeOrByte, ← addressSize⟩,
   ops 0xA8 2 [] do  -- TEST
     let sz ← opSizeOrByte
     return .arithmetic (.test sz (.reg (.low .rax)) (.imm (← imm sz))),
   ops 0xAA 2 [] do return .string ⟨.stos (← times), ← opSizeOrByte, ← addressSize⟩,  -- STOS
   ops 0xAC 2 [] do  -- LODS
     return .string ⟨.lods (← dataSeg) (← times), ← opSizeOrByte, ← addressSize⟩,
   ops 0xAE 2 [] do return .string ⟨.scas (← rep), ← opSizeOrByte, ← addressSize⟩]  -- SCAS

def rowBx : List Line :=
  [ops 0xB0 8 [] do return .move (.mov .b8 (.reg (← opcodeReg) (.imm (← unsigned 8)))),  -- MOV
   ops 0xB8 8 [] do  -- MOV
     let sz ← opSize
     return .move (.mov sz.size (.reg (← opcodeReg) (.imm (← unsigned sz.bits))))]

def rowCx : List Line :=
  [ops 0xC0 2 [.digit 0] do  -- ROL
     return .shift (.shift .rol (← opSizeOrByte) (.inPlace (← rm)) (.imm (← imm8)) .set),
   ops 0xC0 2 [.digit 1] do  -- ROR
     return .shift (.shift .ror (← opSizeOrByte) (.inPlace (← rm)) (.imm (← imm8)) .set),
   ops 0xC0 2 [.digit 2] do  -- RCL
     return .shift (.carryRotate .left (← opSizeOrByte) (.inPlace (← rm)) (.imm (← imm8))),
   ops 0xC0 2 [.digit 3] do  -- RCR
     return .shift (.carryRotate .right (← opSizeOrByte) (.inPlace (← rm)) (.imm (← imm8))),
   ops 0xC0 2 [.digit 4] do  -- SHL
     return .shift (.shift .shl (← opSizeOrByte) (.inPlace (← rm)) (.imm (← imm8)) .set),
   ops 0xC0 2 [.digit 5] do  -- SHR
     return .shift (.shift .shr (← opSizeOrByte) (.inPlace (← rm)) (.imm (← imm8)) .set),
   ops 0xC0 2 [.digit 6] do  -- SHL
     return .shift (.shift .shl (← opSizeOrByte) (.inPlace (← rm)) (.imm (← imm8)) .set),
   ops 0xC0 2 [.digit 7] do  -- SAR
     return .shift (.shift .sar (← opSizeOrByte) (.inPlace (← rm)) (.imm (← imm8)) .set),
   op 0xC2 [] do return .branch (.ret (← branchOpSize) (← unsigned 16)),  -- RET
   op 0xC3 [] do return .branch (.ret (← branchOpSize) 0#16),  -- RET
   op 0xC4 [.not64] do return .segment (.loadFar (← opSize) .es (← regGpr) (← mem)),  -- LES
   op 0xC5 [.not64] do return .segment (.loadFar (← opSize) .ds (← regGpr) (← mem)),  -- LDS
   ops 0xC6 2 [.digit 0] do return .move (.mov (← opSizeOrByte) (← rmOperands fullImm)),  -- MOV
   op 0xC6 [.modrm 0xF8, .has .rtm] do return .tsx (.xabort (← imm8)),  -- XABORT
   op 0xC7 [.modrm 0xF8, .has .rtm] do  -- XBEGIN
     return .tsx (.xbegin (← signedFor (← opSize).size)),
   op 0xC8 [] do return .stack (.enter (← stackOpSize) (← unsigned 16) (← imm8)),  -- ENTER
   op 0xC9 [] do return .stack (.leave (← stackOpSize)),  -- LEAVE
   op 0xCA [] do return .far (.retFar (← opSize) (← unsigned 16)),  -- RET
   op 0xCB [] do return .far (.retFar (← opSize) 0#16),  -- RET
   op 0xCC [] (pure (.far .int3)),  -- INT3
   op 0xCD [] do return .far (.int (← imm8)),  -- INT
   op 0xCE [.not64] (pure (.far .into)),  -- INTO
   op 0xCF [] do return .far (.iret (← opSize))]  -- IRET

def rowDx : List Line :=
  [ops 0xD0 2 [.digit 0] do  -- ROL
     return .shift (.shift .rol (← opSizeOrByte) (.inPlace (← rm)) (.imm 1#8) .set),
   ops 0xD0 2 [.digit 1] do  -- ROR
     return .shift (.shift .ror (← opSizeOrByte) (.inPlace (← rm)) (.imm 1#8) .set),
   ops 0xD0 2 [.digit 2] do  -- RCL
     return .shift (.carryRotate .left (← opSizeOrByte) (.inPlace (← rm)) (.imm 1#8)),
   ops 0xD0 2 [.digit 3] do  -- RCR
     return .shift (.carryRotate .right (← opSizeOrByte) (.inPlace (← rm)) (.imm 1#8)),
   ops 0xD0 2 [.digit 4] do  -- SHL
     return .shift (.shift .shl (← opSizeOrByte) (.inPlace (← rm)) (.imm 1#8) .set),
   ops 0xD0 2 [.digit 5] do  -- SHR
     return .shift (.shift .shr (← opSizeOrByte) (.inPlace (← rm)) (.imm 1#8) .set),
   ops 0xD0 2 [.digit 6] do  -- SHL
     return .shift (.shift .shl (← opSizeOrByte) (.inPlace (← rm)) (.imm 1#8) .set),
   ops 0xD0 2 [.digit 7] do  -- SAR
     return .shift (.shift .sar (← opSizeOrByte) (.inPlace (← rm)) (.imm 1#8) .set),
   ops 0xD2 2 [.digit 0] do  -- ROL
     return .shift (.shift .rol (← opSizeOrByte) (.inPlace (← rm)) .cl .set),
   ops 0xD2 2 [.digit 1] do  -- ROR
     return .shift (.shift .ror (← opSizeOrByte) (.inPlace (← rm)) .cl .set),
   ops 0xD2 2 [.digit 2] do  -- RCL
     return .shift (.carryRotate .left (← opSizeOrByte) (.inPlace (← rm)) .cl),
   ops 0xD2 2 [.digit 3] do  -- RCR
     return .shift (.carryRotate .right (← opSizeOrByte) (.inPlace (← rm)) .cl),
   ops 0xD2 2 [.digit 4] do  -- SHL
     return .shift (.shift .shl (← opSizeOrByte) (.inPlace (← rm)) .cl .set),
   ops 0xD2 2 [.digit 5] do  -- SHR
     return .shift (.shift .shr (← opSizeOrByte) (.inPlace (← rm)) .cl .set),
   ops 0xD2 2 [.digit 6] do  -- SHL
     return .shift (.shift .shl (← opSizeOrByte) (.inPlace (← rm)) .cl .set),
   ops 0xD2 2 [.digit 7] do  -- SAR
     return .shift (.shift .sar (← opSizeOrByte) (.inPlace (← rm)) .cl .set),
   op 0xD4 [.not64] do return .arithmetic (.aam (← imm8)),  -- AAM
   op 0xD5 [.not64] do return .arithmetic (.aad (← imm8)),  -- AAD
   op 0xD6 [.only64] (pure (.move .ud2)),  -- UDB
   op 0xD6 [.not64] (pure (.flag .salc)),  -- SALC
   op 0xD7 [] do return .move (.xlat (← dataSeg) (← addressSize))]  -- XLAT

/-- On AMD F3 makes E0 LOOPE, and F2 makes E1 LOOPNE. -/
def rowEx : List Line :=
  [op 0xE0 [.amd, .mandatory .pF3] do
     return .branch (.loop .loope (← addressSize) (← branchOpSize) (← signedFor .b8)),
   op 0xE0 [] do  -- LOOPNE
     return .branch (.loop .loopne (← addressSize) (← branchOpSize) (← signedFor .b8)),
   op 0xE1 [.amd, .mandatory .pF2] do
     return .branch (.loop .loopne (← addressSize) (← branchOpSize) (← signedFor .b8)),
   op 0xE1 [] do  -- LOOPE
     return .branch (.loop .loope (← addressSize) (← branchOpSize) (← signedFor .b8)),
   op 0xE2 [] do  -- LOOP
     return .branch (.loop .loop (← addressSize) (← branchOpSize) (← signedFor .b8)),
   op 0xE3 [] do  -- JRCXZ JCXZ JECXZ
     return .branch (.jrcxz (← addressSize) (← branchOpSize) (← signedFor .b8)),
   ops 0xE4 2 [] do return .port (.inPort (← portSize) (some (← imm8))),  -- IN
   ops 0xE6 2 [] do return .port (.outPort (← portSize) (some (← imm8))),  -- OUT
   op 0xE8 [] do  -- CALL
     let sz ← branchOpSize
     return .branch (.call sz (← signedFor sz.size)),
   op 0xE9 [] do  -- JMP
     let sz ← branchOpSize
     return .branch (.jmp sz (← signedFor sz.size)),
   op 0xEA [.not64] do  -- JMP
     let sz ← opSize
     return .far (.jmpFar sz (← farConstant sz.size)),
   op 0xEB [] do return .branch (.jmp (← branchOpSize) (← signedFor .b8)),  -- JMP
   ops 0xEC 2 [] do return .port (.inPort (← portSize) none),  -- IN
   ops 0xEE 2 [] do return .port (.outPort (← portSize) none)]  -- OUT

def rowFx : List Line :=
  [op 0xF1 [] (pure (.far .int1)),  -- INT1
   op 0xF4 [] (pure (.privileged .hlt)),  -- HLT
   op 0xF5 [] (pure (.flag .cmc)),  -- CMC
   ops 0xF6 2 [.digit 0] do return .arithmetic (.test (← opSizeOrByte) (← rm) (← fullImm)),  -- TEST
   ops 0xF6 2 [.digit 1] do return .arithmetic (.test (← opSizeOrByte) (← rm) (← fullImm)),  -- TEST
   ops 0xF6 2 [.digit 2] do  -- NOT
     return .arithmetic (.not (← opSizeOrByte) (.inPlace (← rmwDest))),
   ops 0xF6 2 [.digit 3] do  -- NEG
     return .arithmetic (.unary .neg (← opSizeOrByte) (.inPlace (← rmwDest)) .set),
   ops 0xF6 2 [.digit 4] do  -- MUL
     return .arithmetic (.mul .unsigned (← opSizeOrByte) (← rm) .set),
   ops 0xF6 2 [.digit 5] do return .arithmetic (.mul .signed (← opSizeOrByte) (← rm) .set),  -- IMUL
   ops 0xF6 2 [.digit 6] do  -- DIV
     return .arithmetic (.div .unsigned (← opSizeOrByte) (← rm) .set),
   ops 0xF6 2 [.digit 7] do return .arithmetic (.div .signed (← opSizeOrByte) (← rm) .set),  -- IDIV
   op 0xF8 [] (pure (.flag .clc)),  -- CLC
   op 0xF9 [] (pure (.flag .stc)),  -- STC
   op 0xFA [] (pure (.flag .cli)),  -- CLI
   op 0xFB [] (pure (.flag .sti)),  -- STI
   op 0xFC [] (pure (.flag .cld)),  -- CLD
   op 0xFD [] (pure (.flag .std)),  -- STD
   ops 0xFE 2 [.digit 0] do  -- INC
     return .arithmetic (.unary .inc (← opSizeOrByte) (.inPlace (← rmwDest)) .set),
   ops 0xFE 2 [.digit 1] do  -- DEC
     return .arithmetic (.unary .dec (← opSizeOrByte) (.inPlace (← rmwDest)) .set),
   op 0xFF [.digit 2] do  -- CALL
     return .branch (.callIndirect (← tracking) (← branchOpSize) (← rm)),
   op 0xFF [.digit 3] do return .far (.callFar (← opSize) (.mem (← mem))),  -- CALL
   op 0xFF [.digit 4] do return .branch (.jmpIndirect (← tracking) (← branchOpSize) (← rm)),  -- JMP
   op 0xFF [.digit 5] do return .far (.jmpFar (← opSize) (.mem (← mem))),  -- JMP
   op 0xFF [.digit 6] do return .stack (.push (← stackOpSize) (← rmSource))]  -- PUSH

def oneByteLines : List Line :=
  row0x ++ row1x ++ row2x ++ row3x ++ row4x ++ row5x ++ row6x ++ row7x ++ row8x ++ row9x ++
  rowAx ++ rowBx ++ rowCx ++ rowDx ++ rowEx ++ rowFx

end X86.Decode
