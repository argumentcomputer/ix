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

/-! EVEX map 4: legacy instructions with the features of APX. APX 3.1.5.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Decode
open Insn DecodeM Field

def row040x : List Line :=
  [promoted 0x0400 2 [] do  -- ADD
     return .arithmetic
       (.alu .add (← opSizeOrByte) (← nddOperands (← rmOperands regSource)) (← flagEffect)),
   promoted 0x0402 2 [] do  -- ADD
     return .arithmetic
       (.alu .add (← opSizeOrByte) (← nddOperands (.reg (← reg) (← rmSource))) (← flagEffect)),
   promoted 0x0408 2 [] do  -- OR
     return .arithmetic
       (.alu .or (← opSizeOrByte) (← nddOperands (← rmOperands regSource)) (← flagEffect)),
   promoted 0x040A 2 [] do  -- OR
     return .arithmetic
       (.alu .or (← opSizeOrByte) (← nddOperands (.reg (← reg) (← rmSource))) (← flagEffect))]

def row041x : List Line :=
  [promoted 0x0410 2 [] do  -- ADC
     return .arithmetic (.withCarry .adc (← opSizeOrByte) (← nddOperands (← rmOperands regSource))),
   promoted 0x0412 2 [] do  -- ADC
     return .arithmetic
       (.withCarry .adc (← opSizeOrByte) (← nddOperands (.reg (← reg) (← rmSource)))),
   promoted 0x0418 2 [] do  -- SBB
     return .arithmetic (.withCarry .sbb (← opSizeOrByte) (← nddOperands (← rmOperands regSource))),
   promoted 0x041A 2 [] do  -- SBB
     return .arithmetic
       (.withCarry .sbb (← opSizeOrByte) (← nddOperands (.reg (← reg) (← rmSource))))]

def row042x : List Line :=
  [promoted 0x0420 2 [] do  -- AND
     return .arithmetic
       (.alu .and (← opSizeOrByte) (← nddOperands (← rmOperands regSource)) (← flagEffect)),
   promoted 0x0422 2 [] do  -- AND
     return .arithmetic
       (.alu .and (← opSizeOrByte) (← nddOperands (.reg (← reg) (← rmSource))) (← flagEffect)),
   promoted 0x0424 1 [] do  -- SHLD
     return .shift
       (.doubleShift .left (← opSize) (← ndd rm) (← regGpr) (.imm (← imm8)) (← flagEffect)),
   promoted 0x0428 2 [] do  -- SUB
     return .arithmetic
       (.alu .sub (← opSizeOrByte) (← nddOperands (← rmOperands regSource)) (← flagEffect)),
   promoted 0x042A 2 [] do  -- SUB
     return .arithmetic
       (.alu .sub (← opSizeOrByte) (← nddOperands (.reg (← reg) (← rmSource))) (← flagEffect)),
   promoted 0x042C 1 [] do  -- SHRD
     return .shift
       (.doubleShift .right (← opSize) (← ndd rm) (← regGpr) (.imm (← imm8)) (← flagEffect))]

def row043x : List Line :=
  [promoted 0x0430 2 [] do  -- XOR
     return .arithmetic
       (.alu .xor (← opSizeOrByte) (← nddOperands (← rmOperands regSource)) (← flagEffect)),
   promoted 0x0432 2 [] do  -- XOR
     return .arithmetic
       (.alu .xor (← opSizeOrByte) (← nddOperands (.reg (← reg) (← rmSource))) (← flagEffect)),
   promoted 0x0438 2 [] do  -- CCMPscc
     let sz ← opSizeOrByte
     let v ← rmOperands regSource
     return .arithmetic (.ccmp (← dfv) sz v),
   promoted 0x043A 2 [] do  -- CCMPscc
     let sz ← opSizeOrByte
     let left ← reg
     let right ← rmSource
     return .arithmetic (.ccmp (← dfv) sz (.reg left right))]

def row044x : List Line :=
  [promoted 0x0440 16 [] do return .move (← promotedMove (← cond) (← opSize)),  -- CFCMOVcc CMOVcc
   map4 0x0440 16 [.mandatory .pF2, .has .apxNciNddNf] do return .bitOps (← setOrSetzu)]  -- SETcc

def row046x : List Line :=
  [map4 0x0460 1 [.noRep, .has .movbe] do  -- MOVBE
     return .move (.movbeLoad (← opSize) (← regGpr) (← rm)),
   map4 0x0461 1 [.noRep, .has .movbe] do return .move (← movbeStore (← opSize)),  -- MOVBE
   map4 0x0465 1 [.mandatory .p66, .memory, .has .cetSs] do  -- WRUSS
     return .cet (.wruss (← opSize32or64) (← mem) (← regGpr)),
   map4 0x0466 1 [.mandatory .p66, .has .adx] do  -- ADCX
     return .arithmetic (.adx .adcx (← opSize32or64) (← gprDest) (← rm)),
   map4 0x0466 1 [.mandatory .pF3, .has .adx] do  -- ADOX
     return .arithmetic (.adx .adox (← opSize32or64) (← gprDest) (← rm)),
   map4 0x0466 1 [.mandatory .np, .memory, .has .cetSs] do  -- WRSS
     return .cet (.wrss (← opSize32or64) (← mem) (← regGpr)),
   promoted 0x0469 1 [] do return .arithmetic (← multiplyBy imm (← opSize)),  -- IMUL
   promoted 0x046B 1 [] do return .arithmetic (← multiplyBy signedImm8 (← opSize))]  -- IMUL

def row048x : List Line :=
  [promoted 0x0480 2 [.digit 0] do  -- ADD
     return .arithmetic
       (.alu .add (← opSizeOrByte) (← nddOperands (← rmOperands fullImm)) (← flagEffect)),
   promoted 0x0480 2 [.digit 1] do  -- OR
     return .arithmetic
       (.alu .or (← opSizeOrByte) (← nddOperands (← rmOperands fullImm)) (← flagEffect)),
   promoted 0x0480 2 [.digit 2] do  -- ADC
     return .arithmetic (.withCarry .adc (← opSizeOrByte) (← nddOperands (← rmOperands fullImm))),
   promoted 0x0480 2 [.digit 3] do  -- SBB
     return .arithmetic (.withCarry .sbb (← opSizeOrByte) (← nddOperands (← rmOperands fullImm))),
   promoted 0x0480 2 [.digit 4] do  -- AND
     return .arithmetic
       (.alu .and (← opSizeOrByte) (← nddOperands (← rmOperands fullImm)) (← flagEffect)),
   promoted 0x0480 2 [.digit 5] do  -- SUB
     return .arithmetic
       (.alu .sub (← opSizeOrByte) (← nddOperands (← rmOperands fullImm)) (← flagEffect)),
   promoted 0x0480 2 [.digit 6] do  -- XOR
     return .arithmetic
       (.alu .xor (← opSizeOrByte) (← nddOperands (← rmOperands fullImm)) (← flagEffect)),
   promoted 0x0480 2 [.digit 7] do  -- CCMPscc
     let sz ← opSizeOrByte
     let v ← rmOperands fullImm
     return .arithmetic (.ccmp (← dfv) sz v),
   promoted 0x0483 1 [.digit 0] do  -- ADD
     return .arithmetic
       (.alu .add (← opSize).size (← nddOperands (← rmOperands byteImm)) (← flagEffect)),
   promoted 0x0483 1 [.digit 1] do  -- OR
     return .arithmetic
       (.alu .or (← opSize).size (← nddOperands (← rmOperands byteImm)) (← flagEffect)),
   promoted 0x0483 1 [.digit 2] do  -- ADC
     return .arithmetic (.withCarry .adc (← opSize).size (← nddOperands (← rmOperands byteImm))),
   promoted 0x0483 1 [.digit 3] do  -- SBB
     return .arithmetic (.withCarry .sbb (← opSize).size (← nddOperands (← rmOperands byteImm))),
   promoted 0x0483 1 [.digit 4] do  -- AND
     return .arithmetic
       (.alu .and (← opSize).size (← nddOperands (← rmOperands byteImm)) (← flagEffect)),
   promoted 0x0483 1 [.digit 5] do  -- SUB
     return .arithmetic
       (.alu .sub (← opSize).size (← nddOperands (← rmOperands byteImm)) (← flagEffect)),
   promoted 0x0483 1 [.digit 6] do  -- XOR
     return .arithmetic
       (.alu .xor (← opSize).size (← nddOperands (← rmOperands byteImm)) (← flagEffect)),
   promoted 0x0483 1 [.digit 7] do  -- CCMPscc
     let sz ← opSize
     let v ← rmOperands byteImm
     return .arithmetic (.ccmp (← dfv) sz.size v),
   promoted 0x0484 2 [] do  -- CTESTscc
     let sz ← opSizeOrByte
     let left ← rm
     let right ← regSource
     return .arithmetic (.ctest (← dfv) sz left right),
   promoted 0x0488 1 [.has .popcnt] do  -- POPCNT
     return .bitOps (.popcnt (← opSize) (← regGpr) (← rm) (← flagEffect)),
   map4 0x048A 1 [.only64, .noRep, .w .w0, .has .movrs] do  -- MOVRS
     return .move (.movrs (← opSizeOrByte) (← reg) (← mem)),
   map4 0x048B 1 [.only64, .noRep, .has .movrs] do  -- MOVRS
     return .move (.movrs (← opSizeOrByte) (← reg) (← mem)),
   given [.mandatory .np, .register, .digit 0] <| map4 0x048F 1 [] do  -- POP2
     let (first, second) ← registerPair
     require (first != second)
     return .stack (.pop2 first second)]

def row04Ax : List Line :=
  [promoted 0x04A5 1 [] do  -- SHLD
     return .shift (.doubleShift .left (← opSize) (← ndd rm) (← regGpr) .cl (← flagEffect)),
   promoted 0x04AD 1 [] do  -- SHRD
     return .shift (.doubleShift .right (← opSize) (← ndd rm) (← regGpr) .cl (← flagEffect)),
   promoted 0x04AF 1 [] do  -- IMUL
     return .arithmetic (.imul (← opSize) (← gprDest) (← rm) (← flagEffect))]

def row04Cx : List Line :=
  [promoted 0x04C0 2 [.digit 0] do  -- ROL
     return .shift (.shift .rol (← opSizeOrByte) (← ndd rm) (.imm (← imm8)) (← flagEffect)),
   promoted 0x04C0 2 [.digit 1] do  -- ROR
     return .shift (.shift .ror (← opSizeOrByte) (← ndd rm) (.imm (← imm8)) (← flagEffect)),
   promoted 0x04C0 2 [.digit 2] do  -- RCL
     return .shift (.carryRotate .left (← opSizeOrByte) (← ndd rm) (.imm (← imm8))),
   promoted 0x04C0 2 [.digit 3] do  -- RCR
     return .shift (.carryRotate .right (← opSizeOrByte) (← ndd rm) (.imm (← imm8))),
   promoted 0x04C0 2 [.digit 4] do  -- SHL
     return .shift (.shift .shl (← opSizeOrByte) (← ndd rm) (.imm (← imm8)) (← flagEffect)),
   promoted 0x04C0 2 [.digit 5] do  -- SHR
     return .shift (.shift .shr (← opSizeOrByte) (← ndd rm) (.imm (← imm8)) (← flagEffect)),
   promoted 0x04C0 2 [.digit 6] do  -- SHL
     return .shift (.shift .shl (← opSizeOrByte) (← ndd rm) (.imm (← imm8)) (← flagEffect)),
   promoted 0x04C0 2 [.digit 7] do  -- SAR
     return .shift (.shift .sar (← opSizeOrByte) (← ndd rm) (.imm (← imm8)) (← flagEffect))]

def row04Dx : List Line :=
  [promoted 0x04D0 2 [.digit 0] do  -- ROL
     return .shift (.shift .rol (← opSizeOrByte) (← ndd rm) (.imm 1#8) (← flagEffect)),
   promoted 0x04D0 2 [.digit 1] do  -- ROR
     return .shift (.shift .ror (← opSizeOrByte) (← ndd rm) (.imm 1#8) (← flagEffect)),
   promoted 0x04D0 2 [.digit 2] do  -- RCL
     return .shift (.carryRotate .left (← opSizeOrByte) (← ndd rm) (.imm 1#8)),
   promoted 0x04D0 2 [.digit 3] do  -- RCR
     return .shift (.carryRotate .right (← opSizeOrByte) (← ndd rm) (.imm 1#8)),
   promoted 0x04D0 2 [.digit 4] do  -- SHL
     return .shift (.shift .shl (← opSizeOrByte) (← ndd rm) (.imm 1#8) (← flagEffect)),
   promoted 0x04D0 2 [.digit 5] do  -- SHR
     return .shift (.shift .shr (← opSizeOrByte) (← ndd rm) (.imm 1#8) (← flagEffect)),
   promoted 0x04D0 2 [.digit 6] do  -- SHL
     return .shift (.shift .shl (← opSizeOrByte) (← ndd rm) (.imm 1#8) (← flagEffect)),
   promoted 0x04D0 2 [.digit 7] do  -- SAR
     return .shift (.shift .sar (← opSizeOrByte) (← ndd rm) (.imm 1#8) (← flagEffect)),
   promoted 0x04D2 2 [.digit 0] do  -- ROL
     return .shift (.shift .rol (← opSizeOrByte) (← ndd rm) .cl (← flagEffect)),
   promoted 0x04D2 2 [.digit 1] do  -- ROR
     return .shift (.shift .ror (← opSizeOrByte) (← ndd rm) .cl (← flagEffect)),
   promoted 0x04D2 2 [.digit 2] do  -- RCL
     return .shift (.carryRotate .left (← opSizeOrByte) (← ndd rm) .cl),
   promoted 0x04D2 2 [.digit 3] do  -- RCR
     return .shift (.carryRotate .right (← opSizeOrByte) (← ndd rm) .cl),
   promoted 0x04D2 2 [.digit 4] do  -- SHL
     return .shift (.shift .shl (← opSizeOrByte) (← ndd rm) .cl (← flagEffect)),
   promoted 0x04D2 2 [.digit 5] do  -- SHR
     return .shift (.shift .shr (← opSizeOrByte) (← ndd rm) .cl (← flagEffect)),
   promoted 0x04D2 2 [.digit 6] do  -- SHL
     return .shift (.shift .shl (← opSizeOrByte) (← ndd rm) .cl (← flagEffect)),
   promoted 0x04D2 2 [.digit 7] do  -- SAR
     return .shift (.shift .sar (← opSizeOrByte) (← ndd rm) .cl (← flagEffect))]

def row04Fx : List Line :=
  [map4 0x04F0 2 [.noRep, .has .sse42] do  -- CRC32
     return .bitOps (.crc32 (← opSizeOrByte) (← regGpr) (← rm)),
   map4 0x04F0 1 [.mandatory .pF3, .has .vmx, .memory] do  -- INVEPT
     return .vmx (.invept (← regGpr) (← mem)),
   map4 0x04F1 1 [.mandatory .pF3, .has .vmx, .memory] do  -- INVVPID
     return .vmx (.invvpid (← regGpr) (← mem)),
   map4 0x04F2 1 [.mandatory .pF3, .memory, .has .invpcid] do  -- INVPCID
     return .privileged (.invpcid (← regGpr) (← mem)),
   promoted 0x04F4 1 [.has .bmi1] do  -- TZCNT
     return .bitOps (.countZeros .low (← opSize) (← regGpr) (← rm) (← flagEffect)),
   promoted 0x04F5 1 [.has .lzcnt] do  -- LZCNT
     return .bitOps (.countZeros .high (← opSize) (← regGpr) (← rm) (← flagEffect)),
   promoted 0x04F6 2 [.digit 0] do  -- CTESTscc
     let sz ← opSizeOrByte
     let left ← rm
     let right ← fullImm
     return .arithmetic (.ctest (← dfv) sz left right),
   promoted 0x04F6 2 [.digit 1] do  -- CTESTscc
     let sz ← opSizeOrByte
     let left ← rm
     let right ← fullImm
     return .arithmetic (.ctest (← dfv) sz left right),
   promoted 0x04F6 2 [.digit 2] do  -- NOT
     return .arithmetic (.not (← opSizeOrByte) (← ndd rmwDest)),
   promoted 0x04F6 2 [.digit 3] do  -- NEG
     return .arithmetic (.unary .neg (← opSizeOrByte) (← ndd rmwDest) (← flagEffect)),
   promoted 0x04F6 2 [.digit 4] do  -- MUL
     return .arithmetic (.mul .unsigned (← opSizeOrByte) (← rm) (← flagEffect)),
   promoted 0x04F6 2 [.digit 5] do  -- IMUL
     return .arithmetic (.mul .signed (← opSizeOrByte) (← rm) (← flagEffect)),
   promoted 0x04F6 2 [.digit 6] do  -- DIV
     return .arithmetic (.div .unsigned (← opSizeOrByte) (← rm) (← flagEffect)),
   promoted 0x04F6 2 [.digit 7] do  -- IDIV
     return .arithmetic (.div .signed (← opSizeOrByte) (← rm) (← flagEffect)),
   map4 0x04F8 1 [.mandatory .p66, .has .movdir64b] do  -- MOVDIR64B
     return .move (.movdir64b (← regGpr) (← mem)),
   map4 0x04F8 1 [.mandatory .pF2, .memory, .has .enqcmd] do  -- ENQCMD
     return .move (.enqcmd .enqcmd (← regGpr) (← mem)),
   map4 0x04F8 1 [.mandatory .pF3, .memory, .has .enqcmd] do  -- ENQCMDS
     return .move (.enqcmd .enqcmds (← regGpr) (← mem)),
   map4 0x04F8 1 [.only64, .mandatory .pF2, .w .w0, .register, .has .userMsr] do  -- URDMSR
     return .system (.urdmsr (← rmGpr) (← regSource)),
   map4 0x04F8 1 [.only64, .mandatory .pF3, .w .w0, .register, .has .userMsr] do  -- UWRMSR
     let src ← rmGpr
     return .system (.uwrmsr (← regSource) src),
   map4 0x04F9 1 [.mandatory .np, .has .movdiri] do  -- MOVDIRI
     return .move (.movdiri (← opSize32or64) (← mem) (← regGpr)),
   map4 0x04FC 1 [.mandatory .np, .has .raoInt] do  -- AADD
     return .exchange (.rao .aadd (← opSize32or64) (← mem) (← regGpr)),
   map4 0x04FC 1 [.mandatory .p66, .has .raoInt] do  -- AAND
     return .exchange (.rao .aand (← opSize32or64) (← mem) (← regGpr)),
   map4 0x04FC 1 [.mandatory .pF2, .has .raoInt] do  -- AOR
     return .exchange (.rao .aor (← opSize32or64) (← mem) (← regGpr)),
   map4 0x04FC 1 [.mandatory .pF3, .has .raoInt] do  -- AXOR
     return .exchange (.rao .axor (← opSize32or64) (← mem) (← regGpr)),
   promoted 0x04FE 2 [.digit 0] do  -- INC
     return .arithmetic (.unary .inc (← opSizeOrByte) (← ndd rmwDest) (← flagEffect)),
   promoted 0x04FE 2 [.digit 1] do  -- DEC
     return .arithmetic (.unary .dec (← opSizeOrByte) (← ndd rmwDest) (← flagEffect)),
   given [.mandatory .np, .register, .digit 6] <| map4 0x04FF 1 [] do  -- PUSH2
     let (first, second) ← registerPair
     return .stack (.push2 first second)]

def map4Lines : List Line :=
  row040x ++ row041x ++ row042x ++ row043x ++ row044x ++ row046x ++ row048x ++ row04Ax ++
  row04Cx ++ row04Dx ++ row04Fx

end X86.Decode
