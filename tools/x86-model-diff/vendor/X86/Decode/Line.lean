-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Decode.DecodeM
public import X86.Syntax.Instr

/-! An opcode map is a list of lines. A line names opcodes as the manuals write them (`0x0F38F9`),
the conditions that select it, and how to read the instruction. The first line that fits is used.
Comments give the mnemonics; PADDB also stands for VPADDB. -/

@[expose] public section
namespace X86.Decode
open Insn

inductive WBit
  | wig | w0 | w1
  /-- W is ignored outside 64-bit mode. -/
  | size32 | size64
  deriving DecidableEq

inductive When
  | mandatory (p : MandatoryPrefix)
  /-- Neither F2 nor F3. -/
  | noRep
  | w (bit : WBit)
  | rexB | locked | rex2 | noRex2 | apx
  /-- The `reg` field extends the opcode. -/
  | digit (n : Nat)
  /-- The whole ModRM byte extends the opcode. -/
  | modrm (byte : Nat)
  | register | memory
  | only64 | not64
  | lengthIn (lengths : List Length)
  | has (f : Feature)
  /-- The feature is needed for vectors shorter than 512 bits. -/
  | hasUnless512 (f : Feature)
  | avx10v2
  /-- The part of AVX10.2 that also has a feature of its own. -/
  | avx10Aux
  | amd | intel
  deriving DecidableEq

def WBit.holds : WBit → DecodeM Bool
  | .wig => pure true
  | .w0 => do return !(← DecodeM.head).w
  | .w1 => do return (← DecodeM.head).w
  | .size32 => do return !(← DecodeM.operand64)
  | .size64 => DecodeM.operand64

def When.holds : When → DecodeM Bool
  | .mandatory p => do return (← DecodeM.head).mandatory == p
  | .noRep => do return (← DecodeM.head).rep == .none
  | .w bit => bit.holds
  | .rexB => do return (← DecodeM.head).b != 0
  | .locked => do return (← DecodeM.head).lock
  | .rex2 => do return (← DecodeM.head).rex2
  | .noRex2 => do return !(← DecodeM.head).rex2
  | .apx => do return (← DecodeM.dialect).apx
  | .digit n => do return regOf (← DecodeM.modrm) == n
  | .modrm byte => do return (← DecodeM.modrm).toNat == byte
  | .register => DecodeM.isRegister
  | .memory => do return !(← DecodeM.isRegister)
  | .only64 => DecodeM.in64BitMode
  | .not64 => do return !(← DecodeM.in64BitMode)
  | .lengthIn lengths => do return (lengths.map Length.code).contains (← DecodeM.lengthCode)
  | .has f => DecodeM.has f
  | .hasUnless512 f => do return (← DecodeM.lengthCode) == 2 || (← DecodeM.has f)
  | .avx10v2 => do return 2 ≤ᵇ (← DecodeM.dialect).cpu.avx10Version
  | .avx10Aux => do
    let cpu := (← DecodeM.dialect).cpu
    pure (2 ≤ᵇ cpu.avx10Version || (cpu.has .avx10 && cpu.has .avx10Aux))
  | .amd => DecodeM.amd
  | .intel => do return !(← DecodeM.amd)

/-- One encoding of a line. -/
structure Variant where
  encoding : Encoding
  conditions : List When
  tuple : TupleType

/-- The `count` opcodes from `first`, their encodings and how their operands are read. -/
structure Line where
  (first count : Nat)
  variants : List Variant
  read : DecodeM Instr

def given (conditions : List When) (l : Line) : Line :=
  { l with variants := l.variants.map fun (v : Variant) =>
      { v with conditions := conditions ++ v.conditions } }

/-- A line that only some processors accept, or that the manuals leave open. -/
def lenient (d : Choice) (l : Line) : Line :=
  { l with read := do
      DecodeM.mayReject d
      l.read }

/-- A line that processors accept, though a manual reserves it. -/
def reserved (d : Choice) (l : Line) : Line :=
  { l with read := do
      DecodeM.reservedIf d true
      l.read }

/-! ## Legacy opcodes -/

def ops (first count : Nat) (conditions : List When) (read : DecodeM Instr) : Line :=
  ⟨first, count, [⟨.legacy, conditions, .unscaled⟩], read⟩

def op (code : Nat) : List When → DecodeM Instr → Line := ops code 1

/-- Legacy instructions in EVEX map 4. APX 3.1.5. -/
def map4 (first count : Nat) (conditions : List When) (read : DecodeM Instr) : Line :=
  ⟨first, count, [⟨.evex, .lengthIn [.v128] :: conditions, .unscaled⟩], read⟩

/-- The form in map 4 of a one-byte or 0F opcode. It takes no F2 or F3. -/
def promoted (first count : Nat) (conditions : List When) : DecodeM Instr → Line :=
  map4 first count (.noRep :: .has .apxNciNddNf :: conditions)

/-! Vector opcodes: one line for every encoding. -/

abbrev Encodings := MandatoryPrefix → List Variant

def vectors (p : MandatoryPrefix) (first count : Nat) (encodings : List Encodings)
    (read : DecodeM Instr) : Line :=
  ⟨first, count, encodings.flatMap fun e => e p, read⟩

def vector (p : MandatoryPrefix) (code : Nat) : List Encodings → DecodeM Instr → Line :=
  vectors p code 1

def variant (e : Encoding) (lengths : List Length) (needs : List Feature) (bit : WBit)
    (t : TupleType) :
    Encodings :=
  fun p => [⟨e, [.mandatory p, .w bit, .lengthIn lengths] ++ needs.map .has, t⟩]

def sse (needs : List Feature) : Encodings := variant .legacy [.v128] needs .wig .unscaled

/-- The MMX form has no prefix, whatever the line says. -/
def mmx (needs : List Feature) : Encodings := fun _ => sse needs .np

/-- The MMX forms that came with SSE need it or AMD's extensions to MMX. APM 5 PAVGB. -/
def mmxOfSse : Encodings := fun p => mmx [.sse] p ++ mmx [.mmxExt] p

def vex128 (needs : List Feature) (bit : WBit) : Encodings :=
  variant .vex [.v128] needs bit .unscaled

def vex256 (needs : List Feature) (bit : WBit) : Encodings :=
  variant .vex [.v256] needs bit .unscaled

def vex (needs : List Feature) (bit : WBit) : Encodings :=
  variant .vex [.v128, .v256] needs bit .unscaled

/-- AVX at 128 bits, AVX2 at 256. -/
def vexInt (bit : WBit) : Encodings := fun p => vex128 [.avx] bit p ++ vex256 [.avx2] bit p

def needing (c : When) (e : Encodings) : Encodings :=
  fun p => (e p).map fun (v : Variant) => { v with conditions := v.conditions ++ [c] }

/-- A VEX instruction that APX also encodes with EVEX. -/
def vexOrApx (needs : List Feature) (bit : WBit) : Encodings :=
  fun p => vex128 needs bit p ++ needing .apx (variant .evex [.v128] needs bit .unscaled) p

/-- Needs AVX-512F as well. -/
def evexAt (lengths : List Length) (needs : List Feature) : WBit → TupleType → Encodings :=
  variant .evex lengths (.avx512f :: needs)

def evex128 : List Feature → WBit → TupleType → Encodings := evexAt [.v128]
def evex512 : List Feature → WBit → TupleType → Encodings := evexAt [.v512]
def evexScalar : List Feature → WBit → TupleType → Encodings := evexAt [.v128, .v256, .v512]

def withVl : Encodings → Encodings := needing (.hasUnless512 .avx512vl)

def evexWhen (c : When) (bit : WBit) (t : TupleType) : Encodings :=
  needing c (variant .evex [.v128, .v256, .v512] [] bit t)

def evex (needs : List Feature) (bit : WBit) (t : TupleType) : Encodings :=
  withVl (evexAt [.v128, .v256, .v512] needs bit t)

def evex256Up (needs : List Feature) (bit : WBit) (t : TupleType) : Encodings :=
  withVl (evexAt [.v256, .v512] needs bit t)

/-! Common encodings. A number at the end of an EVEX name is the width of a lane. -/

def vexAvx : Encodings := vex [.avx] .wig
def vexAvx128 : Encodings := vex128 [.avx] .wig
def evexBw : Encodings := evex [.avx512bw] .wig .fullMem
def evex16 : Encodings := evex [.avx512fp16] .w0 (.full 2)
def evex32 : Encodings := evex [] .w0 (.full 4)
def evex64 : Encodings := evex [] .w1 (.full 8)
def evexScalar16 : Encodings := evexScalar [.avx512fp16] .w0 (.bytes 2)
def evexScalar32 : Encodings := evexScalar [] .w0 (.bytes 4)
def evexScalar64 : Encodings := evexScalar [] .w1 (.bytes 8)

/-- A BF16 instruction of AVX10.2. It has no embedded rounding. -/
def bfloat16Op (p : MandatoryPrefix) (code : Nat) (read : DecodeM Instr) : Line :=
  vector p code [evexWhen .avx10v2 .w0 (.full 2)] do
    DecodeM.require (!(← DecodeM.hasEmbeddedRounding))
    read

/-! The older encodings of an integer instruction, by the extension that introduced it. -/

def sinceMmx : Encodings := fun p => mmx [.mmx] p ++ sse [.sse2] p ++ vexInt .wig p
def sinceSse1 : Encodings := fun p => mmxOfSse p ++ sse [.sse2] p ++ vexInt .wig p
def sinceSse2 : Encodings := fun p => mmx [.mmx, .sse2] p ++ sse [.sse2] p ++ vexInt .wig p
def sinceSsse3 : Encodings := fun p => mmx [.mmx, .ssse3] p ++ sse [.ssse3] p ++ vexInt .wig p
def sinceSse41 : Encodings := fun p => sse [.sse41] p ++ vexInt .wig p

end X86.Decode
