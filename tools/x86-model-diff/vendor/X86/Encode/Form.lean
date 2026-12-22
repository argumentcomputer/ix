-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Encode.Operands

/-! A form is one way to write an instruction: an opcode, one of its encodings, and operands. -/

@[expose] public section
namespace X86.Encode
open Insn Decode

structure Form where
  opcode : Nat
  variant : Variant
  operands : Operands

/-! ## What the conditions of an opcode put in its fields -/

def prefixIn : List When → MandatoryPrefix
  | [] => .np
  | .mandatory p :: _ => p
  | _ :: rest => prefixIn rest

def setsW : When → Bool
  | .w .w1 | .w .size64 => true
  | _ => false

def regBits : When → Option RegField
  | .digit n => some (.plain n)
  | .modrm n => some (.plain (n / 8 % 8))
  | _ => none

def rmBits : When → Option RmField
  | .modrm n => some (.reg (.plain (n % 8)))
  | .register => some (.reg (.plain 0))
  | _ => none

def shortest : When → Option Length
  | .lengthIn lengths => lengths.head?
  | _ => none

def Form.opcodeKey (f : Form) : Nat := f.opcode + f.operands.low

def Form.reg (f : Form) : RegField :=
  (f.operands.reg.or (f.variant.conditions.findSome? regBits)).getD (.plain 0)

/-- With no r/m operand and none fixed by the opcode, there is no ModRM byte. -/
def Form.rm (f : Form) : RmField :=
  (f.operands.rm.or (f.variant.conditions.findSome? rmBits)).getD (.inOpcode (.plain 0))

def Form.vvvv (f : Form) : RegField := (f.operands.vvvv.or f.rm.vectorIndex).getD (.plain 0)

def Form.length (f : Form) : Length :=
  (f.operands.length.or (f.variant.conditions.findSome? shortest)).getD .v128

def Form.lengthBits (f : Form) : Bits 2 :=
  match f.operands.rounding with
  | some (.static mode) => mode.toBits
  | some _ => 0#2
  | none => Bits.ofNat 2 f.length.code

/-- The segment, unless it is the usual one. -/
def Form.segOverride (f : Form) : Option Seg :=
  f.operands.seg.filter (· != DecodeM.usualSeg f.rm.base)

/-- The map number of an opcode written as in the maps (`0x0F38F9`, `0x04F6`). -/
def mapOf (opcode : Nat) : Nat :=
  ([(0x0F, 1), (0x0F38, 2), (0x0F3A, 3)].lookup (opcode / 256)).getD (opcode / 256)

def upper (n : Nat) : Nat := 8 * bit3 n + 16 * bit4 n

/-- The prefixes and opcode. Upper bits of register numbers choose REX or REX2; in map 4 and under
VEX and EVEX, `pp` stands for 66, F3 or F2. -/
def Form.head (d : Dialect) (f : Form) : Head :=
  let o := f.operands
  let map := mapOf f.opcodeKey
  let legacy := f.variant.encoding == .legacy
  let p := prefixIn f.variant.conditions
  let otherSize := o.size.any fun s => (s == .b16) != (d.mode.codeSize == .b16)
  let pp := if legacy then .np else if otherSize then .p66 else p
  let w := o.w || f.variant.conditions.any setsW
  let top := max f.reg.number (max f.rm.baseNumber f.rm.indexNumber)
  let rex2 := legacy && (16 ≤ᵇ top || f.variant.conditions.contains .rex2)
  { lock := o.lock, prefix66 := (legacy || map == 4) && (otherSize || p == .p66),
    prefix67 := o.addressSize.any (· != d.mode.codeSize),
    prefix3E := o.noTrack || f.segOverride == some .ds,
    rep := if legacy then o.rep.getD p.rep else if map == 4 then pp.rep else .none,
    seg := if o.noTrack && (d.allSegments || !d.is64Bit) then some .ds else f.segOverride,
    encoding := f.variant.encoding,
    rex := map == 4 || rex2 ||
      (legacy && (w || 8 ≤ᵇ top || f.reg.needsRex || f.rm.register.needsRex)),
    rex2 := rex2, w := w, r := upper f.reg.number, x := 8 * bit3 f.rm.indexNumber,
    b := upper f.rm.baseNumber, x4 := 16 * bit4 f.rm.indexNumber, vvvv := f.vvvv.number % 16,
    v4 := 16 * bit4 f.vvvv.number, pp := pp, ll := f.lengthBits, aaa := o.mask.getD 0#3,
    z := o.zeroing, evexB := o.broadcast || o.rounding.isSome, nd := o.nd, map := map,
    opcode := byte f.opcodeKey, modrm := none }

/-- A recorded ModRM byte fixes the width of the displacement and whether SIB follows. -/
def Form.writing (least : Nat) (d : Dialect) (f : Form) (sib : Bool) : Writing :=
  { dispUnit := DecodeM.dispScale (f.head d) f.variant.tuple
    least := (f.operands.recorded.map (·.field 6 2)).getD least
    sib := sib || (f.operands.recorded.getD 0#11).field 0 3 == 4 }

def Form.operandBytes (least : Nat) (d : Dialect) (f : Form) : Option (List Byte) :=
  match f.rm with
  | .inOpcode _ => some []
  | .reg r => some (modrmBytes f.reg.number ⟨3, r.number % 8, []⟩)
  | .mem origin disp sib =>
    (addressBytes d.is64Bit (f.operands.addressSize.getD d.mode.codeSize) (f.writing least d sib)
      disp origin).map (modrmBytes f.reg.number)
  | .vsib base index scale disp =>
    (withSib (f.writing least d true) scale index disp base).map (modrmBytes f.reg.number)

def wAllows (d : Dialect) (w : Bool) : WBit → Bool
  | .wig => true
  | .w0 => !w
  | .w1 => w
  | .size32 => !(d.is64Bit && w)
  | .size64 => d.is64Bit && w

/-- With rounding control, EVEX.L'L holds the rounding mode and the length reads as 512 bits. -/
def Form.shownLength (f : Form) : Length := if f.operands.rounding.isSome then .v512 else f.length

def Form.meets (d : Dialect) (f : Form) : When → Bool
  | .mandatory p => (f.head d).mandatory == p
  | .noRep => (f.head d).rep == .none
  | .w bit => wAllows d (f.head d).w bit
  | .rexB => (f.head d).b != 0
  | .locked => f.operands.lock
  | .rex2 => (f.head d).rex2
  | .noRex2 => !(f.head d).rex2
  | .apx => d.apx
  | .digit n => f.reg.number % 8 == n
  | .modrm n => !f.rm.isMemory && 0xC0 + 8 * (f.reg.number % 8) + f.rm.register.number % 8 == n
  | .register => !f.rm.isMemory
  | .memory => f.rm.isMemory
  | .only64 => d.is64Bit
  | .not64 => !d.is64Bit
  | .lengthIn lengths => lengths.contains f.shownLength
  | .has feature => d.cpu.has feature
  | .hasUnless512 feature => f.shownLength == .v512 || d.cpu.has feature
  | .avx10v2 => 2 ≤ᵇ d.cpu.avx10Version
  | .avx10Aux => 2 ≤ᵇ d.cpu.avx10Version || (d.cpu.has .avx10 && d.cpu.has .avx10Aux)
  | .amd => d.cpu.hasQuirk .amdEncodings
  | .intel => !d.cpu.hasQuirk .amdEncodings

def isMmx (h : Head) : Bool := h.encoding == .legacy && h.mandatory == .np

def Form.grants (d : Dialect) (f : Form) : Need → Bool
  | .holds c => f.meets d c
  | .fails c => !f.meets d c
  | .either c e => f.meets d c || f.meets d e
  | .encoding e => f.variant.encoding == e
  | .notEncoding e => f.variant.encoding != e
  | .mmx => isMmx (f.head d)
  | .notMmx => !isMmx (f.head d)
  | .noRounding => f.operands.rounding.isNone
  | .tracked => !(f.head d).prefix3E
  | .impossible => false

/-- NOTRACK shares prefix 3E with DS, so it must leave the segment as it is. -/
def Form.segmentFits (h : Head) (f : Form) : Bool :=
  !f.operands.noTrack ||
    f.operands.seg.all fun s => h.seg.all (· == s) && f.segOverride.all (· == .ds)

/-- Only a memory operand of a kind that has lanes can be broadcast. -/
def Form.broadcastFits (f : Form) : Bool :=
  !f.operands.broadcast || (f.rm.isMemory && (DecodeM.broadcastBytes f.variant.tuple).isSome)

/-- Rounding control needs a register operand and, if there is a length, 512 bits. -/
def Form.roundingFits (f : Form) : Bool :=
  f.operands.rounding.isNone || (f.rm.isRegister && f.operands.length.all (· == .v512))

/-- The dialect can encode these fields, and every condition and need of the form holds. -/
def Form.valid (d : Dialect) (f : Form) : Bool :=
  let h := f.head d
  headValid d h && f.variant.conditions.all (f.meets d) && f.operands.needs.all (f.grants d) &&
    [f.reg, f.rm.register, f.vvvv].all (·.fits d h) && f.rm.vectorIndex.all (·.fits d h) &&
    f.segmentFits h && f.broadcastFits && f.roundingFits

/-- `least` is the narrowest displacement allowed: none if possible (0), at least one byte (1) or
full width (2). -/
def Form.bytes (least : Nat) (d : Dialect) (f : Form) : Option (List Byte) :=
  (f.operandBytes least d).bind fun operands =>
    let all := headBytes (f.head d) ++ operands ++ f.operands.imm
    let recorded := (f.head d).opcode.zext 3 ++ operands.headD 0#8
    if f.valid d && f.operands.recorded.all (· == recorded) && all.length ≤ᵇ maxLength then some all
    else none

/-! The ways to state an opcode, as in the decoder's maps. Operands come in the order of reading. -/

def op (code : Nat) (conditions : List When) (parts : List Operands) : List Form :=
  [⟨code, ⟨.legacy, conditions, .unscaled⟩, join parts⟩]

def map4 (code : Nat) (conditions : List When) (parts : List Operands) : List Form :=
  [⟨code, ⟨.evex, .lengthIn [.v128] :: conditions, .unscaled⟩, join parts⟩]

/-- A legacy opcode and its twin in map 4, with the same conditions. -/
def withApx (code moved : Nat) (conditions : List When) (parts : List Operands) : List Form :=
  op code conditions parts ++ map4 moved conditions parts

def promoted (code : Nat) (conditions : List When) : List Operands → List Form :=
  map4 code (.noRep :: .has .apxNciNddNf :: conditions)

def vectorIf (conditions : List When) (p : MandatoryPrefix) (code : Nat)
    (encodings : List Encodings) (parts : List Operands) : List Form :=
  (encodings.flatMap fun e => e p).map fun (v : Variant) =>
    ⟨code, { v with conditions := conditions ++ v.conditions }, join parts⟩

def vector : MandatoryPrefix → Nat → List Encodings → List Operands → List Form := vectorIf []

def onlyIf (b : Bool) (forms : List Form) : List Form := if b then forms else []

end X86.Encode
