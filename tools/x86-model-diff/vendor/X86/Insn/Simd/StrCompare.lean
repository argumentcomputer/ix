-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.VecOperand
public import X86.Arith.Scalar
public import X86.Syntax.Simd

/-! Comparison of two strings, each held in 128 bits. SDM 2B 4.1. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {w : Nat} {α : Type}

abbrev StrCompare.width (c : StrCompare) : Nat := c.char.size.bits

def StrCompare.capacity (c : StrCompare) : Nat := 128 / c.width

/-- An odd last element is dropped. -/
def inPairs : List α → List (α × α)
  | a :: b :: rest => (a, b) :: inPairs rest
  | _ => []

def Sign.between (sign : Sign) (x : Bits w) (range : Bits w × Bits w) : Bool :=
  sign.toInt range.1 ≤ᵇ sign.toInt x && sign.toInt x ≤ᵇ sign.toInt range.2

/-- The test at position `i`. Positions past both strings are equal, and a substring may run past
the last position. -/
def Aggregation.holds (capacity : Nat) (left right : List (Bits w)) (i : Nat) : Aggregation → Bool
  | .equalAny => right[i]?.any left.contains
  | .ranges sign => right[i]?.any fun x => (inPairs left).any (sign.between x)
  | .equalEach => left[i]? == right[i]?
  | .equalOrdered =>
    let visible := left.take (capacity - i)
    (right.drop i).take visible.length == visible

def Polarity.negates (rightLength i : Nat) : Polarity → Bool
  | .positive => false
  | .negative => true
  | .maskedNegative => i <ᵇ rightLength

def StrCompare.hits (c : StrCompare) (left right : List (Bits c.width)) : List Nat :=
  (List.range c.capacity).filter fun i =>
    c.aggregation.holds c.capacity left right i != c.polarity.negates right.length i

def StrLength.cut (chars : List (Bits w)) (lengthReg : Gpr) : StrLength → Sem (List (Bits w))
  | .implicit => pure (chars.takeWhile fun x => x != 0#w)
  | .explicit size => do return chars.take (Bits.toInt (← readGpr size.size lengthReg)).natAbs

/-- VEX.W selects 64-bit lengths, except under `pcmpstrLengthNarrow`. -/
def StrLength.under (encoding : Encoding) : StrLength → Sem StrLength
  | .explicit .b64 => do
    let short ← showsIf .pcmpstrLengthNarrow (encoding == .vex)
    pure (.explicit (if short then .b32 else .b64))
  | length => pure length

def StrCompare.string (c : StrCompare) (length : StrLength) (x : Bits 128) (lengthReg : Gpr) :
    Sem (List (Bits c.width)) :=
  length.cut ((List.range c.capacity).map (x.lane c.width)) lengthReg

def onesAt (w : Nat) (lanes : List Nat) : Bits 128 :=
  setLanes 0#128 (lanes.map fun i => (i, Bits.allOnes w))

def StrCompare.write (c : StrCompare) (encoding : Encoding) (hits : List Nat) : Sem Unit :=
  match c.output with
  | .firstIndex => writeGpr .b32 .rcx (Bits.ofNat 32 (hits.headD c.capacity))
  | .lastIndex => writeGpr .b32 .rcx (Bits.ofNat 32 (hits.reverse.headD c.capacity))
  | .bitMask => writeVec encoding xmm0 (onesAt 1 hits)
  | .charMask => writeVec encoding xmm0 (onesAt c.width hits)

/-- The operand may fault after it was read, and what `flags` sets is then kept. -/
def VecMem.flagsFirst (flags : Sem Unit) : VecMem → Sem Unit
  | .reg _ => pure ()
  | .mem a => whenShown .pcmpstrFlagsBeforeFault (faultLate a 16 .read do
      flags
      persistFlags)

def StrCompare.run (c : StrCompare) (encoding : Encoding) (first : VReg) (second : VecMem) :
    Sem Unit := do
  let length ← c.length.under encoding
  let left ← c.string length (← readVec 128 first) .rax
  let right ← c.string length (← readUnaligned 128 second) .rdx
  let hits := c.hits left right
  let flags := setFlags fun f =>
    { f with
      cf := !hits.isEmpty, of := hits.contains 0, af := false, pf := false
      sf := left.length <ᵇ c.capacity, zf := right.length <ᵇ c.capacity }
  second.flagsFirst flags
  flags
  writeOrRestart encoding (c.write encoding hits)

end X86.Insn
