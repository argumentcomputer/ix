-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.X87
public import X86.Arith.Ieee

/-! The numbers of x87. A register stores the leading bit of its significand; arithmetic uses
`format`, which leaves that bit out like every other format. SDM 1 4.2.2 and 8.2. -/

@[expose] public section
namespace X86.Insn

/-- An operand of arithmetic, in the units of the register format. -/
inductive X87Value
  | number (v : FloatValue) (denormal : Bool)
  | nan (x : Bits 80)
  | unsupported

def X87Value.isZero : X87Value → Bool
  | .number (.finite _ u) _ => u == 0
  | _ => false

def X87Value.isInfinite : X87Value → Bool
  | .number (.infinity _) _ => true
  | _ => false

/-- A finite number whose magnitude in units is `tooLarge`. -/
def X87Value.isBeyond (tooLarge : Nat → Bool) : X87Value → Bool
  | .number (.finite _ u) _ => tooLarge u
  | _ => false

/-- `up` says that rounding increased the magnitude. -/
structure Rounded (n : Nat) where
  value : Bits n
  raised : List FloatException
  up : Bool

namespace Extended

def format : FloatFormat := ⟨15, 63⟩

def one : Nat := Ieee.one format

abbrev quietBit : Nat := 62
abbrev integerBit : Nat := 63
abbrev signBit : Nat := 79

def store (x : Bits format.width) : Bits 80 :=
  ((Bits.zext 80 x).splice 64 (x.slice 63 16)).setBit integerBit (x.field 63 15 != 0)

def indefinite : Bits 80 := store (Ieee.defaultNan format)

/-- The leading bit counts at exponent zero and must be set elsewhere. SDM 1 8.2.2. -/
def unpack (x : Bits 80) : X87Value :=
  let m := x.field 0 64
  let v := Ieee.unpack format .initial ((x.zext format.width).splice 63 (x.slice 64 16))
  if x.field 64 15 == 0 then .number (.finite x.msb m) (m != 0)
  else if !x.bit integerBit then .unsupported
  else if Ieee.isNan v then .nan x
  else .number v false

def ofFloat (t : FloatFormat) (x : Bits t.width) : X87Value :=
  match Ieee.unpack t .initial x with
  | .finite s u => .number (.finite s (u * one / Ieee.one t)) (Ieee.subnormal t (.finite s u))
  | .infinity s => .number (.infinity s) false
  | .nan signaling =>
    .nan ((store (Ieee.convert t format .initial x).value).setBit quietBit !signaling)

def ofSigned {n : Nat} (x : Bits n) : X87Value :=
  .number (.finite x.msb (Int.natAbs x.toInt * one)) false

def digits (x : Bits 80) : List Nat := (List.range 18).map fun i => x.field (4 * i) 4

def ofDecimal (x : Bits 80) : X87Value :=
  .number (.finite x.msb ((digits x).foldr (fun d v => d + 10 * v) 0 * one)) false

def distance (a b : Nat) : Nat := max a b - min a b

def signals (x : Bits 80) : List FloatException := Ieee.raisedIf (!x.bit quietBit) .invalid

/-- The larger significand wins, and then the positive sign. SDM 1 4.8.3.5. -/
def largerNan (x y : Bits 80) : Bits 80 :=
  let rank := fun (z : Bits 80) => 2 * z.field 0 64 + (!z.msb).toNat
  if rank x <ᵇ rank y then y else x

/-- The result of an operation with an operand that is not a number. -/
def propagate : X87Value → X87Value → Rounded 80
  | .nan x, .nan y => ⟨(largerNan x y).setBit quietBit true, signals x ++ signals y, false⟩
  | .nan x, .number _ _ | .number _ _, .nan x => ⟨x.setBit quietBit true, signals x, false⟩
  | _, _ => ⟨indefinite, [.invalid], false⟩

def exceeds : FloatValue → ExactResult → Bool
  | .finite _ u, .ratio _ a b => a <ᵇ u * b
  | .infinity _, .ratio _ _ _ => true
  | _, _ => false

/-- `t` is no wider than `format`, so the division is exact. -/
def roundTo (t : FloatFormat) (c : X87Control) (operands : List FloatException) (e : ExactResult) :
    Rounded t.width :=
  let scaled := Ieee.scale 1 (one / Ieee.one t) e
  let r := Ieee.finish t { Mxcsr.initial with masked := c.masked, mode := c.mode } operands scaled
  ⟨r.value, r.raised, exceeds (Ieee.unpack t .initial r.value) scaled⟩

/-- Precision control narrows the fraction and keeps the range of exponents. The reserved
setting acts as the widest. SDM 1 8.1.5.2. -/
def roundInRange (c : X87Control) (operands : List FloatException) (e : ExactResult) : Rounded 80 :=
  let fraction := [23, 63, 52].getD c.precision.toNat 63
  let r := roundTo ⟨format.exponent, fraction⟩ c operands e
  ⟨store (r.value.zext format.width <<< (format.fraction - fraction)), r.raised, r.up⟩

/-- After an unmasked overflow or underflow the register holds the result scaled back into range,
or `limit` if that is not enough. SDM 1 8.5.4 and 8.5.5. -/
def rescaled (cause : FloatException) (limit : Nat) (r : Rounded 80) : Rounded 80 :=
  if r.raised.contains cause then
    ⟨store (Ieee.pack format r.value.msb limit), .inexact :: r.raised, limit != 0⟩
  else { r with raised := cause :: r.raised }

def round (c : X87Control) (operands : List FloatException) (e : ExactResult) : Rounded 80 :=
  let r := roundInRange c operands e
  let traps := fun x => r.raised.contains x && !c.masked.get x
  let scaled := fun a b => roundInRange c operands (Ieee.scale a b e)
  if traps .overflow then rescaled .overflow (Ieee.infinityCode format) (scaled 1 (2 ^ 24576))
  else if traps .underflow then rescaled .underflow 0 (scaled (2 ^ 24576) 1)
  else r

def toFloat (t : FloatFormat) (c : X87Control) : X87Value → Rounded t.width
  | .number v _ => roundTo t c [] (Ieee.exactly v)
  | .nan x =>
    let payload := x.field (format.fraction - t.fraction) t.fraction
    ⟨Ieee.quiet t (Ieee.pack t x.msb (Ieee.infinityCode t + payload)), signals x, false⟩
  | .unsupported => ⟨Ieee.defaultNan t, [.invalid], false⟩

/-- Round to a whole number, which `encode` may refuse. -/
def toWhole {n : Nat} (mode : RoundMode) (encode : (negative : Bool) → Nat → Option (Bits n))
    (refused : Bits n) : X87Value → Rounded n
  | .number (.finite s u) _ =>
    let whole := Ieee.roundDiv mode s u one
    match encode s whole with
    | some x => ⟨x, Ieee.raisedIf (whole * one != u) .inexact, u <ᵇ whole * one⟩
    | none => ⟨refused, [.invalid], false⟩
  | _ => ⟨refused, [.invalid], false⟩

def toSigned (n : Nat) (mode : RoundMode) : X87Value → Rounded n :=
  let encode := fun (s : Bool) (k : Nat) =>
    if 2 ^ (n - 1) + s.toNat ≤ᵇ k then none
    else some (if s then -Bits.ofNat n k else Bits.ofNat n k)
  toWhole mode encode (Bits.ofNat n (2 ^ (n - 1)))

/-- Eighteen decimal digits and a sign. SDM 1 4.7. -/
def toDecimal (mode : RoundMode) : X87Value → Rounded 80 :=
  let encode := fun (s : Bool) (k : Nat) =>
    if 10 ^ 18 ≤ᵇ k then none
    else some ((Bits.ofLanes 80 4 fun i => Bits.ofNat 4 (k / 10 ^ i % 10)).setBit signBit s)
  toWhole mode encode indefinite

/-- Counts past 2 ^ 17 all give the same result. -/
def scale : FloatValue → FloatValue → ExactResult
  | x, .finite down k =>
    let factor := 2 ^ min (k / one) (2 ^ 17)
    if down then Ieee.scale 1 factor (Ieee.exactly x) else Ieee.scale factor 1 (Ieee.exactly x)
  | x, .infinity true => Ieee.div format x (.infinity false)
  | x, y => Ieee.mul format x y

def significand : FloatValue → ExactResult
  | .finite s u => .ratio s (u * one) (2 ^ Nat.log2 u)
  | v => Ieee.exactly v

def exponent : FloatValue → ExactResult
  | .finite _ u => if u == 0 then .dividedByZero true else Ieee.logB format u
  | _ => .infinite false

end Extended
end X86.Insn
