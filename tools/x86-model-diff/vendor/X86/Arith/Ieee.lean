-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Mxcsr

/-! Binary floating point. An operation unpacks its operands, computes the exact rational result,
and rounds it once. SDM 1 4.8 and 4.9. -/

@[expose] public section
namespace X86

/-- Widths of the exponent and fraction fields. -/
structure FloatFormat where
  (exponent fraction : Nat)

abbrev FloatFormat.width (t : FloatFormat) : Nat := 1 + t.exponent + t.fraction

/-- A result with the exceptions that computing it raised. -/
structure FloatResult (n : Nat) where
  value : Bits n
  raised : List FloatException

/-- A finite magnitude is a number of units; the unit is the smallest subnormal. -/
inductive FloatValue
  | finite (negative : Bool) (units : Nat)
  | infinity (negative : Bool)
  | nan (signaling : Bool)
  deriving DecidableEq

/-- The exact result of an operation on operands that are not NaN. A ratio counts units. -/
inductive ExactResult
  | ratio (negative : Bool) (numerator denominator : Nat)
  | infinite (negative : Bool)
  | dividedByZero (negative : Bool)
  | invalid

inductive FloatOrder | less | equal | greater | unordered
  deriving DecidableEq

namespace Ieee

abbrev half : FloatFormat := ⟨5, 10⟩
abbrev bfloat16 : FloatFormat := ⟨8, 7⟩
abbrev single : FloatFormat := ⟨8, 23⟩
abbrev double : FloatFormat := ⟨11, 52⟩

def raisedIf (b : Bool) (e : FloatException) : List FloatException := if b then [e] else []

/-- The number one, in units. -/
def one (t : FloatFormat) : Nat := 2 ^ (2 ^ (t.exponent - 1) - 2 + t.fraction)
def smallestNormal (t : FloatFormat) : Nat := 2 ^ t.fraction
/-- The encoding of infinity without its sign. -/
def infinityCode (t : FloatFormat) : Nat := (2 ^ t.exponent - 1) * 2 ^ t.fraction

def pack (t : FloatFormat) (negative : Bool) (code : Nat) : Bits t.width :=
  Bits.setBit (Bits.ofNat t.width code) (t.width - 1) negative

def isInfinity (t : FloatFormat) (x : Bits t.width) : Bool :=
  Bits.field x 0 (t.width - 1) == infinityCode t

def quiet (t : FloatFormat) (x : Bits t.width) : Bits t.width := Bits.setBit x (t.fraction - 1) true

/-- The result of a masked invalid operation. -/
def defaultNan (t : FloatFormat) : Bits t.width := quiet t (pack t true (infinityCode t))

def unpack (t : FloatFormat) (c : Mxcsr) (x : Bits t.width) : FloatValue :=
  let e := Bits.field x t.fraction t.exponent
  let m := Bits.field x 0 t.fraction
  if e == 0 then .finite (Bits.msb x) (if c.denormalsAreZero then 0 else m)
  else if e + 1 != 2 ^ t.exponent then .finite (Bits.msb x) ((smallestNormal t + m) * 2 ^ (e - 1))
  else if m == 0 then .infinity (Bits.msb x)
  else .nan (!Bits.bit x (t.fraction - 1))

def subnormal (t : FloatFormat) : FloatValue → Bool
  | .finite _ units => units != 0 && units <ᵇ smallestNormal t
  | _ => false

/-- `x`, or zero if it is a denormal that is read as zero. -/
def asRead (t : FloatFormat) (c : Mxcsr) (x : Bits t.width) : Bits t.width :=
  if c.denormalsAreZero && Bits.field x t.fraction t.exponent == 0 then pack t (Bits.msb x) 0 else x

def isNan : FloatValue → Bool
  | .nan _ => true
  | _ => false

def isSignaling : FloatValue → Bool
  | .nan signaling => signaling
  | _ => false

/-- The mode rounds every inexact magnitude of this sign up. -/
def away (negative : Bool) : RoundMode → Bool
  | .down => negative
  | .up => !negative
  | _ => false

/-- `a / b` rounded to a whole number. -/
def roundDiv (mode : RoundMode) (negative : Bool) (a b : Nat) : Nat :=
  let twice := 2 * (a % b)
  let up := match mode with
    | .nearest => b <ᵇ twice || (b == twice && a / b % 2 == 1)
    | _ => away negative mode && twice != 0
  if up then a / b + 1 else a / b

/-- How many low bits of `a / b` do not fit in the significand. -/
def excess (t : FloatFormat) (a b : Nat) : Nat := Nat.log2 (a / b) - t.fraction

/-- `a / b` would be exact if the exponent were unbounded. -/
def fitsSignificand (t : FloatFormat) (a b : Nat) : Bool :=
  let scaled := a * 2 ^ (Nat.log2 b + t.fraction + 1)
  scaled % (b * 2 ^ excess t scaled b) == 0

def overflowCode (t : FloatFormat) (negative : Bool) : RoundMode → Nat
  | .nearest => infinityCode t
  | mode => if away negative mode then infinityCode t else infinityCode t - 1

/-- Round `a / b` units. Tininess is detected after rounding. -/
def round (t : FloatFormat) (c : Mxcsr) (negative : Bool) (a b : Nat) : FloatResult t.width :=
  let shift := excess t a b
  let code := shift * smallestNormal t + roundDiv c.mode negative a (b * 2 ^ shift)
  let lost := a % (b * 2 ^ shift) != 0
  let tiny := a != 0 && roundDiv c.mode negative (2 * a) b <ᵇ 2 * smallestNormal t
  if infinityCode t ≤ᵇ code then
    ⟨pack t negative (overflowCode t negative c.mode),
     .overflow :: raisedIf (lost || c.masked.get .overflow) .inexact⟩
  else if tiny && !c.masked.get .underflow then
    ⟨pack t negative code, .underflow :: raisedIf (!fitsSignificand t a b) .inexact⟩
  else if tiny && c.flushToZero then ⟨pack t negative 0, [.underflow, .inexact]⟩
  else ⟨pack t negative code, raisedIf (tiny && lost) .underflow ++ raisedIf lost .inexact⟩

def negate : FloatValue → FloatValue
  | .finite s u => .finite (!s) u
  | .infinity s => .infinity (!s)
  | .nan q => .nan q

/-- The mode decides only the sign of a zero sum. -/
def add (mode : RoundMode) : FloatValue → FloatValue → ExactResult
  | .finite s u, .finite s' v =>
    if s == s' then .ratio s (u + v) 1
    else if u == v then .ratio (away true mode) 0 1
    else if v <ᵇ u then .ratio s (u - v) 1
    else .ratio s' (v - u) 1
  | .infinity s, .infinity s' => if s == s' then .infinite s else .invalid
  | .infinity s, .finite _ _ | .finite _ _, .infinity s => .infinite s
  | _, _ => .invalid

def sub (mode : RoundMode) (a b : FloatValue) : ExactResult := add mode a (negate b)

def mul (t : FloatFormat) : FloatValue → FloatValue → ExactResult
  | .finite s u, .finite s' v => .ratio (s != s') (u * v) (one t)
  | .infinity s, .infinity s' => .infinite (s != s')
  | .infinity s, .finite s' u | .finite s' u, .infinity s =>
    if u == 0 then .invalid else .infinite (s != s')
  | _, _ => .invalid

def div (t : FloatFormat) : FloatValue → FloatValue → ExactResult
  | .finite s u, .finite s' v =>
    if v != 0 then .ratio (s != s') (u * one t) v
    else if u != 0 then .dividedByZero (s != s')
    else .invalid
  | .infinity s, .finite s' _ => .infinite (s != s')
  | .finite s _, .infinity s' => .ratio (s != s') 0 1
  | _, _ => .invalid

/-- Multiply by `a / b`. -/
def scale (a b : Nat) : ExactResult → ExactResult
  | .ratio s u v => .ratio s (u * a) (v * b)
  | e => e

/-- The same number in the units of another format. -/
def inUnitsOf (source target : FloatFormat) : ExactResult → ExactResult :=
  scale (one target) (one source)

def exactly : FloatValue → ExactResult
  | .finite s u => .ratio s u 1
  | .infinity s => .infinite s
  | .nan _ => .invalid

/-- `a * b + c`. -/
def mulAdd (t : FloatFormat) (mode : RoundMode) (a b c : FloatValue) : ExactResult :=
  match mul t a b, c with
  | .ratio s u v, .finite s' w => scale 1 v (add mode (.finite s u) (.finite s' (w * v)))
  | .ratio _ _ _, _ => exactly c
  | .infinite s, _ => add mode (.infinity s) c
  | e, _ => e

/-- An irrational root is replaced by a ratio that no rounding can tell from it. -/
def sqrt (t : FloatFormat) : FloatValue → ExactResult
  | .finite s u =>
    let root := Nat.sqrt (4 * u * one t)
    if s && u != 0 then .invalid
    else .ratio s (if root * root == 4 * u * one t then 2 * root else 2 * root + 1) 4
  | .infinity false => .infinite false
  | _ => .invalid

/-- The exponent of `u` units, as a number. -/
def logB (t : FloatFormat) (u : Nat) : ExactResult :=
  sub .nearest (.finite false (Nat.log2 u * one t)) (.finite false (Nat.log2 (one t) * one t))

/-- The multiple of `step` units that the mode rounds to. -/
def roundToMultiple (mode : RoundMode) (step : Nat) : FloatValue → FloatValue
  | .finite s u => .finite s (roundDiv mode s u step * step)
  | v => v

/-- By the sign of `a - b`, which is invalid for equal infinities. -/
def compare (a b : FloatValue) : FloatOrder :=
  if isNan a || isNan b then .unordered
  else match sub .nearest a b with
    | .ratio s u _ => if u == 0 then .equal else if s then .less else .greater
    | .infinite s => if s then .less else .greater
    | _ => .equal

/-- Encode a result. Invalid and zero-divide hide the exceptions of operands. SDM 1 4.9.2. -/
def finish (t : FloatFormat) (c : Mxcsr) (operands : List FloatException) :
    ExactResult → FloatResult t.width
  | .ratio s a b =>
    let r := round t c s a b
    ⟨r.value, operands ++ r.raised⟩
  | .infinite s => ⟨pack t s (infinityCode t), operands⟩
  | .dividedByZero s => ⟨pack t s (infinityCode t), [.zeroDivide]⟩
  | .invalid => ⟨defaultNan t, [.invalid]⟩

/-- An SSE or AVX operation: the first NaN operand wins, and otherwise `result` is rounded. -/
def operate (t : FloatFormat) (c : Mxcsr) (operands : List (Bits t.width)) (result : ExactResult) :
    FloatResult t.width :=
  let values := operands.map (unpack t c)
  match operands.find? fun x => isNan (unpack t c x) with
  | some x => ⟨quiet t x, raisedIf (values.any isSignaling) .invalid⟩
  | none => finish t c (raisedIf (values.any (subnormal t)) .denormal) result

def unary (t : FloatFormat) (c : Mxcsr) (op : FloatValue → ExactResult) (x : Bits t.width) :
    FloatResult t.width :=
  operate t c [x] (op (unpack t c x))

def binary (t : FloatFormat) (c : Mxcsr) (op : FloatValue → FloatValue → ExactResult)
    (x y : Bits t.width) : FloatResult t.width :=
  operate t c [x, y] (op (unpack t c x) (unpack t c y))

def ternary (t : FloatFormat) (c : Mxcsr) (op : FloatValue → FloatValue → FloatValue → ExactResult)
    (x y z : Bits t.width) : FloatResult t.width :=
  operate t c [x, y, z] (op (unpack t c x) (unpack t c y) (unpack t c z))

/-- `x * y + z` in single precision, to nearest, with denormal inputs and results taken as zero. -/
def flushedMulAdd (x y z : Bits 32) : Bits 32 :=
  (ternary single Mxcsr.flushing (mulAdd single .nearest) x y z).value

/-- A NaN keeps its sign and the high bits of its fraction. -/
def convert (source target : FloatFormat) (c : Mxcsr) (x : Bits source.width) :
    FloatResult target.width :=
  let v := unpack source c x
  let payload := Bits.field x 0 source.fraction * smallestNormal target / smallestNormal source
  if isNan v then
    ⟨quiet target (pack target (Bits.msb x) (infinityCode target + payload)),
     raisedIf (isSignaling v) .invalid⟩
  else
    finish target c (raisedIf (subnormal source v) .denormal) (inUnitsOf source target (exactly v))

def ofInt (t : FloatFormat) (c : Mxcsr) (v : Int) : FloatResult t.width :=
  round t c (v <ᵇ Int.ofNat 0) (Int.natAbs v * one t) 1

/-- Round to a whole number from `-below` to `above`; anything else gives `indefinite`. -/
def toInteger {n : Nat} (t : FloatFormat) (mode : RoundMode) (below above : Nat)
    (indefinite : Bits n) : FloatValue → FloatResult n
  | .finite s u =>
    let whole := roundDiv mode s u (one t)
    if (if s then below else above) <ᵇ whole then ⟨indefinite, [.invalid]⟩
    else ⟨if s then 0#n - Bits.ofNat n whole else Bits.ofNat n whole,
          raisedIf (u % one t != 0) .inexact⟩
  | _ => ⟨indefinite, [.invalid]⟩

def toSigned (t : FloatFormat) (c : Mxcsr) (n : Nat) (x : Bits t.width) : FloatResult n :=
  toInteger t c.mode (2 ^ (n - 1)) (2 ^ (n - 1) - 1) (Bits.ofNat n (2 ^ (n - 1))) (unpack t c x)

def toUnsigned (t : FloatFormat) (c : Mxcsr) (n : Nat) (x : Bits t.width) : FloatResult n :=
  toInteger t c.mode 0 (2 ^ n - 1) (Bits.allOnes n) (unpack t c x)

end Ieee

/-- The result `second`, but with the operand exceptions of `first`. -/
def FloatResult.after {w : Nat} (second first : FloatResult w) : FloatResult w :=
  ⟨second.value, first.raised.filter (·.isEarly) ++ second.raised.filter (!·.isEarly)⟩

def FloatResult.resize {n : Nat} (m : Nat) (r : FloatResult n) : FloatResult m :=
  ⟨Bits.zext m r.value, r.raised⟩

def FloatResult.without {n : Nat} (r : FloatResult n) (ignored : List FloatException) :
    FloatResult n :=
  { r with raised := r.raised.filter fun e => !ignored.contains e }

end X86
