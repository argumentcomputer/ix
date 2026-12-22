-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.FloatCompare

/-! Rounding, decomposition, selection and classification of one lane. -/

@[expose] public section
namespace X86.Insn
open Ieee

variable (t : FloatFormat) (c : Mxcsr)

/-- The number nearest to `a / b`. -/
def nearest (negative : Bool) (a b : Nat) : Bits t.width :=
  (round t Mxcsr.initial negative (a * one t) b).value

/-! ## Rounding to a grid -/

def RoundGrid.control (g : RoundGrid) (c : Mxcsr) : Mxcsr := { c with mode := g.mode.getD c.mode }

def RoundGrid.step (g : RoundGrid) (t : FloatFormat) : Nat := one t / 2 ^ g.places.toNat

def Inexact.ignored : Inexact → List FloatException
  | .reported => []
  | .suppressed => [.inexact]

/-- Only half precision has a denormal on the grid, so only it can underflow. -/
def roundToGrid (step : Nat) (x : Bits t.width) : FloatResult t.width :=
  let before := unpack t c x
  let after := roundToMultiple c.mode step before
  let lost := !isNan before && compare before after != .equal
  let r := operate t c [x] (exactly after)
  ⟨r.value, r.raised ++ raisedIf (lost && subnormal t after) .underflow ++ raisedIf lost .inexact⟩

def remainderOnGrid (mode : RoundMode) (step : Nat) : FloatValue → ExactResult
  | .infinity _ => .ratio false 0 1
  | v => sub mode v (roundToMultiple mode step v)

/-! ## Exponent and significand -/

def exponentOf : FloatValue → ExactResult
  | .finite _ u => if u == 0 then .infinite true else logB t u
  | _ => .infinite false

/-- Is the significand of `u` units, in [1, 2), halved to lie in the interval? -/
def Interval.halves (u : Nat) : Interval → Bool
  | .oneToTwo => false
  | .halfToTwo => (Nat.log2 u + Nat.log2 (one t)) % 2 == 1
  | .halfToOne => true
  | .aroundOne => 3 * 2 ^ Nat.log2 u ≤ᵇ 2 * u

def SignKept.apply (negative : Bool) : SignKept → Bool
  | .kept => negative
  | .cleared => false

def Negatives.rejects (negative : Bool) : Negatives → Bool
  | .allowed => false
  | .invalid => negative

def significandOf (interval : Interval) (sign : SignKept) (negatives : Negatives) :
    FloatValue → ExactResult
  | .finite s u =>
    let shift := if interval.halves t u then Nat.log2 u + 1 else Nat.log2 u
    if u == 0 then .ratio (sign.apply s) (one t) 1
    else if negatives.rejects s then .invalid
    else .ratio (sign.apply s) (u * one t) (2 ^ shift)
  | .infinity s => if negatives.rejects s then .invalid else .ratio (sign.apply s) (one t) 1
  | .nan _ => .invalid

def FloatUnaryOp.apply (x : Bits t.width) : FloatUnaryOp → FloatResult t.width
  | .round g =>
    (roundToGrid t (g.control c) (g.step t) x).without (.denormal :: g.inexact.ignored)
  | .reduce g =>
    (unary t (g.control c) (remainderOnGrid (g.control c).mode (g.step t)) x).without
      (.denormal :: .underflow :: g.inexact.ignored)
  | .getexp => unary t c (exponentOf t) x
  | .getmant interval sign negatives => unary t c (significandOf t interval sign negatives) x

/-! ## Scaling -/

/-- `a * 2 ^ ⌊b⌋`. A power beyond the range of the format rounds like the cap put on it. -/
def timesPower (a : FloatValue) : FloatValue → ExactResult
  | .finite s v =>
    let power := 2 ^ min (roundDiv .down s v (one t)) (2 ^ t.exponent + t.fraction)
    if s then scale 1 power (exactly a) else scale power 1 (exactly a)
  | .infinity false => mul t a (.infinity false)
  | _ => mul t a (.finite false 0)

/-- An infinite power overrides a quiet NaN, and a denormal power is not reported. -/
def scaleByPower (x y : Bits t.width) : FloatResult t.width :=
  match unpack t c x, unpack t c y with
  | .nan false, .infinity s => ⟨pack t false (if s then 0 else infinityCode t), []⟩
  | _, .nan _ => operate t c [x, y] .invalid
  | a, b => operate t c [x] (timesPower t a b)

/-! ## Range -/

/-- A total order on numbers. Ties of value or of magnitude put the negative one first. -/
def RangeOp.rank {n : Nat} (x : Bits n) : RangeOp → Nat
  | .min | .max => Bits.toNat (if Bits.msb x then ~~~x else Bits.setBit x (n - 1) true)
  | .minAbs | .maxAbs => 2 * Bits.field x 0 (n - 1) + (if Bits.msb x then 0 else 1)

def RangeOp.select {n : Nat} (op : RangeOp) (x y : Bits n) : Bits n :=
  let ordered := op.rank x ≤ᵇ op.rank y
  match op with
  | .min | .minAbs => if ordered then x else y
  | .max | .maxAbs => if ordered then y else x

def RangeSign.apply {n : Nat} (first chosen : Bits n) : RangeSign → Bits n
  | .left => Bits.setBit chosen (n - 1) (Bits.msb first)
  | .selected => chosen
  | .positive => Bits.setBit chosen (n - 1) false
  | .negative => Bits.setBit chosen (n - 1) true

/-- A quiet NaN loses to a number. -/
def selectInRange (op : RangeOp) (sign : RangeSign) (x y : Bits t.width) : FloatResult t.width :=
  match unpack t c x, unpack t c y with
  | .nan true, _ => ⟨quiet t x, [.invalid]⟩
  | _, .nan true => ⟨quiet t y, [.invalid]⟩
  | _, .nan false => ⟨sign.apply x (asRead t c x), []⟩
  | .nan false, _ => ⟨sign.apply x (asRead t c y), []⟩
  | a, b =>
    ⟨sign.apply x (op.select (asRead t c x) (asRead t c y)),
     raisedIf (subnormal t a || subnormal t b) .denormal⟩

/-- The operands that compete: a NaN that loses is replaced by the number. -/
def NanRule.replace (x other : Bits t.width) : NanRule → Bits t.width
  | .nan => x
  | .number => if isNan (unpack t c x) && !isNan (unpack t c other) then other else x

/-- A signaling NaN wins over a quiet one, and a NaN keeps its sign. AVX10.2 11.2. -/
def minOrMaxNumber (op : RangeOp) (sign : RangeSign) (x y : Bits t.width) : Bits t.width :=
  match unpack t c x, unpack t c y with
  | .nan false, .nan true => quiet t y
  | .nan _, _ => quiet t x
  | _, .nan _ => quiet t y
  | _, _ => sign.apply x (op.select (asRead t c x) (asRead t c y))

/-! Fix-up. SDM 2C VFIXUPIMMPD. -/

/-- The position of a number's entry in the table, and the exception each bit of the constant
enables for it. -/
def fixupClass : FloatValue → Nat × List (Nat × FloatException)
  | .nan false => (0, [])
  | .nan true => (1, [(4, .invalid)])
  | .infinity true => (4, [(5, .invalid)])
  | .infinity false => (5, [(7, .invalid)])
  | .finite s u =>
    if u == 0 then (2, [(0, .zeroDivide), (1, .invalid)])
    else if s then (6, [(6, .invalid)])
    else if u == one t then (3, [(2, .zeroDivide), (3, .invalid)])
    else (7, [])

/-- The results an entry can name. The long ratio is π/2. -/
def fixupResults (old x : Bits t.width) : List (Bits t.width) :=
  let infinity := infinityCode t
  [old, x, quiet t (x ||| pack t false infinity), defaultNan t,
   pack t true infinity, pack t false infinity, pack t (Bits.msb x) infinity,
   pack t true 0, pack t false 0, nearest t true 1 1, nearest t false 1 1, nearest t false 1 2,
   nearest t false 90 1, nearest t false 157079632679489661923 (10 ^ 20),
   pack t false (infinity - 1), pack t true (infinity - 1)]

def fixUp (raises : Byte) (old x table : Bits t.width) : FloatResult t.width :=
  let entry := fixupClass t (unpack t c x)
  ⟨(fixupResults t old (asRead t c x)).getD (Bits.field table (4 * entry.1) 4) old,
   (entry.2.filter fun e => Bits.bit raises e.1).map fun e => e.2⟩

def FloatBinaryOp.apply (old x y : Bits t.width) : FloatBinaryOp → FloatResult t.width
  | .scalef => scaleByPower t c x y
  | .range op sign => selectInRange t c op sign x y
  | .minmax op sign rule =>
    ⟨minOrMaxNumber t c op sign (rule.replace t c x y) (rule.replace t c y x),
     CompareKind.quiet.raises t (unpack t c x) (unpack t c y)⟩
  | .fixupimm raises => fixUp t c raises old x y

/-- Is the number in one of the classes? SDM 2C VFPCLASSPD. -/
def inClasses (classes : Byte) : FloatValue → Bool
  | .nan signaling => Bits.bit classes (if signaling then 7 else 0)
  | .infinity s => Bits.bit classes (if s then 4 else 3)
  | .finite s u =>
    if u == 0 then Bits.bit classes (if s then 2 else 1)
    else (u <ᵇ smallestNormal t && Bits.bit classes 5) || (s && Bits.bit classes 6)

end X86.Insn
