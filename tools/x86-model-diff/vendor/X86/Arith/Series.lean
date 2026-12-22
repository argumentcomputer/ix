-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Extended

/-! Transcendental functions, to a relative error near 2 ^ -120. Sums are in fixed point. -/

@[expose] public section
namespace X86.Insn
namespace Series
open Extended (one)

/-- The number one, in fixed point. -/
def unit : Nat := 2 ^ 160

/-- The series that starts at one and whose term `k + 1` is term `k` times `± x * p k / q k`. -/
def sum (negative : Bool) (x : Nat) (p q : Nat → Nat) : Nat :=
  let step := fun k rest =>
    let term := x * rest * p k / (unit * q k)
    if negative then unit - term else unit + term
  (List.range 128).foldr step unit

/-- `artanh z / z`, for `z = a / b` up to a third. -/
def artanhOver (a b : Nat) : Nat :=
  sum false (a * a * unit / (b * b)) (fun k => 2 * k + 1) (fun k => 2 * k + 3)

/-- `arctan z * (1 + z ^ 2) / z`, for `z = a / b` up to one. -/
def arctanOver (a b : Nat) : Nat :=
  sum false (a * a * unit / (a * a + b * b)) (fun k => 2 * k + 2) (fun k => 2 * k + 3)

def ln2 : Nat := 2 * artanhOver 1 3 / 3

def ln10 : Nat := 3 * ln2 + 2 * artanhOver 1 9 / 9

def pi : Nat := 2 * arctanOver 1 1

/-- `y * log2 (a / b)`. -/
def timesLog2 (y : FloatValue) (a b : Nat) : ExactResult :=
  let high := max a b
  let whole := Nat.log2 (high / min a b)
  let low := min a b * 2 ^ whole
  let top := whole * ln2 * (high + low) + 2 * (high - low) * artanhOver (high - low) (high + low)
  Ieee.scale one (ln2 * (high + low)) (Ieee.mul Extended.format y (.finite (a <ᵇ b) top))

def fyl2x : (x y : FloatValue) → ExactResult
  | .finite s u, y =>
    if u == 0 then Ieee.div Extended.format y (.finite true 0)
    else if s then .invalid
    else timesLog2 y u one
  | .infinity false, y => Ieee.mul Extended.format y (.infinity false)
  | _, _ => .invalid

def fyl2xp1 : (x y : FloatValue) → ExactResult
  | .finite s u, y =>
    if u == 0 then Ieee.mul Extended.format y (.finite s 0)
    else timesLog2 y (if s then one - u else one + u) one
  | _, _ => .invalid

def f2xm1 : FloatValue → ExactResult
  | .finite s u =>
    if u == one then .ratio s one (1 + s.toNat)
    else .ratio s (u * ln2 * sum s (u * ln2 / one) (fun _ => 1) (fun k => k + 2)) (unit * unit)
  | _ => .invalid

/-- The angle of the point with coordinates `± x` and `± y`. -/
def angle (left below : Bool) (x y : Nat) : ExactResult :=
  let norm := max 1 (x * x + y * y)
  let small := x * y * arctanOver (min x y) (max x y)
  let acute := if y ≤ᵇ x then small else pi * norm / 2 - small
  .ratio below ((if left then pi * norm - acute else acute) * one) (norm * unit)

def fpatan : (x y : FloatValue) → ExactResult
  | .finite s x, .finite t y => angle s t x y
  | .infinity s, .finite t _ => angle s t 1 0
  | .finite s _, .infinity t => angle s t 0 1
  | .infinity s, .infinity t => angle s t 1 1
  | _, _ => .invalid

/-- A right angle as argument reduction has it: π is cut to 66 bits. SDM 1 8.3.8. -/
def rightAngle : Nat := pi * 2 ^ 64 / unit * one / 2 ^ 65

/-- The sine of `x / one` plus `turns` right angles, multiplied by `unit`. A tiny square is kept
above zero, so that the result falls on the right side of `x` or of one. -/
def sine (turns x : Nat) : FloatValue :=
  let q := Ieee.roundDiv .nearest false x rightAngle
  let r := Extended.distance x (q * rightAngle)
  let square := r * r * unit / (one * one) + 24 * min r 1
  let flipped := 2 ≤ᵇ (q + turns) % 4
  if (q + turns) % 2 == 1 then
    .finite flipped (one * sum true square (fun _ => 1) fun k => (2 * k + 1) * (2 * k + 2))
  else
    .finite (flipped != (x <ᵇ q * rightAngle))
      (r * sum true square (fun _ => 1) fun k => (2 * k + 2) * (2 * k + 3))

def signed (negative : Bool) (v : FloatValue) : FloatValue := if negative then Ieee.negate v else v

def sin : FloatValue → ExactResult
  | .finite s u => Ieee.scale 1 unit (Ieee.exactly (signed s (sine 0 u)))
  | _ => .invalid

def cos : FloatValue → ExactResult
  | .finite _ u => Ieee.scale 1 unit (Ieee.exactly (sine 1 u))
  | _ => .invalid

def tan : FloatValue → ExactResult
  | .finite s u => Ieee.div Extended.format (signed s (sine 0 u)) (sine 1 u)
  | _ => .invalid

/-! Below, `x` is the exact magnitude and `eighth` an eighth of a unit in its last place. -/

/-- Rounded to a full significand, `n` eighths are within `bound / 20` units of `x`, except where a
small error crosses a power of two. -/
def bounded (mode : RoundMode) (negative : Bool) (bound x eighth n : Nat) : Bool :=
  let grid := 2 ^ Ieee.excess Extended.format n 1
  let rounded := Extended.distance (Ieee.roundDiv mode negative n grid * grid * eighth) x
  20 * min rounded (Extended.distance (n * eighth) x + 7 * eighth) <ᵇ bound * 8 * eighth

/-- The quarter around `n` eighths is within `slack / 2 ^ 68` of `x`, relatively. If `x` fits a
significand, the quarter touches it and is not above the `best` one. -/
def close (x eighth best n slack : Nat) : Bool :=
  let gap := Extended.distance (n * eighth) x - eighth
  if x % (8 * eighth) == 0 then gap == 0 && n ≤ᵇ best else 2 ^ 68 * gap <ᵇ slack * x

/-- What a processor may compute in place of a number other than zero, before it rounds: the middle
of a quarter of a unit in the last place, `step` quarters away. -/
def near (mode : RoundMode) (bound : Nat) (slack : Option Nat) (step : Int) :
    ExactResult → Option ExactResult
  | .ratio s a b =>
    let shift := 2 ^ (Nat.log2 b + 64)
    let place := 2 ^ Ieee.excess Extended.format (a * shift) b
    let quarter := (4 * a * shift - (Ieee.away s mode).toNat) / (b * place)
    let n := 2 * Int.toNat (Int.ofNat quarter + step) + 1
    let x := 8 * a * shift
    let tight := slack.all (close x (b * place) (2 * quarter + 1) n)
    if a != 0 && bounded mode s bound x (b * place) n && tight then
      some (.ratio s (n * place) (8 * shift))
    else none
  | _ => none

end Series
end X86.Insn
