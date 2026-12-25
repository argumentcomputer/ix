/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Spec.IEEE.Spec.Value

/-!
# Rounding

`round f rm q` rounds the rational `q` to format `f` in rounding mode `rm`,
returning the value and the flags rounding raises (overflow, underflow,
precision).  It follows IEEE 754-2019 §4.3 and §7.4–7.6:

* the result is `q` rounded to an integer multiple of the *quantum*
  `2^Q` of `q`'s binade, where `Q = max(E, emin) - (p - 1)` and
  `2^E ≤ |q| < 2^(E+1)`.  Below `2^emin` the quantum is fixed, which gives
  gradual underflow;
* **overflow** happens when the result rounded with an unbounded exponent
  range exceeds the largest finite value.  The result is then infinity or
  the largest finite value, by direction (§7.4), and precision is raised;
* **tininess is detected after rounding**, as on x86 SSE: the result is
  *tiny* when `q` rounded to `p` bits with an unbounded exponent range is
  nonzero and smaller than `2^emin` in magnitude.  With exceptions masked,
  underflow is raised when the result is tiny and inexact (§7.5);
* `q = 0` gives `+0`.  The sign of an *exact* zero result is chosen by each
  operation (§6.3).  A nonzero `q` that rounds to zero keeps its sign.
-/

namespace IEEEFloat

/-- Rounding-direction attributes (IEEE 754-2019 §4.3), plus round-to-odd,
an internal mode used by the double-rounding theory. -/
inductive RoundingMode where
  /-- roundTiesToEven, the IEEE 754 default. -/
  | nearestEven
  /-- roundTiesToAway. -/
  | nearestAway
  /-- roundTowardPositive. -/
  | up
  /-- roundTowardNegative. -/
  | down
  /-- roundTowardZero. -/
  | towardZero
  /-- Round to odd: truncate, then set the last bit if inexact. -/
  | odd
deriving DecidableEq, Repr, Inhabited

/-- Exception flags: the five IEEE 754-2019 §7 exceptions (`precision` is
inexact) and the denormal-operand flag.  The denormal flag is raised only by
the operations and policies that report it: x86 raises it for a subnormal
operand of arithmetic, comparisons and conversions, but signed truncation of
a subnormal to an integer leaves it clear; A64 raises it (`IDC`) only when
`FZ` flushes a subnormal input. -/
structure Flags where
  invalid : Bool := false
  denormal : Bool := false
  divByZero : Bool := false
  overflow : Bool := false
  underflow : Bool := false
  precision : Bool := false
deriving DecidableEq, Repr, Inhabited

namespace Flags

instance : OrOp Flags where
  or a b := ⟨a.invalid || b.invalid, a.denormal || b.denormal, a.divByZero || b.divByZero,
    a.overflow || b.overflow, a.underflow || b.underflow, a.precision || b.precision⟩

theorem or_empty (a : Flags) : (a ||| {}) = a := by
  cases a; simp only [HOr.hOr, OrOp.or, Bool.or_false]

theorem empty_or (a : Flags) : (({} : Flags) ||| a) = a := rfl

/-- Flag inclusion. -/
def le (a b : Flags) : Prop :=
  (a.invalid → b.invalid) ∧ (a.denormal → b.denormal) ∧ (a.divByZero → b.divByZero) ∧
  (a.overflow → b.overflow) ∧ (a.underflow → b.underflow) ∧ (a.precision → b.precision)

instance instLE : LE Flags := ⟨le⟩

theorem le_refl (a : Flags) : a ≤ a := ⟨id, id, id, id, id, id⟩

theorem le_trans {a b c : Flags} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c :=
  ⟨fun h => h₂.1 (h₁.1 h), fun h => h₂.2.1 (h₁.2.1 h), fun h => h₂.2.2.1 (h₁.2.2.1 h),
   fun h => h₂.2.2.2.1 (h₁.2.2.2.1 h), fun h => h₂.2.2.2.2.1 (h₁.2.2.2.2.1 h),
   fun h => h₂.2.2.2.2.2 (h₁.2.2.2.2.2 h)⟩

theorem le_or_left (a b : Flags) : a ≤ (a ||| b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    simp [HOr.hOr, OrOp.or, h]

theorem le_or_right (a b : Flags) : b ≤ (a ||| b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    simp [HOr.hOr, OrOp.or, h]

/-- The flags as bits 0–5, in field order. -/
def toNat (fl : Flags) : Nat :=
  (if fl.invalid then 1 else 0) + (if fl.denormal then 2 else 0) +
  (if fl.divByZero then 4 else 0) + (if fl.overflow then 8 else 0) +
  (if fl.underflow then 16 else 0) + (if fl.precision then 32 else 0)

/-- The flags of bits 0–5 of `n`, in field order (the inverse of `toNat` on
`n < 64`). -/
def ofNat (n : Nat) : Flags :=
  ⟨n % 2 = 1, n / 2 % 2 = 1, n / 4 % 2 = 1, n / 8 % 2 = 1, n / 16 % 2 = 1, n / 32 % 2 = 1⟩

end Flags

/-- `⌊log₂ a⌋` for `a > 0`: the integer `E` with `2^E ≤ a < 2^(E+1)`.
Computed from the numerator and denominator; for `a ≤ 0` the result is
meaningless. -/
def floorLog2 (a : Rat) : Int :=
  let k : Int := (Nat.log2 a.num.toNat : Int) - (Nat.log2 a.den : Int)
  if (2 : Rat) ^ k ≤ a then k else k - 1

/-- Round a nonnegative rational `x` to an integer in direction `rm`.  `neg`
says whether the value being rounded is really `-x` (it matters for the
directed modes). -/
def roundToInt (rm : RoundingMode) (neg : Bool) (x : Rat) : Nat :=
  let t := x.floor.toNat
  let r := x - t
  match rm with
  | .nearestEven =>
    if r < 1/2 then t else if 1/2 < r then t + 1 else if t % 2 = 0 then t else t + 1
  | .nearestAway => if r < 1/2 then t else t + 1
  | .towardZero => t
  | .up => if r = 0 || neg then t else t + 1
  | .down => if r = 0 || !neg then t else t + 1
  | .odd => if r = 0 || t % 2 = 1 then t else t + 1

namespace Format

/-- `2^Q` spacing exponent for magnitude exponent `E`, with gradual
underflow: `max E emin - (p - 1)`. -/
def quantumExp (f : Format) (E : Int) : Int := max E f.emin - f.fracBits

/-- Exponent of the quantum of the largest binade. -/
def maxQuantumExp (f : Format) : Int := f.emax - f.fracBits

end Format

/-- The result of an overflow, by direction (IEEE 754-2019 §7.4). -/
def overflowValue (f : Format) (rm : RoundingMode) (neg : Bool) : Value f :=
  match rm with
  | .nearestEven | .nearestAway => .inf neg
  | .towardZero | .odd => Value.maxFinite f neg
  | .up => if neg then Value.maxFinite f true else .inf false
  | .down => if neg then .inf true else Value.maxFinite f false

/-- Is `q ≠ 0` tiny after rounding?  That is: rounded to `p` significant
bits with an unbounded exponent range, is its magnitude below `2^emin`? -/
def isTiny (f : Format) (rm : RoundingMode) (q : Rat) : Bool :=
  let neg := decide (q < 0)
  let a := if neg then -q else q
  let Qu := floorLog2 a - f.fracBits
  let mu := roundToInt rm neg (a / (2 : Rat) ^ Qu)
  decide ((mu : Rat) * (2 : Rat) ^ Qu < (2 : Rat) ^ f.emin)

/-! ## Tininess detection (IEEE 754-2019 §7.5)

IEEE 754 lets an implementation detect tininess *after rounding* (the
result, rounded to `p` bits with an unbounded exponent range, is nonzero and
below `2^emin` in magnitude) or *before rounding* (the exact result is
nonzero and below `2^emin` in magnitude).  x86 SSE detects it after
rounding; AArch64 (with `FPCR.AH = 0`) before.  `roundWith t` takes the rule as a parameter;
`round` is its after-rounding instance.  The rule affects only the
underflow flag: the value and the other flags are those of `round`
(`IEEEFloat.Theory.Tininess`). -/

/-- The two tininess-detection rules of IEEE 754-2019 §7.5. -/
inductive Tininess where
  /-- Tiny when the exact result is below `2^emin` in magnitude (AArch64, `AH = 0`). -/
  | beforeRounding
  /-- Tiny when the result rounded with an unbounded exponent range is below
  `2^emin` in magnitude (x86 SSE). -/
  | afterRounding
deriving DecidableEq, Repr, Inhabited

/-- Is `q ≠ 0` tiny before rounding: is `|q| < 2^emin`? -/
def isTinyBefore (f : Format) (q : Rat) : Bool :=
  decide ((if q < 0 then -q else q) < (2 : Rat) ^ f.emin)

/-- Tininess of `q ≠ 0` under the rule `t`. -/
def isTinyWith : Tininess → Format → RoundingMode → Rat → Bool
  | .afterRounding, f, rm, q => isTiny f rm q
  | .beforeRounding, f, _, q => isTinyBefore f q

/-- Round a rational to format `f` with the tininess rule `t` (see the
module documentation); underflow is raised for an inexact tiny result
(exceptions masked). -/
def roundWith (t : Tininess) (f : Format) (rm : RoundingMode) (q : Rat) : Value f × Flags :=
  if q = 0 then (Value.zero false, {}) else
  let neg := decide (q < 0)
  let a := if neg then -q else q
  let Q := f.quantumExp (floorLog2 a)
  let m := roundToInt rm neg (a / (2 : Rat) ^ Q)
  let inexact := decide ((m : Rat) * (2 : Rat) ^ Q ≠ a)
  -- a carry out of the top bit moves to the next binade
  let (m, Q) := if m = 2 ^ f.p then (2 ^ f.fracBits, Q + 1) else (m, Q)
  if f.maxQuantumExp < Q then
    (overflowValue f rm neg, { overflow := true, precision := true })
  else
    let fl : Flags := { precision := inexact, underflow := inexact && isTinyWith t f rm q }
    if m < 2 ^ f.fracBits then
      -- zero or subnormal: the quantum is the subnormal quantum
      (.finite neg 0 m, fl)
    else
      (.finite neg (Q - (f.emin - f.fracBits) + 1).toNat (m - 2 ^ f.fracBits), fl)

/-- `roundWith`, then encode. -/
def roundBitsWith (t : Tininess) (f : Format) (rm : RoundingMode) (q : Rat) : Bits f × Flags :=
  let (v, fl) := roundWith t f rm q
  (encode v, fl)

/-- Round a rational to format `f`, tininess after rounding (see the module
documentation). -/
def round (f : Format) (rm : RoundingMode) (q : Rat) : Value f × Flags :=
  roundWith .afterRounding f rm q

/-- Round, then encode. -/
def roundBits (f : Format) (rm : RoundingMode) (q : Rat) : Bits f × Flags :=
  roundBitsWith .afterRounding f rm q

theorem isTinyWith_afterRounding : isTinyWith .afterRounding = isTiny := rfl

/-- `roundBits` encodes the value of `round`. -/
theorem roundBits_def (f : Format) (rm : RoundingMode) (q : Rat) :
    roundBits f rm q = let (v, fl) := round f rm q; (encode v, fl) := rfl

/-- `round` is the after-rounding instance of `roundWith`. -/
theorem roundWith_afterRounding : roundWith .afterRounding = round := rfl

theorem roundBitsWith_afterRounding : roundBitsWith .afterRounding = roundBits := rfl

end IEEEFloat
