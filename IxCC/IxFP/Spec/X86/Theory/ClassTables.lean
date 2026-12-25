/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Spec.X86.Ref.Correct
import IxFP.Spec.IEEE.Spec.Bijection
import IxFP.Spec.IEEE.Spec.Value
import IxFP.Spec.IEEE.Theory.BitFields

open IEEEFloat

/-!
# Special-value class tables

For each operation, the result class and the source of the result payload as
a function of the operand classes (finite, ±∞, ±0, quiet NaN, signalling
NaN), and the finite-arithmetic lemma: finite operands give `Spec.finite` of
the exact result, with the zero-sign rule, and the denormal flag.

* Field lemmas for the bit operations `Bits.quiet`, `Spec.neg`, `Spec.abs`,
  and class exclusivity (proved in the core, `IEEEFloat.Theory.BitFields`,
  and exported here).
* `NaN.quiet` of a NaN is a quiet NaN with the same sign and payload (the
  quiet bit set); the default NaN is a quiet NaN with sign 1 and payload 0.
* For each of `Spec.add x86Policy Spec.sub x86Policy Spec.mul x86Policy Spec.div x86Policy Spec.sqrt x86Policy Spec.fma x86Policy convert`: a decision table
  (`add_table`, ...) as an `if` cascade on the operand classes, and one
  lemma per row.
-/

namespace X86Float

open Ref

variable {f : Format}

/-! ## The default NaN -/

namespace NaN
open IEEEFloat.Bits

theorem decode_default (hf : f.WF) : decode (default f) = .nan true (Value.quietBit f) :=
  decode_encode ⟨quietBit_pos f, quietBit_lt hf⟩

/-- The default NaN (QNaN floating-point indefinite) is a quiet NaN with sign
1, the quiet bit set and payload 0. -/
theorem default_spec (hf : f.WF) :
    (default f).isQNaN = true ∧ (default f).sign = true ∧
      (default f).frac = Value.quietBit f ∧ (default f).frac % Value.quietBit f = 0 := by
  have hd := decode_default hf
  have hs : (default f).sign = true := by rw [← decode_sign, hd]; rfl
  have hfr : (default f).frac = Value.quietBit f := by
    unfold default; rw [IEEEFloat.encode_eq_encodeFields, IEEEFloat.encodeFields]; exact frac_ofFields (Bijection.maxBExp_lt f) (quietBit_lt hf)
  refine ⟨?_, hs, hfr, by rw [hfr, Nat.mod_self]⟩
  unfold isQNaN; rw [hd]
  simp [Value.isQNaN, Value.cls, Nat.div_self (quietBit_pos f)]

theorem default_isNaN (hf : f.WF) : (default f).isNaN = true := by
  unfold isNaN; rw [decode_default hf]; rfl

/-- The x86 default NaN of binary64: `0xFFF8000000000000`. -/
theorem default_binary64 : default Format.binary64 = 0xFFF8000000000000#64 := rfl
/-- The x86 default NaN of binary32: `0xFFC00000`. -/
theorem default_binary32 : default Format.binary32 = 0xFFC00000#32 := rfl
/-- The x86 default NaN of binary16: `0xFE00`. -/
theorem default_binary16 : default Format.binary16 = 0xFE00#16 := rfl

end NaN

/-! ## NaN propagation -/

namespace NaN

theorem propagate_one (a : Bits f) :
    propagate [a] = if a.isNaN then some (quiet a, { invalid := a.isSNaN }) else none := by
  unfold propagate
  cases ha : a.isNaN <;> simp [List.find?, ha]

/-- Two-operand NaN propagation: the first NaN operand, quieted; invalid iff
some operand is a signalling NaN. -/
theorem propagate_two (a b : Bits f) :
    propagate [a, b] =
      if a.isNaN then some (quiet a, { invalid := a.isSNaN || b.isSNaN })
      else if b.isNaN then some (quiet b, { invalid := b.isSNaN })
      else none := by
  unfold propagate
  cases ha : a.isNaN <;> cases hb : b.isNaN <;>
    simp [List.find?, ha, hb, Bits.isSNaN_of_not_isNaN]

theorem propagate_three (a b c : Bits f) :
    propagate [a, b, c] =
      if a.isNaN then some (quiet a, { invalid := a.isSNaN || b.isSNaN || c.isSNaN })
      else if b.isNaN then some (quiet b, { invalid := b.isSNaN || c.isSNaN })
      else if c.isNaN then some (quiet c, { invalid := c.isSNaN })
      else none := by
  unfold propagate
  cases ha : a.isNaN <;> cases hb : b.isNaN <;> cases hc : c.isNaN <;>
    simp [List.find?, ha, hb, hc, Bits.isSNaN_of_not_isNaN, Bool.or_assoc]

end NaN

/-! ## Addition -/

namespace SSE
open IEEEFloat.Spec

variable {rm : RoundingMode}

/-- The class table of `add`.  Rows, in priority order:
* `a` a NaN: `a` quieted; invalid iff `a` or `b` is a signalling NaN;
* `b` a NaN: `b` quieted; invalid iff `b` is a signalling NaN;
* `∞ + ∞` of equal signs: that infinity; of opposite signs: the default NaN
  with invalid;
* `±∞ + y` and `x + ±∞` with the other operand finite: that infinity, with
  the denormal flag of the finite operand;
* both finite: the finite arithmetic lemma — `finite` of the exact sum, with
  the zero sign `sumZeroSign`, and the denormal flag. -/
theorem add_table (a b : Bits f) :
    Spec.add x86Policy f rm a b =
      if a.isNaN then (NaN.quiet a, { invalid := a.isSNaN || b.isSNaN })
      else if b.isNaN then (NaN.quiet b, { invalid := b.isSNaN })
      else if a.isInf && b.isInf then
        (if a.sign = b.sign then (inf f a.sign, {}) else NaN.invalid f)
      else if a.isInf then (inf f a.sign, denormalFlag f [b])
      else if b.isInf then (inf f b.sign, denormalFlag f [a])
      else
        let (r, fl) := finite f rm ((decode a).rat + (decode b).rat)
          (sumZeroSign f rm (decode a) (decode b))
        (r, fl ||| denormalFlag f [a, b]) := by
  simp only [SSE.add_eq_cases]
  rw [NaN.propagate_two]
  cases ha : a.isNaN
  · cases hb : b.isNaN
    · simp only [Bool.false_eq_true, ite_false]
      unfold Bits.isNaN at ha hb
      unfold Bits.isInf
      rw [← decode_sign a, ← decode_sign b]
      generalize decode a = x at *
      generalize decode b = y at *
      cases x <;> cases y <;> simp_all [Value.isNaN, Value.isInf, Value.sign]
      split <;> simp_all
    · simp
  · simp

theorem add_nan_left {a : Bits f} (b : Bits f) (ha : a.isNaN = true) :
    Spec.add x86Policy f rm a b = (NaN.quiet a, { invalid := a.isSNaN || b.isSNaN }) := by
  rw [add_table]; simp [ha]

theorem add_nan_right {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = true) :
    Spec.add x86Policy f rm a b = (NaN.quiet b, { invalid := b.isSNaN }) := by
  rw [add_table]; simp [ha, hb]

theorem add_inf_inf_same {a b : Bits f} (ha : a.isInf = true) (hb : b.isInf = true)
    (h : a.sign = b.sign) : Spec.add x86Policy f rm a b = (inf f a.sign, {}) := by
  rw [add_table]
  simp [ha, hb, h, Bits.isNaN_eq_false_of_isInf ha, Bits.isNaN_eq_false_of_isInf hb]

theorem add_inf_inf_opp {a b : Bits f} (ha : a.isInf = true) (hb : b.isInf = true)
    (h : a.sign ≠ b.sign) : Spec.add x86Policy f rm a b = NaN.invalid f := by
  rw [add_table]
  simp [ha, hb, h, Bits.isNaN_eq_false_of_isInf ha, Bits.isNaN_eq_false_of_isInf hb]

theorem add_inf_finite {a b : Bits f} (ha : a.isInf = true) (hb : b.isFinite = true) :
    Spec.add x86Policy f rm a b = (inf f a.sign, denormalFlag f [b]) := by
  rw [add_table]
  simp [ha, Bits.isInf_eq_false_of_isFinite hb, Bits.isNaN_eq_false_of_isInf ha,
    Bits.isNaN_eq_false_of_isFinite hb]

theorem add_finite_inf {a b : Bits f} (ha : a.isFinite = true) (hb : b.isInf = true) :
    Spec.add x86Policy f rm a b = (inf f b.sign, denormalFlag f [a]) := by
  rw [add_table]
  simp [hb, Bits.isInf_eq_false_of_isFinite ha, Bits.isNaN_eq_false_of_isInf hb,
    Bits.isNaN_eq_false_of_isFinite ha]

/-- Finite arithmetic for `add`: the rounding of the exact sum, with the IEEE
zero-sign rule, plus the denormal-operand flag. -/
theorem add_finite {a b : Bits f} (ha : a.isFinite = true) (hb : b.isFinite = true) :
    Spec.add x86Policy f rm a b =
      ((finite f rm ((decode a).rat + (decode b).rat) (sumZeroSign f rm (decode a) (decode b))).1,
       (finite f rm ((decode a).rat + (decode b).rat)
          (sumZeroSign f rm (decode a) (decode b))).2 ||| denormalFlag f [a, b]) := by
  rw [add_table]
  simp [Bits.isInf_eq_false_of_isFinite ha, Bits.isInf_eq_false_of_isFinite hb,
    Bits.isNaN_eq_false_of_isFinite ha, Bits.isNaN_eq_false_of_isFinite hb]

/-! ## Subtraction -/

/-- The class table of `sub` (`a - b`): as `add` with the sign of `b`
flipped; in the finite case the zero sign is that of `a + (-b)`. -/
theorem sub_table (a b : Bits f) :
    Spec.sub x86Policy f rm a b =
      if a.isNaN then (NaN.quiet a, { invalid := a.isSNaN || b.isSNaN })
      else if b.isNaN then (NaN.quiet b, { invalid := b.isSNaN })
      else if a.isInf && b.isInf then
        (if a.sign ≠ b.sign then (inf f a.sign, {}) else NaN.invalid f)
      else if a.isInf then (inf f a.sign, denormalFlag f [b])
      else if b.isInf then (inf f (!b.sign), denormalFlag f [a])
      else
        let (r, fl) := finite f rm ((decode a).rat - (decode b).rat)
          (sumZeroSign f rm (decode a) (decode (neg f b)))
        (r, fl ||| denormalFlag f [a, b]) := by
  simp only [SSE.sub_eq_cases]
  rw [NaN.propagate_two, decode_neg]
  cases ha : a.isNaN
  · cases hb : b.isNaN
    · simp only [Bool.false_eq_true, ite_false]
      unfold Bits.isNaN at ha hb
      unfold Bits.isInf
      rw [← decode_sign a, ← decode_sign b]
      generalize decode a = x at *
      generalize decode b = y at *
      cases x <;> cases y <;> simp_all [Value.isNaN, Value.isInf, Value.sign]
      split <;> simp_all
    · simp
  · simp

/-! ## Multiplication -/

/-- The class table of `mul`.  With `s` the xor of the operand signs:
NaN operands as for `add`; `∞ × 0` and `0 × ∞` are invalid (default NaN);
`∞ × y` and `x × ∞` otherwise give the infinity of sign `s`; finite
operands give `finite` of the exact product with zero sign `s`. -/
theorem mul_table (a b : Bits f) :
    Spec.mul x86Policy f rm a b =
      if a.isNaN then (NaN.quiet a, { invalid := a.isSNaN || b.isSNaN })
      else if b.isNaN then (NaN.quiet b, { invalid := b.isSNaN })
      else if a.isInf then
        (if b.isZero then NaN.invalid f else (inf f (a.sign != b.sign), denormalFlag f [b]))
      else if b.isInf then
        (if a.isZero then NaN.invalid f else (inf f (a.sign != b.sign), denormalFlag f [a]))
      else
        let (r, fl) := finite f rm ((decode a).rat * (decode b).rat) (a.sign != b.sign)
        (r, fl ||| denormalFlag f [a, b]) := by
  simp only [SSE.mul_eq_cases]
  rw [NaN.propagate_two]
  cases ha : a.isNaN
  · cases hb : b.isNaN
    · simp only [Bool.false_eq_true, ite_false]
      unfold Bits.isNaN at ha hb
      unfold Bits.isInf Bits.isZero
      generalize decode a = x at *
      generalize decode b = y at *
      cases x <;> cases y <;> simp_all [Value.isNaN, Value.isInf, Value.isZero, Value.cls]
    · simp
  · simp

/-! ## Division -/

/-- The class table of `div` (`a / b`).  With `s` the xor of the signs: NaN
operands as for `add`; `∞ / ∞` invalid; `∞ / y` the infinity of sign `s`;
`x / ∞` the zero of sign `s`; `0 / 0` invalid; `x / 0` (x ≠ 0) the infinity
of sign `s` with divide-by-zero; otherwise `finite` of the exact quotient
with zero sign `s`. -/
theorem div_table (a b : Bits f) :
    Spec.div x86Policy f rm a b =
      if a.isNaN then (NaN.quiet a, { invalid := a.isSNaN || b.isSNaN })
      else if b.isNaN then (NaN.quiet b, { invalid := b.isSNaN })
      else if a.isInf && b.isInf then NaN.invalid f
      else if a.isInf then (inf f (a.sign != b.sign), denormalFlag f [b])
      else if b.isInf then (zero f (a.sign != b.sign), denormalFlag f [a])
      else if b.isZero then
        (if a.isZero then NaN.invalid f else (inf f (a.sign != b.sign), { divByZero := true }))
      else
        let (r, fl) := finite f rm ((decode a).rat / (decode b).rat) (a.sign != b.sign)
        (r, fl ||| denormalFlag f [a, b]) := by
  simp only [SSE.div_eq_cases]
  rw [NaN.propagate_two]
  cases ha : a.isNaN
  · cases hb : b.isNaN
    · simp only [Bool.false_eq_true, ite_false]
      unfold Bits.isNaN at ha hb
      unfold Bits.isInf Bits.isZero
      generalize decode a = x at *
      generalize decode b = y at *
      cases x <;> cases y <;> simp_all [Value.isNaN, Value.isInf]
    · simp
  · simp

/-! ## Square root -/

/-- The class table of `sqrt`: a NaN is quieted (invalid iff signalling);
`√+∞ = +∞`; `√−∞` is invalid; `√±0 = ±0` (the operand itself, no flags); a
negative nonzero finite operand is invalid; a positive finite operand gives
`sqrtPos` of its value, with the denormal flag. -/
theorem sqrt_table (a : Bits f) :
    Spec.sqrt x86Policy f rm a =
      if a.isNaN then (NaN.quiet a, { invalid := a.isSNaN })
      else if a.isInf then (if a.sign then NaN.invalid f else (inf f false, {}))
      else if a.isZero then (a, {})
      else if a.sign then NaN.invalid f
      else let (r, fl) := sqrtPos f rm (decode a).rat; (r, fl ||| denormalFlag f [a]) := by
  simp only [SSE.sqrt_eq_cases]
  rw [NaN.propagate_one]
  cases ha : a.isNaN
  · simp only [Bool.false_eq_true, ite_false]
    unfold Bits.isNaN at ha
    unfold Bits.isInf Bits.isZero
    rw [← decode_sign a]
    generalize decode a = x at *
    rcases x with ⟨s, be, m⟩ | (_ | _) | ⟨s, m⟩ <;> simp_all [Value.isNaN, Value.isInf, Value.sign]
  · simp

/-! ## Fused multiply-add -/

/-- The class table of `fma x y z` (`x * y + z`).  With `zeroInf` the
`0 × ∞` condition and `ps` the sign of the product:
* some NaN operand: the first NaN in the order `x, y, z`, quieted; invalid iff
  some operand is a signalling NaN (so `0 × ∞ + qNaN` raises none; Intel
  SDM Vol. 1 §14.5.2, Table 14-17);
* `zeroInf`: invalid (default NaN);
* an infinite product: `∞ + (−∞)` is invalid, otherwise the infinity of sign
  `ps`;
* `z` infinite (finite product): `z`'s infinity;
* all finite: `finite` of the exact `x * y + z`, with the zero-sign rule. -/
theorem fma_table (x y z : Bits f) :
    Spec.fma x86Policy f rm x y z =
      let zeroInf := (x.isZero && y.isInf) || (x.isInf && y.isZero)
      if x.isNaN || y.isNaN || z.isNaN then
        (NaN.quiet (if x.isNaN then x else if y.isNaN then y else z),
          { invalid := x.isSNaN || y.isSNaN || z.isSNaN })
      else if zeroInf then NaN.invalid f
      else if x.isInf || y.isInf then
        (if z.isInf && z.sign != (x.sign != y.sign) then NaN.invalid f
         else (inf f (x.sign != y.sign), denormalFlag f [x, y, z]))
      else if z.isInf then (inf f z.sign, denormalFlag f [x, y, z])
      else
        let p := (decode x).rat * (decode y).rat
        let zs := if p = 0 && z.isZero && (x.sign != y.sign) == z.sign then x.sign != y.sign
          else rm == .down
        let (r, fl) := finite f rm (p + (decode z).rat) zs
        (r, fl ||| denormalFlag f [x, y, z]) := by
  simp only [SSE.fma_eq_cases]
  rw [NaN.propagate_three, ← decode_sign x, ← decode_sign y, ← decode_sign z]
  have e1 : ∀ c : Bits f, (decode c).isZero = c.isZero := fun _ => rfl
  have e2 : ∀ c : Bits f, (decode c).isInf = c.isInf := fun _ => rfl
  simp only [e1, e2]
  cases hx : x.isNaN
  · cases hy : y.isNaN
    · cases hz : z.isNaN
      · simp
      · simp [hx, hy, Bits.isSNaN_of_not_isNaN]
    · simp [hx, Bits.isSNaN_of_not_isNaN]
  · simp

/-! ## Conversion between formats -/

/-- The class table of `convert`: a NaN by `NaN.convert`; an infinity or
zero keeps its sign; a finite value is rounded to the destination, with
the denormal flag for a subnormal source. -/
theorem convert_table (src dst : Format) (rm : RoundingMode) (a : Bits src) :
    Spec.convert x86Policy rm src dst a =
      if a.isNaN then NaN.convert src dst a
      else if a.isInf then (inf dst a.sign, {})
      else
        let (r, fl) := finite dst rm (decode a).rat a.sign
        (r, fl ||| { denormal := a.isSubnormal }) := by
  simp only [SSE.convert_eq_cases]; unfold Bits.isNaN Bits.isInf Bits.isSubnormal
  rw [← decode_sign a]
  cases decode a <;> simp [Value.isNaN, Value.isInf, Value.sign, inf]

/-! ## Rows of the tables for `Spec.sub x86Policy Spec.mul x86Policy Spec.div x86Policy Spec.sqrt x86Policy convert` -/

section Rows

variable {a b : Bits f}

theorem sub_nan_left (b : Bits f) (ha : a.isNaN = true) :
    Spec.sub x86Policy f rm a b = (NaN.quiet a, { invalid := a.isSNaN || b.isSNaN }) := by
  rw [sub_table]; simp [ha]

theorem sub_nan_right (ha : a.isNaN = false) (hb : b.isNaN = true) :
    Spec.sub x86Policy f rm a b = (NaN.quiet b, { invalid := b.isSNaN }) := by
  rw [sub_table]; simp [ha, hb]

/-- Finite arithmetic for `sub`: the rounding of the exact difference; the
zero sign is that of `a + (-b)`. -/
theorem sub_finite (ha : a.isFinite = true) (hb : b.isFinite = true) :
    Spec.sub x86Policy f rm a b =
      ((finite f rm ((decode a).rat - (decode b).rat)
          (sumZeroSign f rm (decode a) (decode (neg f b)))).1,
       (finite f rm ((decode a).rat - (decode b).rat)
          (sumZeroSign f rm (decode a) (decode (neg f b)))).2 ||| denormalFlag f [a, b]) := by
  rw [sub_table]
  simp [Bits.isInf_eq_false_of_isFinite ha, Bits.isInf_eq_false_of_isFinite hb,
    Bits.isNaN_eq_false_of_isFinite ha, Bits.isNaN_eq_false_of_isFinite hb]

theorem mul_nan_left (b : Bits f) (ha : a.isNaN = true) :
    Spec.mul x86Policy f rm a b = (NaN.quiet a, { invalid := a.isSNaN || b.isSNaN }) := by
  rw [mul_table]; simp [ha]

theorem mul_nan_right (ha : a.isNaN = false) (hb : b.isNaN = true) :
    Spec.mul x86Policy f rm a b = (NaN.quiet b, { invalid := b.isSNaN }) := by
  rw [mul_table]; simp [ha, hb]

theorem mul_inf_zero (ha : a.isInf = true) (hb : b.isZero = true) : Spec.mul x86Policy f rm a b = NaN.invalid f := by
  rw [mul_table]
  simp [ha, hb, Bits.isNaN_eq_false_of_isInf ha,
    Bits.isNaN_eq_false_of_isFinite (Bits.isFinite_of_isZero hb)]

theorem mul_zero_inf (ha : a.isZero = true) (hb : b.isInf = true) : Spec.mul x86Policy f rm a b = NaN.invalid f := by
  rw [mul_table]
  simp [ha, hb, Bits.isNaN_eq_false_of_isInf hb,
    Bits.isNaN_eq_false_of_isFinite (Bits.isFinite_of_isZero ha),
    Bits.isInf_eq_false_of_isFinite (Bits.isFinite_of_isZero ha)]

/-- Finite arithmetic for `mul`: the rounding of the exact product; an
exact zero has the xor of the operand signs. -/
theorem mul_finite (ha : a.isFinite = true) (hb : b.isFinite = true) :
    Spec.mul x86Policy f rm a b =
      ((finite f rm ((decode a).rat * (decode b).rat) (a.sign != b.sign)).1,
       (finite f rm ((decode a).rat * (decode b).rat) (a.sign != b.sign)).2 |||
         denormalFlag f [a, b]) := by
  rw [mul_table]
  simp [Bits.isInf_eq_false_of_isFinite ha, Bits.isInf_eq_false_of_isFinite hb,
    Bits.isNaN_eq_false_of_isFinite ha, Bits.isNaN_eq_false_of_isFinite hb]

theorem div_nan_left (b : Bits f) (ha : a.isNaN = true) :
    Spec.div x86Policy f rm a b = (NaN.quiet a, { invalid := a.isSNaN || b.isSNaN }) := by
  rw [div_table]; simp [ha]

theorem div_nan_right (ha : a.isNaN = false) (hb : b.isNaN = true) :
    Spec.div x86Policy f rm a b = (NaN.quiet b, { invalid := b.isSNaN }) := by
  rw [div_table]; simp [ha, hb]

/-- `x / ±0` for finite nonzero `x`: the infinity of the xor sign, with
divide-by-zero. -/
theorem div_by_zero (ha : a.isFinite = true) (ha0 : a.isZero = false) (hb : b.isZero = true) :
    Spec.div x86Policy f rm a b = (inf f (a.sign != b.sign), { divByZero := true }) := by
  have hbf := Bits.isFinite_of_isZero hb
  rw [div_table]
  simp [ha0, hb, Bits.isInf_eq_false_of_isFinite ha, Bits.isInf_eq_false_of_isFinite hbf,
    Bits.isNaN_eq_false_of_isFinite ha, Bits.isNaN_eq_false_of_isFinite hbf]

theorem div_zero_zero (ha : a.isZero = true) (hb : b.isZero = true) : Spec.div x86Policy f rm a b = NaN.invalid f := by
  have haf := Bits.isFinite_of_isZero ha
  have hbf := Bits.isFinite_of_isZero hb
  rw [div_table]
  simp [ha, hb, Bits.isInf_eq_false_of_isFinite haf, Bits.isInf_eq_false_of_isFinite hbf,
    Bits.isNaN_eq_false_of_isFinite haf, Bits.isNaN_eq_false_of_isFinite hbf]

/-- Finite arithmetic for `div`: the rounding of the exact quotient, for a
nonzero finite divisor. -/
theorem div_finite (ha : a.isFinite = true) (hb : b.isFinite = true) (hb0 : b.isZero = false) :
    Spec.div x86Policy f rm a b =
      ((finite f rm ((decode a).rat / (decode b).rat) (a.sign != b.sign)).1,
       (finite f rm ((decode a).rat / (decode b).rat) (a.sign != b.sign)).2 |||
         denormalFlag f [a, b]) := by
  rw [div_table]
  simp [hb0, Bits.isInf_eq_false_of_isFinite ha, Bits.isInf_eq_false_of_isFinite hb,
    Bits.isNaN_eq_false_of_isFinite ha, Bits.isNaN_eq_false_of_isFinite hb]

theorem sqrt_nan (ha : a.isNaN = true) : Spec.sqrt x86Policy f rm a = (NaN.quiet a, { invalid := a.isSNaN }) := by
  rw [sqrt_table]; simp [ha]

theorem sqrt_zero (ha : a.isZero = true) : Spec.sqrt x86Policy f rm a = (a, {}) := by
  have haf := Bits.isFinite_of_isZero ha
  rw [sqrt_table]
  simp [ha, Bits.isInf_eq_false_of_isFinite haf, Bits.isNaN_eq_false_of_isFinite haf]

theorem sqrt_neg_finite (ha : a.isFinite = true) (ha0 : a.isZero = false) (hs : a.sign = true) :
    Spec.sqrt x86Policy f rm a = NaN.invalid f := by
  rw [sqrt_table]
  simp [ha0, hs, Bits.isInf_eq_false_of_isFinite ha, Bits.isNaN_eq_false_of_isFinite ha]

/-- Finite arithmetic for `sqrt`: a positive finite operand gives `sqrtPos`
of its value. -/
theorem sqrt_pos_finite (ha : a.isFinite = true) (ha0 : a.isZero = false) (hs : a.sign = false) :
    Spec.sqrt x86Policy f rm a = ((sqrtPos f rm (decode a).rat).1,
      (sqrtPos f rm (decode a).rat).2 ||| denormalFlag f [a]) := by
  rw [sqrt_table]
  simp [ha0, hs, Bits.isInf_eq_false_of_isFinite ha, Bits.isNaN_eq_false_of_isFinite ha]

/-- Finite arithmetic for `fma`: three finite operands (so no NaN and no
`0 × ∞` case) give the single rounding of the exact `x * y + z`.  An exact
zero result has the sign of the product `x.sign != y.sign` when the product
is zero, `z` is a zero, and the two signs agree; otherwise the sum is an
exact zero of opposite-signed or nonzero terms and is `-0` exactly in round
down.  The denormal flag is that of the three operands. -/
theorem fma_finite {x y z : Bits f} (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hz : z.isFinite = true) :
    Spec.fma x86Policy f rm x y z =
      ((finite f rm ((decode x).rat * (decode y).rat + (decode z).rat)
          (if (decode x).rat * (decode y).rat = 0 && z.isZero && (x.sign != y.sign) == z.sign
           then x.sign != y.sign else rm == .down)).1,
       (finite f rm ((decode x).rat * (decode y).rat + (decode z).rat)
          (if (decode x).rat * (decode y).rat = 0 && z.isZero && (x.sign != y.sign) == z.sign
           then x.sign != y.sign else rm == .down)).2 ||| denormalFlag f [x, y, z]) := by
  rw [fma_table]
  simp [Bits.isInf_eq_false_of_isFinite hx, Bits.isInf_eq_false_of_isFinite hy,
    Bits.isInf_eq_false_of_isFinite hz, Bits.isNaN_eq_false_of_isFinite hx,
    Bits.isNaN_eq_false_of_isFinite hy, Bits.isNaN_eq_false_of_isFinite hz]

theorem convert_nan (src dst : Format) (rm : RoundingMode) {a : Bits src} (ha : a.isNaN = true) :
    Spec.convert x86Policy rm src dst a = NaN.convert src dst a := by
  rw [convert_table]; simp [ha]

/-- Finite arithmetic for `convert`: the rounding of the source value; an
exact zero keeps its sign. -/
theorem convert_finite (src dst : Format) (rm : RoundingMode) {a : Bits src}
    (ha : a.isFinite = true) :
    Spec.convert x86Policy rm src dst a = ((finite dst rm (decode a).rat a.sign).1,
      (finite dst rm (decode a).rat a.sign).2 ||| { denormal := a.isSubnormal }) := by
  rw [convert_table]
  simp [Bits.isInf_eq_false_of_isFinite ha, Bits.isNaN_eq_false_of_isFinite ha]

/-- **Converting a finite input rounds its value**: the result bits of
`convert` on a finite input are those of `finite` of its value, with its sign
for an exact zero. -/
theorem convert_fst_of_isFinite (src dst : Format) (rm : RoundingMode) {a : Bits src}
    (ha : a.isFinite = true) :
    (Spec.convert x86Policy rm src dst a).1 = (finite dst rm (decode a).rat (decode a).sign).1 := by
  rw [convert_finite src dst rm ha, Ref.decode_sign]

end Rows

end SSE

namespace NaN

theorem convert_frac_lt (src dst : Format) (a : Bits src) :
    (if src.fracBits ≤ dst.fracBits then a.frac * 2 ^ (dst.fracBits - src.fracBits)
      else a.frac / 2 ^ (src.fracBits - dst.fracBits)) < 2 ^ dst.fracBits := by
  have h := a.frac_lt
  split
  · rename_i hle
    have : 2 ^ dst.fracBits = 2 ^ src.fracBits * 2 ^ (dst.fracBits - src.fracBits) := by
      rw [← Nat.pow_add]; congr 1; lia
    rw [this]
    exact Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos _)
  · rename_i hle
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by lia))

/-- A converted NaN: the sign is kept, the fraction is shifted to the
destination width with the quiet bit set; it is a quiet NaN; invalid iff the
source is signalling. -/
theorem decode_convert (src dst : Format) (hdst : dst.WF) (a : Bits src) :
    decode (convert src dst a).1 =
      .nan a.sign ((if src.fracBits ≤ dst.fracBits then a.frac * 2 ^ (dst.fracBits - src.fracBits)
        else a.frac / 2 ^ (src.fracBits - dst.fracBits)) ||| Value.quietBit dst) := by
  unfold convert
  apply decode_encode
  refine ⟨?_, Nat.or_lt_two_pow (convert_frac_lt src dst a) (Bits.quietBit_lt hdst)⟩
  apply Nat.pos_of_ne_zero
  intro h
  have := Bits.testBit_quietBit_self dst
    (if src.fracBits ≤ dst.fracBits then a.frac * 2 ^ (dst.fracBits - src.fracBits)
        else a.frac / 2 ^ (src.fracBits - dst.fracBits))
  rw [h, Nat.zero_div] at this
  exact absurd this (by decide)

theorem convert_isQNaN (src dst : Format) (hdst : dst.WF) (a : Bits src) :
    (convert src dst a).1.isQNaN = true ∧ (convert src dst a).1.sign = a.sign ∧
      (convert src dst a).2 = { invalid := a.isSNaN } := by
  refine ⟨?_, ?_, rfl⟩
  · unfold Bits.isQNaN; rw [decode_convert src dst hdst]
    simp [Value.isQNaN, Value.cls, Bits.testBit_quietBit_self]
  · rw [← decode_sign, decode_convert src dst hdst]; rfl

theorem convert_isNaN (src dst : Format) (hdst : dst.WF) (a : Bits src) :
    (convert src dst a).1.isNaN = true := by
  unfold Bits.isNaN; rw [decode_convert src dst hdst]; rfl

end NaN

end X86Float

