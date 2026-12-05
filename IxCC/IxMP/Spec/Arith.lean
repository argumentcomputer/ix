/-!
# Limb arithmetic (`IxMP.Spec.Arith`)

The arithmetic facts every kernel proof needs, stated once over naturals. A kernel's loop
invariant relates windows (`IxMP.Spec.natOfWindow`) of its operands and result; each lemma below
is one step of such a loop, or a bound on one limb operation:

* `add_carry_step`: one limb of an addition chain with carry (`addN`);
* `sub_borrow_step`: one limb of a subtraction chain with borrow (`subN`);
* `addMul_step`: one limb of a multiply-accumulate row (`mul1`, `addMul1`);
* `subMul_step`: one limb of a multiply-subtract row (`subMul1`);
* `divRem_step`: one limb of a division by a single limb, from the top (`divRem1`);
* the 64 × 64 → 128 product identity (`mul_lt_base_mul_base`, `mul_add_add_lt_base_mul_base`,
  `mul_div_base_lt`) and the 128-by-64 division identity (`div_wide_lt`, `div_wide_spec`).

The steps are stated with the shapes of the limb primitives' specifications
(`IxCC.BigNat.addCarry64_spec` and its siblings, re-exported by `IxMP.Word`) and of
`natOfWindow_succ_high` (a loop from low to high limbs) or `natOfWindow_succ` (a loop from high to
low limbs), so that a kernel proof instantiates them without rearranging.

This module imports nothing beyond Lean's prelude `Init`.
-/

set_option autoImplicit false

namespace IxMP.Spec

/-! ## One step of a loop over limbs -/

/-- **One limb of an addition chain.** After `n` limbs the partial sum `S` and the carry `c`
account for the low parts `X`, `Y` of the operands and the carry in `cin`; the limb step
`s + c' * 2^64 = x + y + c` (`addCarry64_spec`) extends this to `n + 1` limbs. -/
theorem add_carry_step {X Y S cin c c' x y s n : Nat}
    (hacc : S + c * (2 ^ 64) ^ n = X + Y + cin)
    (hstep : s + c' * 2 ^ 64 = x + y + c) :
    (S + (2 ^ 64) ^ n * s) + c' * (2 ^ 64) ^ (n + 1) =
      (X + (2 ^ 64) ^ n * x) + (Y + (2 ^ 64) ^ n * y) + cin := by
  have h1 : (2 ^ 64) ^ n * (s + c' * 2 ^ 64) = (2 ^ 64) ^ n * (x + y + c) := by rw [hstep]
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at h1
  have h2 : c' * (2 ^ 64) ^ (n + 1) = (2 ^ 64) ^ n * (c' * 2 ^ 64) := by
    rw [Nat.pow_succ (2 ^ 64) n]
    exact Nat.mul_left_comm _ _ _
  have h3 : c * (2 ^ 64) ^ n = (2 ^ 64) ^ n * c := Nat.mul_comm _ _
  rw [h2]
  rw [h3] at hacc
  omega

/-- **One limb of a subtraction chain.** `S` and the borrow `b` satisfy `S + Y + bin = X + b * B^n`
after `n` limbs; the limb step `s + y + b = x + b' * 2^64` (`subBorrow64_spec`) extends it. -/
theorem sub_borrow_step {X Y S bin b b' x y s n : Nat}
    (hacc : S + Y + bin = X + b * (2 ^ 64) ^ n)
    (hstep : s + y + b = x + b' * 2 ^ 64) :
    (S + (2 ^ 64) ^ n * s) + (Y + (2 ^ 64) ^ n * y) + bin =
      (X + (2 ^ 64) ^ n * x) + b' * (2 ^ 64) ^ (n + 1) := by
  have h1 : (2 ^ 64) ^ n * (s + y + b) = (2 ^ 64) ^ n * (x + b' * 2 ^ 64) := by rw [hstep]
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at h1
  have h2 : b' * (2 ^ 64) ^ (n + 1) = (2 ^ 64) ^ n * (b' * 2 ^ 64) := by
    rw [Nat.pow_succ (2 ^ 64) n]
    exact Nat.mul_left_comm _ _ _
  have h3 : b * (2 ^ 64) ^ n = (2 ^ 64) ^ n * b := Nat.mul_comm _ _
  rw [h2]
  rw [h3] at hacc
  omega

/-- **One limb of a multiply-accumulate row** `R = X * m + ACC + cin`. The limb step
`s + c' * 2^64 = x * m + acc + c` (`mulAddCarry64_spec`, with `acc = 0` for `mul1`) extends the
row by one limb. -/
theorem addMul_step {X ACC S cin c c' x acc s m n : Nat}
    (hacc : S + c * (2 ^ 64) ^ n = X * m + ACC + cin)
    (hstep : s + c' * 2 ^ 64 = x * m + acc + c) :
    (S + (2 ^ 64) ^ n * s) + c' * (2 ^ 64) ^ (n + 1) =
      (X + (2 ^ 64) ^ n * x) * m + (ACC + (2 ^ 64) ^ n * acc) + cin := by
  have h := add_carry_step (X := X * m) (Y := ACC) (x := x * m) (y := acc) hacc hstep
  rw [h, Nat.add_mul, Nat.mul_assoc]

/-- **One limb of a multiply-subtract row** `S = ACC - X * m` (`subMul1`). After `n` limbs,
`S + X * m + cin = ACC + c * B^n`, where `c` carries both the product's high part and the
borrow. The limb step multiplies with the carry in (`lo + hi * 2^64 = x * m + c`,
`mulAddCarry64_spec` with `acc = 0`), subtracts the low part (`s + lo = acc + bw * 2^64`,
`subBorrow64_spec` with no borrow in), and carries `hi + bw` out. -/
theorem subMul_step {X ACC S cin c x acc s m n lo hi bw : Nat}
    (hacc : S + X * m + cin = ACC + c * (2 ^ 64) ^ n)
    (hmul : lo + hi * 2 ^ 64 = x * m + c)
    (hsub : s + lo = acc + bw * 2 ^ 64) :
    (S + (2 ^ 64) ^ n * s) + (X + (2 ^ 64) ^ n * x) * m + cin =
      (ACC + (2 ^ 64) ^ n * acc) + (hi + bw) * (2 ^ 64) ^ (n + 1) := by
  have h1 : (2 ^ 64) ^ n * (lo + hi * 2 ^ 64) = (2 ^ 64) ^ n * (x * m + c) := by rw [hmul]
  have h2 : (2 ^ 64) ^ n * (s + lo) = (2 ^ 64) ^ n * (acc + bw * 2 ^ 64) := by rw [hsub]
  rw [Nat.mul_add, Nat.mul_add] at h1 h2
  have h3 : (hi + bw) * (2 ^ 64) ^ (n + 1) =
      (2 ^ 64) ^ n * (hi * 2 ^ 64) + (2 ^ 64) ^ n * (bw * 2 ^ 64) := by
    rw [Nat.pow_succ (2 ^ 64) n, Nat.add_mul, Nat.mul_left_comm hi, Nat.mul_left_comm bw]
  have h4 : c * (2 ^ 64) ^ n = (2 ^ 64) ^ n * c := Nat.mul_comm _ _
  have h5 : (X + (2 ^ 64) ^ n * x) * m = X * m + (2 ^ 64) ^ n * (x * m) := by
    rw [Nat.add_mul, Nat.mul_assoc]
  rw [h3, h5]
  rw [h4] at hacc
  omega

/-- **One limb of a division by a single limb, from the top.** After the top limbs `X` the
quotient `Q` and remainder `R` satisfy `Q * d + R = X`; the limb step
`q * d + r = R * 2^64 + x` (`divWide64_spec`) extends this to the window one limb lower,
`x + 2^64 * X` (`natOfWindow_succ`), with quotient `q + 2^64 * Q`. -/
theorem divRem_step {X Q R x q r d : Nat}
    (hacc : Q * d + R = X)
    (hstep : q * d + r = R * 2 ^ 64 + x) :
    (q + 2 ^ 64 * Q) * d + r = x + 2 ^ 64 * X := by
  have h1 : 2 ^ 64 * (Q * d) + 2 ^ 64 * R = 2 ^ 64 * X := by rw [← Nat.mul_add, hacc]
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

/-! ## The 64 × 64 → 128 product and the 128-by-64 division -/

/-- The product of two limbs fits two limbs. -/
theorem mul_lt_base_mul_base {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    a * b < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt ha hb

/-- **A product plus two limbs fits two limbs**: `(2^64 - 1)^2 + 2 (2^64 - 1) = 2^128 - 1`. The
bound behind `mulAddCarry64`. -/
theorem mul_add_add_lt_base_mul_base {a b c d : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hc : c < 2 ^ 64) (hd : d < 2 ^ 64) : a * b + c + d < 2 ^ 64 * 2 ^ 64 := by
  have hprod : a * b ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- **The 64 × 64 → 128 product identity**: a natural is its low limb plus its high part times
`2^64`, and for a product of two limbs the high part is a limb. -/
theorem mul_div_base_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    a * b / 2 ^ 64 < 2 ^ 64 := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)]
  exact mul_lt_base_mul_base ha hb

theorem mod_add_div_base (p : Nat) : p % 2 ^ 64 + p / 2 ^ 64 * 2 ^ 64 = p :=
  Nat.mod_add_div' p (2 ^ 64)

/-- **The 128-by-64 division identity**: with `hi < d` the quotient of `hi * 2^64 + lo` by `d`
is a limb. -/
theorem div_wide_lt {hi lo d : Nat} (hlo : lo < 2 ^ 64) (h : hi < d) :
    (hi * 2 ^ 64 + lo) / d < 2 ^ 64 := by
  have hd : 0 < d := by omega
  rw [Nat.div_lt_iff_lt_mul hd]
  have hle : hi + 1 ≤ d := h
  have hmul : (hi + 1) * 2 ^ 64 ≤ d * 2 ^ 64 := Nat.mul_le_mul_right _ hle
  omega

/-- ... with its quotient and remainder. -/
theorem div_wide_spec {hi lo d : Nat} (hlo : lo < 2 ^ 64) (h : hi < d) :
    (hi * 2 ^ 64 + lo) / d * d + (hi * 2 ^ 64 + lo) % d = hi * 2 ^ 64 + lo ∧
      (hi * 2 ^ 64 + lo) % d < d ∧ (hi * 2 ^ 64 + lo) / d < 2 ^ 64 :=
  ⟨Nat.div_add_mod' _ _, Nat.mod_lt _ (by omega), div_wide_lt hlo h⟩

end IxMP.Spec
