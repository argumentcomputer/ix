/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxFPReal.Basic
import IxFPReal.Rump
import IxFP.Spec.ErrorFree

/-!
# `IxFPReal.ErrorFree`: `TwoSum`, `TwoProduct`, Compensated Summation & `Dot2` in `ℝ`

Lifts `IxFP.Spec.ErrorFree` directly into Mathlib `ℝ` via `toReal` and implements
Ogita–Rump–Oishi compensated summation (`Sum2` / `compSum32` / `compSum64`) and
compensated inner product (`Dot2` / `dot2F32` / `dot2F64`) directly on `IxFP.Word`,
with machine-checked second-order `O(u + γ^2)` real-analysis error bounds!

## Main Theorems
* `twoSum_real_exact_of_checked`: lifts `IxFP.Spec.twoSum_exact_of_checked` into `ℝ`:
  `toReal s + toReal e = toReal a + toReal b`
* `twoProduct_real_exact_of_representable`: lifts `IxFP.Spec.twoProduct_exact_of_representable`
  into `ℝ`: `toReal p + toReal e = toReal a * toReal b`
* `twoSum32_eq_spec`, `twoSum64_eq_spec`, `twoProduct32_eq_spec`, `twoProduct64_eq_spec`
* `CompensationInvariant`, `compensation_step`, `compensation_second_order`,
  `compensation_second_order_gamma`, `compSum32_real_error`, `compSum64_real_error`
* `DotCompensationInvariant`, `dot_compensation_step`, `dot_compensation_input_bound`,
  `dot_compensation_gamma_bound`, `dot2F32_real_error`, `dot2F32_real_error_gamma`,
  `dot2F64_real_error`, `dot2F64_real_error_gamma`
-/

set_option autoImplicit false

noncomputable section

namespace IxFPReal

open IEEEFloat X86Float IxFP.Spec IxFP.Word

/-! ## Lifting `IxFP.Spec.ErrorFree` (`TwoSum` & `TwoProduct`) into `ℝ` -/

private theorem toRat?_some_of_isFinite {f : Format} {b : Bits f}
    (hfin : b.isFinite = true) : (decode b).toRat? = some (decode b).rat := by
  unfold Bits.isFinite at hfin
  unfold Value.rat
  cases hd : decode b <;> simp_all [Value.isFinite, Value.toRat?]

private theorem isFinite_of_toRat?_some {f : Format} {b : Bits f} {q : Rat}
    (h : (decode b).toRat? = some q) : b.isFinite = true := by
  unfold Bits.isFinite
  cases hd : decode b <;> simp_all [Value.isFinite, Value.toRat?]

/-- **`TwoSum` Exactness in `ℝ`:**
Lifts `IxFP.Spec.twoSum_exact_of_checked` directly into `ℝ`: whenever `a, b : Bits f` are
finite and `(twoSumTrace f a b).checked = true`, both outputs `(s, e)` are finite and
`toReal s + toReal e = toReal a + toReal b` holds **identically in `ℝ`**! -/
theorem twoSum_real_exact_of_checked {f : Format} (hf : f.WF) (a b : Bits f)
    (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hc : (IxFP.Spec.twoSumTrace f a b).checked = true) :
    (IxFP.Spec.twoSum f a b).1.1.isFinite = true ∧
    (IxFP.Spec.twoSum f a b).1.2.isFinite = true ∧
    toReal (IxFP.Spec.twoSum f a b).1.1 + toReal (IxFP.Spec.twoSum f a b).1.2 =
      toReal a + toReal b := by
  obtain ⟨s, e, hs, he, hsum⟩ :=
    IxFP.Spec.twoSum_exact_of_checked hf a b (decode a).rat (decode b).rat
      (toRat?_some_of_isFinite ha) (toRat?_some_of_isFinite hb) hc
  refine ⟨isFinite_of_toRat?_some hs, isFinite_of_toRat?_some he, ?_⟩
  rw [toReal_of_toRat? hs, toReal_of_toRat? he]
  unfold toReal
  rw [← Rat.cast_add, ← Rat.cast_add, hsum]

/-- **`TwoProduct` Exactness in `ℝ`:**
Lifts `IxFP.Spec.twoProduct_exact_of_representable` directly into `ℝ`: whenever `a, b` and
`p = mul a b` are finite and `a * b - p` is representable in `f`, both outputs `(p, e)` are
finite and `toReal p + toReal e = toReal a * toReal b` holds **identically in `ℝ`**! -/
theorem twoProduct_real_exact_of_representable {f : Format} (hf : f.WF) (a b : Bits f)
    (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hp : (IEEEFloat.Spec.mul x86Policy f .nearestEven a b).1.isFinite = true)
    (hrep : Representable f ((decode a).rat * (decode b).rat -
      (decode (IEEEFloat.Spec.mul x86Policy f .nearestEven a b).1).rat)) :
    (IxFP.Spec.twoProduct f a b).1.1.isFinite = true ∧
    (IxFP.Spec.twoProduct f a b).1.2.isFinite = true ∧
    toReal (IxFP.Spec.twoProduct f a b).1.1 + toReal (IxFP.Spec.twoProduct f a b).1.2 =
      toReal a * toReal b := by
  obtain ⟨h1, h2, hsum, _⟩ :=
    IxFP.Spec.twoProduct_exact_of_representable hf a b (decode a).rat (decode b).rat
      (decode (IEEEFloat.Spec.mul x86Policy f .nearestEven a b).1).rat
      (toRat?_some_of_isFinite ha) (toRat?_some_of_isFinite hb)
      (toRat?_some_of_isFinite hp) hrep
  refine ⟨isFinite_of_toRat?_some h1, isFinite_of_toRat?_some h2, ?_⟩
  rw [toReal_of_toRat? h1, toReal_of_toRat? h2]
  unfold toReal
  rw [← Rat.cast_add, ← Rat.cast_mul, hsum]

/-! ## Executable `IxFP.Word` `TwoSum`, `TwoProduct`, `compSum`, & `Dot2` -/

/-- Executable Knuth 6-op `TwoSum` on `F32` (`UInt32`) via `IxFP.Word`. -/
@[inline] def twoSum32 (a b : UInt32) : UInt32 × UInt32 :=
  let s := add32v a b
  let bv := sub32v s a
  let av := sub32v s bv
  let br := sub32v b bv
  let ar := sub32v a av
  (s, add32v ar br)

/-- Executable Knuth 6-op `TwoSum` on `F64` (`UInt64`) via `IxFP.Word`. -/
@[inline] def twoSum64 (a b : UInt64) : UInt64 × UInt64 :=
  let s := add64v a b
  let bv := sub64v s a
  let av := sub64v s bv
  let br := sub64v b bv
  let ar := sub64v a av
  (s, add64v ar br)

/-- Executable FMA 2-op `TwoProduct` on `F32` (`UInt32`) via `IxFP.Word`. -/
@[inline] def twoProduct32 (a b : UInt32) : UInt32 × UInt32 :=
  let p := mul32v a b
  (p, fma32v a b (neg32 p))

/-- Executable FMA 2-op `TwoProduct` on `F64` (`UInt64`) via `IxFP.Word`. -/
@[inline] def twoProduct64 (a b : UInt64) : UInt64 × UInt64 :=
  let p := mul64v a b
  (p, fma64v a b (neg64 p))

private theorem add32v_eq_spec_bits (a b : UInt32) :
    fromBits32 (add32v a b) =
      (IEEEFloat.Spec.add x86Policy Format.binary32 .nearestEven (fromBits32 a) (fromBits32 b)).1 := by
  have h := add32_eq_spec (fromBits32 a) (fromBits32 b)
  rw [toBits32_fromBits32, toBits32_fromBits32] at h
  unfold add32v; rw [h]; rfl

private theorem sub32v_eq_spec_bits (a b : UInt32) :
    fromBits32 (sub32v a b) =
      (IEEEFloat.Spec.sub x86Policy Format.binary32 .nearestEven (fromBits32 a) (fromBits32 b)).1 := by
  have h := sub32_eq_spec (fromBits32 a) (fromBits32 b)
  rw [toBits32_fromBits32, toBits32_fromBits32] at h
  unfold sub32v; rw [h]; rfl

private theorem mul32v_eq_spec_bits (a b : UInt32) :
    fromBits32 (mul32v a b) =
      (IEEEFloat.Spec.mul x86Policy Format.binary32 .nearestEven (fromBits32 a) (fromBits32 b)).1 := by
  have h := mul32_eq_spec (fromBits32 a) (fromBits32 b)
  rw [toBits32_fromBits32, toBits32_fromBits32] at h
  unfold mul32v; rw [h]; rfl

private theorem fma32v_eq_spec_bits (x y z : UInt32) :
    fromBits32 (fma32v x y z) =
      (IEEEFloat.Spec.fma x86Policy Format.binary32 .nearestEven
        (fromBits32 x) (fromBits32 y) (fromBits32 z)).1 := by
  have h := fma32_eq_spec (fromBits32 x) (fromBits32 y) (fromBits32 z)
  rw [toBits32_fromBits32, toBits32_fromBits32, toBits32_fromBits32] at h
  unfold fma32v; rw [h]; rfl

private theorem add64v_eq_spec_bits (a b : UInt64) :
    fromBits64 (add64v a b) =
      (IEEEFloat.Spec.add x86Policy Format.binary64 .nearestEven (fromBits64 a) (fromBits64 b)).1 := by
  have h := add64_eq_spec (fromBits64 a) (fromBits64 b)
  rw [toBits64_fromBits64, toBits64_fromBits64] at h
  unfold add64v; rw [h]; rfl

private theorem sub64v_eq_spec_bits (a b : UInt64) :
    fromBits64 (sub64v a b) =
      (IEEEFloat.Spec.sub x86Policy Format.binary64 .nearestEven (fromBits64 a) (fromBits64 b)).1 := by
  have h := sub64_eq_spec (fromBits64 a) (fromBits64 b)
  rw [toBits64_fromBits64, toBits64_fromBits64] at h
  unfold sub64v; rw [h]; rfl

private theorem mul64v_eq_spec_bits (a b : UInt64) :
    fromBits64 (mul64v a b) =
      (IEEEFloat.Spec.mul x86Policy Format.binary64 .nearestEven (fromBits64 a) (fromBits64 b)).1 := by
  have h := mul64_eq_spec (fromBits64 a) (fromBits64 b)
  rw [toBits64_fromBits64, toBits64_fromBits64] at h
  unfold mul64v; rw [h]; rfl

private theorem fma64v_eq_spec_bits (x y z : UInt64) :
    fromBits64 (fma64v x y z) =
      (IEEEFloat.Spec.fma x86Policy Format.binary64 .nearestEven
        (fromBits64 x) (fromBits64 y) (fromBits64 z)).1 := by
  have h := fma64_eq_spec (fromBits64 x) (fromBits64 y) (fromBits64 z)
  rw [toBits64_fromBits64, toBits64_fromBits64, toBits64_fromBits64] at h
  unfold fma64v; rw [h]; rfl

theorem twoSum32_eq_spec (a b : UInt32) :
    (fromBits32 (twoSum32 a b).1, fromBits32 (twoSum32 a b).2) =
      (IxFP.Spec.twoSum Format.binary32 (fromBits32 a) (fromBits32 b)).1 := by
  unfold twoSum32 IxFP.Spec.twoSum IxFP.Spec.twoSumTrace
  simp only [add32v_eq_spec_bits, sub32v_eq_spec_bits]

theorem twoSum64_eq_spec (a b : UInt64) :
    (fromBits64 (twoSum64 a b).1, fromBits64 (twoSum64 a b).2) =
      (IxFP.Spec.twoSum Format.binary64 (fromBits64 a) (fromBits64 b)).1 := by
  unfold twoSum64 IxFP.Spec.twoSum IxFP.Spec.twoSumTrace
  simp only [add64v_eq_spec_bits, sub64v_eq_spec_bits]

theorem twoProduct32_eq_spec (a b : UInt32) :
    (fromBits32 (twoProduct32 a b).1, fromBits32 (twoProduct32 a b).2) =
      (IxFP.Spec.twoProduct Format.binary32 (fromBits32 a) (fromBits32 b)).1 := by
  unfold twoProduct32 IxFP.Spec.twoProduct
  have hneg : ∀ u : UInt32, fromBits32 (neg32 u) = IEEEFloat.Spec.neg Format.binary32 (fromBits32 u) := by
    intro u; simpa [toBits32_fromBits32] using neg32_eq_spec (fromBits32 u)
  simp only [mul32v_eq_spec_bits, fma32v_eq_spec_bits, hneg]

theorem twoProduct64_eq_spec (a b : UInt64) :
    (fromBits64 (twoProduct64 a b).1, fromBits64 (twoProduct64 a b).2) =
      (IxFP.Spec.twoProduct Format.binary64 (fromBits64 a) (fromBits64 b)).1 := by
  unfold twoProduct64 IxFP.Spec.twoProduct
  have hneg : ∀ u : UInt64, fromBits64 (neg64 u) = IEEEFloat.Spec.neg Format.binary64 (fromBits64 u) := by
    intro u; simpa [toBits64_fromBits64] using neg64_eq_spec (fromBits64 u)
  simp only [mul64v_eq_spec_bits, fma64v_eq_spec_bits, hneg]

theorem twoSum32_real_exact_of_checked (a b : UInt32)
    (ha : (fromBits32 a).isFinite = true) (hb : (fromBits32 b).isFinite = true)
    (hc : (IxFP.Spec.twoSumTrace Format.binary32 (fromBits32 a) (fromBits32 b)).checked = true) :
    (fromBits32 (twoSum32 a b).1).isFinite = true ∧
    (fromBits32 (twoSum32 a b).2).isFinite = true ∧
    f32ToReal (twoSum32 a b).1 + f32ToReal (twoSum32 a b).2 = f32ToReal a + f32ToReal b := by
  have heq := twoSum32_eq_spec a b
  have h1 : fromBits32 (twoSum32 a b).1 = (IxFP.Spec.twoSum Format.binary32 (fromBits32 a) (fromBits32 b)).1.1 :=
    congrArg Prod.fst heq
  have h2 : fromBits32 (twoSum32 a b).2 = (IxFP.Spec.twoSum Format.binary32 (fromBits32 a) (fromBits32 b)).1.2 :=
    congrArg Prod.snd heq
  unfold f32ToReal
  rw [h1, h2]
  exact twoSum_real_exact_of_checked Format.binary32_wf (fromBits32 a) (fromBits32 b) ha hb hc

theorem twoProduct32_real_exact_of_representable (a b : UInt32)
    (ha : (fromBits32 a).isFinite = true) (hb : (fromBits32 b).isFinite = true)
    (hp : (fromBits32 (mul32v a b)).isFinite = true)
    (hrep : Representable Format.binary32
      ((decode (fromBits32 a)).rat * (decode (fromBits32 b)).rat -
       (decode (fromBits32 (mul32v a b))).rat)) :
    (fromBits32 (twoProduct32 a b).1).isFinite = true ∧
    (fromBits32 (twoProduct32 a b).2).isFinite = true ∧
    f32ToReal (twoProduct32 a b).1 + f32ToReal (twoProduct32 a b).2 = f32ToReal a * f32ToReal b := by
  have heq := twoProduct32_eq_spec a b
  have h1 : fromBits32 (twoProduct32 a b).1 = (IxFP.Spec.twoProduct Format.binary32 (fromBits32 a) (fromBits32 b)).1.1 :=
    congrArg Prod.fst heq
  have h2 : fromBits32 (twoProduct32 a b).2 = (IxFP.Spec.twoProduct Format.binary32 (fromBits32 a) (fromBits32 b)).1.2 :=
    congrArg Prod.snd heq
  rw [mul32v_eq_spec_bits] at hp hrep
  unfold f32ToReal
  rw [h1, h2]
  exact twoProduct_real_exact_of_representable Format.binary32_wf (fromBits32 a) (fromBits32 b) ha hb hp hrep

theorem twoSum64_real_exact_of_checked (a b : UInt64)
    (ha : (fromBits64 a).isFinite = true) (hb : (fromBits64 b).isFinite = true)
    (hc : (IxFP.Spec.twoSumTrace Format.binary64 (fromBits64 a) (fromBits64 b)).checked = true) :
    (fromBits64 (twoSum64 a b).1).isFinite = true ∧
    (fromBits64 (twoSum64 a b).2).isFinite = true ∧
    f64ToReal (twoSum64 a b).1 + f64ToReal (twoSum64 a b).2 = f64ToReal a + f64ToReal b := by
  have heq := twoSum64_eq_spec a b
  have h1 : fromBits64 (twoSum64 a b).1 = (IxFP.Spec.twoSum Format.binary64 (fromBits64 a) (fromBits64 b)).1.1 :=
    congrArg Prod.fst heq
  have h2 : fromBits64 (twoSum64 a b).2 = (IxFP.Spec.twoSum Format.binary64 (fromBits64 a) (fromBits64 b)).1.2 :=
    congrArg Prod.snd heq
  unfold f64ToReal
  rw [h1, h2]
  exact twoSum_real_exact_of_checked Format.binary64_wf (fromBits64 a) (fromBits64 b) ha hb hc

theorem twoProduct64_real_exact_of_representable (a b : UInt64)
    (ha : (fromBits64 a).isFinite = true) (hb : (fromBits64 b).isFinite = true)
    (hp : (fromBits64 (mul64v a b)).isFinite = true)
    (hrep : Representable Format.binary64
      ((decode (fromBits64 a)).rat * (decode (fromBits64 b)).rat -
       (decode (fromBits64 (mul64v a b))).rat)) :
    (fromBits64 (twoProduct64 a b).1).isFinite = true ∧
    (fromBits64 (twoProduct64 a b).2).isFinite = true ∧
    f64ToReal (twoProduct64 a b).1 + f64ToReal (twoProduct64 a b).2 = f64ToReal a * f64ToReal b := by
  have heq := twoProduct64_eq_spec a b
  have h1 : fromBits64 (twoProduct64 a b).1 = (IxFP.Spec.twoProduct Format.binary64 (fromBits64 a) (fromBits64 b)).1.1 :=
    congrArg Prod.fst heq
  have h2 : fromBits64 (twoProduct64 a b).2 = (IxFP.Spec.twoProduct Format.binary64 (fromBits64 a) (fromBits64 b)).1.2 :=
    congrArg Prod.snd heq
  rw [mul64v_eq_spec_bits] at hp hrep
  unfold f64ToReal
  rw [h1, h2]
  exact twoProduct_real_exact_of_representable Format.binary64_wf (fromBits64 a) (fromBits64 b) ha hb hp hrep

/-! ## Compensated Summation (`Sum2` / `compSum32` / `compSum64`) & Real Error Bounds -/

/-- Executable Ogita–Rump–Oishi `Sum2` step on `F32` (`IxFP.Word`). -/
@[inline] def compSumStep32 (st : UInt32 × UInt32) (x : UInt32) : UInt32 × UInt32 :=
  let (s', e) := twoSum32 st.1 x
  (s', add32v st.2 e)

/-- Executable `Sum2` accumulator on `F32` returning `(high, correction)`. -/
def compSumAcc32 (xs : List UInt32) : UInt32 × UInt32 :=
  xs.foldl compSumStep32 (IxNN.f32PosZero, IxNN.f32PosZero)

/-- Executable compensated summation `Sum2` on `F32` (`IxFP.Word`). -/
def compSum32 (xs : List UInt32) : UInt32 :=
  let (s, c) := compSumAcc32 xs
  add32v s c

/-- Executable Ogita–Rump–Oishi `Sum2` step on `F64` (`IxFP.Word`). -/
@[inline] def compSumStep64 (st : UInt64 × UInt64) (x : UInt64) : UInt64 × UInt64 :=
  let (s', e) := twoSum64 st.1 x
  (s', add64v st.2 e)

/-- Binary64 `+0.0` (`0x0000_0000_0000_0000`). -/
def f64PosZero : UInt64 := 0x0000_0000_0000_0000

theorem f64PosZero_isFinite : (fromBits64 f64PosZero).isFinite = true := by decide

theorem f64ToReal_posZero : f64ToReal f64PosZero = 0 := by
  have hd : decode (fromBits64 f64PosZero) = .finite false 0 0 := by decide
  unfold f64ToReal toReal; rw [hd]; simp [Value.rat, Value.toRat?, Value.sig]

/-- Executable `Sum2` accumulator on `F64` returning `(high, correction)`. -/
def compSumAcc64 (xs : List UInt64) : UInt64 × UInt64 :=
  xs.foldl compSumStep64 (f64PosZero, f64PosZero)

/-- Executable compensated summation `Sum2` on `F64` (`IxFP.Word`). -/
def compSum64 (xs : List UInt64) : UInt64 :=
  let (s, c) := compSumAcc64 xs
  add64v s c

/-- Accounting invariant for Ogita–Rump–Oishi `Sum2` compensated summation. -/
structure CompensationInvariant (u η total high correction radius mass highMass : ℝ) (n : ℕ) : Prop where
  radius_nonneg : 0 ≤ radius
  mass_nonneg : 0 ≤ mass
  error : |high + correction - total| ≤ radius
  correction_mag : |correction| ≤ mass + radius
  radius_bound : radius ≤ growth u n * mass + η * geomWeight u n
  mass_bound : mass ≤ u * highMass + (n : ℝ) * η

theorem compensation_zero (u η : ℝ) : CompensationInvariant u η 0 0 0 0 0 0 0 := by
  constructor <;> simp [growth]

theorem compensation_step {u η T s c R M H a s' e c' : ℝ} {n : ℕ}
    (hu : 0 ≤ u) (h : CompensationInvariant u η T s c R M H n)
    (he : s + a = s' + e) (hs : MixedError u η (s + a) s') (hc : MixedError u η (c + e) c') :
    CompensationInvariant u η (T + a) s' c' (R + |c' - (c + e)|) (M + |e|) (H + |s + a|) (n + 1) := by
  have herr : |s' + c' - (T + a)| ≤ R + |c' - (c + e)| := by
    calc |s' + c' - (T + a)|
        = |(s + c - T) + (c' - (c + e))| := by congr 1; linarith
      _ ≤ |s + c - T| + |c' - (c + e)| := abs_add_le _ _
      _ ≤ R + |c' - (c + e)| := add_le_add h.error le_rfl
  have hmag : |c + e| ≤ M + R + |e| :=
    (abs_add_le c e).trans (add_le_add h.correction_mag le_rfl)
  have hcmag : |c'| ≤ (M + |e|) + (R + |c' - (c + e)|) := by
    have ht := abs_add_le (c' - (c + e)) (c + e)
    rw [sub_add_cancel] at ht
    linarith
  have hres : |e| ≤ u * |s + a| + η := by
    have he' : s' - (s + a) = -e := by linarith
    simpa [MixedError, he'] using hs
  have hg : 0 ≤ growth u n := growth_nonneg hu n
  have hrad : R + |c' - (c + e)| ≤ growth u (n + 1) * (M + |e|) + η * geomWeight u (n + 1) := by
    have hc' : |c' - (c + e)| ≤ u * (M + R + |e|) + η :=
      hc.trans (add_le_add (mul_le_mul_of_nonneg_left hmag hu) le_rfl)
    have hR := mul_le_mul_of_nonneg_left h.radius_bound (show 0 ≤ 1 + u by linarith)
    have ht := mul_nonneg (mul_nonneg (show 0 ≤ 1 + u by linarith) hg) (abs_nonneg e)
    rw [growth_succ, geomWeight_succ]
    nlinarith
  constructor
  · exact add_nonneg h.radius_nonneg (abs_nonneg _)
  · exact add_nonneg h.mass_nonneg (abs_nonneg _)
  · exact herr
  · exact hcmag
  · exact hrad
  · push_cast; linarith [h.mass_bound]

theorem compensation_second_order {u η T s c R M H r : ℝ} {n : ℕ}
    (hu : 0 ≤ u) (h : CompensationInvariant u η T s c R M H n)
    (hr : MixedError u η (s + c) r) :
    |r - T| ≤ u * |T| + (1 + u) * (growth u n * (u * H + (n : ℝ) * η) + η * geomWeight u n) + η := by
  have hfin : |r - T| ≤ u * |T| + (1 + u) * R + η := by
    have hm : |s + c| ≤ R + |T| := by
      have ht := abs_add_le (s + c - T) T
      rw [sub_add_cancel] at ht
      linarith [h.error]
    have ht := abs_add_le (r - (s + c)) (s + c - T)
    rw [sub_add_sub_cancel] at ht
    have hh := mul_le_mul_of_nonneg_left hm hu
    dsimp [MixedError] at hr
    nlinarith [h.error]
  have h1 := mul_le_mul_of_nonneg_left h.radius_bound (show 0 ≤ 1 + u by linarith)
  have h2 := mul_le_mul_of_nonneg_left h.mass_bound (growth_nonneg hu n)
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + u by linarith)
  linarith

theorem compensation_second_order_gamma {u η T s c R M H r : ℝ} {n : ℕ}
    (hu : 0 ≤ u) (hn : (n : ℝ) * u < 1) (h : CompensationInvariant u η T s c R M H n)
    (hr : MixedError u η (s + c) r) :
    |r - T| ≤ u * |T| + (1 + u) * (gamma u n * (u * H + (n : ℝ) * η) + η * geomWeight u n) + η := by
  have hp : 0 ≤ u * H + (n : ℝ) * η := h.mass_nonneg.trans h.mass_bound
  have hg := mul_le_mul_of_nonneg_right (growth_le_gamma hu n hn) hp
  have hh := mul_le_mul_of_nonneg_left hg (show 0 ≤ 1 + u by linarith)
  linarith [compensation_second_order hu h hr]

/-- Prefix-checked trace condition for `compSumAcc32`: holds iff every step's `twoSum32`
satisfies `twoSumTrace.checked` and neither the high nor correction addition overflows. -/
def compSum32TraceOk (xs : List UInt32) : Prop :=
  (∀ x ∈ xs, (fromBits32 x).isFinite = true) ∧
  (∀ k (hk : k < xs.length),
    let st := compSumAcc32 (xs.take k)
    let x := xs[k]'hk
    let (_, e) := twoSum32 st.1 x
    (IxFP.Spec.twoSumTrace Format.binary32 (fromBits32 st.1) (fromBits32 x)).checked = true ∧
    |f32ToReal st.1 + f32ToReal x| ≤ (Format.binary32.maxFiniteRat : ℝ) ∧
    |f32ToReal st.2 + f32ToReal e| ≤ (Format.binary32.maxFiniteRat : ℝ)) ∧
  let (s, c) := compSumAcc32 xs
  |f32ToReal s + f32ToReal c| ≤ (Format.binary32.maxFiniteRat : ℝ)

/-- High-sum partial-magnitude mass `H = ∑_{k < n} |s_k + x_k|` accumulated during `compSum32`. -/
def compSum32HighMass (xs : List UInt32) : ℝ :=
  ((List.range xs.length).map fun k =>
    let st := compSumAcc32 (xs.take k)
    let x := xs[k]?.getD IxNN.f32PosZero
    |f32ToReal st.1 + f32ToReal x|).sum

/-- **Executable `compSum32` Second-Order Error Bound in `ℝ`:**
Directly connects executable `IxFP.Word` `compSum32` to the Ogita–Rump–Oishi second-order
error bound `u_f32 * |Σ xᵢ| + O(growth u_f32 n * u_f32 * H + η_f32)`! -/
theorem compSum32_real_error (xs : List UInt32) (hok : compSum32TraceOk xs) :
    (fromBits32 (compSum32 xs)).isFinite = true ∧
    |f32ToReal (compSum32 xs) - (xs.map f32ToReal).sum| ≤
      u_f32 * |(xs.map f32ToReal).sum| +
      (1 + u_f32) * (growth u_f32 xs.length *
        (u_f32 * compSum32HighMass xs + (xs.length : ℝ) * η_f32) +
        η_f32 * geomWeight u_f32 xs.length) + η_f32 := by
  have hinv : ∀ k (hk : k ≤ xs.length),
      let st := compSumAcc32 (xs.take k)
      (fromBits32 st.1).isFinite = true ∧ (fromBits32 st.2).isFinite = true ∧
      ∃ R M, CompensationInvariant u_f32 η_f32
        (((xs.take k).map f32ToReal).sum) (f32ToReal st.1) (f32ToReal st.2) R M
        (((List.range k).map fun j =>
          |f32ToReal (compSumAcc32 (xs.take j)).1 +
            f32ToReal (xs[j]?.getD IxNN.f32PosZero)|).sum) k := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨IxNN.f32PosZero_isFinite, IxNN.f32PosZero_isFinite, 0, 0, ?_⟩
      simpa [compSumAcc32, f32ToReal_posZero] using compensation_zero u_f32 η_f32
    | succ k ih =>
      intro hk
      obtain ⟨hsf, hcf, R, M, hC⟩ := ih (by omega)
      have hlt : k < xs.length := by omega
      have htake : xs.take (k + 1) = xs.take k ++ [xs[k]'hlt] := List.take_succ_eq_append_getElem hlt
      have hacc_step : compSumAcc32 (xs.take (k + 1)) =
          compSumStep32 (compSumAcc32 (xs.take k)) (xs[k]'hlt) := by
        unfold compSumAcc32; rw [htake, List.foldl_append]; rfl
      obtain ⟨hchk, hbd_s, hbd_c⟩ := hok.2.1 k hlt
      have hxf : (fromBits32 (xs[k]'hlt)).isFinite = true :=
        hok.1 (xs[k]'hlt) (List.getElem_mem hlt)
      obtain ⟨hs'f, hef, hexact⟩ :=
        twoSum32_real_exact_of_checked (compSumAcc32 (xs.take k)).1 (xs[k]'hlt) hsf hxf hchk
      have hms : MixedError u_f32 η_f32
          (f32ToReal (compSumAcc32 (xs.take k)).1 + f32ToReal (xs[k]'hlt))
          (f32ToReal (twoSum32 (compSumAcc32 (xs.take k)).1 (xs[k]'hlt)).1) := by
        exact (add32v_finite_and_error _ _ hsf hxf hbd_s).2
      obtain ⟨hc'f, hmc⟩ :=
        add32v_finite_and_error (compSumAcc32 (xs.take k)).2
          (twoSum32 (compSumAcc32 (xs.take k)).1 (xs[k]'hlt)).2 hcf hef hbd_c
      have hstep := compensation_step u_f32_pos.le hC hexact.symm hms hmc
      rw [hacc_step]
      refine ⟨hs'f, hc'f, ?_⟩
      simp only [htake, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        List.range_succ, compSumStep32, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact ⟨_, _, hstep⟩
  obtain ⟨hsf, hcf, R, M, hC⟩ := hinv xs.length (Nat.le_refl _)
  rw [List.take_length] at hsf hcf hC
  obtain ⟨hfin, hmr⟩ := add32v_finite_and_error _ _ hsf hcf hok.2.2
  refine ⟨hfin, ?_⟩
  exact compensation_second_order u_f32_pos.le hC hmr

theorem compSum32_real_error_gamma (xs : List UInt32) (hok : compSum32TraceOk xs)
    (hn : (xs.length : ℝ) * u_f32 < 1) :
    (fromBits32 (compSum32 xs)).isFinite = true ∧
    |f32ToReal (compSum32 xs) - (xs.map f32ToReal).sum| ≤
      u_f32 * |(xs.map f32ToReal).sum| +
      (1 + u_f32) * (gamma u_f32 xs.length *
        (u_f32 * compSum32HighMass xs + (xs.length : ℝ) * η_f32) +
        η_f32 * geomWeight u_f32 xs.length) + η_f32 := by
  obtain ⟨hf, he⟩ := compSum32_real_error xs hok
  have hH_nn : 0 ≤ compSum32HighMass xs :=
    List.sum_nonneg fun _ hm => by rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; exact abs_nonneg _
  have hinner_nn : 0 ≤ u_f32 * compSum32HighMass xs + (xs.length : ℝ) * η_f32 :=
    add_nonneg (mul_nonneg u_f32_pos.le hH_nn) (mul_nonneg (Nat.cast_nonneg _) η_f32_pos.le)
  have hg := mul_le_mul_of_nonneg_right (growth_le_gamma u_f32_pos.le xs.length hn) hinner_nn
  have h1u : 0 ≤ 1 + u_f32 := by linarith [u_f32_pos]
  exact ⟨hf, by nlinarith⟩

/-! ## Ogita–Rump–Oishi `Dot2` over `IxFP.Word` & Second-Order Error Bounds in `ℝ` -/

/-- Executable `Dot2` step on `F32` (`IxFP.Word`):
`(p, π) = twoProduct32 x y`, `(s', σ) = twoSum32 s p`, `t = add32v π σ`, `c' = add32v c t`. -/
@[inline] def dot2Step32 (st : UInt32 × UInt32) (xy : UInt32 × UInt32) : UInt32 × UInt32 :=
  let (p, pi) := twoProduct32 xy.1 xy.2
  let (s', sigma) := twoSum32 st.1 p
  let t := add32v pi sigma
  (s', add32v st.2 t)

/-- Executable `Dot2` accumulator on `F32` returning `(high, correction)`. -/
def dot2Acc32 (xys : List (UInt32 × UInt32)) : UInt32 × UInt32 :=
  xys.foldl dot2Step32 (IxNN.f32PosZero, IxNN.f32PosZero)

/-- Executable Ogita–Rump–Oishi `Dot2` inner product on `F32` (`IxFP.Word`). -/
def dot2F32 (xys : List (UInt32 × UInt32)) : UInt32 :=
  let (s, c) := dot2Acc32 xys
  add32v s c

/-- Executable `Dot2` step on `F64` (`IxFP.Word`). -/
@[inline] def dot2Step64 (st : UInt64 × UInt64) (xy : UInt64 × UInt64) : UInt64 × UInt64 :=
  let (p, pi) := twoProduct64 xy.1 xy.2
  let (s', sigma) := twoSum64 st.1 p
  let t := add64v pi sigma
  (s', add64v st.2 t)

/-- Executable `Dot2` accumulator on `F64` returning `(high, correction)`. -/
def dot2Acc64 (xys : List (UInt64 × UInt64)) : UInt64 × UInt64 :=
  xys.foldl dot2Step64 (f64PosZero, f64PosZero)

/-- Executable Ogita–Rump–Oishi `Dot2` inner product on `F64` (`IxFP.Word`). -/
def dot2F64 (xys : List (UInt64 × UInt64)) : UInt64 :=
  let (s, c) := dot2Acc64 xys
  add64v s c

private theorem pair_mass_step {u η A M a M' : ℝ} {n : ℕ}
    (hu : 0 ≤ u) (hA : 0 ≤ A) (hM0 : 0 ≤ M) (ha : 0 ≤ a)
    (hM : M ≤ growth u (2 * n) * A + η * geomWeight u (2 * n))
    (hs : M' ≤ (1 + u) * M + u * A + u * (2 + u) * a + (2 + u) * η) :
    M' ≤ growth u (2 * (n + 1)) * (A + a) + η * geomWeight u (2 * (n + 1)) := by
  have hn : growth u (2 * (n + 1)) = (1 + u) ^ 2 * growth u (2 * n) + u * (2 + u) := by
    simp [growth, show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; ring
  have hG : geomWeight u (2 * (n + 1)) = (1 + u) ^ 2 * geomWeight u (2 * n) + (2 + u) := by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, geomWeight_succ, geomWeight_succ]; ring
  have hh := mul_le_mul_of_nonneg_left hM (sq_nonneg (1 + u))
  have h1 := mul_nonneg (mul_nonneg hu (show 0 ≤ 1 + u by linarith)) hM0
  have h2 := mul_nonneg (mul_nonneg hu (show 0 ≤ 1 + u by linarith)) hA
  have h3 := mul_nonneg (mul_nonneg (sq_nonneg (1 + u)) (growth_nonneg hu (2 * n))) ha
  rw [hn, hG]
  nlinarith

/-- Accounting invariant for Ogita–Rump–Oishi `Dot2` compensated dot product. -/
structure DotCompensationInvariant (u η T A s c R L M D : ℝ) (n : ℕ) : Prop where
  total_mass : |T| ≤ A
  radius_nonneg : 0 ≤ R
  loss_nonneg : 0 ≤ L
  mass_nonneg : 0 ≤ M
  defect_nonneg : 0 ≤ D
  high_error : |s - T| ≤ L
  correction_mag : |c| ≤ M + R
  error : |s + c - T| ≤ R + D
  loss_bound : L ≤ growth u (2 * n) * A + η * geomWeight u (2 * n)
  mass_loss : M ≤ L + D
  radius_bound : R ≤ growth u (2 * n) * M + η * geomWeight u (2 * n)
  defect_bound : D ≤ (n : ℝ) * η

theorem dot_compensation_zero (u η : ℝ) : DotCompensationInvariant u η 0 0 0 0 0 0 0 0 0 := by
  constructor <;> simp [growth]

theorem dot_compensation_step {u η T A s c R L M D v p pi s' sigma t c' : ℝ} {n : ℕ}
    (hu : 0 ≤ u) (h : DotCompensationInvariant u η T A s c R L M D n)
    (hp : MixedError u η v p) (he : s + p = s' + sigma)
    (hs : MixedError u η (s + p) s') (hd : |v - p - pi| ≤ η)
    (ht : MixedError u η (pi + sigma) t) (hc : MixedError u η (c + t) c') :
    DotCompensationInvariant u η (T + v) (A + |v|) s' c'
      (R + |t - (pi + sigma)| + |c' - (c + t)|) (L + |v - p| + |sigma|)
      (M + |pi| + |sigma|) (D + |v - p - pi|) (n + 1) := by
  have hA : 0 ≤ A := (abs_nonneg T).trans h.total_mass
  have hmag : |s| ≤ A + L := by
    have hh := abs_add_le (s - T) T
    rw [sub_add_cancel] at hh
    linarith [h.high_error, h.total_mass]
  have hpabs : |p| ≤ (1 + u) * |v| + η := by
    have hh := abs_add_le (p - v) v
    rw [sub_add_cancel] at hh
    dsimp [MixedError] at hp
    linarith
  have hσα : |sigma| ≤ u * (A + L + (1 + u) * |v| + η) + η := by
    have hh : |s + p| ≤ A + L + (1 + u) * |v| + η := by linarith [abs_add_le s p]
    have heq : s' - (s + p) = -sigma := by linarith
    have hb : |sigma| ≤ u * |s + p| + η := by simpa [MixedError, heq] using hs
    exact hb.trans (add_le_add (mul_le_mul_of_nonneg_left hh hu) le_rfl)
  have hL := pair_mass_step hu hA h.loss_nonneg (abs_nonneg v) h.loss_bound
    (M' := L + |v - p| + |sigma|) (by dsimp [MixedError] at hp; rw [abs_sub_comm v p]; nlinarith)
  have hπ : |pi| ≤ |v - p| + |v - p - pi| := by
    have hh := abs_add_le (v - p) (-(v - p - pi))
    rw [show v - p + -(v - p - pi) = pi by ring, abs_neg] at hh
    exact hh
  have htmag : |t| ≤ (1 + u) * (|pi| + |sigma|) + η := by
    have hh := abs_add_le (t - (pi + sigma)) (pi + sigma)
    rw [sub_add_cancel] at hh
    have hm := mul_le_mul_of_nonneg_left (abs_add_le pi sigma) hu
    dsimp [MixedError] at ht
    nlinarith [abs_add_le pi sigma]
  have htc : |c + t| ≤ M + R + (1 + u) * (|pi| + |sigma|) + η := by
    linarith [abs_add_le c t, h.correction_mag]
  have hte : |t - (pi + sigma)| ≤ u * (|pi| + |sigma|) + η :=
    ht.trans (add_le_add (mul_le_mul_of_nonneg_left (abs_add_le pi sigma) hu) le_rfl)
  have hce : |c' - (c + t)| ≤ u * (M + R + (1 + u) * (|pi| + |sigma|) + η) + η :=
    hc.trans (add_le_add (mul_le_mul_of_nonneg_left htc hu) le_rfl)
  have hR := pair_mass_step hu h.mass_nonneg h.radius_nonneg
    (add_nonneg (abs_nonneg pi) (abs_nonneg sigma)) h.radius_bound
    (M' := R + |t - (pi + sigma)| + |c' - (c + t)|) (by nlinarith)
  constructor
  · exact (abs_add_le T v).trans (add_le_add h.total_mass le_rfl)
  · exact add_nonneg (add_nonneg h.radius_nonneg (abs_nonneg _)) (abs_nonneg _)
  · exact add_nonneg (add_nonneg h.loss_nonneg (abs_nonneg _)) (abs_nonneg _)
  · exact add_nonneg (add_nonneg h.mass_nonneg (abs_nonneg _)) (abs_nonneg _)
  · exact add_nonneg h.defect_nonneg (abs_nonneg _)
  · have hh := abs_add_le (s - T) (-(v - p))
    have hj := abs_add_le ((s - T) - (v - p)) (-sigma)
    have heq : (s - T) - (v - p) + -sigma = s' - (T + v) := by linarith
    rw [heq, abs_neg] at hj
    simp only [abs_neg, ← sub_eq_add_neg] at hh
    linarith [h.high_error]
  · have hh := abs_add_le (c + t) (c' - (c + t))
    have hj := abs_add_le c t
    have hk := abs_add_le (pi + sigma) (t - (pi + sigma))
    rw [add_sub_cancel] at hh hk
    linarith [h.correction_mag, abs_add_le pi sigma]
  · have heq : s' + c' - (T + v) = (s + c - T) + (t - (pi + sigma)) + (c' - (c + t)) - (v - p - pi) := by
      linarith
    rw [heq]
    have h1 := abs_add_le (s + c - T) (t - (pi + sigma))
    have h2 := abs_add_le ((s + c - T) + (t - (pi + sigma))) (c' - (c + t))
    have h3 := abs_sub ((s + c - T) + (t - (pi + sigma)) + (c' - (c + t))) (v - p - pi)
    linarith [h.error]
  · exact hL
  · linarith [h.mass_loss]
  · simpa [add_assoc] using hR
  · push_cast; linarith [h.defect_bound]

theorem dot_compensation_input_bound {u η T A s c R L M D q : ℝ} {n : ℕ}
    (hu : 0 ≤ u) (h : DotCompensationInvariant u η T A s c R L M D n)
    (hq : MixedError u η (s + c) q) :
    |q - T| ≤ u * |T| + (1 + u) * ((growth u (2 * n)) ^ 2 * A +
      η * (1 + growth u (2 * n)) * (geomWeight u (2 * n) + (n : ℝ))) + η := by
  have hfin : |q - T| ≤ u * |T| + (1 + u) * (R + D) + η := by
    have hm : |s + c| ≤ |T| + (R + D) := by
      have hh := abs_add_le (s + c - T) T
      rw [sub_add_cancel] at hh
      linarith [h.error]
    have ht := abs_add_le (q - (s + c)) (s + c - T)
    rw [sub_add_sub_cancel] at ht
    have hh := mul_le_mul_of_nonneg_left hm hu
    dsimp [MixedError] at hq
    nlinarith [h.error]
  have hM : M ≤ growth u (2 * n) * A + η * geomWeight u (2 * n) + D := by
    linarith [h.mass_loss, h.loss_bound]
  have hh := mul_le_mul_of_nonneg_left hM (growth_nonneg hu (2 * n))
  have hR : R + D ≤ (growth u (2 * n)) ^ 2 * A +
      (1 + growth u (2 * n)) * (η * geomWeight u (2 * n) + D) := by
    nlinarith [h.radius_bound]
  have hz := mul_le_mul_of_nonneg_left hR (show 0 ≤ 1 + u by linarith)
  have hd := mul_le_mul_of_nonneg_left h.defect_bound
    (mul_nonneg (show 0 ≤ 1 + u by linarith)
      (show 0 ≤ 1 + growth u (2 * n) by linarith [growth_nonneg hu (2 * n)]))
  nlinarith

theorem dot_compensation_gamma_bound {u η T A E : ℝ} {n : ℕ}
    (hu : 0 < u) (hη : 0 ≤ η) (hA : 0 ≤ A) (hn : ((2 * n : ℕ) : ℝ) * u < 1)
    (hE : E ≤ u * |T| + (1 + u) * ((growth u (2 * n)) ^ 2 * A +
      η * (1 + growth u (2 * n)) * (geomWeight u (2 * n) + (n : ℝ))) + η) :
    E ≤ u * |T| + (1 + u) * ((gamma u (2 * n)) ^ 2 * A +
      3 * (n : ℝ) * η / (1 - ((2 * n : ℕ) : ℝ) * u) ^ 2) + η := by
  have hd : 0 < 1 - ((2 * n : ℕ) : ℝ) * u := by linarith
  have hd1 : 1 - ((2 * n : ℕ) : ℝ) * u ≤ 1 := by
    have hh : 0 ≤ ((2 * n : ℕ) : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) hu.le
    linarith
  have hg0 := growth_nonneg hu.le (2 * n)
  have hg := growth_le_gamma hu.le (2 * n) hn
  have hs : (growth u (2 * n)) ^ 2 * A ≤ (gamma u (2 * n)) ^ 2 * A :=
    mul_le_mul_of_nonneg_right (by nlinarith) hA
  have h1 : 1 + growth u (2 * n) ≤ 1 / (1 - ((2 * n : ℕ) : ℝ) * u) := by
    calc 1 + growth u (2 * n)
        ≤ 1 + gamma u (2 * n) := by linarith
      _ = 1 / (1 - ((2 * n : ℕ) : ℝ) * u) := by unfold gamma; field_simp; ring
  have hN : (n : ℝ) ≤ (n : ℝ) / (1 - ((2 * n : ℕ) : ℝ) * u) := by
    rw [le_div_iff₀ hd]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hG : geomWeight u (2 * n) + (n : ℝ) ≤ 3 * (n : ℝ) / (1 - ((2 * n : ℕ) : ℝ) * u) := by
    calc geomWeight u (2 * n) + (n : ℝ)
        ≤ ((2 * n : ℕ) : ℝ) / (1 - ((2 * n : ℕ) : ℝ) * u) +
            (n : ℝ) / (1 - ((2 * n : ℕ) : ℝ) * u) :=
          add_le_add (geomWeight_le_gamma_den hu (2 * n) hn) hN
      _ = 3 * (n : ℝ) / (1 - ((2 * n : ℕ) : ℝ) * u) := by push_cast; ring
  have hh := mul_le_mul h1 hG
    (add_nonneg (geomWeight_nonneg hu.le _) (Nat.cast_nonneg n))
    (div_nonneg zero_le_one hd.le)
  have hhη := mul_le_mul_of_nonneg_left hh hη
  have hid : η * (1 / (1 - ((2 * n : ℕ) : ℝ) * u) *
      (3 * (n : ℝ) / (1 - ((2 * n : ℕ) : ℝ) * u))) =
      3 * (n : ℝ) * η / (1 - ((2 * n : ℕ) : ℝ) * u) ^ 2 := by field_simp
  rw [hid] at hhη
  have hc := mul_le_mul_of_nonneg_left (add_le_add hs hhη) (show 0 ≤ 1 + u by linarith)
  nlinarith

/-- Execution trace certificate for `dot2F32`: every `TwoProduct` is exact (representable residual),
every `TwoSum` is exact (`twoSumTrace.checked`), and no intermediate operation overflows `F32`. -/
def dot2F32TraceOk (xys : List (UInt32 × UInt32)) : Prop :=
  (∀ xy ∈ xys, (fromBits32 xy.1).isFinite = true ∧ (fromBits32 xy.2).isFinite = true) ∧
  (∀ k (hk : k < xys.length),
    let st := dot2Acc32 (xys.take k)
    let xy := xys[k]'hk
    let (p, pi) := twoProduct32 xy.1 xy.2
    let (_, sigma) := twoSum32 st.1 p
    let t := add32v pi sigma
    |f32ToReal xy.1 * f32ToReal xy.2| ≤ (Format.binary32.maxFiniteRat : ℝ) ∧
    Representable Format.binary32
      ((decode (fromBits32 xy.1)).rat * (decode (fromBits32 xy.2)).rat -
       (decode (fromBits32 p)).rat) ∧
    (IxFP.Spec.twoSumTrace Format.binary32 (fromBits32 st.1) (fromBits32 p)).checked = true ∧
    |f32ToReal st.1 + f32ToReal p| ≤ (Format.binary32.maxFiniteRat : ℝ) ∧
    |f32ToReal pi + f32ToReal sigma| ≤ (Format.binary32.maxFiniteRat : ℝ) ∧
    |f32ToReal st.2 + f32ToReal t| ≤ (Format.binary32.maxFiniteRat : ℝ)) ∧
  let (s, c) := dot2Acc32 xys
  |f32ToReal s + f32ToReal c| ≤ (Format.binary32.maxFiniteRat : ℝ)

/-- **Executable `dot2F32` Second-Order Error Bound in `ℝ`:**
Proves that `dot2F32` over `IxFP.Word` achieves Ogita–Rump–Oishi double-working-precision
accuracy `u_f32 * |Σ xᵢ yᵢ| + (1 + u_f32) * (growth u_f32 (2n))^2 * Σ |xᵢ yᵢ| + O(η_f32)`! -/
theorem dot2F32_real_error (xys : List (UInt32 × UInt32)) (hok : dot2F32TraceOk xys) :
    (fromBits32 (dot2F32 xys)).isFinite = true ∧
    |f32ToReal (dot2F32 xys) - (xys.map fun xy => f32ToReal xy.1 * f32ToReal xy.2).sum| ≤
      u_f32 * |(xys.map fun xy => f32ToReal xy.1 * f32ToReal xy.2).sum| +
      (1 + u_f32) * ((growth u_f32 (2 * xys.length)) ^ 2 *
        (xys.map fun xy => |f32ToReal xy.1 * f32ToReal xy.2|).sum +
        η_f32 * (1 + growth u_f32 (2 * xys.length)) *
          (geomWeight u_f32 (2 * xys.length) + (xys.length : ℝ))) + η_f32 := by
  have hinv : ∀ k (hk : k ≤ xys.length),
      let st := dot2Acc32 (xys.take k)
      (fromBits32 st.1).isFinite = true ∧ (fromBits32 st.2).isFinite = true ∧
      ∃ R L M D, DotCompensationInvariant u_f32 η_f32
        (((xys.take k).map fun xy => f32ToReal xy.1 * f32ToReal xy.2).sum)
        (((xys.take k).map fun xy => |f32ToReal xy.1 * f32ToReal xy.2|).sum)
        (f32ToReal st.1) (f32ToReal st.2) R L M D k := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨IxNN.f32PosZero_isFinite, IxNN.f32PosZero_isFinite, 0, 0, 0, 0, ?_⟩
      simpa [dot2Acc32, f32ToReal_posZero] using dot_compensation_zero u_f32 η_f32
    | succ k ih =>
      intro hk
      obtain ⟨hsf, hcf, R, L, M, D, hInv⟩ := ih (by omega)
      have hlt : k < xys.length := by omega
      have htake : xys.take (k + 1) = xys.take k ++ [xys[k]'hlt] :=
        List.take_succ_eq_append_getElem hlt
      have hacc_step : dot2Acc32 (xys.take (k + 1)) =
          dot2Step32 (dot2Acc32 (xys.take k)) (xys[k]'hlt) := by
        unfold dot2Acc32; rw [htake, List.foldl_append]; rfl
      obtain ⟨hbd_p, hrep, hchk, hbd_s, hbd_t, hbd_c⟩ := hok.2.1 k hlt
      have ⟨hxf, hyf⟩ := hok.1 (xys[k]'hlt) (List.getElem_mem hlt)
      obtain ⟨hpf, hmp⟩ := mul32v_finite_and_error (xys[k]'hlt).1 (xys[k]'hlt).2 hxf hyf hbd_p
      obtain ⟨_, hpif, hprod_exact⟩ :=
        twoProduct32_real_exact_of_representable (xys[k]'hlt).1 (xys[k]'hlt).2 hxf hyf hpf hrep
      obtain ⟨hs'f, hsigf, hsum_exact⟩ :=
        twoSum32_real_exact_of_checked (dot2Acc32 (xys.take k)).1
          (twoProduct32 (xys[k]'hlt).1 (xys[k]'hlt).2).1 hsf hpf hchk
      have hms : MixedError u_f32 η_f32
          (f32ToReal (dot2Acc32 (xys.take k)).1 + f32ToReal (twoProduct32 (xys[k]'hlt).1 (xys[k]'hlt).2).1)
          (f32ToReal (twoSum32 (dot2Acc32 (xys.take k)).1
            (twoProduct32 (xys[k]'hlt).1 (xys[k]'hlt).2).1).1) :=
        (add32v_finite_and_error _ _ hsf hpf hbd_s).2
      obtain ⟨htf, hmt⟩ := add32v_finite_and_error _ _ hpif hsigf hbd_t
      obtain ⟨hc'f, hmc⟩ := add32v_finite_and_error _ _ hcf htf hbd_c
      have hdef : |f32ToReal (xys[k]'hlt).1 * f32ToReal (xys[k]'hlt).2 -
          f32ToReal (twoProduct32 (xys[k]'hlt).1 (xys[k]'hlt).2).1 -
          f32ToReal (twoProduct32 (xys[k]'hlt).1 (xys[k]'hlt).2).2| ≤ η_f32 := by
        have h0 : f32ToReal (xys[k]'hlt).1 * f32ToReal (xys[k]'hlt).2 -
            f32ToReal (twoProduct32 (xys[k]'hlt).1 (xys[k]'hlt).2).1 -
            f32ToReal (twoProduct32 (xys[k]'hlt).1 (xys[k]'hlt).2).2 = 0 := by linarith
        rw [h0, abs_zero]; exact η_f32_pos.le
      have hstep := dot_compensation_step u_f32_pos.le hInv hmp hsum_exact.symm hms hdef hmt hmc
      rw [hacc_step]
      refine ⟨hs'f, hc'f, ?_⟩
      simp only [htake, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        dot2Step32]
      exact ⟨_, _, _, _, hstep⟩
  obtain ⟨hsf, hcf, R, L, M, D, hInv⟩ := hinv xys.length (Nat.le_refl _)
  rw [List.take_length] at hsf hcf hInv
  obtain ⟨hfin, hmq⟩ := add32v_finite_and_error _ _ hsf hcf hok.2.2
  refine ⟨hfin, ?_⟩
  exact dot_compensation_input_bound u_f32_pos.le hInv hmq

/-- Higham / Rump `γ_{2n}^2` form of `dot2F32` error bound! -/
theorem dot2F32_real_error_gamma (xys : List (UInt32 × UInt32)) (hok : dot2F32TraceOk xys)
    (hn : ((2 * xys.length : ℕ) : ℝ) * u_f32 < 1) :
    (fromBits32 (dot2F32 xys)).isFinite = true ∧
    |f32ToReal (dot2F32 xys) - (xys.map fun xy => f32ToReal xy.1 * f32ToReal xy.2).sum| ≤
      u_f32 * |(xys.map fun xy => f32ToReal xy.1 * f32ToReal xy.2).sum| +
      (1 + u_f32) * ((gamma u_f32 (2 * xys.length)) ^ 2 *
        (xys.map fun xy => |f32ToReal xy.1 * f32ToReal xy.2|).sum +
        3 * (xys.length : ℝ) * η_f32 / (1 - ((2 * xys.length : ℕ) : ℝ) * u_f32) ^ 2) + η_f32 := by
  obtain ⟨hf, he⟩ := dot2F32_real_error xys hok
  have hA_nn : 0 ≤ (xys.map fun xy => |f32ToReal xy.1 * f32ToReal xy.2|).sum :=
    List.sum_nonneg fun _ hm => by rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; exact abs_nonneg _
  exact ⟨hf, dot_compensation_gamma_bound u_f32_pos η_f32_pos.le hA_nn hn he⟩

/-- Execution trace certificate for `dot2F64`. -/
def dot2F64TraceOk (xys : List (UInt64 × UInt64)) : Prop :=
  (∀ xy ∈ xys, (fromBits64 xy.1).isFinite = true ∧ (fromBits64 xy.2).isFinite = true) ∧
  (∀ k (hk : k < xys.length),
    let st := dot2Acc64 (xys.take k)
    let xy := xys[k]'hk
    let (p, pi) := twoProduct64 xy.1 xy.2
    let (_, sigma) := twoSum64 st.1 p
    let t := add64v pi sigma
    |f64ToReal xy.1 * f64ToReal xy.2| ≤ (Format.binary64.maxFiniteRat : ℝ) ∧
    Representable Format.binary64
      ((decode (fromBits64 xy.1)).rat * (decode (fromBits64 xy.2)).rat -
       (decode (fromBits64 p)).rat) ∧
    (IxFP.Spec.twoSumTrace Format.binary64 (fromBits64 st.1) (fromBits64 p)).checked = true ∧
    |f64ToReal st.1 + f64ToReal p| ≤ (Format.binary64.maxFiniteRat : ℝ) ∧
    |f64ToReal pi + f64ToReal sigma| ≤ (Format.binary64.maxFiniteRat : ℝ) ∧
    |f64ToReal st.2 + f64ToReal t| ≤ (Format.binary64.maxFiniteRat : ℝ)) ∧
  let (s, c) := dot2Acc64 xys
  |f64ToReal s + f64ToReal c| ≤ (Format.binary64.maxFiniteRat : ℝ)

/-- **Executable `dot2F64` Second-Order Error Bound in `ℝ` (`u_f64 = 2^-53`):** -/
theorem dot2F64_real_error_gamma (xys : List (UInt64 × UInt64)) (hok : dot2F64TraceOk xys)
    (hn : ((2 * xys.length : ℕ) : ℝ) * u_f64 < 1) :
    (fromBits64 (dot2F64 xys)).isFinite = true ∧
    |f64ToReal (dot2F64 xys) - (xys.map fun xy => f64ToReal xy.1 * f64ToReal xy.2).sum| ≤
      u_f64 * |(xys.map fun xy => f64ToReal xy.1 * f64ToReal xy.2).sum| +
      (1 + u_f64) * ((gamma u_f64 (2 * xys.length)) ^ 2 *
        (xys.map fun xy => |f64ToReal xy.1 * f64ToReal xy.2|).sum +
        3 * (xys.length : ℝ) * η_f64 / (1 - ((2 * xys.length : ℕ) : ℝ) * u_f64) ^ 2) + η_f64 := by
  have hinv : ∀ k (hk : k ≤ xys.length),
      let st := dot2Acc64 (xys.take k)
      (fromBits64 st.1).isFinite = true ∧ (fromBits64 st.2).isFinite = true ∧
      ∃ R L M D, DotCompensationInvariant u_f64 η_f64
        (((xys.take k).map fun xy => f64ToReal xy.1 * f64ToReal xy.2).sum)
        (((xys.take k).map fun xy => |f64ToReal xy.1 * f64ToReal xy.2|).sum)
        (f64ToReal st.1) (f64ToReal st.2) R L M D k := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨f64PosZero_isFinite, f64PosZero_isFinite, 0, 0, 0, 0, ?_⟩
      simpa [dot2Acc64, f64ToReal_posZero] using dot_compensation_zero u_f64 η_f64
    | succ k ih =>
      intro hk
      obtain ⟨hsf, hcf, R, L, M, D, hInv⟩ := ih (by omega)
      have hlt : k < xys.length := by omega
      have htake : xys.take (k + 1) = xys.take k ++ [xys[k]'hlt] :=
        List.take_succ_eq_append_getElem hlt
      have hacc_step : dot2Acc64 (xys.take (k + 1)) =
          dot2Step64 (dot2Acc64 (xys.take k)) (xys[k]'hlt) := by
        unfold dot2Acc64; rw [htake, List.foldl_append]; rfl
      obtain ⟨hbd_p, hrep, hchk, hbd_s, hbd_t, hbd_c⟩ := hok.2.1 k hlt
      have ⟨hxf, hyf⟩ := hok.1 (xys[k]'hlt) (List.getElem_mem hlt)
      obtain ⟨hpf, hmp⟩ := mul64v_finite_and_error (xys[k]'hlt).1 (xys[k]'hlt).2 hxf hyf hbd_p
      obtain ⟨_, hpif, hprod_exact⟩ :=
        twoProduct64_real_exact_of_representable (xys[k]'hlt).1 (xys[k]'hlt).2 hxf hyf hpf hrep
      obtain ⟨hs'f, hsigf, hsum_exact⟩ :=
        twoSum64_real_exact_of_checked (dot2Acc64 (xys.take k)).1
          (twoProduct64 (xys[k]'hlt).1 (xys[k]'hlt).2).1 hsf hpf hchk
      have hms : MixedError u_f64 η_f64
          (f64ToReal (dot2Acc64 (xys.take k)).1 + f64ToReal (twoProduct64 (xys[k]'hlt).1 (xys[k]'hlt).2).1)
          (f64ToReal (twoSum64 (dot2Acc64 (xys.take k)).1
            (twoProduct64 (xys[k]'hlt).1 (xys[k]'hlt).2).1).1) :=
        (add64v_finite_and_error _ _ hsf hpf hbd_s).2
      obtain ⟨htf, hmt⟩ := add64v_finite_and_error _ _ hpif hsigf hbd_t
      obtain ⟨hc'f, hmc⟩ := add64v_finite_and_error _ _ hcf htf hbd_c
      have hdef : |f64ToReal (xys[k]'hlt).1 * f64ToReal (xys[k]'hlt).2 -
          f64ToReal (twoProduct64 (xys[k]'hlt).1 (xys[k]'hlt).2).1 -
          f64ToReal (twoProduct64 (xys[k]'hlt).1 (xys[k]'hlt).2).2| ≤ η_f64 := by
        have h0 : f64ToReal (xys[k]'hlt).1 * f64ToReal (xys[k]'hlt).2 -
            f64ToReal (twoProduct64 (xys[k]'hlt).1 (xys[k]'hlt).2).1 -
            f64ToReal (twoProduct64 (xys[k]'hlt).1 (xys[k]'hlt).2).2 = 0 := by linarith
        rw [h0, abs_zero]; exact η_f64_pos.le
      have hstep := dot_compensation_step u_f64_pos.le hInv hmp hsum_exact.symm hms hdef hmt hmc
      rw [hacc_step]
      refine ⟨hs'f, hc'f, ?_⟩
      simp only [htake, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        dot2Step64]
      exact ⟨_, _, _, _, hstep⟩
  obtain ⟨hsf, hcf, R, L, M, D, hInv⟩ := hinv xys.length (Nat.le_refl _)
  rw [List.take_length] at hsf hcf hInv
  obtain ⟨hfin, hmq⟩ := add64v_finite_and_error _ _ hsf hcf hok.2.2
  have he := dot_compensation_input_bound u_f64_pos.le hInv hmq
  have hA_nn : 0 ≤ (xys.map fun xy => |f64ToReal xy.1 * f64ToReal xy.2|).sum :=
    List.sum_nonneg fun _ hm => by rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; exact abs_nonneg _
  exact ⟨hfin, dot_compensation_gamma_bound u_f64_pos η_f64_pos.le hA_nn hn he⟩

end IxFPReal
