/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
Error-free transformations (TwoSum, TwoProduct) adapted from lean-ieee754
(Apache-2.0) directly onto IxFP.Spec using Init.Data.Rat (zero Mathlib).
-/

import IxFP.Spec.X86.Theory.ClassTables
import IxFP.Spec.IEEE.Theory.Representable
import IxFP.Spec.IEEE.Theory.BitFields

/-!
# Error-Free Transformations (`TwoSumExact`, `TwoProductExact`)

Pure `Init`-only definitions and exactness theorems directly on `IxFP.Spec`
(`x86Policy`, `.nearestEven`):

* `twoSum f a b`: Knuth's 6-operation error-free transformation
  (`s = a + b`, `bv = s - a`, `av = s - bv`, `br = b - bv`, `ar = a - av`,
  `e = ar + br`), returning `(s, e)` plus accumulated sticky `Flags`.
* `twoSumTrace_checked`: local exactness certificate (all 4 reconstruction
  subtractions/addition raise no IEEE exception flags).
* `twoSum_exact_of_checked`: algebraic exactness `x + y = s + e` in `Rat`
  whenever inputs and first two stages are finite and the 4 reconstructions
  are exact (`flags = {}`).
* `twoProduct f a b`: 2-operation FMA error-free transformation
  (`p = a * b`, `e = fma(a, b, -p)`), returning `(p, e)` plus sticky `Flags`.
* `twoProduct_exact_of_finite`: whenever `a`, `b`, `p` are finite and
  `a * b - p` is representable in `f`, `p + e = a * b` holds **exactly** in
  `Rat` with zero error-flag on the FMA residual!
-/

namespace IxFP
namespace Spec

open IEEEFloat X86Float

/-- Trace of Knuth's 6-operation `TwoSum` transformation. -/
structure TwoSumTrace (f : Format) where
  sum : Bits f × Flags
  bvirt : Bits f × Flags
  avirt : Bits f × Flags
  bround : Bits f × Flags
  around : Bits f × Flags
  error : Bits f × Flags

/-- Execute Knuth's 6-operation `TwoSum` under `x86Policy`, `.nearestEven`. -/
def twoSumTrace (f : Format) (a b : Bits f) : TwoSumTrace f :=
  let s := IEEEFloat.Spec.add x86Policy f .nearestEven a b
  let bv := IEEEFloat.Spec.sub x86Policy f .nearestEven s.1 a
  let av := IEEEFloat.Spec.sub x86Policy f .nearestEven s.1 bv.1
  let br := IEEEFloat.Spec.sub x86Policy f .nearestEven b bv.1
  let ar := IEEEFloat.Spec.sub x86Policy f .nearestEven a av.1
  let e := IEEEFloat.Spec.add x86Policy f .nearestEven ar.1 br.1
  ⟨s, bv, av, br, ar, e⟩

def TwoSumTrace.flags {f : Format} (t : TwoSumTrace f) : Flags :=
  t.sum.2 ||| t.bvirt.2 ||| t.avirt.2 ||| t.bround.2 ||| t.around.2 ||| t.error.2

def twoSum (f : Format) (a b : Bits f) : (Bits f × Bits f) × Flags :=
  let t := twoSumTrace f a b
  ((t.sum.1, t.error.1), t.flags)

/-- True iff all non-denormal exception flags are clear (exact, no overflow/underflow/invalid). -/
def isExactFlags (fl : Flags) : Bool :=
  !fl.invalid && !fl.divByZero && !fl.overflow && !fl.underflow && !fl.precision

/-- Local certificate checking that all 4 reconstruction steps of `TwoSum` are exact. -/
def TwoSumTrace.checked {f : Format} (t : TwoSumTrace f) : Bool :=
  t.sum.1.isFinite && t.bvirt.1.isFinite &&
  isExactFlags t.avirt.2 && isExactFlags t.bround.2 &&
  isExactFlags t.around.2 && isExactFlags t.error.2

/-- Exact `finite` step yields the exact rational when `precision = false`. -/
private theorem finite_toRat?_of_not_precision {f : Format} (hf : f.WF)
    (rm : RoundingMode) (q : Rat) (zs : Bool)
    (hnp : (IEEEFloat.Spec.finite f rm q zs).2.precision = false) :
    (decode (IEEEFloat.Spec.finite f rm q zs).1).toRat? = some q := by
  unfold IEEEFloat.Spec.finite at hnp ⊢
  by_cases h0 : q = 0
  · subst h0
    simp only [ite_true]
    show (decode (IEEEFloat.Spec.zero f zs)).toRat? = some 0
    rw [IEEEFloat.Spec.decode_zero hf zs]
    simp [Value.toRat?, Value.sig]
  · simp only [h0, ite_false] at hnp ⊢
    have hnp' : (round f rm q).2.precision = false := hnp
    have hrep : Representable f q := (round_exact_iff hf rm q).mp hnp'
    obtain ⟨be, m, h1, h2, h3, _⟩ := round_of_representable hf rm hrep h0
    show (decode (encode (round f rm q).1)).toRat? = some q
    rw [decode_encode (h1 ▸ h2), h3]

private theorem isExactFlags_not_precision {fl : Flags} (h : isExactFlags fl = true) :
    fl.precision = false := by
  unfold isExactFlags at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2

private theorem finite_of_toRat?_some {f : Format} {a : Bits f} {q : Rat}
    (h : (decode a).toRat? = some q) : a.isFinite = true := by
  unfold Bits.isFinite
  cases hd : decode a <;> simp_all [Value.toRat?, Value.isFinite]

private theorem add_exact_of_not_precision {f : Format} (hf : f.WF)
    (a b : Bits f) (x y : Rat)
    (ha : (decode a).toRat? = some x) (hb : (decode b).toRat? = some y)
    (hnp : (IEEEFloat.Spec.add x86Policy f .nearestEven a b).2.precision = false) :
    (decode (IEEEFloat.Spec.add x86Policy f .nearestEven a b).1).toRat? = some (x + y) := by
  have hfa := finite_of_toRat?_some ha
  have hfb := finite_of_toRat?_some hb
  have hrat : ∀ (u : Bits f) (q : Rat), (decode u).toRat? = some q → (decode u).rat = q := by
    intro u q hu; simp [Value.rat, hu]
  rw [SSE.add_finite hfa hfb] at hnp ⊢
  rw [hrat a x ha, hrat b y hb] at hnp ⊢
  have hnp' : (IEEEFloat.Spec.finite f .nearestEven (x + y)
      (IEEEFloat.Spec.sumZeroSign f .nearestEven (decode a) (decode b))).2.precision = false := by
    simpa [OrOp.or, IEEEFloat.Spec.denormalFlag] using hnp
  exact finite_toRat?_of_not_precision hf .nearestEven (x + y) _ hnp'

private theorem sub_exact_of_not_precision {f : Format} (hf : f.WF)
    (a b : Bits f) (x y : Rat)
    (ha : (decode a).toRat? = some x) (hb : (decode b).toRat? = some y)
    (hnp : (IEEEFloat.Spec.sub x86Policy f .nearestEven a b).2.precision = false) :
    (decode (IEEEFloat.Spec.sub x86Policy f .nearestEven a b).1).toRat? = some (x - y) := by
  have hfa := finite_of_toRat?_some ha
  have hfb := finite_of_toRat?_some hb
  have hrat : ∀ (u : Bits f) (q : Rat), (decode u).toRat? = some q → (decode u).rat = q := by
    intro u q hu; simp [Value.rat, hu]
  rw [SSE.sub_finite hfa hfb] at hnp ⊢
  rw [hrat a x ha, hrat b y hb] at hnp ⊢
  apply finite_toRat?_of_not_precision hf .nearestEven (x - y) _
  exact (by simpa [OrOp.or, IEEEFloat.Spec.denormalFlag] using hnp)

/-- **`TwoSumExact`:** When `a`, `b`, `s`, `bv` are finite and the 4 reconstruction
steps raise no precision/overflow/underflow/invalid flags, Knuth's 6-op `twoSum`
satisfies `s + e = x + y` **identically in `Rat`**. -/
theorem twoSum_exact_of_checked {f : Format} (hf : f.WF) (a b : Bits f) (x y : Rat)
    (ha : (decode a).toRat? = some x) (hb : (decode b).toRat? = some y)
    (hc : (twoSumTrace f a b).checked = true) :
    ∃ s e : Rat,
      (decode (twoSum f a b).1.1).toRat? = some s ∧
      (decode (twoSum f a b).1.2).toRat? = some e ∧
      x + y = s + e := by
  unfold TwoSumTrace.checked at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hsf, hbvf⟩, hfav⟩, hfbr⟩, hfar⟩, hfe⟩ := hc
  have hrat_exists : ∀ (u : Bits f), u.isFinite = true → ∃ q : Rat, (decode u).toRat? = some q := by
    intro u hu
    unfold Bits.isFinite at hu
    cases hd : decode u <;> simp_all [Value.isFinite, Value.toRat?]
  obtain ⟨s, hs⟩ := hrat_exists _ hsf
  obtain ⟨bv, hbv⟩ := hrat_exists _ hbvf
  let t := twoSumTrace f a b
  have hav : (decode t.avirt.1).toRat? = some (s - bv) :=
    sub_exact_of_not_precision hf t.sum.1 t.bvirt.1 s bv hs hbv (isExactFlags_not_precision hfav)
  have hbr : (decode t.bround.1).toRat? = some (y - bv) :=
    sub_exact_of_not_precision hf b t.bvirt.1 y bv hb hbv (isExactFlags_not_precision hfbr)
  have har : (decode t.around.1).toRat? = some (x - (s - bv)) :=
    sub_exact_of_not_precision hf a t.avirt.1 x (s - bv) ha hav (isExactFlags_not_precision hfar)
  have he : (decode t.error.1).toRat? = some ((x - (s - bv)) + (y - bv)) :=
    add_exact_of_not_precision hf t.around.1 t.bround.1 (x - (s - bv)) (y - bv) har hbr
      (isExactFlags_not_precision hfe)
  refine ⟨s, (x - (s - bv)) + (y - bv), hs, he, ?_⟩
  simp only [Rat.sub_eq_add_neg]
  rw [Rat.neg_add, Rat.neg_neg]
  have h1 : x + (-s + bv) + (y + -bv) = (x + y) + (-s) + (bv + -bv) := by
    simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
  rw [h1, Rat.add_neg_cancel, Rat.add_zero, Rat.add_comm (x + y) (-s),
      ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]

/-- Two-operation FMA-based `TwoProduct`: `p = a * b`, `e = fma(a, b, -p)`. -/
def twoProduct (f : Format) (a b : Bits f) : (Bits f × Bits f) × Flags :=
  let p := IEEEFloat.Spec.mul x86Policy f .nearestEven a b
  let e := IEEEFloat.Spec.fma x86Policy f .nearestEven a b (IEEEFloat.Spec.neg f p.1)
  ((p.1, e.1), p.2 ||| e.2)

/-- **`TwoProductExact`:** Whenever `a`, `b`, and `p = mul(a, b)` are finite and
`x * y - p` is representable in `f`, FMA-based `twoProduct` recovers the **exact**
product residual `e = x * y - p` with `p + e = x * y` in `Rat` and `precision = false`. -/
theorem twoProduct_exact_of_representable {f : Format} (hf : f.WF) (a b : Bits f)
    (x y p : Rat)
    (ha : (decode a).toRat? = some x)
    (hb : (decode b).toRat? = some y)
    (hp : (decode (IEEEFloat.Spec.mul x86Policy f .nearestEven a b).1).toRat? = some p)
    (hrep : Representable f (x * y - p)) :
    (decode (twoProduct f a b).1.1).toRat? = some p ∧
    (decode (twoProduct f a b).1.2).toRat? = some (x * y - p) ∧
    p + (x * y - p) = x * y ∧
    (IEEEFloat.Spec.fma x86Policy f .nearestEven a b
      (IEEEFloat.Spec.neg f (IEEEFloat.Spec.mul x86Policy f .nearestEven a b).1)).2.precision = false := by
  have hfa := finite_of_toRat?_some ha
  have hfb := finite_of_toRat?_some hb
  have hfp := finite_of_toRat?_some hp
  have hfnp : (IEEEFloat.Spec.neg f (IEEEFloat.Spec.mul x86Policy f .nearestEven a b).1).isFinite = true := by
    have hnn : (IEEEFloat.Spec.mul x86Policy f .nearestEven a b).1.isNaN = false :=
      Bits.isNaN_eq_false_of_isFinite hfp
    have hni : (IEEEFloat.Spec.mul x86Policy f .nearestEven a b).1.isInf = false := by
      unfold Bits.isInf; unfold Bits.isFinite at hfp
      cases hd : decode (IEEEFloat.Spec.mul x86Policy f .nearestEven a b).1 <;>
        simp_all [Value.isFinite, Value.isInf]
    exact Bits.isFinite_of_not
      (by rw [IEEEFloat.Spec.isNaN_neg]; exact hnn)
      (by rw [IEEEFloat.Spec.isInf_neg]; exact hni)
  have hneg_rat : (decode (IEEEFloat.Spec.neg f
      (IEEEFloat.Spec.mul x86Policy f .nearestEven a b).1)).rat = -p := by
    rw [IEEEFloat.Spec.rat_neg]
    simp [Value.rat, hp]
  have hrat : ∀ (u : Bits f) (q : Rat), (decode u).toRat? = some q → (decode u).rat = q := by
    intro u q hu; simp [Value.rat, hu]
  have hfma := SSE.fma_finite (rm := .nearestEven) hfa hfb hfnp
  have heq : (decode a).rat * (decode b).rat +
      (decode (IEEEFloat.Spec.neg f (IEEEFloat.Spec.mul x86Policy f .nearestEven a b).1)).rat =
      x * y - p := by
    rw [hrat a x ha, hrat b y hb, hneg_rat, Rat.sub_eq_add_neg]
  refine ⟨hp, ?_, ?_, ?_⟩
  · dsimp only [twoProduct]
    rw [hfma, heq]
    exact finite_toRat?_of_not_precision hf .nearestEven (x * y - p) _ (by
      unfold IEEEFloat.Spec.finite
      split
      · rfl
      · exact (round_exact_iff hf .nearestEven (x * y - p)).mpr hrep)
  · rw [Rat.sub_eq_add_neg, Rat.add_comm (x * y) (-p), ← Rat.add_assoc,
      Rat.add_neg_cancel, Rat.zero_add]
  · rw [hfma, heq]
    have hfin_p : ∀ zs : Bool,
        (IEEEFloat.Spec.finite f .nearestEven (x * y - p) zs).2.precision = false := by
      intro zs
      unfold IEEEFloat.Spec.finite
      split
      · rfl
      · exact (round_exact_iff hf .nearestEven (x * y - p)).mpr hrep
    simpa [OrOp.or, IEEEFloat.Spec.denormalFlag] using hfin_p _

end Spec
end IxFP
