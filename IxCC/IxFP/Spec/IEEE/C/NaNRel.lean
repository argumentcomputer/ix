/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Spec.IEEE.Spec.Basic

/-!
# The payload-agnostic NaN relation, for any target

`NaNRel a b` holds when `a` and `b` are bit-equal or both NaNs of the
format (any sign, any payload, quiet or signalling).  A C interpreter that
computes up to it is sound for the operations proved to respect it, and
only for those: each architecture proves its own operations compatible
(the x86 ones in `X86Float/C/NaNRel.lean`, the A64 ones in
`AArch64Float/C/NaNRel.lean`).  This module has the relation, that it is an
equivalence, the composition principles (`map₁`, `map₂`, `map₃`: a NaN
operand gives a NaN result; `eq₂`: the result does not observe NaNs), and
the target-independent facts: the four-way comparison `Spec.cmp` and the
ordinary-C conversion `Spec.toInt?` do not observe NaN payloads or signs.
-/

namespace IEEEFloat
namespace C

variable {f : Format}

/-- The payload-agnostic NaN relation: bit-equal, or both NaNs of the
format (any sign, payload and kind).  Computing up to it is sound only for
operations that respect it. -/
def NaNRel (a b : Bits f) : Prop := a = b ∨ (a.isNaN = true ∧ b.isNaN = true)

instance (a b : Bits f) : Decidable (NaNRel a b) := inferInstanceAs (Decidable (_ ∨ _))

theorem NaNRel.refl (a : Bits f) : NaNRel a a := Or.inl rfl

theorem NaNRel.symm {a b : Bits f} : NaNRel a b → NaNRel b a
  | .inl h => .inl h.symm
  | .inr ⟨ha, hb⟩ => .inr ⟨hb, ha⟩

theorem NaNRel.trans {a b c : Bits f} : NaNRel a b → NaNRel b c → NaNRel a c
  | .inl h, h' => h ▸ h'
  | .inr ⟨ha, _⟩, .inl h => .inr ⟨ha, h ▸ ‹b.isNaN = true›⟩
  | .inr ⟨ha, _⟩, .inr ⟨_, hc⟩ => .inr ⟨ha, hc⟩

theorem NaNRel.isNaN_eq {a b : Bits f} (h : NaNRel a b) : a.isNaN = b.isNaN := by
  rcases h with rfl | ⟨ha, hb⟩
  · rfl
  · rw [ha, hb]

theorem NaNRel.eq_of_not_isNaN {a b : Bits f} (h : NaNRel a b) (ha : a.isNaN = false) : a = b := by
  rcases h with h | ⟨ha', _⟩
  · exact h
  · rw [ha] at ha'; cases ha'

theorem NaNRel.of_isNaN {a b : Bits f} (ha : a.isNaN = true) (hb : b.isNaN = true) : NaNRel a b :=
  .inr ⟨ha, hb⟩

/-- A function of one argument respects `NaNRel` if it maps NaNs to NaNs. -/
theorem NaNRel.map₁ {g : Format} (op : Bits f → Bits g)
    (hop : ∀ a, a.isNaN = true → (op a).isNaN = true) {a a' : Bits f} (h : NaNRel a a') :
    NaNRel (op a) (op a') := by
  cases ha : a.isNaN
  · rw [h.eq_of_not_isNaN ha]; exact .refl _
  · exact .of_isNaN (hop a ha) (hop a' (h.isNaN_eq ▸ ha))

/-- A binary operation respects `NaNRel` if a NaN in either argument gives a
NaN. -/
theorem NaNRel.map₂ (op : Bits f → Bits f → Bits f)
    (hl : ∀ a b, a.isNaN = true → (op a b).isNaN = true)
    (hr : ∀ a b, b.isNaN = true → (op a b).isNaN = true)
    {a a' b b' : Bits f} (ha : NaNRel a a') (hb : NaNRel b b') :
    NaNRel (op a b) (op a' b') := by
  cases h1 : a.isNaN
  · cases h2 : b.isNaN
    · rw [ha.eq_of_not_isNaN h1, hb.eq_of_not_isNaN h2]; exact .refl _
    · exact .of_isNaN (hr _ _ h2) (hr _ _ (hb.isNaN_eq ▸ h2))
  · exact .of_isNaN (hl _ _ h1) (hl _ _ (ha.isNaN_eq ▸ h1))

theorem NaNRel.map₃ (op : Bits f → Bits f → Bits f → Bits f)
    (h1 : ∀ a b c, a.isNaN = true → (op a b c).isNaN = true)
    (h2 : ∀ a b c, b.isNaN = true → (op a b c).isNaN = true)
    (h3 : ∀ a b c, c.isNaN = true → (op a b c).isNaN = true)
    {a a' b b' c c' : Bits f} (ha : NaNRel a a') (hb : NaNRel b b') (hc : NaNRel c c') :
    NaNRel (op a b c) (op a' b' c') := by
  cases e1 : a.isNaN
  · cases e2 : b.isNaN
    · cases e3 : c.isNaN
      · rw [ha.eq_of_not_isNaN e1, hb.eq_of_not_isNaN e2, hc.eq_of_not_isNaN e3]; exact .refl _
      · exact .of_isNaN (h3 _ _ _ e3) (h3 _ _ _ (hc.isNaN_eq ▸ e3))
    · exact .of_isNaN (h2 _ _ _ e2) (h2 _ _ _ (hb.isNaN_eq ▸ e2))
  · exact .of_isNaN (h1 _ _ _ e1) (h1 _ _ _ (ha.isNaN_eq ▸ e1))

/-- A function of two arguments that does not observe NaN payloads. -/
theorem NaNRel.eq₂ {α : Type} (op : Bits f → Bits f → α)
    (hl : ∀ a a' b, a.isNaN = true → a'.isNaN = true → op a b = op a' b)
    (hr : ∀ a b b', b.isNaN = true → b'.isNaN = true → op a b = op a b')
    {a a' b b' : Bits f} (ha : NaNRel a a') (hb : NaNRel b b') : op a b = op a' b' := by
  have e1 : op a b = op a' b := by
    rcases ha with rfl | ⟨h, h'⟩
    · rfl
    · exact hl _ _ _ h h'
  rw [e1]
  rcases hb with rfl | ⟨h, h'⟩
  · rfl
  · exact hr _ _ _ h h'

section Compare

variable {a a' b b' : Bits f}

private theorem cmp_nan_l (a a' b : Bits f) (ha : a.isNaN = true) (ha' : a'.isNaN = true) :
    Spec.cmp f a b = Spec.cmp f a' b := by
  unfold Spec.cmp
  have e1 : (decode a).isNaN = true := ha
  have e2 : (decode a').isNaN = true := ha'
  simp [e1, e2]

private theorem cmp_nan_r (a b b' : Bits f) (hb : b.isNaN = true) (hb' : b'.isNaN = true) :
    Spec.cmp f a b = Spec.cmp f a b' := by
  unfold Spec.cmp
  have e1 : (decode b).isNaN = true := hb
  have e2 : (decode b').isNaN = true := hb'
  simp [e1, e2]

/-- Comparison does not observe NaN payloads or signs. -/
theorem NaNRel.cmp (ha : NaNRel a a') (hb : NaNRel b b') : Spec.cmp f a b = Spec.cmp f a' b' :=
  NaNRel.eq₂ (Spec.cmp f) cmp_nan_l cmp_nan_r ha hb

private theorem toInt?_nan (lo hi : Int) (a : Bits f) (ha : a.isNaN = true) :
    Spec.toInt? f lo hi a = none := by
  unfold Spec.toInt?
  have : (decode a).isNaN = true := ha
  cases h : decode a <;> simp_all [Value.isNaN]

/-- Float-to-integer conversion (specification form) is payload independent. -/
theorem NaNRel.toInt? (lo hi : Int) (ha : NaNRel a a') :
    Spec.toInt? f lo hi a = Spec.toInt? f lo hi a' := by
  rcases ha with rfl | ⟨h, h'⟩
  · rfl
  · rw [toInt?_nan lo hi a h, toInt?_nan lo hi a' h']

end Compare

end C
end IEEEFloat
