/-!
# Result-checking predicates (`IxMP.Spec.Check`)

For the inverse operations, an implementation may compute a candidate result by an unproved fast
algorithm, accept it only when a proved check holds, and otherwise fall back to a proved slow
algorithm. The theorem about such an implementation stays unconditional, because the check is
sound against every candidate. The checks are stated here once, for every backend (the x86
library and, later, the circuits' hinted division and gcd):

* `DivModOk a b q r`: `(q, r)` is Lean's `(a / b, a % b)`, including `b = 0`
  (`divModOk_iff`);
* `GcdOk a b g a' b' s t`: a certificate that `g = Nat.gcd a b` (`gcdOk_sound`): `g` divides both
  (`a = g * a'`, `b = g * b'`) and is a combination of them (`s * a = t * b + g` or
  `t * b = s * a + g`).

This module imports nothing beyond Lean's prelude `Init`.
-/

set_option autoImplicit false

namespace IxMP.Spec

/-! ## Division with remainder -/

/-- **The division check**: `q * b + r = a` and `r < b` for a non-zero divisor; `q = 0` and
`r = a` for the divisor `0` (Lean's `a / 0 = 0` and `a % 0 = a`). -/
def DivModOk (a b q r : Nat) : Prop :=
  (b = 0 ∧ q = 0 ∧ r = a) ∨ (0 < b ∧ q * b + r = a ∧ r < b)

instance (a b q r : Nat) : Decidable (DivModOk a b q r) :=
  inferInstanceAs (Decidable ((b = 0 ∧ q = 0 ∧ r = a) ∨ (0 < b ∧ q * b + r = a ∧ r < b)))

/-- **Soundness and completeness of the division check**: it holds exactly of Lean's quotient
and remainder. -/
theorem divModOk_iff {a b q r : Nat} : DivModOk a b q r ↔ q = a / b ∧ r = a % b := by
  constructor
  · intro h
    cases h with
    | inl h0 =>
      obtain ⟨hb, hq, hr⟩ := h0
      refine ⟨?_, ?_⟩
      · rw [hq, hb, Nat.div_zero]
      · rw [hr, hb, Nat.mod_zero]
    | inr h1 =>
      obtain ⟨hb, hqr, hr⟩ := h1
      have hc : r + b * q = a := by
        rw [Nat.mul_comm]
        omega
      have h := (Nat.div_mod_unique hb).mpr ⟨hc, hr⟩
      exact ⟨h.1.symm, h.2.symm⟩
  · intro h
    obtain ⟨hq, hr⟩ := h
    by_cases hb : b = 0
    · left
      refine ⟨hb, ?_, ?_⟩
      · rw [hq, hb, Nat.div_zero]
      · rw [hr, hb, Nat.mod_zero]
    · right
      have hpos : 0 < b := Nat.pos_of_ne_zero hb
      refine ⟨hpos, ?_, ?_⟩
      · rw [hq, hr]
        exact Nat.div_add_mod' a b
      · rw [hr]
        exact Nat.mod_lt a hpos

/-- The division check is sound: an accepted candidate is Lean's quotient and remainder. -/
theorem divModOk_sound {a b q r : Nat} (h : DivModOk a b q r) : q = a / b ∧ r = a % b :=
  divModOk_iff.mp h

/-- Lean's quotient and remainder pass the division check. -/
theorem divModOk_div_mod (a b : Nat) : DivModOk a b (a / b) (a % b) :=
  divModOk_iff.mpr ⟨rfl, rfl⟩

/-! ## Greatest common divisor -/

/-- **The gcd certificate**: `g` divides `a` and `b` (with cofactors `a'`, `b'`), and `g` is a
difference of multiples of `a` and `b` (Bézout coefficients `s`, `t`, in either order, since
there are no negative naturals). -/
def GcdOk (a b g a' b' s t : Nat) : Prop :=
  a = g * a' ∧ b = g * b' ∧ (s * a = t * b + g ∨ t * b = s * a + g)

instance (a b g a' b' s t : Nat) : Decidable (GcdOk a b g a' b' s t) :=
  inferInstanceAs (Decidable (a = g * a' ∧ b = g * b' ∧ (s * a = t * b + g ∨ t * b = s * a + g)))

/-- **Soundness of the gcd certificate**: an accepted `g` is `Nat.gcd a b`. -/
theorem gcdOk_sound {a b g a' b' s t : Nat} (h : GcdOk a b g a' b' s t) : g = Nat.gcd a b := by
  obtain ⟨ha, hb, hst⟩ := h
  have hga : g ∣ a := ⟨a', ha⟩
  have hgb : g ∣ b := ⟨b', hb⟩
  have h1 : g ∣ Nat.gcd a b := Nat.dvd_gcd hga hgb
  have hda : Nat.gcd a b ∣ s * a := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left a b) s
  have hdb : Nat.gcd a b ∣ t * b := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right a b) t
  have h2 : Nat.gcd a b ∣ g := by
    cases hst with
    | inl e =>
      rw [e] at hda
      exact (Nat.dvd_add_right hdb).mp hda
    | inr e =>
      rw [e] at hdb
      exact (Nat.dvd_add_right hda).mp hdb
  exact Nat.dvd_antisymm h1 h2

end IxMP.Spec
