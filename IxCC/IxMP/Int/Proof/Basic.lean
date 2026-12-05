import IxMP.Int.Basic
import IxMP.Nat.Proof.Bits

/-!
# `IxMP.Integer`: value and round trips (`IxMP.Int.Proof.Basic`)

`toInt_mk'` (the normalizing constructor), `toInt_ofNatural`, `natAbs_toInt`; injectivity
(`toInt_inj`) and the round trip with Lean's `Int` (`ofInt`, `toInt_ofInt`, `ofInt_toInt`).
-/

set_option autoImplicit false

namespace IxMP

open IxMP.Spec

namespace Integer

/-- A natural is zero exactly when it has no limbs (canonical form). (In `IxMP.Integer`: lane M owns
`IxMP.Natural`.) -/
theorem natural_toNat_eq_zero_iff (m : Natural) : m.toNat = 0 ↔ m.limbs.size = 0 := by
  constructor
  · intro h
    cases hs : m.limbs.size with
    | zero => rfl
    | succ k =>
      have hne : m.limbs.toList ≠ [] := by
        intro e
        have hl := congrArg List.length e
        rw [Array.length_toList, hs] at hl
        simp at hl
      have := natOfLimbs_pos m.limbs.toList hne m.canonical
      unfold Natural.toNat at h
      omega
  · intro h
    unfold Natural.toNat
    have : m.limbs.toList = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [Array.length_toList]
      exact h
    rw [this]
    rfl

/-- Two naturals with one value are equal (canonical form). -/
theorem natural_eq_of_toNat_eq {x y : Natural} (h : x.toNat = y.toNat) : x = y := by
  have hl : x.limbs.toList = y.limbs.toList := natOfLimbs_inj x.canonical y.canonical h
  have ha : x.limbs = y.limbs := Array.toList_inj.mp hl
  cases x
  cases y
  cases ha
  rfl

end Integer

namespace Integer

theorem signed_false (m : Nat) : signed false m = (m : Int) := rfl

theorem signed_true (m : Nat) : signed true m = -(m : Int) := rfl

theorem toInt_def (x : Integer) : x.toInt = signed x.isNeg x.mag.toNat := rfl

/-- **The normalizing constructor has the value it names.** -/
theorem toInt_mk' (neg : Bool) (m : Natural) : (mk' neg m).toInt = signed neg m.toNat := by
  unfold mk'
  by_cases h : m.limbs.size = 0
  · rw [dite_eq_left h]
    have h0 : m.toNat = 0 := (natural_toNat_eq_zero_iff m).mpr h
    rw [toInt_def]
    dsimp only
    rw [h0]
    cases neg <;> rfl
  · rw [dite_eq_right h]
    rfl

theorem mag_mk' (neg : Bool) (m : Natural) : (mk' neg m).mag = m := by
  unfold mk'
  split <;> rfl

theorem toInt_ofNatural (m : Natural) : (ofNatural m).toInt = (m.toNat : Int) := rfl

/-- The magnitude is the absolute value. -/
theorem natAbs_toInt (x : Integer) : x.toInt.natAbs = x.mag.toNat := by
  rw [toInt_def]
  cases x.isNeg
  · rw [signed_false]
    rfl
  · rw [signed_true, Int.natAbs_neg]
    rfl

/-- A negative integer has a positive magnitude. -/
theorem pos_of_isNeg {x : Integer} (h : x.isNeg = true) : 0 < x.mag.toNat := by
  have hs := x.canonical h
  have := (not_congr (natural_toNat_eq_zero_iff x.mag)).mpr hs
  omega

/-- The sign is the sign of the value. -/
theorem isNeg_iff (x : Integer) : x.isNeg = true ↔ x.toInt < 0 := by
  rw [toInt_def]
  cases hx : x.isNeg
  · rw [signed_false]
    constructor
    · intro e
      cases e
    · intro h
      omega
  · have := pos_of_isNeg hx
    rw [signed_true]
    constructor
    · intro _
      omega
    · intro _
      rfl

/-- Two integers are equal when their signs and magnitudes are. -/
theorem ext {x y : Integer} (hs : x.isNeg = y.isNeg) (hm : x.mag = y.mag) : x = y := by
  cases x
  cases y
  cases hs
  cases hm
  rfl

/-- **`toInt` is injective** (canonical form). -/
theorem toInt_inj {x y : Integer} (h : x.toInt = y.toInt) : x = y := by
  have hs : x.isNeg = y.isNeg := by
    cases hx : x.isNeg <;> cases hy : y.isNeg
    · rfl
    · have := (isNeg_iff y).mp hy
      have := (not_congr (isNeg_iff x)).mp (by rw [hx]; exact Bool.false_ne_true)
      omega
    · have := (isNeg_iff x).mp hx
      have := (not_congr (isNeg_iff y)).mp (by rw [hy]; exact Bool.false_ne_true)
      omega
    · rfl
  have hm : x.mag.toNat = y.mag.toNat := by
    rw [← natAbs_toInt x, ← natAbs_toInt y, h]
  exact ext hs (natural_eq_of_toNat_eq hm)

/-- **An `Int` as an `Integer`** (for statements and small values: it goes through
`Natural.ofNat`). -/
def ofInt (i : Int) : Integer :=
  if i < 0 then mk' true (Natural.ofNat i.natAbs) else ofNatural (Natural.ofNat i.natAbs)

theorem toInt_ofInt (i : Int) : (ofInt i).toInt = i := by
  unfold ofInt
  by_cases h : i < 0
  · rw [ite_eq_left h, toInt_mk', signed_true, Natural.toNat_ofNat]
    omega
  · rw [ite_eq_right h, toInt_ofNatural, Natural.toNat_ofNat]
    omega

theorem ofInt_toInt (x : Integer) : ofInt x.toInt = x :=
  toInt_inj (toInt_ofInt x.toInt)

end Integer

end IxMP
