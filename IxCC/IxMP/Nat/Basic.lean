import IxMP.Spec.Limbs

/-!
# The explicit arbitrary-precision natural (`IxMP.Nat.Basic`)

`IxMP.Natural` is a canonical little-endian array of 64-bit limbs (no most significant zero limb; `#[]`
is zero), with `toNat` its value. Its operations (`IxMP.Nat.Add`, `IxMP.Nat.Sub`, `IxMP.Nat.Cmp`) are
array functions on limbs followed by `ofLimbs`, which normalizes; each is proved by an equation on
`toNat` with no side condition. The name does not shadow Lean's `Nat`; every declaration lives in the
namespace `IxMP.Natural`.

The array functions (`addLimbs`, `subLimbs`, `cmpLimbs`) are the shape a transparent `Nat` entry
calls: `ofLimbs (addLimbs (toLimbs a) (toLimbs b))`.

Code shape (lane S's rules R1–R4): the only limb array of a `Natural` is its single relevant field, so
it is the array itself once compiled; `normalize` compares a loaded limb with `0` directly after the
load.
-/

set_option autoImplicit false

namespace IxMP

open IxMP.Spec

/-- **An arbitrary-precision natural**: a canonical array of 64-bit limbs, least significant first. -/
structure Natural where
  /-- The limbs, least significant first, without a most significant zero limb. -/
  limbs : Array UInt64
  /-- No most significant zero limb. -/
  canonical : Canonical limbs.toList

namespace Natural

/-- **The value** of a `Natural`. -/
def toNat (x : Natural) : Nat := natOfLimbs x.limbs.toList

/-- Structural helper for `normalize` driven by `fuel` (`fuel ≥ a.size` suffices). -/
def normalizeLoop (a : Array UInt64) : Nat → Array UInt64
  | 0 => a
  | fuel + 1 =>
    if h : 0 < a.size then
      if a[a.size - 1]'(by omega) = 0 then normalizeLoop a.pop fuel else a
    else a

theorem normalizeLoop_eq : ∀ (f : Nat) (a : Array UInt64), a.size ≤ f →
    normalizeLoop a f =
      if h : 0 < a.size then
        if a[a.size - 1]'(by omega) = 0 then normalizeLoop a.pop a.pop.size else a
      else a
  | 0, a, hf => by
    rw [normalizeLoop, dite_eq_right (show ¬ 0 < a.size by omega)]
  | f + 1, a, hf => by
    rw [normalizeLoop]
    by_cases h : 0 < a.size
    · rw [dite_eq_left h, dite_eq_left h]
      by_cases hz : a[a.size - 1]'(by omega) = 0
      · rw [ite_eq_left hz, ite_eq_left hz]
        have hp : a.pop.size ≤ f := by rw [Array.size_pop]; omega
        rw [normalizeLoop_eq f a.pop hp, normalizeLoop_eq a.pop.size a.pop (Nat.le_refl _)]
      · rw [ite_eq_right hz, ite_eq_right hz]
    · rw [dite_eq_right h, dite_eq_right h]

/-- Drop the most significant zero limbs of an array. -/
def normalize (a : Array UInt64) : Array UInt64 :=
  normalizeLoop a a.size

theorem normalize_unfold (a : Array UInt64) :
    normalize a =
      if h : 0 < a.size then
        if a[a.size - 1]'(by omega) = 0 then normalize a.pop else a
      else a :=
  normalizeLoop_eq a.size a (Nat.le_refl _)

theorem limbAt_pop (a : Array UInt64) (j : Nat) (h : j < a.size - 1) :
    limbAt a.pop j = limbAt a j := by
  have h1 : j < a.pop.size := by rw [Array.size_pop]; exact h
  rw [limbAt_of_lt h1, limbAt_of_lt (show j < a.size by omega), Array.getElem_pop]

/-- Structural helper for `popTo` driven by `fuel` (`a.size - n ≤ fuel` suffices). -/
def popToLoop (a : Array UInt64) (n : Nat) : Nat → Array UInt64
  | 0 => a
  | fuel + 1 => if n < a.size then popToLoop a.pop n fuel else a

theorem popToLoop_eq (n : Nat) : ∀ (f : Nat) (a : Array UInt64), a.size - n ≤ f →
    popToLoop a n f = if n < a.size then popToLoop a.pop n (a.pop.size - n) else a
  | 0, a, hf => by
    rw [popToLoop, ite_eq_right (show ¬ n < a.size by omega)]
  | f + 1, a, hf => by
    rw [popToLoop]
    by_cases h : n < a.size
    · rw [ite_eq_left h, ite_eq_left h]
      have hp : a.pop.size - n ≤ f := by rw [Array.size_pop]; omega
      rw [popToLoop_eq n f a.pop hp, popToLoop_eq n (a.pop.size - n) a.pop (Nat.le_refl _)]
    · rw [ite_eq_right h, ite_eq_right h]

/-- `a` cut to its first `n` limbs (by `pop`; in place when `a` is not shared). Shared by division
(`IxMP.Nat.Div`) and the work-buffer products (`IxMP.Nat.MulFast`). -/
def popTo (a : Array UInt64) (n : Nat) : Array UInt64 :=
  popToLoop a n (a.size - n)

theorem popTo_unfold (a : Array UInt64) (n : Nat) :
    popTo a n = if n < a.size then popTo a.pop n else a :=
  popToLoop_eq n (a.size - n) a (Nat.le_refl _)

/-- **`popTo a n`** keeps the first `n` limbs of `a`, for `n ≤ a.size`. -/
theorem popTo_spec (n : Nat) : ∀ (k : Nat) (a : Array UInt64), a.size = k → n ≤ a.size →
    (popTo a n).size = n ∧ ∀ i, i < n → limbAt (popTo a n) i = limbAt a i := by
  intro k
  induction k with
  | zero =>
    intro a ha hn
    rw [popTo_unfold, ite_eq_right (show ¬ n < a.size by omega)]
    exact ⟨by omega, fun _ _ => rfl⟩
  | succ k ih =>
    intro a ha hn
    by_cases h : n < a.size
    · rw [popTo_unfold, ite_eq_left h]
      obtain ⟨h1, h2⟩ := ih a.pop (by rw [Array.size_pop]; omega) (by rw [Array.size_pop]; omega)
      exact ⟨h1, fun i hi => by rw [h2 i hi, limbAt_pop a i (by omega)]⟩
    · rw [popTo_unfold, ite_eq_right h]
      exact ⟨by omega, fun _ _ => rfl⟩

/-- `normalize` gives a canonical array of the same value. -/
theorem normalize_spec : ∀ (k : Nat) (a : Array UInt64), a.size = k →
    Canonical (normalize a).toList ∧ natOfLimbs (normalize a).toList = natOfLimbs a.toList := by
  intro k
  induction k with
  | zero =>
    intro a ha
    rw [normalize_unfold, dite_eq_right (show ¬ 0 < a.size by omega)]
    exact ⟨(canonical_toList_iff a).mpr (Or.inl ha), rfl⟩
  | succ k ih =>
    intro a ha
    have h0 : 0 < a.size := by omega
    have hlt : a.size - 1 < a.size := by omega
    rw [normalize_unfold, dite_eq_left h0]
    by_cases hz : a[a.size - 1]'hlt = 0
    · rw [ite_eq_left hz]
      have hpop : a.pop.size = k := by rw [Array.size_pop]; omega
      obtain ⟨hc, hv⟩ := ih a.pop hpop
      refine ⟨hc, ?_⟩
      have htop : limbAt a k = 0 := by
        have e : a[k]'(by omega) = a[a.size - 1]'hlt := by congr 1; omega
        rw [limbAt_of_lt (show k < a.size by omega), e, hz]
      have hw : natOfWindow a.pop 0 k = natOfWindow a 0 k := by
        apply natOfWindow_congr
        intro j hj
        exact limbAt_pop a (0 + j) (by omega)
      rw [hv, natOfLimbs_toList, natOfLimbs_toList, hpop, ha, natOfWindow_succ_high, Nat.zero_add,
        htop, hw]
      all_goals rw [UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero]
    · rw [ite_eq_right hz]
      refine ⟨(canonical_toList_iff a).mpr (Or.inr ?_), rfl⟩
      rw [limbAt_of_lt hlt]
      exact hz

theorem canonical_normalize (a : Array UInt64) : Canonical (normalize a).toList :=
  (normalize_spec a.size a rfl).1

theorem natOfLimbs_normalize (a : Array UInt64) :
    natOfLimbs (normalize a).toList = natOfLimbs a.toList :=
  (normalize_spec a.size a rfl).2

/-- **The `Natural` of any limb array** (its most significant zero limbs dropped). -/
def ofLimbs (a : Array UInt64) : Natural := ⟨normalize a, canonical_normalize a⟩

theorem toNat_ofLimbs (a : Array UInt64) : (ofLimbs a).toNat = natOfLimbs a.toList :=
  natOfLimbs_normalize a

/-- Zero. -/
def zero : Natural := ⟨#[], (canonical_toList_iff #[]).mpr (Or.inl rfl)⟩

theorem toNat_zero : zero.toNat = 0 := rfl

/-- The number of limbs. -/
def size (x : Natural) : Nat := x.limbs.size

/-- A `Natural` value is below `(2^64)^size`. -/
theorem toNat_lt (x : Natural) : x.toNat < (2 ^ 64) ^ x.limbs.size := by
  have h := natOfLimbs_lt x.limbs.toList
  rw [Array.length_toList] at h
  exact h

/-- A non-empty canonical array denotes at least `(2^64)^(size - 1)`. -/
theorem le_natOfLimbs_of_canonical (a : Array UInt64) (hc : Canonical a.toList)
    (hpos : 0 < a.size) : (2 ^ 64) ^ (a.size - 1) ≤ natOfLimbs a.toList := by
  have hne : a.toList ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [Array.length_toList, List.length_nil] at this
    omega
  have h := le_natOfLimbs a.toList hne hc
  rw [Array.length_toList] at h
  exact h

/-- The value of an array is its window from `0` of its size. -/
theorem natOfLimbs_lt_size (a : Array UInt64) : natOfLimbs a.toList < (2 ^ 64) ^ a.size := by
  have h := natOfLimbs_lt a.toList
  rw [Array.length_toList] at h
  exact h

end Natural

end IxMP
