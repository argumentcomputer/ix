import IxMP.Nat.Small
import IxMP.Mpn.Proof.Limb

/-!
# The straight-line paths compute what they should (`IxMP.Nat.Proof.Small`)

`natOfLimbs_add11`, `natOfLimbs_sub11`, `natOfLimbs_sub22`, `natOfLimbs_sub21`, `natOfLimbs_mul11`: on the sizes they
are dispatched for, the values are `a + b`, `a - b` (truncated), `a * b`, for any limb arrays of those
sizes (canonical or not).
-/

set_option autoImplicit false

namespace IxMP.Natural

open IxMP.Spec

theorem toList_push1 (n : Nat) (u : UInt64) :
    ((Array.emptyWithCapacity n : Array UInt64).push u).toList = [u] := rfl

theorem toList_push2 (n : Nat) (u v : UInt64) :
    (((Array.emptyWithCapacity n : Array UInt64).push u).push v).toList = [u, v] := rfl

/-- The value of a one-limb array. -/
theorem natOfLimbs_size1 (a : Array UInt64) (h : a.size = 1) :
    natOfLimbs a.toList = (limbAt a 0).toNat := by
  have e : natOfWindow a 0 a.size = natOfWindow a 0 (0 + 1) := congrArg (natOfWindow a 0) h
  rw [natOfLimbs_toList, e, natOfWindow_succ a 0 0, natOfWindow_zero]
  simp only [Nat.mul_zero, Nat.add_zero]

/-- The value of a two-limb array. -/
theorem natOfLimbs_size2 (a : Array UInt64) (h : a.size = 2) :
    natOfLimbs a.toList = (limbAt a 0).toNat + 2 ^ 64 * (limbAt a 1).toNat := by
  have e : natOfWindow a 0 a.size = natOfWindow a 0 (0 + 1 + 1) := congrArg (natOfWindow a 0) h
  rw [natOfLimbs_toList, e, natOfWindow_succ a 0 (0 + 1), natOfWindow_succ a (0 + 1) 0,
    natOfWindow_zero]
  simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]

/-- The arithmetic truncation: `d * (1 - br)` is `d` when there is no borrow and `0` otherwise. -/
theorem mask_toNat (d br : UInt64) (h : br.toNat ≤ 1) :
    (d * (1 - br)).toNat = if br.toNat = 0 then d.toNat else 0 := by
  have hd := Mpn.u64_toNat_lt d
  rw [UInt64.toNat_mul, Mpn.u64_toNat_sub, UInt64.toNat_one]
  by_cases h0 : br.toNat = 0
  · rw [ite_eq_left h0, show (2 ^ 64 - br.toNat + 1) % 2 ^ 64 = 1 by omega, Nat.mul_one,
      Nat.mod_eq_of_lt hd]
  · rw [ite_eq_right h0, show (2 ^ 64 - br.toNat + 1) % 2 ^ 64 = 0 by omega, Nat.mul_zero,
      Nat.zero_mod]

/-- **`add11` adds** one-limb arrays. -/
theorem natOfLimbs_add11 (a b : Array UInt64) (ha : a.size = 1) (hb : b.size = 1) :
    natOfLimbs (add11 a b).toList = natOfLimbs a.toList + natOfLimbs b.toList := by
  have h : 0 < a.size ∧ 0 < b.size := ⟨by omega, by omega⟩
  unfold add11
  rw [dite_eq_left h.1, dite_eq_left h.2]
  dsimp only
  rw [← limbAt_of_lt (show 0 < a.size by omega), ← limbAt_of_lt (show 0 < b.size by omega),
    toList_push2, natOfLimbs_cons, natOfLimbs_cons, natOfLimbs_nil, natOfLimbs_size1 a ha,
    natOfLimbs_size1 b hb]
  have hs := Mpn.addCarry_limb (limbAt a 0) (limbAt b 0) 0 (by rw [UInt64.toNat_zero]; omega)
  rw [UInt64.toNat_zero] at hs
  omega

/-- **`sub11` subtracts** one-limb arrays, truncating at `0`. -/
theorem natOfLimbs_sub11 (a b : Array UInt64) (ha : a.size = 1) (hb : b.size = 1) :
    natOfLimbs (sub11 a b).toList = natOfLimbs a.toList - natOfLimbs b.toList := by
  have h : 0 < a.size ∧ 0 < b.size := ⟨by omega, by omega⟩
  unfold sub11
  rw [dite_eq_left h.1, dite_eq_left h.2]
  dsimp only
  rw [← limbAt_of_lt (show 0 < a.size by omega), ← limbAt_of_lt (show 0 < b.size by omega),
    toList_push1, natOfLimbs_cons, natOfLimbs_nil, natOfLimbs_size1 a ha, natOfLimbs_size1 b hb]
  obtain ⟨hs, hb1⟩ := Mpn.subBorrow_limb (limbAt a 0) (limbAt b 0) 0
    (by rw [UInt64.toNat_zero]; omega)
  rw [UInt64.toNat_zero] at hs
  rw [mask_toNat _ _ hb1]
  have hdl := Mpn.u64_toNat_lt (IxMP.Word.subBorrowLo (limbAt a 0) (limbAt b 0) 0)
  split <;> omega

/-- Two-limb subtraction truncated at `0`, on words: the value of `[d0 m, d1 m]`. -/
theorem sub2_words (x0 x1 y0 y1 : UInt64) :
    (IxMP.Word.subBorrowLo x0 y0 0 *
        (1 - IxMP.Word.subBorrowOut x1 y1 (IxMP.Word.subBorrowOut x0 y0 0))).toNat +
      2 ^ 64 * ((IxMP.Word.subBorrowLo x1 y1 (IxMP.Word.subBorrowOut x0 y0 0) *
        (1 - IxMP.Word.subBorrowOut x1 y1 (IxMP.Word.subBorrowOut x0 y0 0))).toNat + 2 ^ 64 * 0) =
    (x0.toNat + 2 ^ 64 * x1.toNat) - (y0.toNat + 2 ^ 64 * y1.toNat) := by
  obtain ⟨h0, hc0⟩ := Mpn.subBorrow_limb x0 y0 0 (by rw [UInt64.toNat_zero]; omega)
  rw [UInt64.toNat_zero] at h0
  obtain ⟨h1, hc1⟩ := Mpn.subBorrow_limb x1 y1 (IxMP.Word.subBorrowOut x0 y0 0) hc0
  rw [mask_toNat _ _ hc1, mask_toNat _ _ hc1]
  have hd0 := Mpn.u64_toNat_lt (IxMP.Word.subBorrowLo x0 y0 0)
  have hd1 := Mpn.u64_toNat_lt (IxMP.Word.subBorrowLo x1 y1 (IxMP.Word.subBorrowOut x0 y0 0))
  split <;> omega

/-- **`sub22` subtracts** two-limb arrays, truncating at `0`. -/
theorem natOfLimbs_sub22 (a b : Array UInt64) (ha : a.size = 2) (hb : b.size = 2) :
    natOfLimbs (sub22 a b).toList = natOfLimbs a.toList - natOfLimbs b.toList := by
  have h : 1 < a.size ∧ 1 < b.size := ⟨by omega, by omega⟩
  unfold sub22
  rw [dite_eq_left h.1, dite_eq_left h.2]
  dsimp only
  rw [← limbAt_of_lt (show 0 < a.size by omega), ← limbAt_of_lt (show 0 < b.size by omega),
    ← limbAt_of_lt (show 1 < a.size by omega), ← limbAt_of_lt (show 1 < b.size by omega),
    toList_push2, natOfLimbs_cons, natOfLimbs_cons, natOfLimbs_nil, natOfLimbs_size2 a ha,
    natOfLimbs_size2 b hb]
  exact sub2_words _ _ _ _

/-- **`sub21` subtracts** a one-limb array from a two-limb array, truncating at `0`. -/
theorem natOfLimbs_sub21 (a b : Array UInt64) (ha : a.size = 2) (hb : b.size = 1) :
    natOfLimbs (sub21 a b).toList = natOfLimbs a.toList - natOfLimbs b.toList := by
  have h : 1 < a.size ∧ 0 < b.size := ⟨by omega, by omega⟩
  unfold sub21
  rw [dite_eq_left h.1, dite_eq_left h.2]
  dsimp only
  rw [← limbAt_of_lt (show 0 < a.size by omega), ← limbAt_of_lt (show 0 < b.size by omega),
    ← limbAt_of_lt (show 1 < a.size by omega), toList_push2, natOfLimbs_cons, natOfLimbs_cons,
    natOfLimbs_nil, natOfLimbs_size2 a ha, natOfLimbs_size1 b hb]
  have e := sub2_words (limbAt a 0) (limbAt a 1) (limbAt b 0) 0
  rw [UInt64.toNat_zero] at e
  simpa only [Nat.mul_zero, Nat.add_zero] using e

/-- **`mul11` multiplies** one-limb arrays. -/
theorem natOfLimbs_mul11 (a b : Array UInt64) (ha : a.size = 1) (hb : b.size = 1) :
    natOfLimbs (mul11 a b).toList = natOfLimbs a.toList * natOfLimbs b.toList := by
  have h : 0 < a.size ∧ 0 < b.size := ⟨by omega, by omega⟩
  unfold mul11
  rw [dite_eq_left h.1, dite_eq_left h.2]
  dsimp only
  rw [← limbAt_of_lt (show 0 < a.size by omega), ← limbAt_of_lt (show 0 < b.size by omega),
    toList_push2, natOfLimbs_cons, natOfLimbs_cons, natOfLimbs_nil, natOfLimbs_size1 a ha,
    natOfLimbs_size1 b hb]
  have hw := IxMP.Word.mulWide_spec (limbAt a 0) (limbAt b 0)
  omega

end IxMP.Natural
