import IxMP.Nat.Mul
import IxMP.Nat.Proof.Small
import IxMP.Mpn.Proof.Row

/-!
# Schoolbook multiplication of naturals is multiplication (`IxMP.Nat.Proof.Mul`)

`natOfLimbs_mulLimbs` (any arrays) and `Natural.toNat_mul` (no side condition). The row invariant
(`mulRows_spec`): after rows `0 ..< j`, the low `a.size + j` limbs of the accumulator hold
`a * b[0, j)`; a row adds `a * b[j]` at offset `j` and writes its carry limb above (whatever the
accumulator held there).
-/

set_option autoImplicit false

namespace IxMP.Natural

open IxMP.Spec

theorem size_appendFrom (b : Array UInt64) : ∀ (k : Nat) (acc : Array UInt64) (i : Nat),
    b.size - i = k → (appendFrom acc b i).size = acc.size + (b.size - i) := by
  intro k
  induction k with
  | zero =>
    intro acc i hk
    rw [appendFrom, dite_eq_right (show ¬ i < b.size by omega)]
    omega
  | succ k ih =>
    intro acc i hk
    have hi : i < b.size := by omega
    rw [appendFrom, dite_eq_left hi, ih _ (i + 1) (by omega), Array.size_push]
    omega

/-- **The row invariant of the schoolbook product.** -/
theorem mulRows_spec (a b : Array UInt64) :
    ∀ (k : Nat) (acc : Array UInt64) (j : Nat), b.size - j = k → j ≤ b.size →
      acc.size = a.size + b.size →
      natOfWindow acc 0 (a.size + j) = natOfWindow a 0 a.size * natOfWindow b 0 j →
      (mulRows a b acc j).size = a.size + b.size ∧
      natOfWindow (mulRows a b acc j) 0 (a.size + b.size) =
        natOfWindow a 0 a.size * natOfWindow b 0 b.size := by
  intro k
  induction k with
  | zero =>
    intro acc j hk hj hs hv
    have hjn : j = b.size := by omega
    rw [mulRows, dite_eq_right (show ¬ j < b.size by omega)]
    rw [hjn] at hv
    exact ⟨hs, hv⟩
  | succ k ih =>
    intro acc j hk hj hs hv
    have hjb : j < b.size := by omega
    have h : j + a.size < acc.size := by omega
    rw [mulRows, dite_eq_left hjb]
    obtain ⟨hsize, hframe, hval⟩ := Mpn.addMulRow_spec acc j a (b[j]'hjb) h
    apply ih (Mpn.addMulRow acc j a (b[j]'hjb)) (j + 1) (by omega) hjb (by rw [hsize]; exact hs)
    generalize Mpn.addMulRow acc j a (b[j]'hjb) = acc' at hsize hframe hval ⊢
    have hlow : natOfWindow acc' 0 j = natOfWindow acc 0 j :=
      natOfWindow_congr (fun i hi => hframe (0 + i) (Or.inl (by omega)))
    have hacc := natOfWindow_add acc 0 j a.size
    rw [Nat.zero_add, Nat.add_comm j a.size] at hacc
    rw [hacc] at hv
    have hb : natOfWindow b 0 (j + 1) = natOfWindow b 0 j + (2 ^ 64) ^ j * (b[j]'hjb).toNat := by
      rw [natOfWindow_succ_high, Nat.zero_add, limbAt_of_lt hjb]
    have e1 : a.size + (j + 1) = j + (a.size + 1) := by omega
    rw [e1, natOfWindow_add acc' 0 j (a.size + 1), Nat.zero_add, hval, hlow, hb, Nat.mul_add,
      Nat.mul_add, Nat.mul_left_comm ((2 ^ 64) ^ j) (natOfWindow a 0 a.size)]
    omega

theorem natOfLimbs_of_size_zero (b : Array UInt64) (h : b.size = 0) : natOfLimbs b.toList = 0 := by
  rw [natOfLimbs_toList, h, natOfWindow_zero]

/-- **`mulLimbs` multiplies**, for any limb arrays. -/
theorem natOfLimbs_mulLimbs (a b : Array UInt64) :
    natOfLimbs (mulLimbs a b).toList = natOfLimbs a.toList * natOfLimbs b.toList := by
  unfold mulLimbs
  by_cases hb : 0 < b.size
  · rw [dite_eq_left hb]
    have hsz : (initAcc a b).size = a.size + b.size := by
      unfold initAcc
      rw [size_appendFrom b b.size _ 0 (Nat.sub_zero _), size_appendFrom a a.size _ 0 (Nat.sub_zero _)]
      show 0 + (a.size - 0) + (b.size - 0) = a.size + b.size
      omega
    have h : a.size < (initAcc a b).size := by omega
    obtain ⟨hs1, -, hv1⟩ := Mpn.mulRow_spec (initAcc a b) a (b[0]'hb) h
    have hb1 : natOfWindow b 0 1 = (b[0]'hb).toNat := by
      rw [natOfWindow_succ, natOfWindow_zero, limbAt_of_lt hb]
      all_goals omega
    obtain ⟨hs2, hv2⟩ := mulRows_spec a b (b.size - 1)
      (Mpn.mulRow (initAcc a b) a (b[0]'hb)) 1 rfl hb
      (by rw [hs1, hsz]) (by rw [hb1]; exact hv1)
    rw [natOfLimbs_toList a, natOfLimbs_toList b, natOfLimbs_toList, hs2, hv2]
  · rw [dite_eq_right hb, natOfLimbs_of_size_zero b (by omega), Nat.mul_zero,
      natOfLimbs_of_size_zero (#[] : Array UInt64) rfl]

/-- **`mul` is multiplication.** -/
theorem toNat_mul (x y : Natural) : (mul x y).toNat = x.toNat * y.toNat := by
  unfold mul
  split
  · rename_i h
    rw [toNat_ofLimbs, natOfLimbs_mul11 x.limbs y.limbs h.1 h.2]
    all_goals rfl
  split
  · rw [toNat_ofLimbs, natOfLimbs_mulLimbs]
    all_goals rfl
  · rw [toNat_ofLimbs, natOfLimbs_mulLimbs, Nat.mul_comm]
    all_goals rfl

theorem toNat_hMul (x y : Natural) : (x * y).toNat = x.toNat * y.toNat := toNat_mul x y

end IxMP.Natural
