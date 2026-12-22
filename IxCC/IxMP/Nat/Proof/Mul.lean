import IxMP.Nat.Mul
import IxMP.Nat.Proof.Small
import IxMP.Mpn.Proof.Row

/-!
# Schoolbook multiplication of naturals is multiplication (`IxMP.Nat.Proof.Mul`)

`natOfLimbs_mulLimbs` (any arrays; `Natural.toNat_mul` is in `IxMP.Nat.Proof.MulFast`).
Single-limb `b` uses `Mpn.mul1Push_spec`; multi-limb `b` runs row 0 via `mulRow` followed by
`mulRows_spec` (4 rows `addMul4Row`, then 2 rows `addMul2Row`, then 1 row `addMulRow`).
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

private theorem mulRowsFuel_eq (a b : Array UInt64) : ∀ (f1 f2 : Nat) (acc : Array UInt64) (j : Nat),
    b.size - j ≤ f1 → b.size - j ≤ f2 →
    mulRowsFuel a b acc j f1 = mulRowsFuel a b acc j f2
  | 0, 0, _, _, _, _ => rfl
  | 0, _ + 1, acc, j, h1, _ => by
    rw [mulRowsFuel, mulRowsFuel, dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega)]
  | _ + 1, 0, acc, j, _, h2 => by
    rw [mulRowsFuel, mulRowsFuel, dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega)]
  | f1 + 1, f2 + 1, acc, j, h1, h2 => by
    rw [mulRowsFuel, mulRowsFuel]
    by_cases hj3 : j + 3 < b.size
    · rw [dite_eq_left hj3, dite_eq_left hj3]
      exact mulRowsFuel_eq a b f1 f2 _ (j + 4) (by omega) (by omega)
    · rw [dite_eq_right hj3, dite_eq_right hj3]
      by_cases hj1 : j + 1 < b.size
      · rw [dite_eq_left hj1, dite_eq_left hj1]
        exact mulRowsFuel_eq a b f1 f2 _ (j + 2) (by omega) (by omega)
      · rw [dite_eq_right hj1, dite_eq_right hj1]

theorem mulRows_unfold (a b acc : Array UInt64) (j : Nat) :
    mulRows a b acc j =
      if hj3 : j + 3 < b.size then
        mulRows a b (Mpn.addMul4Row acc j a (b[j]'(by omega)) (b[j + 1]'(by omega))
          (b[j + 2]'(by omega)) (b[j + 3]'hj3)) (j + 4)
      else if hj1 : j + 1 < b.size then
        mulRows a b (Mpn.addMul2Row acc j a (b[j]'(by omega)) (b[j + 1]'hj1)) (j + 2)
      else if hj : j < b.size then Mpn.addMulRow acc j a (b[j]'hj)
      else acc := by
  unfold mulRows
  rw [mulRowsFuel_eq a b (b.size - j) (b.size - j + 1) acc j (Nat.le_refl _) (by omega), mulRowsFuel]
  by_cases hj3 : j + 3 < b.size
  · rw [dite_eq_left hj3, dite_eq_left hj3]
    exact mulRowsFuel_eq a b (b.size - j) (b.size - (j + 4)) _ (j + 4) (by omega) (Nat.le_refl _)
  · rw [dite_eq_right hj3, dite_eq_right hj3]
    by_cases hj1 : j + 1 < b.size
    · rw [dite_eq_left hj1, dite_eq_left hj1]
      exact mulRowsFuel_eq a b (b.size - j) (b.size - (j + 2)) _ (j + 2) (by omega) (Nat.le_refl _)
    · rw [dite_eq_right hj1, dite_eq_right hj1]

theorem mulRows_post (a b : Array UInt64) :
    ∀ (K k : Nat) (acc : Array UInt64) (j : Nat), k < K → b.size - j = k → j ≤ b.size →
      acc.size = a.size + b.size →
      natOfWindow acc 0 (a.size + j) = natOfWindow a 0 a.size * natOfWindow b 0 j →
      (mulRows a b acc j).size = a.size + b.size ∧
      natOfWindow (mulRows a b acc j) 0 (a.size + b.size) =
        natOfWindow a 0 a.size * natOfWindow b 0 b.size := by
  intro K
  induction K with
  | zero => intro k _ _ hK; exact absurd hK (Nat.not_lt_zero _)
  | succ K ih =>
    intro k acc j hK hk hj hs hv
    by_cases hj3 : j + 3 < b.size
    · have hj0 : j < b.size := by omega
      have hj1 : j + 1 < b.size := by omega
      have hj2 : j + 2 < b.size := by omega
      have h : j + a.size + 3 < acc.size := by omega
      rw [mulRows_unfold, dite_eq_left hj3]
      obtain ⟨hsize, hframe, hval⟩ :=
        Mpn.addMul4Row_spec acc j a (b[j]'hj0) (b[j + 1]'hj1) (b[j + 2]'hj2) (b[j + 3]'hj3) h
      apply ih (b.size - (j + 4)) _ (j + 4) (by omega) rfl (by omega) (by rw [hsize]; exact hs)
      generalize Mpn.addMul4Row acc j a (b[j]'hj0) (b[j + 1]'hj1) (b[j + 2]'hj2) (b[j + 3]'hj3) = acc'
        at hsize hframe hval ⊢
      have hlow : natOfWindow acc' 0 j = natOfWindow acc 0 j :=
        natOfWindow_congr (fun i hi => hframe (0 + i) (Or.inl (by omega)))
      have hacc := natOfWindow_add acc 0 j a.size
      rw [Nat.zero_add, Nat.add_comm j a.size] at hacc
      rw [hacc] at hv
      have hb4 : natOfWindow b 0 (j + 4) =
          natOfWindow b 0 j + (2 ^ 64) ^ j *
            ((b[j]'hj0).toNat + 2 ^ 64 * ((b[j + 1]'hj1).toNat +
              2 ^ 64 * ((b[j + 2]'hj2).toNat + 2 ^ 64 * (b[j + 3]'hj3).toNat))) := by
        have s1 := natOfWindow_succ_high b 0 j
        have s2 := natOfWindow_succ_high b 0 (j + 1)
        have s3 := natOfWindow_succ_high b 0 (j + 2)
        have s4 := natOfWindow_succ_high b 0 (j + 3)
        rw [Nat.zero_add, limbAt_of_lt hj0] at s1
        rw [Nat.zero_add, limbAt_of_lt hj1] at s2
        rw [Nat.zero_add, limbAt_of_lt hj2] at s3
        rw [Nat.zero_add, limbAt_of_lt hj3] at s4
        rw [show j + 4 = (j + 3) + 1 by omega, s4, s3, s2, s1]
        have hp1 : (2 ^ 64) ^ (j + 1) = (2 ^ 64) ^ j * 2 ^ 64 := Nat.pow_succ _ _
        have hp2 : (2 ^ 64) ^ (j + 2) = (2 ^ 64) ^ j * 2 ^ 64 * 2 ^ 64 := by rw [Nat.pow_succ, hp1]
        have hp3 : (2 ^ 64) ^ (j + 3) = (2 ^ 64) ^ j * 2 ^ 64 * 2 ^ 64 * 2 ^ 64 := by rw [Nat.pow_succ, hp2]
        rw [hp3, hp2, hp1]
        generalize (2 ^ 64) ^ j = P
        simp only [Nat.mul_add]
        have a1 : P * 2 ^ 64 * (b[j + 1]'hj1).toNat = P * (2 ^ 64 * (b[j + 1]'hj1).toNat) := Nat.mul_assoc _ _ _
        have a2 : P * 2 ^ 64 * 2 ^ 64 * (b[j + 2]'hj2).toNat = P * (2 ^ 64 * (2 ^ 64 * (b[j + 2]'hj2).toNat)) := by
          rw [Nat.mul_assoc, Nat.mul_assoc]
        have a3 : P * 2 ^ 64 * 2 ^ 64 * 2 ^ 64 * (b[j + 3]'hj3).toNat =
            P * (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * (b[j + 3]'hj3).toNat))) := by
          rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
        omega
      rw [show a.size + (j + 4) = j + (a.size + 4) by omega,
          natOfWindow_add acc' 0 j (a.size + 4), Nat.zero_add, hval, hlow, hb4]
      simp only [Nat.mul_add]
      have e : natOfWindow a 0 a.size * ((2 ^ 64) ^ j *
          ((b[j]'hj0).toNat + 2 ^ 64 * ((b[j + 1]'hj1).toNat +
            2 ^ 64 * ((b[j + 2]'hj2).toNat + 2 ^ 64 * (b[j + 3]'hj3).toNat)))) =
          (2 ^ 64) ^ j * (natOfWindow a 0 a.size *
            ((b[j]'hj0).toNat + 2 ^ 64 * ((b[j + 1]'hj1).toNat +
              2 ^ 64 * ((b[j + 2]'hj2).toNat + 2 ^ 64 * (b[j + 3]'hj3).toNat)))) := by ac_rfl
      simp only [Nat.mul_add] at e
      omega
    · by_cases hj1 : j + 1 < b.size
      · have hj0 : j < b.size := by omega
        have h : j + a.size + 1 < acc.size := by omega
        rw [mulRows_unfold, dite_eq_right hj3, dite_eq_left hj1]
        obtain ⟨hsize, hframe, hval⟩ := Mpn.addMul2Row_spec acc j a (b[j]'hj0) (b[j + 1]'hj1) h
        apply ih (b.size - (j + 2)) _ (j + 2) (by omega) rfl (by omega) (by rw [hsize]; exact hs)
        generalize Mpn.addMul2Row acc j a (b[j]'hj0) (b[j + 1]'hj1) = acc' at hsize hframe hval ⊢
        have hlow : natOfWindow acc' 0 j = natOfWindow acc 0 j :=
          natOfWindow_congr (fun i hi => hframe (0 + i) (Or.inl (by omega)))
        have hacc := natOfWindow_add acc 0 j a.size
        rw [Nat.zero_add, Nat.add_comm j a.size] at hacc
        rw [hacc] at hv
        have hb1 : natOfWindow b 0 (j + 1) = natOfWindow b 0 j + (2 ^ 64) ^ j * (b[j]'hj0).toNat := by
          rw [natOfWindow_succ_high, Nat.zero_add, limbAt_of_lt hj0]
        have hb2 : natOfWindow b 0 (j + 2) =
            natOfWindow b 0 j + (2 ^ 64) ^ j * ((b[j]'hj0).toNat + 2 ^ 64 * (b[j + 1]'hj1).toNat) := by
          rw [show j + 2 = (j + 1) + 1 by omega, natOfWindow_succ_high, Nat.zero_add,
            limbAt_of_lt hj1, hb1, Nat.pow_succ (2 ^ 64) j, Nat.mul_add ((2 ^ 64) ^ j),
            Nat.mul_assoc ((2 ^ 64) ^ j) (2 ^ 64)]
          omega
        have e1 : a.size + (j + 2) = j + (a.size + 2) := by omega
        rw [e1, natOfWindow_add acc' 0 j (a.size + 2), Nat.zero_add, hval, hlow, hb2,
          Nat.mul_add ((2 ^ 64) ^ j), Nat.mul_left_comm ((2 ^ 64) ^ j) (natOfWindow a 0 a.size),
          Nat.mul_add (natOfWindow a 0 a.size) (natOfWindow b 0 j)]
        omega
      · by_cases hjb : j < b.size
        · have h : j + a.size < acc.size := by omega
          have heq : j + 1 = b.size := by omega
          rw [mulRows_unfold, dite_eq_right hj3, dite_eq_right hj1, dite_eq_left hjb]
          obtain ⟨hsize, hframe, hval⟩ := Mpn.addMulRow_spec acc j a (b[j]'hjb) h
          generalize Mpn.addMulRow acc j a (b[j]'hjb) = acc' at hsize hframe hval ⊢
          refine ⟨by rw [hsize]; exact hs, ?_⟩
          have hlow : natOfWindow acc' 0 j = natOfWindow acc 0 j :=
            natOfWindow_congr (fun i hi => hframe (0 + i) (Or.inl (by omega)))
          have hacc := natOfWindow_add acc 0 j a.size
          rw [Nat.zero_add, Nat.add_comm j a.size] at hacc
          rw [hacc] at hv
          have hb : natOfWindow b 0 b.size = natOfWindow b 0 j + (2 ^ 64) ^ j * (b[j]'hjb).toNat := by
            rw [← heq, natOfWindow_succ_high, Nat.zero_add, limbAt_of_lt hjb]
          have e1 : a.size + b.size = j + (a.size + 1) := by omega
          rw [e1, natOfWindow_add acc' 0 j (a.size + 1), Nat.zero_add, hval, hlow, hb, Nat.mul_add,
            Nat.mul_left_comm ((2 ^ 64) ^ j) (natOfWindow a 0 a.size),
            Nat.mul_add (natOfWindow a 0 a.size) (natOfWindow b 0 j)]
          omega
        · have hjn : j = b.size := by omega
          rw [mulRows_unfold, dite_eq_right hj3, dite_eq_right hj1, dite_eq_right hjb]
          rw [hjn] at hv
          exact ⟨hs, hv⟩

/-- **The row invariant of the schoolbook product.** -/
theorem mulRows_spec (a b : Array UInt64) :
    ∀ (k : Nat) (acc : Array UInt64) (j : Nat), b.size - j = k → j ≤ b.size →
      acc.size = a.size + b.size →
      natOfWindow acc 0 (a.size + j) = natOfWindow a 0 a.size * natOfWindow b 0 j →
      (mulRows a b acc j).size = a.size + b.size ∧
      natOfWindow (mulRows a b acc j) 0 (a.size + b.size) =
        natOfWindow a 0 a.size * natOfWindow b 0 b.size :=
  fun k acc j hk hj hs hv => mulRows_post a b (k + 1) k acc j (Nat.lt_succ_self _) hk hj hs hv

theorem natOfLimbs_of_size_zero (b : Array UInt64) (h : b.size = 0) : natOfLimbs b.toList = 0 := by
  rw [natOfLimbs_toList, h, natOfWindow_zero]

/-- **`mulLimbs` multiplies**, for any limb arrays. -/
theorem natOfLimbs_mulLimbs (a b : Array UInt64) :
    natOfLimbs (mulLimbs a b).toList = natOfLimbs a.toList * natOfLimbs b.toList := by
  unfold mulLimbs
  by_cases hb0 : b.size = 0
  · rw [dite_eq_left hb0, natOfLimbs_of_size_zero b hb0, Nat.mul_zero,
        natOfLimbs_of_size_zero (Array.emptyWithCapacity 0) rfl]
  · rw [dite_eq_right hb0]
    by_cases hb1 : b.size = 1
    · rw [dite_eq_left hb1]
      dsimp only
      have hbpos : 0 < b.size := by omega
      have hbv : natOfLimbs b.toList = (b[0]'hbpos).toNat := by
        rw [natOfLimbs_toList, hb1, natOfWindow_succ, natOfWindow_zero, limbAt_of_lt hbpos]
        all_goals omega
      rw [hbv]
      by_cases hm0 : (b[0]'hbpos) = 0
      · rw [ite_eq_left hm0, hm0, UInt64.toNat_zero, Nat.mul_zero,
            natOfLimbs_of_size_zero (Array.emptyWithCapacity 0) rfl]
      · rw [ite_eq_right hm0]
        by_cases hm1 : (b[0]'hbpos) = 1
        · rw [ite_eq_left hm1, hm1, UInt64.toNat_one, Nat.mul_one]
        · rw [ite_eq_right hm1]
          exact (Mpn.mul1Push_spec a (b[0]'hbpos)).2
    · rw [dite_eq_right hb1]
      have hb : 0 < b.size := by omega
      have hsz : (initAcc a b).size = a.size + b.size := by
        unfold initAcc
        rw [size_appendFrom b b.size _ 0 (Nat.sub_zero _),
            size_appendFrom a a.size _ 0 (Nat.sub_zero _)]
        show 0 + (a.size - 0) + (b.size - 0) = a.size + b.size
        omega
      have h : a.size < (initAcc a b).size := by omega
      obtain ⟨hs1, -, hv1⟩ := Mpn.mulRow_spec (initAcc a b) a (b[0]'hb) h
      have hb1v : natOfWindow b 0 1 = (b[0]'hb).toNat := by
        rw [natOfWindow_succ, natOfWindow_zero, limbAt_of_lt hb]
        all_goals omega
      obtain ⟨hs2, hv2⟩ := mulRows_spec a b (b.size - 1)
        (Mpn.mulRow (initAcc a b) a (b[0]'hb)) 1 rfl hb
        (by rw [hs1, hsz]) (by rw [hb1v]; exact hv1)
      rw [natOfLimbs_toList a, natOfLimbs_toList b, natOfLimbs_toList, hs2, hv2]

end IxMP.Natural
