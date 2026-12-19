import IxMP.Nat.DivLimb
import IxMP.Mpn.Proof.Div
import IxMP.Mpn.Proof.Shift
import IxMP.Spec.Check
import IxMP.Nat.Proof.Bits

/-!
# Division by a limb is Lean's `/` and `%` (`IxMP.Nat.Proof.DivLimb`)

`divLimb_modLimb`: `IxMP.Spec.DivModOk x.toNat d.toNat (divLimb x d).toNat (modLimb x d).toNat`, for
every `x` and every limb `d` (including `0`); hence `toNat_divLimb` and `toNat_modLimb`.
-/

set_option autoImplicit false

namespace IxMP.Natural

open IxMP.Spec

theorem natOfLimbs_pop (a : Array UInt64) :
    natOfLimbs a.pop.toList = natOfWindow a 0 (a.size - 1) := by
  rw [natOfLimbs_toList, Array.size_pop]
  apply natOfWindow_congr
  intro j hj
  rw [Nat.zero_add]
  exact limbAt_pop a j hj

/-- Undoing the normalization: from `Q (D P) + ρ = A P` and `ρ < D P`, `Q D + ρ / P = A` and
`ρ / P < D`. -/
theorem toList_push_empty (n : Nat) (w : UInt64) :
    ((Array.emptyWithCapacity n : Array UInt64).push w).toList = [w] := rfl

theorem div_scaled (Q D P ρ A : Nat) (hP : 0 < P) (h : Q * (D * P) + ρ = A * P) (hr : ρ < D * P) :
    Q * D + ρ / P = A ∧ ρ / P < D := by
  rw [← Nat.mul_assoc] at h
  have hQD : Q * D ≤ A := Nat.le_of_mul_le_mul_right (by omega) hP
  have hρ : ρ = (A - Q * D) * P := by rw [Nat.sub_mul]; omega
  rw [hρ, Nat.mul_div_cancel _ hP]
  refine ⟨by omega, ?_⟩
  rw [hρ] at hr
  exact Nat.lt_of_mul_lt_mul_right hr

theorem divLimbCore_spec (a : Array UInt64) (d : UInt64) (hd : d ≠ 0) :
    (divLimbCore a d).size = a.size + 2 ∧
    natOfWindow (divLimbCore a d) 0 (a.size + 1) * (d.toNat * 2 ^ (IxMP.Word.clz d).toNat) +
      (limbAt (divLimbCore a d) (a.size + 1)).toNat =
      natOfWindow a 0 a.size * 2 ^ (IxMP.Word.clz d).toNat ∧
    (limbAt (divLimbCore a d) (a.size + 1)).toNat < d.toNat * 2 ^ (IxMP.Word.clz d).toNat ∧
    (IxMP.Word.clz d).toNat < 64 := by
  have hD : d.toNat ≠ 0 := fun h => hd (UInt64.toNat_inj.mp (h.trans UInt64.toNat_zero.symm))
  have hs : (IxMP.Word.clz d).toNat = 63 - Nat.log2 d.toNat := by
    rw [IxMP.Word.clz_toNat, ite_eq_right hD]
  have hL : Nat.log2 d.toNat < 64 := (Nat.log2_lt hD).mpr (UInt64.toNat_lt d)
  have h1 := Nat.log2_self_le hD
  have h2 := Nat.lt_log2_self (n := d.toNat)
  generalize Nat.log2 d.toNat = L at hs hL h1 h2
  have hs64 : (IxMP.Word.clz d).toNat < 64 := by omega
  have hlo : 2 ^ 63 ≤ d.toNat * 2 ^ (63 - L) := by
    have := Nat.mul_le_mul_right (2 ^ (63 - L)) h1
    rwa [← Nat.pow_add, show L + (63 - L) = 63 by omega] at this
  have hhi : d.toNat * 2 ^ (63 - L) < 2 ^ 64 := by
    have := Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by decide) : 0 < 2 ^ (63 - L))
    rwa [← Nat.pow_add, show L + 1 + (63 - L) = 64 by omega] at this
  have hdn : (d <<< IxMP.Word.clz d).toNat = d.toNat * 2 ^ (63 - L) := by
    rw [IxMP.Word.toNat_shl _ _ hs64, hs, Nat.mod_eq_of_lt hhi]
  obtain ⟨hsz1, hv1⟩ := Mpn.lshiftPush_spec a (IxMP.Word.clz d) hs64
  rw [hs] at hv1
  unfold divLimbCore
  dsimp only
  generalize Mpn.lshiftPush a (IxMP.Word.clz d) = sh at hsz1 hv1 ⊢
  have harr : natOfWindow (sh.push (d <<< IxMP.Word.clz d)) 0 (a.size + 1) =
      natOfWindow sh 0 (a.size + 1) :=
    natOfWindow_congr (fun j hj => by
      rw [limbAt_push, ite_eq_right (show ¬ (0 + j = sh.size) by omega)])
  obtain ⟨hs2, -, hq, hr⟩ := Mpn.divRem1N_spec (sh.push (d <<< IxMP.Word.clz d)) sh.size
    (d <<< IxMP.Word.clz d) (by rw [hdn]; exact hlo) (by rw [Array.size_push]; omega)
  simp only [Array.size_push, Nat.add_sub_cancel, hsz1] at hs2 hq hr
  rw [harr, hv1, hdn] at hq
  rw [hdn] at hr
  rw [hs, hsz1]
  exact ⟨by omega, hq, hr, by omega⟩

/-- **Division by a limb is Lean's division with remainder**, the divisor `0` included. -/
theorem divLimb_modLimb (x : Natural) (d : UInt64) :
    DivModOk x.toNat d.toNat (divLimb x d).toNat (modLimb x d).toNat := by
  by_cases hd : d = 0
  · unfold divLimb modLimb
    rw [ite_eq_left hd, ite_eq_left hd]
    left
    exact ⟨by rw [hd]; rfl, by
      rw [toNat_ofLimbs, toList_appendFrom _ _ _ _ rfl,
        List.drop_of_length_le (by rw [Array.length_toList]; omega), List.append_nil]
      rfl, rfl⟩
  · right
    obtain ⟨hsz, hv, hr, hs64⟩ := divLimbCore_spec x.limbs d hd
    have hD : 0 < d.toNat := by
      have : d.toNat ≠ 0 := fun h => hd (UInt64.toNat_inj.mp (h.trans UInt64.toNat_zero.symm))
      omega
    have hP : 0 < 2 ^ (IxMP.Word.clz d).toNat := Nat.pow_pos (by decide)
    unfold divLimb modLimb
    rw [ite_eq_right hd, ite_eq_right hd]
    dsimp only
    rw [dite_eq_left (show 0 < (divLimbCore x.limbs d).size by omega)]
    have hw : ((divLimbCore x.limbs d)[(divLimbCore x.limbs d).size - 1]'(by omega)) =
        limbAt (divLimbCore x.limbs d) (x.limbs.size + 1) := by
      rw [← limbAt_of_lt (show (divLimbCore x.limbs d).size - 1 < (divLimbCore x.limbs d).size by omega),
        hsz, show x.limbs.size + 2 - 1 = x.limbs.size + 1 by omega]
    rw [hw, toNat_ofLimbs, toNat_ofLimbs, natOfLimbs_pop, hsz,
      toList_push_empty,
      natOfLimbs_cons, natOfLimbs_nil, Nat.mul_zero, Nat.add_zero, IxMP.Word.toNat_shr _ _ hs64,
      show x.limbs.size + 2 - 1 = x.limbs.size + 1 by omega]
    have hA : x.toNat = natOfWindow x.limbs 0 x.limbs.size := natOfLimbs_toList x.limbs
    rw [hA]
    obtain ⟨e1, e2⟩ := div_scaled _ _ _ _ _ hP hv hr
    exact ⟨hD, e1, e2⟩

theorem toNat_divLimb (x : Natural) (d : UInt64) : (divLimb x d).toNat = x.toNat / d.toNat :=
  (divModOk_iff.mp (divLimb_modLimb x d)).1

theorem toNat_modLimb (x : Natural) (d : UInt64) : (modLimb x d).toNat = x.toNat % d.toNat :=
  (divModOk_iff.mp (divLimb_modLimb x d)).2

end IxMP.Natural
