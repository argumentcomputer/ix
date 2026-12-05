import IxMP.Mpn.Row
import IxMP.Mpn.Proof.Mul

/-!
# Schoolbook rows are multiply-adds (`IxMP.Mpn.Proof.Row`)

* `mulRow_spec`: `dst'[0, a.size + 1) = a * m` when `a.size < dst.size`;
* `addMulRow_spec`: `dst'[j, j + a.size + 1) = dst[j, j + a.size) + a * m` when
  `j + a.size < dst.size`;

each with the size and the frame. Under these hypotheses the rows' run-time bounds tests always
pass; the proofs are the window kernels' (`IxMP.Mpn.Proof.Mul`) with the offsets fixed.
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Spec

/-! ## `mulRow` -/

theorem mulRowLoop_step (dst a : Array UInt64) (m : UInt64) (i : Nat) (c : UInt64)
    (hin : i < a.size) (hk : i < dst.size) :
    mulRowLoop dst a m i c =
      mulRowLoop (dst.set i (IxMP.Word.mulWideLo (a[i]'hin) m + c) hk) a m (i + 1)
        (mulCarry (a[i]'hin) m c) := by
  conv => lhs; rw [mulRowLoop]
  rw [dite_eq_left hin, dite_eq_left hk]
  all_goals rfl

/-- What the loop of `mulRow` from limb `i` establishes about its result `r`. -/
def MulRowPost (dst r a : Array UInt64) (m : UInt64) (i : Nat) (c : UInt64) : Prop :=
  r.size = dst.size ∧
  (∀ k, k < i ∨ a.size < k → limbAt r k = limbAt dst k) ∧
  natOfWindow r i (a.size - i + 1) = natOfWindow a i (a.size - i) * m.toNat + c.toNat

theorem mulRowLoop_post (a : Array UInt64) (m : UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64), a.size < dst.size →
      a.size - i = k → i ≤ a.size → MulRowPost dst (mulRowLoop dst a m i c) a m i c := by
  intro k
  induction k with
  | zero =>
    intro dst i c hd hk hi
    have hni : ¬ i < a.size := by omega
    have hin : i = a.size := by omega
    rw [mulRowLoop, dite_eq_right hni, dite_eq_left hd]
    unfold MulRowPost
    refine ⟨Array.size_set .., ?_, ?_⟩
    · intro k' hk'
      exact limbAt_set_ne dst a.size c hd k' (by omega)
    · rw [hk, natOfWindow_succ, natOfWindow_zero, natOfWindow_zero, hin, limbAt_set_self]
      all_goals omega
  | succ k ih =>
    intro dst i c hd hk hi
    have hin : i < a.size := by omega
    have hdi : i < dst.size := by omega
    have hd' : a.size < (dst.set i (IxMP.Word.mulWideLo (a[i]'hin) m + c) hdi).size := by
      rw [Array.size_set]; exact hd
    have hstep := mul_limb (a[i]'hin) m c
    have ih' := ih _ (i + 1) (mulCarry (a[i]'hin) m c) hd' (by omega) hin
    rw [mulRowLoop_step dst a m i c hin hdi]
    generalize hr : mulRowLoop (dst.set i (IxMP.Word.mulWideLo (a[i]'hin) m + c) hdi) a m (i + 1)
      (mulCarry (a[i]'hin) m c) = r at ih' ⊢
    unfold MulRowPost at ih' ⊢
    obtain ⟨hsize, hframe, hval⟩ := ih'
    refine ⟨by rw [hsize, Array.size_set], ?_, ?_⟩
    · intro k' hk'
      rw [hframe k' (by omega)]
      exact limbAt_set_ne dst i _ hdi k' (by omega)
    · have hm : a.size - i = (a.size - (i + 1)) + 1 := by omega
      have hri : limbAt r i = IxMP.Word.mulWideLo (a[i]'hin) m + c := by
        rw [hframe i (by omega)]
        exact limbAt_set_self dst i _ hdi
      have hai : limbAt a i = a[i]'hin := limbAt_of_lt hin
      rw [hm, natOfWindow_succ r, natOfWindow_succ a, hri, hai, add_mul_base, hval]
      rw [Nat.mul_add]
      omega

/-- **`mulRow` is multiplication by a limb.** -/
theorem mulRow_spec (dst a : Array UInt64) (m : UInt64) (h : a.size < dst.size) :
    (mulRow dst a m).size = dst.size ∧
    (∀ k, a.size < k → limbAt (mulRow dst a m) k = limbAt dst k) ∧
    natOfWindow (mulRow dst a m) 0 (a.size + 1) = natOfWindow a 0 a.size * m.toNat := by
  have hp := mulRowLoop_post a m a.size dst 0 0 h (Nat.sub_zero _) (Nat.zero_le _)
  unfold MulRowPost at hp
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨h1, fun k hk => h2 k (Or.inr hk), ?_⟩
  rw [Nat.sub_zero, UInt64.toNat_zero, Nat.add_zero] at h3
  exact h3

/-! ## `addMulRow` -/

theorem addMulRowLoop_step (dst : Array UInt64) (j : Nat) (a : Array UInt64) (m : UInt64)
    (i : Nat) (c : UInt64) (hin : i < a.size) (hk : j + i < dst.size) :
    addMulRowLoop dst j a m i c =
      addMulRowLoop (dst.set (j + i) (IxMP.Word.mulWideLo (a[i]'hin) m + dst[j + i]'hk + c) hk) j a m
        (i + 1) (addMulCarry (a[i]'hin) m (dst[j + i]'hk) c) := by
  conv => lhs; rw [addMulRowLoop]
  rw [dite_eq_left hin, dite_eq_left hk]
  all_goals rfl

/-- What the loop of `addMulRow` from limb `i` establishes about its result `r`. -/
def AddMulRowPost (dst r : Array UInt64) (j : Nat) (a : Array UInt64) (m : UInt64) (i : Nat)
    (c : UInt64) : Prop :=
  r.size = dst.size ∧
  (∀ k, k < j + i ∨ j + a.size < k → limbAt r k = limbAt dst k) ∧
  natOfWindow r (j + i) (a.size - i + 1) =
    natOfWindow dst (j + i) (a.size - i) + natOfWindow a i (a.size - i) * m.toNat + c.toNat

theorem addMulRowLoop_post (a : Array UInt64) (j : Nat) (m : UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64), j + a.size < dst.size →
      a.size - i = k → i ≤ a.size →
      AddMulRowPost dst (addMulRowLoop dst j a m i c) j a m i c := by
  intro k
  induction k with
  | zero =>
    intro dst i c hd hk hi
    have hni : ¬ i < a.size := by omega
    have hin : i = a.size := by omega
    rw [addMulRowLoop, dite_eq_right hni, dite_eq_left hd]
    unfold AddMulRowPost
    refine ⟨Array.size_set .., ?_, ?_⟩
    · intro k' hk'
      exact limbAt_set_ne dst (j + a.size) c hd k' (by omega)
    · rw [hk, natOfWindow_succ, natOfWindow_zero, natOfWindow_zero, natOfWindow_zero, hin,
        limbAt_set_self]
      all_goals omega
  | succ k ih =>
    intro dst i c hd hk hi
    have hin : i < a.size := by omega
    have hdi : j + i < dst.size := by omega
    have hd' : j + a.size < (dst.set (j + i)
        (IxMP.Word.mulWideLo (a[i]'hin) m + dst[j + i]'hdi + c) hdi).size := by
      rw [Array.size_set]; exact hd
    have hstep := addMul_limb (a[i]'hin) m (dst[j + i]'hdi) c
    have ih' := ih _ (i + 1) (addMulCarry (a[i]'hin) m (dst[j + i]'hdi) c) hd' (by omega) hin
    rw [addMulRowLoop_step dst j a m i c hin hdi]
    generalize hr : addMulRowLoop (dst.set (j + i)
        (IxMP.Word.mulWideLo (a[i]'hin) m + dst[j + i]'hdi + c) hdi) j a m (i + 1)
      (addMulCarry (a[i]'hin) m (dst[j + i]'hdi) c) = r at ih' ⊢
    unfold AddMulRowPost at ih' ⊢
    obtain ⟨hsize, hframe, hval⟩ := ih'
    refine ⟨by rw [hsize, Array.size_set], ?_, ?_⟩
    · intro k' hk'
      rw [hframe k' (by omega)]
      exact limbAt_set_ne dst (j + i) _ hdi k' (by omega)
    · have hm : a.size - i = (a.size - (i + 1)) + 1 := by omega
      have hri : limbAt r (j + i) = IxMP.Word.mulWideLo (a[i]'hin) m + dst[j + i]'hdi + c := by
        rw [hframe (j + i) (by omega)]
        exact limbAt_set_self dst (j + i) _ hdi
      have hai : limbAt a i = a[i]'hin := limbAt_of_lt hin
      have hdx : limbAt dst (j + i) = dst[j + i]'hdi := limbAt_of_lt hdi
      rw [add_succ_eq j i, natOfWindow_set_outside dst (j + i) _ hdi (j + i + 1) (a.size - (i + 1))
        (Or.inl (by omega))] at hval
      rw [hm, natOfWindow_succ r, natOfWindow_succ dst, natOfWindow_succ a, hri, hai, hdx,
        add_mul_base, hval]
      rw [Nat.mul_add, Nat.mul_add]
      omega

/-- **`addMulRow` is a multiply-add.** -/
theorem addMulRow_spec (dst : Array UInt64) (j : Nat) (a : Array UInt64) (m : UInt64)
    (h : j + a.size < dst.size) :
    (addMulRow dst j a m).size = dst.size ∧
    (∀ k, k < j ∨ j + a.size < k → limbAt (addMulRow dst j a m) k = limbAt dst k) ∧
    natOfWindow (addMulRow dst j a m) j (a.size + 1) =
      natOfWindow dst j a.size + natOfWindow a 0 a.size * m.toNat := by
  have hp := addMulRowLoop_post a j m a.size dst 0 0 h (Nat.sub_zero _) (Nat.zero_le _)
  unfold AddMulRowPost at hp
  rw [Nat.add_zero, Nat.sub_zero, UInt64.toNat_zero, Nat.add_zero] at hp
  exact hp

end IxMP.Mpn
