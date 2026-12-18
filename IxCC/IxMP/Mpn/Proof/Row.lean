import IxMP.Mpn.Row
import IxMP.Mpn.Proof.Mul

/-!
# Schoolbook rows are multiply-adds (`IxMP.Mpn.Proof.Row`)

* `mulRow_spec`: `dst'[0, a.size + 1) = a * m` when `a.size < dst.size`;
* `addMulRow_spec`: `dst'[j, j + a.size + 1) = dst[j, j + a.size) + a * m` when
  `j + a.size < dst.size`;
* `addMul2Row_spec`: `dst'[j, j + a.size + 2) = dst[j, j + a.size) + a * (m0 + 2^64 * m1)` when
  `j + a.size + 1 < dst.size`;

each with the size and the frame. Under these hypotheses the rows' `*Fast` loops agree with the
`*Loop` fallbacks (`*_eq_loop`), and the proofs are the window kernels' (`IxMP.Mpn.Proof.Mul`) with
the offsets fixed.
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Spec

/-! ## `mulRow` -/

theorem mulRowLoop_step (dst a : Array UInt64) (m : UInt64) (i : Nat) (c : UInt64)
    (hin : i < a.size) (hk : i < dst.size) :
    mulRowLoop dst a m i c =
      mulRowLoop (dst.set i (mulLow (a[i]'hin) m c) hk) a m (i + 1)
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
    have hd' : a.size < (dst.set i (mulLow (a[i]'hin) m c) hdi).size := by
      rw [Array.size_set]; exact hd
    have hstep := mul_limb (a[i]'hin) m c
    have ih' := ih _ (i + 1) (mulCarry (a[i]'hin) m c) hd' (by omega) hin
    rw [mulRowLoop_step dst a m i c hin hdi]
    generalize hr : mulRowLoop (dst.set i (mulLow (a[i]'hin) m c) hdi) a m (i + 1)
      (mulCarry (a[i]'hin) m c) = r at ih' ⊢
    unfold MulRowPost at ih' ⊢
    obtain ⟨hsize, hframe, hval⟩ := ih'
    refine ⟨by rw [hsize, Array.size_set], ?_, ?_⟩
    · intro k' hk'
      rw [hframe k' (by omega)]
      exact limbAt_set_ne dst i _ hdi k' (by omega)
    · have hm : a.size - i = (a.size - (i + 1)) + 1 := by omega
      have hri : limbAt r i = mulLow (a[i]'hin) m c := by
        rw [hframe i (by omega)]
        exact limbAt_set_self dst i _ hdi
      have hai : limbAt a i = a[i]'hin := limbAt_of_lt hin
      rw [hm, natOfWindow_succ r, natOfWindow_succ a, hri, hai, add_mul_base, hval]
      rw [Nat.mul_add]
      omega

theorem mulRowFast_eq_loop (a : Array UInt64) (m : UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64)
      (hd : a.size < dst.size) (ha : a.size ≤ a.size),
      a.size - i = k → i ≤ a.size →
      mulRowFast dst a a.size m hd ha i c = mulRowLoop dst a m i c
  | 0, dst, i, c, hd, ha, hk, hi => by
    have hni : ¬ i < a.size := by omega
    rw [mulRowFast, hk, mulRowFastFuel, mulRowLoop, dite_eq_right hni, dite_eq_left hd]
  | k + 1, dst, i, c, hd, ha, hk, hi => by
    have hin : i < a.size := by omega
    have hdi : i < dst.size := by omega
    rw [mulRowFast, hk, mulRowFastFuel, dite_eq_left hin, mulRowLoop, dite_eq_left hin, dite_eq_left hdi]
    have hrec := mulRowFast_eq_loop a m k
      (dst.set i (IxMP.Word.addCarryLo (IxMP.Word.mulWideLo (a[i]'hin) m) c 0) hdi)
      (i + 1)
      (IxMP.Word.mulWideHi (a[i]'hin) m + IxMP.Word.addCarryOut (IxMP.Word.mulWideLo (a[i]'hin) m) c 0)
      (by rw [Array.size_set]; exact hd) ha (by omega) hin
    rw [mulRowFast, show a.size - (i + 1) = k by omega] at hrec
    exact hrec

theorem mulRow_eq_loop (dst a : Array UInt64) (m : UInt64) (h : a.size < dst.size) :
    mulRow dst a m = mulRowLoop dst a m 0 0 := by
  rw [mulRow, dite_eq_left h]
  exact mulRowFast_eq_loop a m a.size dst 0 0 h (Nat.le_refl _) (Nat.sub_zero _) (Nat.zero_le _)

/-- **`mulRow` is multiplication by a limb.** -/
theorem mulRow_spec (dst a : Array UInt64) (m : UInt64) (h : a.size < dst.size) :
    (mulRow dst a m).size = dst.size ∧
    (∀ k, a.size < k → limbAt (mulRow dst a m) k = limbAt dst k) ∧
    natOfWindow (mulRow dst a m) 0 (a.size + 1) = natOfWindow a 0 a.size * m.toNat := by
  rw [mulRow_eq_loop dst a m h]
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
      addMulRowLoop (dst.set (j + i) (addMulLow (a[i]'hin) m (dst[j + i]'hk) c) hk) j a m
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
        (addMulLow (a[i]'hin) m (dst[j + i]'hdi) c) hdi).size := by
      rw [Array.size_set]; exact hd
    have hstep := addMul_limb (a[i]'hin) m (dst[j + i]'hdi) c
    have ih' := ih _ (i + 1) (addMulCarry (a[i]'hin) m (dst[j + i]'hdi) c) hd' (by omega) hin
    rw [addMulRowLoop_step dst j a m i c hin hdi]
    generalize hr : addMulRowLoop (dst.set (j + i)
        (addMulLow (a[i]'hin) m (dst[j + i]'hdi) c) hdi) j a m (i + 1)
      (addMulCarry (a[i]'hin) m (dst[j + i]'hdi) c) = r at ih' ⊢
    unfold AddMulRowPost at ih' ⊢
    obtain ⟨hsize, hframe, hval⟩ := ih'
    refine ⟨by rw [hsize, Array.size_set], ?_, ?_⟩
    · intro k' hk'
      rw [hframe k' (by omega)]
      exact limbAt_set_ne dst (j + i) _ hdi k' (by omega)
    · have hm : a.size - i = (a.size - (i + 1)) + 1 := by omega
      have hri : limbAt r (j + i) = addMulLow (a[i]'hin) m (dst[j + i]'hdi) c := by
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

theorem addMulRowFast_eq_loop (a : Array UInt64) (j : Nat) (m : UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64)
      (hd : j + a.size < dst.size) (ha : a.size ≤ a.size),
      a.size - i = k → i ≤ a.size →
      addMulRowFast dst j a a.size m hd ha i c = addMulRowLoop dst j a m i c
  | 0, dst, i, c, hd, ha, hk, hi => by
    have hni : ¬ i < a.size := by omega
    rw [addMulRowFast, hk, addMulRowFastFuel, addMulRowLoop, dite_eq_right hni, dite_eq_left hd]
  | k + 1, dst, i, c, hd, ha, hk, hi => by
    have hin : i < a.size := by omega
    have hdi : j + i < dst.size := by omega
    rw [addMulRowFast, hk, addMulRowFastFuel, dite_eq_left hin, addMulRowLoop, dite_eq_left hin, dite_eq_left hdi]
    have hrec := addMulRowFast_eq_loop a j m k
      (dst.set (j + i) (IxMP.Word.addCarryLo (IxMP.Word.addCarryLo (IxMP.Word.mulWideLo (a[i]'hin) m) (dst[j + i]'hdi) 0) c 0) hdi)
      (i + 1)
      (IxMP.Word.mulWideHi (a[i]'hin) m + IxMP.Word.addCarryOut (IxMP.Word.mulWideLo (a[i]'hin) m) (dst[j + i]'hdi) 0 +
        IxMP.Word.addCarryOut (IxMP.Word.addCarryLo (IxMP.Word.mulWideLo (a[i]'hin) m) (dst[j + i]'hdi) 0) c 0)
      (by rw [Array.size_set]; exact hd) ha (by omega) hin
    rw [addMulRowFast, show a.size - (i + 1) = k by omega] at hrec
    exact hrec

theorem addMulRow_eq_loop (dst : Array UInt64) (j : Nat) (a : Array UInt64) (m : UInt64)
    (h : j + a.size < dst.size) :
    addMulRow dst j a m = addMulRowLoop dst j a m 0 0 := by
  rw [addMulRow, dite_eq_left h]
  exact addMulRowFast_eq_loop a j m a.size dst 0 0 h (Nat.le_refl _) (Nat.sub_zero _) (Nat.zero_le _)

/-- **`addMulRow` is a multiply-add.** -/
theorem addMulRow_spec (dst : Array UInt64) (j : Nat) (a : Array UInt64) (m : UInt64)
    (h : j + a.size < dst.size) :
    (addMulRow dst j a m).size = dst.size ∧
    (∀ k, k < j ∨ j + a.size < k → limbAt (addMulRow dst j a m) k = limbAt dst k) ∧
    natOfWindow (addMulRow dst j a m) j (a.size + 1) =
      natOfWindow dst j a.size + natOfWindow a 0 a.size * m.toNat := by
  rw [addMulRow_eq_loop dst j a m h]
  have hp := addMulRowLoop_post a j m a.size dst 0 0 h (Nat.sub_zero _) (Nat.zero_le _)
  unfold AddMulRowPost at hp
  rw [Nat.add_zero, Nat.sub_zero, UInt64.toNat_zero, Nat.add_zero] at hp
  exact hp

/-! ## `addMul2Row` -/

theorem addMul2RowLoop_step (dst : Array UInt64) (j : Nat) (a : Array UInt64) (m0 m1 : UInt64)
    (i : Nat) (c0 c1 : UInt64) (hin : i < a.size) (hk : j + i < dst.size) :
    addMul2RowLoop dst j a m0 m1 i c0 c1 =
      addMul2RowLoop (dst.set (j + i) (addMulLow (a[i]'hin) m0 (dst[j + i]'hk) c0) hk) j a m0 m1
        (i + 1) (addMulLow (a[i]'hin) m1 c1 (addMulCarry (a[i]'hin) m0 (dst[j + i]'hk) c0))
        (addMulCarry (a[i]'hin) m1 c1 (addMulCarry (a[i]'hin) m0 (dst[j + i]'hk) c0)) := by
  conv => lhs; rw [addMul2RowLoop]
  rw [dite_eq_left hin, dite_eq_left hk]
  all_goals rfl

private theorem addMul2Row_step_arith (T X m0 m1 c0 c1 R C0 C1 M W A L1 : Nat)
    (h1 : R + M * 2 ^ 64 = X * m0 + T + c0)
    (h2 : C0 + C1 * 2 ^ 64 = X * m1 + c1 + M)
    (hrec : L1 = W + A * (m0 + 2 ^ 64 * m1) + (C0 + 2 ^ 64 * C1)) :
    R + 2 ^ 64 * L1 =
      (T + 2 ^ 64 * W) + (X + 2 ^ 64 * A) * (m0 + 2 ^ 64 * m1) + (c0 + 2 ^ 64 * c1) := by
  have h1' : R + 2 ^ 64 * M = X * m0 + T + c0 := by rw [Nat.mul_comm (2 ^ 64) M]; exact h1
  have h2' : 2 ^ 64 * C0 + 2 ^ 64 * (2 ^ 64 * C1) =
      2 ^ 64 * (X * m1) + 2 ^ 64 * c1 + 2 ^ 64 * M := by
    have h := congrArg (2 ^ 64 * ·) h2
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm C1 (2 ^ 64)] at h
    exact h
  rw [hrec, Nat.mul_add (2 ^ 64) (W + _), Nat.mul_add (2 ^ 64) W, Nat.mul_add (2 ^ 64) C0, Nat.add_mul X, Nat.mul_add X,
    Nat.mul_assoc (2 ^ 64) A, Nat.mul_left_comm X (2 ^ 64) m1]
  omega

/-- What the loop of `addMul2Row` from limb `i` establishes about its result `r`. -/
def AddMul2RowPost (dst r : Array UInt64) (j : Nat) (a : Array UInt64) (m0 m1 : UInt64) (i : Nat)
    (c0 c1 : UInt64) : Prop :=
  r.size = dst.size ∧
  (∀ k, k < j + i ∨ j + a.size + 1 < k → limbAt r k = limbAt dst k) ∧
  natOfWindow r (j + i) (a.size - i + 2) =
    natOfWindow dst (j + i) (a.size - i) +
      natOfWindow a i (a.size - i) * (m0.toNat + 2 ^ 64 * m1.toNat) +
      (c0.toNat + 2 ^ 64 * c1.toNat)

theorem addMul2RowLoop_post (a : Array UInt64) (j : Nat) (m0 m1 : UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c0 c1 : UInt64), j + a.size + 1 < dst.size →
      a.size - i = k → i ≤ a.size →
      AddMul2RowPost dst (addMul2RowLoop dst j a m0 m1 i c0 c1) j a m0 m1 i c0 c1 := by
  intro k
  induction k with
  | zero =>
    intro dst i c0 c1 hd hk hi
    have hni : ¬ i < a.size := by omega
    have hin : i = a.size := by omega
    have hd0 : j + a.size < dst.size := by omega
    rw [addMul2RowLoop, dite_eq_right hni, dite_eq_left hd]
    unfold AddMul2RowPost
    have hs0 : (dst.set (j + a.size) c0 hd0).size = dst.size := Array.size_set ..
    refine ⟨by rw [Array.size_set, hs0], ?_, ?_⟩
    · intro k' hk'
      rw [limbAt_set_ne _ (j + a.size + 1) c1 _ k' (by omega),
        limbAt_set_ne dst (j + a.size) c0 hd0 k' (by omega)]
    · rw [hk, hin, natOfWindow_succ, natOfWindow_succ, natOfWindow_zero, natOfWindow_zero,
        natOfWindow_zero, limbAt_set_ne _ (j + a.size + 1) c1 _ (j + a.size) (by omega),
        limbAt_set_self dst (j + a.size) c0 hd0,
        limbAt_set_self (dst.set (j + a.size) c0 hd0) (j + a.size + 1) c1 _]
      all_goals omega
  | succ k ih =>
    intro dst i c0 c1 hd hk hi
    have hin : i < a.size := by omega
    have hdi : j + i < dst.size := by omega
    have hd' : j + a.size + 1 < (dst.set (j + i)
        (addMulLow (a[i]'hin) m0 (dst[j + i]'hdi) c0) hdi).size := by
      rw [Array.size_set]; exact hd
    have hstep1 := addMul_limb (a[i]'hin) m0 (dst[j + i]'hdi) c0
    have hstep2 := addMul_limb (a[i]'hin) m1 c1 (addMulCarry (a[i]'hin) m0 (dst[j + i]'hdi) c0)
    have ih' := ih _ (i + 1)
      (addMulLow (a[i]'hin) m1 c1 (addMulCarry (a[i]'hin) m0 (dst[j + i]'hdi) c0))
      (addMulCarry (a[i]'hin) m1 c1 (addMulCarry (a[i]'hin) m0 (dst[j + i]'hdi) c0))
      hd' (by omega) hin
    rw [addMul2RowLoop_step dst j a m0 m1 i c0 c1 hin hdi]
    generalize hr : addMul2RowLoop (dst.set (j + i)
        (addMulLow (a[i]'hin) m0 (dst[j + i]'hdi) c0) hdi) j a m0 m1 (i + 1)
      (addMulLow (a[i]'hin) m1 c1 (addMulCarry (a[i]'hin) m0 (dst[j + i]'hdi) c0))
      (addMulCarry (a[i]'hin) m1 c1 (addMulCarry (a[i]'hin) m0 (dst[j + i]'hdi) c0)) = r
      at ih' ⊢
    unfold AddMul2RowPost at ih' ⊢
    obtain ⟨hsize, hframe, hval⟩ := ih'
    refine ⟨by rw [hsize, Array.size_set], ?_, ?_⟩
    · intro k' hk'
      rw [hframe k' (by omega)]
      exact limbAt_set_ne dst (j + i) _ hdi k' (by omega)
    · have hm : a.size - i = (a.size - (i + 1)) + 1 := by omega
      have hm2 : a.size - i + 2 = (a.size - (i + 1) + 2) + 1 := by omega
      have hri : limbAt r (j + i) = addMulLow (a[i]'hin) m0 (dst[j + i]'hdi) c0 := by
        rw [hframe (j + i) (by omega)]
        exact limbAt_set_self dst (j + i) _ hdi
      have hai : limbAt a i = a[i]'hin := limbAt_of_lt hin
      have hdx : limbAt dst (j + i) = dst[j + i]'hdi := limbAt_of_lt hdi
      rw [add_succ_eq j i, natOfWindow_set_outside dst (j + i) _ hdi (j + i + 1) (a.size - (i + 1))
        (Or.inl (by omega))] at hval
      rw [hm2, natOfWindow_succ r, hm, natOfWindow_succ dst, natOfWindow_succ a, hri, hai, hdx]
      exact addMul2Row_step_arith _ _ _ _ _ _ _ _ _ _ _ _ _ hstep1 hstep2 hval

theorem addMul2RowFast_eq_loop (a : Array UInt64) (j : Nat) (m0 m1 : UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c0 c1 : UInt64)
      (hd : j + a.size + 1 < dst.size) (ha : a.size ≤ a.size),
      a.size - i = k → i ≤ a.size →
      addMul2RowFast dst j a a.size m0 m1 hd ha i c0 c1 = addMul2RowLoop dst j a m0 m1 i c0 c1
  | 0, dst, i, c0, c1, hd, ha, hk, hi => by
    have hni : ¬ i < a.size := by omega
    rw [addMul2RowFast, hk, addMul2RowFastFuel, addMul2RowLoop, dite_eq_right hni, dite_eq_left hd]
  | k + 1, dst, i, c0, c1, hd, ha, hk, hi => by
    have hin : i < a.size := by omega
    have hdi : j + i < dst.size := by omega
    rw [addMul2RowFast, hk, addMul2RowFastFuel, dite_eq_left hin, addMul2RowLoop, dite_eq_left hin, dite_eq_left hdi]
    rw [show k = a.size - (i + 1) by omega]
    exact addMul2RowFast_eq_loop a j m0 m1 k _ (i + 1) _ _ (by rw [Array.size_set]; exact hd) ha
      (by omega) hin

theorem addMul2Row_eq_loop (dst : Array UInt64) (j : Nat) (a : Array UInt64) (m0 m1 : UInt64)
    (h : j + a.size + 1 < dst.size) :
    addMul2Row dst j a m0 m1 = addMul2RowLoop dst j a m0 m1 0 0 0 := by
  rw [addMul2Row, dite_eq_left h]
  exact addMul2RowFast_eq_loop a j m0 m1 a.size dst 0 0 0 h (Nat.le_refl _) (Nat.sub_zero _)
    (Nat.zero_le _)

/-- **`addMul2Row` is a two-limb multiply-add.** -/
theorem addMul2Row_spec (dst : Array UInt64) (j : Nat) (a : Array UInt64) (m0 m1 : UInt64)
    (h : j + a.size + 1 < dst.size) :
    (addMul2Row dst j a m0 m1).size = dst.size ∧
    (∀ k, k < j ∨ j + a.size + 1 < k → limbAt (addMul2Row dst j a m0 m1) k = limbAt dst k) ∧
    natOfWindow (addMul2Row dst j a m0 m1) j (a.size + 2) =
      natOfWindow dst j a.size + natOfWindow a 0 a.size * (m0.toNat + 2 ^ 64 * m1.toNat) := by
  rw [addMul2Row_eq_loop dst j a m0 m1 h]
  have hp := addMul2RowLoop_post a j m0 m1 a.size dst 0 0 0 h (Nat.sub_zero _) (Nat.zero_le _)
  unfold AddMul2RowPost at hp
  rw [Nat.add_zero, Nat.sub_zero, UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero, Nat.add_zero] at hp
  exact hp

end IxMP.Mpn
