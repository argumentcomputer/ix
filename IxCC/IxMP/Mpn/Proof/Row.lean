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

theorem addCarryLo_zero_eq_add (a k : UInt64) (hk : k.toNat ≤ 1) :
    IxMP.Word.addCarryLo a 0 k = a + k := by
  apply UInt64.toNat_inj.mp
  have h1 := IxMP.Word.addCarryLo_toNat a 0 k
  have hco : carryOf k.toNat = k.toNat := by
    unfold carryOf
    by_cases hz : k.toNat = 0
    · rw [hz, ite_eq_left rfl]
    · rw [ite_eq_right hz]; omega
  rw [h1, UInt64.toNat_zero, Nat.add_zero, hco, UInt64.toNat_add]

theorem mulWideHi_add_carry_lt (x m k : UInt64) (hk : k.toNat ≤ 1) :
    (IxMP.Word.mulWideHi x m).toNat + k.toNat < 2 ^ 64 := by
  have hw := IxMP.Word.mulWide_spec x m
  have hx := UInt64.toNat_lt x
  have hm := UInt64.toNat_lt m
  have hprod : x.toNat * m.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (Nat.le_pred_of_lt hx) (Nat.le_pred_of_lt hm)
  have hmax : (2 ^ 64 - 1) * (2 ^ 64 - 1) < (2 ^ 64 - 1) * 2 ^ 64 :=
    Nat.mul_lt_mul_of_pos_left (by decide) (by decide)
  have hhi : (IxMP.Word.mulWideHi x m).toNat * 2 ^ 64 ≤ x.toNat * m.toNat := by
    rw [← hw]; exact Nat.le_add_left _ _
  have hlt : (IxMP.Word.mulWideHi x m).toNat < 2 ^ 64 - 1 :=
    Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_trans hhi hprod) hmax)
  omega

theorem addCarryLo_add_carry (a b k : UInt64) (hk : k.toNat ≤ 1)
    (hno : b.toNat + k.toNat < 2 ^ 64) :
    IxMP.Word.addCarryLo a b k = IxMP.Word.addCarryLo a (b + k) 0 := by
  apply UInt64.toNat_inj.mp
  have hco : carryOf k.toNat = k.toNat := by
    unfold carryOf
    by_cases hz : k.toNat = 0
    · rw [hz, ite_eq_left rfl]
    · rw [ite_eq_right hz]; omega
  have hco0 : carryOf (0 : UInt64).toNat = 0 := by decide
  rw [IxMP.Word.addCarryLo_toNat, IxMP.Word.addCarryLo_toNat, hco, hco0, Nat.add_zero,
    UInt64.toNat_add, Nat.mod_eq_of_lt hno, Nat.add_assoc]

theorem addCarryOut_add_carry (a b k : UInt64) (hk : k.toNat ≤ 1)
    (hno : b.toNat + k.toNat < 2 ^ 64) :
    IxMP.Word.addCarryOut a b k = IxMP.Word.addCarryOut a (b + k) 0 := by
  apply UInt64.toNat_inj.mp
  have hco : carryOf k.toNat = k.toNat := by
    unfold carryOf
    by_cases hz : k.toNat = 0
    · rw [hz, ite_eq_left rfl]
    · rw [ite_eq_right hz]; omega
  have hco0 : carryOf (0 : UInt64).toNat = 0 := by decide
  rw [IxMP.Word.addCarryOut_toNat, IxMP.Word.addCarryOut_toNat, hco, hco0, Nat.add_zero,
    UInt64.toNat_add, Nat.mod_eq_of_lt hno, Nat.add_assoc]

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
    dsimp only
    rw [addCarryLo_zero_eq_add _ _ (IxMP.Word.addCarryOut_le_one ..)]
    have hrec := mulRowFast_eq_loop a m k
      (dst.set i (IxMP.Word.addCarryLo (IxMP.Word.mulWideLo (a[i]'hin) m) c 0) hdi)
      (i + 1)
      (IxMP.Word.mulWideHi (a[i]'hin) m + IxMP.Word.addCarryOut (IxMP.Word.mulWideLo (a[i]'hin) m) c 0)
      (by rw [Array.size_set]; exact hd) ha (by omega) hin
    rw [mulRowFast, show a.size - (i + 1) = k by omega] at hrec
    exact hrec

private theorem rowp_u32_add1 {x : UInt32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1).toNat = x.toNat + 1 := by
  change (x.toNat + 1) % 2 ^ 32 = x.toNat + 1; exact Nat.mod_eq_of_lt h

private theorem rowp_u32_add2 {x : UInt32} (h : x.toNat + 2 < 2 ^ 32) :
    (x + 2).toNat = x.toNat + 2 := by
  change (x.toNat + 2) % 2 ^ 32 = x.toNat + 2; exact Nat.mod_eq_of_lt h

private theorem rowp_u32_add3 {x : UInt32} (h : x.toNat + 3 < 2 ^ 32) :
    (x + 3).toNat = x.toNat + 3 := by
  change (x.toNat + 3) % 2 ^ 32 = x.toNat + 3; exact Nat.mod_eq_of_lt h

private theorem rowp_u32_ofNat {n : Nat} (h : n < 2 ^ 32) :
    (UInt32.ofNat n).toNat = n := by
  change n % 2 ^ 32 = n; exact Nat.mod_eq_of_lt h

private theorem mulRowFastU32_eq_loop (a : Array UInt64) (m : UInt64) :
    ∀ (rem : Nat) (dst : Array UInt64) (i : UInt32) (c : UInt64)
      (hd : i.toNat + rem < dst.size) (ha : i.toNat + rem ≤ a.size)
      (h32 : i.toNat + rem < 2 ^ 32),
      a.size - i.toNat = rem →
      mulRowFastU32 dst a i m c rem hd ha h32 = mulRowLoop dst a m i.toNat c
  | 0, dst, i, c, hd, ha, _, hrem => by
    have hni : ¬ i.toNat < a.size := by omega
    have hiEq : i.toNat = a.size := by omega
    have hda : a.size < dst.size := by omega
    rw [mulRowFastU32, mulRowLoop, dite_eq_right hni, dite_eq_left hda]
    simp only [hiEq]
  | rem' + 1, dst, i, c, hd, ha, h32, hrem => by
    have hin : i.toNat < a.size := by omega
    have hdi : i.toNat < dst.size := by omega
    rw [mulRowFastU32, mulRowLoop, dite_eq_left hin, dite_eq_left hdi]
    dsimp only
    rw [addCarryLo_zero_eq_add _ _ (IxMP.Word.addCarryOut_le_one ..)]
    refine (mulRowFastU32_eq_loop a m rem' _ (i + 1) _
      (by rw [Array.size_set, rowp_u32_add1 (by omega)]; omega)
      (by rw [rowp_u32_add1 (by omega)]; omega)
      (by rw [rowp_u32_add1 (by omega)]; omega)
      (by rw [rowp_u32_add1 (by omega)]; omega)).trans ?_
    rw [rowp_u32_add1 (by omega)]

theorem mulRow_eq_loop (dst a : Array UInt64) (m : UInt64) (h : a.size < dst.size) :
    mulRow dst a m = mulRowLoop dst a m 0 0 := by
  rw [mulRow, dite_eq_left h]
  by_cases h32 : a.size < 2 ^ 32
  · rw [dite_eq_left h32]
    exact mulRowFastU32_eq_loop a m (UInt32.ofNat a.size).toNat dst 0 0
      (by rw [rowp_u32_ofNat h32]; simpa using h)
      (by rw [rowp_u32_ofNat h32]; simp)
      (by rw [rowp_u32_ofNat h32]; simpa using h32)
      (by rw [rowp_u32_ofNat h32]; simp)
  · rw [dite_eq_right h32]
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
    dsimp only
    rw [addCarryLo_zero_eq_add _ _ (IxMP.Word.addCarryOut_le_one ..),
      addCarryLo_zero_eq_add _ _ (IxMP.Word.addCarryOut_le_one ..)]
    have hrec := addMulRowFast_eq_loop a j m k
      (dst.set (j + i) (IxMP.Word.addCarryLo (IxMP.Word.addCarryLo (IxMP.Word.mulWideLo (a[i]'hin) m) (dst[j + i]'hdi) 0) c 0) hdi)
      (i + 1)
      (IxMP.Word.mulWideHi (a[i]'hin) m + IxMP.Word.addCarryOut (IxMP.Word.mulWideLo (a[i]'hin) m) (dst[j + i]'hdi) 0 +
        IxMP.Word.addCarryOut (IxMP.Word.addCarryLo (IxMP.Word.mulWideLo (a[i]'hin) m) (dst[j + i]'hdi) 0) c 0)
      (by rw [Array.size_set]; exact hd) ha (by omega) hin
    rw [addMulRowFast, show a.size - (i + 1) = k by omega] at hrec
    exact hrec

private theorem addMulRowFastU32_eq_loop (a : Array UInt64) (j0 : Nat) (m : UInt64) :
    ∀ (rem : Nat) (dst : Array UInt64) (j i : UInt32) (c : UInt64)
      (hd : j.toNat + rem < dst.size) (ha : i.toNat + rem ≤ a.size)
      (hj32 : j.toNat + rem < 2 ^ 32) (hi32 : i.toNat + rem < 2 ^ 32),
      j.toNat = j0 + i.toNat → a.size - i.toNat = rem →
      addMulRowFastU32 dst a j i m c rem hd ha hj32 hi32 = addMulRowLoop dst j0 a m i.toNat c
  | 0, dst, j, i, c, hd, ha, _, _, hjEq, hrem => by
    have hni : ¬ i.toNat < a.size := by omega
    have hjEnd : j.toNat = j0 + a.size := by omega
    have hda : j0 + a.size < dst.size := by omega
    rw [addMulRowFastU32, addMulRowLoop, dite_eq_right hni, dite_eq_left hda]
    simp only [hjEnd]
  | rem' + 1, dst, j, i, c, hd, ha, hj32, hi32, hjEq, hrem => by
    have hin : i.toNat < a.size := by omega
    have hdi : j.toNat < dst.size := by omega
    have hdi0 : j0 + i.toNat < dst.size := by omega
    rw [addMulRowFastU32, addMulRowLoop, dite_eq_left hin, dite_eq_left hdi0]
    dsimp only
    rw [addCarryLo_zero_eq_add _ _ (IxMP.Word.addCarryOut_le_one ..),
      addCarryLo_zero_eq_add _ _ (IxMP.Word.addCarryOut_le_one ..)]
    refine (addMulRowFastU32_eq_loop a j0 m rem' _ (j + 1) (i + 1) _
      (by rw [Array.size_set, rowp_u32_add1 (by omega)]; omega)
      (by rw [rowp_u32_add1 (by omega)]; omega)
      (by rw [rowp_u32_add1 (by omega)]; omega)
      (by rw [rowp_u32_add1 (by omega)]; omega)
      (by rw [rowp_u32_add1 (by omega), rowp_u32_add1 (by omega)]; omega)
      (by rw [rowp_u32_add1 (by omega)]; omega)).trans ?_
    simp only [rowp_u32_add1 (by omega : i.toNat + 1 < 2 ^ 32), hjEq]

theorem addMulRow_eq_loop (dst : Array UInt64) (j : Nat) (a : Array UInt64) (m : UInt64)
    (h : j + a.size < dst.size) :
    addMulRow dst j a m = addMulRowLoop dst j a m 0 0 := by
  rw [addMulRow, dite_eq_left h]
  by_cases h32 : j + a.size < 2 ^ 32
  · rw [dite_eq_left h32]
    exact addMulRowFastU32_eq_loop a j m (UInt32.ofNat a.size).toNat dst (UInt32.ofNat j) 0 0
      (by rw [rowp_u32_ofNat (by omega), rowp_u32_ofNat (by omega)]; exact h)
      (by rw [rowp_u32_ofNat (by omega)]; simp)
      (by rw [rowp_u32_ofNat (by omega), rowp_u32_ofNat (by omega)]; exact h32)
      (by rw [rowp_u32_ofNat (by omega)]; change 0 + a.size < 2 ^ 32; omega)
      (by rw [rowp_u32_ofNat (by omega)]; simp)
      (by rw [rowp_u32_ofNat (by omega)]; simp)
  · rw [dite_eq_right h32]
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
    dsimp only
    rw [addCarryLo_zero_eq_add _ _ (IxMP.Word.addCarryOut_le_one ..),
      addCarryLo_zero_eq_add _ _ (IxMP.Word.addCarryOut_le_one ..),
      addCarryLo_zero_eq_add _ _ (IxMP.Word.addCarryOut_le_one ..),
      addCarryLo_zero_eq_add _ _ (IxMP.Word.addCarryOut_le_one ..)]
    rw [show k = a.size - (i + 1) by omega]
    exact addMul2RowFast_eq_loop a j m0 m1 k _ (i + 1) _ _ (by rw [Array.size_set]; exact hd) ha
      (by omega) hin

private theorem addMul2RowFastU32_eq_loop (a : Array UInt64) (j0 : Nat) (m0 m1 : UInt64) :
    ∀ (rem : Nat) (dst : Array UInt64) (j i : UInt32) (c0 c1 : UInt64)
      (hd : j.toNat + rem + 1 < dst.size) (ha : i.toNat + rem ≤ a.size)
      (hj32 : j.toNat + rem + 1 < 2 ^ 32) (hi32 : i.toNat + rem < 2 ^ 32),
      j.toNat = j0 + i.toNat → a.size - i.toNat = rem →
      addMul2RowFastU32 dst a j i m0 m1 c0 c1 rem hd ha hj32 hi32 =
        addMul2RowLoop dst j0 a m0 m1 i.toNat c0 c1
  | 0, dst, j, i, c0, c1, hd, ha, hj32, _, hjEq, hrem => by
    have hni : ¬ i.toNat < a.size := by omega
    have hjEnd : j.toNat = j0 + a.size := by omega
    have hda : j0 + a.size + 1 < dst.size := by omega
    rw [addMul2RowFastU32, addMul2RowLoop, dite_eq_right hni, dite_eq_left hda]
    simp only [rowp_u32_add1 (by omega : j.toNat + 1 < 2 ^ 32), hjEnd]
  | rem' + 1, dst, j, i, c0, c1, hd, ha, hj32, hi32, hjEq, hrem => by
    have hin : i.toNat < a.size := by omega
    have hdi : j.toNat < dst.size := by omega
    have hdi0 : j0 + i.toNat < dst.size := by omega
    rw [addMul2RowFastU32, addMul2RowLoop, dite_eq_left hin, dite_eq_left hdi0]
    dsimp only
    rw [addCarryLo_zero_eq_add _ _ (IxMP.Word.addCarryOut_le_one ..),
      addCarryLo_zero_eq_add _ _ (IxMP.Word.addCarryOut_le_one ..),
      addCarryLo_zero_eq_add _ _ (IxMP.Word.addCarryOut_le_one ..),
      addCarryLo_zero_eq_add _ _ (IxMP.Word.addCarryOut_le_one ..)]
    refine (addMul2RowFastU32_eq_loop a j0 m0 m1 rem' _ (j + 1) (i + 1) _ _
      (by rw [Array.size_set, rowp_u32_add1 (by omega)]; omega)
      (by rw [rowp_u32_add1 (by omega)]; omega)
      (by rw [rowp_u32_add1 (by omega)]; omega)
      (by rw [rowp_u32_add1 (by omega)]; omega)
      (by rw [rowp_u32_add1 (by omega), rowp_u32_add1 (by omega)]; omega)
      (by rw [rowp_u32_add1 (by omega)]; omega)).trans ?_
    simp only [rowp_u32_add1 (by omega : i.toNat + 1 < 2 ^ 32), hjEq]

theorem addMul2Row_eq_loop (dst : Array UInt64) (j : Nat) (a : Array UInt64) (m0 m1 : UInt64)
    (h : j + a.size + 1 < dst.size) :
    addMul2Row dst j a m0 m1 = addMul2RowLoop dst j a m0 m1 0 0 0 := by
  rw [addMul2Row, dite_eq_left h]
  by_cases h32 : j + a.size + 1 < 2 ^ 32
  · rw [dite_eq_left h32]
    exact addMul2RowFastU32_eq_loop a j m0 m1 (UInt32.ofNat a.size).toNat dst (UInt32.ofNat j) 0 0 0
      (by rw [rowp_u32_ofNat (by omega), rowp_u32_ofNat (by omega)]; exact h)
      (by rw [rowp_u32_ofNat (by omega)]; simp)
      (by rw [rowp_u32_ofNat (by omega), rowp_u32_ofNat (by omega)]; exact h32)
      (by rw [rowp_u32_ofNat (by omega)]; change 0 + a.size < 2 ^ 32; omega)
      (by rw [rowp_u32_ofNat (by omega)]; simp)
      (by rw [rowp_u32_ofNat (by omega)]; simp)
  · rw [dite_eq_right h32]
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

/-! ## `mul1Push` and `mulLimbInPlace` proofs -/

theorem mul1PushFastFuel_eq_loop (a : Array UInt64) (m : UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64) (ha : a.size ≤ a.size),
      a.size - i = k → i ≤ a.size →
      mul1PushFastFuel dst a a.size m ha i c k = mul1PushLoop dst a m i c
  | 0, dst, i, c, ha, hk, _ => by
    rw [mul1PushFastFuel, mul1PushLoop, dite_eq_right (by omega : ¬ i < a.size)]
  | k + 1, dst, i, c, ha, hk, _ => by
    have hin : i < a.size := by omega
    rw [mul1PushFastFuel, dite_eq_left hin, mul1PushLoop, dite_eq_left hin]
    exact mul1PushFastFuel_eq_loop a m k _ (i + 1) _ ha (by omega) hin

private theorem natOfWindow_pad (w : Array UInt64) (n : Nat) (h : w.size ≤ n) :
    natOfWindow w 0 n = natOfWindow w 0 w.size := by
  induction n with
  | zero => rw [show w.size = 0 by omega]
  | succ n ih =>
    by_cases he : w.size ≤ n
    · rw [natOfWindow_succ_high, Nat.zero_add, limbAt_of_le he, UInt64.toNat_zero,
        Nat.mul_zero, Nat.add_zero, ih he]
    · rw [show w.size = n + 1 by omega]

theorem mul1PushLoop_spec (a : Array UInt64) (m : UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64),
      a.size - i = k → i ≤ a.size →
      (mul1PushLoop dst a m i c).size ≤ dst.size + (a.size - i) + 1 ∧
      (∀ j, j < dst.size → limbAt (mul1PushLoop dst a m i c) j = limbAt dst j) ∧
      natOfWindow (mul1PushLoop dst a m i c) dst.size (a.size - i + 1) =
        natOfWindow a i (a.size - i) * m.toNat + c.toNat := by
  intro k
  induction k with
  | zero =>
    intro dst i c hk _
    have hni : ¬ i < a.size := by omega
    rw [mul1PushLoop, dite_eq_right hni, hk]
    by_cases hc : c = 0
    · rw [ite_eq_left hc, hc, UInt64.toNat_zero, Nat.add_zero]
      refine ⟨by omega, fun _ _ => rfl, ?_⟩
      rw [natOfWindow_succ, natOfWindow_zero, natOfWindow_zero, limbAt_of_le (Nat.le_refl _),
        UInt64.toNat_zero]
      omega
    · rw [ite_eq_right hc]
      refine ⟨by rw [Array.size_push]; omega,
        fun j hj => by rw [limbAt_push, ite_eq_right (by omega)], ?_⟩
      rw [natOfWindow_succ, natOfWindow_zero, natOfWindow_zero, limbAt_push, ite_eq_left rfl]
      omega
  | succ k ih =>
    intro dst i c hk _
    have hin : i < a.size := by omega
    have hstep := mul_limb (a[i]'hin) m c
    rw [mul1PushLoop, dite_eq_left hin]; dsimp only
    have hrec := ih (dst.push (mulLow (a[i]'hin) m c)) (i + 1) (mulCarry (a[i]'hin) m c)
      (by omega) hin
    change (mul1PushLoop (dst.push (mulLow (a[i]'hin) m c)) a m (i + 1) (mulCarry (a[i]'hin) m c)).size ≤ dst.size + (a.size - i) + 1 ∧
      (∀ j, j < dst.size → limbAt (mul1PushLoop (dst.push (mulLow (a[i]'hin) m c)) a m (i + 1) (mulCarry (a[i]'hin) m c)) j = limbAt dst j) ∧
      natOfWindow (mul1PushLoop (dst.push (mulLow (a[i]'hin) m c)) a m (i + 1) (mulCarry (a[i]'hin) m c)) dst.size (a.size - i + 1) = natOfWindow a i (a.size - i) * m.toNat + c.toNat
    generalize hr : mul1PushLoop (dst.push (mulLow (a[i]'hin) m c)) a m (i + 1)
      (mulCarry (a[i]'hin) m c) = r at hrec ⊢
    obtain ⟨hsz, hfr, hv⟩ := hrec
    rw [Array.size_push] at hsz hfr hv
    refine ⟨by omega, ?_, ?_⟩
    · intro j hj
      rw [hfr j (by omega), limbAt_push, ite_eq_right (by omega)]
    · have hm : a.size - i = (a.size - (i + 1)) + 1 := by omega
      have hrd : limbAt r dst.size = mulLow (a[i]'hin) m c := by
        rw [hfr dst.size (by omega), limbAt_push, ite_eq_left rfl]
      have hai : limbAt a i = a[i]'hin := limbAt_of_lt hin
      rw [hm, natOfWindow_succ r, natOfWindow_succ a, hrd, hai, add_mul_base, hv, Nat.mul_add]
      omega

theorem mul1PushFast_eq_loop (a : Array UInt64) (m : UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64) (ha : a.size ≤ a.size),
      a.size - i = k → i ≤ a.size →
      mul1PushFast dst a a.size m ha i c = mul1PushLoop dst a m i c
  | 0, dst, i, c, ha, hk, _ => by
    rw [mul1PushFast, mul1PushLoop, dite_eq_right (by omega : ¬ i < a.size),
      dite_eq_right (by omega : ¬ i < a.size)]
  | k + 1, dst, i, c, ha, hk, _ => by
    have hin : i < a.size := by omega
    rw [mul1PushFast, dite_eq_left hin, mul1PushLoop, dite_eq_left hin]
    exact mul1PushFast_eq_loop a m k _ (i + 1) _ ha (by omega) hin

theorem mul1PushFast4_eq_loop (a : Array UInt64) (m : UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64) (ha : a.size ≤ a.size),
      a.size - i ≤ k → i ≤ a.size →
      mul1PushFast4 dst a a.size m ha i c = mul1PushLoop dst a m i c
  | 0, dst, i, c, ha, hk, hi => by
    have h4 : ¬ i + 3 < a.size := by omega
    rw [mul1PushFast4, dite_eq_right h4]
    exact mul1PushFast_eq_loop a m (a.size - i) dst i c ha rfl hi
  | k + 1, dst, i, c, ha, hk, hi => by
    by_cases h4 : i + 3 < a.size
    · rw [mul1PushFast4, dite_eq_left h4]
      dsimp only
      conv => rhs; rw [mul1PushLoop, dite_eq_left (by omega : i < a.size)]
      dsimp only
      conv => rhs; rw [mul1PushLoop, dite_eq_left (by omega : i + 1 < a.size)]
      dsimp only
      conv => rhs; rw [mul1PushLoop, dite_eq_left (by omega : i + 2 < a.size)]
      dsimp only
      conv => rhs; rw [mul1PushLoop, dite_eq_left (by omega : i + 3 < a.size)]
      dsimp only
      have hk0 := IxMP.Word.addCarryOut_le_one (IxMP.Word.mulWideLo (a[i]'(by omega)) m) c 0
      have hno0 := mulWideHi_add_carry_lt (a[i]'(by omega)) m _ hk0
      rw [addCarryLo_add_carry _ _ _ hk0 hno0, addCarryOut_add_carry _ _ _ hk0 hno0]
      have hk1 := IxMP.Word.addCarryOut_le_one (IxMP.Word.mulWideLo (a[i + 1]'(by omega)) m)
        (IxMP.Word.mulWideHi (a[i]'(by omega)) m + IxMP.Word.addCarryOut (IxMP.Word.mulWideLo (a[i]'(by omega)) m) c 0) 0
      have hno1 := mulWideHi_add_carry_lt (a[i + 1]'(by omega)) m _ hk1
      rw [addCarryLo_add_carry _ _ _ hk1 hno1, addCarryOut_add_carry _ _ _ hk1 hno1]
      have hk2 := IxMP.Word.addCarryOut_le_one (IxMP.Word.mulWideLo (a[i + 2]'(by omega)) m)
        (IxMP.Word.mulWideHi (a[i + 1]'(by omega)) m + IxMP.Word.addCarryOut (IxMP.Word.mulWideLo (a[i + 1]'(by omega)) m)
          (IxMP.Word.mulWideHi (a[i]'(by omega)) m + IxMP.Word.addCarryOut (IxMP.Word.mulWideLo (a[i]'(by omega)) m) c 0) 0) 0
      have hno2 := mulWideHi_add_carry_lt (a[i + 2]'(by omega)) m _ hk2
      rw [addCarryLo_add_carry _ _ _ hk2 hno2, addCarryOut_add_carry _ _ _ hk2 hno2]
      rw [addCarryLo_zero_eq_add _ _ (IxMP.Word.addCarryOut_le_one ..)]
      exact mul1PushFast4_eq_loop a m k _ (i + 4) _ ha (by omega) (by omega)
    · rw [mul1PushFast4, dite_eq_right h4]
      exact mul1PushFast_eq_loop a m (a.size - i) dst i c ha rfl hi

/-- **`mul1Push` multiplies a limb array by one limb in a single pass.** -/
theorem mul1Push_spec (a : Array UInt64) (m : UInt64) :
    (mul1Push a m).size ≤ a.size + 1 ∧
    natOfLimbs (mul1Push a m).toList = natOfLimbs a.toList * m.toNat := by
  unfold mul1Push
  by_cases hm : m = 0
  · rw [ite_eq_left hm, hm, UInt64.toNat_zero, Nat.mul_zero]
    exact ⟨by show 0 ≤ a.size + 1; omega, by rw [natOfLimbs_toList]; show natOfWindow (Array.emptyWithCapacity 0) 0 0 = 0; exact natOfWindow_zero _ _⟩
  · rw [ite_eq_right hm, mul1PushFast4_eq_loop a m a.size _ 0 0 (Nat.le_refl _) (by omega) (Nat.zero_le _)]
    obtain ⟨hsz, _, hv⟩ := mul1PushLoop_spec a m a.size (Array.emptyWithCapacity (a.size + 1)) 0 0
      (Nat.sub_zero _) (Nat.zero_le _)
    have he0 : (Array.emptyWithCapacity (a.size + 1) : Array UInt64).size = 0 := rfl
    rw [he0, Nat.sub_zero] at hsz hv
    rw [UInt64.toNat_zero, Nat.add_zero] at hv
    refine ⟨by omega, ?_⟩
    rw [natOfLimbs_toList, natOfLimbs_toList]
    have hpad := natOfWindow_pad (mul1PushLoop (Array.emptyWithCapacity (a.size + 1)) a m 0 0)
      (a.size + 1) (by omega)
    rw [← hpad, hv, Nat.add_zero]

theorem mulLimbInPlaceLoop_spec :
    ∀ (k : Nat) (dst : Array UInt64) (m : UInt64) (i : Nat) (c : UInt64),
      dst.size - i = k → i ≤ dst.size →
      (mulLimbInPlaceLoop dst m i c).size ≤ dst.size + 1 ∧
      (∀ j, j < i → limbAt (mulLimbInPlaceLoop dst m i c) j = limbAt dst j) ∧
      natOfWindow (mulLimbInPlaceLoop dst m i c) i (dst.size - i + 1) =
        natOfWindow dst i (dst.size - i) * m.toNat + c.toNat := by
  intro k
  induction k with
  | zero =>
    intro dst m i c hk _
    have hni : ¬ i < dst.size := by omega
    rw [mulLimbInPlaceLoop, dite_eq_right hni, hk]
    by_cases hc : c = 0
    · rw [ite_eq_left hc, hc, UInt64.toNat_zero, Nat.add_zero]
      refine ⟨by omega, fun _ _ => rfl, ?_⟩
      rw [natOfWindow_succ, natOfWindow_zero, natOfWindow_zero,
        limbAt_of_le (by omega : dst.size ≤ i), UInt64.toNat_zero]
      omega
    · rw [ite_eq_right hc]
      refine ⟨by rw [Array.size_push]; omega,
        fun j hj => by rw [limbAt_push, ite_eq_right (by omega)], ?_⟩
      rw [natOfWindow_succ, natOfWindow_zero, natOfWindow_zero,
        show i = dst.size by omega, limbAt_push, ite_eq_left rfl]
      omega
  | succ k ih =>
    intro dst m i c hk _
    have hin : i < dst.size := by omega
    have hstep := mul_limb (dst[i]'hin) m c
    rw [mulLimbInPlaceLoop, dite_eq_left hin]; dsimp only
    have hsz1 : (dst.set i (mulLow (dst[i]'hin) m c) hin).size = dst.size := Array.size_set ..
    change (mulLimbInPlaceLoop (dst.set i (mulLow (dst[i]'hin) m c) hin) m (i + 1) (mulCarry (dst[i]'hin) m c)).size ≤ dst.size + 1 ∧
      (∀ j, j < i → limbAt (mulLimbInPlaceLoop (dst.set i (mulLow (dst[i]'hin) m c) hin) m (i + 1) (mulCarry (dst[i]'hin) m c)) j = limbAt dst j) ∧
      natOfWindow (mulLimbInPlaceLoop (dst.set i (mulLow (dst[i]'hin) m c) hin) m (i + 1) (mulCarry (dst[i]'hin) m c)) i (dst.size - i + 1) = natOfWindow dst i (dst.size - i) * m.toNat + c.toNat
    have hrec := ih (dst.set i (mulLow (dst[i]'hin) m c) hin) m (i + 1) (mulCarry (dst[i]'hin) m c)
      (by rw [hsz1]; omega) (by rw [hsz1]; omega)
    rw [hsz1] at hrec
    generalize hr : mulLimbInPlaceLoop (dst.set i (mulLow (dst[i]'hin) m c) hin) m (i + 1)
      (mulCarry (dst[i]'hin) m c) = r at hrec ⊢
    obtain ⟨hsz, hfr, hv⟩ := hrec
    refine ⟨hsz, ?_, ?_⟩
    · intro j hj
      rw [hfr j (by omega), limbAt_set_ne dst i _ hin j (by omega)]
    · have hm : dst.size - i = (dst.size - (i + 1)) + 1 := by omega
      have hrd : limbAt r i = mulLow (dst[i]'hin) m c := by
        rw [hfr i (by omega), limbAt_set_self dst i _ hin]
      have hdi : limbAt dst i = dst[i]'hin := limbAt_of_lt hin
      rw [natOfWindow_set_outside dst i _ hin (i + 1) (dst.size - (i + 1)) (Or.inl (by omega))] at hv
      rw [hm, natOfWindow_succ r, natOfWindow_succ dst, hrd, hdi, add_mul_base, hv, Nat.mul_add]
      omega

/-- **`mulLimbInPlace` multiplies `dst` by one limb in place.** -/
theorem mulLimbInPlace_spec (dst : Array UInt64) (m : UInt64) :
    (mulLimbInPlace dst m).size ≤ dst.size + 1 ∧
    natOfLimbs (mulLimbInPlace dst m).toList = natOfLimbs dst.toList * m.toNat := by
  unfold mulLimbInPlace
  by_cases hm : m = 0
  · rw [ite_eq_left hm, hm, UInt64.toNat_zero, Nat.mul_zero]
    exact ⟨by show 0 ≤ dst.size + 1; omega, by rw [natOfLimbs_toList]; show natOfWindow (Array.emptyWithCapacity 0) 0 0 = 0; exact natOfWindow_zero _ _⟩
  · rw [ite_eq_right hm]
    obtain ⟨hsz, _, hv⟩ := mulLimbInPlaceLoop_spec dst.size dst m 0 0 (Nat.sub_zero _) (Nat.zero_le _)
    rw [Nat.sub_zero, UInt64.toNat_zero, Nat.add_zero] at hv
    refine ⟨hsz, ?_⟩
    rw [natOfLimbs_toList, natOfLimbs_toList]
    have hpad := natOfWindow_pad (mulLimbInPlaceLoop dst m 0 0) (dst.size + 1) hsz
    rw [← hpad, hv, Nat.add_zero]

/-! ## `addMul4Row` -/

theorem addMul4RowLoop_step (dst : Array UInt64) (j : Nat) (a : Array UInt64) (m0 m1 m2 m3 : UInt64)
    (i : Nat) (c0 c1 c2 c3 : UInt64) (hin : i < a.size) (hk : j + i < dst.size) :
    addMul4RowLoop dst j a m0 m1 m2 m3 i c0 c1 c2 c3 =
      let x := a[i]'hin
      let d := dst[j + i]'hk
      let r := addMulLow x m0 d c0
      let mid0 := addMulCarry x m0 d c0
      let c0' := addMulLow x m1 c1 mid0
      let mid1 := addMulCarry x m1 c1 mid0
      let c1' := addMulLow x m2 c2 mid1
      let mid2 := addMulCarry x m2 c2 mid1
      let c2' := addMulLow x m3 c3 mid2
      let c3' := addMulCarry x m3 c3 mid2
      addMul4RowLoop (dst.set (j + i) r hk) j a m0 m1 m2 m3 (i + 1) c0' c1' c2' c3' := by
  conv => lhs; rw [addMul4RowLoop]
  rw [dite_eq_left hin, dite_eq_left hk]
  all_goals rfl

theorem addMul4Row_step_arith (T X m0 m1 m2 m3 c0 c1 c2 c3 R C0 C1 C2 C3 M0 M1 M2 W A L1 : Nat)
    (h0 : R + M0 * 2 ^ 64 = X * m0 + T + c0)
    (h1 : C0 + M1 * 2 ^ 64 = X * m1 + c1 + M0)
    (h2 : C1 + M2 * 2 ^ 64 = X * m2 + c2 + M1)
    (h3 : C2 + C3 * 2 ^ 64 = X * m3 + c3 + M2)
    (hrec : L1 = W + A * (m0 + 2 ^ 64 * (m1 + 2 ^ 64 * (m2 + 2 ^ 64 * m3))) +
      (C0 + 2 ^ 64 * (C1 + 2 ^ 64 * (C2 + 2 ^ 64 * C3)))) :
    R + 2 ^ 64 * L1 =
      (T + 2 ^ 64 * W) + (X + 2 ^ 64 * A) * (m0 + 2 ^ 64 * (m1 + 2 ^ 64 * (m2 + 2 ^ 64 * m3))) +
      (c0 + 2 ^ 64 * (c1 + 2 ^ 64 * (c2 + 2 ^ 64 * c3))) := by
  have q0 : R + 2 ^ 64 * M0 = X * m0 + T + c0 := by rw [Nat.mul_comm (2 ^ 64) M0]; exact h0
  have q1 : 2 ^ 64 * C0 + 2 ^ 64 * (2 ^ 64 * M1) = 2 ^ 64 * (X * m1) + 2 ^ 64 * c1 + 2 ^ 64 * M0 := by
    have h := congrArg (2 ^ 64 * ·) h1
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm M1 (2 ^ 64)] at h; exact h
  have q2 : 2 ^ 64 * (2 ^ 64 * C1) + 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * M2)) =
      2 ^ 64 * (2 ^ 64 * (X * m2)) + 2 ^ 64 * (2 ^ 64 * c2) + 2 ^ 64 * (2 ^ 64 * M1) := by
    have h := congrArg (fun t => 2 ^ 64 * (2 ^ 64 * t)) h2
    simp only [Nat.mul_add] at h
    rw [Nat.mul_comm M2 (2 ^ 64)] at h; exact h
  have q3 : 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * C2)) + 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * C3))) =
      2 ^ 64 * (2 ^ 64 * (2 ^ 64 * (X * m3))) + 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * c3)) +
      2 ^ 64 * (2 ^ 64 * (2 ^ 64 * M2)) := by
    have h := congrArg (fun t => 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * t))) h3
    simp only [Nat.mul_add] at h
    rw [Nat.mul_comm C3 (2 ^ 64)] at h; exact h
  rw [hrec]
  simp only [Nat.add_mul, Nat.mul_add]
  have e1 : X * (2 ^ 64 * m1) = 2 ^ 64 * (X * m1) := by ac_rfl
  have e2 : X * (2 ^ 64 * (2 ^ 64 * m2)) = 2 ^ 64 * (2 ^ 64 * (X * m2)) := by ac_rfl
  have e3 : X * (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * m3))) = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * (X * m3))) := by ac_rfl
  have eA : 2 ^ 64 * (A * (m0 + 2 ^ 64 * (m1 + 2 ^ 64 * (m2 + 2 ^ 64 * m3)))) =
      (2 ^ 64 * A) * (m0 + 2 ^ 64 * (m1 + 2 ^ 64 * (m2 + 2 ^ 64 * m3))) := by ac_rfl
  simp only [Nat.mul_add] at eA ⊢
  omega

/-- What the loop of `addMul4Row` from limb `i` establishes about its result `r`. -/
def AddMul4RowPost (dst r : Array UInt64) (j : Nat) (a : Array UInt64) (m0 m1 m2 m3 : UInt64)
    (i : Nat) (c0 c1 c2 c3 : UInt64) : Prop :=
  r.size = dst.size ∧
  (∀ k, k < j + i ∨ j + a.size + 3 < k → limbAt r k = limbAt dst k) ∧
  natOfWindow r (j + i) (a.size - i + 4) =
    natOfWindow dst (j + i) (a.size - i) +
      natOfWindow a i (a.size - i) *
        (m0.toNat + 2 ^ 64 * (m1.toNat + 2 ^ 64 * (m2.toNat + 2 ^ 64 * m3.toNat))) +
      (c0.toNat + 2 ^ 64 * (c1.toNat + 2 ^ 64 * (c2.toNat + 2 ^ 64 * c3.toNat)))

theorem addMul4RowLoop_post (a : Array UInt64) (j : Nat) (m0 m1 m2 m3 : UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c0 c1 c2 c3 : UInt64),
      j + a.size + 3 < dst.size → a.size - i = k → i ≤ a.size →
      AddMul4RowPost dst (addMul4RowLoop dst j a m0 m1 m2 m3 i c0 c1 c2 c3)
        j a m0 m1 m2 m3 i c0 c1 c2 c3 := by
  intro k
  induction k with
  | zero =>
    intro dst i c0 c1 c2 c3 hd hk hi
    have hni : ¬ i < a.size := by omega
    have hin : i = a.size := by omega
    rw [addMul4RowLoop, dite_eq_right hni, dite_eq_left hd]
    unfold AddMul4RowPost
    refine ⟨by simp only [Array.size_set], ?_, ?_⟩
    · intro k' hk'
      rw [limbAt_set_ne _ (j + a.size + 3) c3 _ k' (by omega),
          limbAt_set_ne _ (j + a.size + 2) c2 _ k' (by omega),
          limbAt_set_ne _ (j + a.size + 1) c1 _ k' (by omega),
          limbAt_set_ne dst (j + a.size) c0 _ k' (by omega)]
    · rw [hk, hin, natOfWindow_succ, natOfWindow_succ, natOfWindow_succ, natOfWindow_succ,
          natOfWindow_zero, natOfWindow_zero, natOfWindow_zero,
          limbAt_set_ne _ (j + a.size + 3) c3 _ (j + a.size) (by omega),
          limbAt_set_ne _ (j + a.size + 2) c2 _ (j + a.size) (by omega),
          limbAt_set_ne _ (j + a.size + 1) c1 _ (j + a.size) (by omega),
          limbAt_set_self dst (j + a.size) c0 _,
          limbAt_set_ne _ (j + a.size + 3) c3 _ (j + a.size + 1) (by omega),
          limbAt_set_ne _ (j + a.size + 2) c2 _ (j + a.size + 1) (by omega),
          limbAt_set_self _ (j + a.size + 1) c1 _,
          limbAt_set_ne _ (j + a.size + 3) c3 _ (j + a.size + 2) (by omega),
          limbAt_set_self _ (j + a.size + 2) c2 _,
          limbAt_set_self _ (j + a.size + 3) c3 _]
      all_goals omega
  | succ k ih =>
    intro dst i c0 c1 c2 c3 hd hk hi
    have hin : i < a.size := by omega
    have hdi : j + i < dst.size := by omega
    have hd' : j + a.size + 3 <
        (dst.set (j + i) (addMulLow (a[i]'hin) m0 (dst[j + i]'hdi) c0) hdi).size := by
      rw [Array.size_set]; exact hd
    have h0 := addMul_limb (a[i]'hin) m0 (dst[j + i]'hdi) c0
    have h1 := addMul_limb (a[i]'hin) m1 c1 (addMulCarry (a[i]'hin) m0 (dst[j + i]'hdi) c0)
    have h2 := addMul_limb (a[i]'hin) m2 c2
      (addMulCarry (a[i]'hin) m1 c1 (addMulCarry (a[i]'hin) m0 (dst[j + i]'hdi) c0))
    have h3 := addMul_limb (a[i]'hin) m3 c3
      (addMulCarry (a[i]'hin) m2 c2
        (addMulCarry (a[i]'hin) m1 c1 (addMulCarry (a[i]'hin) m0 (dst[j + i]'hdi) c0)))
    let mid0 := addMulCarry (a[i]'hin) m0 (dst[j + i]'hdi) c0
    let c0' := addMulLow (a[i]'hin) m1 c1 mid0
    let mid1 := addMulCarry (a[i]'hin) m1 c1 mid0
    let c1' := addMulLow (a[i]'hin) m2 c2 mid1
    let mid2 := addMulCarry (a[i]'hin) m2 c2 mid1
    let c2' := addMulLow (a[i]'hin) m3 c3 mid2
    let c3' := addMulCarry (a[i]'hin) m3 c3 mid2
    have ih' := ih (dst.set (j + i) (addMulLow (a[i]'hin) m0 (dst[j + i]'hdi) c0) hdi)
      (i + 1) c0' c1' c2' c3' hd' (by omega) hin
    rw [addMul4RowLoop_step dst j a m0 m1 m2 m3 i c0 c1 c2 c3 hin hdi]
    dsimp only
    generalize hr : addMul4RowLoop _ j a m0 m1 m2 m3 (i + 1) _ _ _ _ = r at ih' ⊢
    unfold AddMul4RowPost at ih' ⊢
    obtain ⟨hsize, hframe, hval⟩ := ih'
    refine ⟨by rw [hsize, Array.size_set], ?_, ?_⟩
    · intro k' hk'
      rw [hframe k' (by omega), limbAt_set_ne dst (j + i) _ hdi k' (by omega)]
    · have hm : a.size - i = (a.size - (i + 1)) + 1 := by omega
      have hm4 : a.size - i + 4 = (a.size - (i + 1) + 4) + 1 := by omega
      have hri : limbAt r (j + i) = addMulLow (a[i]'hin) m0 (dst[j + i]'hdi) c0 := by
        rw [hframe (j + i) (by omega), limbAt_set_self dst (j + i) _ hdi]
      have hai : limbAt a i = a[i]'hin := limbAt_of_lt hin
      have hdx : limbAt dst (j + i) = dst[j + i]'hdi := limbAt_of_lt hdi
      rw [add_succ_eq j i, natOfWindow_set_outside dst (j + i) _ hdi (j + i + 1) (a.size - (i + 1))
        (Or.inl (by omega))] at hval
      rw [hm4, natOfWindow_succ r, hm, natOfWindow_succ dst, natOfWindow_succ a, hri, hai, hdx]
      exact addMul4Row_step_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 hval

theorem addMul4RowFast_eq_loop (a : Array UInt64) (j : Nat) (m0 m1 m2 m3 : UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c0 c1 c2 c3 : UInt64)
      (hd : j + a.size + 3 < dst.size) (ha : a.size ≤ a.size),
      a.size - i = k → i ≤ a.size →
      addMul4RowFast dst j a a.size m0 m1 m2 m3 hd ha i c0 c1 c2 c3 =
        addMul4RowLoop dst j a m0 m1 m2 m3 i c0 c1 c2 c3
  | 0, dst, i, c0, c1, c2, c3, hd, ha, hk, _ => by
    rw [addMul4RowFast, hk, addMul4RowFastFuel, addMul4RowLoop,
        dite_eq_right (by omega : ¬ i < a.size), dite_eq_left hd]
  | k + 1, dst, i, c0, c1, c2, c3, hd, ha, hk, _ => by
    have hin : i < a.size := by omega
    have hdi : j + i < dst.size := by omega
    rw [addMul4RowFast, hk, addMul4RowFastFuel, dite_eq_left hin, addMul4RowLoop,
        dite_eq_left hin, dite_eq_left hdi, show k = a.size - (i + 1) by omega]
    exact addMul4RowFast_eq_loop a j m0 m1 m2 m3 k _ (i + 1) _ _ _ _
      (by rw [Array.size_set]; exact hd) ha (by omega) hin

private theorem addMul4RowFastU32_eq_loop (a : Array UInt64) (j0 : Nat) (m0 m1 m2 m3 : UInt64) :
    ∀ (rem : Nat) (dst : Array UInt64) (j i : UInt32) (c0 c1 c2 c3 : UInt64)
      (hd : j.toNat + rem + 3 < dst.size) (ha : i.toNat + rem ≤ a.size)
      (hj32 : j.toNat + rem + 3 < 2 ^ 32) (hi32 : i.toNat + rem < 2 ^ 32),
      j.toNat = j0 + i.toNat → a.size - i.toNat = rem →
      addMul4RowFastU32 dst a j i m0 m1 m2 m3 c0 c1 c2 c3 rem hd ha hj32 hi32 =
        addMul4RowLoop dst j0 a m0 m1 m2 m3 i.toNat c0 c1 c2 c3
  | 0, dst, j, i, c0, c1, c2, c3, hd, ha, hj32, _, hjEq, hrem => by
    have hni : ¬ i.toNat < a.size := by omega
    have hjEnd : j.toNat = j0 + a.size := by omega
    have hda : j0 + a.size + 3 < dst.size := by omega
    rw [addMul4RowFastU32, addMul4RowLoop, dite_eq_right hni, dite_eq_left hda]
    simp only [rowp_u32_add1 (by omega : j.toNat + 1 < 2 ^ 32),
      rowp_u32_add2 (by omega : j.toNat + 2 < 2 ^ 32),
      rowp_u32_add3 (by omega : j.toNat + 3 < 2 ^ 32), hjEnd]
  | rem' + 1, dst, j, i, c0, c1, c2, c3, hd, ha, hj32, hi32, hjEq, hrem => by
    have hin : i.toNat < a.size := by omega
    have hdi : j.toNat < dst.size := by omega
    have hdi0 : j0 + i.toNat < dst.size := by omega
    rw [addMul4RowFastU32, addMul4RowLoop, dite_eq_left hin, dite_eq_left hdi0]
    dsimp only
    rw [addCarryLo_zero_eq_add _ _ (IxMP.Word.addCarryOut_le_one ..),
      addCarryLo_zero_eq_add _ _ (IxMP.Word.addCarryOut_le_one ..),
      addCarryLo_zero_eq_add _ _ (IxMP.Word.addCarryOut_le_one ..),
      addCarryLo_zero_eq_add _ _ (IxMP.Word.addCarryOut_le_one ..),
      addCarryLo_zero_eq_add _ _ (IxMP.Word.addCarryOut_le_one ..),
      addCarryLo_zero_eq_add _ _ (IxMP.Word.addCarryOut_le_one ..),
      addCarryLo_zero_eq_add _ _ (IxMP.Word.addCarryOut_le_one ..),
      addCarryLo_zero_eq_add _ _ (IxMP.Word.addCarryOut_le_one ..)]
    refine (addMul4RowFastU32_eq_loop a j0 m0 m1 m2 m3 rem' _ (j + 1) (i + 1) _ _ _ _
      (by rw [Array.size_set, rowp_u32_add1 (by omega)]; omega)
      (by rw [rowp_u32_add1 (by omega)]; omega)
      (by rw [rowp_u32_add1 (by omega)]; omega)
      (by rw [rowp_u32_add1 (by omega)]; omega)
      (by rw [rowp_u32_add1 (by omega), rowp_u32_add1 (by omega)]; omega)
      (by rw [rowp_u32_add1 (by omega)]; omega)).trans ?_
    simp only [rowp_u32_add1 (by omega : i.toNat + 1 < 2 ^ 32), hjEq]

theorem addMul4Row_eq_loop (dst : Array UInt64) (j : Nat) (a : Array UInt64)
    (m0 m1 m2 m3 : UInt64) (h : j + a.size + 3 < dst.size) :
    addMul4Row dst j a m0 m1 m2 m3 = addMul4RowLoop dst j a m0 m1 m2 m3 0 0 0 0 0 := by
  rw [addMul4Row, dite_eq_left h]
  by_cases h32 : j + a.size + 3 < 2 ^ 32
  · rw [dite_eq_left h32]
    exact addMul4RowFastU32_eq_loop a j m0 m1 m2 m3 (UInt32.ofNat a.size).toNat dst
      (UInt32.ofNat j) 0 0 0 0 0
      (by rw [rowp_u32_ofNat (by omega), rowp_u32_ofNat (by omega)]; exact h)
      (by rw [rowp_u32_ofNat (by omega)]; simp)
      (by rw [rowp_u32_ofNat (by omega), rowp_u32_ofNat (by omega)]; exact h32)
      (by rw [rowp_u32_ofNat (by omega)]; change 0 + a.size < 2 ^ 32; omega)
      (by rw [rowp_u32_ofNat (by omega)]; simp)
      (by rw [rowp_u32_ofNat (by omega)]; simp)
  · rw [dite_eq_right h32]
    exact addMul4RowFast_eq_loop a j m0 m1 m2 m3 a.size dst 0 0 0 0 0 h (Nat.le_refl _)
      (Nat.sub_zero _) (Nat.zero_le _)

/-- **`addMul4Row` is a four-limb multiply-add.** -/
theorem addMul4Row_spec (dst : Array UInt64) (j : Nat) (a : Array UInt64)
    (m0 m1 m2 m3 : UInt64) (h : j + a.size + 3 < dst.size) :
    (addMul4Row dst j a m0 m1 m2 m3).size = dst.size ∧
    (∀ k, k < j ∨ j + a.size + 3 < k → limbAt (addMul4Row dst j a m0 m1 m2 m3) k = limbAt dst k) ∧
    natOfWindow (addMul4Row dst j a m0 m1 m2 m3) j (a.size + 4) =
      natOfWindow dst j a.size +
        natOfWindow a 0 a.size *
          (m0.toNat + 2 ^ 64 * (m1.toNat + 2 ^ 64 * (m2.toNat + 2 ^ 64 * m3.toNat))) := by
  rw [addMul4Row_eq_loop dst j a m0 m1 m2 m3 h]
  have hp := addMul4RowLoop_post a j m0 m1 m2 m3 a.size dst 0 0 0 0 0 h (Nat.sub_zero _)
    (Nat.zero_le _)
  unfold AddMul4RowPost at hp
  simp only [Nat.add_zero, Nat.sub_zero, UInt64.toNat_zero, Nat.mul_zero] at hp
  exact hp

end IxMP.Mpn
