import IxMP.Mpn.DivN
import IxMP.Mpn.Proof.Mul

/-!
# The rows of long division (`IxMP.Mpn.Proof.DivRow`)

* `subMulRow_spec`: `dst'[j, j + a.size) + a * m = dst[j, j + a.size) + β · (2^64)^a.size`, the borrow
  limb `β = dst'[j + a.size]`, when `j + a.size < dst.size`;
* `addRow_spec`: `dst'[j, j + b.size) + κ · (2^64)^b.size = dst[j, j + b.size) + b`, the carry
  `κ = dst'[j + b.size] ≤ 1`, when `j + b.size < dst.size`;

each with the size and the frame. The proofs are those of the window kernels `subMul1` and `addN`
(`IxMP.Mpn.Proof.Mul`, `IxMP.Mpn.Proof.Add`) with the offsets as in `IxMP.Mpn.Proof.Row`.
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Spec

/-! ## `subMulRow` -/

theorem subMulRowLoop_step (dst : Array UInt64) (j : Nat) (a : Array UInt64) (m : UInt64)
    (i : Nat) (c : UInt64) (hin : i < a.size) (hk : j + i < dst.size) :
    subMulRowLoop dst j a m i c =
      subMulRowLoop (dst.set (j + i) (subMulLow (a[i]'hin) m (dst[j + i]'hk) c) hk) j a m
        (i + 1) (subMulCarry (a[i]'hin) m (dst[j + i]'hk) c) := by
  conv => lhs; rw [subMulRowLoop]
  rw [dite_eq_left hin, dite_eq_left hk]
  all_goals rfl

/-- What the loop of `subMulRow` from limb `i` establishes about its result `r`. -/
def SubMulRowPost (dst r : Array UInt64) (j : Nat) (a : Array UInt64) (m : UInt64) (i : Nat)
    (c : UInt64) : Prop :=
  r.size = dst.size ∧
  (∀ k, k < j + i ∨ j + a.size < k → limbAt r k = limbAt dst k) ∧
  natOfWindow r (j + i) (a.size - i) + natOfWindow a i (a.size - i) * m.toNat + c.toNat =
    natOfWindow dst (j + i) (a.size - i) + (limbAt r (j + a.size)).toNat * (2 ^ 64) ^ (a.size - i)

theorem subMulRowLoop_post (a : Array UInt64) (j : Nat) (m : UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64), j + a.size < dst.size →
      a.size - i = k → i ≤ a.size →
      SubMulRowPost dst (subMulRowLoop dst j a m i c) j a m i c := by
  intro k
  induction k with
  | zero =>
    intro dst i c hd hk hi
    have hni : ¬ i < a.size := by omega
    rw [subMulRowLoop, dite_eq_right hni, dite_eq_left hd]
    unfold SubMulRowPost
    refine ⟨Array.size_set .., ?_, ?_⟩
    · intro k' hk'
      exact limbAt_set_ne dst (j + a.size) c hd k' (by omega)
    · rw [hk, natOfWindow_zero, natOfWindow_zero, natOfWindow_zero, Nat.pow_zero, Nat.mul_one,
        limbAt_set_self]
      all_goals omega
  | succ k ih =>
    intro dst i c hd hk hi
    have hin : i < a.size := by omega
    have hdi : j + i < dst.size := by omega
    have hd' : j + a.size <
        (dst.set (j + i) (subMulLow (a[i]'hin) m (dst[j + i]'hdi) c) hdi).size := by
      rw [Array.size_set]; exact hd
    have hstep := subMul_limb (a[i]'hin) m (dst[j + i]'hdi) c
    have ih' := ih _ (i + 1) (subMulCarry (a[i]'hin) m (dst[j + i]'hdi) c) hd' (by omega) hin
    rw [subMulRowLoop_step dst j a m i c hin hdi]
    generalize hr : subMulRowLoop (dst.set (j + i)
        (subMulLow (a[i]'hin) m (dst[j + i]'hdi) c) hdi) j a m (i + 1)
      (subMulCarry (a[i]'hin) m (dst[j + i]'hdi) c) = r at ih' ⊢
    unfold SubMulRowPost at ih' ⊢
    obtain ⟨hsize, hframe, hval⟩ := ih'
    refine ⟨by rw [hsize, Array.size_set], ?_, ?_⟩
    · intro k' hk'
      rw [hframe k' (by omega)]
      exact limbAt_set_ne dst (j + i) _ hdi k' (by omega)
    · have hm : a.size - i = (a.size - (i + 1)) + 1 := by omega
      have hri : limbAt r (j + i) = subMulLow (a[i]'hin) m (dst[j + i]'hdi) c := by
        rw [hframe (j + i) (by omega)]
        exact limbAt_set_self dst (j + i) _ hdi
      have hai : limbAt a i = a[i]'hin := limbAt_of_lt hin
      have hdx : limbAt dst (j + i) = dst[j + i]'hdi := limbAt_of_lt hdi
      rw [add_succ_eq j i, natOfWindow_set_outside dst (j + i) _ hdi (j + i + 1)
        (a.size - (i + 1)) (Or.inl (by omega))] at hval
      rw [hm, natOfWindow_succ r, natOfWindow_succ dst, natOfWindow_succ a, hri, hai, hdx,
        add_mul_base, mul_pow_succ]
      have h2 : 2 ^ 64 * (natOfWindow r (j + i + 1) (a.size - (i + 1)) +
          natOfWindow a (i + 1) (a.size - (i + 1)) * m.toNat +
          (subMulCarry (a[i]'hin) m (dst[j + i]'hdi) c).toNat) =
          2 ^ 64 * (natOfWindow dst (j + i + 1) (a.size - (i + 1)) +
            (limbAt r (j + a.size)).toNat * (2 ^ 64) ^ (a.size - (i + 1))) := by rw [hval]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at h2
      omega

theorem subMulRowFast_eq_loop (a : Array UInt64) (j : Nat) (m : UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64)
      (hd : j + a.size < dst.size) (ha : a.size ≤ a.size),
      a.size - i = k → i ≤ a.size →
      subMulRowFast dst j a a.size m hd ha i c = subMulRowLoop dst j a m i c
  | 0, dst, i, c, hd, ha, hk, hi => by
    have hni : ¬ i < a.size := by omega
    rw [subMulRowFast, hk, subMulRowFastFuel, subMulRowLoop, dite_eq_right hni, dite_eq_left hd]
  | k + 1, dst, i, c, hd, ha, hk, hi => by
    have hin : i < a.size := by omega
    have hdi : j + i < dst.size := by omega
    rw [subMulRowFast, hk, subMulRowFastFuel, dite_eq_left hin, subMulRowLoop, dite_eq_left hin, dite_eq_left hdi]
    dsimp only
    have hco : ∀ a k : UInt64, k.toNat ≤ 1 → IxMP.Word.addCarryLo a 0 k = a + k := by
      intro a' k' hk'
      apply UInt64.toNat_inj.mp
      have h1 := IxMP.Word.addCarryLo_toNat a' 0 k'
      have hco' : carryOf k'.toNat = k'.toNat := by
        unfold carryOf
        by_cases hz : k'.toNat = 0
        · rw [hz, ite_eq_left rfl]
        · rw [ite_eq_right hz]; omega
      rw [h1, UInt64.toNat_zero, Nat.add_zero, hco', UInt64.toNat_add]
    rw [hco _ _ (IxMP.Word.addCarryOut_le_one ..), hco _ _ (IxMP.Word.subBorrowOut_le_one ..)]
    have hrec := subMulRowFast_eq_loop a j m k
      (dst.set (j + i) (IxMP.Word.subBorrowLo (dst[j + i]'hdi) (IxMP.Word.addCarryLo (IxMP.Word.mulWideLo (a[i]'hin) m) c 0) 0) hdi)
      (i + 1)
      (IxMP.Word.mulWideHi (a[i]'hin) m + IxMP.Word.addCarryOut (IxMP.Word.mulWideLo (a[i]'hin) m) c 0 +
        IxMP.Word.subBorrowOut (dst[j + i]'hdi) (IxMP.Word.addCarryLo (IxMP.Word.mulWideLo (a[i]'hin) m) c 0) 0)
      (by rw [Array.size_set]; exact hd) ha (by omega) hin
    rw [subMulRowFast, show a.size - (i + 1) = k by omega] at hrec
    exact hrec

private theorem smr_addCarryLo_zero (a k : UInt64) (hk : k.toNat ≤ 1) :
    IxMP.Word.addCarryLo a 0 k = a + k := by
  apply UInt64.toNat_inj.mp
  have h1 := IxMP.Word.addCarryLo_toNat a 0 k
  have hco : carryOf k.toNat = k.toNat := by
    unfold carryOf
    by_cases hz : k.toNat = 0
    · rw [hz, ite_eq_left rfl]
    · rw [ite_eq_right hz]; omega
  rw [h1, UInt64.toNat_zero, Nat.add_zero, hco, UInt64.toNat_add]

private theorem subMulRowLoop_step_fast (dst : Array UInt64) (j : Nat) (a : Array UInt64)
    (m : UInt64) (i : Nat) (c : UInt64) (hin : i < a.size) (hk : j + i < dst.size) :
    subMulRowLoop dst j a m i c =
      let d := dst[j + i]'hk
      let x := a[i]'hin
      let hw := IxMP.Word.mulWideHi x m
      let lw := IxMP.Word.mulWideLo x m
      let t := IxMP.Word.addCarryLo lw c 0
      let k1 := IxMP.Word.addCarryOut lw c 0
      let h1 := IxMP.Word.addCarryLo hw 0 k1
      let r := IxMP.Word.subBorrowLo d t 0
      let k2 := IxMP.Word.subBorrowOut d t 0
      let c' := IxMP.Word.addCarryLo h1 0 k2
      subMulRowLoop (dst.set (j + i) r hk) j a m (i + 1) c' := by
  conv => lhs; rw [subMulRowLoop, dite_eq_left hin, dite_eq_left hk]
  dsimp only
  rw [smr_addCarryLo_zero _ _ (IxMP.Word.addCarryOut_le_one ..),
    smr_addCarryLo_zero _ _ (IxMP.Word.subBorrowOut_le_one ..)]

private theorem subMulRowLoop_chain (dst dst' : Array UInt64) (j : Nat) (a : Array UInt64)
    (m : UInt64) (i p : Nat) (c c' : UInt64) (res : Array UInt64)
    (hin : i < a.size) (hp : p = j + i) (hk : p < dst.size)
    (hdst : dst' = dst.set p (IxMP.Word.subBorrowLo (dst[p]'hk)
      (IxMP.Word.addCarryLo (IxMP.Word.mulWideLo (a[i]'hin) m) c 0) 0) hk)
    (hc : c' = IxMP.Word.addCarryLo (IxMP.Word.addCarryLo (IxMP.Word.mulWideHi (a[i]'hin) m) 0
      (IxMP.Word.addCarryOut (IxMP.Word.mulWideLo (a[i]'hin) m) c 0)) 0
      (IxMP.Word.subBorrowOut (dst[p]'hk)
        (IxMP.Word.addCarryLo (IxMP.Word.mulWideLo (a[i]'hin) m) c 0) 0))
    (hnext : res = subMulRowLoop dst' j a m (i + 1) c') :
    res = subMulRowLoop dst j a m i c := by
  subst hp
  rw [hnext, hdst, hc, subMulRowLoop_step_fast dst j a m i c hin hk]

private theorem subMulRowFast4Fuel_eq_loop (a : Array UInt64) (j : Nat) (m : UInt64) :
    ∀ (fuel : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64)
      (hd : j + a.size < dst.size) (ha : a.size ≤ a.size),
      i ≤ a.size →
      subMulRowFast4Fuel dst j a a.size m hd ha i c fuel = subMulRowLoop dst j a m i c
  | 0, dst, i, c, hd, ha, hi =>
    subMulRowFast_eq_loop a j m (a.size - i) dst i c hd ha rfl hi
  | fuel + 1, dst, i, c, hd, ha, hi => by
    rw [subMulRowFast4Fuel]
    by_cases h4 : i + 3 < a.size
    · rw [dite_eq_left h4]
      let p0 := j + i
      let hd0 : p0 < dst.size := by omega
      let ha0 : i < a.size := by omega
      let d0 := dst[p0]'hd0
      let x0 := a[i]'ha0
      let t0 := IxMP.Word.addCarryLo (IxMP.Word.mulWideLo x0 m) c 0
      let r0 := IxMP.Word.subBorrowLo d0 t0 0
      let c1 := IxMP.Word.addCarryLo (IxMP.Word.addCarryLo (IxMP.Word.mulWideHi x0 m) 0
        (IxMP.Word.addCarryOut (IxMP.Word.mulWideLo x0 m) c 0)) 0
        (IxMP.Word.subBorrowOut d0 t0 0)
      let dst1 := dst.set p0 r0 hd0
      have hs1 : dst1.size = dst.size := Array.size_set ..
      let p1 := p0 + 1
      let i1 := i + 1
      let hd1 : p1 < dst1.size := by rw [hs1]; omega
      let ha1 : i1 < a.size := by omega
      let d1 := dst1[p1]'hd1
      let x1 := a[i1]'ha1
      let t1 := IxMP.Word.addCarryLo (IxMP.Word.mulWideLo x1 m) c1 0
      let r1 := IxMP.Word.subBorrowLo d1 t1 0
      let c2 := IxMP.Word.addCarryLo (IxMP.Word.addCarryLo (IxMP.Word.mulWideHi x1 m) 0
        (IxMP.Word.addCarryOut (IxMP.Word.mulWideLo x1 m) c1 0)) 0
        (IxMP.Word.subBorrowOut d1 t1 0)
      let dst2 := dst1.set p1 r1 hd1
      have hs2 : dst2.size = dst.size := by rw [Array.size_set, hs1]
      let p2 := p1 + 1
      let i2 := i1 + 1
      let hd2 : p2 < dst2.size := by rw [hs2]; omega
      let ha2 : i2 < a.size := by omega
      let d2 := dst2[p2]'hd2
      let x2 := a[i2]'ha2
      let t2 := IxMP.Word.addCarryLo (IxMP.Word.mulWideLo x2 m) c2 0
      let r2 := IxMP.Word.subBorrowLo d2 t2 0
      let c3 := IxMP.Word.addCarryLo (IxMP.Word.addCarryLo (IxMP.Word.mulWideHi x2 m) 0
        (IxMP.Word.addCarryOut (IxMP.Word.mulWideLo x2 m) c2 0)) 0
        (IxMP.Word.subBorrowOut d2 t2 0)
      let dst3 := dst2.set p2 r2 hd2
      have hs3 : dst3.size = dst.size := by rw [Array.size_set, hs2]
      let p3 := p2 + 1
      let i3 := i2 + 1
      let hd3 : p3 < dst3.size := by rw [hs3]; omega
      let ha3 : i3 < a.size := by omega
      let d3 := dst3[p3]'hd3
      let x3 := a[i3]'ha3
      let t3 := IxMP.Word.addCarryLo (IxMP.Word.mulWideLo x3 m) c3 0
      let r3 := IxMP.Word.subBorrowLo d3 t3 0
      let c4 := IxMP.Word.addCarryLo (IxMP.Word.addCarryLo (IxMP.Word.mulWideHi x3 m) 0
        (IxMP.Word.addCarryOut (IxMP.Word.mulWideLo x3 m) c3 0)) 0
        (IxMP.Word.subBorrowOut d3 t3 0)
      let dst4 := dst3.set p3 r3 hd3
      have hs4 : dst4.size = dst.size := by rw [Array.size_set, hs3]
      have hd4 : j + a.size < dst4.size := by rw [hs4]; exact hd
      change subMulRowFast4Fuel dst4 j a a.size m hd4 ha (i3 + 1) c4 fuel =
        subMulRowLoop dst j a m i c
      exact
        subMulRowLoop_chain dst dst1 j a m i p0 c c1 _ ha0 rfl hd0 rfl rfl <|
        subMulRowLoop_chain dst1 dst2 j a m i1 p1 c1 c2 _ ha1 (by omega) hd1 rfl rfl <|
        subMulRowLoop_chain dst2 dst3 j a m i2 p2 c2 c3 _ ha2 (by omega) hd2 rfl rfl <|
        subMulRowLoop_chain dst3 dst4 j a m i3 p3 c3 c4 _ ha3 (by omega) hd3 rfl rfl <|
        subMulRowFast4Fuel_eq_loop a j m fuel dst4 (i3 + 1) c4 hd4 ha (by omega)
    · rw [dite_eq_right h4]
      exact subMulRowFast_eq_loop a j m (a.size - i) dst i c hd ha rfl hi

theorem subMulRow_eq_loop (dst : Array UInt64) (j : Nat) (a : Array UInt64) (m : UInt64)
    (h : j + a.size < dst.size) :
    subMulRow dst j a m = subMulRowLoop dst j a m 0 0 := by
  rw [subMulRow, dite_eq_left h]
  exact subMulRowFast4Fuel_eq_loop a j m a.size dst 0 0 h (Nat.le_refl _) (Nat.zero_le _)

/-- **`subMulRow` is a multiply-subtract.** The result has the size of `dst`; outside
`dst[j, j + a.size + 1)` it agrees with `dst`; and with the borrow limb `β = dst'[j + a.size]`,
`dst'[j, j + a.size) + a * m = dst[j, j + a.size) + β · (2^64)^a.size`. -/
theorem subMulRow_spec (dst : Array UInt64) (j : Nat) (a : Array UInt64) (m : UInt64)
    (h : j + a.size < dst.size) :
    (subMulRow dst j a m).size = dst.size ∧
    (∀ k, k < j ∨ j + a.size < k → limbAt (subMulRow dst j a m) k = limbAt dst k) ∧
    natOfWindow (subMulRow dst j a m) j a.size + natOfWindow a 0 a.size * m.toNat =
      natOfWindow dst j a.size +
        (limbAt (subMulRow dst j a m) (j + a.size)).toNat * (2 ^ 64) ^ a.size := by
  rw [subMulRow_eq_loop dst j a m h]
  have hp := subMulRowLoop_post a j m a.size dst 0 0 h (Nat.sub_zero _) (Nat.zero_le _)
  unfold SubMulRowPost at hp
  rw [Nat.add_zero, Nat.sub_zero, UInt64.toNat_zero, Nat.add_zero] at hp
  exact hp

/-! ## `addRow` -/

theorem addRowLoop_step (dst : Array UInt64) (j : Nat) (b : Array UInt64) (i : Nat) (c : UInt64)
    (hin : i < b.size) (hk : j + i < dst.size) :
    addRowLoop dst j b i c =
      addRowLoop (dst.set (j + i) (IxMP.Word.addCarryLo (dst[j + i]'hk) (b[i]'hin) c) hk) j b
        (i + 1) (IxMP.Word.addCarryOut (dst[j + i]'hk) (b[i]'hin) c) := by
  conv => lhs; rw [addRowLoop]
  rw [dite_eq_left hin, dite_eq_left hk]
  all_goals rfl

/-- What the loop of `addRow` from limb `i` establishes about its result `r`. -/
def AddRowPost (dst r : Array UInt64) (j : Nat) (b : Array UInt64) (i : Nat) (c : UInt64) :
    Prop :=
  r.size = dst.size ∧
  (∀ k, k < j + i ∨ j + b.size < k → limbAt r k = limbAt dst k) ∧
  (limbAt r (j + b.size)).toNat ≤ 1 ∧
  natOfWindow r (j + i) (b.size - i) + (limbAt r (j + b.size)).toNat * (2 ^ 64) ^ (b.size - i) =
    natOfWindow dst (j + i) (b.size - i) + natOfWindow b i (b.size - i) + c.toNat

theorem addRowLoop_post (b : Array UInt64) (j : Nat) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64), j + b.size < dst.size →
      b.size - i = k → i ≤ b.size → c.toNat ≤ 1 →
      AddRowPost dst (addRowLoop dst j b i c) j b i c := by
  intro k
  induction k with
  | zero =>
    intro dst i c hd hk hi hc
    have hni : ¬ i < b.size := by omega
    rw [addRowLoop, dite_eq_right hni, dite_eq_left hd]
    unfold AddRowPost
    refine ⟨Array.size_set .., ?_, ?_, ?_⟩
    · intro k' hk'
      exact limbAt_set_ne dst (j + b.size) c hd k' (by omega)
    · rw [limbAt_set_self]; exact hc
    · rw [hk, natOfWindow_zero, natOfWindow_zero, natOfWindow_zero, Nat.pow_zero, Nat.mul_one,
        limbAt_set_self]
      all_goals omega
  | succ k ih =>
    intro dst i c hd hk hi hc
    have hin : i < b.size := by omega
    have hdi : j + i < dst.size := by omega
    have hd' : j + b.size <
        (dst.set (j + i) (IxMP.Word.addCarryLo (dst[j + i]'hdi) (b[i]'hin) c) hdi).size := by
      rw [Array.size_set]; exact hd
    have hstep := addCarry_limb (dst[j + i]'hdi) (b[i]'hin) c hc
    have ih' := ih _ (i + 1) _ hd' (by omega) hin hstep.2
    rw [addRowLoop_step dst j b i c hin hdi]
    generalize hr : addRowLoop
        (dst.set (j + i) (IxMP.Word.addCarryLo (dst[j + i]'hdi) (b[i]'hin) c) hdi) j b (i + 1)
      (IxMP.Word.addCarryOut (dst[j + i]'hdi) (b[i]'hin) c) = r at ih' ⊢
    unfold AddRowPost at ih' ⊢
    obtain ⟨hsize, hframe, hcarry, hval⟩ := ih'
    refine ⟨by rw [hsize, Array.size_set], ?_, hcarry, ?_⟩
    · intro k' hk'
      rw [hframe k' (by omega)]
      exact limbAt_set_ne dst (j + i) _ hdi k' (by omega)
    · have hm : b.size - i = (b.size - (i + 1)) + 1 := by omega
      have hri : limbAt r (j + i) = IxMP.Word.addCarryLo (dst[j + i]'hdi) (b[i]'hin) c := by
        rw [hframe (j + i) (by omega)]
        exact limbAt_set_self dst (j + i) _ hdi
      have hbi : limbAt b i = b[i]'hin := limbAt_of_lt hin
      have hdx : limbAt dst (j + i) = dst[j + i]'hdi := limbAt_of_lt hdi
      rw [add_succ_eq j i, natOfWindow_set_outside dst (j + i) _ hdi (j + i + 1)
        (b.size - (i + 1)) (Or.inl (by omega))] at hval
      rw [hm, natOfWindow_succ r, natOfWindow_succ dst, natOfWindow_succ b, hri, hbi, hdx,
        mul_pow_succ]
      have h2 : 2 ^ 64 * (natOfWindow r (j + i + 1) (b.size - (i + 1)) +
          (limbAt r (j + b.size)).toNat * (2 ^ 64) ^ (b.size - (i + 1))) =
          2 ^ 64 * (natOfWindow dst (j + i + 1) (b.size - (i + 1)) +
            natOfWindow b (i + 1) (b.size - (i + 1)) +
            (IxMP.Word.addCarryOut (dst[j + i]'hdi) (b[i]'hin) c).toNat) := by rw [hval]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at h2
      have h3 := hstep.1
      omega

theorem addRowFast_eq_loop (b : Array UInt64) (j : Nat) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64)
      (hd : j + b.size < dst.size) (hb : b.size ≤ b.size),
      b.size - i = k → i ≤ b.size →
      addRowFast dst j b b.size hd hb i c = addRowLoop dst j b i c
  | 0, dst, i, c, hd, hb, hk, hi => by
    have hni : ¬ i < b.size := by omega
    rw [addRowFast, hk, addRowFastFuel, addRowLoop, dite_eq_right hni, dite_eq_left hd]
  | k + 1, dst, i, c, hd, hb, hk, hi => by
    have hin : i < b.size := by omega
    have hdi : j + i < dst.size := by omega
    rw [addRowFast, hk, addRowFastFuel, dite_eq_left hin, addRowLoop, dite_eq_left hin, dite_eq_left hdi]
    have hrec := addRowFast_eq_loop b j k
      (dst.set (j + i) (IxMP.Word.addCarryLo (dst[j + i]'hdi) (b[i]'hin) c) hdi)
      (i + 1)
      (IxMP.Word.addCarryOut (dst[j + i]'hdi) (b[i]'hin) c)
      (by rw [Array.size_set]; exact hd) hb (by omega) hin
    rw [addRowFast, show b.size - (i + 1) = k by omega] at hrec
    exact hrec

theorem addRow_eq_loop (dst : Array UInt64) (j : Nat) (b : Array UInt64)
    (h : j + b.size < dst.size) :
    addRow dst j b = addRowLoop dst j b 0 0 := by
  rw [addRow, dite_eq_left h]
  exact addRowFast_eq_loop b j b.size dst 0 0 h (Nat.le_refl _) (Nat.sub_zero _) (Nat.zero_le _)

/-- **`addRow` is an addition in place.** The result has the size of `dst`; outside
`dst[j, j + b.size + 1)` it agrees with `dst`; the carry `κ = dst'[j + b.size]` is at most `1`; and
`dst'[j, j + b.size) + κ · (2^64)^b.size = dst[j, j + b.size) + b`. -/
theorem addRow_spec (dst : Array UInt64) (j : Nat) (b : Array UInt64)
    (h : j + b.size < dst.size) :
    (addRow dst j b).size = dst.size ∧
    (∀ k, k < j ∨ j + b.size < k → limbAt (addRow dst j b) k = limbAt dst k) ∧
    (limbAt (addRow dst j b) (j + b.size)).toNat ≤ 1 ∧
    natOfWindow (addRow dst j b) j b.size +
        (limbAt (addRow dst j b) (j + b.size)).toNat * (2 ^ 64) ^ b.size =
      natOfWindow dst j b.size + natOfWindow b 0 b.size := by
  rw [addRow_eq_loop dst j b h]
  have hp := addRowLoop_post b j b.size dst 0 0 h (Nat.sub_zero _) (Nat.zero_le _)
    (by rw [UInt64.toNat_zero]; omega)
  unfold AddRowPost at hp
  rw [Nat.add_zero, Nat.sub_zero, UInt64.toNat_zero, Nat.add_zero] at hp
  exact hp

end IxMP.Mpn
