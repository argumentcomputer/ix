import IxMP.Mpn.Mul
import IxMP.Mpn.Proof.MulLimb
import IxMP.Mpn.Proof.Window

/-!
# The multiply-by-one-limb kernels are multiplication (`IxMP.Mpn.Proof.Mul`)

* `mul1_spec`: `dst'[dOff, n + 1) = a[aOff, n) * m`;
* `addMul1_spec`: `dst'[dOff, n + 1) = dst[dOff, n) + a[aOff, n) * m`;
* `subMul1_spec`: `dst'[dOff, n) + a[aOff, n) * m = dst[dOff, n) + borrow · (2^64)^n`, the borrow limb in
  `dst'[dOff + n]`;

each with the size of the result and the frame (limbs outside `dst[dOff, n + 1)` unchanged). The loop
invariants are suffix statements, as in `IxMP.Mpn.Proof.Add`.
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Spec

/-- `(x + B * y) * m = x * m + B * (y * m)`. -/
theorem add_mul_base (x y m : Nat) : (x + 2 ^ 64 * y) * m = x * m + 2 ^ 64 * (y * m) := by
  rw [Nat.add_mul, Nat.mul_assoc]

/-! ## `mul1` -/

theorem mul1Loop_step (dst : Array UInt64) (dOff : Nat) (a : Array UInt64) (aOff n : Nat)
    (m : UInt64) (hd : dOff + n < dst.size) (ha : aOff + n ≤ a.size) (i : Nat) (c : UInt64)
    (hin : i < n) (hxa : aOff + i < a.size) (hdi : dOff + i < dst.size)
    (hd' : dOff + n <
      (dst.set (dOff + i) (IxMP.Word.mulWideLo (a[aOff + i]'hxa) m + c) hdi).size) :
    mul1Loop dst dOff a aOff n m hd ha i c =
      mul1Loop (dst.set (dOff + i) (IxMP.Word.mulWideLo (a[aOff + i]'hxa) m + c) hdi) dOff a aOff
        n m hd' ha (i + 1) (mulCarry (a[aOff + i]'hxa) m c) := by
  conv => lhs; rw [mul1Loop]
  exact dite_eq_left hin

/-- What the loop of `mul1` from limb `i` establishes about its result `r`. -/
def Mul1Post (dst r a : Array UInt64) (dOff aOff n : Nat) (m : UInt64) (i : Nat) (c : UInt64) :
    Prop :=
  r.size = dst.size ∧
  (∀ j, j < dOff + i ∨ dOff + n < j → limbAt r j = limbAt dst j) ∧
  natOfWindow r (dOff + i) (n - i + 1) = natOfWindow a (aOff + i) (n - i) * m.toNat + c.toNat

theorem mul1Loop_post (a : Array UInt64) (aOff n dOff : Nat) (m : UInt64)
    (ha : aOff + n ≤ a.size) :
    ∀ (k : Nat) (dst : Array UInt64) (hd : dOff + n < dst.size) (i : Nat) (c : UInt64),
      n - i = k → i ≤ n →
      Mul1Post dst (mul1Loop dst dOff a aOff n m hd ha i c) a dOff aOff n m i c := by
  intro k
  induction k with
  | zero =>
    intro dst hd i c hk hi
    have hni : ¬ i < n := by omega
    have hin : i = n := by omega
    rw [mul1Loop, dite_eq_right hni]
    unfold Mul1Post
    refine ⟨Array.size_set .., ?_, ?_⟩
    · intro j hj
      exact limbAt_set_ne dst (dOff + n) c hd j (by omega)
    · rw [hk, natOfWindow_succ, natOfWindow_zero, natOfWindow_zero, hin, limbAt_set_self]
      all_goals omega
  | succ k ih =>
    intro dst hd i c hk hi
    have hin : i < n := by omega
    have hxa : aOff + i < a.size := by omega
    have hdi : dOff + i < dst.size := by omega
    have hd' : dOff + n <
        (dst.set (dOff + i) (IxMP.Word.mulWideLo (a[aOff + i]'hxa) m + c) hdi).size := by
      rw [Array.size_set]; exact hd
    have hstep := mul_limb (a[aOff + i]'hxa) m c
    have ih' := ih _ hd' (i + 1) (mulCarry (a[aOff + i]'hxa) m c) (by omega) hin
    rw [mul1Loop_step dst dOff a aOff n m hd ha i c hin hxa hdi hd']
    generalize hr : mul1Loop (dst.set (dOff + i) (IxMP.Word.mulWideLo (a[aOff + i]'hxa) m + c) hdi)
      dOff a aOff n m hd' ha (i + 1) (mulCarry (a[aOff + i]'hxa) m c) = r at ih' ⊢
    unfold Mul1Post at ih' ⊢
    obtain ⟨hsize, hframe, hval⟩ := ih'
    refine ⟨by rw [hsize, Array.size_set], ?_, ?_⟩
    · intro j hj
      rw [hframe j (by omega)]
      exact limbAt_set_ne dst (dOff + i) _ hdi j (by omega)
    · have hm : n - i = (n - (i + 1)) + 1 := by omega
      have hri : limbAt r (dOff + i) = IxMP.Word.mulWideLo (a[aOff + i]'hxa) m + c := by
        rw [hframe (dOff + i) (by omega)]
        exact limbAt_set_self dst (dOff + i) _ hdi
      have hai : limbAt a (aOff + i) = a[aOff + i]'hxa := limbAt_of_lt hxa
      rw [add_succ_eq dOff i, add_succ_eq aOff i] at hval
      rw [hm, natOfWindow_succ r, natOfWindow_succ a, hri, hai, add_mul_base, hval]
      rw [Nat.mul_add]
      omega

/-- **`mul1` is multiplication by a limb.** The result has the size of `dst`; outside
`dst[dOff, n + 1)` it agrees with `dst`; and `dst'[dOff, n + 1) = a[aOff, n) * m`. -/
theorem mul1_spec (dst : Array UInt64) (dOff : Nat) (a : Array UInt64) (aOff n : Nat)
    (m : UInt64) (hd : dOff + n < dst.size) (ha : aOff + n ≤ a.size) :
    (mul1 dst dOff a aOff n m hd ha).size = dst.size ∧
    (∀ j, j < dOff ∨ dOff + n < j → limbAt (mul1 dst dOff a aOff n m hd ha) j = limbAt dst j) ∧
    natOfWindow (mul1 dst dOff a aOff n m hd ha) dOff (n + 1) =
      natOfWindow a aOff n * m.toNat := by
  have h := mul1Loop_post a aOff n dOff m ha n dst hd 0 0 (Nat.sub_zero n) (Nat.zero_le n)
  unfold Mul1Post at h
  rw [Nat.add_zero, Nat.add_zero, Nat.sub_zero, UInt64.toNat_zero, Nat.add_zero] at h
  exact h

/-! ## `addMul1` -/

theorem addMul1Loop_step (dst : Array UInt64) (dOff : Nat) (a : Array UInt64) (aOff n : Nat)
    (m : UInt64) (hd : dOff + n < dst.size) (ha : aOff + n ≤ a.size) (i : Nat) (c : UInt64)
    (hin : i < n) (hxa : aOff + i < a.size) (hdi : dOff + i < dst.size)
    (hd' : dOff + n < (dst.set (dOff + i)
      (IxMP.Word.mulWideLo (a[aOff + i]'hxa) m + dst[dOff + i]'hdi + c) hdi).size) :
    addMul1Loop dst dOff a aOff n m hd ha i c =
      addMul1Loop (dst.set (dOff + i)
          (IxMP.Word.mulWideLo (a[aOff + i]'hxa) m + dst[dOff + i]'hdi + c) hdi) dOff a aOff
        n m hd' ha (i + 1) (addMulCarry (a[aOff + i]'hxa) m (dst[dOff + i]'hdi) c) := by
  conv => lhs; rw [addMul1Loop]
  exact dite_eq_left hin

/-- What the loop of `addMul1` from limb `i` establishes about its result `r`. -/
def AddMul1Post (dst r a : Array UInt64) (dOff aOff n : Nat) (m : UInt64) (i : Nat)
    (c : UInt64) : Prop :=
  r.size = dst.size ∧
  (∀ j, j < dOff + i ∨ dOff + n < j → limbAt r j = limbAt dst j) ∧
  natOfWindow r (dOff + i) (n - i + 1) =
    natOfWindow dst (dOff + i) (n - i) + natOfWindow a (aOff + i) (n - i) * m.toNat + c.toNat

theorem addMul1Loop_post (a : Array UInt64) (aOff n dOff : Nat) (m : UInt64)
    (ha : aOff + n ≤ a.size) :
    ∀ (k : Nat) (dst : Array UInt64) (hd : dOff + n < dst.size) (i : Nat) (c : UInt64),
      n - i = k → i ≤ n →
      AddMul1Post dst (addMul1Loop dst dOff a aOff n m hd ha i c) a dOff aOff n m i c := by
  intro k
  induction k with
  | zero =>
    intro dst hd i c hk hi
    have hni : ¬ i < n := by omega
    have hin : i = n := by omega
    rw [addMul1Loop, dite_eq_right hni]
    unfold AddMul1Post
    refine ⟨Array.size_set .., ?_, ?_⟩
    · intro j hj
      exact limbAt_set_ne dst (dOff + n) c hd j (by omega)
    · rw [hk, natOfWindow_succ, natOfWindow_zero, natOfWindow_zero, natOfWindow_zero, hin,
        limbAt_set_self]
      all_goals omega
  | succ k ih =>
    intro dst hd i c hk hi
    have hin : i < n := by omega
    have hxa : aOff + i < a.size := by omega
    have hdi : dOff + i < dst.size := by omega
    have hd' : dOff + n < (dst.set (dOff + i)
        (IxMP.Word.mulWideLo (a[aOff + i]'hxa) m + dst[dOff + i]'hdi + c) hdi).size := by
      rw [Array.size_set]; exact hd
    have hstep := addMul_limb (a[aOff + i]'hxa) m (dst[dOff + i]'hdi) c
    have ih' := ih _ hd' (i + 1) (addMulCarry (a[aOff + i]'hxa) m (dst[dOff + i]'hdi) c)
      (by omega) hin
    rw [addMul1Loop_step dst dOff a aOff n m hd ha i c hin hxa hdi hd']
    generalize hr : addMul1Loop (dst.set (dOff + i)
        (IxMP.Word.mulWideLo (a[aOff + i]'hxa) m + dst[dOff + i]'hdi + c) hdi) dOff a aOff
      n m hd' ha (i + 1) (addMulCarry (a[aOff + i]'hxa) m (dst[dOff + i]'hdi) c) = r at ih' ⊢
    unfold AddMul1Post at ih' ⊢
    obtain ⟨hsize, hframe, hval⟩ := ih'
    refine ⟨by rw [hsize, Array.size_set], ?_, ?_⟩
    · intro j hj
      rw [hframe j (by omega)]
      exact limbAt_set_ne dst (dOff + i) _ hdi j (by omega)
    · have hm : n - i = (n - (i + 1)) + 1 := by omega
      have hri : limbAt r (dOff + i) =
          IxMP.Word.mulWideLo (a[aOff + i]'hxa) m + dst[dOff + i]'hdi + c := by
        rw [hframe (dOff + i) (by omega)]
        exact limbAt_set_self dst (dOff + i) _ hdi
      have hai : limbAt a (aOff + i) = a[aOff + i]'hxa := limbAt_of_lt hxa
      have hdx : limbAt dst (dOff + i) = dst[dOff + i]'hdi := limbAt_of_lt hdi
      rw [add_succ_eq dOff i, add_succ_eq aOff i, natOfWindow_set_outside dst (dOff + i) _ hdi
        (dOff + i + 1) (n - (i + 1)) (Or.inl (by omega))] at hval
      rw [hm, natOfWindow_succ r, natOfWindow_succ dst, natOfWindow_succ a, hri, hai, hdx,
        add_mul_base, hval]
      rw [Nat.mul_add, Nat.mul_add]
      omega

/-- **`addMul1` is a multiply-add.** The result has the size of `dst`; outside `dst[dOff, n + 1)` it
agrees with `dst`; and `dst'[dOff, n + 1) = dst[dOff, n) + a[aOff, n) * m`. -/
theorem addMul1_spec (dst : Array UInt64) (dOff : Nat) (a : Array UInt64) (aOff n : Nat)
    (m : UInt64) (hd : dOff + n < dst.size) (ha : aOff + n ≤ a.size) :
    (addMul1 dst dOff a aOff n m hd ha).size = dst.size ∧
    (∀ j, j < dOff ∨ dOff + n < j → limbAt (addMul1 dst dOff a aOff n m hd ha) j = limbAt dst j) ∧
    natOfWindow (addMul1 dst dOff a aOff n m hd ha) dOff (n + 1) =
      natOfWindow dst dOff n + natOfWindow a aOff n * m.toNat := by
  have h := addMul1Loop_post a aOff n dOff m ha n dst hd 0 0 (Nat.sub_zero n) (Nat.zero_le n)
  unfold AddMul1Post at h
  rw [Nat.add_zero, Nat.add_zero, Nat.sub_zero, UInt64.toNat_zero, Nat.add_zero] at h
  exact h

/-! ## `subMul1` -/

theorem subMul1Loop_step (dst : Array UInt64) (dOff : Nat) (a : Array UInt64) (aOff n : Nat)
    (m : UInt64) (hd : dOff + n < dst.size) (ha : aOff + n ≤ a.size) (i : Nat) (c : UInt64)
    (hin : i < n) (hxa : aOff + i < a.size) (hdi : dOff + i < dst.size)
    (hd' : dOff + n < (dst.set (dOff + i)
      (dst[dOff + i]'hdi - (IxMP.Word.mulWideLo (a[aOff + i]'hxa) m + c)) hdi).size) :
    subMul1Loop dst dOff a aOff n m hd ha i c =
      subMul1Loop (dst.set (dOff + i)
          (dst[dOff + i]'hdi - (IxMP.Word.mulWideLo (a[aOff + i]'hxa) m + c)) hdi) dOff a aOff
        n m hd' ha (i + 1) (subMulCarry (a[aOff + i]'hxa) m (dst[dOff + i]'hdi) c) := by
  conv => lhs; rw [subMul1Loop]
  exact dite_eq_left hin

/-- What the loop of `subMul1` from limb `i` establishes about its result `r`. -/
def SubMul1Post (dst r a : Array UInt64) (dOff aOff n : Nat) (m : UInt64) (i : Nat)
    (c : UInt64) : Prop :=
  r.size = dst.size ∧
  (∀ j, j < dOff + i ∨ dOff + n < j → limbAt r j = limbAt dst j) ∧
  natOfWindow r (dOff + i) (n - i) + natOfWindow a (aOff + i) (n - i) * m.toNat + c.toNat =
    natOfWindow dst (dOff + i) (n - i) + (limbAt r (dOff + n)).toNat * (2 ^ 64) ^ (n - i)

theorem subMul1Loop_post (a : Array UInt64) (aOff n dOff : Nat) (m : UInt64)
    (ha : aOff + n ≤ a.size) :
    ∀ (k : Nat) (dst : Array UInt64) (hd : dOff + n < dst.size) (i : Nat) (c : UInt64),
      n - i = k → i ≤ n →
      SubMul1Post dst (subMul1Loop dst dOff a aOff n m hd ha i c) a dOff aOff n m i c := by
  intro k
  induction k with
  | zero =>
    intro dst hd i c hk hi
    have hni : ¬ i < n := by omega
    rw [subMul1Loop, dite_eq_right hni]
    unfold SubMul1Post
    refine ⟨Array.size_set .., ?_, ?_⟩
    · intro j hj
      exact limbAt_set_ne dst (dOff + n) c hd j (by omega)
    · rw [hk, natOfWindow_zero, natOfWindow_zero, natOfWindow_zero, Nat.pow_zero, Nat.mul_one,
        limbAt_set_self]
      all_goals omega
  | succ k ih =>
    intro dst hd i c hk hi
    have hin : i < n := by omega
    have hxa : aOff + i < a.size := by omega
    have hdi : dOff + i < dst.size := by omega
    have hd' : dOff + n < (dst.set (dOff + i)
        (dst[dOff + i]'hdi - (IxMP.Word.mulWideLo (a[aOff + i]'hxa) m + c)) hdi).size := by
      rw [Array.size_set]; exact hd
    have hstep := subMul_limb (a[aOff + i]'hxa) m (dst[dOff + i]'hdi) c
    have ih' := ih _ hd' (i + 1) (subMulCarry (a[aOff + i]'hxa) m (dst[dOff + i]'hdi) c)
      (by omega) hin
    rw [subMul1Loop_step dst dOff a aOff n m hd ha i c hin hxa hdi hd']
    generalize hr : subMul1Loop (dst.set (dOff + i)
        (dst[dOff + i]'hdi - (IxMP.Word.mulWideLo (a[aOff + i]'hxa) m + c)) hdi) dOff a aOff
      n m hd' ha (i + 1) (subMulCarry (a[aOff + i]'hxa) m (dst[dOff + i]'hdi) c) = r at ih' ⊢
    unfold SubMul1Post at ih' ⊢
    obtain ⟨hsize, hframe, hval⟩ := ih'
    refine ⟨by rw [hsize, Array.size_set], ?_, ?_⟩
    · intro j hj
      rw [hframe j (by omega)]
      exact limbAt_set_ne dst (dOff + i) _ hdi j (by omega)
    · have hm : n - i = (n - (i + 1)) + 1 := by omega
      have hri : limbAt r (dOff + i) =
          dst[dOff + i]'hdi - (IxMP.Word.mulWideLo (a[aOff + i]'hxa) m + c) := by
        rw [hframe (dOff + i) (by omega)]
        exact limbAt_set_self dst (dOff + i) _ hdi
      have hai : limbAt a (aOff + i) = a[aOff + i]'hxa := limbAt_of_lt hxa
      have hdx : limbAt dst (dOff + i) = dst[dOff + i]'hdi := limbAt_of_lt hdi
      rw [add_succ_eq dOff i, add_succ_eq aOff i, natOfWindow_set_outside dst (dOff + i) _ hdi
        (dOff + i + 1) (n - (i + 1)) (Or.inl (by omega))] at hval
      rw [hm, natOfWindow_succ r, natOfWindow_succ dst, natOfWindow_succ a, hri, hai, hdx,
        add_mul_base, mul_pow_succ]
      have h2 : 2 ^ 64 * (natOfWindow r (dOff + i + 1) (n - (i + 1)) +
          natOfWindow a (aOff + i + 1) (n - (i + 1)) * m.toNat +
          (subMulCarry (a[aOff + i]'hxa) m (dst[dOff + i]'hdi) c).toNat) =
          2 ^ 64 * (natOfWindow dst (dOff + i + 1) (n - (i + 1)) +
            (limbAt r (dOff + n)).toNat * (2 ^ 64) ^ (n - (i + 1))) := by rw [hval]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at h2
      omega

/-- **`subMul1` is a multiply-subtract.** The result has the size of `dst`; outside
`dst[dOff, n + 1)` it agrees with `dst`; and with the borrow limb `β = dst'[dOff + n]`,
`dst'[dOff, n) + a[aOff, n) * m = dst[dOff, n) + β · (2^64)^n`. -/
theorem subMul1_spec (dst : Array UInt64) (dOff : Nat) (a : Array UInt64) (aOff n : Nat)
    (m : UInt64) (hd : dOff + n < dst.size) (ha : aOff + n ≤ a.size) :
    (subMul1 dst dOff a aOff n m hd ha).size = dst.size ∧
    (∀ j, j < dOff ∨ dOff + n < j → limbAt (subMul1 dst dOff a aOff n m hd ha) j = limbAt dst j) ∧
    natOfWindow (subMul1 dst dOff a aOff n m hd ha) dOff n + natOfWindow a aOff n * m.toNat =
      natOfWindow dst dOff n +
        (limbAt (subMul1 dst dOff a aOff n m hd ha) (dOff + n)).toNat * (2 ^ 64) ^ n := by
  have h := subMul1Loop_post a aOff n dOff m ha n dst hd 0 0 (Nat.sub_zero n) (Nat.zero_le n)
  unfold SubMul1Post at h
  rw [Nat.add_zero, Nat.add_zero, Nat.sub_zero, UInt64.toNat_zero, Nat.add_zero] at h
  exact h

end IxMP.Mpn
