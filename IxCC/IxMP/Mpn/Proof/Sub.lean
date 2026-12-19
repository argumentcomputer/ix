import IxMP.Mpn.Sub
import IxMP.Mpn.Proof.Add

/-!
# The subtraction kernels are subtraction (`IxMP.Mpn.Proof.Sub`)

Windowed value equations for `IxMP.Mpn.subN` and `IxMP.Mpn.subNIn`, the mirror of
`IxMP.Mpn.Proof.Add`:

* `subN_spec`: `dst'[dOff, n) + b[bOff, n) + bin = a[aOff, n) + borrow · (2^64)^n`, the borrow in
  `dst'[dOff + n]` and at most 1; `natOfWindow_subN_of_le`: when `b + bin ≤ a`, the window is
  `a - b - bin` and the borrow is 0.
* `subNIn_spec`: `dst'[dOff, m) + b[bOff, n) + bin = dst[dOff, m) + β · (2^64)^m` for some `β ≤ 1`;
  `natOfWindow_subNIn`: when `b + bin ≤ dst[dOff, m)`, the window is the difference.
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Spec

/-! ## `subN` -/

theorem subNLoop_step (dst : Array UInt64) (dOff : Nat) (a : Array UInt64) (aOff : Nat)
    (b : Array UInt64) (bOff n : Nat) (hd : dOff + n < dst.size) (ha : aOff + n ≤ a.size)
    (hb : bOff + n ≤ b.size) (i : Nat) (c : UInt64) (hin : i < n) (hxa : aOff + i < a.size)
    (hyb : bOff + i < b.size) (hdi : dOff + i < dst.size)
    (hd' : dOff + n <
      (dst.set (dOff + i) (IxMP.Word.subBorrowLo (a[aOff + i]'hxa) (b[bOff + i]'hyb) c) hdi).size) :
    subNLoop dst dOff a aOff b bOff n hd ha hb i c =
      subNLoop
        (dst.set (dOff + i) (IxMP.Word.subBorrowLo (a[aOff + i]'hxa) (b[bOff + i]'hyb) c) hdi)
        dOff a aOff b bOff n
        hd' ha hb (i + 1) (IxMP.Word.subBorrowOut (a[aOff + i]'hxa) (b[bOff + i]'hyb) c) := by
  conv => lhs; rw [subNLoop]
  exact dite_eq_left hin

/-- What the loop of `subN` from limb `i` establishes about its result `r`. -/
def SubNPost (dst r a b : Array UInt64) (dOff aOff bOff n i : Nat) (c : UInt64) : Prop :=
  r.size = dst.size ∧
  (∀ j, j < dOff + i ∨ dOff + n < j → limbAt r j = limbAt dst j) ∧
  (limbAt r (dOff + n)).toNat ≤ 1 ∧
  natOfWindow r (dOff + i) (n - i) + natOfWindow b (bOff + i) (n - i) + c.toNat =
    natOfWindow a (aOff + i) (n - i) + (limbAt r (dOff + n)).toNat * (2 ^ 64) ^ (n - i)

theorem subNLoop_post (a : Array UInt64) (aOff : Nat) (b : Array UInt64) (bOff n dOff : Nat)
    (ha : aOff + n ≤ a.size) (hb : bOff + n ≤ b.size) :
    ∀ (k : Nat) (dst : Array UInt64) (hd : dOff + n < dst.size) (i : Nat) (c : UInt64),
      n - i = k → i ≤ n → c.toNat ≤ 1 →
      SubNPost dst (subNLoop dst dOff a aOff b bOff n hd ha hb i c) a b dOff aOff bOff n i c := by
  intro k
  induction k with
  | zero =>
    intro dst hd i c hk hi hc
    have hni : ¬ i < n := by omega
    rw [subNLoop, dite_eq_right hni]
    unfold SubNPost
    refine ⟨Array.size_set .., ?_, ?_, ?_⟩
    · intro j hj
      exact limbAt_set_ne dst (dOff + n) c hd j (by omega)
    · rw [limbAt_set_self]; exact hc
    · rw [hk, natOfWindow_zero, natOfWindow_zero, natOfWindow_zero, Nat.pow_zero, Nat.mul_one,
        limbAt_set_self]
      all_goals omega
  | succ k ih =>
    intro dst hd i c hk hi hc
    have hin : i < n := by omega
    have hxa : aOff + i < a.size := by omega
    have hyb : bOff + i < b.size := by omega
    have hdi : dOff + i < dst.size := by omega
    have hd' : dOff + n <
        (dst.set (dOff + i) (IxMP.Word.subBorrowLo (a[aOff + i]'hxa) (b[bOff + i]'hyb) c) hdi).size := by
      rw [Array.size_set]; exact hd
    have hstep := subBorrow_limb (a[aOff + i]'hxa) (b[bOff + i]'hyb) c hc
    have ih' := ih _ hd' (i + 1) _ (by omega) hin hstep.2
    rw [subNLoop_step dst dOff a aOff b bOff n hd ha hb i c hin hxa hyb hdi hd']
    generalize hr : subNLoop
        (dst.set (dOff + i) (IxMP.Word.subBorrowLo (a[aOff + i]'hxa) (b[bOff + i]'hyb) c) hdi) dOff
      a aOff b bOff n hd' ha hb (i + 1)
      (IxMP.Word.subBorrowOut (a[aOff + i]'hxa) (b[bOff + i]'hyb) c) = r at ih' ⊢
    unfold SubNPost at ih' ⊢
    obtain ⟨hsize, hframe, hcarry, hval⟩ := ih'
    refine ⟨?_, ?_, hcarry, ?_⟩
    · rw [hsize, Array.size_set]
    · intro j hj
      rw [hframe j (by omega)]
      exact limbAt_set_ne dst (dOff + i) _ hdi j (by omega)
    · have hm : n - i = (n - (i + 1)) + 1 := by omega
      have hri : limbAt r (dOff + i) = IxMP.Word.subBorrowLo (a[aOff + i]'hxa) (b[bOff + i]'hyb) c := by
        rw [hframe (dOff + i) (by omega)]
        exact limbAt_set_self dst (dOff + i) _ hdi
      have hai : limbAt a (aOff + i) = a[aOff + i]'hxa := limbAt_of_lt hxa
      have hbi : limbAt b (bOff + i) = b[bOff + i]'hyb := limbAt_of_lt hyb
      rw [add_succ_eq dOff i, add_succ_eq aOff i, add_succ_eq bOff i] at hval
      rw [hm, natOfWindow_succ r, natOfWindow_succ a, natOfWindow_succ b, hri, hai, hbi,
        mul_pow_succ]
      have h2 : 2 ^ 64 * (natOfWindow r (dOff + i + 1) (n - (i + 1)) +
          natOfWindow b (bOff + i + 1) (n - (i + 1)) +
          (IxMP.Word.subBorrowOut (a[aOff + i]'hxa) (b[bOff + i]'hyb) c).toNat) =
          2 ^ 64 * (natOfWindow a (aOff + i + 1) (n - (i + 1)) +
            (limbAt r (dOff + n)).toNat * (2 ^ 64) ^ (n - (i + 1))) := by rw [hval]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at h2
      have h3 := hstep.1
      omega

/-- **`subN` is subtraction.** The result has the size of `dst`; outside `dst[dOff, n + 1)` it
agrees with `dst`; its limb `dOff + n` is the borrow (0 or 1); and
`dst'[dOff, n) + b[bOff, n) + bin = a[aOff, n) + borrow · (2^64)^n`. -/
theorem subN_spec (dst : Array UInt64) (dOff : Nat) (a : Array UInt64) (aOff : Nat)
    (b : Array UInt64) (bOff n : Nat) (bin : Bool) (hd : dOff + n < dst.size)
    (ha : aOff + n ≤ a.size) (hb : bOff + n ≤ b.size) :
    (subN dst dOff a aOff b bOff n bin hd ha hb).size = dst.size ∧
    (∀ j, j < dOff ∨ dOff + n < j →
      limbAt (subN dst dOff a aOff b bOff n bin hd ha hb) j = limbAt dst j) ∧
    (limbAt (subN dst dOff a aOff b bOff n bin hd ha hb) (dOff + n)).toNat ≤ 1 ∧
    natOfWindow (subN dst dOff a aOff b bOff n bin hd ha hb) dOff n + natOfWindow b bOff n +
        bin.toNat =
      natOfWindow a aOff n +
        (limbAt (subN dst dOff a aOff b bOff n bin hd ha hb) (dOff + n)).toNat * (2 ^ 64) ^ n := by
  have h := subNLoop_post a aOff b bOff n dOff ha hb n dst hd 0 (if bin then 1 else 0)
    (Nat.sub_zero n) (Nat.zero_le n) (by rw [toNat_bool01]; exact bool_toNat_le bin)
  unfold SubNPost at h
  rw [Nat.add_zero, Nat.add_zero, Nat.add_zero, Nat.sub_zero, toNat_bool01] at h
  exact h

/-- **When `b + bin ≤ a`, `subN` leaves exactly the difference and no borrow.** -/
theorem natOfWindow_subN_of_le (dst : Array UInt64) (dOff : Nat) (a : Array UInt64) (aOff : Nat)
    (b : Array UInt64) (bOff n : Nat) (bin : Bool) (hd : dOff + n < dst.size)
    (ha : aOff + n ≤ a.size) (hb : bOff + n ≤ b.size)
    (hle : natOfWindow b bOff n + bin.toNat ≤ natOfWindow a aOff n) :
    natOfWindow (subN dst dOff a aOff b bOff n bin hd ha hb) dOff n =
      natOfWindow a aOff n - natOfWindow b bOff n - bin.toNat ∧
    limbAt (subN dst dOff a aOff b bOff n bin hd ha hb) (dOff + n) = 0 := by
  obtain ⟨_, _, hc, h⟩ := subN_spec dst dOff a aOff b bOff n bin hd ha hb
  have hlt := natOfWindow_lt (subN dst dOff a aOff b bOff n bin hd ha hb) dOff n
  have hc0 : (limbAt (subN dst dOff a aOff b bOff n bin hd ha hb) (dOff + n)).toNat = 0 := by
    rcases Nat.lt_or_ge (limbAt (subN dst dOff a aOff b bOff n bin hd ha hb) (dOff + n)).toNat 1
      with h0 | h1
    · omega
    · have hge := Nat.mul_le_mul_right ((2 ^ 64) ^ n) h1
      rw [Nat.one_mul] at hge
      omega
  refine ⟨?_, UInt64.toNat_inj.mp (by rw [hc0]; rfl)⟩
  rw [hc0, Nat.zero_mul, Nat.add_zero] at h
  omega

/-! ## Borrow propagation in place (`decLoop`) -/

theorem decLoop_step (dst : Array UInt64) (dOff m : Nat) (hd : dOff + m ≤ dst.size) (i : Nat)
    (hin : i < m) (hdi : dOff + i < dst.size)
    (hd' : dOff + m ≤
      (dst.set (dOff + i) (dst[dOff + i]'hdi - 1) hdi).size) :
    decLoop dst dOff m hd i =
      if dst[dOff + i]'hdi < dst[dOff + i]'hdi - 1 then
        decLoop (dst.set (dOff + i) (dst[dOff + i]'hdi - 1) hdi) dOff m hd' (i + 1)
      else dst.set (dOff + i) (dst[dOff + i]'hdi - 1) hdi := by
  unfold decLoop
  rw [show m - i = (m - (i + 1)) + 1 by omega, decLoopFuel, dite_eq_left hin]

/-- What `decLoop` from limb `i` establishes: the window `[dOff + i, dOff + m)` minus one, modulo its
size (the borrow out `β`). -/
def DecPost (dst r : Array UInt64) (dOff m i : Nat) : Prop :=
  r.size = dst.size ∧
  (∀ j, j < dOff + i ∨ dOff + m ≤ j → limbAt r j = limbAt dst j) ∧
  ∃ β : Nat, β ≤ 1 ∧
    natOfWindow r (dOff + i) (m - i) + 1 =
      natOfWindow dst (dOff + i) (m - i) + β * (2 ^ 64) ^ (m - i)

theorem decLoop_post (dOff m : Nat) :
    ∀ (k : Nat) (dst : Array UInt64) (hd : dOff + m ≤ dst.size) (i : Nat),
      m - i = k → i ≤ m → DecPost dst (decLoop dst dOff m hd i) dOff m i := by
  intro k
  induction k with
  | zero =>
    intro dst hd i hk _hi
    rw [decLoop, hk, decLoopFuel]
    unfold DecPost
    refine ⟨rfl, fun _ _ => rfl, 1, Nat.le_refl 1, ?_⟩
    rw [hk, natOfWindow_zero, Nat.pow_zero]
    all_goals omega
  | succ k ih =>
    intro dst hd i hk hi
    have hin : i < m := by omega
    have hdi : dOff + i < dst.size := by omega
    have hd' : dOff + m ≤ (dst.set (dOff + i) (dst[dOff + i]'hdi - 1) hdi).size := by
      rw [Array.size_set]; exact hd
    have hstep := dec_limb (dst[dOff + i]'hdi)
    have hm : m - i = (m - (i + 1)) + 1 := by omega
    have hdx : limbAt dst (dOff + i) = dst[dOff + i]'hdi := limbAt_of_lt hdi
    rw [decLoop_step dst dOff m hd i hin hdi hd']
    by_cases hw : dst[dOff + i]'hdi < dst[dOff + i]'hdi - 1
    · rw [ite_eq_left hw]
      rw [ite_eq_left hw] at hstep
      have ih' := ih _ hd' (i + 1) (by omega) hin
      generalize hr : decLoop (dst.set (dOff + i) (dst[dOff + i]'hdi - 1) hdi) dOff m hd' (i + 1)
        = r at ih' ⊢
      unfold DecPost at ih' ⊢
      obtain ⟨hsize, hframe, β, hβ, hval⟩ := ih'
      refine ⟨by rw [hsize, Array.size_set], ?_, β, hβ, ?_⟩
      · intro j hj
        rw [hframe j (by omega)]
        exact limbAt_set_ne dst (dOff + i) _ hdi j (by omega)
      · have hri : limbAt r (dOff + i) = dst[dOff + i]'hdi - 1 := by
          rw [hframe (dOff + i) (by omega)]
          exact limbAt_set_self dst (dOff + i) _ hdi
        rw [add_succ_eq dOff i, natOfWindow_set_outside dst (dOff + i) _ hdi (dOff + i + 1)
          (m - (i + 1)) (Or.inl (by omega))] at hval
        rw [hm, natOfWindow_succ r, natOfWindow_succ dst, hri, hdx, mul_pow_succ]
        have h2 : 2 ^ 64 * (natOfWindow r (dOff + i + 1) (m - (i + 1)) + 1) =
            2 ^ 64 * (natOfWindow dst (dOff + i + 1) (m - (i + 1)) +
              β * (2 ^ 64) ^ (m - (i + 1))) := by rw [hval]
        rw [Nat.mul_add, Nat.mul_add] at h2
        omega
    · rw [ite_eq_right hw]
      rw [ite_eq_right hw] at hstep
      unfold DecPost
      refine ⟨Array.size_set .., ?_, 0, Nat.zero_le 1, ?_⟩
      · intro j hj
        exact limbAt_set_ne dst (dOff + i) _ hdi j (by omega)
      · rw [hm, natOfWindow_succ (dst.set (dOff + i) (dst[dOff + i]'hdi - 1) hdi),
          natOfWindow_succ dst, limbAt_set_self, hdx,
          natOfWindow_set_outside dst (dOff + i) _ hdi (dOff + i + 1) (m - (i + 1))
            (Or.inl (by omega))]
        all_goals omega

/-! ## `subNIn` -/

theorem subNInLoop_step (dst : Array UInt64) (dOff : Nat) (b : Array UInt64) (bOff n m : Nat)
    (hnm : n ≤ m) (hd : dOff + m ≤ dst.size) (hb : bOff + n ≤ b.size) (i : Nat) (c : UInt64)
    (hin : i < n) (hdi : dOff + i < dst.size) (hyb : bOff + i < b.size)
    (hd' : dOff + m ≤
      (dst.set (dOff + i) (IxMP.Word.subBorrowLo (dst[dOff + i]'hdi) (b[bOff + i]'hyb) c) hdi).size) :
    subNInLoop dst dOff b bOff n m hnm hd hb i c =
      subNInLoop
        (dst.set (dOff + i) (IxMP.Word.subBorrowLo (dst[dOff + i]'hdi) (b[bOff + i]'hyb) c) hdi) dOff b bOff
        n m hnm hd' hb (i + 1) (IxMP.Word.subBorrowOut (dst[dOff + i]'hdi) (b[bOff + i]'hyb) c) := by
  conv => lhs; rw [subNInLoop, show n - i = (n - (i + 1)) + 1 by omega, subNInLoopFuel]
  rw [dite_eq_left hin]
  rfl

/-- What the loop of `subNIn` from limb `i` establishes about its result `r`. -/
def SubInPost (dst r b : Array UInt64) (dOff bOff n m i : Nat) (c : UInt64) : Prop :=
  r.size = dst.size ∧
  (∀ j, j < dOff + i ∨ dOff + m ≤ j → limbAt r j = limbAt dst j) ∧
  ∃ β : Nat, β ≤ 1 ∧
    natOfWindow r (dOff + i) (m - i) + natOfWindow b (bOff + i) (n - i) + c.toNat =
      natOfWindow dst (dOff + i) (m - i) + β * (2 ^ 64) ^ (m - i)

theorem subNInLoop_post (b : Array UInt64) (bOff n m dOff : Nat) (hnm : n ≤ m)
    (hb : bOff + n ≤ b.size) :
    ∀ (k : Nat) (dst : Array UInt64) (hd : dOff + m ≤ dst.size) (i : Nat) (c : UInt64),
      n - i = k → i ≤ n → c.toNat ≤ 1 →
      SubInPost dst (subNInLoop dst dOff b bOff n m hnm hd hb i c) b dOff bOff n m i c := by
  intro k
  induction k with
  | zero =>
    intro dst hd i c hk hi hc
    have hni : ¬ i < n := by omega
    have hin : i = n := by omega
    rw [subNInLoop, hk, subNInLoopFuel]
    by_cases hc0 : c = 0
    · rw [ite_eq_left hc0]
      unfold SubInPost
      refine ⟨rfl, fun _ _ => rfl, 0, Nat.zero_le 1, ?_⟩
      have h0 : c.toNat = 0 := by rw [hc0]; rfl
      rw [hk, natOfWindow_zero, h0]
      all_goals omega
    · rw [ite_eq_right hc0]
      have hc1 : c.toNat = 1 := by
        have hne : c.toNat ≠ 0 := fun h => hc0 (UInt64.toNat_inj.mp (by rw [h]; rfl))
        omega
      have hpost := decLoop_post dOff m (m - n) dst hd n rfl hnm
      unfold DecPost at hpost
      unfold SubInPost
      rw [hin, Nat.sub_self, natOfWindow_zero, Nat.add_zero, hc1]
      exact hpost
  | succ k ih =>
    intro dst hd i c hk hi hc
    have hin : i < n := by omega
    have hdi : dOff + i < dst.size := by omega
    have hyb : bOff + i < b.size := by omega
    have hd' : dOff + m ≤
        (dst.set (dOff + i) (IxMP.Word.subBorrowLo (dst[dOff + i]'hdi) (b[bOff + i]'hyb) c) hdi).size := by
      rw [Array.size_set]; exact hd
    have hstep := subBorrow_limb (dst[dOff + i]'hdi) (b[bOff + i]'hyb) c hc
    have ih' := ih _ hd' (i + 1) _ (by omega) hin hstep.2
    rw [subNInLoop_step dst dOff b bOff n m hnm hd hb i c hin hdi hyb hd']
    generalize hr : subNInLoop
        (dst.set (dOff + i) (IxMP.Word.subBorrowLo (dst[dOff + i]'hdi) (b[bOff + i]'hyb) c) hdi)
      dOff b bOff n m hnm hd' hb (i + 1)
      (IxMP.Word.subBorrowOut (dst[dOff + i]'hdi) (b[bOff + i]'hyb) c) = r
      at ih' ⊢
    unfold SubInPost at ih' ⊢
    obtain ⟨hsize, hframe, β, hβ, hval⟩ := ih'
    refine ⟨by rw [hsize, Array.size_set], ?_, β, hβ, ?_⟩
    · intro j hj
      rw [hframe j (by omega)]
      exact limbAt_set_ne dst (dOff + i) _ hdi j (by omega)
    · have hmi : m - i = (m - (i + 1)) + 1 := by omega
      have hni' : n - i = (n - (i + 1)) + 1 := by omega
      have hri : limbAt r (dOff + i) = IxMP.Word.subBorrowLo (dst[dOff + i]'hdi) (b[bOff + i]'hyb) c := by
        rw [hframe (dOff + i) (by omega)]
        exact limbAt_set_self dst (dOff + i) _ hdi
      have hdx : limbAt dst (dOff + i) = dst[dOff + i]'hdi := limbAt_of_lt hdi
      have hby : limbAt b (bOff + i) = b[bOff + i]'hyb := limbAt_of_lt hyb
      rw [add_succ_eq dOff i, add_succ_eq bOff i, natOfWindow_set_outside dst (dOff + i) _ hdi
        (dOff + i + 1) (m - (i + 1)) (Or.inl (by omega))] at hval
      rw [hmi, hni', natOfWindow_succ r, natOfWindow_succ dst, natOfWindow_succ b, hri, hdx, hby,
        mul_pow_succ]
      have h2 : 2 ^ 64 * (natOfWindow r (dOff + i + 1) (m - (i + 1)) +
          natOfWindow b (bOff + i + 1) (n - (i + 1)) +
          (IxMP.Word.subBorrowOut (dst[dOff + i]'hdi) (b[bOff + i]'hyb) c).toNat) =
          2 ^ 64 * (natOfWindow dst (dOff + i + 1) (m - (i + 1)) +
            β * (2 ^ 64) ^ (m - (i + 1))) := by rw [hval]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at h2
      have h3 := hstep.1
      omega

/-- **`subNIn` is subtraction modulo the window.** The result has the size of `dst`; outside
`dst[dOff, m)` it agrees with `dst`; and for some borrow out `β ≤ 1`,
`dst'[dOff, m) + b[bOff, n) + bin = dst[dOff, m) + β · (2^64)^m`. -/
theorem subNIn_spec (dst : Array UInt64) (dOff : Nat) (b : Array UInt64) (bOff n m : Nat)
    (bin : Bool) (hnm : n ≤ m) (hd : dOff + m ≤ dst.size) (hb : bOff + n ≤ b.size) :
    (subNIn dst dOff b bOff n m bin hnm hd hb).size = dst.size ∧
    (∀ j, j < dOff ∨ dOff + m ≤ j →
      limbAt (subNIn dst dOff b bOff n m bin hnm hd hb) j = limbAt dst j) ∧
    ∃ β : Nat, β ≤ 1 ∧
      natOfWindow (subNIn dst dOff b bOff n m bin hnm hd hb) dOff m + natOfWindow b bOff n +
          bin.toNat =
        natOfWindow dst dOff m + β * (2 ^ 64) ^ m := by
  have h := subNInLoop_post b bOff n m dOff hnm hb n dst hd 0 (if bin then 1 else 0)
    (Nat.sub_zero n) (Nat.zero_le n) (by rw [toNat_bool01]; exact bool_toNat_le bin)
  unfold SubInPost at h
  rw [Nat.add_zero, Nat.add_zero, Nat.sub_zero, Nat.sub_zero, toNat_bool01] at h
  exact h

/-- **When `b + bin ≤ dst[dOff, m)`, `subNIn` leaves exactly the difference in the window.** -/
theorem natOfWindow_subNIn (dst : Array UInt64) (dOff : Nat) (b : Array UInt64) (bOff n m : Nat)
    (bin : Bool) (hnm : n ≤ m) (hd : dOff + m ≤ dst.size) (hb : bOff + n ≤ b.size)
    (hle : natOfWindow b bOff n + bin.toNat ≤ natOfWindow dst dOff m) :
    natOfWindow (subNIn dst dOff b bOff n m bin hnm hd hb) dOff m =
      natOfWindow dst dOff m - natOfWindow b bOff n - bin.toNat := by
  obtain ⟨_, _, β, hβ, h⟩ := subNIn_spec dst dOff b bOff n m bin hnm hd hb
  have hlt := natOfWindow_lt (subNIn dst dOff b bOff n m bin hnm hd hb) dOff m
  rcases Nat.lt_or_ge β 1 with h0 | h1
  · have hβ0 : β = 0 := by omega
    rw [hβ0, Nat.zero_mul, Nat.add_zero] at h
    omega
  · have hle' : 1 * (2 ^ 64) ^ m ≤ β * (2 ^ 64) ^ m := Nat.mul_le_mul_right _ h1
    rw [Nat.one_mul] at hle'
    omega

end IxMP.Mpn
