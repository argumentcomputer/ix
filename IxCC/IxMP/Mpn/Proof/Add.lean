import IxMP.Mpn.Add
import IxMP.Mpn.Proof.Limb
import IxMP.Mpn.Proof.Window

/-!
# The addition kernels are addition (`IxMP.Mpn.Proof.Add`)

Windowed value equations for `IxMP.Mpn.addN` and `IxMP.Mpn.addNIn`, stated over
`IxMP.Spec.natOfWindow` and `IxMP.Spec.limbAt`, each with the frame (limbs outside the destination
window, and its carry limb, are unchanged) and the size of the result.

* `addN_spec`: `dst'[dOff, n) + carry · (2^64)^n = a[aOff, n) + b[bOff, n) + cin`, the carry in
  `dst'[dOff + n]` and at most 1; `natOfWindow_addN`: the window of `n + 1` limbs is the sum.
* `addNIn_spec`: `dst'[dOff, m) + β · (2^64)^m = dst[dOff, m) + b[bOff, n) + cin` for some `β ≤ 1`;
  `natOfWindow_addNIn`: when the sum is below `(2^64)^m`, the window is the sum.

The loop invariants are suffix statements (from limb `i` to the end), proved by induction on the
number of limbs left. Each step first rewrites the loop by an explicit unfolding equation (`…_step`),
so that the loaded limbs appear with one proof term throughout.
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Spec

theorem toNat_bool01 (c : Bool) : (if c then (1 : UInt64) else 0).toNat = c.toNat := by
  cases c <;> rfl

theorem bool_toNat_le (c : Bool) : c.toNat ≤ 1 := by
  cases c <;> decide

/-! ## `addN` -/

theorem addNLoop_step (dst : Array UInt64) (dOff : Nat) (a : Array UInt64) (aOff : Nat)
    (b : Array UInt64) (bOff n : Nat) (hd : dOff + n < dst.size) (ha : aOff + n ≤ a.size)
    (hb : bOff + n ≤ b.size) (i : Nat) (c : UInt64) (hin : i < n) (hxa : aOff + i < a.size)
    (hyb : bOff + i < b.size) (hdi : dOff + i < dst.size)
    (hd' : dOff + n <
      (dst.set (dOff + i) (IxMP.Word.addCarryLo (a[aOff + i]'hxa) (b[bOff + i]'hyb) c) hdi).size) :
    addNLoop dst dOff a aOff b bOff n hd ha hb i c =
      addNLoop
        (dst.set (dOff + i) (IxMP.Word.addCarryLo (a[aOff + i]'hxa) (b[bOff + i]'hyb) c) hdi)
        dOff a aOff b bOff n
        hd' ha hb (i + 1) (IxMP.Word.addCarryOut (a[aOff + i]'hxa) (b[bOff + i]'hyb) c) := by
  conv => lhs; rw [addNLoop]
  exact dite_eq_left hin

/-- What the loop of `addN` from limb `i` establishes about its result `r`. -/
def AddNPost (dst r a b : Array UInt64) (dOff aOff bOff n i : Nat) (c : UInt64) : Prop :=
  r.size = dst.size ∧
  (∀ j, j < dOff + i ∨ dOff + n < j → limbAt r j = limbAt dst j) ∧
  (limbAt r (dOff + n)).toNat ≤ 1 ∧
  natOfWindow r (dOff + i) (n - i) + (limbAt r (dOff + n)).toNat * (2 ^ 64) ^ (n - i) =
    natOfWindow a (aOff + i) (n - i) + natOfWindow b (bOff + i) (n - i) + c.toNat

theorem addNLoop_post (a : Array UInt64) (aOff : Nat) (b : Array UInt64) (bOff n dOff : Nat)
    (ha : aOff + n ≤ a.size) (hb : bOff + n ≤ b.size) :
    ∀ (k : Nat) (dst : Array UInt64) (hd : dOff + n < dst.size) (i : Nat) (c : UInt64),
      n - i = k → i ≤ n → c.toNat ≤ 1 →
      AddNPost dst (addNLoop dst dOff a aOff b bOff n hd ha hb i c) a b dOff aOff bOff n i c := by
  intro k
  induction k with
  | zero =>
    intro dst hd i c hk hi hc
    have hni : ¬ i < n := by omega
    rw [addNLoop, dite_eq_right hni]
    unfold AddNPost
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
        (dst.set (dOff + i) (IxMP.Word.addCarryLo (a[aOff + i]'hxa) (b[bOff + i]'hyb) c) hdi).size := by
      rw [Array.size_set]; exact hd
    have hstep := addCarry_limb (a[aOff + i]'hxa) (b[bOff + i]'hyb) c hc
    have ih' := ih _ hd' (i + 1) _ (by omega) hin hstep.2
    rw [addNLoop_step dst dOff a aOff b bOff n hd ha hb i c hin hxa hyb hdi hd']
    generalize hr : addNLoop
        (dst.set (dOff + i) (IxMP.Word.addCarryLo (a[aOff + i]'hxa) (b[bOff + i]'hyb) c) hdi) dOff
      a aOff b bOff n hd' ha hb (i + 1)
      (IxMP.Word.addCarryOut (a[aOff + i]'hxa) (b[bOff + i]'hyb) c) = r at ih' ⊢
    unfold AddNPost at ih' ⊢
    obtain ⟨hsize, hframe, hcarry, hval⟩ := ih'
    refine ⟨?_, ?_, hcarry, ?_⟩
    · rw [hsize, Array.size_set]
    · intro j hj
      rw [hframe j (by omega)]
      exact limbAt_set_ne dst (dOff + i) _ hdi j (by omega)
    · have hm : n - i = (n - (i + 1)) + 1 := by omega
      have hri : limbAt r (dOff + i) = IxMP.Word.addCarryLo (a[aOff + i]'hxa) (b[bOff + i]'hyb) c := by
        rw [hframe (dOff + i) (by omega)]
        exact limbAt_set_self dst (dOff + i) _ hdi
      have hai : limbAt a (aOff + i) = a[aOff + i]'hxa := limbAt_of_lt hxa
      have hbi : limbAt b (bOff + i) = b[bOff + i]'hyb := limbAt_of_lt hyb
      rw [add_succ_eq dOff i, add_succ_eq aOff i, add_succ_eq bOff i] at hval
      rw [hm, natOfWindow_succ r, natOfWindow_succ a, natOfWindow_succ b, hri, hai, hbi,
        mul_pow_succ]
      have h2 : 2 ^ 64 * (natOfWindow r (dOff + i + 1) (n - (i + 1)) +
          (limbAt r (dOff + n)).toNat * (2 ^ 64) ^ (n - (i + 1))) =
          2 ^ 64 * (natOfWindow a (aOff + i + 1) (n - (i + 1)) +
            natOfWindow b (bOff + i + 1) (n - (i + 1)) +
            (IxMP.Word.addCarryOut (a[aOff + i]'hxa) (b[bOff + i]'hyb) c).toNat) := by rw [hval]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at h2
      have h3 := hstep.1
      omega

/-- **`addN` is addition.** The result has the size of `dst`; outside `dst[dOff, n + 1)` it agrees
with `dst`; its limb `dOff + n` is the carry (0 or 1); and
`dst'[dOff, n) + carry · (2^64)^n = a[aOff, n) + b[bOff, n) + cin`. -/
theorem addN_spec (dst : Array UInt64) (dOff : Nat) (a : Array UInt64) (aOff : Nat)
    (b : Array UInt64) (bOff n : Nat) (cin : Bool) (hd : dOff + n < dst.size)
    (ha : aOff + n ≤ a.size) (hb : bOff + n ≤ b.size) :
    (addN dst dOff a aOff b bOff n cin hd ha hb).size = dst.size ∧
    (∀ j, j < dOff ∨ dOff + n < j →
      limbAt (addN dst dOff a aOff b bOff n cin hd ha hb) j = limbAt dst j) ∧
    (limbAt (addN dst dOff a aOff b bOff n cin hd ha hb) (dOff + n)).toNat ≤ 1 ∧
    natOfWindow (addN dst dOff a aOff b bOff n cin hd ha hb) dOff n +
        (limbAt (addN dst dOff a aOff b bOff n cin hd ha hb) (dOff + n)).toNat * (2 ^ 64) ^ n =
      natOfWindow a aOff n + natOfWindow b bOff n + cin.toNat := by
  have h := addNLoop_post a aOff b bOff n dOff ha hb n dst hd 0 (if cin then 1 else 0)
    (Nat.sub_zero n) (Nat.zero_le n) (by rw [toNat_bool01]; exact bool_toNat_le cin)
  unfold AddNPost at h
  rw [Nat.add_zero, Nat.add_zero, Nat.add_zero, Nat.sub_zero, toNat_bool01] at h
  exact h

/-- **The `n + 1` limbs `dst'[dOff, n + 1)` hold the sum** `a[aOff, n) + b[bOff, n) + cin`. -/
theorem natOfWindow_addN (dst : Array UInt64) (dOff : Nat) (a : Array UInt64) (aOff : Nat)
    (b : Array UInt64) (bOff n : Nat) (cin : Bool) (hd : dOff + n < dst.size)
    (ha : aOff + n ≤ a.size) (hb : bOff + n ≤ b.size) :
    natOfWindow (addN dst dOff a aOff b bOff n cin hd ha hb) dOff (n + 1) =
      natOfWindow a aOff n + natOfWindow b bOff n + cin.toNat := by
  obtain ⟨_, _, _, h⟩ := addN_spec dst dOff a aOff b bOff n cin hd ha hb
  rw [natOfWindow_succ_high, Nat.mul_comm ((2 ^ 64) ^ n)]
  exact h

/-! ## Carry propagation in place (`incLoop`) -/

theorem incLoop_step (dst : Array UInt64) (dOff m : Nat) (hd : dOff + m ≤ dst.size) (i : Nat)
    (hin : i < m) (hdi : dOff + i < dst.size)
    (hd' : dOff + m ≤
      (dst.set (dOff + i) (dst[dOff + i]'hdi + 1) hdi).size) :
    incLoop dst dOff m hd i =
      if dst[dOff + i]'hdi + 1 < dst[dOff + i]'hdi then
        incLoop (dst.set (dOff + i) (dst[dOff + i]'hdi + 1) hdi) dOff m hd' (i + 1)
      else dst.set (dOff + i) (dst[dOff + i]'hdi + 1) hdi := by
  unfold incLoop
  rw [show m - i = (m - (i + 1)) + 1 by omega, incLoopFuel, dite_eq_left hin]

/-- What `incLoop` from limb `i` establishes: the window `[dOff + i, dOff + m)` plus one, modulo its
size (the carry out `β`). -/
def IncPost (dst r : Array UInt64) (dOff m i : Nat) : Prop :=
  r.size = dst.size ∧
  (∀ j, j < dOff + i ∨ dOff + m ≤ j → limbAt r j = limbAt dst j) ∧
  ∃ β : Nat, β ≤ 1 ∧
    natOfWindow r (dOff + i) (m - i) + β * (2 ^ 64) ^ (m - i) =
      natOfWindow dst (dOff + i) (m - i) + 1

theorem incLoop_post (dOff m : Nat) :
    ∀ (k : Nat) (dst : Array UInt64) (hd : dOff + m ≤ dst.size) (i : Nat),
      m - i = k → i ≤ m → IncPost dst (incLoop dst dOff m hd i) dOff m i := by
  intro k
  induction k with
  | zero =>
    intro dst hd i hk _hi
    rw [incLoop, hk, incLoopFuel]
    unfold IncPost
    refine ⟨rfl, fun _ _ => rfl, 1, Nat.le_refl 1, ?_⟩
    rw [hk, natOfWindow_zero, Nat.pow_zero]
    all_goals omega
  | succ k ih =>
    intro dst hd i hk hi
    have hin : i < m := by omega
    have hdi : dOff + i < dst.size := by omega
    have hd' : dOff + m ≤ (dst.set (dOff + i) (dst[dOff + i]'hdi + 1) hdi).size := by
      rw [Array.size_set]; exact hd
    have hstep := inc_limb (dst[dOff + i]'hdi)
    have hm : m - i = (m - (i + 1)) + 1 := by omega
    have hdx : limbAt dst (dOff + i) = dst[dOff + i]'hdi := limbAt_of_lt hdi
    rw [incLoop_step dst dOff m hd i hin hdi hd']
    by_cases hw : dst[dOff + i]'hdi + 1 < dst[dOff + i]'hdi
    · rw [ite_eq_left hw]
      rw [ite_eq_left hw] at hstep
      have ih' := ih _ hd' (i + 1) (by omega) hin
      generalize hr : incLoop (dst.set (dOff + i) (dst[dOff + i]'hdi + 1) hdi) dOff m hd' (i + 1)
        = r at ih' ⊢
      unfold IncPost at ih' ⊢
      obtain ⟨hsize, hframe, β, hβ, hval⟩ := ih'
      refine ⟨by rw [hsize, Array.size_set], ?_, β, hβ, ?_⟩
      · intro j hj
        rw [hframe j (by omega)]
        exact limbAt_set_ne dst (dOff + i) _ hdi j (by omega)
      · have hri : limbAt r (dOff + i) = dst[dOff + i]'hdi + 1 := by
          rw [hframe (dOff + i) (by omega)]
          exact limbAt_set_self dst (dOff + i) _ hdi
        rw [add_succ_eq dOff i, natOfWindow_set_outside dst (dOff + i) _ hdi (dOff + i + 1)
          (m - (i + 1)) (Or.inl (by omega))] at hval
        rw [hm, natOfWindow_succ r, natOfWindow_succ dst, hri, hdx, mul_pow_succ]
        have h2 : 2 ^ 64 * (natOfWindow r (dOff + i + 1) (m - (i + 1)) +
            β * (2 ^ 64) ^ (m - (i + 1))) =
            2 ^ 64 * (natOfWindow dst (dOff + i + 1) (m - (i + 1)) + 1) := by rw [hval]
        rw [Nat.mul_add, Nat.mul_add] at h2
        omega
    · rw [ite_eq_right hw]
      rw [ite_eq_right hw] at hstep
      unfold IncPost
      refine ⟨Array.size_set .., ?_, 0, Nat.zero_le 1, ?_⟩
      · intro j hj
        exact limbAt_set_ne dst (dOff + i) _ hdi j (by omega)
      · rw [hm, natOfWindow_succ (dst.set (dOff + i) (dst[dOff + i]'hdi + 1) hdi),
          natOfWindow_succ dst, limbAt_set_self, hdx,
          natOfWindow_set_outside dst (dOff + i) _ hdi (dOff + i + 1) (m - (i + 1))
            (Or.inl (by omega))]
        all_goals omega

/-! ## `addNIn` -/

theorem addNInLoop_step (dst : Array UInt64) (dOff : Nat) (b : Array UInt64) (bOff n m : Nat)
    (hnm : n ≤ m) (hd : dOff + m ≤ dst.size) (hb : bOff + n ≤ b.size) (i : Nat) (c : UInt64)
    (hin : i < n) (hdi : dOff + i < dst.size) (hyb : bOff + i < b.size)
    (hd' : dOff + m ≤
      (dst.set (dOff + i) (IxMP.Word.addCarryLo (dst[dOff + i]'hdi) (b[bOff + i]'hyb) c) hdi).size) :
    addNInLoop dst dOff b bOff n m hnm hd hb i c =
      addNInLoop
        (dst.set (dOff + i) (IxMP.Word.addCarryLo (dst[dOff + i]'hdi) (b[bOff + i]'hyb) c) hdi) dOff b bOff
        n m hnm hd' hb (i + 1) (IxMP.Word.addCarryOut (dst[dOff + i]'hdi) (b[bOff + i]'hyb) c) := by
  unfold addNInLoop
  rw [show n - i = (n - (i + 1)) + 1 by omega, addNInLoopFuel, dite_eq_left hin]

/-- What the loop of `addNIn` from limb `i` establishes about its result `r`. -/
def AddInPost (dst r b : Array UInt64) (dOff bOff n m i : Nat) (c : UInt64) : Prop :=
  r.size = dst.size ∧
  (∀ j, j < dOff + i ∨ dOff + m ≤ j → limbAt r j = limbAt dst j) ∧
  ∃ β : Nat, β ≤ 1 ∧
    natOfWindow r (dOff + i) (m - i) + β * (2 ^ 64) ^ (m - i) =
      natOfWindow dst (dOff + i) (m - i) + natOfWindow b (bOff + i) (n - i) + c.toNat

theorem addNInLoop_post (b : Array UInt64) (bOff n m dOff : Nat) (hnm : n ≤ m)
    (hb : bOff + n ≤ b.size) :
    ∀ (k : Nat) (dst : Array UInt64) (hd : dOff + m ≤ dst.size) (i : Nat) (c : UInt64),
      n - i = k → i ≤ n → c.toNat ≤ 1 →
      AddInPost dst (addNInLoop dst dOff b bOff n m hnm hd hb i c) b dOff bOff n m i c := by
  intro k
  induction k with
  | zero =>
    intro dst hd i c hk hi hc
    have hin : i = n := by omega
    rw [addNInLoop, hk, addNInLoopFuel]
    by_cases hc0 : c = 0
    · rw [ite_eq_left hc0]
      unfold AddInPost
      refine ⟨rfl, fun _ _ => rfl, 0, Nat.zero_le 1, ?_⟩
      have h0 : c.toNat = 0 := by rw [hc0]; rfl
      rw [hk, natOfWindow_zero, h0]
      all_goals omega
    · rw [ite_eq_right hc0]
      have hc1 : c.toNat = 1 := by
        have hne : c.toNat ≠ 0 := fun h => hc0 (UInt64.toNat_inj.mp (by rw [h]; rfl))
        omega
      have hpost := incLoop_post dOff m (m - n) dst hd n rfl hnm
      unfold IncPost at hpost
      unfold AddInPost
      rw [hin, Nat.sub_self, natOfWindow_zero, Nat.add_zero, hc1]
      exact hpost
  | succ k ih =>
    intro dst hd i c hk hi hc
    have hin : i < n := by omega
    have hdi : dOff + i < dst.size := by omega
    have hyb : bOff + i < b.size := by omega
    have hd' : dOff + m ≤
        (dst.set (dOff + i) (IxMP.Word.addCarryLo (dst[dOff + i]'hdi) (b[bOff + i]'hyb) c) hdi).size := by
      rw [Array.size_set]; exact hd
    have hstep := addCarry_limb (dst[dOff + i]'hdi) (b[bOff + i]'hyb) c hc
    have ih' := ih _ hd' (i + 1) _ (by omega) hin hstep.2
    rw [addNInLoop_step dst dOff b bOff n m hnm hd hb i c hin hdi hyb hd']
    generalize hr : addNInLoop
        (dst.set (dOff + i) (IxMP.Word.addCarryLo (dst[dOff + i]'hdi) (b[bOff + i]'hyb) c) hdi)
      dOff b bOff n m hnm hd' hb (i + 1)
      (IxMP.Word.addCarryOut (dst[dOff + i]'hdi) (b[bOff + i]'hyb) c) = r
      at ih' ⊢
    unfold AddInPost at ih' ⊢
    obtain ⟨hsize, hframe, β, hβ, hval⟩ := ih'
    refine ⟨by rw [hsize, Array.size_set], ?_, β, hβ, ?_⟩
    · intro j hj
      rw [hframe j (by omega)]
      exact limbAt_set_ne dst (dOff + i) _ hdi j (by omega)
    · have hmi : m - i = (m - (i + 1)) + 1 := by omega
      have hni' : n - i = (n - (i + 1)) + 1 := by omega
      have hri : limbAt r (dOff + i) = IxMP.Word.addCarryLo (dst[dOff + i]'hdi) (b[bOff + i]'hyb) c := by
        rw [hframe (dOff + i) (by omega)]
        exact limbAt_set_self dst (dOff + i) _ hdi
      have hdx : limbAt dst (dOff + i) = dst[dOff + i]'hdi := limbAt_of_lt hdi
      have hby : limbAt b (bOff + i) = b[bOff + i]'hyb := limbAt_of_lt hyb
      rw [add_succ_eq dOff i, add_succ_eq bOff i, natOfWindow_set_outside dst (dOff + i) _ hdi
        (dOff + i + 1) (m - (i + 1)) (Or.inl (by omega))] at hval
      rw [hmi, hni', natOfWindow_succ r, natOfWindow_succ dst, natOfWindow_succ b, hri, hdx, hby,
        mul_pow_succ]
      have h2 : 2 ^ 64 * (natOfWindow r (dOff + i + 1) (m - (i + 1)) +
          β * (2 ^ 64) ^ (m - (i + 1))) =
          2 ^ 64 * (natOfWindow dst (dOff + i + 1) (m - (i + 1)) +
            natOfWindow b (bOff + i + 1) (n - (i + 1)) +
            (IxMP.Word.addCarryOut (dst[dOff + i]'hdi) (b[bOff + i]'hyb) c).toNat) := by rw [hval]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at h2
      have h3 := hstep.1
      omega

/-- **`addNIn` is addition modulo the window.** The result has the size of `dst`; outside
`dst[dOff, m)` it agrees with `dst`; and for some carry out `β ≤ 1`,
`dst'[dOff, m) + β · (2^64)^m = dst[dOff, m) + b[bOff, n) + cin`. -/
theorem addNIn_spec (dst : Array UInt64) (dOff : Nat) (b : Array UInt64) (bOff n m : Nat)
    (cin : Bool) (hnm : n ≤ m) (hd : dOff + m ≤ dst.size) (hb : bOff + n ≤ b.size) :
    (addNIn dst dOff b bOff n m cin hnm hd hb).size = dst.size ∧
    (∀ j, j < dOff ∨ dOff + m ≤ j →
      limbAt (addNIn dst dOff b bOff n m cin hnm hd hb) j = limbAt dst j) ∧
    ∃ β : Nat, β ≤ 1 ∧
      natOfWindow (addNIn dst dOff b bOff n m cin hnm hd hb) dOff m + β * (2 ^ 64) ^ m =
        natOfWindow dst dOff m + natOfWindow b bOff n + cin.toNat := by
  have h := addNInLoop_post b bOff n m dOff hnm hb n dst hd 0 (if cin then 1 else 0)
    (Nat.sub_zero n) (Nat.zero_le n) (by rw [toNat_bool01]; exact bool_toNat_le cin)
  unfold AddInPost at h
  rw [Nat.add_zero, Nat.add_zero, Nat.sub_zero, Nat.sub_zero, toNat_bool01] at h
  exact h

/-- **When the sum fits the window, `addNIn` leaves exactly the sum in it.** -/
theorem natOfWindow_addNIn (dst : Array UInt64) (dOff : Nat) (b : Array UInt64) (bOff n m : Nat)
    (cin : Bool) (hnm : n ≤ m) (hd : dOff + m ≤ dst.size) (hb : bOff + n ≤ b.size)
    (hlt : natOfWindow dst dOff m + natOfWindow b bOff n + cin.toNat < (2 ^ 64) ^ m) :
    natOfWindow (addNIn dst dOff b bOff n m cin hnm hd hb) dOff m =
      natOfWindow dst dOff m + natOfWindow b bOff n + cin.toNat := by
  obtain ⟨_, _, β, hβ, h⟩ := addNIn_spec dst dOff b bOff n m cin hnm hd hb
  rcases Nat.lt_or_ge β 1 with h0 | h1
  · have hβ0 : β = 0 := by omega
    rw [hβ0, Nat.zero_mul, Nat.add_zero] at h
    exact h
  · have hle : 1 * (2 ^ 64) ^ m ≤ β * (2 ^ 64) ^ m := Nat.mul_le_mul_right _ h1
    rw [Nat.one_mul] at hle
    omega

end IxMP.Mpn
