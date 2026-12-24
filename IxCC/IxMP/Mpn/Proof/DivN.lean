import IxMP.Mpn.DivN
import IxMP.Mpn.Proof.DivRow
import IxMP.Mpn.Proof.Div

/-!
# Long division is division (`IxMP.Mpn.Proof.DivN`)

* `qhat_spec`: the estimated digit is never below the true one: for a window `U` whose top three
  limbs are `u2 u1 u0`, over a divisor `B` whose top two limbs are `v1 v0` (`2^63 ≤ v1`), with
  `U < 2^64 B`, `U < ((qhat …) + 1) B`. (Knuth's theorem B, that it exceeds the true digit by at most
  two, is not needed for correctness: the add-back loop ends because the digit decreases.)
* `addBackLoop_post`: from `W + q B = U + dd (2^64)^n` and `U < (q + 1) B`, the add-back loop leaves the
  remainder `U - q' B < B` in the window and the digit `q'` above it.
* `divLoop_post`: the digit loop divides: with `Q` the digits and `R` the remainder,
  `Q B + R = u[0, k + n)` and `R < B`.
-/

set_option autoImplicit false

namespace IxMP.Mpn

local macro "somega" : tactic =>
  `(tactic| first
    | rfl
    | assumption
    | exact Nat.le_refl _
    | exact Nat.zero_le _
    | omega -splitDisjunctions -splitNatSub -splitNatAbs -splitMinMax
    | omega -splitDisjunctions
    | omega)


open IxMP.Spec

/-! ## The estimate -/

/-- `qhat` computes `divQ`/`divR` of `u2 u1` by `v1`, then Knuth's test as a borrow. -/
theorem qhat_eq (v1 v0 vinv u2 u1 u0 : UInt64) :
    qhat v1 v0 vinv u2 u1 u0 =
      (divQ v1 vinv u2 u1 - IxMP.Word.subBorrowOut (divR v1 vinv u2 u1)
        (IxMP.Word.mulWideHi (divQ v1 vinv u2 u1) v0)
        (IxMP.Word.subBorrowOut u0 (IxMP.Word.mulWideLo (divQ v1 vinv u2 u1) v0) 0)) +
      (IxMP.Word.subBorrowOut u2 v1 0 - 1) *
        ((divQ v1 vinv u2 u1 - IxMP.Word.subBorrowOut (divR v1 vinv u2 u1)
          (IxMP.Word.mulWideHi (divQ v1 vinv u2 u1) v0)
          (IxMP.Word.subBorrowOut u0 (IxMP.Word.mulWideLo (divQ v1 vinv u2 u1) v0) 0)) + 1) :=
  rfl

/-- The arithmetic select of `qhat`: `qb` when `lt = 1`, `2^64 - 1` when `lt = 0`. -/
theorem sel_toNat (qb lt : UInt64) (h : lt.toNat ≤ 1) :
    (qb + (lt - 1) * (qb + 1)).toNat = if lt.toNat = 1 then qb.toNat else 2 ^ 64 - 1 := by
  have hq := u64_toNat_lt qb
  have hl : (lt - 1).toNat = (2 ^ 64 - 1 + lt.toNat) % 2 ^ 64 := u64_toNat_sub lt 1
  have h1 : (qb + 1).toNat = (qb.toNat + 1) % 2 ^ 64 := UInt64.toNat_add qb 1
  rw [UInt64.toNat_add, UInt64.toNat_mul, h1]
  by_cases hlt : lt.toNat = 1
  · rw [ite_eq_left hlt]
    have h0 : (lt - 1).toNat = 0 := by rw [hl]; somega
    rw [h0, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt hq]
  · rw [ite_eq_right hlt]
    have h0 : (lt - 1).toNat = 18446744073709551615 := by rw [hl]; somega
    rw [h0]
    somega

/-- **Knuth's test as a double-word borrow**: the borrow out of `(r, u0) - (ph, pl)` is `1` exactly when
`r 2^64 + u0 < ph 2^64 + pl`. -/
theorem borrow2_spec (r u0 ph pl : UInt64) :
    (IxMP.Word.subBorrowOut r ph (IxMP.Word.subBorrowOut u0 pl 0)).toNat ≤ 1 ∧
    ((IxMP.Word.subBorrowOut r ph (IxMP.Word.subBorrowOut u0 pl 0)).toNat = 1 ↔
      r.toNat * 2 ^ 64 + u0.toNat < ph.toNat * 2 ^ 64 + pl.toNat) := by
  obtain ⟨h1, hb1⟩ := subBorrow_limb u0 pl 0 (by rw [UInt64.toNat_zero]; somega)
  obtain ⟨h2, hb2⟩ := subBorrow_limb r ph (IxMP.Word.subBorrowOut u0 pl 0) hb1
  have hl1 := u64_toNat_lt (IxMP.Word.subBorrowLo u0 pl 0)
  have hl2 := u64_toNat_lt (IxMP.Word.subBorrowLo r ph (IxMP.Word.subBorrowOut u0 pl 0))
  rw [UInt64.toNat_zero] at h1
  refine ⟨hb2, ⟨fun h => ?_, fun h => ?_⟩⟩
  · omega
  · omega

/-- The estimate without Knuth's correction is at least the digit. -/
theorem est_a (Q R V1 V0 X2 X1 X0 : Nat) (hs : Q * V1 + R = X2 * 2 ^ 64 + X1) (hR : R < V1)
    (hX0 : X0 < 2 ^ 64) :
    X0 + 2 ^ 64 * (X1 + 2 ^ 64 * X2) + 1 ≤ (Q + 1) * (V0 + 2 ^ 64 * V1) := by
  rw [Nat.mul_add (Q + 1) V0 (2 ^ 64 * V1), Nat.mul_left_comm (Q + 1) (2 ^ 64) V1,
    Nat.add_mul Q 1 V1, Nat.one_mul]
  somega

/-- With Knuth's test true, the estimate less one is still at least the digit. -/
theorem est_b (Q R V1 V0 X2 X1 X0 : Nat) (hs : Q * V1 + R = X2 * 2 ^ 64 + X1)
    (ht : R * 2 ^ 64 + X0 < Q * V0) :
    X0 + 2 ^ 64 * (X1 + 2 ^ 64 * X2) + 1 ≤ Q * (V0 + 2 ^ 64 * V1) := by
  rw [Nat.mul_add Q V0 (2 ^ 64 * V1), Nat.mul_left_comm Q (2 ^ 64) V1]
  somega

/-- Scaling the top-limb bound to the whole window and divisor. -/
theorem est_scale (U P T q Bt B : Nat) (hU : U < P * T) (hT : T ≤ q * Bt) (hB : P * Bt ≤ B) :
    U < q * B := by
  have h1 := Nat.mul_le_mul_left P hT
  have h2 : P * (q * Bt) = q * (P * Bt) := Nat.mul_left_comm P q Bt
  have h3 := Nat.mul_le_mul_left q hB
  somega

/-- **The estimated digit is never too small.** `P` is the weight of the third limb from the top
(`(2^64)^(n - 2)`), `B` the divisor, `U` the window. -/
theorem qhat_spec (v1 v0 u2 u1 u0 : UInt64) (hv : 2 ^ 63 ≤ v1.toNat) (P B U : Nat)
    (hB : P * (v0.toNat + 2 ^ 64 * v1.toNat) ≤ B)
    (hU : U < P * (u0.toNat + 2 ^ 64 * (u1.toNat + 2 ^ 64 * u2.toNat) + 1))
    (hUB : U < 2 ^ 64 * B) :
    U < ((qhat v1 v0 (recip v1) u2 u1 u0).toNat + 1) * B := by
  obtain ⟨hv1, hv2⟩ := recip_spec v1 hv
  have hu0l := u64_toNat_lt u0
  have hlt := IxMP.Word.subBorrowOut_toNat u2 v1 0
  rw [carryOf_zero_word, Nat.add_zero] at hlt
  have hlt1 : (IxMP.Word.subBorrowOut u2 v1 0).toNat ≤ 1 := by rw [hlt]; split <;> somega
  rw [qhat_eq, sel_toNat _ _ hlt1, hlt]
  by_cases hc : u2.toNat < v1.toNat
  · rw [ite_eq_left hc, ite_eq_left rfl]
    obtain ⟨hstep, hrem⟩ := div_limb v1 (recip v1) u2 u1 hv hv1 hv2 hc
    generalize divQ v1 (recip v1) u2 u1 = qa at hstep ⊢
    generalize divR v1 (recip v1) u2 u1 = ra at hstep hrem ⊢
    obtain ⟨hb1, hb2⟩ := borrow2_spec ra u0 (IxMP.Word.mulWideHi qa v0)
      (IxMP.Word.mulWideLo qa v0)
    have hmw := IxMP.Word.mulWide_spec qa v0
    generalize IxMP.Word.subBorrowOut ra (IxMP.Word.mulWideHi qa v0)
      (IxMP.Word.subBorrowOut u0 (IxMP.Word.mulWideLo qa v0) 0) = bh at hb1 hb2 ⊢
    generalize (IxMP.Word.mulWideHi qa v0).toNat = ph at hb2 hmw
    generalize (IxMP.Word.mulWideLo qa v0).toNat = pl at hb2 hmw
    have hqal := u64_toNat_lt qa
    by_cases hbh : bh.toNat = 1
    · have ht : ra.toNat * 2 ^ 64 + u0.toNat < qa.toNat * v0.toNat := by
        have := hb2.mp hbh
        somega
      have hq1 : 1 ≤ qa.toNat := by
        rcases Nat.eq_zero_or_pos qa.toNat with h0 | h0
        · rw [h0, Nat.zero_mul] at ht
          somega
        · exact h0
      have hsub : (qa - bh).toNat = qa.toNat - 1 := by
        rw [u64_toNat_sub, hbh]
        somega
      rw [hsub, Nat.sub_add_cancel hq1]
      exact est_scale U P _ qa.toNat _ B hU
        (est_b qa.toNat ra.toNat v1.toNat v0.toNat u2.toNat u1.toNat u0.toNat hstep ht) hB
    · have hbh0 : bh.toNat = 0 := by somega
      have hsub : (qa - bh).toNat = qa.toNat := by
        rw [u64_toNat_sub, hbh0]
        somega
      rw [hsub]
      exact est_scale U P _ (qa.toNat + 1) _ B hU
        (est_a qa.toNat ra.toNat v1.toNat v0.toNat u2.toNat u1.toNat u0.toNat hstep hrem hu0l) hB
  · rw [ite_eq_right hc, ite_eq_right (show ¬ (0 : Nat) = 1 by decide),
      Nat.sub_add_cancel (show 1 ≤ 2 ^ 64 by somega)]
    exact hUB

/-! ## Windows by their top limbs -/

/-- The top three limbs of an `(n + 1)`-limb window, `2 ≤ n`. -/
theorem natOfWindow_top3 (a : Array UInt64) (off n : Nat) (hn : 2 ≤ n) :
    natOfWindow a off (n + 1) = natOfWindow a off (n - 2) + (2 ^ 64) ^ (n - 2) *
      ((limbAt a (off + n - 2)).toNat + 2 ^ 64 * ((limbAt a (off + n - 1)).toNat +
        2 ^ 64 * (limbAt a (off + n)).toNat)) := by
  have e : n + 1 = (n - 2) + (0 + 1 + 1 + 1) := by somega
  rw [e, natOfWindow_add a off (n - 2) (0 + 1 + 1 + 1),
    natOfWindow_succ a (off + (n - 2)) (0 + 1 + 1), natOfWindow_succ a (off + (n - 2) + 1) (0 + 1),
    natOfWindow_succ a (off + (n - 2) + 1 + 1) 0, natOfWindow_zero]
  have i1 : off + (n - 2) = off + n - 2 := by somega
  have i2 : off + n - 2 + 1 = off + n - 1 := by somega
  have i3 : off + n - 1 + 1 = off + n := by somega
  rw [i1, i2, i3]
  simp only [Nat.mul_zero, Nat.add_zero]

/-- The top two limbs of an `n`-limb window from `0`, `2 ≤ n`. -/
theorem natOfWindow_top2 (a : Array UInt64) (n : Nat) (hn : 2 ≤ n) :
    natOfWindow a 0 n = natOfWindow a 0 (n - 2) + (2 ^ 64) ^ (n - 2) *
      ((limbAt a (n - 2)).toNat + 2 ^ 64 * (limbAt a (n - 1)).toNat) := by
  have e : n = (n - 2) + (0 + 1 + 1) := by somega
  conv => lhs; rw [e]
  rw [natOfWindow_add a 0 (n - 2) (0 + 1 + 1), natOfWindow_succ a (0 + (n - 2)) (0 + 1),
    natOfWindow_succ a (0 + (n - 2) + 1) 0, natOfWindow_zero, Nat.mul_zero, Nat.add_zero,
    Nat.zero_add (n - 2)]
  have i2 : n - 2 + 1 = n - 1 := by somega
  rw [i2]

/-! ## Add-back -/

private theorem addBackInner_add (j : Nat) (b : Array UInt64) (f1 f2 : Nat)
    (u : Array UInt64) (q dd : UInt64) :
    let r := addBackInner j b f1 u q dd
    addBackInner j b f2 r.1 r.2.1 r.2.2 = addBackInner j b (f1 + f2) u q dd := by
  induction f1 generalizing u q dd with
  | zero => simp [addBackInner]
  | succ f1 ih =>
    simp only [Nat.succ_add, addBackInner]
    split
    · rename_i h
      clear ih
      induction f2 with
      | zero => rfl
      | succ f2 _ => simp only [addBackInner, h, ↓reduceIte]
    · exact ih _ _ _

private theorem addBackInner_eq_of_stop (j : Nat) (b : Array UInt64) (f : Nat)
    (u : Array UInt64) (q dd : UInt64) (h : (dd == 0 || q == 0) = true) :
    addBackInner j b f u q dd = (u, q, dd) := by
  cases f with
  | zero => rfl
  | succ f =>
    simp only [addBackInner]
    split
    · rfl
    · rename_i hn; simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h hn; exact absurd h hn

private theorem addBackOuter_inner (j : Nat) (b : Array UInt64) (chunk hi : Nat)
    (u : Array UInt64) (q dd : UInt64) :
    addBackOuter j b chunk hi u q dd =
      let r := addBackInner j b (hi * chunk) u q dd
      if r.2.2 = 0 then if h : j + b.size < r.1.size then r.1.set (j + b.size) r.2.1 h else r.1
      else r.1 := by
  induction hi generalizing u q dd with
  | zero => dsimp only [addBackOuter]; rw [Nat.zero_mul]; rfl
  | succ hi ih =>
    rw [addBackOuter]
    by_cases hd : dd = 0
    · rw [ite_eq_left hd]; dsimp only
      rw [addBackInner_eq_of_stop j b _ u q dd (by simp [hd])]
      simp [hd]
    · by_cases hq : q = 0
      · rw [ite_eq_right hd, ite_eq_left hq]; dsimp only
        rw [addBackInner_eq_of_stop j b _ u q dd (by simp [hq])]
        simp [hd]
      · rw [ite_eq_right hd, ite_eq_right hq]
        dsimp only
        rw [ih, addBackInner_add, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem u64_split32 (q : UInt64) :
    q.toUInt32.toNat + (q >>> 32).toUInt32.toNat * 4294967296 = q.toNat := by
  have hqlt : q.toNat < 2 ^ 64 := u64_toNat_lt q
  rw [UInt64.toNat_toUInt32, UInt64.toNat_toUInt32, IxMP.Word.toNat_shr q 32 (by decide)]
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hc : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  have hdivlt : q.toNat / 2 ^ 32 < 2 ^ 32 :=
    Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hqlt)
  rw [Nat.mod_eq_of_lt hdivlt, ← hc, Nat.mul_comm, Nat.mod_add_div]

theorem addBackLoop_eq_inner_gen (u : Array UInt64) (j : Nat) (b : Array UInt64)
    (chunk : Nat) (q dd : UInt64)
    (hsplit : q.toUInt32.toNat + (q >>> 32).toUInt32.toNat * chunk = q.toNat) :
    (if dd = 0 then if h : j + b.size < u.size then u.set (j + b.size) q h else u
     else if q = 0 then u
     else
       let r := addBackInner j b q.toUInt32.toNat u q dd
       addBackOuter j b chunk (q >>> 32).toUInt32.toNat r.1 r.2.1 r.2.2) =
      let r := addBackInner j b q.toNat u q dd
      if r.2.2 = 0 then if h : j + b.size < r.1.size then r.1.set (j + b.size) r.2.1 h else r.1
      else r.1 := by
  by_cases hd : dd = 0
  · rw [ite_eq_left hd]; dsimp only
    rw [addBackInner_eq_of_stop j b _ u q dd (Bool.or_eq_true_iff.mpr (Or.inl (beq_iff_eq.mpr hd)))]
    rw [ite_eq_left hd]
  · by_cases hq : q = 0
    · rw [ite_eq_right hd, ite_eq_left hq]; dsimp only
      rw [addBackInner_eq_of_stop j b _ u q dd (Bool.or_eq_true_iff.mpr (Or.inr (beq_iff_eq.mpr hq)))]
      rw [ite_eq_right hd]
    · rw [ite_eq_right hd, ite_eq_right hq]
      dsimp only
      rw [addBackOuter_inner, addBackInner_add, hsplit]

theorem addBackLoop_eq_inner (u : Array UInt64) (j : Nat) (b : Array UInt64) (q dd : UInt64) :
    addBackLoop u j b q dd =
      let r := addBackInner j b q.toNat u q dd
      if r.2.2 = 0 then if h : j + b.size < r.1.size then r.1.set (j + b.size) r.2.1 h else r.1
      else r.1 :=
  addBackLoop_eq_inner_gen u j b 4294967296 q dd (u64_split32 q)

theorem addBackLoop_done (u : Array UInt64) (j : Nat) (b : Array UInt64) (q : UInt64)
    (h : j + b.size < u.size) : addBackLoop u j b q 0 = u.set (j + b.size) q h := by
  rw [addBackLoop, ite_eq_left rfl, dite_eq_left h]

theorem addBackLoop_step (u : Array UInt64) (j : Nat) (b : Array UInt64) (q dd : UInt64)
    (hd : ¬ dd = 0) (hq : ¬ q = 0) :
    addBackLoop u j b q dd =
      addBackLoop (addRow u j b) j b (q - 1) (dd - limbAt (addRow u j b) (j + b.size)) := by
  rw [addBackLoop_eq_inner, addBackLoop_eq_inner]
  have hne : q.toNat ≠ 0 := fun h => hq (UInt64.toNat_inj.mp (h.trans UInt64.toNat_zero.symm))
  have hqm : (q - 1).toNat = q.toNat - 1 := by
    rw [UInt64.toNat_sub, show (1 : UInt64).toNat = 1 from rfl]; have := u64_toNat_lt q; somega
  have hqs : q.toNat = (q - 1).toNat + 1 := by somega
  have hstep : addBackInner j b q.toNat u q dd =
      addBackInner j b (q - 1).toNat (addRow u j b) (q - 1)
        (dd - limbAt (addRow u j b) (j + b.size)) := by
    rw [hqs, addBackInner, ite_eq_right (by simp [hd, hq])]
    rfl
  dsimp only
  rw [hstep]

/-- What the add-back loop at position `j` establishes about its result `r`, for the window value
`U`: the remainder in `r[j, j + b.size)`, below `b`, and the digit in `r[j + b.size]`. -/
def AddBackPost (u r b : Array UInt64) (j U : Nat) : Prop :=
  r.size = u.size ∧
  (∀ i, i < j ∨ j + b.size < i → limbAt r i = limbAt u i) ∧
  natOfWindow r j b.size + (limbAt r (j + b.size)).toNat * natOfWindow b 0 b.size = U ∧
  natOfWindow r j b.size < natOfWindow b 0 b.size

theorem addBack_done_post (b : Array UInt64) (j : Nat) (u : Array UInt64) (q : UInt64) (U : Nat)
    (hj : j + b.size < u.size)
    (hval : natOfWindow u j b.size + q.toNat * natOfWindow b 0 b.size = U)
    (hlt : U < (q.toNat + 1) * natOfWindow b 0 b.size) :
    AddBackPost u (addBackLoop u j b q 0) b j U := by
  rw [addBackLoop_done u j b q hj]
  have hw : natOfWindow (u.set (j + b.size) q hj) j b.size = natOfWindow u j b.size :=
    natOfWindow_set_outside u (j + b.size) q hj j b.size (Or.inr (Nat.le_refl _))
  refine ⟨Array.size_set .., ?_, ?_, ?_⟩
  · intro i hi
    exact limbAt_set_ne u (j + b.size) q hj i (by somega)
  · rw [hw, limbAt_set_self]
    exact hval
  · rw [hw]
    rw [Nat.add_mul, Nat.one_mul] at hlt
    somega

/-- **The add-back loop.** From `W + q B = U + dd (2^64)^n` (the window after the row and its deficit)
and `U < (q + 1) B`, it leaves `U = R + q' B` with `R < B` in the window and `q'` above it. -/
theorem addBackLoop_post (b : Array UInt64) (j : Nat) :
    ∀ (f : Nat) (u : Array UInt64) (q dd : UInt64) (U : Nat), q.toNat = f →
      j + b.size < u.size →
      natOfWindow u j b.size + q.toNat * natOfWindow b 0 b.size =
        U + dd.toNat * (2 ^ 64) ^ b.size →
      U < (q.toNat + 1) * natOfWindow b 0 b.size →
      AddBackPost u (addBackLoop u j b q dd) b j U := by
  intro f
  induction f with
  | zero =>
    intro u q dd U hf hj hval hlt
    by_cases hd : dd = 0
    · subst hd
      rw [UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero] at hval
      exact addBack_done_post b j u q U hj hval hlt
    · exfalso
      have hdd : 1 ≤ dd.toNat := by
        have : dd.toNat ≠ 0 := fun h => hd (UInt64.toNat_inj.mp (h.trans UInt64.toNat_zero.symm))
        somega
      have hW := natOfWindow_lt u j b.size
      have hle := Nat.le_mul_of_pos_left ((2 ^ 64) ^ b.size) hdd
      rw [hf, Nat.zero_mul, Nat.add_zero] at hval
      somega
  | succ f ih =>
    intro u q dd U hf hj hval hlt
    by_cases hd : dd = 0
    · subst hd
      rw [UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero] at hval
      exact addBack_done_post b j u q U hj hval hlt
    · have hq : ¬ q = 0 := by
        intro h
        rw [h, UInt64.toNat_zero] at hf
        somega
      have hdd : 1 ≤ dd.toNat := by
        have : dd.toNat ≠ 0 := fun h => hd (UInt64.toNat_inj.mp (h.trans UInt64.toNat_zero.symm))
        somega
      obtain ⟨hsz, hfr, hk1, hadd⟩ := addRow_spec u j b hj
      have hj' : j + b.size < (addRow u j b).size := by rw [hsz]; exact hj
      rw [addBackLoop_step u j b q dd hd hq]
      have hql := u64_toNat_lt q
      have hq1 : (q - 1).toNat = f := by
        rw [u64_toNat_sub]
        show (2 ^ 64 - 1 + q.toNat) % 2 ^ 64 = f
        somega
      have hdk : (dd - limbAt (addRow u j b) (j + b.size)).toNat =
          dd.toNat - (limbAt (addRow u j b) (j + b.size)).toNat := by
        rw [u64_toNat_sub]
        have := u64_toNat_lt dd
        somega
      have hW := natOfWindow_lt u j b.size
      have hle := Nat.le_mul_of_pos_left ((2 ^ 64) ^ b.size) hdd
      have hkm := Nat.mul_le_mul_right ((2 ^ 64) ^ b.size)
        (show (limbAt (addRow u j b) (j + b.size)).toNat ≤ dd.toNat by somega)
      rw [hf, Nat.add_mul, Nat.one_mul] at hval
      have ih' := ih (addRow u j b) (q - 1) (dd - limbAt (addRow u j b) (j + b.size)) U hq1 hj'
        (by rw [hq1, hdk, Nat.sub_mul]; somega)
        (by rw [hq1, Nat.add_mul, Nat.one_mul]; somega)
      obtain ⟨h1, h2, h3, h4⟩ := ih'
      exact ⟨by rw [h1, hsz], fun i hi => by rw [h2 i hi, hfr i hi], h3, h4⟩

/-! ## The digit loop -/

theorem divLoop_succ (u b : Array UInt64) (vinv : UInt64) (k : Nat) (h1 : k + b.size < u.size)
    (h2 : 2 ≤ b.size) (q : UInt64)
    (hq : q = qhat (limbAt b (b.size - 1)) (limbAt b (b.size - 2)) vinv (limbAt u (k + b.size))
      (limbAt u (k + b.size - 1)) (limbAt u (k + b.size - 2))) :
    divLoop u b vinv (k + 1) =
      divLoop (addBackLoop (subMulRow u k b q) k b q
        (limbAt (subMulRow u k b q) (k + b.size) - limbAt u (k + b.size))) b vinv k := by
  have hb1 : b.size - 1 < b.size := by somega
  have hb2 : b.size - 2 < b.size := by somega
  have hu1 : k + b.size - 1 < u.size := by somega
  have hu0 : k + b.size - 2 < u.size := by somega
  rw [limbAt_of_lt hb1, limbAt_of_lt hb2, limbAt_of_lt h1, limbAt_of_lt hu1,
    limbAt_of_lt hu0] at hq
  rw [hq, limbAt_of_lt h1, divLoop, dite_eq_left h1, dite_eq_left h2]
  all_goals rfl

/-- What the digit loop from `k` establishes about its result `res`: the digits in
`res[b.size, b.size + k)`, the remainder in `res[0, b.size)`, the limbs from `k + b.size` on
unchanged. -/
def DivLoopPost (u b res : Array UInt64) (k : Nat) : Prop :=
  res.size = u.size ∧
  (∀ i, k + b.size ≤ i → limbAt res i = limbAt u i) ∧
  natOfWindow res b.size k * natOfWindow b 0 b.size + natOfWindow res 0 b.size =
    natOfWindow u 0 (k + b.size) ∧
  natOfWindow res 0 b.size < natOfWindow b 0 b.size

/-- **The digit loop divides.** For a normalized `b` (`2 ≤ b.size`, top limb at least `2^63`) and a
working array `u` whose top `b.size` limbs below position `k + b.size` are less than `b`: with
`Q = res[b.size, b.size + k)` and `R = res[0, b.size)`, `Q b + R = u[0, k + b.size)` and `R < b`. -/
theorem divLoop_post (b : Array UInt64) (h2 : 2 ≤ b.size)
    (hv : 2 ^ 63 ≤ (limbAt b (b.size - 1)).toNat) :
    ∀ (k : Nat) (u : Array UInt64), k + b.size ≤ u.size →
      natOfWindow u k b.size < natOfWindow b 0 b.size →
      DivLoopPost u b (divLoop u b (recip (limbAt b (b.size - 1))) k) k := by
  intro k
  induction k with
  | zero =>
    intro u _ hpre
    rw [divLoop]
    refine ⟨rfl, fun i _ => rfl, ?_, hpre⟩
    rw [natOfWindow_zero, Nat.zero_mul, Nat.zero_add, Nat.zero_add]
  | succ k ih =>
    intro u hk hpre
    have h1 : k + b.size < u.size := by somega
    have hBlt := natOfWindow_lt b 0 b.size
    -- the estimate
    have hBt := natOfWindow_top2 b b.size h2
    have hUt := natOfWindow_top3 u k b.size h2
    have hUlow := natOfWindow_lt u k (b.size - 2)
    have hUs := natOfWindow_succ u k b.size
    have hu := u64_toNat_lt (limbAt u k)
    have hq := qhat_spec (limbAt b (b.size - 1)) (limbAt b (b.size - 2)) (limbAt u (k + b.size))
      (limbAt u (k + b.size - 1)) (limbAt u (k + b.size - 2)) hv ((2 ^ 64) ^ (b.size - 2))
      (natOfWindow b 0 b.size) (natOfWindow u k (b.size + 1)) (by somega)
      (by rw [Nat.mul_add, Nat.mul_one]; somega) (by somega)
    generalize hqd : qhat (limbAt b (b.size - 1)) (limbAt b (b.size - 2))
      (recip (limbAt b (b.size - 1))) (limbAt u (k + b.size)) (limbAt u (k + b.size - 1))
      (limbAt u (k + b.size - 2)) = q at hq
    rw [divLoop_succ u b _ k h1 h2 q hqd.symm]
    -- the row
    obtain ⟨hs1, hf1, hv1⟩ := subMulRow_spec u k b q h1
    have hU2 := natOfWindow_succ_high u k b.size
    generalize hu' : subMulRow u k b q = u' at hs1 hf1 hv1 ⊢
    have hk' : k + b.size < u'.size := by rw [hs1]; exact h1
    have hcl := u64_toNat_lt (limbAt u' (k + b.size))
    generalize hUv : natOfWindow u k (b.size + 1) = U at hq hU2
    generalize hBv : natOfWindow b 0 b.size = B at hq hv1 hBlt hpre
    generalize hPn : (2 ^ 64) ^ b.size = Pn at hv1 hU2 hBlt
    generalize hW : natOfWindow u k b.size = W at hv1 hU2
    generalize hW' : natOfWindow u' k b.size = W' at hv1
    generalize hc : (limbAt u' (k + b.size)).toNat = c at hv1 hcl
    generalize hu2 : (limbAt u (k + b.size)).toNat = u2 at hU2
    rw [Nat.mul_comm B q.toNat, Nat.mul_comm c Pn] at hv1
    have hqB : U < q.toNat * B + B := by
      have h := hq
      rw [Nat.add_mul, Nat.one_mul] at h
      exact h
    have hc2 : u2 ≤ c := by
      have hlt : Pn * u2 < Pn * (c + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        somega
      have := Nat.lt_of_mul_lt_mul_left hlt
      somega
    have hdd : (limbAt u' (k + b.size) - limbAt u (k + b.size)).toNat = c - u2 := by
      rw [u64_toNat_sub, hc, hu2]
      somega
    have hcm := Nat.mul_le_mul_left Pn hc2
    -- the add-back
    have hab := addBackLoop_post b k q.toNat u' q
      (limbAt u' (k + b.size) - limbAt u (k + b.size)) U rfl hk'
      (by rw [hW', hBv, hdd, hPn, Nat.sub_mul, Nat.mul_comm c Pn, Nat.mul_comm u2 Pn]; somega)
      (by rw [hBv]; exact hq)
    obtain ⟨hs2, hf2, hv2, hlt2⟩ := hab
    generalize hu'' : addBackLoop u' k b q (limbAt u' (k + b.size) - limbAt u (k + b.size)) = u''
      at hs2 hf2 hv2 hlt2 ⊢
    -- the remaining digits
    have ih' := ih u'' (by rw [hs2, hs1]; somega) hlt2
    generalize hres : divLoop u'' b (recip (limbAt b (b.size - 1))) k = res at ih' ⊢
    unfold DivLoopPost at ih' ⊢
    obtain ⟨hs3, hf3, hv3, hlt3⟩ := ih'
    refine ⟨by rw [hs3, hs2, hs1], ?_, ?_, hlt3⟩
    · intro i hi
      rw [hf3 i (by somega), hf2 i (Or.inr (by somega)), hf1 i (Or.inr (by somega))]
    · have hlow : natOfWindow u'' 0 k = natOfWindow u 0 k := by
        apply natOfWindow_congr
        intro i hi
        rw [hf2 (0 + i) (Or.inl (by somega)), hf1 (0 + i) (Or.inl (by somega))]
      have hdig : limbAt res (b.size + k) = limbAt u'' (k + b.size) := by
        rw [hf3 (b.size + k) (by somega), Nat.add_comm]
      have e1 := natOfWindow_add u'' 0 k b.size
      have e2 := natOfWindow_add u 0 k (b.size + 1)
      rw [Nat.zero_add, hlow] at e1
      rw [Nat.zero_add, hUv] at e2
      rw [natOfWindow_succ_high res b.size k, hdig,
        show k + 1 + b.size = k + (b.size + 1) by somega, e2, ← hv2,
        Nat.add_mul (natOfWindow res b.size k), Nat.mul_assoc ((2 ^ 64) ^ k),
        Nat.mul_add ((2 ^ 64) ^ k)]
      rw [e1] at hv3
      somega

end IxMP.Mpn
