import IxMP.Mpn.Work
import IxMP.Mpn.Proof.Limb
import IxMP.Mpn.Proof.Window
import IxMP.Mpn.Proof.Mul
import IxMP.Mpn.Proof.Cmp

/-!
# The work-buffer kernels compute what they say (`IxMP.Mpn.Proof.Work`)

Windowed value equations for the kernels of `IxMP.Mpn.Work`, over `IxMP.Spec.natOfWindow` and
`IxMP.Spec.limbAt`, each with the size of the result and the frame (the limbs outside the written
window are unchanged). Every operand window is a window of the same array as the destination. The
hypotheses `d ≤ a ∨ e ≤ d` say that the loop never reads a limb it has already written (the
destination starts at or below the source, or above its end).

The loop invariants are suffix statements over the number `n` of limbs left, proved by induction
with every running index generalized; each step first rewrites the loop by an explicit unfolding
equation (`…_step`).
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

/-- Two arrays that agree on a window give it the same value. -/
theorem natOfWindow_eq_of_agree {r w : Array UInt64} {lo len : Nat}
    (h : ∀ j, lo ≤ j → j < lo + len → limbAt r j = limbAt w j) :
    natOfWindow r lo len = natOfWindow w lo len :=
  natOfWindow_congr (fun i hi => h (lo + i) (by somega) (by somega))

/-- Writing one limb outside a window leaves the window's value unchanged (a restatement of
`natOfWindow_set_outside` with the hypothesis in the form the loops produce). -/
theorem natOfWindow_set_of_le_or (w : Array UInt64) (p : Nat) (v : UInt64) (hp : p < w.size)
    (off len : Nat) (h : p < off ∨ off + len ≤ p) :
    natOfWindow (w.set p v hp) off len = natOfWindow w off len :=
  natOfWindow_set_outside w p v hp off len h

/-! ## `copyW` -/

theorem copyW_step (w : Array UInt64) (d a e : Nat) (hae : a < e) (hd : d < w.size)
    (ha : a < w.size) : copyW w d a e = copyW (w.set d w[a] hd) (d + 1) (a + 1) e := by
  conv => lhs; rw [copyW]
  rw [ite_eq_left hae, dite_eq_left hd, dite_eq_left ha]

/-- **`copyW` copies**: `w'[d, n) = w[a, n)`, the rest of `w` unchanged, for a destination at or
below the source or above its end. -/
theorem copyW_spec : ∀ (n : Nat) (w : Array UInt64) (d a e : Nat), e = a + n →
    d + n ≤ w.size → e ≤ w.size → (d ≤ a ∨ e ≤ d) →
    (copyW w d a e).size = w.size ∧
    (∀ j, j < d ∨ d + n ≤ j → limbAt (copyW w d a e) j = limbAt w j) ∧
    natOfWindow (copyW w d a e) d n = natOfWindow w a n := by
  intro n
  induction n with
  | zero =>
    intro w d a e he _ _ _
    have hn : ¬ a < e := by somega
    rw [copyW, ite_eq_right hn]
    exact ⟨rfl, fun _ _ => rfl, rfl⟩
  | succ n ih =>
    intro w d a e he hd hea hdis
    have hlt : a < e := by somega
    have hd' : d < w.size := by somega
    have ha' : a < w.size := by somega
    rw [copyW_step w d a e hlt hd' ha']
    have hs : (w.set d w[a] hd').size = w.size := Array.size_set ..
    obtain ⟨h1, h2, h3⟩ := ih (w.set d w[a] hd') (d + 1) (a + 1) e (by somega) (by rw [hs]; somega)
      (by rw [hs]; somega) (by somega)
    refine ⟨by rw [h1, hs], ?_, ?_⟩
    · intro j hj
      rw [h2 j (by somega)]
      exact limbAt_set_ne w d _ hd' j (by somega)
    · have hrd : limbAt (copyW (w.set d w[a] hd') (d + 1) (a + 1) e) d = w[a] := by
        rw [h2 d (by somega)]
        exact limbAt_set_self w d _ hd'
      rw [natOfWindow_succ, natOfWindow_succ, h3, hrd, limbAt_of_lt ha',
        natOfWindow_set_of_le_or w d _ hd' (a + 1) n (by somega)]

/-! ## `addW` -/

theorem addWFast_eq_loop (d a b e : Nat) :
    ∀ (k : Nat) (w : Array UInt64) (i : Nat) (c : UInt64)
      (hd : d + (e - a) < w.size) (ha : a + (e - a) ≤ w.size) (hb : b + (e - a) ≤ w.size),
      (e - a) - i = k → i ≤ e - a →
      addWFast w d a b (e - a) hd ha hb i c = addWLoop w (d + i) (a + i) (b + i) e c
  | 0, w, i, c, hd, ha, hb, hk, hi => by
    have hni : ¬ i < e - a := by somega
    have hna : ¬ a + i < e := by somega
    have hdi : i = e - a := by somega
    have hd' : d + i < w.size := by somega
    rw [addWFast, hk, addWFastFuel, addWLoop, ite_eq_right hna, dite_eq_left hd']
    simp only [hdi]
  | k + 1, w, i, c, hd, ha, hb, hk, hi => by
    have hin : i < e - a := by somega
    have hae : a + i < e := by somega
    have hdi : d + i < w.size := by somega
    have hai : a + i < w.size := by somega
    have hbi : b + i < w.size := by somega
    rw [addWFast, hk, addWFastFuel, dite_eq_left hin, addWLoop, ite_eq_left hae, dite_eq_left hdi,
      dite_eq_left hai, dite_eq_left hbi]
    have hrec := addWFast_eq_loop d a b e k
      (w.set (d + i) (IxMP.Word.addCarryLo (w[a + i]'hai) (w[b + i]'hbi) c) hdi)
      (i + 1) (IxMP.Word.addCarryOut (w[a + i]'hai) (w[b + i]'hbi) c)
      (by rw [Array.size_set]; exact hd) (by rw [Array.size_set]; exact ha)
      (by rw [Array.size_set]; exact hb) (by somega) hin
    rw [addWFast, show e - a - (i + 1) = k by somega] at hrec
    simpa only [Nat.add_assoc] using hrec

theorem addW_eq_loop (w : Array UInt64) (d a b e : Nat) (c : UInt64) :
    addW w d a b e c = addWLoop w d a b e c := by
  unfold addW
  dsimp only
  split
  · split
    · split
      · exact addWFast_eq_loop d a b e (e - a) w 0 c ‹_› ‹_› ‹_› (Nat.sub_zero _) (Nat.zero_le _)
      · rfl
    · rfl
  · rfl

theorem addW_step (w : Array UInt64) (d a b e : Nat) (c : UInt64) (hae : a < e) (hd : d < w.size)
    (ha : a < w.size) (hb : b < w.size) :
    addW w d a b e c =
      addW (w.set d (IxMP.Word.addCarryLo w[a] w[b] c) hd) (d + 1) (a + 1) (b + 1) e
        (IxMP.Word.addCarryOut w[a] w[b] c) := by
  rw [addW_eq_loop, addW_eq_loop]
  conv => lhs; rw [addWLoop]
  rw [ite_eq_left hae, dite_eq_left hd, dite_eq_left ha, dite_eq_left hb]

/-- **`addW` adds two windows**: `w'[d, n) + carry · (2^64)^n = w[a, n) + w[b, n) + c`, the carry
(0 or 1) in `w'[d + n]`, the rest unchanged. -/
theorem addW_spec : ∀ (n : Nat) (w : Array UInt64) (d a b e : Nat) (c : UInt64), e = a + n →
    c.toNat ≤ 1 → d + n < w.size → e ≤ w.size → b + n ≤ w.size → (d ≤ a ∨ e ≤ d) →
    (d ≤ b ∨ b + n ≤ d) →
    (addW w d a b e c).size = w.size ∧
    (∀ j, j < d ∨ d + n < j → limbAt (addW w d a b e c) j = limbAt w j) ∧
    (limbAt (addW w d a b e c) (d + n)).toNat ≤ 1 ∧
    natOfWindow (addW w d a b e c) d n + (limbAt (addW w d a b e c) (d + n)).toNat * (2 ^ 64) ^ n =
      natOfWindow w a n + natOfWindow w b n + c.toNat := by
  intro n
  induction n with
  | zero =>
    intro w d a b e c he hc hd _ _ _ _
    have hn : ¬ a < e := by somega
    have hd0 : d < w.size := by somega
    rw [addW_eq_loop, addWLoop, ite_eq_right hn, dite_eq_left hd0]
    refine ⟨Array.size_set .., ?_, ?_, ?_⟩
    · intro j hj
      exact limbAt_set_ne w d c hd0 j (by somega)
    · rw [Nat.add_zero, limbAt_set_self]; exact hc
    · rw [Nat.add_zero, limbAt_set_self, natOfWindow_zero, natOfWindow_zero, natOfWindow_zero,
        Nat.pow_zero, Nat.mul_one]
      all_goals somega
  | succ n ih =>
    intro w d a b e c he hc hd hea hbe hda hdb
    have hlt : a < e := by somega
    have hd' : d < w.size := by somega
    have ha' : a < w.size := by somega
    have hb' : b < w.size := by somega
    rw [addW_step w d a b e c hlt hd' ha' hb']
    have hstep := addCarry_limb w[a] w[b] c hc
    generalize hx : w[a] = x at hstep ⊢
    generalize hy : w[b] = y at hstep ⊢
    have hs : (w.set d (IxMP.Word.addCarryLo x y c) hd').size = w.size := Array.size_set ..
    obtain ⟨h1, h2, h3, h4⟩ := ih (w.set d (IxMP.Word.addCarryLo x y c) hd') (d + 1) (a + 1) (b + 1)
      e (IxMP.Word.addCarryOut x y c) (by somega) hstep.2 (by rw [hs]; somega) (by rw [hs]; somega)
      (by rw [hs]; somega) (by somega) (by somega)
    generalize hr : addW (w.set d (IxMP.Word.addCarryLo x y c) hd') (d + 1) (a + 1) (b + 1) e
      (IxMP.Word.addCarryOut x y c) = r at h1 h2 h3 h4 ⊢
    have e1 : d + 1 + n = d + (n + 1) := by somega
    rw [e1] at h3 h4
    refine ⟨by rw [h1, hs], ?_, h3, ?_⟩
    · intro j hj
      rw [h2 j (by somega)]
      exact limbAt_set_ne w d _ hd' j (by somega)
    · have hrd : limbAt r d = IxMP.Word.addCarryLo x y c := by
        rw [h2 d (by somega)]
        exact limbAt_set_self w d _ hd'
      have hwa : natOfWindow (w.set d (IxMP.Word.addCarryLo x y c) hd') (a + 1) n =
          natOfWindow w (a + 1) n := natOfWindow_set_of_le_or w d _ hd' (a + 1) n (by somega)
      have hwb : natOfWindow (w.set d (IxMP.Word.addCarryLo x y c) hd') (b + 1) n =
          natOfWindow w (b + 1) n := natOfWindow_set_of_le_or w d _ hd' (b + 1) n (by somega)
      rw [hwa, hwb] at h4
      have hax : limbAt w a = x := by rw [limbAt_of_lt ha', hx]
      have hby : limbAt w b = y := by rw [limbAt_of_lt hb', hy]
      rw [natOfWindow_succ r, natOfWindow_succ w a, natOfWindow_succ w b, hrd, hax, hby,
        mul_pow_succ]
      have h5 : 2 ^ 64 * (natOfWindow r (d + 1) n + (limbAt r (d + (n + 1))).toNat * (2 ^ 64) ^ n) =
          2 ^ 64 * (natOfWindow w (a + 1) n + natOfWindow w (b + 1) n +
            (IxMP.Word.addCarryOut x y c).toNat) := by rw [h4]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at h5
      have h6 := hstep.1
      somega

/-! ## `subW` -/

theorem subWFast_eq_loop (d a b e : Nat) :
    ∀ (k : Nat) (w : Array UInt64) (i : Nat) (c : UInt64)
      (hd : d + (e - a) < w.size) (ha : a + (e - a) ≤ w.size) (hb : b + (e - a) ≤ w.size),
      (e - a) - i = k → i ≤ e - a →
      subWFast w d a b (e - a) hd ha hb i c = subWLoop w (d + i) (a + i) (b + i) e c
  | 0, w, i, c, hd, ha, hb, hk, hi => by
    have hni : ¬ i < e - a := by somega
    have hna : ¬ a + i < e := by somega
    have hdi : i = e - a := by somega
    have hd' : d + i < w.size := by somega
    rw [subWFast, hk, subWFastFuel, subWLoop, ite_eq_right hna, dite_eq_left hd']
    simp only [hdi]
  | k + 1, w, i, c, hd, ha, hb, hk, hi => by
    have hin : i < e - a := by somega
    have hae : a + i < e := by somega
    have hdi : d + i < w.size := by somega
    have hai : a + i < w.size := by somega
    have hbi : b + i < w.size := by somega
    rw [subWFast, hk, subWFastFuel, dite_eq_left hin, subWLoop, ite_eq_left hae, dite_eq_left hdi,
      dite_eq_left hai, dite_eq_left hbi]
    have hrec := subWFast_eq_loop d a b e k
      (w.set (d + i) (IxMP.Word.subBorrowLo (w[a + i]'hai) (w[b + i]'hbi) c) hdi)
      (i + 1) (IxMP.Word.subBorrowOut (w[a + i]'hai) (w[b + i]'hbi) c)
      (by rw [Array.size_set]; exact hd) (by rw [Array.size_set]; exact ha)
      (by rw [Array.size_set]; exact hb) (by somega) hin
    rw [subWFast, show e - a - (i + 1) = k by somega] at hrec
    simpa only [Nat.add_assoc] using hrec

theorem subW_eq_loop (w : Array UInt64) (d a b e : Nat) (c : UInt64) :
    subW w d a b e c = subWLoop w d a b e c := by
  unfold subW
  dsimp only
  split
  · split
    · split
      · exact subWFast_eq_loop d a b e (e - a) w 0 c ‹_› ‹_› ‹_› (Nat.sub_zero _) (Nat.zero_le _)
      · rfl
    · rfl
  · rfl

theorem subW_step (w : Array UInt64) (d a b e : Nat) (c : UInt64) (hae : a < e) (hd : d < w.size)
    (ha : a < w.size) (hb : b < w.size) :
    subW w d a b e c =
      subW (w.set d (IxMP.Word.subBorrowLo w[a] w[b] c) hd) (d + 1) (a + 1) (b + 1) e
        (IxMP.Word.subBorrowOut w[a] w[b] c) := by
  rw [subW_eq_loop, subW_eq_loop]
  conv => lhs; rw [subWLoop]
  rw [ite_eq_left hae, dite_eq_left hd, dite_eq_left ha, dite_eq_left hb]

/-- **`subW` subtracts two windows**: `w'[d, n) + w[b, n) + c = w[a, n) + borrow · (2^64)^n`, the
borrow (0 or 1) in `w'[d + n]`, the rest unchanged. -/
theorem subW_spec : ∀ (n : Nat) (w : Array UInt64) (d a b e : Nat) (c : UInt64), e = a + n →
    c.toNat ≤ 1 → d + n < w.size → e ≤ w.size → b + n ≤ w.size → (d ≤ a ∨ e ≤ d) →
    (d ≤ b ∨ b + n ≤ d) →
    (subW w d a b e c).size = w.size ∧
    (∀ j, j < d ∨ d + n < j → limbAt (subW w d a b e c) j = limbAt w j) ∧
    (limbAt (subW w d a b e c) (d + n)).toNat ≤ 1 ∧
    natOfWindow (subW w d a b e c) d n + natOfWindow w b n + c.toNat =
      natOfWindow w a n + (limbAt (subW w d a b e c) (d + n)).toNat * (2 ^ 64) ^ n := by
  intro n
  induction n with
  | zero =>
    intro w d a b e c he hc hd _ _ _ _
    have hn : ¬ a < e := by somega
    have hd0 : d < w.size := by somega
    rw [subW_eq_loop, subWLoop, ite_eq_right hn, dite_eq_left hd0]
    refine ⟨Array.size_set .., ?_, ?_, ?_⟩
    · intro j hj
      exact limbAt_set_ne w d c hd0 j (by somega)
    · rw [Nat.add_zero, limbAt_set_self]; exact hc
    · rw [Nat.add_zero, limbAt_set_self, natOfWindow_zero, natOfWindow_zero, natOfWindow_zero,
        Nat.pow_zero, Nat.mul_one]
      all_goals somega
  | succ n ih =>
    intro w d a b e c he hc hd hea hbe hda hdb
    have hlt : a < e := by somega
    have hd' : d < w.size := by somega
    have ha' : a < w.size := by somega
    have hb' : b < w.size := by somega
    rw [subW_step w d a b e c hlt hd' ha' hb']
    have hstep := subBorrow_limb w[a] w[b] c hc
    generalize hx : w[a] = x at hstep ⊢
    generalize hy : w[b] = y at hstep ⊢
    have hs : (w.set d (IxMP.Word.subBorrowLo x y c) hd').size = w.size := Array.size_set ..
    obtain ⟨h1, h2, h3, h4⟩ := ih (w.set d (IxMP.Word.subBorrowLo x y c) hd') (d + 1) (a + 1) (b + 1)
      e (IxMP.Word.subBorrowOut x y c) (by somega) hstep.2 (by rw [hs]; somega) (by rw [hs]; somega)
      (by rw [hs]; somega) (by somega) (by somega)
    generalize hr : subW (w.set d (IxMP.Word.subBorrowLo x y c) hd') (d + 1) (a + 1) (b + 1) e
      (IxMP.Word.subBorrowOut x y c) = r at h1 h2 h3 h4 ⊢
    have e1 : d + 1 + n = d + (n + 1) := by somega
    rw [e1] at h3 h4
    refine ⟨by rw [h1, hs], ?_, h3, ?_⟩
    · intro j hj
      rw [h2 j (by somega)]
      exact limbAt_set_ne w d _ hd' j (by somega)
    · have hrd : limbAt r d = IxMP.Word.subBorrowLo x y c := by
        rw [h2 d (by somega)]
        exact limbAt_set_self w d _ hd'
      have hwa : natOfWindow (w.set d (IxMP.Word.subBorrowLo x y c) hd') (a + 1) n =
          natOfWindow w (a + 1) n := natOfWindow_set_of_le_or w d _ hd' (a + 1) n (by somega)
      have hwb : natOfWindow (w.set d (IxMP.Word.subBorrowLo x y c) hd') (b + 1) n =
          natOfWindow w (b + 1) n := natOfWindow_set_of_le_or w d _ hd' (b + 1) n (by somega)
      rw [hwa, hwb] at h4
      have hax : limbAt w a = x := by rw [limbAt_of_lt ha', hx]
      have hby : limbAt w b = y := by rw [limbAt_of_lt hb', hy]
      rw [natOfWindow_succ r, natOfWindow_succ w a, natOfWindow_succ w b, hrd, hax, hby,
        mul_pow_succ]
      have h5 : 2 ^ 64 * (natOfWindow r (d + 1) n + natOfWindow w (b + 1) n +
          (IxMP.Word.subBorrowOut x y c).toNat) =
          2 ^ 64 * (natOfWindow w (a + 1) n + (limbAt r (d + (n + 1))).toNat * (2 ^ 64) ^ n) := by
        rw [h4]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at h5
      have h6 := hstep.1
      somega

/-! ## `addCW` and `subCW` -/

theorem addCW_step (w : Array UInt64) (d a e : Nat) (c : UInt64) (hae : a < e) (hd : d < w.size)
    (ha : a < w.size) :
    addCW w d a e c =
      addCW (w.set d (IxMP.Word.addCarryLo w[a] 0 c) hd) (d + 1) (a + 1) e
        (IxMP.Word.addCarryOut w[a] 0 c) := by
  conv => lhs; rw [addCW]
  rw [ite_eq_left hae, dite_eq_left hd, dite_eq_left ha]

/-- **`addCW` adds a carry**: `w'[d, n) + carry · (2^64)^n = w[a, n) + c`, the carry (0 or 1) in
`w'[d + n]`, the rest unchanged. -/
theorem addCW_spec : ∀ (n : Nat) (w : Array UInt64) (d a e : Nat) (c : UInt64), e = a + n →
    c.toNat ≤ 1 → d + n < w.size → e ≤ w.size → (d ≤ a ∨ e ≤ d) →
    (addCW w d a e c).size = w.size ∧
    (∀ j, j < d ∨ d + n < j → limbAt (addCW w d a e c) j = limbAt w j) ∧
    (limbAt (addCW w d a e c) (d + n)).toNat ≤ 1 ∧
    natOfWindow (addCW w d a e c) d n + (limbAt (addCW w d a e c) (d + n)).toNat * (2 ^ 64) ^ n =
      natOfWindow w a n + c.toNat := by
  intro n
  induction n with
  | zero =>
    intro w d a e c he hc hd _ _
    have hn : ¬ a < e := by somega
    have hd0 : d < w.size := by somega
    rw [addCW, ite_eq_right hn, dite_eq_left hd0]
    refine ⟨Array.size_set .., ?_, ?_, ?_⟩
    · intro j hj
      exact limbAt_set_ne w d c hd0 j (by somega)
    · rw [Nat.add_zero, limbAt_set_self]; exact hc
    · rw [Nat.add_zero, limbAt_set_self, natOfWindow_zero, natOfWindow_zero,
        Nat.pow_zero, Nat.mul_one]
      all_goals somega
  | succ n ih =>
    intro w d a e c he hc hd hea hda
    have hlt : a < e := by somega
    have hd' : d < w.size := by somega
    have ha' : a < w.size := by somega
    rw [addCW_step w d a e c hlt hd' ha']
    have hstep := addCarry_limb w[a] 0 c hc
    have h0 : (0 : UInt64).toNat = 0 := rfl
    generalize hx : w[a] = x at hstep ⊢
    have hs : (w.set d (IxMP.Word.addCarryLo x 0 c) hd').size = w.size := Array.size_set ..
    obtain ⟨h1, h2, h3, h4⟩ := ih (w.set d (IxMP.Word.addCarryLo x 0 c) hd') (d + 1) (a + 1)
      e (IxMP.Word.addCarryOut x 0 c) (by somega) hstep.2 (by rw [hs]; somega) (by rw [hs]; somega)
      (by somega)
    generalize hr : addCW (w.set d (IxMP.Word.addCarryLo x 0 c) hd') (d + 1) (a + 1) e
      (IxMP.Word.addCarryOut x 0 c) = r at h1 h2 h3 h4 ⊢
    have e1 : d + 1 + n = d + (n + 1) := by somega
    rw [e1] at h3 h4
    refine ⟨by rw [h1, hs], ?_, h3, ?_⟩
    · intro j hj
      rw [h2 j (by somega)]
      exact limbAt_set_ne w d _ hd' j (by somega)
    · have hrd : limbAt r d = IxMP.Word.addCarryLo x 0 c := by
        rw [h2 d (by somega)]
        exact limbAt_set_self w d _ hd'
      have hwa : natOfWindow (w.set d (IxMP.Word.addCarryLo x 0 c) hd') (a + 1) n =
          natOfWindow w (a + 1) n := natOfWindow_set_of_le_or w d _ hd' (a + 1) n (by somega)
      rw [hwa] at h4
      have hax : limbAt w a = x := by rw [limbAt_of_lt ha', hx]
      rw [natOfWindow_succ r, natOfWindow_succ w a, hrd, hax, mul_pow_succ]
      have h5 : 2 ^ 64 * (natOfWindow r (d + 1) n + (limbAt r (d + (n + 1))).toNat * (2 ^ 64) ^ n) =
          2 ^ 64 * (natOfWindow w (a + 1) n + (IxMP.Word.addCarryOut x 0 c).toNat) := by rw [h4]
      rw [Nat.mul_add, Nat.mul_add] at h5
      have h6 := hstep.1
      somega

theorem subCW_step (w : Array UInt64) (d a e : Nat) (c : UInt64) (hae : a < e) (hd : d < w.size)
    (ha : a < w.size) :
    subCW w d a e c =
      subCW (w.set d (IxMP.Word.subBorrowLo w[a] 0 c) hd) (d + 1) (a + 1) e
        (IxMP.Word.subBorrowOut w[a] 0 c) := by
  conv => lhs; rw [subCW]
  rw [ite_eq_left hae, dite_eq_left hd, dite_eq_left ha]

/-- **`subCW` subtracts a borrow**: `w'[d, n) + c = w[a, n) + borrow · (2^64)^n`, the borrow (0 or
1) in `w'[d + n]`, the rest unchanged. -/
theorem subCW_spec : ∀ (n : Nat) (w : Array UInt64) (d a e : Nat) (c : UInt64), e = a + n →
    c.toNat ≤ 1 → d + n < w.size → e ≤ w.size → (d ≤ a ∨ e ≤ d) →
    (subCW w d a e c).size = w.size ∧
    (∀ j, j < d ∨ d + n < j → limbAt (subCW w d a e c) j = limbAt w j) ∧
    (limbAt (subCW w d a e c) (d + n)).toNat ≤ 1 ∧
    natOfWindow (subCW w d a e c) d n + c.toNat =
      natOfWindow w a n + (limbAt (subCW w d a e c) (d + n)).toNat * (2 ^ 64) ^ n := by
  intro n
  induction n with
  | zero =>
    intro w d a e c he hc hd _ _
    have hn : ¬ a < e := by somega
    have hd0 : d < w.size := by somega
    rw [subCW, ite_eq_right hn, dite_eq_left hd0]
    refine ⟨Array.size_set .., ?_, ?_, ?_⟩
    · intro j hj
      exact limbAt_set_ne w d c hd0 j (by somega)
    · rw [Nat.add_zero, limbAt_set_self]; exact hc
    · rw [Nat.add_zero, limbAt_set_self, natOfWindow_zero, natOfWindow_zero,
        Nat.pow_zero, Nat.mul_one]
      all_goals somega
  | succ n ih =>
    intro w d a e c he hc hd hea hda
    have hlt : a < e := by somega
    have hd' : d < w.size := by somega
    have ha' : a < w.size := by somega
    rw [subCW_step w d a e c hlt hd' ha']
    have hstep := subBorrow_limb w[a] 0 c hc
    have h0 : (0 : UInt64).toNat = 0 := rfl
    generalize hx : w[a] = x at hstep ⊢
    have hs : (w.set d (IxMP.Word.subBorrowLo x 0 c) hd').size = w.size := Array.size_set ..
    obtain ⟨h1, h2, h3, h4⟩ := ih (w.set d (IxMP.Word.subBorrowLo x 0 c) hd') (d + 1) (a + 1)
      e (IxMP.Word.subBorrowOut x 0 c) (by somega) hstep.2 (by rw [hs]; somega) (by rw [hs]; somega)
      (by somega)
    generalize hr : subCW (w.set d (IxMP.Word.subBorrowLo x 0 c) hd') (d + 1) (a + 1) e
      (IxMP.Word.subBorrowOut x 0 c) = r at h1 h2 h3 h4 ⊢
    have e1 : d + 1 + n = d + (n + 1) := by somega
    rw [e1] at h3 h4
    refine ⟨by rw [h1, hs], ?_, h3, ?_⟩
    · intro j hj
      rw [h2 j (by somega)]
      exact limbAt_set_ne w d _ hd' j (by somega)
    · have hrd : limbAt r d = IxMP.Word.subBorrowLo x 0 c := by
        rw [h2 d (by somega)]
        exact limbAt_set_self w d _ hd'
      have hwa : natOfWindow (w.set d (IxMP.Word.subBorrowLo x 0 c) hd') (a + 1) n =
          natOfWindow w (a + 1) n := natOfWindow_set_of_le_or w d _ hd' (a + 1) n (by somega)
      rw [hwa] at h4
      have hax : limbAt w a = x := by rw [limbAt_of_lt ha', hx]
      rw [natOfWindow_succ r, natOfWindow_succ w a, hrd, hax, mul_pow_succ]
      have h5 : 2 ^ 64 * (natOfWindow r (d + 1) n + (IxMP.Word.subBorrowOut x 0 c).toNat) =
          2 ^ 64 * (natOfWindow w (a + 1) n + (limbAt r (d + (n + 1))).toNat * (2 ^ 64) ^ n) := by
        rw [h4]
      rw [Nat.mul_add, Nat.mul_add] at h5
      have h6 := hstep.1
      somega

/-! ## Carry and borrow propagation (`incW`, `decW`) -/

theorem incW_step (w : Array UInt64) (d f : Nat) (hdf : d < f) (hd : d < w.size) :
    incW w d f =
      if w[d] + 1 < w[d] then incW (w.set d (w[d] + 1) hd) (d + 1) f
      else w.set d (w[d] + 1) hd := by
  conv => lhs; rw [incW]
  rw [ite_eq_left hdf, dite_eq_left hd]

/-- **`incW` adds one** to the window `w[d, n)` modulo `(2^64)^n`. -/
theorem incW_spec : ∀ (n : Nat) (w : Array UInt64) (d f : Nat), f = d + n → f ≤ w.size →
    (incW w d f).size = w.size ∧
    (∀ j, j < d ∨ d + n ≤ j → limbAt (incW w d f) j = limbAt w j) ∧
    ∃ β : Nat, β ≤ 1 ∧ natOfWindow (incW w d f) d n + β * (2 ^ 64) ^ n = natOfWindow w d n + 1 := by
  intro n
  induction n with
  | zero =>
    intro w d f hf _
    have hn : ¬ d < f := by somega
    rw [incW, ite_eq_right hn]
    refine ⟨rfl, fun _ _ => rfl, 1, Nat.le_refl 1, ?_⟩
    rw [natOfWindow_zero, Nat.pow_zero]
    all_goals somega
  | succ n ih =>
    intro w d f hf hfw
    have hdf : d < f := by somega
    have hd : d < w.size := by somega
    have hstep := inc_limb w[d]
    rw [incW_step w d f hdf hd]
    have hdx : limbAt w d = w[d] := limbAt_of_lt hd
    generalize hx : w[d] = x at hstep hdx ⊢
    have hs : (w.set d (x + 1) hd).size = w.size := Array.size_set ..
    by_cases hw : x + 1 < x
    · rw [ite_eq_left hw]
      rw [ite_eq_left hw] at hstep
      obtain ⟨h1, h2, β, hβ, h4⟩ := ih (w.set d (x + 1) hd) (d + 1) f (by somega) (by rw [hs]; somega)
      generalize hr : incW (w.set d (x + 1) hd) (d + 1) f = r at h1 h2 h4 ⊢
      refine ⟨by rw [h1, hs], ?_, β, hβ, ?_⟩
      · intro j hj
        rw [h2 j (by somega)]
        exact limbAt_set_ne w d _ hd j (by somega)
      · have hrd : limbAt r d = x + 1 := by
          rw [h2 d (by somega)]
          exact limbAt_set_self w d _ hd
        rw [natOfWindow_set_of_le_or w d _ hd (d + 1) n (by somega)] at h4
        rw [natOfWindow_succ r, natOfWindow_succ w d, hrd, hdx, mul_pow_succ]
        have h5 : 2 ^ 64 * (natOfWindow r (d + 1) n + β * (2 ^ 64) ^ n) =
            2 ^ 64 * (natOfWindow w (d + 1) n + 1) := by rw [h4]
        rw [Nat.mul_add, Nat.mul_add] at h5
        somega
    · rw [ite_eq_right hw]
      rw [ite_eq_right hw] at hstep
      refine ⟨Array.size_set .., ?_, 0, Nat.zero_le 1, ?_⟩
      · intro j hj
        exact limbAt_set_ne w d _ hd j (by somega)
      · rw [natOfWindow_succ (w.set d (x + 1) hd), natOfWindow_succ w d, limbAt_set_self, hdx,
          natOfWindow_set_of_le_or w d _ hd (d + 1) n (by somega)]
        somega

theorem decW_step (w : Array UInt64) (d f : Nat) (hdf : d < f) (hd : d < w.size) :
    decW w d f =
      if w[d] < w[d] - 1 then decW (w.set d (w[d] - 1) hd) (d + 1) f
      else w.set d (w[d] - 1) hd := by
  conv => lhs; rw [decW]
  rw [ite_eq_left hdf, dite_eq_left hd]

/-- **`decW` subtracts one** from the window `w[d, n)` modulo `(2^64)^n`. -/
theorem decW_spec : ∀ (n : Nat) (w : Array UInt64) (d f : Nat), f = d + n → f ≤ w.size →
    (decW w d f).size = w.size ∧
    (∀ j, j < d ∨ d + n ≤ j → limbAt (decW w d f) j = limbAt w j) ∧
    ∃ β : Nat, β ≤ 1 ∧ natOfWindow (decW w d f) d n + 1 = natOfWindow w d n + β * (2 ^ 64) ^ n := by
  intro n
  induction n with
  | zero =>
    intro w d f hf _
    have hn : ¬ d < f := by somega
    rw [decW, ite_eq_right hn]
    refine ⟨rfl, fun _ _ => rfl, 1, Nat.le_refl 1, ?_⟩
    rw [natOfWindow_zero, Nat.pow_zero]
    all_goals somega
  | succ n ih =>
    intro w d f hf hfw
    have hdf : d < f := by somega
    have hd : d < w.size := by somega
    have hstep := dec_limb w[d]
    rw [decW_step w d f hdf hd]
    have hdx : limbAt w d = w[d] := limbAt_of_lt hd
    generalize hx : w[d] = x at hstep hdx ⊢
    have hs : (w.set d (x - 1) hd).size = w.size := Array.size_set ..
    by_cases hw : x < x - 1
    · rw [ite_eq_left hw]
      rw [ite_eq_left hw] at hstep
      obtain ⟨h1, h2, β, hβ, h4⟩ := ih (w.set d (x - 1) hd) (d + 1) f (by somega) (by rw [hs]; somega)
      generalize hr : decW (w.set d (x - 1) hd) (d + 1) f = r at h1 h2 h4 ⊢
      refine ⟨by rw [h1, hs], ?_, β, hβ, ?_⟩
      · intro j hj
        rw [h2 j (by somega)]
        exact limbAt_set_ne w d _ hd j (by somega)
      · have hrd : limbAt r d = x - 1 := by
          rw [h2 d (by somega)]
          exact limbAt_set_self w d _ hd
        rw [natOfWindow_set_of_le_or w d _ hd (d + 1) n (by somega)] at h4
        rw [natOfWindow_succ r, natOfWindow_succ w d, hrd, hdx, mul_pow_succ]
        have h5 : 2 ^ 64 * (natOfWindow r (d + 1) n + 1) =
            2 ^ 64 * (natOfWindow w (d + 1) n + β * (2 ^ 64) ^ n) := by rw [h4]
        rw [Nat.mul_add, Nat.mul_add] at h5
        somega
    · rw [ite_eq_right hw]
      rw [ite_eq_right hw] at hstep
      refine ⟨Array.size_set .., ?_, 0, Nat.zero_le 1, ?_⟩
      · intro j hj
        exact limbAt_set_ne w d _ hd j (by somega)
      · rw [natOfWindow_succ (w.set d (x - 1) hd), natOfWindow_succ w d, limbAt_set_self, hdx,
          natOfWindow_set_of_le_or w d _ hd (d + 1) n (by somega)]
        somega

/-! ## In-place addition and subtraction (`addInW`, `subInW`) -/

theorem addInWFast_eq_loop (d b e f : Nat) :
    ∀ (k : Nat) (w : Array UInt64) (i : Nat) (c : UInt64)
      (hd : d + (e - b) ≤ w.size) (hb : b + (e - b) ≤ w.size),
      (e - b) - i = k → i ≤ e - b →
      addInWFast w d b (e - b) f hd hb i c = addInWLoop w (d + i) (b + i) e f c
  | 0, w, i, c, hd, hb, hk, hi => by
    have hnb : ¬ b + i < e := by somega
    have hdi : i = e - b := by somega
    rw [addInWFast, hk, addInWFastFuel, addInWLoop, ite_eq_right hnb]
    simp only [hdi]
  | k + 1, w, i, c, hd, hb, hk, hi => by
    have hin : i < e - b := by somega
    have hbe : b + i < e := by somega
    have hdi : d + i < w.size := by somega
    have hbi : b + i < w.size := by somega
    rw [addInWFast, hk, addInWFastFuel, dite_eq_left hin, addInWLoop, ite_eq_left hbe, dite_eq_left hdi, dite_eq_left hbi]
    have hrec := addInWFast_eq_loop d b e f k
      (w.set (d + i) (IxMP.Word.addCarryLo (w[d + i]'hdi) (w[b + i]'hbi) c) hdi)
      (i + 1) (IxMP.Word.addCarryOut (w[d + i]'hdi) (w[b + i]'hbi) c)
      (by rw [Array.size_set]; exact hd) (by rw [Array.size_set]; exact hb) (by somega) hin
    rw [addInWFast, show e - b - (i + 1) = k by somega] at hrec
    simpa only [Nat.add_assoc] using hrec

private theorem addInWFast4Fuel_eq_loop (d b e f : Nat)
    (hdisj : d = b ∨ d + (e - b) ≤ b ∨ b + (e - b) ≤ d) :
    ∀ (fuel : Nat) (w : Array UInt64) (i : Nat) (c : UInt64)
      (hd : d + (e - b) ≤ w.size) (hb : b + (e - b) ≤ w.size),
      i ≤ e - b →
      addInWFast4Fuel w d b (e - b) f hd hb i c fuel = addInWLoop w (d + i) (b + i) e f c
  | 0, w, i, c, hd, hb, hi => by
    rw [addInWFast4Fuel]
    exact addInWFast_eq_loop d b e f ((e - b) - i) w i c hd hb rfl hi
  | fuel + 1, w, i, c, hd, hb, hi => by
    rw [addInWFast4Fuel]
    by_cases h4 : i + 3 < e - b
    · rw [dite_eq_left h4]
      dsimp only
      have hne01 : b + i + 1 ≠ d + i := by rcases hdisj with rfl | h | h <;> omega
      have hne02 : b + i + 2 ≠ d + i := by rcases hdisj with rfl | h | h <;> omega
      have hne12 : b + i + 2 ≠ d + i + 1 := by rcases hdisj with rfl | h | h <;> omega
      have hne03 : b + i + 3 ≠ d + i := by rcases hdisj with rfl | h | h <;> omega
      have hne13 : b + i + 3 ≠ d + i + 1 := by rcases hdisj with rfl | h | h <;> omega
      have hne23 : b + i + 3 ≠ d + i + 2 := by rcases hdisj with rfl | h | h <;> omega
      have hget : ∀ (arr : Array UInt64) (p q : Nat) (v : UInt64) (hp : p < arr.size)
          (hq : q < (arr.set p v hp).size), q ≠ p →
          (arr.set p v hp)[q]'hq = arr[q]'(by rw [Array.size_set] at hq; exact hq) := by
        intro arr p q v hp hq hne
        exact Array.getElem_set_ne hp (by rw [Array.size_set] at hq; exact hq) (Ne.symm hne)
      let r0 := IxMP.Word.addCarryLo (w[d + i]'(by omega)) (w[b + i]'(by omega)) c
      let c1 := IxMP.Word.addCarryOut (w[d + i]'(by omega)) (w[b + i]'(by omega)) c
      let r1 := IxMP.Word.addCarryLo (w[d + i + 1]'(by omega)) (w[b + i + 1]'(by omega)) c1
      let c2 := IxMP.Word.addCarryOut (w[d + i + 1]'(by omega)) (w[b + i + 1]'(by omega)) c1
      let r2 := IxMP.Word.addCarryLo (w[d + i + 2]'(by omega)) (w[b + i + 2]'(by omega)) c2
      let c3 := IxMP.Word.addCarryOut (w[d + i + 2]'(by omega)) (w[b + i + 2]'(by omega)) c2
      let r3 := IxMP.Word.addCarryLo (w[d + i + 3]'(by omega)) (w[b + i + 3]'(by omega)) c3
      let c4 := IxMP.Word.addCarryOut (w[d + i + 3]'(by omega)) (w[b + i + 3]'(by omega)) c3
      let w1 := w.set (d + i) r0 (by omega)
      let w2 := w1.set (d + i + 1) r1 (by dsimp only [w1]; rw [Array.size_set]; omega)
      let w3 := w2.set (d + i + 2) r2 (by dsimp only [w2, w1]; rw [Array.size_set, Array.size_set]; omega)
      let w4 := w3.set (d + i + 3) r3 (by dsimp only [w3, w2, w1]; rw [Array.size_set, Array.size_set, Array.size_set]; omega)
      have hs1 : w1.size = w.size := Array.size_set ..
      have hs2 : w2.size = w.size := by dsimp only [w2]; rw [Array.size_set, hs1]
      have hs3 : w3.size = w.size := by dsimp only [w3]; rw [Array.size_set, hs2]
      have hx1 : w1[d + i + 1]'(by omega) = w[d + i + 1]'(by omega) := hget w (d + i) (d + i + 1) r0 _ _ (by omega)
      have hy1 : w1[b + i + 1]'(by omega) = w[b + i + 1]'(by omega) := hget w (d + i) (b + i + 1) r0 _ _ hne01
      have hx2 : w2[d + i + 2]'(by omega) = w[d + i + 2]'(by omega) :=
        (hget w1 (d + i + 1) (d + i + 2) r1 _ _ (by omega)).trans (hget w (d + i) (d + i + 2) r0 _ _ (by omega))
      have hy2 : w2[b + i + 2]'(by omega) = w[b + i + 2]'(by omega) :=
        (hget w1 (d + i + 1) (b + i + 2) r1 _ _ hne12).trans (hget w (d + i) (b + i + 2) r0 _ _ hne02)
      have hx3 : w3[d + i + 3]'(by omega) = w[d + i + 3]'(by omega) :=
        (hget w2 (d + i + 2) (d + i + 3) r2 _ _ (by omega)).trans
          ((hget w1 (d + i + 1) (d + i + 3) r1 _ _ (by omega)).trans (hget w (d + i) (d + i + 3) r0 _ _ (by omega)))
      have hy3 : w3[b + i + 3]'(by omega) = w[b + i + 3]'(by omega) :=
        (hget w2 (d + i + 2) (b + i + 3) r2 _ _ hne23).trans
          ((hget w1 (d + i + 1) (b + i + 3) r1 _ _ hne13).trans (hget w (d + i) (b + i + 3) r0 _ _ hne03))
      have hstep0 : addInWLoop w (d + i) (b + i) e f c = addInWLoop w1 (d + i + 1) (b + i + 1) e f c1 := by
        conv => lhs; rw [addInWLoop, ite_eq_left (by omega : b + i < e),
          dite_eq_left (by omega : d + i < w.size), dite_eq_left (by omega : b + i < w.size)]
      have hstep1 : addInWLoop w1 (d + i + 1) (b + i + 1) e f c1 = addInWLoop w2 (d + i + 2) (b + i + 2) e f c2 := by
        conv => lhs; rw [addInWLoop, ite_eq_left (by omega : b + i + 1 < e),
          dite_eq_left (by omega : d + i + 1 < w1.size), dite_eq_left (by omega : b + i + 1 < w1.size)]
        dsimp only; rw [hx1, hy1]
      have hstep2 : addInWLoop w2 (d + i + 2) (b + i + 2) e f c2 = addInWLoop w3 (d + i + 3) (b + i + 3) e f c3 := by
        conv => lhs; rw [addInWLoop, ite_eq_left (by omega : b + i + 2 < e),
          dite_eq_left (by omega : d + i + 2 < w2.size), dite_eq_left (by omega : b + i + 2 < w2.size)]
        dsimp only; rw [hx2, hy2]
      have hstep3 : addInWLoop w3 (d + i + 3) (b + i + 3) e f c3 = addInWLoop w4 (d + (i + 4)) (b + (i + 4)) e f c4 := by
        conv => lhs; rw [addInWLoop, ite_eq_left (by omega : b + i + 3 < e),
          dite_eq_left (by omega : d + i + 3 < w3.size), dite_eq_left (by omega : b + i + 3 < w3.size)]
        dsimp only; rw [hx3, hy3, show d + i + 3 + 1 = d + (i + 4) by omega, show b + i + 3 + 1 = b + (i + 4) by omega]
      rw [hstep0, hstep1, hstep2, hstep3]
      exact addInWFast4Fuel_eq_loop d b e f hdisj fuel w4 (i + 4) c4
        (by dsimp only [w4]; rw [Array.size_set, hs3]; exact hd)
        (by dsimp only [w4]; rw [Array.size_set, hs3]; exact hb)
        (by omega)
    · rw [dite_eq_right h4]
      exact addInWFast_eq_loop d b e f ((e - b) - i) w i c hd hb rfl hi

theorem addInW_eq_loop (w : Array UInt64) (d b e f : Nat) (c : UInt64) :
    addInW w d b e f c = addInWLoop w d b e f c := by
  unfold addInW
  dsimp only
  split
  · split
    · split
      · rename_i hd hb hdisj
        have hdisj' : d = b ∨ d + (e - b) ≤ b ∨ b + (e - b) ≤ d := by
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hdisj
          rcases hdisj with (h | h) | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        exact addInWFast4Fuel_eq_loop d b e f hdisj' (e - b) w 0 c hd hb (Nat.zero_le _)
      · exact addInWFast_eq_loop d b e f (e - b) w 0 c ‹_› ‹_› (Nat.sub_zero _) (Nat.zero_le _)
    · rfl
  · rfl

theorem addInW_step (w : Array UInt64) (d b e f : Nat) (c : UInt64) (hbe : b < e)
    (hd : d < w.size) (hb : b < w.size) :
    addInW w d b e f c =
      addInW (w.set d (IxMP.Word.addCarryLo w[d] w[b] c) hd) (d + 1) (b + 1) e f
        (IxMP.Word.addCarryOut w[d] w[b] c) := by
  rw [addInW_eq_loop, addInW_eq_loop]
  conv => lhs; rw [addInWLoop]
  rw [ite_eq_left hbe, dite_eq_left hd, dite_eq_left hb]

/-- **`addInW` adds in place**: for some carry out `β ≤ 1`,
`w'[d, m) + β · (2^64)^m = w[d, m) + w[b, n) + c` (`n ≤ m`), the rest unchanged. -/
theorem addInW_spec : ∀ (n : Nat) (w : Array UInt64) (d b e f m : Nat) (c : UInt64), e = b + n →
    f = d + m → n ≤ m → c.toNat ≤ 1 → f ≤ w.size → e ≤ w.size → (d ≤ b ∨ e ≤ d) →
    (addInW w d b e f c).size = w.size ∧
    (∀ j, j < d ∨ d + m ≤ j → limbAt (addInW w d b e f c) j = limbAt w j) ∧
    ∃ β : Nat, β ≤ 1 ∧
      natOfWindow (addInW w d b e f c) d m + β * (2 ^ 64) ^ m =
        natOfWindow w d m + natOfWindow w b n + c.toNat := by
  intro n
  induction n with
  | zero =>
    intro w d b e f m c he hf _ hc hfw _ _
    have hn : ¬ b < e := by somega
    rw [addInW_eq_loop, addInWLoop, ite_eq_right hn]
    by_cases hc0 : c = 0
    · rw [ite_eq_left hc0]
      refine ⟨rfl, fun _ _ => rfl, 0, Nat.zero_le 1, ?_⟩
      have h0 : c.toNat = 0 := by rw [hc0]; rfl
      rw [natOfWindow_zero, h0]
      all_goals somega
    · rw [ite_eq_right hc0]
      have hc1 : c.toNat = 1 := by
        have hne : c.toNat ≠ 0 := fun h => hc0 (UInt64.toNat_inj.mp (by rw [h]; rfl))
        somega
      obtain ⟨h1, h2, β, hβ, h4⟩ := incW_spec m w d f hf hfw
      refine ⟨h1, h2, β, hβ, ?_⟩
      rw [natOfWindow_zero, hc1, h4]
      all_goals somega
  | succ n ih =>
    intro w d b e f m c he hf hnm hc hfw hew hdb
    have hlt : b < e := by somega
    have hd' : d < w.size := by somega
    have hb' : b < w.size := by somega
    rw [addInW_step w d b e f c hlt hd' hb']
    have hstep := addCarry_limb w[d] w[b] c hc
    have hdx : limbAt w d = w[d] := limbAt_of_lt hd'
    have hby : limbAt w b = w[b] := limbAt_of_lt hb'
    generalize hx : w[d] = x at hstep hdx ⊢
    generalize hy : w[b] = y at hstep hby ⊢
    have hs : (w.set d (IxMP.Word.addCarryLo x y c) hd').size = w.size := Array.size_set ..
    obtain ⟨h1, h2, β, hβ, h4⟩ := ih (w.set d (IxMP.Word.addCarryLo x y c) hd') (d + 1) (b + 1)
      e f (m - 1) (IxMP.Word.addCarryOut x y c) (by somega) (by somega) (by somega) hstep.2
      (by rw [hs]; somega) (by rw [hs]; somega) (by somega)
    generalize hr : addInW (w.set d (IxMP.Word.addCarryLo x y c) hd') (d + 1) (b + 1) e f
      (IxMP.Word.addCarryOut x y c) = r at h1 h2 h4 ⊢
    refine ⟨by rw [h1, hs], ?_, β, hβ, ?_⟩
    · intro j hj
      rw [h2 j (by somega)]
      exact limbAt_set_ne w d _ hd' j (by somega)
    · have hrd : limbAt r d = IxMP.Word.addCarryLo x y c := by
        rw [h2 d (by somega)]
        exact limbAt_set_self w d _ hd'
      have hwd : natOfWindow (w.set d (IxMP.Word.addCarryLo x y c) hd') (d + 1) (m - 1) =
          natOfWindow w (d + 1) (m - 1) :=
        natOfWindow_set_of_le_or w d _ hd' (d + 1) (m - 1) (by somega)
      have hwb : natOfWindow (w.set d (IxMP.Word.addCarryLo x y c) hd') (b + 1) n =
          natOfWindow w (b + 1) n := natOfWindow_set_of_le_or w d _ hd' (b + 1) n (by somega)
      rw [hwd, hwb] at h4
      have hm : m = (m - 1) + 1 := by somega
      rw [hm, natOfWindow_succ r, natOfWindow_succ w d, natOfWindow_succ w b, hrd, hdx, hby,
        mul_pow_succ]
      have h5 : 2 ^ 64 * (natOfWindow r (d + 1) (m - 1) + β * (2 ^ 64) ^ (m - 1)) =
          2 ^ 64 * (natOfWindow w (d + 1) (m - 1) + natOfWindow w (b + 1) n +
            (IxMP.Word.addCarryOut x y c).toNat) := by rw [h4]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at h5
      have h6 := hstep.1
      somega

/-- **When the sum fits the window, `addInW` leaves exactly the sum in it.** -/
theorem natOfWindow_addInW (n : Nat) (w : Array UInt64) (d b e f m : Nat) (c : UInt64)
    (he : e = b + n) (hf : f = d + m) (hnm : n ≤ m) (hc : c.toNat ≤ 1) (hfw : f ≤ w.size)
    (hew : e ≤ w.size) (hdb : d ≤ b ∨ e ≤ d)
    (hlt : natOfWindow w d m + natOfWindow w b n + c.toNat < (2 ^ 64) ^ m) :
    natOfWindow (addInW w d b e f c) d m = natOfWindow w d m + natOfWindow w b n + c.toNat := by
  obtain ⟨_, _, β, hβ, h⟩ := addInW_spec n w d b e f m c he hf hnm hc hfw hew hdb
  rcases Nat.lt_or_ge β 1 with h0 | h1
  · have hβ0 : β = 0 := by somega
    rw [hβ0, Nat.zero_mul, Nat.add_zero] at h
    exact h
  · have hle : 1 * (2 ^ 64) ^ m ≤ β * (2 ^ 64) ^ m := Nat.mul_le_mul_right _ h1
    rw [Nat.one_mul] at hle
    somega

theorem subInWFast_eq_loop (d b e f : Nat) :
    ∀ (k : Nat) (w : Array UInt64) (i : Nat) (c : UInt64)
      (hd : d + (e - b) ≤ w.size) (hb : b + (e - b) ≤ w.size),
      (e - b) - i = k → i ≤ e - b →
      subInWFast w d b (e - b) f hd hb i c = subInWLoop w (d + i) (b + i) e f c
  | 0, w, i, c, hd, hb, hk, hi => by
    have hnb : ¬ b + i < e := by somega
    have hdi : i = e - b := by somega
    rw [subInWFast, hk, subInWFastFuel, subInWLoop, ite_eq_right hnb]
    simp only [hdi]
  | k + 1, w, i, c, hd, hb, hk, hi => by
    have hin : i < e - b := by somega
    have hbe : b + i < e := by somega
    have hdi : d + i < w.size := by somega
    have hbi : b + i < w.size := by somega
    rw [subInWFast, hk, subInWFastFuel, dite_eq_left hin, subInWLoop, ite_eq_left hbe, dite_eq_left hdi, dite_eq_left hbi]
    have hrec := subInWFast_eq_loop d b e f k
      (w.set (d + i) (IxMP.Word.subBorrowLo (w[d + i]'hdi) (w[b + i]'hbi) c) hdi)
      (i + 1) (IxMP.Word.subBorrowOut (w[d + i]'hdi) (w[b + i]'hbi) c)
      (by rw [Array.size_set]; exact hd) (by rw [Array.size_set]; exact hb) (by somega) hin
    rw [subInWFast, show e - b - (i + 1) = k by somega] at hrec
    simpa only [Nat.add_assoc] using hrec

private theorem subInWFast4Fuel_eq_loop (d b e f : Nat)
    (hdisj : d = b ∨ d + (e - b) ≤ b ∨ b + (e - b) ≤ d) :
    ∀ (fuel : Nat) (w : Array UInt64) (i : Nat) (c : UInt64)
      (hd : d + (e - b) ≤ w.size) (hb : b + (e - b) ≤ w.size),
      i ≤ e - b →
      subInWFast4Fuel w d b (e - b) f hd hb i c fuel = subInWLoop w (d + i) (b + i) e f c
  | 0, w, i, c, hd, hb, hi => by
    rw [subInWFast4Fuel]
    exact subInWFast_eq_loop d b e f ((e - b) - i) w i c hd hb rfl hi
  | fuel + 1, w, i, c, hd, hb, hi => by
    rw [subInWFast4Fuel]
    by_cases h4 : i + 3 < e - b
    · rw [dite_eq_left h4]
      dsimp only
      have hne01 : b + i + 1 ≠ d + i := by rcases hdisj with rfl | h | h <;> omega
      have hne02 : b + i + 2 ≠ d + i := by rcases hdisj with rfl | h | h <;> omega
      have hne12 : b + i + 2 ≠ d + i + 1 := by rcases hdisj with rfl | h | h <;> omega
      have hne03 : b + i + 3 ≠ d + i := by rcases hdisj with rfl | h | h <;> omega
      have hne13 : b + i + 3 ≠ d + i + 1 := by rcases hdisj with rfl | h | h <;> omega
      have hne23 : b + i + 3 ≠ d + i + 2 := by rcases hdisj with rfl | h | h <;> omega
      have hget : ∀ (arr : Array UInt64) (p q : Nat) (v : UInt64) (hp : p < arr.size)
          (hq : q < (arr.set p v hp).size), q ≠ p →
          (arr.set p v hp)[q]'hq = arr[q]'(by rw [Array.size_set] at hq; exact hq) := by
        intro arr p q v hp hq hne
        exact Array.getElem_set_ne hp (by rw [Array.size_set] at hq; exact hq) (Ne.symm hne)
      let r0 := IxMP.Word.subBorrowLo (w[d + i]'(by omega)) (w[b + i]'(by omega)) c
      let c1 := IxMP.Word.subBorrowOut (w[d + i]'(by omega)) (w[b + i]'(by omega)) c
      let r1 := IxMP.Word.subBorrowLo (w[d + i + 1]'(by omega)) (w[b + i + 1]'(by omega)) c1
      let c2 := IxMP.Word.subBorrowOut (w[d + i + 1]'(by omega)) (w[b + i + 1]'(by omega)) c1
      let r2 := IxMP.Word.subBorrowLo (w[d + i + 2]'(by omega)) (w[b + i + 2]'(by omega)) c2
      let c3 := IxMP.Word.subBorrowOut (w[d + i + 2]'(by omega)) (w[b + i + 2]'(by omega)) c2
      let r3 := IxMP.Word.subBorrowLo (w[d + i + 3]'(by omega)) (w[b + i + 3]'(by omega)) c3
      let c4 := IxMP.Word.subBorrowOut (w[d + i + 3]'(by omega)) (w[b + i + 3]'(by omega)) c3
      let w1 := w.set (d + i) r0 (by omega)
      let w2 := w1.set (d + i + 1) r1 (by dsimp only [w1]; rw [Array.size_set]; omega)
      let w3 := w2.set (d + i + 2) r2 (by dsimp only [w2, w1]; rw [Array.size_set, Array.size_set]; omega)
      let w4 := w3.set (d + i + 3) r3 (by dsimp only [w3, w2, w1]; rw [Array.size_set, Array.size_set, Array.size_set]; omega)
      have hs1 : w1.size = w.size := Array.size_set ..
      have hs2 : w2.size = w.size := by dsimp only [w2]; rw [Array.size_set, hs1]
      have hs3 : w3.size = w.size := by dsimp only [w3]; rw [Array.size_set, hs2]
      have hx1 : w1[d + i + 1]'(by omega) = w[d + i + 1]'(by omega) := hget w (d + i) (d + i + 1) r0 _ _ (by omega)
      have hy1 : w1[b + i + 1]'(by omega) = w[b + i + 1]'(by omega) := hget w (d + i) (b + i + 1) r0 _ _ hne01
      have hx2 : w2[d + i + 2]'(by omega) = w[d + i + 2]'(by omega) :=
        (hget w1 (d + i + 1) (d + i + 2) r1 _ _ (by omega)).trans (hget w (d + i) (d + i + 2) r0 _ _ (by omega))
      have hy2 : w2[b + i + 2]'(by omega) = w[b + i + 2]'(by omega) :=
        (hget w1 (d + i + 1) (b + i + 2) r1 _ _ hne12).trans (hget w (d + i) (b + i + 2) r0 _ _ hne02)
      have hx3 : w3[d + i + 3]'(by omega) = w[d + i + 3]'(by omega) :=
        (hget w2 (d + i + 2) (d + i + 3) r2 _ _ (by omega)).trans
          ((hget w1 (d + i + 1) (d + i + 3) r1 _ _ (by omega)).trans (hget w (d + i) (d + i + 3) r0 _ _ (by omega)))
      have hy3 : w3[b + i + 3]'(by omega) = w[b + i + 3]'(by omega) :=
        (hget w2 (d + i + 2) (b + i + 3) r2 _ _ hne23).trans
          ((hget w1 (d + i + 1) (b + i + 3) r1 _ _ hne13).trans (hget w (d + i) (b + i + 3) r0 _ _ hne03))
      have hstep0 : subInWLoop w (d + i) (b + i) e f c = subInWLoop w1 (d + i + 1) (b + i + 1) e f c1 := by
        conv => lhs; rw [subInWLoop, ite_eq_left (by omega : b + i < e),
          dite_eq_left (by omega : d + i < w.size), dite_eq_left (by omega : b + i < w.size)]
      have hstep1 : subInWLoop w1 (d + i + 1) (b + i + 1) e f c1 = subInWLoop w2 (d + i + 2) (b + i + 2) e f c2 := by
        conv => lhs; rw [subInWLoop, ite_eq_left (by omega : b + i + 1 < e),
          dite_eq_left (by omega : d + i + 1 < w1.size), dite_eq_left (by omega : b + i + 1 < w1.size)]
        dsimp only; rw [hx1, hy1]
      have hstep2 : subInWLoop w2 (d + i + 2) (b + i + 2) e f c2 = subInWLoop w3 (d + i + 3) (b + i + 3) e f c3 := by
        conv => lhs; rw [subInWLoop, ite_eq_left (by omega : b + i + 2 < e),
          dite_eq_left (by omega : d + i + 2 < w2.size), dite_eq_left (by omega : b + i + 2 < w2.size)]
        dsimp only; rw [hx2, hy2]
      have hstep3 : subInWLoop w3 (d + i + 3) (b + i + 3) e f c3 = subInWLoop w4 (d + (i + 4)) (b + (i + 4)) e f c4 := by
        conv => lhs; rw [subInWLoop, ite_eq_left (by omega : b + i + 3 < e),
          dite_eq_left (by omega : d + i + 3 < w3.size), dite_eq_left (by omega : b + i + 3 < w3.size)]
        dsimp only; rw [hx3, hy3, show d + i + 3 + 1 = d + (i + 4) by omega, show b + i + 3 + 1 = b + (i + 4) by omega]
      rw [hstep0, hstep1, hstep2, hstep3]
      exact subInWFast4Fuel_eq_loop d b e f hdisj fuel w4 (i + 4) c4
        (by dsimp only [w4]; rw [Array.size_set, hs3]; exact hd)
        (by dsimp only [w4]; rw [Array.size_set, hs3]; exact hb)
        (by omega)
    · rw [dite_eq_right h4]
      exact subInWFast_eq_loop d b e f ((e - b) - i) w i c hd hb rfl hi

theorem subInW_eq_loop (w : Array UInt64) (d b e f : Nat) (c : UInt64) :
    subInW w d b e f c = subInWLoop w d b e f c := by
  unfold subInW
  dsimp only
  split
  · split
    · split
      · rename_i hd hb hdisj
        have hdisj' : d = b ∨ d + (e - b) ≤ b ∨ b + (e - b) ≤ d := by
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hdisj
          rcases hdisj with (h | h) | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        exact subInWFast4Fuel_eq_loop d b e f hdisj' (e - b) w 0 c hd hb (Nat.zero_le _)
      · exact subInWFast_eq_loop d b e f (e - b) w 0 c ‹_› ‹_› (Nat.sub_zero _) (Nat.zero_le _)
    · rfl
  · rfl

theorem subInW_step (w : Array UInt64) (d b e f : Nat) (c : UInt64) (hbe : b < e)
    (hd : d < w.size) (hb : b < w.size) :
    subInW w d b e f c =
      subInW (w.set d (IxMP.Word.subBorrowLo w[d] w[b] c) hd) (d + 1) (b + 1) e f
        (IxMP.Word.subBorrowOut w[d] w[b] c) := by
  rw [subInW_eq_loop, subInW_eq_loop]
  conv => lhs; rw [subInWLoop]
  rw [ite_eq_left hbe, dite_eq_left hd, dite_eq_left hb]

/-- **`subInW` subtracts in place**: for some borrow out `β ≤ 1`,
`w'[d, m) + w[b, n) + c = w[d, m) + β · (2^64)^m` (`n ≤ m`), the rest unchanged. -/
theorem subInW_spec : ∀ (n : Nat) (w : Array UInt64) (d b e f m : Nat) (c : UInt64), e = b + n →
    f = d + m → n ≤ m → c.toNat ≤ 1 → f ≤ w.size → e ≤ w.size → (d ≤ b ∨ e ≤ d) →
    (subInW w d b e f c).size = w.size ∧
    (∀ j, j < d ∨ d + m ≤ j → limbAt (subInW w d b e f c) j = limbAt w j) ∧
    ∃ β : Nat, β ≤ 1 ∧
      natOfWindow (subInW w d b e f c) d m + natOfWindow w b n + c.toNat =
        natOfWindow w d m + β * (2 ^ 64) ^ m := by
  intro n
  induction n with
  | zero =>
    intro w d b e f m c he hf _ hc hfw _ _
    have hn : ¬ b < e := by somega
    rw [subInW_eq_loop, subInWLoop, ite_eq_right hn]
    by_cases hc0 : c = 0
    · rw [ite_eq_left hc0]
      refine ⟨rfl, fun _ _ => rfl, 0, Nat.zero_le 1, ?_⟩
      have h0 : c.toNat = 0 := by rw [hc0]; rfl
      rw [natOfWindow_zero, h0]
      all_goals somega
    · rw [ite_eq_right hc0]
      have hc1 : c.toNat = 1 := by
        have hne : c.toNat ≠ 0 := fun h => hc0 (UInt64.toNat_inj.mp (by rw [h]; rfl))
        somega
      obtain ⟨h1, h2, β, hβ, h4⟩ := decW_spec m w d f hf hfw
      refine ⟨h1, h2, β, hβ, ?_⟩
      rw [natOfWindow_zero, hc1, ← h4]
      all_goals somega
  | succ n ih =>
    intro w d b e f m c he hf hnm hc hfw hew hdb
    have hlt : b < e := by somega
    have hd' : d < w.size := by somega
    have hb' : b < w.size := by somega
    rw [subInW_step w d b e f c hlt hd' hb']
    have hstep := subBorrow_limb w[d] w[b] c hc
    have hdx : limbAt w d = w[d] := limbAt_of_lt hd'
    have hby : limbAt w b = w[b] := limbAt_of_lt hb'
    generalize hx : w[d] = x at hstep hdx ⊢
    generalize hy : w[b] = y at hstep hby ⊢
    have hs : (w.set d (IxMP.Word.subBorrowLo x y c) hd').size = w.size := Array.size_set ..
    obtain ⟨h1, h2, β, hβ, h4⟩ := ih (w.set d (IxMP.Word.subBorrowLo x y c) hd') (d + 1) (b + 1)
      e f (m - 1) (IxMP.Word.subBorrowOut x y c) (by somega) (by somega) (by somega) hstep.2
      (by rw [hs]; somega) (by rw [hs]; somega) (by somega)
    generalize hr : subInW (w.set d (IxMP.Word.subBorrowLo x y c) hd') (d + 1) (b + 1) e f
      (IxMP.Word.subBorrowOut x y c) = r at h1 h2 h4 ⊢
    refine ⟨by rw [h1, hs], ?_, β, hβ, ?_⟩
    · intro j hj
      rw [h2 j (by somega)]
      exact limbAt_set_ne w d _ hd' j (by somega)
    · have hrd : limbAt r d = IxMP.Word.subBorrowLo x y c := by
        rw [h2 d (by somega)]
        exact limbAt_set_self w d _ hd'
      have hwd : natOfWindow (w.set d (IxMP.Word.subBorrowLo x y c) hd') (d + 1) (m - 1) =
          natOfWindow w (d + 1) (m - 1) :=
        natOfWindow_set_of_le_or w d _ hd' (d + 1) (m - 1) (by somega)
      have hwb : natOfWindow (w.set d (IxMP.Word.subBorrowLo x y c) hd') (b + 1) n =
          natOfWindow w (b + 1) n := natOfWindow_set_of_le_or w d _ hd' (b + 1) n (by somega)
      rw [hwd, hwb] at h4
      have hm : m = (m - 1) + 1 := by somega
      rw [hm, natOfWindow_succ r, natOfWindow_succ w d, natOfWindow_succ w b, hrd, hdx, hby,
        mul_pow_succ]
      have h5 : 2 ^ 64 * (natOfWindow r (d + 1) (m - 1) + natOfWindow w (b + 1) n +
          (IxMP.Word.subBorrowOut x y c).toNat) =
          2 ^ 64 * (natOfWindow w (d + 1) (m - 1) + β * (2 ^ 64) ^ (m - 1)) := by rw [h4]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at h5
      have h6 := hstep.1
      somega

/-- **When the subtrahend is at most the window, `subInW` leaves exactly the difference.** -/
theorem natOfWindow_subInW (n : Nat) (w : Array UInt64) (d b e f m : Nat) (c : UInt64)
    (he : e = b + n) (hf : f = d + m) (hnm : n ≤ m) (hc : c.toNat ≤ 1) (hfw : f ≤ w.size)
    (hew : e ≤ w.size) (hdb : d ≤ b ∨ e ≤ d)
    (hle : natOfWindow w b n + c.toNat ≤ natOfWindow w d m) :
    natOfWindow (subInW w d b e f c) d m = natOfWindow w d m - natOfWindow w b n - c.toNat := by
  obtain ⟨_, _, β, hβ, h⟩ := subInW_spec n w d b e f m c he hf hnm hc hfw hew hdb
  have hl := natOfWindow_lt (subInW w d b e f c) d m
  rcases Nat.lt_or_ge β 1 with h0 | h1
  · have hβ0 : β = 0 := by somega
    rw [hβ0, Nat.zero_mul, Nat.add_zero] at h
    somega
  · have hle' : 1 * (2 ^ 64) ^ m ≤ β * (2 ^ 64) ^ m := Nat.mul_le_mul_right _ h1
    rw [Nat.one_mul] at hle'
    have hw := natOfWindow_lt w d m
    somega

/-! ## Tests: `isZeroW`, `ltUnW` -/

theorem isZeroW_step (w : Array UInt64) (a e : Nat) (hae : a < e) (ha : a < w.size) :
    isZeroW w a e = if w[a] = 0 then isZeroW w (a + 1) e else false := by
  conv => lhs; rw [isZeroW]
  rw [ite_eq_left hae, dite_eq_left ha]

/-- **`isZeroW` tests a window for zero.** -/
theorem isZeroW_iff : ∀ (n : Nat) (w : Array UInt64) (a e : Nat), e = a + n → e ≤ w.size →
    (isZeroW w a e = true ↔ natOfWindow w a n = 0) := by
  intro n
  induction n with
  | zero =>
    intro w a e he _
    have hn : ¬ a < e := by somega
    rw [isZeroW, ite_eq_right hn, natOfWindow_zero]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ n ih =>
    intro w a e he hew
    have hae : a < e := by somega
    have ha : a < w.size := by somega
    rw [isZeroW_step w a e hae ha, natOfWindow_succ, limbAt_of_lt ha]
    have ih' := ih w (a + 1) e (by somega) hew
    by_cases h0 : w[a] = 0
    · rw [ite_eq_left h0, ih', h0, UInt64.toNat_zero, Nat.zero_add]
      constructor
      · intro h; somega
      · intro h; somega
    · rw [ite_eq_right h0]
      have hne : (w[a]).toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp (by rw [h]; rfl))
      constructor
      · intro h; cases h
      · intro h; somega

/-- **`ltUnW` compares an `na`-limb window with an `nb ≤ na`-limb window.** -/
theorem ltUnW_iff (w : Array UInt64) (a na b nb : Nat) (hle : nb ≤ na) (ha : a + na ≤ w.size)
    (hb : b + nb ≤ w.size) :
    (ltUnW w a na b nb = true ↔ natOfWindow w a na < natOfWindow w b nb) := by
  unfold ltUnW
  rw [dite_eq_left (show a + nb ≤ w.size by somega), dite_eq_left hb, cmpN_eq]
  have hz := isZeroW_iff (na - nb) w (a + nb) (a + na) (by somega) ha
  have hsplit := natOfWindow_add w a nb (na - nb)
  have e1 : nb + (na - nb) = na := by somega
  rw [e1] at hsplit
  have hlo := natOfWindow_lt w a nb
  have hbl := natOfWindow_lt w b nb
  generalize natOfWindow w a nb = lo at hsplit hlo ⊢
  generalize natOfWindow w (a + nb) (na - nb) = hi at hsplit hz
  generalize natOfWindow w b nb = bv at hbl ⊢
  generalize natOfWindow w a na = av at hsplit ⊢
  generalize (2 ^ 64) ^ nb = P at hsplit hlo hbl
  rw [Bool.and_eq_true]
  by_cases hh : hi = 0
  · have hz1 : isZeroW w (a + nb) (a + na) = true := hz.mpr hh
    rw [hz1]
    rw [hh, Nat.mul_zero, Nat.add_zero] at hsplit
    rw [hsplit]
    rcases Nat.lt_trichotomy lo bv with h1 | h1 | h1
    · rw [Nat.compare_eq_lt.mpr h1]
      exact ⟨fun _ => h1, fun _ => ⟨rfl, rfl⟩⟩
    · rw [h1, (Nat.compare_eq_eq (a := bv) (b := bv)).mpr rfl]
      constructor
      · intro hc; exact absurd hc.2 (by decide)
      · intro hc; somega
    · rw [Nat.compare_eq_gt.mpr h1]
      constructor
      · intro hc; exact absurd hc.2 (by decide)
      · intro hc; somega
  · have hzf : isZeroW w (a + nb) (a + na) = false := by
      cases hq : isZeroW w (a + nb) (a + na)
      · rfl
      · exact absurd (hz.mp hq) hh
    rw [hzf]
    have hP : P ≤ P * hi := Nat.le_mul_of_pos_right P (Nat.pos_of_ne_zero hh)
    constructor
    · intro hc; cases hc.1
    · intro hc; somega

/-! ## The absolute difference -/

/-- The high limbs of `absDiffW`. -/
theorem absDiffHiW_spec (w : Array UInt64) (d a na nb : Nat) (hle : nb ≤ na) (hd : d + na < w.size)
    (ha : a + na ≤ d) (hc : (limbAt w (d + nb)).toNat ≤ 1) :
    (absDiffHiW w d a na nb).size = w.size ∧
    (∀ j, j < d + nb ∨ d + na < j → limbAt (absDiffHiW w d a na nb) j = limbAt w j) ∧
    ∃ β : Nat, β ≤ 1 ∧
      natOfWindow (absDiffHiW w d a na nb) (d + nb) (na - nb) + (limbAt w (d + nb)).toNat =
        natOfWindow w (a + nb) (na - nb) + β * (2 ^ 64) ^ (na - nb) := by
  have h1 : d + nb < w.size := by somega
  unfold absDiffHiW
  rw [dite_eq_left h1, ← limbAt_of_lt h1]
  obtain ⟨s1, f1, c1, v1⟩ := subCW_spec (na - nb) w (d + nb) (a + nb) (a + na) (limbAt w (d + nb))
    (by somega) hc (by somega) (by somega) (by somega)
  have e1 : d + nb + (na - nb) = d + na := by somega
  rw [e1] at f1 c1 v1
  exact ⟨s1, fun j hj => f1 j (by somega), _, c1, v1⟩

/-- **`absDiffW` is the absolute difference**: with `lt` telling whether `w[a, na) < w[b, nb)`
(`nb ≤ na`, both operands below the destination), `w'[d, na)` is the larger less the smaller;
only `w[d, na]` is written. -/
theorem absDiffW_spec (w : Array UInt64) (d a na b nb : Nat) (lt : Bool) (hle : nb ≤ na)
    (hd : d + na < w.size) (ha : a + na ≤ d) (hb : b + nb ≤ d)
    (hlt : lt = true ↔ natOfWindow w a na < natOfWindow w b nb) :
    (absDiffW w d a na b nb lt).size = w.size ∧
    (∀ j, j < d ∨ d + na < j → limbAt (absDiffW w d a na b nb lt) j = limbAt w j) ∧
    natOfWindow (absDiffW w d a na b nb lt) d na =
      if lt then natOfWindow w b nb - natOfWindow w a na
      else natOfWindow w a na - natOfWindow w b nb := by
  have hsplit := natOfWindow_add w a nb (na - nb)
  have e1 : nb + (na - nb) = na := by somega
  rw [e1] at hsplit
  have hPQ : (2 ^ 64) ^ na = (2 ^ 64) ^ nb * (2 ^ 64) ^ (na - nb) := by
    rw [← Nat.pow_add, e1]
  have hbl := natOfWindow_lt w b nb
  have hQl := natOfWindow_lt w (a + nb) (na - nb)
  cases lt with
  | false =>
    have hge : natOfWindow w b nb ≤ natOfWindow w a na := by
      apply Nat.le_of_not_lt
      intro h
      exact Bool.false_ne_true (hlt.mpr h)
    have hrw : absDiffW w d a na b nb false = absDiffHiW (subW w d a b (a + nb) 0) d a na nb := rfl
    rw [hrw]
    obtain ⟨s1, f1, c1, v1⟩ := subW_spec nb w d a b (a + nb) 0 rfl (by decide) (by somega) (by somega)
      (by somega) (by somega) (by somega)
    generalize hw1 : subW w d a b (a + nb) 0 = w1 at s1 f1 c1 v1
    obtain ⟨s2, f2, β2, hβ2, v2⟩ := absDiffHiW_spec w1 d a na nb hle (by rw [s1]; somega) ha c1
    generalize hr : absDiffHiW w1 d a na nb = r at s2 f2 v2
    have hhi : natOfWindow w1 (a + nb) (na - nb) = natOfWindow w (a + nb) (na - nb) :=
      natOfWindow_eq_of_agree (fun j h1 h2 => f1 j (by somega))
    have hlo : natOfWindow r d nb = natOfWindow w1 d nb :=
      natOfWindow_eq_of_agree (fun j h1 h2 => f2 j (by somega))
    rw [hhi] at v2
    refine ⟨by rw [s2, s1], ?_, ?_⟩
    · intro j hj
      rw [f2 j (by somega), f1 j (by somega)]
    · have hsr := natOfWindow_add r d nb (na - nb)
      rw [e1] at hsr
      have hrl := natOfWindow_lt r d na
      rw [hsr, hlo]
      show natOfWindow w1 d nb + (2 ^ 64) ^ nb * natOfWindow r (d + nb) (na - nb) =
        natOfWindow w a na - natOfWindow w b nb
      rw [hsr, hlo, hPQ] at hrl
      rw [hsplit] at hge ⊢
      rw [UInt64.toNat_zero] at v1
      generalize natOfWindow w1 d nb = L at v1 hrl ⊢
      generalize natOfWindow r (d + nb) (na - nb) = H at v2 hrl ⊢
      generalize (limbAt w1 (d + nb)).toNat = β1 at v1 v2 c1
      generalize natOfWindow w a nb = Alo at v1 hge ⊢
      generalize natOfWindow w (a + nb) (na - nb) = Ahi at v2 hge ⊢
      generalize natOfWindow w b nb = Bv at v1 hge ⊢
      generalize (2 ^ 64) ^ nb = P at v1 hrl hge ⊢
      generalize (2 ^ 64) ^ (na - nb) = Q at v2 hrl
      have hm : P * (H + β1) = P * (Ahi + β2 * Q) := by rw [v2]
      rw [Nat.mul_add, Nat.mul_add] at hm
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hβ2 with h0 | h0
      · rw [h0, Nat.zero_mul, Nat.mul_zero] at hm
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp c1 with h1 | h1
        · rw [h1, Nat.zero_mul] at v1
          rw [h1, Nat.mul_zero] at hm
          somega
        · rw [h1, Nat.one_mul] at v1
          rw [h1, Nat.mul_one] at hm
          somega
      · rw [h0, Nat.one_mul] at hm
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp c1 with h1 | h1
        · rw [h1, Nat.zero_mul] at v1
          rw [h1, Nat.mul_zero] at hm
          somega
        · rw [h1, Nat.one_mul] at v1
          rw [h1, Nat.mul_one] at hm
          somega
  | true =>
    have hltv : natOfWindow w a na < natOfWindow w b nb := hlt.mp rfl
    have hrw : absDiffW w d a na b nb true = absDiffHiW (subW w d b a (b + nb) 0) d a na nb := rfl
    rw [hrw]
    -- the first operand's high limbs are zero, since it is below the second, which has `nb` limbs
    have hAhi : natOfWindow w (a + nb) (na - nb) = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hpos
      have hP : (2 ^ 64) ^ nb ≤ (2 ^ 64) ^ nb * natOfWindow w (a + nb) (na - nb) :=
        Nat.le_mul_of_pos_right _ hpos
      somega
    have hAlo : natOfWindow w a na = natOfWindow w a nb := by
      rw [hsplit, hAhi, Nat.mul_zero, Nat.add_zero]
    obtain ⟨s1, f1, c1, v1⟩ := subW_spec nb w d b a (b + nb) 0 rfl (by decide) (by somega) (by somega)
      (by somega) (by somega) (by somega)
    generalize hw1 : subW w d b a (b + nb) 0 = w1 at s1 f1 c1 v1
    have hL := natOfWindow_lt w1 d nb
    have hβ1 : (limbAt w1 (d + nb)).toNat = 0 := by
      rw [UInt64.toNat_zero, ← hAlo] at v1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp c1 with h1 | h1
      · exact h1
      · rw [h1, Nat.one_mul] at v1
        somega
    obtain ⟨s2, f2, β2, hβ2, v2⟩ := absDiffHiW_spec w1 d a na nb hle (by rw [s1]; somega) ha c1
    generalize hr : absDiffHiW w1 d a na nb = r at s2 f2 v2
    have hhi : natOfWindow w1 (a + nb) (na - nb) = natOfWindow w (a + nb) (na - nb) :=
      natOfWindow_eq_of_agree (fun j h1 h2 => f1 j (by somega))
    have hlo : natOfWindow r d nb = natOfWindow w1 d nb :=
      natOfWindow_eq_of_agree (fun j h1 h2 => f2 j (by somega))
    rw [hhi, hAhi, hβ1, Nat.add_zero, Nat.zero_add] at v2
    have hH : natOfWindow r (d + nb) (na - nb) = 0 := by
      have hHl := natOfWindow_lt r (d + nb) (na - nb)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hβ2 with h0 | h0
      · rw [h0, Nat.zero_mul] at v2; exact v2
      · rw [h0, Nat.one_mul] at v2; somega
    refine ⟨by rw [s2, s1], ?_, ?_⟩
    · intro j hj
      rw [f2 j (by somega), f1 j (by somega)]
    · have hsr := natOfWindow_add r d nb (na - nb)
      rw [e1] at hsr
      rw [hsr, hlo, hH, Nat.mul_zero, Nat.add_zero, hAlo]
      show natOfWindow w1 d nb = natOfWindow w b nb - natOfWindow w a nb
      simp only [UInt64.toNat_zero, hβ1, Nat.zero_mul, Nat.add_zero] at v1
      somega

/-! ## Rows -/

private theorem work_addCarryLo_zero (a k : UInt64) (hk : k.toNat ≤ 1) :
    IxMP.Word.addCarryLo a 0 k = a + k := by
  apply UInt64.toNat_inj.mp
  have h1 := IxMP.Word.addCarryLo_toNat a 0 k
  have hco : carryOf k.toNat = k.toNat := by
    unfold carryOf
    by_cases hz : k.toNat = 0
    · rw [hz, ite_eq_left rfl]
    · rw [ite_eq_right hz]; omega
  rw [h1, UInt64.toNat_zero, Nat.add_zero, hco, UInt64.toNat_add]

theorem mulRowWFast_eq_loop (d a e : Nat) (m : UInt64) :
    ∀ (k : Nat) (w : Array UInt64) (i : Nat) (c : UInt64)
      (hd : d + (e - a) < w.size) (ha : a + (e - a) ≤ w.size),
      (e - a) - i = k → i ≤ e - a →
      mulRowWFast w d a (e - a) m hd ha i c = mulRowWLoop w (d + i) (a + i) e m c
  | 0, w, i, c, hd, ha, hk, hi => by
    have hna : ¬ a + i < e := by somega
    have hdi : i = e - a := by somega
    have hd' : d + i < w.size := by somega
    rw [mulRowWFast, hk, mulRowWFastFuel, mulRowWLoop, ite_eq_right hna, dite_eq_left hd']
    simp only [hdi]
  | k + 1, w, i, c, hd, ha, hk, hi => by
    have hin : i < e - a := by somega
    have hae : a + i < e := by somega
    have hdi : d + i < w.size := by somega
    have hai : a + i < w.size := by somega
    rw [mulRowWFast, hk, mulRowWFastFuel, dite_eq_left hin, mulRowWLoop, ite_eq_left hae, dite_eq_left hdi, dite_eq_left hai]
    dsimp only
    rw [work_addCarryLo_zero _ _ (IxMP.Word.addCarryOut_le_one ..)]
    rw [show d + i + 1 = d + (i + 1) by somega, show a + i + 1 = a + (i + 1) by somega]
    have hrec := mulRowWFast_eq_loop d a e m k
      (w.set (d + i) (IxMP.Word.addCarryLo (IxMP.Word.mulWideLo (w[a + i]'hai) m) c 0) hdi)
      (i + 1)
      (IxMP.Word.mulWideHi (w[a + i]'hai) m + IxMP.Word.addCarryOut (IxMP.Word.mulWideLo (w[a + i]'hai) m) c 0)
      (by rw [Array.size_set]; exact hd) (by rw [Array.size_set]; exact ha) (by somega) hin
    rw [mulRowWFast, show e - a - (i + 1) = k by somega] at hrec
    exact hrec

private theorem workp_u32_add1 {x : UInt32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1).toNat = x.toNat + 1 := by
  change (x.toNat + 1) % 2 ^ 32 = x.toNat + 1; exact Nat.mod_eq_of_lt h

private theorem workp_u32_add2 {x : UInt32} (h : x.toNat + 2 < 2 ^ 32) :
    (x + 2).toNat = x.toNat + 2 := by
  change (x.toNat + 2) % 2 ^ 32 = x.toNat + 2; exact Nat.mod_eq_of_lt h

private theorem workp_u32_ofNat {n : Nat} (h : n < 2 ^ 32) :
    (UInt32.ofNat n).toNat = n := by
  change n % 2 ^ 32 = n; exact Nat.mod_eq_of_lt h

private theorem mulRowWFastU32_eq_loop (e : Nat) (m : UInt64) :
    ∀ (rem : Nat) (w : Array UInt64) (d a : UInt32) (c : UInt64)
      (hd : d.toNat + rem < w.size) (ha : a.toNat + rem ≤ w.size)
      (hd32 : d.toNat + rem < 2 ^ 32) (ha32 : a.toNat + rem < 2 ^ 32),
      e - a.toNat = rem →
      mulRowWFastU32 w d a m c rem hd ha hd32 ha32 = mulRowWLoop w d.toNat a.toNat e m c
  | 0, w, d, a, c, hd, _, _, _, hrem => by
    have hna : ¬ a.toNat < e := by somega
    have hd' : d.toNat < w.size := by somega
    rw [mulRowWFastU32, mulRowWLoop, ite_eq_right hna, dite_eq_left hd']
  | rem' + 1, w, d, a, c, hd, ha, hd32, ha32, hrem => by
    have hae : a.toNat < e := by somega
    have hd' : d.toNat < w.size := by somega
    have ha' : a.toNat < w.size := by somega
    rw [mulRowWFastU32, mulRowWLoop, ite_eq_left hae, dite_eq_left hd', dite_eq_left ha']
    dsimp only
    rw [work_addCarryLo_zero _ _ (IxMP.Word.addCarryOut_le_one ..)]
    refine (mulRowWFastU32_eq_loop e m rem' _ (d + 1) (a + 1) _
      (by rw [Array.size_set, workp_u32_add1 (by somega)]; somega)
      (by rw [Array.size_set, workp_u32_add1 (by somega)]; somega)
      (by rw [workp_u32_add1 (by somega)]; somega)
      (by rw [workp_u32_add1 (by somega)]; somega)
      (by rw [workp_u32_add1 (by somega)]; somega)).trans ?_
    rw [workp_u32_add1 (by somega), workp_u32_add1 (by somega)]

theorem mulRowW_eq_loop (w : Array UInt64) (d a e : Nat) (m c : UInt64) :
    mulRowW w d a e m c = mulRowWLoop w d a e m c := by
  unfold mulRowW
  dsimp only
  split
  · split
    · split
      · rename_i hd ha h32
        refine (mulRowWFastU32_eq_loop e m (UInt32.ofNat (e - a)).toNat w
          (UInt32.ofNat d) (UInt32.ofNat a) c
          (by rw [workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)]; exact hd)
          (by rw [workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)]; exact ha)
          (by rw [workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)]; exact h32.1)
          (by rw [workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)]; exact h32.2)
          (by rw [workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)])).trans ?_
        rw [workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)]
      · exact mulRowWFast_eq_loop d a e m (e - a) w 0 c ‹_› ‹_› (Nat.sub_zero _) (Nat.zero_le _)
    · rfl
  · rfl

theorem mulRowW_step (w : Array UInt64) (d a e : Nat) (m c : UInt64) (hae : a < e)
    (hd : d < w.size) (ha : a < w.size) :
    mulRowW w d a e m c =
      mulRowW (w.set d (mulLow w[a] m c) hd) (d + 1) (a + 1) e m (mulCarry w[a] m c) := by
  rw [mulRowW_eq_loop, mulRowW_eq_loop]
  conv => lhs; rw [mulRowWLoop]
  rw [ite_eq_left hae, dite_eq_left hd, dite_eq_left ha]
  all_goals rfl

/-- **`mulRowW` multiplies a window by a limb**: `w'[d, n + 1) = w[a, n) * m + c`, the rest
unchanged. -/
theorem mulRowW_spec : ∀ (n : Nat) (w : Array UInt64) (d a e : Nat) (m c : UInt64), e = a + n →
    d + n < w.size → e ≤ w.size → (d ≤ a ∨ e ≤ d) →
    (mulRowW w d a e m c).size = w.size ∧
    (∀ j, j < d ∨ d + n < j → limbAt (mulRowW w d a e m c) j = limbAt w j) ∧
    natOfWindow (mulRowW w d a e m c) d (n + 1) = natOfWindow w a n * m.toNat + c.toNat := by
  intro n
  induction n with
  | zero =>
    intro w d a e m c he hd _ _
    have hn : ¬ a < e := by somega
    have hd0 : d < w.size := by somega
    rw [mulRowW_eq_loop, mulRowWLoop, ite_eq_right hn, dite_eq_left hd0]
    refine ⟨Array.size_set .., ?_, ?_⟩
    · intro j hj
      exact limbAt_set_ne w d c hd0 j (by somega)
    · rw [natOfWindow_succ, natOfWindow_zero, natOfWindow_zero, limbAt_set_self]
      all_goals somega
  | succ n ih =>
    intro w d a e m c he hd hea hda
    have hlt : a < e := by somega
    have hd' : d < w.size := by somega
    have ha' : a < w.size := by somega
    rw [mulRowW_step w d a e m c hlt hd' ha']
    have hstep := mul_limb w[a] m c
    have hax : limbAt w a = w[a] := limbAt_of_lt ha'
    generalize hx : w[a] = x at hstep hax ⊢
    have hs : (w.set d (mulLow x m c) hd').size = w.size := Array.size_set ..
    obtain ⟨h1, h2, h4⟩ := ih (w.set d (mulLow x m c) hd') (d + 1) (a + 1) e m (mulCarry x m c)
      (by somega) (by rw [hs]; somega) (by rw [hs]; somega) (by somega)
    generalize hr : mulRowW (w.set d (mulLow x m c) hd') (d + 1) (a + 1) e m (mulCarry x m c) = r
      at h1 h2 h4 ⊢
    refine ⟨by rw [h1, hs], ?_, ?_⟩
    · intro j hj
      rw [h2 j (by somega)]
      exact limbAt_set_ne w d _ hd' j (by somega)
    · have hrd : limbAt r d = mulLow x m c := by
        rw [h2 d (by somega)]
        exact limbAt_set_self w d _ hd'
      rw [natOfWindow_set_of_le_or w d _ hd' (a + 1) n (by somega)] at h4
      rw [natOfWindow_succ r d (n + 1), natOfWindow_succ w a n, hrd, hax, add_mul_base, h4,
        Nat.mul_add]
      somega

theorem addMulRowWFast_eq_loop (d a e : Nat) (m : UInt64) :
    ∀ (k : Nat) (w : Array UInt64) (i : Nat) (c : UInt64)
      (hd : d + (e - a) < w.size) (ha : a + (e - a) ≤ w.size),
      (e - a) - i = k → i ≤ e - a →
      addMulRowWFast w d a (e - a) m hd ha i c = addMulRowWLoop w (d + i) (a + i) e m c
  | 0, w, i, c, hd, ha, hk, hi => by
    have hna : ¬ a + i < e := by somega
    have hdi : i = e - a := by somega
    have hd' : d + i < w.size := by somega
    rw [addMulRowWFast, hk, addMulRowWFastFuel, addMulRowWLoop, ite_eq_right hna, dite_eq_left hd']
    simp only [hdi]
  | k + 1, w, i, c, hd, ha, hk, hi => by
    have hin : i < e - a := by somega
    have hae : a + i < e := by somega
    have hdi : d + i < w.size := by somega
    have hai : a + i < w.size := by somega
    rw [addMulRowWFast, hk, addMulRowWFastFuel, dite_eq_left hin, addMulRowWLoop, ite_eq_left hae, dite_eq_left hdi,
      dite_eq_left hai]
    dsimp only
    rw [work_addCarryLo_zero _ _ (IxMP.Word.addCarryOut_le_one ..),
      work_addCarryLo_zero _ _ (IxMP.Word.addCarryOut_le_one ..)]
    rw [show d + i + 1 = d + (i + 1) by somega, show a + i + 1 = a + (i + 1) by somega]
    have hrec := addMulRowWFast_eq_loop d a e m k
      (w.set (d + i) (IxMP.Word.addCarryLo (IxMP.Word.addCarryLo (IxMP.Word.mulWideLo (w[a + i]'hai) m) (w[d + i]'hdi) 0) c 0) hdi)
      (i + 1)
      (IxMP.Word.mulWideHi (w[a + i]'hai) m + IxMP.Word.addCarryOut (IxMP.Word.mulWideLo (w[a + i]'hai) m) (w[d + i]'hdi) 0 +
        IxMP.Word.addCarryOut (IxMP.Word.addCarryLo (IxMP.Word.mulWideLo (w[a + i]'hai) m) (w[d + i]'hdi) 0) c 0)
      (by rw [Array.size_set]; exact hd) (by rw [Array.size_set]; exact ha) (by somega) hin
    rw [addMulRowWFast, show e - a - (i + 1) = k by somega] at hrec
    exact hrec

private theorem addMulRowWFastU32_eq_loop (e : Nat) (m : UInt64) :
    ∀ (rem : Nat) (w : Array UInt64) (d a : UInt32) (c : UInt64)
      (hd : d.toNat + rem < w.size) (ha : a.toNat + rem ≤ w.size)
      (hd32 : d.toNat + rem < 2 ^ 32) (ha32 : a.toNat + rem < 2 ^ 32),
      e - a.toNat = rem →
      addMulRowWFastU32 w d a m c rem hd ha hd32 ha32 = addMulRowWLoop w d.toNat a.toNat e m c
  | 0, w, d, a, c, hd, _, _, _, hrem => by
    have hna : ¬ a.toNat < e := by somega
    have hd' : d.toNat < w.size := by somega
    rw [addMulRowWFastU32, addMulRowWLoop, ite_eq_right hna, dite_eq_left hd']
  | rem' + 1, w, d, a, c, hd, ha, hd32, ha32, hrem => by
    have hae : a.toNat < e := by somega
    have hd' : d.toNat < w.size := by somega
    have ha' : a.toNat < w.size := by somega
    rw [addMulRowWFastU32, addMulRowWLoop, ite_eq_left hae, dite_eq_left hd', dite_eq_left ha']
    dsimp only
    rw [work_addCarryLo_zero _ _ (IxMP.Word.addCarryOut_le_one ..),
      work_addCarryLo_zero _ _ (IxMP.Word.addCarryOut_le_one ..)]
    refine (addMulRowWFastU32_eq_loop e m rem' _ (d + 1) (a + 1) _
      (by rw [Array.size_set, workp_u32_add1 (by somega)]; somega)
      (by rw [Array.size_set, workp_u32_add1 (by somega)]; somega)
      (by rw [workp_u32_add1 (by somega)]; somega)
      (by rw [workp_u32_add1 (by somega)]; somega)
      (by rw [workp_u32_add1 (by somega)]; somega)).trans ?_
    rw [workp_u32_add1 (by somega), workp_u32_add1 (by somega)]

theorem addMulRowW_eq_loop (w : Array UInt64) (d a e : Nat) (m c : UInt64) :
    addMulRowW w d a e m c = addMulRowWLoop w d a e m c := by
  unfold addMulRowW
  dsimp only
  split
  · split
    · split
      · rename_i hd ha h32
        refine (addMulRowWFastU32_eq_loop e m (UInt32.ofNat (e - a)).toNat w
          (UInt32.ofNat d) (UInt32.ofNat a) c
          (by rw [workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)]; exact hd)
          (by rw [workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)]; exact ha)
          (by rw [workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)]; exact h32.1)
          (by rw [workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)]; exact h32.2)
          (by rw [workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)])).trans ?_
        rw [workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)]
      · exact addMulRowWFast_eq_loop d a e m (e - a) w 0 c ‹_› ‹_› (Nat.sub_zero _) (Nat.zero_le _)
    · rfl
  · rfl

theorem addMulRowW_step (w : Array UInt64) (d a e : Nat) (m c : UInt64) (hae : a < e)
    (hd : d < w.size) (ha : a < w.size) :
    addMulRowW w d a e m c =
      addMulRowW (w.set d (addMulLow w[a] m w[d] c) hd) (d + 1) (a + 1) e m
        (addMulCarry w[a] m w[d] c) := by
  rw [addMulRowW_eq_loop, addMulRowW_eq_loop]
  conv => lhs; rw [addMulRowWLoop]
  rw [ite_eq_left hae, dite_eq_left hd, dite_eq_left ha]
  all_goals rfl

/-- **`addMulRowW` is a multiply-add**: `w'[d, n + 1) = w[d, n) + w[a, n) * m + c`, the rest
unchanged. -/
theorem addMulRowW_spec : ∀ (n : Nat) (w : Array UInt64) (d a e : Nat) (m c : UInt64), e = a + n →
    d + n < w.size → e ≤ w.size → (d ≤ a ∨ e ≤ d) →
    (addMulRowW w d a e m c).size = w.size ∧
    (∀ j, j < d ∨ d + n < j → limbAt (addMulRowW w d a e m c) j = limbAt w j) ∧
    natOfWindow (addMulRowW w d a e m c) d (n + 1) =
      natOfWindow w d n + natOfWindow w a n * m.toNat + c.toNat := by
  intro n
  induction n with
  | zero =>
    intro w d a e m c he hd _ _
    have hn : ¬ a < e := by somega
    have hd0 : d < w.size := by somega
    rw [addMulRowW_eq_loop, addMulRowWLoop, ite_eq_right hn, dite_eq_left hd0]
    refine ⟨Array.size_set .., ?_, ?_⟩
    · intro j hj
      exact limbAt_set_ne w d c hd0 j (by somega)
    · rw [natOfWindow_succ, natOfWindow_zero, natOfWindow_zero, natOfWindow_zero, limbAt_set_self]
      all_goals somega
  | succ n ih =>
    intro w d a e m c he hd hea hda
    have hlt : a < e := by somega
    have hd' : d < w.size := by somega
    have ha' : a < w.size := by somega
    rw [addMulRowW_step w d a e m c hlt hd' ha']
    have hstep := addMul_limb w[a] m w[d] c
    have hax : limbAt w a = w[a] := limbAt_of_lt ha'
    have hdt : limbAt w d = w[d] := limbAt_of_lt hd'
    generalize hx : w[a] = x at hstep hax ⊢
    generalize ht : w[d] = t at hstep hdt ⊢
    have hs : (w.set d (addMulLow x m t c) hd').size = w.size := Array.size_set ..
    obtain ⟨h1, h2, h4⟩ := ih (w.set d (addMulLow x m t c) hd') (d + 1) (a + 1) e m
      (addMulCarry x m t c) (by somega) (by rw [hs]; somega) (by rw [hs]; somega) (by somega)
    generalize hr : addMulRowW (w.set d (addMulLow x m t c) hd') (d + 1) (a + 1) e m
      (addMulCarry x m t c) = r at h1 h2 h4 ⊢
    refine ⟨by rw [h1, hs], ?_, ?_⟩
    · intro j hj
      rw [h2 j (by somega)]
      exact limbAt_set_ne w d _ hd' j (by somega)
    · have hrd : limbAt r d = addMulLow x m t c := by
        rw [h2 d (by somega)]
        exact limbAt_set_self w d _ hd'
      rw [natOfWindow_set_of_le_or w d _ hd' (a + 1) n (by somega),
        natOfWindow_set_of_le_or w d _ hd' (d + 1) n (by somega)] at h4
      rw [natOfWindow_succ r d (n + 1), natOfWindow_succ w d n, natOfWindow_succ w a n, hrd, hax,
        hdt, add_mul_base, h4, Nat.mul_add, Nat.mul_add]
      somega

/-! ## The schoolbook product -/

theorem addRowsW_step (w : Array UInt64) (d a e b f : Nat) (hbf : b < f) (hb : b < w.size) :
    addRowsW w d a e b f = addRowsW (addMulRowW w d a e w[b] 0) (d + 1) a e (b + 1) f := by
  conv => lhs; rw [addRowsW]
  rw [ite_eq_left hbf, dite_eq_left hb]

/-- The arithmetic of one row of the product: the low limb of the row, then the rows above. -/
theorem row_step_arith (W A y X1 L1 R Bk : Nat)
    (hrow : L1 + 2 ^ 64 * X1 = W + A * y) (hrest : R = X1 + A * Bk) :
    L1 + 2 ^ 64 * R = W + A * (y + 2 ^ 64 * Bk) := by
  rw [hrest, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm A (2 ^ 64) Bk]
  somega

/-- **The rows `b ..< f` of a schoolbook product**: with `n` limbs of `a` and `k` rows,
`w'[d, n + k) = w[d, n) + w[a, n) * w[b, k)`, the rest unchanged (the rows' region is disjoint from
both operands). -/
theorem addRowsW_spec (n : Nat) : ∀ (k : Nat) (w : Array UInt64) (d a e b f : Nat), f = b + k →
    e = a + n → d + n + k ≤ w.size → e ≤ w.size → f ≤ w.size → (d + n + k ≤ a ∨ e ≤ d) →
    (d + n + k ≤ b ∨ f ≤ d) →
    (addRowsW w d a e b f).size = w.size ∧
    (∀ j, j < d ∨ d + n + k ≤ j → limbAt (addRowsW w d a e b f) j = limbAt w j) ∧
    natOfWindow (addRowsW w d a e b f) d (n + k) =
      natOfWindow w d n + natOfWindow w a n * natOfWindow w b k := by
  intro k
  induction k with
  | zero =>
    intro w d a e b f hf _ _ _ _ _ _
    have hn : ¬ b < f := by somega
    rw [addRowsW, ite_eq_right hn]
    refine ⟨rfl, fun _ _ => rfl, ?_⟩
    simp only [natOfWindow_zero, Nat.mul_zero, Nat.add_zero]
  | succ k ih =>
    intro w d a e b f hf he hd hew hfw hda hdb
    have hbf : b < f := by somega
    have hb : b < w.size := by somega
    rw [addRowsW_step w d a e b f hbf hb]
    have hby : limbAt w b = w[b] := limbAt_of_lt hb
    generalize hy : w[b] = y at hby ⊢
    obtain ⟨s1, f1, v1⟩ := addMulRowW_spec n w d a e y 0 he (by somega) hew (by somega)
    generalize hw1 : addMulRowW w d a e y 0 = w1 at s1 f1 v1
    obtain ⟨s2, f2, v2⟩ := ih w1 (d + 1) a e (b + 1) f (by somega) he (by rw [s1]; somega)
      (by rw [s1]; somega) (by rw [s1]; somega) (by somega) (by somega)
    generalize hr : addRowsW w1 (d + 1) a e (b + 1) f = r at s2 f2 v2
    have hA : natOfWindow w1 a n = natOfWindow w a n :=
      natOfWindow_eq_of_agree (fun j h1 h2 => f1 j (by somega))
    have hB : natOfWindow w1 (b + 1) k = natOfWindow w (b + 1) k :=
      natOfWindow_eq_of_agree (fun j h1 h2 => f1 j (by somega))
    rw [hA, hB] at v2
    refine ⟨by rw [s2, s1], ?_, ?_⟩
    · intro j hj
      rw [f2 j (by somega), f1 j (by somega)]
    · have hrd : limbAt r d = limbAt w1 d := f2 d (by somega)
      have e2 : n + (k + 1) = (n + k) + 1 := by somega
      rw [e2, natOfWindow_succ r d (n + k), hrd, natOfWindow_succ w b k, hby]
      rw [natOfWindow_succ w1 d n, UInt64.toNat_zero, Nat.add_zero] at v1
      exact row_step_arith _ _ _ _ _ _ _ v1 v2

theorem addMul2RowWFast_eq_loop (d a e : Nat) (m0 m1 : UInt64) :
    ∀ (k : Nat) (w : Array UInt64) (i : Nat) (c0 c1 : UInt64)
      (hd : d + (e - a) + 1 < w.size) (ha : a + (e - a) ≤ w.size),
      (e - a) - i = k → i ≤ e - a →
      addMul2RowWFast w d a (e - a) m0 m1 hd ha i c0 c1 = addMul2RowWLoop w (d + i) (a + i) e m0 m1 c0 c1
  | 0, w, i, c0, c1, hd, ha, hk, hi => by
    have hni : ¬ i < e - a := by somega
    have hna : ¬ a + i < e := by somega
    have hdi : i = e - a := by somega
    have hd1 : d + i + 1 < w.size := by somega
    rw [addMul2RowWFast, hk, addMul2RowWFastFuel, addMul2RowWLoop, ite_eq_right hna, dite_eq_left hd1]
    simp only [hdi]
  | k + 1, w, i, c0, c1, hd, ha, hk, hi => by
    have hin : i < e - a := by somega
    have hae : a + i < e := by somega
    have hdi : d + i < w.size := by somega
    have hai : a + i < w.size := by somega
    rw [addMul2RowWFast, hk, addMul2RowWFastFuel, dite_eq_left hin, addMul2RowWLoop, ite_eq_left hae, dite_eq_left hdi,
      dite_eq_left hai]
    dsimp only
    rw [work_addCarryLo_zero _ _ (IxMP.Word.addCarryOut_le_one ..),
      work_addCarryLo_zero _ _ (IxMP.Word.addCarryOut_le_one ..),
      work_addCarryLo_zero _ _ (IxMP.Word.addCarryOut_le_one ..),
      work_addCarryLo_zero _ _ (IxMP.Word.addCarryOut_le_one ..)]
    rw [show d + i + 1 = d + (i + 1) by somega, show a + i + 1 = a + (i + 1) by somega,
      show k = e - a - (i + 1) by somega]
    exact addMul2RowWFast_eq_loop d a e m0 m1 k _ (i + 1) _ _
      (by rw [Array.size_set]; exact hd) (by rw [Array.size_set]; exact ha) (by somega) hin

private theorem addMul2RowWLoop_step_fast (w : Array UInt64) (d a e : Nat)
    (m0 m1 c0 c1 : UInt64) (hae : a < e) (hd : d < w.size) (ha : a < w.size) :
    addMul2RowWLoop w d a e m0 m1 c0 c1 =
      let t := w[d]'hd
      let x := w[a]'ha
      let h0 := IxMP.Word.mulWideHi x m0
      let l0 := IxMP.Word.mulWideLo x m0
      let h1 := IxMP.Word.mulWideHi x m1
      let l1 := IxMP.Word.mulWideLo x m1
      let s0 := IxMP.Word.addCarryLo l0 t 0
      let k1 := IxMP.Word.addCarryOut l0 t 0
      let h0a := IxMP.Word.addCarryLo h0 0 k1
      let s1 := IxMP.Word.addCarryLo l1 c1 0
      let k3 := IxMP.Word.addCarryOut l1 c1 0
      let h1a := IxMP.Word.addCarryLo h1 0 k3
      let r := IxMP.Word.addCarryLo s0 c0 0
      let k2 := IxMP.Word.addCarryOut s0 c0 0
      let mid := IxMP.Word.addCarryLo h0a 0 k2
      let c0' := IxMP.Word.addCarryLo s1 mid 0
      let k4 := IxMP.Word.addCarryOut s1 mid 0
      let c1' := IxMP.Word.addCarryLo h1a 0 k4
      addMul2RowWLoop (w.set d r hd) (d + 1) (a + 1) e m0 m1 c0' c1' := by
  conv => lhs; rw [addMul2RowWLoop, ite_eq_left hae, dite_eq_left hd, dite_eq_left ha]
  dsimp only
  rw [work_addCarryLo_zero _ _ (IxMP.Word.addCarryOut_le_one ..),
    work_addCarryLo_zero _ _ (IxMP.Word.addCarryOut_le_one ..),
    work_addCarryLo_zero _ _ (IxMP.Word.addCarryOut_le_one ..),
    work_addCarryLo_zero _ _ (IxMP.Word.addCarryOut_le_one ..)]

private theorem addMul2RowWLoop_chain (w w' : Array UInt64) (d a e : Nat)
    (m0 m1 c0 c1 c0' c1' : UInt64) (res : Array UInt64)
    (hae : a < e) (hd : d < w.size) (ha : a < w.size)
    (hw : w' = w.set d (IxMP.Word.addCarryLo (IxMP.Word.addCarryLo
      (IxMP.Word.mulWideLo (w[a]'ha) m0) (w[d]'hd) 0) c0 0) hd)
    (hc0 : c0' = IxMP.Word.addCarryLo (IxMP.Word.addCarryLo (IxMP.Word.mulWideLo (w[a]'ha) m1) c1 0)
      (IxMP.Word.addCarryLo (IxMP.Word.addCarryLo (IxMP.Word.mulWideHi (w[a]'ha) m0) 0
        (IxMP.Word.addCarryOut (IxMP.Word.mulWideLo (w[a]'ha) m0) (w[d]'hd) 0)) 0
        (IxMP.Word.addCarryOut (IxMP.Word.addCarryLo
          (IxMP.Word.mulWideLo (w[a]'ha) m0) (w[d]'hd) 0) c0 0)) 0)
    (hc1 : c1' = IxMP.Word.addCarryLo (IxMP.Word.addCarryLo (IxMP.Word.mulWideHi (w[a]'ha) m1) 0
        (IxMP.Word.addCarryOut (IxMP.Word.mulWideLo (w[a]'ha) m1) c1 0)) 0
      (IxMP.Word.addCarryOut (IxMP.Word.addCarryLo (IxMP.Word.mulWideLo (w[a]'ha) m1) c1 0)
        (IxMP.Word.addCarryLo (IxMP.Word.addCarryLo (IxMP.Word.mulWideHi (w[a]'ha) m0) 0
          (IxMP.Word.addCarryOut (IxMP.Word.mulWideLo (w[a]'ha) m0) (w[d]'hd) 0)) 0
          (IxMP.Word.addCarryOut (IxMP.Word.addCarryLo
            (IxMP.Word.mulWideLo (w[a]'ha) m0) (w[d]'hd) 0) c0 0)) 0))
    (hnext : res = addMul2RowWLoop w' (d + 1) (a + 1) e m0 m1 c0' c1') :
    res = addMul2RowWLoop w d a e m0 m1 c0 c1 := by
  rw [hnext, hw, hc0, hc1, addMul2RowWLoop_step_fast w d a e m0 m1 c0 c1 hae hd ha]

private theorem addMul2RowWFast2Fuel_eq_loop (d a e : Nat) (m0 m1 : UInt64) :
    ∀ (fuel : Nat) (w : Array UInt64) (i : Nat) (c0 c1 : UInt64)
      (hd : d + (e - a) + 1 < w.size) (ha : a + (e - a) ≤ w.size),
      i ≤ e - a →
      addMul2RowWFast2Fuel w d a (e - a) m0 m1 hd ha i c0 c1 fuel =
        addMul2RowWLoop w (d + i) (a + i) e m0 m1 c0 c1
  | 0, w, i, c0, c1, hd, ha, hi =>
    addMul2RowWFast_eq_loop d a e m0 m1 ((e - a) - i) w i c0 c1 hd ha rfl hi
  | fuel + 1, w, i, c0, c1, hd, ha, hi => by
    rw [addMul2RowWFast2Fuel]
    by_cases h2 : i + 1 < e - a
    · rw [dite_eq_left h2]
      let d0 := d + i
      let a0 := a + i
      let hd0 : d0 < w.size := by somega
      let ha0 : a0 < w.size := by somega
      let t0 := w[d0]'hd0
      let x0 := w[a0]'ha0
      let s0_0 := IxMP.Word.addCarryLo (IxMP.Word.mulWideLo x0 m0) t0 0
      let s1_0 := IxMP.Word.addCarryLo (IxMP.Word.mulWideLo x0 m1) c1 0
      let mid_0 := IxMP.Word.addCarryLo
        (IxMP.Word.addCarryLo (IxMP.Word.mulWideHi x0 m0) 0
          (IxMP.Word.addCarryOut (IxMP.Word.mulWideLo x0 m0) t0 0)) 0
        (IxMP.Word.addCarryOut s0_0 c0 0)
      let r0 := IxMP.Word.addCarryLo s0_0 c0 0
      let c0_1 := IxMP.Word.addCarryLo s1_0 mid_0 0
      let c1_1 := IxMP.Word.addCarryLo
        (IxMP.Word.addCarryLo (IxMP.Word.mulWideHi x0 m1) 0
          (IxMP.Word.addCarryOut (IxMP.Word.mulWideLo x0 m1) c1 0)) 0
        (IxMP.Word.addCarryOut s1_0 mid_0 0)
      let w1 := w.set d0 r0 hd0
      have hs1 : w1.size = w.size := Array.size_set ..
      let d1 := d0 + 1
      let a1 := a0 + 1
      let hd1 : d1 < w1.size := by rw [hs1]; somega
      let ha1 : a1 < w1.size := by rw [hs1]; somega
      let t1 := w1[d1]'hd1
      let x1 := w1[a1]'ha1
      let s0_1 := IxMP.Word.addCarryLo (IxMP.Word.mulWideLo x1 m0) t1 0
      let s1_1 := IxMP.Word.addCarryLo (IxMP.Word.mulWideLo x1 m1) c1_1 0
      let mid_1 := IxMP.Word.addCarryLo
        (IxMP.Word.addCarryLo (IxMP.Word.mulWideHi x1 m0) 0
          (IxMP.Word.addCarryOut (IxMP.Word.mulWideLo x1 m0) t1 0)) 0
        (IxMP.Word.addCarryOut s0_1 c0_1 0)
      let r1 := IxMP.Word.addCarryLo s0_1 c0_1 0
      let c0_2 := IxMP.Word.addCarryLo s1_1 mid_1 0
      let c1_2 := IxMP.Word.addCarryLo
        (IxMP.Word.addCarryLo (IxMP.Word.mulWideHi x1 m1) 0
          (IxMP.Word.addCarryOut (IxMP.Word.mulWideLo x1 m1) c1_1 0)) 0
        (IxMP.Word.addCarryOut s1_1 mid_1 0)
      let w2 := w1.set d1 r1 hd1
      have hs2 : w2.size = w.size := by rw [Array.size_set, hs1]
      have hd2 : d + (e - a) + 1 < w2.size := by rw [hs2]; exact hd
      have ha2 : a + (e - a) ≤ w2.size := by rw [hs2]; exact ha
      change addMul2RowWFast2Fuel w2 d a (e - a) m0 m1 hd2 ha2 (i + 2) c0_2 c1_2 fuel =
        addMul2RowWLoop w d0 a0 e m0 m1 c0 c1
      have hrec := addMul2RowWFast2Fuel_eq_loop d a e m0 m1 fuel w2 (i + 2) c0_2 c1_2 hd2 ha2 (by somega)
      rw [show d + (i + 2) = d1 + 1 by somega, show a + (i + 2) = a1 + 1 by somega] at hrec
      exact
        addMul2RowWLoop_chain w w1 d0 a0 e m0 m1 c0 c1 c0_1 c1_1 _ (by somega) hd0 ha0 rfl rfl rfl <|
        addMul2RowWLoop_chain w1 w2 d1 a1 e m0 m1 c0_1 c1_1 c0_2 c1_2 _ (by somega) hd1 ha1 rfl rfl rfl hrec
    · rw [dite_eq_right h2]
      exact addMul2RowWFast_eq_loop d a e m0 m1 ((e - a) - i) w i c0 c1 hd ha rfl hi

private theorem addMul2RowWFast2U32_eq_loop (e : Nat) (m0 m1 : UInt64) :
    ∀ (pairs : Nat) (w : Array UInt64) (d a : UInt32) (c0 c1 : UInt64)
      (hd : d.toNat + 2 * pairs + 1 < w.size) (ha : a.toNat + 2 * pairs ≤ w.size)
      (hd32 : d.toNat + 2 * pairs + 1 < 2 ^ 32) (ha32 : a.toNat + 2 * pairs < 2 ^ 32),
      e - a.toNat = 2 * pairs →
      addMul2RowWFast2U32 w d a m0 m1 c0 c1 pairs hd ha hd32 ha32 =
        addMul2RowWLoop w d.toNat a.toNat e m0 m1 c0 c1
  | 0, w, d, a, c0, c1, hd, _, hd32, _, hrem => by
    have hna : ¬ a.toNat < e := by somega
    have hd1 : d.toNat + 1 < w.size := by somega
    rw [addMul2RowWFast2U32, addMul2RowWLoop, ite_eq_right hna, dite_eq_left hd1]
    simp only [workp_u32_add1 (by somega : d.toNat + 1 < 2 ^ 32)]
  | pairs' + 1, w, d, a, c0, c1, hd, ha, hd32, ha32, hrem => by
    rw [addMul2RowWFast2U32]
    let hd0 : d.toNat < w.size := by somega
    let ha0 : a.toNat < w.size := by somega
    let t0 := w[d.toNat]'hd0
    let x0 := w[a.toNat]'ha0
    let s0_0 := IxMP.Word.addCarryLo (IxMP.Word.mulWideLo x0 m0) t0 0
    let s1_0 := IxMP.Word.addCarryLo (IxMP.Word.mulWideLo x0 m1) c1 0
    let mid_0 := IxMP.Word.addCarryLo
      (IxMP.Word.addCarryLo (IxMP.Word.mulWideHi x0 m0) 0
        (IxMP.Word.addCarryOut (IxMP.Word.mulWideLo x0 m0) t0 0)) 0
      (IxMP.Word.addCarryOut s0_0 c0 0)
    let r0 := IxMP.Word.addCarryLo s0_0 c0 0
    let c0_1 := IxMP.Word.addCarryLo s1_0 mid_0 0
    let c1_1 := IxMP.Word.addCarryLo
      (IxMP.Word.addCarryLo (IxMP.Word.mulWideHi x0 m1) 0
        (IxMP.Word.addCarryOut (IxMP.Word.mulWideLo x0 m1) c1 0)) 0
      (IxMP.Word.addCarryOut s1_0 mid_0 0)
    let w1 := w.set d.toNat r0 hd0
    have hs1 : w1.size = w.size := Array.size_set ..
    have hd1Eq : (d + 1).toNat = d.toNat + 1 := workp_u32_add1 (by somega)
    have ha1Eq : (a + 1).toNat = a.toNat + 1 := workp_u32_add1 (by somega)
    have hd2Eq : (d + 2).toNat = d.toNat + 2 := workp_u32_add2 (by somega)
    have ha2Eq : (a + 2).toNat = a.toNat + 2 := workp_u32_add2 (by somega)
    let hd1 : (d + 1).toNat < w1.size := by rw [hs1, hd1Eq]; somega
    let ha1 : (a + 1).toNat < w1.size := by rw [hs1, ha1Eq]; somega
    let t1 := w1[(d + 1).toNat]'hd1
    let x1 := w1[(a + 1).toNat]'ha1
    let s0_1 := IxMP.Word.addCarryLo (IxMP.Word.mulWideLo x1 m0) t1 0
    let s1_1 := IxMP.Word.addCarryLo (IxMP.Word.mulWideLo x1 m1) c1_1 0
    let mid_1 := IxMP.Word.addCarryLo
      (IxMP.Word.addCarryLo (IxMP.Word.mulWideHi x1 m0) 0
        (IxMP.Word.addCarryOut (IxMP.Word.mulWideLo x1 m0) t1 0)) 0
      (IxMP.Word.addCarryOut s0_1 c0_1 0)
    let r1 := IxMP.Word.addCarryLo s0_1 c0_1 0
    let c0_2 := IxMP.Word.addCarryLo s1_1 mid_1 0
    let c1_2 := IxMP.Word.addCarryLo
      (IxMP.Word.addCarryLo (IxMP.Word.mulWideHi x1 m1) 0
        (IxMP.Word.addCarryOut (IxMP.Word.mulWideLo x1 m1) c1_1 0)) 0
      (IxMP.Word.addCarryOut s1_1 mid_1 0)
    let w2 := w1.set (d + 1).toNat r1 hd1
    have hs2 : w2.size = w.size := by rw [Array.size_set, hs1]
    have hd2 : (d + 2).toNat + 2 * pairs' + 1 < w2.size := by rw [hs2, hd2Eq]; somega
    have ha2 : (a + 2).toNat + 2 * pairs' ≤ w2.size := by rw [hs2, ha2Eq]; somega
    have hd32' : (d + 2).toNat + 2 * pairs' + 1 < 2 ^ 32 := by rw [hd2Eq]; somega
    have ha32' : (a + 2).toNat + 2 * pairs' < 2 ^ 32 := by rw [ha2Eq]; somega
    change addMul2RowWFast2U32 w2 (d + 2) (a + 2) m0 m1 c0_2 c1_2 pairs' hd2 ha2 hd32' ha32' =
      addMul2RowWLoop w d.toNat a.toNat e m0 m1 c0 c1
    have hrec := addMul2RowWFast2U32_eq_loop e m0 m1 pairs' w2 (d + 2) (a + 2) c0_2 c1_2
      hd2 ha2 hd32' ha32' (by rw [ha2Eq]; somega)
    rw [hd2Eq, ha2Eq, show d.toNat + 2 = (d + 1).toNat + 1 by rw [hd1Eq],
      show a.toNat + 2 = (a + 1).toNat + 1 by rw [ha1Eq]] at hrec
    have hstep1 := addMul2RowWLoop_chain w1 w2 (d + 1).toNat (a + 1).toNat e m0 m1 c0_1 c1_1 c0_2 c1_2 _
      (by rw [ha1Eq]; somega) hd1 ha1 rfl rfl rfl hrec
    rw [hd1Eq, ha1Eq] at hstep1
    exact addMul2RowWLoop_chain w w1 d.toNat a.toNat e m0 m1 c0 c1 c0_1 c1_1 _
      (by somega) hd0 ha0 rfl rfl rfl hstep1

theorem addMul2RowW_eq_loop (w : Array UInt64) (d a e : Nat) (m0 m1 c0 c1 : UInt64) :
    addMul2RowW w d a e m0 m1 c0 c1 = addMul2RowWLoop w d a e m0 m1 c0 c1 := by
  unfold addMul2RowW
  dsimp only
  split
  · split
    · split
      · rename_i hd ha h32
        split
        · rename_i hodd
          let hd0 : d < w.size := by somega
          let ha0 : a < w.size := by somega
          let t0 := w[d]'hd0
          let x0 := w[a]'ha0
          let s0 := IxMP.Word.addCarryLo (IxMP.Word.mulWideLo x0 m0) t0 0
          let s1 := IxMP.Word.addCarryLo (IxMP.Word.mulWideLo x0 m1) c1 0
          let mid := IxMP.Word.addCarryLo
            (IxMP.Word.addCarryLo (IxMP.Word.mulWideHi x0 m0) 0
              (IxMP.Word.addCarryOut (IxMP.Word.mulWideLo x0 m0) t0 0)) 0
            (IxMP.Word.addCarryOut s0 c0 0)
          let r0 := IxMP.Word.addCarryLo s0 c0 0
          let c0' := IxMP.Word.addCarryLo s1 mid 0
          let c1' := IxMP.Word.addCarryLo
            (IxMP.Word.addCarryLo (IxMP.Word.mulWideHi x0 m1) 0
              (IxMP.Word.addCarryOut (IxMP.Word.mulWideLo x0 m1) c1 0)) 0
            (IxMP.Word.addCarryOut s1 mid 0)
          let w1 := w.set d r0 hd0
          have hrec : addMul2RowWFast2U32 w1 (UInt32.ofNat (d + 1)) (UInt32.ofNat (a + 1)) m0 m1 c0' c1'
              (UInt32.ofNat ((e - a) / 2)).toNat
              (by dsimp only [w1]; rw [Array.size_set, workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)]; somega)
              (by dsimp only [w1]; rw [Array.size_set, workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)]; somega)
              (by rw [workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)]; somega)
              (by rw [workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)]; somega) =
              addMul2RowWLoop w1 (d + 1) (a + 1) e m0 m1 c0' c1' :=
            (addMul2RowWFast2U32_eq_loop e m0 m1 (UInt32.ofNat ((e - a) / 2)).toNat w1
              (UInt32.ofNat (d + 1)) (UInt32.ofNat (a + 1)) c0' c1'
              (by dsimp only [w1]; rw [Array.size_set, workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)]; somega)
              (by dsimp only [w1]; rw [Array.size_set, workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)]; somega)
              (by rw [workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)]; somega)
              (by rw [workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)]; somega)
              (by rw [workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)]; omega)).trans
              (by rw [workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)])
          exact addMul2RowWLoop_chain w w1 d a e m0 m1 c0 c1 c0' c1' _
            (by omega) hd0 ha0 rfl rfl rfl hrec
        · rename_i heven
          refine (addMul2RowWFast2U32_eq_loop e m0 m1 (UInt32.ofNat ((e - a) / 2)).toNat w
            (UInt32.ofNat d) (UInt32.ofNat a) c0 c1
            (by rw [workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)]; omega)
            (by rw [workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)]; omega)
            (by rw [workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)]; omega)
            (by rw [workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)]; omega)
            (by rw [workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)]; omega)).trans ?_
          rw [workp_u32_ofNat (by somega), workp_u32_ofNat (by somega)]
      · exact addMul2RowWFast2Fuel_eq_loop d a e m0 m1 (e - a) w 0 c0 c1 ‹_› ‹_› (Nat.zero_le _)
    · rfl
  · rfl

theorem addMul2RowW_step (w : Array UInt64) (d a e : Nat) (m0 m1 c0 c1 : UInt64) (hae : a < e)
    (hd : d < w.size) (ha : a < w.size) :
    addMul2RowW w d a e m0 m1 c0 c1 =
      addMul2RowW (w.set d (addMulLow w[a] m0 w[d] c0) hd) (d + 1) (a + 1) e m0 m1
        (addMulLow w[a] m1 c1 (addMulCarry w[a] m0 w[d] c0))
        (addMulCarry w[a] m1 c1 (addMulCarry w[a] m0 w[d] c0)) := by
  rw [addMul2RowW_eq_loop, addMul2RowW_eq_loop]
  conv => lhs; rw [addMul2RowWLoop]
  rw [ite_eq_left hae, dite_eq_left hd, dite_eq_left ha]
  all_goals rfl

private theorem addMul2_step_arith (T X m0 m1 c0 c1 R C0 C1 M W A L1 : Nat)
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
  somega

/-- **`addMul2RowW` is a two-limb multiply-add**:
`w'[d, n + 2) = w[d, n) + w[a, n) * (m0 + 2^64 * m1) + (c0 + 2^64 * c1)`, the rest unchanged. -/
theorem addMul2RowW_spec : ∀ (n : Nat) (w : Array UInt64) (d a e : Nat) (m0 m1 c0 c1 : UInt64),
    e = a + n → d + n + 1 < w.size → e ≤ w.size → (d + 1 ≤ a ∨ e ≤ d) →
    (addMul2RowW w d a e m0 m1 c0 c1).size = w.size ∧
    (∀ j, j < d ∨ d + n + 1 < j → limbAt (addMul2RowW w d a e m0 m1 c0 c1) j = limbAt w j) ∧
    natOfWindow (addMul2RowW w d a e m0 m1 c0 c1) d (n + 2) =
      natOfWindow w d n + natOfWindow w a n * (m0.toNat + 2 ^ 64 * m1.toNat) +
        (c0.toNat + 2 ^ 64 * c1.toNat) := by
  intro n
  induction n with
  | zero =>
    intro w d a e m0 m1 c0 c1 he hd _ _
    have hn : ¬ a < e := by somega
    have hd1 : d + 1 < w.size := by somega
    have hd0 : d < w.size := by somega
    rw [addMul2RowW_eq_loop, addMul2RowWLoop, ite_eq_right hn, dite_eq_left hd1]
    have hs0 : (w.set d c0 hd0).size = w.size := Array.size_set ..
    refine ⟨by rw [Array.size_set, hs0], ?_, ?_⟩
    · intro j hj
      rw [limbAt_set_ne _ (d + 1) c1 _ j (by somega), limbAt_set_ne w d c0 hd0 j (by somega)]
    · rw [natOfWindow_succ, natOfWindow_succ, natOfWindow_zero, natOfWindow_zero, natOfWindow_zero,
        limbAt_set_ne _ (d + 1) c1 _ d (by somega), limbAt_set_self w d c0 hd0,
        limbAt_set_self (w.set d c0 hd0) (d + 1) c1 _]
      all_goals somega
  | succ n ih =>
    intro w d a e m0 m1 c0 c1 he hd hea hda
    have hlt : a < e := by somega
    have hd' : d < w.size := by somega
    have ha' : a < w.size := by somega
    rw [addMul2RowW_step w d a e m0 m1 c0 c1 hlt hd' ha']
    have hstep1 := addMul_limb w[a] m0 w[d] c0
    have hstep2 := addMul_limb w[a] m1 c1 (addMulCarry w[a] m0 w[d] c0)
    have hax : limbAt w a = w[a] := limbAt_of_lt ha'
    have hdt : limbAt w d = w[d] := limbAt_of_lt hd'
    generalize hx : w[a] = x at hstep1 hstep2 hax ⊢
    generalize ht : w[d] = t at hstep1 hstep2 hdt ⊢
    have hs : (w.set d (addMulLow x m0 t c0) hd').size = w.size := Array.size_set ..
    obtain ⟨h1, h2, h4⟩ := ih (w.set d (addMulLow x m0 t c0) hd') (d + 1) (a + 1) e m0 m1
      (addMulLow x m1 c1 (addMulCarry x m0 t c0)) (addMulCarry x m1 c1 (addMulCarry x m0 t c0))
      (by somega) (by rw [hs]; somega) (by rw [hs]; somega) (by somega)
    generalize hr : addMul2RowW (w.set d (addMulLow x m0 t c0) hd') (d + 1) (a + 1) e m0 m1
      (addMulLow x m1 c1 (addMulCarry x m0 t c0)) (addMulCarry x m1 c1 (addMulCarry x m0 t c0)) = r
      at h1 h2 h4 ⊢
    refine ⟨by rw [h1, hs], ?_, ?_⟩
    · intro j hj
      rw [h2 j (by somega)]
      exact limbAt_set_ne w d _ hd' j (by somega)
    · have hrd : limbAt r d = addMulLow x m0 t c0 := by
        rw [h2 d (by somega)]
        exact limbAt_set_self w d _ hd'
      rw [natOfWindow_set_of_le_or w d _ hd' (a + 1) n (by somega),
        natOfWindow_set_of_le_or w d _ hd' (d + 1) n (by somega)] at h4
      rw [show (n + 1) + 2 = (n + 2) + 1 by somega, natOfWindow_succ r d (n + 2),
        natOfWindow_succ w d n, natOfWindow_succ w a n, hrd, hax, hdt]
      exact addMul2_step_arith _ _ _ _ _ _ _ _ _ _ _ _ _ hstep1 hstep2 h4

private theorem row2_step_arith (W A y0 y1 X2 L0 L1 R Bk : Nat)
    (hrow : L0 + 2 ^ 64 * (L1 + 2 ^ 64 * X2) = W + A * (y0 + 2 ^ 64 * y1))
    (hrest : R = X2 + A * Bk) :
    L0 + 2 ^ 64 * (L1 + 2 ^ 64 * R) = W + A * (y0 + 2 ^ 64 * (y1 + 2 ^ 64 * Bk)) := by
  rw [hrest]
  have e1 : 2 ^ 64 * (L1 + 2 ^ 64 * (X2 + A * Bk)) =
      2 ^ 64 * (L1 + 2 ^ 64 * X2) + 2 ^ 64 * (2 ^ 64 * (A * Bk)) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]; somega
  have e2 : A * (y0 + 2 ^ 64 * (y1 + 2 ^ 64 * Bk)) =
      A * (y0 + 2 ^ 64 * y1) + A * (2 ^ 64 * (2 ^ 64 * Bk)) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]; somega
  have e3 : A * (2 ^ 64 * (2 ^ 64 * Bk)) = 2 ^ 64 * (2 ^ 64 * (A * Bk)) := by
    rw [Nat.mul_left_comm A (2 ^ 64), Nat.mul_left_comm A (2 ^ 64)]
  somega

private theorem addRows2WFuel_eq (a e f : Nat) : ∀ (f1 f2 : Nat) (w : Array UInt64) (d b : Nat),
    f - b ≤ f1 → f - b ≤ f2 →
    addRows2WFuel w d a e b f f1 = addRows2WFuel w d a e b f f2
  | 0, 0, _, _, _, _, _ => rfl
  | 0, _ + 1, w, d, b, h1, _ => by
    rw [addRows2WFuel, addRows2WFuel, ite_eq_right (by somega), ite_eq_right (by somega)]
  | _ + 1, 0, w, d, b, _, h2 => by
    rw [addRows2WFuel, addRows2WFuel, ite_eq_right (by somega), ite_eq_right (by somega)]
  | f1 + 1, f2 + 1, w, d, b, h1, h2 => by
    rw [addRows2WFuel, addRows2WFuel]
    by_cases hc : b + 1 < f
    · rw [ite_eq_left hc, ite_eq_left hc]
      by_cases hb1 : b + 1 < w.size
      · rw [dite_eq_left hb1, dite_eq_left hb1]
        exact addRows2WFuel_eq a e f f1 f2 _ (d + 2) (b + 2) (by somega) (by somega)
      · rw [dite_eq_right hb1, dite_eq_right hb1]
    · rw [ite_eq_right hc, ite_eq_right hc]

theorem addRows2W_unfold (w : Array UInt64) (d a e b f : Nat) :
    addRows2W w d a e b f =
      if b + 1 < f then
        if hb1 : b + 1 < w.size then
          addRows2W (addMul2RowW w d a e (w[b]'(by somega)) (w[b + 1]'hb1) 0 0) (d + 2) a e (b + 2) f
        else w
      else if b < f then
        if hb : b < w.size then addMulRowW w d a e (w[b]'hb) 0 else w
      else w := by
  unfold addRows2W
  rw [addRows2WFuel_eq a e f (f - b) (f - b + 1) w d b (Nat.le_refl _) (by somega), addRows2WFuel]
  by_cases hc : b + 1 < f
  · rw [ite_eq_left hc, ite_eq_left hc]
    by_cases hb1 : b + 1 < w.size
    · rw [dite_eq_left hb1, dite_eq_left hb1]
      exact addRows2WFuel_eq a e f (f - b) (f - (b + 2)) _ (d + 2) (b + 2) (by somega) (Nat.le_refl _)
    · rw [dite_eq_right hb1, dite_eq_right hb1]
  · rw [ite_eq_right hc, ite_eq_right hc]

/-- **The two-row-per-pass schoolbook rows `b ..< f`**, strong induction on `k < K`. -/
private theorem addRows2W_post (n : Nat) : ∀ (K k : Nat) (w : Array UInt64) (d a e b f : Nat),
    k < K → f = b + k → e = a + n → d + n + k ≤ w.size → e ≤ w.size → f ≤ w.size →
    (d + n + k ≤ a ∨ e ≤ d) → (d + n + k ≤ b ∨ f ≤ d) →
    (addRows2W w d a e b f).size = w.size ∧
    (∀ j, j < d ∨ d + n + k ≤ j → limbAt (addRows2W w d a e b f) j = limbAt w j) ∧
    natOfWindow (addRows2W w d a e b f) d (n + k) =
      natOfWindow w d n + natOfWindow w a n * natOfWindow w b k := by
  intro K
  induction K with
  | zero => intro k _ _ _ _ _ _ hK; exact absurd hK (Nat.not_lt_zero _)
  | succ K ih =>
    intro k w d a e b f hK hf he hd hew hfw hda hdb
    by_cases h2 : b + 1 < f
    · have hb1 : b + 1 < w.size := by somega
      have hb0 : b < w.size := by somega
      have hunf : addRows2W w d a e b f =
          addRows2W (addMul2RowW w d a e (w[b]'hb0) (w[b + 1]'hb1) 0 0) (d + 2) a e (b + 2) f := by
        rw [addRows2W_unfold, ite_eq_left h2, dite_eq_left hb1]
      rw [hunf]
      have hby0 : limbAt w b = w[b] := limbAt_of_lt hb0
      have hby1 : limbAt w (b + 1) = w[b + 1] := limbAt_of_lt hb1
      generalize hy0 : w[b] = y0 at hby0 ⊢
      generalize hy1 : w[b + 1] = y1 at hby1 ⊢
      obtain ⟨s1, f1, v1⟩ := addMul2RowW_spec n w d a e y0 y1 0 0 he (by somega) hew (by somega)
      generalize hw1 : addMul2RowW w d a e y0 y1 0 0 = w1 at s1 f1 v1 ⊢
      obtain ⟨s2, f2, v2⟩ := ih (k - 2) w1 (d + 2) a e (b + 2) f (by somega) (by somega) he
        (by rw [s1]; somega) (by rw [s1]; somega) (by rw [s1]; somega) (by somega) (by somega)
      generalize hr : addRows2W w1 (d + 2) a e (b + 2) f = r at s2 f2 v2 ⊢
      have hA : natOfWindow w1 a n = natOfWindow w a n :=
        natOfWindow_eq_of_agree (fun j _ _ => f1 j (by somega))
      have hB : natOfWindow w1 (b + 2) (k - 2) = natOfWindow w (b + 2) (k - 2) :=
        natOfWindow_eq_of_agree (fun j _ _ => f1 j (by somega))
      rw [hA, hB] at v2
      refine ⟨by rw [s2, s1], ?_, ?_⟩
      · intro j hj
        rw [f2 j (by somega), f1 j (by somega)]
      · have hrd0 : limbAt r d = limbAt w1 d := f2 d (by somega)
        have hrd1 : limbAt r (d + 1) = limbAt w1 (d + 1) := f2 (d + 1) (by somega)
        have ek : k = (k - 2) + 2 := by somega
        have enk : n + k = (n + (k - 2)) + 2 := by somega
        rw [enk, show (n + (k - 2)) + 2 = ((n + (k - 2)) + 1) + 1 by somega,
          natOfWindow_succ r d ((n + (k - 2)) + 1), natOfWindow_succ r (d + 1) (n + (k - 2)),
          show d + 1 + 1 = d + 2 by somega, hrd0, hrd1]
        conv => rhs; rw [ek, show (k - 2) + 2 = ((k - 2) + 1) + 1 by somega,
          natOfWindow_succ w b ((k - 2) + 1), natOfWindow_succ w (b + 1) (k - 2),
          show b + 1 + 1 = b + 2 by somega, hby0, hby1]
        rw [show n + 2 = (n + 1) + 1 by somega, natOfWindow_succ w1 d (n + 1),
          natOfWindow_succ w1 (d + 1) n, show d + 1 + 1 = d + 2 by somega,
          UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero, Nat.add_zero] at v1
        exact row2_step_arith _ _ _ _ _ _ _ _ _ v1 v2
    · by_cases h1 : b < f
      · have hb : b < w.size := by somega
        have hk1 : k = 1 := by somega
        have hunf : addRows2W w d a e b f = addMulRowW w d a e (w[b]'hb) 0 := by
          rw [addRows2W_unfold, ite_eq_right h2, ite_eq_left h1, dite_eq_left hb]
        rw [hunf]
        have hby : limbAt w b = w[b] := limbAt_of_lt hb
        generalize hy : w[b] = y at hby ⊢
        obtain ⟨s1, f1, v1⟩ := addMulRowW_spec n w d a e y 0 he (by somega) hew (by somega)
        rw [hk1]
        refine ⟨s1, fun j hj => f1 j (by somega), ?_⟩
        rw [v1, UInt64.toNat_zero, Nat.add_zero, natOfWindow_succ w b 0, natOfWindow_zero,
          Nat.mul_zero, Nat.add_zero, hby]
      · have hk0 : k = 0 := by somega
        have hunf : addRows2W w d a e b f = w := by
          rw [addRows2W_unfold, ite_eq_right h2, ite_eq_right h1]
        rw [hunf, hk0]
        refine ⟨rfl, fun _ _ => rfl, ?_⟩
        simp only [natOfWindow_zero, Nat.mul_zero, Nat.add_zero]

theorem addRows2W_spec (n k : Nat) (w : Array UInt64) (d a e b f : Nat) (hf : f = b + k)
    (he : e = a + n) (hd : d + n + k ≤ w.size) (hew : e ≤ w.size) (hfw : f ≤ w.size)
    (hda : d + n + k ≤ a ∨ e ≤ d) (hdb : d + n + k ≤ b ∨ f ≤ d) :
    (addRows2W w d a e b f).size = w.size ∧
    (∀ j, j < d ∨ d + n + k ≤ j → limbAt (addRows2W w d a e b f) j = limbAt w j) ∧
    natOfWindow (addRows2W w d a e b f) d (n + k) =
      natOfWindow w d n + natOfWindow w a n * natOfWindow w b k :=
  addRows2W_post n (k + 1) k w d a e b f (Nat.lt_succ_self _) hf he hd hew hfw hda hdb

/-! ## `addMul4RowW` and `addRows4W` -/

theorem addMul4RowWFast_eq_loop (d a e : Nat) (m0 m1 m2 m3 : UInt64) :
    ∀ (k : Nat) (w : Array UInt64) (i : Nat) (c0 c1 c2 c3 : UInt64)
      (hd : d + (e - a) + 3 < w.size) (ha : a + (e - a) ≤ w.size),
      (e - a) - i = k → i ≤ e - a →
      addMul4RowWFast w d a (e - a) m0 m1 m2 m3 hd ha i c0 c1 c2 c3 =
        addMul4RowWLoop w (d + i) (a + i) e m0 m1 m2 m3 c0 c1 c2 c3
  | 0, w, i, c0, c1, c2, c3, hd, ha, hk, hi => by
    have hna : ¬ a + i < e := by somega
    have hdi : i = e - a := by somega
    have hd3 : d + i + 3 < w.size := by somega
    rw [addMul4RowWFast, hk, addMul4RowWFastFuel, addMul4RowWLoop, ite_eq_right hna, dite_eq_left hd3]
    simp only [hdi]
  | k + 1, w, i, c0, c1, c2, c3, hd, ha, hk, hi => by
    have hin : i < e - a := by somega
    have hae : a + i < e := by somega
    have hdi : d + i < w.size := by somega
    have hai : a + i < w.size := by somega
    rw [addMul4RowWFast, hk, addMul4RowWFastFuel, dite_eq_left hin, addMul4RowWLoop,
        ite_eq_left hae, dite_eq_left hdi, dite_eq_left hai]
    dsimp only
    rw [show d + i + 1 = d + (i + 1) by somega, show a + i + 1 = a + (i + 1) by somega,
        show k = e - a - (i + 1) by somega]
    exact addMul4RowWFast_eq_loop d a e m0 m1 m2 m3 k _ (i + 1) _ _ _ _
      (by rw [Array.size_set]; exact hd) (by rw [Array.size_set]; exact ha) (by somega) hin

theorem addMul4RowW_eq_loop (w : Array UInt64) (d a e : Nat) (m0 m1 m2 m3 c0 c1 c2 c3 : UInt64) :
    addMul4RowW w d a e m0 m1 m2 m3 c0 c1 c2 c3 =
      addMul4RowWLoop w d a e m0 m1 m2 m3 c0 c1 c2 c3 := by
  unfold addMul4RowW
  dsimp only
  split
  · split
    · exact addMul4RowWFast_eq_loop d a e m0 m1 m2 m3 (e - a) w 0 c0 c1 c2 c3 ‹_› ‹_›
        (Nat.sub_zero _) (Nat.zero_le _)
    · rfl
  · rfl

theorem addMul4RowW_step (w : Array UInt64) (d a e : Nat) (m0 m1 m2 m3 c0 c1 c2 c3 : UInt64)
    (hae : a < e) (hd : d < w.size) (ha : a < w.size) :
    addMul4RowW w d a e m0 m1 m2 m3 c0 c1 c2 c3 =
      let x := w[a]
      let t := w[d]
      let r := addMulLow x m0 t c0
      let mid0 := addMulCarry x m0 t c0
      let c0' := addMulLow x m1 c1 mid0
      let mid1 := addMulCarry x m1 c1 mid0
      let c1' := addMulLow x m2 c2 mid1
      let mid2 := addMulCarry x m2 c2 mid1
      let c2' := addMulLow x m3 c3 mid2
      let c3' := addMulCarry x m3 c3 mid2
      addMul4RowW (w.set d r hd) (d + 1) (a + 1) e m0 m1 m2 m3 c0' c1' c2' c3' := by
  rw [addMul4RowW_eq_loop, addMul4RowW_eq_loop]
  conv => lhs; rw [addMul4RowWLoop]
  rw [ite_eq_left hae, dite_eq_left hd, dite_eq_left ha]
  all_goals rfl

private theorem addMul4_step_arith (T X m0 m1 m2 m3 c0 c1 c2 c3 R C0 C1 C2 C3 M0 M1 M2 W A L1 : Nat)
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

/-- **`addMul4RowW` is a four-limb multiply-add.** -/
theorem addMul4RowW_spec : ∀ (n : Nat) (w : Array UInt64) (d a e : Nat)
    (m0 m1 m2 m3 c0 c1 c2 c3 : UInt64),
    e = a + n → d + n + 3 < w.size → e ≤ w.size → (d + 3 ≤ a ∨ e ≤ d) →
    (addMul4RowW w d a e m0 m1 m2 m3 c0 c1 c2 c3).size = w.size ∧
    (∀ j, j < d ∨ d + n + 3 < j → limbAt (addMul4RowW w d a e m0 m1 m2 m3 c0 c1 c2 c3) j = limbAt w j) ∧
    natOfWindow (addMul4RowW w d a e m0 m1 m2 m3 c0 c1 c2 c3) d (n + 4) =
      natOfWindow w d n +
        natOfWindow w a n *
          (m0.toNat + 2 ^ 64 * (m1.toNat + 2 ^ 64 * (m2.toNat + 2 ^ 64 * m3.toNat))) +
        (c0.toNat + 2 ^ 64 * (c1.toNat + 2 ^ 64 * (c2.toNat + 2 ^ 64 * c3.toNat))) := by
  intro n
  induction n with
  | zero =>
    intro w d a e m0 m1 m2 m3 c0 c1 c2 c3 he hd _ _
    have hn : ¬ a < e := by somega
    have hd3 : d + 3 < w.size := by somega
    rw [addMul4RowW_eq_loop, addMul4RowWLoop, ite_eq_right hn, dite_eq_left hd3]
    refine ⟨by simp only [Array.size_set], ?_, ?_⟩
    · intro j hj
      rw [limbAt_set_ne _ (d + 3) c3 _ j (by somega), limbAt_set_ne _ (d + 2) c2 _ j (by somega),
          limbAt_set_ne _ (d + 1) c1 _ j (by somega), limbAt_set_ne w d c0 _ j (by somega)]
    · rw [natOfWindow_succ, natOfWindow_succ, natOfWindow_succ, natOfWindow_succ,
          natOfWindow_zero, natOfWindow_zero, natOfWindow_zero,
          limbAt_set_ne _ (d + 3) c3 _ d (by somega), limbAt_set_ne _ (d + 2) c2 _ d (by somega),
          limbAt_set_ne _ (d + 1) c1 _ d (by somega), limbAt_set_self w d c0 _,
          limbAt_set_ne _ (d + 3) c3 _ (d + 1) (by somega), limbAt_set_ne _ (d + 2) c2 _ (d + 1) (by somega),
          limbAt_set_self _ (d + 1) c1 _, limbAt_set_ne _ (d + 3) c3 _ (d + 2) (by somega),
          limbAt_set_self _ (d + 2) c2 _, limbAt_set_self _ (d + 3) c3 _]
      all_goals somega
  | succ n ih =>
    intro w d a e m0 m1 m2 m3 c0 c1 c2 c3 he hd hea hda
    have hlt : a < e := by somega
    have hd' : d < w.size := by somega
    have ha' : a < w.size := by somega
    rw [addMul4RowW_step w d a e m0 m1 m2 m3 c0 c1 c2 c3 hlt hd' ha']
    dsimp only
    have h0 := addMul_limb w[a] m0 w[d] c0
    have h1 := addMul_limb w[a] m1 c1 (addMulCarry w[a] m0 w[d] c0)
    have h2 := addMul_limb w[a] m2 c2 (addMulCarry w[a] m1 c1 (addMulCarry w[a] m0 w[d] c0))
    have h3 := addMul_limb w[a] m3 c3
      (addMulCarry w[a] m2 c2 (addMulCarry w[a] m1 c1 (addMulCarry w[a] m0 w[d] c0)))
    have hax : limbAt w a = w[a] := limbAt_of_lt ha'
    have hdt : limbAt w d = w[d] := limbAt_of_lt hd'
    generalize hx : w[a] = x at h0 h1 h2 h3 hax ⊢
    generalize ht : w[d] = t at h0 h1 h2 h3 hdt ⊢
    have hs : (w.set d (addMulLow x m0 t c0) hd').size = w.size := Array.size_set ..
    generalize hmid0 : addMulCarry x m0 t c0 = mid0 at h0 h1 h2 h3 ⊢
    generalize hc0' : addMulLow x m1 c1 mid0 = c0' at h1 ⊢
    generalize hmid1 : addMulCarry x m1 c1 mid0 = mid1 at h1 h2 h3 ⊢
    generalize hc1' : addMulLow x m2 c2 mid1 = c1' at h2 ⊢
    generalize hmid2 : addMulCarry x m2 c2 mid1 = mid2 at h2 h3 ⊢
    generalize hc2' : addMulLow x m3 c3 mid2 = c2' at h3 ⊢
    generalize hc3' : addMulCarry x m3 c3 mid2 = c3' at h3 ⊢
    obtain ⟨s1, f1, v1⟩ := ih (w.set d (addMulLow x m0 t c0) hd') (d + 1) (a + 1) e m0 m1 m2 m3
      c0' c1' c2' c3' (by somega) (by rw [hs]; somega) (by rw [hs]; somega) (by somega)
    generalize hr : addMul4RowW (w.set d (addMulLow x m0 t c0) hd') (d + 1) (a + 1) e m0 m1 m2 m3
      c0' c1' c2' c3' = r at s1 f1 v1 ⊢
    refine ⟨by rw [s1, hs], ?_, ?_⟩
    · intro j hj
      rw [f1 j (by somega), limbAt_set_ne w d _ hd' j (by somega)]
    · have hrd : limbAt r d = addMulLow x m0 t c0 := by
        rw [f1 d (by somega), limbAt_set_self w d _ hd']
      rw [natOfWindow_set_of_le_or w d _ hd' (a + 1) n (by somega),
          natOfWindow_set_of_le_or w d _ hd' (d + 1) n (by somega)] at v1
      rw [show (n + 1) + 4 = (n + 4) + 1 by somega, natOfWindow_succ r d (n + 4),
          natOfWindow_succ w d n, natOfWindow_succ w a n, hrd, hax, hdt]
      exact addMul4_step_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 v1

private theorem row4_step_arith (W A y0 y1 y2 y3 X4 L0 L1 L2 L3 R Bk : Nat)
    (hrow : L0 + 2 ^ 64 * (L1 + 2 ^ 64 * (L2 + 2 ^ 64 * (L3 + 2 ^ 64 * X4))) =
      W + A * (y0 + 2 ^ 64 * (y1 + 2 ^ 64 * (y2 + 2 ^ 64 * y3))))
    (hrest : R = X4 + A * Bk) :
    L0 + 2 ^ 64 * (L1 + 2 ^ 64 * (L2 + 2 ^ 64 * (L3 + 2 ^ 64 * R))) =
      W + A * (y0 + 2 ^ 64 * (y1 + 2 ^ 64 * (y2 + 2 ^ 64 * (y3 + 2 ^ 64 * Bk)))) := by
  rw [hrest]
  simp only [Nat.mul_add]
  have e : A * (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * Bk)))) =
      2 ^ 64 * (2 ^ 64 * (2 ^ 64 * (2 ^ 64 * (A * Bk)))) := by ac_rfl
  simp only [Nat.mul_add] at hrow
  omega

private theorem addRows4WFuel_eq (a e f : Nat) : ∀ (f1 f2 : Nat) (w : Array UInt64) (d b : Nat),
    f - b ≤ f1 → f - b ≤ f2 →
    addRows4WFuel w d a e b f f1 = addRows4WFuel w d a e b f f2
  | 0, 0, _, _, _, _, _ => rfl
  | 0, _ + 1, w, d, b, h1, _ => by
    rw [addRows4WFuel, addRows4WFuel, ite_eq_right (by somega), ite_eq_right (by somega),
        ite_eq_right (by somega)]
  | _ + 1, 0, w, d, b, _, h2 => by
    rw [addRows4WFuel, addRows4WFuel, ite_eq_right (by somega), ite_eq_right (by somega),
        ite_eq_right (by somega)]
  | f1 + 1, f2 + 1, w, d, b, h1, h2 => by
    rw [addRows4WFuel, addRows4WFuel]
    by_cases h4 : b + 3 < f
    · rw [ite_eq_left h4, ite_eq_left h4]
      by_cases hb3 : b + 3 < w.size
      · rw [dite_eq_left hb3, dite_eq_left hb3]
        exact addRows4WFuel_eq a e f f1 f2 _ (d + 4) (b + 4) (by somega) (by somega)
      · rw [dite_eq_right hb3, dite_eq_right hb3]
    · rw [ite_eq_right h4, ite_eq_right h4]
      by_cases h2c : b + 1 < f
      · rw [ite_eq_left h2c, ite_eq_left h2c]
        by_cases hb1 : b + 1 < w.size
        · rw [dite_eq_left hb1, dite_eq_left hb1]
          exact addRows4WFuel_eq a e f f1 f2 _ (d + 2) (b + 2) (by somega) (by somega)
        · rw [dite_eq_right hb1, dite_eq_right hb1]
      · rw [ite_eq_right h2c, ite_eq_right h2c]

theorem addRows4W_unfold (w : Array UInt64) (d a e b f : Nat) :
    addRows4W w d a e b f =
      if b + 3 < f then
        if hb3 : b + 3 < w.size then
          addRows4W (addMul4RowW w d a e (w[b]'(by somega)) (w[b + 1]'(by somega))
            (w[b + 2]'(by somega)) (w[b + 3]'hb3) 0 0 0 0) (d + 4) a e (b + 4) f
        else w
      else if b + 1 < f then
        if hb1 : b + 1 < w.size then
          addRows4W (addMul2RowW w d a e (w[b]'(by somega)) (w[b + 1]'hb1) 0 0) (d + 2) a e (b + 2) f
        else w
      else if b < f then
        if hb : b < w.size then addMulRowW w d a e (w[b]'hb) 0 else w
      else w := by
  unfold addRows4W
  rw [addRows4WFuel_eq a e f (f - b) (f - b + 1) w d b (Nat.le_refl _) (by somega), addRows4WFuel]
  by_cases h4 : b + 3 < f
  · rw [ite_eq_left h4, ite_eq_left h4]
    by_cases hb3 : b + 3 < w.size
    · rw [dite_eq_left hb3, dite_eq_left hb3]
      exact addRows4WFuel_eq a e f (f - b) (f - (b + 4)) _ (d + 4) (b + 4) (by somega) (Nat.le_refl _)
    · rw [dite_eq_right hb3, dite_eq_right hb3]
  · rw [ite_eq_right h4, ite_eq_right h4]
    by_cases h2c : b + 1 < f
    · rw [ite_eq_left h2c, ite_eq_left h2c]
      by_cases hb1 : b + 1 < w.size
      · rw [dite_eq_left hb1, dite_eq_left hb1]
        exact addRows4WFuel_eq a e f (f - b) (f - (b + 2)) _ (d + 2) (b + 2) (by somega) (Nat.le_refl _)
      · rw [dite_eq_right hb1, dite_eq_right hb1]
    · rw [ite_eq_right h2c, ite_eq_right h2c]

private theorem addRows4W_post (n : Nat) : ∀ (K k : Nat) (w : Array UInt64) (d a e b f : Nat),
    k < K → f = b + k → e = a + n → d + n + k ≤ w.size → e ≤ w.size → f ≤ w.size →
    (d + n + k ≤ a ∨ e ≤ d) → (d + n + k ≤ b ∨ f ≤ d) →
    (addRows4W w d a e b f).size = w.size ∧
    (∀ j, j < d ∨ d + n + k ≤ j → limbAt (addRows4W w d a e b f) j = limbAt w j) ∧
    natOfWindow (addRows4W w d a e b f) d (n + k) =
      natOfWindow w d n + natOfWindow w a n * natOfWindow w b k := by
  intro K
  induction K with
  | zero => intro k _ _ _ _ _ _ hK; exact absurd hK (Nat.not_lt_zero _)
  | succ K ih =>
    intro k w d a e b f hK hf he hd hew hfw hda hdb
    by_cases h4 : b + 3 < f
    · have hb3 : b + 3 < w.size := by somega
      have hb2 : b + 2 < w.size := by somega
      have hb1 : b + 1 < w.size := by somega
      have hb0 : b < w.size := by somega
      rw [addRows4W_unfold, ite_eq_left h4, dite_eq_left hb3]
      have hby0 : limbAt w b = w[b] := limbAt_of_lt hb0
      have hby1 : limbAt w (b + 1) = w[b + 1] := limbAt_of_lt hb1
      have hby2 : limbAt w (b + 2) = w[b + 2] := limbAt_of_lt hb2
      have hby3 : limbAt w (b + 3) = w[b + 3] := limbAt_of_lt hb3
      generalize hy0 : w[b] = y0 at hby0 ⊢
      generalize hy1 : w[b + 1] = y1 at hby1 ⊢
      generalize hy2 : w[b + 2] = y2 at hby2 ⊢
      generalize hy3 : w[b + 3] = y3 at hby3 ⊢
      obtain ⟨s1, f1, v1⟩ := addMul4RowW_spec n w d a e y0 y1 y2 y3 0 0 0 0 he (by somega) hew (by somega)
      generalize hw1 : addMul4RowW w d a e y0 y1 y2 y3 0 0 0 0 = w1 at s1 f1 v1 ⊢
      obtain ⟨s2, f2, v2⟩ := ih (k - 4) w1 (d + 4) a e (b + 4) f (by somega) (by somega) he
        (by rw [s1]; somega) (by rw [s1]; somega) (by rw [s1]; somega) (by somega) (by somega)
      generalize hr : addRows4W w1 (d + 4) a e (b + 4) f = r at s2 f2 v2 ⊢
      rw [natOfWindow_eq_of_agree (r := w1) (w := w) (lo := a) (len := n) (fun j _ _ => f1 j (by somega)),
          natOfWindow_eq_of_agree (r := w1) (w := w) (lo := b + 4) (len := k - 4) (fun j _ _ => f1 j (by somega))] at v2
      refine ⟨by rw [s2, s1], fun j hj => by rw [f2 j (by somega), f1 j (by somega)], ?_⟩
      have ek : k = (k - 4) + 4 := by somega
      have enk : n + k = (n + (k - 4)) + 4 := by somega
      rw [enk, show (n + (k - 4)) + 4 = (((n + (k - 4)) + 1) + 1 + 1) + 1 by somega,
          natOfWindow_succ r d, natOfWindow_succ r (d + 1), natOfWindow_succ r (d + 2),
          natOfWindow_succ r (d + 3),
          show d + 1 + 1 = d + 2 by somega, show d + 2 + 1 = d + 3 by somega,
          show d + 3 + 1 = d + 4 by somega,
          f2 d (by somega), f2 (d + 1) (by somega), f2 (d + 2) (by somega), f2 (d + 3) (by somega)]
      conv => rhs; rw [ek, show (k - 4) + 4 = (((k - 4) + 1) + 1 + 1) + 1 by somega,
          natOfWindow_succ w b, natOfWindow_succ w (b + 1), natOfWindow_succ w (b + 2),
          natOfWindow_succ w (b + 3),
          show b + 1 + 1 = b + 2 by somega, show b + 2 + 1 = b + 3 by somega,
          show b + 3 + 1 = b + 4 by somega, hby0, hby1, hby2, hby3]
      rw [show n + 4 = (((n + 1) + 1) + 1) + 1 by somega,
          natOfWindow_succ w1 d, natOfWindow_succ w1 (d + 1), natOfWindow_succ w1 (d + 2),
          natOfWindow_succ w1 (d + 3),
          show d + 1 + 1 = d + 2 by somega, show d + 2 + 1 = d + 3 by somega,
          show d + 3 + 1 = d + 4 by somega,
          UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero, Nat.add_zero, Nat.add_zero, Nat.add_zero] at v1
      exact row4_step_arith _ _ _ _ _ _ _ _ _ _ _ _ _ v1 v2
    · by_cases h2 : b + 1 < f
      · have hb1 : b + 1 < w.size := by somega
        have hb0 : b < w.size := by somega
        rw [addRows4W_unfold, ite_eq_right h4, ite_eq_left h2, dite_eq_left hb1]
        have hby0 : limbAt w b = w[b] := limbAt_of_lt hb0
        have hby1 : limbAt w (b + 1) = w[b + 1] := limbAt_of_lt hb1
        generalize hy0 : w[b] = y0 at hby0 ⊢
        generalize hy1 : w[b + 1] = y1 at hby1 ⊢
        obtain ⟨s1, f1, v1⟩ := addMul2RowW_spec n w d a e y0 y1 0 0 he (by somega) hew (by somega)
        generalize hw1 : addMul2RowW w d a e y0 y1 0 0 = w1 at s1 f1 v1 ⊢
        obtain ⟨s2, f2, v2⟩ := ih (k - 2) w1 (d + 2) a e (b + 2) f (by somega) (by somega) he
          (by rw [s1]; somega) (by rw [s1]; somega) (by rw [s1]; somega) (by somega) (by somega)
        generalize hr : addRows4W w1 (d + 2) a e (b + 2) f = r at s2 f2 v2 ⊢
        rw [natOfWindow_eq_of_agree (r := w1) (w := w) (lo := a) (len := n) (fun j _ _ => f1 j (by somega)),
            natOfWindow_eq_of_agree (r := w1) (w := w) (lo := b + 2) (len := k - 2) (fun j _ _ => f1 j (by somega))] at v2
        refine ⟨by rw [s2, s1], fun j hj => by rw [f2 j (by somega), f1 j (by somega)], ?_⟩
        have ek : k = (k - 2) + 2 := by somega
        have enk : n + k = (n + (k - 2)) + 2 := by somega
        rw [enk, show (n + (k - 2)) + 2 = ((n + (k - 2)) + 1) + 1 by somega,
          natOfWindow_succ r d, natOfWindow_succ r (d + 1), show d + 1 + 1 = d + 2 by somega,
          f2 d (by somega), f2 (d + 1) (by somega)]
        conv => rhs; rw [ek, show (k - 2) + 2 = ((k - 2) + 1) + 1 by somega,
          natOfWindow_succ w b, natOfWindow_succ w (b + 1), show b + 1 + 1 = b + 2 by somega, hby0, hby1]
        rw [show n + 2 = (n + 1) + 1 by somega, natOfWindow_succ w1 d, natOfWindow_succ w1 (d + 1),
          show d + 1 + 1 = d + 2 by somega, UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero, Nat.add_zero] at v1
        exact row2_step_arith _ _ _ _ _ _ _ _ _ v1 v2
      · by_cases h1 : b < f
        · have hb : b < w.size := by somega
          have hk1 : k = 1 := by somega
          rw [addRows4W_unfold, ite_eq_right h4, ite_eq_right h2, ite_eq_left h1, dite_eq_left hb]
          have hby : limbAt w b = w[b] := limbAt_of_lt hb
          generalize hy : w[b] = y at hby ⊢
          obtain ⟨s1, f1, v1⟩ := addMulRowW_spec n w d a e y 0 he (by somega) hew (by somega)
          rw [hk1]
          refine ⟨s1, fun j hj => f1 j (by somega), ?_⟩
          rw [v1, UInt64.toNat_zero, Nat.add_zero, natOfWindow_succ w b 0, natOfWindow_zero,
            Nat.mul_zero, Nat.add_zero, hby]
        · have hk0 : k = 0 := by somega
          rw [addRows4W_unfold, ite_eq_right h4, ite_eq_right h2, ite_eq_right h1, hk0]
          refine ⟨rfl, fun _ _ => rfl, ?_⟩
          simp only [natOfWindow_zero, Nat.mul_zero, Nat.add_zero]

theorem addRows4W_spec (n k : Nat) (w : Array UInt64) (d a e b f : Nat) (hf : f = b + k)
    (he : e = a + n) (hd : d + n + k ≤ w.size) (hew : e ≤ w.size) (hfw : f ≤ w.size)
    (hda : d + n + k ≤ a ∨ e ≤ d) (hdb : d + n + k ≤ b ∨ f ≤ d) :
    (addRows4W w d a e b f).size = w.size ∧
    (∀ j, j < d ∨ d + n + k ≤ j → limbAt (addRows4W w d a e b f) j = limbAt w j) ∧
    natOfWindow (addRows4W w d a e b f) d (n + k) =
      natOfWindow w d n + natOfWindow w a n * natOfWindow w b k :=
  addRows4W_post n (k + 1) k w d a e b f (Nat.lt_succ_self _) hf he hd hew hfw hda hdb

/-- **The schoolbook product in a work buffer**: `w'[d, na + nb) = w[a, na) * w[b, nb)`, the rest
unchanged, for `0 < nb` and a destination disjoint from both operands. -/
theorem mulBaseW_spec (w : Array UInt64) (d a na b nb : Nat) (hnb : 0 < nb)
    (hd : d + na + nb ≤ w.size) (ha : a + na ≤ w.size) (hb : b + nb ≤ w.size)
    (hda : d + na + nb ≤ a ∨ a + na ≤ d) (hdb : d + na + nb ≤ b ∨ b + nb ≤ d) :
    (mulBaseW w d a na b nb).size = w.size ∧
    (∀ j, j < d ∨ d + na + nb ≤ j → limbAt (mulBaseW w d a na b nb) j = limbAt w j) ∧
    natOfWindow (mulBaseW w d a na b nb) d (na + nb) = natOfWindow w a na * natOfWindow w b nb := by
  have hb0 : b < w.size := by somega
  unfold mulBaseW
  rw [ite_eq_left hnb, dite_eq_left hb0]
  dsimp only
  have hby : limbAt w b = w[b] := limbAt_of_lt hb0
  generalize hy : w[b] = y at hby ⊢
  obtain ⟨s1, f1, v1⟩ := mulRowW_spec na w d a (a + na) y 0 rfl (by somega) ha (by somega)
  generalize hw1 : mulRowW w d a (a + na) y 0 = w1 at s1 f1 v1
  obtain ⟨s2, f2, v2⟩ := addRows2W_spec na (nb - 1) w1 (d + 1) a (a + na) (b + 1) (b + nb)
    (by somega) rfl (by rw [s1]; somega) (by rw [s1]; somega) (by rw [s1]; somega) (by somega) (by somega)
  generalize hr : addRows2W w1 (d + 1) a (a + na) (b + 1) (b + nb) = r at s2 f2 v2
  have hA : natOfWindow w1 a na = natOfWindow w a na :=
    natOfWindow_eq_of_agree (fun j h1 h2 => f1 j (by somega))
  have hB : natOfWindow w1 (b + 1) (nb - 1) = natOfWindow w (b + 1) (nb - 1) :=
    natOfWindow_eq_of_agree (fun j h1 h2 => f1 j (by somega))
  rw [hA, hB] at v2
  refine ⟨by rw [s2, s1], ?_, ?_⟩
  · intro j hj
    rw [f2 j (by somega), f1 j (by somega)]
  · have hrd : limbAt r d = limbAt w1 d := f2 d (by somega)
    have e2 : na + nb = (na + (nb - 1)) + 1 := by somega
    have e3 : nb = (nb - 1) + 1 := by somega
    rw [e2, natOfWindow_succ r d (na + (nb - 1)), hrd]
    conv => rhs; rw [e3, natOfWindow_succ w b (nb - 1), hby]
    rw [natOfWindow_succ w1 d na, UInt64.toNat_zero, Nat.add_zero] at v1
    have v1' : (limbAt w1 d).toNat + 2 ^ 64 * natOfWindow w1 (d + 1) na =
        0 + natOfWindow w a na * y.toNat := by somega
    have h := row_step_arith 0 _ _ _ _ _ _ v1' v2
    rw [Nat.zero_add] at h
    exact h

/-! ## Exact in-place helpers and window splits -/

/-- The absolute difference of two naturals. -/
def adiff (x y : Nat) : Nat := if x < y then y - x else x - y

/-- A product of windows is below the product of their bounds. -/
theorem mul_lt_pow (x y p q : Nat) (hx : x < (2 ^ 64) ^ p) (hy : y < (2 ^ 64) ^ q) :
    x * y < (2 ^ 64) ^ (p + q) := by
  rw [Nat.pow_add]
  have hq : 0 < (2 ^ 64) ^ q := Nat.lt_of_le_of_lt (Nat.zero_le y) hy
  calc x * y ≤ x * (2 ^ 64) ^ q := Nat.mul_le_mul_left x (Nat.le_of_lt hy)
    _ < (2 ^ 64) ^ p * (2 ^ 64) ^ q := Nat.mul_lt_mul_of_pos_right hx hq

/-- A window whose value is below `(2^64)^k` has only zero limbs from `k` on, so its low `k` limbs
are the whole value. -/
theorem natOfWindow_low_of_lt (w : Array UInt64) (off k len : Nat) (hk : k ≤ len)
    (h : natOfWindow w off len < (2 ^ 64) ^ k) :
    natOfWindow w off k = natOfWindow w off len := by
  have hs := natOfWindow_add w off k (len - k)
  have e1 : k + (len - k) = len := by somega
  rw [e1] at hs
  by_cases hz : natOfWindow w (off + k) (len - k) = 0
  · rw [hz, Nat.mul_zero, Nat.add_zero] at hs
    exact hs.symm
  · have hP : (2 ^ 64) ^ k ≤ (2 ^ 64) ^ k * natOfWindow w (off + k) (len - k) :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz)
    somega

/-- `addInW` when the sum fits the window: size, frame and value. -/
theorem addInW_exact (n : Nat) (w : Array UInt64) (d b e f m : Nat) (he : e = b + n)
    (hf : f = d + m) (hnm : n ≤ m) (hfw : f ≤ w.size) (hew : e ≤ w.size) (hdb : d ≤ b ∨ e ≤ d)
    (hlt : natOfWindow w d m + natOfWindow w b n < (2 ^ 64) ^ m) :
    (addInW w d b e f 0).size = w.size ∧
    (∀ j, j < d ∨ d + m ≤ j → limbAt (addInW w d b e f 0) j = limbAt w j) ∧
    natOfWindow (addInW w d b e f 0) d m = natOfWindow w d m + natOfWindow w b n := by
  obtain ⟨s1, f1, _⟩ := addInW_spec n w d b e f m 0 he hf hnm (by decide) hfw hew hdb
  have v1 := natOfWindow_addInW n w d b e f m 0 he hf hnm (by decide) hfw hew hdb
    (by rw [UInt64.toNat_zero, Nat.add_zero]; exact hlt)
  rw [UInt64.toNat_zero, Nat.add_zero] at v1
  exact ⟨s1, f1, v1⟩

/-- `subInW` when the subtrahend is at most the window: size, frame and value. -/
theorem subInW_exact (n : Nat) (w : Array UInt64) (d b e f m : Nat) (he : e = b + n)
    (hf : f = d + m) (hnm : n ≤ m) (hfw : f ≤ w.size) (hew : e ≤ w.size) (hdb : d ≤ b ∨ e ≤ d)
    (hle : natOfWindow w b n ≤ natOfWindow w d m) :
    (subInW w d b e f 0).size = w.size ∧
    (∀ j, j < d ∨ d + m ≤ j → limbAt (subInW w d b e f 0) j = limbAt w j) ∧
    natOfWindow (subInW w d b e f 0) d m = natOfWindow w d m - natOfWindow w b n := by
  obtain ⟨s1, f1, _⟩ := subInW_spec n w d b e f m 0 he hf hnm (by decide) hfw hew hdb
  have v1 := natOfWindow_subInW n w d b e f m 0 he hf hnm (by decide) hfw hew hdb
    (by rw [UInt64.toNat_zero, Nat.add_zero]; exact hle)
  rw [UInt64.toNat_zero, Nat.sub_zero] at v1
  exact ⟨s1, f1, v1⟩

/-- A three-part split of a window: `w[a, n) = x₀ + X x₁ + X² x₂` with `X = B^k`, `n = 2k + l`. -/
theorem natOfWindow_three (w : Array UInt64) (a k l : Nat) :
    natOfWindow w a (2 * k + l) = natOfWindow w a k + (2 ^ 64) ^ k * natOfWindow w (a + k) k +
      (2 ^ 64) ^ k * (2 ^ 64) ^ k * natOfWindow w (a + 2 * k) l := by
  have h1 := natOfWindow_add w a k (k + l)
  have h2 := natOfWindow_add w (a + k) k l
  have e1 : k + (k + l) = 2 * k + l := by somega
  have e2 : a + k + k = a + 2 * k := by somega
  rw [e1] at h1
  rw [e2] at h2
  rw [h1, h2, Nat.mul_add, Nat.mul_assoc]
  somega

theorem mul_lt_sq (x y X : Nat) (hx : x < X) (hy : y < X) : x * y < X * X := by
  have hX : 0 < X := Nat.lt_of_le_of_lt (Nat.zero_le _) hx
  calc x * y ≤ x * X := Nat.mul_le_mul_left x (Nat.le_of_lt hy)
    _ < X * X := Nat.mul_lt_mul_of_pos_right hx hX

end IxMP.Mpn
