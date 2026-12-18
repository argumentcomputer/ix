import IxMP.Mpn.Sqr
import IxMP.Mpn.Proof.Toom3

/-!
# Squaring squares (`IxMP.Mpn.Proof.Sqr`)

* `sqrBaseW_spec`: the schoolbook squaring leaves `w[a, n)²` in `w'[d, 2n)`, writing only there;
* `sqrKW_spec`: so does Karatsuba squaring, for every threshold, under `SqrPre` (destination and
  operand below the scratch start `s`, disjoint).

The schoolbook squaring is accounted for by two sums over a window, both defined by recursion on
its length: `sqOff` (the products `aᵢ aⱼ`, `i < j`, at `B^{i+j-1}`: what the rows leave one limb up)
and `diagSq` (the squares `aᵢ²` at `B^{2i}`), with `a² = 2 B · sqOff + diagSq` (`sq_decomp`).
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Spec

/-! ## The two sums of a square -/

/-- The products `aᵢ aⱼ` (`i < j`) of the window `w[a, k)` at `B^{i+j-1}`. -/
def sqOff (w : Array UInt64) (a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (limbAt w a).toNat * natOfWindow w (a + 1) k + 2 ^ 64 * 2 ^ 64 * sqOff w (a + 1) k

/-- The squares `aᵢ²` of the window `w[a, k)` at `B^{2i}`. -/
def diagSq (w : Array UInt64) (a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (limbAt w a).toNat * (limbAt w a).toNat + 2 ^ 64 * 2 ^ 64 * diagSq w (a + 1) k

/-- **A square is twice the off-diagonal products, one limb up, plus the diagonal.** -/
theorem sq_decomp (w : Array UInt64) : ∀ (k a : Nat),
    natOfWindow w a k * natOfWindow w a k = 2 * 2 ^ 64 * sqOff w a k + diagSq w a k
  | 0, a => by simp only [natOfWindow_zero, sqOff, diagSq, Nat.mul_zero]
  | k + 1, a => by
    have ih := sq_decomp w k (a + 1)
    rw [natOfWindow_succ, sqOff, diagSq]
    generalize natOfWindow w (a + 1) k = A' at ih ⊢
    generalize (limbAt w a).toNat = x
    generalize sqOff w (a + 1) k = S' at ih ⊢
    generalize diagSq w (a + 1) k = D' at ih ⊢
    have h1 : (x + 2 ^ 64 * A') * (x + 2 ^ 64 * A') =
        x * x + 2 * 2 ^ 64 * (x * A') + 2 ^ 64 * 2 ^ 64 * (A' * A') := by
      simp only [Nat.add_mul, Nat.mul_add]
      have ha : x * (2 ^ 64 * A') = 2 ^ 64 * (x * A') := by ac_rfl
      have hb : 2 ^ 64 * A' * x = 2 ^ 64 * (x * A') := by ac_rfl
      have hc : 2 ^ 64 * A' * (2 ^ 64 * A') = 2 ^ 64 * 2 ^ 64 * (A' * A') := by ac_rfl
      have hd : 2 * 2 ^ 64 * (x * A') = 2 * (2 ^ 64 * (x * A')) := by ac_rfl
      rw [ha, hb, hc, hd]; omega
    rw [h1, ih, Nat.mul_add, Nat.mul_add]
    have he : 2 * 2 ^ 64 * (2 ^ 64 * 2 ^ 64 * S') = 2 ^ 64 * 2 ^ 64 * (2 * 2 ^ 64 * S') := by ac_rfl
    rw [he]; omega

theorem sqOff_congr {w v : Array UInt64} : ∀ (k : Nat) {a b : Nat},
    (∀ i, i < k → limbAt w (a + i) = limbAt v (b + i)) → sqOff w a k = sqOff v b k
  | 0, _, _, _ => rfl
  | k + 1, a, b, h => by
    have h0 := h 0 (by omega)
    rw [Nat.add_zero, Nat.add_zero] at h0
    have hs := sqOff_congr k (a := a + 1) (b := b + 1)
      (fun i hi => by rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1 i]; exact h (i + 1) (by omega))
    have hn : natOfWindow w (a + 1) k = natOfWindow v (b + 1) k :=
      natOfWindow_congr (fun i hi => by
        rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1 i]; exact h (i + 1) (by omega))
    rw [sqOff, sqOff, h0, hs, hn]

theorem diagSq_congr {w v : Array UInt64} : ∀ (k : Nat) {a b : Nat},
    (∀ i, i < k → limbAt w (a + i) = limbAt v (b + i)) → diagSq w a k = diagSq v b k
  | 0, _, _, _ => rfl
  | k + 1, a, b, h => by
    have h0 := h 0 (by omega)
    rw [Nat.add_zero, Nat.add_zero] at h0
    have hs := diagSq_congr k (a := a + 1) (b := b + 1)
      (fun i hi => by rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1 i]; exact h (i + 1) (by omega))
    rw [diagSq, diagSq, h0, hs]

theorem sqOff_lt (w : Array UInt64) (a k : Nat) :
    2 * 2 ^ 64 * sqOff w a k + diagSq w a k < (2 ^ 64) ^ (2 * k) := by
  rw [← sq_decomp]
  have h := mul_lt_pow _ _ k k (natOfWindow_lt w a k) (natOfWindow_lt w a k)
  rw [← Nat.two_mul] at h
  exact h

/-! ## The rows of a squaring -/

theorem sqrRowsW_step (w : Array UInt64) (d a e : Nat) (hae : a < e) (ha : a < w.size) :
    sqrRowsW w d a e = sqrRowsW (addMulRowW w d (a + 1) e w[a] 0) (d + 2) (a + 1) e := by
  conv => lhs; rw [sqrRowsW]
  rw [ite_eq_left hae, dite_eq_left ha]

/-- **The rows of a squaring**: from limb `a` with `k` rows left, the rows add `sqOff w a k` to the
`k - 1` limbs at `d`, writing only `w[d, d + 2k - 1)`. -/
theorem sqrRowsW_spec : ∀ (k : Nat) (w : Array UInt64) (d a e : Nat), e = a + k →
    d + 2 * k ≤ w.size + 1 → e ≤ w.size → (d + 2 * k ≤ a ∨ e ≤ d) →
    (sqrRowsW w d a e).size = w.size ∧
    (∀ j, j < d ∨ d + 2 * k - 1 ≤ j → limbAt (sqrRowsW w d a e) j = limbAt w j) ∧
    natOfWindow (sqrRowsW w d a e) d (2 * k - 1) = natOfWindow w d (k - 1) + sqOff w a k := by
  intro k
  induction k with
  | zero =>
    intro w d a e he _ _ _
    rw [sqrRowsW, ite_eq_right (by omega : ¬ a < e)]
    refine ⟨rfl, fun _ _ => rfl, ?_⟩
    simp only [Nat.mul_zero, Nat.zero_sub, natOfWindow_zero, sqOff]
  | succ k ih =>
    intro w d a e he hd hew hda
    have hae : a < e := by omega
    have ha : a < w.size := by omega
    rw [sqrRowsW_step w d a e hae ha]
    have hax : limbAt w a = w[a] := limbAt_of_lt ha
    generalize hm : w[a] = m at hax ⊢
    obtain ⟨s1, f1, v1⟩ := addMulRowW_spec k w d (a + 1) e m 0 (by omega) (by omega) hew (by omega)
    generalize hw1 : addMulRowW w d (a + 1) e m 0 = w1 at s1 f1 v1 ⊢
    obtain ⟨s2, f2, v2⟩ := ih w1 (d + 2) (a + 1) e (by omega) (by rw [s1]; omega) (by rw [s1]; omega)
      (by omega)
    generalize hr : sqrRowsW w1 (d + 2) (a + 1) e = r at s2 f2 v2 ⊢
    have hS : sqOff w1 (a + 1) k = sqOff w (a + 1) k :=
      sqOff_congr k (fun i hi => f1 (a + 1 + i) (by omega))
    rw [hS] at v2
    rw [UInt64.toNat_zero, Nat.add_zero, Nat.mul_comm (natOfWindow w (a + 1) k) m.toNat] at v1
    refine ⟨by rw [s2, s1], ?_, ?_⟩
    · intro j hj
      rw [f2 j (by omega), f1 j (by omega)]
    · have hsq : sqOff w a (k + 1) = m.toNat * natOfWindow w (a + 1) k +
          2 ^ 64 * 2 ^ 64 * sqOff w (a + 1) k := by rw [sqOff, hax]
      rw [hsq]
      have hlo : natOfWindow r d 2 = natOfWindow w1 d 2 :=
        natOfWindow_congr (fun i hi => f2 (d + i) (by omega))
      by_cases hk : k = 0
      · subst hk
        have hr1 : natOfWindow r d 1 = natOfWindow w1 d 1 :=
          natOfWindow_congr (fun i hi => f2 (d + i) (by omega))
        have e1 : 2 * (0 + 1) - 1 = 1 := rfl
        have e3 : (0 + 1 - 1 : Nat) = 0 := rfl
        simp only [Nat.zero_add] at v1
        rw [e1, e3, hr1, v1]
        simp [sqOff]
      · have e1 : 2 * (k + 1) - 1 = 2 + (2 * k - 1) := by omega
        rw [e1, natOfWindow_add r d 2 (2 * k - 1), hlo, v2]
        have hw1s := natOfWindow_add w1 d 2 (k - 1)
        have e2 : 2 + (k - 1) = k + 1 := by omega
        rw [e2, v1] at hw1s
        have e3 : k + 1 - 1 = k := by omega
        rw [e3]
        have e4 : (2 ^ 64) ^ 2 = 2 ^ 64 * 2 ^ 64 := by rw [Nat.pow_two]
        rw [e4] at hw1s ⊢
        rw [Nat.mul_add]
        omega


theorem sqrRows2W_step2 (w : Array UInt64) (d a e : Nat) (hae : a + 1 < e)
    (ha1 : a + 1 < w.size) (hd : d < w.size) :
    sqrRows2W w d a e =
      sqrRows2W
        (addMul2RowW
          (w.set d (IxMP.Word.addCarryLo w[d] (IxMP.Word.mulWideLo (w[a]'(by omega)) w[a + 1]) 0) hd)
          (d + 1) (a + 2) e (w[a]'(by omega)) w[a + 1]
          (IxMP.Word.mulWideHi (w[a]'(by omega)) w[a + 1] +
            IxMP.Word.addCarryOut w[d] (IxMP.Word.mulWideLo (w[a]'(by omega)) w[a + 1]) 0) 0)
        (d + 4) (a + 2) e := by
  conv => lhs; rw [sqrRows2W]
  rw [ite_eq_left hae, dite_eq_left ha1, dite_eq_left hd]

/-- **Two-row schoolbook squaring**: exact same specification as `sqrRowsW_spec`, adding
`sqOff w a k` to `w[d, d + k - 1)` and writing only `w[d, d + 2k - 1)`. -/
theorem sqrRows2W_spec : ∀ (k : Nat) (w : Array UInt64) (d a e : Nat), e = a + k →
    d + 2 * k ≤ w.size + 1 → e ≤ w.size → (d + 2 * k ≤ a ∨ e ≤ d) →
    (sqrRows2W w d a e).size = w.size ∧
    (∀ j, j < d ∨ d + 2 * k - 1 ≤ j → limbAt (sqrRows2W w d a e) j = limbAt w j) ∧
    natOfWindow (sqrRows2W w d a e) d (2 * k - 1) = natOfWindow w d (k - 1) + sqOff w a k
  | 0, w, d, a, e, he, _, _, _ => by
    rw [sqrRows2W, ite_eq_right (by omega : ¬ a + 1 < e), ite_eq_right (by omega : ¬ a < e)]
    refine ⟨rfl, fun _ _ => rfl, ?_⟩
    simp only [Nat.mul_zero, Nat.zero_sub, natOfWindow_zero, sqOff]
  | 1, w, d, a, e, he, hd, hew, hda => by
    have ha : a < w.size := by omega
    rw [sqrRows2W, ite_eq_right (by omega : ¬ a + 1 < e), ite_eq_left (by omega : a < e),
      dite_eq_left ha]
    obtain ⟨s1, f1, v1⟩ := addMulRowW_spec 0 w d (a + 1) e w[a] 0 (by omega) (by omega) hew (by omega)
    refine ⟨s1, fun j hj => f1 j (by omega), ?_⟩
    simp only [Nat.mul_one, Nat.sub_self, natOfWindow_zero, sqOff, Nat.mul_zero, Nat.add_zero] at v1 ⊢
    rw [v1, UInt64.toNat_zero, Nat.add_zero]; omega
  | k + 2, w, d, a, e, he, hd, hew, hda => by
    have hae : a + 1 < e := by omega
    have ha1 : a + 1 < w.size := by omega
    have ha0 : a < w.size := by omega
    have hd0 : d < w.size := by omega
    rw [sqrRows2W_step2 w d a e hae ha1 hd0]
    have hax0 : limbAt w a = w[a] := limbAt_of_lt ha0
    have hax1 : limbAt w (a + 1) = w[a + 1] := limbAt_of_lt ha1
    have hdx0 : limbAt w d = w[d] := limbAt_of_lt hd0
    have hwide := IxMP.Word.mulWide_spec w[a] w[a + 1]
    generalize hm0 : w[a] = m0 at hax0 hwide ⊢
    generalize hm1 : w[a + 1] = m1 at hax1 hwide ⊢
    generalize ht0 : w[d] = t0 at hdx0 ⊢
    generalize hlo : IxMP.Word.mulWideLo m0 m1 = lo at hwide ⊢
    generalize hhi : IxMP.Word.mulWideHi m0 m1 = hi at hwide ⊢
    have hl0 := addCarry_limb t0 lo 0 (by decide)
    generalize hr0 : IxMP.Word.addCarryLo t0 lo 0 = r0 at hl0 ⊢
    generalize hk0 : IxMP.Word.addCarryOut t0 lo 0 = k0 at hl0 ⊢
    have hhiLt : hi.toNat + k0.toNat < 2 ^ 64 := by
      have hm : m0.toNat * m1.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
        Nat.mul_le_mul (Nat.le_sub_one_of_lt m0.toNat_lt) (Nat.le_sub_one_of_lt m1.toNat_lt)
      have hk : k0.toNat ≤ 1 := hl0.2
      omega
    have hc0 : (hi + k0).toNat = hi.toNat + k0.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt hhiLt]
    generalize hcg : hi + k0 = c0 at hc0 ⊢
    have hs1 : (w.set d r0 hd0).size = w.size := Array.size_set ..
    generalize hw1 : w.set d r0 hd0 = w1 at hs1 ⊢
    have f1 : ∀ j, d ≠ j → limbAt w1 j = limbAt w j := by
      intro j hj; rw [← hw1]; exact limbAt_set_ne w d r0 hd0 j hj
    have l1d : limbAt w1 d = r0 := by rw [← hw1]; exact limbAt_set_self w d r0 hd0
    obtain ⟨s2, f2, v2⟩ := addMul2RowW_spec k w1 (d + 1) (a + 2) e m0 m1 c0 0 (by omega)
      (by rw [hs1]; omega) (by rw [hs1]; omega) (by omega)
    generalize hw2 : addMul2RowW w1 (d + 1) (a + 2) e m0 m1 c0 0 = w2 at s2 f2 v2 ⊢
    have hw1d : natOfWindow w1 (d + 1) k = natOfWindow w (d + 1) k :=
      natOfWindow_congr (fun i hi => f1 (d + 1 + i) (by omega))
    have hw1a : natOfWindow w1 (a + 2) k = natOfWindow w (a + 2) k :=
      natOfWindow_congr (fun i hi => f1 (a + 2 + i) (by omega))
    rw [hw1d, hw1a, UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero] at v2
    obtain ⟨s3, f3, v3⟩ := sqrRows2W_spec k w2 (d + 4) (a + 2) e (by omega)
      (by rw [s2, hs1]; omega) (by rw [s2, hs1]; omega) (by omega)
    generalize hr : sqrRows2W w2 (d + 4) (a + 2) e = r at s3 f3 v3 ⊢
    have hS : sqOff w2 (a + 2) k = sqOff w (a + 2) k :=
      sqOff_congr k (fun i hi => by rw [f2 (a + 2 + i) (by omega), f1 (a + 2 + i) (by omega)])
    rw [hS] at v3
    have hpair : natOfWindow w2 d (k + 3) =
        natOfWindow w d (k + 1) + m0.toNat * natOfWindow w (a + 1) (k + 1) +
          2 ^ 64 * 2 ^ 64 * (m1.toNat * natOfWindow w (a + 2) k) := by
      have ld2 : limbAt w2 d = r0 := by rw [f2 d (by omega), l1d]
      rw [natOfWindow_succ w2 d (k + 2), ld2, v2, natOfWindow_succ w d k, hdx0,
        natOfWindow_succ w (a + 1) k, hax1]
      have eA : a + 1 + 1 = a + 2 := by omega
      rw [eA]
      have h1 := hl0.1
      rw [UInt64.toNat_zero, Nat.add_zero] at h1
      have hmul1 : natOfWindow w (a + 2) k * (m0.toNat + 2 ^ 64 * m1.toNat) =
          m0.toNat * natOfWindow w (a + 2) k + 2 ^ 64 * (m1.toNat * natOfWindow w (a + 2) k) := by
        rw [Nat.mul_add, Nat.mul_comm (natOfWindow w (a + 2) k) m0.toNat,
          Nat.mul_left_comm (natOfWindow w (a + 2) k) (2 ^ 64) m1.toNat,
          Nat.mul_comm (natOfWindow w (a + 2) k) m1.toNat]
      have hmul2 : m0.toNat * (m1.toNat + 2 ^ 64 * natOfWindow w (a + 2) k) =
          m0.toNat * m1.toNat + 2 ^ 64 * (m0.toNat * natOfWindow w (a + 2) k) := by
        rw [Nat.mul_add, Nat.mul_left_comm m0.toNat (2 ^ 64)]
      rw [hmul1, hmul2, hc0]
      generalize natOfWindow w (d + 1) k = W
      generalize m0.toNat * natOfWindow w (a + 2) k = P0
      generalize m1.toNat * natOfWindow w (a + 2) k = P1
      omega
    have hsq : sqOff w a (k + 2) =
        m0.toNat * natOfWindow w (a + 1) (k + 1) +
          2 ^ 64 * 2 ^ 64 * (m1.toNat * natOfWindow w (a + 2) k) +
          (2 ^ 64) ^ 4 * sqOff w (a + 2) k := by
      have eA : a + 1 + 1 = a + 2 := by omega
      rw [sqOff, sqOff, eA, hax0, hax1]
      have hp4 : (2 ^ 64) ^ 4 = (2 ^ 64 * 2 ^ 64) * (2 ^ 64 * 2 ^ 64) := by decide
      rw [hp4, Nat.mul_add, ← Nat.mul_assoc]
      omega
    refine ⟨by rw [s3, s2, hs1], ?_, ?_⟩
    · intro j hj
      rw [f3 j (by omega), f2 j (by omega), f1 j (by omega)]
    · rw [hsq]
      by_cases hk : k = 0
      · subst hk
        have hr3 : natOfWindow r d 3 = natOfWindow w2 d 3 :=
          natOfWindow_congr (fun i hi => f3 (d + i) (by omega))
        have e1 : 2 * (0 + 2) - 1 = 3 := rfl
        have e2 : (0 + 2 - 1 : Nat) = 1 := rfl
        rw [e1, e2, hr3, hpair, sqOff, Nat.mul_zero, Nat.add_zero]; omega
      · have e1 : 2 * (k + 2) - 1 = 4 + (2 * k - 1) := by omega
        have e2 : k + 2 - 1 = k + 1 := by omega
        rw [e1, e2, natOfWindow_add r d 4 (2 * k - 1)]
        have hlo : natOfWindow r d 4 = natOfWindow w2 d 4 :=
          natOfWindow_congr (fun i hi => f3 (d + i) (by omega))
        rw [hlo, v3]
        have hw2s := natOfWindow_add w2 d 4 (k - 1)
        have e3 : 4 + (k - 1) = k + 3 := by omega
        rw [e3, hpair] at hw2s
        rw [Nat.mul_add]
        omega
/-! ## The diagonal -/

theorem addDiagWFast_eq_loop (d a e : Nat) :
    ∀ (k : Nat) (w : Array UInt64) (i : Nat) (c : UInt64)
      (hd : d + 2 * (e - a) ≤ w.size) (ha : a + (e - a) ≤ w.size),
      (e - a) - i = k → i ≤ e - a →
      addDiagWFast w d a (e - a) hd ha i c = addDiagWLoop w (d + 2 * i) (a + i) e c
  | 0, w, i, c, hd, ha, hk, hi => by
    have hni : ¬ i < e - a := by omega
    have hna : ¬ a + i < e := by omega
    rw [addDiagWFast, dite_eq_right hni, addDiagWLoop, ite_eq_right hna]
  | k + 1, w, i, c, hd, ha, hk, hi => by
    have hin : i < e - a := by omega
    have hae : a + i < e := by omega
    have hdi1 : d + 2 * i + 1 < w.size := by omega
    have hai : a + i < w.size := by omega
    rw [addDiagWFast, dite_eq_left hin, addDiagWLoop, ite_eq_left hae, dite_eq_left hdi1,
      dite_eq_left hai]
    dsimp only
    rw [show d + 2 * i + 2 = d + 2 * (i + 1) by omega, show a + i + 1 = a + (i + 1) by omega]
    exact addDiagWFast_eq_loop d a e k _ (i + 1) _
      (by rw [Array.size_set, Array.size_set]; exact hd)
      (by rw [Array.size_set, Array.size_set]; exact ha) (by omega) hin

theorem addDiagW_eq_loop (w : Array UInt64) (d a e : Nat) (c : UInt64) :
    addDiagW w d a e c = addDiagWLoop w d a e c := by
  unfold addDiagW
  dsimp only
  split
  · split
    · exact addDiagWFast_eq_loop d a e (e - a) w 0 c ‹_› ‹_› (Nat.sub_zero _) (Nat.zero_le _)
    · rfl
  · rfl

theorem addDiagW_step (w : Array UInt64) (d a e : Nat) (c : UInt64) (hae : a < e)
    (hd : d + 1 < w.size) (ha : a < w.size) :
    addDiagW w d a e c =
      addDiagW ((w.set d (IxMP.Word.addCarryLo (w[d]'(by omega))
          (IxMP.Word.mulWideLo w[a] w[a]) c) (by omega)).set (d + 1)
          (IxMP.Word.addCarryLo w[d + 1] (IxMP.Word.mulWideHi w[a] w[a])
            (IxMP.Word.addCarryOut (w[d]'(by omega)) (IxMP.Word.mulWideLo w[a] w[a]) c))
          (by rw [Array.size_set]; exact hd))
        (d + 2) (a + 1) e
        (IxMP.Word.addCarryOut w[d + 1] (IxMP.Word.mulWideHi w[a] w[a])
          (IxMP.Word.addCarryOut (w[d]'(by omega)) (IxMP.Word.mulWideLo w[a] w[a]) c)) := by
  rw [addDiagW_eq_loop, addDiagW_eq_loop]
  conv => lhs; rw [addDiagWLoop]
  rw [ite_eq_left hae, dite_eq_left hd, dite_eq_left ha]

/-- **`addDiagW` adds the diagonal**: for some carry out `β ≤ 1`,
`w'[d, 2k) + β · B^{2k} = w[d, 2k) + diagSq w a k + c`, the rest unchanged. -/
theorem addDiagW_spec : ∀ (k : Nat) (w : Array UInt64) (d a e : Nat) (c : UInt64), e = a + k →
    c.toNat ≤ 1 → d + 2 * k ≤ w.size → e ≤ w.size → (d + 2 * k ≤ a ∨ e ≤ d) →
    (addDiagW w d a e c).size = w.size ∧
    (∀ j, j < d ∨ d + 2 * k ≤ j → limbAt (addDiagW w d a e c) j = limbAt w j) ∧
    ∃ β : Nat, β ≤ 1 ∧ natOfWindow (addDiagW w d a e c) d (2 * k) + β * (2 ^ 64) ^ (2 * k) =
      natOfWindow w d (2 * k) + diagSq w a k + c.toNat := by
  intro k
  induction k with
  | zero =>
    intro w d a e c he hc _ _ _
    rw [addDiagW_eq_loop, addDiagWLoop, ite_eq_right (by omega : ¬ a < e)]
    refine ⟨rfl, fun _ _ => rfl, c.toNat, hc, ?_⟩
    simp only [Nat.mul_zero, natOfWindow_zero, Nat.pow_zero, Nat.mul_one, diagSq, Nat.zero_add]
  | succ k ih =>
    intro w d a e c he hc hd hew hda
    have hae : a < e := by omega
    have hd1 : d + 1 < w.size := by omega
    have ha : a < w.size := by omega
    rw [addDiagW_step w d a e c hae hd1 ha]
    have hdx : limbAt w d = w[d]'(by omega) := limbAt_of_lt (by omega)
    have hdx1 : limbAt w (d + 1) = w[d + 1] := limbAt_of_lt hd1
    have hax : limbAt w a = w[a] := limbAt_of_lt ha
    have hwide := IxMP.Word.mulWide_spec w[a] w[a]
    generalize ht0 : w[d]'(by omega) = t0 at hdx ⊢
    generalize ht1 : w[d + 1] = t1 at hdx1 ⊢
    generalize hx : w[a] = x at hax hwide ⊢
    generalize hlo : IxMP.Word.mulWideLo x x = lo at hwide ⊢
    generalize hhi : IxMP.Word.mulWideHi x x = hi at hwide ⊢
    have hl0 := addCarry_limb t0 lo c hc
    generalize hr0 : IxMP.Word.addCarryLo t0 lo c = r0 at hl0 ⊢
    generalize hk0 : IxMP.Word.addCarryOut t0 lo c = k0 at hl0 ⊢
    have hl1 := addCarry_limb t1 hi k0 hl0.2
    generalize hr1 : IxMP.Word.addCarryLo t1 hi k0 = r1 at hl1 ⊢
    generalize hk1 : IxMP.Word.addCarryOut t1 hi k0 = k1 at hl1 ⊢
    have hd0 : d < w.size := by omega
    have hs1 : (w.set d r0 hd0).size = w.size := Array.size_set ..
    generalize hw1 : (w.set d r0 hd0).set (d + 1) r1 (by rw [hs1]; exact hd1) = w1
    have s1 : w1.size = w.size := by rw [← hw1, Array.size_set, hs1]
    have f1 : ∀ j, j < d ∨ d + 1 < j → limbAt w1 j = limbAt w j := by
      intro j hj
      rw [← hw1, limbAt_set_ne _ _ _ _ j (by omega), limbAt_set_ne _ _ _ _ j (by omega)]
    have l1a : limbAt w1 d = r0 := by
      rw [← hw1, limbAt_set_ne _ _ _ _ d (by omega), limbAt_set_self]
    have l1b : limbAt w1 (d + 1) = r1 := by rw [← hw1, limbAt_set_self]
    obtain ⟨s2, f2, β, hβ, v2⟩ := ih w1 (d + 2) (a + 1) e k1 (by omega) hl1.2 (by rw [s1]; omega)
      (by rw [s1]; omega) (by omega)
    generalize hr : addDiagW w1 (d + 2) (a + 1) e k1 = r at s2 f2 v2 ⊢
    have hW : natOfWindow w1 (d + 2) (2 * k) = natOfWindow w (d + 2) (2 * k) :=
      natOfWindow_congr (fun i hi => f1 (d + 2 + i) (by omega))
    have hD : diagSq w1 (a + 1) k = diagSq w (a + 1) k :=
      diagSq_congr k (fun i hi => f1 (a + 1 + i) (by omega))
    rw [hW, hD] at v2
    refine ⟨by rw [s2, s1], ?_, β, hβ, ?_⟩
    · intro j hj
      rw [f2 j (by omega), f1 j (by omega)]
    · have ra : limbAt r d = r0 := by rw [f2 d (by omega), l1a]
      have rb : limbAt r (d + 1) = r1 := by rw [f2 (d + 1) (by omega), l1b]
      have e1 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [e1, natOfWindow_succ r d, natOfWindow_succ r (d + 1), natOfWindow_succ w d,
        natOfWindow_succ w (d + 1), ra, rb, hdx, hdx1, diagSq, hax]
      have e2 : d + 1 + 1 = d + 2 := by omega
      rw [e2]
      have hpow : (2 ^ 64) ^ (2 * k + 1 + 1) = 2 ^ 64 * 2 ^ 64 * (2 ^ 64) ^ (2 * k) := by
        rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl
      rw [hpow]
      have hb : β * (2 ^ 64 * 2 ^ 64 * (2 ^ 64) ^ (2 * k)) =
          2 ^ 64 * 2 ^ 64 * (β * (2 ^ 64) ^ (2 * k)) := by ac_rfl
      rw [hb]
      have h1 := hl0.1
      have h2 := hl1.1
      generalize natOfWindow r (d + 2) (2 * k) = R at v2 ⊢
      generalize natOfWindow w (d + 2) (2 * k) = W at v2 ⊢
      generalize diagSq w (a + 1) k = D at v2 ⊢
      generalize β * (2 ^ 64) ^ (2 * k) = BP at v2 ⊢
      omega

/-! ## The schoolbook squaring -/

/-- **The schoolbook squaring in a work buffer**: `w'[d, 2n) = w[a, n)²`, the rest unchanged, for
a destination disjoint from the operand. -/
theorem sqrBaseW_spec (w : Array UInt64) (d a n : Nat) (hd : d + 2 * n ≤ w.size)
    (ha : a + n ≤ w.size) (hda : d + 2 * n ≤ a ∨ a + n ≤ d) :
    (sqrBaseW w d a n).size = w.size ∧
    (∀ j, j < d ∨ d + 2 * n ≤ j → limbAt (sqrBaseW w d a n) j = limbAt w j) ∧
    natOfWindow (sqrBaseW w d a n) d (2 * n) = natOfWindow w a n * natOfWindow w a n := by
  unfold sqrBaseW
  by_cases hn : 0 < n
  · rw [ite_eq_left hn]
    have ha0 : a < w.size := by omega
    rw [dite_eq_left ha0]
    dsimp only
    have hax : limbAt w a = w[a] := limbAt_of_lt ha0
    generalize hm : w[a] = m at hax ⊢
    -- row 0
    obtain ⟨s1, f1, v1⟩ := mulRowW_spec (n - 1) w (d + 1) (a + 1) (a + n) m 0 (by omega) (by omega)
      ha (by omega)
    generalize hw1 : mulRowW w (d + 1) (a + 1) (a + n) m 0 = w1 at s1 f1 v1 ⊢
    -- rows 1 ..< n
    obtain ⟨s2, f2, v2⟩ := sqrRows2W_spec (n - 1) w1 (d + 3) (a + 1) (a + n) (by omega)
      (by rw [s1]; omega) (by rw [s1]; omega) (by omega)
    generalize hw2 : sqrRows2W w1 (d + 3) (a + 1) (a + n) = w2 at s2 f2 v2 ⊢
    have hS1 : sqOff w1 (a + 1) (n - 1) = sqOff w (a + 1) (n - 1) :=
      sqOff_congr (n - 1) (fun i hi => f1 (a + 1 + i) (by omega))
    rw [hS1] at v2
    rw [UInt64.toNat_zero, Nat.add_zero, Nat.mul_comm (natOfWindow w (a + 1) (n - 1)) m.toNat] at v1
    -- `T = sqOff w a n` in `w2[d + 1, 2n - 1)`
    have hT : natOfWindow w2 (d + 1) (2 * n - 1) = sqOff w a n := by
      have hsq : sqOff w a n = m.toNat * natOfWindow w (a + 1) (n - 1) +
          2 ^ 64 * 2 ^ 64 * sqOff w (a + 1) (n - 1) := by
        have e0 : n = (n - 1) + 1 := by omega
        conv => lhs; rw [e0]
        rw [sqOff, hax]
      rw [hsq]
      by_cases hn1 : n = 1
      · subst hn1
        have hr1 : natOfWindow w2 (d + 1) 1 = natOfWindow w1 (d + 1) 1 :=
          natOfWindow_congr (fun i hi => f2 (d + 1 + i) (by omega))
        simp only [Nat.sub_self, Nat.zero_add] at v1
        have e1 : 2 * 1 - 1 = 1 := rfl
        have e2 : (1 - 1 : Nat) = 0 := rfl
        rw [e1, e2, hr1, v1]
        simp [sqOff]
      · have e1 : 2 * n - 1 = 2 + (2 * (n - 1) - 1) := by omega
        rw [e1, natOfWindow_add w2 (d + 1) 2 (2 * (n - 1) - 1)]
        have hlo : natOfWindow w2 (d + 1) 2 = natOfWindow w1 (d + 1) 2 :=
          natOfWindow_congr (fun i hi => f2 (d + 1 + i) (by omega))
        have e2 : d + 1 + 2 = d + 3 := by omega
        rw [hlo, e2, v2]
        have hw1s := natOfWindow_add w1 (d + 1) 2 (n - 1 - 1)
        have e3 : 2 + (n - 1 - 1) = n - 1 + 1 := by omega
        rw [e3, v1, e2] at hw1s
        have e4 : (2 ^ 64) ^ 2 = 2 ^ 64 * 2 ^ 64 := by rw [Nat.pow_two]
        rw [e4] at hw1s ⊢
        rw [Nat.mul_add]
        omega
    -- the low limb, the doubling and the diagonal
    have hd0 : d < w2.size := by rw [s2, s1]; omega
    rw [dite_eq_left hd0]
    have hs3 : (w2.set d 0 hd0).size = w.size := by rw [Array.size_set, s2, s1]
    generalize hw3 : w2.set d 0 hd0 = w3 at hs3 ⊢
    have f3 : ∀ j, d ≠ j → limbAt w3 j = limbAt w2 j := by
      intro j hj; rw [← hw3]; exact limbAt_set_ne w2 d 0 hd0 j hj
    have hT3 : natOfWindow w3 d (2 * n) = 2 ^ 64 * sqOff w a n := by
      have e1 : 2 * n = (2 * n - 1) + 1 := by omega
      rw [e1, natOfWindow_succ, ← hT]
      have l0 : limbAt w3 d = 0 := by rw [← hw3]; exact limbAt_set_self w2 d 0 hd0
      rw [l0, UInt64.toNat_zero, Nat.zero_add]
      congr 1
      exact natOfWindow_congr (fun i hi => f3 (d + 1 + i) (by omega))
    have hbound := sqOff_lt w a n
    rw [← sq_decomp] at hbound
    have hfit : natOfWindow w3 d (2 * n) + natOfWindow w3 d (2 * n) + (0 : UInt64).toNat <
        (2 ^ 64) ^ (2 * n) := by
      rw [hT3, UInt64.toNat_zero]
      have hsq := sq_decomp w n a
      omega
    obtain ⟨s4, f4, _⟩ := addInW_spec (2 * n) w3 d d (d + 2 * n) (d + 2 * n) (2 * n) 0 rfl rfl
      (Nat.le_refl _) (by decide) (by rw [hs3]; omega) (by rw [hs3]; omega) (Or.inl (Nat.le_refl d))
    have v4 := natOfWindow_addInW (2 * n) w3 d d (d + 2 * n) (d + 2 * n) (2 * n) 0 rfl rfl
      (Nat.le_refl _) (by decide) (by rw [hs3]; omega) (by rw [hs3]; omega) (Or.inl (Nat.le_refl d))
      hfit
    generalize hw4 : addInW w3 d d (d + 2 * n) (d + 2 * n) 0 = w4 at s4 f4 v4 ⊢
    obtain ⟨s5, f5, β, hβ, v5⟩ := addDiagW_spec n w4 d a (a + n) 0 rfl (by decide)
      (by rw [s4, hs3]; omega) (by rw [s4, hs3]; omega) (by omega)
    generalize hr : addDiagW w4 d a (a + n) 0 = r at s5 f5 v5 ⊢
    -- the operand is untouched until the diagonal
    have hfa : ∀ i, i < n → limbAt w4 (a + i) = limbAt w (a + i) := by
      intro i hi
      rw [f4 (a + i) (by omega), f3 (a + i) (by omega), f2 (a + i) (by omega),
        f1 (a + i) (by omega)]
    have hD : diagSq w4 a n = diagSq w a n := diagSq_congr n (fun i hi => hfa i hi)
    rw [hD, v4, hT3] at v5
    simp only [UInt64.toNat_zero, Nat.add_zero] at v5
    refine ⟨by rw [s5, s4, hs3], ?_, ?_⟩
    · intro j hj
      rw [f5 j hj, f4 j (by omega), f3 j (by omega), f2 j (by omega), f1 j (by omega)]
    · have hsq := sq_decomp w n a
      have hrl := natOfWindow_lt r d (2 * n)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hβ with h0 | h0
      · rw [h0, Nat.zero_mul, Nat.add_zero] at v5
        omega
      · rw [h0, Nat.one_mul] at v5
        omega
  · rw [ite_eq_right hn]
    have hn0 : n = 0 := by omega
    subst hn0
    exact ⟨rfl, fun _ _ => rfl, by simp only [Nat.mul_zero, natOfWindow_zero]⟩

/-! ## Karatsuba squaring -/

/-- The hypotheses of a squaring `w[d, 2n) := w[a, n)²` with scratch from `s`. -/
def SqrPre (w : Array UInt64) (d a n s : Nat) : Prop :=
  d + 2 * n ≤ s ∧ a + n ≤ s ∧ s ≤ w.size ∧ (d + 2 * n ≤ a ∨ a + n ≤ d)

/-- What a squaring in a work buffer establishes. -/
def SqrPost (w r : Array UInt64) (d a n s : Nat) : Prop :=
  r.size = w.size ∧
  (∀ j, j < s → (j < d ∨ d + 2 * n ≤ j) → limbAt r j = limbAt w j) ∧
  natOfWindow r d (2 * n) = natOfWindow w a n * natOfWindow w a n

theorem sqrBaseW_post (w : Array UInt64) (d a n s : Nat) (hp : SqrPre w d a n s) :
    SqrPost w (sqrBaseW w d a n) d a n s := by
  obtain ⟨hd, ha, hs, hda⟩ := hp
  obtain ⟨s1, f1, v1⟩ := sqrBaseW_spec w d a n (by omega) (by omega) hda
  exact ⟨s1, fun j _ hj => f1 j hj, v1⟩

/-- **Karatsuba squaring squares**, for every threshold. -/
theorem sqrKW_post (thr : Nat) : ∀ (K : Nat) (w : Array UInt64) (d a n s : Nat), n < K →
    SqrPre w d a n s → SqrPost w (sqrKW thr w d a n s) d a n s := by
  intro K
  induction K with
  | zero => intro w d a n s hK; exact absurd hK (Nat.not_lt_zero _)
  | succ K ih =>
    intro w d a n s hK hp
    have hp0 := hp
    obtain ⟨hd, ha, hs, hda⟩ := hp0
    rw [sqrKW]
    by_cases c1 : n < 2 ∨ n < thr
    · rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
      exact sqrBaseW_post w d a n s hp
    rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
    by_cases c3 : s + 4 * ((n + 1) / 2) + 1 ≤ w.size
    · rw [ite_eq_left c3]
      dsimp only
      generalize hh : (n + 1) / 2 = h at c3 ⊢
      have hh1 : 1 ≤ h := by omega
      have hn2 : n ≤ 2 * h := by omega
      have hhn : h < n := by omega
      obtain ⟨s1, f1, v1⟩ := ih w d a h s (by omega) ⟨by omega, by omega, hs, by omega⟩
      generalize hw1 : sqrKW thr w d a h s = w1 at s1 f1 v1 ⊢
      obtain ⟨s2, f2, v2⟩ := ih w1 (d + 2 * h) (a + h) (n - h) s (by omega)
        ⟨by omega, by omega, by rw [s1]; exact hs, by omega⟩
      generalize hw2 : sqrKW thr w1 (d + 2 * h) (a + h) (n - h) s = w2 at s2 f2 v2 ⊢
      have hl := ltUnW_iff w2 a h (a + h) (n - h) (by omega) (by rw [s2, s1]; omega)
        (by rw [s2, s1]; omega)
      obtain ⟨s3, f3, v3⟩ := absDiffW_spec w2 s a h (a + h) (n - h) (ltUnW w2 a h (a + h) (n - h))
        (by omega) (by rw [s2, s1]; omega) (by omega) (by omega) hl
      generalize hw3 : absDiffW w2 s a h (a + h) (n - h) (ltUnW w2 a h (a + h) (n - h)) = w3
        at s3 f3 v3 ⊢
      obtain ⟨s4, f4, v4⟩ := ih w3 (s + 2 * h + 1) s h (s + 4 * h + 1) (by omega)
        ⟨by omega, by omega, by rw [s3, s2, s1]; omega, by omega⟩
      generalize hw4 : sqrKW thr w3 (s + 2 * h + 1) s h (s + 4 * h + 1) = w4 at s4 f4 v4 ⊢
      -- frames
      have hfr : ∀ j, j < s → (j < d ∨ d + 2 * n ≤ j) → limbAt w4 j = limbAt w j := by
        intro j hj1 hj2
        rw [f4 j (by omega) (by omega), f3 j (by omega), f2 j hj1 (by omega), f1 j hj1 (by omega)]
      have hop : ∀ (off len : Nat), off + len ≤ s → (off + len ≤ d ∨ d + 2 * n ≤ off) →
          natOfWindow w4 off len = natOfWindow w off len := fun off len h1 h2 =>
        natOfWindow_eq_of_agree (fun j _ _ => hfr j (by omega) (by omega))
      have hw1w : ∀ (off len : Nat), off + len ≤ s → (off + len ≤ d ∨ d + 2 * n ≤ off) →
          natOfWindow w1 off len = natOfWindow w off len := fun off len h1 h2 =>
        natOfWindow_eq_of_agree (fun j _ _ => f1 j (by omega) (by omega))
      have hw2w : ∀ (off len : Nat), off + len ≤ s → (off + len ≤ d ∨ d + 2 * n ≤ off) →
          natOfWindow w2 off len = natOfWindow w off len := fun off len h1 h2 =>
        natOfWindow_eq_of_agree (fun j _ _ => by
          rw [f2 j (by omega) (by omega), f1 j (by omega) (by omega)])
      have hz0 : natOfWindow w4 d (2 * h) = natOfWindow w4 a h * natOfWindow w4 a h := by
        have e1 : natOfWindow w4 d (2 * h) = natOfWindow w1 d (2 * h) :=
          natOfWindow_eq_of_agree (fun j _ _ => by
            rw [f4 j (by omega) (by omega), f3 j (by omega), f2 j (by omega) (by omega)])
        rw [e1, v1, hop a h (by omega) (by omega)]
      have hz2 : natOfWindow w4 (d + 2 * h) (n - h + (n - h)) =
          natOfWindow w4 (a + h) (n - h) * natOfWindow w4 (a + h) (n - h) := by
        have e1 : natOfWindow w4 (d + 2 * h) (n - h + (n - h)) =
            natOfWindow w2 (d + 2 * h) (2 * (n - h)) := by
          have e2 : n - h + (n - h) = 2 * (n - h) := by omega
          rw [e2]
          exact natOfWindow_eq_of_agree (fun j _ _ => by
            rw [f4 j (by omega) (by omega), f3 j (by omega)])
        rw [e1, v2, hw1w (a + h) (n - h) (by omega) (by omega),
          hop (a + h) (n - h) (by omega) (by omega)]
      have hM : natOfWindow w4 (s + 2 * h + 1) (2 * h) =
          adiff (natOfWindow w4 a h) (natOfWindow w4 (a + h) (n - h)) *
            adiff (natOfWindow w4 a h) (natOfWindow w4 (a + h) (n - h)) := by
        have hda' : natOfWindow w3 s h =
            adiff (natOfWindow w2 a h) (natOfWindow w2 (a + h) (n - h)) := by
          rw [v3]
          unfold adiff
          by_cases hc : natOfWindow w2 a h < natOfWindow w2 (a + h) (n - h)
          · rw [ite_eq_left hc, ite_eq_left (hl.mpr hc)]
          · have hf : ltUnW w2 a h (a + h) (n - h) = false := by
              cases hq : ltUnW w2 a h (a + h) (n - h)
              · rfl
              · exact absurd (hl.mp hq) hc
            rw [ite_eq_right hc, hf]
            rfl
        rw [v4, hda', hw2w a h (by omega) (by omega), hw2w (a + h) (n - h) (by omega) (by omega),
          hop a h (by omega) (by omega), hop (a + h) (n - h) (by omega) (by omega)]
      obtain ⟨s5, f5, v5⟩ := karaCombine_spec w4 d a a n n s h hh (Nat.le_refl n) hhn
        (by omega) (by omega) (by omega) (by rw [s4, s3, s2, s1]; exact c3) hz0 hz2 hM
      refine ⟨by rw [s5, s4, s3, s2, s1], ?_, ?_⟩
      · intro j hj1 hj2
        rw [f5 j hj1 (by omega), hfr j hj1 hj2]
      · have e1 : 2 * n = n + n := by omega
        rw [e1, v5, hop a n (by omega) (by omega)]
    · rw [ite_eq_right c3]
      exact sqrBaseW_post w d a n s hp

/-- **Karatsuba squaring squares** (`sqrKW_post` at the measure of its arguments). -/
theorem sqrKW_spec (thr : Nat) (w : Array UInt64) (d a n s : Nat) (hp : SqrPre w d a n s) :
    SqrPost w (sqrKW thr w d a n s) d a n s :=
  sqrKW_post thr (n + 1) w d a n s (Nat.lt_succ_self _) hp

/-! ## Toom-3 squaring -/

/-- Steps 1–6 of a Toom-3 squaring node: `c₀ = a₀²`, `c₄ = a₂²`, one `toomEval` of `a`, and the
three point squarings `r₁, r₂, rₕ`. -/
private theorem sqrToomNode_eval (t2 t3 : Nat) (w : Array UInt64) (d a n s k : Nat)
    (hsub : ∀ w' d' a' n' s', n' < n → SqrPre w' d' a' n' s' →
      SqrPost w' (sqrTW t2 t3 w' d' a' n' s') d' a' n' s')
    (hp : SqrPre w d a n s) (hk : k = (n + 2) / 3) (h2k : 2 * k < n)
    (hscr : s + 12 * k + 12 ≤ w.size) :
    let K := k + 1
    let p := 2 * k + 2
    let r := s + 6 * K
    let w1 := sqrTW t2 t3 w d a k s
    let w2 := sqrTW t2 t3 w1 (d + 4 * k) (a + 2 * k) (n - 2 * k) s
    let w3 := toomEval w2 a k (n - 2 * k) s (s + 2 * K) (s + 4 * K) (s + 5 * K)
    let w4 := sqrTW t2 t3 w3 r s K (r + 3 * p)
    let w5 := sqrTW t2 t3 w4 (r + p) (s + 2 * K) K (r + 3 * p)
    let w6 := sqrTW t2 t3 w5 (r + 2 * p) (s + 4 * K) K (r + 3 * p)
    let A0 := natOfWindow w a k
    let A1 := natOfWindow w (a + k) k
    let A2 := natOfWindow w (a + 2 * k) (n - 2 * k)
    w6.size = w.size ∧
    (∀ j, j < s → (j < d ∨ d + 2 * n ≤ j) → limbAt w6 j = limbAt w j) ∧
    natOfWindow w6 d (2 * k) = A0 * A0 ∧
    natOfWindow w6 (d + 4 * k) (2 * (n - 2 * k)) = A2 * A2 ∧
    natOfWindow w6 r p = (A0 + A1 + A2) * (A0 + A1 + A2) ∧
    natOfWindow w6 (r + p) p = (A0 + 2 * A1 + 4 * A2) * (A0 + 2 * A1 + 4 * A2) ∧
    natOfWindow w6 (r + 2 * p) p = (4 * A0 + 2 * A1 + A2) * (4 * A0 + 2 * A1 + A2) := by
  dsimp only
  obtain ⟨hd, ha, hs, hda⟩ := hp
  have hk1 : 1 ≤ k := by omega
  have hkn : n - 2 * k ≤ k := by omega
  have hKn : k + 1 < n := by omega
  generalize hxA0 : natOfWindow w a k = A0
  generalize hxA1 : natOfWindow w (a + k) k = A1
  generalize hxA2 : natOfWindow w (a + 2 * k) (n - 2 * k) = A2
  obtain ⟨s1, f1, v1⟩ := hsub w d a k s (by omega) ⟨by omega, by omega, hs, by omega⟩
  generalize hw1 : sqrTW t2 t3 w d a k s = w1 at s1 f1 v1 ⊢
  rw [hxA0] at v1
  obtain ⟨s2, f2, v2⟩ := hsub w1 (d + 4 * k) (a + 2 * k) (n - 2 * k) s (by omega)
    ⟨by omega, by omega, by rw [s1]; exact hs, by omega⟩
  generalize hw2 : sqrTW t2 t3 w1 (d + 4 * k) (a + 2 * k) (n - 2 * k) s = w2 at s2 f2 v2 ⊢
  have hop1 : ∀ off len, off + len ≤ s → (off + len ≤ d ∨ d + 2 * n ≤ off) →
      natOfWindow w1 off len = natOfWindow w off len := fun off len h1 h2 =>
    natOfWindow_eq_of_agree (fun j _ _ => f1 j (by omega) (by omega))
  have hop2 : ∀ off len, off + len ≤ s → (off + len ≤ d ∨ d + 2 * n ≤ off) →
      natOfWindow w2 off len = natOfWindow w off len := fun off len h1 h2 =>
    natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f2 j (by omega) (by omega), f1 j (by omega) (by omega)])
  rw [hop1 (a + 2 * k) (n - 2 * k) (by omega) (by omega), hxA2] at v2
  have hc0w2 : natOfWindow w2 d (2 * k) = A0 * A0 := by
    rw [← v1]
    exact natOfWindow_eq_of_agree (fun j _ _ => f2 j (by omega) (by omega))
  obtain ⟨s3, f3, ea1, ea2, eah⟩ := toomEval_spec' w2 a k (n - 2 * k) s (s + 2 * (k + 1))
    (s + 4 * (k + 1)) (s + 5 * (k + 1)) rfl rfl (by omega) (by omega) (by omega)
    (by rw [s2, s1]; omega)
  generalize hw3 : toomEval w2 a k (n - 2 * k) s (s + 2 * (k + 1)) (s + 4 * (k + 1))
    (s + 5 * (k + 1)) = w3 at s3 f3 ea1 ea2 eah ⊢
  rw [hop2 a k (by omega) (by omega), hop2 (a + k) k (by omega) (by omega),
    hop2 (a + 2 * k) (n - 2 * k) (by omega) (by omega), hxA0, hxA1, hxA2] at ea1 ea2 eah
  obtain ⟨s4, f4, v4⟩ := hsub w3 (s + 6 * (k + 1)) s (k + 1)
    (s + 6 * (k + 1) + 3 * (2 * k + 2)) (by omega)
    ⟨by omega, by omega, by rw [s3, s2, s1]; omega, by omega⟩
  generalize hw4 : sqrTW t2 t3 w3 (s + 6 * (k + 1)) s (k + 1)
    (s + 6 * (k + 1) + 3 * (2 * k + 2)) = w4 at s4 f4 v4 ⊢
  rw [ea1] at v4
  have hw4e : ∀ off len, off + len ≤ s + 6 * (k + 1) →
      natOfWindow w4 off len = natOfWindow w3 off len := fun off len h =>
    natOfWindow_eq_of_agree (fun j _ _ => f4 j (by omega) (by omega))
  obtain ⟨s5, f5, v5⟩ := hsub w4 (s + 6 * (k + 1) + (2 * k + 2)) (s + 2 * (k + 1)) (k + 1)
    (s + 6 * (k + 1) + 3 * (2 * k + 2)) (by omega)
    ⟨by omega, by omega, by rw [s4, s3, s2, s1]; omega, by omega⟩
  generalize hw5 : sqrTW t2 t3 w4 (s + 6 * (k + 1) + (2 * k + 2)) (s + 2 * (k + 1)) (k + 1)
    (s + 6 * (k + 1) + 3 * (2 * k + 2)) = w5 at s5 f5 v5 ⊢
  rw [hw4e _ _ (by omega), ea2] at v5
  have hw5e : ∀ off len, off + len ≤ s + 6 * (k + 1) →
      natOfWindow w5 off len = natOfWindow w3 off len := fun off len h => by
    rw [← hw4e off len h]
    exact natOfWindow_eq_of_agree (fun j _ _ => f5 j (by omega) (by omega))
  obtain ⟨s6, f6, v6⟩ := hsub w5 (s + 6 * (k + 1) + 2 * (2 * k + 2)) (s + 4 * (k + 1)) (k + 1)
    (s + 6 * (k + 1) + 3 * (2 * k + 2)) (by omega)
    ⟨by omega, by omega, by rw [s5, s4, s3, s2, s1]; omega, by omega⟩
  generalize hw6 : sqrTW t2 t3 w5 (s + 6 * (k + 1) + 2 * (2 * k + 2)) (s + 4 * (k + 1)) (k + 1)
    (s + 6 * (k + 1) + 3 * (2 * k + 2)) = w6 at s6 f6 v6 ⊢
  rw [hw5e _ _ (by omega), eah] at v6
  have hw6e : ∀ off len, off + len ≤ s + 6 * (k + 1) →
      natOfWindow w6 off len = natOfWindow w3 off len := fun off len h => by
    rw [← hw5e off len h]
    exact natOfWindow_eq_of_agree (fun j _ _ => f6 j (by omega) (by omega))
  have keep23 : ∀ off len, off + len ≤ s → natOfWindow w3 off len = natOfWindow w2 off len :=
    fun off len h => natOfWindow_eq_of_agree (fun j _ _ =>
      f3 j (by omega) (by omega) (by omega) (by omega))
  have h2kp : 2 * k + 2 = 2 * (k + 1) := by omega
  refine ⟨by rw [s6, s5, s4, s3, s2, s1], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj1 hj2
    have h6 : limbAt w6 j = limbAt w5 j := f6 j (by omega) (by omega)
    have h5 : limbAt w5 j = limbAt w4 j := f5 j (by omega) (by omega)
    have h4 : limbAt w4 j = limbAt w3 j := f4 j (by omega) (by omega)
    have h3 : limbAt w3 j = limbAt w2 j := f3 j (by omega) (by omega) (by omega) (by omega)
    have h2 : limbAt w2 j = limbAt w1 j := f2 j hj1 (by omega)
    have h1 : limbAt w1 j = limbAt w j := f1 j hj1 (by omega)
    rw [h6, h5, h4, h3, h2, h1]
  · rw [hw6e d (2 * k) (by omega), keep23 d (2 * k) (by omega), hc0w2]
  · rw [hw6e _ _ (by omega), keep23 _ _ (by omega), v2]
  · rw [h2kp, ← v4]
    exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f6 j (by omega) (by omega), f5 j (by omega) (by omega)])
  · rw [h2kp, ← v5]
    exact natOfWindow_eq_of_agree (fun j _ _ => f6 j (by omega) (by omega))
  · rw [h2kp]; exact v6

/-- One Toom-3 squaring node satisfies `SqrPost` given that every strictly smaller sub-squaring
does (`hsub`). -/
private theorem sqrToomNode_post (t2 t3 : Nat) (w : Array UInt64) (d a n s k : Nat)
    (hsub : ∀ w' d' a' n' s', n' < n → SqrPre w' d' a' n' s' →
      SqrPost w' (sqrTW t2 t3 w' d' a' n' s') d' a' n' s')
    (hp : SqrPre w d a n s) (hk : k = (n + 2) / 3) (h2k : 2 * k < n)
    (hscr : s + 12 * k + 12 ≤ w.size) :
    let K := k + 1
    let p := 2 * k + 2
    let r := s + 6 * K
    let w1 := sqrTW t2 t3 w d a k s
    let w2 := sqrTW t2 t3 w1 (d + 4 * k) (a + 2 * k) (n - 2 * k) s
    let w3 := toomEval w2 a k (n - 2 * k) s (s + 2 * K) (s + 4 * K) (s + 5 * K)
    let w4 := sqrTW t2 t3 w3 r s K (r + 3 * p)
    let w5 := sqrTW t2 t3 w4 (r + p) (s + 2 * K) K (r + 3 * p)
    let w6 := sqrTW t2 t3 w5 (r + 2 * p) (s + 4 * K) K (r + 3 * p)
    let w7 := toomInterp w6 d k (2 * (n - 2 * k)) r s (s + p + 1)
    SqrPost w (toomCombine w7 d n n k r (s + p + 1)) d a n s := by
  dsimp only
  obtain ⟨s6, f6, hc0w6, hc4w6, hr1, hr2, hrh⟩ := sqrToomNode_eval t2 t3 w d a n s k hsub hp hk h2k hscr
  generalize hw6 :
    sqrTW t2 t3
      (sqrTW t2 t3
        (sqrTW t2 t3
          (toomEval
            (sqrTW t2 t3 (sqrTW t2 t3 w d a k s) (d + 4 * k) (a + 2 * k) (n - 2 * k) s)
            a k (n - 2 * k) s (s + 2 * (k + 1)) (s + 4 * (k + 1)) (s + 5 * (k + 1)))
          (s + 6 * (k + 1)) s (k + 1) (s + 6 * (k + 1) + 3 * (2 * k + 2)))
        (s + 6 * (k + 1) + (2 * k + 2)) (s + 2 * (k + 1)) (k + 1)
        (s + 6 * (k + 1) + 3 * (2 * k + 2)))
      (s + 6 * (k + 1) + 2 * (2 * k + 2)) (s + 4 * (k + 1)) (k + 1)
      (s + 6 * (k + 1) + 3 * (2 * k + 2)) = w6 at s6 f6 hc0w6 hc4w6 hr1 hr2 hrh ⊢
  obtain ⟨hd, ha, hs, hda⟩ := hp
  have hk1 : 1 ≤ k := by omega
  have hkn : n - 2 * k ≤ k := by omega
  have hpos : 0 < (2 ^ 64) ^ k := Nat.pow_pos (Nat.two_pow_pos 64)
  generalize hX : (2 ^ 64) ^ k = X at hpos
  have hla : (2 ^ 64) ^ (n - 2 * k) ≤ X := by
    rw [← hX]; exact Nat.pow_le_pow_right (Nat.two_pow_pos 64) (by omega)
  have hA0 := natOfWindow_lt w a k
  have hA1 := natOfWindow_lt w (a + k) k
  have hA2 := natOfWindow_lt w (a + 2 * k) (n - 2 * k)
  rw [hX] at hA0 hA1
  generalize hxA0 : natOfWindow w a k = A0 at hA0 hc0w6 hr1 hr2 hrh
  generalize hxA1 : natOfWindow w (a + k) k = A1 at hA1 hr1 hr2 hrh
  generalize hxA2 : natOfWindow w (a + 2 * k) (n - 2 * k) = A2 at hA2 hc4w6 hr1 hr2 hrh
  have hid := toom_ident A0 A1 A2 A0 A1 A2 X
  rw [hid.1] at hr1
  rw [hid.2.1] at hr2
  rw [hid.2.2.1] at hrh
  have hsumA : A0 + A1 + A2 < 3 * X := by omega
  have h9 := lt_nine _ _ X hsumA hsumA
  rw [hid.1] at h9
  have hP : (2 ^ 64) ^ (2 * k + 2) = X * X * (2 ^ 64) ^ 2 := by
    rw [show 2 * k + 2 = k + k + 2 by omega, Nat.pow_add, Nat.pow_add, hX]
  have hbound : 8 * ((A0 * A1 + A1 * A0) + (A0 * A2 + A1 * A1 + A2 * A0) + (A1 * A2 + A2 * A1)) <
      (2 ^ 64) ^ (2 * k + 2) := by
    rw [hP]; omega
  obtain ⟨s7, f7, i1, i3, i2⟩ := toomInterp_spec w6 d k (2 * (n - 2 * k)) (s + 6 * (k + 1)) s
    (A0 * A0) (A0 * A1 + A1 * A0) (A0 * A2 + A1 * A1 + A2 * A0) (A1 * A2 + A2 * A1) (A2 * A2)
    (by omega) (by omega) (by omega) (by rw [s6]; omega) hc0w6 hc4w6 hr1 hr2 hrh hbound
  generalize hw7 : toomInterp w6 d k (2 * (n - 2 * k)) (s + 6 * (k + 1)) s (s + (2 * k + 2) + 1) =
    w7 at s7 f7 i1 i3 i2 ⊢
  have hc0w7 : natOfWindow w7 d (2 * k) = A0 * A0 := by
    rw [← hc0w6]; exact natOfWindow_eq_of_agree (fun j _ _ => f7 j (by omega) (by omega))
  have hc4w7 : natOfWindow w7 (d + 4 * k) (n + n - 4 * k) = A2 * A2 := by
    rw [show n + n - 4 * k = 2 * (n - 2 * k) by omega, ← hc4w6]
    exact natOfWindow_eq_of_agree (fun j _ _ => f7 j (by omega) (by omega))
  have hc2b : A0 * A2 + A1 * A1 + A2 * A0 < (2 ^ 64) ^ (2 * k + 1) := by
    have p1 := mul_lt_sq A0 A2 X hA0 (by omega)
    have p2 := mul_lt_sq A1 A1 X hA1 hA1
    have p3 := mul_lt_sq A2 A0 X (by omega) hA0
    rw [show 2 * k + 1 = k + k + 1 by omega, Nat.pow_succ, Nat.pow_add, hX]
    omega
  have hAval : natOfWindow w a n = A0 + X * A1 + X * X * A2 := by
    rw [← hxA0, ← hxA1, ← hxA2, ← hX, ← natOfWindow_three, show 2 * k + (n - 2 * k) = n by omega]
  have hAAlt : (A0 + X * A1 + X * X * A2) * (A0 + X * A1 + X * X * A2) < (2 ^ 64) ^ (n + n) := by
    rw [← hAval]
    exact mul_lt_pow _ _ n n (natOfWindow_lt w a n) (natOfWindow_lt w a n)
  rw [hid.2.2.2, ← hX] at hAAlt
  obtain ⟨s8, f8, v8⟩ := toomCombine_spec w7 d n n k (s + 6 * (k + 1)) (s + (2 * k + 2) + 1)
    (A0 * A0) (A0 * A1 + A1 * A0) (A0 * A2 + A1 * A1 + A2 * A0) (A1 * A2 + A2 * A1) (A2 * A2)
    (by omega) (by omega) (by omega) (by rw [s7, s6]; omega) hc0w7 hc4w7 i1 i3 i2 hc2b hAAlt
  refine ⟨by rw [s8, s7, s6], ?_, ?_⟩
  · intro j hj1 hj2
    have h8 : limbAt (toomCombine w7 d n n k (s + 6 * (k + 1)) (s + (2 * k + 2) + 1)) j =
        limbAt w7 j := f8 j (by omega)
    have h7 : limbAt w7 j = limbAt w6 j := f7 j (by omega) (by omega)
    rw [h8, h7, f6 j hj1 hj2]
  · rw [show 2 * n = n + n by omega, v8, hX, ← hid.2.2.2, hAval]

/-- **Toom-3 (with Karatsuba) squaring squares**, for all thresholds: under `SqrPre`,
`sqrTW t2 t3 w d a n s` satisfies `SqrPost`. -/
theorem sqrTW_post (t2 t3 : Nat) : ∀ (K : Nat) (w : Array UInt64) (d a n s : Nat), n < K →
    SqrPre w d a n s → SqrPost w (sqrTW t2 t3 w d a n s) d a n s := by
  intro K
  induction K with
  | zero => intro w d a n s hK; exact absurd hK (Nat.not_lt_zero _)
  | succ K ih =>
    intro w d a n s hK hp
    have hp0 := hp
    obtain ⟨hd, ha, hs, hda⟩ := hp0
    rw [sqrTW]
    by_cases c1 : n < 2 ∨ n < t2
    · rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
      exact sqrBaseW_post w d a n s hp
    rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
    by_cases cT : t3 ≤ n ∧ 2 * ((n + 2) / 3) < n ∧ s + 12 * ((n + 2) / 3) + 12 ≤ w.size
    · rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
      dsimp only
      obtain ⟨_, ck, cs⟩ := cT
      exact sqrToomNode_post t2 t3 w d a n s ((n + 2) / 3)
        (fun w' d' a' n' s' hlt hp' => ih w' d' a' n' s' (by omega) hp') hp rfl ck cs
    rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
    by_cases c3 : s + 4 * ((n + 1) / 2) + 1 ≤ w.size
    · rw [ite_eq_left c3]
      dsimp only
      generalize hh : (n + 1) / 2 = h at c3 ⊢
      have hh1 : 1 ≤ h := by omega
      have hn2 : n ≤ 2 * h := by omega
      have hhn : h < n := by omega
      obtain ⟨s1, f1, v1⟩ := ih w d a h s (by omega) ⟨by omega, by omega, hs, by omega⟩
      generalize hw1 : sqrTW t2 t3 w d a h s = w1 at s1 f1 v1 ⊢
      obtain ⟨s2, f2, v2⟩ := ih w1 (d + 2 * h) (a + h) (n - h) s (by omega)
        ⟨by omega, by omega, by rw [s1]; exact hs, by omega⟩
      generalize hw2 : sqrTW t2 t3 w1 (d + 2 * h) (a + h) (n - h) s = w2 at s2 f2 v2 ⊢
      have hl := ltUnW_iff w2 a h (a + h) (n - h) (by omega) (by rw [s2, s1]; omega)
        (by rw [s2, s1]; omega)
      obtain ⟨s3, f3, v3⟩ := absDiffW_spec w2 s a h (a + h) (n - h) (ltUnW w2 a h (a + h) (n - h))
        (by omega) (by rw [s2, s1]; omega) (by omega) (by omega) hl
      generalize hw3 : absDiffW w2 s a h (a + h) (n - h) (ltUnW w2 a h (a + h) (n - h)) = w3
        at s3 f3 v3 ⊢
      obtain ⟨s4, f4, v4⟩ := ih w3 (s + 2 * h + 1) s h (s + 4 * h + 1) (by omega)
        ⟨by omega, by omega, by rw [s3, s2, s1]; omega, by omega⟩
      generalize hw4 : sqrTW t2 t3 w3 (s + 2 * h + 1) s h (s + 4 * h + 1) = w4 at s4 f4 v4 ⊢
      have hfr : ∀ j, j < s → (j < d ∨ d + 2 * n ≤ j) → limbAt w4 j = limbAt w j := by
        intro j hj1 hj2
        rw [f4 j (by omega) (by omega), f3 j (by omega), f2 j hj1 (by omega), f1 j hj1 (by omega)]
      have hop : ∀ (off len : Nat), off + len ≤ s → (off + len ≤ d ∨ d + 2 * n ≤ off) →
          natOfWindow w4 off len = natOfWindow w off len := fun off len h1 h2 =>
        natOfWindow_eq_of_agree (fun j _ _ => hfr j (by omega) (by omega))
      have hw1w : ∀ (off len : Nat), off + len ≤ s → (off + len ≤ d ∨ d + 2 * n ≤ off) →
          natOfWindow w1 off len = natOfWindow w off len := fun off len h1 h2 =>
        natOfWindow_eq_of_agree (fun j _ _ => f1 j (by omega) (by omega))
      have hw2w : ∀ (off len : Nat), off + len ≤ s → (off + len ≤ d ∨ d + 2 * n ≤ off) →
          natOfWindow w2 off len = natOfWindow w off len := fun off len h1 h2 =>
        natOfWindow_eq_of_agree (fun j _ _ => by
          rw [f2 j (by omega) (by omega), f1 j (by omega) (by omega)])
      have hz0 : natOfWindow w4 d (2 * h) = natOfWindow w4 a h * natOfWindow w4 a h := by
        have e1 : natOfWindow w4 d (2 * h) = natOfWindow w1 d (2 * h) :=
          natOfWindow_eq_of_agree (fun j _ _ => by
            rw [f4 j (by omega) (by omega), f3 j (by omega), f2 j (by omega) (by omega)])
        rw [e1, v1, hop a h (by omega) (by omega)]
      have hz2 : natOfWindow w4 (d + 2 * h) (n - h + (n - h)) =
          natOfWindow w4 (a + h) (n - h) * natOfWindow w4 (a + h) (n - h) := by
        have e1 : natOfWindow w4 (d + 2 * h) (n - h + (n - h)) =
            natOfWindow w2 (d + 2 * h) (2 * (n - h)) := by
          have e2 : n - h + (n - h) = 2 * (n - h) := by omega
          rw [e2]
          exact natOfWindow_eq_of_agree (fun j _ _ => by
            rw [f4 j (by omega) (by omega), f3 j (by omega)])
        rw [e1, v2, hw1w (a + h) (n - h) (by omega) (by omega),
          hop (a + h) (n - h) (by omega) (by omega)]
      have hM : natOfWindow w4 (s + 2 * h + 1) (2 * h) =
          adiff (natOfWindow w4 a h) (natOfWindow w4 (a + h) (n - h)) *
            adiff (natOfWindow w4 a h) (natOfWindow w4 (a + h) (n - h)) := by
        have hda' : natOfWindow w3 s h =
            adiff (natOfWindow w2 a h) (natOfWindow w2 (a + h) (n - h)) := by
          rw [v3]
          unfold adiff
          by_cases hc : natOfWindow w2 a h < natOfWindow w2 (a + h) (n - h)
          · rw [ite_eq_left hc, ite_eq_left (hl.mpr hc)]
          · have hf : ltUnW w2 a h (a + h) (n - h) = false := by
              cases hq : ltUnW w2 a h (a + h) (n - h)
              · rfl
              · exact absurd (hl.mp hq) hc
            rw [ite_eq_right hc, hf]
            rfl
        rw [v4, hda', hw2w a h (by omega) (by omega), hw2w (a + h) (n - h) (by omega) (by omega),
          hop a h (by omega) (by omega), hop (a + h) (n - h) (by omega) (by omega)]
      obtain ⟨s5, f5, v5⟩ := karaCombine_spec w4 d a a n n s h hh (Nat.le_refl n) hhn
        (by omega) (by omega) (by omega) (by rw [s4, s3, s2, s1]; exact c3) hz0 hz2 hM
      refine ⟨by rw [s5, s4, s3, s2, s1], ?_, ?_⟩
      · intro j hj1 hj2
        rw [f5 j hj1 (by omega), hfr j hj1 hj2]
      · have e1 : 2 * n = n + n := by omega
        rw [e1, v5, hop a n (by omega) (by omega)]
    · rw [ite_eq_right c3]
      exact sqrBaseW_post w d a n s hp

/-- **Toom-3 (with Karatsuba) squaring squares** (`sqrTW_post` at the measure of its arguments). -/
theorem sqrTW_spec (t2 t3 : Nat) (w : Array UInt64) (d a n s : Nat) (hp : SqrPre w d a n s) :
    SqrPost w (sqrTW t2 t3 w d a n s) d a n s :=
  sqrTW_post t2 t3 (n + 1) w d a n s (Nat.lt_succ_self _) hp

end IxMP.Mpn
