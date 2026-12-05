import IxMP.Mpn.Sqr
import IxMP.Mpn.Proof.Karatsuba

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
    grind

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

/-! ## The diagonal -/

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
  conv => lhs; rw [addDiagW]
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
    rw [addDiagW, ite_eq_right (by omega : ¬ a < e)]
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
        rw [Nat.pow_succ, Nat.pow_succ]; grind
      rw [hpow]
      have hb : β * (2 ^ 64 * 2 ^ 64 * (2 ^ 64) ^ (2 * k)) =
          2 ^ 64 * 2 ^ 64 * (β * (2 ^ 64) ^ (2 * k)) := by grind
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
    obtain ⟨s2, f2, v2⟩ := sqrRowsW_spec (n - 1) w1 (d + 3) (a + 1) (a + n) (by omega)
      (by rw [s1]; omega) (by rw [s1]; omega) (by omega)
    generalize hw2 : sqrRowsW w1 (d + 3) (a + 1) (a + n) = w2 at s2 f2 v2 ⊢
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

end IxMP.Mpn
