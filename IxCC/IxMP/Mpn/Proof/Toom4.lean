import IxMP.Mpn.Toom4
import IxMP.Mpn.Proof.Toom3
import IxMP.Mpn.Proof.Sqr

/-!
# Toom-4 multiplies and squares (`IxMP.Mpn.Proof.Toom4`)

* `divExact5InW_spec`: when `5` divides `w[d, n)`, `5 · w'[d, n) = w[d, n)`;
* `toom4_poly_ident`, `toom4_eval_signed`, `toom4_half_ident`, `toom4_evenodd_{1,2}`:
  the 7-point polynomial identities over `Nat`;
* `mulT4W_spec`: for all thresholds `t2, t3, t4`, `mulT4W t2 t3 t4 w d a b n m s` satisfies `MulPost`
  under `MulPre`;
* `sqrT4W_spec`: for all thresholds `t2, t3, t4`, `sqrT4W t2 t3 t4 w d a n s` satisfies `SqrPost`
  under `SqrPre`.

Strictly standard three axioms (`[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Spec

set_option hygiene false in
local macro "t4omega" : tactic =>
  `(tactic| first
    | rfl
    | assumption
    | exact Nat.le_refl _
    | exact Nat.zero_le _
    | omega)

/-! ## Exact division by 5 -/

theorem inv5_mul_five : inv5 * 5 = 1 := by decide

theorem divExact5Loop_step (w : Array UInt64) (d e : Nat) (c : UInt64) (hde : d < e)
    (hd : d < w.size) :
    divExact5Loop w d e c =
      divExact5Loop (w.set d (inv5 * (w[d] - c)) hd) (d + 1) e
        (IxMP.Word.mulWideHi (inv5 * (w[d] - c)) 5 + IxMP.Word.subBorrowOut w[d] c 0) := by
  conv => lhs; rw [divExact5Loop]
  rw [ite_eq_left hde, dite_eq_left hd]

theorem divExact5_limb (x c : UInt64) (hc : c.toNat ≤ 5) :
    (inv5 * (x - c)).toNat * 5 + c.toNat =
      x.toNat + (IxMP.Word.mulWideHi (inv5 * (x - c)) 5 + IxMP.Word.subBorrowOut x c 0).toNat *
        2 ^ 64 ∧
    (IxMP.Word.mulWideHi (inv5 * (x - c)) 5 + IxMP.Word.subBorrowOut x c 0).toNat ≤ 5 := by
  generalize hq : inv5 * (x - c) = q
  have hq5 : q * 5 = x - c := by
    rw [← hq, UInt64.mul_comm inv5 (x - c), UInt64.mul_assoc, inv5_mul_five, UInt64.mul_one]
  have hlo : (q * 5).toNat = q.toNat * 5 % 2 ^ 64 := by
    rw [UInt64.toNat_mul]; all_goals rfl
  have hk : (IxMP.Word.mulWideHi q 5).toNat = q.toNat * 5 / 2 ^ 64 := by
    rw [IxMP.Word.mulWideHi_toNat]; all_goals rfl
  have hql := u64_toNat_lt q
  have hxl := u64_toNat_lt x
  have hsub : (x - c).toNat = (2 ^ 64 - c.toNat + x.toNat) % 2 ^ 64 := u64_toNat_sub x c
  have hb : (IxMP.Word.subBorrowOut x c 0).toNat = if x.toNat < c.toNat then 1 else 0 := by
    rw [IxMP.Word.subBorrowOut_toNat, carryOf_zero_word, Nat.add_zero]
  have hdm := Nat.div_add_mod (q.toNat * 5) (2 ^ 64)
  rw [hq5] at hlo
  have hk5 : q.toNat * 5 / 2 ^ 64 ≤ 4 := by omega
  have hsum : (IxMP.Word.mulWideHi q 5 + IxMP.Word.subBorrowOut x c 0).toNat =
      (IxMP.Word.mulWideHi q 5).toNat + (IxMP.Word.subBorrowOut x c 0).toNat := by
    rw [UInt64.toNat_add, hk, hb]
    apply Nat.mod_eq_of_lt
    split <;> omega
  rw [hsum, hk, hb]
  split <;> omega

theorem divExact5Loop_spec : ∀ (n : Nat) (w : Array UInt64) (d e : Nat) (c : UInt64), e = d + n →
    e ≤ w.size → c.toNat ≤ 5 →
    (divExact5Loop w d e c).size = w.size ∧
    (∀ j, j < d ∨ d + n ≤ j → limbAt (divExact5Loop w d e c) j = limbAt w j) ∧
    ∃ c' : Nat, c' ≤ 5 ∧
      5 * natOfWindow (divExact5Loop w d e c) d n + c.toNat =
        natOfWindow w d n + c' * (2 ^ 64) ^ n := by
  intro n
  induction n with
  | zero =>
    intro w d e c he _ hc
    rw [divExact5Loop, ite_eq_right (by omega : ¬ d < e)]
    refine ⟨rfl, fun _ _ => rfl, c.toNat, hc, ?_⟩
    rw [natOfWindow_zero, Nat.pow_zero]
    omega
  | succ n ih =>
    intro w d e c he hew hc
    have hd : d < w.size := by omega
    rw [divExact5Loop_step w d e c (by omega) hd]
    have hdx : limbAt w d = w[d] := limbAt_of_lt hd
    generalize hx : w[d] = x at hdx ⊢
    have hl := divExact5_limb x c hc
    generalize hqv : inv5 * (x - c) = q at hl ⊢
    generalize hcv : IxMP.Word.mulWideHi q 5 + IxMP.Word.subBorrowOut x c 0 = c1 at hl ⊢
    have hs1 : (w.set d q hd).size = w.size := Array.size_set ..
    obtain ⟨h1, h2, c', hc', h4⟩ := ih (w.set d q hd) (d + 1) e c1 (by omega)
      (by rw [hs1]; omega) hl.2
    generalize hres : divExact5Loop (w.set d q hd) (d + 1) e c1 = r at h1 h2 h4 ⊢
    refine ⟨by rw [h1, hs1], ?_, c', hc', ?_⟩
    · intro j hj
      rw [h2 j (by omega)]
      exact limbAt_set_ne w d _ hd j (by omega)
    · have hrd : limbAt r d = q := by
        rw [h2 d (by omega)]
        exact limbAt_set_self w d _ hd
      rw [natOfWindow_set_of_le_or w d _ hd (d + 1) n (by omega)] at h4
      rw [natOfWindow_succ r d n, natOfWindow_succ w d n, hrd, hdx, mul_pow_succ]
      have h5 : 2 ^ 64 * (5 * natOfWindow r (d + 1) n + c1.toNat) =
          2 ^ 64 * (natOfWindow w (d + 1) n + c' * (2 ^ 64) ^ n) := by rw [h4]
      rw [Nat.mul_add, Nat.mul_add] at h5
      have h6 := hl.1
      have e1 : 5 * (q.toNat + 2 ^ 64 * natOfWindow r (d + 1) n) =
          5 * q.toNat + 2 ^ 64 * (5 * natOfWindow r (d + 1) n) := by
        rw [Nat.mul_add, Nat.mul_left_comm]
      rw [e1]
      omega

theorem pow_base_mod_five (n : Nat) : (2 ^ 64) ^ n % 5 = 1 := by
  rw [Nat.pow_mod]
  have h : (2 : Nat) ^ 64 % 5 = 1 := by decide
  rw [h, Nat.one_pow]

/-- **`divExact5InW` divides by 5**: when `5` divides `w[d, n)`, `5 · w'[d, n) = w[d, n)`. -/
theorem divExact5InW_spec (n : Nat) (w : Array UInt64) (d e : Nat) (he : e = d + n)
    (hew : e ≤ w.size) (hdvd : natOfWindow w d n % 5 = 0) :
    (divExact5InW w d e).size = w.size ∧
    (∀ j, j < d ∨ d + n ≤ j → limbAt (divExact5InW w d e) j = limbAt w j) ∧
    5 * natOfWindow (divExact5InW w d e) d n = natOfWindow w d n := by
  obtain ⟨h1, h2, c', hc', h3⟩ := divExact5Loop_spec n w d e 0 he hew (by decide)
  refine ⟨h1, h2, ?_⟩
  unfold divExact5InW
  rw [UInt64.toNat_zero, Nat.add_zero] at h3
  have hlt := natOfWindow_lt (divExact5Loop w d e 0) d n
  have hmod : c' * (2 ^ 64) ^ n % 5 = c' % 5 := by
    rw [Nat.mul_mod, pow_base_mod_five, Nat.mul_one, Nat.mod_mod]
  have hc5 : c' % 5 = 0 := by rw [← hmod]; omega
  have hcz : c' = 0 := by
    rcases Nat.lt_or_ge c' 5 with h | h
    · omega
    · have h5B : 5 * (2 ^ 64) ^ n ≤ c' * (2 ^ 64) ^ n := Nat.mul_le_mul_right _ h
      omega
  rw [hcz, Nat.zero_mul, Nat.add_zero] at h3
  exact h3

/-! ## `zeroW` and flag helpers -/

theorem zeroW_spec : ∀ (len : Nat) (w : Array UInt64) (d : Nat), d + len ≤ w.size →
    (zeroW w d len).size = w.size ∧
    (∀ j, j < d ∨ d + len ≤ j → limbAt (zeroW w d len) j = limbAt w j) ∧
    natOfWindow (zeroW w d len) d len = 0
  | 0, w, d, _ => ⟨rfl, fun _ _ => rfl, natOfWindow_zero w d⟩
  | n + 1, w, d, hw => by
    have hd : d < w.size := by omega
    rw [zeroW, dite_eq_left hd]
    have hs : (w.set d 0 hd).size = w.size := Array.size_set ..
    obtain ⟨h1, h2, h3⟩ := zeroW_spec n (w.set d 0 hd) (d + 1) (by rw [hs]; omega)
    refine ⟨by rw [h1, hs], ?_, ?_⟩
    · intro j hj
      rw [h2 j (by omega)]
      exact limbAt_set_ne w d 0 hd j (by omega)
    · rw [natOfWindow_succ, h2 d (by omega), limbAt_set_self, h3, UInt64.toNat_zero,
        Nat.mul_zero, Nat.add_zero]

theorem setFlagW_spec (w : Array UInt64) (pos : Nat) (neg : Bool) (h : pos < w.size) :
    (setFlagW w pos neg).size = w.size ∧
    (∀ j, j ≠ pos → limbAt (setFlagW w pos neg) j = limbAt w j) ∧
    limbAt (setFlagW w pos neg) pos = (if neg then 1 else 0) := by
  unfold setFlagW
  rw [dite_eq_left h]
  exact ⟨Array.size_set .., fun j hj => limbAt_set_ne w pos _ h j hj.symm, limbAt_set_self w pos _ h⟩

theorem getFlagW_eq (w : Array UInt64) (pos : Nat) : getFlagW w pos = limbAt w pos := by
  unfold getFlagW
  by_cases h : pos < w.size
  · rw [dite_eq_left h, limbAt_of_lt h]
  · rw [dite_eq_right h, limbAt_of_le (Nat.le_of_not_lt h)]

/-! ## Toom-4 polynomial identities -/

/-- Exact 4-part polynomial expansion of `(a₀ + X a₁ + X² a₂ + X³ a₃)(b₀ + X b₁ + X² b₂ + X³ b₃)`. -/
theorem toom4_poly_ident (a0 a1 a2 a3 b0 b1 b2 b3 X : Nat) :
    (a0 + X * a1 + X * X * a2 + X * X * X * a3) *
      (b0 + X * b1 + X * X * b2 + X * X * X * b3) =
    (a0 * b0) +
      X * (a0 * b1 + a1 * b0) +
      X * X * (a0 * b2 + a1 * b1 + a2 * b0) +
      X * X * X * (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) +
      X * X * X * X * (a1 * b3 + a2 * b2 + a3 * b1) +
      X * X * X * X * X * (a2 * b3 + a3 * b2) +
      X * X * X * X * X * X * (a3 * b3) := by
  simp only [Nat.add_mul, Nat.mul_add]
  ac_nf

/-- Even/odd decomposition identities for Toom-4 at `±1` and `±2`. -/
theorem toom4_eval_signed (E0 O0 E1 O1 : Nat) :
    let p := (E0 + O0) * (E1 + O1)
    let mAbs := adiff E0 O0 * adiff E1 O1
    let same := (decide (E0 < O0) == decide (E1 < O1))
    (if same then p + mAbs else p - mAbs) = 2 * (E0 * E1 + O0 * O1) ∧
    (if same then p - mAbs else p + mAbs) = 2 * (E0 * O1 + O0 * E1) ∧
    mAbs ≤ p := by
  dsimp only
  unfold adiff
  by_cases ha : E0 < O0 <;> by_cases hb : E1 < O1
  · have hpa : O0 = E0 + (O0 - E0) := by omega
    have hpb : O1 = E1 + (O1 - E1) := by omega
    have hsame : (decide (E0 < O0) == decide (E1 < O1)) = true := by simp only [ha, hb, decide_true, beq_self_eq_true]
    rw [hsame, ite_eq_left ha, ite_eq_left hb]
    simp only [ite_true]
    generalize O0 - E0 = u at hpa
    generalize O1 - E1 = v at hpb
    subst hpa; subst hpb
    refine ⟨?_, ?_, ?_⟩ <;> (simp only [Nat.add_mul, Nat.mul_add]; omega)
  · have hpa : O0 = E0 + (O0 - E0) := by omega
    have hpb : E1 = O1 + (E1 - O1) := by omega
    have hsame : (decide (E0 < O0) == decide (E1 < O1)) = false := by simp only [ha, hb, decide_true, decide_false]; rfl
    rw [hsame, ite_eq_left ha, ite_eq_right hb]
    simp only [Bool.false_eq_true, ite_false]
    generalize O0 - E0 = u at hpa
    generalize E1 - O1 = v at hpb
    subst hpa; subst hpb
    refine ⟨?_, ?_, ?_⟩ <;> (simp only [Nat.add_mul, Nat.mul_add]; omega)
  · have hpa : E0 = O0 + (E0 - O0) := by omega
    have hpb : O1 = E1 + (O1 - E1) := by omega
    have hsame : (decide (E0 < O0) == decide (E1 < O1)) = false := by simp only [ha, hb, decide_true, decide_false]; rfl
    rw [hsame, ite_eq_right ha, ite_eq_left hb]
    simp only [Bool.false_eq_true, ite_false]
    generalize E0 - O0 = u at hpa
    generalize O1 - E1 = v at hpb
    subst hpa; subst hpb
    refine ⟨?_, ?_, ?_⟩ <;> (simp only [Nat.add_mul, Nat.mul_add]; omega)
  · have hpa : E0 = O0 + (E0 - O0) := by omega
    have hpb : E1 = O1 + (E1 - O1) := by omega
    have hsame : (decide (E0 < O0) == decide (E1 < O1)) = true := by simp only [ha, hb, decide_false, beq_self_eq_true]
    rw [hsame, ite_eq_right ha, ite_eq_right hb]
    simp only [ite_true]
    generalize E0 - O0 = u at hpa
    generalize E1 - O1 = v at hpb
    subst hpa; subst hpb
    refine ⟨?_, ?_, ?_⟩ <;> (simp only [Nat.add_mul, Nat.mul_add]; omega)

/-- Value of `½`-point (scaled by 64): `(8a₀ + 4a₁ + 2a₂ + a₃)(8b₀ + 4b₁ + 2b₂ + b₃)`. -/
theorem toom4_half_ident (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) :
    (8 * a0 + 4 * a1 + 2 * a2 + a3) * (8 * b0 + 4 * b1 + 2 * b2 + b3) =
    64 * (a0 * b0) +
      32 * (a0 * b1 + a1 * b0) +
      16 * (a0 * b2 + a1 * b1 + a2 * b0) +
      8 * (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) +
      4 * (a1 * b3 + a2 * b2 + a3 * b1) +
      2 * (a2 * b3 + a3 * b2) +
      (a3 * b3) := by
  have h := toom4_poly_ident a3 a2 a1 a0 b3 b2 b1 b0 2
  have ea : a3 + 2 * a2 + 2 * 2 * a1 + 2 * 2 * 2 * a0 = 8 * a0 + 4 * a1 + 2 * a2 + a3 := by omega
  have eb : b3 + 2 * b2 + 2 * 2 * b1 + 2 * 2 * 2 * b0 = 8 * b0 + 4 * b1 + 2 * b2 + b3 := by omega
  rw [ea, eb] at h
  rw [h]
  omega

/-- Even/odd value of `c(±1)` in terms of `c₀..c₆`. -/
theorem toom4_evenodd_1 (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) :
    (a0 + a2) * (b0 + b2) + (a1 + a3) * (b1 + b3) =
      (a0 * b0) + (a0 * b2 + a1 * b1 + a2 * b0) + (a1 * b3 + a2 * b2 + a3 * b1) + (a3 * b3) ∧
    (a0 + a2) * (b1 + b3) + (a1 + a3) * (b0 + b2) =
      (a0 * b1 + a1 * b0) + (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) + (a2 * b3 + a3 * b2) := by
  constructor <;> (simp only [Nat.add_mul, Nat.mul_add]; omega)

/-- Even/odd value of `c(±2)` in terms of `c₀..c₆`. -/
theorem toom4_evenodd_2 (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) :
    (a0 + 4 * a2) * (b0 + 4 * b2) + (2 * a1 + 8 * a3) * (2 * b1 + 8 * b3) =
      (a0 * b0) + 4 * (a0 * b2 + a1 * b1 + a2 * b0) +
        16 * (a1 * b3 + a2 * b2 + a3 * b1) + 64 * (a3 * b3) ∧
    (a0 + 4 * a2) * (2 * b1 + 8 * b3) + (2 * a1 + 8 * a3) * (b0 + 4 * b2) =
      2 * ((a0 * b1 + a1 * b0) + 4 * (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) +
        16 * (a2 * b3 + a3 * b2)) := by
  constructor
  · simp only [Nat.add_mul, Nat.mul_add]; ac_nf
  · simp only [Nat.add_mul, Nat.mul_add]; ac_nf

/-! ## Window splitting and bounds -/

/-- A four-part split of a window: `w[a, n) = x₀ + X x₁ + X² x₂ + X³ x₃` (`n = 3k + l`). -/
theorem natOfWindow_four (w : Array UInt64) (a k l : Nat) :
    natOfWindow w a (3 * k + l) =
      natOfWindow w a k +
        (2 ^ 64) ^ k * natOfWindow w (a + k) k +
        (2 ^ 64) ^ k * (2 ^ 64) ^ k * natOfWindow w (a + 2 * k) k +
        (2 ^ 64) ^ k * (2 ^ 64) ^ k * (2 ^ 64) ^ k * natOfWindow w (a + 3 * k) l := by
  have h1 := natOfWindow_add w a k (2 * k + l)
  have h2 := natOfWindow_three w (a + k) k l
  rw [show k + (2 * k + l) = 3 * k + l by omega] at h1
  rw [show a + k + k = a + 2 * k by omega, show a + k + 2 * k = a + 3 * k by omega] at h2
  rw [h1, h2, Nat.mul_add, Nat.mul_add]
  ac_nf

private theorem two_pow_64_gt_1000 : 1000 < (2 : Nat) ^ 64 := by decide

private theorem pow_k_mul_lt (k c : Nat) (hc : c < 2 ^ 64) :
    c * (2 ^ 64) ^ k < (2 ^ 64) ^ (k + 1) := by
  rw [Nat.pow_succ, Nat.mul_comm c]
  exact Nat.mul_lt_mul_of_pos_left hc (Nat.pow_pos (Nat.two_pow_pos 64))

private theorem pow_2k_mul_lt (k c : Nat) (hc : c < 2 ^ 64) :
    c * ((2 ^ 64) ^ k * (2 ^ 64) ^ k) < (2 ^ 64) ^ (2 * k + 2) := by
  have h1 : (2 ^ 64) ^ (2 * k + 2) = (2 ^ 64) ^ k * (2 ^ 64) ^ k * (2 ^ 64 * 2 ^ 64) := by
    rw [show 2 * k + 2 = (k + k) + 2 by omega, Nat.pow_add, Nat.pow_add,
      show (2 ^ 64 : Nat) ^ 2 = 2 ^ 64 * 2 ^ 64 by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]]
  rw [h1, Nat.mul_comm c]
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.lt_of_lt_of_le hc (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 64)))
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos 64)) (Nat.pow_pos (Nat.two_pow_pos 64)))

private theorem mul_lt_factor (x y X cx cy : Nat) (hx : x < cx * X) (hy : y < cy * X) :
    x * y < (cx * cy) * (X * X) := by
  have hcy : 0 < cy * X := Nat.lt_of_le_of_lt (Nat.zero_le _) hy
  calc x * y ≤ x * (cy * X) := Nat.mul_le_mul_left x (Nat.le_of_lt hy)
    _ < (cx * X) * (cy * X) := Nat.mul_lt_mul_of_pos_right hx hcy
    _ = (cx * cy) * (X * X) := by ac_rfl

private theorem mul_lt_2k_1 (x y X k : Nat) (hX : (2 ^ 64) ^ k = X) (hx : x < X) (hy : y < X) :
    x * y < (2 ^ 64) ^ (2 * k + 1) := by
  have hm := mul_lt_sq x y X hx hy
  have h1 : (2 ^ 64) ^ (2 * k + 1) = X * X * 2 ^ 64 := by
    rw [show 2 * k + 1 = k + k + 1 by omega, Nat.pow_succ, Nat.pow_add, hX]
  rw [h1]
  exact Nat.lt_of_lt_of_le hm (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 64))

/-! ## `toom4Eval` specification -/

private def evalPm1 (w : Array UInt64) (a k l ep1 em1 t1 t2 td flag1 : Nat) : Array UInt64 :=
  let K := k + 1
  let w := addW w t1 a (a + 2 * k) (a + k) 0
  let w := addW w t2 (a + k) (a + 3 * k) (a + k + l) 0
  let w := if hc : t2 + l < w.size then addCW w (t2 + l) (a + k + l) (a + 2 * k) w[t2 + l] else w
  let w := zeroW w ep1 K
  let w := addInW w ep1 t1 (t1 + K) (ep1 + K) 0
  let w := addInW w ep1 t2 (t2 + K) (ep1 + K) 0
  let neg1 := ltUnW w t1 K t2 K
  let w := absDiffW w td t1 K t2 K neg1
  let w := copyW w em1 td (td + K)
  setFlagW w flag1 neg1

private def evalPm2 (w : Array UInt64) (a k l ep2 em2 t1 t2 td flag2 : Nat) : Array UInt64 :=
  let K := k + 1
  let w := zeroW w t1 K
  let w := lshW w t1 (a + 2 * k) (a + 3 * k) 2 0
  let w := addInW w t1 a (a + k) (t1 + K) 0
  let w := zeroW w t2 K
  let w := lshW w t2 (a + 3 * k) (a + 3 * k + l) 3 0
  let w := zeroW w td K
  let w := lshW w td (a + k) (a + 2 * k) 1 0
  let w := addInW w t2 td (td + K) (t2 + K) 0
  let w := zeroW w ep2 K
  let w := addInW w ep2 t1 (t1 + K) (ep2 + K) 0
  let w := addInW w ep2 t2 (t2 + K) (ep2 + K) 0
  let neg2 := ltUnW w t1 K t2 K
  let w := absDiffW w td t1 K t2 K neg2
  let w := copyW w em2 td (td + K)
  setFlagW w flag2 neg2

private def evalHalf (w : Array UInt64) (a k l eh t1 : Nat) : Array UInt64 :=
  let K := k + 1
  let w := zeroW w eh K
  let w := lshW w eh a (a + k) 3 0
  let w := lshW w t1 (a + k) (a + 2 * k) 2 0
  let w := addInW w eh t1 (t1 + K) (eh + K) 0
  let w := lshW w t1 (a + 2 * k) (a + 3 * k) 1 0
  let w := addInW w eh t1 (t1 + K) (eh + K) 0
  addInW w eh (a + 3 * k) (a + 3 * k + l) (eh + K) 0

private theorem toom4Eval_eq_phases (w : Array UInt64) (a k l ep1 em1 ep2 em2 eh t1 t2 td flag1 flag2 : Nat) :
    toom4Eval w a k l ep1 em1 ep2 em2 eh t1 t2 td flag1 flag2 =
      evalHalf (evalPm2 (evalPm1 w a k l ep1 em1 t1 t2 td flag1) a k l ep2 em2 t1 t2 td flag2) a k l eh t1 := rfl

set_option maxHeartbeats 1500000 in
private theorem evalPm1_spec (w : Array UInt64) (a k l ep1 em1 t1 t2 td flag1 : Nat)
    (hl : l ≤ k) (hk : 1 ≤ k) (ha : a + 3 * k + l ≤ ep1) (_ha2 : a + 3 * k + l ≤ em1)
    (hs1e : ep1 + (k + 1) ≤ t1) (hs2e : em1 + (k + 1) ≤ t1)
    (hd12 : ep1 + (k + 1) ≤ em1 ∨ em1 + (k + 1) ≤ ep1)
    (ht : t1 + (k + 2) ≤ t2 ∧ t2 + (k + 2) ≤ td ∧ td + (k + 2) ≤ w.size)
    (hf1b : flag1 < w.size ∧ (flag1 < ep1 ∨ ep1 + (k + 1) ≤ flag1) ∧
      (flag1 < em1 ∨ em1 + (k + 1) ≤ flag1) ∧
      (flag1 < t1 ∨ td + (k + 2) ≤ flag1) ∧ a + 3 * k + l ≤ flag1) :
    let K := k + 1
    let x0 := natOfWindow w a k
    let x1 := natOfWindow w (a + k) k
    let x2 := natOfWindow w (a + 2 * k) k
    let x3 := natOfWindow w (a + 3 * k) l
    let r := evalPm1 w a k l ep1 em1 t1 t2 td flag1
    r.size = w.size ∧
    (∀ j, (j < ep1 ∨ ep1 + K ≤ j) → (j < em1 ∨ em1 + K ≤ j) →
      (j < t1 ∨ td + K + 1 ≤ j) → j ≠ flag1 → limbAt r j = limbAt w j) ∧
    natOfWindow r ep1 K = (x0 + x2) + (x1 + x3) ∧
    natOfWindow r em1 K = adiff (x0 + x2) (x1 + x3) ∧
    limbAt r flag1 = (if x0 + x2 < x1 + x3 then 1 else 0) := by
  unfold evalPm1
  dsimp only
  generalize hK : k + 1 = K at *
  have hB : 1000 < (2 : Nat) ^ 64 := two_pow_64_gt_1000
  have hXpos : 0 < (2 ^ 64) ^ k := Nat.pow_pos (Nat.two_pow_pos 64)
  have hX0 := natOfWindow_lt w a k
  have hX1 := natOfWindow_lt w (a + k) k
  have hX2 := natOfWindow_lt w (a + 2 * k) k
  have hX3 := natOfWindow_lt w (a + 3 * k) l
  have hlk : (2 ^ 64) ^ l ≤ (2 ^ 64) ^ k := Nat.pow_le_pow_right (Nat.two_pow_pos 64) hl
  have hBK : (2 ^ 64) ^ K = (2 ^ 64) ^ k * 2 ^ 64 := by rw [← hK, Nat.pow_succ]
  have hX3k : natOfWindow w (a + 3 * k) l < (2 ^ 64) ^ k := Nat.lt_of_lt_of_le hX3 hlk
  have h20 : 20 * (2 ^ 64) ^ k < (2 ^ 64) ^ K := by
    rw [hBK]; have := Nat.mul_lt_mul_of_pos_left (show 20 < 2 ^ 64 by omega) hXpos; omega
  generalize hV0 : natOfWindow w a k = x0 at hX0 ⊢
  generalize hV1 : natOfWindow w (a + k) k = x1 at hX1 ⊢
  generalize hV2 : natOfWindow w (a + 2 * k) k = x2 at hX2 ⊢
  generalize hV3 : natOfWindow w (a + 3 * k) l = x3 at hX3 hX3k ⊢
  obtain ⟨s1, f1, _, v1⟩ := addW_spec k w t1 a (a + 2 * k) (a + k) 0 rfl (by decide)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  generalize addW w t1 a (a + 2 * k) (a + k) 0 = w1 at s1 f1 v1 ⊢
  rw [UInt64.toNat_zero, Nat.add_zero, Nat.mul_comm, ← natOfWindow_succ_high, hK, hV0, hV2] at v1
  obtain ⟨s2, f2, c2, v2⟩ := addW_spec l w1 t2 (a + k) (a + 3 * k) (a + k + l) 0 rfl (by decide)
    (by rw [s1]; omega) (by rw [s1]; omega) (by rw [s1]; omega) (by omega) (by omega)
  generalize addW w1 t2 (a + k) (a + 3 * k) (a + k + l) 0 = w2 at s2 f2 c2 v2 ⊢
  rw [s1] at s2
  have h2a : natOfWindow w1 (a + k) l = natOfWindow w (a + k) l :=
    natOfWindow_eq_of_agree (fun j _ _ => f1 j (by omega))
  have h2b : natOfWindow w1 (a + 3 * k) l = x3 := by
    rw [← hV3]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by omega))
  rw [h2a, h2b, UInt64.toNat_zero, Nat.add_zero] at v2
  have hcw : t2 + l < w2.size := by rw [s2]; omega
  have hc2v : limbAt w2 (t2 + l) = w2[t2 + l] := limbAt_of_lt hcw
  have h3a : natOfWindow w2 (a + k + l) (k - l) = natOfWindow w (a + k + l) (k - l) :=
    natOfWindow_eq_of_agree (fun j _ _ => by rw [f2 j (by omega), f1 j (by omega)])
  obtain ⟨s3, f3, _, v3⟩ := addCW_spec (k - l) w2 (t2 + l) (a + k + l) (a + 2 * k) w2[t2 + l]
    (by omega) (by rw [← hc2v]; exact c2) (by rw [s2]; omega) (by rw [s2]; omega) (by omega)
  have hstep3 : (if hc : t2 + l < w2.size then addCW w2 (t2 + l) (a + k + l) (a + 2 * k) w2[t2 + l]
      else w2) = addCW w2 (t2 + l) (a + k + l) (a + 2 * k) w2[t2 + l] := dite_eq_left hcw
  rw [hstep3]
  generalize addCW w2 (t2 + l) (a + k + l) (a + 2 * k) w2[t2 + l] = w3 at s3 f3 v3 ⊢
  rw [s2] at s3
  rw [h3a, ← hc2v, show t2 + l + (k - l) = t2 + k by omega] at v3
  have hw3_t2 : natOfWindow w3 t2 K = x1 + x3 := by
    have hlo : natOfWindow w3 t2 l = natOfWindow w2 t2 l :=
      natOfWindow_eq_of_agree (fun j _ _ => f3 j (by omega))
    have hsK := natOfWindow_add w3 t2 l (k - l + 1)
    have hsh := natOfWindow_succ_high w3 (t2 + l) (k - l)
    have hax := natOfWindow_add w (a + k) l (k - l)
    rw [show l + (k - l) = k by omega, hV1] at hax
    rw [show l + (k - l + 1) = K by omega, hlo] at hsK
    rw [show t2 + l + (k - l) = t2 + k by omega] at hsh
    rw [Nat.mul_comm ((2 ^ 64) ^ (k - l))] at hsh
    rw [hsK, hsh, v3, Nat.mul_add, Nat.mul_comm ((2 ^ 64) ^ l) ((limbAt w2 (t2 + l)).toNat)]
    omega
  have hw3_t1 : natOfWindow w3 t1 K = x0 + x2 := by
    rw [← v1]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f3 j (by omega), f2 j (by omega)])
  have hw3_fr : ∀ j, j < t1 ∨ td ≤ j → limbAt w3 j = limbAt w j := fun j hj => by
    rw [f3 j (by omega), f2 j (by omega), f1 j (by omega)]
  obtain ⟨s4, f4, z4⟩ := zeroW_spec K w3 ep1 (by rw [s3]; omega)
  generalize zeroW w3 ep1 K = w4 at s4 f4 z4 ⊢
  rw [s3] at s4
  have h4t1 : natOfWindow w4 t1 K = x0 + x2 := by
    rw [← hw3_t1]; exact natOfWindow_eq_of_agree (fun j _ _ => f4 j (by omega))
  obtain ⟨s5, f5, v5⟩ := addInW_exact K w4 ep1 t1 (t1 + K) (ep1 + K) K rfl rfl (Nat.le_refl _)
    (by rw [s4]; omega) (by rw [s4]; omega) (by omega) (by rw [z4, h4t1]; omega)
  generalize addInW w4 ep1 t1 (t1 + K) (ep1 + K) 0 = w5 at s5 f5 v5 ⊢
  rw [s4] at s5; rw [z4, h4t1, Nat.zero_add] at v5
  have h5t2 : natOfWindow w5 t2 K = x1 + x3 := by
    rw [← hw3_t2]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f5 j (by omega), f4 j (by omega)])
  obtain ⟨s6, f6, v6⟩ := addInW_exact K w5 ep1 t2 (t2 + K) (ep1 + K) K rfl rfl (Nat.le_refl _)
    (by rw [s5]; omega) (by rw [s5]; omega) (by omega) (by rw [v5, h5t2]; omega)
  generalize addInW w5 ep1 t2 (t2 + K) (ep1 + K) 0 = w6 at s6 f6 v6 ⊢
  rw [s5] at s6; rw [v5, h5t2] at v6
  have h6t1 : natOfWindow w6 t1 K = x0 + x2 := by
    rw [← h4t1]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f6 j (by omega), f5 j (by omega)])
  have h6t2 : natOfWindow w6 t2 K = x1 + x3 := by
    rw [← h5t2]; exact natOfWindow_eq_of_agree (fun j _ _ => f6 j (by omega))
  have hlt1 := ltUnW_iff w6 t1 K t2 K (Nat.le_refl _) (by rw [s6]; omega) (by rw [s6]; omega)
  generalize hneg1 : ltUnW w6 t1 K t2 K = neg1 at hlt1 ⊢
  rw [h6t1, h6t2] at hlt1
  obtain ⟨s7, f7, v7⟩ := absDiffW_spec w6 td t1 K t2 K neg1 (Nat.le_refl _)
    (by rw [s6]; omega) (by omega) (by omega) (by rw [h6t1, h6t2]; exact hlt1)
  generalize absDiffW w6 td t1 K t2 K neg1 = w7 at s7 f7 v7 ⊢
  rw [s6] at s7; rw [h6t1, h6t2] at v7
  have h7adiff : natOfWindow w7 td K = adiff (x0 + x2) (x1 + x3) := by
    rw [v7]; unfold adiff
    by_cases h : x0 + x2 < x1 + x3
    · rw [ite_eq_left (hlt1.mpr h), ite_eq_left h]
    · cases hq : neg1 with
      | false => rw [ite_eq_right h]; rfl
      | true => exact absurd (hlt1.mp hq) h
  obtain ⟨s8, f8, v8⟩ := copyW_spec K w7 em1 td (td + K) rfl (by rw [s7]; omega)
    (by rw [s7]; omega) (by omega)
  generalize copyW w7 em1 td (td + K) = w8 at s8 f8 v8 ⊢
  rw [s7] at s8; rw [h7adiff] at v8
  obtain ⟨s9, f9, v9⟩ := setFlagW_spec w8 flag1 neg1 (by rw [s8]; omega)
  generalize setFlagW w8 flag1 neg1 = w9 at s9 f9 v9 ⊢
  rw [s8] at s9
  have hfl1_eq : (if neg1 then (1 : UInt64) else 0) = if x0 + x2 < x1 + x3 then 1 else 0 := by
    by_cases h : x0 + x2 < x1 + x3
    · rw [ite_eq_left (hlt1.mpr h), ite_eq_left h]
    · cases hq : neg1 with
      | false => rw [ite_eq_right h]; rfl
      | true => exact absurd (hlt1.mp hq) h
  rw [hfl1_eq] at v9
  refine ⟨s9, ?_, ?_, ?_, v9⟩
  · intro j j1 j2 j3 hne1
    have htd : j < td ∨ td + K < j := by
      rcases j3 with h | h1
      · omega
      · right; omega
    have jt1 : j < t1 ∨ td ≤ j := by
      rcases j3 with h | h1
      · left; exact h
      · right; omega
    rw [f9 j hne1, f8 j j2, f7 j htd, f6 j j1, f5 j j1, f4 j j1, hw3_fr j jt1]
  · rw [← v6]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f9 j (by omega), f8 j (by omega), f7 j (by omega)])
  · rw [← v8]; exact natOfWindow_eq_of_agree (fun j _ _ => f9 j (by omega))

set_option maxHeartbeats 1500000 in
private theorem evalPm2_spec (w : Array UInt64) (a k l ep2 em2 t1 t2 td flag2 : Nat)
    (hl : l ≤ k) (hk : 1 ≤ k) (ha : a + 3 * k + l ≤ ep2) (_ha2 : a + 3 * k + l ≤ em2)
    (hs3e : ep2 + (k + 1) ≤ t1) (hs4e : em2 + (k + 1) ≤ t1)
    (hd34 : ep2 + (k + 1) ≤ em2 ∨ em2 + (k + 1) ≤ ep2)
    (ht : t1 + (k + 2) ≤ t2 ∧ t2 + (k + 2) ≤ td ∧ td + (k + 2) ≤ w.size)
    (hf2b : flag2 < w.size ∧ (flag2 < ep2 ∨ ep2 + (k + 1) ≤ flag2) ∧
      (flag2 < em2 ∨ em2 + (k + 1) ≤ flag2) ∧
      (flag2 < t1 ∨ td + (k + 2) ≤ flag2) ∧ a + 3 * k + l ≤ flag2) :
    let K := k + 1
    let x0 := natOfWindow w a k
    let x1 := natOfWindow w (a + k) k
    let x2 := natOfWindow w (a + 2 * k) k
    let x3 := natOfWindow w (a + 3 * k) l
    let r := evalPm2 w a k l ep2 em2 t1 t2 td flag2
    r.size = w.size ∧
    (∀ j, (j < ep2 ∨ ep2 + K ≤ j) → (j < em2 ∨ em2 + K ≤ j) →
      (j < t1 ∨ td + K + 1 ≤ j) → j ≠ flag2 → limbAt r j = limbAt w j) ∧
    natOfWindow r ep2 K = (x0 + 4 * x2) + (2 * x1 + 8 * x3) ∧
    natOfWindow r em2 K = adiff (x0 + 4 * x2) (2 * x1 + 8 * x3) ∧
    limbAt r flag2 = (if x0 + 4 * x2 < 2 * x1 + 8 * x3 then 1 else 0) := by
  unfold evalPm2
  dsimp only
  generalize hK : k + 1 = K at *
  have hB : 1000 < (2 : Nat) ^ 64 := two_pow_64_gt_1000
  have hXpos : 0 < (2 ^ 64) ^ k := Nat.pow_pos (Nat.two_pow_pos 64)
  have hX0 := natOfWindow_lt w a k
  have hX1 := natOfWindow_lt w (a + k) k
  have hX2 := natOfWindow_lt w (a + 2 * k) k
  have hX3 := natOfWindow_lt w (a + 3 * k) l
  have hlk : (2 ^ 64) ^ l ≤ (2 ^ 64) ^ k := Nat.pow_le_pow_right (Nat.two_pow_pos 64) hl
  have hBK : (2 ^ 64) ^ K = (2 ^ 64) ^ k * 2 ^ 64 := by rw [← hK, Nat.pow_succ]
  have hX3k : natOfWindow w (a + 3 * k) l < (2 ^ 64) ^ k := Nat.lt_of_lt_of_le hX3 hlk
  have h20 : 20 * (2 ^ 64) ^ k < (2 ^ 64) ^ K := by
    rw [hBK]; have := Nat.mul_lt_mul_of_pos_left (show 20 < 2 ^ 64 by omega) hXpos; omega
  generalize hV0 : natOfWindow w a k = x0 at hX0 ⊢
  generalize hV1 : natOfWindow w (a + k) k = x1 at hX1 ⊢
  generalize hV2 : natOfWindow w (a + 2 * k) k = x2 at hX2 ⊢
  generalize hV3 : natOfWindow w (a + 3 * k) l = x3 at hX3 hX3k ⊢
  obtain ⟨s10, f10, z10⟩ := zeroW_spec K w t1 (by omega)
  generalize zeroW w t1 K = w10 at s10 f10 z10 ⊢
  have h10a2 : natOfWindow w10 (a + 2 * k) k = x2 := by
    rw [← hV2]; exact natOfWindow_eq_of_agree (fun j _ _ => f10 j (by omega))
  obtain ⟨s11, f11, v11⟩ := lshW_spec k w10 t1 (a + 2 * k) (a + 3 * k) 2 0 (by omega)
    (by decide) (by decide) (by rw [s10]; omega) (by rw [s10]; omega) (by omega)
  generalize lshW w10 t1 (a + 2 * k) (a + 3 * k) 2 0 = w11 at s11 f11 v11 ⊢
  rw [s10] at s11; rw [hK, h10a2, UInt64.toNat_zero, Nat.add_zero] at v11
  change natOfWindow w11 t1 K = x2 * 4 at v11
  have h11a0 : natOfWindow w11 a k = x0 := by
    rw [← hV0]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f11 j (by omega), f10 j (by omega)])
  obtain ⟨s12, f12, v12⟩ := addInW_exact k w11 t1 a (a + k) (t1 + K) K rfl rfl (by omega)
    (by rw [s11]; omega) (by rw [s11]; omega) (by omega) (by rw [v11, h11a0]; omega)
  generalize addInW w11 t1 a (a + k) (t1 + K) 0 = w12 at s12 f12 v12 ⊢
  rw [s11] at s12; rw [v11, h11a0] at v12
  obtain ⟨s13, f13, z13⟩ := zeroW_spec K w12 t2 (by rw [s12]; omega)
  generalize zeroW w12 t2 K = w13 at s13 f13 z13 ⊢
  rw [s12] at s13
  have h13_fr : ∀ j, j < t1 → limbAt w13 j = limbAt w j := fun j hj => by
    rw [f13 j (by omega), f12 j (by omega), f11 j (by omega), f10 j (by omega)]
  have h13a3 : natOfWindow w13 (a + 3 * k) l = x3 := by
    rw [← hV3]; exact natOfWindow_eq_of_agree (fun j _ _ => h13_fr j (by omega))
  obtain ⟨s14, f14, v14⟩ := lshW_spec l w13 t2 (a + 3 * k) (a + 3 * k + l) 3 0 rfl
    (by decide) (by decide) (by rw [s13]; omega) (by rw [s13]; omega) (by omega)
  generalize lshW w13 t2 (a + 3 * k) (a + 3 * k + l) 3 0 = w14 at s14 f14 v14 ⊢
  rw [s13] at s14; rw [h13a3, UInt64.toNat_zero, Nat.add_zero] at v14
  change natOfWindow w14 t2 (l + 1) = x3 * 8 at v14
  have h14t2 : natOfWindow w14 t2 K = 8 * x3 := by
    have hsp := natOfWindow_add w14 t2 (l + 1) (k - l)
    rw [show l + 1 + (k - l) = K by omega] at hsp
    have hz : natOfWindow w14 (t2 + (l + 1)) (k - l) = 0 := by
      have h0 := natOfWindow_add w13 t2 (l + 1) (k - l)
      rw [show l + 1 + (k - l) = K by omega, z13] at h0
      have hze : natOfWindow w13 (t2 + (l + 1)) (k - l) = 0 := by
        rcases Nat.eq_zero_or_pos (natOfWindow w13 (t2 + (l + 1)) (k - l)) with h | h
        · exact h
        · have := Nat.le_mul_of_pos_right ((2 ^ 64) ^ (l + 1)) h; omega
      rw [← hze]; exact natOfWindow_eq_of_agree (fun j _ _ => f14 j (by omega))
    rw [hsp, v14, hz, Nat.mul_zero, Nat.add_zero]; omega
  obtain ⟨s15, f15, z15⟩ := zeroW_spec K w14 td (by rw [s14]; omega)
  generalize zeroW w14 td K = w15 at s15 f15 z15 ⊢
  rw [s14] at s15
  have h15a1 : natOfWindow w15 (a + k) k = x1 := by
    rw [← hV1]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f15 j (by omega), f14 j (by omega), h13_fr j (by omega)])
  obtain ⟨s16, f16, v16⟩ := lshW_spec k w15 td (a + k) (a + 2 * k) 1 0 (by omega)
    (by decide) (by decide) (by rw [s15]; omega) (by rw [s15]; omega) (by omega)
  generalize lshW w15 td (a + k) (a + 2 * k) 1 0 = w16 at s16 f16 v16 ⊢
  rw [s15] at s16; rw [hK, h15a1, UInt64.toNat_zero, Nat.add_zero] at v16
  change natOfWindow w16 td K = x1 * 2 at v16
  have h16t2 : natOfWindow w16 t2 K = 8 * x3 := by
    rw [← h14t2]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f16 j (by omega), f15 j (by omega)])
  obtain ⟨s17, f17, v17⟩ := addInW_exact K w16 t2 td (td + K) (t2 + K) K rfl rfl (Nat.le_refl _)
    (by rw [s16]; omega) (by rw [s16]; omega) (by omega) (by rw [h16t2, v16]; omega)
  generalize addInW w16 t2 td (td + K) (t2 + K) 0 = w17 at s17 f17 v17 ⊢
  rw [s16] at s17; rw [h16t2, v16] at v17
  obtain ⟨s18, f18, z18⟩ := zeroW_spec K w17 ep2 (by rw [s17]; omega)
  generalize zeroW w17 ep2 K = w18 at s18 f18 z18 ⊢
  rw [s17] at s18
  have h18t1 : natOfWindow w18 t1 K = x0 + 4 * x2 := by
    have : natOfWindow w18 t1 K = natOfWindow w12 t1 K :=
      natOfWindow_eq_of_agree (fun j _ _ => by
        rw [f18 j (by omega), f17 j (by omega), f16 j (by omega), f15 j (by omega),
          f14 j (by omega), f13 j (by omega)])
    rw [this, v12]; omega
  obtain ⟨s19, f19, v19⟩ := addInW_exact K w18 ep2 t1 (t1 + K) (ep2 + K) K rfl rfl (Nat.le_refl _)
    (by rw [s18]; omega) (by rw [s18]; omega) (by omega) (by rw [z18, h18t1]; omega)
  generalize addInW w18 ep2 t1 (t1 + K) (ep2 + K) 0 = w19 at s19 f19 v19 ⊢
  rw [s18] at s19; rw [z18, h18t1, Nat.zero_add] at v19
  have h19t2 : natOfWindow w19 t2 K = 2 * x1 + 8 * x3 := by
    have : natOfWindow w19 t2 K = natOfWindow w17 t2 K :=
      natOfWindow_eq_of_agree (fun j _ _ => by rw [f19 j (by omega), f18 j (by omega)])
    rw [this, v17]; omega
  obtain ⟨s20, f20, v20⟩ := addInW_exact K w19 ep2 t2 (t2 + K) (ep2 + K) K rfl rfl (Nat.le_refl _)
    (by rw [s19]; omega) (by rw [s19]; omega) (by omega) (by rw [v19, h19t2]; omega)
  generalize addInW w19 ep2 t2 (t2 + K) (ep2 + K) 0 = w20 at s20 f20 v20 ⊢
  rw [s19] at s20; rw [v19, h19t2] at v20
  have h20t1 : natOfWindow w20 t1 K = x0 + 4 * x2 := by
    rw [← h18t1]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f20 j (by omega), f19 j (by omega)])
  have h20t2 : natOfWindow w20 t2 K = 2 * x1 + 8 * x3 := by
    rw [← h19t2]; exact natOfWindow_eq_of_agree (fun j _ _ => f20 j (by omega))
  have hlt2 := ltUnW_iff w20 t1 K t2 K (Nat.le_refl _) (by rw [s20]; omega) (by rw [s20]; omega)
  generalize hneg2 : ltUnW w20 t1 K t2 K = neg2 at hlt2 ⊢
  rw [h20t1, h20t2] at hlt2
  obtain ⟨s21, f21, v21⟩ := absDiffW_spec w20 td t1 K t2 K neg2 (Nat.le_refl _)
    (by rw [s20]; omega) (by omega) (by omega) (by rw [h20t1, h20t2]; exact hlt2)
  generalize absDiffW w20 td t1 K t2 K neg2 = w21 at s21 f21 v21 ⊢
  rw [s20] at s21; rw [h20t1, h20t2] at v21
  have h21adiff : natOfWindow w21 td K = adiff (x0 + 4 * x2) (2 * x1 + 8 * x3) := by
    rw [v21]; unfold adiff
    by_cases h : x0 + 4 * x2 < 2 * x1 + 8 * x3
    · rw [ite_eq_left (hlt2.mpr h), ite_eq_left h]
    · cases hq : neg2 with
      | false => rw [ite_eq_right h]; rfl
      | true => exact absurd (hlt2.mp hq) h
  obtain ⟨s22, f22, v22⟩ := copyW_spec K w21 em2 td (td + K) rfl (by rw [s21]; omega)
    (by rw [s21]; omega) (by omega)
  generalize copyW w21 em2 td (td + K) = w22 at s22 f22 v22 ⊢
  rw [s21] at s22; rw [h21adiff] at v22
  obtain ⟨s23, f23, v23⟩ := setFlagW_spec w22 flag2 neg2 (by rw [s22]; omega)
  generalize setFlagW w22 flag2 neg2 = w23 at s23 f23 v23 ⊢
  rw [s22] at s23
  have hfl2_eq : (if neg2 then (1 : UInt64) else 0) = if x0 + 4 * x2 < 2 * x1 + 8 * x3 then 1 else 0 := by
    by_cases h : x0 + 4 * x2 < 2 * x1 + 8 * x3
    · rw [ite_eq_left (hlt2.mpr h), ite_eq_left h]
    · cases hq : neg2 with
      | false => rw [ite_eq_right h]; rfl
      | true => exact absurd (hlt2.mp hq) h
  rw [hfl2_eq] at v23
  refine ⟨s23, ?_, ?_, ?_, v23⟩
  · intro j j3 j4 jt1 hne2
    rw [f23 j hne2, f22 j j4, f21 j (by omega), f20 j j3, f19 j j3, f18 j j3,
      f17 j (by omega), f16 j (by omega), f15 j (by omega), f14 j (by omega),
      f13 j (by omega), f12 j (by omega), f11 j (by omega), f10 j (by omega)]
  · rw [← v20]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f23 j (by omega), f22 j (by omega), f21 j (by omega)])
  · rw [← v22]; exact natOfWindow_eq_of_agree (fun j _ _ => f23 j (by omega))

set_option maxHeartbeats 1500000 in
private theorem evalHalf_spec (w : Array UInt64) (a k l eh t1 : Nat)
    (hl : l ≤ k) (hk : 1 ≤ k) (ha : a + 3 * k + l ≤ eh)
    (hs5e : eh + (k + 1) ≤ t1) (ht : t1 + (k + 1) ≤ w.size) :
    let K := k + 1
    let x0 := natOfWindow w a k
    let x1 := natOfWindow w (a + k) k
    let x2 := natOfWindow w (a + 2 * k) k
    let x3 := natOfWindow w (a + 3 * k) l
    let r := evalHalf w a k l eh t1
    r.size = w.size ∧
    (∀ j, (j < eh ∨ eh + K ≤ j) → (j < t1 ∨ t1 + K ≤ j) → limbAt r j = limbAt w j) ∧
    natOfWindow r eh K = 8 * x0 + 4 * x1 + 2 * x2 + x3 := by
  unfold evalHalf
  dsimp only
  generalize hK : k + 1 = K at *
  have hB : 1000 < (2 : Nat) ^ 64 := two_pow_64_gt_1000
  have hXpos : 0 < (2 ^ 64) ^ k := Nat.pow_pos (Nat.two_pow_pos 64)
  have hX0 := natOfWindow_lt w a k
  have hX1 := natOfWindow_lt w (a + k) k
  have hX2 := natOfWindow_lt w (a + 2 * k) k
  have hX3 := natOfWindow_lt w (a + 3 * k) l
  have hlk : (2 ^ 64) ^ l ≤ (2 ^ 64) ^ k := Nat.pow_le_pow_right (Nat.two_pow_pos 64) hl
  have hBK : (2 ^ 64) ^ K = (2 ^ 64) ^ k * 2 ^ 64 := by rw [← hK, Nat.pow_succ]
  have hX3k : natOfWindow w (a + 3 * k) l < (2 ^ 64) ^ k := Nat.lt_of_lt_of_le hX3 hlk
  have h20 : 20 * (2 ^ 64) ^ k < (2 ^ 64) ^ K := by
    rw [hBK]; have := Nat.mul_lt_mul_of_pos_left (show 20 < 2 ^ 64 by omega) hXpos; omega
  generalize hV0 : natOfWindow w a k = x0 at hX0 ⊢
  generalize hV1 : natOfWindow w (a + k) k = x1 at hX1 ⊢
  generalize hV2 : natOfWindow w (a + 2 * k) k = x2 at hX2 ⊢
  generalize hV3 : natOfWindow w (a + 3 * k) l = x3 at hX3 hX3k ⊢
  obtain ⟨s24, f24, z24⟩ := zeroW_spec K w eh (by omega)
  generalize zeroW w eh K = w24 at s24 f24 z24 ⊢
  have h24a0 : natOfWindow w24 a k = x0 := by
    rw [← hV0]; exact natOfWindow_eq_of_agree (fun j _ _ => f24 j (by omega))
  obtain ⟨s25, f25, v25⟩ := lshW_spec k w24 eh a (a + k) 3 0 rfl (by decide) (by decide)
    (by rw [s24]; omega) (by rw [s24]; omega) (by omega)
  generalize lshW w24 eh a (a + k) 3 0 = w25 at s25 f25 v25 ⊢
  rw [s24] at s25; rw [hK, h24a0, UInt64.toNat_zero, Nat.add_zero] at v25
  change natOfWindow w25 eh K = x0 * 8 at v25
  have h25a1 : natOfWindow w25 (a + k) k = x1 := by
    rw [← hV1]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f25 j (by omega), f24 j (by omega)])
  obtain ⟨s26, f26, v26⟩ := lshW_spec k w25 t1 (a + k) (a + 2 * k) 2 0 (by omega) (by decide)
    (by decide) (by rw [s25]; omega) (by rw [s25]; omega) (by omega)
  generalize lshW w25 t1 (a + k) (a + 2 * k) 2 0 = w26 at s26 f26 v26 ⊢
  rw [s25] at s26; rw [hK, h25a1, UInt64.toNat_zero, Nat.add_zero] at v26
  change natOfWindow w26 t1 K = x1 * 4 at v26
  have h26eh : natOfWindow w26 eh K = x0 * 8 := by
    rw [← v25]; exact natOfWindow_eq_of_agree (fun j _ _ => f26 j (by omega))
  obtain ⟨s27, f27, v27⟩ := addInW_exact K w26 eh t1 (t1 + K) (eh + K) K rfl rfl (Nat.le_refl _)
    (by rw [s26]; omega) (by rw [s26]; omega) (by omega) (by rw [h26eh, v26]; omega)
  generalize addInW w26 eh t1 (t1 + K) (eh + K) 0 = w27 at s27 f27 v27 ⊢
  rw [s26] at s27; rw [h26eh, v26] at v27
  have h27a2 : natOfWindow w27 (a + 2 * k) k = x2 := by
    rw [← hV2]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f27 j (by omega), f26 j (by omega), f25 j (by omega), f24 j (by omega)])
  obtain ⟨s28, f28, v28⟩ := lshW_spec k w27 t1 (a + 2 * k) (a + 3 * k) 1 0 (by omega) (by decide)
    (by decide) (by rw [s27]; omega) (by rw [s27]; omega) (by omega)
  generalize lshW w27 t1 (a + 2 * k) (a + 3 * k) 1 0 = w28 at s28 f28 v28 ⊢
  rw [s27] at s28; rw [hK, h27a2, UInt64.toNat_zero, Nat.add_zero] at v28
  change natOfWindow w28 t1 K = x2 * 2 at v28
  have h28eh : natOfWindow w28 eh K = x0 * 8 + x1 * 4 := by
    rw [← v27]; exact natOfWindow_eq_of_agree (fun j _ _ => f28 j (by omega))
  obtain ⟨s29, f29, v29⟩ := addInW_exact K w28 eh t1 (t1 + K) (eh + K) K rfl rfl (Nat.le_refl _)
    (by rw [s28]; omega) (by rw [s28]; omega) (by omega) (by rw [h28eh, v28]; omega)
  generalize addInW w28 eh t1 (t1 + K) (eh + K) 0 = w29 at s29 f29 v29 ⊢
  rw [s28] at s29; rw [h28eh, v28] at v29
  have h29a3 : natOfWindow w29 (a + 3 * k) l = x3 := by
    rw [← hV3]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f29 j (by omega), f28 j (by omega), f27 j (by omega), f26 j (by omega),
        f25 j (by omega), f24 j (by omega)])
  obtain ⟨s30, f30, v30⟩ := addInW_exact l w29 eh (a + 3 * k) (a + 3 * k + l) (eh + K) K rfl rfl
    (by omega) (by rw [s29]; omega) (by rw [s29]; omega) (by omega) (by rw [v29, h29a3]; omega)
  generalize addInW w29 eh (a + 3 * k) (a + 3 * k + l) (eh + K) 0 = r at s30 f30 v30 ⊢
  rw [s29] at s30; rw [v29, h29a3] at v30
  refine ⟨s30, ?_, by rw [v30]; omega⟩
  intro j j5 jt1
  rw [f30 j j5, f29 j j5, f28 j (by omega), f27 j j5, f26 j (by omega), f25 j (by omega), f24 j j5]

/-- **`toom4Eval` evaluates one operand at `{+1, -1, +2, -2, ½}`** (scaled by 8 at `½`). -/
theorem toom4Eval_spec (w : Array UInt64) (a k l ep1 em1 ep2 em2 eh t1 t2 td flag1 flag2 : Nat)
    (hl : l ≤ k) (hk : 1 ≤ k)
    (ha : a + 3 * k + l ≤ ep1)
    (hs1e : ep1 + (k + 1) ≤ t1) (hs2e : em1 + (k + 1) ≤ t1) (hs3e : ep2 + (k + 1) ≤ t1)
    (hs4e : em2 + (k + 1) ≤ t1) (hs5e : eh + (k + 1) ≤ t1)
    (hpa : a + 3 * k + l ≤ em1 ∧ a + 3 * k + l ≤ ep2 ∧ a + 3 * k + l ≤ em2 ∧ a + 3 * k + l ≤ eh)
    (hd12 : ep1 + (k + 1) ≤ em1 ∨ em1 + (k + 1) ≤ ep1)
    (hd13 : ep1 + (k + 1) ≤ ep2 ∨ ep2 + (k + 1) ≤ ep1)
    (hd14 : ep1 + (k + 1) ≤ em2 ∨ em2 + (k + 1) ≤ ep1)
    (hd15 : ep1 + (k + 1) ≤ eh ∨ eh + (k + 1) ≤ ep1)
    (hd23 : em1 + (k + 1) ≤ ep2 ∨ ep2 + (k + 1) ≤ em1)
    (hd24 : em1 + (k + 1) ≤ em2 ∨ em2 + (k + 1) ≤ em1)
    (hd25 : em1 + (k + 1) ≤ eh ∨ eh + (k + 1) ≤ em1)
    (hd34 : ep2 + (k + 1) ≤ em2 ∨ em2 + (k + 1) ≤ ep2)
    (hd35 : ep2 + (k + 1) ≤ eh ∨ eh + (k + 1) ≤ ep2)
    (hd45 : em2 + (k + 1) ≤ eh ∨ eh + (k + 1) ≤ em2)
    (ht : t1 + (k + 2) ≤ t2 ∧ t2 + (k + 2) ≤ td ∧ td + (k + 2) ≤ w.size)
    (hf1b : flag1 < w.size ∧ (flag1 < ep1 ∨ ep1 + (k + 1) ≤ flag1) ∧
      (flag1 < em1 ∨ em1 + (k + 1) ≤ flag1) ∧ (flag1 < ep2 ∨ ep2 + (k + 1) ≤ flag1) ∧
      (flag1 < em2 ∨ em2 + (k + 1) ≤ flag1) ∧ (flag1 < eh ∨ eh + (k + 1) ≤ flag1) ∧
      (flag1 < t1 ∨ td + (k + 2) ≤ flag1) ∧ a + 3 * k + l ≤ flag1)
    (hf2b : flag2 < w.size ∧ (flag2 < ep1 ∨ ep1 + (k + 1) ≤ flag2) ∧
      (flag2 < em1 ∨ em1 + (k + 1) ≤ flag2) ∧ (flag2 < ep2 ∨ ep2 + (k + 1) ≤ flag2) ∧
      (flag2 < em2 ∨ em2 + (k + 1) ≤ flag2) ∧ (flag2 < eh ∨ eh + (k + 1) ≤ flag2) ∧
      (flag2 < t1 ∨ td + (k + 2) ≤ flag2) ∧ a + 3 * k + l ≤ flag2)
    (hfne : flag1 ≠ flag2) :
    let K := k + 1
    let x0 := natOfWindow w a k
    let x1 := natOfWindow w (a + k) k
    let x2 := natOfWindow w (a + 2 * k) k
    let x3 := natOfWindow w (a + 3 * k) l
    let r := toom4Eval w a k l ep1 em1 ep2 em2 eh t1 t2 td flag1 flag2
    r.size = w.size ∧
    (∀ j, (j < ep1 ∨ ep1 + K ≤ j) → (j < em1 ∨ em1 + K ≤ j) →
      (j < ep2 ∨ ep2 + K ≤ j) → (j < em2 ∨ em2 + K ≤ j) →
      (j < eh ∨ eh + K ≤ j) → (j < t1 ∨ td + K + 1 ≤ j) →
      j ≠ flag1 → j ≠ flag2 →
      limbAt r j = limbAt w j) ∧
    natOfWindow r ep1 K = (x0 + x2) + (x1 + x3) ∧
    natOfWindow r em1 K = adiff (x0 + x2) (x1 + x3) ∧
    limbAt r flag1 = (if x0 + x2 < x1 + x3 then 1 else 0) ∧
    natOfWindow r ep2 K = (x0 + 4 * x2) + (2 * x1 + 8 * x3) ∧
    natOfWindow r em2 K = adiff (x0 + 4 * x2) (2 * x1 + 8 * x3) ∧
    limbAt r flag2 = (if x0 + 4 * x2 < 2 * x1 + 8 * x3 then 1 else 0) ∧
    natOfWindow r eh K = 8 * x0 + 4 * x1 + 2 * x2 + x3 := by
  dsimp only
  rw [toom4Eval_eq_phases]
  obtain ⟨s1, f1, vp1, vm1, vf1⟩ := evalPm1_spec w a k l ep1 em1 t1 t2 td flag1 hl hk ha hpa.1
    hs1e hs2e hd12 ht ⟨hf1b.1, hf1b.2.1, hf1b.2.2.1, hf1b.2.2.2.2.2.2.1, hf1b.2.2.2.2.2.2.2⟩
  generalize evalPm1 w a k l ep1 em1 t1 t2 td flag1 = w1 at s1 f1 vp1 vm1 vf1 ⊢
  have h1a : ∀ off len, off + len ≤ a + 3 * k + l → natOfWindow w1 off len = natOfWindow w off len :=
    fun off len h => natOfWindow_eq_of_agree (fun j _ _ => f1 j (by omega) (by omega) (by omega) (by omega))
  obtain ⟨s2, f2, vp2, vm2, vf2⟩ := evalPm2_spec w1 a k l ep2 em2 t1 t2 td flag2 hl hk hpa.2.1 hpa.2.2.1
    hs3e hs4e hd34 ⟨ht.1, ht.2.1, by rw [s1]; exact ht.2.2⟩
    ⟨by rw [s1]; exact hf2b.1, hf2b.2.2.2.1, hf2b.2.2.2.2.1, hf2b.2.2.2.2.2.2.1, hf2b.2.2.2.2.2.2.2⟩
  generalize evalPm2 w1 a k l ep2 em2 t1 t2 td flag2 = w2 at s2 f2 vp2 vm2 vf2 ⊢
  rw [s1] at s2
  rw [h1a a k (by omega), h1a (a + k) k (by omega), h1a (a + 2 * k) k (by omega),
      h1a (a + 3 * k) l (by omega)] at vp2 vm2 vf2
  have h2a : ∀ off len, off + len ≤ a + 3 * k + l → natOfWindow w2 off len = natOfWindow w off len :=
    fun off len h => by
      rw [← h1a off len h]
      exact natOfWindow_eq_of_agree (fun j _ _ => f2 j (by omega) (by omega) (by omega) (by omega))
  obtain ⟨s3, f3, vh⟩ := evalHalf_spec w2 a k l eh t1 hl hk hpa.2.2.2 hs5e (by rw [s2]; omega)
  generalize evalHalf w2 a k l eh t1 = r at s3 f3 vh ⊢
  rw [s2] at s3
  rw [h2a a k (by omega), h2a (a + k) k (by omega), h2a (a + 2 * k) k (by omega),
      h2a (a + 3 * k) l (by omega)] at vh
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, vh⟩
  · intro j j1 j2 j3 j4 j5 jt hne1 hne2
    rw [f3 j j5 (jt.imp id (fun h => by omega)), f2 j j3 j4 jt hne2, f1 j j1 j2 jt hne1]
  · rw [← vp1]; exact natOfWindow_eq_of_agree (fun j hlo hhi => by
      rw [f3 j (hd15.imp (fun h => by omega) (fun h => by omega)) (Or.inl (by omega)),
          f2 j (hd13.imp (fun h => by omega) (fun h => by omega))
               (hd14.imp (fun h => by omega) (fun h => by omega))
               (Or.inl (by omega)) (by rcases hf2b.2.1 with h | h <;> omega)])
  · rw [← vm1]; exact natOfWindow_eq_of_agree (fun j hlo hhi => by
      rw [f3 j (hd25.imp (fun h => by omega) (fun h => by omega)) (Or.inl (by omega)),
          f2 j (hd23.imp (fun h => by omega) (fun h => by omega))
               (hd24.imp (fun h => by omega) (fun h => by omega))
               (Or.inl (by omega)) (by rcases hf2b.2.2.1 with h | h <;> omega)])
  · rw [f3 flag1 hf1b.2.2.2.2.2.1 (hf1b.2.2.2.2.2.2.1.imp id (fun h => by omega)),
        f2 flag1 hf1b.2.2.2.1 hf1b.2.2.2.2.1 hf1b.2.2.2.2.2.2.1 hfne, vf1]
  · rw [← vp2]; exact natOfWindow_eq_of_agree (fun j hlo hhi =>
      f3 j (hd35.imp (fun h => by omega) (fun h => by omega)) (Or.inl (by omega)))
  · rw [← vm2]; exact natOfWindow_eq_of_agree (fun j hlo hhi =>
      f3 j (hd45.imp (fun h => by omega) (fun h => by omega)) (Or.inl (by omega)))
  · rw [f3 flag2 hf2b.2.2.2.2.2.1 (hf2b.2.2.2.2.2.2.1.imp id (fun h => by omega)), vf2]

/-! ## `toom4Interp` specification -/

private theorem toom4_pm_step (w1 : Array UInt64) (p0 q0 t1 p : Nat) (same : Bool)
    (pVal mAbs evenV oddV : Nat)
    (hp0q0 : q0 = p0 + p)
    (hd1 : t1 + p ≤ p0 ∨ p0 + p ≤ t1) (hd2 : t1 + p ≤ q0 ∨ q0 + p ≤ t1)
    (hw : t1 + p ≤ w1.size ∧ q0 + p ≤ w1.size)
    (hp0 : natOfWindow w1 p0 p = pVal) (hq0 : natOfWindow w1 q0 p = mAbs)
    (ht1 : natOfWindow w1 t1 p = pVal)
    (he : (if same = true then pVal + mAbs else pVal - mAbs) = 2 * evenV)
    (ho : (if same = true then pVal - mAbs else pVal + mAbs) = 2 * oddV)
    (hmle : mAbs ≤ pVal) (hfit : pVal + mAbs < (2 ^ 64) ^ p) :
    let w2 := if same = true then
        subInW (addInW w1 p0 q0 (q0 + p) (p0 + p) 0) t1 q0 (q0 + p) (t1 + p) 0
      else
        subInW (addInW w1 t1 q0 (q0 + p) (t1 + p) 0) p0 q0 (q0 + p) (p0 + p) 0
    w2.size = w1.size ∧
    (∀ j, (j < t1 ∨ t1 + p ≤ j) → (j < p0 ∨ p0 + p ≤ j) → limbAt w2 j = limbAt w1 j) ∧
    natOfWindow w2 p0 p = 2 * evenV ∧
    natOfWindow w2 t1 p = 2 * oddV := by
  cases same with
  | true =>
    dsimp only
    simp only [ite_true] at he ho ⊢
    obtain ⟨sa, fa, va⟩ := addInW_exact p w1 p0 q0 (q0 + p) (p0 + p) p rfl rfl (Nat.le_refl _)
      (by omega) (by omega) (by omega) (by rw [hp0, hq0]; exact hfit)
    rw [hp0, hq0] at va
    have hqt : natOfWindow (addInW w1 p0 q0 (q0 + p) (p0 + p) 0) q0 p = mAbs := by
      rw [← hq0]; exact natOfWindow_eq_of_agree (fun j _ _ => fa j (by omega))
    have htt : natOfWindow (addInW w1 p0 q0 (q0 + p) (p0 + p) 0) t1 p = pVal := by
      rw [← ht1]; exact natOfWindow_eq_of_agree (fun j _ _ => fa j (by omega))
    obtain ⟨sb, fb, vb⟩ := subInW_exact p (addInW w1 p0 q0 (q0 + p) (p0 + p) 0)
      t1 q0 (q0 + p) (t1 + p) p rfl rfl (Nat.le_refl _) (by rw [sa]; omega)
      (by rw [sa]; omega) (hd2.imp (by omega) id) (by rw [hqt, htt]; exact hmle)
    rw [hqt, htt] at vb
    refine ⟨by rw [sb, sa], fun j j1 j2 => ?_, ?_, by rw [vb, ho]⟩
    · rw [fb j j1, fa j j2]
    · rw [← he, ← va]; exact natOfWindow_eq_of_agree (fun j _ _ => fb j (by omega))
  | false =>
    dsimp only
    simp only [Bool.false_eq_true, ite_false] at he ho ⊢
    obtain ⟨sa, fa, va⟩ := addInW_exact p w1 t1 q0 (q0 + p) (t1 + p) p rfl rfl (Nat.le_refl _)
      (by omega) (by omega) (hd2.imp (by omega) id) (by rw [ht1, hq0]; exact hfit)
    rw [ht1, hq0] at va
    have hqt : natOfWindow (addInW w1 t1 q0 (q0 + p) (t1 + p) 0) q0 p = mAbs := by
      rw [← hq0]; exact natOfWindow_eq_of_agree (fun j _ _ => fa j (by omega))
    have hrt : natOfWindow (addInW w1 t1 q0 (q0 + p) (t1 + p) 0) p0 p = pVal := by
      rw [← hp0]; exact natOfWindow_eq_of_agree (fun j _ _ => fa j (by omega))
    obtain ⟨sb, fb, vb⟩ := subInW_exact p (addInW w1 t1 q0 (q0 + p) (t1 + p) 0)
      p0 q0 (q0 + p) (p0 + p) p rfl rfl (Nat.le_refl _) (by rw [sa]; omega)
      (by rw [sa]; omega) (by omega) (by rw [hqt, hrt]; exact hmle)
    rw [hqt, hrt] at vb
    refine ⟨by rw [sb, sa], fun j j1 j2 => ?_, by rw [vb, he], ?_⟩
    · rw [fb j j2, fa j j1]
    · rw [← ho, ← va]; exact natOfWindow_eq_of_agree (fun j _ _ => fb j (by omega))

set_option maxHeartbeats 1500000 in
private def interpEvenPm1 (w : Array UInt64) (d k l6 r t1 : Nat) (same1 : Bool) : Array UInt64 :=
  let p := 2 * k + 2
  let p0 := r
  let q0 := r + p
  let c6 := d + 6 * k
  let w := copyW w t1 p0 (p0 + p)
  let w := if same1 then
      let w := addInW w p0 q0 (q0 + p) (p0 + p) 0
      subInW w t1 q0 (q0 + p) (t1 + p) 0
    else
      let w := addInW w t1 q0 (q0 + p) (t1 + p) 0
      subInW w p0 q0 (q0 + p) (p0 + p) 0
  let w := rshInW w p0 (p0 + p) 1
  let w := subInW w p0 d (d + 2 * k) (p0 + p) 0
  let w := subInW w p0 c6 (c6 + l6) (p0 + p) 0
  let w := rshInW w t1 (t1 + p) 1
  copyW w q0 t1 (t1 + p)

private def interpEvenPm2 (w : Array UInt64) (d k l6 r t1 t2 : Nat) (same2 : Bool) : Array UInt64 :=
  let p := 2 * k + 2
  let p2 := r + 2 * p
  let q2 := r + 3 * p
  let c6 := d + 6 * k
  let w := copyW w t1 p2 (p2 + p)
  let w := if same2 then
      let w := addInW w p2 q2 (q2 + p) (p2 + p) 0
      subInW w t1 q2 (q2 + p) (t1 + p) 0
    else
      let w := addInW w t1 q2 (q2 + p) (t1 + p) 0
      subInW w p2 q2 (q2 + p) (p2 + p) 0
  let w := rshInW w p2 (p2 + p) 1
  let w := subInW w p2 d (d + 2 * k) (p2 + p) 0
  let w := lshW w t2 c6 (c6 + l6) 6 0
  let w := subInW w p2 t2 (t2 + l6 + 1) (p2 + p) 0
  let w := rshInW w p2 (p2 + p) 2
  let w := rshInW w t1 (t1 + p) 2
  copyW w q2 t1 (t1 + p)

private def interpEvenSolve (w : Array UInt64) (k r : Nat) : Array UInt64 :=
  let p := 2 * k + 2
  let p0 := r
  let p2 := r + 2 * p
  let w := subInW w p2 p0 (p0 + p) (p2 + p) 0
  let w := divExact3InW w p2 (p2 + p)
  subInW w p0 p2 (p2 + p) (p0 + p) 0

private theorem toom4InterpEven_eq_phases (w : Array UInt64) (d k l6 r t1 t2 : Nat) (same1 same2 : Bool) :
    toom4InterpEven w d k l6 r t1 t2 same1 same2 =
      interpEvenSolve (interpEvenPm2 (interpEvenPm1 w d k l6 r t1 same1) d k l6 r t1 t2 same2) k r := rfl

set_option maxHeartbeats 1500000 in
private theorem interpEvenPm1_spec (w : Array UInt64) (d k l6 r t1 : Nat) (same1 : Bool)
    (c0 c1 c2 c3 c4 c5 c6 m1Abs : Nat)
    (hl6 : l6 ≤ 2 * k) (hd : d + 6 * k + l6 ≤ t1) (ht1r : t1 + (2 * k + 2) + 1 ≤ r)
    (hw : r + 2 * (2 * k + 2) ≤ w.size)
    (hc0 : natOfWindow w d (2 * k) = c0) (hc6 : natOfWindow w (d + 6 * k) l6 = c6)
    (hp1 : natOfWindow w r (2 * k + 2) = c0 + c1 + c2 + c3 + c4 + c5 + c6)
    (hm1 : natOfWindow w (r + (2 * k + 2)) (2 * k + 2) = m1Abs)
    (hs1e : (if same1 then (c0 + c1 + c2 + c3 + c4 + c5 + c6) + m1Abs
      else (c0 + c1 + c2 + c3 + c4 + c5 + c6) - m1Abs) = 2 * (c0 + c2 + c4 + c6))
    (hs1o : (if same1 then (c0 + c1 + c2 + c3 + c4 + c5 + c6) - m1Abs
      else (c0 + c1 + c2 + c3 + c4 + c5 + c6) + m1Abs) = 2 * (c1 + c3 + c5))
    (hm1le : m1Abs ≤ c0 + c1 + c2 + c3 + c4 + c5 + c6)
    (hb1 : 256 * (c0 + c1 + c2 + c3 + c4 + c5 + c6) < (2 ^ 64) ^ (2 * k + 2)) :
    let p := 2 * k + 2
    let w' := interpEvenPm1 w d k l6 r t1 same1
    w'.size = w.size ∧
    (∀ j, (j < t1 ∨ t1 + p ≤ j) → (j < r ∨ r + 2 * p ≤ j) → limbAt w' j = limbAt w j) ∧
    natOfWindow w' r p = c2 + c4 ∧
    natOfWindow w' (r + p) p = c1 + c3 + c5 := by
  unfold interpEvenPm1
  dsimp only
  generalize hp' : 2 * k + 2 = p at *
  generalize hq0' : r + p = q0 at *
  generalize hC6' : d + 6 * k = C6 at *
  have h1 : (1 : UInt64).toNat = 1 := rfl
  obtain ⟨s1, f1, v1⟩ := copyW_spec p w t1 r q0 (by omega) (by omega) (by omega) (by omega)
  generalize copyW w t1 r q0 = w1 at s1 f1 v1 ⊢
  rw [hp1] at v1
  have h1p0 : natOfWindow w1 r p = c0 + c1 + c2 + c3 + c4 + c5 + c6 := by
    rw [← hp1]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by omega))
  have h1q0 : natOfWindow w1 q0 p = m1Abs := by
    rw [← hm1]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by omega))
  obtain ⟨s2, f2, v2e, v2o⟩ := toom4_pm_step w1 r q0 t1 p same1
    (c0 + c1 + c2 + c3 + c4 + c5 + c6) m1Abs (c0 + c2 + c4 + c6) (c1 + c3 + c5)
    hq0'.symm (by omega) (by omega) ⟨by rw [s1]; omega, by rw [s1]; omega⟩
    h1p0 h1q0 v1 hs1e hs1o hm1le (by omega)
  rw [hq0'] at s2 f2 v2e v2o
  generalize (if same1 = true then subInW (addInW w1 r q0 (q0 + p) q0 0) t1 q0 (q0 + p) (t1 + p) 0
    else subInW (addInW w1 t1 q0 (q0 + p) (t1 + p) 0) r q0 (q0 + p) q0 0) = w2 at s2 f2 v2e v2o ⊢
  rw [s1] at s2
  have f2' : ∀ j, (j < t1 ∨ t1 + p ≤ j) → (j < r ∨ r + 2 * p ≤ j) → limbAt w2 j = limbAt w j :=
    fun j j1 j2 => by rw [f2 j j1 (by omega), f1 j j1]
  obtain ⟨s3, f3, v3⟩ := rshInW_spec p w2 r q0 1 (by omega) (by decide) (by rw [s2]; omega)
  generalize rshInW w2 r q0 1 = w3 at s3 f3 v3 ⊢
  rw [s2] at s3; rw [v2e, h1] at v3
  have h3c0 : natOfWindow w3 d (2 * k) = c0 := by
    rw [← hc0]; exact natOfWindow_eq_of_agree (fun j _ _ => by rw [f3 j (by omega), f2' j (by omega) (by omega)])
  obtain ⟨s4, f4, v4⟩ := subInW_exact (2 * k) w3 r d (d + 2 * k) q0 p rfl (by omega) (by omega)
    (by rw [s3]; omega) (by rw [s3]; omega) (by omega) (by rw [h3c0, v3]; omega)
  generalize subInW w3 r d (d + 2 * k) q0 0 = w4 at s4 f4 v4 ⊢
  rw [s3] at s4; rw [h3c0, v3] at v4
  have h4c6 : natOfWindow w4 C6 l6 = c6 := by
    rw [← hc6]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f4 j (by omega), f3 j (by omega), f2' j (by omega) (by omega)])
  obtain ⟨s5, f5, v5⟩ := subInW_exact l6 w4 r C6 (C6 + l6) q0 p rfl (by omega) (by omega)
    (by rw [s4]; omega) (by rw [s4]; omega) (by omega) (by rw [h4c6, v4]; omega)
  generalize subInW w4 r C6 (C6 + l6) q0 0 = w5 at s5 f5 v5 ⊢
  rw [s4] at s5; rw [h4c6, v4] at v5
  have h5t1 : natOfWindow w5 t1 p = 2 * (c1 + c3 + c5) := by
    rw [← v2o]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f5 j (by omega), f4 j (by omega), f3 j (by omega)])
  obtain ⟨s6, f6, v6⟩ := rshInW_spec p w5 t1 (t1 + p) 1 (by omega) (by decide) (by rw [s5]; omega)
  generalize rshInW w5 t1 (t1 + p) 1 = w6 at s6 f6 v6 ⊢
  rw [s5] at s6; rw [h5t1, h1] at v6
  obtain ⟨s7, f7, v7⟩ := copyW_spec p w6 q0 t1 (t1 + p) (by omega) (by rw [s6]; omega)
    (by rw [s6]; omega) (by omega)
  generalize copyW w6 q0 t1 (t1 + p) = w7 at s7 f7 v7 ⊢
  rw [s6] at s7; rw [v6] at v7
  refine ⟨s7, ?_, ?_, by omega⟩
  · intro j j1 j2
    rw [f7 j (by omega), f6 j j1, f5 j (by omega), f4 j (by omega), f3 j (by omega),
      f2' j j1 j2]
  · rw [show natOfWindow w7 r p = natOfWindow w5 r p from
      natOfWindow_eq_of_agree (fun j _ _ => by rw [f7 j (by omega), f6 j (by omega)]), v5]
    omega

set_option maxHeartbeats 1500000 in
private theorem interpEvenPm2_spec (w7 : Array UInt64) (d k l6 r t1 t2 : Nat) (same2 : Bool)
    (c0 c1 c2 c3 c4 c5 c6 m2Abs : Nat)
    (hl6 : l6 ≤ 2 * k) (hd : d + 6 * k + l6 ≤ t1)
    (ht12 : t1 + (2 * k + 2) + 1 ≤ t2) (ht2r : t2 + (2 * k + 2) + 1 ≤ r)
    (hw : r + 4 * (2 * k + 2) ≤ w7.size)
    (hc0 : natOfWindow w7 d (2 * k) = c0) (hc6 : natOfWindow w7 (d + 6 * k) l6 = c6)
    (hp2 : natOfWindow w7 (r + 2 * (2 * k + 2)) (2 * k + 2) =
      c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6)
    (hm2 : natOfWindow w7 (r + 3 * (2 * k + 2)) (2 * k + 2) = m2Abs)
    (hs2e : (if same2 then (c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6) + m2Abs
      else (c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6) - m2Abs) =
      2 * (c0 + 4 * c2 + 16 * c4 + 64 * c6))
    (hs2o : (if same2 then (c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6) - m2Abs
      else (c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6) + m2Abs) =
      4 * (c1 + 4 * c3 + 16 * c5))
    (hm2le : m2Abs ≤ c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6)
    (hb2 : 256 * (c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6) < (2 ^ 64) ^ (2 * k + 2)) :
    let p := 2 * k + 2
    let w' := interpEvenPm2 w7 d k l6 r t1 t2 same2
    w'.size = w7.size ∧
    (∀ j, (j < t1 ∨ t1 + p ≤ j) → (j < t2 ∨ t2 + l6 < j) → (j < r + 2 * p ∨ r + 4 * p ≤ j) →
      limbAt w' j = limbAt w7 j) ∧
    natOfWindow w' (r + 2 * p) p = c2 + 4 * c4 ∧
    natOfWindow w' (r + 3 * p) p = c1 + 4 * c3 + 16 * c5 := by
  unfold interpEvenPm2
  dsimp only
  generalize hp' : 2 * k + 2 = p at *
  generalize hp2' : r + 2 * p = p2 at *
  generalize hq2' : r + 3 * p = q2 at *
  generalize hC6' : d + 6 * k = C6 at *
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h2 : (2 : UInt64).toNat = 2 := rfl
  obtain ⟨s8, f8, v8⟩ := copyW_spec p w7 t1 p2 (p2 + p) (by omega) (by omega) (by omega) (by omega)
  generalize copyW w7 t1 p2 (p2 + p) = w8 at s8 f8 v8 ⊢
  rw [hp2] at v8
  have h8p2 : natOfWindow w8 p2 p = c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6 := by
    rw [← hp2]; exact natOfWindow_eq_of_agree (fun j _ _ => f8 j (by omega))
  have h8q2 : natOfWindow w8 q2 p = m2Abs := by
    rw [← hm2]; exact natOfWindow_eq_of_agree (fun j _ _ => f8 j (by omega))
  obtain ⟨s9, f9, v9e, v9o⟩ := toom4_pm_step w8 p2 q2 t1 p same2
    (c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6) m2Abs
    (c0 + 4 * c2 + 16 * c4 + 64 * c6) (2 * (c1 + 4 * c3 + 16 * c5))
    (by omega) (by omega) (by omega) ⟨by rw [s8]; omega, by rw [s8]; omega⟩
    h8p2 h8q2 v8 hs2e (by rw [hs2o]; omega) hm2le (by omega)
  generalize (if same2 = true then subInW (addInW w8 p2 q2 (q2 + p) (p2 + p) 0) t1 q2 (q2 + p) (t1 + p) 0
    else subInW (addInW w8 t1 q2 (q2 + p) (t1 + p) 0) p2 q2 (q2 + p) (p2 + p) 0) = w9 at s9 f9 v9e v9o ⊢
  rw [s8] at s9
  rw [show 2 * (2 * (c1 + 4 * c3 + 16 * c5)) = 4 * (c1 + 4 * c3 + 16 * c5) by omega] at v9o
  obtain ⟨s10, f10, v10⟩ := rshInW_spec p w9 p2 (p2 + p) 1 (by omega) (by decide) (by rw [s9]; omega)
  generalize rshInW w9 p2 (p2 + p) 1 = w10 at s10 f10 v10 ⊢
  rw [s9] at s10; rw [v9e, h1] at v10
  have h10c0 : natOfWindow w10 d (2 * k) = c0 := by
    rw [← hc0]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f10 j (by omega), f9 j (by omega) (by omega), f8 j (by omega)])
  obtain ⟨s11, f11, v11⟩ := subInW_exact (2 * k) w10 p2 d (d + 2 * k) (p2 + p) p rfl (by omega)
    (by omega) (by rw [s10]; omega) (by rw [s10]; omega) (by omega) (by rw [h10c0, v10]; omega)
  generalize subInW w10 p2 d (d + 2 * k) (p2 + p) 0 = w11 at s11 f11 v11 ⊢
  rw [s10] at s11; rw [h10c0, v10] at v11
  have h11c6 : natOfWindow w11 C6 l6 = c6 := by
    rw [← hc6]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f11 j (by omega), f10 j (by omega), f9 j (by omega) (by omega), f8 j (by omega)])
  obtain ⟨s12, f12, v12⟩ := lshW_spec l6 w11 t2 C6 (C6 + l6) 6 0 rfl (by decide) (by decide)
    (by rw [s11]; omega) (by rw [s11]; omega) (by omega)
  generalize lshW w11 t2 C6 (C6 + l6) 6 0 = w12 at s12 f12 v12 ⊢
  rw [s11] at s12; rw [h11c6, UInt64.toNat_zero, Nat.add_zero] at v12
  change natOfWindow w12 t2 (l6 + 1) = c6 * 64 at v12
  have h12p2 : natOfWindow w12 p2 p = 4 * c2 + 16 * c4 + 64 * c6 := by
    have : natOfWindow w12 p2 p = natOfWindow w11 p2 p :=
      natOfWindow_eq_of_agree (fun j _ _ => f12 j (by omega))
    rw [this, v11]; omega
  obtain ⟨s13, f13, v13⟩ := subInW_exact (l6 + 1) w12 p2 t2 (t2 + l6 + 1) (p2 + p) p (by omega)
    (by omega) (by omega) (by rw [s12]; omega) (by rw [s12]; omega) (by omega) (by rw [h12p2, v12]; omega)
  generalize subInW w12 p2 t2 (t2 + l6 + 1) (p2 + p) 0 = w13 at s13 f13 v13 ⊢
  rw [s12] at s13; rw [h12p2, v12] at v13
  obtain ⟨s14, f14, v14⟩ := rshInW_spec p w13 p2 (p2 + p) 2 (by omega) (by decide) (by rw [s13]; omega)
  generalize rshInW w13 p2 (p2 + p) 2 = w14 at s14 f14 v14 ⊢
  rw [s13] at s14; rw [v13, h2] at v14
  have h14t1 : natOfWindow w14 t1 p = 4 * (c1 + 4 * c3 + 16 * c5) := by
    rw [← v9o]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f14 j (by omega), f13 j (by omega), f12 j (by omega), f11 j (by omega), f10 j (by omega)])
  obtain ⟨s15, f15, v15⟩ := rshInW_spec p w14 t1 (t1 + p) 2 (by omega) (by decide) (by rw [s14]; omega)
  generalize rshInW w14 t1 (t1 + p) 2 = w15 at s15 f15 v15 ⊢
  rw [s14] at s15; rw [h14t1, h2] at v15
  obtain ⟨s16, f16, v16⟩ := copyW_spec p w15 q2 t1 (t1 + p) (by omega) (by rw [s15]; omega)
    (by rw [s15]; omega) (by omega)
  generalize copyW w15 q2 t1 (t1 + p) = w16 at s16 f16 v16 ⊢
  rw [s15] at s16; rw [v15] at v16
  refine ⟨s16, ?_, ?_, by omega⟩
  · intro j j1 j2 j3
    rw [f16 j (by omega), f15 j j1, f14 j (by omega), f13 j (by omega), f12 j j2,
      f11 j (by omega), f10 j (by omega), f9 j j1 (by omega), f8 j j1]
  · rw [show natOfWindow w16 p2 p = natOfWindow w14 p2 p from
      natOfWindow_eq_of_agree (fun j _ _ => by rw [f16 j (by omega), f15 j (by omega)]), v14]
    omega

private theorem interpEvenSolve_spec (w16 : Array UInt64) (k r : Nat) (c2 c4 : Nat)
    (hw : r + 3 * (2 * k + 2) ≤ w16.size)
    (hp0 : natOfWindow w16 r (2 * k + 2) = c2 + c4)
    (hp2 : natOfWindow w16 (r + 2 * (2 * k + 2)) (2 * k + 2) = c2 + 4 * c4) :
    let p := 2 * k + 2
    let w' := interpEvenSolve w16 k r
    w'.size = w16.size ∧
    (∀ j, (j < r ∨ r + p ≤ j) → (j < r + 2 * p ∨ r + 3 * p ≤ j) → limbAt w' j = limbAt w16 j) ∧
    natOfWindow w' r p = c2 ∧
    natOfWindow w' (r + 2 * p) p = c4 := by
  unfold interpEvenSolve
  dsimp only
  generalize hp' : 2 * k + 2 = p at *
  generalize hq0' : r + p = q0 at *
  generalize hp2' : r + 2 * p = p2 at *
  obtain ⟨s17, f17, v17⟩ := subInW_exact p w16 p2 r q0 (p2 + p) p hq0'.symm rfl (Nat.le_refl _)
    (by omega) (by omega) (by omega) (by rw [hp0, hp2]; omega)
  generalize subInW w16 p2 r q0 (p2 + p) 0 = w17 at s17 f17 v17 ⊢
  rw [hp0, hp2] at v17
  obtain ⟨s18, f18, v18⟩ := divExact3InW_spec p w17 p2 (p2 + p) rfl (by rw [s17]; omega) (by rw [v17]; omega)
  generalize divExact3InW w17 p2 (p2 + p) = w18 at s18 f18 v18 ⊢
  rw [s17] at s18; rw [v17] at v18
  have h18c4 : natOfWindow w18 p2 p = c4 := by omega
  have h18p0 : natOfWindow w18 r p = c2 + c4 := by
    rw [← hp0]; exact natOfWindow_eq_of_agree (fun j _ _ => by rw [f18 j (by omega), f17 j (by omega)])
  obtain ⟨s19, f19, v19⟩ := subInW_exact p w18 r p2 (p2 + p) q0 p rfl hq0'.symm (Nat.le_refl _)
    (by rw [s18]; omega) (by rw [s18]; omega) (by omega) (by rw [h18p0, h18c4]; omega)
  generalize subInW w18 r p2 (p2 + p) q0 0 = w19 at s19 f19 v19 ⊢
  rw [s18] at s19; rw [h18p0, h18c4] at v19
  refine ⟨s19, fun j j1 j2 => by rw [f19 j (by omega), f18 j (by omega), f17 j (by omega)], by omega, ?_⟩
  rw [← h18c4]; exact natOfWindow_eq_of_agree (fun j _ _ => f19 j (by omega))

/-- **`toom4InterpEven` solves `(c₂, D₁, c₄, U₂)`** from `p1, |m1|, p2, |m2|, rh`. -/
private theorem toom4InterpEven_spec (w : Array UInt64) (d k l6 r t1 t2 : Nat) (same1 same2 : Bool)
    (c0 c1 c2 c3 c4 c5 c6 m1Abs m2Abs : Nat)
    (hl6 : l6 ≤ 2 * k) (hd : d + 6 * k + l6 ≤ t1)
    (ht12 : t1 + (2 * k + 2) + 1 ≤ t2) (ht2r : t2 + (2 * k + 2) + 1 ≤ r)
    (hw : r + 5 * (2 * k + 2) ≤ w.size)
    (hc0 : natOfWindow w d (2 * k) = c0) (hc6 : natOfWindow w (d + 6 * k) l6 = c6)
    (hp1 : natOfWindow w r (2 * k + 2) = c0 + c1 + c2 + c3 + c4 + c5 + c6)
    (hm1 : natOfWindow w (r + (2 * k + 2)) (2 * k + 2) = m1Abs)
    (hs1e : (if same1 then (c0 + c1 + c2 + c3 + c4 + c5 + c6) + m1Abs
      else (c0 + c1 + c2 + c3 + c4 + c5 + c6) - m1Abs) = 2 * (c0 + c2 + c4 + c6))
    (hs1o : (if same1 then (c0 + c1 + c2 + c3 + c4 + c5 + c6) - m1Abs
      else (c0 + c1 + c2 + c3 + c4 + c5 + c6) + m1Abs) = 2 * (c1 + c3 + c5))
    (hm1le : m1Abs ≤ c0 + c1 + c2 + c3 + c4 + c5 + c6)
    (hp2 : natOfWindow w (r + 2 * (2 * k + 2)) (2 * k + 2) =
      c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6)
    (hm2 : natOfWindow w (r + 3 * (2 * k + 2)) (2 * k + 2) = m2Abs)
    (hs2e : (if same2 then (c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6) + m2Abs
      else (c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6) - m2Abs) =
      2 * (c0 + 4 * c2 + 16 * c4 + 64 * c6))
    (hs2o : (if same2 then (c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6) - m2Abs
      else (c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6) + m2Abs) =
      4 * (c1 + 4 * c3 + 16 * c5))
    (hm2le : m2Abs ≤ c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6)
    (hbound : 256 * (c0 + c1 + c2 + c3 + c4 + c5 + c6) < (2 ^ 64) ^ (2 * k + 2) ∧
      256 * (c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6) < (2 ^ 64) ^ (2 * k + 2)) :
    let p := 2 * k + 2
    let w' := toom4InterpEven w d k l6 r t1 t2 same1 same2
    w'.size = w.size ∧
    (∀ j, j < t1 ∨ (t1 + p + 1 ≤ j ∧ j < t2) ∨ (t2 + p + 1 ≤ j ∧ j < r) ∨ r + 5 * p ≤ j →
      limbAt w' j = limbAt w j) ∧
    natOfWindow w' r p = c2 ∧
    natOfWindow w' (r + p) p = c1 + c3 + c5 ∧
    natOfWindow w' (r + 2 * p) p = c4 ∧
    natOfWindow w' (r + 3 * p) p = c1 + 4 * c3 + 16 * c5 ∧
    natOfWindow w' (r + 4 * p) p = natOfWindow w (r + 4 * p) p := by
  dsimp only
  rw [toom4InterpEven_eq_phases]
  obtain ⟨s1, f1, v1s, v1d⟩ := interpEvenPm1_spec w d k l6 r t1 same1 c0 c1 c2 c3 c4 c5 c6 m1Abs
    hl6 hd (by omega) (by omega) hc0 hc6 hp1 hm1 hs1e hs1o hm1le hbound.1
  generalize interpEvenPm1 w d k l6 r t1 same1 = w7 at s1 f1 v1s v1d ⊢
  have h7c0 : natOfWindow w7 d (2 * k) = c0 := by
    rw [← hc0]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by omega) (by omega))
  have h7c6 : natOfWindow w7 (d + 6 * k) l6 = c6 := by
    rw [← hc6]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by omega) (by omega))
  have h7p2 : natOfWindow w7 (r + 2 * (2 * k + 2)) (2 * k + 2) =
      c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6 := by
    rw [← hp2]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by omega) (by omega))
  have h7m2 : natOfWindow w7 (r + 3 * (2 * k + 2)) (2 * k + 2) = m2Abs := by
    rw [← hm2]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by omega) (by omega))
  obtain ⟨s2, f2, v2t, v2u⟩ := interpEvenPm2_spec w7 d k l6 r t1 t2 same2 c0 c1 c2 c3 c4 c5 c6 m2Abs
    hl6 hd ht12 ht2r (by rw [s1]; omega) h7c0 h7c6 h7p2 h7m2 hs2e hs2o hm2le hbound.2
  generalize interpEvenPm2 w7 d k l6 r t1 t2 same2 = w16 at s2 f2 v2t v2u ⊢
  rw [s1] at s2
  have h16p0 : natOfWindow w16 r (2 * k + 2) = c2 + c4 := by
    rw [← v1s]; exact natOfWindow_eq_of_agree (fun j _ _ => f2 j (by omega) (by omega) (by omega))
  have h16q0 : natOfWindow w16 (r + (2 * k + 2)) (2 * k + 2) = c1 + c3 + c5 := by
    rw [← v1d]; exact natOfWindow_eq_of_agree (fun j _ _ => f2 j (by omega) (by omega) (by omega))
  obtain ⟨s3, f3, v3c2, v3c4⟩ := interpEvenSolve_spec w16 k r c2 c4 (by rw [s2]; omega) h16p0 v2t
  refine ⟨by rw [s3, s2], ?_, v3c2, ?_, v3c4, ?_, ?_⟩
  · intro j hj
    rw [f3 j (by omega) (by omega), f2 j (by omega) (by omega) (by omega), f1 j (by omega) (by omega)]
  · rw [← h16q0]; exact natOfWindow_eq_of_agree (fun j _ _ => f3 j (by omega) (by omega))
  · rw [← v2u]; exact natOfWindow_eq_of_agree (fun j _ _ => f3 j (by omega) (by omega))
  · exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f3 j (by omega) (by omega), f2 j (by omega) (by omega) (by omega), f1 j (by omega) (by omega)])

private def interpOddVh (w : Array UInt64) (d k l6 r t1 : Nat) : Array UInt64 :=
  let p := 2 * k + 2
  let p0 := r
  let p2 := r + 2 * p
  let rh := r + 4 * p
  let c6 := d + 6 * k
  let w := lshW w t1 d (d + 2 * k) 6 0
  let w := subInW w rh t1 (t1 + 2 * k + 1) (rh + p) 0
  let w := lshW w t1 p0 (p0 + p) 4 0
  let w := subInW w rh t1 (t1 + p) (rh + p) 0
  let w := lshW w t1 p2 (p2 + p) 2 0
  let w := subInW w rh t1 (t1 + p) (rh + p) 0
  let w := subInW w rh c6 (c6 + l6) (rh + p) 0
  rshInW w rh (rh + p) 1

private def interpOddSolve (w : Array UInt64) (k r t1 : Nat) : Array UInt64 :=
  let p := 2 * k + 2
  let q0 := r + p
  let q2 := r + 3 * p
  let rh := r + 4 * p
  let w := subInW w q2 q0 (q0 + p) (q2 + p) 0
  let w := divExact3InW w q2 (q2 + p)
  let w := subInW w rh q0 (q0 + p) (rh + p) 0
  let w := divExact3InW w rh (rh + p)
  let w := lshW w t1 q0 (q0 + p) 2 0
  let w := addInW w t1 q0 (q0 + p) (t1 + p + 1) 0
  let w := subInW w t1 q2 (q2 + p) (t1 + p + 1) 0
  let w := subInW w t1 rh (rh + p) (t1 + p + 1) 0
  let w := divExact3InW w t1 (t1 + p + 1)
  let w := subInW w q2 t1 (t1 + p) (q2 + p) 0
  let w := divExact5InW w q2 (q2 + p)
  let w := subInW w q0 t1 (t1 + p) (q0 + p) 0
  let w := subInW w q0 q2 (q2 + p) (q0 + p) 0
  copyW w rh t1 (t1 + p)

private theorem toom4InterpOdd_eq_phases (w : Array UInt64) (d k l6 r t1 : Nat) :
    toom4InterpOdd w d k l6 r t1 = interpOddSolve (interpOddVh w d k l6 r t1) k r t1 := rfl

set_option maxHeartbeats 1500000 in
private theorem interpOddVh_spec (w : Array UInt64) (d k l6 r t1 : Nat)
    (c0 c1 c2 c3 c4 c5 c6 : Nat)
    (hl6 : l6 ≤ 2 * k) (hd : d + 6 * k + l6 ≤ t1)
    (ht1r : t1 + (2 * k + 2) + 1 ≤ r) (hw : r + 5 * (2 * k + 2) ≤ w.size)
    (hc0 : natOfWindow w d (2 * k) = c0) (hc6 : natOfWindow w (d + 6 * k) l6 = c6)
    (hp0 : natOfWindow w r (2 * k + 2) = c2)
    (hp2 : natOfWindow w (r + 2 * (2 * k + 2)) (2 * k + 2) = c4)
    (hrh : natOfWindow w (r + 4 * (2 * k + 2)) (2 * k + 2) =
      64 * c0 + 32 * c1 + 16 * c2 + 8 * c3 + 4 * c4 + 2 * c5 + c6)
    (hbound : 256 * (c0 + c1 + c2 + c3 + c4 + c5 + c6) < (2 ^ 64) ^ (2 * k + 2)) :
    let p := 2 * k + 2
    let w' := interpOddVh w d k l6 r t1
    w'.size = w.size ∧
    (∀ j, j < t1 ∨ (t1 + p + 1 ≤ j ∧ j < r + 4 * p) ∨ r + 5 * p ≤ j → limbAt w' j = limbAt w j) ∧
    natOfWindow w' (r + 4 * p) p = 16 * c1 + 4 * c3 + c5 := by
  unfold interpOddVh
  dsimp only
  generalize hp' : 2 * k + 2 = p at *
  generalize hq0' : r + p = q0 at *
  generalize hp2' : r + 2 * p = p2 at *
  generalize hrh' : r + 4 * p = rh at *
  generalize hC6' : d + 6 * k = C6 at *
  have h1 : (1 : UInt64).toNat = 1 := rfl
  obtain ⟨s1, f1, v1⟩ := lshW_spec (2 * k) w t1 d (d + 2 * k) 6 0 rfl (by decide) (by decide)
    (by omega) (by omega) (by omega)
  generalize lshW w t1 d (d + 2 * k) 6 0 = w1 at s1 f1 v1 ⊢
  rw [hc0, UInt64.toNat_zero, Nat.add_zero] at v1
  change natOfWindow w1 t1 (2 * k + 1) = c0 * 64 at v1
  have h1rh : natOfWindow w1 rh p = 64 * c0 + 32 * c1 + 16 * c2 + 8 * c3 + 4 * c4 + 2 * c5 + c6 := by
    rw [← hrh]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by omega))
  obtain ⟨s2, f2, v2⟩ := subInW_exact (2 * k + 1) w1 rh t1 (t1 + 2 * k + 1) (rh + p) p (by omega)
    (by omega) (by omega) (by rw [s1]; omega) (by rw [s1]; omega) (by omega) (by rw [h1rh, v1]; omega)
  generalize subInW w1 rh t1 (t1 + 2 * k + 1) (rh + p) 0 = w2 at s2 f2 v2 ⊢
  rw [s1] at s2; rw [h1rh, v1] at v2
  have h2p0 : natOfWindow w2 r p = c2 := by
    rw [← hp0]; exact natOfWindow_eq_of_agree (fun j _ _ => by rw [f2 j (by omega), f1 j (by omega)])
  obtain ⟨s3, f3, v3⟩ := lshW_spec p w2 t1 r q0 4 0 (by omega) (by decide) (by decide)
    (by rw [s2]; omega) (by rw [s2]; omega) (by omega)
  generalize lshW w2 t1 r q0 4 0 = w3 at s3 f3 v3 ⊢
  rw [s2] at s3; rw [h2p0, UInt64.toNat_zero, Nat.add_zero] at v3
  change natOfWindow w3 t1 (p + 1) = c2 * 16 at v3
  have h3t1 : natOfWindow w3 t1 p = 16 * c2 := by
    rw [natOfWindow_low_of_lt w3 t1 p (p + 1) (Nat.le_succ p) (by rw [v3]; omega), v3]; omega
  have h3rh : natOfWindow w3 rh p = 32 * c1 + 16 * c2 + 8 * c3 + 4 * c4 + 2 * c5 + c6 := by
    have : natOfWindow w3 rh p = natOfWindow w2 rh p :=
      natOfWindow_eq_of_agree (fun j _ _ => f3 j (by omega))
    rw [this, v2]; omega
  obtain ⟨s4, f4, v4⟩ := subInW_exact p w3 rh t1 (t1 + p) (rh + p) p rfl rfl (Nat.le_refl _)
    (by rw [s3]; omega) (by rw [s3]; omega) (by omega) (by rw [h3rh, h3t1]; omega)
  generalize subInW w3 rh t1 (t1 + p) (rh + p) 0 = w4 at s4 f4 v4 ⊢
  rw [s3] at s4; rw [h3rh, h3t1] at v4
  have h4p2 : natOfWindow w4 p2 p = c4 := by
    rw [← hp2]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f4 j (by omega), f3 j (by omega), f2 j (by omega), f1 j (by omega)])
  obtain ⟨s5, f5, v5⟩ := lshW_spec p w4 t1 p2 (p2 + p) 2 0 (by omega) (by decide) (by decide)
    (by rw [s4]; omega) (by rw [s4]; omega) (by omega)
  generalize lshW w4 t1 p2 (p2 + p) 2 0 = w5 at s5 f5 v5 ⊢
  rw [s4] at s5; rw [h4p2, UInt64.toNat_zero, Nat.add_zero] at v5
  change natOfWindow w5 t1 (p + 1) = c4 * 4 at v5
  have h5t1 : natOfWindow w5 t1 p = 4 * c4 := by
    rw [natOfWindow_low_of_lt w5 t1 p (p + 1) (Nat.le_succ p) (by rw [v5]; omega), v5]; omega
  have h5rh : natOfWindow w5 rh p = 32 * c1 + 8 * c3 + 4 * c4 + 2 * c5 + c6 := by
    have : natOfWindow w5 rh p = natOfWindow w4 rh p :=
      natOfWindow_eq_of_agree (fun j _ _ => f5 j (by omega))
    rw [this, v4]; omega
  obtain ⟨s6, f6, v6⟩ := subInW_exact p w5 rh t1 (t1 + p) (rh + p) p rfl rfl (Nat.le_refl _)
    (by rw [s5]; omega) (by rw [s5]; omega) (by omega) (by rw [h5rh, h5t1]; omega)
  generalize subInW w5 rh t1 (t1 + p) (rh + p) 0 = w6 at s6 f6 v6 ⊢
  rw [s5] at s6; rw [h5rh, h5t1] at v6
  have h6c6 : natOfWindow w6 C6 l6 = c6 := by
    rw [← hc6]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f6 j (by omega), f5 j (by omega), f4 j (by omega), f3 j (by omega),
        f2 j (by omega), f1 j (by omega)])
  obtain ⟨s7, f7, v7⟩ := subInW_exact l6 w6 rh C6 (C6 + l6) (rh + p) p rfl (by omega) (by omega)
    (by rw [s6]; omega) (by rw [s6]; omega) (by omega) (by rw [h6c6, v6]; omega)
  generalize subInW w6 rh C6 (C6 + l6) (rh + p) 0 = w7 at s7 f7 v7 ⊢
  rw [s6] at s7; rw [h6c6, v6] at v7
  obtain ⟨s8, f8, v8⟩ := rshInW_spec p w7 rh (rh + p) 1 (by omega) (by decide) (by rw [s7]; omega)
  generalize rshInW w7 rh (rh + p) 1 = w8 at s8 f8 v8 ⊢
  rw [s7] at s8; rw [v7, h1] at v8
  refine ⟨s8, ?_, by omega⟩
  intro j hj
  rw [f8 j (by omega), f7 j (by omega), f6 j (by omega), f5 j (by omega),
    f4 j (by omega), f3 j (by omega), f2 j (by omega), f1 j (by omega)]

set_option maxHeartbeats 1500000 in
private theorem interpOddSolve_spec (w8 : Array UInt64) (k r t1 : Nat)
    (c1 c2 c3 c4 c5 : Nat)
    (ht1r : t1 + (2 * k + 2) + 1 ≤ r) (hw : r + 5 * (2 * k + 2) ≤ w8.size)
    (hp0 : natOfWindow w8 r (2 * k + 2) = c2)
    (hq0 : natOfWindow w8 (r + (2 * k + 2)) (2 * k + 2) = c1 + c3 + c5)
    (hp2 : natOfWindow w8 (r + 2 * (2 * k + 2)) (2 * k + 2) = c4)
    (hq2 : natOfWindow w8 (r + 3 * (2 * k + 2)) (2 * k + 2) = c1 + 4 * c3 + 16 * c5)
    (hvh : natOfWindow w8 (r + 4 * (2 * k + 2)) (2 * k + 2) = 16 * c1 + 4 * c3 + c5)
    (hbound : 256 * (c1 + c3 + c5) < (2 ^ 64) ^ (2 * k + 2)) :
    let p := 2 * k + 2
    let w' := interpOddSolve w8 k r t1
    w'.size = w8.size ∧
    (∀ j, j < t1 ∨ (t1 + p + 1 ≤ j ∧ j < r) ∨ r + 5 * p ≤ j → limbAt w' j = limbAt w8 j) ∧
    natOfWindow w' r p = c2 ∧
    natOfWindow w' (r + p) p = c1 ∧
    natOfWindow w' (r + 2 * p) p = c4 ∧
    natOfWindow w' (r + 3 * p) p = c5 ∧
    natOfWindow w' (r + 4 * p) p = c3 := by
  unfold interpOddSolve
  dsimp only
  generalize hp' : 2 * k + 2 = p at *
  generalize hq0' : r + p = q0 at *
  generalize hp2' : r + 2 * p = p2 at *
  generalize hq2' : r + 3 * p = q2 at *
  generalize hrh' : r + 4 * p = rh at *
  obtain ⟨s9, f9, v9⟩ := subInW_exact p w8 q2 q0 (q0 + p) (q2 + p) p rfl rfl (Nat.le_refl _)
    (by omega) (by omega) (by omega) (by rw [hq0, hq2]; omega)
  generalize subInW w8 q2 q0 (q0 + p) (q2 + p) 0 = w9 at s9 f9 v9 ⊢
  rw [hq0, hq2] at v9
  obtain ⟨s10, f10, v10⟩ := divExact3InW_spec p w9 q2 (q2 + p) rfl (by rw [s9]; omega) (by rw [v9]; omega)
  generalize divExact3InW w9 q2 (q2 + p) = w10 at s10 f10 v10 ⊢
  rw [s9] at s10; rw [v9] at v10
  have h10W1 : natOfWindow w10 q2 p = c3 + 5 * c5 := by omega
  have h10q0 : natOfWindow w10 q0 p = c1 + c3 + c5 := by
    rw [← hq0]; exact natOfWindow_eq_of_agree (fun j _ _ => by rw [f10 j (by omega), f9 j (by omega)])
  have h10rh : natOfWindow w10 rh p = 16 * c1 + 4 * c3 + c5 := by
    rw [← hvh]; exact natOfWindow_eq_of_agree (fun j _ _ => by rw [f10 j (by omega), f9 j (by omega)])
  obtain ⟨s11, f11, v11⟩ := subInW_exact p w10 rh q0 (q0 + p) (rh + p) p rfl rfl (Nat.le_refl _)
    (by rw [s10]; omega) (by rw [s10]; omega) (by omega) (by rw [h10q0, h10rh]; omega)
  generalize subInW w10 rh q0 (q0 + p) (rh + p) 0 = w11 at s11 f11 v11 ⊢
  rw [s10] at s11; rw [h10q0, h10rh] at v11
  obtain ⟨s12, f12, v12⟩ := divExact3InW_spec p w11 rh (rh + p) rfl (by rw [s11]; omega) (by rw [v11]; omega)
  generalize divExact3InW w11 rh (rh + p) = w12 at s12 f12 v12 ⊢
  rw [s11] at s12; rw [v11] at v12
  have h12W2 : natOfWindow w12 rh p = 5 * c1 + c3 := by omega
  have h12q0 : natOfWindow w12 q0 p = c1 + c3 + c5 := by
    rw [← h10q0]; exact natOfWindow_eq_of_agree (fun j _ _ => by rw [f12 j (by omega), f11 j (by omega)])
  obtain ⟨s13, f13, v13⟩ := lshW_spec p w12 t1 q0 (q0 + p) 2 0 (by omega) (by decide) (by decide)
    (by rw [s12]; omega) (by rw [s12]; omega) (by omega)
  generalize lshW w12 t1 q0 (q0 + p) 2 0 = w13 at s13 f13 v13 ⊢
  rw [s12] at s13; rw [h12q0, UInt64.toNat_zero, Nat.add_zero] at v13
  change natOfWindow w13 t1 (p + 1) = (c1 + c3 + c5) * 4 at v13
  have h13q0 : natOfWindow w13 q0 p = c1 + c3 + c5 := by
    rw [← h12q0]; exact natOfWindow_eq_of_agree (fun j _ _ => f13 j (by omega))
  have hP1 : (2 ^ 64) ^ p < (2 ^ 64) ^ (p + 1) := by
    rw [Nat.pow_succ]
    have hm := Nat.mul_lt_mul_of_pos_left (show 1 < 2 ^ 64 by decide) (Nat.pow_pos (Nat.two_pow_pos 64) (n := p))
    rw [Nat.mul_one] at hm; exact hm
  obtain ⟨s14, f14, v14⟩ := addInW_exact p w13 t1 q0 (q0 + p) (t1 + p + 1) (p + 1) rfl (by omega)
    (Nat.le_succ p) (by rw [s13]; omega) (by rw [s13]; omega) (by omega) (by rw [v13, h13q0]; omega)
  generalize addInW w13 t1 q0 (q0 + p) (t1 + p + 1) 0 = w14 at s14 f14 v14 ⊢
  rw [s13] at s14; rw [v13, h13q0] at v14
  have h14W1 : natOfWindow w14 q2 p = c3 + 5 * c5 := by
    rw [← h10W1]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f14 j (by omega), f13 j (by omega), f12 j (by omega), f11 j (by omega)])
  obtain ⟨s15, f15, v15⟩ := subInW_exact p w14 t1 q2 (q2 + p) (t1 + p + 1) (p + 1) rfl (by omega)
    (Nat.le_succ p) (by rw [s14]; omega) (by rw [s14]; omega) (by omega) (by rw [v14, h14W1]; omega)
  generalize subInW w14 t1 q2 (q2 + p) (t1 + p + 1) 0 = w15 at s15 f15 v15 ⊢
  rw [s14] at s15; rw [v14, h14W1] at v15
  have h15W2 : natOfWindow w15 rh p = 5 * c1 + c3 := by
    rw [← h12W2]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f15 j (by omega), f14 j (by omega), f13 j (by omega)])
  obtain ⟨s16, f16, v16⟩ := subInW_exact p w15 t1 rh (rh + p) (t1 + p + 1) (p + 1) rfl (by omega)
    (Nat.le_succ p) (by rw [s15]; omega) (by rw [s15]; omega) (by omega) (by rw [v15, h15W2]; omega)
  generalize subInW w15 t1 rh (rh + p) (t1 + p + 1) 0 = w16 at s16 f16 v16 ⊢
  rw [s15] at s16; rw [v15, h15W2] at v16
  obtain ⟨s17, f17, v17⟩ := divExact3InW_spec (p + 1) w16 t1 (t1 + p + 1) (by omega)
    (by rw [s16]; omega) (by rw [v16]; omega)
  generalize divExact3InW w16 t1 (t1 + p + 1) = w17 at s17 f17 v17 ⊢
  rw [s16] at s17; rw [v16] at v17
  have h17c3_hi : natOfWindow w17 t1 (p + 1) = c3 := by omega
  have h17c3 : natOfWindow w17 t1 p = c3 := by
    rw [natOfWindow_low_of_lt w17 t1 p (p + 1) (Nat.le_succ p) (by rw [h17c3_hi]; omega), h17c3_hi]
  have h17W1 : natOfWindow w17 q2 p = c3 + 5 * c5 := by
    rw [← h14W1]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f17 j (by omega), f16 j (by omega), f15 j (by omega)])
  obtain ⟨s18, f18, v18⟩ := subInW_exact p w17 q2 t1 (t1 + p) (q2 + p) p rfl rfl (Nat.le_refl _)
    (by rw [s17]; omega) (by rw [s17]; omega) (by omega) (by rw [h17W1, h17c3]; omega)
  generalize subInW w17 q2 t1 (t1 + p) (q2 + p) 0 = w18 at s18 f18 v18 ⊢
  rw [s17] at s18; rw [h17W1, h17c3] at v18
  obtain ⟨s19, f19, v19⟩ := divExact5InW_spec p w18 q2 (q2 + p) rfl (by rw [s18]; omega)
    (by rw [v18]; omega)
  generalize divExact5InW w18 q2 (q2 + p) = w19 at s19 f19 v19 ⊢
  rw [s18] at s19; rw [v18] at v19
  have h19c5 : natOfWindow w19 q2 p = c5 := by omega
  have h19q0 : natOfWindow w19 q0 p = c1 + c3 + c5 := by
    rw [← h13q0]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f19 j (by omega), f18 j (by omega), f17 j (by omega), f16 j (by omega),
        f15 j (by omega), f14 j (by omega)])
  have h19c3 : natOfWindow w19 t1 p = c3 := by
    rw [← h17c3]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f19 j (by omega), f18 j (by omega)])
  obtain ⟨s20, f20, v20⟩ := subInW_exact p w19 q0 t1 (t1 + p) (q0 + p) p rfl rfl (Nat.le_refl _)
    (by rw [s19]; omega) (by rw [s19]; omega) (by omega) (by rw [h19q0, h19c3]; omega)
  generalize subInW w19 q0 t1 (t1 + p) (q0 + p) 0 = w20 at s20 f20 v20 ⊢
  rw [s19] at s20; rw [h19q0, h19c3] at v20
  have h20c5 : natOfWindow w20 q2 p = c5 := by
    rw [← h19c5]; exact natOfWindow_eq_of_agree (fun j _ _ => f20 j (by omega))
  obtain ⟨s21, f21, v21⟩ := subInW_exact p w20 q0 q2 (q2 + p) (q0 + p) p rfl rfl (Nat.le_refl _)
    (by rw [s20]; omega) (by rw [s20]; omega) (by omega) (by rw [v20, h20c5]; omega)
  generalize subInW w20 q0 q2 (q2 + p) (q0 + p) 0 = w21 at s21 f21 v21 ⊢
  rw [s20] at s21; rw [v20, h20c5] at v21
  have h21c3 : natOfWindow w21 t1 p = c3 := by
    rw [← h19c3]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f21 j (by omega), f20 j (by omega)])
  obtain ⟨s22, f22, v22⟩ := copyW_spec p w21 rh t1 (t1 + p) (by omega) (by rw [s21]; omega)
    (by rw [s21]; omega) (by omega)
  generalize copyW w21 rh t1 (t1 + p) = w22 at s22 f22 v22 ⊢
  rw [s21] at s22; rw [h21c3] at v22
  have hkeep : ∀ j, j < t1 ∨ (t1 + p + 1 ≤ j ∧ j < q0) ∨ (q0 + p ≤ j ∧ j < q2) ∨
      (q2 + p ≤ j ∧ j < rh) ∨ rh + p ≤ j → limbAt w22 j = limbAt w8 j := by
    intro j hj
    rw [f22 j (by omega), f21 j (by omega), f20 j (by omega), f19 j (by omega),
      f18 j (by omega), f17 j (by omega), f16 j (by omega), f15 j (by omega),
      f14 j (by omega), f13 j (by omega), f12 j (by omega), f11 j (by omega),
      f10 j (by omega), f9 j (by omega)]
  refine ⟨s22, ?_, ?_, ?_, ?_, ?_, v22⟩
  · intro j hj; exact hkeep j (by omega)
  · rw [← hp0]; exact natOfWindow_eq_of_agree (fun j _ _ => hkeep j (by omega))
  · rw [show natOfWindow w22 q0 p = natOfWindow w21 q0 p from
      natOfWindow_eq_of_agree (fun j _ _ => f22 j (by omega)), v21]; omega
  · rw [← hp2]; exact natOfWindow_eq_of_agree (fun j _ _ => hkeep j (by omega))
  · rw [← h20c5]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f22 j (by omega), f21 j (by omega)])

/-- **`toom4InterpOdd` solves `(c₁, c₃, c₅)`** from `(c₂, D₁, c₄, U₂, rₕ)`. -/
private theorem toom4InterpOdd_spec (w : Array UInt64) (d k l6 r t1 : Nat)
    (c0 c1 c2 c3 c4 c5 c6 : Nat)
    (hl6 : l6 ≤ 2 * k) (hd : d + 6 * k + l6 ≤ t1)
    (ht1r : t1 + (2 * k + 2) + 1 ≤ r) (hw : r + 5 * (2 * k + 2) ≤ w.size)
    (hc0 : natOfWindow w d (2 * k) = c0) (hc6 : natOfWindow w (d + 6 * k) l6 = c6)
    (hp0 : natOfWindow w r (2 * k + 2) = c2)
    (hq0 : natOfWindow w (r + (2 * k + 2)) (2 * k + 2) = c1 + c3 + c5)
    (hp2 : natOfWindow w (r + 2 * (2 * k + 2)) (2 * k + 2) = c4)
    (hq2 : natOfWindow w (r + 3 * (2 * k + 2)) (2 * k + 2) = c1 + 4 * c3 + 16 * c5)
    (hrh : natOfWindow w (r + 4 * (2 * k + 2)) (2 * k + 2) =
      64 * c0 + 32 * c1 + 16 * c2 + 8 * c3 + 4 * c4 + 2 * c5 + c6)
    (hbound : 256 * (c0 + c1 + c2 + c3 + c4 + c5 + c6) < (2 ^ 64) ^ (2 * k + 2)) :
    let p := 2 * k + 2
    let w' := toom4InterpOdd w d k l6 r t1
    w'.size = w.size ∧
    (∀ j, j < t1 ∨ (t1 + p + 1 ≤ j ∧ j < r) ∨ r + 5 * p ≤ j → limbAt w' j = limbAt w j) ∧
    natOfWindow w' r p = c2 ∧
    natOfWindow w' (r + p) p = c1 ∧
    natOfWindow w' (r + 2 * p) p = c4 ∧
    natOfWindow w' (r + 3 * p) p = c5 ∧
    natOfWindow w' (r + 4 * p) p = c3 := by
  dsimp only
  rw [toom4InterpOdd_eq_phases]
  obtain ⟨s1, f1, vvh⟩ := interpOddVh_spec w d k l6 r t1 c0 c1 c2 c3 c4 c5 c6
    hl6 hd ht1r hw hc0 hc6 hp0 hp2 hrh hbound
  generalize interpOddVh w d k l6 r t1 = w8 at s1 f1 vvh ⊢
  have h8p0 : natOfWindow w8 r (2 * k + 2) = c2 := by
    rw [← hp0]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by omega))
  have h8q0 : natOfWindow w8 (r + (2 * k + 2)) (2 * k + 2) = c1 + c3 + c5 := by
    rw [← hq0]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by omega))
  have h8p2 : natOfWindow w8 (r + 2 * (2 * k + 2)) (2 * k + 2) = c4 := by
    rw [← hp2]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by omega))
  have h8q2 : natOfWindow w8 (r + 3 * (2 * k + 2)) (2 * k + 2) = c1 + 4 * c3 + 16 * c5 := by
    rw [← hq2]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by omega))
  obtain ⟨s2, f2, o2, o1, o4, o5, o3⟩ := interpOddSolve_spec w8 k r t1 c1 c2 c3 c4 c5
    ht1r (by rw [s1]; exact hw) h8p0 h8q0 h8p2 h8q2 vvh (by omega)
  exact ⟨by rw [s2, s1], fun j hj => by rw [f2 j hj, f1 j (by omega)], o2, o1, o4, o5, o3⟩

/-! ## `toom4Combine` specification -/

set_option maxHeartbeats 1200000 in
/-- **`toom4Combine` recombines `c₀..c₆` into `w[d, n + m)`**. -/
private theorem toom4Combine_spec (w : Array UInt64) (d n m k r : Nat)
    (c0 c1 c2 c3 c4 c5 c6 : Nat)
    (hk : 1 ≤ k) (hnm : 6 * k + 2 ≤ n + m) (hd : d + n + m ≤ r)
    (hw : r + 5 * (2 * k + 2) ≤ w.size)
    (hc0 : natOfWindow w d (2 * k) = c0) (hc6 : natOfWindow w (d + 6 * k) (n + m - 6 * k) = c6)
    (hc2 : natOfWindow w r (2 * k + 2) = c2)
    (hc1 : natOfWindow w (r + (2 * k + 2)) (2 * k + 2) = c1)
    (hc4 : natOfWindow w (r + 2 * (2 * k + 2)) (2 * k + 2) = c4)
    (hc5 : natOfWindow w (r + 3 * (2 * k + 2)) (2 * k + 2) = c5)
    (hc3 : natOfWindow w (r + 4 * (2 * k + 2)) (2 * k + 2) = c3)
    (hAB : let X := (2 ^ 64) ^ k
      c0 + X * c1 + X * X * c2 + X * X * X * c3 + X * X * X * X * c4 +
        X * X * X * X * X * c5 + X * X * X * X * X * X * c6 < (2 ^ 64) ^ (n + m)) :
    let X := (2 ^ 64) ^ k
    let w' := toom4Combine w d n m k r
    w'.size = w.size ∧
    (∀ j, j < d ∨ d + (n + m) ≤ j → limbAt w' j = limbAt w j) ∧
    natOfWindow w' d (n + m) =
      c0 + X * c1 + X * X * c2 + X * X * X * c3 + X * X * X * X * c4 +
        X * X * X * X * X * c5 + X * X * X * X * X * X * c6 := by
  unfold toom4Combine
  dsimp only at hAB ⊢
  generalize hp' : 2 * k + 2 = p at *
  generalize he' : d + n + m = e at *
  generalize hq0' : r + p = q0 at *
  generalize hp2' : r + 2 * p = p2 at *
  generalize hq2' : r + 3 * p = q2 at *
  generalize hrh' : r + 4 * p = rh at *
  generalize hmp' : min p (n + m - 5 * k) = mp at *
  generalize hX : (2 ^ 64) ^ k = X at hAB ⊢
  have hX2 : (2 ^ 64) ^ (2 * k) = X * X := by rw [← hX, ← Nat.pow_add, show k + k = 2 * k by omega]
  have hX3 : (2 ^ 64) ^ (3 * k) = X * X * X := by rw [← hX, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hX4 : (2 ^ 64) ^ (4 * k) = X * X * X * X := by
    rw [show 4 * k = 2 * k + 2 * k by omega, Nat.pow_add, hX2]; ac_rfl
  have hX5 : (2 ^ 64) ^ (5 * k) = X * X * X * X * X := by
    rw [show 5 * k = 4 * k + k by omega, Nat.pow_add, hX4, hX]
  have hX6 : (2 ^ 64) ^ (6 * k) = X * X * X * X * X * X := by
    rw [show 6 * k = 4 * k + 2 * k by omega, Nat.pow_add, hX4, hX2]; ac_rfl
  have hBn : (2 ^ 64) ^ (n + m) = X * (2 ^ 64) ^ (n + m - k) := by
    rw [← hX, ← Nat.pow_add, show k + (n + m - k) = n + m by omega]
  have hB3 : (2 ^ 64) ^ (n + m) = (X * X * X) * (2 ^ 64) ^ (n + m - 3 * k) := by
    rw [← hX3, ← Nat.pow_add, show 3 * k + (n + m - 3 * k) = n + m by omega]
  have hB4 : (2 ^ 64) ^ (n + m) = (X * X * X * X) * (2 ^ 64) ^ (n + m - 4 * k) := by
    rw [← hX4, ← Nat.pow_add, show 4 * k + (n + m - 4 * k) = n + m by omega]
  have hB5 : (2 ^ 64) ^ (n + m) = (X * X * X * X * X) * (2 ^ 64) ^ (n + m - 5 * k) := by
    rw [← hX5, ← Nat.pow_add, show 5 * k + (n + m - 5 * k) = n + m by omega]
  have hB6 : (2 ^ 64) ^ (n + m) = (X * X * X * X * X * X) * (2 ^ 64) ^ (n + m - 6 * k) := by
    rw [← hX6, ← Nat.pow_add, show 6 * k + (n + m - 6 * k) = n + m by omega]
  -- Split c2 = L2 + X^2 * H2, c4 = L4 + X^2 * H4
  have hc2s := natOfWindow_add w r (2 * k) 2
  rw [show 2 * k + 2 = p by t4omega, hc2, hX2] at hc2s
  have hc4s := natOfWindow_add w p2 (2 * k) 2
  rw [show 2 * k + 2 = p by t4omega, hc4, hX2] at hc4s
  generalize hL2 : natOfWindow w r (2 * k) = L2 at hc2s
  generalize hH2 : natOfWindow w (r + 2 * k) 2 = H2 at hc2s
  generalize hL4 : natOfWindow w p2 (2 * k) = L4 at hc4s
  generalize hH4 : natOfWindow w (p2 + 2 * k) 2 = H4 at hc4s
  -- 1. copy low 2k of c2 into d + 2k
  obtain ⟨s1, f1, v1⟩ := copyW_spec (2 * k) w (d + 2 * k) r (r + 2 * k) rfl (by t4omega) (by t4omega) (by t4omega)
  generalize copyW w (d + 2 * k) r (r + 2 * k) = w1 at s1 f1 v1 ⊢
  rw [hL2] at v1
  -- 2. copy low 2k of c4 into d + 4k
  obtain ⟨s2, f2, v2⟩ := copyW_spec (2 * k) w1 (d + 4 * k) p2 (p2 + 2 * k) rfl
    (by rw [s1]; t4omega) (by rw [s1]; t4omega) (by t4omega)
  generalize copyW w1 (d + 4 * k) p2 (p2 + 2 * k) = w2 at s2 f2 v2 ⊢
  rw [s1] at s2
  have h2L4 : natOfWindow w1 p2 (2 * k) = L4 := by
    rw [← hL4]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by t4omega))
  rw [h2L4] at v2
  have h2dst : natOfWindow w2 d (n + m) = c0 + X * X * L2 + X * X * X * X * L4 +
      X * X * X * X * X * X * c6 := by
    have a1 := natOfWindow_add w2 d (2 * k) (2 * k + (2 * k + (n + m - 6 * k)))
    have a2 := natOfWindow_add w2 (d + 2 * k) (2 * k) (2 * k + (n + m - 6 * k))
    have a3 := natOfWindow_add w2 (d + 4 * k) (2 * k) (n + m - 6 * k)
    rw [show 2 * k + (2 * k + (2 * k + (n + m - 6 * k))) = n + m by t4omega] at a1
    rw [show d + 2 * k + 2 * k = d + 4 * k by t4omega] at a2
    rw [show d + 4 * k + 2 * k = d + 6 * k by t4omega] at a3
    have d0 : natOfWindow w2 d (2 * k) = c0 := by
      rw [← hc0]; exact natOfWindow_eq_of_agree (fun j _ _ => by rw [f2 j (by t4omega), f1 j (by t4omega)])
    have d2 : natOfWindow w2 (d + 2 * k) (2 * k) = L2 := by
      rw [← v1]; exact natOfWindow_eq_of_agree (fun j _ _ => f2 j (by t4omega))
    have d6 : natOfWindow w2 (d + 6 * k) (n + m - 6 * k) = c6 := by
      rw [← hc6]; exact natOfWindow_eq_of_agree (fun j _ _ => by rw [f2 j (by t4omega), f1 j (by t4omega)])
    rw [a1, a2, a3, d0, d2, v2, d6, hX2]
    simp only [Nat.mul_add]
    have e4 : X * X * (X * X * L4) = X * X * X * X * L4 := by ac_rfl
    have e6 : X * X * (X * X * (X * X * c6)) = X * X * X * X * X * X * c6 := by ac_rfl
    rw [e4, e6]; omega
  -- 3. add H2 at d + 4k
  have h2H2 : natOfWindow w2 (r + 2 * k) 2 = H2 := by
    rw [← hH2]; exact natOfWindow_eq_of_agree (fun j _ _ => by rw [f2 j (by t4omega), f1 j (by t4omega)])
  have hs_d4 := natOfWindow_add w2 d (4 * k) (n + m - 4 * k)
  rw [show 4 * k + (n + m - 4 * k) = n + m by t4omega, h2dst, hX4] at hs_d4
  have hfit3 : natOfWindow w2 (d + 4 * k) (n + m - 4 * k) + natOfWindow w2 (r + 2 * k) 2 <
      (2 ^ 64) ^ (n + m - 4 * k) := by
    rw [h2H2]; apply Nat.lt_of_mul_lt_mul_left (a := X * X * X * X); rw [← hB4, Nat.mul_add]
    have : X * X * X * X * H2 = X * X * (X * X * H2) := by ac_rfl
    have : X * X * c2 = X * X * L2 + X * X * (X * X * H2) := by rw [hc2s, Nat.mul_add]
    have : X * X * X * X * L4 ≤ X * X * X * X * c4 := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨s3, f3, v3⟩ := addInW_exact 2 w2 (d + 4 * k) (r + 2 * k) q0 e (n + m - 4 * k)
    (by t4omega) (by t4omega) (by t4omega) (by rw [s2]; t4omega) (by rw [s2]; t4omega) (by t4omega) hfit3
  generalize addInW w2 (d + 4 * k) (r + 2 * k) q0 e 0 = w3 at s3 f3 v3 ⊢
  rw [s2] at s3; rw [h2H2] at v3
  have h3dst : natOfWindow w3 d (n + m) = c0 + X * X * c2 + X * X * X * X * L4 +
      X * X * X * X * X * X * c6 := by
    have hs := natOfWindow_add w3 d (4 * k) (n + m - 4 * k)
    rw [show 4 * k + (n + m - 4 * k) = n + m by t4omega, v3, hX4] at hs
    have hlo : natOfWindow w3 d (4 * k) = natOfWindow w2 d (4 * k) :=
      natOfWindow_eq_of_agree (fun j _ _ => f3 j (by t4omega))
    rw [hs, hlo, Nat.mul_add, hc2s, Nat.mul_add]
    have : X * X * X * X * H2 = X * X * (X * X * H2) := by ac_rfl
    omega
  -- 4. add H4 at d + 6k
  have h3H4 : natOfWindow w3 (p2 + 2 * k) 2 = H4 := by
    rw [← hH4]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f3 j (by t4omega), f2 j (by t4omega), f1 j (by t4omega)])
  have hs_d6 := natOfWindow_add w3 d (6 * k) (n + m - 6 * k)
  rw [show 6 * k + (n + m - 6 * k) = n + m by t4omega, h3dst, hX6] at hs_d6
  have hfit4 : natOfWindow w3 (d + 6 * k) (n + m - 6 * k) + natOfWindow w3 (p2 + 2 * k) 2 <
      (2 ^ 64) ^ (n + m - 6 * k) := by
    rw [h3H4]; apply Nat.lt_of_mul_lt_mul_left (a := X * X * X * X * X * X); rw [← hB6, Nat.mul_add]
    have : X * X * X * X * X * X * H4 = X * X * X * X * (X * X * H4) := by ac_rfl
    have : X * X * X * X * c4 = X * X * X * X * L4 + X * X * X * X * (X * X * H4) := by
      rw [hc4s, Nat.mul_add]
    omega
  obtain ⟨s4, f4, v4⟩ := addInW_exact 2 w3 (d + 6 * k) (p2 + 2 * k) (p2 + p) e (n + m - 6 * k)
    (by t4omega) (by t4omega) (by t4omega) (by rw [s3]; t4omega) (by rw [s3]; t4omega) (by t4omega) hfit4
  generalize addInW w3 (d + 6 * k) (p2 + 2 * k) (p2 + p) e 0 = w4 at s4 f4 v4 ⊢
  rw [s3] at s4; rw [h3H4] at v4
  have h4dst : natOfWindow w4 d (n + m) = c0 + X * X * c2 + X * X * X * X * c4 +
      X * X * X * X * X * X * c6 := by
    have hs := natOfWindow_add w4 d (6 * k) (n + m - 6 * k)
    rw [show 6 * k + (n + m - 6 * k) = n + m by t4omega, v4, hX6] at hs
    have hlo : natOfWindow w4 d (6 * k) = natOfWindow w3 d (6 * k) :=
      natOfWindow_eq_of_agree (fun j _ _ => f4 j (by t4omega))
    rw [hs, hlo, Nat.mul_add, hc4s, Nat.mul_add]
    have : X * X * X * X * X * X * H4 = X * X * X * X * (X * X * H4) := by ac_rfl
    omega
  have h4_keep : ∀ off len, r ≤ off → natOfWindow w4 off len = natOfWindow w off len := fun off len h =>
    natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f4 j (by t4omega), f3 j (by t4omega), f2 j (by t4omega), f1 j (by t4omega)])
  -- 5. add c1 at d + k
  have h4c1 : natOfWindow w4 q0 p = c1 := by rw [h4_keep q0 p (by t4omega), hc1]
  have hs_d1 := natOfWindow_add w4 d k (n + m - k)
  rw [show k + (n + m - k) = n + m by t4omega, h4dst, hX] at hs_d1
  have hfit5 : natOfWindow w4 (d + k) (n + m - k) + natOfWindow w4 q0 p < (2 ^ 64) ^ (n + m - k) := by
    rw [h4c1]; apply Nat.lt_of_mul_lt_mul_left (a := X); rw [← hBn, Nat.mul_add]; omega
  obtain ⟨s5, f5, v5⟩ := addInW_exact p w4 (d + k) q0 (q0 + p) e (n + m - k) rfl (by t4omega)
    (by t4omega) (by rw [s4]; t4omega) (by rw [s4]; t4omega) (by t4omega) hfit5
  generalize addInW w4 (d + k) q0 (q0 + p) e 0 = w5 at s5 f5 v5 ⊢
  rw [s4] at s5; rw [h4c1] at v5
  have h5dst : natOfWindow w5 d (n + m) = c0 + X * c1 + X * X * c2 + X * X * X * X * c4 +
      X * X * X * X * X * X * c6 := by
    have hs := natOfWindow_add w5 d k (n + m - k)
    rw [show k + (n + m - k) = n + m by t4omega, v5, hX] at hs
    have hlo : natOfWindow w5 d k = natOfWindow w4 d k :=
      natOfWindow_eq_of_agree (fun j _ _ => f5 j (by t4omega))
    rw [hs, hlo, Nat.mul_add]; omega
  -- 6. add c3 at d + 3k
  have h5c3 : natOfWindow w5 rh p = c3 := by
    rw [← hc3, ← h4_keep rh p (by t4omega)]; exact natOfWindow_eq_of_agree (fun j _ _ => f5 j (by t4omega))
  have hs_d3 := natOfWindow_add w5 d (3 * k) (n + m - 3 * k)
  rw [show 3 * k + (n + m - 3 * k) = n + m by t4omega, h5dst, hX3] at hs_d3
  have hfit6 : natOfWindow w5 (d + 3 * k) (n + m - 3 * k) + natOfWindow w5 rh p <
      (2 ^ 64) ^ (n + m - 3 * k) := by
    rw [h5c3]; apply Nat.lt_of_mul_lt_mul_left (a := X * X * X); rw [← hB3, Nat.mul_add]; omega
  obtain ⟨s6, f6, v6⟩ := addInW_exact p w5 (d + 3 * k) rh (rh + p) e (n + m - 3 * k) rfl (by t4omega)
    (by t4omega) (by rw [s5]; t4omega) (by rw [s5]; t4omega) (by t4omega) hfit6
  generalize addInW w5 (d + 3 * k) rh (rh + p) e 0 = w6 at s6 f6 v6 ⊢
  rw [s5] at s6; rw [h5c3] at v6
  have h6dst : natOfWindow w6 d (n + m) = c0 + X * c1 + X * X * c2 + X * X * X * c3 +
      X * X * X * X * c4 + X * X * X * X * X * X * c6 := by
    have hs := natOfWindow_add w6 d (3 * k) (n + m - 3 * k)
    rw [show 3 * k + (n + m - 3 * k) = n + m by t4omega, v6, hX3] at hs
    have hlo : natOfWindow w6 d (3 * k) = natOfWindow w5 d (3 * k) :=
      natOfWindow_eq_of_agree (fun j _ _ => f6 j (by t4omega))
    rw [hs, hlo, Nat.mul_add]; omega
  -- 7. add c5 (low min p (n + m - 5k) limbs) at d + 5k
  have h6c5 : natOfWindow w6 q2 p = c5 := by
    rw [← hc5, ← h4_keep q2 p (by t4omega)]
    exact natOfWindow_eq_of_agree (fun j _ _ => by rw [f6 j (by t4omega), f5 j (by t4omega)])
  have hc5b : c5 < (2 ^ 64) ^ mp := by
    rw [← hmp']
    rcases Nat.le_total p (n + m - 5 * k) with h | h
    · rw [Nat.min_eq_left h, ← hc5]; exact natOfWindow_lt w q2 p
    · rw [Nat.min_eq_right h]; apply Nat.lt_of_mul_lt_mul_left (a := X * X * X * X * X)
      rw [← hB5]; omega
  have h6c5' : natOfWindow w6 q2 mp = c5 := by
    rw [natOfWindow_low_of_lt w6 q2 mp p (by rw [← hmp']; exact Nat.min_le_left _ _) (by rw [h6c5]; exact hc5b), h6c5]
  have hs_d5 := natOfWindow_add w6 d (5 * k) (n + m - 5 * k)
  rw [show 5 * k + (n + m - 5 * k) = n + m by t4omega, h6dst, hX5] at hs_d5
  have hfit7 : natOfWindow w6 (d + 5 * k) (n + m - 5 * k) +
      natOfWindow w6 q2 mp < (2 ^ 64) ^ (n + m - 5 * k) := by
    rw [h6c5']; apply Nat.lt_of_mul_lt_mul_left (a := X * X * X * X * X); rw [← hB5, Nat.mul_add]; omega
  obtain ⟨s7, f7, v7⟩ := addInW_exact mp w6 (d + 5 * k) q2
    (q2 + mp) e (n + m - 5 * k) rfl (by t4omega) (by rw [← hmp']; exact Nat.min_le_right _ _)
    (by rw [s6]; t4omega) (by rw [s6]; have := Nat.min_le_left p (n + m - 5 * k); t4omega) (by t4omega) hfit7
  generalize addInW w6 (d + 5 * k) q2 (q2 + mp) e 0 = w7 at s7 f7 v7 ⊢
  rw [s6] at s7; rw [h6c5'] at v7
  refine ⟨s7, ?_, ?_⟩
  · intro j hj
    rw [f7 j (by t4omega), f6 j (by t4omega), f5 j (by t4omega), f4 j (by t4omega),
      f3 j (by t4omega), f2 j (by t4omega), f1 j (by t4omega)]
  · have hs := natOfWindow_add w7 d (5 * k) (n + m - 5 * k)
    rw [show 5 * k + (n + m - 5 * k) = n + m by t4omega, v7, hX5] at hs
    have hlo : natOfWindow w7 d (5 * k) = natOfWindow w6 d (5 * k) :=
      natOfWindow_eq_of_agree (fun j _ _ => f7 j (by t4omega))
    rw [hs, hlo, Nat.mul_add]; omega

/-! ## Toom-4 node finish & main theorems -/

set_option maxHeartbeats 2000000 in
private theorem toom4Node_finish (w wEnd : Array UInt64) (d a b n m s k r : Nat)
    (same1 same2 : Bool) (A0 A1 A2 A3 B0 B1 B2 B3 : Nat)
    (hsEnd : wEnd.size = w.size)
    (hfEnd : ∀ j, j < s → (j < d ∨ d + (n + m) ≤ j) → limbAt wEnd j = limbAt w j)
    (hpos : 0 < (2 ^ 64) ^ k) (hk1 : 1 ≤ k) (hnm : m ≤ n) (ck : 3 * k < m) (hn4 : n ≤ 4 * k)
    (hd : d + (n + m) ≤ s) (hr : s + 10 * (k + 1) + 4 ≤ r ∨ (n = m ∧ r = s + 5 * (k + 1)))
    (cs : r + 5 * (2 * k + 2) ≤ w.size)
    (hA0 : A0 < (2 ^ 64) ^ k) (hA1 : A1 < (2 ^ 64) ^ k) (hA2 : A2 < (2 ^ 64) ^ k)
    (hA3 : A3 < (2 ^ 64) ^ k)
    (hB0 : B0 < (2 ^ 64) ^ k) (hB1 : B1 < (2 ^ 64) ^ k) (hB2 : B2 < (2 ^ 64) ^ k)
    (hB3 : B3 < (2 ^ 64) ^ k)
    (hAval : natOfWindow w a n = A0 + (2 ^ 64) ^ k * A1 + (2 ^ 64) ^ k * (2 ^ 64) ^ k * A2 +
      (2 ^ 64) ^ k * (2 ^ 64) ^ k * (2 ^ 64) ^ k * A3)
    (hBval : natOfWindow w b m = B0 + (2 ^ 64) ^ k * B1 + (2 ^ 64) ^ k * (2 ^ 64) ^ k * B2 +
      (2 ^ 64) ^ k * (2 ^ 64) ^ k * (2 ^ 64) ^ k * B3)
    (hc0w : natOfWindow wEnd d (2 * k) = A0 * B0)
    (hc6w : natOfWindow wEnd (d + 6 * k) (n - 3 * k + (m - 3 * k)) = A3 * B3)
    (hp1 : natOfWindow wEnd r (2 * k + 2) = ((A0 + A2) + (A1 + A3)) * ((B0 + B2) + (B1 + B3)))
    (hm1 : natOfWindow wEnd (r + (2 * k + 2)) (2 * k + 2) = adiff (A0 + A2) (A1 + A3) * adiff (B0 + B2) (B1 + B3))
    (hsame1 : same1 = (decide (A0 + A2 < A1 + A3) == decide (B0 + B2 < B1 + B3)))
    (hp2 : natOfWindow wEnd (r + 2 * (2 * k + 2)) (2 * k + 2) =
      ((A0 + 4 * A2) + (2 * A1 + 8 * A3)) * ((B0 + 4 * B2) + (2 * B1 + 8 * B3)))
    (hm2 : natOfWindow wEnd (r + 3 * (2 * k + 2)) (2 * k + 2) =
      adiff (A0 + 4 * A2) (2 * A1 + 8 * A3) * adiff (B0 + 4 * B2) (2 * B1 + 8 * B3))
    (hsame2 : same2 = (decide (A0 + 4 * A2 < 2 * A1 + 8 * A3) == decide (B0 + 4 * B2 < 2 * B1 + 8 * B3)))
    (hrh : natOfWindow wEnd (r + 4 * (2 * k + 2)) (2 * k + 2) =
      (8 * A0 + 4 * A1 + 2 * A2 + A3) * (8 * B0 + 4 * B1 + 2 * B2 + B3)) :
    MulPost w (toom4Combine (toom4Interp wEnd d k (n - 3 * k + (m - 3 * k)) r s
      (s + (2 * k + 2) + 1) same1 same2) d n m k r) d a b n m s := by
  generalize hX : (2 ^ 64) ^ k = X at hpos hA0 hA1 hA2 hA3 hB0 hB1 hB2 hB3 hAval hBval ⊢
  generalize hp : 2 * k + 2 = p at *
  have hB : 1000 < (2 : Nat) ^ 64 := two_pow_64_gt_1000
  have hP : (2 ^ 64) ^ p = X * X * (2 ^ 64 * 2 ^ 64) := by
    rw [← hp, show 2 * k + 2 = k + k + 2 by omega, Nat.pow_add, Nat.pow_add, hX, Nat.pow_succ, Nat.pow_one]
  let c0 := A0 * B0
  let c1 := A0 * B1 + A1 * B0
  let c2 := A0 * B2 + A1 * B1 + A2 * B0
  let c3 := A0 * B3 + A1 * B2 + A2 * B1 + A3 * B0
  let c4 := A1 * B3 + A2 * B2 + A3 * B1
  let c5 := A2 * B3 + A3 * B2
  let c6 := A3 * B3
  have he1 := toom4_evenodd_1 A0 A1 A2 A3 B0 B1 B2 B3
  have he2 := toom4_evenodd_2 A0 A1 A2 A3 B0 B1 B2 B3
  have hs1 := toom4_eval_signed (A0 + A2) (A1 + A3) (B0 + B2) (B1 + B3)
  have hs2 := toom4_eval_signed (A0 + 4 * A2) (2 * A1 + 8 * A3) (B0 + 4 * B2) (2 * B1 + 8 * B3)
  have hp1_eq : ((A0 + A2) + (A1 + A3)) * ((B0 + B2) + (B1 + B3)) =
      c0 + c1 + c2 + c3 + c4 + c5 + c6 := by
    have h := toom4_poly_ident A0 A1 A2 A3 B0 B1 B2 B3 1
    rw [show A0 + 1 * A1 + 1 * 1 * A2 + 1 * 1 * 1 * A3 = (A0 + A2) + (A1 + A3) by omega,
        show B0 + 1 * B1 + 1 * 1 * B2 + 1 * 1 * 1 * B3 = (B0 + B2) + (B1 + B3) by omega] at h
    dsimp only [c0, c1, c2, c3, c4, c5, c6]
    simpa only [Nat.one_mul] using h
  have hp2_eq : ((A0 + 4 * A2) + (2 * A1 + 8 * A3)) * ((B0 + 4 * B2) + (2 * B1 + 8 * B3)) =
      c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6 := by
    have h := toom4_poly_ident A0 A1 A2 A3 B0 B1 B2 B3 2
    rw [show A0 + 2 * A1 + 2 * 2 * A2 + 2 * 2 * 2 * A3 = (A0 + 4 * A2) + (2 * A1 + 8 * A3) by omega,
        show B0 + 2 * B1 + 2 * 2 * B2 + 2 * 2 * 2 * B3 = (B0 + 4 * B2) + (2 * B1 + 8 * B3) by omega] at h
    dsimp only [c0, c1, c2, c3, c4, c5, c6]
    rw [h]
  have hrh_eq : (8 * A0 + 4 * A1 + 2 * A2 + A3) * (8 * B0 + 4 * B1 + 2 * B2 + B3) =
      64 * c0 + 32 * c1 + 16 * c2 + 8 * c3 + 4 * c4 + 2 * c5 + c6 :=
    toom4_half_ident A0 A1 A2 A3 B0 B1 B2 B3
  rw [hp1_eq] at hp1 hs1
  rw [hp2_eq] at hp2 hs2
  rw [hrh_eq] at hrh
  have hb1 : 256 * (c0 + c1 + c2 + c3 + c4 + c5 + c6) < (2 ^ 64) ^ p := by
    have hm := mul_lt_factor ((A0 + A2) + (A1 + A3)) ((B0 + B2) + (B1 + B3)) X 4 4
      (by omega) (by omega)
    rw [← hp1_eq, hP]; omega
  have hb2 : 256 * (c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6) < (2 ^ 64) ^ p := by
    have hm := mul_lt_factor ((A0 + 4 * A2) + (2 * A1 + 8 * A3)) ((B0 + 4 * B2) + (2 * B1 + 8 * B3)) X 15 15
      (by omega) (by omega)
    rw [← hp2_eq, hP]; omega
  unfold toom4Interp
  obtain ⟨se, fe, ie2, ie1, ie4, ie5, ierh⟩ := toom4InterpEven_spec wEnd d k (n - 3 * k + (m - 3 * k))
    r s (s + p + 1) same1 same2 c0 c1 c2 c3 c4 c5 c6
    (adiff (A0 + A2) (A1 + A3) * adiff (B0 + B2) (B1 + B3))
    (adiff (A0 + 4 * A2) (2 * A1 + 8 * A3) * adiff (B0 + 4 * B2) (2 * B1 + 8 * B3))
    (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by rw [hsEnd]; t4omega)
    hc0w hc6w
    (by rw [hp]; exact hp1) (by rw [hp]; exact hm1)
    (by rw [hsame1]; exact hs1.1.trans (congrArg (2 * ·) he1.1))
    (by rw [hsame1]; exact hs1.2.1.trans (congrArg (2 * ·) he1.2))
    hs1.2.2
    (by rw [hp]; exact hp2) (by rw [hp]; exact hm2)
    (by rw [hsame2]; exact hs2.1.trans (congrArg (2 * ·) he2.1))
    (by rw [hsame2]; exact hs2.2.1.trans (by rw [he2.2]; omega))
    hs2.2.2
    ⟨by rw [hp]; exact hb1, by rw [hp]; exact hb2⟩
  generalize toom4InterpEven wEnd d k (n - 3 * k + (m - 3 * k)) r s (s + p + 1) same1 same2 = wE
    at se fe ie2 ie1 ie4 ie5 ierh ⊢
  rw [hsEnd] at se
  rw [hp] at ierh; rw [hrh] at ierh
  have hec0 : natOfWindow wE d (2 * k) = c0 := by
    change natOfWindow wE d (2 * k) = A0 * B0
    rw [← hc0w]; exact natOfWindow_eq_of_agree (fun j _ _ => fe j (by t4omega))
  have hec6 : natOfWindow wE (d + 6 * k) (n - 3 * k + (m - 3 * k)) = c6 := by
    change natOfWindow wE (d + 6 * k) (n - 3 * k + (m - 3 * k)) = A3 * B3
    rw [← hc6w]; exact natOfWindow_eq_of_agree (fun j _ _ => fe j (by t4omega))
  obtain ⟨so, fo, io2, io1, io4, io5, io3⟩ := toom4InterpOdd_spec wE d k (n - 3 * k + (m - 3 * k))
    r s c0 c1 c2 c3 c4 c5 c6 (by t4omega) (by t4omega) (by t4omega) (by rw [se]; t4omega)
    hec0 hec6 ie2 ie1 ie4 ie5 (by rw [hp]; exact ierh) (by rw [hp]; exact hb1)
  generalize toom4InterpOdd wE d k (n - 3 * k + (m - 3 * k)) r s = wO
    at so fo io2 io1 io4 io5 io3 ⊢
  rw [se] at so
  have hoc0 : natOfWindow wO d (2 * k) = c0 := by
    rw [← hec0]; exact natOfWindow_eq_of_agree (fun j _ _ => fo j (by t4omega))
  have hoc6 : natOfWindow wO (d + 6 * k) (n + m - 6 * k) = c6 := by
    rw [show n + m - 6 * k = n - 3 * k + (m - 3 * k) by t4omega, ← hec6]
    exact natOfWindow_eq_of_agree (fun j _ _ => fo j (by t4omega))
  have hABlt : natOfWindow w a n * natOfWindow w b m < (2 ^ 64) ^ (n + m) :=
    mul_lt_pow _ _ n m (natOfWindow_lt w a n) (natOfWindow_lt w b m)
  rw [hAval, hBval, toom4_poly_ident, ← hX] at hABlt
  obtain ⟨sc, fc, vc⟩ := toom4Combine_spec wO d n m k r c0 c1 c2 c3 c4 c5 c6
    hk1 (by t4omega) (by t4omega) (by rw [so]; t4omega) hoc0 hoc6 io2 io1 io4 io5 io3 hABlt
  refine ⟨by rw [sc, so], ?_, ?_⟩
  · intro j hj1 hj2
    rw [fc j hj2, fo j (by t4omega), fe j (by t4omega), hfEnd j hj1 hj2]
  · rw [vc, hX, ← toom4_poly_ident, ← hAval, ← hBval]

set_option maxHeartbeats 2500000 in
/-- **A Toom-4 multiplication node computes the product.** -/
private theorem toom4Node_post
    (step : Array UInt64 → Nat → Nat → Nat → Nat → Nat → Nat → Array UInt64)
    (w : Array UInt64) (d a b n m s k : Nat)
    (hsub : ∀ (w : Array UInt64) (d a b n' m' s : Nat),
      MulPre w d a b n' m' s → MulPost w (step w d a b n' m' s) d a b n' m' s)
    (hp : MulPre w d a b n m s) (hnm : m ≤ n) (hk : (n + 3) / 4 = k) (ck : 3 * k < m)
    (cs : s + 20 * k + 24 ≤ w.size) :
    let K := k + 1
    let p := 2 * K
    let fA1 := s + 10 * K
    let fA2 := fA1 + 1
    let fB1 := fA1 + 2
    let fB2 := fA1 + 3
    let r := s + 10 * K + 4
    let subS := r + 5 * p
    let w1 := step w d a b k k s
    let w2 := step w1 (d + 6 * k) (a + 3 * k) (b + 3 * k) (n - 3 * k) (m - 3 * k) s
    let w3 := toom4Eval w2 a k (n - 3 * k) s (s + 2 * K) (s + 4 * K) (s + 6 * K) (s + 8 * K)
      r (r + K + 1) (r + 2 * K + 2) fA1 fA2
    let w4 := toom4Eval w3 b k (m - 3 * k) (s + K) (s + 3 * K) (s + 5 * K) (s + 7 * K) (s + 9 * K)
      r (r + K + 1) (r + 2 * K + 2) fB1 fB2
    let w5 := step w4 r s (s + K) K K subS
    let w6 := step w5 (r + p) (s + 2 * K) (s + 3 * K) K K subS
    let w7 := step w6 (r + 2 * p) (s + 4 * K) (s + 5 * K) K K subS
    let w8 := step w7 (r + 3 * p) (s + 6 * K) (s + 7 * K) K K subS
    let w9 := step w8 (r + 4 * p) (s + 8 * K) (s + 9 * K) K K subS
    let same1 := (getFlagW w9 fA1).toNat == (getFlagW w9 fB1).toNat
    let same2 := (getFlagW w9 fA2).toNat == (getFlagW w9 fB2).toNat
    MulPost w (toom4Combine (toom4Interp w9 d k (n - 3 * k + (m - 3 * k)) r s (s + p + 1) same1 same2)
      d n m k r) d a b n m s := by
  dsimp only
  obtain ⟨hm0, hd, ha, hb, hs, hda, hdb⟩ := hp
  have hk1 : 1 ≤ k := by t4omega
  have hn4 : n ≤ 4 * k := by t4omega
  generalize hK : k + 1 = K at *
  generalize hp' : 2 * K = p at *
  generalize hfA1 : s + 10 * K = fA1 at *
  generalize hfA2 : fA1 + 1 = fA2 at *
  generalize hfB1 : fA1 + 2 = fB1 at *
  generalize hfB2 : fA1 + 3 = fB2 at *
  generalize hr : fA1 + 4 = r at *
  generalize hsubS : r + 5 * p = subS at *
  have hpos : 0 < (2 ^ 64) ^ k := Nat.pow_pos (Nat.two_pow_pos 64)
  have hlk : (2 ^ 64) ^ (n - 3 * k) ≤ (2 ^ 64) ^ k := Nat.pow_le_pow_right (Nat.two_pow_pos 64) (by t4omega)
  have hlb : (2 ^ 64) ^ (m - 3 * k) ≤ (2 ^ 64) ^ k := Nat.pow_le_pow_right (Nat.two_pow_pos 64) (by t4omega)
  have hA0 := natOfWindow_lt w a k
  have hA1 := natOfWindow_lt w (a + k) k
  have hA2 := natOfWindow_lt w (a + 2 * k) k
  have hA3 := Nat.lt_of_lt_of_le (natOfWindow_lt w (a + 3 * k) (n - 3 * k)) hlk
  have hB0 := natOfWindow_lt w b k
  have hB1 := natOfWindow_lt w (b + k) k
  have hB2 := natOfWindow_lt w (b + 2 * k) k
  have hB3 := Nat.lt_of_lt_of_le (natOfWindow_lt w (b + 3 * k) (m - 3 * k)) hlb
  have hAval := natOfWindow_four w a k (n - 3 * k)
  rw [show 3 * k + (n - 3 * k) = n by t4omega] at hAval
  have hBval := natOfWindow_four w b k (m - 3 * k)
  rw [show 3 * k + (m - 3 * k) = m by t4omega] at hBval
  generalize hxA0 : natOfWindow w a k = A0 at hA0 hAval
  generalize hxA1 : natOfWindow w (a + k) k = A1 at hA1 hAval
  generalize hxA2 : natOfWindow w (a + 2 * k) k = A2 at hA2 hAval
  generalize hxA3 : natOfWindow w (a + 3 * k) (n - 3 * k) = A3 at hA3 hAval
  generalize hxB0 : natOfWindow w b k = B0 at hB0 hBval
  generalize hxB1 : natOfWindow w (b + k) k = B1 at hB1 hBval
  generalize hxB2 : natOfWindow w (b + 2 * k) k = B2 at hB2 hBval
  generalize hxB3 : natOfWindow w (b + 3 * k) (m - 3 * k) = B3 at hB3 hBval
  -- c0, c6
  obtain ⟨s1, f1, v1⟩ := hsub w d a b k k s
    ⟨by t4omega, by t4omega, by t4omega, by t4omega, hs, by t4omega, by t4omega⟩
  generalize step w d a b k k s = w1 at s1 f1 v1 ⊢
  rw [hxA0, hxB0] at v1
  obtain ⟨s2, f2, v2⟩ := hsub w1 (d + 6 * k) (a + 3 * k) (b + 3 * k) (n - 3 * k) (m - 3 * k) s
    ⟨by t4omega, by t4omega, by t4omega, by t4omega, by rw [s1]; exact hs, by t4omega, by t4omega⟩
  generalize step w1 (d + 6 * k) (a + 3 * k) (b + 3 * k) (n - 3 * k) (m - 3 * k) s = w2 at s2 f2 v2 ⊢
  rw [s1] at s2
  have hop2 : ∀ off len, off + len ≤ s → (off + len ≤ d ∨ d + (n + m) ≤ off) →
      natOfWindow w2 off len = natOfWindow w off len := fun off len h1 h2 =>
    natOfWindow_eq_of_agree (fun j _ _ => by rw [f2 j (by t4omega) (by t4omega), f1 j (by t4omega) (by t4omega)])
  have hop1 : ∀ off len, off + len ≤ s → (off + len ≤ d ∨ d + (n + m) ≤ off) →
      natOfWindow w1 off len = natOfWindow w off len := fun off len h1 h2 =>
    natOfWindow_eq_of_agree (fun j _ _ => f1 j (by t4omega) (by t4omega))
  rw [hop1 _ _ (by t4omega) (by t4omega), hop1 _ _ (by t4omega) (by t4omega), hxA3, hxB3] at v2
  have hc0w2 : natOfWindow w2 d (2 * k) = A0 * B0 := by
    rw [← v1, show k + k = 2 * k by t4omega]
    exact natOfWindow_eq_of_agree (fun j _ _ => f2 j (by t4omega) (by t4omega))
  -- Evaluate a and b
  obtain ⟨s3, f3, ea1, ea2, efa1, ea3, ea4, efa2, eah⟩ :=
    toom4Eval_spec w2 a k (n - 3 * k) s (s + p) (s + 4 * K) (s + 6 * K) (s + 8 * K)
      r (r + K + 1) (r + p + 2) fA1 fA2
      (by t4omega) hk1 (by t4omega)
      (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega)
      ⟨by t4omega, by t4omega, by t4omega, by t4omega⟩
      (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega)
      (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega)
      ⟨by t4omega, by t4omega, by rw [s2]; t4omega⟩
      ⟨by rw [s2]; t4omega, by t4omega, by t4omega, by t4omega, by t4omega, by t4omega, by t4omega, by t4omega⟩
      ⟨by rw [s2]; t4omega, by t4omega, by t4omega, by t4omega, by t4omega, by t4omega, by t4omega, by t4omega⟩
      (by t4omega)
  generalize toom4Eval w2 a k (n - 3 * k) s (s + p) (s + 4 * K) (s + 6 * K) (s + 8 * K)
    r (r + K + 1) (r + p + 2) fA1 fA2 = w3 at s3 f3 ea1 ea2 efa1 ea3 ea4 efa2 eah ⊢
  rw [s2] at s3
  rw [hop2 a k (by t4omega) (by t4omega), hop2 (a + k) k (by t4omega) (by t4omega),
      hop2 (a + 2 * k) k (by t4omega) (by t4omega), hop2 (a + 3 * k) (n - 3 * k) (by t4omega) (by t4omega),
      hxA0, hxA1, hxA2, hxA3] at ea1 ea2 efa1 ea3 ea4 efa2 eah
  have hop3 : ∀ off len, off + len ≤ s → (off + len ≤ d ∨ d + (n + m) ≤ off) →
      natOfWindow w3 off len = natOfWindow w off len := fun off len h1 h2 => by
    rw [← hop2 off len h1 h2]
    exact natOfWindow_eq_of_agree (fun j _ _ => f3 j (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega))
  obtain ⟨s4, f4, eb1, eb2, efb1, eb3, eb4, efb2, ebh⟩ :=
    toom4Eval_spec w3 b k (m - 3 * k) (s + K) (s + 3 * K) (s + 5 * K) (s + 7 * K) (s + 9 * K)
      r (r + K + 1) (r + p + 2) fB1 fB2
      (by t4omega) hk1 (by t4omega)
      (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega)
      ⟨by t4omega, by t4omega, by t4omega, by t4omega⟩
      (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega)
      (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega)
      ⟨by t4omega, by t4omega, by rw [s3]; t4omega⟩
      ⟨by rw [s3]; t4omega, by t4omega, by t4omega, by t4omega, by t4omega, by t4omega, by t4omega, by t4omega⟩
      ⟨by rw [s3]; t4omega, by t4omega, by t4omega, by t4omega, by t4omega, by t4omega, by t4omega, by t4omega⟩
      (by t4omega)
  generalize toom4Eval w3 b k (m - 3 * k) (s + K) (s + 3 * K) (s + 5 * K) (s + 7 * K) (s + 9 * K)
    r (r + K + 1) (r + p + 2) fB1 fB2 = w4 at s4 f4 eb1 eb2 efb1 eb3 eb4 efb2 ebh ⊢
  rw [s3] at s4
  rw [hop3 b k (by t4omega) (by t4omega), hop3 (b + k) k (by t4omega) (by t4omega),
      hop3 (b + 2 * k) k (by t4omega) (by t4omega), hop3 (b + 3 * k) (m - 3 * k) (by t4omega) (by t4omega),
      hxB0, hxB1, hxB2, hxB3] at eb1 eb2 efb1 eb3 eb4 efb2 ebh
  have keepA : ∀ off, (off = s ∨ off = s + p ∨ off = s + 4 * K ∨ off = s + 6 * K ∨ off = s + 8 * K) →
      natOfWindow w4 off K = natOfWindow w3 off K := fun off h =>
    natOfWindow_eq_of_agree (fun j _ _ => f4 j (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega))
  rw [hK] at ea1 ea2 ea3 ea4 eah eb1 eb2 eb3 eb4 ebh
  rw [← keepA s (by t4omega)] at ea1
  rw [← keepA (s + p) (by t4omega)] at ea2
  rw [← keepA (s + 4 * K) (by t4omega)] at ea3
  rw [← keepA (s + 6 * K) (by t4omega)] at ea4
  rw [← keepA (s + 8 * K) (by t4omega)] at eah
  -- Five recursive products
  obtain ⟨s5, f5, v5⟩ := hsub w4 r s (s + K) K K subS
    ⟨by t4omega, by t4omega, by t4omega, by t4omega, by rw [s4]; t4omega, by t4omega, by t4omega⟩
  generalize step w4 r s (s + K) K K subS = w5 at s5 f5 v5 ⊢
  rw [s4] at s5; rw [ea1, eb1, show K + K = p by t4omega] at v5
  have k5 : ∀ off len, off + len ≤ r → natOfWindow w5 off len = natOfWindow w4 off len :=
    fun off len h => natOfWindow_eq_of_agree (fun j _ _ => f5 j (by t4omega) (by t4omega))
  obtain ⟨s6, f6, v6⟩ := hsub w5 (r + p) (s + p) (s + 3 * K) K K subS
    ⟨by t4omega, by t4omega, by t4omega, by t4omega, by rw [s5]; t4omega, by t4omega, by t4omega⟩
  generalize step w5 (r + p) (s + p) (s + 3 * K) K K subS = w6 at s6 f6 v6 ⊢
  rw [s5] at s6; rw [k5 _ _ (by t4omega), k5 _ _ (by t4omega), ea2, eb2, show K + K = p by t4omega] at v6
  have k6 : ∀ off len, off + len ≤ r → natOfWindow w6 off len = natOfWindow w4 off len :=
    fun off len h => by rw [← k5 off len h]; exact natOfWindow_eq_of_agree (fun j _ _ => f6 j (by t4omega) (by t4omega))
  obtain ⟨s7, f7, v7⟩ := hsub w6 (r + 2 * p) (s + 4 * K) (s + 5 * K) K K subS
    ⟨by t4omega, by t4omega, by t4omega, by t4omega, by rw [s6]; t4omega, by t4omega, by t4omega⟩
  generalize step w6 (r + 2 * p) (s + 4 * K) (s + 5 * K) K K subS = w7 at s7 f7 v7 ⊢
  rw [s6] at s7; rw [k6 _ _ (by t4omega), k6 _ _ (by t4omega), ea3, eb3, show K + K = p by t4omega] at v7
  have k7 : ∀ off len, off + len ≤ r → natOfWindow w7 off len = natOfWindow w4 off len :=
    fun off len h => by rw [← k6 off len h]; exact natOfWindow_eq_of_agree (fun j _ _ => f7 j (by t4omega) (by t4omega))
  obtain ⟨s8, f8, v8⟩ := hsub w7 (r + 3 * p) (s + 6 * K) (s + 7 * K) K K subS
    ⟨by t4omega, by t4omega, by t4omega, by t4omega, by rw [s7]; t4omega, by t4omega, by t4omega⟩
  generalize step w7 (r + 3 * p) (s + 6 * K) (s + 7 * K) K K subS = w8 at s8 f8 v8 ⊢
  rw [s7] at s8; rw [k7 _ _ (by t4omega), k7 _ _ (by t4omega), ea4, eb4, show K + K = p by t4omega] at v8
  have k8 : ∀ off len, off + len ≤ r → natOfWindow w8 off len = natOfWindow w4 off len :=
    fun off len h => by rw [← k7 off len h]; exact natOfWindow_eq_of_agree (fun j _ _ => f8 j (by t4omega) (by t4omega))
  obtain ⟨s9, f9, v9⟩ := hsub w8 (r + 4 * p) (s + 8 * K) (s + 9 * K) K K subS
    ⟨by t4omega, by t4omega, by t4omega, by t4omega, by rw [s8]; t4omega, by t4omega, by t4omega⟩
  generalize step w8 (r + 4 * p) (s + 8 * K) (s + 9 * K) K K subS = w9 at s9 f9 v9 ⊢
  rw [s8] at s9; rw [k8 _ _ (by t4omega), k8 _ _ (by t4omega), eah, ebh, show K + K = p by t4omega] at v9
  have hkeep9 : ∀ j, j < r → limbAt w9 j = limbAt w4 j := fun j hj => by
    rw [f9 j (by t4omega) (by t4omega), f8 j (by t4omega) (by t4omega),
        f7 j (by t4omega) (by t4omega), f6 j (by t4omega) (by t4omega),
        f5 j (by t4omega) (by t4omega)]
  have hkeep24 : ∀ j, j < s → limbAt w4 j = limbAt w2 j := fun j hj => by
    rw [f4 j (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega),
        f3 j (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega)]
  have hfl_eq : ∀ (x y : Prop) [Decidable x] [Decidable y],
      ((if x then (1 : UInt64) else 0).toNat == (if y then (1 : UInt64) else 0).toNat) =
      (decide x == decide y) := by
    intro x y _ _
    by_cases hx : x <;> by_cases hy : y <;> simp only [hx, hy, ite_true, ite_false, decide_true, decide_false] <;> decide
  have hsame1 : ((getFlagW w9 fA1).toNat == (getFlagW w9 fB1).toNat) =
      (decide (A0 + A2 < A1 + A3) == decide (B0 + B2 < B1 + B3)) := by
    rw [getFlagW_eq, getFlagW_eq, hkeep9 fA1 (by t4omega), hkeep9 fB1 (by t4omega),
        f4 fA1 (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega),
        efa1, efb1]
    exact hfl_eq _ _
  have hsame2 : ((getFlagW w9 fA2).toNat == (getFlagW w9 fB2).toNat) =
      (decide (A0 + 4 * A2 < 2 * A1 + 8 * A3) == decide (B0 + 4 * B2 < 2 * B1 + 8 * B3)) := by
    rw [getFlagW_eq, getFlagW_eq, hkeep9 fA2 (by t4omega), hkeep9 fB2 (by t4omega),
        f4 fA2 (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega),
        efa2, efb2]
    exact hfl_eq _ _
  have hc0w9 : natOfWindow w9 d (2 * k) = A0 * B0 := by
    rw [← hc0w2]; exact natOfWindow_eq_of_agree (fun j _ _ => by rw [hkeep9 j (by t4omega), hkeep24 j (by t4omega)])
  have hc6w9 : natOfWindow w9 (d + 6 * k) (n - 3 * k + (m - 3 * k)) = A3 * B3 := by
    rw [← v2]; exact natOfWindow_eq_of_agree (fun j _ _ => by rw [hkeep9 j (by t4omega), hkeep24 j (by t4omega)])
  have hp1w9 : natOfWindow w9 r p = ((A0 + A2) + (A1 + A3)) * ((B0 + B2) + (B1 + B3)) := by
    rw [← v5]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f9 j (by t4omega) (by t4omega), f8 j (by t4omega) (by t4omega),
          f7 j (by t4omega) (by t4omega), f6 j (by t4omega) (by t4omega)])
  have hm1w9 : natOfWindow w9 (r + p) p = adiff (A0 + A2) (A1 + A3) * adiff (B0 + B2) (B1 + B3) := by
    rw [← v6]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f9 j (by t4omega) (by t4omega), f8 j (by t4omega) (by t4omega),
          f7 j (by t4omega) (by t4omega)])
  have hp2w9 : natOfWindow w9 (r + 2 * p) p = ((A0 + 4 * A2) + (2 * A1 + 8 * A3)) * ((B0 + 4 * B2) + (2 * B1 + 8 * B3)) := by
    rw [← v7]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f9 j (by t4omega) (by t4omega), f8 j (by t4omega) (by t4omega)])
  have hm2w9 : natOfWindow w9 (r + 3 * p) p = adiff (A0 + 4 * A2) (2 * A1 + 8 * A3) * adiff (B0 + 4 * B2) (2 * B1 + 8 * B3) := by
    rw [← v8]; exact natOfWindow_eq_of_agree (fun j _ _ => f9 j (by t4omega) (by t4omega))
  have hp2k2 : p = 2 * k + 2 := by omega
  have hfin := toom4Node_finish w w9 d a b n m s k r
    ((getFlagW w9 fA1).toNat == (getFlagW w9 fB1).toNat)
    ((getFlagW w9 fA2).toNat == (getFlagW w9 fB2).toNat)
    A0 A1 A2 A3 B0 B1 B2 B3 s9
    (fun j hj1 hj2 => by
      rw [hkeep9 j (by t4omega), hkeep24 j hj1, f2 j hj1 (by omega), f1 j hj1 (by omega)])
    hpos hk1 hnm ck hn4 hd (Or.inl (by t4omega)) (by t4omega)
    hA0 hA1 hA2 hA3 hB0 hB1 hB2 hB3 hAval hBval hc0w9 hc6w9
    (by rw [hp2k2] at hp1w9; exact hp1w9)
    (by rw [hp2k2] at hm1w9; exact hm1w9)
    hsame1
    (by rw [hp2k2] at hp2w9; exact hp2w9)
    (by rw [hp2k2] at hm2w9; exact hm2w9)
    hsame2
    (by rw [hp2k2] at v9; exact v9)
  simpa only [hp2k2] using hfin

/-- **`mulT4WFuel` satisfies `MulPost` for all thresholds and fuel.** -/
theorem mulT4WFuel_post (t2 t3 t4 : Nat) : ∀ (fuel : Nat) (w : Array UInt64) (d a b n m s : Nat),
    MulPre w d a b n m s → MulPost w (mulT4WFuel t2 t3 t4 fuel w d a b n m s) d a b n m s := by
  intro fuel
  induction fuel with
  | zero => intro w d a b n m s hp; exact mulBaseW_post w d a b n m s hp
  | succ fuel ih =>
    intro w d a b n m s hp
    have hp0 := hp
    obtain ⟨hm0, hd, ha, hb, hs, hda, hdb⟩ := hp0
    rw [mulT4WFuel]
    by_cases c1 : n < m ∨ m < 2 ∨ m < t2
    · rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; t4omega)]
      exact mulBaseW_post w d a b n m s hp
    rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; t4omega)]
    have hnm : m ≤ n := by t4omega
    by_cases cT4 : t4 ≤ m ∧ 3 * ((n + 3) / 4) < m ∧ s + 20 * ((n + 3) / 4) + 24 ≤ w.size
    · rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; t4omega)]
      dsimp only
      obtain ⟨_, ck, cs⟩ := cT4
      exact toom4Node_post (mulT4WFuel t2 t3 t4 fuel) w d a b n m s ((n + 3) / 4) ih hp hnm rfl ck cs
    rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; t4omega)]
    exact mulTWFuel_post t2 t3 fuel w d a b n m s hp

/-- **Toom-4 (with Toom-3, Karatsuba, schoolbook) multiplies**, unconditionally for all thresholds. -/
theorem mulT4W_spec (t2 t3 t4 : Nat) (w : Array UInt64) (d a b n m s : Nat)
    (hp : MulPre w d a b n m s) : MulPost w (mulT4W t2 t3 t4 w d a b n m s) d a b n m s :=
  mulT4WFuel_post t2 t3 t4 (n + m) w d a b n m s hp

/-! ## Toom-4 squaring -/

set_option maxHeartbeats 2500000 in
/-- **Toom-4 (with Toom-3, Karatsuba, schoolbook) squares**, unconditionally for all thresholds. -/
theorem sqrT4W_post (t2 t3 t4 : Nat) : ∀ (K : Nat) (w : Array UInt64) (d a n s : Nat), n < K →
    SqrPre w d a n s → SqrPost w (sqrT4W t2 t3 t4 w d a n s) d a n s := by
  intro K
  induction K with
  | zero => intro w d a n s hK; exact absurd hK (Nat.not_lt_zero _)
  | succ K ih =>
    intro w d a n s hK hp
    have hp0 := hp
    obtain ⟨hd, ha, hs, hda⟩ := hp0
    rw [sqrT4W]
    by_cases c1 : n < 2 ∨ n < t2
    · rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; t4omega)]
      exact sqrBaseW_post w d a n s hp
    rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; t4omega)]
    by_cases cT4 : t4 ≤ n ∧ 3 * ((n + 3) / 4) < n ∧ s + 15 * ((n + 3) / 4) + 15 ≤ w.size
    · rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; t4omega)]
      dsimp only
      obtain ⟨_, ck, cs⟩ := cT4
      generalize hk : (n + 3) / 4 = k at ck cs ⊢
      have hk1 : 1 ≤ k := by t4omega
      have hn4 : n ≤ 4 * k := by t4omega
      generalize hKK : k + 1 = KK at *
      generalize hp' : 2 * KK = p at *
      generalize hr : s + 5 * KK = r at *
      generalize hsubS : r + 5 * p = subS at *
      have hpos : 0 < (2 ^ 64) ^ k := Nat.pow_pos (Nat.two_pow_pos 64)
      have hlk : (2 ^ 64) ^ (n - 3 * k) ≤ (2 ^ 64) ^ k := Nat.pow_le_pow_right (Nat.two_pow_pos 64) (by t4omega)
      have hA0 := natOfWindow_lt w a k
      have hA1 := natOfWindow_lt w (a + k) k
      have hA2 := natOfWindow_lt w (a + 2 * k) k
      have hA3 := Nat.lt_of_lt_of_le (natOfWindow_lt w (a + 3 * k) (n - 3 * k)) hlk
      have hAval := natOfWindow_four w a k (n - 3 * k)
      rw [show 3 * k + (n - 3 * k) = n by t4omega] at hAval
      generalize hxA0 : natOfWindow w a k = A0 at hA0 hAval
      generalize hxA1 : natOfWindow w (a + k) k = A1 at hA1 hAval
      generalize hxA2 : natOfWindow w (a + 2 * k) k = A2 at hA2 hAval
      generalize hxA3 : natOfWindow w (a + 3 * k) (n - 3 * k) = A3 at hA3 hAval
      obtain ⟨s1, f1, v1⟩ := ih w d a k s (by t4omega) ⟨by t4omega, by t4omega, hs, by t4omega⟩
      generalize sqrT4W t2 t3 t4 w d a k s = w1 at s1 f1 v1 ⊢
      rw [hxA0] at v1
      obtain ⟨s2, f2, v2⟩ := ih w1 (d + 6 * k) (a + 3 * k) (n - 3 * k) s (by t4omega)
        ⟨by t4omega, by t4omega, by rw [s1]; exact hs, by t4omega⟩
      generalize sqrT4W t2 t3 t4 w1 (d + 6 * k) (a + 3 * k) (n - 3 * k) s = w2 at s2 f2 v2 ⊢
      rw [s1] at s2
      have hop1 : ∀ off len, off + len ≤ s → (off + len ≤ d ∨ d + 2 * n ≤ off) →
          natOfWindow w1 off len = natOfWindow w off len := fun off len h1 h2 =>
        natOfWindow_eq_of_agree (fun j _ _ => f1 j (by t4omega) (by t4omega))
      have hop2 : ∀ off len, off + len ≤ s → (off + len ≤ d ∨ d + 2 * n ≤ off) →
          natOfWindow w2 off len = natOfWindow w off len := fun off len h1 h2 =>
        natOfWindow_eq_of_agree (fun j _ _ => by rw [f2 j (by t4omega) (by t4omega), f1 j (by t4omega) (by t4omega)])
      rw [hop1 _ _ (by t4omega) (by t4omega), hxA3] at v2
      have hc0w2 : natOfWindow w2 d (2 * k) = A0 * A0 := by
        rw [← v1]; exact natOfWindow_eq_of_agree (fun j _ _ => f2 j (by t4omega) (by t4omega))
      obtain ⟨s3, f3, ea1, ea2, _, ea3, ea4, _, eah⟩ :=
        toom4Eval_spec w2 a k (n - 3 * k) s (s + KK) (s + p) (s + 3 * KK) (s + 4 * KK)
          r (r + KK + 1) (r + p + 2) (r + 3 * KK + 3) (r + 3 * KK + 4)
          (by t4omega) hk1 (by t4omega)
          (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega)
          ⟨by t4omega, by t4omega, by t4omega, by t4omega⟩
          (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega)
          (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega)
          ⟨by t4omega, by t4omega, by rw [s2]; t4omega⟩
          ⟨by rw [s2]; t4omega, by t4omega, by t4omega, by t4omega, by t4omega, by t4omega, by t4omega, by t4omega⟩
          ⟨by rw [s2]; t4omega, by t4omega, by t4omega, by t4omega, by t4omega, by t4omega, by t4omega, by t4omega⟩
          (by t4omega)
      generalize toom4Eval w2 a k (n - 3 * k) s (s + KK) (s + p) (s + 3 * KK) (s + 4 * KK)
        r (r + KK + 1) (r + p + 2) (r + 3 * KK + 3) (r + 3 * KK + 4) = w3 at s3 f3 ea1 ea2 ea3 ea4 eah ⊢
      rw [s2] at s3
      rw [hop2 a k (by t4omega) (by t4omega), hop2 (a + k) k (by t4omega) (by t4omega),
          hop2 (a + 2 * k) k (by t4omega) (by t4omega), hop2 (a + 3 * k) (n - 3 * k) (by t4omega) (by t4omega),
          hxA0, hxA1, hxA2, hxA3] at ea1 ea2 ea3 ea4 eah
      rw [hKK] at ea1 ea2 ea3 ea4 eah
      obtain ⟨s4, f4, v4⟩ := ih w3 r s KK subS (by t4omega)
        ⟨by t4omega, by t4omega, by rw [s3]; t4omega, by t4omega⟩
      generalize sqrT4W t2 t3 t4 w3 r s KK subS = w4 at s4 f4 v4 ⊢
      rw [s3] at s4; rw [ea1, hp'] at v4
      have k4 : ∀ off len, off + len ≤ r → natOfWindow w4 off len = natOfWindow w3 off len :=
        fun off len h => natOfWindow_eq_of_agree (fun j _ _ => f4 j (by t4omega) (by t4omega))
      obtain ⟨s5, f5, v5⟩ := ih w4 (r + p) (s + KK) KK subS (by t4omega)
        ⟨by t4omega, by t4omega, by rw [s4]; t4omega, by t4omega⟩
      generalize sqrT4W t2 t3 t4 w4 (r + p) (s + KK) KK subS = w5 at s5 f5 v5 ⊢
      rw [s4] at s5; rw [k4 _ _ (by t4omega), ea2, hp'] at v5
      have k5 : ∀ off len, off + len ≤ r → natOfWindow w5 off len = natOfWindow w3 off len :=
        fun off len h => by rw [← k4 off len h]; exact natOfWindow_eq_of_agree (fun j _ _ => f5 j (by t4omega) (by t4omega))
      obtain ⟨s6, f6, v6⟩ := ih w5 (r + 2 * p) (s + p) KK subS (by t4omega)
        ⟨by t4omega, by t4omega, by rw [s5]; t4omega, by t4omega⟩
      generalize sqrT4W t2 t3 t4 w5 (r + 2 * p) (s + p) KK subS = w6 at s6 f6 v6 ⊢
      rw [s5] at s6; rw [k5 _ _ (by t4omega), ea3, hp'] at v6
      have k6 : ∀ off len, off + len ≤ r → natOfWindow w6 off len = natOfWindow w3 off len :=
        fun off len h => by rw [← k5 off len h]; exact natOfWindow_eq_of_agree (fun j _ _ => f6 j (by t4omega) (by t4omega))
      obtain ⟨s7, f7, v7⟩ := ih w6 (r + 3 * p) (s + 3 * KK) KK subS (by t4omega)
        ⟨by t4omega, by t4omega, by rw [s6]; t4omega, by t4omega⟩
      generalize sqrT4W t2 t3 t4 w6 (r + 3 * p) (s + 3 * KK) KK subS = w7 at s7 f7 v7 ⊢
      rw [s6] at s7; rw [k6 _ _ (by t4omega), ea4, hp'] at v7
      have k7 : ∀ off len, off + len ≤ r → natOfWindow w7 off len = natOfWindow w3 off len :=
        fun off len h => by rw [← k6 off len h]; exact natOfWindow_eq_of_agree (fun j _ _ => f7 j (by t4omega) (by t4omega))
      obtain ⟨s8, f8, v8⟩ := ih w7 (r + 4 * p) (s + 4 * KK) KK subS (by t4omega)
        ⟨by t4omega, by t4omega, by rw [s7]; t4omega, by t4omega⟩
      generalize sqrT4W t2 t3 t4 w7 (r + 4 * p) (s + 4 * KK) KK subS = w8 at s8 f8 v8 ⊢
      rw [s7] at s8; rw [k7 _ _ (by t4omega), eah, hp'] at v8
      have hkeep8 : ∀ j, j < r → limbAt w8 j = limbAt w3 j := fun j hj => by
        rw [f8 j (by t4omega) (by t4omega), f7 j (by t4omega) (by t4omega),
            f6 j (by t4omega) (by t4omega), f5 j (by t4omega) (by t4omega),
            f4 j (by t4omega) (by t4omega)]
      have hc0w8 : natOfWindow w8 d (2 * k) = A0 * A0 := by
        rw [← hc0w2]; exact natOfWindow_eq_of_agree (fun j _ _ => by
          rw [hkeep8 j (by t4omega), f3 j (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega)])
      have hc6w8 : natOfWindow w8 (d + 6 * k) (n - 3 * k + (n - 3 * k)) = A3 * A3 := by
        rw [← show 2 * (n - 3 * k) = n - 3 * k + (n - 3 * k) by t4omega, ← v2]
        exact natOfWindow_eq_of_agree (fun j _ _ => by
          rw [hkeep8 j (by t4omega), f3 j (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega)])
      have hp1w8 : natOfWindow w8 r p = ((A0 + A2) + (A1 + A3)) * ((A0 + A2) + (A1 + A3)) := by
        rw [← v4]; exact natOfWindow_eq_of_agree (fun j _ _ => by
          rw [f8 j (by t4omega) (by t4omega), f7 j (by t4omega) (by t4omega),
              f6 j (by t4omega) (by t4omega), f5 j (by t4omega) (by t4omega)])
      have hm1w8 : natOfWindow w8 (r + p) p = adiff (A0 + A2) (A1 + A3) * adiff (A0 + A2) (A1 + A3) := by
        rw [← v5]; exact natOfWindow_eq_of_agree (fun j _ _ => by
          rw [f8 j (by t4omega) (by t4omega), f7 j (by t4omega) (by t4omega),
              f6 j (by t4omega) (by t4omega)])
      have hp2w8 : natOfWindow w8 (r + 2 * p) p = ((A0 + 4 * A2) + (2 * A1 + 8 * A3)) * ((A0 + 4 * A2) + (2 * A1 + 8 * A3)) := by
        rw [← v6]; exact natOfWindow_eq_of_agree (fun j _ _ => by
          rw [f8 j (by t4omega) (by t4omega), f7 j (by t4omega) (by t4omega)])
      have hm2w8 : natOfWindow w8 (r + 3 * p) p = adiff (A0 + 4 * A2) (2 * A1 + 8 * A3) * adiff (A0 + 4 * A2) (2 * A1 + 8 * A3) := by
        rw [← v7]; exact natOfWindow_eq_of_agree (fun j _ _ => f8 j (by t4omega) (by t4omega))
      have hp2k2 : p = 2 * k + 2 := by omega
      have hfin := toom4Node_finish w w8 d a a n n s k r true true
        A0 A1 A2 A3 A0 A1 A2 A3 s8
        (fun j hj1 hj2 => by
          rw [hkeep8 j (by t4omega),
              f3 j (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega),
              f2 j hj1 (by t4omega), f1 j hj1 (by t4omega)])
        hpos hk1 (Nat.le_refl n) ck hn4 (by t4omega) (Or.inr ⟨rfl, by t4omega⟩) (by t4omega)
        hA0 hA1 hA2 hA3 hA0 hA1 hA2 hA3 hAval hAval hc0w8 hc6w8
        (by rw [hp2k2] at hp1w8; exact hp1w8)
        (by rw [hp2k2] at hm1w8; exact hm1w8)
        (by simp only [beq_self_eq_true])
        (by rw [hp2k2] at hp2w8; exact hp2w8)
        (by rw [hp2k2] at hm2w8; exact hm2w8)
        (by simp only [beq_self_eq_true])
        (by rw [hp2k2] at v8; exact v8)
      simpa only [SqrPost, MulPost, show n + n = 2 * n by omega,
        show n - 3 * k + (n - 3 * k) = 2 * (n - 3 * k) by omega, hp2k2] using hfin
    rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; t4omega)]
    exact sqrTW_post t2 t3 (n + 1) w d a n s (Nat.lt_succ_self n) hp

/-- **Toom-4 (with Toom-3, Karatsuba, schoolbook) squares**, unconditionally for all thresholds. -/
theorem sqrT4W_spec (t2 t3 t4 : Nat) (w : Array UInt64) (d a n s : Nat) (hp : SqrPre w d a n s) :
    SqrPost w (sqrT4W t2 t3 t4 w d a n s) d a n s :=
  sqrT4W_post t2 t3 t4 (n + 1) w d a n s (Nat.lt_succ_self n) hp

/-- info: 'IxMP.Mpn.divExact5InW_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.divExact5InW_spec

/-- info: 'IxMP.Mpn.mulT4W_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.mulT4W_spec

/-- info: 'IxMP.Mpn.sqrT4W_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.sqrT4W_spec

end IxMP.Mpn
