import IxMP.Mpn.Toom4
import IxMP.Mpn.Proof.Work

/-!
# Toom-4 base lemmas and polynomial identities (`IxMP.Mpn.Proof.Toom4Base`)

* `divExact5InW_spec`: when `5` divides `w[d, n)`, `5 · w'[d, n) = w[d, n)`;
* `zeroW_spec`, `setFlagW_spec`, `getFlagW_eq`;
* `toom4_poly_ident`, `toom4_eval_signed`, `toom4_half_ident`, `toom4_evenodd_{1,2}`;
* `natOfWindow_four` and size-bound lemmas.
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
    | omega -splitDisjunctions -splitNatSub -splitNatAbs -splitMinMax
    | omega -splitDisjunctions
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
  have hk5 : q.toNat * 5 / 2 ^ 64 ≤ 4 := by t4omega
  have hsum : (IxMP.Word.mulWideHi q 5 + IxMP.Word.subBorrowOut x c 0).toNat =
      (IxMP.Word.mulWideHi q 5).toNat + (IxMP.Word.subBorrowOut x c 0).toNat := by
    rw [UInt64.toNat_add, hk, hb]
    apply Nat.mod_eq_of_lt
    split <;> t4omega
  rw [hsum, hk, hb]
  split <;> t4omega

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
    rw [divExact5Loop, ite_eq_right (by t4omega : ¬ d < e)]
    refine ⟨rfl, fun _ _ => rfl, c.toNat, hc, ?_⟩
    rw [natOfWindow_zero, Nat.pow_zero]
    t4omega
  | succ n ih =>
    intro w d e c he hew hc
    have hd : d < w.size := by t4omega
    rw [divExact5Loop_step w d e c (by t4omega) hd]
    have hdx : limbAt w d = w[d] := limbAt_of_lt hd
    generalize hx : w[d] = x at hdx ⊢
    have hl := divExact5_limb x c hc
    generalize hqv : inv5 * (x - c) = q at hl ⊢
    generalize hcv : IxMP.Word.mulWideHi q 5 + IxMP.Word.subBorrowOut x c 0 = c1 at hl ⊢
    have hs1 : (w.set d q hd).size = w.size := Array.size_set ..
    obtain ⟨h1, h2, c', hc', h4⟩ := ih (w.set d q hd) (d + 1) e c1 (by t4omega)
      (by rw [hs1]; t4omega) hl.2
    generalize hres : divExact5Loop (w.set d q hd) (d + 1) e c1 = r at h1 h2 h4 ⊢
    refine ⟨by rw [h1, hs1], ?_, c', hc', ?_⟩
    · intro j hj
      rw [h2 j (by t4omega)]
      exact limbAt_set_ne w d _ hd j (by t4omega)
    · have hrd : limbAt r d = q := by
        rw [h2 d (by t4omega)]
        exact limbAt_set_self w d _ hd
      rw [natOfWindow_set_of_le_or w d _ hd (d + 1) n (by t4omega)] at h4
      rw [natOfWindow_succ r d n, natOfWindow_succ w d n, hrd, hdx, mul_pow_succ]
      have h5 : 2 ^ 64 * (5 * natOfWindow r (d + 1) n + c1.toNat) =
          2 ^ 64 * (natOfWindow w (d + 1) n + c' * (2 ^ 64) ^ n) := by rw [h4]
      rw [Nat.mul_add, Nat.mul_add] at h5
      have h6 := hl.1
      have e1 : 5 * (q.toNat + 2 ^ 64 * natOfWindow r (d + 1) n) =
          5 * q.toNat + 2 ^ 64 * (5 * natOfWindow r (d + 1) n) := by
        rw [Nat.mul_add, Nat.mul_left_comm]
      rw [e1]
      t4omega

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
  have hc5 : c' % 5 = 0 := by rw [← hmod]; t4omega
  have hcz : c' = 0 := by
    rcases Nat.lt_or_ge c' 5 with h | h
    · t4omega
    · have h5B : 5 * (2 ^ 64) ^ n ≤ c' * (2 ^ 64) ^ n := Nat.mul_le_mul_right _ h
      t4omega
  rw [hcz, Nat.zero_mul, Nat.add_zero] at h3
  exact h3

/-! ## `zeroW` and flag helpers -/

theorem zeroW_spec : ∀ (len : Nat) (w : Array UInt64) (d : Nat), d + len ≤ w.size →
    (zeroW w d len).size = w.size ∧
    (∀ j, j < d ∨ d + len ≤ j → limbAt (zeroW w d len) j = limbAt w j) ∧
    natOfWindow (zeroW w d len) d len = 0
  | 0, w, d, _ => ⟨rfl, fun _ _ => rfl, natOfWindow_zero w d⟩
  | n + 1, w, d, hw => by
    have hd : d < w.size := by t4omega
    rw [zeroW, dite_eq_left hd]
    have hs : (w.set d 0 hd).size = w.size := Array.size_set ..
    obtain ⟨h1, h2, h3⟩ := zeroW_spec n (w.set d 0 hd) (d + 1) (by rw [hs]; t4omega)
    refine ⟨by rw [h1, hs], ?_, ?_⟩
    · intro j hj
      rw [h2 j (by t4omega)]
      exact limbAt_set_ne w d 0 hd j (by t4omega)
    · rw [natOfWindow_succ, h2 d (by t4omega), limbAt_set_self, h3, UInt64.toNat_zero,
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
  · have hpa : O0 = E0 + (O0 - E0) := by t4omega
    have hpb : O1 = E1 + (O1 - E1) := by t4omega
    have hsame : (decide (E0 < O0) == decide (E1 < O1)) = true := by simp only [ha, hb, decide_true, beq_self_eq_true]
    rw [hsame, ite_eq_left ha, ite_eq_left hb]
    simp only [ite_true]
    generalize O0 - E0 = u at hpa
    generalize O1 - E1 = v at hpb
    subst hpa; subst hpb
    refine ⟨?_, ?_, ?_⟩ <;> (simp only [Nat.add_mul, Nat.mul_add]; t4omega)
  · have hpa : O0 = E0 + (O0 - E0) := by t4omega
    have hpb : E1 = O1 + (E1 - O1) := by t4omega
    have hsame : (decide (E0 < O0) == decide (E1 < O1)) = false := by simp only [ha, hb, decide_true, decide_false]; rfl
    rw [hsame, ite_eq_left ha, ite_eq_right hb]
    simp only [Bool.false_eq_true, ite_false]
    generalize O0 - E0 = u at hpa
    generalize E1 - O1 = v at hpb
    subst hpa; subst hpb
    refine ⟨?_, ?_, ?_⟩ <;> (simp only [Nat.add_mul, Nat.mul_add]; t4omega)
  · have hpa : E0 = O0 + (E0 - O0) := by t4omega
    have hpb : O1 = E1 + (O1 - E1) := by t4omega
    have hsame : (decide (E0 < O0) == decide (E1 < O1)) = false := by simp only [ha, hb, decide_true, decide_false]; rfl
    rw [hsame, ite_eq_right ha, ite_eq_left hb]
    simp only [Bool.false_eq_true, ite_false]
    generalize E0 - O0 = u at hpa
    generalize O1 - E1 = v at hpb
    subst hpa; subst hpb
    refine ⟨?_, ?_, ?_⟩ <;> (simp only [Nat.add_mul, Nat.mul_add]; t4omega)
  · have hpa : E0 = O0 + (E0 - O0) := by t4omega
    have hpb : E1 = O1 + (E1 - O1) := by t4omega
    have hsame : (decide (E0 < O0) == decide (E1 < O1)) = true := by simp only [ha, hb, decide_false, beq_self_eq_true]
    rw [hsame, ite_eq_right ha, ite_eq_right hb]
    simp only [ite_true]
    generalize E0 - O0 = u at hpa
    generalize E1 - O1 = v at hpb
    subst hpa; subst hpb
    refine ⟨?_, ?_, ?_⟩ <;> (simp only [Nat.add_mul, Nat.mul_add]; t4omega)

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
  have ea : a3 + 2 * a2 + 2 * 2 * a1 + 2 * 2 * 2 * a0 = 8 * a0 + 4 * a1 + 2 * a2 + a3 := by t4omega
  have eb : b3 + 2 * b2 + 2 * 2 * b1 + 2 * 2 * 2 * b0 = 8 * b0 + 4 * b1 + 2 * b2 + b3 := by t4omega
  rw [ea, eb] at h
  rw [h]
  t4omega

/-- Even/odd value of `c(±1)` in terms of `c₀..c₆`. -/
theorem toom4_evenodd_1 (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) :
    (a0 + a2) * (b0 + b2) + (a1 + a3) * (b1 + b3) =
      (a0 * b0) + (a0 * b2 + a1 * b1 + a2 * b0) + (a1 * b3 + a2 * b2 + a3 * b1) + (a3 * b3) ∧
    (a0 + a2) * (b1 + b3) + (a1 + a3) * (b0 + b2) =
      (a0 * b1 + a1 * b0) + (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) + (a2 * b3 + a3 * b2) := by
  constructor <;> (simp only [Nat.add_mul, Nat.mul_add]; t4omega)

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
  rw [show k + (2 * k + l) = 3 * k + l by t4omega] at h1
  rw [show a + k + k = a + 2 * k by t4omega, show a + k + 2 * k = a + 3 * k by t4omega] at h2
  rw [h1, h2, Nat.mul_add, Nat.mul_add]
  ac_nf

theorem two_pow_64_gt_1000 : 1000 < (2 : Nat) ^ 64 := by decide

theorem mul_lt_factor (x y X cx cy : Nat) (hx : x < cx * X) (hy : y < cy * X) :
    x * y < (cx * cy) * (X * X) := by
  have hcy : 0 < cy * X := Nat.lt_of_le_of_lt (Nat.zero_le _) hy
  calc x * y ≤ x * (cy * X) := Nat.mul_le_mul_left x (Nat.le_of_lt hy)
    _ < (cx * X) * (cy * X) := Nat.mul_lt_mul_of_pos_right hx hcy
    _ = (cx * cy) * (X * X) := by ac_rfl

end IxMP.Mpn
