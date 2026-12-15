import IxMP.Fixed.Sqr384
import IxMP.Fixed.Proof384

/-!
# Dedicated 21-multiply 384-bit squaring and Montgomery squaring proofs (`IxMP.Fixed.ProofSqr384`)

Functional refinement proofs for `U384.sqr`, `montReduce384`, and `montSqr384`, keeping large
limb weights behind opaque `Nat` parameters so elaboration stays fast and warning-free.
-/

set_option autoImplicit false

namespace IxMP.Fixed

private theorem pow2_mul_pow2_s384 (a b c : Nat) (h : a + b = c) :
    (2 ^ a : Nat) * 2 ^ b = 2 ^ c := by
  subst h; exact (Nat.pow_add 2 a b).symm

private theorem mul_shift_eq_s384 (a b c : Nat) {x : Nat} (h : a + b = c) :
    x * 2 ^ a * 2 ^ b = x * 2 ^ c := by
  rw [Nat.mul_assoc, pow2_mul_pow2_s384 a b c h]

private theorem telescope2_s384 {a b c d e f : Nat}
    (h1 : a + b = c) (h2 : d + e = b + f) :
    a + d + e = c + f := by omega

private theorem telescope_right_s384 {a b c d e : Nat}
    (h1 : a + b = c) (h2 : d = b + e) :
    a + d = c + e := by omega

private theorem add_chain_step_s384 (k k' : Nat) {S X Y cin c c' s x y : Nat} (hk : k + 64 = k')
    (hacc : S + c * 2 ^ k = X + Y + cin)
    (hstep : s + c' * 2 ^ 64 = x + y + c) :
    (S + s * 2 ^ k) + c' * 2 ^ k' = (X + x * 2 ^ k) + (Y + y * 2 ^ k) + cin := by
  subst hk
  have h1 : s * 2 ^ k + c' * 2 ^ (k + 64) = x * 2 ^ k + y * 2 ^ k + c * 2 ^ k := by
    have h := congrArg (· * 2 ^ k) hstep
    simp only [Nat.add_mul] at h
    rw [Nat.mul_assoc c' (2 ^ 64) (2 ^ k), Nat.mul_comm (2 ^ 64) (2 ^ k), ← Nat.pow_add] at h
    exact h
  have h2 := telescope2_s384 hacc (by rw [h1]; ac_rfl :
      s * 2 ^ k + c' * 2 ^ (k + 64) = c * 2 ^ k + (x * 2 ^ k + y * 2 ^ k))
  rw [h2]; ac_rfl

private theorem u64_eq_zero_or_one_s384 {x : UInt64} (h : x.toNat ≤ 1) : x = 0 ∨ x = 1 := by
  by_cases h0 : x.toNat = 0
  · left; exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; exact h0)
  · right; exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_one]; omega)

private theorem u64_and_one_of_le_one {x : UInt64} (h : x.toNat ≤ 1) :
    (x &&& 1).toNat = x.toNat := by
  rcases u64_eq_zero_or_one_s384 h with rfl | rfl <;> decide

private theorem condSubMask_eq_s384 (carry borrow : UInt64)
    (hc : carry.toNat ≤ 1) (hb : borrow.toNat ≤ 1) :
    (0 - borrow) &&& (carry - 1) = ctMask (decide (carry.toNat = 0 ∧ borrow.toNat = 1)) := by
  rcases u64_eq_zero_or_one_s384 hc with rfl | rfl <;>
  rcases u64_eq_zero_or_one_s384 hb with rfl | rfl <;> decide

private theorem ite_eq_left_s384 {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) :
    (if p then a else b) = a := by
  split <;> first | rfl | contradiction

private theorem ite_eq_right_s384 {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  split <;> first | rfl | contradiction

private theorem mul_expand6_s384 (x y0 y1 y2 y3 y4 y5 : Nat) :
    x * (y0 + y1 * 2 ^ 64 + y2 * 2 ^ 128 + y3 * 2 ^ 192 + y4 * 2 ^ 256 + y5 * 2 ^ 320) =
      x * y0 + x * y1 * 2 ^ 64 + x * y2 * 2 ^ 128 + x * y3 * 2 ^ 192 +
      x * y4 * 2 ^ 256 + x * y5 * 2 ^ 320 := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      ← Nat.mul_assoc x y1, ← Nat.mul_assoc x y2, ← Nat.mul_assoc x y3,
      ← Nat.mul_assoc x y4, ← Nat.mul_assoc x y5]

private theorem drop_zero_mul_mid_s384 {L X Y c p : Nat} (h : L = X + (Y + 0 * p) + c) :
    L = X + Y + c := by
  rw [Nat.zero_mul, Nat.add_zero] at h; exact h

private theorem two_le_two_pow (k : Nat) (hk : 1 ≤ k) : 2 ≤ 2 ^ k :=
  Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) hk)

private theorem limbs6_eq_l0_of_le_one {l0 l1 l2 l3 l4 l5 p1 p2 p3 p4 p5 : Nat}
    (hp1 : 2 ≤ p1) (hp2 : 2 ≤ p2) (hp3 : 2 ≤ p3) (hp4 : 2 ≤ p4) (hp5 : 2 ≤ p5)
    (hle : l0 + l1 * p1 + l2 * p2 + l3 * p3 + l4 * p4 + l5 * p5 ≤ 1) :
    l0 + l1 * p1 + l2 * p2 + l3 * p3 + l4 * p4 + l5 * p5 = l0 := by
  have h1 : l1 = 0 := by
    by_cases h : l1 = 0
    · exact h
    · have : 1 * 2 ≤ l1 * p1 := Nat.mul_le_mul (by omega) hp1; omega
  have h2 : l2 = 0 := by
    by_cases h : l2 = 0
    · exact h
    · have : 1 * 2 ≤ l2 * p2 := Nat.mul_le_mul (by omega) hp2; omega
  have h3 : l3 = 0 := by
    by_cases h : l3 = 0
    · exact h
    · have : 1 * 2 ≤ l3 * p3 := Nat.mul_le_mul (by omega) hp3; omega
  have h4 : l4 = 0 := by
    by_cases h : l4 = 0
    · exact h
    · have : 1 * 2 ≤ l4 * p4 := Nat.mul_le_mul (by omega) hp4; omega
  have h5 : l5 = 0 := by
    by_cases h : l5 = 0
    · exact h
    · have : 1 * 2 ≤ l5 * p5 := Nat.mul_le_mul (by omega) hp5; omega
  subst h1; subst h2; subst h3; subst h4; subst h5
  simp only [Nat.zero_mul, Nat.add_zero]

private theorem u384_toNat_eq_l0_of_le_one {h : U384} (hle : h.toNat ≤ 1) :
    h.toNat = h.l0.toNat := by
  unfold U384.toNat at hle ⊢
  exact limbs6_eq_l0_of_le_one (two_le_two_pow 64 (by decide)) (two_le_two_pow 128 (by decide))
    (two_le_two_pow 192 (by decide)) (two_le_two_pow 256 (by decide))
    (two_le_two_pow 320 (by decide)) hle

private theorem carry_le_one_of_lt_two_mul_s384 {u c m P : Nat}
    (h : u + c * P < 2 * m) (hm : m < P) : c ≤ 1 := by
  have hlt2 : c * P < 2 * P :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _)
      (Nat.lt_trans h (Nat.mul_lt_mul_of_pos_left hm (by decide)))
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hlt2)

private theorem mod_mul_eq_of_comb_s384 {x y P ab q m : Nat}
    (hx : x = y % m) (hcomb : y * P = ab + q * m) :
    x * P % m = ab % m := by
  rw [hx, Nat.mod_mul_mod, hcomb, Nat.add_mul_mod_self_right]

/-! ## Dedicated 21-multiply `U384.sqr` refinement -/

namespace U384

private theorem sq3_rearr (d0 d1 d2 c01 c02 c12 : Nat) :
    (d0 + c01 + c02) + (c01 + d1 + c12) + (c02 + c12 + d2) =
      (d0 + d1 + d2) + ((c01 + c02 + c12) + (c01 + c02 + c12)) := by omega

private theorem sq3_expand {a0 a1 a2 B B2 B3 B4 : Nat}
    (h2 : B * B = B2) (h3 : B * B2 = B3) (h4 : B2 * B2 = B4) :
    (a0 + a1 * B + a2 * B2) * (a0 + a1 * B + a2 * B2) =
      (a0 * a0 + a1 * a1 * B2 + a2 * a2 * B4) +
      ((a0 * a1 + a0 * a2 * B + a1 * a2 * B2) +
       (a0 * a1 + a0 * a2 * B + a1 * a2 * B2)) * B := by
  have pm : ∀ x y p q r : Nat, p * q = r → (x * p) * (y * q) = x * y * r := by
    intro x y p q r h
    rw [← Nat.mul_assoc (x * p) y q, Nat.mul_right_comm x p y, Nat.mul_assoc (x * y) p q, h]
  have pm0 : ∀ x y p : Nat, (x * p) * y = y * x * p := by
    intro x y p; rw [Nat.mul_right_comm x p y, Nat.mul_comm x y]
  have e0 : a0 * (a0 + a1 * B + a2 * B2) = a0 * a0 + a0 * a1 * B + a0 * a2 * B2 := by
    simp only [Nat.mul_add, ← Nat.mul_assoc]
  have e1 : (a1 * B) * (a0 + a1 * B + a2 * B2) = a0 * a1 * B + a1 * a1 * B2 + a1 * a2 * B3 := by
    simp only [Nat.mul_add]
    rw [pm0 a1 a0 B, pm a1 a1 B B B2 h2, pm a1 a2 B B2 B3 h3]
  have e2 : (a2 * B2) * (a0 + a1 * B + a2 * B2) = a0 * a2 * B2 + a1 * a2 * B3 + a2 * a2 * B4 := by
    simp only [Nat.mul_add]
    rw [pm0 a2 a0 B2, pm a2 a1 B2 B B3 (Nat.mul_comm B2 B ▸ h3), Nat.mul_comm a2 a1,
        pm a2 a2 B2 B2 B4 h4]
  have hsh : (a0 * a1 + a0 * a2 * B + a1 * a2 * B2) * B =
      a0 * a1 * B + a0 * a2 * B2 + a1 * a2 * B3 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc (a0 * a2) B B, h2,
        Nat.mul_assoc (a1 * a2) B2 B, Nat.mul_comm B2 B, h3]
  rw [Nat.add_mul, Nat.add_mul, e0, e1, e2, Nat.add_mul, hsh]
  exact sq3_rearr _ _ _ _ _ _

private theorem mul3x3_shift {a0 a1 a2 a3 a4 a5 B B2 B3 B4 B5 B6 : Nat}
    (h2 : B * B = B2) (h3 : B * B2 = B3) (h4 : B * B3 = B4)
    (h5 : B * B4 = B5) (h6 : B * B5 = B6) :
    (a0 + a1 * B + a2 * B2) * (a3 + a4 * B + a5 * B2) * B3 =
      (a0 * a3 * B2 + (a0 * a4 + a1 * a3) * B3 + (a0 * a5 + a1 * a4 + a2 * a3) * B4 +
       (a1 * a5 + a2 * a4) * B5 + a2 * a5 * B6) * B := by
  have hb22 : B2 * B2 = B4 :=
    calc B2 * B2 = (B * B) * B2 := by rw [h2]
      _ = B * (B * B2) := Nat.mul_assoc B B B2
      _ = B * B3 := by rw [h3]
      _ = B4 := h4
  have pm : ∀ x y p q r : Nat, p * q = r → (x * p) * (y * q) = x * y * r := by
    intro x y p q r h
    rw [← Nat.mul_assoc (x * p) y q, Nat.mul_right_comm x p y, Nat.mul_assoc (x * y) p q, h]
  have pm0 : ∀ x y p : Nat, (x * p) * y = x * y * p := by
    intro x y p; rw [Nat.mul_right_comm x p y]
  have e0 : a0 * (a3 + a4 * B + a5 * B2) = a0 * a3 + a0 * a4 * B + a0 * a5 * B2 := by
    simp only [Nat.mul_add, ← Nat.mul_assoc]
  have e1 : (a1 * B) * (a3 + a4 * B + a5 * B2) = a1 * a3 * B + a1 * a4 * B2 + a1 * a5 * B3 := by
    simp only [Nat.mul_add]
    rw [pm0 a1 a3 B, pm a1 a4 B B B2 h2, pm a1 a5 B B2 B3 h3]
  have e2 : (a2 * B2) * (a3 + a4 * B + a5 * B2) = a2 * a3 * B2 + a2 * a4 * B3 + a2 * a5 * B4 := by
    simp only [Nat.mul_add]
    rw [pm0 a2 a3 B2, pm a2 a4 B2 B B3 (Nat.mul_comm B2 B ▸ h3), pm a2 a5 B2 B2 B4 hb22]
  have hL : (a0 + a1 * B + a2 * B2) * (a3 + a4 * B + a5 * B2) =
      a0 * a3 + (a0 * a4 + a1 * a3) * B + (a0 * a5 + a1 * a4 + a2 * a3) * B2 +
      (a1 * a5 + a2 * a4) * B3 + a2 * a5 * B4 := by
    rw [Nat.add_mul, Nat.add_mul, e0, e1, e2]
    simp only [Nat.add_mul]
    omega
  have hb13 : B * B3 = B4 := h4
  have hb23 : B2 * B3 = B5 :=
    calc B2 * B3 = (B * B) * B3 := by rw [h2]
      _ = B * (B * B3) := Nat.mul_assoc B B B3
      _ = B * B4 := by rw [h4]
      _ = B5 := h5
  have hb33 : B3 * B3 = B6 :=
    calc B3 * B3 = (B * B2) * B3 := by rw [h3]
      _ = B * (B2 * B3) := Nat.mul_assoc B B2 B3
      _ = B * B5 := by rw [hb23]
      _ = B6 := h6
  have hb43 : B4 * B3 = B6 * B :=
    calc B4 * B3 = (B * B3) * B3 := by rw [h4]
      _ = B * (B3 * B3) := Nat.mul_assoc B B3 B3
      _ = B * B6 := by rw [hb33]
      _ = B6 * B := Nat.mul_comm B B6
  have hb21 : B2 * B = B3 := Nat.mul_comm B B2 ▸ h3
  have hb31 : B3 * B = B4 := Nat.mul_comm B B3 ▸ h4
  have hb41 : B4 * B = B5 := Nat.mul_comm B B4 ▸ h5
  have hb51 : B5 * B = B6 := Nat.mul_comm B B5 ▸ h6
  rw [hL]
  simp only [Nat.add_mul, Nat.mul_assoc]
  rw [hb13, hb23, hb33, hb43, hb21, hb31, hb41, hb51]

private theorem sq6_combine_rearr (dL dH oL oM oH B B6 : Nat) :
    (dL + (oL + oL) * B) + ((oM * B) + (oM * B)) + (dH + (oH + oH) * B) * B6 =
      (dL + dH * B6) + (((oL + oM + oH * B6) + (oL + oM + oH * B6)) * B) := by
  have h1 : (dH + (oH + oH) * B) * B6 = dH * B6 + (oH * B6 + oH * B6) * B := by
    rw [Nat.add_mul, Nat.mul_right_comm (oH + oH) B B6, Nat.add_mul]
  rw [h1]
  have h2 : ((oL + oM + oH * B6) + (oL + oM + oH * B6)) * B =
      (oL + oL) * B + (oM * B + oM * B) + (oH * B6 + oH * B6) * B := by
    simp only [Nat.add_mul]; omega
  rw [h2]; omega

private theorem sq6_expand
    {a0 a1 a2 a3 a4 a5 B B2 B3 B4 B5 B6 : Nat}
    (h2 : B * B = B2) (h3 : B * B2 = B3) (h4 : B * B3 = B4)
    (h5 : B * B4 = B5) (h6 : B * B5 = B6) :
    (a0 + a1 * B + a2 * B2 + a3 * B3 + a4 * B4 + a5 * B5) *
      (a0 + a1 * B + a2 * B2 + a3 * B3 + a4 * B4 + a5 * B5) =
    ((a0 * a0 + a1 * a1 * B2 + a2 * a2 * B4) +
     (a3 * a3 + a4 * a4 * B2 + a5 * a5 * B4) * B6) +
    (((a0 * a1 + a0 * a2 * B + (a0 * a3 + a1 * a2) * B2 +
       (a0 * a4 + a1 * a3) * B3 + (a0 * a5 + a1 * a4 + a2 * a3) * B4 +
       (a1 * a5 + a2 * a4) * B5) +
      (a2 * a5 + a3 * a4 + a3 * a5 * B + a4 * a5 * B2) * B6) +
     ((a0 * a1 + a0 * a2 * B + (a0 * a3 + a1 * a2) * B2 +
       (a0 * a4 + a1 * a3) * B3 + (a0 * a5 + a1 * a4 + a2 * a3) * B4 +
       (a1 * a5 + a2 * a4) * B5) +
      (a2 * a5 + a3 * a4 + a3 * a5 * B + a4 * a5 * B2) * B6)) * B := by
  have hb22 : B2 * B2 = B4 :=
    calc B2 * B2 = (B * B) * B2 := by rw [h2]
      _ = B * (B * B2) := Nat.mul_assoc B B B2
      _ = B * B3 := by rw [h3]
      _ = B4 := h4
  have hb23 : B2 * B3 = B5 :=
    calc B2 * B3 = (B * B) * B3 := by rw [h2]
      _ = B * (B * B3) := Nat.mul_assoc B B B3
      _ = B * B4 := by rw [h4]
      _ = B5 := h5
  have hb33 : B3 * B3 = B6 :=
    calc B3 * B3 = (B * B2) * B3 := by rw [h3]
      _ = B * (B2 * B3) := Nat.mul_assoc B B2 B3
      _ = B * B5 := by rw [hb23]
      _ = B6 := h6
  have hsplit : a0 + a1 * B + a2 * B2 + a3 * B3 + a4 * B4 + a5 * B5 =
      (a0 + a1 * B + a2 * B2) + (a3 + a4 * B + a5 * B2) * B3 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc a4 B B3, h4,
        Nat.mul_assoc a5 B2 B3, hb23]
    omega
  rw [hsplit]
  let L := a0 + a1 * B + a2 * B2
  let H := a3 + a4 * B + a5 * B2
  have hLH : (L + H * B3) * (L + H * B3) =
      L * L + (L * H * B3 + L * H * B3) + H * H * B6 := by
    have h1 : (L + H * B3) * (L + H * B3) =
        L * L + L * (H * B3) + (H * B3) * L + (H * B3) * (H * B3) := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    have h2' : L * (H * B3) = L * H * B3 := (Nat.mul_assoc L H B3).symm
    have h3' : (H * B3) * L = L * H * B3 := by
      rw [Nat.mul_right_comm H B3 L, Nat.mul_comm H L]
    have h4' : (H * B3) * (H * B3) = H * H * B6 := by
      rw [← Nat.mul_assoc (H * B3) H B3, Nat.mul_right_comm H B3 H,
          Nat.mul_assoc (H * H) B3 B3, hb33]
    rw [h1, h2', h3', h4']; omega
  change (L + H * B3) * (L + H * B3) = _
  rw [hLH]
  dsimp only [L, H]
  rw [sq3_expand h2 h3 hb22, sq3_expand h2 h3 hb22, mul3x3_shift h2 h3 h4 h5 h6]
  rw [sq6_combine_rearr]
  have hoff :
      (a0 * a1 + a0 * a2 * B + a1 * a2 * B2) +
      (a0 * a3 * B2 + (a0 * a4 + a1 * a3) * B3 + (a0 * a5 + a1 * a4 + a2 * a3) * B4 +
       (a1 * a5 + a2 * a4) * B5 + a2 * a5 * B6) +
      (a3 * a4 + a3 * a5 * B + a4 * a5 * B2) * B6 =
      (a0 * a1 + a0 * a2 * B + (a0 * a3 + a1 * a2) * B2 +
       (a0 * a4 + a1 * a3) * B3 + (a0 * a5 + a1 * a4 + a2 * a3) * B4 +
       (a1 * a5 + a2 * a4) * B5) +
      (a2 * a5 + a3 * a4 + a3 * a5 * B + a4 * a5 * B2) * B6 := by
    simp only [Nat.add_mul]; omega
  rw [hoff]

/-! ### Stage 1: Off-diagonal products (`sqrOffDiag384`) -/

private theorem sqrOffRow0_core
    (mac : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 × UInt64)
    (hmac : ∀ acc x y cin,
      (mac acc x y cin).1.toNat + (mac acc x y cin).2.toNat * 2 ^ 64 =
        acc.toNat + x.toNat * y.toNat + cin.toNat)
    (a : U384) :
    (let (t1, c0) := mac 0 a.l0 a.l1 0
     let (t2, c1) := mac 0 a.l0 a.l2 c0
     let (t3a, c2) := mac 0 a.l0 a.l3 c1
     let (t4a, c3) := mac 0 a.l0 a.l4 c2
     let (t5a, t6a) := mac 0 a.l0 a.l5 c3
     U384.mk t1 t2 t3a t4a t5a t6a).toNat =
      a.l0.toNat * a.l1.toNat + a.l0.toNat * a.l2.toNat * 2 ^ 64 +
      a.l0.toNat * a.l3.toNat * 2 ^ 128 + a.l0.toNat * a.l4.toNat * 2 ^ 192 +
      a.l0.toNat * a.l5.toNat * 2 ^ 256 := by
  have m0 := hmac 0 a.l0 a.l1 0
  rcases hq0 : mac 0 a.l0 a.l1 0 with ⟨t1, c0⟩
  rw [hq0] at m0; dsimp only at m0 ⊢
  have m1 := hmac 0 a.l0 a.l2 c0
  rcases hq1 : mac 0 a.l0 a.l2 c0 with ⟨t2, c1⟩
  rw [hq1] at m1; dsimp only at m1 ⊢
  have m2 := hmac 0 a.l0 a.l3 c1
  rcases hq2 : mac 0 a.l0 a.l3 c1 with ⟨t3a, c2⟩
  rw [hq2] at m2; dsimp only at m2 ⊢
  have m3 := hmac 0 a.l0 a.l4 c2
  rcases hq3 : mac 0 a.l0 a.l4 c2 with ⟨t4a, c3⟩
  rw [hq3] at m3; dsimp only at m3 ⊢
  have m4 := hmac 0 a.l0 a.l5 c3
  rcases hq4 : mac 0 a.l0 a.l5 c3 with ⟨t5a, t6a⟩
  rw [hq4] at m4; dsimp only at m4 ⊢
  rw [UInt64.toNat_zero] at m0 m1 m2 m3 m4
  have s1 := add_chain_step_s384 64 128 rfl m0 m1
  have s2 := add_chain_step_s384 128 192 rfl s1 m2
  have s3 := add_chain_step_s384 192 256 rfl s2 m3
  have s4 := add_chain_step_s384 256 320 rfl s3 m4
  unfold U384.toNat; dsimp only
  have clean : ∀ {L Y p1 p2 p3 p4 : Nat},
      L = ((((0 + 0 * p1) + 0 * p2) + 0 * p3) + 0 * p4) + Y + 0 → L = Y := by
    intro L Y p1 p2 p3 p4 h; simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add] at h; exact h
  exact clean s4

private theorem sqrOffRow0_toNat (a : U384) :
    (sqrOffRow0 a).toNat =
      a.l0.toNat * a.l1.toNat + a.l0.toNat * a.l2.toNat * 2 ^ 64 +
      a.l0.toNat * a.l3.toNat * 2 ^ 128 + a.l0.toNat * a.l4.toNat * 2 ^ 192 +
      a.l0.toNat * a.l5.toNat * 2 ^ 256 := by
  unfold sqrOffRow0
  exact sqrOffRow0_core macU64 macU64_spec a

private theorem sqrOffRow1_core
    (mac : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 × UInt64)
    (hmac : ∀ acc x y cin,
      (mac acc x y cin).1.toNat + (mac acc x y cin).2.toNat * 2 ^ 64 =
        acc.toNat + x.toNat * y.toNat + cin.toNat)
    (a : U384) (t3a t4a t5a t6a : UInt64) :
    let (r1, t7b) :=
      let (t3, c0) := mac t3a a.l1 a.l2 0
      let (t4, c1) := mac t4a a.l1 a.l3 c0
      let (t5b, c2) := mac t5a a.l1 a.l4 c1
      let (t6b, t7b) := mac t6a a.l1 a.l5 c2
      (U256.mk t3 t4 t5b t6b, t7b)
    r1.toNat + t7b.toNat * 2 ^ 256 =
      (t3a.toNat + t4a.toNat * 2 ^ 64 + t5a.toNat * 2 ^ 128 + t6a.toNat * 2 ^ 192) +
      (a.l1.toNat * a.l2.toNat + a.l1.toNat * a.l3.toNat * 2 ^ 64 +
       a.l1.toNat * a.l4.toNat * 2 ^ 128 + a.l1.toNat * a.l5.toNat * 2 ^ 192) := by
  have m0 := hmac t3a a.l1 a.l2 0
  rcases hq0 : mac t3a a.l1 a.l2 0 with ⟨t3, c0⟩
  rw [hq0] at m0; dsimp only at m0 ⊢
  have m1 := hmac t4a a.l1 a.l3 c0
  rcases hq1 : mac t4a a.l1 a.l3 c0 with ⟨t4, c1⟩
  rw [hq1] at m1; dsimp only at m1 ⊢
  have m2 := hmac t5a a.l1 a.l4 c1
  rcases hq2 : mac t5a a.l1 a.l4 c1 with ⟨t5b, c2⟩
  rw [hq2] at m2; dsimp only at m2 ⊢
  have m3 := hmac t6a a.l1 a.l5 c2
  rcases hq3 : mac t6a a.l1 a.l5 c2 with ⟨t6b, t7b⟩
  rw [hq3] at m3; dsimp only at m3 ⊢
  rw [UInt64.toNat_zero] at m0
  have s1 := add_chain_step_s384 64 128 rfl m0 m1
  have s2 := add_chain_step_s384 128 192 rfl s1 m2
  have s3 := add_chain_step_s384 192 256 rfl s2 m3
  rw [Nat.add_zero] at s3
  unfold U256.toNat; dsimp only
  exact s3

private theorem sqrOffRow1_toNat (a : U384) (t3a t4a t5a t6a : UInt64) :
    let (r1, t7b) := sqrOffRow1 a t3a t4a t5a t6a
    r1.toNat + t7b.toNat * 2 ^ 256 =
      (t3a.toNat + t4a.toNat * 2 ^ 64 + t5a.toNat * 2 ^ 128 + t6a.toNat * 2 ^ 192) +
      (a.l1.toNat * a.l2.toNat + a.l1.toNat * a.l3.toNat * 2 ^ 64 +
       a.l1.toNat * a.l4.toNat * 2 ^ 128 + a.l1.toNat * a.l5.toNat * 2 ^ 192) := by
  unfold sqrOffRow1
  exact sqrOffRow1_core macU64 macU64_spec a t3a t4a t5a t6a

private theorem row234_combine
    {t5 t6 t7 t8 t9 t10 t7c t8c t9d t5b t6b t7b p23 p24 p25 p34 p35 p45 B B2 B3 B4 B5 : Nat}
    (_hB2 : B * B = B2) (hB3 : B * B2 = B3) (hB4 : B2 * B2 = B4) (hB5 : B * B4 = B5)
    (h2 : t5 + t6 * B + t7c * B2 + t8c * B3 =
      (t5b + t6b * B + t7b * B2) + (p23 + p24 * B + p25 * B2))
    (h3 : t7 + t8 * B + t9d * B2 = (t7c + t8c * B) + (p34 + p35 * B))
    (h4 : t9 + t10 * B = t9d + p45) :
    (t5 + t6 * B) + (t7 + t8 * B + t9 * B2 + t10 * B3) * B2 =
      (t5b + t6b * B + t7b * B2) +
      (p23 + p24 * B + (p25 + p34) * B2 + p35 * B3 + p45 * B4) := by
  have hb31 : B3 * B2 = B5 := by rw [← hB3, Nat.mul_assoc, hB4, hB5]
  have s3 : t7 * B2 + t8 * B3 + t9d * B4 = (t7c * B2 + t8c * B3) + (p34 * B2 + p35 * B3) := by
    have h := congrArg (· * B2) h3
    simp only [Nat.add_mul, Nat.mul_assoc] at h
    rw [hB3, hB4] at h
    exact h
  have s4 : t9 * B4 + t10 * B5 = t9d * B4 + p45 * B4 := by
    have h := congrArg (· * B4) h4
    simp only [Nat.add_mul, Nat.mul_assoc] at h
    rw [hB5] at h
    exact h
  have s23 : (t5 + t6 * B) + (t7 * B2 + t8 * B3) + t9d * B4 =
      ((t5b + t6b * B + t7b * B2) + (p23 + p24 * B + p25 * B2)) + (p34 * B2 + p35 * B3) :=
    telescope2_s384 (by omega : (t5 + t6 * B) + (t7c * B2 + t8c * B3) = _)
      (by omega : (t7 * B2 + t8 * B3) + t9d * B4 = (t7c * B2 + t8c * B3) + (p34 * B2 + p35 * B3))
  have s234 := telescope_right_s384 s23 s4
  have hL : (t5 + t6 * B) + (t7 + t8 * B + t9 * B2 + t10 * B3) * B2 =
      (t5 + t6 * B) + (t7 * B2 + t8 * B3) + (t9 * B4 + t10 * B5) := by
    simp only [Nat.add_mul, Nat.mul_assoc]
    rw [hB3, hB4, hb31]; omega
  rw [hL, s234, Nat.add_mul p25 p34 B2]; omega

private theorem sqrOffRow234_core
    (mac : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 × UInt64)
    (hmac : ∀ acc x y cin,
      (mac acc x y cin).1.toNat + (mac acc x y cin).2.toNat * 2 ^ 64 =
        acc.toNat + x.toNat * y.toNat + cin.toNat)
    (a : U384) (t5b t6b t7b : UInt64) :
    let r2 :=
      let (t5, c0) := mac t5b a.l2 a.l3 0
      let (t6, c1) := mac t6b a.l2 a.l4 c0
      let (t7c, t8c) := mac t7b a.l2 a.l5 c1
      let (t7, c2) := mac t7c a.l3 a.l4 0
      let (t8, t9d) := mac t8c a.l3 a.l5 c2
      let (t9, t10) := mac t9d a.l4 a.l5 0
      U384.mk t5 t6 t7 t8 t9 t10
    (r2.l0.toNat + r2.l1.toNat * 2 ^ 64) +
      (U256.mk r2.l2 r2.l3 r2.l4 r2.l5).toNat * 2 ^ 128 =
      (t5b.toNat + t6b.toNat * 2 ^ 64 + t7b.toNat * 2 ^ 128) +
      (a.l2.toNat * a.l3.toNat + a.l2.toNat * a.l4.toNat * 2 ^ 64 +
       (a.l2.toNat * a.l5.toNat + a.l3.toNat * a.l4.toNat) * 2 ^ 128 +
       a.l3.toNat * a.l5.toNat * 2 ^ 192 + a.l4.toNat * a.l5.toNat * 2 ^ 256) := by
  have m0 := hmac t5b a.l2 a.l3 0
  rcases hq0 : mac t5b a.l2 a.l3 0 with ⟨t5, c0⟩
  rw [hq0] at m0; dsimp only at m0 ⊢
  have m1 := hmac t6b a.l2 a.l4 c0
  rcases hq1 : mac t6b a.l2 a.l4 c0 with ⟨t6, c1⟩
  rw [hq1] at m1; dsimp only at m1 ⊢
  have m2 := hmac t7b a.l2 a.l5 c1
  rcases hq2 : mac t7b a.l2 a.l5 c1 with ⟨t7c, t8c⟩
  rw [hq2] at m2; dsimp only at m2 ⊢
  have m3 := hmac t7c a.l3 a.l4 0
  rcases hq3 : mac t7c a.l3 a.l4 0 with ⟨t7, c2⟩
  rw [hq3] at m3; dsimp only at m3 ⊢
  have m4 := hmac t8c a.l3 a.l5 c2
  rcases hq4 : mac t8c a.l3 a.l5 c2 with ⟨t8, t9d⟩
  rw [hq4] at m4; dsimp only at m4 ⊢
  have m5 := hmac t9d a.l4 a.l5 0
  rcases hq5 : mac t9d a.l4 a.l5 0 with ⟨t9, t10⟩
  rw [hq5] at m5; dsimp only at m5 ⊢
  rw [UInt64.toNat_zero] at m0 m3 m5
  have s01 := add_chain_step_s384 64 128 rfl m0 m1
  have s02 := add_chain_step_s384 128 192 rfl s01 m2
  rw [Nat.add_zero] at s02
  have s34 := add_chain_step_s384 64 128 rfl m3 m4
  rw [Nat.add_zero] at s34
  rw [Nat.add_zero] at m5
  unfold U256.toNat; dsimp only
  exact row234_combine (pow2_mul_pow2_s384 64 64 128 rfl) (pow2_mul_pow2_s384 64 128 192 rfl)
    (pow2_mul_pow2_s384 128 128 256 rfl) (pow2_mul_pow2_s384 64 256 320 rfl) s02 s34 m5

private theorem sqrOffRow234_toNat (a : U384) (t5b t6b t7b : UInt64) :
    let r2 := sqrOffRow234 a t5b t6b t7b
    (r2.l0.toNat + r2.l1.toNat * 2 ^ 64) +
      (U256.mk r2.l2 r2.l3 r2.l4 r2.l5).toNat * 2 ^ 128 =
      (t5b.toNat + t6b.toNat * 2 ^ 64 + t7b.toNat * 2 ^ 128) +
      (a.l2.toNat * a.l3.toNat + a.l2.toNat * a.l4.toNat * 2 ^ 64 +
       (a.l2.toNat * a.l5.toNat + a.l3.toNat * a.l4.toNat) * 2 ^ 128 +
       a.l3.toNat * a.l5.toNat * 2 ^ 192 + a.l4.toNat * a.l5.toNat * 2 ^ 256) := by
  unfold sqrOffRow234
  exact sqrOffRow234_core macU64 macU64_spec a t5b t6b t7b

private theorem offdiag384_combine
    {t1 t2 t3a t4a t5a t6a t3 t4 t5b t6b t7b t5 t6 H : Nat}
    {p01 p02 p03 p04 p05 p12 p13 p14 p15 p23 p24 p25 p34 p35 p45 B B2 B3 B4 B5 B6 : Nat}
    (h2 : B * B = B2) (h3 : B * B2 = B3) (h4 : B * B3 = B4)
    (h5 : B * B4 = B5) (h6 : B * B5 = B6)
    (hr0 : t1 + t2 * B + t3a * B2 + t4a * B3 + t5a * B4 + t6a * B5 =
      p01 + p02 * B + p03 * B2 + p04 * B3 + p05 * B4)
    (hr1 : (t3 + t4 * B + t5b * B2 + t6b * B3) + t7b * B4 =
      (t3a + t4a * B + t5a * B2 + t6a * B3) + (p12 + p13 * B + p14 * B2 + p15 * B3))
    (hr2 : (t5 + t6 * B) + H * B2 =
      (t5b + t6b * B + t7b * B2) + (p23 + p24 * B + (p25 + p34) * B2 + p35 * B3 + p45 * B4)) :
    (t1 + t2 * B + t3 * B2 + t4 * B3 + t5 * B4 + t6 * B5) + H * B6 =
      (p01 + p02 * B + (p03 + p12) * B2 + (p04 + p13) * B3 +
       (p05 + p14 + p23) * B4 + (p15 + p24) * B5) +
      (p25 + p34 + p35 * B + p45 * B2) * B6 := by
  have hb22 : B2 * B2 = B4 :=
    calc B2 * B2 = (B * B) * B2 := by rw [h2]
      _ = B * (B * B2) := Nat.mul_assoc B B B2
      _ = B * B3 := by rw [h3]
      _ = B4 := h4
  have hb32 : B3 * B2 = B5 :=
    calc B3 * B2 = (B * B2) * B2 := by rw [h3]
      _ = B * (B2 * B2) := Nat.mul_assoc B B2 B2
      _ = B * B4 := by rw [hb22]
      _ = B5 := h5
  have hb42 : B4 * B2 = B6 :=
    calc B4 * B2 = (B * B3) * B2 := by rw [h4]
      _ = B * (B3 * B2) := Nat.mul_assoc B B3 B2
      _ = B * B5 := by rw [hb32]
      _ = B6 := h6
  have hb24 : B2 * B4 = B6 := Nat.mul_comm B4 B2 ▸ hb42
  have hb34 : B3 * B4 = B * B6 :=
    calc B3 * B4 = (B * B2) * B4 := by rw [h3]
      _ = B * (B2 * B4) := Nat.mul_assoc B B2 B4
      _ = B * B6 := by rw [hb24]
  have hb44 : B4 * B4 = B2 * B6 :=
    calc B4 * B4 = (B2 * B2) * B4 := by rw [hb22]
      _ = B2 * (B2 * B4) := Nat.mul_assoc B2 B2 B4
      _ = B2 * B6 := by rw [hb24]
  have s1 : (t3 * B2 + t4 * B3) + (t5b * B4 + t6b * B5 + t7b * B6) =
      (t3a * B2 + t4a * B3 + t5a * B4 + t6a * B5) +
      (p12 * B2 + p13 * B3 + p14 * B4 + p15 * B5) := by
    have h := congrArg (· * B2) hr1
    simp only [Nat.add_mul, Nat.mul_assoc] at h
    rw [h3, hb22, hb32, hb42] at h; omega
  have s2 : (t5 * B4 + t6 * B5) + H * B6 =
      (t5b * B4 + t6b * B5 + t7b * B6) +
      (p23 * B4 + p24 * B5 + (p25 + p34) * B6 + p35 * (B * B6) + p45 * (B2 * B6)) := by
    have h := congrArg (· * B4) hr2
    simp only [Nat.add_mul, Nat.mul_assoc] at h
    rw [h5, hb24, hb34, hb44] at h
    rw [Nat.add_mul p25 p34 B6]
    omega
  have c01 := telescope2_s384
    (by omega : (t1 + t2 * B) + (t3a * B2 + t4a * B3 + t5a * B4 + t6a * B5) =
      p01 + p02 * B + p03 * B2 + p04 * B3 + p05 * B4)
    (by omega : (t3 * B2 + t4 * B3) + (t5b * B4 + t6b * B5 + t7b * B6) =
      (t3a * B2 + t4a * B3 + t5a * B4 + t6a * B5) +
      (p12 * B2 + p13 * B3 + p14 * B4 + p15 * B5))
  have c012 := telescope_right_s384 c01 s2
  have htail : (p25 + p34 + p35 * B + p45 * B2) * B6 =
      (p25 + p34) * B6 + p35 * (B * B6) + p45 * (B2 * B6) := by
    simp only [Nat.add_mul, Nat.mul_assoc]
  rw [htail]
  simp only [Nat.add_mul] at c012 ⊢
  omega

private theorem sqrOffDiag384_toNat (a : U384) :
    let (offLo, offHi) := sqrOffDiag384 a
    offLo.toNat + offHi.toNat * 2 ^ 384 =
      (a.l0.toNat * a.l1.toNat + a.l0.toNat * a.l2.toNat * 2 ^ 64 +
       (a.l0.toNat * a.l3.toNat + a.l1.toNat * a.l2.toNat) * 2 ^ 128 +
       (a.l0.toNat * a.l4.toNat + a.l1.toNat * a.l3.toNat) * 2 ^ 192 +
       (a.l0.toNat * a.l5.toNat + a.l1.toNat * a.l4.toNat + a.l2.toNat * a.l3.toNat) * 2 ^ 256 +
       (a.l1.toNat * a.l5.toNat + a.l2.toNat * a.l4.toNat) * 2 ^ 320) +
      (a.l2.toNat * a.l5.toNat + a.l3.toNat * a.l4.toNat +
       a.l3.toNat * a.l5.toNat * 2 ^ 64 + a.l4.toNat * a.l5.toNat * 2 ^ 128) * 2 ^ 384 := by
  unfold sqrOffDiag384
  have hr0 := sqrOffRow0_toNat a
  rcases h0 : sqrOffRow0 a with ⟨t1, t2, t3a, t4a, t5a, t6a⟩
  rw [h0] at hr0; dsimp only at hr0 ⊢
  have hr1 := sqrOffRow1_toNat a t3a t4a t5a t6a
  rcases h1 : sqrOffRow1 a t3a t4a t5a t6a with ⟨⟨t3, t4, t5b, t6b⟩, t7b⟩
  rw [h1] at hr1; dsimp only at hr1 ⊢
  have hr2 := sqrOffRow234_toNat a t5b t6b t7b
  rcases h2 : sqrOffRow234 a t5b t6b t7b with ⟨t5, t6, t7, t8, t9, t10⟩
  rw [h2] at hr2; dsimp only at hr2 ⊢
  unfold U384.toNat at hr0 ⊢
  unfold U256.toNat at hr1
  dsimp only at hr0 hr1 hr2 ⊢
  exact offdiag384_combine
    (pow2_mul_pow2_s384 64 64 128 rfl) (pow2_mul_pow2_s384 64 128 192 rfl)
    (pow2_mul_pow2_s384 64 192 256 rfl) (pow2_mul_pow2_s384 64 256 320 rfl)
    (pow2_mul_pow2_s384 64 320 384 rfl) hr0 hr1 hr2

/-! ### Stage 2: Doubling the 10-limb off-diagonal sum (`sqrDouble384`) -/

private theorem double384_combine {dLo c0 lo dHi c1 hi P256 P384 : Nat}
    (h1 : dLo + c0 * P384 = lo + lo)
    (h2 : dHi + c1 * P256 = hi + hi + c0) :
    dLo + (dHi + c1 * P256) * P384 = (lo + hi * P384) + (lo + hi * P384) := by
  rw [h2, Nat.add_mul, Nat.add_mul]
  omega

private theorem sqrDouble384_toNat (lo : U384) (hi : U256) :
    let (dLo, dHi, d11) := sqrDouble384 lo hi
    dLo.toNat + (dHi.toNat + d11.toNat * 2 ^ 256) * 2 ^ 384 =
      (lo.toNat + hi.toNat * 2 ^ 384) + (lo.toNat + hi.toNat * 2 ^ 384) := by
  unfold sqrDouble384
  have h1 := U384.toNat_addWithCarry lo lo 0
  rcases hq1 : U384.addWithCarry lo lo 0 with ⟨dLo, c0⟩
  rw [hq1] at h1; dsimp only at h1 ⊢
  have h0and : ((0 : UInt64) &&& 1).toNat = 0 := by decide
  have h1' : dLo.toNat + c0.toNat * 2 ^ 384 = lo.toNat + lo.toNat := by
    have ha := h1.1; rw [h0and, Nat.add_zero] at ha; exact ha
  have h2 := U256.toNat_addWithCarry hi hi c0
  rcases hq2 : U256.addWithCarry hi hi c0 with ⟨dHi, c1⟩
  rw [hq2] at h2; dsimp only at h2 ⊢
  have h2' : dHi.toNat + c1.toNat * 2 ^ 256 = hi.toNat + hi.toNat + c0.toNat := by
    have ha := h2.1; rw [u64_and_one_of_le_one h1.2] at ha; exact ha
  exact double384_combine h1' h2'

/-! ### Stage 3: Adding the 6 diagonal squares (`sqrAddDiagLo`, `sqrAddDiagHi`, `U384.toNat_sqr`) -/

private theorem diagLo_clean
    {L d0 d1 d2 d3 d4 A0 A1 A2 p1 p2 p3 p4 p5 q1 q3 q5 r2 r4 : Nat}
    (h : L =
      (((((0 + d0 * p1) + d1 * p2) + d2 * p3) + d3 * p4) + d4 * p5) +
      (((((A0 + 0 * q1) + A1 * r2) + 0 * q3) + A2 * r4) + 0 * q5) + 0) :
    L = (A0 + A1 * r2 + A2 * r4) +
      (d0 * p1 + d1 * p2 + d2 * p3 + d3 * p4 + d4 * p5) := by
  simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add] at h
  omega

private theorem sqrAddDiagLo_core
    (mac : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 × UInt64)
    (hmac : ∀ acc x y cin,
      (mac acc x y cin).1.toNat + (mac acc x y cin).2.toNat * 2 ^ 64 =
        acc.toNat + x.toNat * y.toNat + cin.toNat)
    (adc : UInt64 → UInt64 → UInt64 → UInt64 × UInt64)
    (hadc : ∀ x y cin, cin.toNat ≤ 1 →
      (adc x y cin).1.toNat + (adc x y cin).2.toNat * 2 ^ 64 =
        x.toNat + y.toNat + cin.toNat ∧ (adc x y cin).2.toNat ≤ 1)
    (a dLo : U384) :
    let (rLo, k5) :=
      let (r0, k0) := mac 0 a.l0 a.l0 0
      let (r1, k1) := adc dLo.l0 k0 0
      let (r2, k2) := mac dLo.l1 a.l1 a.l1 k1
      let (r3, k3) := adc dLo.l2 k2 0
      let (r4, k4) := mac dLo.l3 a.l2 a.l2 k3
      let (r5, k5) := adc dLo.l4 k4 0
      (U384.mk r0 r1 r2 r3 r4 r5, k5)
    rLo.toNat + k5.toNat * 2 ^ 384 =
      (a.l0.toNat * a.l0.toNat + a.l1.toNat * a.l1.toNat * 2 ^ 128 +
       a.l2.toNat * a.l2.toNat * 2 ^ 256) +
      (dLo.l0.toNat + dLo.l1.toNat * 2 ^ 64 + dLo.l2.toNat * 2 ^ 128 +
       dLo.l3.toNat * 2 ^ 192 + dLo.l4.toNat * 2 ^ 256) * 2 ^ 64 := by
  have h0le : (0 : UInt64).toNat ≤ 1 := by decide
  have md0 := hmac 0 a.l0 a.l0 0
  rcases hq0 : mac 0 a.l0 a.l0 0 with ⟨r0, k0⟩
  rw [hq0] at md0; dsimp only at md0 ⊢
  have hk1 := (hadc dLo.l0 k0 0 h0le).1
  rcases hq1 : adc dLo.l0 k0 0 with ⟨r1, k1⟩
  rw [hq1] at hk1; dsimp only at hk1 ⊢
  have md1 := hmac dLo.l1 a.l1 a.l1 k1
  rcases hq2 : mac dLo.l1 a.l1 a.l1 k1 with ⟨r2, k2⟩
  rw [hq2] at md1; dsimp only at md1 ⊢
  have hk3 := (hadc dLo.l2 k2 0 h0le).1
  rcases hq3 : adc dLo.l2 k2 0 with ⟨r3, k3⟩
  rw [hq3] at hk3; dsimp only at hk3 ⊢
  have md2 := hmac dLo.l3 a.l2 a.l2 k3
  rcases hq4 : mac dLo.l3 a.l2 a.l2 k3 with ⟨r4, k4⟩
  rw [hq4] at md2; dsimp only at md2 ⊢
  have hk5 := (hadc dLo.l4 k4 0 h0le).1
  rcases hq5 : adc dLo.l4 k4 0 with ⟨r5, k5⟩
  rw [hq5] at hk5; dsimp only at hk5 ⊢
  have hk1' : r1.toNat + k1.toNat * 2 ^ 64 = dLo.l0.toNat + 0 + k0.toNat := by
    simp only [UInt64.toNat_zero, Nat.add_zero] at hk1; rw [Nat.add_zero]; exact hk1
  have hk3' : r3.toNat + k3.toNat * 2 ^ 64 = dLo.l2.toNat + 0 + k2.toNat := by
    simp only [UInt64.toNat_zero, Nat.add_zero] at hk3; rw [Nat.add_zero]; exact hk3
  have hk5' : r5.toNat + k5.toNat * 2 ^ 64 = dLo.l4.toNat + 0 + k4.toNat := by
    simp only [UInt64.toNat_zero, Nat.add_zero] at hk5; rw [Nat.add_zero]; exact hk5
  have rs1 := add_chain_step_s384 64 128 rfl md0 hk1'
  have rs2 := add_chain_step_s384 128 192 rfl rs1 md1
  have rs3 := add_chain_step_s384 192 256 rfl rs2 hk3'
  have rs4 := add_chain_step_s384 256 320 rfl rs3 md2
  have rs5 := add_chain_step_s384 320 384 rfl rs4 hk5'
  rw [UInt64.toNat_zero] at rs5
  have rs5' := diagLo_clean rs5
  have hdShift :
      (dLo.l0.toNat + dLo.l1.toNat * 2 ^ 64 + dLo.l2.toNat * 2 ^ 128 +
       dLo.l3.toNat * 2 ^ 192 + dLo.l4.toNat * 2 ^ 256) * 2 ^ 64 =
      dLo.l0.toNat * 2 ^ 64 + dLo.l1.toNat * 2 ^ 128 + dLo.l2.toNat * 2 ^ 192 +
      dLo.l3.toNat * 2 ^ 256 + dLo.l4.toNat * 2 ^ 320 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
        mul_shift_eq_s384 64 64 128 rfl, mul_shift_eq_s384 128 64 192 rfl,
        mul_shift_eq_s384 192 64 256 rfl, mul_shift_eq_s384 256 64 320 rfl]
  unfold U384.toNat; dsimp only
  rw [hdShift]
  exact rs5'

private theorem sqrAddDiagLo_toNat (a dLo : U384) :
    let (rLo, k5) := sqrAddDiagLo a dLo
    rLo.toNat + k5.toNat * 2 ^ 384 =
      (a.l0.toNat * a.l0.toNat + a.l1.toNat * a.l1.toNat * 2 ^ 128 +
       a.l2.toNat * a.l2.toNat * 2 ^ 256) +
      (dLo.l0.toNat + dLo.l1.toNat * 2 ^ 64 + dLo.l2.toNat * 2 ^ 128 +
       dLo.l3.toNat * 2 ^ 192 + dLo.l4.toNat * 2 ^ 256) * 2 ^ 64 := by
  unfold sqrAddDiagLo
  exact sqrAddDiagLo_core macU64 macU64_spec adcU64Bit adcU64Bit_spec a dLo

private theorem diagHi_clean
    {S k10 d6 d7 d8 d9 d10 d11 A3 A4 A5 k5 p1 p2 p3 p4 p5 q1 q3 r2 r4 : Nat}
    (h : S + k10 * p5 =
      ((((d6 + d7 * p1) + d8 * p2) + d9 * p3) + d10 * p4) +
      ((((A3 + 0 * q1) + A4 * r2) + 0 * q3) + A5 * r4) + k5) :
    S + (d11 + k10) * p5 =
      (A3 + A4 * r2 + A5 * r4) +
      (d6 + (d7 * p1 + d8 * p2 + d9 * p3 + d10 * p4) + d11 * p5) + k5 := by
  simp only [Nat.zero_mul, Nat.add_zero] at h
  rw [Nat.add_mul d11 k10 p5]
  omega

private theorem sqrAddDiagHi_core
    (mac : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 × UInt64)
    (hmac : ∀ acc x y cin,
      (mac acc x y cin).1.toNat + (mac acc x y cin).2.toNat * 2 ^ 64 =
        acc.toNat + x.toNat * y.toNat + cin.toNat)
    (adc : UInt64 → UInt64 → UInt64 → UInt64 × UInt64)
    (hadc : ∀ x y cin, cin.toNat ≤ 1 →
      (adc x y cin).1.toNat + (adc x y cin).2.toNat * 2 ^ 64 =
        x.toNat + y.toNat + cin.toNat ∧ (adc x y cin).2.toNat ≤ 1)
    (a : U384) (d6 : UInt64) (dHi : U256) (d11 k5 : UInt64)
    (hbound :
      (a.l3.toNat * a.l3.toNat + a.l4.toNat * a.l4.toNat * 2 ^ 128 +
       a.l5.toNat * a.l5.toNat * 2 ^ 256) +
      (d6.toNat + dHi.toNat * 2 ^ 64 + d11.toNat * 2 ^ 320) + k5.toNat < 2 ^ 64 * 2 ^ 320) :
    (let (r6, k6) := mac d6 a.l3 a.l3 k5
     let (r7, k7) := adc dHi.l0 k6 0
     let (r8, k8) := mac dHi.l1 a.l4 a.l4 k7
     let (r9, k9) := adc dHi.l2 k8 0
     let (r10, k10) := mac dHi.l3 a.l5 a.l5 k9
     U384.mk r6 r7 r8 r9 r10 (d11 + k10)).toNat =
      (a.l3.toNat * a.l3.toNat + a.l4.toNat * a.l4.toNat * 2 ^ 128 +
       a.l5.toNat * a.l5.toNat * 2 ^ 256) +
      (d6.toNat + dHi.toNat * 2 ^ 64 + d11.toNat * 2 ^ 320) + k5.toNat := by
  have h0le : (0 : UInt64).toNat ≤ 1 := by decide
  have md3 := hmac d6 a.l3 a.l3 k5
  rcases hq0 : mac d6 a.l3 a.l3 k5 with ⟨r6, k6⟩
  rw [hq0] at md3; dsimp only at md3 ⊢
  have hk7 := (hadc dHi.l0 k6 0 h0le).1
  rcases hq1 : adc dHi.l0 k6 0 with ⟨r7, k7⟩
  rw [hq1] at hk7; dsimp only at hk7 ⊢
  have md4 := hmac dHi.l1 a.l4 a.l4 k7
  rcases hq2 : mac dHi.l1 a.l4 a.l4 k7 with ⟨r8, k8⟩
  rw [hq2] at md4; dsimp only at md4 ⊢
  have hk9 := (hadc dHi.l2 k8 0 h0le).1
  rcases hq3 : adc dHi.l2 k8 0 with ⟨r9, k9⟩
  rw [hq3] at hk9; dsimp only at hk9 ⊢
  have md5 := hmac dHi.l3 a.l5 a.l5 k9
  rcases hq4 : mac dHi.l3 a.l5 a.l5 k9 with ⟨r10, k10⟩
  rw [hq4] at md5; dsimp only at md5 ⊢
  have hk7' : r7.toNat + k7.toNat * 2 ^ 64 = dHi.l0.toNat + 0 + k6.toNat := by
    simp only [UInt64.toNat_zero, Nat.add_zero] at hk7; rw [Nat.add_zero]; exact hk7
  have hk9' : r9.toNat + k9.toNat * 2 ^ 64 = dHi.l2.toNat + 0 + k8.toNat := by
    simp only [UInt64.toNat_zero, Nat.add_zero] at hk9; rw [Nat.add_zero]; exact hk9
  have rs1 := add_chain_step_s384 64 128 rfl md3 hk7'
  have rs2 := add_chain_step_s384 128 192 rfl rs1 md4
  have rs3 := add_chain_step_s384 192 256 rfl rs2 hk9'
  have rs4 := add_chain_step_s384 256 320 rfl rs3 md5
  have rs4' := diagHi_clean (d11 := d11.toNat) rs4
  have hdHiShift : dHi.toNat * 2 ^ 64 =
      dHi.l0.toNat * 2 ^ 64 + dHi.l1.toNat * 2 ^ 128 +
      dHi.l2.toNat * 2 ^ 192 + dHi.l3.toNat * 2 ^ 256 := by
    unfold U256.toNat
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul,
        mul_shift_eq_s384 64 64 128 rfl, mul_shift_eq_s384 128 64 192 rfl,
        mul_shift_eq_s384 192 64 256 rfl]
  rw [← hdHiShift] at rs4'
  have hr11Lt : d11.toNat + k10.toNat < 2 ^ 64 := by
    have hle : (d11.toNat + k10.toNat) * 2 ^ 320 ≤
        (a.l3.toNat * a.l3.toNat + a.l4.toNat * a.l4.toNat * 2 ^ 128 +
         a.l5.toNat * a.l5.toNat * 2 ^ 256) +
        (d6.toNat + dHi.toNat * 2 ^ 64 + d11.toNat * 2 ^ 320) + k5.toNat := by
      rw [← rs4']; exact Nat.le_add_left _ _
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hle hbound)
  have hr11 : (d11 + k10).toNat = d11.toNat + k10.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hr11Lt]
  unfold U384.toNat; dsimp only
  rw [hr11]
  exact rs4'

private theorem sqrAddDiagHi_toNat (a : U384) (d6 : UInt64) (dHi : U256) (d11 k5 : UInt64)
    (hbound :
      (a.l3.toNat * a.l3.toNat + a.l4.toNat * a.l4.toNat * 2 ^ 128 +
       a.l5.toNat * a.l5.toNat * 2 ^ 256) +
      (d6.toNat + dHi.toNat * 2 ^ 64 + d11.toNat * 2 ^ 320) + k5.toNat < 2 ^ 64 * 2 ^ 320) :
    (sqrAddDiagHi a d6 dHi d11 k5).toNat =
      (a.l3.toNat * a.l3.toNat + a.l4.toNat * a.l4.toNat * 2 ^ 128 +
       a.l5.toNat * a.l5.toNat * 2 ^ 256) +
      (d6.toNat + dHi.toNat * 2 ^ 64 + d11.toNat * 2 ^ 320) + k5.toNat := by
  unfold sqrAddDiagHi
  exact sqrAddDiagHi_core macU64 macU64_spec adcU64Bit adcU64Bit_spec a d6 dHi d11 k5 hbound

private theorem addDiag_combine {rLo k5 diagLo diagHi dLoRest d6 dHi d11 B B4 B5 B6 sq : Nat}
    (hB5 : B * B4 = B5) (hB6 : B * B5 = B6)
    (hlo : rLo + k5 * B6 = diagLo + dLoRest * B)
    (hdbl : (dLoRest + d6 * B5) + (dHi + d11 * B4) * B6 = sq) :
    rLo + (diagHi + (d6 + dHi * B + d11 * B5) + k5) * B6 =
      (diagLo + diagHi * B6) + sq * B := by
  have hsq : sq * B = dLoRest * B + (d6 + dHi * B + d11 * B5) * B6 := by
    rw [← hdbl, Nat.add_mul, Nat.add_mul, Nat.mul_assoc d6 B5 B, Nat.mul_comm B5 B, hB6,
        Nat.mul_right_comm (dHi + d11 * B4) B6 B, Nat.add_mul dHi (d11 * B4) B,
        Nat.mul_assoc d11 B4 B, Nat.mul_comm B4 B, hB5]
    simp only [Nat.add_mul]; omega
  rw [hsq, Nat.add_mul, Nat.add_mul]
  omega

private theorem toNat_sqr384_core (a : U384) (diagLo diagHi B B4 B5 B6 : Nat)
    (dLoRest : U384 → Nat)
    (hB5 : B * B4 = B5) (hB6 : B * B5 = B6)
    (hdLoSplit : ∀ d : U384, d.toNat = dLoRest d + d.l5.toNat * B5)
    (off : U384 × U256)
    (dbl : U384 × U256 × UInt64)
    (addLo : U384 → U384 × UInt64)
    (addHi : UInt64 → U256 → UInt64 → UInt64 → U384)
    (hdbl : let (dLo, dHi, d11) := dbl
      dLo.toNat + (dHi.toNat + d11.toNat * B4) * B6 =
        (off.1.toNat + off.2.toNat * B6) + (off.1.toNat + off.2.toNat * B6))
    (hlo : ∀ dLo : U384, let (rLo, k5) := addLo dLo
      rLo.toNat + k5.toNat * B6 = diagLo + dLoRest dLo * B)
    (hhi : ∀ d6 dHi d11 k5,
      diagHi + (d6.toNat + dHi.toNat * B + d11.toNat * B5) + k5.toNat < B * B5 →
      (addHi d6 dHi d11 k5).toNat =
        diagHi + (d6.toNat + dHi.toNat * B + d11.toNat * B5) + k5.toNat)
    (hsq : (diagLo + diagHi * B6) +
      ((off.1.toNat + off.2.toNat * B6) + (off.1.toNat + off.2.toNat * B6)) * B =
      a.toNat * a.toNat)
    (haLt : a.toNat < B6) :
    (let (dLo, dHi, d11) := dbl
     let (rLo, k5) := addLo dLo
     rLo.toNat + (addHi dLo.l5 dHi d11 k5).toNat * B6) = a.toNat * a.toNat := by
  rcases dbl with ⟨dLo, dHi, d11⟩
  dsimp only at hdbl ⊢
  have hloD := hlo dLo
  rcases hqLo : addLo dLo with ⟨rLo, k5⟩
  rw [hqLo] at hloD; dsimp only at hloD ⊢
  rw [hdLoSplit dLo] at hdbl
  have hcomb :
      rLo.toNat + (diagHi + (dLo.l5.toNat + dHi.toNat * B + d11.toNat * B5) + k5.toNat) * B6 =
      a.toNat * a.toNat :=
    (addDiag_combine hB5 hB6 hloD hdbl).trans hsq
  have hbound :
      diagHi + (dLo.l5.toNat + dHi.toNat * B + d11.toNat * B5) + k5.toNat < B * B5 := by
    have hsqLt : a.toNat * a.toNat < B6 * B6 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a.toNat (Nat.le_of_lt haLt))
        (Nat.mul_lt_mul_of_pos_right haLt (Nat.lt_of_le_of_lt (Nat.zero_le _) haLt))
    have hle : (diagHi + (dLo.l5.toNat + dHi.toNat * B + d11.toNat * B5) + k5.toNat) * B6 ≤
        a.toNat * a.toNat := by
      rw [← hcomb]; exact Nat.le_add_left _ _
    have hlt := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hle hsqLt)
    rwa [hB6]
  rw [hhi dLo.l5 dHi d11 k5 hbound]
  exact hcomb

theorem toNat_sqr (a : U384) : (sqr a).toNat = a.toNat * a.toNat := by
  unfold sqr sqrAddDiag384 U768.toNat
  have hoff := sqrOffDiag384_toNat a
  rcases hqOff : sqrOffDiag384 a with ⟨offLo, offHi⟩
  rw [hqOff] at hoff; dsimp only at hoff ⊢
  have hsq :
      ((a.l0.toNat * a.l0.toNat + a.l1.toNat * a.l1.toNat * 2 ^ 128 +
        a.l2.toNat * a.l2.toNat * 2 ^ 256) +
       (a.l3.toNat * a.l3.toNat + a.l4.toNat * a.l4.toNat * 2 ^ 128 +
        a.l5.toNat * a.l5.toNat * 2 ^ 256) * 2 ^ 384) +
      ((offLo.toNat + offHi.toNat * 2 ^ 384) + (offLo.toNat + offHi.toNat * 2 ^ 384)) * 2 ^ 64 =
      a.toNat * a.toNat := by
    rw [hoff]
    exact (sq6_expand (a0 := a.l0.toNat) (a1 := a.l1.toNat) (a2 := a.l2.toNat)
      (a3 := a.l3.toNat) (a4 := a.l4.toNat) (a5 := a.l5.toNat)
      (pow2_mul_pow2_s384 64 64 128 rfl) (pow2_mul_pow2_s384 64 128 192 rfl)
      (pow2_mul_pow2_s384 64 192 256 rfl) (pow2_mul_pow2_s384 64 256 320 rfl)
      (pow2_mul_pow2_s384 64 320 384 rfl)).symm
  exact toNat_sqr384_core a
    (a.l0.toNat * a.l0.toNat + a.l1.toNat * a.l1.toNat * 2 ^ 128 +
     a.l2.toNat * a.l2.toNat * 2 ^ 256)
    (a.l3.toNat * a.l3.toNat + a.l4.toNat * a.l4.toNat * 2 ^ 128 +
     a.l5.toNat * a.l5.toNat * 2 ^ 256)
    (2 ^ 64) (2 ^ 256) (2 ^ 320) (2 ^ 384)
    (fun d => d.l0.toNat + d.l1.toNat * 2 ^ 64 + d.l2.toNat * 2 ^ 128 +
      d.l3.toNat * 2 ^ 192 + d.l4.toNat * 2 ^ 256)
    (pow2_mul_pow2_s384 64 256 320 rfl) (pow2_mul_pow2_s384 64 320 384 rfl)
    (fun _ => rfl) (offLo, offHi) (sqrDouble384 offLo offHi)
    (sqrAddDiagLo a) (sqrAddDiagHi a)
    (sqrDouble384_toNat offLo offHi) (sqrAddDiagLo_toNat a) (sqrAddDiagHi_toNat a)
    hsq (U384.toNat_lt a)

end U384

/-! ## Constant-time 384-bit Montgomery reduction and squaring (`montReduce384`, `montSqr384`) -/

private theorem red384_rearr_s (w0 w1 w2 w3 w4 w5 w6 q0 q1 q2 q3 q4 q5 : Nat) :
    (w1 + w2 + w3 + w4 + w5 + w6) + (q1 + q2 + q3 + q4 + q5) + (w0 + q0) =
      (w0 + w1 + w2 + w3 + w4 + w5 + w6) + (q0 + q1 + q2 + q3 + q4 + q5) := by omega

private theorem montRedStep384_core_s
    (mac : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 × UInt64)
    (hmac : ∀ acc x y cin,
      (mac acc x y cin).1.toNat + (mac acc x y cin).2.toNat * 2 ^ 64 =
        acc.toNat + x.toNat * y.toNat + cin.toNat)
    (adc : UInt64 → UInt64 → UInt64 → UInt64 × UInt64)
    (hadc : ∀ x y cin,
      (adc x y cin).1.toNat + (adc x y cin).2.toNat * 2 ^ 64 =
        x.toNat + y.toNat + (cin &&& 1).toNat ∧ (adc x y cin).2.toNat ≤ 1)
    (w : U384) (w6 : UInt64) (m : U384) (n0 q : UInt64)
    (hq : q = w.l0 * n0)
    (hn0 : (m.l0.toNat * n0.toNat + 1) % 2 ^ 64 = 0) :
    let (r, cout) :=
      let (_, c0) := mac w.l0 q m.l0 0
      let (r0, c1) := mac w.l1 q m.l1 c0
      let (r1, c2) := mac w.l2 q m.l2 c1
      let (r2, c3) := mac w.l3 q m.l3 c2
      let (r3, c4) := mac w.l4 q m.l4 c3
      let (r4, c5) := mac w.l5 q m.l5 c4
      let (r5, cout) := adc w6 c5 0
      (U384.mk r0 r1 r2 r3 r4 r5, cout)
    (r.toNat + cout.toNat * 2 ^ 384) * 2 ^ 64 =
      (w.toNat + w6.toNat * 2 ^ 384) + (w.l0 * n0).toNat * m.toNat ∧
    cout.toNat ≤ 1 := by
  have m0 := hmac w.l0 q m.l0 0
  rcases hq0 : mac w.l0 q m.l0 0 with ⟨lo0, c0⟩
  rw [hq0] at m0; dsimp only at m0 ⊢
  have m1 := hmac w.l1 q m.l1 c0
  rcases hq1 : mac w.l1 q m.l1 c0 with ⟨r0, c1⟩
  rw [hq1] at m1; dsimp only at m1 ⊢
  have m2 := hmac w.l2 q m.l2 c1
  rcases hq2 : mac w.l2 q m.l2 c1 with ⟨r1, c2⟩
  rw [hq2] at m2; dsimp only at m2 ⊢
  have m3 := hmac w.l3 q m.l3 c2
  rcases hq3 : mac w.l3 q m.l3 c2 with ⟨r2, c3⟩
  rw [hq3] at m3; dsimp only at m3 ⊢
  have m4 := hmac w.l4 q m.l4 c3
  rcases hq4 : mac w.l4 q m.l4 c3 with ⟨r3, c4⟩
  rw [hq4] at m4; dsimp only at m4 ⊢
  have m5 := hmac w.l5 q m.l5 c4
  rcases hq5 : mac w.l5 q m.l5 c4 with ⟨r4, c5⟩
  rw [hq5] at m5; dsimp only at m5 ⊢
  have a6 := hadc w6 c5 0
  rcases hq6 : adc w6 c5 0 with ⟨r5, cout⟩
  rw [hq6] at a6; dsimp only at a6 ⊢
  have h0and : ((0 : UInt64) &&& 1).toNat = 0 := by decide
  rw [h0and, Nat.add_zero] at a6
  simp only [UInt64.toNat_zero, Nat.add_zero] at m0
  have hlo0 : lo0.toNat = 0 := by
    have hmod : (w.l0.toNat + q.toNat * m.l0.toNat) % 2 ^ 64 = 0 := by
      have hqNat : q.toNat = (w.l0.toNat * n0.toNat) % 2 ^ 64 := by
        rw [hq, UInt64.toNat_mul]
      calc (w.l0.toNat + q.toNat * m.l0.toNat) % 2 ^ 64
          = (w.l0.toNat + ((w.l0.toNat * n0.toNat) % 2 ^ 64) * m.l0.toNat) % 2 ^ 64 := by
            rw [hqNat]
        _ = (w.l0.toNat + (w.l0.toNat * n0.toNat) * m.l0.toNat) % 2 ^ 64 := by
            rw [Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
        _ = (w.l0.toNat * (m.l0.toNat * n0.toNat + 1)) % 2 ^ 64 := by
            congr 1; rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]; congr 1
            rw [Nat.mul_assoc, Nat.mul_comm n0.toNat m.l0.toNat]
        _ = (w.l0.toNat % 2 ^ 64 * ((m.l0.toNat * n0.toNat + 1) % 2 ^ 64)) % 2 ^ 64 :=
            Nat.mul_mod _ _ _
        _ = 0 := by rw [hn0, Nat.mul_zero, Nat.zero_mod]
    have h1 := congrArg (· % 2 ^ 64) m0
    rw [Nat.add_mul_mod_self_right, hmod] at h1
    rw [Nat.mod_eq_of_lt (UInt64.toNat_lt lo0)] at h1
    exact h1
  rw [hlo0, Nat.zero_add] at m0
  have s1 := add_chain_step_s384 64 128 rfl m1 m2
  have s2 := add_chain_step_s384 128 192 rfl s1 m3
  have s3 := add_chain_step_s384 192 256 rfl s2 m4
  have s4 := add_chain_step_s384 256 320 rfl s3 m5
  have a6' : r5.toNat + cout.toNat * 2 ^ 64 = w6.toNat + 0 + c5.toNat := by
    rw [Nat.add_zero]; exact a6.1
  have s5 := add_chain_step_s384 320 384 rfl s4 a6'
  have s5mul : (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128 +
      r3.toNat * 2 ^ 192 + r4.toNat * 2 ^ 256 + r5.toNat * 2 ^ 320 +
      cout.toNat * 2 ^ 384) * 2 ^ 64 =
      ((w.l1.toNat + w.l2.toNat * 2 ^ 64 + w.l3.toNat * 2 ^ 128 + w.l4.toNat * 2 ^ 192 +
        w.l5.toNat * 2 ^ 256 + w6.toNat * 2 ^ 320) +
       (q.toNat * m.l1.toNat + q.toNat * m.l2.toNat * 2 ^ 64 + q.toNat * m.l3.toNat * 2 ^ 128 +
        q.toNat * m.l4.toNat * 2 ^ 192 + q.toNat * m.l5.toNat * 2 ^ 256) +
       c0.toNat) * 2 ^ 64 :=
    congrArg (· * 2 ^ 64) (drop_zero_mul_mid_s384 s5)
  have hrhs : ((w.l1.toNat + w.l2.toNat * 2 ^ 64 + w.l3.toNat * 2 ^ 128 + w.l4.toNat * 2 ^ 192 +
        w.l5.toNat * 2 ^ 256 + w6.toNat * 2 ^ 320) +
       (q.toNat * m.l1.toNat + q.toNat * m.l2.toNat * 2 ^ 64 + q.toNat * m.l3.toNat * 2 ^ 128 +
        q.toNat * m.l4.toNat * 2 ^ 192 + q.toNat * m.l5.toNat * 2 ^ 256) +
       c0.toNat) * 2 ^ 64 =
      (w.l1.toNat + w.l2.toNat * 2 ^ 64 + w.l3.toNat * 2 ^ 128 + w.l4.toNat * 2 ^ 192 +
        w.l5.toNat * 2 ^ 256 + w6.toNat * 2 ^ 320) * 2 ^ 64 +
      (q.toNat * m.l1.toNat + q.toNat * m.l2.toNat * 2 ^ 64 + q.toNat * m.l3.toNat * 2 ^ 128 +
        q.toNat * m.l4.toNat * 2 ^ 192 + q.toNat * m.l5.toNat * 2 ^ 256) * 2 ^ 64 +
      (w.l0.toNat + q.toNat * m.l0.toNat) := by
    rw [Nat.add_mul, Nat.add_mul, m0]
  rw [hrhs] at s5mul
  have hwExp : (w.l1.toNat + w.l2.toNat * 2 ^ 64 + w.l3.toNat * 2 ^ 128 + w.l4.toNat * 2 ^ 192 +
      w.l5.toNat * 2 ^ 256 + w6.toNat * 2 ^ 320) * 2 ^ 64 =
      w.l1.toNat * 2 ^ 64 + w.l2.toNat * 2 ^ 128 + w.l3.toNat * 2 ^ 192 + w.l4.toNat * 2 ^ 256 +
      w.l5.toNat * 2 ^ 320 + w6.toNat * 2 ^ 384 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
        mul_shift_eq_s384 64 64 128 rfl, mul_shift_eq_s384 128 64 192 rfl,
        mul_shift_eq_s384 192 64 256 rfl, mul_shift_eq_s384 256 64 320 rfl,
        mul_shift_eq_s384 320 64 384 rfl]
  have hqExp : (q.toNat * m.l1.toNat + q.toNat * m.l2.toNat * 2 ^ 64 +
      q.toNat * m.l3.toNat * 2 ^ 128 + q.toNat * m.l4.toNat * 2 ^ 192 +
      q.toNat * m.l5.toNat * 2 ^ 256) * 2 ^ 64 =
      q.toNat * m.l1.toNat * 2 ^ 64 + q.toNat * m.l2.toNat * 2 ^ 128 +
      q.toNat * m.l3.toNat * 2 ^ 192 + q.toNat * m.l4.toNat * 2 ^ 256 +
      q.toNat * m.l5.toNat * 2 ^ 320 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
        mul_shift_eq_s384 64 64 128 rfl, mul_shift_eq_s384 128 64 192 rfl,
        mul_shift_eq_s384 192 64 256 rfl, mul_shift_eq_s384 256 64 320 rfl]
  rw [hwExp, hqExp] at s5mul
  unfold U384.toNat; dsimp only
  rw [← hq,
      mul_expand6_s384 q.toNat m.l0.toNat m.l1.toNat m.l2.toNat m.l3.toNat m.l4.toNat m.l5.toNat]
  refine ⟨?_, a6.2⟩
  rw [s5mul]
  exact red384_rearr_s _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem montRedStep384_spec_s (w : U384) (w6 : UInt64) (m : U384) (n0 : UInt64)
    (hn0 : (m.l0.toNat * n0.toNat + 1) % 2 ^ 64 = 0) :
    let (r, cout) := montRedStep384 w w6 m n0
    (r.toNat + cout.toNat * 2 ^ 384) * 2 ^ 64 =
      (w.toNat + w6.toNat * 2 ^ 384) + (w.l0 * n0).toNat * m.toNat ∧
    cout.toNat ≤ 1 := by
  unfold montRedStep384
  exact montRedStep384_core_s macU64 macU64_spec adcU64 adcU64_spec w w6 m n0 (w.l0 * n0) rfl hn0

private theorem borrow_eq_lt_s384 {a b d br K : Nat}
    (hd : d < K) (_ha : a < K) (hbr : br ≤ 1) (hsub : d + b = a + br * K) :
    br = if a < b then 1 else 0 := by
  cases br with
  | zero =>
    rw [Nat.zero_mul, Nat.add_zero] at hsub
    rw [ite_eq_right_s384 (by omega)]
  | succ k =>
    have hk : k = 0 := by omega
    subst hk
    rw [Nat.one_mul] at hsub
    rw [ite_eq_left_s384 (by omega)]

private theorem condSub_nat_s384 {u m d hi br K : Nat}
    (hu : u < K) (hd : d < K) (_hm : m < K) (hhi : hi ≤ 1) (hbr : br ≤ 1)
    (hbound : u + hi * K < 2 * m)
    (hsub : d + m = u + br * K) :
    ((hi = 0 ∧ br = 1) → u = (u + hi * K) % m ∧ u < m) ∧
    (¬ (hi = 0 ∧ br = 1) → d = (u + hi * K) % m ∧ d < m) := by
  have hbrEq : br = if u < m then 1 else 0 := borrow_eq_lt_s384 hd hu hbr hsub
  constructor
  · intro ⟨hhi0, hbr1⟩
    have huLt : u < m := by
      by_cases h : u < m
      · exact h
      · rw [ite_eq_right_s384 h] at hbrEq; omega
    subst hhi0
    rw [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt huLt]
    exact ⟨rfl, huLt⟩
  · intro hnot
    have hcases : (hi = 0 ∧ br = 0) ∨ (hi = 1 ∧ br = 1) := by
      by_cases hhi0 : hi = 0
      · left; exact ⟨hhi0, by omega⟩
      · have hhi1 : hi = 1 := by omega
        right; refine ⟨hhi1, ?_⟩
        rw [hhi1, Nat.one_mul] at hbound
        have huLt : u < m := by omega
        rw [ite_eq_left_s384 huLt] at hbrEq; exact hbrEq
    have hdm : d + m = u + hi * K := by
      rcases hcases with ⟨hhi0, hbr0⟩ | ⟨hhi1, hbr1⟩
      · rw [hhi0]; rw [hbr0] at hsub; exact hsub
      · rw [hhi1]; rw [hbr1] at hsub; exact hsub
    have hdLt : d < m := by omega
    refine ⟨?_, hdLt⟩
    rw [← hdm, Nat.add_mod_right, Nat.mod_eq_of_lt hdLt]

private theorem ctCondSub384_spec_s (u : U384) (hi : UInt64) (m : U384)
    (hhi : hi.toNat ≤ 1) (hbound : u.toNat + hi.toNat * 2 ^ 384 < 2 * m.toNat) :
    (ctCondSub384 u hi m).toNat = (u.toNat + hi.toNat * 2 ^ 384) % m.toNat ∧
    (ctCondSub384 u hi m).toNat < m.toNat := by
  unfold ctCondSub384
  have ⟨hsub, hbr⟩ := U384.toNat_subWithBorrow u m 0
  have h0and : ((0 : UInt64) &&& 1).toNat = 0 := by decide
  rw [h0and, Nat.add_zero] at hsub
  rcases hq : U384.subWithBorrow u m 0 with ⟨d, br⟩
  rw [hq] at hsub hbr; dsimp only at hsub hbr ⊢
  rw [condSubMask_eq_s384 hi br hhi hbr]
  have ⟨htrue, hfalse⟩ := condSub_nat_s384 (U384.toNat_lt u) (U384.toNat_lt d) (U384.toNat_lt m)
    hhi hbr hbound hsub
  by_cases hcond : hi.toNat = 0 ∧ br.toNat = 1
  · have hdec : decide (hi.toNat = 0 ∧ br.toNat = 1) = true := decide_eq_true hcond
    rw [hdec, U384.ctSelect_true]
    exact htrue hcond
  · have hdec : decide (hi.toNat = 0 ∧ br.toNat = 1) = false := decide_eq_false hcond
    rw [hdec, U384.ctSelect_false]
    exact hfalse hcond

private theorem iter_hi_clean {L a1 a2 a3 a4 a5 c p1 p2 p3 p4 : Nat}
    (h : L = ((((a1 + a2 * p1) + a3 * p2) + a4 * p3) + a5 * p4) +
      ((((c + 0 * p1) + 0 * p2) + 0 * p3) + 0 * p4) + 0) :
    L = (a1 + a2 * p1 + a3 * p2 + a4 * p3 + a5 * p4) + c := by
  simp only [Nat.zero_mul, Nat.add_zero] at h
  omega

private theorem redIter_combine
    {r h c lo hi0 hi1 hi2 hi3 hi4 hi5 qm B B2 B3 B4 B5 B6 : Nat}
    (h2 : B * B = B2) (h3 : B * B2 = B3) (h4 : B * B3 = B4)
    (h5 : B * B4 = B5) (_h6 : B * B5 = B6)
    (hred : (r + c * B6) * B = (lo + hi0 * B6) + qm)
    (hhi : h = (hi1 + hi2 * B + hi3 * B2 + hi4 * B3 + hi5 * B4) + c) :
    (r + h * B6) * B =
      (lo + (hi0 + hi1 * B + hi2 * B2 + hi3 * B3 + hi4 * B4 + hi5 * B5) * B6) + qm := by
  have hshift : (hi1 + hi2 * B + hi3 * B2 + hi4 * B3 + hi5 * B4) * B =
      hi1 * B + hi2 * B2 + hi3 * B3 + hi4 * B4 + hi5 * B5 := by
    have hb2 : B2 * B = B3 := Nat.mul_comm B B2 ▸ h3
    have hb3 : B3 * B = B4 := Nat.mul_comm B B3 ▸ h4
    have hb4 : B4 * B = B5 := Nat.mul_comm B B4 ▸ h5
    simp only [Nat.add_mul, Nat.mul_assoc]
    rw [h2, hb2, hb3, hb4]
  have hl : (r + h * B6) * B = (r + c * B6) * B +
      (hi1 * B + hi2 * B2 + hi3 * B3 + hi4 * B4 + hi5 * B5) * B6 := by
    let S := hi1 + hi2 * B + hi3 * B2 + hi4 * B3 + hi5 * B4
    have hhi' : h = S + c := hhi
    rw [hhi', Nat.add_mul r ((S + c) * B6) B, Nat.add_mul S c B6,
        Nat.add_mul (S * B6) (c * B6) B, Nat.mul_right_comm S B6 B,
        Nat.add_mul r (c * B6) B]
    have hshift' : S * B = hi1 * B + hi2 * B2 + hi3 * B3 + hi4 * B4 + hi5 * B5 := hshift
    rw [hshift']; omega
  rw [hl, hred]
  have hr : (hi0 + hi1 * B + hi2 * B2 + hi3 * B3 + hi4 * B4 + hi5 * B5) * B6 =
      hi0 * B6 + (hi1 * B + hi2 * B2 + hi3 * B3 + hi4 * B4 + hi5 * B5) * B6 := by
    simp only [Nat.add_mul]; omega
  rw [hr]; omega

private theorem montRedIter384_core (lo hi m : U384) (n0 : UInt64)
    (red : U384 → UInt64 → U384 × UInt64)
    (hred : ∀ w w6, let (r, c) := red w w6
      (r.toNat + c.toNat * 2 ^ 384) * 2 ^ 64 =
        (w.toNat + w6.toNat * 2 ^ 384) + (w.l0 * n0).toNat * m.toNat ∧ c.toNat ≤ 1)
    (adc : UInt64 → UInt64 → UInt64 → UInt64 × UInt64)
    (hadc : ∀ x y cin, cin.toNat ≤ 1 →
      (adc x y cin).1.toNat + (adc x y cin).2.toNat * 2 ^ 64 =
        x.toNat + y.toNat + cin.toNat ∧ (adc x y cin).2.toNat ≤ 1) :
    let (r, h) :=
      let (r, c) := red lo hi.l0
      let (h0, k0) := adc hi.l1 c 0
      let (h1, k1) := adc hi.l2 k0 0
      let (h2, k2) := adc hi.l3 k1 0
      let (h3, k3) := adc hi.l4 k2 0
      let (h4, k4) := adc hi.l5 k3 0
      (r, U384.mk h0 h1 h2 h3 h4 k4)
    (r.toNat + h.toNat * 2 ^ 384) * 2 ^ 64 =
      (lo.toNat + hi.toNat * 2 ^ 384) + (lo.l0 * n0).toNat * m.toNat := by
  have h0le : (0 : UInt64).toNat ≤ 1 := by decide
  have hr := hred lo hi.l0
  rcases hqr : red lo hi.l0 with ⟨r, c⟩
  rw [hqr] at hr; dsimp only at hr ⊢
  have a0 := (hadc hi.l1 c 0 h0le).1
  rcases hq0 : adc hi.l1 c 0 with ⟨h0, k0⟩
  rw [hq0] at a0; dsimp only at a0 ⊢
  have a1 := (hadc hi.l2 k0 0 h0le).1
  rcases hq1 : adc hi.l2 k0 0 with ⟨h1, k1⟩
  rw [hq1] at a1; dsimp only at a1 ⊢
  have a2 := (hadc hi.l3 k1 0 h0le).1
  rcases hq2 : adc hi.l3 k1 0 with ⟨h2, k2⟩
  rw [hq2] at a2; dsimp only at a2 ⊢
  have a3 := (hadc hi.l4 k2 0 h0le).1
  rcases hq3 : adc hi.l4 k2 0 with ⟨h3, k3⟩
  rw [hq3] at a3; dsimp only at a3 ⊢
  have a4 := (hadc hi.l5 k3 0 h0le).1
  rcases hq4 : adc hi.l5 k3 0 with ⟨h4, k4⟩
  rw [hq4] at a4; dsimp only at a4 ⊢
  have a1' : h1.toNat + k1.toNat * 2 ^ 64 = hi.l2.toNat + 0 + k0.toNat := by
    simp only [UInt64.toNat_zero, Nat.add_zero] at a1; rw [Nat.add_zero]; exact a1
  have a2' : h2.toNat + k2.toNat * 2 ^ 64 = hi.l3.toNat + 0 + k1.toNat := by
    simp only [UInt64.toNat_zero, Nat.add_zero] at a2; rw [Nat.add_zero]; exact a2
  have a3' : h3.toNat + k3.toNat * 2 ^ 64 = hi.l4.toNat + 0 + k2.toNat := by
    simp only [UInt64.toNat_zero, Nat.add_zero] at a3; rw [Nat.add_zero]; exact a3
  have a4' : h4.toNat + k4.toNat * 2 ^ 64 = hi.l5.toNat + 0 + k3.toNat := by
    simp only [UInt64.toNat_zero, Nat.add_zero] at a4; rw [Nat.add_zero]; exact a4
  rw [UInt64.toNat_zero] at a0
  have s1 := add_chain_step_s384 64 128 rfl a0 a1'
  have s2 := add_chain_step_s384 128 192 rfl s1 a2'
  have s3 := add_chain_step_s384 192 256 rfl s2 a3'
  have s4 := add_chain_step_s384 256 320 rfl s3 a4'
  have hhi : (U384.mk h0 h1 h2 h3 h4 k4).toNat =
      (hi.l1.toNat + hi.l2.toNat * 2 ^ 64 + hi.l3.toNat * 2 ^ 128 +
       hi.l4.toNat * 2 ^ 192 + hi.l5.toNat * 2 ^ 256) + c.toNat := by
    unfold U384.toNat; dsimp only
    exact iter_hi_clean s4
  have hhiDef : hi.toNat =
      hi.l0.toNat + hi.l1.toNat * 2 ^ 64 + hi.l2.toNat * 2 ^ 128 +
      hi.l3.toNat * 2 ^ 192 + hi.l4.toNat * 2 ^ 256 + hi.l5.toNat * 2 ^ 320 := rfl
  rw [hhiDef]
  exact redIter_combine
    (pow2_mul_pow2_s384 64 64 128 rfl) (pow2_mul_pow2_s384 64 128 192 rfl)
    (pow2_mul_pow2_s384 64 192 256 rfl) (pow2_mul_pow2_s384 64 256 320 rfl)
    (pow2_mul_pow2_s384 64 320 384 rfl) hr.1 hhi

private theorem montRedIter384_spec (lo hi m : U384) (n0 : UInt64)
    (hn0 : (m.l0.toNat * n0.toNat + 1) % 2 ^ 64 = 0) :
    let (r, h) := montRedIter384 lo hi m n0
    (r.toNat + h.toNat * 2 ^ 384) * 2 ^ 64 =
      (lo.toNat + hi.toNat * 2 ^ 384) + (lo.l0 * n0).toNat * m.toNat := by
  unfold montRedIter384
  exact montRedIter384_core lo hi m n0 (fun w w6 => montRedStep384 w w6 m n0)
    (fun w w6 => montRedStep384_spec_s w w6 m n0 hn0) adcU64Bit adcU64Bit_spec

private theorem montRed_chain6
    {V0 V1 V2 V3 V4 V5 V6 q0 q1 q2 q3 q4 q5 m B B2 B3 B4 B5 B6 : Nat}
    (h2 : B * B = B2) (h3 : B * B2 = B3) (h4 : B * B3 = B4)
    (h5 : B * B4 = B5) (h6 : B * B5 = B6)
    (e0 : V1 * B = V0 + q0 * m) (e1 : V2 * B = V1 + q1 * m)
    (e2 : V3 * B = V2 + q2 * m) (e3 : V4 * B = V3 + q3 * m)
    (e4 : V5 * B = V4 + q4 * m) (e5 : V6 * B = V5 + q5 * m) :
    V6 * B6 = V0 + (q0 + q1 * B + q2 * B2 + q3 * B3 + q4 * B4 + q5 * B5) * m := by
  have c1 : V2 * B2 = V0 + (q0 + q1 * B) * m := by
    rw [← h2, ← Nat.mul_assoc, e1, Nat.add_mul, e0, Nat.add_mul,
        Nat.mul_right_comm q1 m B]; omega
  have c2 : V3 * B3 = V0 + (q0 + q1 * B + q2 * B2) * m := by
    rw [← h3, ← Nat.mul_assoc, e2, Nat.add_mul, c1,
        Nat.add_mul (q0 + q1 * B) (q2 * B2) m, Nat.mul_right_comm q2 m B2]; omega
  have c3 : V4 * B4 = V0 + (q0 + q1 * B + q2 * B2 + q3 * B3) * m := by
    rw [← h4, ← Nat.mul_assoc, e3, Nat.add_mul, c2,
        Nat.add_mul (q0 + q1 * B + q2 * B2) (q3 * B3) m, Nat.mul_right_comm q3 m B3]; omega
  have c4 : V5 * B5 = V0 + (q0 + q1 * B + q2 * B2 + q3 * B3 + q4 * B4) * m := by
    rw [← h5, ← Nat.mul_assoc, e4, Nat.add_mul, c3,
        Nat.add_mul (q0 + q1 * B + q2 * B2 + q3 * B3) (q4 * B4) m,
        Nat.mul_right_comm q4 m B4]; omega
  rw [← h6, ← Nat.mul_assoc, e5, Nat.add_mul, c4,
      Nat.add_mul (q0 + q1 * B + q2 * B2 + q3 * B3 + q4 * B4) (q5 * B5) m,
      Nat.mul_right_comm q5 m B5]; omega

private theorem montRed_lt_two_mul {V6 x Q m P : Nat}
    (hcomb : V6 * P = x + Q * m) (hx : x < m * P) (hQ : Q < P) :
    V6 < 2 * m := by
  have hsum : x + Q * m < (2 * m) * P := by
    have hQm : Q * m ≤ P * m := Nat.mul_le_mul_right m (Nat.le_of_lt hQ)
    have h2 : m * P + P * m = (2 * m) * P := by
      rw [Nat.mul_comm P m, Nat.two_mul, Nat.add_mul]
    omega
  exact Nat.lt_of_mul_lt_mul_right (by rw [hcomb]; exact hsum)

private theorem montReduce384_core (x : U768) (m : U384) (n0 : UInt64)
    (iter : U384 → U384 → U384 × U384)
    (hiter : ∀ lo hi, let (r, h) := iter lo hi
      (r.toNat + h.toNat * 2 ^ 384) * 2 ^ 64 =
        (lo.toNat + hi.toNat * 2 ^ 384) + (lo.l0 * n0).toNat * m.toNat)
    (hx : x.toNat < m.toNat * 2 ^ 384) :
    (let (lo, hi) := iter x.lo x.hi
     let (lo, hi) := iter lo hi
     let (lo, hi) := iter lo hi
     let (lo, hi) := iter lo hi
     let (lo, hi) := iter lo hi
     let (lo, hi) := iter lo hi
     ctCondSub384 lo hi.l0 m).toNat * 2 ^ 384 % m.toNat = x.toNat % m.toNat ∧
    (let (lo, hi) := iter x.lo x.hi
     let (lo, hi) := iter lo hi
     let (lo, hi) := iter lo hi
     let (lo, hi) := iter lo hi
     let (lo, hi) := iter lo hi
     let (lo, hi) := iter lo hi
     ctCondSub384 lo hi.l0 m).toNat < m.toNat := by
  have e0 := hiter x.lo x.hi
  rcases hq0 : iter x.lo x.hi with ⟨u0, h0⟩
  rw [hq0] at e0; dsimp only at e0 ⊢
  have e1 := hiter u0 h0
  rcases hq1 : iter u0 h0 with ⟨u1, h1⟩
  rw [hq1] at e1; dsimp only at e1 ⊢
  have e2 := hiter u1 h1
  rcases hq2 : iter u1 h1 with ⟨u2, h2⟩
  rw [hq2] at e2; dsimp only at e2 ⊢
  have e3 := hiter u2 h2
  rcases hq3 : iter u2 h2 with ⟨u3, h3⟩
  rw [hq3] at e3; dsimp only at e3 ⊢
  have e4 := hiter u3 h3
  rcases hq4 : iter u3 h3 with ⟨u4, h4⟩
  rw [hq4] at e4; dsimp only at e4 ⊢
  have e5 := hiter u4 h4
  rcases hq5 : iter u4 h4 with ⟨u5, h5⟩
  rw [hq5] at e5; dsimp only at e5 ⊢
  have hcomb := montRed_chain6
    (pow2_mul_pow2_s384 64 64 128 rfl) (pow2_mul_pow2_s384 64 128 192 rfl)
    (pow2_mul_pow2_s384 64 192 256 rfl) (pow2_mul_pow2_s384 64 256 320 rfl)
    (pow2_mul_pow2_s384 64 320 384 rfl) e0 e1 e2 e3 e4 e5
  let Q : U384 := ⟨x.lo.l0 * n0, u0.l0 * n0, u1.l0 * n0, u2.l0 * n0, u3.l0 * n0, u4.l0 * n0⟩
  have hcomb' : (u5.toNat + h5.toNat * 2 ^ 384) * 2 ^ 384 = x.toNat + Q.toNat * m.toNat := hcomb
  have hlt2m : u5.toNat + h5.toNat * 2 ^ 384 < 2 * m.toNat :=
    montRed_lt_two_mul hcomb' hx (U384.toNat_lt Q)
  have hh5Le : h5.toNat ≤ 1 := carry_le_one_of_lt_two_mul_s384 hlt2m (U384.toNat_lt m)
  have hh5Eq : h5.toNat = h5.l0.toNat := u384_toNat_eq_l0_of_le_one hh5Le
  rw [hh5Eq] at hh5Le hlt2m hcomb'
  have ⟨hcsEq, hcsLt⟩ := ctCondSub384_spec_s u5 h5.l0 m hh5Le hlt2m
  exact ⟨mod_mul_eq_of_comb_s384 hcsEq hcomb', hcsLt⟩

theorem montReduce384_spec (x : U768) (m : U384) (n0 : UInt64)
    (hx : x.toNat < m.toNat * 2 ^ 384)
    (hn0 : (m.l0.toNat * n0.toNat + 1) % 2 ^ 64 = 0) :
    (montReduce384 x m n0).toNat * 2 ^ 384 % m.toNat = x.toNat % m.toNat ∧
    (montReduce384 x m n0).toNat < m.toNat := by
  unfold montReduce384
  exact montReduce384_core x m n0 (fun lo hi => montRedIter384 lo hi m n0)
    (fun lo hi => montRedIter384_spec lo hi m n0 hn0) hx

theorem montSqr384_spec (a m : U384) (n0 : UInt64)
    (ha : a.toNat < m.toNat)
    (hn0 : (m.l0.toNat * n0.toNat + 1) % 2 ^ 64 = 0) :
    (montSqr384 a m n0).toNat * 2 ^ 384 % m.toNat = a.toNat * a.toNat % m.toNat ∧
    (montSqr384 a m n0).toNat < m.toNat := by
  have hlt : (U384.sqr a).toNat < m.toNat * 2 ^ 384 := by
    rw [U384.toNat_sqr]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a.toNat (Nat.le_of_lt (U384.toNat_lt a)))
      (Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos 384))
  have h := montReduce384_spec (U384.sqr a) m n0 hlt hn0
  rw [U384.toNat_sqr] at h
  exact h

end IxMP.Fixed
