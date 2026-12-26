import IxMP.Mpn.Proof.Toom4Base
import IxMP.Mpn.Proof.WorkShift

/-!
# Toom-4 evaluation specification (`IxMP.Mpn.Proof.Toom4Eval`)

Proves `toom4Eval_spec` (and the ordered-slot corollary `toom4Eval_spec_ordered`):
`toom4Eval` evaluates one 4-part operand at `{+1, -1, +2, -2, ½}` (scaled by 8 at `½`).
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
    rw [hBK]; have := Nat.mul_lt_mul_of_pos_left (show 20 < 2 ^ 64 by t4omega) hXpos; t4omega
  generalize hV0 : natOfWindow w a k = x0 at hX0 ⊢
  generalize hV1 : natOfWindow w (a + k) k = x1 at hX1 ⊢
  generalize hV2 : natOfWindow w (a + 2 * k) k = x2 at hX2 ⊢
  generalize hV3 : natOfWindow w (a + 3 * k) l = x3 at hX3 hX3k ⊢
  obtain ⟨s1, f1, _, v1⟩ := addW_spec k w t1 a (a + 2 * k) (a + k) 0 rfl (by decide)
    (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega)
  generalize addW w t1 a (a + 2 * k) (a + k) 0 = w1 at s1 f1 v1 ⊢
  rw [UInt64.toNat_zero, Nat.add_zero, Nat.mul_comm, ← natOfWindow_succ_high, hK, hV0, hV2] at v1
  obtain ⟨s2, f2, c2, v2⟩ := addW_spec l w1 t2 (a + k) (a + 3 * k) (a + k + l) 0 rfl (by decide)
    (by rw [s1]; t4omega) (by rw [s1]; t4omega) (by rw [s1]; t4omega) (by t4omega) (by t4omega)
  generalize addW w1 t2 (a + k) (a + 3 * k) (a + k + l) 0 = w2 at s2 f2 c2 v2 ⊢
  rw [s1] at s2
  have h2a : natOfWindow w1 (a + k) l = natOfWindow w (a + k) l :=
    natOfWindow_eq_of_agree (fun j _ _ => f1 j (by t4omega))
  have h2b : natOfWindow w1 (a + 3 * k) l = x3 := by
    rw [← hV3]; exact natOfWindow_eq_of_agree (fun j _ _ => f1 j (by t4omega))
  rw [h2a, h2b, UInt64.toNat_zero, Nat.add_zero] at v2
  have hcw : t2 + l < w2.size := by rw [s2]; t4omega
  have hc2v : limbAt w2 (t2 + l) = w2[t2 + l] := limbAt_of_lt hcw
  have h3a : natOfWindow w2 (a + k + l) (k - l) = natOfWindow w (a + k + l) (k - l) :=
    natOfWindow_eq_of_agree (fun j _ _ => by rw [f2 j (by t4omega), f1 j (by t4omega)])
  obtain ⟨s3, f3, _, v3⟩ := addCW_spec (k - l) w2 (t2 + l) (a + k + l) (a + 2 * k) w2[t2 + l]
    (by t4omega) (by rw [← hc2v]; exact c2) (by rw [s2]; t4omega) (by rw [s2]; t4omega) (by t4omega)
  have hstep3 : (if hc : t2 + l < w2.size then addCW w2 (t2 + l) (a + k + l) (a + 2 * k) w2[t2 + l]
      else w2) = addCW w2 (t2 + l) (a + k + l) (a + 2 * k) w2[t2 + l] := dite_eq_left hcw
  rw [hstep3]
  generalize addCW w2 (t2 + l) (a + k + l) (a + 2 * k) w2[t2 + l] = w3 at s3 f3 v3 ⊢
  rw [s2] at s3
  rw [h3a, ← hc2v, show t2 + l + (k - l) = t2 + k by t4omega] at v3
  have hw3_t2 : natOfWindow w3 t2 K = x1 + x3 := by
    have hlo : natOfWindow w3 t2 l = natOfWindow w2 t2 l :=
      natOfWindow_eq_of_agree (fun j _ _ => f3 j (by t4omega))
    have hsK := natOfWindow_add w3 t2 l (k - l + 1)
    have hsh := natOfWindow_succ_high w3 (t2 + l) (k - l)
    have hax := natOfWindow_add w (a + k) l (k - l)
    rw [show l + (k - l) = k by t4omega, hV1] at hax
    rw [show l + (k - l + 1) = K by t4omega, hlo] at hsK
    rw [show t2 + l + (k - l) = t2 + k by t4omega] at hsh
    rw [Nat.mul_comm ((2 ^ 64) ^ (k - l))] at hsh
    rw [hsK, hsh, v3, Nat.mul_add, Nat.mul_comm ((2 ^ 64) ^ l) ((limbAt w2 (t2 + l)).toNat)]
    t4omega
  have hw3_t1 : natOfWindow w3 t1 K = x0 + x2 := by
    rw [← v1]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f3 j (by t4omega), f2 j (by t4omega)])
  have hw3_fr : ∀ j, j < t1 ∨ td ≤ j → limbAt w3 j = limbAt w j := fun j hj => by
    rw [f3 j (by t4omega), f2 j (by t4omega), f1 j (by t4omega)]
  clear s1 f1 v1 s2 f2 c2 v2 h2a h2b hc2v h3a hstep3 f3 v3
  obtain ⟨s4, f4, z4⟩ := zeroW_spec K w3 ep1 (by rw [s3]; t4omega)
  generalize zeroW w3 ep1 K = w4 at s4 f4 z4 ⊢
  rw [s3] at s4
  have h4t1 : natOfWindow w4 t1 K = x0 + x2 := by
    rw [← hw3_t1]; exact natOfWindow_eq_of_agree (fun j _ _ => f4 j (by t4omega))
  obtain ⟨s5, f5, v5⟩ := addInW_exact K w4 ep1 t1 (t1 + K) (ep1 + K) K rfl rfl (Nat.le_refl _)
    (by rw [s4]; t4omega) (by rw [s4]; t4omega) (by t4omega) (by rw [z4, h4t1]; t4omega)
  generalize addInW w4 ep1 t1 (t1 + K) (ep1 + K) 0 = w5 at s5 f5 v5 ⊢
  rw [s4] at s5; rw [z4, h4t1, Nat.zero_add] at v5
  have h5t2 : natOfWindow w5 t2 K = x1 + x3 := by
    rw [← hw3_t2]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f5 j (by t4omega), f4 j (by t4omega)])
  obtain ⟨s6, f6, v6⟩ := addInW_exact K w5 ep1 t2 (t2 + K) (ep1 + K) K rfl rfl (Nat.le_refl _)
    (by rw [s5]; t4omega) (by rw [s5]; t4omega) (by t4omega) (by rw [v5, h5t2]; t4omega)
  generalize addInW w5 ep1 t2 (t2 + K) (ep1 + K) 0 = w6 at s6 f6 v6 ⊢
  rw [s5] at s6; rw [v5, h5t2] at v6
  have h6t1 : natOfWindow w6 t1 K = x0 + x2 := by
    rw [← h4t1]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f6 j (by t4omega), f5 j (by t4omega)])
  have h6t2 : natOfWindow w6 t2 K = x1 + x3 := by
    rw [← h5t2]; exact natOfWindow_eq_of_agree (fun j _ _ => f6 j (by t4omega))
  have hlt1 := ltUnW_iff w6 t1 K t2 K (Nat.le_refl _) (by rw [s6]; t4omega) (by rw [s6]; t4omega)
  generalize hneg1 : ltUnW w6 t1 K t2 K = neg1 at hlt1 ⊢
  rw [h6t1, h6t2] at hlt1
  obtain ⟨s7, f7, v7⟩ := absDiffW_spec w6 td t1 K t2 K neg1 (Nat.le_refl _)
    (by rw [s6]; t4omega) (by t4omega) (by t4omega) (by rw [h6t1, h6t2]; exact hlt1)
  generalize absDiffW w6 td t1 K t2 K neg1 = w7 at s7 f7 v7 ⊢
  rw [s6] at s7; rw [h6t1, h6t2] at v7
  have h7adiff : natOfWindow w7 td K = adiff (x0 + x2) (x1 + x3) := by
    rw [v7]; unfold adiff
    by_cases h : x0 + x2 < x1 + x3
    · rw [ite_eq_left (hlt1.mpr h), ite_eq_left h]
    · cases hq : neg1 with
      | false => rw [ite_eq_right h]; rfl
      | true => exact absurd (hlt1.mp hq) h
  obtain ⟨s8, f8, v8⟩ := copyW_spec K w7 em1 td (td + K) rfl (by rw [s7]; t4omega)
    (by rw [s7]; t4omega) (by t4omega)
  generalize copyW w7 em1 td (td + K) = w8 at s8 f8 v8 ⊢
  rw [s7] at s8; rw [h7adiff] at v8
  obtain ⟨s9, f9, v9⟩ := setFlagW_spec w8 flag1 neg1 (by rw [s8]; t4omega)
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
      · t4omega
      · right; t4omega
    have jt1 : j < t1 ∨ td ≤ j := by
      rcases j3 with h | h1
      · left; exact h
      · right; t4omega
    rw [f9 j hne1, f8 j j2, f7 j htd, f6 j j1, f5 j j1, f4 j j1, hw3_fr j jt1]
  · rw [← v6]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f9 j (by t4omega), f8 j (by t4omega), f7 j (by t4omega)])
  · rw [← v8]; exact natOfWindow_eq_of_agree (fun j _ _ => f9 j (by t4omega))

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
    rw [hBK]; have := Nat.mul_lt_mul_of_pos_left (show 20 < 2 ^ 64 by t4omega) hXpos; t4omega
  generalize hV0 : natOfWindow w a k = x0 at hX0 ⊢
  generalize hV1 : natOfWindow w (a + k) k = x1 at hX1 ⊢
  generalize hV2 : natOfWindow w (a + 2 * k) k = x2 at hX2 ⊢
  generalize hV3 : natOfWindow w (a + 3 * k) l = x3 at hX3 hX3k ⊢
  obtain ⟨s10, f10, z10⟩ := zeroW_spec K w t1 (by t4omega)
  generalize zeroW w t1 K = w10 at s10 f10 z10 ⊢
  have h10a2 : natOfWindow w10 (a + 2 * k) k = x2 := by
    rw [← hV2]; exact natOfWindow_eq_of_agree (fun j _ _ => f10 j (by t4omega))
  obtain ⟨s11, f11, v11⟩ := lshW_spec k w10 t1 (a + 2 * k) (a + 3 * k) 2 0 (by t4omega)
    (by decide) (by decide) (by rw [s10]; t4omega) (by rw [s10]; t4omega) (by t4omega)
  generalize lshW w10 t1 (a + 2 * k) (a + 3 * k) 2 0 = w11 at s11 f11 v11 ⊢
  rw [s10] at s11; rw [hK, h10a2, UInt64.toNat_zero, Nat.add_zero] at v11
  change natOfWindow w11 t1 K = x2 * 4 at v11
  have h11a0 : natOfWindow w11 a k = x0 := by
    rw [← hV0]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f11 j (by t4omega), f10 j (by t4omega)])
  obtain ⟨s12, f12, v12⟩ := addInW_exact k w11 t1 a (a + k) (t1 + K) K rfl rfl (by t4omega)
    (by rw [s11]; t4omega) (by rw [s11]; t4omega) (by t4omega) (by rw [v11, h11a0]; t4omega)
  generalize addInW w11 t1 a (a + k) (t1 + K) 0 = w12 at s12 f12 v12 ⊢
  rw [s11] at s12; rw [v11, h11a0] at v12
  obtain ⟨s13, f13, z13⟩ := zeroW_spec K w12 t2 (by rw [s12]; t4omega)
  generalize zeroW w12 t2 K = w13 at s13 f13 z13 ⊢
  rw [s12] at s13
  have h13_fr : ∀ j, j < t1 → limbAt w13 j = limbAt w j := fun j hj => by
    rw [f13 j (by t4omega), f12 j (by t4omega), f11 j (by t4omega), f10 j (by t4omega)]
  have h13a3 : natOfWindow w13 (a + 3 * k) l = x3 := by
    rw [← hV3]; exact natOfWindow_eq_of_agree (fun j _ _ => h13_fr j (by t4omega))
  obtain ⟨s14, f14, v14⟩ := lshW_spec l w13 t2 (a + 3 * k) (a + 3 * k + l) 3 0 rfl
    (by decide) (by decide) (by rw [s13]; t4omega) (by rw [s13]; t4omega) (by t4omega)
  generalize lshW w13 t2 (a + 3 * k) (a + 3 * k + l) 3 0 = w14 at s14 f14 v14 ⊢
  rw [s13] at s14; rw [h13a3, UInt64.toNat_zero, Nat.add_zero] at v14
  change natOfWindow w14 t2 (l + 1) = x3 * 8 at v14
  have h14t2 : natOfWindow w14 t2 K = 8 * x3 := by
    have hsp := natOfWindow_add w14 t2 (l + 1) (k - l)
    rw [show l + 1 + (k - l) = K by t4omega] at hsp
    have hz : natOfWindow w14 (t2 + (l + 1)) (k - l) = 0 := by
      have h0 := natOfWindow_add w13 t2 (l + 1) (k - l)
      rw [show l + 1 + (k - l) = K by t4omega, z13] at h0
      have hze : natOfWindow w13 (t2 + (l + 1)) (k - l) = 0 := by
        rcases Nat.eq_zero_or_pos (natOfWindow w13 (t2 + (l + 1)) (k - l)) with h | h
        · exact h
        · have := Nat.le_mul_of_pos_right ((2 ^ 64) ^ (l + 1)) h; t4omega
      rw [← hze]; exact natOfWindow_eq_of_agree (fun j _ _ => f14 j (by t4omega))
    rw [hsp, v14, hz, Nat.mul_zero, Nat.add_zero]; t4omega
  obtain ⟨s15, f15, z15⟩ := zeroW_spec K w14 td (by rw [s14]; t4omega)
  generalize zeroW w14 td K = w15 at s15 f15 z15 ⊢
  rw [s14] at s15
  have h15a1 : natOfWindow w15 (a + k) k = x1 := by
    rw [← hV1]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f15 j (by t4omega), f14 j (by t4omega), h13_fr j (by t4omega)])
  obtain ⟨s16, f16, v16⟩ := lshW_spec k w15 td (a + k) (a + 2 * k) 1 0 (by t4omega)
    (by decide) (by decide) (by rw [s15]; t4omega) (by rw [s15]; t4omega) (by t4omega)
  generalize lshW w15 td (a + k) (a + 2 * k) 1 0 = w16 at s16 f16 v16 ⊢
  rw [s15] at s16; rw [hK, h15a1, UInt64.toNat_zero, Nat.add_zero] at v16
  change natOfWindow w16 td K = x1 * 2 at v16
  have h16t2 : natOfWindow w16 t2 K = 8 * x3 := by
    rw [← h14t2]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f16 j (by t4omega), f15 j (by t4omega)])
  obtain ⟨s17, f17, v17⟩ := addInW_exact K w16 t2 td (td + K) (t2 + K) K rfl rfl (Nat.le_refl _)
    (by rw [s16]; t4omega) (by rw [s16]; t4omega) (by t4omega) (by rw [h16t2, v16]; t4omega)
  generalize addInW w16 t2 td (td + K) (t2 + K) 0 = w17 at s17 f17 v17 ⊢
  rw [s16] at s17; rw [h16t2, v16] at v17
  have h17_fr : ∀ j, j < t1 ∨ td + K + 1 ≤ j → limbAt w17 j = limbAt w j := fun j hj => by
    rw [f17 j (by t4omega), f16 j (by t4omega), f15 j (by t4omega), f14 j (by t4omega),
      f13 j (by t4omega), f12 j (by t4omega), f11 j (by t4omega), f10 j (by t4omega)]
  have h17t1 : natOfWindow w17 t1 K = x0 + 4 * x2 := by
    have : natOfWindow w17 t1 K = natOfWindow w12 t1 K :=
      natOfWindow_eq_of_agree (fun j _ _ => by
        rw [f17 j (by t4omega), f16 j (by t4omega), f15 j (by t4omega),
          f14 j (by t4omega), f13 j (by t4omega)])
    rw [this, v12]; t4omega
  clear s10 f10 z10 h10a2 s11 f11 v11 h11a0 s12 f12 v12 s13 f13 z13 h13_fr h13a3
    s14 f14 v14 h14t2 s15 f15 z15 h15a1 s16 f16 v16 h16t2 f17
  obtain ⟨s18, f18, z18⟩ := zeroW_spec K w17 ep2 (by rw [s17]; t4omega)
  generalize zeroW w17 ep2 K = w18 at s18 f18 z18 ⊢
  rw [s17] at s18
  have h18t1 : natOfWindow w18 t1 K = x0 + 4 * x2 := by
    rw [← h17t1]; exact natOfWindow_eq_of_agree (fun j _ _ => f18 j (by t4omega))
  obtain ⟨s19, f19, v19⟩ := addInW_exact K w18 ep2 t1 (t1 + K) (ep2 + K) K rfl rfl (Nat.le_refl _)
    (by rw [s18]; t4omega) (by rw [s18]; t4omega) (by t4omega) (by rw [z18, h18t1]; t4omega)
  generalize addInW w18 ep2 t1 (t1 + K) (ep2 + K) 0 = w19 at s19 f19 v19 ⊢
  rw [s18] at s19; rw [z18, h18t1, Nat.zero_add] at v19
  have h19t2 : natOfWindow w19 t2 K = 2 * x1 + 8 * x3 := by
    have : natOfWindow w19 t2 K = natOfWindow w17 t2 K :=
      natOfWindow_eq_of_agree (fun j _ _ => by rw [f19 j (by t4omega), f18 j (by t4omega)])
    rw [this, v17]; t4omega
  obtain ⟨s20, f20, v20⟩ := addInW_exact K w19 ep2 t2 (t2 + K) (ep2 + K) K rfl rfl (Nat.le_refl _)
    (by rw [s19]; t4omega) (by rw [s19]; t4omega) (by t4omega) (by rw [v19, h19t2]; t4omega)
  generalize addInW w19 ep2 t2 (t2 + K) (ep2 + K) 0 = w20 at s20 f20 v20 ⊢
  rw [s19] at s20; rw [v19, h19t2] at v20
  have h20t1 : natOfWindow w20 t1 K = x0 + 4 * x2 := by
    rw [← h18t1]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f20 j (by t4omega), f19 j (by t4omega)])
  have h20t2 : natOfWindow w20 t2 K = 2 * x1 + 8 * x3 := by
    rw [← h19t2]; exact natOfWindow_eq_of_agree (fun j _ _ => f20 j (by t4omega))
  have hlt2 := ltUnW_iff w20 t1 K t2 K (Nat.le_refl _) (by rw [s20]; t4omega) (by rw [s20]; t4omega)
  generalize hneg2 : ltUnW w20 t1 K t2 K = neg2 at hlt2 ⊢
  rw [h20t1, h20t2] at hlt2
  obtain ⟨s21, f21, v21⟩ := absDiffW_spec w20 td t1 K t2 K neg2 (Nat.le_refl _)
    (by rw [s20]; t4omega) (by t4omega) (by t4omega) (by rw [h20t1, h20t2]; exact hlt2)
  generalize absDiffW w20 td t1 K t2 K neg2 = w21 at s21 f21 v21 ⊢
  rw [s20] at s21; rw [h20t1, h20t2] at v21
  have h21adiff : natOfWindow w21 td K = adiff (x0 + 4 * x2) (2 * x1 + 8 * x3) := by
    rw [v21]; unfold adiff
    by_cases h : x0 + 4 * x2 < 2 * x1 + 8 * x3
    · rw [ite_eq_left (hlt2.mpr h), ite_eq_left h]
    · cases hq : neg2 with
      | false => rw [ite_eq_right h]; rfl
      | true => exact absurd (hlt2.mp hq) h
  obtain ⟨s22, f22, v22⟩ := copyW_spec K w21 em2 td (td + K) rfl (by rw [s21]; t4omega)
    (by rw [s21]; t4omega) (by t4omega)
  generalize copyW w21 em2 td (td + K) = w22 at s22 f22 v22 ⊢
  rw [s21] at s22; rw [h21adiff] at v22
  obtain ⟨s23, f23, v23⟩ := setFlagW_spec w22 flag2 neg2 (by rw [s22]; t4omega)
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
    rw [f23 j hne2, f22 j j4, f21 j (by t4omega), f20 j j3, f19 j j3, f18 j j3, h17_fr j jt1]
  · rw [← v20]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f23 j (by t4omega), f22 j (by t4omega), f21 j (by t4omega)])
  · rw [← v22]; exact natOfWindow_eq_of_agree (fun j _ _ => f23 j (by t4omega))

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
    rw [hBK]; have := Nat.mul_lt_mul_of_pos_left (show 20 < 2 ^ 64 by t4omega) hXpos; t4omega
  generalize hV0 : natOfWindow w a k = x0 at hX0 ⊢
  generalize hV1 : natOfWindow w (a + k) k = x1 at hX1 ⊢
  generalize hV2 : natOfWindow w (a + 2 * k) k = x2 at hX2 ⊢
  generalize hV3 : natOfWindow w (a + 3 * k) l = x3 at hX3 hX3k ⊢
  obtain ⟨s24, f24, z24⟩ := zeroW_spec K w eh (by t4omega)
  generalize zeroW w eh K = w24 at s24 f24 z24 ⊢
  have h24a0 : natOfWindow w24 a k = x0 := by
    rw [← hV0]; exact natOfWindow_eq_of_agree (fun j _ _ => f24 j (by t4omega))
  obtain ⟨s25, f25, v25⟩ := lshW_spec k w24 eh a (a + k) 3 0 rfl (by decide) (by decide)
    (by rw [s24]; t4omega) (by rw [s24]; t4omega) (by t4omega)
  generalize lshW w24 eh a (a + k) 3 0 = w25 at s25 f25 v25 ⊢
  rw [s24] at s25; rw [hK, h24a0, UInt64.toNat_zero, Nat.add_zero] at v25
  change natOfWindow w25 eh K = x0 * 8 at v25
  have h25a1 : natOfWindow w25 (a + k) k = x1 := by
    rw [← hV1]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f25 j (by t4omega), f24 j (by t4omega)])
  obtain ⟨s26, f26, v26⟩ := lshW_spec k w25 t1 (a + k) (a + 2 * k) 2 0 (by t4omega) (by decide)
    (by decide) (by rw [s25]; t4omega) (by rw [s25]; t4omega) (by t4omega)
  generalize lshW w25 t1 (a + k) (a + 2 * k) 2 0 = w26 at s26 f26 v26 ⊢
  rw [s25] at s26; rw [hK, h25a1, UInt64.toNat_zero, Nat.add_zero] at v26
  change natOfWindow w26 t1 K = x1 * 4 at v26
  have h26eh : natOfWindow w26 eh K = x0 * 8 := by
    rw [← v25]; exact natOfWindow_eq_of_agree (fun j _ _ => f26 j (by t4omega))
  obtain ⟨s27, f27, v27⟩ := addInW_exact K w26 eh t1 (t1 + K) (eh + K) K rfl rfl (Nat.le_refl _)
    (by rw [s26]; t4omega) (by rw [s26]; t4omega) (by t4omega) (by rw [h26eh, v26]; t4omega)
  generalize addInW w26 eh t1 (t1 + K) (eh + K) 0 = w27 at s27 f27 v27 ⊢
  rw [s26] at s27; rw [h26eh, v26] at v27
  have h27a2 : natOfWindow w27 (a + 2 * k) k = x2 := by
    rw [← hV2]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f27 j (by t4omega), f26 j (by t4omega), f25 j (by t4omega), f24 j (by t4omega)])
  obtain ⟨s28, f28, v28⟩ := lshW_spec k w27 t1 (a + 2 * k) (a + 3 * k) 1 0 (by t4omega) (by decide)
    (by decide) (by rw [s27]; t4omega) (by rw [s27]; t4omega) (by t4omega)
  generalize lshW w27 t1 (a + 2 * k) (a + 3 * k) 1 0 = w28 at s28 f28 v28 ⊢
  rw [s27] at s28; rw [hK, h27a2, UInt64.toNat_zero, Nat.add_zero] at v28
  change natOfWindow w28 t1 K = x2 * 2 at v28
  have h28eh : natOfWindow w28 eh K = x0 * 8 + x1 * 4 := by
    rw [← v27]; exact natOfWindow_eq_of_agree (fun j _ _ => f28 j (by t4omega))
  obtain ⟨s29, f29, v29⟩ := addInW_exact K w28 eh t1 (t1 + K) (eh + K) K rfl rfl (Nat.le_refl _)
    (by rw [s28]; t4omega) (by rw [s28]; t4omega) (by t4omega) (by rw [h28eh, v28]; t4omega)
  generalize addInW w28 eh t1 (t1 + K) (eh + K) 0 = w29 at s29 f29 v29 ⊢
  rw [s28] at s29; rw [h28eh, v28] at v29
  have h29a3 : natOfWindow w29 (a + 3 * k) l = x3 := by
    rw [← hV3]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f29 j (by t4omega), f28 j (by t4omega), f27 j (by t4omega), f26 j (by t4omega),
        f25 j (by t4omega), f24 j (by t4omega)])
  obtain ⟨s30, f30, v30⟩ := addInW_exact l w29 eh (a + 3 * k) (a + 3 * k + l) (eh + K) K rfl rfl
    (by t4omega) (by rw [s29]; t4omega) (by rw [s29]; t4omega) (by t4omega) (by rw [v29, h29a3]; t4omega)
  generalize addInW w29 eh (a + 3 * k) (a + 3 * k + l) (eh + K) 0 = r at s30 f30 v30 ⊢
  rw [s29] at s30; rw [v29, h29a3] at v30
  refine ⟨s30, ?_, by rw [v30]; t4omega⟩
  intro j j5 jt1
  rw [f30 j j5, f29 j j5, f28 j (by t4omega), f27 j j5, f26 j (by t4omega), f25 j (by t4omega), f24 j j5]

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
    fun off len h => natOfWindow_eq_of_agree (fun j _ _ => f1 j (by t4omega) (by t4omega) (by t4omega) (by t4omega))
  obtain ⟨s2, f2, vp2, vm2, vf2⟩ := evalPm2_spec w1 a k l ep2 em2 t1 t2 td flag2 hl hk hpa.2.1 hpa.2.2.1
    hs3e hs4e hd34 ⟨ht.1, ht.2.1, by rw [s1]; exact ht.2.2⟩
    ⟨by rw [s1]; exact hf2b.1, hf2b.2.2.2.1, hf2b.2.2.2.2.1, hf2b.2.2.2.2.2.2.1, hf2b.2.2.2.2.2.2.2⟩
  generalize evalPm2 w1 a k l ep2 em2 t1 t2 td flag2 = w2 at s2 f2 vp2 vm2 vf2 ⊢
  rw [s1] at s2
  rw [h1a a k (by t4omega), h1a (a + k) k (by t4omega), h1a (a + 2 * k) k (by t4omega),
      h1a (a + 3 * k) l (by t4omega)] at vp2 vm2 vf2
  have h2a : ∀ off len, off + len ≤ a + 3 * k + l → natOfWindow w2 off len = natOfWindow w off len :=
    fun off len h => by
      rw [← h1a off len h]
      exact natOfWindow_eq_of_agree (fun j _ _ => f2 j (by t4omega) (by t4omega) (by t4omega) (by t4omega))
  obtain ⟨s3, f3, vh⟩ := evalHalf_spec w2 a k l eh t1 hl hk hpa.2.2.2 hs5e (by rw [s2]; t4omega)
  generalize evalHalf w2 a k l eh t1 = r at s3 f3 vh ⊢
  rw [s2] at s3
  rw [h2a a k (by t4omega), h2a (a + k) k (by t4omega), h2a (a + 2 * k) k (by t4omega),
      h2a (a + 3 * k) l (by t4omega)] at vh
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, vh⟩
  · intro j j1 j2 j3 j4 j5 jt hne1 hne2
    rw [f3 j j5 (jt.imp id (fun h => by t4omega)), f2 j j3 j4 jt hne2, f1 j j1 j2 jt hne1]
  · rw [← vp1]; exact natOfWindow_eq_of_agree (fun j hlo hhi => by
      rw [f3 j (hd15.imp (fun h => by t4omega) (fun h => by t4omega)) (Or.inl (by t4omega)),
          f2 j (hd13.imp (fun h => by t4omega) (fun h => by t4omega))
               (hd14.imp (fun h => by t4omega) (fun h => by t4omega))
               (Or.inl (by t4omega)) (by rcases hf2b.2.1 with h | h <;> t4omega)])
  · rw [← vm1]; exact natOfWindow_eq_of_agree (fun j hlo hhi => by
      rw [f3 j (hd25.imp (fun h => by t4omega) (fun h => by t4omega)) (Or.inl (by t4omega)),
          f2 j (hd23.imp (fun h => by t4omega) (fun h => by t4omega))
               (hd24.imp (fun h => by t4omega) (fun h => by t4omega))
               (Or.inl (by t4omega)) (by rcases hf2b.2.2.1 with h | h <;> t4omega)])
  · rw [f3 flag1 hf1b.2.2.2.2.2.1 (hf1b.2.2.2.2.2.2.1.imp id (fun h => by t4omega)),
        f2 flag1 hf1b.2.2.2.1 hf1b.2.2.2.2.1 hf1b.2.2.2.2.2.2.1 hfne, vf1]
  · rw [← vp2]; exact natOfWindow_eq_of_agree (fun j hlo hhi =>
      f3 j (hd35.imp (fun h => by t4omega) (fun h => by t4omega)) (Or.inl (by t4omega)))
  · rw [← vm2]; exact natOfWindow_eq_of_agree (fun j hlo hhi =>
      f3 j (hd45.imp (fun h => by t4omega) (fun h => by t4omega)) (Or.inl (by t4omega)))
  · rw [f3 flag2 hf2b.2.2.2.2.2.1 (hf2b.2.2.2.2.2.2.1.imp id (fun h => by t4omega)), vf2]

/-- Bundled ordered-slot specialization of `toom4Eval_spec`: when the five destination slots are
strictly ordered below `t1` and both flags lie at or above `eh + (k + 1)` outside `[t1, td + k + 2)`,
all 30 pairwise disjointness side conditions discharge once here. -/
theorem toom4Eval_spec_ordered (w : Array UInt64) (a k l ep1 em1 ep2 em2 eh t1 t2 td flag1 flag2 : Nat)
    (hl : l ≤ k) (hk : 1 ≤ k)
    (hord : a + 3 * k + l ≤ ep1 ∧ ep1 + (k + 1) ≤ em1 ∧ em1 + (k + 1) ≤ ep2 ∧
      ep2 + (k + 1) ≤ em2 ∧ em2 + (k + 1) ≤ eh ∧ eh + (k + 1) ≤ t1)
    (ht : t1 + (k + 2) ≤ t2 ∧ t2 + (k + 2) ≤ td ∧ td + (k + 2) ≤ w.size)
    (hf1 : eh + (k + 1) ≤ flag1 ∧ flag1 < w.size ∧ (flag1 < t1 ∨ td + (k + 2) ≤ flag1))
    (hf2 : eh + (k + 1) ≤ flag2 ∧ flag2 < w.size ∧ (flag2 < t1 ∨ td + (k + 2) ≤ flag2))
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
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hord
  exact toom4Eval_spec w a k l ep1 em1 ep2 em2 eh t1 t2 td flag1 flag2 hl hk h0
    (by t4omega) (by t4omega) (by t4omega) (by t4omega) h5
    ⟨by t4omega, by t4omega, by t4omega, by t4omega⟩
    (Or.inl h1) (Or.inl (by t4omega)) (Or.inl (by t4omega)) (Or.inl (by t4omega))
    (Or.inl h2) (Or.inl (by t4omega)) (Or.inl (by t4omega))
    (Or.inl h3) (Or.inl (by t4omega)) (Or.inl h4)
    ht
    ⟨hf1.2.1, Or.inr (by t4omega), Or.inr (by t4omega), Or.inr (by t4omega), Or.inr (by t4omega),
      Or.inr hf1.1, hf1.2.2, by t4omega⟩
    ⟨hf2.2.1, Or.inr (by t4omega), Or.inr (by t4omega), Or.inr (by t4omega), Or.inr (by t4omega),
      Or.inr hf2.1, hf2.2.2, by t4omega⟩
    hfne

end IxMP.Mpn
