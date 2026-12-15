import IxMP.Fixed.Proof

/-!
# Dedicated 10-multiply 256-bit squaring proofs (`IxMP.Fixed.ProofSqr256`)

Standard-axiom functional refinement proofs for `U256.sqr` and constant-time 256-bit Montgomery
squaring `montSqr256`.
-/

set_option autoImplicit false

namespace IxMP.Fixed

private theorem pow2_mul_pow2_sqr (a b c : Nat) (h : a + b = c) :
    (2 ^ a : Nat) * 2 ^ b = 2 ^ c := by
  subst h; exact (Nat.pow_add 2 a b).symm

private theorem mul_shift_eq_sqr (a b c : Nat) {x : Nat} (h : a + b = c) :
    x * 2 ^ a * 2 ^ b = x * 2 ^ c := by
  rw [Nat.mul_assoc, pow2_mul_pow2_sqr a b c h]

private theorem telescope2_sqr {a b c d e f : Nat}
    (h1 : a + b = c) (h2 : d + e = b + f) :
    a + d + e = c + f := by omega

private theorem telescope_right_sqr {a b c d e : Nat}
    (h1 : a + b = c) (h2 : d = b + e) :
    a + d = c + e := by omega

private theorem add_chain_step_sqr (k k' : Nat) {S X Y cin c c' s x y : Nat} (hk : k + 64 = k')
    (hacc : S + c * 2 ^ k = X + Y + cin)
    (hstep : s + c' * 2 ^ 64 = x + y + c) :
    (S + s * 2 ^ k) + c' * 2 ^ k' = (X + x * 2 ^ k) + (Y + y * 2 ^ k) + cin := by
  subst hk
  have h1 : s * 2 ^ k + c' * 2 ^ (k + 64) = x * 2 ^ k + y * 2 ^ k + c * 2 ^ k := by
    have h := congrArg (· * 2 ^ k) hstep
    simp only [Nat.add_mul] at h
    rw [Nat.mul_assoc c' (2 ^ 64) (2 ^ k), Nat.mul_comm (2 ^ 64) (2 ^ k), ← Nat.pow_add] at h
    exact h
  have h2 := telescope2_sqr hacc (by rw [h1]; ac_rfl :
      s * 2 ^ k + c' * 2 ^ (k + 64) = c * 2 ^ k + (x * 2 ^ k + y * 2 ^ k))
  rw [h2]; ac_rfl

namespace U256

private theorem rearrange_sq4 (d0 d1 d2 d3 c01 c02 c03 c12 c13 c23 : Nat) :
    (d0 + c01 + c02 + c03) + (c01 + d1 + c12 + c13) +
      (c02 + c12 + d2 + c23) + (c03 + c13 + c23 + d3) =
    (d0 + d1 + d2 + d3) +
      ((c01 + c02 + c03 + c12 + c13 + c23) + (c01 + c02 + c03 + c12 + c13 + c23)) := by
  omega

private theorem sq4_expand {a0 a1 a2 a3 b1 b2 b3 b4 b5 b6 : Nat}
    (hb2 : b1 * b1 = b2) (hb3 : b1 * b2 = b3) (hb4a : b1 * b3 = b4)
    (hb4b : b2 * b2 = b4) (hb5 : b2 * b3 = b5) (hb6 : b3 * b3 = b6) :
    (a0 + a1 * b1 + a2 * b2 + a3 * b3) * (a0 + a1 * b1 + a2 * b2 + a3 * b3) =
      (a0 * a0 + a1 * a1 * b2 + a2 * a2 * b4 + a3 * a3 * b6) +
      ((a0 * a1 * b1 + a0 * a2 * b2 + a0 * a3 * b3 +
        a1 * a2 * b3 + a1 * a3 * b4 + a2 * a3 * b5) +
       (a0 * a1 * b1 + a0 * a2 * b2 + a0 * a3 * b3 +
        a1 * a2 * b3 + a1 * a3 * b4 + a2 * a3 * b5)) := by
  have pm : ∀ x y p q r : Nat, p * q = r → (x * p) * (y * q) = x * y * r := by
    intro x y p q r h
    rw [← Nat.mul_assoc (x * p) y q, Nat.mul_right_comm x p y, Nat.mul_assoc (x * y) p q, h]
  have pm0 : ∀ x y p : Nat, (x * p) * y = y * x * p := by
    intro x y p
    rw [Nat.mul_right_comm x p y, Nat.mul_comm x y]
  have h0 : a0 * (a0 + a1 * b1 + a2 * b2 + a3 * b3) =
      a0 * a0 + a0 * a1 * b1 + a0 * a2 * b2 + a0 * a3 * b3 := by
    simp only [Nat.mul_add, ← Nat.mul_assoc]
  have h1 : (a1 * b1) * (a0 + a1 * b1 + a2 * b2 + a3 * b3) =
      a0 * a1 * b1 + a1 * a1 * b2 + a1 * a2 * b3 + a1 * a3 * b4 := by
    simp only [Nat.mul_add]
    rw [pm0 a1 a0 b1, pm a1 a1 b1 b1 b2 hb2, pm a1 a2 b1 b2 b3 hb3, pm a1 a3 b1 b3 b4 hb4a]
  have h2 : (a2 * b2) * (a0 + a1 * b1 + a2 * b2 + a3 * b3) =
      a0 * a2 * b2 + a1 * a2 * b3 + a2 * a2 * b4 + a2 * a3 * b5 := by
    simp only [Nat.mul_add]
    rw [pm0 a2 a0 b2, pm a2 a1 b2 b1 b3 (Nat.mul_comm b2 b1 ▸ hb3), Nat.mul_comm a2 a1,
        pm a2 a2 b2 b2 b4 hb4b, pm a2 a3 b2 b3 b5 hb5]
  have h3 : (a3 * b3) * (a0 + a1 * b1 + a2 * b2 + a3 * b3) =
      a0 * a3 * b3 + a1 * a3 * b4 + a2 * a3 * b5 + a3 * a3 * b6 := by
    simp only [Nat.mul_add]
    rw [pm0 a3 a0 b3, pm a3 a1 b3 b1 b4 (Nat.mul_comm b3 b1 ▸ hb4a), Nat.mul_comm a3 a1,
        pm a3 a2 b3 b2 b5 (Nat.mul_comm b3 b2 ▸ hb5), Nat.mul_comm a3 a2,
        pm a3 a3 b3 b3 b6 hb6]
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, h0, h1, h2, h3]
  exact rearrange_sq4 _ _ _ _ _ _ _ _ _ _

private theorem sqr_off_l_rearr (t1 t2 t3 t4 t5 t6 : Nat) :
    t1 + t2 + t3 + t4 + t5 + t6 = ((t1 + t2) + (t3 + t4)) + (t5 + t6) := by omega

private theorem sqr_off_r_rearr (p01 p02 p03 p12 p13 p23 : Nat) :
    (p01 + p02 + p03) + (p12 + p13) + p23 = p01 + p02 + p03 + p12 + p13 + p23 := by omega

private theorem add4_pair (a b c d : Nat) : (a + b) + (c + d) = a + b + c + d := by omega

private theorem sqr_tail_split (S d7 k6 p : Nat) :
    S + (d7 * p + k6 * p) = (S + k6 * p) + d7 * p := by omega

private theorem sqr_diag_off (D d7p A : Nat) :
    (D + A) + d7p = A + (D + d7p) := by omega

private theorem add_zero_mul_sqr (a p : Nat) : a + 0 * p = a := by
  rw [Nat.zero_mul, Nat.add_zero]

private theorem add_zero_rhs {a b : Nat} (h : a = b + 0) : a = b := by
  rw [Nat.add_zero] at h; exact h

private theorem offdiag_combine
    {t1 t2 t3 t4 t5 t6 t3a t4a t5a a0 a1 a2 a3 : Nat}
    (ho2 : t1 + t2 * 2 ^ 64 + t3a * 2 ^ 128 + t4a * 2 ^ 192 =
      a0 * a1 + a0 * a2 * 2 ^ 64 + a0 * a3 * 2 ^ 128)
    (h12_13 : t3 + t4 * 2 ^ 64 + t5a * 2 ^ 128 =
      t3a + t4a * 2 ^ 64 + (a1 * a2 + a1 * a3 * 2 ^ 64))
    (m23 : t5 + t6 * 2 ^ 64 = t5a + a2 * a3) :
    t1 + t2 * 2 ^ 64 + t3 * 2 ^ 128 + t4 * 2 ^ 192 +
      t5 * 2 ^ 256 + t6 * 2 ^ 320 =
      a0 * a1 + a0 * a2 * 2 ^ 64 + a0 * a3 * 2 ^ 128 +
      a1 * a2 * 2 ^ 128 + a1 * a3 * 2 ^ 192 + a2 * a3 * 2 ^ 256 := by
  have h12 : t3 * 2 ^ 128 + t4 * 2 ^ 192 + t5a * 2 ^ 256 =
      (t3a * 2 ^ 128 + t4a * 2 ^ 192) +
      (a1 * a2 * 2 ^ 128 + a1 * a3 * 2 ^ 192) := by
    have h := congrArg (· * 2 ^ 128) h12_13
    have e64 : ∀ x, x * 2 ^ 64 * 2 ^ 128 = x * 2 ^ 192 :=
      fun _ => mul_shift_eq_sqr 64 128 192 rfl
    have e128 : ∀ x, x * 2 ^ 128 * 2 ^ 128 = x * 2 ^ 256 :=
      fun _ => mul_shift_eq_sqr 128 128 256 rfl
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
        e64, e64, e64, e128] at h
    exact h
  have h23 : t5 * 2 ^ 256 + t6 * 2 ^ 320 =
      t5a * 2 ^ 256 + a2 * a3 * 2 ^ 256 := by
    have h := congrArg (· * 2 ^ 256) m23
    rw [Nat.add_mul, Nat.add_mul, mul_shift_eq_sqr 64 256 320 rfl] at h
    exact h
  have hc1 := telescope2_sqr
    ((add4_pair _ _ _ _).trans ho2 :
      (t1 + t2 * 2 ^ 64) + (t3a * 2 ^ 128 + t4a * 2 ^ 192) =
      a0 * a1 + a0 * a2 * 2 ^ 64 + a0 * a3 * 2 ^ 128)
    h12
  have hoff := telescope_right_sqr hc1 h23
  rw [sqr_off_l_rearr, hoff]
  exact sqr_off_r_rearr _ _ _ _ _ _

private theorem rs6_clean
    {L d0 d1 d2 d3 d4 d5 A0 A1 A2 A3 p1 p2 p3 p4 p5 p6 q1 q3 q5 r2 r4 r6 : Nat}
    (h : L =
      ((((((0 + d0 * p1) + d1 * p2) + d2 * p3) + d3 * p4) + d4 * p5) + d5 * p6) +
      ((((((A0 + 0 * q1) + A1 * r2) + 0 * q3) + A2 * r4) + 0 * q5) + A3 * r6) + 0) :
    L = (d0 * p1 + d1 * p2 + d2 * p3 + d3 * p4 + d4 * p5 + d5 * p6) +
      (A0 + A1 * r2 + A2 * r4 + A3 * r6) := by
  rw [Nat.zero_add, Nat.add_zero, Nat.zero_mul, Nat.add_zero,
      Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero] at h
  exact h

private theorem sqrOffDiag_core
    (mac : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 × UInt64)
    (hmac : ∀ acc x y cin,
      (mac acc x y cin).1.toNat + (mac acc x y cin).2.toNat * 2 ^ 64 =
        acc.toNat + x.toNat * y.toNat + cin.toNat)
    (a : U256) :
    (let (t1, c0) := mac 0 a.l0 a.l1 0
     let (t2, c1) := mac 0 a.l0 a.l2 c0
     let (t3, t4) := mac 0 a.l0 a.l3 c1
     let (t3, c2) := mac t3 a.l1 a.l2 0
     let (t4, t5) := mac t4 a.l1 a.l3 c2
     let (t5, t6) := mac t5 a.l2 a.l3 0
     U384.mk t1 t2 t3 t4 t5 t6).toNat =
      a.l0.toNat * a.l1.toNat + a.l0.toNat * a.l2.toNat * 2 ^ 64 +
      a.l0.toNat * a.l3.toNat * 2 ^ 128 + a.l1.toNat * a.l2.toNat * 2 ^ 128 +
      a.l1.toNat * a.l3.toNat * 2 ^ 192 + a.l2.toNat * a.l3.toNat * 2 ^ 256 := by
  have m01 := hmac 0 a.l0 a.l1 0
  rcases hq01 : mac 0 a.l0 a.l1 0 with ⟨t1, c0⟩
  rw [hq01] at m01; dsimp only at m01 ⊢
  have m02 := hmac 0 a.l0 a.l2 c0
  rcases hq02 : mac 0 a.l0 a.l2 c0 with ⟨t2, c1⟩
  rw [hq02] at m02; dsimp only at m02 ⊢
  have m03 := hmac 0 a.l0 a.l3 c1
  rcases hq03 : mac 0 a.l0 a.l3 c1 with ⟨t3a, t4a⟩
  rw [hq03] at m03; dsimp only at m03 ⊢
  have m12 := hmac t3a a.l1 a.l2 0
  rcases hq12 : mac t3a a.l1 a.l2 0 with ⟨t3, c2⟩
  rw [hq12] at m12; dsimp only at m12 ⊢
  have m13 := hmac t4a a.l1 a.l3 c2
  rcases hq13 : mac t4a a.l1 a.l3 c2 with ⟨t4, t5a⟩
  rw [hq13] at m13; dsimp only at m13 ⊢
  have m23 := hmac t5a a.l2 a.l3 0
  rcases hq23 : mac t5a a.l2 a.l3 0 with ⟨t5, t6⟩
  rw [hq23] at m23; dsimp only at m23 ⊢
  have ho1 := add_chain_step_sqr 64 128 rfl m01 m02
  have ho2 := add_chain_step_sqr 128 192 rfl ho1 m03
  rw [UInt64.toNat_zero, add_zero_mul_sqr, add_zero_mul_sqr, Nat.zero_add, Nat.add_zero] at ho2
  have h12_13 := add_chain_step_sqr 64 128 rfl m12 m13
  rw [UInt64.toNat_zero, Nat.add_zero] at h12_13
  rw [UInt64.toNat_zero, Nat.add_zero] at m23
  unfold U384.toNat; dsimp only
  exact offdiag_combine ho2 h12_13 m23

private theorem sqrOffDiag_toNat (a : U256) :
    (sqrOffDiag a).toNat =
      a.l0.toNat * a.l1.toNat + a.l0.toNat * a.l2.toNat * 2 ^ 64 +
      a.l0.toNat * a.l3.toNat * 2 ^ 128 + a.l1.toNat * a.l2.toNat * 2 ^ 128 +
      a.l1.toNat * a.l3.toNat * 2 ^ 192 + a.l2.toNat * a.l3.toNat * 2 ^ 256 := by
  unfold sqrOffDiag
  exact sqrOffDiag_core macU64 macU64_spec a

private theorem sqrDouble_core
    (adc : UInt64 → UInt64 → UInt64 → UInt64 × UInt64)
    (hadc : ∀ x y cin, cin.toNat ≤ 1 →
      (adc x y cin).1.toNat + (adc x y cin).2.toNat * 2 ^ 64 =
        x.toNat + y.toNat + cin.toNat ∧ (adc x y cin).2.toNat ≤ 1)
    (t : U384) :
    let (d, cout) :=
      let (d0, c0) := adc t.l0 t.l0 0
      let (d1, c1) := adc t.l1 t.l1 c0
      let (d2, c2) := adc t.l2 t.l2 c1
      let (d3, c3) := adc t.l3 t.l3 c2
      let (d4, c4) := adc t.l4 t.l4 c3
      let (d5, c5) := adc t.l5 t.l5 c4
      (U384.mk d0 d1 d2 d3 d4 d5, c5)
    d.toNat + cout.toNat * 2 ^ 384 = t.toNat + t.toNat := by
  have h0le : (0 : UInt64).toNat ≤ 1 := by decide
  have h0 := hadc t.l0 t.l0 0 h0le
  rcases hq0 : adc t.l0 t.l0 0 with ⟨d0, c0⟩
  rw [hq0] at h0; dsimp only at h0 ⊢
  have h1 := hadc t.l1 t.l1 c0 h0.2
  rcases hq1 : adc t.l1 t.l1 c0 with ⟨d1, c1⟩
  rw [hq1] at h1; dsimp only at h1 ⊢
  have h2 := hadc t.l2 t.l2 c1 h1.2
  rcases hq2 : adc t.l2 t.l2 c1 with ⟨d2, c2⟩
  rw [hq2] at h2; dsimp only at h2 ⊢
  have h3 := hadc t.l3 t.l3 c2 h2.2
  rcases hq3 : adc t.l3 t.l3 c2 with ⟨d3, c3⟩
  rw [hq3] at h3; dsimp only at h3 ⊢
  have h4 := hadc t.l4 t.l4 c3 h3.2
  rcases hq4 : adc t.l4 t.l4 c3 with ⟨d4, c4⟩
  rw [hq4] at h4; dsimp only at h4 ⊢
  have h5 := hadc t.l5 t.l5 c4 h4.2
  rcases hq5 : adc t.l5 t.l5 c4 with ⟨d5, c5⟩
  rw [hq5] at h5; dsimp only at h5 ⊢
  have s1 := add_chain_step_sqr 64 128 rfl h0.1 h1.1
  have s2 := add_chain_step_sqr 128 192 rfl s1 h2.1
  have s3 := add_chain_step_sqr 192 256 rfl s2 h3.1
  have s4 := add_chain_step_sqr 256 320 rfl s3 h4.1
  have s5 := add_chain_step_sqr 320 384 rfl s4 h5.1
  rw [UInt64.toNat_zero] at s5
  unfold U384.toNat; dsimp only
  exact add_zero_rhs s5

private theorem sqrDouble_toNat (t : U384) :
    let (d, cout) := sqrDouble t
    d.toNat + cout.toNat * 2 ^ 384 = t.toNat + t.toNat := by
  unfold sqrDouble
  exact sqrDouble_core adcU64Bit adcU64Bit_spec t

private theorem sqrAddDiag_core
    (mac : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 × UInt64)
    (hmac : ∀ acc x y cin,
      (mac acc x y cin).1.toNat + (mac acc x y cin).2.toNat * 2 ^ 64 =
        acc.toNat + x.toNat * y.toNat + cin.toNat)
    (adc : UInt64 → UInt64 → UInt64 → UInt64 × UInt64)
    (hadc : ∀ x y cin, cin.toNat ≤ 1 →
      (adc x y cin).1.toNat + (adc x y cin).2.toNat * 2 ^ 64 =
        x.toNat + y.toNat + cin.toNat ∧ (adc x y cin).2.toNat ≤ 1)
    (a : U256) (d : U384) (d7 : UInt64)
    (hbound :
      (a.l0.toNat * a.l0.toNat + a.l1.toNat * a.l1.toNat * 2 ^ 128 +
        a.l2.toNat * a.l2.toNat * 2 ^ 256 + a.l3.toNat * a.l3.toNat * 2 ^ 384) +
      (d.toNat + d7.toNat * 2 ^ 384) * 2 ^ 64 < 2 ^ 64 * 2 ^ 448) :
    (let (r0, k0) := mac 0 a.l0 a.l0 0
     let (r1, k1) := adc d.l0 k0 0
     let (r2, k2) := mac d.l1 a.l1 a.l1 k1
     let (r3, k3) := adc d.l2 k2 0
     let (r4, k4) := mac d.l3 a.l2 a.l2 k3
     let (r5, k5) := adc d.l4 k4 0
     let (r6, k6) := mac d.l5 a.l3 a.l3 k5
     U512.mk r0 r1 r2 r3 r4 r5 r6 (d7 + k6)).toNat =
      (a.l0.toNat * a.l0.toNat + a.l1.toNat * a.l1.toNat * 2 ^ 128 +
        a.l2.toNat * a.l2.toNat * 2 ^ 256 + a.l3.toNat * a.l3.toNat * 2 ^ 384) +
      (d.toNat + d7.toNat * 2 ^ 384) * 2 ^ 64 := by
  have h0le : (0 : UInt64).toNat ≤ 1 := by decide
  have md0 := hmac 0 a.l0 a.l0 0
  rcases hq0 : mac 0 a.l0 a.l0 0 with ⟨r0, k0⟩
  rw [hq0] at md0; dsimp only at md0 ⊢
  have hk1 := (hadc d.l0 k0 0 h0le).1
  rcases hq1 : adc d.l0 k0 0 with ⟨r1, k1⟩
  rw [hq1] at hk1; dsimp only at hk1 ⊢
  have md1 := hmac d.l1 a.l1 a.l1 k1
  rcases hq2 : mac d.l1 a.l1 a.l1 k1 with ⟨r2, k2⟩
  rw [hq2] at md1; dsimp only at md1 ⊢
  have hk3 := (hadc d.l2 k2 0 h0le).1
  rcases hq3 : adc d.l2 k2 0 with ⟨r3, k3⟩
  rw [hq3] at hk3; dsimp only at hk3 ⊢
  have md2 := hmac d.l3 a.l2 a.l2 k3
  rcases hq4 : mac d.l3 a.l2 a.l2 k3 with ⟨r4, k4⟩
  rw [hq4] at md2; dsimp only at md2 ⊢
  have hk5 := (hadc d.l4 k4 0 h0le).1
  rcases hq5 : adc d.l4 k4 0 with ⟨r5, k5⟩
  rw [hq5] at hk5; dsimp only at hk5 ⊢
  have md3 := hmac d.l5 a.l3 a.l3 k5
  rcases hq6 : mac d.l5 a.l3 a.l3 k5 with ⟨r6, k6⟩
  rw [hq6] at md3; dsimp only at md3 ⊢
  have hk1' : r1.toNat + k1.toNat * 2 ^ 64 = d.l0.toNat + 0 + k0.toNat := by
    simp only [UInt64.toNat_zero, Nat.add_zero] at hk1; rw [Nat.add_zero]; exact hk1
  have hk3' : r3.toNat + k3.toNat * 2 ^ 64 = d.l2.toNat + 0 + k2.toNat := by
    simp only [UInt64.toNat_zero, Nat.add_zero] at hk3; rw [Nat.add_zero]; exact hk3
  have hk5' : r5.toNat + k5.toNat * 2 ^ 64 = d.l4.toNat + 0 + k4.toNat := by
    simp only [UInt64.toNat_zero, Nat.add_zero] at hk5; rw [Nat.add_zero]; exact hk5
  have rs1 := add_chain_step_sqr 64 128 rfl md0 hk1'
  have rs2 := add_chain_step_sqr 128 192 rfl rs1 md1
  have rs3 := add_chain_step_sqr 192 256 rfl rs2 hk3'
  have rs4 := add_chain_step_sqr 256 320 rfl rs3 md2
  have rs5 := add_chain_step_sqr 320 384 rfl rs4 hk5'
  have rs6 := add_chain_step_sqr 384 448 rfl rs5 md3
  rw [UInt64.toNat_zero] at rs6
  have rs6' := rs6_clean rs6
  have hdShift :
      (d.l0.toNat + d.l1.toNat * 2 ^ 64 + d.l2.toNat * 2 ^ 128 + d.l3.toNat * 2 ^ 192 +
        d.l4.toNat * 2 ^ 256 + d.l5.toNat * 2 ^ 320 + d7.toNat * 2 ^ 384) * 2 ^ 64 =
      d.l0.toNat * 2 ^ 64 + d.l1.toNat * 2 ^ 128 + d.l2.toNat * 2 ^ 192 +
      d.l3.toNat * 2 ^ 256 + d.l4.toNat * 2 ^ 320 + d.l5.toNat * 2 ^ 384 +
      d7.toNat * 2 ^ 448 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
        mul_shift_eq_sqr 64 64 128 rfl, mul_shift_eq_sqr 128 64 192 rfl,
        mul_shift_eq_sqr 192 64 256 rfl, mul_shift_eq_sqr 256 64 320 rfl,
        mul_shift_eq_sqr 320 64 384 rfl, mul_shift_eq_sqr 384 64 448 rfl]
  have hfull :
      r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128 + r3.toNat * 2 ^ 192 +
      r4.toNat * 2 ^ 256 + r5.toNat * 2 ^ 320 + r6.toNat * 2 ^ 384 +
      (d7.toNat + k6.toNat) * 2 ^ 448 =
      (a.l0.toNat * a.l0.toNat + a.l1.toNat * a.l1.toNat * 2 ^ 128 +
        a.l2.toNat * a.l2.toNat * 2 ^ 256 + a.l3.toNat * a.l3.toNat * 2 ^ 384) +
      (d.toNat + d7.toNat * 2 ^ 384) * 2 ^ 64 := by
    have hadd := congrArg (· + d7.toNat * 2 ^ 448) rs6'
    unfold U384.toNat
    rw [Nat.add_mul d7.toNat k6.toNat _, sqr_tail_split, hadd,
        sqr_diag_off, ← hdShift]
  have hr7Lt : d7.toNat + k6.toNat < 2 ^ 64 := by
    have hle : (d7.toNat + k6.toNat) * 2 ^ 448 ≤
        (a.l0.toNat * a.l0.toNat + a.l1.toNat * a.l1.toNat * 2 ^ 128 +
          a.l2.toNat * a.l2.toNat * 2 ^ 256 + a.l3.toNat * a.l3.toNat * 2 ^ 384) +
        (d.toNat + d7.toNat * 2 ^ 384) * 2 ^ 64 := by
      rw [← hfull]; exact Nat.le_add_left _ _
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hle hbound)
  have hr7 : (d7 + k6).toNat = d7.toNat + k6.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hr7Lt]
  unfold U512.toNat; dsimp only
  rw [hr7]
  exact hfull

private theorem sqrAddDiag_toNat (a : U256) (d : U384) (d7 : UInt64)
    (hbound :
      (a.l0.toNat * a.l0.toNat + a.l1.toNat * a.l1.toNat * 2 ^ 128 +
        a.l2.toNat * a.l2.toNat * 2 ^ 256 + a.l3.toNat * a.l3.toNat * 2 ^ 384) +
      (d.toNat + d7.toNat * 2 ^ 384) * 2 ^ 64 < 2 ^ 64 * 2 ^ 448) :
    (sqrAddDiag a d d7).toNat =
      (a.l0.toNat * a.l0.toNat + a.l1.toNat * a.l1.toNat * 2 ^ 128 +
        a.l2.toNat * a.l2.toNat * 2 ^ 256 + a.l3.toNat * a.l3.toNat * 2 ^ 384) +
      (d.toNat + d7.toNat * 2 ^ 384) * 2 ^ 64 := by
  unfold sqrAddDiag
  exact sqrAddDiag_core macU64 macU64_spec adcU64Bit adcU64Bit_spec a d d7 hbound

private theorem toNat_sqr_core (a : U256) (diagSum P384 B : Nat)
    (off : U384) (dbl : U384 × UInt64) (addD : U384 → UInt64 → U512)
    (hdbl : let (d, cout) := dbl; d.toNat + cout.toNat * P384 = off.toNat + off.toNat)
    (hadd : ∀ d d7, diagSum + (d.toNat + d7.toNat * P384) * 2 ^ 64 < B →
      (addD d d7).toNat = diagSum + (d.toNat + d7.toNat * P384) * 2 ^ 64)
    (hsq : diagSum + (off.toNat * 2 ^ 64 + off.toNat * 2 ^ 64) = a.toNat * a.toNat)
    (hB : a.toNat * a.toNat < B) :
    (let (d, d7) := dbl; addD d d7).toNat = a.toNat * a.toNat := by
  rcases dbl with ⟨d, d7⟩
  dsimp only at hdbl ⊢
  have heq : diagSum + (d.toNat + d7.toNat * P384) * 2 ^ 64 = a.toNat * a.toNat := by
    rw [hdbl, Nat.add_mul, hsq]
  have hbound : diagSum + (d.toNat + d7.toNat * P384) * 2 ^ 64 < B := by
    rw [heq]; exact hB
  exact (hadd d d7 hbound).trans heq

theorem toNat_sqr (a : U256) : (sqr a).toNat = a.toNat * a.toNat := by
  unfold sqr
  have hoff64 : (sqrOffDiag a).toNat * 2 ^ 64 =
      a.l0.toNat * a.l1.toNat * 2 ^ 64 + a.l0.toNat * a.l2.toNat * 2 ^ 128 +
      a.l0.toNat * a.l3.toNat * 2 ^ 192 + a.l1.toNat * a.l2.toNat * 2 ^ 192 +
      a.l1.toNat * a.l3.toNat * 2 ^ 256 + a.l2.toNat * a.l3.toNat * 2 ^ 320 := by
    rw [sqrOffDiag_toNat]
    have e64 : ∀ x, x * 2 ^ 64 * 2 ^ 64 = x * 2 ^ 128 :=
      fun _ => mul_shift_eq_sqr 64 64 128 rfl
    have e128 : ∀ x, x * 2 ^ 128 * 2 ^ 64 = x * 2 ^ 192 :=
      fun _ => mul_shift_eq_sqr 128 64 192 rfl
    have e192 : ∀ x, x * 2 ^ 192 * 2 ^ 64 = x * 2 ^ 256 :=
      fun _ => mul_shift_eq_sqr 192 64 256 rfl
    have e256 : ∀ x, x * 2 ^ 256 * 2 ^ 64 = x * 2 ^ 320 :=
      fun _ => mul_shift_eq_sqr 256 64 320 rfl
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
        e64, e128, e128, e192, e256]
  have hsq :
      (a.l0.toNat * a.l0.toNat + a.l1.toNat * a.l1.toNat * 2 ^ 128 +
        a.l2.toNat * a.l2.toNat * 2 ^ 256 + a.l3.toNat * a.l3.toNat * 2 ^ 384) +
      ((sqrOffDiag a).toNat * 2 ^ 64 + (sqrOffDiag a).toNat * 2 ^ 64) =
      a.toNat * a.toNat := by
    rw [hoff64]
    exact (sq4_expand (a0 := a.l0.toNat) (a1 := a.l1.toNat) (a2 := a.l2.toNat)
      (a3 := a.l3.toNat) (pow2_mul_pow2_sqr 64 64 128 rfl) (pow2_mul_pow2_sqr 64 128 192 rfl)
      (pow2_mul_pow2_sqr 64 192 256 rfl) (pow2_mul_pow2_sqr 128 128 256 rfl)
      (pow2_mul_pow2_sqr 128 192 320 rfl) (pow2_mul_pow2_sqr 192 192 384 rfl)).symm
  have hB : a.toNat * a.toNat < 2 ^ 64 * 2 ^ 448 := by
    have ha := toNat_lt a
    have h512 : a.toNat * a.toNat < 2 ^ 256 * 2 ^ 256 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a.toNat (Nat.le_of_lt ha))
        (Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos 256))
    have hp : (2 ^ 256 : Nat) * 2 ^ 256 = 2 ^ 64 * 2 ^ 448 := by
      rw [pow2_mul_pow2_sqr 256 256 512 rfl, ← pow2_mul_pow2_sqr 64 448 512 rfl]
    exact hp ▸ h512
  exact toNat_sqr_core a
    (a.l0.toNat * a.l0.toNat + a.l1.toNat * a.l1.toNat * 2 ^ 128 +
      a.l2.toNat * a.l2.toNat * 2 ^ 256 + a.l3.toNat * a.l3.toNat * 2 ^ 384)
    (2 ^ 384) (2 ^ 64 * 2 ^ 448)
    (sqrOffDiag a) (sqrDouble (sqrOffDiag a)) (sqrAddDiag a)
    (sqrDouble_toNat (sqrOffDiag a)) (sqrAddDiag_toNat a) hsq hB

end U256

theorem montSqr256_spec (a m : U256) (n0 : UInt64)
    (ha : a.toNat < m.toNat)
    (hn0 : (m.l0.toNat * n0.toNat + 1) % 2 ^ 64 = 0) :
    (montSqr256 a m n0).toNat * 2 ^ 256 % m.toNat = a.toNat * a.toNat % m.toNat ∧
    (montSqr256 a m n0).toNat < m.toNat := by
  have hlt : (U256.sqr a).toNat < m.toNat * 2 ^ 256 := by
    rw [U256.toNat_sqr]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a.toNat (Nat.le_of_lt (U256.toNat_lt a)))
      (Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos 256))
  simpa [montSqr256, U256.toNat_sqr] using montReduce256_spec (U256.sqr a) m n0 hlt hn0

end IxMP.Fixed
