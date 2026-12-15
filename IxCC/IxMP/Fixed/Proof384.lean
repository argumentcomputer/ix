import IxMP.Fixed.Proof

/-!
# Constant-time 384-bit Montgomery multiplication proofs (`IxMP.Fixed.Proof384`)

Functional refinement proofs for constant-time 384-bit CIOS Montgomery multiplication
(`montMul384_spec`) and full Montgomery round-trip (`montRoundTrip384_spec`) supporting
BLS12-381 `𝔽_p` and NIST P-384.
-/

set_option autoImplicit false

namespace IxMP.Fixed

/-! ## Local symbolic multi-limb helpers -/

private theorem pow2_mul_pow2_384 (a b c : Nat) (h : a + b = c) :
    (2 ^ a : Nat) * 2 ^ b = 2 ^ c := by
  subst h; exact (Nat.pow_add 2 a b).symm

private theorem mul_shift_eq_384 (a b c : Nat) {x : Nat} (h : a + b = c) :
    x * 2 ^ a * 2 ^ b = x * 2 ^ c := by
  rw [Nat.mul_assoc, pow2_mul_pow2_384 a b c h]

private theorem telescope2_384 {a b c d e f : Nat}
    (h1 : a + b = c) (h2 : d + e = b + f) :
    a + d + e = c + f := by omega

private theorem telescope_right_384 {a b c d e : Nat}
    (h1 : a + b = c) (h2 : d = b + e) :
    a + d = c + e := by omega

private theorem add_chain_step_384 (k k' : Nat) {S X Y cin c c' s x y : Nat} (hk : k + 64 = k')
    (hacc : S + c * 2 ^ k = X + Y + cin)
    (hstep : s + c' * 2 ^ 64 = x + y + c) :
    (S + s * 2 ^ k) + c' * 2 ^ k' = (X + x * 2 ^ k) + (Y + y * 2 ^ k) + cin := by
  subst hk
  have h1 : s * 2 ^ k + c' * 2 ^ (k + 64) = x * 2 ^ k + y * 2 ^ k + c * 2 ^ k := by
    have h := congrArg (· * 2 ^ k) hstep
    simp only [Nat.add_mul] at h
    rw [Nat.mul_assoc c' (2 ^ 64) (2 ^ k), Nat.mul_comm (2 ^ 64) (2 ^ k), ← Nat.pow_add] at h
    exact h
  have h2 := telescope2_384 hacc (by rw [h1]; ac_rfl :
      s * 2 ^ k + c' * 2 ^ (k + 64) = c * 2 ^ k + (x * 2 ^ k + y * 2 ^ k))
  rw [h2]; ac_rfl

private theorem mul_expand6_384 (x y0 y1 y2 y3 y4 y5 : Nat) :
    x * (y0 + y1 * 2 ^ 64 + y2 * 2 ^ 128 + y3 * 2 ^ 192 + y4 * 2 ^ 256 + y5 * 2 ^ 320) =
      x * y0 + x * y1 * 2 ^ 64 + x * y2 * 2 ^ 128 + x * y3 * 2 ^ 192 +
      x * y4 * 2 ^ 256 + x * y5 * 2 ^ 320 := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      ← Nat.mul_assoc x y1, ← Nat.mul_assoc x y2, ← Nat.mul_assoc x y3,
      ← Nat.mul_assoc x y4, ← Nat.mul_assoc x y5]

private theorem expand6_mul_384 (x0 x1 x2 x3 x4 x5 y : Nat) :
    (x0 + x1 * 2 ^ 64 + x2 * 2 ^ 128 + x3 * 2 ^ 192 + x4 * 2 ^ 256 + x5 * 2 ^ 320) * y =
      x0 * y + x1 * y * 2 ^ 64 + x2 * y * 2 ^ 128 + x3 * y * 2 ^ 192 +
      x4 * y * 2 ^ 256 + x5 * y * 2 ^ 320 := by
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
      Nat.mul_right_comm x1 _ y, Nat.mul_right_comm x2 _ y,
      Nat.mul_right_comm x3 _ y, Nat.mul_right_comm x4 _ y,
      Nat.mul_right_comm x5 _ y]

private theorem u64_eq_zero_or_one_384 {x : UInt64} (h : x.toNat ≤ 1) : x = 0 ∨ x = 1 := by
  by_cases h0 : x.toNat = 0
  · left; exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; exact h0)
  · right; exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_one]; omega)

private theorem condSubMask_eq_384 (carry borrow : UInt64)
    (hc : carry.toNat ≤ 1) (hb : borrow.toNat ≤ 1) :
    (0 - borrow) &&& (carry - 1) = ctMask (decide (carry.toNat = 0 ∧ borrow.toNat = 1)) := by
  rcases u64_eq_zero_or_one_384 hc with rfl | rfl <;>
  rcases u64_eq_zero_or_one_384 hb with rfl | rfl <;> decide

private theorem ite_eq_left_384 {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) :
    (if p then a else b) = a := by
  split <;> first | rfl | contradiction

private theorem ite_eq_right_384 {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  split <;> first | rfl | contradiction

private theorem drop_zero_mul_mid {L X Y c p : Nat} (h : L = X + (Y + 0 * p) + c) :
    L = X + Y + c := by
  rw [Nat.zero_mul, Nat.add_zero] at h; exact h

private theorem u384_toNat_one_gen {x z p1 p2 p3 p4 p5 : Nat}
    (hx : x = 1) (hz : z = 0) :
    x + z * p1 + z * p2 + z * p3 + z * p4 + z * p5 = 1 := by
  subst hx; subst hz; simp only [Nat.zero_mul, Nat.add_zero]

private theorem u384_toNat_zero_add_gen {z p1 p2 p3 p4 p5 p6 : Nat} (hz : z = 0) :
    (z + z * p1 + z * p2 + z * p3 + z * p4 + z * p5) + z * p6 = 0 := by
  subst hz; simp only [Nat.zero_mul, Nat.add_zero]

private theorem carry_le_one_of_lt_two_mul {u c m P : Nat}
    (h : u + c * P < 2 * m) (hm : m < P) : c ≤ 1 := by
  have hlt2 : c * P < 2 * P :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _)
      (Nat.lt_trans h (Nat.mul_lt_mul_of_pos_left hm (by decide)))
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hlt2)

private theorem lift_adc_p {s6 s7 t6 c P : Nat} (h : s6 + s7 * 2 ^ 64 = t6 + c) :
    s6 * P + s7 * P * 2 ^ 64 = c * P + t6 * P := by
  have h1 := congrArg (· * P) h
  simp only [Nat.add_mul] at h1
  rw [Nat.mul_right_comm s7 (2 ^ 64) P, Nat.add_comm (t6 * P)] at h1
  exact h1

private theorem u384_one_toNat : U384.one.toNat = 1 := by
  unfold U384.one U384.toNat; dsimp only
  exact u384_toNat_one_gen UInt64.toNat_one UInt64.toNat_zero

private theorem borrow_eq_lt_384 {a b d br K : Nat}
    (hd : d < K) (_ha : a < K) (hbr : br ≤ 1) (hsub : d + b = a + br * K) :
    br = if a < b then 1 else 0 := by
  cases br with
  | zero =>
    rw [Nat.zero_mul, Nat.add_zero] at hsub
    rw [ite_eq_right_384 (by omega)]
  | succ k =>
    have hk : k = 0 := by omega
    subst hk
    rw [Nat.one_mul] at hsub
    rw [ite_eq_left_384 (by omega)]

private theorem condSub_nat_384 {u m d hi br K : Nat}
    (hu : u < K) (hd : d < K) (hm : m < K) (hhi : hi ≤ 1) (hbr : br ≤ 1)
    (hbound : u + hi * K < 2 * m) (hsub : d + m = u + br * K) :
    ((hi = 0 ∧ br = 1) ↔ u + hi * K < m) ∧
    (u + hi * K < m → u = (u + hi * K) % m ∧ u < m) ∧
    (¬ u + hi * K < m → d = (u + hi * K) % m ∧ d < m) := by
  have hlt_iff : (hi = 0 ∧ br = 1) ↔ u + hi * K < m := by
    cases hi with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero]
      have hbr_eq := borrow_eq_lt_384 hd hu hbr hsub
      by_cases h : u < m
      · rw [ite_eq_left_384 h] at hbr_eq; exact ⟨fun _ => h, fun _ => ⟨rfl, hbr_eq⟩⟩
      · rw [ite_eq_right_384 h] at hbr_eq; exact ⟨fun h1 => by omega, fun h1 => absurd h1 h⟩
    | succ k =>
      have hk : k = 0 := by omega
      subst hk; rw [Nat.one_mul]
      exact ⟨fun h1 => by omega, fun h1 => by omega⟩
  refine ⟨hlt_iff, ?_, ?_⟩
  · intro hlt
    have ⟨h0, _⟩ := hlt_iff.mpr hlt
    rw [h0, Nat.zero_mul, Nat.add_zero] at hlt ⊢
    exact ⟨(Nat.mod_eq_of_lt hlt).symm, hlt⟩
  · intro hge
    have hmod : (u + hi * K) % m = u + hi * K - m := by
      have h1 : u + hi * K = (u + hi * K - m) + m := by omega
      calc (u + hi * K) % m
          = ((u + hi * K - m) + m) % m := congrArg (· % m) h1
        _ = (u + hi * K - m) % m := Nat.add_mod_right _ _
        _ = u + hi * K - m := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    cases hi with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero] at hge hbound ⊢
      have hbr_eq := borrow_eq_lt_384 hd hu hbr hsub
      rw [ite_eq_right_384 (by omega)] at hbr_eq
      rw [hbr_eq, Nat.zero_mul, Nat.add_zero] at hsub
      omega
    | succ k =>
      have hk : k = 0 := by omega
      subst hk; rw [Nat.one_mul] at hge hbound ⊢
      have hbr_eq := borrow_eq_lt_384 hd hu hbr hsub
      rw [ite_eq_left_384 (by omega)] at hbr_eq
      rw [hbr_eq, Nat.one_mul] at hsub
      omega

private theorem mod_lt_of_eq_384 {r n m : Nat} (h : r = n % m) (hm : 0 < m) : r < m :=
  h ▸ Nat.mod_lt n hm

private theorem mul_mod_pow2_split_384 {a r2 m p q : Nat}
    (hr2 : r2 = q % m) (hp : p * p = q) :
    a * r2 % m = a * p * p % m := by
  rw [hr2, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← hp, Nat.mul_assoc]

private theorem cancel_two_mod_384 {x y m : Nat} (hodd : m % 2 = 1)
    (h : (x * 2) % m = (y * 2) % m) : x % m = y % m := by
  let rx := x % m
  let ry := y % m
  have hrx : rx < m := Nat.mod_lt x (by omega)
  have hry : ry < m := Nat.mod_lt y (by omega)
  have h2 : (rx * 2) % m = (ry * 2) % m := by
    calc (rx * 2) % m
        = ((x % m) % m * (2 % m)) % m := Nat.mul_mod _ _ _
      _ = (x % m * (2 % m)) % m := by rw [Nat.mod_mod]
      _ = (x * 2) % m := (Nat.mul_mod x 2 m).symm
      _ = (y * 2) % m := h
      _ = (y % m * (2 % m)) % m := Nat.mul_mod y 2 m
      _ = ((y % m) % m * (2 % m)) % m := by rw [Nat.mod_mod]
      _ = (ry * 2) % m := (Nat.mul_mod _ _ _).symm
  by_cases h1 : rx * 2 < m <;> by_cases h2' : ry * 2 < m
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2'] at h2; omega
  · have hm2 : (ry * 2) % m = ry * 2 - m := by
      have : ry * 2 = (ry * 2 - m) + m := by omega
      calc (ry * 2) % m = ((ry * 2 - m) + m) % m := congrArg (· % m) this
        _ = (ry * 2 - m) % m := Nat.add_mod_right _ _
        _ = ry * 2 - m := Nat.mod_eq_of_lt (by omega)
    rw [Nat.mod_eq_of_lt h1, hm2] at h2; omega
  · have hm1 : (rx * 2) % m = rx * 2 - m := by
      have : rx * 2 = (rx * 2 - m) + m := by omega
      calc (rx * 2) % m = ((rx * 2 - m) + m) % m := congrArg (· % m) this
        _ = (rx * 2 - m) % m := Nat.add_mod_right _ _
        _ = rx * 2 - m := Nat.mod_eq_of_lt (by omega)
    rw [hm1, Nat.mod_eq_of_lt h2'] at h2; omega
  · have hm1 : (rx * 2) % m = rx * 2 - m := by
      have : rx * 2 = (rx * 2 - m) + m := by omega
      calc (rx * 2) % m = ((rx * 2 - m) + m) % m := congrArg (· % m) this
        _ = (rx * 2 - m) % m := Nat.add_mod_right _ _
        _ = rx * 2 - m := Nat.mod_eq_of_lt (by omega)
    have hm2 : (ry * 2) % m = ry * 2 - m := by
      have : ry * 2 = (ry * 2 - m) + m := by omega
      calc (ry * 2) % m = ((ry * 2 - m) + m) % m := congrArg (· % m) this
        _ = (ry * 2 - m) % m := Nat.add_mod_right _ _
        _ = ry * 2 - m := Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2] at h2; omega

private theorem cancel_pow2_mod_384 {x y m : Nat} (k : Nat) (hodd : m % 2 = 1)
    (h : (x * 2 ^ k) % m = (y * 2 ^ k) % m) : x % m = y % m := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    apply cancel_two_mod_384 hodd
    simpa [Nat.pow_succ, Nat.mul_assoc] using h

/-! ## Constant-time 384-bit Montgomery multiplication proofs -/

private theorem mulRow6_core
    (mac : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 × UInt64)
    (hmac : ∀ acc x y cin,
      (mac acc x y cin).1.toNat + (mac acc x y cin).2.toNat * 2 ^ 64 =
        acc.toNat + x.toNat * y.toNat + cin.toNat)
    (acc0 acc1 acc2 acc3 acc4 acc5 ai : UInt64) (b : U384) :
    let (r0, r1, r2, r3, r4, r5, r6) :=
      let (r0, c0) := mac acc0 ai b.l0 0
      let (r1, c1) := mac acc1 ai b.l1 c0
      let (r2, c2) := mac acc2 ai b.l2 c1
      let (r3, c3) := mac acc3 ai b.l3 c2
      let (r4, c4) := mac acc4 ai b.l4 c3
      let (r5, r6) := mac acc5 ai b.l5 c4
      (r0, r1, r2, r3, r4, r5, r6)
    r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128 + r3.toNat * 2 ^ 192 +
      r4.toNat * 2 ^ 256 + r5.toNat * 2 ^ 320 + r6.toNat * 2 ^ 384 =
      acc0.toNat + acc1.toNat * 2 ^ 64 + acc2.toNat * 2 ^ 128 + acc3.toNat * 2 ^ 192 +
      acc4.toNat * 2 ^ 256 + acc5.toNat * 2 ^ 320 + ai.toNat * b.toNat := by
  have m0 := hmac acc0 ai b.l0 0
  rcases hq0 : mac acc0 ai b.l0 0 with ⟨r0, c0⟩
  rw [hq0] at m0; dsimp only at m0 ⊢
  have m1 := hmac acc1 ai b.l1 c0
  rcases hq1 : mac acc1 ai b.l1 c0 with ⟨r1, c1⟩
  rw [hq1] at m1; dsimp only at m1 ⊢
  have m2 := hmac acc2 ai b.l2 c1
  rcases hq2 : mac acc2 ai b.l2 c1 with ⟨r2, c2⟩
  rw [hq2] at m2; dsimp only at m2 ⊢
  have m3 := hmac acc3 ai b.l3 c2
  rcases hq3 : mac acc3 ai b.l3 c2 with ⟨r3, c3⟩
  rw [hq3] at m3; dsimp only at m3 ⊢
  have m4 := hmac acc4 ai b.l4 c3
  rcases hq4 : mac acc4 ai b.l4 c3 with ⟨r4, c4⟩
  rw [hq4] at m4; dsimp only at m4 ⊢
  have m5 := hmac acc5 ai b.l5 c4
  rcases hq5 : mac acc5 ai b.l5 c4 with ⟨r5, r6⟩
  rw [hq5] at m5; dsimp only at m5 ⊢
  simp only [UInt64.toNat_zero] at m0
  have s1 := add_chain_step_384 64 128 rfl m0 m1
  have s2 := add_chain_step_384 128 192 rfl s1 m2
  have s3 := add_chain_step_384 192 256 rfl s2 m3
  have s4 := add_chain_step_384 256 320 rfl s3 m4
  have s5 := add_chain_step_384 320 384 rfl s4 m5
  unfold U384.toNat
  rw [mul_expand6_384 ai.toNat b.l0.toNat b.l1.toNat b.l2.toNat b.l3.toNat b.l4.toNat b.l5.toNat]
  rw [Nat.add_zero] at s5
  exact s5

private theorem mulRow6_spec_384 (acc0 acc1 acc2 acc3 acc4 acc5 ai : UInt64) (b : U384) :
    let (r0, r1, r2, r3, r4, r5, r6) := mulRow6 acc0 acc1 acc2 acc3 acc4 acc5 ai b
    r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128 + r3.toNat * 2 ^ 192 +
      r4.toNat * 2 ^ 256 + r5.toNat * 2 ^ 320 + r6.toNat * 2 ^ 384 =
      acc0.toNat + acc1.toNat * 2 ^ 64 + acc2.toNat * 2 ^ 128 + acc3.toNat * 2 ^ 192 +
      acc4.toNat * 2 ^ 256 + acc5.toNat * 2 ^ 320 + ai.toNat * b.toNat := by
  unfold mulRow6
  exact mulRow6_core macU64 macU64_spec acc0 acc1 acc2 acc3 acc4 acc5 ai b

private theorem combine6_steps {T0 T1 T2 T3 T4 T5 T6 P0 P1 P2 P3 P4 P5 : Nat}
    (h0 : T1 * 2 ^ 64 = T0 + P0)
    (h1 : T2 * 2 ^ 64 = T1 + P1)
    (h2 : T3 * 2 ^ 64 = T2 + P2)
    (h3 : T4 * 2 ^ 64 = T3 + P3)
    (h4 : T5 * 2 ^ 64 = T4 + P4)
    (h5 : T6 * 2 ^ 64 = T5 + P5) :
    T6 * 2 ^ 384 =
      T0 + P0 + P1 * 2 ^ 64 + P2 * 2 ^ 128 + P3 * 2 ^ 192 +
      P4 * 2 ^ 256 + P5 * 2 ^ 320 := by
  have e1 : T2 * 2 ^ 128 = T1 * 2 ^ 64 + P1 * 2 ^ 64 := by
    have := congrArg (· * 2 ^ 64) h1
    rw [Nat.add_mul, mul_shift_eq_384 64 64 128 rfl] at this; exact this
  have e2 : T3 * 2 ^ 192 = T2 * 2 ^ 128 + P2 * 2 ^ 128 := by
    have := congrArg (· * 2 ^ 128) h2
    rw [Nat.add_mul, mul_shift_eq_384 64 128 192 rfl] at this; exact this
  have e3 : T4 * 2 ^ 256 = T3 * 2 ^ 192 + P3 * 2 ^ 192 := by
    have := congrArg (· * 2 ^ 192) h3
    rw [Nat.add_mul, mul_shift_eq_384 64 192 256 rfl] at this; exact this
  have e4 : T5 * 2 ^ 320 = T4 * 2 ^ 256 + P4 * 2 ^ 256 := by
    have := congrArg (· * 2 ^ 256) h4
    rw [Nat.add_mul, mul_shift_eq_384 64 256 320 rfl] at this; exact this
  have e5 : T6 * 2 ^ 384 = T5 * 2 ^ 320 + P5 * 2 ^ 320 := by
    have := congrArg (· * 2 ^ 320) h5
    rw [Nat.add_mul, mul_shift_eq_384 64 320 384 rfl] at this; exact this
  rw [e5, e4, e3, e2, e1, h0]

private theorem red384_rearr (w0 w1 w2 w3 w4 w5 w6 q0 q1 q2 q3 q4 q5 : Nat) :
    (w1 + w2 + w3 + w4 + w5 + w6) + (q1 + q2 + q3 + q4 + q5) + (w0 + q0) =
      (w0 + w1 + w2 + w3 + w4 + w5 + w6) + (q0 + q1 + q2 + q3 + q4 + q5) := by omega

private theorem cios_sum_bound {T ai b q m : Nat}
    (ht : T < 2 * m) (hb : b < m) (hai : ai < 2 ^ 64) (hq : q < 2 ^ 64) :
    T + ai * b + q * m < 2 * m * 2 ^ 64 := by
  have hmPos : 1 ≤ m := by omega
  have hmul1 : ai * b ≤ (2 ^ 64 - 1) * (m - 1) :=
    Nat.mul_le_mul (Nat.le_sub_one_of_lt hai) (Nat.le_sub_one_of_lt hb)
  have hmul2 : q * m ≤ (2 ^ 64 - 1) * m :=
    Nat.mul_le_mul_right m (Nat.le_sub_one_of_lt hq)
  have h1 : (2 ^ 64 - 1) * (m - 1) + (2 ^ 64 - 1) * m ≤ (2 ^ 64 - 1) * (2 * m - 1) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have h2 : (2 * m - 1) + (2 ^ 64 - 1) * (2 * m - 1) = 2 ^ 64 * (2 * m - 1) := by
    have hB : 1 + (2 ^ 64 - 1) = 2 ^ 64 := by decide
    calc (2 * m - 1) + (2 ^ 64 - 1) * (2 * m - 1)
        = 1 * (2 * m - 1) + (2 ^ 64 - 1) * (2 * m - 1) := by rw [Nat.one_mul]
      _ = (1 + (2 ^ 64 - 1)) * (2 * m - 1) := by rw [Nat.add_mul]
      _ = 2 ^ 64 * (2 * m - 1) := by rw [hB]
  have h3 : 2 ^ 64 * (2 * m - 1) < 2 * m * 2 ^ 64 := by
    rw [Nat.mul_comm (2 * m) (2 ^ 64)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos 64)
  have hsum1 : T + (ai * b + q * m) ≤ (2 * m - 1) + (2 ^ 64 - 1) * (2 * m - 1) :=
    Nat.add_le_add (Nat.le_sub_one_of_lt ht) (Nat.le_trans (Nat.add_le_add hmul1 hmul2) h1)
  rw [Nat.add_assoc]
  exact Nat.lt_of_le_of_lt (by rw [h2] at hsum1; exact hsum1) h3

private theorem cios_comb_rearr (S s6 s7 T ab t6 : Nat)
    (h : S + (s6 + s7) = T + ab + t6) : S + s6 + s7 = (T + t6) + ab := by omega

private theorem cios_dist_rearr (U s7 c2 : Nat) : U + (s7 + c2) = (U + c2) + s7 := by omega

private theorem mul384_rearr (a0 a1 a2 a3 a4 a5 q0 q1 q2 q3 q4 q5 : Nat) :
    a0 + q0 + (a1 + q1) + (a2 + q2) + (a3 + q3) + (a4 + q4) + (a5 + q5) =
      (a0 + a1 + a2 + a3 + a4 + a5) + (q0 + q1 + q2 + q3 + q4 + q5) := by omega

private theorem montRedStep384_core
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
  rcases hq0 : mac w.l0 q m.l0 0 with ⟨l0, c0⟩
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
  simp only [UInt64.toNat_zero, Nat.add_zero] at m0
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz, Nat.add_zero] at a6
  have hlo0_mod : (w.l0.toNat + q.toNat * m.l0.toNat) % 2 ^ 64 = 0 := by
    have hqNat : q.toNat = (w.l0.toNat * n0.toNat) % 2 ^ 64 := by
      rw [hq]; exact UInt64.toNat_mul w.l0 n0
    rw [hqNat, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have hfact : w.l0.toNat + w.l0.toNat * n0.toNat * m.l0.toNat =
        w.l0.toNat * (m.l0.toNat * n0.toNat + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm n0.toNat m.l0.toNat, Nat.add_comm]
    rw [hfact, Nat.mul_mod, hn0, Nat.mul_zero, Nat.zero_mod]
  have hlo0 : l0.toNat = 0 := by
    have hlt := UInt64.toNat_lt l0
    have h1 : l0.toNat % 2 ^ 64 = 0 := by
      have hsum0 : (l0.toNat + c0.toNat * 2 ^ 64) % 2 ^ 64 = 0 := by
        rw [show l0.toNat + c0.toNat * 2 ^ 64 = w.l0.toNat + q.toNat * m.l0.toNat from m0]
        exact hlo0_mod
      rw [Nat.add_mul_mod_self_right] at hsum0
      exact hsum0
    rw [Nat.mod_eq_of_lt hlt] at h1
    exact h1
  rw [hlo0, Nat.zero_add] at m0
  have s1 := add_chain_step_384 64 128 rfl m1 m2
  have s2 := add_chain_step_384 128 192 rfl s1 m3
  have s3 := add_chain_step_384 192 256 rfl s2 m4
  have s4 := add_chain_step_384 256 320 rfl s3 m5
  have a6' : r5.toNat + cout.toNat * 2 ^ 64 = w6.toNat + 0 + c5.toNat := by
    rw [Nat.add_zero]; exact a6.1
  have s5 := add_chain_step_384 320 384 rfl s4 a6'
  have s5mul : (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128 +
      r3.toNat * 2 ^ 192 + r4.toNat * 2 ^ 256 + r5.toNat * 2 ^ 320 +
      cout.toNat * 2 ^ 384) * 2 ^ 64 =
      ((w.l1.toNat + w.l2.toNat * 2 ^ 64 + w.l3.toNat * 2 ^ 128 + w.l4.toNat * 2 ^ 192 +
        w.l5.toNat * 2 ^ 256 + w6.toNat * 2 ^ 320) +
       (q.toNat * m.l1.toNat + q.toNat * m.l2.toNat * 2 ^ 64 + q.toNat * m.l3.toNat * 2 ^ 128 +
        q.toNat * m.l4.toNat * 2 ^ 192 + q.toNat * m.l5.toNat * 2 ^ 256) +
       c0.toNat) * 2 ^ 64 :=
    congrArg (· * 2 ^ 64) (drop_zero_mul_mid s5)
  have hm0' : c0.toNat * 2 ^ 64 = w.l0.toNat + q.toNat * m.l0.toNat := m0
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
    rw [Nat.add_mul, Nat.add_mul, hm0']
  rw [hrhs] at s5mul
  have hwExp : (w.l1.toNat + w.l2.toNat * 2 ^ 64 + w.l3.toNat * 2 ^ 128 + w.l4.toNat * 2 ^ 192 +
      w.l5.toNat * 2 ^ 256 + w6.toNat * 2 ^ 320) * 2 ^ 64 =
      w.l1.toNat * 2 ^ 64 + w.l2.toNat * 2 ^ 128 + w.l3.toNat * 2 ^ 192 + w.l4.toNat * 2 ^ 256 +
      w.l5.toNat * 2 ^ 320 + w6.toNat * 2 ^ 384 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
        mul_shift_eq_384 64 64 128 rfl, mul_shift_eq_384 128 64 192 rfl,
        mul_shift_eq_384 192 64 256 rfl, mul_shift_eq_384 256 64 320 rfl,
        mul_shift_eq_384 320 64 384 rfl]
  have hqExp : (q.toNat * m.l1.toNat + q.toNat * m.l2.toNat * 2 ^ 64 +
      q.toNat * m.l3.toNat * 2 ^ 128 + q.toNat * m.l4.toNat * 2 ^ 192 +
      q.toNat * m.l5.toNat * 2 ^ 256) * 2 ^ 64 =
      q.toNat * m.l1.toNat * 2 ^ 64 + q.toNat * m.l2.toNat * 2 ^ 128 +
      q.toNat * m.l3.toNat * 2 ^ 192 + q.toNat * m.l4.toNat * 2 ^ 256 +
      q.toNat * m.l5.toNat * 2 ^ 320 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
        mul_shift_eq_384 64 64 128 rfl, mul_shift_eq_384 128 64 192 rfl,
        mul_shift_eq_384 192 64 256 rfl, mul_shift_eq_384 256 64 320 rfl]
  rw [hwExp, hqExp] at s5mul
  unfold U384.toNat; dsimp only
  rw [← hq]
  rw [mul_expand6_384 q.toNat m.l0.toNat m.l1.toNat m.l2.toNat m.l3.toNat m.l4.toNat m.l5.toNat]
  refine ⟨?_, a6.2⟩
  rw [s5mul]
  exact red384_rearr _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem montRedStep384_spec (w : U384) (w6 : UInt64) (m : U384) (n0 : UInt64)
    (hn0 : (m.l0.toNat * n0.toNat + 1) % 2 ^ 64 = 0) :
    let (r, cout) := montRedStep384 w w6 m n0
    (r.toNat + cout.toNat * 2 ^ 384) * 2 ^ 64 =
      (w.toNat + w6.toNat * 2 ^ 384) + (w.l0 * n0).toNat * m.toNat ∧
    cout.toNat ≤ 1 := by
  unfold montRedStep384
  exact montRedStep384_core macU64 macU64_spec adcU64 adcU64_spec w w6 m n0 (w.l0 * n0) rfl hn0

private theorem ctCondSub384_spec (u : U384) (hi : UInt64) (m : U384)
    (hhi : hi.toNat ≤ 1) (hbound : u.toNat + hi.toNat * 2 ^ 384 < 2 * m.toNat) :
    (ctCondSub384 u hi m).toNat = (u.toNat + hi.toNat * 2 ^ 384) % m.toNat ∧
    (ctCondSub384 u hi m).toNat < m.toNat := by
  unfold ctCondSub384; dsimp only
  have ⟨hsub, hbr⟩ := U384.toNat_subWithBorrow u m 0
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz, Nat.add_zero] at hsub
  have ⟨hiff, hlt_eq, hge_eq⟩ := condSub_nat_384 (U384.toNat_lt u) (U384.toNat_lt _)
    (U384.toNat_lt m) hhi hbr hbound hsub
  rw [condSubMask_eq_384 _ _ hhi hbr]
  by_cases h : u.toNat + hi.toNat * 2 ^ 384 < m.toNat
  · rw [decide_eq_true (hiff.mpr h), U384.ctSelect_true]; exact hlt_eq h
  · rw [decide_eq_false (fun h1 => h (hiff.mp h1)), U384.ctSelect_false]; exact hge_eq h

private theorem montCiosStep384_core
    (row : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
    (adc : UInt64 → UInt64 → UInt64 → UInt64 × UInt64)
    (red : U384 → UInt64 → U384 × UInt64)
    (acc : U384 × UInt64) (ai : UInt64) (b m : U384) (n0 : UInt64)
    (hrow : let (s0, s1, s2, s3, s4, s5, c) := row
      s0.toNat + s1.toNat * 2 ^ 64 + s2.toNat * 2 ^ 128 + s3.toNat * 2 ^ 192 +
        s4.toNat * 2 ^ 256 + s5.toNat * 2 ^ 320 + c.toNat * 2 ^ 384 =
        acc.1.l0.toNat + acc.1.l1.toNat * 2 ^ 64 + acc.1.l2.toNat * 2 ^ 128 +
        acc.1.l3.toNat * 2 ^ 192 + acc.1.l4.toNat * 2 ^ 256 + acc.1.l5.toNat * 2 ^ 320 +
        ai.toNat * b.toNat)
    (hadc : ∀ x y cin,
      (adc x y cin).1.toNat + (adc x y cin).2.toNat * 2 ^ 64 =
        x.toNat + y.toNat + (cin &&& 1).toNat ∧ (adc x y cin).2.toNat ≤ 1)
    (hred : ∀ w w6,
      let (u, cout) := red w w6
      (u.toNat + cout.toNat * 2 ^ 384) * 2 ^ 64 =
        (w.toNat + w6.toNat * 2 ^ 384) + (w.l0 * n0).toNat * m.toNat ∧
      cout.toNat ≤ 1)
    (ht : acc.1.toNat + acc.2.toNat * 2 ^ 384 < 2 * m.toNat)
    (hb : b.toNat < m.toNat) :
    let (u, hi) :=
      let (s0, s1, s2, s3, s4, s5, c) := row
      let (s6, s7) := adc acc.2 c 0
      let (u, c2) := red ⟨s0, s1, s2, s3, s4, s5⟩ s6
      (u, s7 + c2)
    ∃ q : Nat,
      (u.toNat + hi.toNat * 2 ^ 384) * 2 ^ 64 =
        (acc.1.toNat + acc.2.toNat * 2 ^ 384) + ai.toNat * b.toNat + q * m.toNat ∧
      u.toNat + hi.toNat * 2 ^ 384 < 2 * m.toNat ∧
      hi.toNat ≤ 1 := by
  rcases row with ⟨s0, s1, s2, s3, s4, s5, c⟩
  dsimp only at hrow ⊢
  have hadc0 := hadc acc.2 c 0
  rcases hqa : adc acc.2 c 0 with ⟨s6, s7⟩
  rw [hqa] at hadc0; dsimp only at hadc0 ⊢
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz, Nat.add_zero] at hadc0
  have hred0 := hred ⟨s0, s1, s2, s3, s4, s5⟩ s6
  rcases hqm : red ⟨s0, s1, s2, s3, s4, s5⟩ s6 with ⟨u, c2⟩
  rw [hqm] at hred0; dsimp only at hred0 ⊢
  refine ⟨(s0 * n0).toNat, ?_⟩
  have hs7c2 : (s7 + c2).toNat = s7.toNat + c2.toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add hadc0.2 hred0.2) (by decide))
  have hsumBound := cios_sum_bound ht hb (UInt64.toNat_lt ai) (UInt64.toNat_lt (s0 * n0))
  rw [hs7c2]
  have hadc384 : s6.toNat * 2 ^ 384 + s7.toNat * 2 ^ 384 * 2 ^ 64 =
      c.toNat * 2 ^ 384 + acc.2.toNat * 2 ^ 384 :=
    lift_adc_p hadc0.1
  have hcomb0 :
      (U384.mk s0 s1 s2 s3 s4 s5).toNat + s6.toNat * 2 ^ 384 + s7.toNat * 2 ^ 384 * 2 ^ 64 =
      (acc.1.toNat + acc.2.toNat * 2 ^ 384) + ai.toNat * b.toNat :=
    cios_comb_rearr _ _ _ _ _ _ (telescope_right_384 hrow hadc384)
  have hdist : (u.toNat + (s7.toNat + c2.toNat) * 2 ^ 384) * 2 ^ 64 =
      (u.toNat + c2.toNat * 2 ^ 384) * 2 ^ 64 + s7.toNat * 2 ^ 384 * 2 ^ 64 := by
    rw [Nat.add_mul s7.toNat c2.toNat _, cios_dist_rearr, Nat.add_mul]
  have heq :
      (u.toNat + (s7.toNat + c2.toNat) * 2 ^ 384) * 2 ^ 64 =
      (acc.1.toNat + acc.2.toNat * 2 ^ 384) + ai.toNat * b.toNat + (s0 * n0).toNat * m.toNat := by
    rw [hdist, hred0.1, Nat.add_right_comm _ ((s0 * n0).toNat * m.toNat), hcomb0]
  have hlt2m : u.toNat + (s7.toNat + c2.toNat) * 2 ^ 384 < 2 * m.toNat :=
    Nat.lt_of_mul_lt_mul_right (by rw [heq]; exact hsumBound)
  have hu6Le : s7.toNat + c2.toNat ≤ 1 :=
    carry_le_one_of_lt_two_mul hlt2m (U384.toNat_lt m)
  exact ⟨heq, hlt2m, hu6Le⟩

private theorem montCiosStep384_spec (acc : U384 × UInt64) (ai : UInt64) (b m : U384)
    (n0 : UInt64)
    (ht : acc.1.toNat + acc.2.toNat * 2 ^ 384 < 2 * m.toNat)
    (hb : b.toNat < m.toNat)
    (hn0 : (m.l0.toNat * n0.toNat + 1) % 2 ^ 64 = 0) :
    let (u, hi) := montCiosStep384 acc ai b m n0
    ∃ q : Nat,
      (u.toNat + hi.toNat * 2 ^ 384) * 2 ^ 64 =
        (acc.1.toNat + acc.2.toNat * 2 ^ 384) + ai.toNat * b.toNat + q * m.toNat ∧
      u.toNat + hi.toNat * 2 ^ 384 < 2 * m.toNat ∧
      hi.toNat ≤ 1 := by
  unfold montCiosStep384
  exact montCiosStep384_core
    (mulRow6 acc.1.l0 acc.1.l1 acc.1.l2 acc.1.l3 acc.1.l4 acc.1.l5 ai b)
    adcU64 (fun w w6 => montRedStep384 w w6 m n0) acc ai b m n0
    (mulRow6_spec_384 acc.1.l0 acc.1.l1 acc.1.l2 acc.1.l3 acc.1.l4 acc.1.l5 ai b)
    adcU64_spec (fun w w6 => montRedStep384_spec w w6 m n0 hn0) ht hb

private theorem mod_mul_eq_of_comb {x y P ab q m : Nat}
    (hx : x = y % m) (hcomb : y * P = ab + q * m) :
    x * P % m = ab % m := by
  rw [hx, Nat.mod_mul_mod, hcomb, Nat.add_mul_mod_self_right]

private theorem montMul384_core (a b m : U384)
    (step : U384 × UInt64 → UInt64 → U384 × UInt64)
    (hstep : ∀ acc ai, acc.1.toNat + acc.2.toNat * 2 ^ 384 < 2 * m.toNat →
      let (u, hi) := step acc ai
      ∃ q : Nat,
        (u.toNat + hi.toNat * 2 ^ 384) * 2 ^ 64 =
          (acc.1.toNat + acc.2.toNat * 2 ^ 384) + ai.toNat * b.toNat + q * m.toNat ∧
        u.toNat + hi.toNat * 2 ^ 384 < 2 * m.toNat ∧
        hi.toNat ≤ 1)
    (hb : b.toNat < m.toNat) :
    let s0 := step (U384.zero, 0) a.l0
    let s1 := step s0 a.l1
    let s2 := step s1 a.l2
    let s3 := step s2 a.l3
    let s4 := step s3 a.l4
    let s5 := step s4 a.l5
    (ctCondSub384 s5.1 s5.2 m).toNat * 2 ^ 384 % m.toNat = a.toNat * b.toNat % m.toNat ∧
    (ctCondSub384 s5.1 s5.2 m).toNat < m.toNat := by
  have hz0 : U384.zero.toNat + (0 : UInt64).toNat * 2 ^ 384 = 0 := by
    unfold U384.zero U384.toNat; dsimp only
    exact u384_toNat_zero_add_gen UInt64.toNat_zero
  have ht0 : (U384.zero, (0 : UInt64)).1.toNat + (U384.zero, (0 : UInt64)).2.toNat * 2 ^ 384 <
      2 * m.toNat := by
    dsimp only; rw [hz0]
    exact Nat.mul_pos (by decide) (Nat.lt_of_le_of_lt (Nat.zero_le _) hb)
  have hs0 := hstep (U384.zero, 0) a.l0 ht0
  rcases hq0 : step (U384.zero, 0) a.l0 with ⟨u0, c0⟩
  rw [hq0] at hs0; dsimp only at hs0 ⊢
  rcases hs0 with ⟨q0, heq0, hlt0, _⟩
  have hs1 := hstep (u0, c0) a.l1 hlt0
  rcases hq1 : step (u0, c0) a.l1 with ⟨u1, c1⟩
  rw [hq1] at hs1; dsimp only at hs1 ⊢
  rcases hs1 with ⟨q1, heq1, hlt1, _⟩
  have hs2 := hstep (u1, c1) a.l2 hlt1
  rcases hq2 : step (u1, c1) a.l2 with ⟨u2, c2⟩
  rw [hq2] at hs2; dsimp only at hs2 ⊢
  rcases hs2 with ⟨q2, heq2, hlt2, _⟩
  have hs3 := hstep (u2, c2) a.l3 hlt2
  rcases hq3 : step (u2, c2) a.l3 with ⟨u3, c3⟩
  rw [hq3] at hs3; dsimp only at hs3 ⊢
  rcases hs3 with ⟨q3, heq3, hlt3, _⟩
  have hs4 := hstep (u3, c3) a.l4 hlt3
  rcases hq4 : step (u3, c3) a.l4 with ⟨u4, c4⟩
  rw [hq4] at hs4; dsimp only at hs4 ⊢
  rcases hs4 with ⟨q4, heq4, hlt4, _⟩
  have hs5 := hstep (u4, c4) a.l5 hlt4
  rcases hq5 : step (u4, c4) a.l5 with ⟨u5, c5⟩
  rw [hq5] at hs5; dsimp only at hs5 ⊢
  rcases hs5 with ⟨q5, heq5, hlt5, hf6⟩
  rw [hz0, Nat.zero_add] at heq0
  have hchain := combine6_steps (T0 := 0)
    (P0 := a.l0.toNat * b.toNat + q0 * m.toNat)
    (P1 := a.l1.toNat * b.toNat + q1 * m.toNat)
    (P2 := a.l2.toNat * b.toNat + q2 * m.toNat)
    (P3 := a.l3.toNat * b.toNat + q3 * m.toNat)
    (P4 := a.l4.toNat * b.toNat + q4 * m.toNat)
    (P5 := a.l5.toNat * b.toNat + q5 * m.toNat)
    (by rw [Nat.zero_add]; exact heq0)
    (by rw [heq1, Nat.add_assoc])
    (by rw [heq2, Nat.add_assoc])
    (by rw [heq3, Nat.add_assoc])
    (by rw [heq4, Nat.add_assoc])
    (by rw [heq5, Nat.add_assoc])
  have hcomb :
      (u5.toNat + c5.toNat * 2 ^ 384) * 2 ^ 384 =
        a.toNat * b.toNat +
        (q0 + q1 * 2 ^ 64 + q2 * 2 ^ 128 + q3 * 2 ^ 192 +
          q4 * 2 ^ 256 + q5 * 2 ^ 320) * m.toNat := by
    have hab : a.toNat * b.toNat =
        a.l0.toNat * b.toNat + a.l1.toNat * b.toNat * 2 ^ 64 +
        a.l2.toNat * b.toNat * 2 ^ 128 + a.l3.toNat * b.toNat * 2 ^ 192 +
        a.l4.toNat * b.toNat * 2 ^ 256 + a.l5.toNat * b.toNat * 2 ^ 320 :=
      expand6_mul_384 a.l0.toNat a.l1.toNat a.l2.toNat a.l3.toNat a.l4.toNat a.l5.toNat b.toNat
    have hqm := expand6_mul_384 q0 q1 q2 q3 q4 q5 m.toNat
    rw [hab, hqm]
    rw [Nat.zero_add,
        Nat.add_mul (a.l1.toNat * b.toNat) (q1 * m.toNat),
        Nat.add_mul (a.l2.toNat * b.toNat) (q2 * m.toNat),
        Nat.add_mul (a.l3.toNat * b.toNat) (q3 * m.toNat),
        Nat.add_mul (a.l4.toNat * b.toNat) (q4 * m.toNat),
        Nat.add_mul (a.l5.toNat * b.toNat) (q5 * m.toNat)] at hchain
    rw [hchain]
    exact mul384_rearr _ _ _ _ _ _ _ _ _ _ _ _
  have ⟨hcsEq, hcsLt⟩ := ctCondSub384_spec u5 c5 m hf6 hlt5
  exact ⟨mod_mul_eq_of_comb hcsEq hcomb, hcsLt⟩

theorem montMul384_spec (a b m : U384) (n0 : UInt64)
    (hb : b.toNat < m.toNat)
    (hn0 : (m.l0.toNat * n0.toNat + 1) % 2 ^ 64 = 0) :
    (montMul384 a b m n0).toNat * 2 ^ 384 % m.toNat = a.toNat * b.toNat % m.toNat ∧
    (montMul384 a b m n0).toNat < m.toNat := by
  unfold montMul384
  exact montMul384_core a b m (fun acc ai => montCiosStep384 acc ai b m n0)
    (fun acc ai ht => montCiosStep384_spec acc ai b m n0 ht hb hn0) hb

theorem montRoundTrip384_spec (a b r2 m : U384) (n0 : UInt64)
    (hmOdd : m.toNat % 2 = 1) (hmGt1 : 1 < m.toNat)
    (hr2 : r2.toNat = 2 ^ 768 % m.toNat)
    (hn0 : (m.l0.toNat * n0.toNat + 1) % 2 ^ 64 = 0) :
    (fromMont384 (montMul384 (toMont384 a r2 m n0) (toMont384 b r2 m n0) m n0) m n0).toNat =
      (a.toNat * b.toNat) % m.toNat := by
  have hr2Lt : r2.toNat < m.toNat :=
    mod_lt_of_eq_384 hr2 (Nat.lt_trans Nat.zero_lt_one hmGt1)
  have h1Lt : U384.one.toNat < m.toNat := by
    rw [u384_one_toNat]; exact hmGt1
  have ⟨hA_mod, _⟩ := montMul384_spec a r2 m n0 hr2Lt hn0
  have ⟨hB_mod, hB_lt⟩ := montMul384_spec b r2 m n0 hr2Lt hn0
  let tA := toMont384 a r2 m n0
  let tB := toMont384 b r2 m n0
  have hpow768 : (2 ^ 384 : Nat) * 2 ^ 384 = 2 ^ 768 := pow2_mul_pow2_384 384 384 768 rfl
  have hA_eq : tA.toNat % m.toNat = (a.toNat * 2 ^ 384) % m.toNat :=
    cancel_pow2_mod_384 384 hmOdd (hA_mod.trans (mul_mod_pow2_split_384 hr2 hpow768))
  have hB_eq : tB.toNat % m.toNat = (b.toNat * 2 ^ 384) % m.toNat :=
    cancel_pow2_mod_384 384 hmOdd (hB_mod.trans (mul_mod_pow2_split_384 hr2 hpow768))
  have ⟨hP_mod, _⟩ := montMul384_spec tA tB m n0 hB_lt hn0
  let p := montMul384 tA tB m n0
  have hP_eq : p.toNat % m.toNat = (a.toNat * b.toNat * 2 ^ 384) % m.toNat := by
    apply cancel_pow2_mod_384 384 hmOdd
    calc p.toNat * 2 ^ 384 % m.toNat
        = tA.toNat * tB.toNat % m.toNat := hP_mod
      _ = (tA.toNat % m.toNat) * (tB.toNat % m.toNat) % m.toNat := Nat.mul_mod _ _ _
      _ = (a.toNat * 2 ^ 384 % m.toNat) * (b.toNat * 2 ^ 384 % m.toNat) % m.toNat := by
          rw [hA_eq, hB_eq]
      _ = (a.toNat * 2 ^ 384) * (b.toNat * 2 ^ 384) % m.toNat := (Nat.mul_mod _ _ _).symm
      _ = a.toNat * b.toNat * 2 ^ 384 * 2 ^ 384 % m.toNat := by
          apply congrArg (· % m.toNat)
          rw [← Nat.mul_assoc, Nat.mul_right_comm a.toNat _ b.toNat]
  have ⟨hF_mod, hF_lt⟩ := montMul384_spec p U384.one m n0 h1Lt hn0
  have hres_mod : (fromMont384 p m n0).toNat % m.toNat = (a.toNat * b.toNat) % m.toNat := by
    apply cancel_pow2_mod_384 384 hmOdd
    calc (fromMont384 p m n0).toNat * 2 ^ 384 % m.toNat
        = p.toNat * 1 % m.toNat := by
            unfold fromMont384; rw [hF_mod, u384_one_toNat]
      _ = p.toNat % m.toNat := by rw [Nat.mul_one]
      _ = a.toNat * b.toNat * 2 ^ 384 % m.toNat := hP_eq
  unfold fromMont384 at hres_mod ⊢
  rw [Nat.mod_eq_of_lt hF_lt] at hres_mod
  exact hres_mod

end IxMP.Fixed
