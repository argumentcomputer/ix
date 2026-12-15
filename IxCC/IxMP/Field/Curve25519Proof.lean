import IxMP.Field.Curve25519
import IxMP.Fixed.Proof
import IxMP.Fixed.ProofSqr256

/-!
# Soundness Proofs for `GF(2^255 - 19)` (`Fe25519`) & X25519 (`IxMP.Field.Curve25519Proof`)

Formal refinement proofs for `IxMP.Field.Curve25519` over `p = 2^255 - 19`:

- **Pseudo-Mersenne reduction**: `reduce512_spec` (exact `mod p25519Nat` + `< p25519Nat`).
- **Constant-time field arithmetic**: `add_spec`, `sub_spec`, `neg_spec`, `mul_spec`, `sqr_spec`,
  `mulA24_spec`, `ctSwap_spec`.
- **Fermat addition chain**: `sqrN_spec`, `pow_p_sub_two_spec` certifying that `inv z` computes
  `z^(2^255 - 21) mod (2^255 - 19)` exactly.
- **RFC 7748 Montgomery ladder**: `x25519Step_canonical`, `x25519Step_spec`,
  `x25519LadderLoop_canonical`, `x25519U256_canonical`.
-/

set_option autoImplicit false

namespace IxMP.Field.Curve25519

open IxMP.Fixed

/-! ## Modulus Constants & Symbolic Helpers -/

theorem p25519_toNat : p25519.toNat = p25519Nat := by
  unfold p25519 p25519Nat U256.toNat
  decide

theorem p25519_pos : 0 < p25519Nat := by
  unfold p25519Nat
  decide

theorem a24_toNat : a24.toNat = 121665 := by
  unfold a24 U256.toNat
  decide

private theorem pow256_eq_two_p_add_38 : 2 ^ 256 = 2 * p25519Nat + 38 := by
  unfold p25519Nat
  rw [show (256 : Nat) = 255 + 1 from rfl, Nat.pow_succ']

private theorem pow256_lt_three_p : 2 ^ 256 < 3 * p25519Nat := by
  have h := pow256_eq_two_p_add_38
  have h38 : 38 < p25519Nat := by unfold p25519Nat; decide
  omega

private theorem u64_zero_or_one {x : UInt64} (h : x.toNat ≤ 1) : x = 0 ∨ x = 1 := by
  by_cases h0 : x.toNat = 0
  · left; exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; exact h0)
  · right; exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_one]; omega)

private theorem u256_of_u64_toNat (x : UInt64) : (U256.mk x 0 0 0).toNat = x.toNat := by
  unfold U256.toNat
  dsimp only
  simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero]

private theorem pow2_mul_pow2_c (a b c : Nat) (h : a + b = c) :
    (2 ^ a : Nat) * 2 ^ b = 2 ^ c := by
  subst h
  exact (Nat.pow_add 2 a b).symm

private theorem mul_shift_eq_c (a b c : Nat) {x : Nat} (h : a + b = c) :
    x * 2 ^ a * 2 ^ b = x * 2 ^ c := by
  rw [Nat.mul_assoc, pow2_mul_pow2_c a b c h]

private theorem u512_toNat_split (x : U512) :
    x.toNat =
      (U256.mk x.l0 x.l1 x.l2 x.l3).toNat +
      (U256.mk x.l4 x.l5 x.l6 x.l7).toNat * 2 ^ 256 := by
  unfold U512.toNat U256.toNat
  dsimp only
  have e64 : ∀ a, a * 2 ^ 64 * 2 ^ 256 = a * 2 ^ 320 := fun _ => mul_shift_eq_c 64 256 320 rfl
  have e128 : ∀ a, a * 2 ^ 128 * 2 ^ 256 = a * 2 ^ 384 := fun _ => mul_shift_eq_c 128 256 384 rfl
  have e192 : ∀ a, a * 2 ^ 192 * 2 ^ 256 = a * 2 ^ 448 := fun _ => mul_shift_eq_c 192 256 448 rfl
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, e64, e128, e192]
  ac_rfl

private theorem mod_fold256 (a b : Nat) :
    (a + b * 2 ^ 256) % p25519Nat = (a + b * 38) % p25519Nat := by
  rw [pow256_eq_two_p_add_38, Nat.mul_add, ← Nat.add_assoc, Nat.add_right_comm a,
    ← Nat.mul_assoc, Nat.mul_comm (b * 2) p25519Nat, Nat.add_mul_mod_self_left]

private theorem c4_le_38 {s c lo hi B : Nat}
    (h : s + c * B = lo + 38 * hi) (hlo : lo < B) (hhi : hi < B) : c ≤ 38 := by
  by_cases hgt : 39 ≤ c
  · exfalso
    have hmul1 : 39 * B ≤ c * B := Nat.mul_le_mul_right B hgt
    have hmul2 : 38 * (hi + 1) ≤ 38 * B := Nat.mul_le_mul_left 38 hhi
    rw [Nat.mul_add, Nat.mul_one] at hmul2
    omega
  · omega

private theorem c6_eq_zero {u c6 t c5 s c4 B : Nat}
    (hB : 1500 < B) (hs : s < B) (htLt : t < B) (hc4 : c4 ≤ 38) (hc5 : c5 ≤ 1)
    (ht : t + c5 * B = s + c4 * 38) (hu : u + c6 * B = t + c5 * 38) : c6 = 0 := by
  cases c6 with
  | zero => rfl
  | succ k =>
    exfalso
    have hge : B ≤ (k + 1) * B := by rw [Nat.succ_mul]; exact Nat.le_add_left _ _
    cases c5 with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero] at hu
      omega
    | succ c5' =>
      have hc50 : c5' = 0 := by omega
      subst hc50
      rw [Nat.one_mul] at ht hu
      omega

/-! ## Conditional Subtraction & Pseudo-Mersenne Reduction (`reduce512_spec`) -/

theorem condSubP_toNat (a : U256) :
    (condSubP a).toNat = if a.toNat < p25519Nat then a.toNat else a.toNat - p25519Nat := by
  unfold condSubP
  have ⟨hsub, hbr⟩ := U256.toNat_subWithBorrow a p25519 0
  rcases hq : U256.subWithBorrow a p25519 0 with ⟨d, br⟩
  rw [hq] at hsub hbr
  dsimp only at hsub hbr ⊢
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz, Nat.add_zero, p25519_toNat] at hsub
  rcases u64_zero_or_one hbr with rfl | rfl
  · rw [UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero] at hsub
    have hmask : (0 : UInt64) - 0 = ctMask false := rfl
    rw [hmask, U256.ctSelect_false, ite_eq_right (by omega)]
    omega
  · rw [UInt64.toNat_one, Nat.one_mul] at hsub
    have hdLt := U256.toNat_lt d
    have hmask : (0 : UInt64) - 1 = ctMask true := rfl
    rw [hmask, U256.ctSelect_true, ite_eq_left (by omega)]

theorem condSubP_spec_lt_two_p (a : U256) (ha : a.toNat < 2 * p25519Nat) :
    (condSubP a).toNat = a.toNat % p25519Nat ∧ (condSubP a).toNat < p25519Nat := by
  rw [condSubP_toNat]
  by_cases hlt : a.toNat < p25519Nat
  · rw [ite_eq_left hlt, Nat.mod_eq_of_lt hlt]
    exact ⟨rfl, hlt⟩
  · rw [ite_eq_right hlt]
    have hrew : a.toNat = (a.toNat - p25519Nat) + p25519Nat := by omega
    refine ⟨?_, by omega⟩
    conv => rhs; rw [hrew]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem condSubP2_spec (a : U256) :
    (condSubP (condSubP a)).toNat = a.toNat % p25519Nat ∧
    (condSubP (condSubP a)).toNat < p25519Nat := by
  have haLt : a.toNat < 3 * p25519Nat := Nat.lt_trans (U256.toNat_lt a) pow256_lt_three_p
  have h1 := condSubP_toNat a
  by_cases hlt : a.toNat < p25519Nat
  · rw [ite_eq_left hlt] at h1
    have h2 := condSubP_spec_lt_two_p (condSubP a) (by omega)
    rw [h1, Nat.mod_eq_of_lt hlt] at h2
    exact ⟨h2.1.trans (Nat.mod_eq_of_lt hlt).symm, h2.2⟩
  · rw [ite_eq_right hlt] at h1
    have h2 := condSubP_spec_lt_two_p (condSubP a) (by omega)
    rw [h1] at h2
    have hrew : a.toNat = (a.toNat - p25519Nat) + p25519Nat := by omega
    refine ⟨?_, h2.2⟩
    rw [h2.1]
    conv => rhs; rw [hrew]
    rw [Nat.add_mod_right]

/-- **Pseudo-Mersenne reduction theorem**: `reduce512 x` computes `x.toNat % (2^255 - 19)`
and is strictly canonical `< 2^255 - 19` for every `x : U512`. -/
theorem reduce512_spec (x : U512) :
    (reduce512 x).toNat = x.toNat % p25519Nat ∧ (reduce512 x).toNat < p25519Nat := by
  unfold reduce512
  let lo : U256 := ⟨x.l0, x.l1, x.l2, x.l3⟩
  let hi : U256 := ⟨x.l4, x.l5, x.l6, x.l7⟩
  have hxSplit : x.toNat = lo.toNat + hi.toNat * 2 ^ 256 := u512_toNat_split x
  have hrow := U256.mulRow4_spec x.l0 x.l1 x.l2 x.l3 38 hi
  rcases hq1 : U256.mulRow4 x.l0 x.l1 x.l2 x.l3 38 hi with ⟨s0, s1, s2, s3, c4⟩
  rw [hq1] at hrow
  dsimp only at hrow ⊢
  let s : U256 := ⟨s0, s1, s2, s3⟩
  have hsEq : s.toNat + c4.toNat * 2 ^ 256 = lo.toNat + 38 * hi.toNat := by
    have h38 : (38 : UInt64).toNat = 38 := rfl
    rw [h38] at hrow
    exact hrow
  have hc4Le : c4.toNat ≤ 38 := c4_le_38 hsEq (U256.toNat_lt lo) (U256.toNat_lt hi)
  have hc4Mul : (c4 * 38).toNat = c4.toNat * 38 := by
    rw [UInt64.toNat_mul, show (38 : UInt64).toNat = 38 from rfl, Nat.mod_eq_of_lt (by omega)]
  have ⟨ht, hc5⟩ := U256.toNat_addWithCarry s ⟨c4 * 38, 0, 0, 0⟩ 0
  rcases hq2 : U256.addWithCarry s ⟨c4 * 38, 0, 0, 0⟩ 0 with ⟨t, c5⟩
  rw [hq2] at ht hc5
  dsimp only at ht hc5 ⊢
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz, Nat.add_zero, u256_of_u64_toNat, hc4Mul] at ht
  have hc5Mul : (c5 * 38).toNat = c5.toNat * 38 := by
    rw [UInt64.toNat_mul, show (38 : UInt64).toNat = 38 from rfl, Nat.mod_eq_of_lt (by omega)]
  have ⟨hu, _⟩ := U256.toNat_addWithCarry t ⟨c5 * 38, 0, 0, 0⟩ 0
  rcases hq3 : U256.addWithCarry t ⟨c5 * 38, 0, 0, 0⟩ 0 with ⟨u, c6⟩
  rw [hq3] at hu
  dsimp only at hu ⊢
  rw [hz, Nat.add_zero, u256_of_u64_toNat, hc5Mul] at hu
  have hB : 1500 < 2 ^ 256 :=
    Nat.lt_trans (by decide : 1500 < 2 ^ 11) (Nat.pow_lt_pow_right (by decide) (by decide))
  have hc6 : c6.toNat = 0 :=
    c6_eq_zero hB (U256.toNat_lt s) (U256.toNat_lt t) hc4Le hc5 ht hu
  rw [hc6, Nat.zero_mul, Nat.add_zero] at hu
  have hmod : u.toNat % p25519Nat = x.toNat % p25519Nat := by
    calc u.toNat % p25519Nat
      _ = (t.toNat + c5.toNat * 38) % p25519Nat := by rw [hu]
      _ = (t.toNat + c5.toNat * 2 ^ 256) % p25519Nat := (mod_fold256 _ _).symm
      _ = (s.toNat + c4.toNat * 38) % p25519Nat := by rw [ht]
      _ = (s.toNat + c4.toNat * 2 ^ 256) % p25519Nat := (mod_fold256 _ _).symm
      _ = (lo.toNat + hi.toNat * 38) % p25519Nat := by rw [hsEq, Nat.mul_comm 38 hi.toNat]
      _ = (lo.toNat + hi.toNat * 2 ^ 256) % p25519Nat := (mod_fold256 _ _).symm
      _ = x.toNat % p25519Nat := by rw [hxSplit]
  have hcs := condSubP2_spec u
  exact ⟨hcs.1.trans hmod, hcs.2⟩

/-! ## Field Operation Soundness (`add`, `sub`, `neg`, `mul`, `sqr`, `ctSwap`) -/

theorem zero_toNat : zero.toNat = 0 := rfl

theorem one_toNat : one.toNat = 1 := rfl

theorem zero_lt_p : zero.toNat < p25519Nat := p25519_pos

theorem one_lt_p : one.toNat < p25519Nat := by
  rw [one_toNat]; unfold p25519Nat; decide

theorem add_spec {a b : U256} (ha : a.toNat < p25519Nat) (hb : b.toNat < p25519Nat) :
    (add a b).toNat = (a.toNat + b.toNat) % p25519Nat ∧ (add a b).toNat < p25519Nat := by
  unfold add
  have h := U256.toNat_addMod a b p25519 (p25519_toNat ▸ ha) (p25519_toNat ▸ hb)
  rw [p25519_toNat] at h
  exact ⟨h, h ▸ Nat.mod_lt _ p25519_pos⟩

theorem sub_spec {a b : U256} (ha : a.toNat < p25519Nat) (hb : b.toNat < p25519Nat) :
    (sub a b).toNat = (a.toNat + p25519Nat - b.toNat) % p25519Nat ∧
    (sub a b).toNat < p25519Nat := by
  unfold sub
  have h := U256.toNat_subMod a b p25519 (p25519_toNat ▸ ha) (p25519_toNat ▸ hb)
  rw [p25519_toNat] at h
  by_cases hle : b.toNat ≤ a.toNat
  · rw [ite_eq_left hle] at h
    have hrew : a.toNat + p25519Nat - b.toNat = (a.toNat - b.toNat) + p25519Nat := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact ⟨h, by omega⟩
  · rw [ite_eq_right hle] at h
    rw [Nat.mod_eq_of_lt (by omega)]
    exact ⟨h, by omega⟩

theorem neg_spec {a : U256} (ha : a.toNat < p25519Nat) :
    (neg a).toNat = (p25519Nat - a.toNat) % p25519Nat ∧ (neg a).toNat < p25519Nat := by
  have h := sub_spec zero_lt_p ha
  unfold neg
  change (sub U256.zero a).toNat = _ ∧ (sub U256.zero a).toNat < _
  rw [zero_toNat, Nat.zero_add] at h
  exact h

theorem mul_spec (a b : U256) :
    (mul a b).toNat = (a.toNat * b.toNat) % p25519Nat ∧ (mul a b).toNat < p25519Nat := by
  unfold mul
  have h := reduce512_spec (U256.mul a b)
  rw [U256.toNat_mul] at h
  exact h

theorem sqr_spec (a : U256) :
    (sqr a).toNat = (a.toNat * a.toNat) % p25519Nat ∧ (sqr a).toNat < p25519Nat := by
  unfold sqr
  have h := reduce512_spec (U256.sqr a)
  rw [U256.toNat_sqr] at h
  exact h

theorem mulA24_spec (a : U256) :
    (mulA24 a).toNat = (a.toNat * 121665) % p25519Nat ∧ (mulA24 a).toNat < p25519Nat := by
  unfold mulA24
  have h := mul_spec a a24
  rw [a24_toNat] at h
  exact h

theorem ctSwap_zero (a b : U256) : ctSwap 0 a b = (a, b) := by
  unfold ctSwap
  dsimp only
  rw [ctMaskBit_zero, ← ctMask_false, U256.ctSelect_false, U256.ctSelect_false]

theorem ctSwap_one (a b : U256) : ctSwap 1 a b = (b, a) := by
  unfold ctSwap
  dsimp only
  rw [ctMaskBit_one, ← ctMask_true, U256.ctSelect_true, U256.ctSelect_true]

theorem ctSwap_spec (bit : UInt64) (hbit : bit = 0 ∨ bit = 1) (a b : U256) :
    ctSwap bit a b = if bit = 1 then (b, a) else (a, b) := by
  rcases hbit with rfl | rfl
  · rw [ctSwap_zero, ite_eq_right (by decide)]
  · rw [ctSwap_one, ite_eq_left rfl]

/-! ## Repeated Squaring & Fermat Addition Chain (`pow_p_sub_two_spec`) -/

theorem sqrN_spec : ∀ (n : Nat) (a : U256), a.toNat < p25519Nat →
    (sqrN n a).toNat = a.toNat ^ (2 ^ n) % p25519Nat ∧ (sqrN n a).toNat < p25519Nat
  | 0, a, ha => by
    unfold sqrN
    rw [Nat.pow_zero, Nat.pow_one, Nat.mod_eq_of_lt ha]
    exact ⟨rfl, ha⟩
  | n + 1, a, _ => by
    unfold sqrN
    have hsq := sqr_spec a
    have ih := sqrN_spec n (sqr a) hsq.2
    refine ⟨?_, ih.2⟩
    rw [ih.1, hsq.1, ← Nat.pow_two, ← Nat.pow_mod, ← Nat.pow_mul, Nat.pow_succ']

private theorem pow2_sub1_chain (a b : Nat) :
    (2 ^ a - 1) * 2 ^ b + (2 ^ b - 1) = 2 ^ (a + b) - 1 := by
  have ha : 1 ≤ 2 ^ a := Nat.two_pow_pos a
  have hb : 1 ≤ 2 ^ b := Nat.two_pow_pos b
  rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add]
  have hle : 2 ^ b ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by decide) (Nat.le_add_left b a)
  omega

private theorem pow255_sub21_eq : (2 ^ 250 - 1) * 2 ^ 5 + 11 = p25519Nat - 2 := by
  unfold p25519Nat
  rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, show 250 + 5 = 255 from rfl]

/-- **Fermat inversion addition chain theorem**: `inv z` computes the exact exponent
`z^(2^255 - 21) mod (2^255 - 19)` in 254 squarings and 11 multiplications, returning a strictly
canonical residue `< 2^255 - 19`. -/
theorem pow_p_sub_two_spec (z : U256) :
    (inv z).toNat = z.toNat ^ (p25519Nat - 2) % p25519Nat ∧ (inv z).toNat < p25519Nat := by
  have stepMul : ∀ (x y : U256) (e1 e2 e3 : Nat),
      x.toNat = z.toNat ^ e1 % p25519Nat →
      y.toNat = z.toNat ^ e2 % p25519Nat →
      e1 + e2 = e3 →
      (mul x y).toNat = z.toNat ^ e3 % p25519Nat ∧ (mul x y).toNat < p25519Nat := by
    intro x y e1 e2 e3 hx hy he
    have hm := mul_spec x y
    refine ⟨?_, hm.2⟩
    rw [hm.1, hx, hy, ← Nat.mul_mod, ← Nat.pow_add, he]
  have stepSqrN : ∀ (x : U256) (k e1 e2 : Nat),
      x.toNat = z.toNat ^ e1 % p25519Nat → x.toNat < p25519Nat →
      e1 * 2 ^ k = e2 →
      (sqrN k x).toNat = z.toNat ^ e2 % p25519Nat ∧ (sqrN k x).toNat < p25519Nat := by
    intro x k e1 e2 hx hlt he
    have hs := sqrN_spec k x hlt
    refine ⟨?_, hs.2⟩
    rw [hs.1, hx, ← Nat.pow_mod, ← Nat.pow_mul, he]
  have stepSqrNMul : ∀ (x y : U256) (k e1 e2 e3 : Nat),
      x.toNat = z.toNat ^ e1 % p25519Nat → x.toNat < p25519Nat →
      y.toNat = z.toNat ^ e2 % p25519Nat →
      e1 * 2 ^ k + e2 = e3 →
      (mul (sqrN k x) y).toNat = z.toNat ^ e3 % p25519Nat ∧
      (mul (sqrN k x) y).toNat < p25519Nat := by
    intro x y k e1 e2 e3 hx hlt hy he
    have hs := stepSqrN x k e1 (e1 * 2 ^ k) hx hlt rfl
    exact stepMul (sqrN k x) y (e1 * 2 ^ k) e2 e3 hs.1 hy he
  unfold inv
  dsimp only
  have hz2 : (sqr z).toNat = z.toNat ^ 2 % p25519Nat ∧ (sqr z).toNat < p25519Nat := by
    have hs := sqr_spec z
    exact ⟨by rw [hs.1, ← Nat.pow_two], hs.2⟩
  have hz9 : (mul (sqrN 2 (sqr z)) z).toNat = z.toNat ^ 9 % p25519Nat ∧
      (mul (sqrN 2 (sqr z)) z).toNat < p25519Nat := by
    have h8 := stepSqrN (sqr z) 2 2 8 hz2.1 hz2.2 rfl
    have hm := mul_spec (sqrN 2 (sqr z)) z
    refine ⟨?_, hm.2⟩
    rw [hm.1, h8.1, Nat.mod_mul_mod, show (9 : Nat) = 8 + 1 from rfl, Nat.pow_add, Nat.pow_one]
  have hz11 := stepMul _ _ 9 2 11 hz9.1 hz2.1 rfl
  have ht0 : (sqr (mul (mul (sqrN 2 (sqr z)) z) (sqr z))).toNat = z.toNat ^ 22 % p25519Nat ∧
      (sqr (mul (mul (sqrN 2 (sqr z)) z) (sqr z))).toNat < p25519Nat := by
    have hs := sqr_spec (mul (mul (sqrN 2 (sqr z)) z) (sqr z))
    refine ⟨?_, hs.2⟩
    rw [hs.1, hz11.1, ← Nat.mul_mod, ← Nat.pow_add]
  have hz5 := stepMul _ _ 22 9 (2 ^ 5 - 1) ht0.1 hz9.1 rfl
  have hz10 := stepSqrNMul _ _ 5 (2 ^ 5 - 1) (2 ^ 5 - 1) (2 ^ 10 - 1)
    hz5.1 hz5.2 hz5.1 (pow2_sub1_chain 5 5)
  have hz20 := stepSqrNMul _ _ 10 (2 ^ 10 - 1) (2 ^ 10 - 1) (2 ^ 20 - 1)
    hz10.1 hz10.2 hz10.1 (pow2_sub1_chain 10 10)
  have hz40 := stepSqrNMul _ _ 20 (2 ^ 20 - 1) (2 ^ 20 - 1) (2 ^ 40 - 1)
    hz20.1 hz20.2 hz20.1 (pow2_sub1_chain 20 20)
  have hz50 := stepSqrNMul _ _ 10 (2 ^ 40 - 1) (2 ^ 10 - 1) (2 ^ 50 - 1)
    hz40.1 hz40.2 hz10.1 (pow2_sub1_chain 40 10)
  have hz100 := stepSqrNMul _ _ 50 (2 ^ 50 - 1) (2 ^ 50 - 1) (2 ^ 100 - 1)
    hz50.1 hz50.2 hz50.1 (pow2_sub1_chain 50 50)
  have hz200 := stepSqrNMul _ _ 100 (2 ^ 100 - 1) (2 ^ 100 - 1) (2 ^ 200 - 1)
    hz100.1 hz100.2 hz100.1 (pow2_sub1_chain 100 100)
  have hz250 := stepSqrNMul _ _ 50 (2 ^ 200 - 1) (2 ^ 50 - 1) (2 ^ 250 - 1)
    hz200.1 hz200.2 hz50.1 (pow2_sub1_chain 200 50)
  exact stepSqrNMul _ _ 5 (2 ^ 250 - 1) 11 (p25519Nat - 2)
    hz250.1 hz250.2 hz11.1 pow255_sub21_eq

/-! ## RFC 7748 Montgomery Ladder Verification -/

/-- All four outputs of `x25519Step` are strictly canonical `< 2^255 - 19`. -/
theorem x25519Step_canonical (x1 x2 z2 x3 z3 : U256) :
    let (x2', z2', x3', z3') := x25519Step x1 x2 z2 x3 z3
    x2'.toNat < p25519Nat ∧ z2'.toNat < p25519Nat ∧
    x3'.toNat < p25519Nat ∧ z3'.toNat < p25519Nat := by
  unfold x25519Step
  dsimp only
  exact ⟨(mul_spec _ _).2, (mul_spec _ _).2, (sqr_spec _).2, (mul_spec _ _).2⟩

private theorem mul_add_mul_mod (e a c p : Nat) :
    e * ((a + (e * c) % p) % p) % p = e * (a + c * e) % p := by
  rw [Nat.mul_mod e, Nat.mod_mod, Nat.add_mod_mod, Nat.mul_comm e c, ← Nat.mul_mod]

private theorem mul_sq_mod (a x p : Nat) :
    a * (((x % p) * (x % p)) % p) % p = a * (x * x) % p := by
  rw [Nat.mul_mod a, Nat.mod_mod, ← Nat.mul_mod x x p, ← Nat.mul_mod a (x * x) p]

/-- **RFC 7748 §5 Montgomery ladder step specification**: for canonical coordinates `< 2^255 - 19`,
`x25519Step` satisfies the exact differential doubling and addition formulas modulo `2^255 - 19`
with strictly canonical outputs. -/
theorem x25519Step_spec {x1 x2 z2 x3 z3 : U256}
    (_hx1 : x1.toNat < p25519Nat)
    (hx2 : x2.toNat < p25519Nat) (hz2 : z2.toNat < p25519Nat)
    (hx3 : x3.toNat < p25519Nat) (hz3 : z3.toNat < p25519Nat) :
    let p := p25519Nat
    let A := (x2.toNat + z2.toNat) % p
    let AA := (A * A) % p
    let B := (x2.toNat + p - z2.toNat) % p
    let BB := (B * B) % p
    let E := (AA + p - BB) % p
    let C := (x3.toNat + z3.toNat) % p
    let D := (x3.toNat + p - z3.toNat) % p
    let DA := (D * A) % p
    let CB := (C * B) % p
    let (x2', z2', x3', z3') := x25519Step x1 x2 z2 x3 z3
    x2'.toNat = (AA * BB) % p ∧ x2'.toNat < p ∧
    z2'.toNat = (E * (AA + 121665 * E)) % p ∧ z2'.toNat < p ∧
    x3'.toNat = ((DA + CB) * (DA + CB)) % p ∧ x3'.toNat < p ∧
    z3'.toNat = (x1.toNat * ((DA + p - CB) * (DA + p - CB))) % p ∧ z3'.toNat < p := by
  unfold x25519Step
  dsimp only
  have ha := add_spec hx2 hz2
  have haa := sqr_spec (add x2 z2)
  have hb := sub_spec hx2 hz2
  have hbb := sqr_spec (sub x2 z2)
  have he := sub_spec haa.2 hbb.2
  have hc := add_spec hx3 hz3
  have hd := sub_spec hx3 hz3
  have hda := mul_spec (sub x3 z3) (add x2 z2)
  have hcb := mul_spec (add x3 z3) (sub x2 z2)
  have hdaAdd := add_spec hda.2 hcb.2
  have hdaSub := sub_spec hda.2 hcb.2
  have hx3' := sqr_spec (add (mul (sub x3 z3) (add x2 z2)) (mul (add x3 z3) (sub x2 z2)))
  have hsubSq := sqr_spec (sub (mul (sub x3 z3) (add x2 z2)) (mul (add x3 z3) (sub x2 z2)))
  have hz3' := mul_spec x1 (sqr (sub (mul (sub x3 z3) (add x2 z2)) (mul (add x3 z3) (sub x2 z2))))
  have hx2' := mul_spec (sqr (add x2 z2)) (sqr (sub x2 z2))
  have ha24e := mulA24_spec (sub (sqr (add x2 z2)) (sqr (sub x2 z2)))
  have haaAdd := add_spec haa.2 ha24e.2
  have hz2' := mul_spec (sub (sqr (add x2 z2)) (sqr (sub x2 z2)))
    (add (sqr (add x2 z2)) (mulA24 (sub (sqr (add x2 z2)) (sqr (sub x2 z2)))))
  refine ⟨?_, hx2'.2, ?_, hz2'.2, ?_, hx3'.2, ?_, hz3'.2⟩
  · rw [hx2'.1, haa.1, hbb.1, ha.1, hb.1]
  · rw [hz2'.1, haaAdd.1, ha24e.1, he.1, haa.1, hbb.1, ha.1, hb.1]
    exact mul_add_mul_mod _ _ _ _
  · rw [hx3'.1, hdaAdd.1, hda.1, hcb.1, hd.1, ha.1, hc.1, hb.1]
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod]
  · rw [hz3'.1, hsubSq.1, hdaSub.1, hda.1, hcb.1, hd.1, ha.1, hc.1, hb.1]
    exact mul_sq_mod _ _ _

private theorem getBitU256_zero_or_one (k : U256) (idx : Nat) :
    getBitU256 k idx = 0 ∨ getBitU256 k idx = 1 := by
  unfold getBitU256
  apply u64_zero_or_one
  rw [UInt64.toNat_and, UInt64.toNat_one, Nat.and_one_is_mod]
  omega

/-- Loop invariant: `x25519LadderLoop` preserves canonicality `< 2^255 - 19` across all
iterations. -/
theorem x25519LadderLoop_canonical (k x1 : U256) :
    ∀ (rem : Nat) (swap : UInt64) (x2 z2 x3 z3 : U256),
      (swap = 0 ∨ swap = 1) →
      x2.toNat < p25519Nat → z2.toNat < p25519Nat →
      x3.toNat < p25519Nat → z3.toNat < p25519Nat →
      let (rx, rz) := x25519LadderLoop k x1 rem swap x2 z2 x3 z3
      rx.toNat < p25519Nat ∧ rz.toNat < p25519Nat
  | 0, swap, x2, z2, x3, z3, hsw, hx2, hz2, hx3, hz3 => by
    unfold x25519LadderLoop
    rcases hsw with rfl | rfl
    · rw [ctSwap_zero, ctSwap_zero]; exact ⟨hx2, hz2⟩
    · rw [ctSwap_one, ctSwap_one]; exact ⟨hx3, hz3⟩
  | rem + 1, swap, x2, z2, x3, z3, _hsw, _hx2, _hz2, _hx3, _hz3 => by
    unfold x25519LadderLoop
    dsimp only
    have hkt := getBitU256_zero_or_one k rem
    have hstep := x25519Step_canonical x1 (ctSwap (swap ^^^ getBitU256 k rem) x2 x3).1
      (ctSwap (swap ^^^ getBitU256 k rem) z2 z3).1
      (ctSwap (swap ^^^ getBitU256 k rem) x2 x3).2
      (ctSwap (swap ^^^ getBitU256 k rem) z2 z3).2
    rcases hq : x25519Step x1 (ctSwap (swap ^^^ getBitU256 k rem) x2 x3).1
        (ctSwap (swap ^^^ getBitU256 k rem) z2 z3).1
        (ctSwap (swap ^^^ getBitU256 k rem) x2 x3).2
        (ctSwap (swap ^^^ getBitU256 k rem) z2 z3).2 with ⟨x2', z2', x3', z3'⟩
    rw [hq] at hstep
    dsimp only at hstep
    exact x25519LadderLoop_canonical k x1 rem (getBitU256 k rem) x2' z2' x3' z3'
      hkt hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2

/-- The full 255-bit constant-time X25519 scalar multiplication returns a strictly canonical
residue `< 2^255 - 19`. -/
theorem x25519U256_canonical (k u : U256) :
    (x25519U256 k u).toNat < p25519Nat := by
  unfold x25519U256
  exact (mul_spec _ _).2

end IxMP.Field.Curve25519
