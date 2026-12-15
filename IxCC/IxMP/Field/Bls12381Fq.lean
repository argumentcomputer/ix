import IxMP.Fixed.Sqr384
import IxMP.Fixed.ProofSqr384

/-!
# Certified Constant-Time BLS12-381 `Fq` and `Fq2` (`IxMP.Field.Bls12381Fq`)

Constant-time Montgomery arithmetic for the 381-bit BLS12-381 base field `Fq` and its
quadratic extension `Fq2 = Fq[u] / (u² + 1)`:
- `Fq`: Montgomery form over `U384` (`R = 2^384`, `p = 0x1a0111ea...aaab`), using
  `U384.addMod`, `U384.subMod`, `montMul384`, and the 21-multiply `montSqr384`.
- `Fq2`: Karatsuba 3-multiply `Fq2.mul`, 2-multiply complex squaring `Fq2.sqr`,
  conjugation `Fq2.conj`, and norm `Fq2.norm`.
-/

set_option autoImplicit false

namespace IxMP.Field

open IxMP.Fixed

private theorem pow2_mul_pow2_fq (a b c : Nat) (h : a + b = c) :
    (2 ^ a : Nat) * 2 ^ b = 2 ^ c := by
  subst h; exact (Nat.pow_add 2 a b).symm

private theorem u384_toNat_split (x : U384) :
    x.toNat = x.l0.toNat + x.l1.toNat * 2 ^ 64 + x.l2.toNat * 2 ^ 128 +
      x.l3.toNat * 2 ^ 192 + x.l4.toNat * 2 ^ 256 + x.l5.toNat * (2 ^ 64 * 2 ^ 256) := by
  unfold U384.toNat
  rw [← pow2_mul_pow2_fq 64 256 320 rfl]

private theorem limb_split_inj {a0 b0 a1 b1 K : Nat} (ha : a0 < K) (hb : b0 < K)
    (h : a0 + a1 * K = b0 + b1 * K) : a0 = b0 ∧ a1 = b1 := by
  have hmod := congrArg (· % K) h
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  subst hmod
  have hmul : a1 * K = b1 * K := Nat.add_left_cancel h
  have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le a0) ha
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hK hmul⟩

private theorem horner6_eq {x0 x1 x2 x3 x4 x5 B B2 B3 B4 B5 : Nat}
    (h2 : B * B = B2) (h3 : B * B2 = B3) (h4 : B * B3 = B4) (h5 : B * B4 = B5) :
    x0 + x1 * B + x2 * B2 + x3 * B3 + x4 * B4 + x5 * B5 =
      x0 + (x1 + (x2 + (x3 + (x4 + x5 * B) * B) * B) * B) * B := by
  simp only [Nat.add_mul, Nat.mul_assoc]
  rw [h2, h3, h4, h5]
  simp only [Nat.add_assoc]

private theorem u384_toNat_inj {a b : U384} (h : a.toNat = b.toNat) : a = b := by
  cases a with | mk a0 a1 a2 a3 a4 a5 =>
  cases b with | mk b0 b1 b2 b3 b4 b5 =>
  unfold U384.toNat at h; dsimp only at h
  have h2 := pow2_mul_pow2_fq 64 64 128 rfl
  have h3 := pow2_mul_pow2_fq 64 128 192 rfl
  have h4 := pow2_mul_pow2_fq 64 192 256 rfl
  have h5 := pow2_mul_pow2_fq 64 256 320 rfl
  rw [horner6_eq h2 h3 h4 h5, horner6_eq h2 h3 h4 h5] at h
  have ⟨e0, h⟩ := limb_split_inj (UInt64.toNat_lt a0) (UInt64.toNat_lt b0) h
  have ⟨e1, h⟩ := limb_split_inj (UInt64.toNat_lt a1) (UInt64.toNat_lt b1) h
  have ⟨e2, h⟩ := limb_split_inj (UInt64.toNat_lt a2) (UInt64.toNat_lt b2) h
  have ⟨e3, h⟩ := limb_split_inj (UInt64.toNat_lt a3) (UInt64.toNat_lt b3) h
  have ⟨e4, e5⟩ := limb_split_inj (UInt64.toNat_lt a4) (UInt64.toNat_lt b4) h
  rw [UInt64.toNat_inj.mp e0, UInt64.toNat_inj.mp e1, UInt64.toNat_inj.mp e2,
      UInt64.toNat_inj.mp e3, UInt64.toNat_inj.mp e4, UInt64.toNat_inj.mp e5]

private theorem cancel_two_mod_fq {x y m : Nat} (hodd : m % 2 = 1)
    (h : (x * 2) % m = (y * 2) % m) : x % m = y % m := by
  have hxm : x % m < m := Nat.mod_lt x (by omega)
  have hym : y % m < m := Nat.mod_lt y (by omega)
  have hx : (x % m * 2) % m = (y % m * 2) % m := by
    rw [Nat.mod_mul_mod, Nat.mod_mul_mod]; exact h
  by_cases h1 : x % m * 2 < m
  · have hl : (x % m * 2) % m = x % m * 2 := Nat.mod_eq_of_lt h1
    by_cases h2 : y % m * 2 < m
    · have hr : (y % m * 2) % m = y % m * 2 := Nat.mod_eq_of_lt h2
      rw [hl, hr] at hx; omega
    · have hr : (y % m * 2) % m = y % m * 2 - m := by
        have hlt : y % m * 2 - m < m := by omega
        have heq : y % m * 2 = (y % m * 2 - m) + m := by omega
        exact (congrArg (· % m) heq).trans ((Nat.add_mod_right _ m).trans (Nat.mod_eq_of_lt hlt))
      rw [hl, hr] at hx; omega
  · have hl : (x % m * 2) % m = x % m * 2 - m := by
      have hlt : x % m * 2 - m < m := by omega
      have heq : x % m * 2 = (x % m * 2 - m) + m := by omega
      exact (congrArg (· % m) heq).trans ((Nat.add_mod_right _ m).trans (Nat.mod_eq_of_lt hlt))
    by_cases h2 : y % m * 2 < m
    · have hr : (y % m * 2) % m = y % m * 2 := Nat.mod_eq_of_lt h2
      rw [hl, hr] at hx; omega
    · have hr : (y % m * 2) % m = y % m * 2 - m := by
        have hlt : y % m * 2 - m < m := by omega
        have heq : y % m * 2 = (y % m * 2 - m) + m := by omega
        exact (congrArg (· % m) heq).trans ((Nat.add_mod_right _ m).trans (Nat.mod_eq_of_lt hlt))
      rw [hl, hr] at hx; omega

private theorem cancel_pow2_mod_fq {x y m : Nat} (k : Nat) (hodd : m % 2 = 1)
    (h : (x * 2 ^ k) % m = (y * 2 ^ k) % m) : x % m = y % m := by
  induction k generalizing x y with
  | zero => simp only [Nat.pow_zero, Nat.mul_one] at h; exact h
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc] at h
    exact ih (cancel_two_mod_fq hodd h)

private theorem ite_eq_left_fq {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) :
    (if p then a else b) = a := by
  split <;> first | rfl | contradiction

private theorem ite_eq_right_fq {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  split <;> first | rfl | contradiction

private theorem sub_if_eq_mod {a b m : Nat} (ha : a < m) (hb : b < m) :
    (if b ≤ a then a - b else a + m - b) = (a + m - b) % m := by
  by_cases h : b ≤ a
  · rw [ite_eq_left_fq h]
    have hlt : a - b < m := by omega
    have heq : a + m - b = (a - b) + m := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  · rw [ite_eq_right_fq h]
    have hlt : a + m - b < m := by omega
    exact (Nat.mod_eq_of_lt hlt).symm

private theorem mod_add_cancel_right {x y c m : Nat} (hm : 0 < m)
    (h : (x + c) % m = (y + c) % m) : x % m = y % m := by
  have hx : x % m < m := Nat.mod_lt x hm
  have hy : y % m < m := Nat.mod_lt y hm
  have hc : c % m < m := Nat.mod_lt c hm
  have h1 : (x % m + c % m) % m = (y % m + c % m) % m := by
    rw [← Nat.add_mod, ← Nat.add_mod]; exact h
  have hdiv : ∀ u : Nat, u < m → (u + c % m) % m =
      if u + c % m < m then u + c % m else u + c % m - m := by
    intro u hu
    by_cases hlt : u + c % m < m
    · rw [ite_eq_left_fq hlt, Nat.mod_eq_of_lt hlt]
    · rw [ite_eq_right_fq hlt]
      have hsub : u + c % m - m < m := by omega
      have heq : u + c % m = (u + c % m - m) + m := by omega
      exact (congrArg (· % m) heq).trans ((Nat.add_mod_right _ m).trans (Nat.mod_eq_of_lt hsub))
  rw [hdiv (x % m) hx, hdiv (y % m) hy] at h1
  by_cases hlt1 : x % m + c % m < m <;> by_cases hlt2 : y % m + c % m < m
  · rw [ite_eq_left_fq hlt1, ite_eq_left_fq hlt2] at h1; omega
  · rw [ite_eq_left_fq hlt1, ite_eq_right_fq hlt2] at h1; omega
  · rw [ite_eq_right_fq hlt1, ite_eq_left_fq hlt2] at h1; omega
  · rw [ite_eq_right_fq hlt1, ite_eq_right_fq hlt2] at h1; omega

private theorem eq_mod_sub_of_add {r a b m : Nat} (hm : 0 < m) (hr : r < m) (hb : b < m)
    (h : (r + b) % m = a % m) : r = (a + m - b) % m := by
  have hadd : ((a + m - b) % m + b) % m = a % m := by
    have heq : a + m - b + b = a + m := by omega
    rw [Nat.mod_add_mod, heq, Nat.add_mod_right]
  have hmod := mod_add_cancel_right hm (h.trans hadd.symm)
  rw [Nat.mod_eq_of_lt hr, Nat.mod_mod] at hmod
  exact hmod

private theorem eq_mod_sub_sq_of_add {r a b m : Nat} (hm : 0 < m) (hr : r < m) (hb : b < m * m)
    (h : (r + b) % m = a % m) : r = (a + m * m - b) % m := by
  have hadd : ((a + m * m - b) % m + b) % m = a % m := by
    have heq : a + m * m - b + b = a + m * m := by omega
    rw [Nat.mod_add_mod, heq, Nat.add_mul_mod_self_right]
  have hmod := mod_add_cancel_right hm (h.trans hadd.symm)
  rw [Nat.mod_eq_of_lt hr, Nat.mod_mod] at hmod
  exact hmod

/-! ## BLS12-381 Base Field `Fq` (Constant-Time Montgomery `U384`) -/

namespace Bls12381

namespace Fq

/-- BLS12-381 base field prime `p` (381 bits, 6 little-endian 64-bit limbs). -/
def p : U384 :=
  ⟨0xb9feffffffffaaab, 0x1eabfffeb153ffff, 0x6730d2a0f6b0f624,
   0x64774b84f38512bf, 0x4b1ba7b6434bacd7, 0x1a0111ea397fe69a⟩

/-- BLS12-381 base field prime as a `Nat`. -/
def pNat : Nat :=
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf * 2 ^ 192 +
  0x6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab

/-- Montgomery parameter `-p⁻¹ mod 2^64`. -/
def n0 : UInt64 := 0x89f3fffcfffcfffd

/-- Montgomery representation of `1`: `R = 2^384 mod p`. -/
def r1 : U384 :=
  ⟨0x760900000002fffd, 0xebf4000bc40c0002, 0x5f48985753c758ba,
   0x77ce585370525745, 0x5c071a97a256ec6d, 0x15f65ec3fa80e493⟩

/-- Precomputed `R² = 2^768 mod p` for Montgomery conversion `toMont`. -/
def r2 : U384 :=
  ⟨0xf4df1f341c341746, 0x0a76e6a609d104f1, 0x8de5476c4c95b6d5,
   0x67eb88a9939d83c0, 0x9a793e85b519952d, 0x11988fe592cae3aa⟩

private def r1Nat : Nat :=
  0x15f65ec3fa80e4935c071a97a256ec6d77ce585370525745 * 2 ^ 192 +
  0x5f48985753c758baebf4000bc40c0002760900000002fffd

private def r2Nat : Nat :=
  0x11988fe592cae3aa9a793e85b519952d67eb88a9939d83c0 * 2 ^ 192 +
  0x8de5476c4c95b6d50a76e6a609d104f1f4df1f341c341746

theorem p_toNat : p.toNat = pNat := by rw [u384_toNat_split]; decide
theorem r1_toNat : r1.toNat = r1Nat := by rw [u384_toNat_split]; decide
theorem r2_toNat : r2.toNat = r2Nat := by rw [u384_toNat_split]; decide
theorem pNat_pos : 0 < pNat := by decide
theorem pNat_odd : pNat % 2 = 1 := by decide
theorem p_n0_spec : (p.l0.toNat * n0.toNat + 1) % 2 ^ 64 = 0 := by decide
theorem r1_lt_pNat : r1.toNat < pNat := by rw [r1_toNat]; decide
theorem r2_lt_pNat : r2.toNat < pNat := by rw [r2_toNat]; decide
theorem u384_one_lt_pNat : U384.one.toNat < pNat := by rw [u384_toNat_split]; decide
theorem u384_zero_toNat : U384.zero.toNat = 0 := by rw [u384_toNat_split]; decide
theorem u384_one_toNat : U384.one.toNat = 1 := by rw [u384_toNat_split]; decide

theorem r1_eq_R_mod : r1.toNat = 2 ^ 384 % pNat := by
  rw [r1_toNat, ← pow2_mul_pow2_fq 128 256 384 rfl]; decide

theorem r2_eq_R2_mod : r2.toNat = 2 ^ 768 % pNat := by
  rw [r2_toNat, ← pow2_mul_pow2_fq 384 384 768 rfl, ← pow2_mul_pow2_fq 128 256 384 rfl]; decide

/-- Canonical representation invariant: reduced modulo `p`. -/
def Canonical (x : U384) : Prop := x.toNat < pNat

/-- Additive identity `0` in Montgomery form. -/
def zero : U384 := U384.zero

/-- Multiplicative identity `1` in Montgomery form (`R mod p`). -/
def one : U384 := r1

/-- Convert a standard integer `a` into Montgomery form (`a * R mod p`). -/
@[inline] def toMont (a : U384) : U384 := toMont384 a r2 p n0

/-- Convert a Montgomery element `x` back to standard form (`x * R⁻¹ mod p`). -/
@[inline] def fromMont (x : U384) : U384 := fromMont384 x p n0

/-- Constant-time field addition `(a + b) mod p`. -/
@[inline] def add (a b : U384) : U384 := U384.addMod a b p

/-- Constant-time field subtraction `(a - b) mod p`. -/
@[inline] def sub (a b : U384) : U384 := U384.subMod a b p

/-- Constant-time field negation `(-a) mod p`. -/
@[inline] def neg (a : U384) : U384 := U384.subMod U384.zero a p

/-- Constant-time Montgomery multiplication `(a * b * R⁻¹) mod p`. -/
@[inline] def mul (a b : U384) : U384 := montMul384 a b p n0

/-- Constant-time 21-multiply Montgomery squaring `(a² * R⁻¹) mod p`. -/
@[inline] def sqr (a : U384) : U384 := montSqr384 a p n0

/-- Mathematical value of a Montgomery element in `[0, p)`. -/
def toVal (x : U384) : Nat := (fromMont x).toNat

theorem toVal_lt (x : U384) : toVal x < pNat := by
  unfold toVal fromMont fromMont384
  have h := (montMul384_spec x U384.one p n0 (p_toNat.symm ▸ u384_one_lt_pNat) p_n0_spec).2
  rwa [p_toNat] at h

theorem toVal_mul_R (x : U384) : (toVal x * 2 ^ 384) % pNat = x.toNat % pNat := by
  unfold toVal fromMont fromMont384
  have h := (montMul384_spec x U384.one p n0 (p_toNat.symm ▸ u384_one_lt_pNat) p_n0_spec).1
  rw [p_toNat, u384_one_toNat, Nat.mul_one] at h
  exact h

theorem canonical_zero : Canonical zero := by
  unfold Canonical zero; rw [u384_zero_toNat]; exact pNat_pos

theorem canonical_one : Canonical one := r1_lt_pNat

theorem canonical_toMont (a : U384) : Canonical (toMont a) := by
  unfold Canonical toMont toMont384
  have h := (montMul384_spec a r2 p n0 (p_toNat.symm ▸ r2_lt_pNat) p_n0_spec).2
  rwa [p_toNat] at h

theorem canonical_fromMont (x : U384) : Canonical (fromMont x) := toVal_lt x

theorem canonical_add {a b : U384} (ha : Canonical a) (hb : Canonical b) :
    Canonical (add a b) := by
  unfold Canonical add
  have h := U384.toNat_addMod a b p (p_toNat.symm ▸ ha) (p_toNat.symm ▸ hb)
  rw [p_toNat] at h
  rw [h]; exact Nat.mod_lt _ pNat_pos

theorem canonical_sub {a b : U384} (ha : Canonical a) (hb : Canonical b) :
    Canonical (sub a b) := by
  unfold Canonical sub
  have h := U384.toNat_subMod a b p (p_toNat.symm ▸ ha) (p_toNat.symm ▸ hb)
  rw [p_toNat] at h
  rw [h, sub_if_eq_mod ha hb]; exact Nat.mod_lt _ pNat_pos

theorem canonical_neg {a : U384} (ha : Canonical a) : Canonical (neg a) :=
  canonical_sub canonical_zero ha

theorem canonical_mul (a : U384) {b : U384} (hb : Canonical b) : Canonical (mul a b) := by
  unfold Canonical mul
  have h := (montMul384_spec a b p n0 (p_toNat.symm ▸ hb) p_n0_spec).2
  rwa [p_toNat] at h

theorem canonical_sqr {a : U384} (ha : Canonical a) : Canonical (sqr a) := by
  unfold Canonical sqr
  have h := (montSqr384_spec a p n0 (p_toNat.symm ▸ ha) p_n0_spec).2
  rwa [p_toNat] at h

theorem eq_of_toVal_eq {a b : U384} (ha : Canonical a) (hb : Canonical b)
    (h : toVal a = toVal b) : a = b := by
  have hmod : a.toNat % pNat = b.toNat % pNat := by
    rw [← toVal_mul_R a, ← toVal_mul_R b, h]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  exact u384_toNat_inj hmod

private theorem zero_of_mul_pow2_mod {x m : Nat} (k : Nat) (hodd : m % 2 = 1)
    (hx : x < m) (h : (x * 2 ^ k) % m = 0) : x = 0 := by
  have h0 : (x * 2 ^ k) % m = (0 * 2 ^ k) % m := by rw [Nat.zero_mul, Nat.zero_mod]; exact h
  have hc := cancel_pow2_mod_fq k hodd h0
  rw [Nat.mod_eq_of_lt hx, Nat.zero_mod] at hc
  exact hc

private theorem one_of_mul_pow2_mod {x m : Nat} (k : Nat) (hodd : m % 2 = 1)
    (hx : x < m) (h1 : 1 < m) (h : (x * 2 ^ k) % m = 2 ^ k % m) : x = 1 := by
  have h0 : (x * 2 ^ k) % m = (1 * 2 ^ k) % m := by rw [Nat.one_mul]; exact h
  have hc := cancel_pow2_mod_fq k hodd h0
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt h1] at hc
  exact hc

private theorem mont_toMont_core {t tv a m : Nat} (k : Nat) (hodd : m % 2 = 1)
    (htv : tv < m)
    (htR : (tv * 2 ^ k) % m = t % m)
    (hm : (t * 2 ^ k) % m = (a * ((2 ^ k * 2 ^ k) % m)) % m) :
    tv = a % m := by
  have hm' : (t * 2 ^ k) % m = ((a * 2 ^ k) * 2 ^ k) % m := by
    rw [hm, Nat.mul_mod_mod, Nat.mul_assoc]
  have htm : t % m = (a * 2 ^ k) % m := cancel_pow2_mod_fq k hodd hm'
  have hc := cancel_pow2_mod_fq k hodd (htR.trans htm)
  rwa [Nat.mod_eq_of_lt htv] at hc

private theorem mont_add_core {r a b rv av bv m : Nat} (k : Nat) (hodd : m % 2 = 1)
    (hrv : rv < m)
    (hrR : (rv * 2 ^ k) % m = r % m)
    (haR : (av * 2 ^ k) % m = a % m)
    (hbR : (bv * 2 ^ k) % m = b % m)
    (hadd : r = (a + b) % m) :
    rv = (av + bv) % m := by
  have hR : (rv * 2 ^ k) % m = ((av + bv) * 2 ^ k) % m := by
    calc (rv * 2 ^ k) % m
        = r % m := hrR
      _ = (a + b) % m := by rw [hadd, Nat.mod_mod]
      _ = (a % m + b % m) % m := Nat.add_mod _ _ _
      _ = ((av * 2 ^ k) % m + (bv * 2 ^ k) % m) % m := by rw [haR, hbR]
      _ = (av * 2 ^ k + bv * 2 ^ k) % m := (Nat.add_mod _ _ _).symm
      _ = ((av + bv) * 2 ^ k) % m := by rw [Nat.add_mul]
  have hc := cancel_pow2_mod_fq k hodd hR
  rwa [Nat.mod_eq_of_lt hrv] at hc

private theorem mont_sub_core {r a b rv av bv m : Nat} (k : Nat) (hm : 0 < m) (hodd : m % 2 = 1)
    (hrv : rv < m) (hbv : bv < m)
    (hrR : (rv * 2 ^ k) % m = r % m)
    (haR : (av * 2 ^ k) % m = a % m)
    (hbR : (bv * 2 ^ k) % m = b % m)
    (hsum : (r + b) % m = a % m) :
    rv = (av + m - bv) % m := by
  have hR : ((rv + bv) * 2 ^ k) % m = (av * 2 ^ k) % m := by
    calc ((rv + bv) * 2 ^ k) % m
        = (rv * 2 ^ k + bv * 2 ^ k) % m := by rw [Nat.add_mul]
      _ = ((rv * 2 ^ k) % m + (bv * 2 ^ k) % m) % m := Nat.add_mod _ _ _
      _ = (r % m + b % m) % m := by rw [hrR, hbR]
      _ = (r + b) % m := (Nat.add_mod _ _ _).symm
      _ = a % m := hsum
      _ = (av * 2 ^ k) % m := haR.symm
  exact eq_mod_sub_of_add hm hrv hbv (cancel_pow2_mod_fq k hodd hR)

private theorem mont_mul_core {r a b rv av bv m : Nat} (k : Nat) (hodd : m % 2 = 1)
    (hrv : rv < m)
    (hrR : (rv * 2 ^ k) % m = r % m)
    (haR : (av * 2 ^ k) % m = a % m)
    (hbR : (bv * 2 ^ k) % m = b % m)
    (hmul : (r * 2 ^ k) % m = (a * b) % m) :
    rv = (av * bv) % m := by
  have hR2 : ((rv * 2 ^ k) * 2 ^ k) % m = (((av * bv) * 2 ^ k) * 2 ^ k) % m := by
    calc ((rv * 2 ^ k) * 2 ^ k) % m
        = ((rv * 2 ^ k) % m * 2 ^ k) % m := (Nat.mod_mul_mod _ _ _).symm
      _ = (r % m * 2 ^ k) % m := by rw [hrR]
      _ = (r * 2 ^ k) % m := Nat.mod_mul_mod _ _ _
      _ = (a * b) % m := hmul
      _ = (a % m * (b % m)) % m := Nat.mul_mod _ _ _
      _ = ((av * 2 ^ k) % m * ((bv * 2 ^ k) % m)) % m := by rw [haR, hbR]
      _ = ((av * 2 ^ k) * (bv * 2 ^ k)) % m := (Nat.mul_mod _ _ _).symm
      _ = (((av * bv) * 2 ^ k) * 2 ^ k) % m := by
          congr 1
          rw [← Nat.mul_assoc (av * 2 ^ k) bv (2 ^ k), Nat.mul_right_comm av (2 ^ k) bv]
  have hR1 := cancel_pow2_mod_fq k hodd hR2
  have hc := cancel_pow2_mod_fq k hodd hR1
  rwa [Nat.mod_eq_of_lt hrv] at hc

theorem toVal_zero : toVal zero = 0 :=
  zero_of_mul_pow2_mod 384 pNat_odd (toVal_lt zero)
    (by rw [toVal_mul_R zero, zero, u384_zero_toNat, Nat.zero_mod])

theorem toVal_one : toVal one = 1 :=
  one_of_mul_pow2_mod 384 pNat_odd (toVal_lt one) (by decide)
    (by rw [toVal_mul_R one, one, Nat.mod_eq_of_lt r1_lt_pNat, r1_eq_R_mod])

theorem toVal_fromMont (x : U384) : (fromMont x).toNat = toVal x := rfl

theorem toVal_toMont (a : U384) : toVal (toMont a) = a.toNat % pNat := by
  have hm := (montMul384_spec a r2 p n0 (p_toNat.symm ▸ r2_lt_pNat) p_n0_spec).1
  rw [p_toNat, r2_eq_R2_mod, ← pow2_mul_pow2_fq 384 384 768 rfl] at hm
  exact mont_toMont_core 384 pNat_odd (toVal_lt (toMont a)) (toVal_mul_R (toMont a)) hm

theorem toVal_add {a b : U384} (ha : Canonical a) (hb : Canonical b) :
    toVal (add a b) = (toVal a + toVal b) % pNat := by
  have hadd := U384.toNat_addMod a b p (p_toNat.symm ▸ ha) (p_toNat.symm ▸ hb)
  rw [p_toNat] at hadd
  exact mont_add_core 384 pNat_odd (toVal_lt (add a b))
    (toVal_mul_R (add a b)) (toVal_mul_R a) (toVal_mul_R b) hadd

theorem toVal_sub {a b : U384} (ha : Canonical a) (hb : Canonical b) :
    toVal (sub a b) = (toVal a + pNat - toVal b) % pNat := by
  have hsub := U384.toNat_subMod a b p (p_toNat.symm ▸ ha) (p_toNat.symm ▸ hb)
  rw [p_toNat] at hsub
  have hsum : ((sub a b).toNat + b.toNat) % pNat = a.toNat % pNat := by
    have hbLt : b.toNat < pNat := hb
    unfold sub; rw [hsub, sub_if_eq_mod ha hb, Nat.mod_add_mod]
    have heq : a.toNat + pNat - b.toNat + b.toNat = a.toNat + pNat := by omega
    rw [heq, Nat.add_mod_right]
  exact mont_sub_core 384 pNat_pos pNat_odd (toVal_lt (sub a b)) (toVal_lt b)
    (toVal_mul_R (sub a b)) (toVal_mul_R a) (toVal_mul_R b) hsum

theorem toVal_neg {a : U384} (ha : Canonical a) :
    toVal (neg a) = (pNat - toVal a) % pNat := by
  have h := toVal_sub canonical_zero ha
  rw [toVal_zero, Nat.zero_add] at h
  exact h

theorem toVal_mul (a : U384) {b : U384} (hb : Canonical b) :
    toVal (mul a b) = (toVal a * toVal b) % pNat := by
  have hm := (montMul384_spec a b p n0 (p_toNat.symm ▸ hb) p_n0_spec).1
  rw [p_toNat] at hm
  exact mont_mul_core 384 pNat_odd (toVal_lt (mul a b))
    (toVal_mul_R (mul a b)) (toVal_mul_R a) (toVal_mul_R b) hm

theorem toVal_sqr {a : U384} (ha : Canonical a) :
    toVal (sqr a) = (toVal a * toVal a) % pNat := by
  have hm := (montSqr384_spec a p n0 (p_toNat.symm ▸ ha) p_n0_spec).1
  rw [p_toNat] at hm
  exact mont_mul_core 384 pNat_odd (toVal_lt (sqr a))
    (toVal_mul_R (sqr a)) (toVal_mul_R a) (toVal_mul_R a) hm

theorem sqr_eq_mul {a : U384} (ha : Canonical a) : sqr a = mul a a :=
  eq_of_toVal_eq (canonical_sqr ha) (canonical_mul a ha)
    ((toVal_sqr ha).trans (toVal_mul a ha).symm)

end Fq

/-! ## BLS12-381 Quadratic Extension `Fq2 = Fq[u] / (u² + 1)` -/

/-- Element `c0 + c1 * u` of `Fq2 = Fq[u] / (u² + 1)` with Montgomery `Fq` coordinates. -/
structure Fq2 where
  c0 : U384
  c1 : U384
  deriving Repr, DecidableEq, BEq

namespace Fq2

/-- Both coordinates reduced modulo `Fq.p`. -/
def Canonical (a : Fq2) : Prop := Fq.Canonical a.c0 ∧ Fq.Canonical a.c1

def zero : Fq2 := ⟨Fq.zero, Fq.zero⟩
def one : Fq2 := ⟨Fq.one, Fq.zero⟩
def ofBase (x : U384) : Fq2 := ⟨x, Fq.zero⟩

@[inline] def add (a b : Fq2) : Fq2 := ⟨Fq.add a.c0 b.c0, Fq.add a.c1 b.c1⟩
@[inline] def sub (a b : Fq2) : Fq2 := ⟨Fq.sub a.c0 b.c0, Fq.sub a.c1 b.c1⟩
@[inline] def neg (a : Fq2) : Fq2 := ⟨Fq.neg a.c0, Fq.neg a.c1⟩
@[inline] def conj (a : Fq2) : Fq2 := ⟨a.c0, Fq.neg a.c1⟩

/-- Karatsuba 3-multiply `Fq2` multiplication over `Fq[u] / (u² + 1)`. -/
def mul (a b : Fq2) : Fq2 :=
  let v0 := Fq.mul a.c0 b.c0
  let v1 := Fq.mul a.c1 b.c1
  let r0 := Fq.sub v0 v1
  let r1 := Fq.sub (Fq.sub (Fq.mul (Fq.add a.c0 a.c1) (Fq.add b.c0 b.c1)) v0) v1
  ⟨r0, r1⟩

/-- 2-multiply complex squaring over `Fq[u] / (u² + 1)`:
`r0 = (c0 + c1) * (c0 - c1)`, `r1 = 2 * c0 * c1`. -/
def sqr (a : Fq2) : Fq2 :=
  let ab := Fq.mul a.c0 a.c1
  let r0 := Fq.mul (Fq.add a.c0 a.c1) (Fq.sub a.c0 a.c1)
  let r1 := Fq.add ab ab
  ⟨r0, r1⟩

/-- Field norm `N(c0 + c1 * u) = c0² + c1² ∈ Fq` using 21-multiply `Fq.sqr`. -/
def norm (a : Fq2) : U384 :=
  Fq.add (Fq.sqr a.c0) (Fq.sqr a.c1)

theorem canonical_zero : Canonical zero := ⟨Fq.canonical_zero, Fq.canonical_zero⟩
theorem canonical_one : Canonical one := ⟨Fq.canonical_one, Fq.canonical_zero⟩
theorem canonical_ofBase {x : U384} (hx : Fq.Canonical x) : Canonical (ofBase x) :=
  ⟨hx, Fq.canonical_zero⟩

theorem canonical_add {a b : Fq2} (ha : Canonical a) (hb : Canonical b) :
    Canonical (add a b) :=
  ⟨Fq.canonical_add ha.1 hb.1, Fq.canonical_add ha.2 hb.2⟩

theorem canonical_sub {a b : Fq2} (ha : Canonical a) (hb : Canonical b) :
    Canonical (sub a b) :=
  ⟨Fq.canonical_sub ha.1 hb.1, Fq.canonical_sub ha.2 hb.2⟩

theorem canonical_neg {a : Fq2} (ha : Canonical a) : Canonical (neg a) :=
  ⟨Fq.canonical_neg ha.1, Fq.canonical_neg ha.2⟩

theorem canonical_conj {a : Fq2} (ha : Canonical a) : Canonical (conj a) :=
  ⟨ha.1, Fq.canonical_neg ha.2⟩

theorem canonical_mul {a b : Fq2} (_ha : Canonical a) (hb : Canonical b) :
    Canonical (mul a b) := by
  unfold mul Canonical; dsimp only
  have hv0 := Fq.canonical_mul a.c0 hb.1
  have hv1 := Fq.canonical_mul a.c1 hb.2
  have hs := Fq.canonical_mul (Fq.add a.c0 a.c1) (Fq.canonical_add hb.1 hb.2)
  exact ⟨Fq.canonical_sub hv0 hv1, Fq.canonical_sub (Fq.canonical_sub hs hv0) hv1⟩

theorem canonical_sqr {a : Fq2} (ha : Canonical a) : Canonical (sqr a) := by
  unfold sqr Canonical; dsimp only
  have hab := Fq.canonical_mul a.c0 ha.2
  exact ⟨Fq.canonical_mul (Fq.add a.c0 a.c1) (Fq.canonical_sub ha.1 ha.2),
         Fq.canonical_add hab hab⟩

theorem canonical_norm {a : Fq2} (ha : Canonical a) : Fq.Canonical (norm a) :=
  Fq.canonical_add (Fq.canonical_sqr ha.1) (Fq.canonical_sqr ha.2)

theorem eq_of_toVal_eq {a b : Fq2} (ha : Canonical a) (hb : Canonical b)
    (h0 : Fq.toVal a.c0 = Fq.toVal b.c0) (h1 : Fq.toVal a.c1 = Fq.toVal b.c1) : a = b := by
  cases a; cases b
  dsimp only at h0 h1
  congr 1
  · exact Fq.eq_of_toVal_eq ha.1 hb.1 h0
  · exact Fq.eq_of_toVal_eq ha.2 hb.2 h1

theorem toVal_add {a b : Fq2} (ha : Canonical a) (hb : Canonical b) :
    Fq.toVal (add a b).c0 = (Fq.toVal a.c0 + Fq.toVal b.c0) % Fq.pNat ∧
    Fq.toVal (add a b).c1 = (Fq.toVal a.c1 + Fq.toVal b.c1) % Fq.pNat :=
  ⟨Fq.toVal_add ha.1 hb.1, Fq.toVal_add ha.2 hb.2⟩

theorem toVal_sub {a b : Fq2} (ha : Canonical a) (hb : Canonical b) :
    Fq.toVal (sub a b).c0 = (Fq.toVal a.c0 + Fq.pNat - Fq.toVal b.c0) % Fq.pNat ∧
    Fq.toVal (sub a b).c1 = (Fq.toVal a.c1 + Fq.pNat - Fq.toVal b.c1) % Fq.pNat :=
  ⟨Fq.toVal_sub ha.1 hb.1, Fq.toVal_sub ha.2 hb.2⟩

theorem toVal_neg {a : Fq2} (ha : Canonical a) :
    Fq.toVal (neg a).c0 = (Fq.pNat - Fq.toVal a.c0) % Fq.pNat ∧
    Fq.toVal (neg a).c1 = (Fq.pNat - Fq.toVal a.c1) % Fq.pNat :=
  ⟨Fq.toVal_neg ha.1, Fq.toVal_neg ha.2⟩

theorem toVal_conj {a : Fq2} (ha : Canonical a) :
    Fq.toVal (conj a).c0 = Fq.toVal a.c0 ∧
    Fq.toVal (conj a).c1 = (Fq.pNat - Fq.toVal a.c1) % Fq.pNat :=
  ⟨rfl, Fq.toVal_neg ha.2⟩

private theorem prod_lt_sq {x y m : Nat} (hx : x < m) (hy : y < m) : x * y < m * m :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left x (Nat.le_of_lt hy))
    (Nat.mul_lt_mul_of_pos_right hx (Nat.lt_of_le_of_lt (Nat.zero_le y) hy))

private theorem karatsuba_c1_mod {a0 a1 b0 b1 m : Nat} (hm : 0 < m) :
    let v0 := (a0 * b0) % m
    let v1 := (a1 * b1) % m
    let w := (((a0 + a1) % m) * ((b0 + b1) % m)) % m
    (((w + m - v0) % m) + m - v1) % m = (a0 * b1 + a1 * b0) % m := by
  intro v0 v1 w
  have hv0 : v0 < m := Nat.mod_lt _ hm
  have hv1 : v1 < m := Nat.mod_lt _ hm
  have hw : w = ((a0 + a1) * (b0 + b1)) % m := by
    show (((a0 + a1) % m) * ((b0 + b1) % m)) % m = _
    exact (Nat.mul_mod _ _ _).symm
  have h1 : ((((w + m - v0) % m) + m - v1) % m + (v0 + v1)) % m = w % m := by
    have ha : ((w + m - v0) % m + m - v1) + v1 = (w + m - v0) % m + m := by omega
    have hb : (w + m - v0) + v0 = w + m := by omega
    calc ((((w + m - v0) % m) + m - v1) % m + (v0 + v1)) % m
        = ((((w + m - v0) % m) + m - v1) + (v0 + v1)) % m := Nat.mod_add_mod _ _ _
      _ = (((w + m - v0) % m + m - v1 + v1) + v0) % m := by
          congr 1; rw [Nat.add_comm v0 v1, Nat.add_assoc]
      _ = (((w + m - v0) % m + m) + v0) % m := by rw [ha]
      _ = (((w + m - v0) % m + m) % m + v0) % m := (Nat.mod_add_mod _ _ _).symm
      _ = ((w + m - v0) % m + v0) % m := by rw [Nat.add_mod_right, Nat.mod_mod]
      _ = (w + m - v0 + v0) % m := Nat.mod_add_mod _ _ _
      _ = (w + m) % m := by rw [hb]
      _ = w % m := Nat.add_mod_right _ _
  have h2 : ((((w + m - v0) % m) + m - v1) % m + (a0 * b0 + a1 * b1)) % m =
      ((a0 * b1 + a1 * b0) + (a0 * b0 + a1 * b1)) % m := by
    have hvv : (v0 + v1) % m = (a0 * b0 + a1 * b1) % m := (Nat.add_mod _ _ _).symm
    have hmul : (a0 + a1) * (b0 + b1) = (a0 * b1 + a1 * b0) + (a0 * b0 + a1 * b1) := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    calc ((((w + m - v0) % m) + m - v1) % m + (a0 * b0 + a1 * b1)) % m
        = ((((w + m - v0) % m) + m - v1) % m + (a0 * b0 + a1 * b1) % m) % m :=
          (Nat.add_mod_mod _ _ _).symm
      _ = ((((w + m - v0) % m) + m - v1) % m + (v0 + v1) % m) % m := by rw [hvv]
      _ = ((((w + m - v0) % m) + m - v1) % m + (v0 + v1)) % m := Nat.add_mod_mod _ _ _
      _ = w % m := h1
      _ = ((a0 + a1) * (b0 + b1)) % m := by rw [hw, Nat.mod_mod]
      _ = ((a0 * b1 + a1 * b0) + (a0 * b0 + a1 * b1)) % m := by rw [hmul]
  have hc := mod_add_cancel_right hm h2
  rwa [Nat.mod_mod] at hc

theorem toVal_mul {a b : Fq2} (ha : Canonical a) (hb : Canonical b) :
    Fq.toVal (mul a b).c0 =
      (Fq.toVal a.c0 * Fq.toVal b.c0 + Fq.pNat * Fq.pNat -
        Fq.toVal a.c1 * Fq.toVal b.c1) % Fq.pNat ∧
    Fq.toVal (mul a b).c1 =
      (Fq.toVal a.c0 * Fq.toVal b.c1 + Fq.toVal a.c1 * Fq.toVal b.c0) % Fq.pNat := by
  unfold mul; dsimp only
  have hv0C := Fq.canonical_mul a.c0 hb.1
  have hv1C := Fq.canonical_mul a.c1 hb.2
  have haAddC := Fq.canonical_add ha.1 ha.2
  have hbAddC := Fq.canonical_add hb.1 hb.2
  have hwC := Fq.canonical_mul (Fq.add a.c0 a.c1) hbAddC
  have hv0 := Fq.toVal_mul a.c0 hb.1
  have hv1 := Fq.toVal_mul a.c1 hb.2
  have hw := Fq.toVal_mul (Fq.add a.c0 a.c1) hbAddC
  rw [Fq.toVal_add ha.1 ha.2, Fq.toVal_add hb.1 hb.2] at hw
  constructor
  · rw [Fq.toVal_sub hv0C hv1C, hv0, hv1]
    have hlt : Fq.toVal a.c1 * Fq.toVal b.c1 < Fq.pNat * Fq.pNat :=
      prod_lt_sq (Fq.toVal_lt a.c1) (Fq.toVal_lt b.c1)
    apply eq_mod_sub_sq_of_add Fq.pNat_pos (Nat.mod_lt _ Fq.pNat_pos) hlt
    have hv1lt : Fq.toVal a.c1 * Fq.toVal b.c1 % Fq.pNat < Fq.pNat := Nat.mod_lt _ Fq.pNat_pos
    have hsum : (Fq.toVal a.c0 * Fq.toVal b.c0 % Fq.pNat + Fq.pNat -
        Fq.toVal a.c1 * Fq.toVal b.c1 % Fq.pNat) +
        Fq.toVal a.c1 * Fq.toVal b.c1 % Fq.pNat =
        Fq.toVal a.c0 * Fq.toVal b.c0 % Fq.pNat + Fq.pNat := by omega
    calc ((Fq.toVal a.c0 * Fq.toVal b.c0 % Fq.pNat + Fq.pNat -
            Fq.toVal a.c1 * Fq.toVal b.c1 % Fq.pNat) % Fq.pNat +
          Fq.toVal a.c1 * Fq.toVal b.c1) % Fq.pNat
        = ((Fq.toVal a.c0 * Fq.toVal b.c0 % Fq.pNat + Fq.pNat -
            Fq.toVal a.c1 * Fq.toVal b.c1 % Fq.pNat) % Fq.pNat +
          Fq.toVal a.c1 * Fq.toVal b.c1 % Fq.pNat) % Fq.pNat := (Nat.add_mod_mod _ _ _).symm
      _ = ((Fq.toVal a.c0 * Fq.toVal b.c0 % Fq.pNat + Fq.pNat -
            Fq.toVal a.c1 * Fq.toVal b.c1 % Fq.pNat) +
          Fq.toVal a.c1 * Fq.toVal b.c1 % Fq.pNat) % Fq.pNat := Nat.mod_add_mod _ _ _
      _ = (Fq.toVal a.c0 * Fq.toVal b.c0 % Fq.pNat + Fq.pNat) % Fq.pNat := by rw [hsum]
      _ = Fq.toVal a.c0 * Fq.toVal b.c0 % Fq.pNat := by rw [Nat.add_mod_right, Nat.mod_mod]
  · rw [Fq.toVal_sub (Fq.canonical_sub hwC hv0C) hv1C, Fq.toVal_sub hwC hv0C, hw, hv0, hv1]
    exact karatsuba_c1_mod Fq.pNat_pos

private theorem complex_sqr_nat {x y m : Nat} (hy : y < m) :
    (x + y) * (x + m - y) + y * y = x * x + (x + y) * m := by
  have h1 : (x + y) * (x + m - y) + (x + y) * y = (x + y) * (x + m) := by
    rw [← Nat.mul_add]; congr 1; omega
  have h2 : (x + y) * (x + m) = x * x + x * y + (x + y) * m := by
    simp only [Nat.add_mul, Nat.mul_add]; rw [Nat.mul_comm y x]
  have h3 : (x + y) * y = x * y + y * y := Nat.add_mul x y y
  omega

theorem toVal_sqr {a : Fq2} (ha : Canonical a) :
    Fq.toVal (sqr a).c0 =
      (Fq.toVal a.c0 * Fq.toVal a.c0 + Fq.pNat * Fq.pNat -
        Fq.toVal a.c1 * Fq.toVal a.c1) % Fq.pNat ∧
    Fq.toVal (sqr a).c1 =
      (2 * Fq.toVal a.c0 * Fq.toVal a.c1) % Fq.pNat := by
  unfold sqr; dsimp only
  have habC := Fq.canonical_mul a.c0 ha.2
  have hsubC := Fq.canonical_sub ha.1 ha.2
  constructor
  · rw [Fq.toVal_mul (Fq.add a.c0 a.c1) hsubC, Fq.toVal_add ha.1 ha.2, Fq.toVal_sub ha.1 ha.2]
    have hlt : Fq.toVal a.c1 * Fq.toVal a.c1 < Fq.pNat * Fq.pNat :=
      prod_lt_sq (Fq.toVal_lt a.c1) (Fq.toVal_lt a.c1)
    apply eq_mod_sub_sq_of_add Fq.pNat_pos (Nat.mod_lt _ Fq.pNat_pos) hlt
    calc (((Fq.toVal a.c0 + Fq.toVal a.c1) % Fq.pNat *
            ((Fq.toVal a.c0 + Fq.pNat - Fq.toVal a.c1) % Fq.pNat)) % Fq.pNat +
          Fq.toVal a.c1 * Fq.toVal a.c1) % Fq.pNat
        = (((Fq.toVal a.c0 + Fq.toVal a.c1) *
            (Fq.toVal a.c0 + Fq.pNat - Fq.toVal a.c1)) % Fq.pNat +
          Fq.toVal a.c1 * Fq.toVal a.c1) % Fq.pNat := by rw [← Nat.mul_mod]
      _ = ((Fq.toVal a.c0 + Fq.toVal a.c1) *
            (Fq.toVal a.c0 + Fq.pNat - Fq.toVal a.c1) +
          Fq.toVal a.c1 * Fq.toVal a.c1) % Fq.pNat := Nat.mod_add_mod _ _ _
      _ = (Fq.toVal a.c0 * Fq.toVal a.c0 +
          (Fq.toVal a.c0 + Fq.toVal a.c1) * Fq.pNat) % Fq.pNat := by
          rw [complex_sqr_nat (Fq.toVal_lt a.c1)]
      _ = (Fq.toVal a.c0 * Fq.toVal a.c0) % Fq.pNat := Nat.add_mul_mod_self_right _ _ _
  · rw [Fq.toVal_add habC habC, Fq.toVal_mul a.c0 ha.2, ← Nat.add_mod]
    congr 1; rw [Nat.two_mul, Nat.add_mul]

theorem sqr_eq_mul {a : Fq2} (ha : Canonical a) : sqr a = mul a a := by
  have ⟨hs0, hs1⟩ := toVal_sqr ha
  have ⟨hm0, hm1⟩ := toVal_mul ha ha
  apply eq_of_toVal_eq (canonical_sqr ha) (canonical_mul ha ha)
  · exact hs0.trans hm0.symm
  · rw [hs1, hm1]; congr 1
    rw [Nat.two_mul, Nat.add_mul, Nat.mul_comm (Fq.toVal a.c1) (Fq.toVal a.c0)]

theorem toVal_norm {a : Fq2} (ha : Canonical a) :
    Fq.toVal (norm a) =
      (Fq.toVal a.c0 * Fq.toVal a.c0 + Fq.toVal a.c1 * Fq.toVal a.c1) % Fq.pNat := by
  unfold norm
  rw [Fq.toVal_add (Fq.canonical_sqr ha.1) (Fq.canonical_sqr ha.2),
      Fq.toVal_sqr ha.1, Fq.toVal_sqr ha.2, ← Nat.add_mod]

theorem mul_comm {a b : Fq2} (ha : Canonical a) (hb : Canonical b) : mul a b = mul b a := by
  have ⟨h10, h11⟩ := toVal_mul ha hb
  have ⟨h20, h21⟩ := toVal_mul hb ha
  apply eq_of_toVal_eq (canonical_mul ha hb) (canonical_mul hb ha)
  · rw [h10, h20, Nat.mul_comm (Fq.toVal a.c0) (Fq.toVal b.c0),
        Nat.mul_comm (Fq.toVal a.c1) (Fq.toVal b.c1)]
  · rw [h11, h21, Nat.mul_comm (Fq.toVal a.c0) (Fq.toVal b.c1),
        Nat.mul_comm (Fq.toVal a.c1) (Fq.toVal b.c0), Nat.add_comm]

theorem mul_conj_eq_norm {a : Fq2} (ha : Canonical a) : mul a (conj a) = ofBase (norm a) := by
  have hcj := canonical_conj ha
  have ⟨hm0, hm1⟩ := toVal_mul ha hcj
  have ⟨hc0, hc1⟩ := toVal_conj ha
  apply eq_of_toVal_eq (canonical_mul ha hcj) (canonical_ofBase (canonical_norm ha))
  · rw [hm0, hc0, hc1]; unfold ofBase; dsimp only; rw [toVal_norm ha]
    have hy : Fq.toVal a.c1 < Fq.pNat := Fq.toVal_lt a.c1
    have hlt : Fq.toVal a.c1 * ((Fq.pNat - Fq.toVal a.c1) % Fq.pNat) < Fq.pNat * Fq.pNat :=
      prod_lt_sq hy (Nat.mod_lt _ Fq.pNat_pos)
    have hsub :
        (Fq.toVal a.c0 * Fq.toVal a.c0 + Fq.pNat * Fq.pNat -
          Fq.toVal a.c1 * ((Fq.pNat - Fq.toVal a.c1) % Fq.pNat)) % Fq.pNat =
        (Fq.toVal a.c0 * Fq.toVal a.c0 + Fq.toVal a.c1 * Fq.toVal a.c1) % Fq.pNat := by
      have hadd :
          ((Fq.toVal a.c0 * Fq.toVal a.c0 + Fq.toVal a.c1 * Fq.toVal a.c1) % Fq.pNat +
            Fq.toVal a.c1 * ((Fq.pNat - Fq.toVal a.c1) % Fq.pNat)) % Fq.pNat =
          (Fq.toVal a.c0 * Fq.toVal a.c0) % Fq.pNat := by
        calc ((Fq.toVal a.c0 * Fq.toVal a.c0 + Fq.toVal a.c1 * Fq.toVal a.c1) % Fq.pNat +
              Fq.toVal a.c1 * ((Fq.pNat - Fq.toVal a.c1) % Fq.pNat)) % Fq.pNat
            = ((Fq.toVal a.c0 * Fq.toVal a.c0 + Fq.toVal a.c1 * Fq.toVal a.c1) +
              (Fq.toVal a.c1 * ((Fq.pNat - Fq.toVal a.c1) % Fq.pNat)) % Fq.pNat) % Fq.pNat := by
              rw [Nat.mod_add_mod, Nat.add_mod_mod]
          _ = ((Fq.toVal a.c0 * Fq.toVal a.c0 + Fq.toVal a.c1 * Fq.toVal a.c1) +
              (Fq.toVal a.c1 * (Fq.pNat - Fq.toVal a.c1)) % Fq.pNat) % Fq.pNat := by
              rw [Nat.mul_mod_mod]
          _ = (Fq.toVal a.c0 * Fq.toVal a.c0 +
              (Fq.toVal a.c1 * Fq.toVal a.c1 + Fq.toVal a.c1 * (Fq.pNat - Fq.toVal a.c1))) %
              Fq.pNat := by
              rw [Nat.add_mod_mod, Nat.add_assoc]
          _ = (Fq.toVal a.c0 * Fq.toVal a.c0 + Fq.toVal a.c1 * Fq.pNat) % Fq.pNat := by
              have hcancel : Fq.toVal a.c1 + (Fq.pNat - Fq.toVal a.c1) = Fq.pNat := by omega
              rw [← Nat.mul_add, hcancel]
          _ = (Fq.toVal a.c0 * Fq.toVal a.c0) % Fq.pNat := Nat.add_mul_mod_self_right _ _ _
      exact (eq_mod_sub_sq_of_add Fq.pNat_pos (Nat.mod_lt _ Fq.pNat_pos) hlt hadd).symm
    exact hsub
  · rw [hm1, hc0, hc1]; unfold ofBase; dsimp only; rw [Fq.toVal_zero]
    have hy : Fq.toVal a.c1 < Fq.pNat := Fq.toVal_lt a.c1
    calc (Fq.toVal a.c0 * ((Fq.pNat - Fq.toVal a.c1) % Fq.pNat) +
          Fq.toVal a.c1 * Fq.toVal a.c0) % Fq.pNat
        = ((Fq.toVal a.c0 * ((Fq.pNat - Fq.toVal a.c1) % Fq.pNat)) % Fq.pNat +
          Fq.toVal a.c1 * Fq.toVal a.c0) % Fq.pNat := (Nat.mod_add_mod _ _ _).symm
      _ = ((Fq.toVal a.c0 * (Fq.pNat - Fq.toVal a.c1)) % Fq.pNat +
          Fq.toVal a.c1 * Fq.toVal a.c0) % Fq.pNat := by rw [Nat.mul_mod_mod]
      _ = (Fq.toVal a.c0 * (Fq.pNat - Fq.toVal a.c1) +
          Fq.toVal a.c0 * Fq.toVal a.c1) % Fq.pNat := by
          rw [Nat.mod_add_mod, Nat.mul_comm (Fq.toVal a.c1) (Fq.toVal a.c0)]
      _ = (Fq.toVal a.c0 * Fq.pNat) % Fq.pNat := by
          have hcancel : (Fq.pNat - Fq.toVal a.c1) + Fq.toVal a.c1 = Fq.pNat := by omega
          rw [← Nat.mul_add, hcancel]
      _ = 0 := Nat.mul_mod_left _ _

end Fq2

end Bls12381

end IxMP.Field
