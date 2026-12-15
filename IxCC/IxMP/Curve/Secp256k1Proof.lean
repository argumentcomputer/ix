import IxMP.Curve.Secp256k1
import IxMP.Fixed.Proof
import IxMP.Fixed.ProofSqr256
import IxMP.Hash.Sha2Proof

/-!
# Soundness & Security Proofs for Secp256k1 & BIP-340 (`IxMP.Curve.Secp256k1Proof`)

Formal refinement and security proofs for `IxMP.Curve.Secp256k1`:

- **Base field `GF(p)` (`p = 2^256 - 2^32 - 977`)**: `Fp.reduce512_spec`, `Fp.toNat_add`,
  `Fp.toNat_sub`, `Fp.toNat_neg`, `Fp.toNat_mul`, `Fp.toNat_sqr`, `Fp.canonical_inv`,
  `Fp.canonical_sqrt`, `Fp.isEven_iff`.
- **Curve invariants**: `isOnCurveAffine_G`, `SecpPoint.canonical_{O,G,neg,ctSelect,add,dbl,
  scalarMul}`, and `liftX_even_and_on_curve` (x-only decompression yields canonical even `y`
  satisfying `y² ≡ x³ + 7 (mod p)`).
- **BIP-340 Schnorr structural & rejection guarantees**: `bip340Sign_size`,
  `bip340Verify_rejects_bad_size`, `bip340Verify_rejects_r_ge_p`, `bip340Verify_rejects_s_ge_n`.
-/

set_option autoImplicit false

namespace IxMP.Curve.Secp256k1

open IxMP.Fixed
open IxMP.Hash.Sha2

/-! ## Secp256k1 Constants & Pure-`Nat` Helpers -/

theorem secpP_toNat : secpP.toNat = secpPNat := by
  unfold secpP secpPNat U256.toNat; decide

theorem secpP_pos : 0 < secpPNat := by
  unfold secpPNat; decide

theorem secpP_odd : secpPNat % 2 = 1 := by
  unfold secpPNat; decide

theorem secpK_toNat : secpK.toNat = 2 ^ 32 + 977 := by
  unfold secpK; decide

theorem secpN_toNat : secpN.toNat = secpNNat := by
  unfold secpN secpNNat U256.toNat; decide

theorem b7_toNat : Fp.b7.toNat = 7 := by
  unfold Fp.b7 U256.toNat; decide

theorem b21_toNat : Fp.b21.toNat = 21 := by
  unfold Fp.b21 U256.toNat; decide

private theorem pow256_eq_p_add_k : 2 ^ 256 = secpPNat + secpK.toNat := by
  rw [secpK_toNat]; unfold secpPNat; omega

private theorem pow256_lt_two_p : 2 ^ 256 < 2 * secpPNat := by
  have h := pow256_eq_p_add_k
  have hk : secpK.toNat < secpPNat := by rw [secpK_toNat]; unfold secpPNat; decide
  omega

private theorem u64_zero_or_one {x : UInt64} (h : x.toNat ≤ 1) : x = 0 ∨ x = 1 := by
  have hz : (0 : UInt64).toNat = 0 := rfl
  have ho : (1 : UInt64).toNat = 1 := rfl
  by_cases h0 : x.toNat = 0
  · left; exact UInt64.toNat_inj.mp (by rw [hz]; exact h0)
  · right; exact UInt64.toNat_inj.mp (by rw [ho]; omega)

private theorem u256_zero23_toNat (a b : UInt64) :
    (U256.mk a b 0 0).toNat = a.toNat + b.toNat * 2 ^ 64 := by
  unfold U256.toNat; dsimp only
  have hz : (0 : UInt64).toNat = 0 := rfl
  rw [hz]; omega

private theorem u256_of_u64_toNat (a : UInt64) : (U256.mk a 0 0 0).toNat = a.toNat := by
  rw [u256_zero23_toNat]
  have hz : (0 : UInt64).toNat = 0 := rfl
  rw [hz, Nat.zero_mul, Nat.add_zero]

private theorem pow2_mul_pow2_c (a b c : Nat) (h : a + b = c) :
    (2 ^ a : Nat) * 2 ^ b = 2 ^ c := by
  subst h; exact (Nat.pow_add 2 a b).symm

private theorem mul_shift_eq_c (a b c : Nat) {x : Nat} (h : a + b = c) :
    x * 2 ^ a * 2 ^ b = x * 2 ^ c := by
  rw [Nat.mul_assoc, pow2_mul_pow2_c a b c h]

private theorem u512_toNat_split (x : U512) :
    x.toNat =
      (U256.mk x.l0 x.l1 x.l2 x.l3).toNat +
      (U256.mk x.l4 x.l5 x.l6 x.l7).toNat * 2 ^ 256 := by
  unfold U512.toNat U256.toNat; dsimp only
  have e64 : ∀ a, a * 2 ^ 64 * 2 ^ 256 = a * 2 ^ 320 := fun _ => mul_shift_eq_c 64 256 320 rfl
  have e128 : ∀ a, a * 2 ^ 128 * 2 ^ 256 = a * 2 ^ 384 := fun _ => mul_shift_eq_c 128 256 384 rfl
  have e192 : ∀ a, a * 2 ^ 192 * 2 ^ 256 = a * 2 ^ 448 := fun _ => mul_shift_eq_c 192 256 448 rfl
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, e64, e128, e192]
  ac_rfl

private theorem mod_fold256 (a b : Nat) :
    (a + b * 2 ^ 256) % secpPNat = (a + b * secpK.toNat) % secpPNat := by
  rw [pow256_eq_p_add_k, Nat.mul_add, ← Nat.add_assoc, Nat.add_right_comm a,
    Nat.add_mul_mod_self_right]

private theorem c4_le_k {s c lo hi K B : Nat}
    (h : s + c * B = lo + K * hi) (hlo : lo < B) (hhi : hi < B) : c ≤ K := by
  by_cases hgt : K + 1 ≤ c
  · exfalso
    have hmul1 : (K + 1) * B ≤ c * B := Nat.mul_le_mul_right B hgt
    have hmul2 : K * (hi + 1) ≤ K * B := Nat.mul_le_mul_left K hhi
    rw [Nat.add_mul, Nat.one_mul] at hmul1
    rw [Nat.mul_add, Nat.mul_one] at hmul2
    omega
  · omega

private theorem c6_eq_zero_secp {u c6 t c5 s c4 K B : Nat}
    (hB : K * K + K < B) (hs : s < B) (htLt : t < B) (hc4 : c4 ≤ K) (hc5 : c5 ≤ 1)
    (ht : t + c5 * B = s + c4 * K) (hu : u + c6 * B = t + c5 * K) : c6 = 0 := by
  cases c6 with
  | zero => rfl
  | succ k =>
    exfalso
    have hge : B ≤ (k + 1) * B := by rw [Nat.succ_mul]; exact Nat.le_add_left _ _
    cases c5 with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero] at hu; omega
    | succ c5' =>
      have hc50 : c5' = 0 := by omega
      subst hc50
      rw [Nat.one_mul] at ht hu
      have hck : c4 * K ≤ K * K := Nat.mul_le_mul_right K hc4
      omega

private theorem sq_sub_mod (a p : Nat) (h : a ≤ p) :
    (p - a) * (p - a) % p = a * a % p := by
  have hp : p = (p - a) + a := by omega
  have h1 : p * (p - a) = (p - a) * (p - a) + a * (p - a) := by
    rw [← Nat.add_mul, ← hp]
  have h2 : a * p = a * (p - a) + a * a := by
    rw [← Nat.mul_add, ← hp]
  have heq : (p - a) * (p - a) + a * p = p * (p - a) + a * a := by omega
  have hmod := congrArg (· % p) heq
  rw [Nat.add_mul_mod_self_right, Nat.mul_add_mod] at hmod
  exact hmod

/-! ## Secp256k1 Base Field `Fp` Soundness -/

namespace Fp

theorem canonical_zero : Canonical zero := by
  unfold Canonical zero U256.zero U256.toNat secpPNat; decide

theorem canonical_one : Canonical one := by
  unfold Canonical one U256.one U256.toNat secpPNat; decide

theorem canonical_b7 : Canonical b7 := by
  unfold Canonical b7 U256.toNat secpPNat; decide

theorem canonical_b21 : Canonical b21 := by
  unfold Canonical b21 U256.toNat secpPNat; decide

theorem condSubP_toNat (a : U256) :
    (condSubP a).toNat = if a.toNat < secpPNat then a.toNat else a.toNat - secpPNat := by
  unfold condSubP
  have ⟨hsub, hbr⟩ := U256.toNat_subWithBorrow a secpP 0
  rcases hq : U256.subWithBorrow a secpP 0 with ⟨d, br⟩
  rw [hq] at hsub hbr
  dsimp only at hsub hbr ⊢
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz, Nat.add_zero, secpP_toNat] at hsub
  rcases u64_zero_or_one hbr with rfl | rfl
  · have hz0 : (0 : UInt64).toNat = 0 := rfl
    rw [hz0, Nat.zero_mul, Nat.add_zero] at hsub
    have hmask : (0 : UInt64) - 0 = ctMask false := rfl
    rw [hmask, U256.ctSelect_false, ite_eq_right (by omega)]
    omega
  · have ho1 : (1 : UInt64).toNat = 1 := rfl
    rw [ho1, Nat.one_mul] at hsub
    have hdLt := U256.toNat_lt d
    have hmask : (0 : UInt64) - 1 = ctMask true := rfl
    rw [hmask, U256.ctSelect_true, ite_eq_left (by omega)]

theorem condSubP_spec_lt_two_p (a : U256) (ha : a.toNat < 2 * secpPNat) :
    (condSubP a).toNat = a.toNat % secpPNat ∧ Canonical (condSubP a) := by
  unfold Canonical
  rw [condSubP_toNat]
  by_cases hlt : a.toNat < secpPNat
  · rw [ite_eq_left hlt, Nat.mod_eq_of_lt hlt]; exact ⟨rfl, hlt⟩
  · rw [ite_eq_right hlt]
    have hrew : a.toNat = (a.toNat - secpPNat) + secpPNat := by omega
    have hltSub : a.toNat - secpPNat < secpPNat := by omega
    refine ⟨?_, hltSub⟩
    conv => rhs; rw [hrew]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hltSub]

/-- Exact Crandall `U512 → U256` reduction soundness modulo `secpPNat`. -/
theorem reduce512_spec (x : U512) :
    (reduce512 x).toNat = x.toNat % secpPNat ∧ Canonical (reduce512 x) := by
  unfold reduce512
  have hrow := U256.mulRow4_spec x.l0 x.l1 x.l2 x.l3 secpK ⟨x.l4, x.l5, x.l6, x.l7⟩
  rcases hr : U256.mulRow4 x.l0 x.l1 x.l2 x.l3 secpK ⟨x.l4, x.l5, x.l6, x.l7⟩ with
    ⟨s0, s1, s2, s3, c4⟩
  rw [hr] at hrow; dsimp only at hrow ⊢
  have hmac := macU64_spec 0 c4 secpK 0
  rcases hm : macU64 0 c4 secpK 0 with ⟨p0, p1⟩
  rw [hm] at hmac; dsimp only at hmac ⊢
  have hz0 : (0 : UInt64).toNat = 0 := rfl
  rw [hz0, Nat.zero_add, Nat.add_zero] at hmac
  have hadd1 := U256.toNat_addWithCarry ⟨s0, s1, s2, s3⟩ ⟨p0, p1, 0, 0⟩ 0
  rcases ha1 : U256.addWithCarry ⟨s0, s1, s2, s3⟩ ⟨p0, p1, 0, 0⟩ 0 with ⟨t, c5⟩
  rw [ha1] at hadd1; dsimp only at hadd1 ⊢
  have hadd2 := U256.toNat_addWithCarry t ⟨c5 * secpK, 0, 0, 0⟩ 0
  rcases ha2 : U256.addWithCarry t ⟨c5 * secpK, 0, 0, 0⟩ 0 with ⟨u, c6⟩
  rw [ha2] at hadd2; dsimp only at hadd2 ⊢
  have hz1 : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz1, Nat.add_zero, u256_zero23_toNat, hmac] at hadd1
  rw [hz1, Nat.add_zero, u256_of_u64_toNat] at hadd2
  have hrow' : (U256.mk s0 s1 s2 s3).toNat + c4.toNat * 2 ^ 256 =
      (U256.mk x.l0 x.l1 x.l2 x.l3).toNat +
      secpK.toNat * (U256.mk x.l4 x.l5 x.l6 x.l7).toNat := hrow
  have hc4 : c4.toNat ≤ secpK.toNat :=
    c4_le_k hrow' (U256.toNat_lt ⟨x.l0, x.l1, x.l2, x.l3⟩)
      (U256.toNat_lt ⟨x.l4, x.l5, x.l6, x.l7⟩)
  have hc5k : (c5 * secpK).toNat = c5.toNat * secpK.toNat := by
    rw [UInt64.toNat_mul]
    have hk : secpK.toNat < 2 ^ 64 := by rw [secpK_toNat]; decide
    have hlt : c5.toNat * secpK.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right secpK.toNat hadd1.2)
        (by rw [Nat.one_mul]; exact hk)
    exact Nat.mod_eq_of_lt hlt
  rw [hc5k] at hadd2
  have hB : secpK.toNat * secpK.toNat + secpK.toNat < 2 ^ 256 := by
    rw [secpK_toNat]; decide
  have hc6 : c6.toNat = 0 :=
    c6_eq_zero_secp hB (U256.toNat_lt ⟨s0, s1, s2, s3⟩) (U256.toNat_lt t)
      hc4 hadd1.2 hadd1.1 hadd2.1
  have huEq : u.toNat = t.toNat + c5.toNat * secpK.toNat := by
    rw [hc6, Nat.zero_mul, Nat.add_zero] at hadd2; exact hadd2.1
  have huMod : u.toNat % secpPNat = x.toNat % secpPNat := by
    calc u.toNat % secpPNat
      _ = (t.toNat + c5.toNat * secpK.toNat) % secpPNat := by rw [huEq]
      _ = (t.toNat + c5.toNat * 2 ^ 256) % secpPNat := (mod_fold256 _ _).symm
      _ = ((U256.mk s0 s1 s2 s3).toNat + c4.toNat * secpK.toNat) % secpPNat := by rw [hadd1.1]
      _ = ((U256.mk s0 s1 s2 s3).toNat + c4.toNat * 2 ^ 256) % secpPNat := (mod_fold256 _ _).symm
      _ = ((U256.mk x.l0 x.l1 x.l2 x.l3).toNat +
            (U256.mk x.l4 x.l5 x.l6 x.l7).toNat * secpK.toNat) % secpPNat := by
        rw [hrow', Nat.mul_comm secpK.toNat]
      _ = ((U256.mk x.l0 x.l1 x.l2 x.l3).toNat +
            (U256.mk x.l4 x.l5 x.l6 x.l7).toNat * 2 ^ 256) % secpPNat := (mod_fold256 _ _).symm
      _ = x.toNat % secpPNat := by rw [← u512_toNat_split]
  have hcond := condSubP_spec_lt_two_p u (Nat.lt_trans (U256.toNat_lt u) pow256_lt_two_p)
  exact ⟨hcond.1.trans huMod, hcond.2⟩

theorem toNat_add {a b : U256} (ha : Canonical a) (hb : Canonical b) :
    (add a b).toNat = (a.toNat + b.toNat) % secpPNat ∧ Canonical (add a b) := by
  unfold Canonical at ha hb ⊢
  unfold add
  have h := U256.toNat_addMod a b secpP (by rw [secpP_toNat]; exact ha)
    (by rw [secpP_toNat]; exact hb)
  rw [secpP_toNat] at h
  exact ⟨h, by rw [h]; exact Nat.mod_lt _ secpP_pos⟩

theorem toNat_sub {a b : U256} (ha : Canonical a) (hb : Canonical b) :
    (sub a b).toNat = (a.toNat + secpPNat - b.toNat) % secpPNat ∧ Canonical (sub a b) := by
  unfold Canonical at ha hb ⊢
  unfold sub
  have h := U256.toNat_subMod a b secpP (by rw [secpP_toNat]; exact ha)
    (by rw [secpP_toNat]; exact hb)
  rw [secpP_toNat] at h
  have hmod : (if b.toNat ≤ a.toNat then a.toNat - b.toNat
      else a.toNat + secpPNat - b.toNat) = (a.toNat + secpPNat - b.toNat) % secpPNat := by
    by_cases hle : b.toNat ≤ a.toNat
    · rw [ite_eq_left hle]
      have hrew : a.toNat + secpPNat - b.toNat = (a.toNat - b.toNat) + secpPNat := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right hle, Nat.mod_eq_of_lt (by omega)]
  rw [hmod] at h
  exact ⟨h, by rw [h]; exact Nat.mod_lt _ secpP_pos⟩

theorem toNat_neg {a : U256} (ha : Canonical a) :
    (neg a).toNat = (secpPNat - a.toNat) % secpPNat ∧ Canonical (neg a) := by
  have h := toNat_sub canonical_zero ha
  have hz : zero.toNat = 0 := by unfold zero U256.zero U256.toNat; decide
  unfold neg
  change (sub zero a).toNat = _ ∧ Canonical (sub zero a)
  rw [hz, Nat.zero_add] at h
  exact h

theorem toNat_mul (a b : U256) :
    (mul a b).toNat = (a.toNat * b.toNat) % secpPNat ∧ Canonical (mul a b) := by
  unfold mul
  have h := reduce512_spec (U256.mul a b)
  rw [U256.toNat_mul] at h
  exact h

theorem toNat_sqr (a : U256) :
    (sqr a).toNat = (a.toNat * a.toNat) % secpPNat ∧ Canonical (sqr a) := by
  unfold sqr
  have h := reduce512_spec (U256.sqr a)
  rw [U256.toNat_sqr] at h
  exact h

theorem canonical_sqrN : ∀ (n : Nat) (a : U256), Canonical a → Canonical (sqrN n a)
  | 0, _, ha => ha
  | n + 1, a, _ => by
    unfold sqrN
    exact canonical_sqrN n (sqr a) (toNat_sqr a).2

theorem canonical_inv (a : U256) : Canonical (inv a) := by
  unfold inv; exact (toNat_mul _ _).2

theorem canonical_sqrt (a : U256) : Canonical (sqrt a) := by
  unfold sqrt; exact canonical_sqrN 2 _ (toNat_mul _ _).2

theorem isEven_iff (a : U256) : isEven a = true ↔ a.toNat % 2 = 0 := by
  unfold isEven
  rw [beq_iff_eq]
  have hmod : a.toNat % 2 = a.l0.toNat % 2 := by
    unfold U256.toNat
    have h64 : (2 ^ 64 : Nat) = 2 * 2 ^ 63 := by decide
    have h128 : (2 ^ 128 : Nat) = 2 * 2 ^ 127 := by decide
    have h192 : (2 ^ 192 : Nat) = 2 * 2 ^ 191 := by decide
    omega
  have hand : (a.l0 &&& 1).toNat = a.l0.toNat % 2 := by
    rw [UInt64.toNat_and]
    have ho : (1 : UInt64).toNat = 1 := rfl
    rw [ho, Nat.and_one_is_mod]
  have hz : (0 : UInt64).toNat = 0 := rfl
  constructor
  · intro h
    have h0 := congrArg UInt64.toNat h
    rw [hand, hz] at h0
    omega
  · intro h
    apply UInt64.toNat_inj.mp
    rw [hand, hz]
    omega

theorem toBytesBE_size (a : U256) : (toBytesBE a).size = 32 := by
  unfold toBytesBE; exact Array.size_ofFn

end Fp

/-! ## Curve Invariants & `liftX` Soundness -/

/-- The official secp256k1 generator `G = (secpGx, secpGy)` lies on `y² = x³ + 7 (mod p)`. -/
theorem isOnCurveAffine_G : isOnCurveAffine secpGx secpGy := by
  unfold isOnCurveAffine Fp.Canonical secpGx secpGy U256.toNat secpPNat
  decide

namespace SecpPoint

theorem canonical_O : Canonical O :=
  ⟨Fp.canonical_zero, Fp.canonical_one, Fp.canonical_zero⟩

theorem canonical_G : Canonical G :=
  ⟨isOnCurveAffine_G.1, isOnCurveAffine_G.2.1, Fp.canonical_one⟩

theorem canonical_neg {P : SecpPoint} (hP : Canonical P) : Canonical (neg P) :=
  ⟨hP.1, (Fp.toNat_neg hP.2.1).2, hP.2.2⟩

theorem canonical_ctSelect {mask : UInt64} (hm : mask = ctMask true ∨ mask = ctMask false)
    {a b : SecpPoint} (ha : Canonical a) (hb : Canonical b) :
    Canonical (ctSelect mask a b) := by
  unfold ctSelect Canonical
  rcases hm with rfl | rfl
  · simp only [U256.ctSelect_true]; exact ha
  · simp only [U256.ctSelect_false]; exact hb

theorem canonical_add (P Q : SecpPoint) : Canonical (add P Q) := by
  unfold add
  exact ⟨(Fp.toNat_sub (Fp.toNat_mul _ _).2 (Fp.toNat_mul _ _).2).2,
    (Fp.toNat_add (Fp.toNat_mul _ _).2 (Fp.toNat_mul _ _).2).2,
    (Fp.toNat_add (Fp.toNat_mul _ _).2 (Fp.toNat_mul _ _).2).2⟩

theorem canonical_dbl (P : SecpPoint) : Canonical (dbl P) := by
  unfold dbl
  exact ⟨(Fp.toNat_add (Fp.toNat_mul _ _).2 (Fp.toNat_mul _ _).2).2,
    (Fp.toNat_add (Fp.toNat_mul _ _).2 (Fp.toNat_mul _ _).2).2,
    (Fp.toNat_mul _ _).2⟩

private theorem ctMaskBit_or (b : UInt64) :
    ctMaskBit b = ctMask true ∨ ctMaskBit b = ctMask false := by
  have hand : (b &&& 1).toNat ≤ 1 := by
    rw [UInt64.toNat_and]
    have ho : (1 : UInt64).toNat = 1 := rfl
    rw [ho, Nat.and_one_is_mod]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  unfold ctMaskBit
  rcases u64_zero_or_one hand with h0 | h1
  · right; rw [h0]; rfl
  · left; rw [h1]; rfl

theorem canonical_scalarMulLoop (k : U256) (P : SecpPoint) :
    ∀ (rem : Nat) (acc : SecpPoint), Canonical acc → Canonical (scalarMulLoop k P rem acc)
  | 0, _, hacc => hacc
  | rem + 1, acc, _ => by
    unfold scalarMulLoop
    exact canonical_scalarMulLoop k P rem _
      (canonical_ctSelect (ctMaskBit_or _) (canonical_add _ P) (canonical_dbl acc))

theorem canonical_scalarMul (k : U256) (P : SecpPoint) :
    Canonical (scalarMul k P) :=
  canonical_scalarMulLoop k P 256 O canonical_O

end SecpPoint

private theorem fp_neg_even_of_odd {y0 : U256} (hy0Can : Fp.Canonical y0)
    (hev : Fp.isEven y0 = false) :
    Fp.isEven (Fp.neg y0) = true ∧ (Fp.neg y0).toNat % 2 = 0 ∧
      ((Fp.neg y0).toNat * (Fp.neg y0).toNat) % secpPNat = (y0.toNat * y0.toNat) % secpPNat := by
  have hoddY0 : y0.toNat % 2 = 1 := by
    have hne0 : y0.toNat % 2 ≠ 0 := fun h0 => by
      have ht := (Fp.isEven_iff y0).mpr h0
      rw [ht] at hev; exact Bool.noConfusion hev
    omega
  have hneg := Fp.toNat_neg hy0Can
  have hnegVal : (Fp.neg y0).toNat = secpPNat - y0.toNat := by
    unfold Fp.Canonical at hy0Can
    rw [hneg.1, Nat.mod_eq_of_lt (by omega)]
  have hnegEven : (Fp.neg y0).toNat % 2 = 0 := by
    have hpOdd := secpP_odd
    unfold Fp.Canonical at hy0Can
    rw [hnegVal]; omega
  refine ⟨(Fp.isEven_iff _).mpr hnegEven, hnegEven, ?_⟩
  rw [hnegVal, sq_sub_mod y0.toNat secpPNat (Nat.le_of_lt hy0Can)]

/-- **BIP-340 `liftX` soundness**: whenever `liftX x = some (px, py)`, we have `px = x`,
`py` is even (`Fp.isEven py = true` and `py.toNat % 2 = 0`), and `(px, py)` lies on
`y² ≡ x³ + 7 (mod p)` with canonical coordinates. -/
theorem liftX_even_and_on_curve (x px py : U256) (h : liftX x = some (px, py)) :
    px = x ∧ Fp.isEven py = true ∧ py.toNat % 2 = 0 ∧ isOnCurveAffine px py := by
  unfold liftX at h
  cases hlt : decide (x.toNat < secpPNat) with
  | false =>
    rw [hlt, ite_eq_right (by decide : false ≠ true)] at h
    exact nomatch h
  | true =>
    rw [hlt, ite_eq_left rfl] at h
    have hxCan : Fp.Canonical x := of_decide_eq_true (p := x.toNat < secpPNat) hlt
    obtain ⟨c, hc⟩ : ∃ v, v = Fp.add (Fp.mul (Fp.sqr x) x) Fp.b7 := ⟨_, rfl⟩
    obtain ⟨y0, hy0⟩ : ∃ v, v = Fp.sqrt c := ⟨_, rfl⟩
    rw [← hc] at h; dsimp only at h; rw [← hy0] at h
    cases hsq : (Fp.sqr y0 == c) with
    | false =>
      rw [hsq, ite_eq_right (by decide : false ≠ true)] at h
      exact nomatch h
    | true =>
      rw [hsq, ite_eq_left rfl] at h
      have hsqEq : Fp.sqr y0 = c := beq_iff_eq.mp hsq
      have hy0Can : Fp.Canonical y0 := by rw [hy0]; exact Fp.canonical_sqrt c
      have hcToNat : c.toNat = (x.toNat * x.toNat * x.toNat + 7) % secpPNat := by
        have hm1 := Fp.toNat_sqr x
        have hm2 := Fp.toNat_mul (Fp.sqr x) x
        have ha := Fp.toNat_add hm2.2 Fp.canonical_b7
        rw [hc, ha.1, hm2.1, hm1.1, b7_toNat, Nat.mod_mul_mod, Nat.mod_add_mod]
      have hcurveY0 : (y0.toNat * y0.toNat) % secpPNat =
          (x.toNat * x.toNat * x.toNat + 7) % secpPNat := by
        rw [← (Fp.toNat_sqr y0).1, hsqEq, hcToNat]
      cases hev : Fp.isEven y0 with
      | true =>
        rw [hev, ite_eq_left rfl] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact ⟨rfl, hev, (Fp.isEven_iff y0).mp hev, hxCan, hy0Can, hcurveY0⟩
      | false =>
        rw [hev, ite_eq_right (by decide : false ≠ true)] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        have ⟨he1, he2, hsqN⟩ := fp_neg_even_of_odd hy0Can hev
        exact ⟨rfl, he1, he2, hxCan, (Fp.toNat_neg hy0Can).2, hsqN.trans hcurveY0⟩

/-! ## BIP-340 Schnorr Structural & Security Proofs -/

theorem natToBytes32BE_size (n : Nat) : (natToBytes32BE n).size = 32 := by
  unfold natToBytes32BE; exact Array.size_ofFn

/-- Every BIP-340 signature `r || s` is exactly 64 bytes. -/
theorem bip340Sign_size (sk32 msg auxRand32 : ByteArray) :
    (bip340Sign sk32 msg auxRand32).size = 64 := by
  unfold bip340Sign
  dsimp only
  rw [ByteArray.size_append, Fp.toBytesBE_size, natToBytes32BE_size]

/-- `bip340Verify` rejects any public key whose length ≠ 32 or signature whose length ≠ 64. -/
theorem bip340Verify_rejects_bad_size (pk32 msg sig64 : ByteArray)
    (hbad : pk32.size ≠ 32 ∨ sig64.size ≠ 64) :
    bip340Verify pk32 msg sig64 = false := by
  unfold bip340Verify
  have hcond : (pk32.size != 32 || sig64.size != 64) = true := by
    rcases hbad with hp | hs
    · rw [bne_iff_ne.mpr hp, Bool.true_or]
    · rw [bne_iff_ne.mpr hs, Bool.or_true]
  rw [hcond]
  exact ite_eq_left rfl

/-- **BIP-340 canonical `r` check**: `bip340Verify` rejects every signature with `r ≥ p`. -/
theorem bip340Verify_rejects_r_ge_p (pk32 msg sig64 : ByteArray)
    (hge : secpPNat ≤ bytes32ToNatBE (sig64.extract 0 32)) :
    bip340Verify pk32 msg sig64 = false := by
  unfold bip340Verify
  cases hsz : (pk32.size != 32 || sig64.size != 64) with
  | true => exact ite_eq_left rfl
  | false =>
    rw [ite_eq_right (by decide : false ≠ true)]
    have hdec : decide (secpPNat ≤ bytes32ToNatBE (sig64.extract 0 32)) = true :=
      decide_eq_true hge
    change (if decide (secpPNat ≤ bytes32ToNatBE (sig64.extract 0 32)) ||
        decide (secpNNat ≤ bytes32ToNatBE (sig64.extract 32 64)) then false else _) = false
    rw [hdec, Bool.true_or]
    exact ite_eq_left rfl

/-- **BIP-340 canonical `s` check**: `bip340Verify` rejects every signature with `s ≥ n`. -/
theorem bip340Verify_rejects_s_ge_n (pk32 msg sig64 : ByteArray)
    (hge : secpNNat ≤ bytes32ToNatBE (sig64.extract 32 64)) :
    bip340Verify pk32 msg sig64 = false := by
  unfold bip340Verify
  cases hsz : (pk32.size != 32 || sig64.size != 64) with
  | true => exact ite_eq_left rfl
  | false =>
    rw [ite_eq_right (by decide : false ≠ true)]
    have hdec : decide (secpNNat ≤ bytes32ToNatBE (sig64.extract 32 64)) = true :=
      decide_eq_true hge
    change (if decide (secpPNat ≤ bytes32ToNatBE (sig64.extract 0 32)) ||
        decide (secpNNat ≤ bytes32ToNatBE (sig64.extract 32 64)) then false else _) = false
    rw [hdec, Bool.or_true]
    exact ite_eq_left rfl

end IxMP.Curve.Secp256k1
