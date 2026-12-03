import IxCCAiur.Compression.KzgPairingSpec
import Ix.Cert.Crypto.KzgAgm
import Ix.Cert.AiurCompression.Consistency

/-! # Packed-SHPLONK openings in the algebraic group model (BN254)

`verifyPacked_shplonk_sound` (`KzgPairingSpec.lean`) reduces an accepted
`KzgPackedPure.verifyPacked` run to its deferred pairing pair
`a = [n_G]G + [n_z]W₂ + Σ [s_t]T_t − W₁`, `b = −W₂`, which the next stage (or the terminal
circuit) checks with `e(a, [1]₂) · e(b, [τ]₂) = 1`. This module adds the algebraic group model:
if every point in that combination is algebraic over the setup (`AgmRep`: `M.toG P = [f(τ)]G`
for an extracted polynomial `f`), the pairing equation forces `τ` to be a root of

  `Φ = n_G + n_z·W₂(X) + Σ s_t·f_t(X) − W₁(X) − X·W₂(X)`,

so either `Φ ≠ 0` and `τ` is one of its roots (`kzgRootFinder` from `Ix.Cert.Crypto.KzgAgm`
recovers it, solving `q`-DLOG), or `Φ = 0`: the SHPLONK opening is an exact identity among
the extracted polynomials (`n_G ≡ −κ`, `n_z ≡ z`, so `Σ s_t f_t − κ − W₁ = (X − z) W₂`).

The pairing is the abstract `BilinearPairing` of the chain; `HonestAnchors` states what the
1-of-N setup gives about the anchors: `e(P, [τ]₂) = e(P, [1]₂)^τ` and `e(G, [1]₂) ≠ 1`.
-/

set_option autoImplicit false

namespace IxCCAiur.Compression.ShplonkAgm

open Polynomial
open KzgWire KzgPackedPure
open IxCCAiur.Compression.KzgPairingSpec
open Ix.Cert.Compression.Foreign
open Ix.Cert.Compression.OuterRelation (BilinearPairing)
open Ix.Cert.AiurCompression

variable {bp : BilinearPairing}

/-! ## Exponent arithmetic in the target group -/

theorem e_zero (H : bp.G2) : bp.e 0 H = 1 := by
  have h := bp.e_add 0 0 H
  rw [add_zero] at h
  exact (mul_eq_left.mp h.symm)

theorem e_neg (P : bp.G1) (H : bp.G2) : bp.e (-P) H = (bp.e P H)⁻¹ := by
  have h := bp.e_add (-P) P H
  rw [neg_add_cancel, e_zero] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem e_nsmul (n : ℕ) (P : bp.G1) (H : bp.G2) : bp.e (n • P) H = (bp.e P H) ^ n := by
  induction n with
  | zero => rw [zero_smul, e_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, bp.e_add, ih, pow_succ]

theorem e_sub (P Q : bp.G1) (H : bp.G2) : bp.e (P - Q) H = bp.e P H * (bp.e Q H)⁻¹ := by
  rw [sub_eq_add_neg, bp.e_add, e_neg]

/-- What a 1-of-N setup gives about the pairing anchors `(h₀, h₁) = ([1]₂, [τ]₂)` and the
generator `g` of `G1`. -/
structure HonestAnchors (bp : BilinearPairing) (g : bp.G1) (anchors : bp.G2 × bp.G2)
    (τ : BN254Fr) : Prop where
  nondeg : bp.e g anchors.1 ≠ 1
  tau : ∀ P, bp.e P anchors.2 = bp.e P anchors.1 ^ τ.val

/-- `x ^ a.val` for the base value `x = e(g, h₀)`. -/
def psi (bp : BilinearPairing) (x : bp.GT) (a : BN254Fr) : bp.GT := x ^ a.val

theorem pow_mod_r (x : bp.GT) (m : ℕ) : x ^ m = x ^ (m % bn254FrModulus) := by
  conv_lhs => rw [← Nat.div_add_mod m bn254FrModulus, pow_add, pow_mul, bp.gt_pow_order, one_pow,
    one_mul]

theorem pow_eq_psi (x : bp.GT) (m : ℕ) : x ^ m = psi bp x (m : BN254Fr) := by
  rw [psi, BN254Fr.val, ZMod.val_natCast, ← pow_mod_r]

theorem psi_add (x : bp.GT) (a b : BN254Fr) : psi bp x (a + b) = psi bp x a * psi bp x b := by
  rw [psi, psi, psi, ← pow_add, pow_eq_psi x (a.val + b.val), psi]
  congr 2

theorem psi_zero (x : bp.GT) : psi bp x 0 = 1 := by simp [psi]

theorem psi_neg (x : bp.GT) (a : BN254Fr) : psi bp x (-a) = (psi bp x a)⁻¹ := by
  have h := psi_add x (-a) a
  rw [neg_add_cancel, psi_zero] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem psi_mul_nat (x : bp.GT) (a : BN254Fr) (n : ℕ) : (psi bp x a) ^ n = psi bp x (a * n) := by
  rw [psi, ← pow_mul, pow_eq_psi]
  push_cast
  simp

theorem psi_eq_one {x : bp.GT} (hx : x ≠ 1) {a : BN254Fr} (h : psi bp x a = 1) : a = 0 := by
  have hdvd : orderOf x ∣ bn254FrModulus := orderOf_dvd_of_pow_eq_one (bp.gt_pow_order x)
  have hord : orderOf x = bn254FrModulus := by
    rcases (Nat.dvd_prime (Fact.out : Nat.Prime bn254FrModulus)).mp hdvd with h1 | h1
    · exact absurd (orderOf_eq_one_iff.mp h1) hx
    · exact h1
  have hval : bn254FrModulus ∣ a.val := hord ▸ orderOf_dvd_of_pow_eq_one h
  have hlt : a.val < bn254FrModulus := ZMod.val_lt a
  have h0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hval hlt
  exact (ZMod.val_eq_zero a).mp h0

/-! ## Algebraic representations and the SHPLONK pairing equation -/

/-- The point `P` is algebraic with extracted polynomial `f`: `M.toG P = [f(τ)]g`. -/
def AgmRep (M : BN254G1Model bp) (g : bp.G1) (τ : BN254Fr) (P : G1Point) (f : BN254Fr[X]) : Prop :=
  M.toG P = (f.eval τ).val • g

/-- Every term point of `terms` is algebraic with polynomial `rep point`. -/
def TermsRep (M : BN254G1Model bp) (g : bp.G1) (τ : BN254Fr) (rep : G1Point → BN254Fr[X]) :
    G1TermList → Prop
  | .nil => True
  | .cons t rest => AgmRep M g τ t.point (rep t.point) ∧ TermsRep M g τ rep rest

/-- `Σ s_t · rep(T_t)` over the terms. -/
noncomputable def termsPoly (rep : G1Point → BN254Fr[X]) : G1TermList → BN254Fr[X]
  | .nil => 0
  | .cons t rest => C (t.scalar : BN254Fr) * rep t.point + termsPoly rep rest

theorem e_agm (M : BN254G1Model bp) {g : bp.G1} {τ : BN254Fr} {P : G1Point} {f : BN254Fr[X]}
    (h : AgmRep M g τ P f) (H : bp.G2) : bp.e (M.toG P) H = psi bp (bp.e g H) (f.eval τ) := by
  rw [h, e_nsmul, psi]

theorem e_termSum (M : BN254G1Model bp) {g : bp.G1} {τ : BN254Fr} {rep : G1Point → BN254Fr[X]}
    (H : bp.G2) :
    ∀ {terms : G1TermList}, TermsRep M g τ rep terms →
      bp.e (g1TermSum M.toG1GroupModel terms) H =
        psi bp (bp.e g H) ((termsPoly rep terms).eval τ)
  | .nil, _ => by simp [g1TermSum, termsPoly, e_zero, psi_zero]
  | .cons t rest, ⟨ht, hrest⟩ => by
    simp only [g1TermSum, termsPoly, bp.e_add, e_nsmul, eval_add, eval_mul, eval_C]
    rw [e_termSum M H hrest, psi_add]
    congr 1
    rw [show (M.toG1GroupModel.toG t.point) = M.toG t.point from rfl, e_agm M ht, psi_mul_nat]
    congr 1
    have hfr : bn254CurveParams.frMod = bn254FrModulus := rfl
    rw [hfr, ZMod.natCast_mod]
    ring

/-- The polynomial an accepted algebraic SHPLONK opening makes vanish at `τ`. -/
noncomputable def shplonkPoly (rep : G1Point → BN254Fr[X]) (terms : G1TermList)
    (nG nz : ℕ) (w1 w2 : BN254Fr[X]) : BN254Fr[X] :=
  C (nG : BN254Fr) + C (nz : BN254Fr) * w2 + termsPoly rep terms - w1 - X * w2

/-- **Packed-SHPLONK extraction (AGM).** If `verifyPacked` accepts and its deferred pair passes
the pairing check against honest anchors, then there are MSM terms `wg.terms` and a scalar `z`
such that, for algebraic representations of the generator (`1`), `W₁`, `W₂` and every term
point, `τ` is a root of `shplonkPoly`; hence either that polynomial is nonzero (and `τ` is one of
its at most `deg` roots, a `q`-DLOG solution via `kzgRootFinder`), or it is identically zero. -/
theorem verifyPacked_agm_extract (M : BN254G1Model bp) {g : bp.G1} {anchors : bp.G2 × bp.G2}
    {τ : BN254Fr} (hA : HonestAnchors bp g anchors τ)
    {key : PackedKey} {proof : PackedProof} {claims : FListList}
    (h : (verifyPacked bn254CurveParams key proof claims).ok = 1)
    (hpair : bn254DeferredVal bp anchors
      (M.toG (verifyPacked bn254CurveParams key proof claims).a,
       M.toG (verifyPacked bn254CurveParams key proof claims).b) = 1) :
    ∃ (wg : WeighResult) (z : ℕ), wg.ok = 1 ∧
      ∀ rep : G1Point → BN254Fr[X],
        AgmRep M g τ key.generator 1 →
        AgmRep M g τ proof.w1.point (rep proof.w1.point) →
        AgmRep M g τ proof.w2.point (rep proof.w2.point) →
        TermsRep M g τ rep wg.terms →
        let Φ := shplonkPoly rep wg.terms (frNeg bn254CurveParams.frMod wg.constant % bn254CurveParams.frMod)
          (z % bn254CurveParams.frMod) (rep proof.w1.point) (rep proof.w2.point)
        (Φ ≠ 0 ∧ Φ.eval τ = 0) ∨ Φ = 0 := by
  have ⟨hfrPos, hfrLt⟩ := bn254CurveParams_frMod_bounds
  obtain ⟨_, _, _, wg, z, hwg, _, haEq, hbEq⟩ :=
    verifyPacked_shplonk_sound M.toG1GroupModel M.valid_of_g1Valid hfrPos hfrLt h
  refine ⟨wg, z, hwg, fun rep hgen hw1 hw2 hterms => ?_⟩
  intro Φ
  set x := bp.e g anchors.1
  have hroot : Φ.eval τ = 0 := by
    unfold bn254DeferredVal at hpair
    rw [show M.toG (verifyPacked bn254CurveParams key proof claims).a =
        M.toG1GroupModel.toG (verifyPacked bn254CurveParams key proof claims).a from rfl, haEq,
      show M.toG (verifyPacked bn254CurveParams key proof claims).b =
        M.toG1GroupModel.toG (verifyPacked bn254CurveParams key proof claims).b from rfl, hbEq,
      hA.tau] at hpair
    simp only [e_sub, bp.e_add, e_nsmul, e_neg, e_termSum M anchors.1 hterms] at hpair
    rw [show M.toG1GroupModel.toG key.generator = M.toG key.generator from rfl,
      show M.toG1GroupModel.toG proof.w2.point = M.toG proof.w2.point from rfl,
      show M.toG1GroupModel.toG proof.w1.point = M.toG proof.w1.point from rfl,
      e_agm M hgen, e_agm M hw1, e_agm M hw2] at hpair
    simp only [psi_mul_nat, ← psi_neg, ← psi_add] at hpair
    have h0 := psi_eq_one hA.nondeg hpair
    simp only [Φ, shplonkPoly, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_one] at h0 ⊢
    have hτv : ((τ.val : ℕ) : BN254Fr) = τ := ZMod.natCast_zmod_val τ
    rw [hτv] at h0
    linear_combination h0
  by_cases hΦ : Φ = 0
  · exact Or.inr hΦ
  · exact Or.inl ⟨hΦ, hroot⟩

/-- `HonestAnchors` is satisfiable: the exponent model `toyPairing` (`e(P, H) = P·H` in the
additive group of the scalar field) with generator `1` and anchors `(1, τ)`. -/
theorem honestAnchors_toy (τ : BN254Fr) :
    HonestAnchors Ix.Cert.AiurCompression.Consistency.toyPairing (1 : BN254Fr) ((1 : BN254Fr), τ) τ where
  nondeg := Ix.Cert.AiurCompression.Consistency.toyPairing_nontrivial
  tau P := by
    show Multiplicative.ofAdd (P * τ) = Multiplicative.ofAdd (P * 1) ^ τ.val
    rw [← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one, mul_comm]

end IxCCAiur.Compression.ShplonkAgm
