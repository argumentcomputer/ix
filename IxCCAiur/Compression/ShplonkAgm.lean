import IxCCAiur.Compression.KzgPairingSpec
import IxCCAiur.Compression.ShplonkTerms
import Ix.Cert.Crypto.KzgAgm
import Ix.Cert.AiurCompression.Consistency

/-! # Packed-SHPLONK openings in the algebraic group model, for any pairing curve

`verifyPacked_terms_sound` (`ShplonkTerms.lean`) writes the deferred pairing pair of an accepted
`KzgPackedPure.verifyPacked` run as

  `a = [n_G]G + [n_z]W₂ + Σ [s_t]T_t − W₁`,  `b = −W₂`,

with `(n_G, n_z, (T_t, s_t))` computed by `verifyPackedTerms`. The next stage (or the terminal
circuit) checks `e(a, [1]₂) · e(b, [τ]₂) = 1`. This module adds the algebraic group model: if
every point in that combination is algebraic over the setup (`AgmRep`: `M.toG P = [f(τ)]g` for
an extracted polynomial `f`), the pairing equation forces `τ` to be a root of

  `Φ = n_G·G(X) + n_z·W₂(X) + Σ s_t·f_t(X) − W₁(X) − X·W₂(X)`.

Either `Φ ≠ 0` and `τ` is one of its roots (`kzgRootFinder` recovers it: a `q`-DLOG solution),
or `Φ = 0` and the SHPLONK opening is an exact identity among the extracted polynomials.

The algebra is generic in the curve (`ShplonkCurve r`): a scalar field `ZMod r` of prime order,
a model of the curve's points as an additive group, a subgroup on which the pairing is additive
in its first argument, and a target group of exponent `r`. Additivity is what the
`OptimalAteBilinear*` residuals of `PairingBilinear.lean` give for each curve.
`bn254ShplonkCurve` (pairing additive on all of `G1`) and `bls12381ShplonkCurve` (additive on
the prime-order subgroup, which every validated point lies in) are the two instances.
-/

set_option autoImplicit false

namespace IxCCAiur.Compression.ShplonkAgm

open Polynomial
open KzgWire KzgPackedPure
open IxCCAiur.Compression.KzgPairingSpec
open Ix.Cert.Compression.Foreign
open Ix.Cert.Compression.Bls12381.Field
open Ix.Cert.Compression.OuterRelation (BilinearPairing)
open Ix.Cert.Compression.Bls12381.OuterRelation (Bls12381BilinearPairing)
open Ix.Cert.AiurCompression

/-- A pairing curve with scalar field `ZMod r`: its wire parameters `c` (with `c.frMod = r`), a
group model `M` of its `G1` points, a subgroup `Sub` containing every validated point, and a
pairing `e` that is additive in its first argument on `Sub`, into a target group of exponent
`r`. -/
structure ShplonkCurve (r : ℕ) where
  c : CurveParams
  frMod_eq : c.frMod = r
  frMod_lt : c.frMod < 2 ^ 256
  G1 : Type
  G2 : Type
  GT : Type
  [g1Group : AddCommGroup G1]
  [gtGroup : CommGroup GT]
  M : G1GroupModel c G1
  valid_of_g1Valid : ∀ P, g1ValidPoint c P = true → M.Valid P
  Sub : AddSubgroup G1
  mem_of_valid : ∀ {P}, M.Valid P → M.toG P ∈ Sub
  e : G1 → G2 → GT
  e_add : ∀ {P Q : G1} (H : G2), P ∈ Sub → Q ∈ Sub → e (P + Q) H = e P H * e Q H
  gt_pow_order : ∀ x : GT, x ^ r = 1

attribute [instance] ShplonkCurve.g1Group ShplonkCurve.gtGroup

namespace ShplonkCurve

variable {r : ℕ} [hr : Fact r.Prime] (C : ShplonkCurve r)

/-- The deferred-pair check value `e(a, h₀) · e(b, h₁)` against anchors `(h₀, h₁)`. -/
def deferredVal (anchors : C.G2 × C.G2) (pair : C.G1 × C.G1) : C.GT :=
  C.e pair.1 anchors.1 * C.e pair.2 anchors.2

/-- `x ^ a.val` in the target group. -/
def psi (x : C.GT) (a : ZMod r) : C.GT := x ^ a.val

/-- The point `P` is algebraic with extracted polynomial `f`: `M.toG P = [f(τ)]g`. -/
def AgmRep (g : C.G1) (τ : ZMod r) (P : G1Point) (f : (ZMod r)[X]) : Prop :=
  C.M.toG P = (f.eval τ).val • g

/-- What a setup with one honest contributor gives about the anchors `(h₀, h₁) = ([1]₂, [τ]₂)`
and the generator `g`: `g` lies in the subgroup, `e(g, h₀) ≠ 1`, and `e(P, h₁) = e(P, h₀)^τ` on
the subgroup. -/
structure HonestAnchors (g : C.G1) (anchors : C.G2 × C.G2) (τ : ZMod r) : Prop where
  mem : g ∈ C.Sub
  nondeg : C.e g anchors.1 ≠ 1
  tau : ∀ P ∈ C.Sub, C.e P anchors.2 = C.e P anchors.1 ^ τ.val

/-! ## Exponent arithmetic in the target group -/

omit hr in
theorem pow_mod_r (x : C.GT) (m : ℕ) : x ^ m = x ^ (m % r) := by
  conv_lhs => rw [← Nat.div_add_mod m r, pow_add, pow_mul, C.gt_pow_order, one_pow, one_mul]

theorem pow_eq_psi (x : C.GT) (m : ℕ) : x ^ m = C.psi x (m : ZMod r) := by
  rw [psi, ZMod.val_natCast, ← pow_mod_r]

theorem psi_add (x : C.GT) (a b : ZMod r) : C.psi x (a + b) = C.psi x a * C.psi x b := by
  rw [psi, psi, psi, ← pow_add, pow_eq_psi C x (a.val + b.val), psi]
  congr 2
  push_cast
  simp

theorem psi_zero (x : C.GT) : C.psi x 0 = 1 := by simp [psi]

theorem psi_neg (x : C.GT) (a : ZMod r) : C.psi x (-a) = (C.psi x a)⁻¹ := by
  have h := C.psi_add x (-a) a
  rw [neg_add_cancel, psi_zero] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem psi_mul_nat (x : C.GT) (a : ZMod r) (n : ℕ) : (C.psi x a) ^ n = C.psi x (a * n) := by
  rw [psi, ← pow_mul, pow_eq_psi]
  push_cast
  simp

theorem psi_eq_one {x : C.GT} (hx : x ≠ 1) {a : ZMod r} (h : C.psi x a = 1) : a = 0 := by
  have hdvd : orderOf x ∣ r := orderOf_dvd_of_pow_eq_one (C.gt_pow_order x)
  have hord : orderOf x = r := by
    rcases (Nat.dvd_prime hr.out).mp hdvd with h1 | h1
    · exact absurd (orderOf_eq_one_iff.mp h1) hx
    · exact h1
  have h' : x ^ a.val = 1 := h
  have hval : r ∣ a.val := hord.symm.dvd.trans (orderOf_dvd_of_pow_eq_one h')
  have hlt : a.val < r := ZMod.val_lt a
  exact (ZMod.val_eq_zero a).mp (Nat.eq_zero_of_dvd_of_lt hval hlt)

/-! ## Points that pair as a known exponent -/

/-- `P` lies in the subgroup and pairs with `H` to `e(g, H)^a`. -/
def PairsAs (g : C.G1) (H : C.G2) (P : C.G1) (a : ZMod r) : Prop :=
  P ∈ C.Sub ∧ C.e P H = C.psi (C.e g H) a

variable {C}

omit hr in
theorem e_zero (H : C.G2) : C.e 0 H = 1 := by
  have h := C.e_add H C.Sub.zero_mem C.Sub.zero_mem
  rw [add_zero] at h
  exact mul_eq_left.mp h.symm

theorem pairsAs_add {g : C.G1} {H : C.G2} {P Q : C.G1} {a b : ZMod r}
    (hP : C.PairsAs g H P a) (hQ : C.PairsAs g H Q b) : C.PairsAs g H (P + Q) (a + b) :=
  ⟨C.Sub.add_mem hP.1 hQ.1, by rw [C.e_add H hP.1 hQ.1, hP.2, hQ.2, psi_add]⟩

theorem pairsAs_neg {g : C.G1} {H : C.G2} {P : C.G1} {a : ZMod r}
    (hP : C.PairsAs g H P a) : C.PairsAs g H (-P) (-a) := by
  refine ⟨C.Sub.neg_mem hP.1, ?_⟩
  have h := C.e_add H (C.Sub.neg_mem hP.1) hP.1
  rw [neg_add_cancel, e_zero] at h
  rw [eq_inv_of_mul_eq_one_left h.symm, hP.2, psi_neg]

theorem pairsAs_sub {g : C.G1} {H : C.G2} {P Q : C.G1} {a b : ZMod r}
    (hP : C.PairsAs g H P a) (hQ : C.PairsAs g H Q b) : C.PairsAs g H (P - Q) (a - b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact pairsAs_add hP (pairsAs_neg hQ)

theorem pairsAs_nsmul {g : C.G1} {H : C.G2} {P : C.G1} {a : ZMod r}
    (hP : C.PairsAs g H P a) (n : ℕ) : C.PairsAs g H (n • P) (a * n) := by
  induction n with
  | zero =>
    refine ⟨by rw [zero_smul]; exact C.Sub.zero_mem, ?_⟩
    rw [zero_smul, e_zero, Nat.cast_zero, mul_zero, psi_zero]
  | succ n ih =>
    have h := pairsAs_add ih hP
    rw [← succ_nsmul] at h
    convert h using 1
    push_cast
    ring

theorem pairsAs_self {g : C.G1} (hg : g ∈ C.Sub) (H : C.G2) : C.PairsAs g H g 1 := by
  refine ⟨hg, ?_⟩
  rw [psi, ZMod.val_one, pow_one]

theorem pairsAs_agm {g : C.G1} {τ : ZMod r} {P : G1Point} {f : (ZMod r)[X]}
    (hg : g ∈ C.Sub) (h : C.AgmRep g τ P f) (H : C.G2) :
    C.PairsAs g H (C.M.toG P) (f.eval τ) := by
  have := pairsAs_nsmul (pairsAs_self hg H) (f.eval τ).val
  rw [one_mul, ZMod.natCast_zmod_val] at this
  rw [AgmRep] at h
  rw [h]
  exact this

/-- Every term point of `terms` is algebraic with polynomial `rep point`. -/
def TermsRep (C : ShplonkCurve r) (g : C.G1) (τ : ZMod r) (rep : G1Point → (ZMod r)[X]) :
    G1TermList → Prop
  | .nil => True
  | .cons t rest => C.AgmRep g τ t.point (rep t.point) ∧ TermsRep C g τ rep rest

/-- `Σ s_t · rep(T_t)` over the terms. -/
noncomputable def termsPoly (rep : G1Point → (ZMod r)[X]) : G1TermList → (ZMod r)[X]
  | .nil => 0
  | .cons t rest => Polynomial.C (t.scalar : ZMod r) * rep t.point + termsPoly rep rest

theorem termsRep_of_forall {g : C.G1} {τ : ZMod r} {rep : G1Point → (ZMod r)[X]}
    (h : ∀ P, C.AgmRep g τ P (rep P)) : ∀ terms : G1TermList, TermsRep C g τ rep terms
  | .nil => trivial
  | .cons t rest => ⟨h t.point, termsRep_of_forall h rest⟩

theorem pairsAs_termSum {g : C.G1} {τ : ZMod r} {rep : G1Point → (ZMod r)[X]}
    (hg : g ∈ C.Sub) (H : C.G2) :
    ∀ {terms : G1TermList}, TermsRep C g τ rep terms →
      C.PairsAs g H (g1TermSum C.M terms) ((termsPoly rep terms).eval τ)
  | .nil, _ => by
    refine ⟨C.Sub.zero_mem, ?_⟩
    simp [g1TermSum, termsPoly, e_zero, psi_zero]
  | .cons t rest, ⟨ht, hrest⟩ => by
    have h1 := pairsAs_nsmul (pairsAs_agm hg ht H) (t.scalar % C.c.frMod)
    have h2 := pairsAs_add h1 (pairsAs_termSum hg H hrest)
    simp only [g1TermSum, termsPoly, eval_add, eval_mul, eval_C]
    convert h2 using 2
    rw [C.frMod_eq, ZMod.natCast_mod]
    ring

/-! ## The SHPLONK polynomial of an accepted run -/

/-- The polynomial an accepted algebraic opening makes vanish at `τ`, for the representation
`rep` of the points of the opening; its coefficients are the terms `verifyPackedTerms`
computes from the key, the proof and the claims. -/
noncomputable def shplonkPolyOf (C : ShplonkCurve r) (key : PackedKey) (proof : PackedProof)
    (claims : FListList) (rep : G1Point → (ZMod r)[X]) : (ZMod r)[X] :=
  let t := ShplonkTerms.verifyPackedTerms C.c key proof claims
  Polynomial.C ((frNeg C.c.frMod t.1.constant % C.c.frMod : ℕ) : ZMod r) * rep key.generator +
    Polynomial.C ((t.2 % C.c.frMod : ℕ) : ZMod r) * rep proof.w2.point +
    termsPoly rep t.1.terms - rep proof.w1.point - X * rep proof.w2.point

/-- **Pairing step of a packed-SHPLONK opening (AGM).** If `verifyPacked` accepts, its deferred
pair passes the pairing check against honest anchors, and every point has a correct algebraic
representation, then `τ` is a root of `shplonkPolyOf`. -/
theorem shplonkPolyOf_root {g : C.G1} {anchors : C.G2 × C.G2} {τ : ZMod r}
    (hA : C.HonestAnchors g anchors τ)
    {key : PackedKey} {proof : PackedProof} {claims : FListList}
    (hok : (verifyPacked C.c key proof claims).ok = 1)
    (hpair : C.deferredVal anchors
      (C.M.toG (verifyPacked C.c key proof claims).a,
       C.M.toG (verifyPacked C.c key proof claims).b) = 1)
    (rep : G1Point → (ZMod r)[X]) (hrep : ∀ P, C.AgmRep g τ P (rep P)) :
    (shplonkPolyOf C key proof claims rep).eval τ = 0 := by
  have hfrPos : 0 < C.c.frMod := by rw [C.frMod_eq]; exact hr.out.pos
  obtain ⟨_, haEq, hbEq⟩ :=
    ShplonkTerms.verifyPacked_terms_sound C.M C.valid_of_g1Valid hfrPos C.frMod_lt hok
  set t := ShplonkTerms.verifyPackedTerms C.c key proof claims
  set H := anchors.1
  have hgen := pairsAs_agm hA.mem (hrep key.generator) H
  have hw1 := pairsAs_agm hA.mem (hrep proof.w1.point) H
  have hw2 := pairsAs_agm hA.mem (hrep proof.w2.point) H
  have hterms := pairsAs_termSum hA.mem H (termsRep_of_forall hrep t.1.terms)
  have ha := pairsAs_sub (pairsAs_add (pairsAs_add
    (pairsAs_nsmul hgen (frNeg C.c.frMod t.1.constant % C.c.frMod))
    (pairsAs_nsmul hw2 (t.2 % C.c.frMod))) hterms) hw1
  have hb := pairsAs_neg hw2
  rw [← haEq] at ha
  rw [← hbEq] at hb
  unfold deferredVal at hpair
  rw [ha.2, hA.tau _ hb.1, hb.2, psi_mul_nat, ← psi_add] at hpair
  have h0 := psi_eq_one C hA.nondeg hpair
  simp only [shplonkPolyOf, eval_add, eval_sub, eval_mul, eval_C, eval_X]
  rw [ZMod.natCast_zmod_val] at h0
  linear_combination h0

end ShplonkCurve

/-! ## BN254 -/

/-- BN254 as a `ShplonkCurve`: the pairing of `bp` is additive on all of `G1`. -/
def bn254ShplonkCurve (bp : BilinearPairing) (M : BN254G1Model bp) :
    ShplonkCurve bn254FrModulus where
  c := bn254CurveParams
  frMod_eq := rfl
  frMod_lt := bn254CurveParams_frMod_bounds.2
  G1 := bp.G1
  G2 := bp.G2
  GT := bp.GT
  M := M.toG1GroupModel
  valid_of_g1Valid := M.valid_of_g1Valid
  Sub := ⊤
  mem_of_valid _ := AddSubgroup.mem_top _
  e := bp.e
  e_add H _ _ := bp.e_add _ _ H
  gt_pow_order := bp.gt_pow_order

/-- The point `P` is algebraic with extracted polynomial `f`: `M.toG P = [f(τ)]g` (BN254). -/
def AgmRep {bp : BilinearPairing} (M : BN254G1Model bp) (g : bp.G1) (τ : BN254Fr) (P : G1Point)
    (f : BN254Fr[X]) : Prop :=
  M.toG P = (f.eval τ).val • g

/-- What a 1-of-N setup gives about the BN254 pairing anchors `(h₀, h₁) = ([1]₂, [τ]₂)` and the
generator `g` of `G1`. -/
structure HonestAnchors (bp : BilinearPairing) (g : bp.G1) (anchors : bp.G2 × bp.G2)
    (τ : BN254Fr) : Prop where
  nondeg : bp.e g anchors.1 ≠ 1
  tau : ∀ P, bp.e P anchors.2 = bp.e P anchors.1 ^ τ.val

theorem agmRep_bn254 {bp : BilinearPairing} {M : BN254G1Model bp} {g : bp.G1} {τ : BN254Fr}
    {P : G1Point} {f : BN254Fr[X]} (h : AgmRep M g τ P f) :
    (bn254ShplonkCurve bp M).AgmRep g τ P f := h

theorem honestAnchors_bn254 {bp : BilinearPairing} (M : BN254G1Model bp) {g : bp.G1}
    {anchors : bp.G2 × bp.G2} {τ : BN254Fr} (h : HonestAnchors bp g anchors τ) :
    (bn254ShplonkCurve bp M).HonestAnchors g anchors τ :=
  ⟨AddSubgroup.mem_top _, h.nondeg, fun P _ => h.tau P⟩

/-- `HonestAnchors` is satisfiable: the exponent model `toyPairing` (`e(P, H) = P·H` in the
additive group of the scalar field) with generator `1` and anchors `(1, τ)`. -/
theorem honestAnchors_toy (τ : BN254Fr) :
    HonestAnchors Ix.Cert.AiurCompression.Consistency.toyPairing (1 : BN254Fr) ((1 : BN254Fr), τ) τ where
  nondeg := Ix.Cert.AiurCompression.Consistency.toyPairing_nontrivial
  tau P := by
    show Multiplicative.ofAdd (P * τ) = Multiplicative.ofAdd (P * 1) ^ τ.val
    rw [← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one, mul_comm]

/-! ## BLS12-381 -/

/-- The prime-order subgroup of BLS12-381 `G1` as an additive subgroup. -/
def blsPrimeSubgroup (bp : Bls12381BilinearPairing) : AddSubgroup bp.G1 where
  carrier := {P | bp.InPrimeSubgroupG1 P}
  zero_mem' := bp.inSubgroup_zero
  add_mem' := bp.inSubgroup_add
  neg_mem' := bp.inSubgroup_neg

/-- BLS12-381 as a `ShplonkCurve`: the pairing of `bp` is additive on the prime-order subgroup,
which contains every validated point. -/
def bls12381ShplonkCurve (bp : Bls12381BilinearPairing) (M : BLS12381G1Model bp) :
    ShplonkCurve bls12381FrModulus where
  c := bls12381CurveParams
  frMod_eq := rfl
  frMod_lt := bls12381CurveParams_frMod_bounds.2
  G1 := bp.G1
  G2 := bp.G2
  GT := bp.GT
  M := M.toG1GroupModel
  valid_of_g1Valid := M.valid_of_g1Valid
  Sub := blsPrimeSubgroup bp
  mem_of_valid h := M.inSubgroup_of_valid h
  e := bp.e
  e_add H hP hQ := bp.e_add H hP hQ
  gt_pow_order := bp.gt_pow_order

/-- What a 1-of-N setup gives about the BLS12-381 pairing anchors `(h₀, h₁) = ([1]₂, [τ]₂)` and
the generator `g`: `g` lies in the prime-order subgroup, `e(g, h₀) ≠ 1`, and
`e(P, h₁) = e(P, h₀)^τ` on that subgroup. -/
structure HonestAnchorsBls (bp : Bls12381BilinearPairing) (g : bp.G1) (anchors : bp.G2 × bp.G2)
    (τ : BLS12381Fr) : Prop where
  mem : bp.InPrimeSubgroupG1 g
  nondeg : bp.e g anchors.1 ≠ 1
  tau : ∀ P, bp.InPrimeSubgroupG1 P → bp.e P anchors.2 = bp.e P anchors.1 ^ τ.val

theorem honestAnchors_bls12381 {bp : Bls12381BilinearPairing} (M : BLS12381G1Model bp)
    {g : bp.G1} {anchors : bp.G2 × bp.G2} {τ : BLS12381Fr} (h : HonestAnchorsBls bp g anchors τ) :
    (bls12381ShplonkCurve bp M).HonestAnchors g anchors τ :=
  ⟨h.mem, h.nondeg, h.tau⟩

/-- A representation stated with the pairing's scalar multiplication (`[f(τ)]g` as
`bp.smul (f τ) g`) is a representation of the curve, for `g` in the prime-order subgroup. -/
theorem agmRep_bls12381 {bp : Bls12381BilinearPairing} {M : BLS12381G1Model bp} {g : bp.G1}
    (hg : bp.InPrimeSubgroupG1 g) {τ : BLS12381Fr} {P : G1Point} {f : BLS12381Fr[X]}
    (h : M.toG P = bp.smul (f.eval τ) g) :
    (bls12381ShplonkCurve bp M).AgmRep g τ P f := by
  show M.toG P = (f.eval τ).val • g
  rw [h, M.smul_eq _ hg]

end IxCCAiur.Compression.ShplonkAgm
