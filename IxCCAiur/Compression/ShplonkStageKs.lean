import IxCCAiur.Compression.ShplonkAgm
import Ix.Cert.Crypto.ExtractionWith

/-! # Knowledge soundness of a packed-SHPLONK stage: `q`-DLOG plus the IOP step

A compression stage whose verifier runs `KzgPackedPure.verifyPacked` and whose deferred pair
`(a, b)` passes the pairing check `e(a, [1]₂) · e(b, [τ]₂) = 1` is a packed-SHPLONK argument.
Its knowledge soundness splits into two parts.

* **Pairing step (proved here).** In the algebraic group model every point the adversary
  outputs comes with a polynomial `f` such that the point is `[f(τ)]G`. For an accepted run,
  `verifyPacked_shplonk_sound` fixes the MSM terms and scalar of the deferred pair
  (`shplonkTerms`, chosen from equations that do not mention `τ`), and the pairing check forces
  `τ` to be a root of `shplonkPolyOf` (`shplonkPolyOf_root`). If that polynomial is nonzero,
  `kzgRootFinder` recovers `τ` from its roots and the published `[τ]₁`: a `q`-DLOG solution
  (`QDlogHard`).
* **IOP step (assumed, `ShplonkIopKnowledgeSound`).** If the polynomial is identically zero,
  the accepted opening is an exact identity among the extracted polynomials. That this
  identity, together with the Fiat–Shamir challenges the stage program computes with the
  concrete BLAKE3, yields a witness of the stage relation is a heuristic assumption about that
  verifier: the verification runs inside the next stage's circuit, so no random-oracle
  argument applies to it.

`shplonk_stage_extract` and `shplonk_stage_knowledgeSound` combine the two: against an
adversary class `𝒜`, with the extractors of the IOP step (class `ℰ`), the stage is knowledge
sound with error `ε_qDLOG(tQ) + ε_IOP` (`KnowledgeSoundWith`), where the first term is proved
and the second is the heuristic error.
-/

set_option autoImplicit false

namespace IxCCAiur.Compression.ShplonkStageKs

open Polynomial
open KzgWire KzgPackedPure
open IxCCAiur.Compression.KzgPairingSpec
open IxCCAiur.Compression.ShplonkAgm
open Ix.Cert.Compression.Foreign
open Ix.Cert.Compression.OuterRelation (BilinearPairing)
open Ix.Cert.AiurCompression
open Ix.Cert.Crypto
open Ix.Cert.Crypto.KzgAgm

variable {bp : BilinearPairing}

/-- The `τ`-free description of an accepted run's deferred pair (`verifyPacked_shplonk_sound`):
`a = [n_G]G + [n_z]W₂ + Σ [s_t]T_t − W₁` and `b = −W₂` for MSM terms `wg.terms`, constant
`wg.constant` and scalar `z`. -/
def ShplonkCombination (M : BN254G1Model bp) (key : PackedKey) (proof : PackedProof)
    (claims : FListList) (wg : WeighResult) (z : ℕ) : Prop :=
  wg.ok = 1 ∧
  M.toG1GroupModel.toG (verifyPacked bn254CurveParams key proof claims).a =
    (frNeg bn254CurveParams.frMod wg.constant % bn254CurveParams.frMod) •
        M.toG1GroupModel.toG key.generator +
      (z % bn254CurveParams.frMod) • M.toG1GroupModel.toG proof.w2.point +
      g1TermSum M.toG1GroupModel wg.terms - M.toG1GroupModel.toG proof.w1.point ∧
  M.toG1GroupModel.toG (verifyPacked bn254CurveParams key proof claims).b =
    -M.toG1GroupModel.toG proof.w2.point

theorem shplonkCombination_exists (M : BN254G1Model bp) {key : PackedKey} {proof : PackedProof}
    {claims : FListList} (h : (verifyPacked bn254CurveParams key proof claims).ok = 1) :
    ∃ wg z, ShplonkCombination M key proof claims wg z := by
  have ⟨hfrPos, hfrLt⟩ := bn254CurveParams_frMod_bounds
  obtain ⟨_, _, _, wg, z, hwg, _, haEq, hbEq⟩ :=
    verifyPacked_shplonk_sound M.toG1GroupModel M.valid_of_g1Valid hfrPos hfrLt h
  exact ⟨wg, z, hwg, haEq, hbEq⟩

open Classical in
/-- The MSM terms and scalar of an accepted run, chosen from `ShplonkCombination`. -/
noncomputable def shplonkTerms (M : BN254G1Model bp) (key : PackedKey) (proof : PackedProof)
    (claims : FListList) : Option (WeighResult × ℕ) :=
  if h : ∃ wg z, ShplonkCombination M key proof claims wg z then
    some (Classical.choose h, Classical.choose (Classical.choose_spec h))
  else none

theorem shplonkTerms_spec (M : BN254G1Model bp) {key : PackedKey} {proof : PackedProof}
    {claims : FListList} (h : (verifyPacked bn254CurveParams key proof claims).ok = 1) :
    ∃ wg z, shplonkTerms M key proof claims = some (wg, z) ∧
      ShplonkCombination M key proof claims wg z := by
  have hex := shplonkCombination_exists M h
  exact ⟨_, _, by unfold shplonkTerms; split <;> rfl,
    Classical.choose_spec (Classical.choose_spec hex)⟩

/-- The polynomial an accepted algebraic opening makes vanish at `τ`, for the representation
`rep` of the points of the opening (`0` when the run is not accepted). -/
noncomputable def shplonkPolyOf (M : BN254G1Model bp) (key : PackedKey) (proof : PackedProof)
    (claims : FListList) (rep : G1Point → BN254Fr[X]) : BN254Fr[X] :=
  (shplonkTerms M key proof claims).elim 0 fun p =>
    C ((frNeg bn254CurveParams.frMod p.1.constant % bn254CurveParams.frMod : ℕ) : BN254Fr) *
        rep key.generator +
      C ((p.2 % bn254CurveParams.frMod : ℕ) : BN254Fr) * rep proof.w2.point +
      termsPoly rep p.1.terms - rep proof.w1.point - X * rep proof.w2.point

theorem termsRep_of_forall (M : BN254G1Model bp) {g : bp.G1} {τ : BN254Fr}
    {rep : G1Point → BN254Fr[X]} (h : ∀ P, AgmRep M g τ P (rep P)) :
    ∀ terms : G1TermList, TermsRep M g τ rep terms
  | .nil => trivial
  | .cons t rest => ⟨h t.point, termsRep_of_forall M h rest⟩

/-- **Pairing step of a SHPLONK stage (AGM).** For an accepted `verifyPacked` run whose
deferred pair passes the pairing check against honest anchors, and representations of all
points over the setup, `τ` is a root of `shplonkPolyOf`. -/
theorem shplonkPolyOf_root (M : BN254G1Model bp) {g : bp.G1} {anchors : bp.G2 × bp.G2}
    {τ : BN254Fr} (hA : HonestAnchors bp g anchors τ)
    {key : PackedKey} {proof : PackedProof} {claims : FListList}
    (hok : (verifyPacked bn254CurveParams key proof claims).ok = 1)
    (hpair : bn254DeferredVal bp anchors
      (M.toG (verifyPacked bn254CurveParams key proof claims).a,
       M.toG (verifyPacked bn254CurveParams key proof claims).b) = 1)
    (rep : G1Point → BN254Fr[X]) (hrep : ∀ P, AgmRep M g τ P (rep P)) :
    (shplonkPolyOf M key proof claims rep).eval τ = 0 := by
  obtain ⟨wg, z, hwz, _, haEq, hbEq⟩ := shplonkTerms_spec M hok
  have hterms := termsRep_of_forall M hrep wg.terms
  have hgen := hrep key.generator
  have hw1 := hrep proof.w1.point
  have hw2 := hrep proof.w2.point
  unfold shplonkPolyOf
  rw [hwz]
  simp only [Option.elim]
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
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X] at h0 ⊢
  have hτv : ((τ.val : ℕ) : BN254Fr) = τ := ZMod.natCast_zmod_val τ
  rw [hτv] at h0
  linear_combination h0

/-! ## Stage arguments viewed as packed-SHPLONK openings -/

/-- A stage argument `K` whose verifier includes an accepted `verifyPacked` run with a passing
pairing check on the anchors `anchors ω = ([1]₂, [τ]₂)` of the sample point:
* `opening x p` is the key, decoded proof and claims the verifier runs `verifyPacked` on;
* `rep r` reads the algebraic representation `r` as a polynomial per point;
* `rep_valid`: the representations `K.repValid` accepts are correct over the setup of `τOf ω`. -/
structure ShplonkView {Ω : Type} (K : KsSpec Ω) (bp : BilinearPairing) (M : BN254G1Model bp) where
  g : bp.G1
  anchors : Ω → bp.G2 × bp.G2
  τOf : Ω → BN254Fr
  honest : ∀ ω, HonestAnchors bp g (anchors ω) (τOf ω)
  opening : K.Stmt → K.Proof → Option (PackedKey × PackedProof × FListList)
  accepts : ∀ ω x p, K.verify ω x p → ∃ o, opening x p = some o ∧
    (verifyPacked bn254CurveParams o.1 o.2.1 o.2.2).ok = 1 ∧
    bn254DeferredVal bp (anchors ω)
      (M.toG (verifyPacked bn254CurveParams o.1 o.2.1 o.2.2).a,
       M.toG (verifyPacked bn254CurveParams o.1 o.2.1 o.2.2).b) = 1
  rep : K.Rep → G1Point → BN254Fr[X]
  rep_valid : ∀ ω o, K.repValid ω o → ∀ P, AgmRep M g (τOf ω) P (rep o.2.2 P)

/-- The SHPLONK polynomial of an adversary output. -/
noncomputable def ShplonkView.poly {Ω : Type} {K : KsSpec Ω} {M : BN254G1Model bp}
    (V : ShplonkView K bp M) (o : K.Stmt × K.Proof × K.Rep) : BN254Fr[X] :=
  (V.opening o.1 o.2.1).elim 0 fun kpc => shplonkPolyOf M kpc.1 kpc.2.1 kpc.2.2 (V.rep o.2.2)

/-- **Named assumption (heuristic assumption about the concrete-hash verifier): IOP step of a
packed-SHPLONK stage.**

For every algebraic adversary in the class `𝒜` there is an extractor in the class `ℰ`
(intended reading: an efficient algorithm given the adversary) such that the probability that the stage verifier accepts, the SHPLONK polynomial of the opening is
identically zero (the opening is an exact identity among the extracted polynomials), and the
extracted witness does not satisfy the stage relation, is at most `ε`.

What it covers: the quotient/permutation/lookup identities of the stage circuit, evaluated at
the Fiat–Shamir challenges that the stage program computes with the concrete BLAKE3, imply
that the extracted wire polynomials encode a satisfying lowered-circuit witness. The
verification runs inside the next stage's circuit, so no random-oracle argument applies to it.
The class `𝒜` is abstract (intended reading: running time at most `t`). If BLAKE3 behaved as a
random oracle, the Schwartz–Zippel analysis would give `ε ≈ (t + 1) · d / r` for constraint
degree times domain size `d` and `r = |BN254 Fr|`; that figure is a heuristic estimate. -/
def ShplonkIopKnowledgeSound {Ω : Type} [Fintype Ω] (K : KsSpec Ω) {M : BN254G1Model bp}
    (V : ShplonkView K bp M) (𝒜 : K.Adv → Prop) (ℰ : K.ExtClass) (ε : ℝ) : Prop :=
  ∀ A : K.Adv, 𝒜 A → K.Algebraic A →
    ∃ E : K.Ext, ℰ A E ∧
      prob (fun ω => K.verify ω (A.output ω).1 (A.output ω).2.1 ∧ V.poly (A.output ω) = 0 ∧
        ¬ K.rel ω (A.output ω).1 (E (A.output ω))) ≤ ε

/-- The `q`-DLOG reduction from a stage adversary: run it and find `τ` among the roots of the
SHPLONK polynomial of its output. -/
noncomputable def rootReduction {Ω : Type} {K : KsSpec Ω} {M : BN254G1Model bp}
    {P : PairingSetting BN254Fr} {D : ℕ} (Kz : KzgSetting K.setting P D) (V : ShplonkView K bp M)
    (A : Adversary K.setting (K.Stmt × K.Proof × K.Rep)) : Adversary K.setting BN254Fr :=
  A.post fun s o => kzgRootFinder (cast Kz.srs_eq s) (V.poly o)

/-- **Pairing step plus IOP step for one adversary.** For an algebraic adversary `A` in the
class of `ShplonkIopKnowledgeSound` whose root-finding reduction is within the `q`-DLOG budget
`tQ`, the extractor of the IOP assumption (in its class `ℰ`) fails on an accepted output with
probability at most `εQ tQ + εI`. The first term is proved from `q`-DLOG in the algebraic group model; the second
is the heuristic IOP assumption. The `q`-DLOG instance and the pairing anchors share the
trapdoor (`hτ`). -/
theorem shplonk_stage_extract {Ω : Type} [Fintype Ω] (K : KsSpec Ω)
    {M : BN254G1Model bp} (V : ShplonkView K bp M)
    {P : PairingSetting BN254Fr} {D : ℕ} (Kz : KzgSetting K.setting P D)
    (hτ : ∀ ω, Kz.τOf ω = V.τOf ω)
    {BudQ : ℕ → (K.setting.SRS → OracleComp K.setting.Q K.setting.R BN254Fr) → Prop}
    {εQ : ℕ → ℝ} (hQ : QDlogHard Kz BudQ εQ)
    {𝒜 : K.Adv → Prop} {ℰ : K.ExtClass} {εI : ℝ} (hI : ShplonkIopKnowledgeSound K V 𝒜 ℰ εI)
    (tQ : ℕ) (A : K.Adv) (hA : 𝒜 A) (hAlg : K.Algebraic A)
    (hRed : BudQ tQ (rootReduction Kz V A).run) :
    ∃ E : K.Ext, ℰ A E ∧ prob (K.FailEvent A E) ≤ εQ tQ + εI := by
  obtain ⟨E, hEℰ, hE⟩ := hI A hA hAlg
  refine ⟨E, hEℰ, ?_⟩
  have hsplit : prob (K.FailEvent A E) ≤
      prob (fun ω => (rootReduction Kz V A).output ω = Kz.τOf ω) +
      prob (fun ω => K.verify ω (A.output ω).1 (A.output ω).2.1 ∧ V.poly (A.output ω) = 0 ∧
        ¬ K.rel ω (A.output ω).1 (E (A.output ω))) := by
    refine (prob_mono ?_).trans (prob_or_le _ _)
    intro ω hfail
    obtain ⟨hv, hr⟩ := hfail
    by_cases h0 : V.poly (A.output ω) = 0
    · exact Or.inr ⟨hv, h0, hr⟩
    · left
      simp only [rootReduction, Adversary.output_post, Kz.srs_honest]
      apply kzgRootFinder_eq P h0
      obtain ⟨⟨k, pr, cl⟩, ho, hok, hpair⟩ := V.accepts ω _ _ hv
      rw [hτ]
      unfold ShplonkView.poly
      rw [ho]
      exact shplonkPolyOf_root M (V.honest ω) hok hpair _ (V.rep_valid ω _ (hAlg ω))
  have hq := hQ tQ _ hRed
  linarith

/-- **Knowledge soundness of a packed-SHPLONK stage.** Under `q`-DLOG for the setup, with the
root-finding reduction of every adversary of the class `𝒜` within the budget `tQ`, and the
heuristic IOP assumption for `𝒜` with extractor class `ℰ` and error `εI`, the stage argument
is knowledge sound against `𝒜` with extractors in `ℰ` and error `εQ tQ + εI`. -/
theorem shplonk_stage_knowledgeSound {Ω : Type} [Fintype Ω] (K : KsSpec Ω)
    {M : BN254G1Model bp} (V : ShplonkView K bp M)
    {P : PairingSetting BN254Fr} {D : ℕ} (Kz : KzgSetting K.setting P D)
    (hτ : ∀ ω, Kz.τOf ω = V.τOf ω)
    {BudQ : ℕ → (K.setting.SRS → OracleComp K.setting.Q K.setting.R BN254Fr) → Prop}
    {εQ : ℕ → ℝ} (hQ : QDlogHard Kz BudQ εQ)
    {𝒜 : K.Adv → Prop} {ℰ : K.ExtClass} {εI : ℝ} (hI : ShplonkIopKnowledgeSound K V 𝒜 ℰ εI)
    (tQ : ℕ) (hRed : ∀ A : K.Adv, 𝒜 A → BudQ tQ (rootReduction Kz V A).run) :
    KnowledgeSoundWith K 𝒜 ℰ (εQ tQ + εI) :=
  fun A hA hAlg => shplonk_stage_extract K V Kz hτ hQ hI tQ A hA hAlg (hRed A hA)

/-- Non-vacuity: `ShplonkIopKnowledgeSound` holds with error `1` for every class, with the
class of all extractors, when witnesses exist. -/
theorem shplonkIopKnowledgeSound_one {Ω : Type} [Fintype Ω] (K : KsSpec Ω)
    {M : BN254G1Model bp} (V : ShplonkView K bp M) (w : K.Wit) (𝒜 : K.Adv → Prop) :
    ShplonkIopKnowledgeSound K V 𝒜 (fun _ _ => True) 1 :=
  fun _ _ _ => ⟨fun _ => w, trivial, prob_le_one _⟩

/-- Non-vacuity: `ShplonkIopKnowledgeSound` holds with error `0` for the adversaries that have
an honest extractor, with honest extractors. -/
theorem shplonkIopKnowledgeSound_honest {Ω : Type} [Fintype Ω] (K : KsSpec Ω)
    {M : BN254G1Model bp} (V : ShplonkView K bp M) :
    ShplonkIopKnowledgeSound K V (fun A => ∃ E, K.HonestExtractor A E) K.HonestExtractor 0 := by
  rintro A ⟨E, hE⟩ _
  exact ⟨E, hE, (prob_eq_zero_of_forall_not fun ω h => h.2.2 (hE ω)).le⟩

/-- Refutability: if an algebraic adversary gets the stage verifier to accept, on every sample
point, an opening whose SHPLONK polynomial vanishes and whose statement has no witness, then
`ShplonkIopKnowledgeSound` fails for the class of all adversaries, every extractor class and
every error below `1`. -/
theorem not_shplonkIopKnowledgeSound_of_false_accept {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (K : KsSpec Ω) {M : BN254G1Model bp} (V : ShplonkView K bp M) (ℰ : K.ExtClass) (A : K.Adv)
    (hAlg : K.Algebraic A) (hacc : ∀ ω, K.verify ω (A.output ω).1 (A.output ω).2.1)
    (hpoly : ∀ ω, V.poly (A.output ω) = 0) (hnw : ∀ ω w, ¬ K.rel ω (A.output ω).1 w)
    {ε : ℝ} (hε : ε < 1) : ¬ ShplonkIopKnowledgeSound K V (fun _ => True) ℰ ε := by
  intro h
  obtain ⟨E, -, hE⟩ := h A trivial hAlg
  rw [prob_eq_one_of_forall fun ω => ⟨hacc ω, hpoly ω, hnw ω _⟩] at hE
  linarith

end IxCCAiur.Compression.ShplonkStageKs
