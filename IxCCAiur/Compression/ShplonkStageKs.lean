import IxCCAiur.Compression.ShplonkAgm
import Ix.Cert.Crypto.ExtractionWith

/-! # Knowledge soundness of a packed-SHPLONK stage: `q`-DLOG plus the IOP step

A compression stage whose verifier runs `KzgPackedPure.verifyPacked` and whose deferred pair
`(a, b)` passes the pairing check `e(a, [1]₂) · e(b, [τ]₂) = 1` is a packed-SHPLONK argument.
The statements here are generic in the pairing curve (`ShplonkCurve r`). Knowledge soundness
splits into two parts.

* **Pairing step (proved).** In the algebraic group model every point the adversary outputs
  comes with a polynomial `f` such that the point is `[f(τ)]g`. For an accepted run the terms
  of the deferred pair are computed from the key, proof and claims (`verifyPackedTerms`), and
  the pairing check forces `τ` to be a root of the SHPLONK polynomial `ShplonkView.poly`
  (`ShplonkCurve.shplonkPolyOf_root`). The reduction `rootReduction` runs the adversary, forms
  that polynomial and returns its root `x` with `[x]₁ = [τ]₁` (`kzgRootFinder`, uniquely
  specified). Whenever the polynomial is nonzero on an accepted algebraic output, the reduction
  returns `τ` (`rootReduction_correct`); hence the failure probability of any extractor is at
  most the reduction's `q`-DLOG success probability plus the probability of the IOP event
  (`shplonk_stage_fail_le`). Neither statement has a hypothesis about running time.
* **IOP step (assumed, `ShplonkIopKnowledgeSound`).** If the polynomial is identically zero,
  the accepted opening is an exact identity among the extracted polynomials. That this
  identity, together with the Fiat–Shamir challenges the stage program computes with the
  concrete BLAKE3, yields a witness of the stage relation is a heuristic assumption about that
  verifier: the verification runs inside the next stage's circuit, so no random-oracle
  argument applies to it.

**Running time.** Lean has no model of running time. `QDlogHard Kz BudQ εQ` bounds the success
of adversaries satisfying an abstract budget predicate `BudQ t`, and the only statement about
running time is the hypothesis that the reduction satisfies `BudQ` at the stated budget. The
budget is stated as the adversary's budget plus the extractors' budgets plus the reduction's own
work (`ReductionCost`: decoding, recomputing the terms, forming the polynomial, and root finding
for a polynomial of degree at most `d`), all abstract numbers.
-/

set_option autoImplicit false

namespace IxCCAiur.Compression.ShplonkStageKs

open Polynomial
open KzgWire KzgPackedPure
open IxCCAiur.Compression.ShplonkAgm
open Ix.Cert.Crypto
open Ix.Cert.Crypto.KzgAgm

variable {r : ℕ} [hr : Fact r.Prime]

/-! ## Stage arguments viewed as packed-SHPLONK openings -/

/-- A stage argument `K` whose verifier includes an accepted `verifyPacked` run with a passing
pairing check on the anchors `anchors ω = ([1]₂, [τ]₂)` of the sample point, over the curve `C`:
* `opening x p` is the key, decoded proof and claims the verifier runs `verifyPacked` on;
* `rep o` reads the algebraic representation of the output `o` as a polynomial per point;
* `rep_valid`: the representations `K.repValid` accepts are correct over the setup of `τOf ω`. -/
structure ShplonkView {Ω : Type} (K : KsSpec Ω) (C : ShplonkCurve r) where
  g : C.G1
  anchors : Ω → C.G2 × C.G2
  τOf : Ω → ZMod r
  honest : ∀ ω, C.HonestAnchors g (anchors ω) (τOf ω)
  opening : K.Stmt → K.Proof → Option (PackedKey × PackedProof × FListList)
  accepts : ∀ ω x p, K.verify ω x p → ∃ o, opening x p = some o ∧
    (verifyPacked C.c o.1 o.2.1 o.2.2).ok = 1 ∧
    C.deferredVal (anchors ω)
      (C.M.toG (verifyPacked C.c o.1 o.2.1 o.2.2).a,
       C.M.toG (verifyPacked C.c o.1 o.2.1 o.2.2).b) = 1
  rep : K.Rep → G1Point → (ZMod r)[X]
  rep_valid : ∀ ω o, K.repValid ω o → ∀ P, C.AgmRep g (τOf ω) P (rep o.2.2 P)

/-- The SHPLONK polynomial of an adversary output: `shplonkPolyOf` of its opening and
representation (`0` if the statement and proof name no opening). -/
noncomputable def ShplonkView.poly {Ω : Type} {K : KsSpec Ω} {C : ShplonkCurve r}
    (V : ShplonkView K C) (o : K.Stmt × K.Proof × K.Rep) : (ZMod r)[X] :=
  (V.opening o.1 o.2.1).elim 0 fun kpc => C.shplonkPolyOf kpc.1 kpc.2.1 kpc.2.2 (V.rep o.2.2)

/-- On an accepted output with valid representations, `τ` is a root of the SHPLONK
polynomial. -/
theorem ShplonkView.poly_root {Ω : Type} {K : KsSpec Ω} {C : ShplonkCurve r}
    (V : ShplonkView K C) {ω : Ω} {o : K.Stmt × K.Proof × K.Rep} (hv : K.verify ω o.1 o.2.1)
    (hrep : K.repValid ω o) : (V.poly o).eval (V.τOf ω) = 0 := by
  obtain ⟨⟨k, pr, cl⟩, ho, hok, hpair⟩ := V.accepts ω _ _ hv
  unfold ShplonkView.poly
  rw [ho]
  exact C.shplonkPolyOf_root (V.honest ω) hok hpair _ (V.rep_valid ω o hrep)

/-- **Named assumption (heuristic assumption about the concrete-hash verifier): IOP step of a
packed-SHPLONK stage.**

For every algebraic adversary in the class `𝒜` there is an extractor in the class `ℰ`
(intended reading: an efficient algorithm given the adversary) such that the probability that
the stage verifier accepts, the SHPLONK polynomial of the opening is identically zero (the
opening is an exact identity among the extracted polynomials), and the extracted witness does
not satisfy the stage relation, is at most `ε`.

What it covers: the quotient/permutation/lookup identities of the stage circuit, evaluated at
the Fiat–Shamir challenges that the stage program computes with the concrete BLAKE3, imply
that the extracted wire polynomials encode a satisfying lowered-circuit witness. The
verification runs inside the next stage's circuit, so no random-oracle argument applies to it.
The class `𝒜` is abstract (intended reading: running time at most `t`). If BLAKE3 behaved as a
random oracle, the Schwartz–Zippel analysis would give `ε ≈ (t + 1) · d / r` for constraint
degree times domain size `d`; that figure is a heuristic estimate. -/
def ShplonkIopKnowledgeSound {Ω : Type} [Fintype Ω] (K : KsSpec Ω) {C : ShplonkCurve r}
    (V : ShplonkView K C) (𝒜 : K.Adv → Prop) (ℰ : K.ExtClass) (ε : ℝ) : Prop :=
  ∀ A : K.Adv, 𝒜 A → K.Algebraic A →
    ∃ E : K.Ext, ℰ A E ∧
      prob (fun ω => K.verify ω (A.output ω).1 (A.output ω).2.1 ∧ V.poly (A.output ω) = 0 ∧
        ¬ K.rel ω (A.output ω).1 (E (A.output ω))) ≤ ε

/-! ## The reduction to `q`-DLOG -/

/-- The `q`-DLOG reduction from a stage adversary `A`: run `A`, form the SHPLONK polynomial of
its output from the terms of the opening and the representation, and return its root `x` with
`[x]₁ = [τ]₁` (`kzgRootFinder`, which is determined by the setup and the polynomial,
`kzgRootFinder_unique`). It queries the oracle only through `A`. -/
noncomputable def rootReduction {Ω : Type} {K : KsSpec Ω} {C : ShplonkCurve r}
    {P : PairingSetting (ZMod r)} {D : ℕ} (Kz : KzgSetting K.setting P D) (V : ShplonkView K C)
    (A : Adversary K.setting (K.Stmt × K.Proof × K.Rep)) : Adversary K.setting (ZMod r) :=
  A.post fun s o => kzgRootFinder (cast Kz.srs_eq s) (V.poly o)

/-- The reduction's output on a sample point: the `KZG` root of the SHPLONK polynomial of the
adversary's output for the setup of that point. -/
theorem rootReduction_output {Ω : Type} {K : KsSpec Ω} {C : ShplonkCurve r}
    {P : PairingSetting (ZMod r)} {D : ℕ} (Kz : KzgSetting K.setting P D) (V : ShplonkView K C)
    (A : Adversary K.setting (K.Stmt × K.Proof × K.Rep)) (ω : Ω) :
    (rootReduction Kz V A).output ω =
      kzgRootFinder (srsOf P D (Kz.τOf ω)) (V.poly (A.output ω)) := by
  simp only [rootReduction, Adversary.output_post, Kz.srs_honest]

/-- **Correctness of the reduction.** On a sample point where the stage verifier accepts the
adversary's output, its representations are valid, and its SHPLONK polynomial is nonzero, the
reduction returns the trapdoor. No hypothesis on running time. -/
theorem rootReduction_correct {Ω : Type} {K : KsSpec Ω} {C : ShplonkCurve r}
    (V : ShplonkView K C) {P : PairingSetting (ZMod r)} {D : ℕ} (Kz : KzgSetting K.setting P D)
    (hτ : ∀ ω, Kz.τOf ω = V.τOf ω) (A : Adversary K.setting (K.Stmt × K.Proof × K.Rep)) (ω : Ω)
    (hv : K.verify ω (A.output ω).1 (A.output ω).2.1) (hrep : K.repValid ω (A.output ω))
    (h0 : V.poly (A.output ω) ≠ 0) :
    (rootReduction Kz V A).output ω = Kz.τOf ω := by
  rw [rootReduction_output]
  apply kzgRootFinder_eq P h0
  rw [hτ]
  exact V.poly_root hv hrep

/-- **Pairing step, probabilistic form.** For an algebraic adversary `A` and any extractor `E`,
the probability that the stage verifier accepts while `E` fails is at most the probability that
the reduction outputs the trapdoor plus the probability of the IOP event (accepted, identically
zero polynomial, `E` fails). No hypothesis on running time. -/
theorem shplonk_stage_fail_le {Ω : Type} [Fintype Ω] (K : KsSpec Ω) {C : ShplonkCurve r}
    (V : ShplonkView K C) {P : PairingSetting (ZMod r)} {D : ℕ} (Kz : KzgSetting K.setting P D)
    (hτ : ∀ ω, Kz.τOf ω = V.τOf ω) (A : K.Adv) (hAlg : K.Algebraic A) (E : K.Ext) :
    prob (K.FailEvent A E) ≤
      prob (fun ω => (rootReduction Kz V A).output ω = Kz.τOf ω) +
      prob (fun ω => K.verify ω (A.output ω).1 (A.output ω).2.1 ∧ V.poly (A.output ω) = 0 ∧
        ¬ K.rel ω (A.output ω).1 (E (A.output ω))) := by
  refine (prob_mono ?_).trans (prob_or_le _ _)
  intro ω hfail
  obtain ⟨hv, hrel⟩ := hfail
  by_cases h0 : V.poly (A.output ω) = 0
  · exact Or.inr ⟨hv, h0, hrel⟩
  · exact Or.inl (rootReduction_correct V Kz hτ A ω hv (hAlg ω) h0)

/-- The work of the root-finding reduction besides running the adversary and the extractors it
is built from, as abstract numbers: decoding the stage's key, proof and claims from the
adversary's output, recomputing the opening terms (`verifyPackedTerms`), forming the SHPLONK
polynomial, and root finding for a polynomial of degree at most `d` over the scalar field with
a comparison of `[x]₁` against `[τ]₁` per root. -/
structure ReductionCost where
  decode : ℕ
  terms : ℕ
  poly : ℕ
  rootFind : ℕ → ℕ

/-- The reduction's own work for SHPLONK polynomials of degree at most `d`. -/
def ReductionCost.total (rc : ReductionCost) (d : ℕ) : ℕ :=
  rc.decode + rc.terms + rc.poly + rc.rootFind d

/-- **Pairing step plus IOP step for one adversary.** For an algebraic adversary `A` in the
class of `ShplonkIopKnowledgeSound`, the extractor of the IOP assumption (in its class `ℰ`)
fails on an accepted output with probability at most `εQ tQ + εI`, given that the reduction
satisfies the `q`-DLOG budget predicate at `tQ` (`hRed`, the only hypothesis about running
time). The `q`-DLOG instance and the pairing anchors share the trapdoor (`hτ`). -/
theorem shplonk_stage_extract {Ω : Type} [Fintype Ω] (K : KsSpec Ω) {C : ShplonkCurve r}
    (V : ShplonkView K C) {P : PairingSetting (ZMod r)} {D : ℕ} (Kz : KzgSetting K.setting P D)
    (hτ : ∀ ω, Kz.τOf ω = V.τOf ω)
    {BudQ : ℕ → (K.setting.SRS → OracleComp K.setting.Q K.setting.R (ZMod r)) → Prop}
    {εQ : ℕ → ℝ} (hQ : QDlogHard Kz BudQ εQ)
    {𝒜 : K.Adv → Prop} {ℰ : K.ExtClass} {εI : ℝ} (hI : ShplonkIopKnowledgeSound K V 𝒜 ℰ εI)
    (tQ : ℕ) (A : K.Adv) (hA : 𝒜 A) (hAlg : K.Algebraic A)
    (hRed : BudQ tQ (rootReduction Kz V A).run) :
    ∃ E : K.Ext, ℰ A E ∧ prob (K.FailEvent A E) ≤ εQ tQ + εI := by
  obtain ⟨E, hEℰ, hE⟩ := hI A hA hAlg
  refine ⟨E, hEℰ, ?_⟩
  have hsplit := shplonk_stage_fail_le K V Kz hτ A hAlg E
  have hq := hQ tQ _ hRed
  linarith

/-- **Knowledge soundness of a packed-SHPLONK stage.** Under `q`-DLOG for the setup, with the
reduction of every adversary of the class `𝒜` within the budget `tQ`, and the heuristic IOP
assumption for `𝒜` with extractor class `ℰ` and error `εI`, the stage argument is knowledge
sound against `𝒜` with extractors in `ℰ` and error `εQ tQ + εI`. -/
theorem shplonk_stage_knowledgeSound {Ω : Type} [Fintype Ω] (K : KsSpec Ω) {C : ShplonkCurve r}
    (V : ShplonkView K C) {P : PairingSetting (ZMod r)} {D : ℕ} (Kz : KzgSetting K.setting P D)
    (hτ : ∀ ω, Kz.τOf ω = V.τOf ω)
    {BudQ : ℕ → (K.setting.SRS → OracleComp K.setting.Q K.setting.R (ZMod r)) → Prop}
    {εQ : ℕ → ℝ} (hQ : QDlogHard Kz BudQ εQ)
    {𝒜 : K.Adv → Prop} {ℰ : K.ExtClass} {εI : ℝ} (hI : ShplonkIopKnowledgeSound K V 𝒜 ℰ εI)
    (tQ : ℕ) (hRed : ∀ A : K.Adv, 𝒜 A → BudQ tQ (rootReduction Kz V A).run) :
    KnowledgeSoundWith K 𝒜 ℰ (εQ tQ + εI) :=
  fun A hA hAlg => shplonk_stage_extract K V Kz hτ hQ hI tQ A hA hAlg (hRed A hA)

/-! ## Controls -/

/-- Non-vacuity: `ShplonkIopKnowledgeSound` holds with error `1` for every class, with the
class of all extractors, when witnesses exist. -/
theorem shplonkIopKnowledgeSound_one {Ω : Type} [Fintype Ω] (K : KsSpec Ω) {C : ShplonkCurve r}
    (V : ShplonkView K C) (w : K.Wit) (𝒜 : K.Adv → Prop) :
    ShplonkIopKnowledgeSound K V 𝒜 (fun _ _ => True) 1 :=
  fun _ _ _ => ⟨fun _ => w, trivial, prob_le_one _⟩

/-- Non-vacuity: `ShplonkIopKnowledgeSound` holds with error `0` for the adversaries that have
an honest extractor, with honest extractors. -/
theorem shplonkIopKnowledgeSound_honest {Ω : Type} [Fintype Ω] (K : KsSpec Ω)
    {C : ShplonkCurve r} (V : ShplonkView K C) :
    ShplonkIopKnowledgeSound K V (fun A => ∃ E, K.HonestExtractor A E) K.HonestExtractor 0 := by
  rintro A ⟨E, hE⟩ _
  exact ⟨E, hE, (prob_eq_zero_of_forall_not fun ω h => h.2.2 (hE ω)).le⟩

/-- Refutability: if an algebraic adversary gets the stage verifier to accept, on every sample
point, an opening whose SHPLONK polynomial vanishes and whose statement has no witness, then
`ShplonkIopKnowledgeSound` fails for the class of all adversaries, every extractor class and
every error below `1`. -/
theorem not_shplonkIopKnowledgeSound_of_false_accept {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (K : KsSpec Ω) {C : ShplonkCurve r} (V : ShplonkView K C) (ℰ : K.ExtClass) (A : K.Adv)
    (hAlg : K.Algebraic A) (hacc : ∀ ω, K.verify ω (A.output ω).1 (A.output ω).2.1)
    (hpoly : ∀ ω, V.poly (A.output ω) = 0) (hnw : ∀ ω w, ¬ K.rel ω (A.output ω).1 w)
    {ε : ℝ} (hε : ε < 1) : ¬ ShplonkIopKnowledgeSound K V (fun _ => True) ℰ ε := by
  intro h
  obtain ⟨E, -, hE⟩ := h A trivial hAlg
  rw [prob_eq_one_of_forall fun ω => ⟨hacc ω, hpoly ω, hnw ω _⟩] at hE
  linarith

/-- Refutability of `q`-DLOG together with the budget statement: if an algebraic adversary gets
the stage verifier to accept, on every sample point, an opening whose SHPLONK polynomial is
nonzero (a break of evaluation binding), then `QDlogHard` with error below `1` at `tQ` and the
budget statement for that adversary's reduction at `tQ` cannot both hold. -/
theorem not_qdlog_and_budget_of_binding_break {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (K : KsSpec Ω) {C : ShplonkCurve r} (V : ShplonkView K C) {P : PairingSetting (ZMod r)}
    {D : ℕ} (Kz : KzgSetting K.setting P D) (hτ : ∀ ω, Kz.τOf ω = V.τOf ω)
    {BudQ : ℕ → (K.setting.SRS → OracleComp K.setting.Q K.setting.R (ZMod r)) → Prop}
    {εQ : ℕ → ℝ} (tQ : ℕ) (hεQ : εQ tQ < 1) (A : K.Adv) (hAlg : K.Algebraic A)
    (hacc : ∀ ω, K.verify ω (A.output ω).1 (A.output ω).2.1)
    (hpoly : ∀ ω, V.poly (A.output ω) ≠ 0) :
    ¬ (QDlogHard Kz BudQ εQ ∧ BudQ tQ (rootReduction Kz V A).run) := by
  rintro ⟨hQ, hB⟩
  have h := hQ tQ _ hB
  rw [prob_eq_one_of_forall fun ω => rootReduction_correct V Kz hτ A ω (hacc ω) (hAlg ω)
    (hpoly ω)] at h
  linarith

end IxCCAiur.Compression.ShplonkStageKs
