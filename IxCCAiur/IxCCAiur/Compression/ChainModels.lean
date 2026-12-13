import IxCCAiur.Compression.RunChainChildren
import Ix.Cert.Crypto.Models

/-! # Models of the heuristic chain assumptions and of the closure hypotheses

The run-chain theorems (`RunChain.l3_run_chain_sound_bn254`,
`RunChain.Bls.l3_run_chain_sound_bls12381`) take each assumption about a concrete-hash verifier
as a `Prop` indexed by an adversary class `𝒜`, an extractor class `ℰ` and an error `ε`
(`KnowledgeSoundWith`), and the closure of the adversary classes under composition with
extractors of the previous classes as `ChainClosureBN254` / `ChainClosureBLS12381`. This module
shows that these hypotheses are neither inconsistent nor trivially true, and that the closure
must be restricted to extractors in the classes.

* **Non-vacuity.** Every assumption holds with error `1` for every adversary class with the
  class of all extractors (`…_one`), and with error `0` for the adversaries that have an honest
  extractor, with honest extractors (`…_honest`: `KsSpec.HonestExtractor`, an extractor whose
  witness satisfies the relation on every sample point); the event assumptions hold with error
  `0` for adversaries whose pairs never collide or whose fold queries are never bad.
* **Refutability.** With the class of all adversaries and an error below `1`, every knowledge
  assumption fails, for every extractor class, as soon as some algebraic adversary gets the
  verifier to accept, on every sample point, a statement without a witness
  (`not_…_of_false_accept`); the collision and fold assumptions fail as soon as some fixed output
  is a collision or a bad query (`not_…_of_forall`). `ChainAudit.not_blake3CollisionResistant_all`
  discharges the hypothesis for `Blake3CollisionResistant` outright.
* **Closure.** `chainClosureBN254_true` / `chainClosureBLS12381_true`: with every adversary
  class `fun _ => True` the closure holds for all extractor classes, and with `ε = 1` every
  assumption holds (`bn254_chain_assumptions_consistent`,
  `bls12381_chain_assumptions_consistent`). `chainClosureBN254_honest` /
  `chainClosureBLS12381_honest`: with honest extractor classes, the top class of the adversaries
  whose run is honest at every stage for honest extractors (`HonestRunBN254`,
  `HonestRunBLS12381`) is closed, and every assumption holds there with `ε = 0`.
* **The old closure shape.** `not_closure_all_extractors_43_bn254`: a closure hypothesis over
  all extractor functions (the shape without extractor classes) together with the stage-4 →
  stage-3 assumption at an error below `1` is contradictory as soon as some top-class adversary
  and some decodable wire assignment give an accepted stage-4 statement without stage-3 witness
  on every sample point: the closure puts the composition with the constant extractor that
  returns that assignment into the stage class.
* **The root step with its children.** `RootChildrenKnowledgeSound` (`RunChain.ksRootC`) has the
  same controls (`rootChildrenKnowledgeSound_one`, `…_honest`, `not_…_of_false_accept`).
* **The SHPLONK stages, per curve.** The `q`-DLOG reduction is a definition
  (`ShplonkStageKs.rootReduction`) whose correctness is proved
  (`ShplonkStageKs.rootReduction_correct`); `q`-DLOG hardness (`QDlogHard`) is assumed, and the
  budget statements `hRed43`, `hRed32` are the only assumptions about running time. For both
  curves: the IOP step `ShplonkIopKnowledgeSound` has the controls `shplonkIop{43,32}[Bls]_one`,
  `…_honest` and `not_shplonkIop{43,32}[Bls]_of_false_accept`; `q`-DLOG with error `1` for the
  budget predicate `fun _ _ => True` together with the budget statements at any budgets is the
  consistency instance (`bn254_chain_assumptions_consistent`,
  `bls12381_chain_assumptions_consistent`); `not_qdlog_and_budget{43,32}_{bn254,bls12381}`
  refute `q`-DLOG together with the budget statement when an algebraic adversary breaks
  evaluation binding on every sample point. The setup models `ShplonkAgm.HonestAnchors` and
  `ShplonkAgm.HonestAnchorsBls` are satisfiable (`ShplonkAgm.honestAnchors_toy`,
  `honestAnchorsBls_toy`).
-/

set_option autoImplicit false

namespace IxCCAiur.Compression.ChainModels

noncomputable section

open Ix.Cert.AiurCompression
open Ix.Cert.Crypto
open Ix.Cert.Crypto.KzgAgm (PairingSetting KzgSetting QDlogHard)
open Ix.Cert.Aggr.Recursion (ByteNode)
open IxCCAiur.Compression.KzgPairingSpec
open IxCCAiur.Compression.ShplonkStageKs
open IxCCAiur.Compression.TerminalChain (PlonkBsb22KnowledgeSoundWith)
open IxCCAiur.Compression.RunChain
open Polynomial

/-! ## Event assumptions -/

section Events

variable {Ω : Type} [Fintype Ω] (S : Setting Ω)

theorem blake3CollisionResistant_one (𝒜 : Adversary S (List UInt8 × List UInt8) → Prop) :
    Blake3CollisionResistant S 𝒜 1 :=
  fun _ _ => prob_le_one _

/-- Adversaries whose output pair is never a BLAKE3 collision. -/
def NoBlake3Collision (B : Adversary S (List UInt8 × List UInt8)) : Prop :=
  ∀ ω, ¬ Blake3Collision (B.output ω).1 (B.output ω).2

theorem blake3CollisionResistant_honest :
    Blake3CollisionResistant S (NoBlake3Collision S) 0 :=
  fun _ hB => (prob_eq_zero_of_forall_not hB).le

theorem kzgBlake3CollisionResistant_one
    (𝒜 : Adversary S (KzgWire.ByteList × KzgWire.ByteList) → Prop) :
    KzgBlake3CollisionResistant S 𝒜 1 :=
  fun _ _ => prob_le_one _

/-- Adversaries whose output pair is never a collision of the in-circuit BLAKE3. -/
def NoKzgBlake3Collision (B : Adversary S (KzgWire.ByteList × KzgWire.ByteList)) : Prop :=
  ∀ ω, ¬ KzgBlake3Collision (B.output ω).1 (B.output ω).2

theorem kzgBlake3CollisionResistant_honest :
    KzgBlake3CollisionResistant S (NoKzgBlake3Collision S) 0 :=
  fun _ hB => (prob_eq_zero_of_forall_not hB).le

/-- Refutability: a collision of the in-circuit BLAKE3, output by a constant adversary, refutes
`KzgBlake3CollisionResistant` for the class of all adversaries with any error below `1`. -/
theorem not_kzgBlake3CollisionResistant_of_forall [Nonempty Ω] {a b : KzgWire.ByteList}
    (hab : KzgBlake3Collision a b) {ε : ℝ} (hε : ε < 1) :
    ¬ KzgBlake3CollisionResistant S (fun _ => True) ε := by
  intro h
  have h1 := h (Adversary.const (a, b)) trivial
  simp only [Adversary.output_const] at h1
  rw [prob_eq_one_of_forall fun _ => hab] at h1
  linarith

variable (bp : Ix.Cert.Compression.OuterRelation.BilinearPairing) (M : BN254G1Model bp)
  (anch : S.SRS → bp.G2 × bp.G2)

theorem foldChallengeBoundBN254_one (𝒜 : Adversary S (Option FoldQuery) → Prop) :
    FoldChallengeBoundBN254 S bp M anch 𝒜 1 :=
  fun _ _ => prob_le_one _

/-- Adversaries whose fold query is never bad for the anchors of the sample point. -/
def NoFoldBadBN254 (B : Adversary S (Option FoldQuery)) : Prop :=
  ∀ ω, ¬ ∃ x, B.output ω = some x ∧ FoldBadBN254 bp M (anch (S.srs ω)) x

theorem foldChallengeBoundBN254_honest :
    FoldChallengeBoundBN254 S bp M anch (NoFoldBadBN254 S bp M anch) 0 :=
  fun _ hB => (prob_eq_zero_of_forall_not hB).le

/-- Refutability: a fold query that is bad for every setup refutes `FoldChallengeBoundBN254`
for the class of all adversaries with any error below `1`. -/
theorem not_foldChallengeBoundBN254_of_forall [Nonempty Ω] {x : FoldQuery}
    (hx : ∀ s, FoldBadBN254 bp M (anch s) x) {ε : ℝ} (hε : ε < 1) :
    ¬ FoldChallengeBoundBN254 S bp M anch (fun _ => True) ε :=
  not_eventBound_of_forall (fun ω o => ∃ x, o = some x ∧ FoldBadBN254 bp M (anch (S.srs ω)) x)
    (Adversary.const (some x)) (fun _ => ⟨x, rfl, hx _⟩) hε

end Events

section EventsBls

variable {Ω : Type} [Fintype Ω] (S : Setting Ω)
  (bp : Ix.Cert.Compression.Bls12381.OuterRelation.Bls12381BilinearPairing)
  (M : BLS12381G1Model bp) (anch : S.SRS → bp.G2 × bp.G2)

theorem foldChallengeBoundBLS12381_one (𝒜 : Adversary S (Option FoldQuery) → Prop) :
    RunChain.Bls.FoldChallengeBoundBLS12381 S bp M anch 𝒜 1 :=
  fun _ _ => prob_le_one _

/-- Adversaries whose fold query is never bad for the anchors of the sample point. -/
def NoFoldBadBLS12381 (B : Adversary S (Option FoldQuery)) : Prop :=
  ∀ ω, ¬ ∃ x, B.output ω = some x ∧ RunChain.Bls.FoldBadBLS12381 bp M (anch (S.srs ω)) x

theorem foldChallengeBoundBLS12381_honest :
    RunChain.Bls.FoldChallengeBoundBLS12381 S bp M anch (NoFoldBadBLS12381 S bp M anch) 0 :=
  fun _ hB => (prob_eq_zero_of_forall_not hB).le

theorem not_foldChallengeBoundBLS12381_of_forall [Nonempty Ω] {x : FoldQuery}
    (hx : ∀ s, RunChain.Bls.FoldBadBLS12381 bp M (anch s) x) {ε : ℝ} (hε : ε < 1) :
    ¬ RunChain.Bls.FoldChallengeBoundBLS12381 S bp M anch (fun _ => True) ε :=
  not_eventBound_of_forall
    (fun ω o => ∃ x, o = some x ∧ RunChain.Bls.FoldBadBLS12381 bp M (anch (S.srs ω)) x)
    (Adversary.const (some x)) (fun _ => ⟨x, rfl, hx _⟩) hε

end EventsBls


/-- Stage-3 data with key `k` and everything else zero or empty. -/
def junkData3 (k : KzgWire.PackedKey) : Data3 := (k, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, 0, [], [], [])

/-! ## The terminal (BN254) -/

section TerminalBN254

variable {Ω : Type} [Fintype Ω] {sha256 : List UInt8 → List UInt8}
  (key : AiurScsTerminalKey sha256) (arg : TerminalArgument Ω)

theorem plonkBsb22KnowledgeSoundWith_one (𝒜 : (terminalKsSpec key arg).Adv → Prop) :
    PlonkBsb22KnowledgeSoundWith key arg 𝒜 (fun _ _ => True) 1 :=
  knowledgeSoundWith_one _ (fun _ => 0) 𝒜

theorem plonkBsb22KnowledgeSoundWith_honest :
    PlonkBsb22KnowledgeSoundWith key arg (fun A => ∃ E, (terminalKsSpec key arg).HonestExtractor A E)
      (terminalKsSpec key arg).HonestExtractor 0 :=
  knowledgeSoundWith_honest _

theorem not_plonkBsb22KnowledgeSoundWith_of_false_accept [Nonempty Ω]
    (ℰ : (terminalKsSpec key arg).ExtClass)
    (A : Adversary arg.setting (Vector UInt8 32 × List UInt8 × arg.Rep))
    (hAlg : ∀ ω, arg.repValid ω (A.output ω))
    (hacc : ∀ ω, arg.plonkVerify ω key.vkBytes (terminalPublics (A.output ω).1) (A.output ω).2.1)
    (hnw : ∀ ω w, ¬ key.spec.scs.Satisfied w (terminalPublics (A.output ω).1) (arg.bsb22 ω))
    {ε : ℝ} (hε : ε < 1) : ¬ PlonkBsb22KnowledgeSoundWith key arg (fun _ => True) ℰ ε :=
  not_knowledgeSoundWith_of_false_accept (terminalKsSpec key arg) ℰ A hAlg hacc hnw hε

end TerminalBN254

/-! ## Stage assumptions (BN254) -/

section StagesBN254

variable {Ω : Type} [Fintype Ω] (S : Setting Ω) (P : ChainParamsBN254)
  (anch : S.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1) (τOf : Ω → Ix.Cert.Compression.Foreign.BN254Fr)

theorem stage43KnowledgeSoundBN254_one (𝒜 : StageClass (ks43BN254 S P anch g τOf)) :
    Stage43KnowledgeSoundBN254 S P anch g τOf 𝒜 (fun _ _ => True) 1 :=
  fun _ _ _ => ⟨fun o => junkData3 o.1.2.1, trivial, prob_le_one _⟩

theorem stage43KnowledgeSoundBN254_honest :
    Stage43KnowledgeSoundBN254 S P anch g τOf
      (fun A => ∃ E, (ks43BN254 S P anch g τOf).HonestExtractor A E)
      (ks43BN254 S P anch g τOf).HonestExtractor 0 :=
  knowledgeSoundWith_honest _

theorem not_stage43KnowledgeSoundBN254_of_false_accept [Nonempty Ω]
    (ℰ : (ks43BN254 S P anch g τOf).ExtClass)
    (A : (ks43BN254 S P anch g τOf).Adv) (hAlg : (ks43BN254 S P anch g τOf).Algebraic A)
    (hacc : ∀ ω, Accept43BN254 P (anch (S.srs ω)) (A.output ω).1 (A.output ω).2.1)
    (hnw : ∀ ω w, ¬ Rel43BN254 P (A.output ω).1 w) {ε : ℝ} (hε : ε < 1) :
    ¬ Stage43KnowledgeSoundBN254 S P anch g τOf (fun _ => True) ℰ ε :=
  not_knowledgeSoundWith_of_false_accept _ ℰ A hAlg hacc hnw hε

theorem stage32KnowledgeSoundBN254_one (𝒜 : StageClass (ks32BN254 S P anch g τOf)) :
    Stage32KnowledgeSoundBN254 S P anch g τOf 𝒜 (fun _ _ => True) 1 :=
  knowledgeSoundWith_one _ ([], [], []) 𝒜

theorem stage32KnowledgeSoundBN254_honest :
    Stage32KnowledgeSoundBN254 S P anch g τOf
      (fun A => ∃ E, (ks32BN254 S P anch g τOf).HonestExtractor A E)
      (ks32BN254 S P anch g τOf).HonestExtractor 0 :=
  knowledgeSoundWith_honest _

theorem not_stage32KnowledgeSoundBN254_of_false_accept [Nonempty Ω]
    (ℰ : (ks32BN254 S P anch g τOf).ExtClass)
    (A : (ks32BN254 S P anch g τOf).Adv) (hAlg : (ks32BN254 S P anch g τOf).Algebraic A)
    (hacc : ∀ ω, Accept32BN254 P (anch (S.srs ω)) (A.output ω).1 (A.output ω).2.1)
    (hnw : ∀ ω w, ¬ Rel32BN254 P (A.output ω).1 w) {ε : ℝ} (hε : ε < 1) :
    ¬ Stage32KnowledgeSoundBN254 S P anch g τOf (fun _ => True) ℰ ε :=
  not_knowledgeSoundWith_of_false_accept _ ℰ A hAlg hacc hnw hε

theorem stage21KnowledgeSound_one (𝒜 : StageClass (ks21 S P)) :
    Stage21KnowledgeSound S P 𝒜 (fun _ _ => True) 1 :=
  knowledgeSoundWith_one _ ([], [], []) 𝒜

theorem stage21KnowledgeSound_honest :
    Stage21KnowledgeSound S P (fun A => ∃ E, (ks21 S P).HonestExtractor A E)
      (ks21 S P).HonestExtractor 0 :=
  knowledgeSoundWith_honest _

theorem not_stage21KnowledgeSound_of_false_accept [Nonempty Ω] (ℰ : (ks21 S P).ExtClass)
    (A : (ks21 S P).Adv) (hacc : ∀ ω, Accept21 P (A.output ω).1 (A.output ω).2.1)
    (hnw : ∀ ω w, ¬ Rel21 P (A.output ω).1 w) {ε : ℝ} (hε : ε < 1) :
    ¬ Stage21KnowledgeSound S P (fun _ => True) ℰ ε :=
  not_knowledgeSoundWith_of_false_accept _ ℰ A (fun _ => trivial) hacc hnw hε

theorem rootKnowledgeSound_one (𝒜 : StageClass (ksRoot S P)) :
    RootKnowledgeSound S P 𝒜 (fun _ _ => True) 1 :=
  knowledgeSoundWith_one _ () 𝒜

theorem rootKnowledgeSound_honest :
    RootKnowledgeSound S P (fun A => ∃ E, (ksRoot S P).HonestExtractor A E)
      (ksRoot S P).HonestExtractor 0 :=
  knowledgeSoundWith_honest _

theorem not_rootKnowledgeSound_of_false_accept [Nonempty Ω] (ℰ : (ksRoot S P).ExtClass)
    (A : (ksRoot S P).Adv) (hacc : ∀ ω, AcceptRoot P (A.output ω).1 (A.output ω).2.1)
    (hnw : ∀ ω, ¬ RelRoot P (A.output ω).1) {ε : ℝ} (hε : ε < 1) :
    ¬ RootKnowledgeSound S P (fun _ => True) ℰ ε :=
  not_knowledgeSoundWith_of_false_accept _ ℰ A (fun _ => trivial) hacc (fun ω _ => hnw ω) hε

section RootChildren

variable (dV dA : StarkWire.Digest32Words)

theorem rootChildrenKnowledgeSound_one (𝒜 : StageClass (ksRootC S P dV dA)) :
    RootChildrenKnowledgeSound S P dV dA 𝒜 (fun _ _ => True) 1 :=
  knowledgeSoundWith_one _ [] 𝒜

theorem rootChildrenKnowledgeSound_honest :
    RootChildrenKnowledgeSound S P dV dA
      (fun A => ∃ E, (ksRootC S P dV dA).HonestExtractor A E)
      (ksRootC S P dV dA).HonestExtractor 0 :=
  knowledgeSoundWith_honest _

/-- Refutability: if the root verifier accepts, on every sample point, claims for which no list
of byte nodes is the children list of an accepted bound tree accepted by the circuit's child
check (in particular, claims with no accepted bound tree), the assumption fails for the class of
all adversaries, every extractor class and every error below `1`. -/
theorem not_rootChildrenKnowledgeSound_of_false_accept [Nonempty Ω]
    (ℰ : (ksRootC S P dV dA).ExtClass) (A : (ksRootC S P dV dA).Adv)
    (hacc : ∀ ω, AcceptRoot P (A.output ω).1 (A.output ω).2.1)
    (hnw : ∀ ω cs, ¬ (ksRootC S P dV dA).rel ω (A.output ω).1 cs)
    {ε : ℝ} (hε : ε < 1) :
    ¬ RootChildrenKnowledgeSound S P dV dA (fun _ => True) ℰ ε :=
  not_knowledgeSoundWith_of_false_accept _ ℰ A (fun _ => trivial) hacc hnw hε

end RootChildren

variable (hHonest : ∀ ω, ShplonkAgm.HonestAnchors P.bp g (anch (S.srs ω)) (τOf ω))

theorem shplonkIop43_one (𝒜 : StageClass (ks43BN254 S P anch g τOf)) :
    ShplonkIopKnowledgeSound (ks43BN254 S P anch g τOf) (view43BN254 S P anch g τOf hHonest) 𝒜
      (fun _ _ => True) 1 :=
  fun _ _ _ => ⟨fun o => junkData3 o.1.2.1, trivial, prob_le_one _⟩

theorem shplonkIop43_honest :
    ShplonkIopKnowledgeSound (ks43BN254 S P anch g τOf) (view43BN254 S P anch g τOf hHonest)
      (fun A => ∃ E, (ks43BN254 S P anch g τOf).HonestExtractor A E)
      (ks43BN254 S P anch g τOf).HonestExtractor 0 :=
  shplonkIopKnowledgeSound_honest _ _

theorem shplonkIop32_one (𝒜 : StageClass (ks32BN254 S P anch g τOf)) :
    ShplonkIopKnowledgeSound (ks32BN254 S P anch g τOf) (view32BN254 S P anch g τOf hHonest) 𝒜
      (fun _ _ => True) 1 :=
  shplonkIopKnowledgeSound_one _ _ ([], [], []) 𝒜

theorem shplonkIop32_honest :
    ShplonkIopKnowledgeSound (ks32BN254 S P anch g τOf) (view32BN254 S P anch g τOf hHonest)
      (fun A => ∃ E, (ks32BN254 S P anch g τOf).HonestExtractor A E)
      (ks32BN254 S P anch g τOf).HonestExtractor 0 :=
  shplonkIopKnowledgeSound_honest _ _

/-- Refutability of the IOP step at stage 4 → 3 (BN254): an algebraic adversary whose stage-3
opening is accepted with an identically zero SHPLONK polynomial and no stage-3 witness on every
sample point refutes `ShplonkIopKnowledgeSound` for the class of all adversaries at any error
below `1`. -/
theorem not_shplonkIop43_of_false_accept [Nonempty Ω]
    (ℰ : (ks43BN254 S P anch g τOf).ExtClass)
    (A : (ks43BN254 S P anch g τOf).Adv) (hAlg : (ks43BN254 S P anch g τOf).Algebraic A)
    (hacc : ∀ ω, Accept43BN254 P (anch (S.srs ω)) (A.output ω).1 (A.output ω).2.1)
    (hpoly : ∀ ω, (view43BN254 S P anch g τOf hHonest).poly (A.output ω) = 0)
    (hnw : ∀ ω w, ¬ Rel43BN254 P (A.output ω).1 w) {ε : ℝ} (hε : ε < 1) :
    ¬ ShplonkIopKnowledgeSound (ks43BN254 S P anch g τOf)
      (view43BN254 S P anch g τOf hHonest) (fun _ => True) ℰ ε :=
  not_shplonkIopKnowledgeSound_of_false_accept _ _ ℰ A hAlg hacc hpoly hnw hε

/-- Refutability of the IOP step at stage 3 → 2 (BN254), as
`not_shplonkIop43_of_false_accept`. -/
theorem not_shplonkIop32_of_false_accept [Nonempty Ω]
    (ℰ : (ks32BN254 S P anch g τOf).ExtClass)
    (A : (ks32BN254 S P anch g τOf).Adv) (hAlg : (ks32BN254 S P anch g τOf).Algebraic A)
    (hacc : ∀ ω, Accept32BN254 P (anch (S.srs ω)) (A.output ω).1 (A.output ω).2.1)
    (hpoly : ∀ ω, (view32BN254 S P anch g τOf hHonest).poly (A.output ω) = 0)
    (hnw : ∀ ω w, ¬ Rel32BN254 P (A.output ω).1 w) {ε : ℝ} (hε : ε < 1) :
    ¬ ShplonkIopKnowledgeSound (ks32BN254 S P anch g τOf)
      (view32BN254 S P anch g τOf hHonest) (fun _ => True) ℰ ε :=
  not_shplonkIopKnowledgeSound_of_false_accept _ _ ℰ A hAlg hacc hpoly hnw hε

/-- Refutability of `q`-DLOG with the budget statement at stage 4 → 3 (BN254): an algebraic
adversary whose stage-3 opening is accepted with a nonzero SHPLONK polynomial on every sample
point (a break of evaluation binding) refutes `QDlogHard` at an error below `1` together with
the budget statement for its reduction. -/
theorem not_qdlog_and_budget43_bn254 [Nonempty Ω]
    {PS : PairingSetting Ix.Cert.Compression.Foreign.BN254Fr} {D : ℕ} (Kz : KzgSetting S PS D)
    (hτ : ∀ ω, Kz.τOf ω = τOf ω)
    {BudQ : ℕ → (S.SRS → OracleComp S.Q S.R Ix.Cert.Compression.Foreign.BN254Fr) → Prop}
    {εQ : ℕ → ℝ} (tQ : ℕ) (hεQ : εQ tQ < 1)
    (A : (ks43BN254 S P anch g τOf).Adv) (hAlg : (ks43BN254 S P anch g τOf).Algebraic A)
    (hacc : ∀ ω, Accept43BN254 P (anch (S.srs ω)) (A.output ω).1 (A.output ω).2.1)
    (hpoly : ∀ ω, (view43BN254 S P anch g τOf hHonest).poly (A.output ω) ≠ 0) :
    ¬ (QDlogHard Kz BudQ εQ ∧
      BudQ tQ (rootReduction Kz (view43BN254 S P anch g τOf hHonest) A).run) :=
  not_qdlog_and_budget_of_binding_break _ (view43BN254 S P anch g τOf hHonest) Kz hτ tQ hεQ A hAlg
    hacc hpoly

/-- Refutability of `q`-DLOG with the budget statement at stage 3 → 2 (BN254), as
`not_qdlog_and_budget43_bn254`. -/
theorem not_qdlog_and_budget32_bn254 [Nonempty Ω]
    {PS : PairingSetting Ix.Cert.Compression.Foreign.BN254Fr} {D : ℕ} (Kz : KzgSetting S PS D)
    (hτ : ∀ ω, Kz.τOf ω = τOf ω)
    {BudQ : ℕ → (S.SRS → OracleComp S.Q S.R Ix.Cert.Compression.Foreign.BN254Fr) → Prop}
    {εQ : ℕ → ℝ} (tQ : ℕ) (hεQ : εQ tQ < 1)
    (A : (ks32BN254 S P anch g τOf).Adv) (hAlg : (ks32BN254 S P anch g τOf).Algebraic A)
    (hacc : ∀ ω, Accept32BN254 P (anch (S.srs ω)) (A.output ω).1 (A.output ω).2.1)
    (hpoly : ∀ ω, (view32BN254 S P anch g τOf hHonest).poly (A.output ω) ≠ 0) :
    ¬ (QDlogHard Kz BudQ εQ ∧
      BudQ tQ (rootReduction Kz (view32BN254 S P anch g τOf hHonest) A).run) :=
  not_qdlog_and_budget_of_binding_break _ (view32BN254 S P anch g τOf hHonest) Kz hτ tQ hεQ A hAlg
    hacc hpoly

end StagesBN254

/-! ## Closure (BN254) -/

section ClosureBN254

variable {Ω : Type} {S : Setting Ω} {R : Type} (P : ChainParamsBN254)
  (dec4 : (Nat → Ix.Cert.Compression.Foreign.BN254Fr) → Data4)
  (rep43 : S.SRS → List UInt8 × List UInt8 × R → Data4 → KzgWire.G1Point →
    Ix.Cert.Compression.Foreign.BN254Fr[X])
  (rep32 : S.SRS → List UInt8 × List UInt8 × R → Data3 → KzgWire.G1Point →
    Ix.Cert.Compression.Foreign.BN254Fr[X])

/-- **Consistency of the closure hypotheses**: every adversary class `fun _ => True`, for all
extractor classes. -/
theorem chainClosureBN254_true
    (ℰT : Adversary S (Vector UInt8 32 × List UInt8 × R) →
      (Vector UInt8 32 × List UInt8 × R → Nat → Ix.Cert.Compression.Foreign.BN254Fr) → Prop)
    (ℰ43 : Adversary S (Stmt43 × List UInt8 × (KzgWire.G1Point →
        Ix.Cert.Compression.Foreign.BN254Fr[X])) →
      (Stmt43 × List UInt8 × (KzgWire.G1Point → Ix.Cert.Compression.Foreign.BN254Fr[X]) →
        Data3) → Prop)
    (ℰ32 : Adversary S (Stmt32 × List UInt8 × (KzgWire.G1Point →
        Ix.Cert.Compression.Foreign.BN254Fr[X])) →
      (Stmt32 × List UInt8 × (KzgWire.G1Point → Ix.Cert.Compression.Foreign.BN254Fr[X]) →
        WrapBytes) → Prop)
    (ℰ21 : Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) →
      ((List UInt8 × List UInt8) × List UInt8 × Unit → WrapBytes) → Prop) :
    ChainClosureBN254 P dec4 rep43 rep32 (fun _ => True) (fun _ => True) ℰT (fun _ => True) ℰ43
      (fun _ => True) ℰ32 (fun _ => True) ℰ21 (fun _ => True) (fun _ => True) (fun _ => True)
      (fun _ => True) where
  terminal _ _ := trivial
  stage43 _ _ _ _ := trivial
  stage32 _ _ _ _ _ _ := trivial
  stage21 _ _ _ _ _ _ _ _ := trivial
  kzgCollision _ _ _ _ _ _ := trivial
  blake3Collision _ _ _ _ _ _ _ _ _ _ := trivial
  fold _ _ _ _ := trivial
  root _ _ _ _ _ _ _ _ _ _ := trivial

end ClosureBN254

section HonestBN254

variable {Ω : Type} {sha256 : List UInt8 → List UInt8} (key : AiurScsTerminalKey sha256)
  (arg : TerminalArgument Ω) (P : ChainParamsBN254)
  (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1)
  (τOf : Ω → Ix.Cert.Compression.Foreign.BN254Fr)
  (dec4 : (Nat → Ix.Cert.Compression.Foreign.BN254Fr) → Data4)
  (rep43 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → Data4 → KzgWire.G1Point →
    Ix.Cert.Compression.Foreign.BN254Fr[X])
  (rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → Data3 → KzgWire.G1Point →
    Ix.Cert.Compression.Foreign.BN254Fr[X])

/-- **An adversary whose run is honest at every stage for honest extractors.** It needs:
the terminal adversary has an honest extractor; for every honest terminal extractor `ET` the
stage-3 proof adversary `adv43 … ET` has an honest extractor; for every honest `ET, E43` the
stage-2 proof adversary has one; likewise the stage-1 and root proof adversaries along honest
extractors; and along honest extractors the policy pairs never collide in the in-circuit BLAKE3,
the statement-preimage and claims pairs never collide in BLAKE3, and the fold query is never
bad for the anchors of the sample point. -/
def HonestRunBN254 (A : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep)) : Prop :=
  (∃ ET, (terminalKsSpec key arg).HonestExtractor (advTerminal P A) ET) ∧
  (∀ ET, (terminalKsSpec key arg).HonestExtractor (advTerminal P A) ET →
    ∃ E43, (ks43BN254 arg.setting P anch g τOf).HonestExtractor (adv43 P dec4 rep43 A ET) E43) ∧
  (∀ ET E43, (terminalKsSpec key arg).HonestExtractor (advTerminal P A) ET →
    (ks43BN254 arg.setting P anch g τOf).HonestExtractor (adv43 P dec4 rep43 A ET) E43 →
    ∃ E32, (ks32BN254 arg.setting P anch g τOf).HonestExtractor
      (adv32 P dec4 rep43 rep32 A ET E43) E32) ∧
  (∀ ET E43 E32, (terminalKsSpec key arg).HonestExtractor (advTerminal P A) ET →
    (ks43BN254 arg.setting P anch g τOf).HonestExtractor (adv43 P dec4 rep43 A ET) E43 →
    (ks32BN254 arg.setting P anch g τOf).HonestExtractor (adv32 P dec4 rep43 rep32 A ET E43) E32 →
    ∃ E21, (ks21 arg.setting P).HonestExtractor (adv21 P dec4 rep43 rep32 A ET E43 E32) E21) ∧
  (∀ ET E43 E32 E21, (terminalKsSpec key arg).HonestExtractor (advTerminal P A) ET →
    (ks43BN254 arg.setting P anch g τOf).HonestExtractor (adv43 P dec4 rep43 A ET) E43 →
    (ks32BN254 arg.setting P anch g τOf).HonestExtractor (adv32 P dec4 rep43 rep32 A ET E43) E32 →
    (ks21 arg.setting P).HonestExtractor (adv21 P dec4 rep43 rep32 A ET E43 E32) E21 →
    ∃ ER, (ksRoot arg.setting P).HonestExtractor (advRoot P dec4 rep43 rep32 A ET E43 E32 E21) ER) ∧
  (∀ ET E43, (terminalKsSpec key arg).HonestExtractor (advTerminal P A) ET →
    (ks43BN254 arg.setting P anch g τOf).HonestExtractor (adv43 P dec4 rep43 A ET) E43 →
    NoKzgBlake3Collision arg.setting (advKzg P dec4 rep43 A ET E43)) ∧
  (∀ ET E43 E32 E21, (terminalKsSpec key arg).HonestExtractor (advTerminal P A) ET →
    (ks43BN254 arg.setting P anch g τOf).HonestExtractor (adv43 P dec4 rep43 A ET) E43 →
    (ks32BN254 arg.setting P anch g τOf).HonestExtractor (adv32 P dec4 rep43 rep32 A ET E43) E32 →
    (ks21 arg.setting P).HonestExtractor (adv21 P dec4 rep43 rep32 A ET E43 E32) E21 →
    NoBlake3Collision arg.setting (advBlake3 P dec4 rep43 rep32 A ET E43 E32 E21)) ∧
  (∀ ET, (terminalKsSpec key arg).HonestExtractor (advTerminal P A) ET →
    NoFoldBadBN254 arg.setting P.bp P.M anch (advFold P dec4 A ET))

/-- **Honest instance of the closure hypotheses**: with the honest extractor classes, the
adversaries whose run is honest (`HonestRunBN254`) form a closed top class for the classes of
adversaries that have an honest extractor and the event classes of honest outputs. -/
theorem chainClosureBN254_honest :
    ChainClosureBN254 P dec4 rep43 rep32 (HonestRunBN254 key arg P anch g τOf dec4 rep43 rep32)
      (fun B => ∃ E, (terminalKsSpec key arg).HonestExtractor B E)
      (terminalKsSpec key arg).HonestExtractor
      (fun B => ∃ E, (ks43BN254 arg.setting P anch g τOf).HonestExtractor B E)
      (ks43BN254 arg.setting P anch g τOf).HonestExtractor
      (fun B => ∃ E, (ks32BN254 arg.setting P anch g τOf).HonestExtractor B E)
      (ks32BN254 arg.setting P anch g τOf).HonestExtractor
      (fun B => ∃ E, (ks21 arg.setting P).HonestExtractor B E)
      (ks21 arg.setting P).HonestExtractor
      (fun B => ∃ E, (ksRoot arg.setting P).HonestExtractor B E)
      (NoKzgBlake3Collision arg.setting) (NoBlake3Collision arg.setting)
      (NoFoldBadBN254 arg.setting P.bp P.M anch) where
  terminal _ h := h.1
  stage43 _ ET h hET := h.2.1 ET hET
  stage32 _ ET E43 h hET hE43 := h.2.2.1 ET E43 hET hE43
  stage21 _ ET E43 E32 h hET hE43 hE32 := h.2.2.2.1 ET E43 E32 hET hE43 hE32
  kzgCollision _ ET E43 h hET hE43 := h.2.2.2.2.2.1 ET E43 hET hE43
  blake3Collision _ ET E43 E32 E21 h hET hE43 hE32 hE21 :=
    h.2.2.2.2.2.2.1 ET E43 E32 E21 hET hE43 hE32 hE21
  fold _ ET h hET := h.2.2.2.2.2.2.2 ET hET
  root _ ET E43 E32 E21 h hET hE43 hE32 hE21 := h.2.2.2.2.1 ET E43 E32 E21 hET hE43 hE32 hE21

end HonestBN254

/-- **Consistency of the BN254 chain hypotheses.** With every adversary class `fun _ => True`
and every extractor class `fun _ _ => True`, every heuristic assumption of
`l3_run_chain_sound_bn254` holds with error `1`, `q`-DLOG holds with error `1` for the budget
predicate `fun _ _ => True`, the budget statements `hRed43`, `hRed32` hold for that predicate at
any budgets, and the closure hypotheses hold. -/
theorem bn254_chain_assumptions_consistent {Ω : Type} [Fintype Ω]
    {sha256 : List UInt8 → List UInt8} (key : AiurScsTerminalKey sha256)
    (arg : TerminalArgument Ω) (P : ChainParamsBN254)
    (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1)
    (τOf : Ω → Ix.Cert.Compression.Foreign.BN254Fr)
    (hHonest : ∀ ω, ShplonkAgm.HonestAnchors P.bp g (anch (arg.setting.srs ω)) (τOf ω))
    {PS : PairingSetting Ix.Cert.Compression.Foreign.BN254Fr} {D : ℕ}
    (Kz : KzgSetting arg.setting PS D)
    (dec4 : (Nat → Ix.Cert.Compression.Foreign.BN254Fr) → Data4)
    (rep43 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → Data4 → KzgWire.G1Point →
      Ix.Cert.Compression.Foreign.BN254Fr[X])
    (rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → Data3 → KzgWire.G1Point →
      Ix.Cert.Compression.Foreign.BN254Fr[X])
    (tA tET tE43 : ℕ) (rc43 rc32 : ReductionCost) :
    QDlogHard Kz (fun _ _ => True) (fun _ => 1) ∧
    (∀ (A' : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep)) ET,
      (fun _ => True) A' → (fun _ _ => True) (advTerminal P A') ET →
      (fun _ _ => True) (budget43 tA tET rc43 D)
        (rootReduction Kz (view43BN254 arg.setting P anch g τOf hHonest)
          (adv43 P dec4 rep43 A' ET)).run) ∧
    (∀ (A' : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep)) ET E43,
      (fun _ => True) A' → (fun _ _ => True) (advTerminal P A') ET →
      (fun _ _ => True) (adv43 P dec4 rep43 A' ET) E43 →
      (fun _ _ => True) (budget32 tA tET tE43 rc32 D)
        (rootReduction Kz (view32BN254 arg.setting P anch g τOf hHonest)
          (adv32 P dec4 rep43 rep32 A' ET E43)).run) ∧
    PlonkBsb22KnowledgeSoundWith key arg (fun _ => True) (fun _ _ => True) 1 ∧
    ShplonkIopKnowledgeSound (ks43BN254 arg.setting P anch g τOf)
      (view43BN254 arg.setting P anch g τOf hHonest) (fun _ => True) (fun _ _ => True) 1 ∧
    ShplonkIopKnowledgeSound (ks32BN254 arg.setting P anch g τOf)
      (view32BN254 arg.setting P anch g τOf hHonest) (fun _ => True) (fun _ _ => True) 1 ∧
    Stage21KnowledgeSound arg.setting P (fun _ => True) (fun _ _ => True) 1 ∧
    RootKnowledgeSound arg.setting P (fun _ => True) (fun _ _ => True) 1 ∧
    KzgBlake3CollisionResistant arg.setting (fun _ => True) 1 ∧
    Blake3CollisionResistant arg.setting (fun _ => True) 1 ∧
    FoldChallengeBoundBN254 arg.setting P.bp P.M anch (fun _ => True) 1 ∧
    ChainClosureBN254 P dec4 rep43 rep32 (fun _ => True) (fun _ => True) (fun _ _ => True)
      (fun _ => True) (fun _ _ => True) (fun _ => True) (fun _ _ => True) (fun _ => True)
      (fun _ _ => True) (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True) :=
  ⟨qdlogHard_one Kz _, fun _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial,
    plonkBsb22KnowledgeSoundWith_one key arg _,
    shplonkIop43_one _ P anch g τOf hHonest _, shplonkIop32_one _ P anch g τOf hHonest _,
    stage21KnowledgeSound_one _ P _, rootKnowledgeSound_one _ P _,
    kzgBlake3CollisionResistant_one _ _, blake3CollisionResistant_one _ _,
    foldChallengeBoundBN254_one _ _ _ _ _, chainClosureBN254_true P dec4 rep43 rep32 _ _ _ _⟩

/-- **Honest instance of the BN254 chain hypotheses.** For the adversary classes of the
adversaries that have an honest extractor, with honest extractor classes, every heuristic
assumption of `l3_run_chain_sound_bn254` holds with error `0`, and the closure hypotheses hold
with the honest-run class (`HonestRunBN254`) as top class. -/
theorem bn254_chain_assumptions_honest {Ω : Type} [Fintype Ω]
    {sha256 : List UInt8 → List UInt8} (key : AiurScsTerminalKey sha256)
    (arg : TerminalArgument Ω) (P : ChainParamsBN254)
    (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1)
    (τOf : Ω → Ix.Cert.Compression.Foreign.BN254Fr)
    (hHonest : ∀ ω, ShplonkAgm.HonestAnchors P.bp g (anch (arg.setting.srs ω)) (τOf ω))
    (dec4 : (Nat → Ix.Cert.Compression.Foreign.BN254Fr) → Data4)
    (rep43 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → Data4 → KzgWire.G1Point →
      Ix.Cert.Compression.Foreign.BN254Fr[X])
    (rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → Data3 → KzgWire.G1Point →
      Ix.Cert.Compression.Foreign.BN254Fr[X]) :
    PlonkBsb22KnowledgeSoundWith key arg
      (fun A => ∃ E, (terminalKsSpec key arg).HonestExtractor A E)
      (terminalKsSpec key arg).HonestExtractor 0 ∧
    ShplonkIopKnowledgeSound (ks43BN254 arg.setting P anch g τOf)
      (view43BN254 arg.setting P anch g τOf hHonest)
      (fun A => ∃ E, (ks43BN254 arg.setting P anch g τOf).HonestExtractor A E)
      (ks43BN254 arg.setting P anch g τOf).HonestExtractor 0 ∧
    ShplonkIopKnowledgeSound (ks32BN254 arg.setting P anch g τOf)
      (view32BN254 arg.setting P anch g τOf hHonest)
      (fun A => ∃ E, (ks32BN254 arg.setting P anch g τOf).HonestExtractor A E)
      (ks32BN254 arg.setting P anch g τOf).HonestExtractor 0 ∧
    Stage21KnowledgeSound arg.setting P (fun A => ∃ E, (ks21 arg.setting P).HonestExtractor A E)
      (ks21 arg.setting P).HonestExtractor 0 ∧
    RootKnowledgeSound arg.setting P (fun A => ∃ E, (ksRoot arg.setting P).HonestExtractor A E)
      (ksRoot arg.setting P).HonestExtractor 0 ∧
    KzgBlake3CollisionResistant arg.setting (NoKzgBlake3Collision arg.setting) 0 ∧
    Blake3CollisionResistant arg.setting (NoBlake3Collision arg.setting) 0 ∧
    FoldChallengeBoundBN254 arg.setting P.bp P.M anch (NoFoldBadBN254 arg.setting P.bp P.M anch) 0 ∧
    ChainClosureBN254 P dec4 rep43 rep32 (HonestRunBN254 key arg P anch g τOf dec4 rep43 rep32)
      (fun B => ∃ E, (terminalKsSpec key arg).HonestExtractor B E)
      (terminalKsSpec key arg).HonestExtractor
      (fun B => ∃ E, (ks43BN254 arg.setting P anch g τOf).HonestExtractor B E)
      (ks43BN254 arg.setting P anch g τOf).HonestExtractor
      (fun B => ∃ E, (ks32BN254 arg.setting P anch g τOf).HonestExtractor B E)
      (ks32BN254 arg.setting P anch g τOf).HonestExtractor
      (fun B => ∃ E, (ks21 arg.setting P).HonestExtractor B E)
      (ks21 arg.setting P).HonestExtractor
      (fun B => ∃ E, (ksRoot arg.setting P).HonestExtractor B E)
      (NoKzgBlake3Collision arg.setting) (NoBlake3Collision arg.setting)
      (NoFoldBadBN254 arg.setting P.bp P.M anch) :=
  ⟨plonkBsb22KnowledgeSoundWith_honest key arg, shplonkIop43_honest _ P anch g τOf hHonest,
    shplonkIop32_honest _ P anch g τOf hHonest, stage21KnowledgeSound_honest _ P,
    rootKnowledgeSound_honest _ P, kzgBlake3CollisionResistant_honest _,
    blake3CollisionResistant_honest _, foldChallengeBoundBN254_honest _ _ _ _,
    chainClosureBN254_honest key arg P anch g τOf dec4 rep43 rep32⟩

/-! ## The closure over all extractor functions is contradictory -/

/-- **Closure over all extractor functions is contradictory (stage 4 → stage 3, BN254).**
Suppose the stage-3 class `𝒜43` contains the composition `adv43 … A ET` of every top-class
adversary with *every* function `ET` (the closure shape without an extractor class, i.e. with
`ℰT := fun _ _ => True`), and the stage-4 → stage-3 assumption holds for `𝒜43` with some
extractor class `ℰ43` and an error `ε < 1`. If a top-class adversary `A` and a wire assignment
`w₀` are such that, on every sample point, stage 4 accepts the stage-3 proof decoded from `w₀`
for `A`'s root claims while no stage-3 data satisfies the stage relation, and the
representations are correct, then `False`: the constant extractor `fun _ => w₀` puts into
`𝒜43` an adversary whose accepted statement has no witness on every sample point. -/
theorem not_closure_all_extractors_43_bn254 {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {S : Setting Ω} {R : Type} (P : ChainParamsBN254) (anch : S.SRS → P.bp.G2 × P.bp.G2)
    (g : P.bp.G1) (τOf : Ω → Ix.Cert.Compression.Foreign.BN254Fr)
    (dec4 : (Nat → Ix.Cert.Compression.Foreign.BN254Fr) → Data4)
    (rep43 : S.SRS → List UInt8 × List UInt8 × R → Data4 → KzgWire.G1Point →
      Ix.Cert.Compression.Foreign.BN254Fr[X])
    (𝒜 : Adversary S (List UInt8 × List UInt8 × R) → Prop)
    (𝒜43 : StageClass (ks43BN254 S P anch g τOf)) (ℰ43 : (ks43BN254 S P anch g τOf).ExtClass)
    {ε : ℝ} (hε : ε < 1)
    (hclose : ∀ A (ET : Vector UInt8 32 × List UInt8 × R → Nat → Ix.Cert.Compression.Foreign.BN254Fr),
      𝒜 A → 𝒜43 (adv43 P dec4 rep43 A ET))
    (h43 : Stage43KnowledgeSoundBN254 S P anch g τOf 𝒜43 ℰ43 ε)
    (A : Adversary S (List UInt8 × List UInt8 × R)) (hA : 𝒜 A)
    (w₀ : Nat → Ix.Cert.Compression.Foreign.BN254Fr)
    (hacc : ∀ ω, Accept43BN254 P (anch (S.srs ω)) (stmt43Of (A.output ω).1 (dec4 w₀))
      (dec4 w₀).2.2.2)
    (hnw : ∀ ω w, ¬ Rel43BN254 P (stmt43Of (A.output ω).1 (dec4 w₀)) w)
    (hAlg : ∀ ω Q, ShplonkAgm.AgmRep P.M g (τOf ω) Q (rep43 (S.srs ω) (A.output ω) (dec4 w₀) Q)) :
    False := by
  obtain ⟨E, -, hE⟩ := h43 (adv43 P dec4 rep43 A fun _ => w₀) (hclose A _ hA) fun ω => by
    show ∀ Q, ShplonkAgm.AgmRep P.M g (τOf ω) Q
      (((adv43 P dec4 rep43 A fun _ => w₀).output ω).2.2 Q)
    erw [adv43_output]
    exact hAlg ω
  have h1 : prob ((ks43BN254 S P anch g τOf).FailEvent (adv43 P dec4 rep43 A fun _ => w₀) E) = 1 :=
    prob_eq_one_of_forall fun ω => by
      unfold KsSpec.FailEvent
      erw [adv43_output]
      exact ⟨hacc ω, hnw ω _⟩
  linarith

/-! ## The BLS12-381 terminal -/

section TerminalBls

open RunChain.Bls

variable {Ω : Type} [Fintype Ω] {sha256 : List UInt8 → List UInt8}
  (key : AiurScsTerminalKeyBls sha256) (arg : TerminalArgumentBls Ω)

theorem plonkBsb22KnowledgeSoundBls_one (𝒜 : (terminalKsSpecBls key arg).Adv → Prop) :
    PlonkBsb22KnowledgeSoundBls key arg 𝒜 (fun _ _ => True) 1 :=
  knowledgeSoundWith_one _ (fun _ => 0) 𝒜

theorem plonkBsb22KnowledgeSoundBls_honest :
    PlonkBsb22KnowledgeSoundBls key arg
      (fun A => ∃ E, (terminalKsSpecBls key arg).HonestExtractor A E)
      (terminalKsSpecBls key arg).HonestExtractor 0 :=
  knowledgeSoundWith_honest _

theorem not_plonkBsb22KnowledgeSoundBls_of_false_accept [Nonempty Ω]
    (ℰ : (terminalKsSpecBls key arg).ExtClass)
    (A : Adversary arg.setting (Vector UInt8 32 × List UInt8 × arg.Rep))
    (hAlg : ∀ ω, arg.repValid ω (A.output ω))
    (hacc : ∀ ω, arg.plonkVerify ω key.vkBytes (terminalPublicsBls (A.output ω).1)
      (A.output ω).2.1)
    (hnw : ∀ ω w, ¬ key.scs.Satisfied w (terminalPublicsBls (A.output ω).1) (arg.bsb22 ω))
    {ε : ℝ} (hε : ε < 1) : ¬ PlonkBsb22KnowledgeSoundBls key arg (fun _ => True) ℰ ε :=
  not_knowledgeSoundWith_of_false_accept (terminalKsSpecBls key arg) ℰ A hAlg hacc hnw hε

end TerminalBls

/-! ## Stage assumptions (BLS12-381) -/

section StagesBLS

open RunChain.Bls

variable {Ω : Type} [Fintype Ω] (S : Setting Ω) (P : ChainParamsBLS12381)
  (anch : S.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1)
  (τOf : Ω → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)

theorem stage21KnowledgeSoundBls_one (𝒜 : Bls.StageClass (Bls.ks21 S P)) :
    Bls.Stage21KnowledgeSound S P 𝒜 (fun _ _ => True) 1 :=
  knowledgeSoundWith_one _ ([], [], []) 𝒜

theorem stage21KnowledgeSoundBls_honest :
    Bls.Stage21KnowledgeSound S P (fun A => ∃ E, (Bls.ks21 S P).HonestExtractor A E)
      (Bls.ks21 S P).HonestExtractor 0 :=
  knowledgeSoundWith_honest _

theorem not_stage21KnowledgeSoundBls_of_false_accept [Nonempty Ω] (ℰ : (Bls.ks21 S P).ExtClass)
    (A : (Bls.ks21 S P).Adv) (hacc : ∀ ω, Bls.Accept21 P (A.output ω).1 (A.output ω).2.1)
    (hnw : ∀ ω w, ¬ Bls.Rel21 P (A.output ω).1 w) {ε : ℝ} (hε : ε < 1) :
    ¬ Bls.Stage21KnowledgeSound S P (fun _ => True) ℰ ε :=
  not_knowledgeSoundWith_of_false_accept _ ℰ A (fun _ => trivial) hacc hnw hε

theorem rootKnowledgeSoundBls_one (𝒜 : Bls.StageClass (Bls.ksRoot S P)) :
    Bls.RootKnowledgeSound S P 𝒜 (fun _ _ => True) 1 :=
  knowledgeSoundWith_one _ () 𝒜

theorem rootKnowledgeSoundBls_honest :
    Bls.RootKnowledgeSound S P (fun A => ∃ E, (Bls.ksRoot S P).HonestExtractor A E)
      (Bls.ksRoot S P).HonestExtractor 0 :=
  knowledgeSoundWith_honest _

theorem not_rootKnowledgeSoundBls_of_false_accept [Nonempty Ω] (ℰ : (Bls.ksRoot S P).ExtClass)
    (A : (Bls.ksRoot S P).Adv) (hacc : ∀ ω, Bls.AcceptRoot P (A.output ω).1 (A.output ω).2.1)
    (hnw : ∀ ω, ¬ Bls.RelRoot P (A.output ω).1) {ε : ℝ} (hε : ε < 1) :
    ¬ Bls.RootKnowledgeSound S P (fun _ => True) ℰ ε :=
  not_knowledgeSoundWith_of_false_accept _ ℰ A (fun _ => trivial) hacc (fun ω _ => hnw ω) hε

variable (hHonest : ∀ ω, ShplonkAgm.HonestAnchorsBls P.bp g (anch (S.srs ω)) (τOf ω))

theorem shplonkIop43Bls_one (𝒜 : Bls.StageClass (ks43BLS12381 S P anch g τOf)) :
    ShplonkIopKnowledgeSound (ks43BLS12381 S P anch g τOf)
      (view43BLS12381 S P anch g τOf hHonest) 𝒜 (fun _ _ => True) 1 :=
  fun _ _ _ => ⟨fun o => junkData3 o.1.2.1, trivial, prob_le_one _⟩

theorem shplonkIop43Bls_honest :
    ShplonkIopKnowledgeSound (ks43BLS12381 S P anch g τOf)
      (view43BLS12381 S P anch g τOf hHonest)
      (fun A => ∃ E, (ks43BLS12381 S P anch g τOf).HonestExtractor A E)
      (ks43BLS12381 S P anch g τOf).HonestExtractor 0 :=
  shplonkIopKnowledgeSound_honest _ _

/-- Refutability of the IOP step at stage 4 → 3 (BLS12-381): an algebraic adversary whose
stage-3 opening is accepted with an identically zero SHPLONK polynomial and no stage-3 witness
on every sample point refutes `ShplonkIopKnowledgeSound` for the class of all adversaries at any
error below `1`. -/
theorem not_shplonkIop43Bls_of_false_accept [Nonempty Ω]
    (ℰ : (ks43BLS12381 S P anch g τOf).ExtClass)
    (A : (ks43BLS12381 S P anch g τOf).Adv) (hAlg : (ks43BLS12381 S P anch g τOf).Algebraic A)
    (hacc : ∀ ω, Accept43BLS12381 P (anch (S.srs ω)) (A.output ω).1 (A.output ω).2.1)
    (hpoly : ∀ ω, (view43BLS12381 S P anch g τOf hHonest).poly (A.output ω) = 0)
    (hnw : ∀ ω w, ¬ Rel43BLS12381 P (A.output ω).1 w) {ε : ℝ} (hε : ε < 1) :
    ¬ ShplonkIopKnowledgeSound (ks43BLS12381 S P anch g τOf)
      (view43BLS12381 S P anch g τOf hHonest) (fun _ => True) ℰ ε :=
  not_shplonkIopKnowledgeSound_of_false_accept _ _ ℰ A hAlg hacc hpoly hnw hε

theorem shplonkIop32Bls_one (𝒜 : Bls.StageClass (ks32BLS12381 S P anch g τOf)) :
    ShplonkIopKnowledgeSound (ks32BLS12381 S P anch g τOf)
      (view32BLS12381 S P anch g τOf hHonest) 𝒜 (fun _ _ => True) 1 :=
  shplonkIopKnowledgeSound_one _ _ ([], [], []) 𝒜

theorem shplonkIop32Bls_honest :
    ShplonkIopKnowledgeSound (ks32BLS12381 S P anch g τOf)
      (view32BLS12381 S P anch g τOf hHonest)
      (fun A => ∃ E, (ks32BLS12381 S P anch g τOf).HonestExtractor A E)
      (ks32BLS12381 S P anch g τOf).HonestExtractor 0 :=
  shplonkIopKnowledgeSound_honest _ _

/-- Refutability of the IOP step at stage 3 → 2 (BLS12-381), as
`not_shplonkIop43Bls_of_false_accept`. -/
theorem not_shplonkIop32Bls_of_false_accept [Nonempty Ω]
    (ℰ : (ks32BLS12381 S P anch g τOf).ExtClass)
    (A : (ks32BLS12381 S P anch g τOf).Adv) (hAlg : (ks32BLS12381 S P anch g τOf).Algebraic A)
    (hacc : ∀ ω, Accept32BLS12381 P (anch (S.srs ω)) (A.output ω).1 (A.output ω).2.1)
    (hpoly : ∀ ω, (view32BLS12381 S P anch g τOf hHonest).poly (A.output ω) = 0)
    (hnw : ∀ ω w, ¬ Rel32BLS12381 P (A.output ω).1 w) {ε : ℝ} (hε : ε < 1) :
    ¬ ShplonkIopKnowledgeSound (ks32BLS12381 S P anch g τOf)
      (view32BLS12381 S P anch g τOf hHonest) (fun _ => True) ℰ ε :=
  not_shplonkIopKnowledgeSound_of_false_accept _ _ ℰ A hAlg hacc hpoly hnw hε

/-- Refutability of `q`-DLOG with the budget statement at stage 4 → 3 (BLS12-381): an
algebraic adversary whose stage-3 opening is accepted with a nonzero SHPLONK polynomial on every
sample point (a break of evaluation binding) refutes `QDlogHard` at an error below `1` together
with the budget statement for its reduction. -/
theorem not_qdlog_and_budget43_bls12381 [Nonempty Ω]
    {PS : PairingSetting Ix.Cert.Compression.Bls12381.Field.BLS12381Fr} {D : ℕ}
    (Kz : KzgSetting S PS D) (hτ : ∀ ω, Kz.τOf ω = τOf ω)
    {BudQ : ℕ → (S.SRS → OracleComp S.Q S.R Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) →
      Prop}
    {εQ : ℕ → ℝ} (tQ : ℕ) (hεQ : εQ tQ < 1)
    (A : (ks43BLS12381 S P anch g τOf).Adv) (hAlg : (ks43BLS12381 S P anch g τOf).Algebraic A)
    (hacc : ∀ ω, Accept43BLS12381 P (anch (S.srs ω)) (A.output ω).1 (A.output ω).2.1)
    (hpoly : ∀ ω, (view43BLS12381 S P anch g τOf hHonest).poly (A.output ω) ≠ 0) :
    ¬ (QDlogHard Kz BudQ εQ ∧
      BudQ tQ (rootReduction Kz (view43BLS12381 S P anch g τOf hHonest) A).run) :=
  not_qdlog_and_budget_of_binding_break _ (view43BLS12381 S P anch g τOf hHonest) Kz hτ tQ hεQ A
    hAlg hacc hpoly

/-- Refutability of `q`-DLOG with the budget statement at stage 3 → 2 (BLS12-381), as
`not_qdlog_and_budget43_bls12381`. -/
theorem not_qdlog_and_budget32_bls12381 [Nonempty Ω]
    {PS : PairingSetting Ix.Cert.Compression.Bls12381.Field.BLS12381Fr} {D : ℕ}
    (Kz : KzgSetting S PS D) (hτ : ∀ ω, Kz.τOf ω = τOf ω)
    {BudQ : ℕ → (S.SRS → OracleComp S.Q S.R Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) →
      Prop}
    {εQ : ℕ → ℝ} (tQ : ℕ) (hεQ : εQ tQ < 1)
    (A : (ks32BLS12381 S P anch g τOf).Adv) (hAlg : (ks32BLS12381 S P anch g τOf).Algebraic A)
    (hacc : ∀ ω, Accept32BLS12381 P (anch (S.srs ω)) (A.output ω).1 (A.output ω).2.1)
    (hpoly : ∀ ω, (view32BLS12381 S P anch g τOf hHonest).poly (A.output ω) ≠ 0) :
    ¬ (QDlogHard Kz BudQ εQ ∧
      BudQ tQ (rootReduction Kz (view32BLS12381 S P anch g τOf hHonest) A).run) :=
  not_qdlog_and_budget_of_binding_break _ (view32BLS12381 S P anch g τOf hHonest) Kz hτ tQ hεQ A
    hAlg hacc hpoly

section RootChildrenBls

variable (dV dA : StarkWire.Digest32Words)

theorem rootChildrenKnowledgeSoundBls_one (𝒜 : Bls.StageClass (Bls.ksRootC S P dV dA)) :
    Bls.RootChildrenKnowledgeSound S P dV dA 𝒜 (fun _ _ => True) 1 :=
  knowledgeSoundWith_one _ [] 𝒜

theorem rootChildrenKnowledgeSoundBls_honest :
    Bls.RootChildrenKnowledgeSound S P dV dA
      (fun A => ∃ E, (Bls.ksRootC S P dV dA).HonestExtractor A E)
      (Bls.ksRootC S P dV dA).HonestExtractor 0 :=
  knowledgeSoundWith_honest _

/-- Refutability (BLS12-381 chain): as `not_rootChildrenKnowledgeSound_of_false_accept`. -/
theorem not_rootChildrenKnowledgeSoundBls_of_false_accept [Nonempty Ω]
    (ℰ : (Bls.ksRootC S P dV dA).ExtClass) (A : (Bls.ksRootC S P dV dA).Adv)
    (hacc : ∀ ω, Bls.AcceptRoot P (A.output ω).1 (A.output ω).2.1)
    (hnw : ∀ ω cs, ¬ (Bls.ksRootC S P dV dA).rel ω (A.output ω).1 cs)
    {ε : ℝ} (hε : ε < 1) :
    ¬ Bls.RootChildrenKnowledgeSound S P dV dA (fun _ => True) ℰ ε :=
  not_knowledgeSoundWith_of_false_accept _ ℰ A (fun _ => trivial) hacc hnw hε

end RootChildrenBls

end StagesBLS

/-! ## Closure (BLS12-381) -/

section ClosureBLS

open RunChain.Bls

variable {Ω : Type} {S : Setting Ω} {R : Type} (P : ChainParamsBLS12381)
  (dec4 : (Nat → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) → Bls.Data4)
  (rep43 : S.SRS → List UInt8 × List UInt8 × R → Bls.Data4 → KzgWire.G1Point →
    Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X])
  (rep32 : S.SRS → List UInt8 × List UInt8 × R → Bls.Data3 → KzgWire.G1Point →
    Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X])

theorem chainClosureBLS12381_true
    (ℰT : Adversary S (Vector UInt8 32 × List UInt8 × R) →
      (Vector UInt8 32 × List UInt8 × R → Nat → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) →
        Prop)
    (ℰ43 : Adversary S (Bls.Stmt43 × List UInt8 × (KzgWire.G1Point →
        Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X])) →
      (Bls.Stmt43 × List UInt8 × (KzgWire.G1Point →
        Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X]) → Bls.Data3) → Prop)
    (ℰ32 : Adversary S (Bls.Stmt32 × List UInt8 × (KzgWire.G1Point →
        Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X])) →
      (Bls.Stmt32 × List UInt8 × (KzgWire.G1Point →
        Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X]) → Bls.WrapBytes) → Prop)
    (ℰ21 : Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) →
      ((List UInt8 × List UInt8) × List UInt8 × Unit → Bls.WrapBytes) → Prop) :
    ChainClosureBLS12381 P dec4 rep43 rep32 (fun _ => True) (fun _ => True) ℰT (fun _ => True)
      ℰ43 (fun _ => True) ℰ32 (fun _ => True) ℰ21 (fun _ => True) (fun _ => True)
      (fun _ => True) (fun _ => True) where
  terminal _ _ := trivial
  stage43 _ _ _ _ := trivial
  stage32 _ _ _ _ _ _ := trivial
  stage21 _ _ _ _ _ _ _ _ := trivial
  kzgCollision _ _ _ _ _ _ := trivial
  blake3Collision _ _ _ _ _ _ _ _ _ _ := trivial
  fold _ _ _ _ := trivial
  root _ _ _ _ _ _ _ _ _ _ := trivial

end ClosureBLS

section HonestBLS

open RunChain.Bls

variable {Ω : Type} {sha256 : List UInt8 → List UInt8} (key : AiurScsTerminalKeyBls sha256)
  (arg : TerminalArgumentBls Ω) (P : ChainParamsBLS12381)
  (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1)
  (τOf : Ω → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)
  (dec4 : (Nat → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) → Bls.Data4)
  (rep43 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → Bls.Data4 → KzgWire.G1Point →
    Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X])
  (rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → Bls.Data3 → KzgWire.G1Point →
    Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X])

/-- An adversary whose run is honest at every stage for honest extractors (BLS12-381 chain), as
`HonestRunBN254`. -/
def HonestRunBLS12381 (A : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep)) : Prop :=
  (∃ ET, (terminalKsSpecBls key arg).HonestExtractor (Bls.advTerminal P A) ET) ∧
  (∀ ET, (terminalKsSpecBls key arg).HonestExtractor (Bls.advTerminal P A) ET →
    ∃ E43, (ks43BLS12381 arg.setting P anch g τOf).HonestExtractor
      (Bls.adv43 P dec4 rep43 A ET) E43) ∧
  (∀ ET E43, (terminalKsSpecBls key arg).HonestExtractor (Bls.advTerminal P A) ET →
    (ks43BLS12381 arg.setting P anch g τOf).HonestExtractor (Bls.adv43 P dec4 rep43 A ET) E43 →
    ∃ E32, (ks32BLS12381 arg.setting P anch g τOf).HonestExtractor
      (Bls.adv32 P dec4 rep43 rep32 A ET E43) E32) ∧
  (∀ ET E43 E32, (terminalKsSpecBls key arg).HonestExtractor (Bls.advTerminal P A) ET →
    (ks43BLS12381 arg.setting P anch g τOf).HonestExtractor (Bls.adv43 P dec4 rep43 A ET) E43 →
    (ks32BLS12381 arg.setting P anch g τOf).HonestExtractor
      (Bls.adv32 P dec4 rep43 rep32 A ET E43) E32 →
    ∃ E21, (Bls.ks21 arg.setting P).HonestExtractor
      (Bls.adv21 P dec4 rep43 rep32 A ET E43 E32) E21) ∧
  (∀ ET E43 E32 E21, (terminalKsSpecBls key arg).HonestExtractor (Bls.advTerminal P A) ET →
    (ks43BLS12381 arg.setting P anch g τOf).HonestExtractor (Bls.adv43 P dec4 rep43 A ET) E43 →
    (ks32BLS12381 arg.setting P anch g τOf).HonestExtractor
      (Bls.adv32 P dec4 rep43 rep32 A ET E43) E32 →
    (Bls.ks21 arg.setting P).HonestExtractor (Bls.adv21 P dec4 rep43 rep32 A ET E43 E32) E21 →
    ∃ ER, (Bls.ksRoot arg.setting P).HonestExtractor
      (Bls.advRoot P dec4 rep43 rep32 A ET E43 E32 E21) ER) ∧
  (∀ ET E43, (terminalKsSpecBls key arg).HonestExtractor (Bls.advTerminal P A) ET →
    (ks43BLS12381 arg.setting P anch g τOf).HonestExtractor (Bls.adv43 P dec4 rep43 A ET) E43 →
    NoKzgBlake3Collision arg.setting (Bls.advKzg P dec4 rep43 A ET E43)) ∧
  (∀ ET E43 E32 E21, (terminalKsSpecBls key arg).HonestExtractor (Bls.advTerminal P A) ET →
    (ks43BLS12381 arg.setting P anch g τOf).HonestExtractor (Bls.adv43 P dec4 rep43 A ET) E43 →
    (ks32BLS12381 arg.setting P anch g τOf).HonestExtractor
      (Bls.adv32 P dec4 rep43 rep32 A ET E43) E32 →
    (Bls.ks21 arg.setting P).HonestExtractor (Bls.adv21 P dec4 rep43 rep32 A ET E43 E32) E21 →
    NoBlake3Collision arg.setting (Bls.advBlake3 P dec4 rep43 rep32 A ET E43 E32 E21)) ∧
  (∀ ET, (terminalKsSpecBls key arg).HonestExtractor (Bls.advTerminal P A) ET →
    NoFoldBadBLS12381 arg.setting P.bp P.M anch (Bls.advFold P dec4 A ET))

/-- Honest instance of the closure hypotheses (BLS12-381), as `chainClosureBN254_honest`. -/
theorem chainClosureBLS12381_honest :
    ChainClosureBLS12381 P dec4 rep43 rep32
      (HonestRunBLS12381 key arg P anch g τOf dec4 rep43 rep32)
      (fun B => ∃ E, (terminalKsSpecBls key arg).HonestExtractor B E)
      (terminalKsSpecBls key arg).HonestExtractor
      (fun B => ∃ E, (ks43BLS12381 arg.setting P anch g τOf).HonestExtractor B E)
      (ks43BLS12381 arg.setting P anch g τOf).HonestExtractor
      (fun B => ∃ E, (ks32BLS12381 arg.setting P anch g τOf).HonestExtractor B E)
      (ks32BLS12381 arg.setting P anch g τOf).HonestExtractor
      (fun B => ∃ E, (Bls.ks21 arg.setting P).HonestExtractor B E)
      (Bls.ks21 arg.setting P).HonestExtractor
      (fun B => ∃ E, (Bls.ksRoot arg.setting P).HonestExtractor B E)
      (NoKzgBlake3Collision arg.setting) (NoBlake3Collision arg.setting)
      (NoFoldBadBLS12381 arg.setting P.bp P.M anch) where
  terminal _ h := h.1
  stage43 _ ET h hET := h.2.1 ET hET
  stage32 _ ET E43 h hET hE43 := h.2.2.1 ET E43 hET hE43
  stage21 _ ET E43 E32 h hET hE43 hE32 := h.2.2.2.1 ET E43 E32 hET hE43 hE32
  kzgCollision _ ET E43 h hET hE43 := h.2.2.2.2.2.1 ET E43 hET hE43
  blake3Collision _ ET E43 E32 E21 h hET hE43 hE32 hE21 :=
    h.2.2.2.2.2.2.1 ET E43 E32 E21 hET hE43 hE32 hE21
  fold _ ET h hET := h.2.2.2.2.2.2.2 ET hET
  root _ ET E43 E32 E21 h hET hE43 hE32 hE21 := h.2.2.2.2.1 ET E43 E32 E21 hET hE43 hE32 hE21

end HonestBLS

/-- `HonestAnchorsBls` is satisfiable: the exponent model `toyBlsPairing` (`e(P, H) = P·H` in
the additive group of the scalar field, every point in the prime-order subgroup) with generator
`1` and anchors `(1, τ)`. -/
theorem honestAnchorsBls_toy (τ : Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) :
    ShplonkAgm.HonestAnchorsBls EndToEndChain.toyBlsPairing
      (1 : Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)
      ((1 : Ix.Cert.Compression.Bls12381.Field.BLS12381Fr), τ) τ where
  mem := trivial
  nondeg := EndToEndChain.toyBlsPairing_nontrivial
  tau P _ := by
    show Multiplicative.ofAdd (P * τ) = Multiplicative.ofAdd (P * 1) ^ τ.val
    rw [← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one, mul_comm]

/-- **Consistency of the BLS12-381 chain hypotheses**, as `bn254_chain_assumptions_consistent`:
with every adversary class `fun _ => True` and every extractor class `fun _ _ => True`, every
heuristic assumption of `l3_run_chain_sound_bls12381` holds with error `1`, `q`-DLOG holds with
error `1` for the budget predicate `fun _ _ => True`, the budget statements `hRed43`, `hRed32`
hold for that predicate at any budgets, and the closure hypotheses hold. -/
theorem bls12381_chain_assumptions_consistent {Ω : Type} [Fintype Ω]
    {sha256 : List UInt8 → List UInt8} (key : RunChain.Bls.AiurScsTerminalKeyBls sha256)
    (arg : RunChain.Bls.TerminalArgumentBls Ω) (P : RunChain.Bls.ChainParamsBLS12381)
    (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1)
    (τOf : Ω → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)
    (hHonest : ∀ ω, ShplonkAgm.HonestAnchorsBls P.bp g (anch (arg.setting.srs ω)) (τOf ω))
    {PS : PairingSetting Ix.Cert.Compression.Bls12381.Field.BLS12381Fr} {D : ℕ}
    (Kz : KzgSetting arg.setting PS D)
    (dec4 : (Nat → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) → RunChain.Bls.Data4)
    (rep43 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → RunChain.Bls.Data4 →
      KzgWire.G1Point → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X])
    (rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → RunChain.Bls.Data3 →
      KzgWire.G1Point → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X])
    (tA tET tE43 : ℕ) (rc43 rc32 : ReductionCost) :
    QDlogHard Kz (fun _ _ => True) (fun _ => 1) ∧
    (∀ (A' : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep)) ET,
      (fun _ => True) A' → (fun _ _ => True) (RunChain.Bls.advTerminal P A') ET →
      (fun _ _ => True) (budget43 tA tET rc43 D)
        (rootReduction Kz (RunChain.Bls.view43BLS12381 arg.setting P anch g τOf hHonest)
          (RunChain.Bls.adv43 P dec4 rep43 A' ET)).run) ∧
    (∀ (A' : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep)) ET E43,
      (fun _ => True) A' → (fun _ _ => True) (RunChain.Bls.advTerminal P A') ET →
      (fun _ _ => True) (RunChain.Bls.adv43 P dec4 rep43 A' ET) E43 →
      (fun _ _ => True) (budget32 tA tET tE43 rc32 D)
        (rootReduction Kz (RunChain.Bls.view32BLS12381 arg.setting P anch g τOf hHonest)
          (RunChain.Bls.adv32 P dec4 rep43 rep32 A' ET E43)).run) ∧
    RunChain.Bls.PlonkBsb22KnowledgeSoundBls key arg (fun _ => True) (fun _ _ => True) 1 ∧
    ShplonkIopKnowledgeSound (RunChain.Bls.ks43BLS12381 arg.setting P anch g τOf)
      (RunChain.Bls.view43BLS12381 arg.setting P anch g τOf hHonest) (fun _ => True)
      (fun _ _ => True) 1 ∧
    ShplonkIopKnowledgeSound (RunChain.Bls.ks32BLS12381 arg.setting P anch g τOf)
      (RunChain.Bls.view32BLS12381 arg.setting P anch g τOf hHonest) (fun _ => True)
      (fun _ _ => True) 1 ∧
    RunChain.Bls.Stage21KnowledgeSound arg.setting P (fun _ => True) (fun _ _ => True) 1 ∧
    RunChain.Bls.RootKnowledgeSound arg.setting P (fun _ => True) (fun _ _ => True) 1 ∧
    KzgBlake3CollisionResistant arg.setting (fun _ => True) 1 ∧
    Blake3CollisionResistant arg.setting (fun _ => True) 1 ∧
    RunChain.Bls.FoldChallengeBoundBLS12381 arg.setting P.bp P.M anch (fun _ => True) 1 ∧
    RunChain.Bls.ChainClosureBLS12381 P dec4 rep43 rep32 (fun _ => True) (fun _ => True)
      (fun _ _ => True) (fun _ => True) (fun _ _ => True) (fun _ => True) (fun _ _ => True)
      (fun _ => True) (fun _ _ => True) (fun _ => True) (fun _ => True) (fun _ => True)
      (fun _ => True) :=
  ⟨qdlogHard_one Kz _, fun _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial,
    plonkBsb22KnowledgeSoundBls_one key arg _, shplonkIop43Bls_one _ P anch g τOf hHonest _,
    shplonkIop32Bls_one _ P anch g τOf hHonest _, stage21KnowledgeSoundBls_one _ P _,
    rootKnowledgeSoundBls_one _ P _, kzgBlake3CollisionResistant_one _ _,
    blake3CollisionResistant_one _ _, foldChallengeBoundBLS12381_one _ _ _ _ _,
    chainClosureBLS12381_true P dec4 rep43 rep32 _ _ _ _⟩

/-- **Honest instance of the BLS12-381 chain hypotheses**, as `bn254_chain_assumptions_honest`. -/
theorem bls12381_chain_assumptions_honest {Ω : Type} [Fintype Ω]
    {sha256 : List UInt8 → List UInt8} (key : RunChain.Bls.AiurScsTerminalKeyBls sha256)
    (arg : RunChain.Bls.TerminalArgumentBls Ω) (P : RunChain.Bls.ChainParamsBLS12381)
    (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1)
    (τOf : Ω → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)
    (hHonest : ∀ ω, ShplonkAgm.HonestAnchorsBls P.bp g (anch (arg.setting.srs ω)) (τOf ω))
    (dec4 : (Nat → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) → RunChain.Bls.Data4)
    (rep43 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → RunChain.Bls.Data4 →
      KzgWire.G1Point → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X])
    (rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → RunChain.Bls.Data3 →
      KzgWire.G1Point → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X]) :
    RunChain.Bls.PlonkBsb22KnowledgeSoundBls key arg
      (fun A => ∃ E, (RunChain.Bls.terminalKsSpecBls key arg).HonestExtractor A E)
      (RunChain.Bls.terminalKsSpecBls key arg).HonestExtractor 0 ∧
    ShplonkIopKnowledgeSound (RunChain.Bls.ks43BLS12381 arg.setting P anch g τOf)
      (RunChain.Bls.view43BLS12381 arg.setting P anch g τOf hHonest)
      (fun A => ∃ E, (RunChain.Bls.ks43BLS12381 arg.setting P anch g τOf).HonestExtractor A E)
      (RunChain.Bls.ks43BLS12381 arg.setting P anch g τOf).HonestExtractor 0 ∧
    ShplonkIopKnowledgeSound (RunChain.Bls.ks32BLS12381 arg.setting P anch g τOf)
      (RunChain.Bls.view32BLS12381 arg.setting P anch g τOf hHonest)
      (fun A => ∃ E, (RunChain.Bls.ks32BLS12381 arg.setting P anch g τOf).HonestExtractor A E)
      (RunChain.Bls.ks32BLS12381 arg.setting P anch g τOf).HonestExtractor 0 ∧
    RunChain.Bls.Stage21KnowledgeSound arg.setting P
      (fun A => ∃ E, (RunChain.Bls.ks21 arg.setting P).HonestExtractor A E)
      (RunChain.Bls.ks21 arg.setting P).HonestExtractor 0 ∧
    RunChain.Bls.RootKnowledgeSound arg.setting P
      (fun A => ∃ E, (RunChain.Bls.ksRoot arg.setting P).HonestExtractor A E)
      (RunChain.Bls.ksRoot arg.setting P).HonestExtractor 0 ∧
    KzgBlake3CollisionResistant arg.setting (NoKzgBlake3Collision arg.setting) 0 ∧
    Blake3CollisionResistant arg.setting (NoBlake3Collision arg.setting) 0 ∧
    RunChain.Bls.FoldChallengeBoundBLS12381 arg.setting P.bp P.M anch
      (NoFoldBadBLS12381 arg.setting P.bp P.M anch) 0 ∧
    RunChain.Bls.ChainClosureBLS12381 P dec4 rep43 rep32
      (HonestRunBLS12381 key arg P anch g τOf dec4 rep43 rep32)
      (fun B => ∃ E, (RunChain.Bls.terminalKsSpecBls key arg).HonestExtractor B E)
      (RunChain.Bls.terminalKsSpecBls key arg).HonestExtractor
      (fun B => ∃ E, (RunChain.Bls.ks43BLS12381 arg.setting P anch g τOf).HonestExtractor B E)
      (RunChain.Bls.ks43BLS12381 arg.setting P anch g τOf).HonestExtractor
      (fun B => ∃ E, (RunChain.Bls.ks32BLS12381 arg.setting P anch g τOf).HonestExtractor B E)
      (RunChain.Bls.ks32BLS12381 arg.setting P anch g τOf).HonestExtractor
      (fun B => ∃ E, (RunChain.Bls.ks21 arg.setting P).HonestExtractor B E)
      (RunChain.Bls.ks21 arg.setting P).HonestExtractor
      (fun B => ∃ E, (RunChain.Bls.ksRoot arg.setting P).HonestExtractor B E)
      (NoKzgBlake3Collision arg.setting) (NoBlake3Collision arg.setting)
      (NoFoldBadBLS12381 arg.setting P.bp P.M anch) :=
  ⟨plonkBsb22KnowledgeSoundBls_honest key arg, shplonkIop43Bls_honest _ P anch g τOf hHonest,
    shplonkIop32Bls_honest _ P anch g τOf hHonest, stage21KnowledgeSoundBls_honest _ P,
    rootKnowledgeSoundBls_honest _ P, kzgBlake3CollisionResistant_honest _,
    blake3CollisionResistant_honest _, foldChallengeBoundBLS12381_honest _ _ _ _,
    chainClosureBLS12381_honest key arg P anch g τOf dec4 rep43 rep32⟩

end

end IxCCAiur.Compression.ChainModels
