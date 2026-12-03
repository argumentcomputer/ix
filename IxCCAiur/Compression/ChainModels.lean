import IxCCAiur.Compression.RunChainChildren
import Ix.Cert.Crypto.Models

/-! # Models of the heuristic chain assumptions and of the closure hypotheses

The run-chain theorems (`RunChain.l3_run_chain_sound_bn254`,
`RunChain.Bls.l3_run_chain_sound_bls12381`) take each assumption about a concrete-hash verifier
as a `Prop` indexed by an adversary class `𝒜` and an error `ε`, and the closure of those classes
under the chain's reductions as `ChainClosureBN254` / `ChainClosureBLS12381`. This module shows
that these hypotheses are neither inconsistent nor trivially true.

* **Non-vacuity.** Every assumption holds with error `1` for every class (`…_one`), and with
  error `0` for its honest provers (`…_honest`: adversaries whose statements always have a
  witness, whose pairs never collide, or whose fold queries are never bad).
* **Refutability.** With the class of all adversaries and an error below `1`, every knowledge
  assumption fails as soon as some algebraic adversary gets the verifier to accept, on every
  sample point, a statement without a witness (`not_…_of_false_accept`); the collision and fold
  assumptions fail as soon as some fixed output is a collision or a bad query
  (`not_…_of_forall`). `ChainAudit.not_blake3CollisionResistant_all` discharges the hypothesis
  for `Blake3CollisionResistant` outright.
* **Closure.** `chainClosureBN254_true` / `chainClosureBLS12381_true`: with every class
  `fun _ => True` the closure holds, and with `ε = 1` every assumption holds
  (`bn254_chain_assumptions_consistent`, `bls12381_chain_assumptions_consistent`).
  `chainClosureBN254_honest` / `chainClosureBLS12381_honest`: for the honest classes, the
  composed adversaries of an adversary whose run is honest (`HonestRunBN254`,
  `HonestRunBLS12381`) lie in the classes, and every assumption holds there with `ε = 0`.
* **The root step with its children.** `RootChildrenKnowledgeSound` (`RunChain.ksRootC`) holds
  with error `1` for every class and with error `0` for the provers whose claims always carry
  an accepted bound tree with good children (`HonestRootChildren`); it fails for all
  adversaries below `1` as soon as the root verifier accepts claims all of whose accepted bound
  trees have a child failing `childOk` (`not_rootChildrenKnowledgeSound_of_false_accept`).
-/

set_option autoImplicit false

namespace IxCCAiur.Compression.ChainModels

noncomputable section

open Ix.Cert.AiurCompression
open Ix.Cert.Crypto
open Ix.Cert.Crypto.KzgAgm (PairingSetting KzgSetting QDlogHard)
open IxCCAiur.Compression.KzgPairingSpec
open IxCCAiur.Compression.ShplonkStageKs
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

/-! ## Stage assumptions (BN254) -/

section StagesBN254

variable {Ω : Type} [Fintype Ω] (S : Setting Ω) (P : ChainParamsBN254)
  (anch : S.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1) (τOf : Ω → Ix.Cert.Compression.Foreign.BN254Fr)

/-- Honest stage-3 provers: the statement always carries a stage-3 witness. -/
def Honest43 (B : Adversary S (Stmt43 × List UInt8 × (KzgWire.G1Point →
    Ix.Cert.Compression.Foreign.BN254Fr[X]))) : Prop :=
  ∀ ω, Rel43BN254 P (B.output ω).1

/-- Honest stage-2 provers. -/
def Honest32 (B : Adversary S (Stmt32 × List UInt8 × (KzgWire.G1Point →
    Ix.Cert.Compression.Foreign.BN254Fr[X]))) : Prop :=
  ∀ ω, Rel32BN254 P (B.output ω).1

/-- Honest stage-1 provers. -/
def Honest21 (B : Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit)) : Prop :=
  ∀ ω, Rel21 P (B.output ω).1

/-- Honest root provers: an accepted aggregation tree bound to the claims always exists. -/
def HonestRoot (B : Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit)) : Prop :=
  ∀ ω, RelRoot P (B.output ω).1

theorem stage43KnowledgeSoundBN254_one (𝒜 : StageClass (ks43BN254 S P anch g τOf)) :
    Stage43KnowledgeSoundBN254 S P anch g τOf 𝒜 1 :=
  knowledgeSoundAgainst_one _ () 𝒜

theorem stage43KnowledgeSoundBN254_honest :
    Stage43KnowledgeSoundBN254 S P anch g τOf (Honest43 S P) 0 :=
  fun _ hB _ => ⟨fun _ => (), (prob_eq_zero_of_forall_not fun ω h => h.2 (hB ω)).le⟩

theorem not_stage43KnowledgeSoundBN254_of_false_accept [Nonempty Ω]
    (A : (ks43BN254 S P anch g τOf).Adv) (hAlg : (ks43BN254 S P anch g τOf).Algebraic A)
    (hacc : ∀ ω, Accept43BN254 P (anch (S.srs ω)) (A.output ω).1 (A.output ω).2.1)
    (hnw : ∀ ω, ¬ Rel43BN254 P (A.output ω).1) {ε : ℝ} (hε : ε < 1) :
    ¬ Stage43KnowledgeSoundBN254 S P anch g τOf (fun _ => True) ε :=
  not_knowledgeSoundAgainst_of_false_accept _ A hAlg hacc (fun ω _ => hnw ω) hε

theorem stage32KnowledgeSoundBN254_one (𝒜 : StageClass (ks32BN254 S P anch g τOf)) :
    Stage32KnowledgeSoundBN254 S P anch g τOf 𝒜 1 :=
  knowledgeSoundAgainst_one _ () 𝒜

theorem stage32KnowledgeSoundBN254_honest :
    Stage32KnowledgeSoundBN254 S P anch g τOf (Honest32 S P) 0 :=
  fun _ hB _ => ⟨fun _ => (), (prob_eq_zero_of_forall_not fun ω h => h.2 (hB ω)).le⟩

theorem not_stage32KnowledgeSoundBN254_of_false_accept [Nonempty Ω]
    (A : (ks32BN254 S P anch g τOf).Adv) (hAlg : (ks32BN254 S P anch g τOf).Algebraic A)
    (hacc : ∀ ω, Accept32BN254 P (anch (S.srs ω)) (A.output ω).1 (A.output ω).2.1)
    (hnw : ∀ ω, ¬ Rel32BN254 P (A.output ω).1) {ε : ℝ} (hε : ε < 1) :
    ¬ Stage32KnowledgeSoundBN254 S P anch g τOf (fun _ => True) ε :=
  not_knowledgeSoundAgainst_of_false_accept _ A hAlg hacc (fun ω _ => hnw ω) hε

theorem stage21KnowledgeSound_one (𝒜 : StageClass (ks21 S P)) :
    Stage21KnowledgeSound S P 𝒜 1 :=
  knowledgeSoundAgainst_one _ () 𝒜

theorem stage21KnowledgeSound_honest : Stage21KnowledgeSound S P (Honest21 S P) 0 :=
  fun _ hB _ => ⟨fun _ => (), (prob_eq_zero_of_forall_not fun ω h => h.2 (hB ω)).le⟩

theorem not_stage21KnowledgeSound_of_false_accept [Nonempty Ω] (A : (ks21 S P).Adv)
    (hacc : ∀ ω, Accept21 P (A.output ω).1 (A.output ω).2.1)
    (hnw : ∀ ω, ¬ Rel21 P (A.output ω).1) {ε : ℝ} (hε : ε < 1) :
    ¬ Stage21KnowledgeSound S P (fun _ => True) ε :=
  not_knowledgeSoundAgainst_of_false_accept _ A (fun _ => trivial) hacc (fun ω _ => hnw ω) hε

theorem rootKnowledgeSound_one (𝒜 : StageClass (ksRoot S P)) : RootKnowledgeSound S P 𝒜 1 :=
  knowledgeSoundAgainst_one _ () 𝒜

theorem rootKnowledgeSound_honest : RootKnowledgeSound S P (HonestRoot S P) 0 :=
  fun _ hB _ => ⟨fun _ => (), (prob_eq_zero_of_forall_not fun ω h => h.2 (hB ω)).le⟩

theorem not_rootKnowledgeSound_of_false_accept [Nonempty Ω] (A : (ksRoot S P).Adv)
    (hacc : ∀ ω, AcceptRoot P (A.output ω).1 (A.output ω).2.1)
    (hnw : ∀ ω, ¬ RelRoot P (A.output ω).1) {ε : ℝ} (hε : ε < 1) :
    ¬ RootKnowledgeSound S P (fun _ => True) ε :=
  not_knowledgeSoundAgainst_of_false_accept _ A (fun _ => trivial) hacc (fun ω _ => hnw ω) hε

section RootChildren

variable (Child : Type)
  (childrenOf : ∀ {rootStmt : _root_.Aggr.AggrNodeStmt Address Address
      Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
      Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry},
    Ix.Cert.Aggr.AcceptedAggrTree P.sem P.batchClaim rootStmt → List Child)
  (childOk : Child → Prop)

/-- Honest root provers with children: an accepted aggregation tree bound to the claims, all of
whose children satisfy `childOk`, always exists. -/
def HonestRootChildren (B : Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit)) :
    Prop :=
  ∀ ω, ∃ (rootStmt : _root_.Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption
      Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry) (t : Ix.Cert.Aggr.AcceptedAggrTree P.sem P.batchClaim rootStmt),
    P.claimsBindStmt (B.output ω).1.1 rootStmt ∧ ∀ c ∈ childrenOf t, childOk c

theorem rootChildrenKnowledgeSound_one
    (𝒜 : StageClass (ksRootC S P Child @childrenOf childOk)) :
    RootChildrenKnowledgeSound S P Child @childrenOf childOk 𝒜 1 :=
  knowledgeSoundAgainst_one _ [] 𝒜

theorem rootChildrenKnowledgeSound_honest :
    RootChildrenKnowledgeSound S P Child @childrenOf childOk
      (HonestRootChildren S P Child @childrenOf childOk) 0 := by
  intro B hB _
  refine ⟨fun o : (List UInt8 × List UInt8) × List UInt8 × Unit =>
      @Classical.epsilon (List Child) ⟨[]⟩ fun cs => ∃ (rootStmt : _root_.Aggr.AggrNodeStmt Address
        Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
        Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry)
        (t : Ix.Cert.Aggr.AcceptedAggrTree P.sem P.batchClaim rootStmt),
        P.claimsBindStmt o.1.1 rootStmt ∧ cs = childrenOf t ∧ ∀ c ∈ cs, childOk c,
    (prob_eq_zero_of_forall_not fun ω hf => hf.2 ?_).le⟩
  obtain ⟨rs, t, hb, hok⟩ := hB ω
  exact Classical.epsilon_spec ⟨childrenOf t, rs, t, hb, rfl, hok⟩

/-- Refutability: if the root verifier accepts, on every sample point, claims for which every
accepted bound tree has a child failing `childOk` (in particular, claims with no accepted bound
tree), the assumption fails for the class of all adversaries at every error below `1`. -/
theorem not_rootChildrenKnowledgeSound_of_false_accept [Nonempty Ω]
    (A : (ksRootC S P Child @childrenOf childOk).Adv)
    (hacc : ∀ ω, AcceptRoot P (A.output ω).1 (A.output ω).2.1)
    (hnw : ∀ ω (rootStmt : _root_.Aggr.AggrNodeStmt Address Address
        Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
        Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry)
        (t : Ix.Cert.Aggr.AcceptedAggrTree P.sem P.batchClaim rootStmt),
      P.claimsBindStmt (A.output ω).1.1 rootStmt → ∃ c ∈ childrenOf t, ¬ childOk c)
    {ε : ℝ} (hε : ε < 1) :
    ¬ RootChildrenKnowledgeSound S P Child @childrenOf childOk (fun _ => True) ε :=
  not_knowledgeSoundAgainst_of_false_accept _ A (fun _ => trivial) hacc
    (fun ω _ hr => by
      obtain ⟨rs, t, hb, hcs, hok⟩ := hr
      obtain ⟨c, hc, hn⟩ := hnw ω rs t hb
      exact hn (hok c (hcs ▸ hc))) hε

end RootChildren

variable (hHonest : ∀ ω, ShplonkAgm.HonestAnchors P.bp g (anch (S.srs ω)) (τOf ω))

theorem shplonkIop43_one (𝒜 : StageClass (ks43BN254 S P anch g τOf)) :
    ShplonkIopKnowledgeSound (ks43BN254 S P anch g τOf) (view43BN254 S P anch g τOf hHonest) 𝒜 1 :=
  shplonkIopKnowledgeSound_one _ _ () 𝒜

theorem shplonkIop43_honest :
    ShplonkIopKnowledgeSound (ks43BN254 S P anch g τOf) (view43BN254 S P anch g τOf hHonest)
      (Honest43 S P) 0 :=
  fun _ hB _ => ⟨fun _ => (), (prob_eq_zero_of_forall_not fun ω h => h.2.2 (hB ω)).le⟩

theorem shplonkIop32_one (𝒜 : StageClass (ks32BN254 S P anch g τOf)) :
    ShplonkIopKnowledgeSound (ks32BN254 S P anch g τOf) (view32BN254 S P anch g τOf hHonest) 𝒜 1 :=
  shplonkIopKnowledgeSound_one _ _ () 𝒜

theorem shplonkIop32_honest :
    ShplonkIopKnowledgeSound (ks32BN254 S P anch g τOf) (view32BN254 S P anch g τOf hHonest)
      (Honest32 S P) 0 :=
  fun _ hB _ => ⟨fun _ => (), (prob_eq_zero_of_forall_not fun ω h => h.2.2 (hB ω)).le⟩

end StagesBN254

/-! ## Closure (BN254) -/

section ClosureBN254

variable {Ω : Type} {S : Setting Ω} {R : Type} (P : ChainParamsBN254)
  (anch : S.SRS → P.bp.G2 × P.bp.G2)
  (rep43 rep32 : S.SRS → List UInt8 × List UInt8 × R → KzgWire.G1Point →
    Ix.Cert.Compression.Foreign.BN254Fr[X])

/-- **Consistency of the closure hypotheses**: every class `fun _ => True`. -/
theorem chainClosureBN254_true :
    ChainClosureBN254 P anch rep43 rep32 (fun _ => True) (fun _ => True) (fun _ => True)
      (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True)
      (fun _ => True) :=
  ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial,
    fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩

/-- An adversary whose run is honest: the terminal statement carries a satisfying assignment
that a function of the output finds, every stage statement of the run has its witness, and the
run produces no collision and no bad fold weight. -/
def HonestRunBN254 (T : Adversary S (Vector UInt8 32 × List UInt8 × R) → Prop)
    (A : Adversary S (List UInt8 × List UInt8 × R)) : Prop :=
  T (advTerminal P A) ∧
  Honest43 S P (adv43 P anch rep43 A) ∧ Honest32 S P (adv32 P anch rep32 A) ∧
  Honest21 S P (adv21 P A) ∧ HonestRoot S P (advRoot P A) ∧
  (∀ ω, ¬ RunKzgCollision P (anch (S.srs ω)) (A.output ω).1) ∧
  (∀ ω, ¬ RunBlake3Collision P (A.output ω).1) ∧
  (∀ ω, ¬ RunFoldBad P (anch (S.srs ω)) (A.output ω).1)

/-- **Honest instance of the closure hypotheses**: the composed adversaries of an honest run lie
in the honest classes, on which every assumption holds with error `0`. -/
theorem chainClosureBN254_honest (T : Adversary S (Vector UInt8 32 × List UInt8 × R) → Prop) :
    ChainClosureBN254 P anch rep43 rep32 (HonestRunBN254 P anch rep43 rep32 T) T
      (Honest43 S P) (Honest32 S P) (Honest21 S P) (HonestRoot S P) (NoKzgBlake3Collision S)
      (NoBlake3Collision S) (NoFoldBadBN254 S P.bp P.M anch) where
  terminal _ h := h.1
  stage43 _ h := h.2.1
  stage32 _ h := h.2.2.1
  stage21 _ h := h.2.2.2.1
  root _ h := h.2.2.2.2.1
  kzgCollision A h ω := by
    rw [show (advKzg P anch A).output ω = _ from Adversary.output_post _ _ _]
    exact pickPair_not _ _ (fun hc => hc.1 rfl) _ (h.2.2.2.2.2.1 ω)
  blake3Collision A h ω := by
    rw [show (advBlake3 P A).output ω = _ from Adversary.output_post _ _ _]
    exact pickPair_not _ _ (fun hc => hc.1 rfl) _ (h.2.2.2.2.2.2.1 ω)
  fold A h ω := by
    rw [show (advFold P anch A).output ω = _ from Adversary.output_post _ _ _]
    exact h.2.2.2.2.2.2.2 ω

end ClosureBN254

/-- **Consistency of the BN254 chain hypotheses.** With every adversary class `fun _ => True`,
every heuristic assumption of `l3_run_chain_sound_bn254` holds with error `1`, `q`-DLOG holds
with error `1` for every budget, and the closure hypotheses hold. -/
theorem bn254_chain_assumptions_consistent {Ω : Type} [Fintype Ω]
    {sha256 : List UInt8 → List UInt8} (key : AiurScsTerminalKey sha256)
    (arg : TerminalArgument Ω) (P : ChainParamsBN254)
    (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1)
    (τOf : Ω → Ix.Cert.Compression.Foreign.BN254Fr)
    (hHonest : ∀ ω, ShplonkAgm.HonestAnchors P.bp g (anch (arg.setting.srs ω)) (τOf ω))
    {PS : PairingSetting Ix.Cert.Compression.Foreign.BN254Fr} {D : ℕ}
    (Kz : KzgSetting arg.setting PS D)
    (BudQ : ℕ → (arg.setting.SRS → OracleComp arg.setting.Q arg.setting.R
      Ix.Cert.Compression.Foreign.BN254Fr) → Prop)
    (rep43 rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → KzgWire.G1Point →
      Ix.Cert.Compression.Foreign.BN254Fr[X]) :
    QDlogHard Kz BudQ (fun _ => 1) ∧
    PlonkBsb22KnowledgeSound key arg (fun _ => True) 1 ∧
    ShplonkIopKnowledgeSound (ks43BN254 arg.setting P anch g τOf)
      (view43BN254 arg.setting P anch g τOf hHonest) (fun _ => True) 1 ∧
    ShplonkIopKnowledgeSound (ks32BN254 arg.setting P anch g τOf)
      (view32BN254 arg.setting P anch g τOf hHonest) (fun _ => True) 1 ∧
    Stage21KnowledgeSound arg.setting P (fun _ => True) 1 ∧
    RootKnowledgeSound arg.setting P (fun _ => True) 1 ∧
    KzgBlake3CollisionResistant arg.setting (fun _ => True) 1 ∧
    Blake3CollisionResistant arg.setting (fun _ => True) 1 ∧
    FoldChallengeBoundBN254 arg.setting P.bp P.M anch (fun _ => True) 1 ∧
    ChainClosureBN254 P anch rep43 rep32 (fun _ => True) (fun _ => True) (fun _ => True)
      (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True)
      (fun _ => True) :=
  ⟨qdlogHard_one Kz BudQ, plonkBsb22KnowledgeSound_one key arg _,
    shplonkIop43_one _ P anch g τOf hHonest _, shplonkIop32_one _ P anch g τOf hHonest _,
    stage21KnowledgeSound_one _ P _, rootKnowledgeSound_one _ P _,
    kzgBlake3CollisionResistant_one _ _, blake3CollisionResistant_one _ _,
    foldChallengeBoundBN254_one _ _ _ _ _, chainClosureBN254_true P anch rep43 rep32⟩

/-- **Honest instance of the BN254 chain hypotheses.** For the honest classes, every heuristic
assumption of `l3_run_chain_sound_bn254` holds with error `0`, and the closure hypotheses hold
with the honest-run class as top class. -/
theorem bn254_chain_assumptions_honest {Ω : Type} [Fintype Ω]
    {sha256 : List UInt8 → List UInt8} (key : AiurScsTerminalKey sha256)
    (arg : TerminalArgument Ω) (P : ChainParamsBN254)
    (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1)
    (τOf : Ω → Ix.Cert.Compression.Foreign.BN254Fr)
    (hHonest : ∀ ω, ShplonkAgm.HonestAnchors P.bp g (anch (arg.setting.srs ω)) (τOf ω))
    (rep43 rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → KzgWire.G1Point →
      Ix.Cert.Compression.Foreign.BN254Fr[X]) :
    PlonkBsb22KnowledgeSound key arg (terminalKsSpec key arg).HonestAdversary 0 ∧
    ShplonkIopKnowledgeSound (ks43BN254 arg.setting P anch g τOf)
      (view43BN254 arg.setting P anch g τOf hHonest) (Honest43 arg.setting P) 0 ∧
    ShplonkIopKnowledgeSound (ks32BN254 arg.setting P anch g τOf)
      (view32BN254 arg.setting P anch g τOf hHonest) (Honest32 arg.setting P) 0 ∧
    Stage21KnowledgeSound arg.setting P (Honest21 arg.setting P) 0 ∧
    RootKnowledgeSound arg.setting P (HonestRoot arg.setting P) 0 ∧
    KzgBlake3CollisionResistant arg.setting (NoKzgBlake3Collision arg.setting) 0 ∧
    Blake3CollisionResistant arg.setting (NoBlake3Collision arg.setting) 0 ∧
    FoldChallengeBoundBN254 arg.setting P.bp P.M anch (NoFoldBadBN254 arg.setting P.bp P.M anch) 0 ∧
    ChainClosureBN254 P anch rep43 rep32
      (HonestRunBN254 P anch rep43 rep32 (terminalKsSpec key arg).HonestAdversary)
      (terminalKsSpec key arg).HonestAdversary (Honest43 arg.setting P) (Honest32 arg.setting P)
      (Honest21 arg.setting P) (HonestRoot arg.setting P) (NoKzgBlake3Collision arg.setting)
      (NoBlake3Collision arg.setting) (NoFoldBadBN254 arg.setting P.bp P.M anch) :=
  ⟨plonkBsb22KnowledgeSound_honest key arg, shplonkIop43_honest _ P anch g τOf hHonest,
    shplonkIop32_honest _ P anch g τOf hHonest, stage21KnowledgeSound_honest _ P,
    rootKnowledgeSound_honest _ P, kzgBlake3CollisionResistant_honest _,
    blake3CollisionResistant_honest _, foldChallengeBoundBN254_honest _ _ _ _,
    chainClosureBN254_honest P anch rep43 rep32 _⟩

/-! ## Stage assumptions and closure (BLS12-381) -/

section StagesBLS

open RunChain.Bls

variable {Ω : Type} [Fintype Ω] (S : Setting Ω) (P : ChainParamsBLS12381)
  (anch : S.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1)
  (τOf : Ω → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)

/-- Honest stage-3 provers (BLS12-381). -/
def Honest43Bls (B : Adversary S (Bls.Stmt43 × List UInt8 × (KzgWire.G1Point →
    Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X]))) : Prop :=
  ∀ ω, Rel43BLS12381 P (B.output ω).1

/-- Honest stage-2 provers (BLS12-381). -/
def Honest32Bls (B : Adversary S (Bls.Stmt32 × List UInt8 × (KzgWire.G1Point →
    Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X]))) : Prop :=
  ∀ ω, Rel32BLS12381 P (B.output ω).1

/-- Honest stage-1 provers (BLS12-381 chain). -/
def Honest21Bls (B : Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit)) : Prop :=
  ∀ ω, Bls.Rel21 P (B.output ω).1

/-- Honest root provers (BLS12-381 chain). -/
def HonestRootBls (B : Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit)) : Prop :=
  ∀ ω, Bls.RelRoot P (B.output ω).1

theorem stage43KnowledgeSoundBLS12381_one (𝒜 : Bls.StageClass (ks43BLS12381 S P anch g τOf)) :
    Stage43KnowledgeSoundBLS12381 S P anch g τOf 𝒜 1 :=
  knowledgeSoundAgainst_one _ () 𝒜

theorem stage43KnowledgeSoundBLS12381_honest :
    Stage43KnowledgeSoundBLS12381 S P anch g τOf (Honest43Bls S P) 0 :=
  fun _ hB _ => ⟨fun _ => (), (prob_eq_zero_of_forall_not fun ω h => h.2 (hB ω)).le⟩

theorem not_stage43KnowledgeSoundBLS12381_of_false_accept [Nonempty Ω]
    (A : (ks43BLS12381 S P anch g τOf).Adv) (hAlg : (ks43BLS12381 S P anch g τOf).Algebraic A)
    (hacc : ∀ ω, Accept43BLS12381 P (anch (S.srs ω)) (A.output ω).1 (A.output ω).2.1)
    (hnw : ∀ ω, ¬ Rel43BLS12381 P (A.output ω).1) {ε : ℝ} (hε : ε < 1) :
    ¬ Stage43KnowledgeSoundBLS12381 S P anch g τOf (fun _ => True) ε :=
  not_knowledgeSoundAgainst_of_false_accept _ A hAlg hacc (fun ω _ => hnw ω) hε

theorem stage32KnowledgeSoundBLS12381_one (𝒜 : Bls.StageClass (ks32BLS12381 S P anch g τOf)) :
    Stage32KnowledgeSoundBLS12381 S P anch g τOf 𝒜 1 :=
  knowledgeSoundAgainst_one _ () 𝒜

theorem stage32KnowledgeSoundBLS12381_honest :
    Stage32KnowledgeSoundBLS12381 S P anch g τOf (Honest32Bls S P) 0 :=
  fun _ hB _ => ⟨fun _ => (), (prob_eq_zero_of_forall_not fun ω h => h.2 (hB ω)).le⟩

theorem not_stage32KnowledgeSoundBLS12381_of_false_accept [Nonempty Ω]
    (A : (ks32BLS12381 S P anch g τOf).Adv) (hAlg : (ks32BLS12381 S P anch g τOf).Algebraic A)
    (hacc : ∀ ω, Accept32BLS12381 P (anch (S.srs ω)) (A.output ω).1 (A.output ω).2.1)
    (hnw : ∀ ω, ¬ Rel32BLS12381 P (A.output ω).1) {ε : ℝ} (hε : ε < 1) :
    ¬ Stage32KnowledgeSoundBLS12381 S P anch g τOf (fun _ => True) ε :=
  not_knowledgeSoundAgainst_of_false_accept _ A hAlg hacc (fun ω _ => hnw ω) hε

theorem stage21KnowledgeSoundBls_one (𝒜 : Bls.StageClass (Bls.ks21 S P)) :
    Bls.Stage21KnowledgeSound S P 𝒜 1 :=
  knowledgeSoundAgainst_one _ () 𝒜

theorem stage21KnowledgeSoundBls_honest : Bls.Stage21KnowledgeSound S P (Honest21Bls S P) 0 :=
  fun _ hB _ => ⟨fun _ => (), (prob_eq_zero_of_forall_not fun ω h => h.2 (hB ω)).le⟩

theorem not_stage21KnowledgeSoundBls_of_false_accept [Nonempty Ω] (A : (Bls.ks21 S P).Adv)
    (hacc : ∀ ω, Bls.Accept21 P (A.output ω).1 (A.output ω).2.1)
    (hnw : ∀ ω, ¬ Bls.Rel21 P (A.output ω).1) {ε : ℝ} (hε : ε < 1) :
    ¬ Bls.Stage21KnowledgeSound S P (fun _ => True) ε :=
  not_knowledgeSoundAgainst_of_false_accept _ A (fun _ => trivial) hacc (fun ω _ => hnw ω) hε

theorem rootKnowledgeSoundBls_one (𝒜 : Bls.StageClass (Bls.ksRoot S P)) :
    Bls.RootKnowledgeSound S P 𝒜 1 :=
  knowledgeSoundAgainst_one _ () 𝒜

theorem rootKnowledgeSoundBls_honest : Bls.RootKnowledgeSound S P (HonestRootBls S P) 0 :=
  fun _ hB _ => ⟨fun _ => (), (prob_eq_zero_of_forall_not fun ω h => h.2 (hB ω)).le⟩

theorem not_rootKnowledgeSoundBls_of_false_accept [Nonempty Ω] (A : (Bls.ksRoot S P).Adv)
    (hacc : ∀ ω, Bls.AcceptRoot P (A.output ω).1 (A.output ω).2.1)
    (hnw : ∀ ω, ¬ Bls.RelRoot P (A.output ω).1) {ε : ℝ} (hε : ε < 1) :
    ¬ Bls.RootKnowledgeSound S P (fun _ => True) ε :=
  not_knowledgeSoundAgainst_of_false_accept _ A (fun _ => trivial) hacc (fun ω _ => hnw ω) hε

section RootChildrenBls

variable (Child : Type)
  (childrenOf : ∀ {rootStmt : _root_.Aggr.AggrNodeStmt Address Address
      Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
      Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry},
    Ix.Cert.Aggr.AcceptedAggrTree P.sem P.batchClaim rootStmt → List Child)
  (childOk : Child → Prop)

/-- Honest root provers with children (BLS12-381 chain). -/
def HonestRootChildrenBls (B : Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit)) :
    Prop :=
  ∀ ω, ∃ (rootStmt : _root_.Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption
      Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry) (t : Ix.Cert.Aggr.AcceptedAggrTree P.sem P.batchClaim rootStmt),
    P.claimsBindStmt (B.output ω).1.1 rootStmt ∧ ∀ c ∈ childrenOf t, childOk c

theorem rootChildrenKnowledgeSoundBls_one
    (𝒜 : Bls.StageClass (Bls.ksRootC S P Child @childrenOf childOk)) :
    Bls.RootChildrenKnowledgeSound S P Child @childrenOf childOk 𝒜 1 :=
  knowledgeSoundAgainst_one _ [] 𝒜

theorem rootChildrenKnowledgeSoundBls_honest :
    Bls.RootChildrenKnowledgeSound S P Child @childrenOf childOk
      (HonestRootChildrenBls S P Child @childrenOf childOk) 0 := by
  intro B hB _
  refine ⟨fun o : (List UInt8 × List UInt8) × List UInt8 × Unit =>
      @Classical.epsilon (List Child) ⟨[]⟩ fun cs => ∃ (rootStmt : _root_.Aggr.AggrNodeStmt Address
        Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
        Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry)
        (t : Ix.Cert.Aggr.AcceptedAggrTree P.sem P.batchClaim rootStmt),
        P.claimsBindStmt o.1.1 rootStmt ∧ cs = childrenOf t ∧ ∀ c ∈ cs, childOk c,
    (prob_eq_zero_of_forall_not fun ω hf => hf.2 ?_).le⟩
  obtain ⟨rs, t, hb, hok⟩ := hB ω
  exact Classical.epsilon_spec ⟨childrenOf t, rs, t, hb, rfl, hok⟩

/-- Refutability (BLS12-381 chain): as `not_rootChildrenKnowledgeSound_of_false_accept`. -/
theorem not_rootChildrenKnowledgeSoundBls_of_false_accept [Nonempty Ω]
    (A : (Bls.ksRootC S P Child @childrenOf childOk).Adv)
    (hacc : ∀ ω, Bls.AcceptRoot P (A.output ω).1 (A.output ω).2.1)
    (hnw : ∀ ω (rootStmt : _root_.Aggr.AggrNodeStmt Address Address
        Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
        Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry)
        (t : Ix.Cert.Aggr.AcceptedAggrTree P.sem P.batchClaim rootStmt),
      P.claimsBindStmt (A.output ω).1.1 rootStmt → ∃ c ∈ childrenOf t, ¬ childOk c)
    {ε : ℝ} (hε : ε < 1) :
    ¬ Bls.RootChildrenKnowledgeSound S P Child @childrenOf childOk (fun _ => True) ε :=
  not_knowledgeSoundAgainst_of_false_accept _ A (fun _ => trivial) hacc
    (fun ω _ hr => by
      obtain ⟨rs, t, hb, hcs, hok⟩ := hr
      obtain ⟨c, hc, hn⟩ := hnw ω rs t hb
      exact hn (hok c (hcs ▸ hc))) hε

end RootChildrenBls

end StagesBLS

section TerminalBls

open RunChain.Bls

variable {Ω : Type} [Fintype Ω] {sha256 : List UInt8 → List UInt8}
  (key : AiurScsTerminalKeyBls sha256) (arg : TerminalArgumentBls Ω)

theorem plonkBsb22KnowledgeSoundBls_one (𝒜 : (terminalKsSpecBls key arg).Adv → Prop) :
    PlonkBsb22KnowledgeSoundBls key arg 𝒜 1 :=
  knowledgeSoundAgainst_one _ (fun _ => 0) 𝒜

theorem plonkBsb22KnowledgeSoundBls_honest :
    PlonkBsb22KnowledgeSoundBls key arg (terminalKsSpecBls key arg).HonestAdversary 0 :=
  knowledgeSoundAgainst_honest _

theorem not_plonkBsb22KnowledgeSoundBls_of_false_accept [Nonempty Ω]
    (A : Adversary arg.setting (Vector UInt8 32 × List UInt8 × arg.Rep))
    (hAlg : ∀ ω, arg.repValid ω (A.output ω))
    (hacc : ∀ ω, arg.plonkVerify ω key.vkBytes (terminalPublicsBls (A.output ω).1)
      (A.output ω).2.1)
    (hnw : ∀ ω w, ¬ key.scs.Satisfied w (terminalPublicsBls (A.output ω).1) (arg.bsb22 ω))
    {ε : ℝ} (hε : ε < 1) : ¬ PlonkBsb22KnowledgeSoundBls key arg (fun _ => True) ε :=
  not_knowledgeSoundAgainst_of_false_accept (terminalKsSpecBls key arg) A hAlg hacc hnw hε

end TerminalBls

section ClosureBLS

open RunChain.Bls

variable {Ω : Type} {S : Setting Ω} {R : Type} (P : ChainParamsBLS12381)
  (anch : S.SRS → P.bp.G2 × P.bp.G2)
  (rep43 rep32 : S.SRS → List UInt8 × List UInt8 × R → KzgWire.G1Point →
    Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X])

theorem chainClosureBLS12381_true :
    ChainClosureBLS12381 P anch rep43 rep32 (fun _ => True) (fun _ => True) (fun _ => True)
      (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True)
      (fun _ => True) :=
  ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial,
    fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩

/-- An adversary whose run is honest (BLS12-381 chain). -/
def HonestRunBLS12381 (T : Adversary S (Vector UInt8 32 × List UInt8 × R) → Prop)
    (A : Adversary S (List UInt8 × List UInt8 × R)) : Prop :=
  T (Bls.advTerminal P A) ∧
  Honest43Bls S P (Bls.adv43 P anch rep43 A) ∧ Honest32Bls S P (Bls.adv32 P anch rep32 A) ∧
  Honest21Bls S P (Bls.adv21 P A) ∧ HonestRootBls S P (Bls.advRoot P A) ∧
  (∀ ω, ¬ Bls.RunKzgCollision P (anch (S.srs ω)) (A.output ω).1) ∧
  (∀ ω, ¬ Bls.RunBlake3Collision P (A.output ω).1) ∧
  (∀ ω, ¬ Bls.RunFoldBad P (anch (S.srs ω)) (A.output ω).1)

theorem chainClosureBLS12381_honest (T : Adversary S (Vector UInt8 32 × List UInt8 × R) → Prop) :
    ChainClosureBLS12381 P anch rep43 rep32 (HonestRunBLS12381 P anch rep43 rep32 T) T
      (Honest43Bls S P) (Honest32Bls S P) (Honest21Bls S P) (HonestRootBls S P)
      (NoKzgBlake3Collision S) (NoBlake3Collision S) (NoFoldBadBLS12381 S P.bp P.M anch) where
  terminal _ h := h.1
  stage43 _ h := h.2.1
  stage32 _ h := h.2.2.1
  stage21 _ h := h.2.2.2.1
  root _ h := h.2.2.2.2.1
  kzgCollision A h ω := by
    rw [show (Bls.advKzg P anch A).output ω = _ from Adversary.output_post _ _ _]
    exact pickPair_not _ _ (fun hc => hc.1 rfl) _ (h.2.2.2.2.2.1 ω)
  blake3Collision A h ω := by
    rw [show (Bls.advBlake3 P A).output ω = _ from Adversary.output_post _ _ _]
    exact pickPair_not _ _ (fun hc => hc.1 rfl) _ (h.2.2.2.2.2.2.1 ω)
  fold A h ω := by
    rw [show (Bls.advFold P anch A).output ω = _ from Adversary.output_post _ _ _]
    exact h.2.2.2.2.2.2.2 ω

end ClosureBLS

/-- **Consistency of the BLS12-381 chain hypotheses**, as `bn254_chain_assumptions_consistent`. -/
theorem bls12381_chain_assumptions_consistent {Ω : Type} [Fintype Ω]
    {sha256 : List UInt8 → List UInt8} (key : RunChain.Bls.AiurScsTerminalKeyBls sha256)
    (arg : RunChain.Bls.TerminalArgumentBls Ω) (P : RunChain.Bls.ChainParamsBLS12381)
    (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1)
    (τOf : Ω → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)
    (rep43 rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → KzgWire.G1Point →
      Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X]) :
    RunChain.Bls.PlonkBsb22KnowledgeSoundBls key arg (fun _ => True) 1 ∧
    RunChain.Bls.Stage43KnowledgeSoundBLS12381 arg.setting P anch g τOf (fun _ => True) 1 ∧
    RunChain.Bls.Stage32KnowledgeSoundBLS12381 arg.setting P anch g τOf (fun _ => True) 1 ∧
    RunChain.Bls.Stage21KnowledgeSound arg.setting P (fun _ => True) 1 ∧
    RunChain.Bls.RootKnowledgeSound arg.setting P (fun _ => True) 1 ∧
    KzgBlake3CollisionResistant arg.setting (fun _ => True) 1 ∧
    Blake3CollisionResistant arg.setting (fun _ => True) 1 ∧
    RunChain.Bls.FoldChallengeBoundBLS12381 arg.setting P.bp P.M anch (fun _ => True) 1 ∧
    RunChain.Bls.ChainClosureBLS12381 P anch rep43 rep32 (fun _ => True) (fun _ => True)
      (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True)
      (fun _ => True) (fun _ => True) :=
  ⟨plonkBsb22KnowledgeSoundBls_one key arg _, stage43KnowledgeSoundBLS12381_one _ P anch g τOf _,
    stage32KnowledgeSoundBLS12381_one _ P anch g τOf _, stage21KnowledgeSoundBls_one _ P _,
    rootKnowledgeSoundBls_one _ P _, kzgBlake3CollisionResistant_one _ _,
    blake3CollisionResistant_one _ _, foldChallengeBoundBLS12381_one _ _ _ _ _,
    chainClosureBLS12381_true P anch rep43 rep32⟩

/-- **Honest instance of the BLS12-381 chain hypotheses**, as `bn254_chain_assumptions_honest`. -/
theorem bls12381_chain_assumptions_honest {Ω : Type} [Fintype Ω]
    {sha256 : List UInt8 → List UInt8} (key : RunChain.Bls.AiurScsTerminalKeyBls sha256)
    (arg : RunChain.Bls.TerminalArgumentBls Ω) (P : RunChain.Bls.ChainParamsBLS12381)
    (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1)
    (τOf : Ω → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)
    (rep43 rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → KzgWire.G1Point →
      Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X]) :
    RunChain.Bls.PlonkBsb22KnowledgeSoundBls key arg
      (RunChain.Bls.terminalKsSpecBls key arg).HonestAdversary 0 ∧
    RunChain.Bls.Stage43KnowledgeSoundBLS12381 arg.setting P anch g τOf
      (Honest43Bls arg.setting P) 0 ∧
    RunChain.Bls.Stage32KnowledgeSoundBLS12381 arg.setting P anch g τOf
      (Honest32Bls arg.setting P) 0 ∧
    RunChain.Bls.Stage21KnowledgeSound arg.setting P (Honest21Bls arg.setting P) 0 ∧
    RunChain.Bls.RootKnowledgeSound arg.setting P (HonestRootBls arg.setting P) 0 ∧
    KzgBlake3CollisionResistant arg.setting (NoKzgBlake3Collision arg.setting) 0 ∧
    Blake3CollisionResistant arg.setting (NoBlake3Collision arg.setting) 0 ∧
    RunChain.Bls.FoldChallengeBoundBLS12381 arg.setting P.bp P.M anch
      (NoFoldBadBLS12381 arg.setting P.bp P.M anch) 0 ∧
    RunChain.Bls.ChainClosureBLS12381 P anch rep43 rep32
      (HonestRunBLS12381 P anch rep43 rep32 (RunChain.Bls.terminalKsSpecBls key arg).HonestAdversary)
      (RunChain.Bls.terminalKsSpecBls key arg).HonestAdversary (Honest43Bls arg.setting P)
      (Honest32Bls arg.setting P) (Honest21Bls arg.setting P) (HonestRootBls arg.setting P)
      (NoKzgBlake3Collision arg.setting) (NoBlake3Collision arg.setting)
      (NoFoldBadBLS12381 arg.setting P.bp P.M anch) :=
  ⟨plonkBsb22KnowledgeSoundBls_honest key arg, stage43KnowledgeSoundBLS12381_honest _ P anch g τOf,
    stage32KnowledgeSoundBLS12381_honest _ P anch g τOf, stage21KnowledgeSoundBls_honest _ P,
    rootKnowledgeSoundBls_honest _ P, kzgBlake3CollisionResistant_honest _,
    blake3CollisionResistant_honest _, foldChallengeBoundBLS12381_honest _ _ _ _,
    chainClosureBLS12381_honest P anch rep43 rep32 _⟩

end

end IxCCAiur.Compression.ChainModels
