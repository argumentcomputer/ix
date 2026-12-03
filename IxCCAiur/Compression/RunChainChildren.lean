import IxCCAiur.Compression.RunChainBls

/-! # The root crossing with its children exposed

The run-chain theorems (`RunChain.l3_run_chain_sound_bn254`,
`RunChain.Bls.l3_run_chain_sound_bls12381`) cross the root FRI step with `RootKnowledgeSound`,
whose relation only says that an accepted `ix_aggr` tree bound to the root claims exists. A
consumer of the aggregation children (for instance the leaf crossing of the IxVM children) needs
the extractor to also return those children. This module states that stronger root assumption
and composes it with the chain below the root.

* `ksRootC S P Child childrenOf childOk`: the root argument of `ksRoot` (same statement, proof,
  representations and verifier `AcceptRoot`) whose witness is a list of children, with relation
  "an accepted tree bound to the claims has exactly these children (`childrenOf`), each
  satisfying `childOk`".
* `RootChildrenKnowledgeSound`: knowledge soundness of `ksRootC` against a class with an error;
  `rootChildren_weaken` derives `RootKnowledgeSound` from it.
* `l3_run_chain_children_sound_{bn254,bls12381}`: the chain below the root
  (`l3_run_chain_to_root_sound_*`), whose conclusion includes acceptance of the root adversary's
  output by the root verifier, composed with `RootChildrenKnowledgeSound` on that adversary.
  The bound adds the root error once.
-/

set_option autoImplicit false

namespace IxCCAiur.Compression.RunChain

noncomputable section

open Ix.Cert.Compression.Foreign (BN254Fr)
open Ix.Cert.AiurCompression
open Ix.Cert.MultiStark (K)
open Ix.Cert.Aggr
open IxCCAiur.Compression.KzgPairingSpec
open IxCCAiur.Compression.ShplonkAgm (AgmRep HonestAnchors)
open IxCCAiur.Compression.ShplonkStageKs
open Ix.Cert.Crypto
open Polynomial

/-- A terminal bound `Pr[T ∧ ¬ C] ≤ ε` whose conclusion `C` implies an event `V`, and a bound
`Pr[V ∧ ¬ R] ≤ ε'`, give `Pr[T ∧ (¬ C ∨ ¬ R)] ≤ ε + ε'`. -/
theorem prob_terminal_or_le {Ω : Type} [Fintype Ω] {T C V R : Ω → Prop} {ε ε' : ℝ}
    (hT : prob (fun ω => T ω ∧ ¬ C ω) ≤ ε) (hCV : ∀ ω, C ω → V ω)
    (hR : prob (fun ω => V ω ∧ ¬ R ω) ≤ ε') :
    prob (fun ω => T ω ∧ (¬ C ω ∨ ¬ R ω)) ≤ ε + ε' := by
  refine (prob_mono fun ω h => ?_).trans ((prob_or_le _ _).trans (add_le_add hT hR))
  obtain ⟨hTω, hbad⟩ := h
  by_cases hC : C ω
  · exact Or.inr ⟨hCV ω hC, hbad.resolve_left (not_not.mpr hC)⟩
  · exact Or.inl ⟨hTω, hC⟩

/-! ## BN254 -/

/-- **The root step with its children (BN254).** Statement, proof, representations and verifier
as `ksRoot` (`AcceptRoot`); the witness is a list of children, and the relation is that some
accepted `ix_aggr` tree whose root statement the claims bind has exactly the children
`childrenOf t`, each satisfying `childOk`. -/
def ksRootC {Ω : Type} (S : Setting Ω) (P : ChainParamsBN254) (Child : Type)
    (childrenOf : ∀ {rootStmt : _root_.Aggr.AggrNodeStmt Address Address
        Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
        Ix.DynamicLink.LinkedCircuitEntry},
      AcceptedAggrTree P.sem P.batchClaim rootStmt → List Child)
    (childOk : Child → Prop) : KsSpec Ω where
  setting := S
  Stmt := List UInt8 × List UInt8
  Proof := List UInt8
  Rep := Unit
  Wit := List Child
  verify _ x p := AcceptRoot P x p
  repValid _ _ := True
  rel _ x cs := ∃ (rootStmt : _root_.Aggr.AggrNodeStmt Address Address
      Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry) (t : AcceptedAggrTree P.sem P.batchClaim rootStmt),
    P.claimsBindStmt x.1 rootStmt ∧ cs = childrenOf t ∧ ∀ c ∈ cs, childOk c

/-- **Named assumption (heuristic assumption about the concrete-hash verifier): the root FRI
step with its children (BN254).**
What is extracted: for the root `CompressWrap` proof accepted under the pinned root key on the
root statement of the claims, the children of an accepted `ix_aggr` tree whose root statement
the claims bind, each satisfying `childOk`. The verifier is the pure port of the outermost
stage's STARK verifier with the concrete BLAKE3 transcript, run inside a circuit; CertiFRI's
random-oracle theorem covers a natively verified proof only and does not apply. It implies
`RootKnowledgeSound` (`rootChildren_weaken`). -/
def RootChildrenKnowledgeSound {Ω : Type} [Fintype Ω] (S : Setting Ω) (P : ChainParamsBN254)
    (Child : Type)
    (childrenOf : ∀ {rootStmt : _root_.Aggr.AggrNodeStmt Address Address
        Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
        Ix.DynamicLink.LinkedCircuitEntry},
      AcceptedAggrTree P.sem P.batchClaim rootStmt → List Child)
    (childOk : Child → Prop) (𝒜 : StageClass (ksRootC S P Child @childrenOf childOk)) (ε : ℝ) :
    Prop :=
  KnowledgeSoundAgainst (ksRootC S P Child @childrenOf childOk) 𝒜 ε

/-- The root assumption with children implies the root assumption, for the same class and
error: the extracted children witness the existence of the bound tree. -/
theorem rootChildren_weaken {Ω : Type} [Fintype Ω] {S : Setting Ω} {P : ChainParamsBN254}
    {Child : Type}
    {childrenOf : ∀ {rootStmt : _root_.Aggr.AggrNodeStmt Address Address
        Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
        Ix.DynamicLink.LinkedCircuitEntry},
      AcceptedAggrTree P.sem P.batchClaim rootStmt → List Child}
    {childOk : Child → Prop}
    {𝒜 : Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop} {ε : ℝ}
    (h : RootChildrenKnowledgeSound S P Child @childrenOf childOk 𝒜 ε) :
    RootKnowledgeSound S P 𝒜 ε := by
  intro A hA _
  obtain ⟨E, hE⟩ := h A hA fun _ => trivial
  refine ⟨fun _ => (), (prob_mono fun ω hf => ?_).trans hE⟩
  obtain ⟨hv, hn⟩ := hf
  refine And.intro hv fun hr => hn ?_
  obtain ⟨rs, t, hb, -, -⟩ := hr
  exact ⟨rs, ⟨t⟩, hb⟩

open Ix.Cert.Crypto.KzgAgm (PairingSetting KzgSetting QDlogHard) in
/-- **Soundness of the compiled L3 chain with the root children (BN254), over one run.**

With the hypotheses of `l3_run_chain_to_root_sound_bn254`, the root assumption with children
`hRC` for the class `𝒜R` with error `εR`, and closure of `𝒜R` under the root reduction
(`closureR`), there is a root extractor `E` such that the probability that the native terminal
verifier accepts while either the conclusion below the root fails (a non-root conjunct of the
chain conclusion, or acceptance of the root adversary's output by the root verifier) or the
children `E` extracts from the root adversary's output fail `ksRootC`'s relation is at most the
bound of `l3_run_chain_to_root_sound_bn254` plus `εR`. -/
theorem l3_run_chain_children_sound_bn254 {Ω : Type} [Fintype Ω]
    {sha256 : List UInt8 → List UInt8}
    {key : AiurScsTerminalKey sha256} {arg : TerminalArgument Ω}
    (P : ChainParamsBN254) (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2)
    (g : P.bp.G1) (τOf : Ω → BN254Fr)
    (hPinned : ManifestPinned sha256 P.manifest)
    (hCfgPol : P.cfg.policyDigest =
      KzgWire.blake3HashWords (uint8ListToByteList P.manifest.policy.encode))
    (bridges : CompilerBridgesBN254 key arg P anch)
    (hHonest : ∀ ω, HonestAnchors P.bp g (anch (arg.setting.srs ω)) (τOf ω))
    {PS : PairingSetting BN254Fr} {D : ℕ} (Kz : KzgSetting arg.setting PS D)
    (hτ : ∀ ω, Kz.τOf ω = τOf ω)
    {BudQ : ℕ → (arg.setting.SRS → OracleComp arg.setting.Q arg.setting.R BN254Fr) → Prop}
    {εQ : ℕ → ℝ} (hQ : QDlogHard Kz BudQ εQ)
    {𝒜T : Adversary arg.setting (Vector UInt8 32 × List UInt8 × arg.Rep) → Prop} {εT : ℝ}
    (hT : PlonkBsb22KnowledgeSound key arg 𝒜T εT)
    {𝒜43 : Adversary arg.setting (Stmt43 × List UInt8 × (KzgWire.G1Point → BN254Fr[X])) → Prop}
    {εI43 : ℝ}
    (hI43 : ShplonkIopKnowledgeSound (ks43BN254 arg.setting P anch g τOf)
      (view43BN254 arg.setting P anch g τOf hHonest) 𝒜43 εI43)
    {𝒜32 : Adversary arg.setting (Stmt32 × List UInt8 × (KzgWire.G1Point → BN254Fr[X])) → Prop}
    {εI32 : ℝ}
    (hI32 : ShplonkIopKnowledgeSound (ks32BN254 arg.setting P anch g τOf)
      (view32BN254 arg.setting P anch g τOf hHonest) 𝒜32 εI32)
    {𝒜21 : Adversary arg.setting ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop}
    {ε21 : ℝ} (h21 : Stage21KnowledgeSound arg.setting P 𝒜21 ε21)
    (Child : Type)
    (childrenOf : ∀ {rootStmt : _root_.Aggr.AggrNodeStmt Address Address
        Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
        Ix.DynamicLink.LinkedCircuitEntry},
      AcceptedAggrTree P.sem P.batchClaim rootStmt → List Child)
    (childOk : Child → Prop)
    {𝒜R : Adversary arg.setting ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop}
    {εR : ℝ} (hRC : RootChildrenKnowledgeSound arg.setting P Child @childrenOf childOk 𝒜R εR)
    {𝒜K : Adversary arg.setting (KzgWire.ByteList × KzgWire.ByteList) → Prop} {εK : ℝ}
    (hK : KzgBlake3CollisionResistant arg.setting 𝒜K εK)
    {𝒜B : Adversary arg.setting (List UInt8 × List UInt8) → Prop} {εB : ℝ}
    (hB3 : Blake3CollisionResistant arg.setting 𝒜B εB)
    {𝒜F : Adversary arg.setting (Option FoldQuery) → Prop} {εF : ℝ}
    (hF : FoldChallengeBoundBN254 arg.setting P.bp P.M anch 𝒜F εF)
    (rep43 rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep →
      KzgWire.G1Point → BN254Fr[X])
    {𝒜 : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep) → Prop}
    (closure : ChainClosureToRootBN254 P anch rep43 rep32 𝒜 𝒜T 𝒜43 𝒜32 𝒜21 𝒜K 𝒜B 𝒜F)
    (closureR : ∀ A, 𝒜 A → 𝒜R (advRoot P A))
    (tQ43 tQ32 : ℕ)
    (hRed43 : ∀ A, 𝒜 A → BudQ tQ43
      (rootReduction Kz (view43BN254 arg.setting P anch g τOf hHonest) (adv43 P anch rep43 A)).run)
    (hRed32 : ∀ A, 𝒜 A → BudQ tQ32
      (rootReduction Kz (view32BN254 arg.setting P anch g τOf hHonest) (adv32 P anch rep32 A)).run)
    (A : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep)) (hA : 𝒜 A)
    (hAlgT : ∀ ω, arg.repValid ω ((advTerminal P A).output ω))
    (hAlg43 : ∀ ω Q, AgmRep P.M g (τOf ω) Q (rep43 (arg.setting.srs ω) (A.output ω) Q))
    (hAlg32 : ∀ ω Q, AgmRep P.M g (τOf ω) Q (rep32 (arg.setting.srs ω) (A.output ω) Q)) :
    ∃ E : (List UInt8 × List UInt8) × List UInt8 × Unit → List Child,
      prob (fun ω =>
        arg.plonkVerify ω key.vkBytes
          (terminalPublics (P.pol.terminalDigest P.manifest.rootKeyPin (A.output ω).1))
          (A.output ω).2.1 ∧
        (¬ (L3RunNonRootConclusionBN254 P (anch (arg.setting.srs ω)) (A.output ω).1 ∧
            (ksRoot arg.setting P).verify ω ((advRoot P A).output ω).1
              ((advRoot P A).output ω).2.1) ∨
          ¬ (ksRootC arg.setting P Child @childrenOf childOk).rel ω ((advRoot P A).output ω).1
            (E ((advRoot P A).output ω)))) ≤
      εQ tQ43 + εQ tQ32 + εT + εI43 + εI32 + ε21 + εK + εB + εF + εR := by
  have hmain := l3_run_chain_to_root_sound_bn254 P anch g τOf hPinned hCfgPol bridges hHonest Kz
    hτ hQ hT hI43 hI32 h21 hK hB3 hF rep43 rep32 closure tQ43 tQ32 hRed43 hRed32 A hA hAlgT hAlg43
    hAlg32
  obtain ⟨E, hE⟩ := hRC (advRoot P A) (closureR A hA) fun _ => trivial
  exact ⟨E, prob_terminal_or_le hmain (fun _ h => h.2) hE⟩

end

/-! ## BLS12-381 -/

namespace Bls

noncomputable section

open Ix.Cert.Compression.Bls12381.Field (BLS12381Fr)
open Ix.Cert.AiurCompression
open Ix.Cert.MultiStark (K)
open Ix.Cert.Aggr
open IxCCAiur.Compression.KzgPairingSpec
open Ix.Cert.Crypto
open Polynomial

/-- **The root step with its children (BLS12-381).** As `RunChain.ksRootC`. -/
def ksRootC {Ω : Type} (S : Setting Ω) (P : ChainParamsBLS12381) (Child : Type)
    (childrenOf : ∀ {rootStmt : _root_.Aggr.AggrNodeStmt Address Address
        Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
        Ix.DynamicLink.LinkedCircuitEntry},
      AcceptedAggrTree P.sem P.batchClaim rootStmt → List Child)
    (childOk : Child → Prop) : KsSpec Ω where
  setting := S
  Stmt := List UInt8 × List UInt8
  Proof := List UInt8
  Rep := Unit
  Wit := List Child
  verify _ x p := AcceptRoot P x p
  repValid _ _ := True
  rel _ x cs := ∃ (rootStmt : _root_.Aggr.AggrNodeStmt Address Address
      Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry) (t : AcceptedAggrTree P.sem P.batchClaim rootStmt),
    P.claimsBindStmt x.1 rootStmt ∧ cs = childrenOf t ∧ ∀ c ∈ cs, childOk c

/-- **Named assumption (heuristic assumption about the concrete-hash verifier): the root FRI
step with its children (BLS12-381).** As `RunChain.RootChildrenKnowledgeSound`. -/
def RootChildrenKnowledgeSound {Ω : Type} [Fintype Ω] (S : Setting Ω) (P : ChainParamsBLS12381)
    (Child : Type)
    (childrenOf : ∀ {rootStmt : _root_.Aggr.AggrNodeStmt Address Address
        Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
        Ix.DynamicLink.LinkedCircuitEntry},
      AcceptedAggrTree P.sem P.batchClaim rootStmt → List Child)
    (childOk : Child → Prop) (𝒜 : StageClass (ksRootC S P Child @childrenOf childOk)) (ε : ℝ) :
    Prop :=
  KnowledgeSoundAgainst (ksRootC S P Child @childrenOf childOk) 𝒜 ε

/-- The root assumption with children implies the root assumption (BLS12-381). -/
theorem rootChildren_weaken {Ω : Type} [Fintype Ω] {S : Setting Ω} {P : ChainParamsBLS12381}
    {Child : Type}
    {childrenOf : ∀ {rootStmt : _root_.Aggr.AggrNodeStmt Address Address
        Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
        Ix.DynamicLink.LinkedCircuitEntry},
      AcceptedAggrTree P.sem P.batchClaim rootStmt → List Child}
    {childOk : Child → Prop}
    {𝒜 : Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop} {ε : ℝ}
    (h : RootChildrenKnowledgeSound S P Child @childrenOf childOk 𝒜 ε) :
    RootKnowledgeSound S P 𝒜 ε := by
  intro A hA _
  obtain ⟨E, hE⟩ := h A hA fun _ => trivial
  refine ⟨fun _ => (), (prob_mono fun ω hf => ?_).trans hE⟩
  obtain ⟨hv, hn⟩ := hf
  refine And.intro hv fun hr => hn ?_
  obtain ⟨rs, t, hb, -, -⟩ := hr
  exact ⟨rs, ⟨t⟩, hb⟩

/-- **Soundness of the compiled L3 chain with the root children (BLS12-381), over one run.**
As `RunChain.l3_run_chain_children_sound_bn254`, from `l3_run_chain_to_root_sound_bls12381`. -/
theorem l3_run_chain_children_sound_bls12381 {Ω : Type} [Fintype Ω]
    {sha256 : List UInt8 → List UInt8}
    {key : AiurScsTerminalKeyBls sha256} {arg : TerminalArgumentBls Ω}
    (P : ChainParamsBLS12381) (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2)
    (g : P.bp.G1) (τOf : Ω → BLS12381Fr)
    (hPinned : ManifestPinned sha256 P.manifest)
    (hCfgPol : P.cfg.policyDigest =
      KzgWire.blake3HashWords (uint8ListToByteList P.manifest.policy.encode))
    (bridges : CompilerBridgesBLS12381 key arg P anch)
    {𝒜T : Adversary arg.setting (Vector UInt8 32 × List UInt8 × arg.Rep) → Prop} {εT : ℝ}
    (hT : PlonkBsb22KnowledgeSoundBls key arg 𝒜T εT)
    {𝒜43 : Adversary arg.setting (Stmt43 × List UInt8 × (KzgWire.G1Point → BLS12381Fr[X])) → Prop}
    {ε43 : ℝ} (h43 : Stage43KnowledgeSoundBLS12381 arg.setting P anch g τOf 𝒜43 ε43)
    {𝒜32 : Adversary arg.setting (Stmt32 × List UInt8 × (KzgWire.G1Point → BLS12381Fr[X])) → Prop}
    {ε32 : ℝ} (h32 : Stage32KnowledgeSoundBLS12381 arg.setting P anch g τOf 𝒜32 ε32)
    {𝒜21 : Adversary arg.setting ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop}
    {ε21 : ℝ} (h21 : Stage21KnowledgeSound arg.setting P 𝒜21 ε21)
    (Child : Type)
    (childrenOf : ∀ {rootStmt : _root_.Aggr.AggrNodeStmt Address Address
        Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
        Ix.DynamicLink.LinkedCircuitEntry},
      AcceptedAggrTree P.sem P.batchClaim rootStmt → List Child)
    (childOk : Child → Prop)
    {𝒜R : Adversary arg.setting ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop}
    {εR : ℝ} (hRC : RootChildrenKnowledgeSound arg.setting P Child @childrenOf childOk 𝒜R εR)
    {𝒜K : Adversary arg.setting (KzgWire.ByteList × KzgWire.ByteList) → Prop} {εK : ℝ}
    (hK : KzgBlake3CollisionResistant arg.setting 𝒜K εK)
    {𝒜B : Adversary arg.setting (List UInt8 × List UInt8) → Prop} {εB : ℝ}
    (hB3 : Blake3CollisionResistant arg.setting 𝒜B εB)
    {𝒜F : Adversary arg.setting (Option FoldQuery) → Prop} {εF : ℝ}
    (hF : FoldChallengeBoundBLS12381 arg.setting P.bp P.M anch 𝒜F εF)
    (rep43 rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep →
      KzgWire.G1Point → BLS12381Fr[X])
    {𝒜 : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep) → Prop}
    (closure : ChainClosureToRootBLS12381 P anch rep43 rep32 𝒜 𝒜T 𝒜43 𝒜32 𝒜21 𝒜K 𝒜B 𝒜F)
    (closureR : ∀ A, 𝒜 A → 𝒜R (advRoot P A))
    (A : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep)) (hA : 𝒜 A)
    (hAlgT : ∀ ω, arg.repValid ω ((advTerminal P A).output ω))
    (hAlg43 : ∀ ω Q, AgmRepBls P.M g (τOf ω) Q (rep43 (arg.setting.srs ω) (A.output ω) Q))
    (hAlg32 : ∀ ω Q, AgmRepBls P.M g (τOf ω) Q (rep32 (arg.setting.srs ω) (A.output ω) Q)) :
    ∃ E : (List UInt8 × List UInt8) × List UInt8 × Unit → List Child,
      prob (fun ω =>
        arg.plonkVerify ω key.vkBytes
          (terminalPublicsBls (P.pol.terminalDigest P.manifest.rootKeyPin (A.output ω).1))
          (A.output ω).2.1 ∧
        (¬ (L3RunNonRootConclusionBLS12381 P (anch (arg.setting.srs ω)) (A.output ω).1 ∧
            (ksRoot arg.setting P).verify ω ((advRoot P A).output ω).1
              ((advRoot P A).output ω).2.1) ∨
          ¬ (ksRootC arg.setting P Child @childrenOf childOk).rel ω ((advRoot P A).output ω).1
            (E ((advRoot P A).output ω)))) ≤
      εT + ε43 + ε32 + ε21 + εK + εB + εF + εR := by
  have hmain := l3_run_chain_to_root_sound_bls12381 P anch g τOf hPinned hCfgPol bridges hT h43
    h32 h21 hK hB3 hF rep43 rep32 closure A hA hAlgT hAlg43 hAlg32
  obtain ⟨E, hE⟩ := hRC (advRoot P A) (closureR A hA) fun _ => trivial
  exact ⟨E, prob_terminal_or_le hmain (fun _ h => h.2) hE⟩

end

end Bls

end IxCCAiur.Compression.RunChain
