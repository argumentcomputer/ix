import IxCCAiur.Compression.ChainModels
import Ix.Cert.Aggr.RecursionChain

/-! # The compression pipeline down to the IxVM consumer statements

The pairing-wrapped deployment verifies one proof natively: the terminal PLONK proof
(`ix verify`, `l3_verifier.rs`, `IxL3PlonkVerifier.sol`). Every other verification, the
aggregation root STARK included, runs inside a circuit that evaluates a concrete hash. This
module composes the chain of those crossings (`RunChain.l3_run_chain_to_root_sound_*`, with the
extractors of every crossing in their extractor classes) with the root crossing with children
and the last crossing, from the aggregation children to their IxVM statements
(`Ix.Cert.Aggr.RecursionChain.pipeline_consumer_sound`). It states one bound per curve:

`Pr[terminal accepts ∧ (a stage conclusion fails ∨ the extracted byte nodes are not the
    children of the root statement the claims bind ∨ some IxVM child among them fails its
    consumer statement)] ≤ (proved q-DLOG terms) + (one heuristic error per crossing)`.

## The `q`-DLOG terms, for BN254 and for BLS12-381

For each curve the `q`-DLOG reduction of each SHPLONK stage (`ShplonkStageKs.rootReduction`) is
a definition, and its correctness is proved (`ShplonkStageKs.rootReduction_correct`, with no
hypothesis about running time). `q`-DLOG hardness of the setup is assumed
(`QDlogHard Kz BudQ εQ`). Lean cannot express running time: the hypotheses `hRed43`, `hRed32`,
that the two reductions satisfy the budget predicate `BudQ` at `RunChain.budget43 tA tET rc43 D`
and `RunChain.budget32 tA tET tE43 rc32 D`, are the only assumptions about running time.

## The child predicate

The child predicate in the root relation (`RunChain.ksRootC`) and in the leaf verifier
(`RecursionChain.ksLeaf`) is the aggregation circuit's own acceptance of a child,
`RunChain.ChildAcceptedInCircuit dV dA` (`RecursionEntryPure.aggrVerifyChildBytes`), not
CertiFRI's acceptance. The leaf heuristic `hL` asserts, about that verifier, that IxVM children
the circuit accepts have `VmChildStatement` (the base-field statement of the preamble, Ix's
runtime facts and the claim), except with probability `εL`. The bounded event therefore covers
every circuit-accepted child, with no restriction to children passing the runnable checks. On
children that do pass the runnable checks, the runtime facts follow deterministically
(`WireBridge.NativeRootConsumer.vmChildStatement_of_runnable`, `_of_strict`), so there the
content of the heuristic is the base-field statement alone.

## Contents

* `ixvm_pipeline_consumer_sound_bn254`, `_bits`, `ixvm_pipeline_consumer_sound_bls12381`: the
  headlines. The root argument is `ksRootC S P dV dA` with children `fun _ cs => cs`; its
  assumption `RootChildrenKnowledgeSound` is applied to the root adversary built from the chain's
  extractors; the leaf assumption is `KnowledgeSoundAgainst (ksLeaf …)`. The root error is
  counted once.
* Controls on the hypotheses this module adds: `pipeline_new_assumptions_one`,
  `pipeline_new_assumptions_honest`, `not_pipeline_new_assumptions_all`,
  `pipeline_old_leaf_closure_contradictory`, `pipeline_event_not_trivial`, combined with the
  chain's own controls in `bn254_pipeline_hypotheses_one`, `bn254_pipeline_hypotheses_honest`
  (BLS12-381 likewise).
-/

set_option autoImplicit false

namespace IxCCAiur.Compression.PipelineConsumer

noncomputable section

open Ix.Cert.Aggr.Recursion (ByteNode)
open Ix.Cert.Aggr.RecursionIx (IsVmNode)
open Ix.Cert.Aggr.RecursionPcdIx (VmChildStatement)
open Ix.Cert.Aggr.RecursionChain (ksLeaf consumerFailsList leafAdv pipeline_consumer_sound
  ksLeaf_knowledgeSound_honest not_ksLeaf_knowledgeSound_all HonestRootExtractor
  leaf_hypotheses_honest not_leaf_closure_all_extractors)
open Ix.Cert.IxVMBridge (IxVMLink)
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Cryptix.CertiFRI.Stark (System)
open Cryptix.CertiFRI.Exec.Stark (FixedTrace)
open Ix.Cert.Compression.Foreign (BN254Fr)
open Ix.Cert.AiurCompression
open IxCCAiur.Compression.KzgPairingSpec
open IxCCAiur.Compression.ShplonkAgm (AgmRep HonestAnchors HonestAnchorsBls)
open IxCCAiur.Compression.ShplonkStageKs
open IxCCAiur.Compression.TerminalChain (PlonkBsb22KnowledgeSoundWith)
open IxCCAiur.Compression.RunChain
open Ix.Cert.Crypto
open Polynomial

/-- The relation of `ksRootC` makes every child pass the circuit's child check. -/
theorem ksRootC_rel_childAccepted {Ω : Type} {S : Setting Ω} {P : ChainParamsBN254}
    {dV dA : StarkWire.Digest32Words} {kA kV : Key} (ω : Ω) (x : List UInt8 × List UInt8)
    (cs : List ByteNode) (h : (ksRootC S P dV dA).rel ω x cs) :
    ∀ c ∈ cs, IsVmNode kA kV c → ChildAcceptedInCircuit dV dA c := by
  obtain ⟨_, _, _, _, hok⟩ := h
  exact fun c hc _ => hok c hc

/-- The relation of `Bls.ksRootC` makes every child pass the circuit's child check. -/
theorem ksRootC_rel_childAccepted_bls {Ω : Type} {S : Setting Ω} {P : Bls.ChainParamsBLS12381}
    {dV dA : StarkWire.Digest32Words} {kA kV : Key} (ω : Ω) (x : List UInt8 × List UInt8)
    (cs : List ByteNode) (h : (Bls.ksRootC S P dV dA).rel ω x cs) :
    ∀ c ∈ cs, IsVmNode kA kV c → ChildAcceptedInCircuit dV dA c := by
  obtain ⟨_, _, _, _, hok⟩ := h
  exact fun c hc _ => hok c hc

/-! ## BN254 -/

open Ix.Cert.Crypto.KzgAgm (PairingSetting KzgSetting QDlogHard) in
/-- **The pairing-wrapped pipeline down to the IxVM consumer statements (BN254), over one run.**

The natively verified layer is the terminal PLONK proof only. For an adversary `A` of the top
class `𝒜` there are extractors `ET, E43, E32, E21` of the chain's crossings and `ER` of the root
crossing, each in its extractor class, such that the probability that the native terminal
verifier accepts the statement digest of the claims while

* a stage conclusion below the root fails, or the root verifier rejects the root proof of the
  run (`L3RunNonRootConclusionBN254 ∧ AcceptRoot`), or
* the byte nodes `ER` returns are not the children of the root statement the claims bind, each
  accepted by the aggregation circuit's own child check `ChildAcceptedInCircuit dV dA`
  (`RootChildrenOf`), or
* some IxVM child `ER` returns carries the claim of `verify_claim(d)` with `¬ ConsumerHolds d`,
  or two of them fail `Consumer2` (`consumerFailsList`)

is at most

  `εQ (budget43 tA tET rc43 D) + εQ (budget32 tA tET tE43 rc32 D)` (proved from `q`-DLOG in the AGM: the SHPLONK
  pairing steps 4 → 3, 3 → 2)
  `+ εT` (heuristic: the native terminal PLONK verifier with concrete SHA-256)
  `+ εI43 + εI32 + ε21 + εR + εL` (heuristic: one per in-circuit crossing, the SHPLONK IOP
  steps, stage 2 → 1, the root STARK → its children, the children → their IxVM statements)
  `+ εK + εB + εF` (heuristic: the two BLAKE3 collision events of the run and its fold
  challenge).

The leaf heuristic `hL` is about the circuit's child check: IxVM children it accepts have
`VmChildStatement` except with probability `εL`; the event covers every circuit-accepted child.
On children passing the runnable checks, the runtime facts of `VmChildStatement` follow
deterministically (`WireBridge.NativeRootConsumer.vmChildStatement_of_runnable`, `_of_strict`),
so there `hL` asserts the base-field statement alone. No term is CertiFRI's random-oracle bound:
the root STARK is verified inside a circuit. -/
theorem ixvm_pipeline_consumer_sound_bn254 {Ω : Type} [Fintype Ω]
    {sha256 : List UInt8 → List UInt8}
    {key : AiurScsTerminalKey sha256} {arg : TerminalArgument Ω}
    (P : ChainParamsBN254) (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2)
    (g : P.bp.G1) (τOf : Ω → BN254Fr)
    (hPinned : ManifestPinned sha256 P.manifest)
    (hCfgPol : P.cfg.policyDigest =
      KzgWire.blake3HashWords (uint8ListToByteList P.manifest.policy.encode))
    (hbind : ClaimsBindingPinned P.claimsBindStmt)
    (dec4 : (Nat → BN254Fr) → Data4)
    (bridges : CompilerBridgesBN254 key arg P anch dec4)
    (hHonest : ∀ ω, HonestAnchors P.bp g (anch (arg.setting.srs ω)) (τOf ω))
    {PS : PairingSetting BN254Fr} {D : ℕ} (Kz : KzgSetting arg.setting PS D)
    (hτ : ∀ ω, Kz.τOf ω = τOf ω)
    {BudQ : ℕ → (arg.setting.SRS → OracleComp arg.setting.Q arg.setting.R BN254Fr) → Prop}
    {εQ : ℕ → ℝ} (hQ : QDlogHard Kz BudQ εQ)
    {𝒜T : (terminalKsSpec key arg).Adv → Prop} {ℰT : (terminalKsSpec key arg).ExtClass}
    {εT : ℝ} (hT : PlonkBsb22KnowledgeSoundWith key arg 𝒜T ℰT εT)
    {𝒜43 : StageClass (ks43BN254 arg.setting P anch g τOf)}
    {ℰ43 : (ks43BN254 arg.setting P anch g τOf).ExtClass} {εI43 : ℝ}
    (hI43 : ShplonkIopKnowledgeSound (ks43BN254 arg.setting P anch g τOf)
      (view43BN254 arg.setting P anch g τOf hHonest) 𝒜43 ℰ43 εI43)
    {𝒜32 : StageClass (ks32BN254 arg.setting P anch g τOf)}
    {ℰ32 : (ks32BN254 arg.setting P anch g τOf).ExtClass} {εI32 : ℝ}
    (hI32 : ShplonkIopKnowledgeSound (ks32BN254 arg.setting P anch g τOf)
      (view32BN254 arg.setting P anch g τOf hHonest) 𝒜32 ℰ32 εI32)
    {𝒜21 : StageClass (ks21 arg.setting P)} {ℰ21 : (ks21 arg.setting P).ExtClass} {ε21 : ℝ}
    (h21 : Stage21KnowledgeSound arg.setting P 𝒜21 ℰ21 ε21)
    {𝒜K : Adversary arg.setting (KzgWire.ByteList × KzgWire.ByteList) → Prop} {εK : ℝ}
    (hK : KzgBlake3CollisionResistant arg.setting 𝒜K εK)
    {𝒜B : Adversary arg.setting (List UInt8 × List UInt8) → Prop} {εB : ℝ}
    (hB3 : Blake3CollisionResistant arg.setting 𝒜B εB)
    {𝒜F : Adversary arg.setting (Option FoldQuery) → Prop} {εF : ℝ}
    (hF : FoldChallengeBoundBN254 arg.setting P.bp P.M anch 𝒜F εF)
    (rep43 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → Data4 →
      KzgWire.G1Point → BN254Fr[X])
    (rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → Data3 →
      KzgWire.G1Point → BN254Fr[X])
    {𝒜 : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep) → Prop}
    (closure : ChainClosureToRootBN254 P dec4 rep43 rep32 𝒜 𝒜T ℰT 𝒜43 ℰ43 𝒜32 ℰ32 𝒜21 ℰ21
      𝒜K 𝒜B 𝒜F)
    (tA tET tE43 : ℕ) (rc43 rc32 : ReductionCost)
    (hRed43 : ∀ A' ET, 𝒜 A' → ℰT (advTerminal P A') ET →
      BudQ (budget43 tA tET rc43 D)
        (rootReduction Kz (view43BN254 arg.setting P anch g τOf hHonest)
          (adv43 P dec4 rep43 A' ET)).run)
    (hRed32 : ∀ A' ET E43, 𝒜 A' → ℰT (advTerminal P A') ET →
      ℰ43 (adv43 P dec4 rep43 A' ET) E43 →
      BudQ (budget32 tA tET tE43 rc32 D)
        (rootReduction Kz (view32BN254 arg.setting P anch g τOf hHonest)
          (adv32 P dec4 rep43 rep32 A' ET E43)).run)
    (dV dA : StarkWire.Digest32Words)
    {𝒜R : StageClass (ksRootC arg.setting P dV dA)} {ℰR : (ksRootC arg.setting P dV dA).ExtClass}
    {εR : ℝ} (hRC : RootChildrenKnowledgeSound arg.setting P dV dA 𝒜R ℰR εR)
    (closureR : ∀ A' ET E43 E32 E21, 𝒜 A' → ℰT (advTerminal P A') ET →
      ℰ43 (adv43 P dec4 rep43 A' ET) E43 → ℰ32 (adv32 P dec4 rep43 rep32 A' ET E43) E32 →
      ℰ21 (adv21 P dec4 rep43 rep32 A' ET E43 E32) E21 →
      𝒜R (advRoot P dec4 rep43 rep32 A' ET E43 E32 E21))
    {kA kV : Key} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    (L : IxVMLink kV sysV TV idx)
    {𝒜L : (ksLeaf arg.setting kA kV sysV TV idx (ChildAcceptedInCircuit dV dA)).Adv → Prop}
    {εL : ℝ}
    (hL : KnowledgeSoundAgainst (ksLeaf arg.setting kA kV sysV TV idx (ChildAcceptedInCircuit dV dA))
      𝒜L εL)
    (hclose : ∀ B E, 𝒜R B → ℰR B E →
      𝒜L (leafAdv (ksRootC arg.setting P dV dA) kA kV sysV TV idx (ChildAcceptedInCircuit dV dA)
        (fun _ cs => cs) B E))
    (A : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep)) (hA : 𝒜 A)
    (hAlgT : ∀ ω, arg.repValid ω ((advTerminal P A).output ω))
    (hAlg43 : ∀ ET, ℰT (advTerminal P A) ET → ∀ ω Q,
      AgmRep P.M g (τOf ω) Q
        (rep43 (arg.setting.srs ω) (A.output ω) (d4Of P dec4 ET (A.output ω)) Q))
    (hAlg32 : ∀ ET E43, ℰT (advTerminal P A) ET → ℰ43 (adv43 P dec4 rep43 A ET) E43 →
      ∀ ω Q, AgmRep P.M g (τOf ω) Q
        (rep32 (arg.setting.srs ω) (A.output ω)
          (d3Of P dec4 rep43 ET E43 (arg.setting.srs ω) (A.output ω)) Q)) :
    ∃ ET E43 E32 E21 ER, ℰT (advTerminal P A) ET ∧ ℰ43 (adv43 P dec4 rep43 A ET) E43 ∧
      ℰ32 (adv32 P dec4 rep43 rep32 A ET E43) E32 ∧
      ℰ21 (adv21 P dec4 rep43 rep32 A ET E43 E32) E21 ∧
      ℰR (advRoot P dec4 rep43 rep32 A ET E43 E32 E21) ER ∧
      prob (fun ω =>
        arg.plonkVerify ω key.vkBytes
          (terminalPublics (P.pol.terminalDigest P.manifest.rootKeyPin (A.output ω).1))
          (A.output ω).2.1 ∧
        (¬ (L3RunNonRootConclusionBN254 P (anch (arg.setting.srs ω)) (A.output ω).1 ∧
            AcceptRoot P ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω).1
              ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω).2.1) ∨
          ¬ RootChildrenOf P.sem P.batchClaim P.claimsBindStmt dV dA (A.output ω).1
            (ER ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω)) ∨
          consumerFailsList kA kV idx
            (ER ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω)))) ≤
      (εQ (budget43 tA tET rc43 D) + εQ (budget32 tA tET tE43 rc32 D)) +
        (εT + εI43 + εI32 + ε21 + εR + εL) + (εK + εB + εF) := by
  obtain ⟨ET, E43, E32, E21, h1, h2, h3, h4, hmain⟩ :=
    l3_run_chain_to_root_sound_bn254 P anch g τOf hPinned hCfgPol dec4 bridges hHonest Kz hτ hQ
      hT hI43 hI32 h21 hK hB3 hF rep43 rep32 closure tA tET tE43 rc43 rc32 hRed43 hRed32 A
      hA hAlgT hAlg43 hAlg32
  obtain ⟨ER, hERc, hE⟩ := pipeline_consumer_sound L (ChildAcceptedInCircuit dV dA)
    (ksRootC arg.setting P dV dA) (fun _ cs => cs) (fun ω x w hr => ksRootC_rel_childAccepted ω x w hr)
    hRC hL hclose (advRoot P dec4 rep43 rep32 A ET E43 E32 E21)
    (closureR A ET E43 E32 E21 hA h1 h2 h3 h4) (fun _ => trivial) hmain (fun _ h => h.2)
  refine ⟨ET, E43, E32, E21, ER, h1, h2, h3, h4, hERc,
    (prob_mono fun ω h => ?_).trans (hE.trans (by linarith))⟩
  obtain ⟨hTω, hbad⟩ := h
  refine ⟨hTω, ?_⟩
  rcases hbad with hb | hb | hb
  · exact Or.inl hb
  · refine Or.inr (Or.inl fun hrel => hb ?_)
    have hc : ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω).1.1 = (A.output ω).1 := by
      erw [advRoot_output]
      rfl
    exact (congrArg (fun c => RootChildrenOf P.sem P.batchClaim P.claimsBindStmt dV dA c
      (ER ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω))) hc).mp
      (rootChildrenOf_of_rel hbind hrel)
  · exact Or.inr (Or.inr hb)

open Ix.Cert.Crypto.KzgAgm (PairingSetting KzgSetting QDlogHard) in
/-- **The BN254 pipeline bound with the proved level made explicit.** As
`ixvm_pipeline_consumer_sound_bn254` with `q`-DLOG for the BN254 setup at error
`t ↦ t / 2^100` (a cryptanalytic estimate for the setup, not a theorem): the bound is

  `(budget43 tA tET rc43 D + budget32 tA tET tE43 rc32 D) / 2^100 + (εT + εI43 + εI32 + ε21 + εR + εL)
    + (εK + εB + εF)`. -/
theorem ixvm_pipeline_consumer_sound_bn254_bits {Ω : Type} [Fintype Ω]
    {sha256 : List UInt8 → List UInt8}
    {key : AiurScsTerminalKey sha256} {arg : TerminalArgument Ω}
    (P : ChainParamsBN254) (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2)
    (g : P.bp.G1) (τOf : Ω → BN254Fr)
    (hPinned : ManifestPinned sha256 P.manifest)
    (hCfgPol : P.cfg.policyDigest =
      KzgWire.blake3HashWords (uint8ListToByteList P.manifest.policy.encode))
    (hbind : ClaimsBindingPinned P.claimsBindStmt)
    (dec4 : (Nat → BN254Fr) → Data4)
    (bridges : CompilerBridgesBN254 key arg P anch dec4)
    (hHonest : ∀ ω, HonestAnchors P.bp g (anch (arg.setting.srs ω)) (τOf ω))
    {PS : PairingSetting BN254Fr} {D : ℕ} (Kz : KzgSetting arg.setting PS D)
    (hτ : ∀ ω, Kz.τOf ω = τOf ω)
    {BudQ : ℕ → (arg.setting.SRS → OracleComp arg.setting.Q arg.setting.R BN254Fr) → Prop}
    (hQ : QDlogHard Kz BudQ fun t => (t : ℝ) / 2 ^ 100)
    {𝒜T : (terminalKsSpec key arg).Adv → Prop} {ℰT : (terminalKsSpec key arg).ExtClass}
    {εT : ℝ} (hT : PlonkBsb22KnowledgeSoundWith key arg 𝒜T ℰT εT)
    {𝒜43 : StageClass (ks43BN254 arg.setting P anch g τOf)}
    {ℰ43 : (ks43BN254 arg.setting P anch g τOf).ExtClass} {εI43 : ℝ}
    (hI43 : ShplonkIopKnowledgeSound (ks43BN254 arg.setting P anch g τOf)
      (view43BN254 arg.setting P anch g τOf hHonest) 𝒜43 ℰ43 εI43)
    {𝒜32 : StageClass (ks32BN254 arg.setting P anch g τOf)}
    {ℰ32 : (ks32BN254 arg.setting P anch g τOf).ExtClass} {εI32 : ℝ}
    (hI32 : ShplonkIopKnowledgeSound (ks32BN254 arg.setting P anch g τOf)
      (view32BN254 arg.setting P anch g τOf hHonest) 𝒜32 ℰ32 εI32)
    {𝒜21 : StageClass (ks21 arg.setting P)} {ℰ21 : (ks21 arg.setting P).ExtClass} {ε21 : ℝ}
    (h21 : Stage21KnowledgeSound arg.setting P 𝒜21 ℰ21 ε21)
    {𝒜K : Adversary arg.setting (KzgWire.ByteList × KzgWire.ByteList) → Prop} {εK : ℝ}
    (hK : KzgBlake3CollisionResistant arg.setting 𝒜K εK)
    {𝒜B : Adversary arg.setting (List UInt8 × List UInt8) → Prop} {εB : ℝ}
    (hB3 : Blake3CollisionResistant arg.setting 𝒜B εB)
    {𝒜F : Adversary arg.setting (Option FoldQuery) → Prop} {εF : ℝ}
    (hF : FoldChallengeBoundBN254 arg.setting P.bp P.M anch 𝒜F εF)
    (rep43 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → Data4 →
      KzgWire.G1Point → BN254Fr[X])
    (rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → Data3 →
      KzgWire.G1Point → BN254Fr[X])
    {𝒜 : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep) → Prop}
    (closure : ChainClosureToRootBN254 P dec4 rep43 rep32 𝒜 𝒜T ℰT 𝒜43 ℰ43 𝒜32 ℰ32 𝒜21 ℰ21
      𝒜K 𝒜B 𝒜F)
    (tA tET tE43 : ℕ) (rc43 rc32 : ReductionCost)
    (hRed43 : ∀ A' ET, 𝒜 A' → ℰT (advTerminal P A') ET →
      BudQ (budget43 tA tET rc43 D)
        (rootReduction Kz (view43BN254 arg.setting P anch g τOf hHonest)
          (adv43 P dec4 rep43 A' ET)).run)
    (hRed32 : ∀ A' ET E43, 𝒜 A' → ℰT (advTerminal P A') ET →
      ℰ43 (adv43 P dec4 rep43 A' ET) E43 →
      BudQ (budget32 tA tET tE43 rc32 D)
        (rootReduction Kz (view32BN254 arg.setting P anch g τOf hHonest)
          (adv32 P dec4 rep43 rep32 A' ET E43)).run)
    (dV dA : StarkWire.Digest32Words)
    {𝒜R : StageClass (ksRootC arg.setting P dV dA)} {ℰR : (ksRootC arg.setting P dV dA).ExtClass}
    {εR : ℝ} (hRC : RootChildrenKnowledgeSound arg.setting P dV dA 𝒜R ℰR εR)
    (closureR : ∀ A' ET E43 E32 E21, 𝒜 A' → ℰT (advTerminal P A') ET →
      ℰ43 (adv43 P dec4 rep43 A' ET) E43 → ℰ32 (adv32 P dec4 rep43 rep32 A' ET E43) E32 →
      ℰ21 (adv21 P dec4 rep43 rep32 A' ET E43 E32) E21 →
      𝒜R (advRoot P dec4 rep43 rep32 A' ET E43 E32 E21))
    {kA kV : Key} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    (L : IxVMLink kV sysV TV idx)
    {𝒜L : (ksLeaf arg.setting kA kV sysV TV idx (ChildAcceptedInCircuit dV dA)).Adv → Prop}
    {εL : ℝ}
    (hL : KnowledgeSoundAgainst (ksLeaf arg.setting kA kV sysV TV idx (ChildAcceptedInCircuit dV dA))
      𝒜L εL)
    (hclose : ∀ B E, 𝒜R B → ℰR B E →
      𝒜L (leafAdv (ksRootC arg.setting P dV dA) kA kV sysV TV idx (ChildAcceptedInCircuit dV dA)
        (fun _ cs => cs) B E))
    (A : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep)) (hA : 𝒜 A)
    (hAlgT : ∀ ω, arg.repValid ω ((advTerminal P A).output ω))
    (hAlg43 : ∀ ET, ℰT (advTerminal P A) ET → ∀ ω Q,
      AgmRep P.M g (τOf ω) Q
        (rep43 (arg.setting.srs ω) (A.output ω) (d4Of P dec4 ET (A.output ω)) Q))
    (hAlg32 : ∀ ET E43, ℰT (advTerminal P A) ET → ℰ43 (adv43 P dec4 rep43 A ET) E43 →
      ∀ ω Q, AgmRep P.M g (τOf ω) Q
        (rep32 (arg.setting.srs ω) (A.output ω)
          (d3Of P dec4 rep43 ET E43 (arg.setting.srs ω) (A.output ω)) Q)) :
    ∃ ET E43 E32 E21 ER, ℰT (advTerminal P A) ET ∧ ℰ43 (adv43 P dec4 rep43 A ET) E43 ∧
      ℰ32 (adv32 P dec4 rep43 rep32 A ET E43) E32 ∧
      ℰ21 (adv21 P dec4 rep43 rep32 A ET E43 E32) E21 ∧
      ℰR (advRoot P dec4 rep43 rep32 A ET E43 E32 E21) ER ∧
      prob (fun ω =>
        arg.plonkVerify ω key.vkBytes
          (terminalPublics (P.pol.terminalDigest P.manifest.rootKeyPin (A.output ω).1))
          (A.output ω).2.1 ∧
        (¬ (L3RunNonRootConclusionBN254 P (anch (arg.setting.srs ω)) (A.output ω).1 ∧
            AcceptRoot P ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω).1
              ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω).2.1) ∨
          ¬ RootChildrenOf P.sem P.batchClaim P.claimsBindStmt dV dA (A.output ω).1
            (ER ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω)) ∨
          consumerFailsList kA kV idx
            (ER ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω)))) ≤
      ((budget43 tA tET rc43 D : ℝ) + budget32 tA tET tE43 rc32 D) / 2 ^ 100 +
        (εT + εI43 + εI32 + ε21 + εR + εL) + (εK + εB + εF) := by
  obtain ⟨ET, E43, E32, E21, ER, h1, h2, h3, h4, h5, hE⟩ :=
    ixvm_pipeline_consumer_sound_bn254 P anch g τOf hPinned hCfgPol hbind dec4 bridges hHonest Kz
      hτ hQ hT hI43 hI32 h21 hK hB3 hF rep43 rep32 closure tA tET tE43 rc43 rc32 hRed43
      hRed32 dV dA hRC closureR L hL hclose A hA hAlgT hAlg43 hAlg32
  refine ⟨ET, E43, E32, E21, ER, h1, h2, h3, h4, h5, hE.trans (le_of_eq ?_)⟩
  ring

/-! ## BLS12-381 -/

open Ix.Cert.Crypto.KzgAgm (PairingSetting KzgSetting QDlogHard) in
/-- **The pairing-wrapped pipeline down to the IxVM consumer statements (BLS12-381), over one
run.** As `ixvm_pipeline_consumer_sound_bn254`, from `l3_run_chain_to_root_sound_bls12381`; the
child predicate and the content of the leaf heuristic are the same. The bound is

  `εQ (budget43 tA tET rc43 D) + εQ (budget32 tA tET tE43 rc32 D)` (proved from `q`-DLOG on
  the BLS12-381 setup in the AGM: the SHPLONK pairing steps 4 → 3, 3 → 2)
  `+ εT` (heuristic: the native terminal PLONK verifier with concrete SHA-256)
  `+ εI43 + εI32 + ε21 + εR + εL` (heuristic: one per in-circuit crossing, the SHPLONK IOP
  steps, stage 2 → 1, the root STARK → its children, the children → their IxVM statements)
  `+ εK + εB + εF` (heuristic: the two BLAKE3 collision events and the fold challenge). -/
theorem ixvm_pipeline_consumer_sound_bls12381 {Ω : Type} [Fintype Ω]
    {sha256 : List UInt8 → List UInt8}
    {key : Bls.AiurScsTerminalKeyBls sha256} {arg : Bls.TerminalArgumentBls Ω}
    (P : Bls.ChainParamsBLS12381) (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2)
    (g : P.bp.G1) (τOf : Ω → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)
    (hPinned : ManifestPinnedFor .bls12381 sha256 P.manifest)
    (hCfgPol : P.cfg.policyDigest =
      KzgWire.blake3HashWords (uint8ListToByteList P.manifest.policy.encode))
    (hbind : ClaimsBindingPinned P.claimsBindStmt)
    (dec4 : (Nat → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) → Bls.Data4)
    (bridges : Bls.CompilerBridgesBLS12381 key arg P anch dec4)
    (hHonest : ∀ ω, HonestAnchorsBls P.bp g (anch (arg.setting.srs ω)) (τOf ω))
    {PS : PairingSetting Ix.Cert.Compression.Bls12381.Field.BLS12381Fr} {D : ℕ}
    (Kz : KzgSetting arg.setting PS D) (hτ : ∀ ω, Kz.τOf ω = τOf ω)
    {BudQ : ℕ → (arg.setting.SRS → OracleComp arg.setting.Q arg.setting.R
      Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) → Prop}
    {εQ : ℕ → ℝ} (hQ : QDlogHard Kz BudQ εQ)
    {𝒜T : (Bls.terminalKsSpecBls key arg).Adv → Prop}
    {ℰT : (Bls.terminalKsSpecBls key arg).ExtClass}
    {εT : ℝ} (hT : Bls.PlonkBsb22KnowledgeSoundBls key arg 𝒜T ℰT εT)
    {𝒜43 : Bls.StageClass (Bls.ks43BLS12381 arg.setting P anch g τOf)}
    {ℰ43 : (Bls.ks43BLS12381 arg.setting P anch g τOf).ExtClass} {εI43 : ℝ}
    (hI43 : ShplonkIopKnowledgeSound (Bls.ks43BLS12381 arg.setting P anch g τOf)
      (Bls.view43BLS12381 arg.setting P anch g τOf hHonest) 𝒜43 ℰ43 εI43)
    {𝒜32 : Bls.StageClass (Bls.ks32BLS12381 arg.setting P anch g τOf)}
    {ℰ32 : (Bls.ks32BLS12381 arg.setting P anch g τOf).ExtClass} {εI32 : ℝ}
    (hI32 : ShplonkIopKnowledgeSound (Bls.ks32BLS12381 arg.setting P anch g τOf)
      (Bls.view32BLS12381 arg.setting P anch g τOf hHonest) 𝒜32 ℰ32 εI32)
    {𝒜21 : Bls.StageClass (Bls.ks21 arg.setting P)} {ℰ21 : (Bls.ks21 arg.setting P).ExtClass}
    {ε21 : ℝ} (h21 : Bls.Stage21KnowledgeSound arg.setting P 𝒜21 ℰ21 ε21)
    {𝒜K : Adversary arg.setting (KzgWire.ByteList × KzgWire.ByteList) → Prop} {εK : ℝ}
    (hK : KzgBlake3CollisionResistant arg.setting 𝒜K εK)
    {𝒜B : Adversary arg.setting (List UInt8 × List UInt8) → Prop} {εB : ℝ}
    (hB3 : Blake3CollisionResistant arg.setting 𝒜B εB)
    {𝒜F : Adversary arg.setting (Option FoldQuery) → Prop} {εF : ℝ}
    (hF : Bls.FoldChallengeBoundBLS12381 arg.setting P.bp P.M anch 𝒜F εF)
    (rep43 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → Bls.Data4 →
      KzgWire.G1Point → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X])
    (rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → Bls.Data3 →
      KzgWire.G1Point → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X])
    {𝒜 : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep) → Prop}
    (closure : Bls.ChainClosureToRootBLS12381 P dec4 rep43 rep32 𝒜 𝒜T ℰT 𝒜43 ℰ43 𝒜32 ℰ32 𝒜21
      ℰ21 𝒜K 𝒜B 𝒜F)
    (tA tET tE43 : ℕ) (rc43 rc32 : ReductionCost)
    (hRed43 : ∀ A' ET, 𝒜 A' → ℰT (Bls.advTerminal P A') ET →
      BudQ (budget43 tA tET rc43 D)
        (rootReduction Kz (Bls.view43BLS12381 arg.setting P anch g τOf hHonest)
          (Bls.adv43 P dec4 rep43 A' ET)).run)
    (hRed32 : ∀ A' ET E43, 𝒜 A' → ℰT (Bls.advTerminal P A') ET →
      ℰ43 (Bls.adv43 P dec4 rep43 A' ET) E43 →
      BudQ (budget32 tA tET tE43 rc32 D)
        (rootReduction Kz (Bls.view32BLS12381 arg.setting P anch g τOf hHonest)
          (Bls.adv32 P dec4 rep43 rep32 A' ET E43)).run)
    (dV dA : StarkWire.Digest32Words)
    {𝒜R : Bls.StageClass (Bls.ksRootC arg.setting P dV dA)}
    {ℰR : (Bls.ksRootC arg.setting P dV dA).ExtClass}
    {εR : ℝ} (hRC : Bls.RootChildrenKnowledgeSound arg.setting P dV dA 𝒜R ℰR εR)
    (closureR : ∀ A' ET E43 E32 E21, 𝒜 A' → ℰT (Bls.advTerminal P A') ET →
      ℰ43 (Bls.adv43 P dec4 rep43 A' ET) E43 → ℰ32 (Bls.adv32 P dec4 rep43 rep32 A' ET E43) E32 →
      ℰ21 (Bls.adv21 P dec4 rep43 rep32 A' ET E43 E32) E21 →
      𝒜R (Bls.advRoot P dec4 rep43 rep32 A' ET E43 E32 E21))
    {kA kV : Key} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    (L : IxVMLink kV sysV TV idx)
    {𝒜L : (ksLeaf arg.setting kA kV sysV TV idx (ChildAcceptedInCircuit dV dA)).Adv → Prop}
    {εL : ℝ}
    (hL : KnowledgeSoundAgainst (ksLeaf arg.setting kA kV sysV TV idx (ChildAcceptedInCircuit dV dA))
      𝒜L εL)
    (hclose : ∀ B E, 𝒜R B → ℰR B E →
      𝒜L (leafAdv (Bls.ksRootC arg.setting P dV dA) kA kV sysV TV idx
        (ChildAcceptedInCircuit dV dA) (fun _ cs => cs) B E))
    (A : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep)) (hA : 𝒜 A)
    (hAlgT : ∀ ω, arg.repValid ω ((Bls.advTerminal P A).output ω))
    (hAlg43 : ∀ ET, ℰT (Bls.advTerminal P A) ET → ∀ ω Q,
      Bls.AgmRepBls P.M g (τOf ω) Q
        (rep43 (arg.setting.srs ω) (A.output ω) (Bls.d4Of P dec4 ET (A.output ω)) Q))
    (hAlg32 : ∀ ET E43, ℰT (Bls.advTerminal P A) ET → ℰ43 (Bls.adv43 P dec4 rep43 A ET) E43 →
      ∀ ω Q, Bls.AgmRepBls P.M g (τOf ω) Q
        (rep32 (arg.setting.srs ω) (A.output ω)
          (Bls.d3Of P dec4 rep43 ET E43 (arg.setting.srs ω) (A.output ω)) Q)) :
    ∃ ET E43 E32 E21 ER, ℰT (Bls.advTerminal P A) ET ∧ ℰ43 (Bls.adv43 P dec4 rep43 A ET) E43 ∧
      ℰ32 (Bls.adv32 P dec4 rep43 rep32 A ET E43) E32 ∧
      ℰ21 (Bls.adv21 P dec4 rep43 rep32 A ET E43 E32) E21 ∧
      ℰR (Bls.advRoot P dec4 rep43 rep32 A ET E43 E32 E21) ER ∧
      prob (fun ω =>
        arg.plonkVerify ω key.vkBytes
          (Bls.terminalPublicsBls (P.pol.terminalDigest P.manifest.rootKeyPin (A.output ω).1))
          (A.output ω).2.1 ∧
        (¬ (Bls.L3RunNonRootConclusionBLS12381 P (anch (arg.setting.srs ω)) (A.output ω).1 ∧
            Bls.AcceptRoot P ((Bls.advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω).1
              ((Bls.advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω).2.1) ∨
          ¬ RootChildrenOf P.sem P.batchClaim P.claimsBindStmt dV dA (A.output ω).1
            (ER ((Bls.advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω)) ∨
          consumerFailsList kA kV idx
            (ER ((Bls.advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω)))) ≤
      (εQ (budget43 tA tET rc43 D) + εQ (budget32 tA tET tE43 rc32 D)) +
        (εT + εI43 + εI32 + ε21 + εR + εL) + (εK + εB + εF) := by
  obtain ⟨ET, E43, E32, E21, h1, h2, h3, h4, hmain⟩ :=
    Bls.l3_run_chain_to_root_sound_bls12381 P anch g τOf hPinned hCfgPol dec4 bridges hHonest Kz
      hτ hQ hT hI43 hI32 h21 hK hB3 hF rep43 rep32 closure tA tET tE43 rc43 rc32 hRed43 hRed32 A
      hA hAlgT hAlg43 hAlg32
  obtain ⟨ER, hERc, hE⟩ := pipeline_consumer_sound L (ChildAcceptedInCircuit dV dA)
    (Bls.ksRootC arg.setting P dV dA) (fun _ cs => cs)
    (fun ω x w hr => ksRootC_rel_childAccepted_bls ω x w hr)
    hRC hL hclose (Bls.advRoot P dec4 rep43 rep32 A ET E43 E32 E21)
    (closureR A ET E43 E32 E21 hA h1 h2 h3 h4) (fun _ => trivial) hmain (fun _ h => h.2)
  refine ⟨ET, E43, E32, E21, ER, h1, h2, h3, h4, hERc,
    (prob_mono fun ω h => ?_).trans (hE.trans (by linarith))⟩
  obtain ⟨hTω, hbad⟩ := h
  refine ⟨hTω, ?_⟩
  rcases hbad with hb | hb | hb
  · exact Or.inl hb
  · refine Or.inr (Or.inl fun hrel => hb ?_)
    have hc : ((Bls.advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω).1.1 =
        (A.output ω).1 := by
      erw [Bls.advRoot_output]
      rfl
    exact (congrArg (fun c => RootChildrenOf P.sem P.batchClaim P.claimsBindStmt dV dA c
      (ER ((Bls.advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω))) hc).mp
      (Bls.rootChildrenOf_of_rel hbind hrel)
  · exact Or.inr (Or.inr hb)

/-! ## Controls on the hypotheses this module adds -/

section ControlsBN254

variable {Ω : Type} [Fintype Ω] (S : Setting Ω) (P : ChainParamsBN254)
  (dV dA : StarkWire.Digest32Words) (kA kV : Key) (sysV : System Goldilocks Digest)
  (TV : FixedTrace Goldilocks) (idx : ℕ)

/-- **Trivial instance (error `1`).** With the classes of all adversaries and the class of all
root extractors, the root assumption with children and the leaf assumption hold with error `1`,
and the leaf closure holds. With `ℰR` the class of all extractors the leaf closure is the closure
over every extractor function, which together with a leaf assumption below `1` is contradictory
as soon as the circuit accepts a child list with a false statement
(`pipeline_old_leaf_closure_contradictory`); this instance is consistent only at error `1`. -/
theorem pipeline_new_assumptions_one :
    RootChildrenKnowledgeSound S P dV dA (fun _ => True) (fun _ _ => True) 1 ∧
    KnowledgeSoundAgainst (ksLeaf S kA kV sysV TV idx (ChildAcceptedInCircuit dV dA))
      (fun _ => True) 1 ∧
    (∀ (B : (ksRootC S P dV dA).Adv) (E : (ksRootC S P dV dA).Ext), True → True →
      (fun _ => True) (leafAdv (ksRootC S P dV dA) kA kV sysV TV idx
        (ChildAcceptedInCircuit dV dA) (fun _ cs => cs) B E)) :=
  ⟨ChainModels.rootChildrenKnowledgeSound_one S P dV dA _, knowledgeSoundAgainst_one _ () _,
    fun _ _ _ _ => trivial⟩

/-- **Honest instance (error `0`), with no hypothesis on which child lists the circuit
accepts.** `RecursionChain.leaf_hypotheses_honest` at the root argument `ksRootC S P dV dA`:
with root class the adversaries that have an extractor in `HonestRootExtractor` (a valid root
witness whose children all have `VmChildStatement`, on every sample point), `ℰR :=
HonestRootExtractor` and the honest leaf adversaries as leaf class, the root assumption with
children and the leaf assumption hold with error `0` and the leaf closure holds. -/
theorem pipeline_new_assumptions_honest :
    RootChildrenKnowledgeSound S P dV dA
      (fun A => ∃ E, HonestRootExtractor (ksRootC S P dV dA) kA kV sysV TV idx
        (fun _ cs => cs) A E)
      (HonestRootExtractor (ksRootC S P dV dA) kA kV sysV TV idx (fun _ cs => cs)) 0 ∧
    KnowledgeSoundAgainst (ksLeaf S kA kV sysV TV idx (ChildAcceptedInCircuit dV dA))
      (ksLeaf S kA kV sysV TV idx (ChildAcceptedInCircuit dV dA)).HonestAdversary 0 ∧
    (∀ B E, (∃ E', HonestRootExtractor (ksRootC S P dV dA) kA kV sysV TV idx
        (fun _ cs => cs) B E') →
      HonestRootExtractor (ksRootC S P dV dA) kA kV sysV TV idx (fun _ cs => cs) B E →
      (ksLeaf S kA kV sysV TV idx (ChildAcceptedInCircuit dV dA)).HonestAdversary
        (leafAdv (ksRootC S P dV dA) kA kV sysV TV idx (ChildAcceptedInCircuit dV dA)
          (fun _ cs => cs) B E)) :=
  leaf_hypotheses_honest (ksRootC S P dV dA) kA kV sysV TV idx (ChildAcceptedInCircuit dV dA)
    (fun _ cs => cs)

/-- **Refutability.** With the classes of all adversaries and an error below `1`: the leaf
assumption fails as soon as some child list passes the circuit's child check with an IxVM child
whose statement is false; the root assumption with children fails, for every extractor class,
as soon as the root verifier accepts, on every sample point, claims for which no list of byte
nodes satisfies the relation of `ksRootC`. -/
theorem not_pipeline_new_assumptions_all [Nonempty Ω] {ε : ℝ} (hε : ε < 1) :
    ((∃ cs : List ByteNode, (∀ c ∈ cs, IsVmNode kA kV c → ChildAcceptedInCircuit dV dA c) ∧
        ∃ c ∈ cs, ¬ VmChildStatement kA kV sysV TV idx c) →
      ¬ KnowledgeSoundAgainst (ksLeaf S kA kV sysV TV idx (ChildAcceptedInCircuit dV dA))
        (fun _ => True) ε) ∧
    (∀ (ℰ : (ksRootC S P dV dA).ExtClass) (A : (ksRootC S P dV dA).Adv),
      (∀ ω, AcceptRoot P (A.output ω).1 (A.output ω).2.1) →
      (∀ ω cs, ¬ (ksRootC S P dV dA).rel ω (A.output ω).1 cs) →
      ¬ RootChildrenKnowledgeSound S P dV dA (fun _ => True) ℰ ε) :=
  ⟨fun ⟨cs, hacc, hbad⟩ => not_ksLeaf_knowledgeSound_all S kA kV sysV TV idx _ cs hacc hbad hε,
    fun ℰ A hacc hnw =>
      ChainModels.not_rootChildrenKnowledgeSound_of_false_accept S P dV dA ℰ A hacc hnw hε⟩

/-- **The leaf closure over every extractor function is contradictory**
(`RecursionChain.not_leaf_closure_all_extractors` at `ksRootC`). If the leaf class contains the
leaf adversary of a root adversary `B` followed by every function `E`, the leaf assumption holds
below error `1`, and some child list passes the circuit's child check with an IxVM child whose
statement is false, the hypotheses are contradictory. -/
theorem pipeline_old_leaf_closure_contradictory [Nonempty Ω] (B : (ksRootC S P dV dA).Adv)
    {𝒜L : (ksLeaf S kA kV sysV TV idx (ChildAcceptedInCircuit dV dA)).Adv → Prop} {εL : ℝ}
    (hL : KnowledgeSoundAgainst (ksLeaf S kA kV sysV TV idx (ChildAcceptedInCircuit dV dA))
      𝒜L εL)
    (hclose : ∀ E, 𝒜L (leafAdv (ksRootC S P dV dA) kA kV sysV TV idx
      (ChildAcceptedInCircuit dV dA) (fun _ cs => cs) B E))
    (hεL : εL < 1) (cs : List ByteNode)
    (hacc : ∀ c ∈ cs, IsVmNode kA kV c → ChildAcceptedInCircuit dV dA c)
    (hbad : ∃ c ∈ cs, ¬ VmChildStatement kA kV sysV TV idx c) : False :=
  not_leaf_closure_all_extractors (ChildAcceptedInCircuit dV dA) (ksRootC S P dV dA)
    (fun _ cs => cs) B hL hclose hεL cs cs (fun _ => rfl) hacc hbad

end ControlsBN254

/-- **The bounded event is not trivially small.** If on every sample point the terminal
verifier accepts while a stage conclusion below the root fails, the event of
`ixvm_pipeline_consumer_sound_bn254` holds on every sample point for every extractor, so no
extractor achieves a bound below `1`. -/
theorem pipeline_event_not_trivial {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (T NR AR : Ω → Prop) (Rel Cons : Ω → Prop) (hT : ∀ ω, T ω) (hNR : ∀ ω, ¬ NR ω)
    {ε : ℝ} (hε : ε < 1) :
    ¬ prob (fun ω => T ω ∧ (¬ (NR ω ∧ AR ω) ∨ ¬ Rel ω ∨ Cons ω)) ≤ ε := by
  intro h
  have h1 : prob (fun ω => T ω ∧ (¬ (NR ω ∧ AR ω) ∨ ¬ Rel ω ∨ Cons ω)) = 1 :=
    prob_eq_one_of_forall fun ω => ⟨hT ω, Or.inl fun h => hNR ω h.1⟩
  linarith

/-! ## The composed hypotheses

The honest instances below fix the top class to the adversaries whose whole run is honest: the
chain's run is honest along honest extractors (`ChainModels.HonestRunBN254`), and the root
adversary built from honest extractors has an honest root extractor. These classes are nonempty
only for adversaries whose runs are honest; that real adversaries lie in sound classes with small
errors is exactly the content of the heuristic assumptions. -/

open Ix.Cert.Crypto.KzgAgm (PairingSetting KzgSetting QDlogHard) in
/-- **Consistency of every hypothesis of `ixvm_pipeline_consumer_sound_bn254` that is not a
runnable check or an open bridge.** With every adversary class `fun _ => True`, every extractor
class `fun _ _ => True` and every error `1`: `q`-DLOG for the budget predicate `fun _ _ => True`
with the budget statements `hRed43`, `hRed32` at any budgets, the chain's heuristic assumptions
and closures (`ChainModels.bn254_chain_assumptions_consistent`), and this module's root and leaf
assumptions with their closures hold. -/
theorem bn254_pipeline_hypotheses_one {Ω : Type} [Fintype Ω]
    {sha256 : List UInt8 → List UInt8} (key : AiurScsTerminalKey sha256)
    (arg : TerminalArgument Ω) (P : ChainParamsBN254)
    (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1) (τOf : Ω → BN254Fr)
    (hHonest : ∀ ω, HonestAnchors P.bp g (anch (arg.setting.srs ω)) (τOf ω))
    {PS : PairingSetting BN254Fr} {D : ℕ} (Kz : KzgSetting arg.setting PS D)
    (dec4 : (Nat → BN254Fr) → Data4)
    (rep43 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → Data4 →
      KzgWire.G1Point → BN254Fr[X])
    (rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → Data3 →
      KzgWire.G1Point → BN254Fr[X])
    (tA tET tE43 : ℕ) (rc43 rc32 : ReductionCost)
    (dV dA : StarkWire.Digest32Words) (kA kV : Key) (sysV : System Goldilocks Digest)
    (TV : FixedTrace Goldilocks) (idx : ℕ) :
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
    KzgBlake3CollisionResistant arg.setting (fun _ => True) 1 ∧
    Blake3CollisionResistant arg.setting (fun _ => True) 1 ∧
    FoldChallengeBoundBN254 arg.setting P.bp P.M anch (fun _ => True) 1 ∧
    ChainClosureToRootBN254 P dec4 rep43 rep32 (fun _ => True) (fun _ => True) (fun _ _ => True)
      (fun _ => True) (fun _ _ => True) (fun _ => True) (fun _ _ => True) (fun _ => True)
      (fun _ _ => True) (fun _ => True) (fun _ => True) (fun _ => True) ∧
    RootChildrenKnowledgeSound arg.setting P dV dA (fun _ => True) (fun _ _ => True) 1 ∧
    KnowledgeSoundAgainst (ksLeaf arg.setting kA kV sysV TV idx (ChildAcceptedInCircuit dV dA))
      (fun _ => True) 1 := by
  obtain ⟨hQ, hR43, hR32, hT, hI43, hI32, h21, _, hK, hB, hF, hC⟩ :=
    ChainModels.bn254_chain_assumptions_consistent key arg P anch g τOf hHonest Kz dec4
      rep43 rep32 tA tET tE43 rc43 rc32
  obtain ⟨hRC, hL, -⟩ := pipeline_new_assumptions_one arg.setting P dV dA kA kV sysV TV idx
  exact ⟨hQ, hR43, hR32, hT, hI43, hI32, h21, hK, hB, hF, hC.toChainClosureToRootBN254, hRC,
    hL⟩

/-- **Honest instance of the hypotheses of `ixvm_pipeline_consumer_sound_bn254` (error `0`).**
Every heuristic assumption holds with error `0` for the classes of adversaries that have an
honest extractor, with honest extractor classes (`ChainModels.bn254_chain_assumptions_honest`
for the chain, `pipeline_new_assumptions_honest` for the root and leaf steps). The chain's
closures hold for the top class of adversaries whose run is honest (`HonestRunBN254`) and whose
root adversary, for every chain of honest extractors, has an honest root extractor; the root
closure and the leaf closure hold. Nothing is assumed about which child lists the circuit
accepts. -/
theorem bn254_pipeline_hypotheses_honest {Ω : Type} [Fintype Ω]
    {sha256 : List UInt8 → List UInt8} (key : AiurScsTerminalKey sha256)
    (arg : TerminalArgument Ω) (P : ChainParamsBN254)
    (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1) (τOf : Ω → BN254Fr)
    (hHonest : ∀ ω, HonestAnchors P.bp g (anch (arg.setting.srs ω)) (τOf ω))
    (dec4 : (Nat → BN254Fr) → Data4)
    (rep43 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → Data4 →
      KzgWire.G1Point → BN254Fr[X])
    (rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → Data3 →
      KzgWire.G1Point → BN254Fr[X])
    (dV dA : StarkWire.Digest32Words) (kA kV : Key) (sysV : System Goldilocks Digest)
    (TV : FixedTrace Goldilocks) (idx : ℕ) :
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
    KzgBlake3CollisionResistant arg.setting (ChainModels.NoKzgBlake3Collision arg.setting) 0 ∧
    Blake3CollisionResistant arg.setting (ChainModels.NoBlake3Collision arg.setting) 0 ∧
    FoldChallengeBoundBN254 arg.setting P.bp P.M anch
      (ChainModels.NoFoldBadBN254 arg.setting P.bp P.M anch) 0 ∧
    ChainClosureToRootBN254 P dec4 rep43 rep32
      (fun A => ChainModels.HonestRunBN254 key arg P anch g τOf dec4 rep43 rep32 A ∧
        ∀ ET E43 E32 E21, (terminalKsSpec key arg).HonestExtractor (advTerminal P A) ET →
          (ks43BN254 arg.setting P anch g τOf).HonestExtractor (adv43 P dec4 rep43 A ET) E43 →
          (ks32BN254 arg.setting P anch g τOf).HonestExtractor
            (adv32 P dec4 rep43 rep32 A ET E43) E32 →
          (ks21 arg.setting P).HonestExtractor (adv21 P dec4 rep43 rep32 A ET E43 E32) E21 →
          ∃ ER, HonestRootExtractor (ksRootC arg.setting P dV dA) kA kV sysV TV idx
            (fun _ cs => cs) (advRoot P dec4 rep43 rep32 A ET E43 E32 E21) ER)
      (fun B => ∃ E, (terminalKsSpec key arg).HonestExtractor B E)
      (terminalKsSpec key arg).HonestExtractor
      (fun B => ∃ E, (ks43BN254 arg.setting P anch g τOf).HonestExtractor B E)
      (ks43BN254 arg.setting P anch g τOf).HonestExtractor
      (fun B => ∃ E, (ks32BN254 arg.setting P anch g τOf).HonestExtractor B E)
      (ks32BN254 arg.setting P anch g τOf).HonestExtractor
      (fun B => ∃ E, (ks21 arg.setting P).HonestExtractor B E)
      (ks21 arg.setting P).HonestExtractor
      (ChainModels.NoKzgBlake3Collision arg.setting) (ChainModels.NoBlake3Collision arg.setting)
      (ChainModels.NoFoldBadBN254 arg.setting P.bp P.M anch) ∧
    RootChildrenKnowledgeSound arg.setting P dV dA
      (fun B => ∃ E, HonestRootExtractor (ksRootC arg.setting P dV dA) kA kV sysV TV idx
        (fun _ cs => cs) B E)
      (HonestRootExtractor (ksRootC arg.setting P dV dA) kA kV sysV TV idx (fun _ cs => cs)) 0 ∧
    (∀ A ET E43 E32 E21,
      (ChainModels.HonestRunBN254 key arg P anch g τOf dec4 rep43 rep32 A ∧
        ∀ ET E43 E32 E21, (terminalKsSpec key arg).HonestExtractor (advTerminal P A) ET →
          (ks43BN254 arg.setting P anch g τOf).HonestExtractor (adv43 P dec4 rep43 A ET) E43 →
          (ks32BN254 arg.setting P anch g τOf).HonestExtractor
            (adv32 P dec4 rep43 rep32 A ET E43) E32 →
          (ks21 arg.setting P).HonestExtractor (adv21 P dec4 rep43 rep32 A ET E43 E32) E21 →
          ∃ ER, HonestRootExtractor (ksRootC arg.setting P dV dA) kA kV sysV TV idx
            (fun _ cs => cs) (advRoot P dec4 rep43 rep32 A ET E43 E32 E21) ER) →
      (terminalKsSpec key arg).HonestExtractor (advTerminal P A) ET →
      (ks43BN254 arg.setting P anch g τOf).HonestExtractor (adv43 P dec4 rep43 A ET) E43 →
      (ks32BN254 arg.setting P anch g τOf).HonestExtractor (adv32 P dec4 rep43 rep32 A ET E43) E32 →
      (ks21 arg.setting P).HonestExtractor (adv21 P dec4 rep43 rep32 A ET E43 E32) E21 →
      ∃ ER, HonestRootExtractor (ksRootC arg.setting P dV dA) kA kV sysV TV idx
        (fun _ cs => cs) (advRoot P dec4 rep43 rep32 A ET E43 E32 E21) ER) ∧
    KnowledgeSoundAgainst (ksLeaf arg.setting kA kV sysV TV idx (ChildAcceptedInCircuit dV dA))
      (ksLeaf arg.setting kA kV sysV TV idx (ChildAcceptedInCircuit dV dA)).HonestAdversary 0 ∧
    (∀ B E, (∃ E', HonestRootExtractor (ksRootC arg.setting P dV dA) kA kV sysV TV idx
        (fun _ cs => cs) B E') →
      HonestRootExtractor (ksRootC arg.setting P dV dA) kA kV sysV TV idx (fun _ cs => cs) B E →
      (ksLeaf arg.setting kA kV sysV TV idx (ChildAcceptedInCircuit dV dA)).HonestAdversary
        (leafAdv (ksRootC arg.setting P dV dA) kA kV sysV TV idx (ChildAcceptedInCircuit dV dA)
          (fun _ cs => cs) B E)) := by
  obtain ⟨hT, hI43, hI32, h21, _, hK, hB, hF, hC⟩ :=
    ChainModels.bn254_chain_assumptions_honest key arg P anch g τOf hHonest dec4 rep43 rep32
  obtain ⟨hRC, hL, hLc⟩ := pipeline_new_assumptions_honest arg.setting P dV dA kA kV sysV TV idx
  exact ⟨hT, hI43, hI32, h21, hK, hB, hF,
    { terminal := fun A h => hC.terminal A h.1
      stage43 := fun A ET h => hC.stage43 A ET h.1
      stage32 := fun A ET E43 h => hC.stage32 A ET E43 h.1
      stage21 := fun A ET E43 E32 h => hC.stage21 A ET E43 E32 h.1
      kzgCollision := fun A ET E43 h => hC.kzgCollision A ET E43 h.1
      blake3Collision := fun A ET E43 E32 E21 h => hC.blake3Collision A ET E43 E32 E21 h.1
      fold := fun A ET h => hC.fold A ET h.1 },
    hRC, fun _ ET E43 E32 E21 h => h.2 ET E43 E32 E21, hL, hLc⟩

open Ix.Cert.Crypto.KzgAgm (PairingSetting KzgSetting QDlogHard) in
/-- **Consistency of the hypotheses of `ixvm_pipeline_consumer_sound_bls12381`** with every
adversary class `fun _ => True`, every extractor class `fun _ _ => True` and every error `1`,
`q`-DLOG for the budget predicate `fun _ _ => True` and the budget statements `hRed43`,
`hRed32` at any budgets, as `bn254_pipeline_hypotheses_one`. -/
theorem bls12381_pipeline_hypotheses_one {Ω : Type} [Fintype Ω]
    {sha256 : List UInt8 → List UInt8} (key : Bls.AiurScsTerminalKeyBls sha256)
    (arg : Bls.TerminalArgumentBls Ω) (P : Bls.ChainParamsBLS12381)
    (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1)
    (τOf : Ω → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)
    (hHonest : ∀ ω, HonestAnchorsBls P.bp g (anch (arg.setting.srs ω)) (τOf ω))
    {PS : PairingSetting Ix.Cert.Compression.Bls12381.Field.BLS12381Fr} {D : ℕ}
    (Kz : KzgSetting arg.setting PS D)
    (dec4 : (Nat → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) → Bls.Data4)
    (rep43 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → Bls.Data4 →
      KzgWire.G1Point → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X])
    (rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → Bls.Data3 →
      KzgWire.G1Point → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X])
    (tA tET tE43 : ℕ) (rc43 rc32 : ReductionCost)
    (dV dA : StarkWire.Digest32Words) (kA kV : Key) (sysV : System Goldilocks Digest)
    (TV : FixedTrace Goldilocks) (idx : ℕ) :
    QDlogHard Kz (fun _ _ => True) (fun _ => 1) ∧
    (∀ (A' : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep)) ET,
      (fun _ => True) A' → (fun _ _ => True) (Bls.advTerminal P A') ET →
      (fun _ _ => True) (budget43 tA tET rc43 D)
        (rootReduction Kz (Bls.view43BLS12381 arg.setting P anch g τOf hHonest)
          (Bls.adv43 P dec4 rep43 A' ET)).run) ∧
    (∀ (A' : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep)) ET E43,
      (fun _ => True) A' → (fun _ _ => True) (Bls.advTerminal P A') ET →
      (fun _ _ => True) (Bls.adv43 P dec4 rep43 A' ET) E43 →
      (fun _ _ => True) (budget32 tA tET tE43 rc32 D)
        (rootReduction Kz (Bls.view32BLS12381 arg.setting P anch g τOf hHonest)
          (Bls.adv32 P dec4 rep43 rep32 A' ET E43)).run) ∧
    Bls.PlonkBsb22KnowledgeSoundBls key arg (fun _ => True) (fun _ _ => True) 1 ∧
    ShplonkIopKnowledgeSound (Bls.ks43BLS12381 arg.setting P anch g τOf)
      (Bls.view43BLS12381 arg.setting P anch g τOf hHonest) (fun _ => True)
      (fun _ _ => True) 1 ∧
    ShplonkIopKnowledgeSound (Bls.ks32BLS12381 arg.setting P anch g τOf)
      (Bls.view32BLS12381 arg.setting P anch g τOf hHonest) (fun _ => True)
      (fun _ _ => True) 1 ∧
    Bls.Stage21KnowledgeSound arg.setting P (fun _ => True) (fun _ _ => True) 1 ∧
    KzgBlake3CollisionResistant arg.setting (fun _ => True) 1 ∧
    Blake3CollisionResistant arg.setting (fun _ => True) 1 ∧
    Bls.FoldChallengeBoundBLS12381 arg.setting P.bp P.M anch (fun _ => True) 1 ∧
    Bls.ChainClosureToRootBLS12381 P dec4 rep43 rep32 (fun _ => True) (fun _ => True)
      (fun _ _ => True) (fun _ => True) (fun _ _ => True) (fun _ => True) (fun _ _ => True)
      (fun _ => True) (fun _ _ => True) (fun _ => True) (fun _ => True) (fun _ => True) ∧
    Bls.RootChildrenKnowledgeSound arg.setting P dV dA (fun _ => True) (fun _ _ => True) 1 ∧
    KnowledgeSoundAgainst (ksLeaf arg.setting kA kV sysV TV idx (ChildAcceptedInCircuit dV dA))
      (fun _ => True) 1 := by
  obtain ⟨hQ, hR43, hR32, hT, hI43, hI32, h21, _, hK, hB, hF, hC⟩ :=
    ChainModels.bls12381_chain_assumptions_consistent key arg P anch g τOf hHonest Kz dec4
      rep43 rep32 tA tET tE43 rc43 rc32
  exact ⟨hQ, hR43, hR32, hT, hI43, hI32, h21, hK, hB, hF, hC.toChainClosureToRootBLS12381,
    ChainModels.rootChildrenKnowledgeSoundBls_one arg.setting P dV dA _,
    knowledgeSoundAgainst_one _ () _⟩

/-- **Honest instance of the hypotheses of `ixvm_pipeline_consumer_sound_bls12381`**, as
`bn254_pipeline_hypotheses_honest`. -/
theorem bls12381_pipeline_hypotheses_honest {Ω : Type} [Fintype Ω]
    {sha256 : List UInt8 → List UInt8} (key : Bls.AiurScsTerminalKeyBls sha256)
    (arg : Bls.TerminalArgumentBls Ω) (P : Bls.ChainParamsBLS12381)
    (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1)
    (τOf : Ω → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)
    (hHonest : ∀ ω, HonestAnchorsBls P.bp g (anch (arg.setting.srs ω)) (τOf ω))
    (dec4 : (Nat → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr) → Bls.Data4)
    (rep43 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → Bls.Data4 →
      KzgWire.G1Point → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X])
    (rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → Bls.Data3 →
      KzgWire.G1Point → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X])
    (dV dA : StarkWire.Digest32Words) (kA kV : Key) (sysV : System Goldilocks Digest)
    (TV : FixedTrace Goldilocks) (idx : ℕ) :
    Bls.PlonkBsb22KnowledgeSoundBls key arg
      (fun A => ∃ E, (Bls.terminalKsSpecBls key arg).HonestExtractor A E)
      (Bls.terminalKsSpecBls key arg).HonestExtractor 0 ∧
    ShplonkIopKnowledgeSound (Bls.ks43BLS12381 arg.setting P anch g τOf)
      (Bls.view43BLS12381 arg.setting P anch g τOf hHonest)
      (fun A => ∃ E, (Bls.ks43BLS12381 arg.setting P anch g τOf).HonestExtractor A E)
      (Bls.ks43BLS12381 arg.setting P anch g τOf).HonestExtractor 0 ∧
    ShplonkIopKnowledgeSound (Bls.ks32BLS12381 arg.setting P anch g τOf)
      (Bls.view32BLS12381 arg.setting P anch g τOf hHonest)
      (fun A => ∃ E, (Bls.ks32BLS12381 arg.setting P anch g τOf).HonestExtractor A E)
      (Bls.ks32BLS12381 arg.setting P anch g τOf).HonestExtractor 0 ∧
    Bls.Stage21KnowledgeSound arg.setting P
      (fun A => ∃ E, (Bls.ks21 arg.setting P).HonestExtractor A E)
      (Bls.ks21 arg.setting P).HonestExtractor 0 ∧
    KzgBlake3CollisionResistant arg.setting (ChainModels.NoKzgBlake3Collision arg.setting) 0 ∧
    Blake3CollisionResistant arg.setting (ChainModels.NoBlake3Collision arg.setting) 0 ∧
    Bls.FoldChallengeBoundBLS12381 arg.setting P.bp P.M anch
      (ChainModels.NoFoldBadBLS12381 arg.setting P.bp P.M anch) 0 ∧
    Bls.ChainClosureToRootBLS12381 P dec4 rep43 rep32
      (fun A => ChainModels.HonestRunBLS12381 key arg P anch g τOf dec4 rep43 rep32 A ∧
        ∀ ET E43 E32 E21, (Bls.terminalKsSpecBls key arg).HonestExtractor (Bls.advTerminal P A) ET →
          (Bls.ks43BLS12381 arg.setting P anch g τOf).HonestExtractor
            (Bls.adv43 P dec4 rep43 A ET) E43 →
          (Bls.ks32BLS12381 arg.setting P anch g τOf).HonestExtractor
            (Bls.adv32 P dec4 rep43 rep32 A ET E43) E32 →
          (Bls.ks21 arg.setting P).HonestExtractor (Bls.adv21 P dec4 rep43 rep32 A ET E43 E32) E21 →
          ∃ ER, HonestRootExtractor (Bls.ksRootC arg.setting P dV dA) kA kV sysV TV idx
            (fun _ cs => cs) (Bls.advRoot P dec4 rep43 rep32 A ET E43 E32 E21) ER)
      (fun B => ∃ E, (Bls.terminalKsSpecBls key arg).HonestExtractor B E)
      (Bls.terminalKsSpecBls key arg).HonestExtractor
      (fun B => ∃ E, (Bls.ks43BLS12381 arg.setting P anch g τOf).HonestExtractor B E)
      (Bls.ks43BLS12381 arg.setting P anch g τOf).HonestExtractor
      (fun B => ∃ E, (Bls.ks32BLS12381 arg.setting P anch g τOf).HonestExtractor B E)
      (Bls.ks32BLS12381 arg.setting P anch g τOf).HonestExtractor
      (fun B => ∃ E, (Bls.ks21 arg.setting P).HonestExtractor B E)
      (Bls.ks21 arg.setting P).HonestExtractor
      (ChainModels.NoKzgBlake3Collision arg.setting) (ChainModels.NoBlake3Collision arg.setting)
      (ChainModels.NoFoldBadBLS12381 arg.setting P.bp P.M anch) ∧
    Bls.RootChildrenKnowledgeSound arg.setting P dV dA
      (fun B => ∃ E, HonestRootExtractor (Bls.ksRootC arg.setting P dV dA) kA kV sysV TV idx
        (fun _ cs => cs) B E)
      (HonestRootExtractor (Bls.ksRootC arg.setting P dV dA) kA kV sysV TV idx
        (fun _ cs => cs)) 0 ∧
    (∀ A ET E43 E32 E21,
      (ChainModels.HonestRunBLS12381 key arg P anch g τOf dec4 rep43 rep32 A ∧
        ∀ ET E43 E32 E21, (Bls.terminalKsSpecBls key arg).HonestExtractor (Bls.advTerminal P A) ET →
          (Bls.ks43BLS12381 arg.setting P anch g τOf).HonestExtractor
            (Bls.adv43 P dec4 rep43 A ET) E43 →
          (Bls.ks32BLS12381 arg.setting P anch g τOf).HonestExtractor
            (Bls.adv32 P dec4 rep43 rep32 A ET E43) E32 →
          (Bls.ks21 arg.setting P).HonestExtractor (Bls.adv21 P dec4 rep43 rep32 A ET E43 E32) E21 →
          ∃ ER, HonestRootExtractor (Bls.ksRootC arg.setting P dV dA) kA kV sysV TV idx
            (fun _ cs => cs) (Bls.advRoot P dec4 rep43 rep32 A ET E43 E32 E21) ER) →
      (Bls.terminalKsSpecBls key arg).HonestExtractor (Bls.advTerminal P A) ET →
      (Bls.ks43BLS12381 arg.setting P anch g τOf).HonestExtractor (Bls.adv43 P dec4 rep43 A ET) E43 →
      (Bls.ks32BLS12381 arg.setting P anch g τOf).HonestExtractor
        (Bls.adv32 P dec4 rep43 rep32 A ET E43) E32 →
      (Bls.ks21 arg.setting P).HonestExtractor (Bls.adv21 P dec4 rep43 rep32 A ET E43 E32) E21 →
      ∃ ER, HonestRootExtractor (Bls.ksRootC arg.setting P dV dA) kA kV sysV TV idx
        (fun _ cs => cs) (Bls.advRoot P dec4 rep43 rep32 A ET E43 E32 E21) ER) ∧
    KnowledgeSoundAgainst (ksLeaf arg.setting kA kV sysV TV idx (ChildAcceptedInCircuit dV dA))
      (ksLeaf arg.setting kA kV sysV TV idx (ChildAcceptedInCircuit dV dA)).HonestAdversary 0 ∧
    (∀ B E, (∃ E', HonestRootExtractor (Bls.ksRootC arg.setting P dV dA) kA kV sysV TV idx
        (fun _ cs => cs) B E') →
      HonestRootExtractor (Bls.ksRootC arg.setting P dV dA) kA kV sysV TV idx
        (fun _ cs => cs) B E →
      (ksLeaf arg.setting kA kV sysV TV idx (ChildAcceptedInCircuit dV dA)).HonestAdversary
        (leafAdv (Bls.ksRootC arg.setting P dV dA) kA kV sysV TV idx
          (ChildAcceptedInCircuit dV dA) (fun _ cs => cs) B E)) := by
  obtain ⟨hT, h43, h32, h21, _, hK, hB, hF, hC⟩ :=
    ChainModels.bls12381_chain_assumptions_honest key arg P anch g τOf hHonest dec4 rep43 rep32
  obtain ⟨hRC, hL, hLc⟩ := leaf_hypotheses_honest (Bls.ksRootC arg.setting P dV dA) kA kV sysV
    TV idx (ChildAcceptedInCircuit dV dA) (fun _ cs => cs)
  exact ⟨hT, h43, h32, h21, hK, hB, hF,
    { terminal := fun A h => hC.terminal A h.1
      stage43 := fun A ET h => hC.stage43 A ET h.1
      stage32 := fun A ET E43 h => hC.stage32 A ET E43 h.1
      stage21 := fun A ET E43 E32 h => hC.stage21 A ET E43 E32 h.1
      kzgCollision := fun A ET E43 h => hC.kzgCollision A ET E43 h.1
      blake3Collision := fun A ET E43 E32 E21 h => hC.blake3Collision A ET E43 E32 E21 h.1
      fold := fun A ET h => hC.fold A ET h.1 },
    hRC, fun _ ET E43 E32 E21 h => h.2 ET E43 E32 E21, hL, hLc⟩

end

end IxCCAiur.Compression.PipelineConsumer
