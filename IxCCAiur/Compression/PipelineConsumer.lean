import IxCCAiur.Compression.ChainModels
import Ix.Cert.Aggr.RecursionChain

/-! # The compression pipeline down to the IxVM consumer statements

The pairing-wrapped deployment verifies one proof natively: the terminal PLONK proof
(`ix verify`, `l3_verifier.rs`, `IxL3PlonkVerifier.sol`). Every other verification, the
aggregation root STARK included, runs inside a circuit that evaluates a concrete hash. This
module composes the chain of those crossings with the last one, from the aggregation root to its
IxVM children, and states one bound per curve:

`Pr[terminal accepts ∧ (a stage conclusion fails ∨ the root relation fails ∨
    some IxVM child the root extractor returns fails its consumer statement)]
  ≤ (proved q-DLOG terms) + (one heuristic error per crossing)`.

* `childOkVm kA kV c`: the in-circuit verdict that the root's relation requires of each child
  (`IsVmNode kA kV c → VmChildAccepted kV c`).
* `ixvm_pipeline_consumer_sound_bn254`, `_bits`, `ixvm_pipeline_consumer_sound_bls12381`: the
  instance of `Ix.Cert.Aggr.RecursionChain.pipeline_consumer_sound` with the terminal bound
  `l3_run_chain_to_root_sound_*`, the root argument `ksRootC … ByteNode … (childOkVm kA kV)`
  (children `fun _ cs => cs`), the root assumption `RootChildrenKnowledgeSound` and the leaf
  assumption `KnowledgeSoundAgainst (ksLeaf …)`. The root error is counted once: both the chain's
  conclusion and the root argument use the verifier `AcceptRoot`.
* Controls on the hypotheses this module adds (the root assumption with children, the leaf
  assumption, and the closures `closureR` and `hclose`): `pipeline_new_assumptions_one` (all
  hold with error `1` for the classes of all adversaries), `pipeline_new_assumptions_honest`
  (error `0` for the honest classes, the closures holding when the in-circuit verifier accepts
  no false IxVM child), `not_pipeline_new_assumptions_all` (each fails below error `1` for all
  adversaries as soon as a false child is accepted) and `pipeline_event_not_trivial` (the bound
  fails below `1` for an adversary whose terminal is always accepted with a failing stage
  conclusion). With the chain's own controls (`ChainModels.bn254_chain_assumptions_consistent`,
  `_honest`) they are combined in `bn254_pipeline_hypotheses_one` and
  `bn254_pipeline_hypotheses_honest` (BLS12-381 likewise).
-/

set_option autoImplicit false

namespace IxCCAiur.Compression.PipelineConsumer

noncomputable section

open Ix.Cert.Aggr.Recursion (ByteNode)
open Ix.Cert.Aggr.RecursionIx (IsVmNode)
open Ix.Cert.Aggr.RecursionPcdIx (VmChildHolds)
open Ix.Cert.Aggr.RecursionChain (VmChildAccepted ksLeaf consumerFailsList leafAdv
  pipeline_consumer_sound ksLeaf_knowledgeSound_honest not_ksLeaf_knowledgeSound_all)
open Ix.Cert.IxVMBridge (IxVMLink)
open Ix.Cert.Aggr.RecursionConsumer (vm_key_facts)
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open CertiFri.P3 CertiFri.P3.Wire CertiFri.P3.ByteLinkPinnedFixed
open CertiFri.Stark (System)
open CertiFri.Exec.Stark (FixedTrace)
open Ix.Cert.Compression.Foreign (BN254Fr)
open Ix.Cert.AiurCompression
open Ix.Cert.MultiStark (K)
open Ix.Cert.Aggr (AcceptedAggrTree)
open IxCCAiur.Compression.KzgPairingSpec
open IxCCAiur.Compression.ShplonkAgm (AgmRep HonestAnchors)
open IxCCAiur.Compression.ShplonkStageKs
open IxCCAiur.Compression.RunChain
open Ix.Cert.Crypto
open Polynomial

/-- The in-circuit verdict the root relation requires of each child: an IxVM child is accepted
by the pinned byte-level verifier with the concrete keyed hash and passes Ix's batch policy. -/
def childOkVm (kA kV : Key) (c : ByteNode) : Prop :=
  IsVmNode kA kV c → VmChildAccepted kV c

/-! ## BN254 -/

open Ix.Cert.Crypto.KzgAgm (PairingSetting KzgSetting QDlogHard) in
/-- **The pairing-wrapped pipeline down to the IxVM consumer statements (BN254), over one run.**

The natively verified layer is the terminal PLONK proof only. For an adversary `A` of the class
`𝒜` that outputs root claims, a terminal proof and its representations, there is an extractor
`E` for the root step such that the probability that the native terminal verifier accepts the
statement digest of the claims while

* a stage conclusion below the root fails, or the root verifier rejects the root proof of the
  run (`L3RunNonRootConclusionBN254 ∧ AcceptRoot`), or
* the children `E` returns are not the children (`childrenOf t`) of an accepted `ix_aggr` tree
  whose root statement the claims bind, each accepted in-circuit, or
* some IxVM child `E` returns carries the claim of `verify_claim(d)` with `¬ ConsumerHolds d`,
  or two of them fail `Consumer2` (`consumerFailsList`)

is at most

  `εQ tQ43 + εQ tQ32` (proved from `q`-DLOG in the AGM: the SHPLONK pairing steps 4 → 3, 3 → 2)
  `+ εT` (heuristic: the native terminal PLONK verifier with concrete SHA-256)
  `+ εI43 + εI32 + ε21 + εR + εL` (heuristic: one per in-circuit crossing, the SHPLONK IOP
  steps, stage 2 → 1, the root STARK → its children, the children → their IxVM statements)
  `+ εK + εB + εF` (heuristic: the two BLAKE3 collision events of the run and its fold
  challenge).

No term is CertiFRI's random-oracle bound: the root STARK is verified inside a circuit. -/
theorem ixvm_pipeline_consumer_sound_bn254 {Ω : Type} [Fintype Ω]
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
    (tQ43 tQ32 : ℕ)
    (hRed43 : ∀ A, 𝒜 A → BudQ tQ43
      (rootReduction Kz (view43BN254 arg.setting P anch g τOf hHonest) (adv43 P anch rep43 A)).run)
    (hRed32 : ∀ A, 𝒜 A → BudQ tQ32
      (rootReduction Kz (view32BN254 arg.setting P anch g τOf hHonest) (adv32 P anch rep32 A)).run)
    {kA kV : Key} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    {vkV : ByteArray} (L : IxVMLink kV sysV TV idx) (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (childrenOf : ∀ {rootStmt : _root_.Aggr.AggrNodeStmt Address Address
        Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
        Ix.DynamicLink.LinkedCircuitEntry},
      AcceptedAggrTree P.sem P.batchClaim rootStmt → List ByteNode)
    {𝒜R : Adversary arg.setting ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop}
    {εR : ℝ}
    (hRC : RootChildrenKnowledgeSound arg.setting P ByteNode @childrenOf (childOkVm kA kV) 𝒜R εR)
    {𝒜L : (ksLeaf arg.setting kA kV sysV TV).Adv → Prop} {εL : ℝ}
    (hL : KnowledgeSoundAgainst (ksLeaf arg.setting kA kV sysV TV) 𝒜L εL)
    (closureR : ∀ A, 𝒜 A → 𝒜R (advRoot P A))
    (A : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep)) (hA : 𝒜 A)
    (hclose : ∀ E, 𝒜L (leafAdv (ksRootC arg.setting P ByteNode @childrenOf (childOkVm kA kV))
      kA kV sysV TV (fun _ cs => cs) (advRoot P A) E))
    (hAlgT : ∀ ω, arg.repValid ω ((advTerminal P A).output ω))
    (hAlg43 : ∀ ω Q, AgmRep P.M g (τOf ω) Q (rep43 (arg.setting.srs ω) (A.output ω) Q))
    (hAlg32 : ∀ ω Q, AgmRep P.M g (τOf ω) Q (rep32 (arg.setting.srs ω) (A.output ω) Q)) :
    ∃ E : (List UInt8 × List UInt8) × List UInt8 × Unit → List ByteNode,
      prob (fun ω =>
        arg.plonkVerify ω key.vkBytes
          (terminalPublics (P.pol.terminalDigest P.manifest.rootKeyPin (A.output ω).1))
          (A.output ω).2.1 ∧
        (¬ (L3RunNonRootConclusionBN254 P (anch (arg.setting.srs ω)) (A.output ω).1 ∧
            AcceptRoot P ((advRoot P A).output ω).1 ((advRoot P A).output ω).2.1) ∨
          ¬ (∃ (rootStmt : _root_.Aggr.AggrNodeStmt Address Address
                Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
                Ix.DynamicLink.LinkedCircuitEntry)
              (t : AcceptedAggrTree P.sem P.batchClaim rootStmt),
              P.claimsBindStmt ((advRoot P A).output ω).1.1 rootStmt ∧
              E ((advRoot P A).output ω) = childrenOf t ∧
              ∀ c ∈ E ((advRoot P A).output ω), childOkVm kA kV c) ∨
          consumerFailsList kA kV idx (E ((advRoot P A).output ω)))) ≤
      (εQ tQ43 + εQ tQ32) + (εT + εI43 + εI32 + ε21 + εR + εL) + (εK + εB + εF) := by
  have hmain := l3_run_chain_to_root_sound_bn254 P anch g τOf hPinned hCfgPol bridges hHonest Kz
    hτ hQ hT hI43 hI32 h21 hK hB3 hF rep43 rep32 closure tQ43 tQ32 hRed43 hRed32 A hA hAlgT hAlg43
    hAlg32
  obtain ⟨hrootV, hdecK, hfixed⟩ := vm_key_facts hdecV hchkV hsV
  obtain ⟨E, hE⟩ := pipeline_consumer_sound L hsV hrootV hdecK hfixed
    (ksRootC arg.setting P ByteNode @childrenOf (childOkVm kA kV)) (fun _ cs => cs)
    (fun _ _ _ hr => by
      obtain ⟨_, _, _, hcs, hok⟩ := hr
      exact fun c hc => hok c (hcs ▸ hc))
    hRC hL (advRoot P A) (closureR A hA) (fun _ => trivial) hclose hmain (fun _ h => h.2)
  exact ⟨E, hE.trans (by linarith)⟩

open Ix.Cert.Crypto.KzgAgm (PairingSetting KzgSetting QDlogHard) in
/-- **The BN254 pipeline bound with the proved level made explicit.** As
`ixvm_pipeline_consumer_sound_bn254` with `q`-DLOG for the BN254 setup at error
`t ↦ t / 2^100` (a cryptanalytic estimate for the setup, not a theorem): the bound is

  `(tQ43 + tQ32) / 2^100 + (εT + εI43 + εI32 + ε21 + εR + εL) + (εK + εB + εF)`. -/
theorem ixvm_pipeline_consumer_sound_bn254_bits {Ω : Type} [Fintype Ω]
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
    (hQ : QDlogHard Kz BudQ fun t => (t : ℝ) / 2 ^ 100)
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
    (tQ43 tQ32 : ℕ)
    (hRed43 : ∀ A, 𝒜 A → BudQ tQ43
      (rootReduction Kz (view43BN254 arg.setting P anch g τOf hHonest) (adv43 P anch rep43 A)).run)
    (hRed32 : ∀ A, 𝒜 A → BudQ tQ32
      (rootReduction Kz (view32BN254 arg.setting P anch g τOf hHonest) (adv32 P anch rep32 A)).run)
    {kA kV : Key} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    {vkV : ByteArray} (L : IxVMLink kV sysV TV idx) (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (childrenOf : ∀ {rootStmt : _root_.Aggr.AggrNodeStmt Address Address
        Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
        Ix.DynamicLink.LinkedCircuitEntry},
      AcceptedAggrTree P.sem P.batchClaim rootStmt → List ByteNode)
    {𝒜R : Adversary arg.setting ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop}
    {εR : ℝ}
    (hRC : RootChildrenKnowledgeSound arg.setting P ByteNode @childrenOf (childOkVm kA kV) 𝒜R εR)
    {𝒜L : (ksLeaf arg.setting kA kV sysV TV).Adv → Prop} {εL : ℝ}
    (hL : KnowledgeSoundAgainst (ksLeaf arg.setting kA kV sysV TV) 𝒜L εL)
    (closureR : ∀ A, 𝒜 A → 𝒜R (advRoot P A))
    (A : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep)) (hA : 𝒜 A)
    (hclose : ∀ E, 𝒜L (leafAdv (ksRootC arg.setting P ByteNode @childrenOf (childOkVm kA kV))
      kA kV sysV TV (fun _ cs => cs) (advRoot P A) E))
    (hAlgT : ∀ ω, arg.repValid ω ((advTerminal P A).output ω))
    (hAlg43 : ∀ ω Q, AgmRep P.M g (τOf ω) Q (rep43 (arg.setting.srs ω) (A.output ω) Q))
    (hAlg32 : ∀ ω Q, AgmRep P.M g (τOf ω) Q (rep32 (arg.setting.srs ω) (A.output ω) Q)) :
    ∃ E : (List UInt8 × List UInt8) × List UInt8 × Unit → List ByteNode,
      prob (fun ω =>
        arg.plonkVerify ω key.vkBytes
          (terminalPublics (P.pol.terminalDigest P.manifest.rootKeyPin (A.output ω).1))
          (A.output ω).2.1 ∧
        (¬ (L3RunNonRootConclusionBN254 P (anch (arg.setting.srs ω)) (A.output ω).1 ∧
            AcceptRoot P ((advRoot P A).output ω).1 ((advRoot P A).output ω).2.1) ∨
          ¬ (∃ (rootStmt : _root_.Aggr.AggrNodeStmt Address Address
                Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
                Ix.DynamicLink.LinkedCircuitEntry)
              (t : AcceptedAggrTree P.sem P.batchClaim rootStmt),
              P.claimsBindStmt ((advRoot P A).output ω).1.1 rootStmt ∧
              E ((advRoot P A).output ω) = childrenOf t ∧
              ∀ c ∈ E ((advRoot P A).output ω), childOkVm kA kV c) ∨
          consumerFailsList kA kV idx (E ((advRoot P A).output ω)))) ≤
      ((tQ43 : ℝ) + tQ32) / 2 ^ 100 + (εT + εI43 + εI32 + ε21 + εR + εL) + (εK + εB + εF) := by
  obtain ⟨E, hE⟩ := ixvm_pipeline_consumer_sound_bn254 P anch g τOf hPinned hCfgPol bridges
    hHonest Kz hτ hQ hT hI43 hI32 h21 hK hB3 hF rep43 rep32 closure tQ43 tQ32 hRed43 hRed32 L hdecV
    hchkV hsV @childrenOf hRC hL closureR A hA hclose hAlgT hAlg43 hAlg32
  refine ⟨E, hE.trans (le_of_eq ?_)⟩
  ring

/-! ## BLS12-381 -/

/-- **The pairing-wrapped pipeline down to the IxVM consumer statements (BLS12-381), over one
run.** As `ixvm_pipeline_consumer_sound_bn254`, from `l3_run_chain_to_root_sound_bls12381`. The
bound is

  `εT` (heuristic: the native terminal PLONK verifier with concrete SHA-256)
  `+ ε43 + ε32 + ε21 + εR + εL` (heuristic: one per in-circuit crossing; for BLS12-381 the
  packed-SHPLONK stage reduction to `q`-DLOG is not formalised, so the stage errors `ε43`,
  `ε32` are heuristic in full)
  `+ εK + εB + εF` (heuristic: the two BLAKE3 collision events and the fold challenge).

No term of this bound is proved. -/
theorem ixvm_pipeline_consumer_sound_bls12381 {Ω : Type} [Fintype Ω]
    {sha256 : List UInt8 → List UInt8}
    {key : Bls.AiurScsTerminalKeyBls sha256} {arg : Bls.TerminalArgumentBls Ω}
    (P : Bls.ChainParamsBLS12381) (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2)
    (g : P.bp.G1) (τOf : Ω → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)
    (hPinned : ManifestPinned sha256 P.manifest)
    (hCfgPol : P.cfg.policyDigest =
      KzgWire.blake3HashWords (uint8ListToByteList P.manifest.policy.encode))
    (bridges : Bls.CompilerBridgesBLS12381 key arg P anch)
    {𝒜T : Adversary arg.setting (Vector UInt8 32 × List UInt8 × arg.Rep) → Prop} {εT : ℝ}
    (hT : Bls.PlonkBsb22KnowledgeSoundBls key arg 𝒜T εT)
    {𝒜43 : Adversary arg.setting (Bls.Stmt43 × List UInt8 × (KzgWire.G1Point →
      Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X])) → Prop}
    {ε43 : ℝ} (h43 : Bls.Stage43KnowledgeSoundBLS12381 arg.setting P anch g τOf 𝒜43 ε43)
    {𝒜32 : Adversary arg.setting (Bls.Stmt32 × List UInt8 × (KzgWire.G1Point →
      Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X])) → Prop}
    {ε32 : ℝ} (h32 : Bls.Stage32KnowledgeSoundBLS12381 arg.setting P anch g τOf 𝒜32 ε32)
    {𝒜21 : Adversary arg.setting ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop}
    {ε21 : ℝ} (h21 : Bls.Stage21KnowledgeSound arg.setting P 𝒜21 ε21)
    {𝒜K : Adversary arg.setting (KzgWire.ByteList × KzgWire.ByteList) → Prop} {εK : ℝ}
    (hK : KzgBlake3CollisionResistant arg.setting 𝒜K εK)
    {𝒜B : Adversary arg.setting (List UInt8 × List UInt8) → Prop} {εB : ℝ}
    (hB3 : Blake3CollisionResistant arg.setting 𝒜B εB)
    {𝒜F : Adversary arg.setting (Option FoldQuery) → Prop} {εF : ℝ}
    (hF : Bls.FoldChallengeBoundBLS12381 arg.setting P.bp P.M anch 𝒜F εF)
    (rep43 rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep →
      KzgWire.G1Point → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X])
    {𝒜 : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep) → Prop}
    (closure : Bls.ChainClosureToRootBLS12381 P anch rep43 rep32 𝒜 𝒜T 𝒜43 𝒜32 𝒜21 𝒜K 𝒜B 𝒜F)
    {kA kV : Key} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    {vkV : ByteArray} (L : IxVMLink kV sysV TV idx) (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (childrenOf : ∀ {rootStmt : _root_.Aggr.AggrNodeStmt Address Address
        Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
        Ix.DynamicLink.LinkedCircuitEntry},
      AcceptedAggrTree P.sem P.batchClaim rootStmt → List ByteNode)
    {𝒜R : Adversary arg.setting ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop}
    {εR : ℝ}
    (hRC : Bls.RootChildrenKnowledgeSound arg.setting P ByteNode @childrenOf (childOkVm kA kV)
      𝒜R εR)
    {𝒜L : (ksLeaf arg.setting kA kV sysV TV).Adv → Prop} {εL : ℝ}
    (hL : KnowledgeSoundAgainst (ksLeaf arg.setting kA kV sysV TV) 𝒜L εL)
    (closureR : ∀ A, 𝒜 A → 𝒜R (Bls.advRoot P A))
    (A : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep)) (hA : 𝒜 A)
    (hclose : ∀ E, 𝒜L (leafAdv (Bls.ksRootC arg.setting P ByteNode @childrenOf (childOkVm kA kV))
      kA kV sysV TV (fun _ cs => cs) (Bls.advRoot P A) E))
    (hAlgT : ∀ ω, arg.repValid ω ((Bls.advTerminal P A).output ω))
    (hAlg43 : ∀ ω Q, Bls.AgmRepBls P.M g (τOf ω) Q (rep43 (arg.setting.srs ω) (A.output ω) Q))
    (hAlg32 : ∀ ω Q, Bls.AgmRepBls P.M g (τOf ω) Q (rep32 (arg.setting.srs ω) (A.output ω) Q)) :
    ∃ E : (List UInt8 × List UInt8) × List UInt8 × Unit → List ByteNode,
      prob (fun ω =>
        arg.plonkVerify ω key.vkBytes
          (Bls.terminalPublicsBls (P.pol.terminalDigest P.manifest.rootKeyPin (A.output ω).1))
          (A.output ω).2.1 ∧
        (¬ (Bls.L3RunNonRootConclusionBLS12381 P (anch (arg.setting.srs ω)) (A.output ω).1 ∧
            Bls.AcceptRoot P ((Bls.advRoot P A).output ω).1 ((Bls.advRoot P A).output ω).2.1) ∨
          ¬ (∃ (rootStmt : _root_.Aggr.AggrNodeStmt Address Address
                Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
                Ix.DynamicLink.LinkedCircuitEntry)
              (t : AcceptedAggrTree P.sem P.batchClaim rootStmt),
              P.claimsBindStmt ((Bls.advRoot P A).output ω).1.1 rootStmt ∧
              E ((Bls.advRoot P A).output ω) = childrenOf t ∧
              ∀ c ∈ E ((Bls.advRoot P A).output ω), childOkVm kA kV c) ∨
          consumerFailsList kA kV idx (E ((Bls.advRoot P A).output ω)))) ≤
      εT + (ε43 + ε32 + ε21 + εR + εL) + (εK + εB + εF) := by
  have hmain := Bls.l3_run_chain_to_root_sound_bls12381 P anch g τOf hPinned hCfgPol bridges hT
    h43 h32 h21 hK hB3 hF rep43 rep32 closure A hA hAlgT hAlg43 hAlg32
  obtain ⟨hrootV, hdecK, hfixed⟩ := vm_key_facts hdecV hchkV hsV
  obtain ⟨E, hE⟩ := pipeline_consumer_sound L hsV hrootV hdecK hfixed
    (Bls.ksRootC arg.setting P ByteNode @childrenOf (childOkVm kA kV)) (fun _ cs => cs)
    (fun _ _ _ hr => by
      obtain ⟨_, _, _, hcs, hok⟩ := hr
      exact fun c hc => hok c (hcs ▸ hc))
    hRC hL (Bls.advRoot P A) (closureR A hA) (fun _ => trivial) hclose hmain (fun _ h => h.2)
  exact ⟨E, hE.trans (by linarith)⟩

/-! ## Controls on the hypotheses this module adds -/

section Controls

variable {Ω : Type} [Fintype Ω] (S : Setting Ω) (kA kV : Key)
  (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)

/-- Leaf adversaries whose in-circuit accepted children all have their statements. -/
def LeafAcceptedHolds (B : (ksLeaf S kA kV sysV TV).Adv) : Prop :=
  ∀ ω, (∀ c ∈ (B.output ω).1, childOkVm kA kV c) →
    ∀ c ∈ (B.output ω).1, VmChildHolds kA kV sysV TV c

/-- The in-circuit verifier accepts no IxVM child whose statement fails. -/
def AcceptedVmHolds : Prop :=
  ∀ c : ByteNode, childOkVm kA kV c → VmChildHolds kA kV sysV TV c

theorem ksLeaf_knowledgeSound_acceptedHolds :
    KnowledgeSoundAgainst (ksLeaf S kA kV sysV TV) (LeafAcceptedHolds S kA kV sysV TV) 0 :=
  fun _ hB _ => ⟨fun _ => (),
    (prob_eq_zero_of_forall_not fun ω h => h.2 (hB ω h.1)).le⟩

omit [Fintype Ω] in
/-- When the in-circuit verifier accepts no false IxVM child, every leaf adversary lies in
`LeafAcceptedHolds`; in particular the closure `hclose` holds for every root adversary and
every extractor. -/
theorem leafAcceptedHolds_of_acceptedVmHolds (h : AcceptedVmHolds kA kV sysV TV)
    (B : (ksLeaf S kA kV sysV TV).Adv) : LeafAcceptedHolds S kA kV sysV TV B :=
  fun _ hall c hc => h c (hall c hc)

end Controls

section ControlsBN254

variable {Ω : Type} [Fintype Ω] (S : Setting Ω) (P : ChainParamsBN254) (kA kV : Key)
  (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
  (childrenOf : ∀ {rootStmt : _root_.Aggr.AggrNodeStmt Address Address
      Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry},
    AcceptedAggrTree P.sem P.batchClaim rootStmt → List ByteNode)

/-- **Trivial instance (error `1`).** With the classes of all adversaries, the root assumption
with children and the leaf assumption hold with error `1`, and both closures hold. -/
theorem pipeline_new_assumptions_one {R : Type} :
    RootChildrenKnowledgeSound S P ByteNode @childrenOf (childOkVm kA kV) (fun _ => True) 1 ∧
    KnowledgeSoundAgainst (ksLeaf S kA kV sysV TV) (fun _ => True) 1 ∧
    (∀ A : Adversary S (List UInt8 × List UInt8 × R), True → (fun _ => True) (advRoot P A)) ∧
    (∀ (A : Adversary S (List UInt8 × List UInt8 × R)) E,
      (fun _ => True) (leafAdv (ksRootC S P ByteNode @childrenOf (childOkVm kA kV))
        kA kV sysV TV (fun _ cs => cs) (advRoot P A) E)) :=
  ⟨ChainModels.rootChildrenKnowledgeSound_one S P ByteNode @childrenOf (childOkVm kA kV) _,
    knowledgeSoundAgainst_one _ () _, fun _ _ => trivial, fun _ _ => trivial⟩

/-- **Honest instance (error `0`).** For the honest root provers (an accepted bound tree whose
children are accepted in-circuit always exists) and the leaf adversaries whose accepted
children hold, both assumptions hold with error `0`; the root closure holds for the top class
of adversaries whose root adversary is honest, and the leaf closure holds whenever the
in-circuit verifier accepts no false IxVM child. -/
theorem pipeline_new_assumptions_honest {R : Type} (hAcc : AcceptedVmHolds kA kV sysV TV) :
    RootChildrenKnowledgeSound S P ByteNode @childrenOf (childOkVm kA kV)
      (ChainModels.HonestRootChildren S P ByteNode @childrenOf (childOkVm kA kV)) 0 ∧
    KnowledgeSoundAgainst (ksLeaf S kA kV sysV TV) (LeafAcceptedHolds S kA kV sysV TV) 0 ∧
    (∀ A : Adversary S (List UInt8 × List UInt8 × R),
      ChainModels.HonestRootChildren S P ByteNode @childrenOf (childOkVm kA kV) (advRoot P A) →
      ChainModels.HonestRootChildren S P ByteNode @childrenOf (childOkVm kA kV) (advRoot P A)) ∧
    (∀ (A : Adversary S (List UInt8 × List UInt8 × R)) E,
      LeafAcceptedHolds S kA kV sysV TV
        (leafAdv (ksRootC S P ByteNode @childrenOf (childOkVm kA kV))
          kA kV sysV TV (fun _ cs => cs) (advRoot P A) E)) :=
  ⟨ChainModels.rootChildrenKnowledgeSound_honest S P ByteNode @childrenOf (childOkVm kA kV),
    ksLeaf_knowledgeSound_acceptedHolds S kA kV sysV TV, fun _ h => h,
    fun _ _ => leafAcceptedHolds_of_acceptedVmHolds S kA kV sysV TV hAcc _⟩

/-- **Refutability.** With the classes of all adversaries and an error below `1`: the leaf
assumption fails as soon as some list of children is accepted in-circuit with a false IxVM
child; the root assumption with children fails as soon as the root verifier accepts, on every
sample point, claims every accepted bound tree of which has a child not accepted in-circuit. -/
theorem not_pipeline_new_assumptions_all [Nonempty Ω] {ε : ℝ} (hε : ε < 1) :
    ((∃ cs : List ByteNode, (∀ c ∈ cs, childOkVm kA kV c) ∧
        ∃ c ∈ cs, ¬ VmChildHolds kA kV sysV TV c) →
      ¬ KnowledgeSoundAgainst (ksLeaf S kA kV sysV TV) (fun _ => True) ε) ∧
    (∀ A : (ksRootC S P ByteNode @childrenOf (childOkVm kA kV)).Adv,
      (∀ ω, AcceptRoot P (A.output ω).1 (A.output ω).2.1) →
      (∀ ω (rootStmt : _root_.Aggr.AggrNodeStmt Address Address
          Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
          Ix.DynamicLink.LinkedCircuitEntry)
          (t : AcceptedAggrTree P.sem P.batchClaim rootStmt),
        P.claimsBindStmt (A.output ω).1.1 rootStmt → ∃ c ∈ childrenOf t, ¬ childOkVm kA kV c) →
      ¬ RootChildrenKnowledgeSound S P ByteNode @childrenOf (childOkVm kA kV) (fun _ => True) ε) :=
  ⟨fun ⟨cs, hacc, hbad⟩ => not_ksLeaf_knowledgeSound_all S kA kV sysV TV cs hacc hbad hε,
    fun A hacc hnw => ChainModels.not_rootChildrenKnowledgeSound_of_false_accept S P ByteNode
      @childrenOf (childOkVm kA kV) A hacc hnw hε⟩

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

/-! ## The composed hypotheses -/

open Ix.Cert.Crypto.KzgAgm (PairingSetting KzgSetting QDlogHard) in
/-- **Consistency of every hypothesis of `ixvm_pipeline_consumer_sound_bn254` that is not a
runnable check or an open bridge.** With every adversary class `fun _ => True` and every
error `1`: `q`-DLOG, the chain's heuristic assumptions and closures
(`ChainModels.bn254_chain_assumptions_consistent`), and this module's root and leaf
assumptions with their closures hold. -/
theorem bn254_pipeline_hypotheses_one {Ω : Type} [Fintype Ω]
    {sha256 : List UInt8 → List UInt8} (key : AiurScsTerminalKey sha256)
    (arg : TerminalArgument Ω) (P : ChainParamsBN254)
    (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1) (τOf : Ω → BN254Fr)
    (hHonest : ∀ ω, HonestAnchors P.bp g (anch (arg.setting.srs ω)) (τOf ω))
    {PS : PairingSetting BN254Fr} {D : ℕ} (Kz : KzgSetting arg.setting PS D)
    (BudQ : ℕ → (arg.setting.SRS → OracleComp arg.setting.Q arg.setting.R BN254Fr) → Prop)
    (rep43 rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → KzgWire.G1Point →
      BN254Fr[X])
    (kA kV : Key) (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (childrenOf : ∀ {rootStmt : _root_.Aggr.AggrNodeStmt Address Address
        Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
        Ix.DynamicLink.LinkedCircuitEntry},
      AcceptedAggrTree P.sem P.batchClaim rootStmt → List ByteNode) :
    QDlogHard Kz BudQ (fun _ => 1) ∧
    PlonkBsb22KnowledgeSound key arg (fun _ => True) 1 ∧
    ShplonkIopKnowledgeSound (ks43BN254 arg.setting P anch g τOf)
      (view43BN254 arg.setting P anch g τOf hHonest) (fun _ => True) 1 ∧
    ShplonkIopKnowledgeSound (ks32BN254 arg.setting P anch g τOf)
      (view32BN254 arg.setting P anch g τOf hHonest) (fun _ => True) 1 ∧
    Stage21KnowledgeSound arg.setting P (fun _ => True) 1 ∧
    KzgBlake3CollisionResistant arg.setting (fun _ => True) 1 ∧
    Blake3CollisionResistant arg.setting (fun _ => True) 1 ∧
    FoldChallengeBoundBN254 arg.setting P.bp P.M anch (fun _ => True) 1 ∧
    ChainClosureToRootBN254 P anch rep43 rep32 (fun _ => True) (fun _ => True) (fun _ => True)
      (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True) ∧
    RootChildrenKnowledgeSound arg.setting P ByteNode @childrenOf (childOkVm kA kV)
      (fun _ => True) 1 ∧
    KnowledgeSoundAgainst (ksLeaf arg.setting kA kV sysV TV) (fun _ => True) 1 := by
  obtain ⟨hQ, hT, hI43, hI32, h21, _, hK, hB, hF, hC⟩ :=
    ChainModels.bn254_chain_assumptions_consistent key arg P anch g τOf hHonest Kz BudQ rep43 rep32
  obtain ⟨hRC, hL, -, -⟩ :=
    pipeline_new_assumptions_one arg.setting P kA kV sysV TV @childrenOf (R := arg.Rep)
  exact ⟨hQ, hT, hI43, hI32, h21, hK, hB, hF, hC.toRoot, hRC, hL⟩

/-- **Honest instance of the hypotheses of `ixvm_pipeline_consumer_sound_bn254`.** For the
honest classes, every heuristic assumption holds with error `0`
(`ChainModels.bn254_chain_assumptions_honest` for the chain, `pipeline_new_assumptions_honest`
for the root and leaf steps); the chain's closures hold for the top class of adversaries whose
run is honest and whose root adversary has an honest tree (`HonestRunBN254 ∧
HonestRootChildren ∘ advRoot`), and the leaf closure holds when the in-circuit verifier accepts
no false IxVM child. -/
theorem bn254_pipeline_hypotheses_honest {Ω : Type} [Fintype Ω]
    {sha256 : List UInt8 → List UInt8} (key : AiurScsTerminalKey sha256)
    (arg : TerminalArgument Ω) (P : ChainParamsBN254)
    (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1) (τOf : Ω → BN254Fr)
    (hHonest : ∀ ω, HonestAnchors P.bp g (anch (arg.setting.srs ω)) (τOf ω))
    (rep43 rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → KzgWire.G1Point →
      BN254Fr[X])
    (kA kV : Key) (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (childrenOf : ∀ {rootStmt : _root_.Aggr.AggrNodeStmt Address Address
        Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
        Ix.DynamicLink.LinkedCircuitEntry},
      AcceptedAggrTree P.sem P.batchClaim rootStmt → List ByteNode)
    (hAcc : AcceptedVmHolds kA kV sysV TV) :
    PlonkBsb22KnowledgeSound key arg (terminalKsSpec key arg).HonestAdversary 0 ∧
    ShplonkIopKnowledgeSound (ks43BN254 arg.setting P anch g τOf)
      (view43BN254 arg.setting P anch g τOf hHonest) (ChainModels.Honest43 arg.setting P) 0 ∧
    ShplonkIopKnowledgeSound (ks32BN254 arg.setting P anch g τOf)
      (view32BN254 arg.setting P anch g τOf hHonest) (ChainModels.Honest32 arg.setting P) 0 ∧
    Stage21KnowledgeSound arg.setting P (ChainModels.Honest21 arg.setting P) 0 ∧
    KzgBlake3CollisionResistant arg.setting (ChainModels.NoKzgBlake3Collision arg.setting) 0 ∧
    Blake3CollisionResistant arg.setting (ChainModels.NoBlake3Collision arg.setting) 0 ∧
    FoldChallengeBoundBN254 arg.setting P.bp P.M anch
      (ChainModels.NoFoldBadBN254 arg.setting P.bp P.M anch) 0 ∧
    ChainClosureToRootBN254 P anch rep43 rep32
      (fun A => ChainModels.HonestRunBN254 P anch rep43 rep32
          (terminalKsSpec key arg).HonestAdversary A ∧
        ChainModels.HonestRootChildren arg.setting P ByteNode @childrenOf (childOkVm kA kV)
          (advRoot P A))
      (terminalKsSpec key arg).HonestAdversary (ChainModels.Honest43 arg.setting P)
      (ChainModels.Honest32 arg.setting P) (ChainModels.Honest21 arg.setting P)
      (ChainModels.NoKzgBlake3Collision arg.setting) (ChainModels.NoBlake3Collision arg.setting)
      (ChainModels.NoFoldBadBN254 arg.setting P.bp P.M anch) ∧
    RootChildrenKnowledgeSound arg.setting P ByteNode @childrenOf (childOkVm kA kV)
      (ChainModels.HonestRootChildren arg.setting P ByteNode @childrenOf (childOkVm kA kV)) 0 ∧
    (∀ A : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep),
      (ChainModels.HonestRunBN254 P anch rep43 rep32 (terminalKsSpec key arg).HonestAdversary A ∧
        ChainModels.HonestRootChildren arg.setting P ByteNode @childrenOf (childOkVm kA kV)
          (advRoot P A)) →
      ChainModels.HonestRootChildren arg.setting P ByteNode @childrenOf (childOkVm kA kV)
        (advRoot P A)) ∧
    KnowledgeSoundAgainst (ksLeaf arg.setting kA kV sysV TV)
      (LeafAcceptedHolds arg.setting kA kV sysV TV) 0 ∧
    (∀ (A : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep)) E,
      LeafAcceptedHolds arg.setting kA kV sysV TV
        (leafAdv (ksRootC arg.setting P ByteNode @childrenOf (childOkVm kA kV))
          kA kV sysV TV (fun _ cs => cs) (advRoot P A) E)) := by
  obtain ⟨hT, hI43, hI32, h21, _, hK, hB, hF, hC⟩ :=
    ChainModels.bn254_chain_assumptions_honest key arg P anch g τOf hHonest rep43 rep32
  obtain ⟨hRC, hL, -, hLc⟩ :=
    pipeline_new_assumptions_honest arg.setting P kA kV sysV TV @childrenOf (R := arg.Rep) hAcc
  exact ⟨hT, hI43, hI32, h21, hK, hB, hF,
    ⟨fun A h => hC.terminal A h.1, fun A h => hC.stage43 A h.1, fun A h => hC.stage32 A h.1,
      fun A h => hC.stage21 A h.1, fun A h => hC.kzgCollision A h.1,
      fun A h => hC.blake3Collision A h.1, fun A h => hC.fold A h.1⟩,
    hRC, fun _ h => h.2, hL, hLc⟩

/-- **Consistency of the hypotheses of `ixvm_pipeline_consumer_sound_bls12381`** with every
adversary class `fun _ => True` and every error `1`. -/
theorem bls12381_pipeline_hypotheses_one {Ω : Type} [Fintype Ω]
    {sha256 : List UInt8 → List UInt8} (key : Bls.AiurScsTerminalKeyBls sha256)
    (arg : Bls.TerminalArgumentBls Ω) (P : Bls.ChainParamsBLS12381)
    (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1)
    (τOf : Ω → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)
    (rep43 rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → KzgWire.G1Point →
      Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X])
    (kA kV : Key) (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (childrenOf : ∀ {rootStmt : _root_.Aggr.AggrNodeStmt Address Address
        Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
        Ix.DynamicLink.LinkedCircuitEntry},
      AcceptedAggrTree P.sem P.batchClaim rootStmt → List ByteNode) :
    Bls.PlonkBsb22KnowledgeSoundBls key arg (fun _ => True) 1 ∧
    Bls.Stage43KnowledgeSoundBLS12381 arg.setting P anch g τOf (fun _ => True) 1 ∧
    Bls.Stage32KnowledgeSoundBLS12381 arg.setting P anch g τOf (fun _ => True) 1 ∧
    Bls.Stage21KnowledgeSound arg.setting P (fun _ => True) 1 ∧
    KzgBlake3CollisionResistant arg.setting (fun _ => True) 1 ∧
    Blake3CollisionResistant arg.setting (fun _ => True) 1 ∧
    Bls.FoldChallengeBoundBLS12381 arg.setting P.bp P.M anch (fun _ => True) 1 ∧
    Bls.ChainClosureToRootBLS12381 P anch rep43 rep32 (fun _ => True) (fun _ => True)
      (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True)
      (fun _ => True) ∧
    Bls.RootChildrenKnowledgeSound arg.setting P ByteNode @childrenOf (childOkVm kA kV)
      (fun _ => True) 1 ∧
    KnowledgeSoundAgainst (ksLeaf arg.setting kA kV sysV TV) (fun _ => True) 1 := by
  obtain ⟨hT, h43, h32, h21, _, hK, hB, hF, hC⟩ :=
    ChainModels.bls12381_chain_assumptions_consistent key arg P anch g τOf rep43 rep32
  exact ⟨hT, h43, h32, h21, hK, hB, hF, hC.toRoot,
    ChainModels.rootChildrenKnowledgeSoundBls_one arg.setting P ByteNode @childrenOf
      (childOkVm kA kV) _,
    knowledgeSoundAgainst_one _ () _⟩

/-- **Honest instance of the hypotheses of `ixvm_pipeline_consumer_sound_bls12381`**, as
`bn254_pipeline_hypotheses_honest`. -/
theorem bls12381_pipeline_hypotheses_honest {Ω : Type} [Fintype Ω]
    {sha256 : List UInt8 → List UInt8} (key : Bls.AiurScsTerminalKeyBls sha256)
    (arg : Bls.TerminalArgumentBls Ω) (P : Bls.ChainParamsBLS12381)
    (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1)
    (τOf : Ω → Ix.Cert.Compression.Bls12381.Field.BLS12381Fr)
    (rep43 rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → KzgWire.G1Point →
      Ix.Cert.Compression.Bls12381.Field.BLS12381Fr[X])
    (kA kV : Key) (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (childrenOf : ∀ {rootStmt : _root_.Aggr.AggrNodeStmt Address Address
        Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
        Ix.DynamicLink.LinkedCircuitEntry},
      AcceptedAggrTree P.sem P.batchClaim rootStmt → List ByteNode)
    (hAcc : AcceptedVmHolds kA kV sysV TV) :
    Bls.PlonkBsb22KnowledgeSoundBls key arg (Bls.terminalKsSpecBls key arg).HonestAdversary 0 ∧
    Bls.Stage43KnowledgeSoundBLS12381 arg.setting P anch g τOf
      (ChainModels.Honest43Bls arg.setting P) 0 ∧
    Bls.Stage32KnowledgeSoundBLS12381 arg.setting P anch g τOf
      (ChainModels.Honest32Bls arg.setting P) 0 ∧
    Bls.Stage21KnowledgeSound arg.setting P (ChainModels.Honest21Bls arg.setting P) 0 ∧
    KzgBlake3CollisionResistant arg.setting (ChainModels.NoKzgBlake3Collision arg.setting) 0 ∧
    Blake3CollisionResistant arg.setting (ChainModels.NoBlake3Collision arg.setting) 0 ∧
    Bls.FoldChallengeBoundBLS12381 arg.setting P.bp P.M anch
      (ChainModels.NoFoldBadBLS12381 arg.setting P.bp P.M anch) 0 ∧
    Bls.ChainClosureToRootBLS12381 P anch rep43 rep32
      (fun A => ChainModels.HonestRunBLS12381 P anch rep43 rep32
          (Bls.terminalKsSpecBls key arg).HonestAdversary A ∧
        ChainModels.HonestRootChildrenBls arg.setting P ByteNode @childrenOf (childOkVm kA kV)
          (Bls.advRoot P A))
      (Bls.terminalKsSpecBls key arg).HonestAdversary (ChainModels.Honest43Bls arg.setting P)
      (ChainModels.Honest32Bls arg.setting P) (ChainModels.Honest21Bls arg.setting P)
      (ChainModels.NoKzgBlake3Collision arg.setting) (ChainModels.NoBlake3Collision arg.setting)
      (ChainModels.NoFoldBadBLS12381 arg.setting P.bp P.M anch) ∧
    Bls.RootChildrenKnowledgeSound arg.setting P ByteNode @childrenOf (childOkVm kA kV)
      (ChainModels.HonestRootChildrenBls arg.setting P ByteNode @childrenOf (childOkVm kA kV)) 0 ∧
    (∀ A : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep),
      (ChainModels.HonestRunBLS12381 P anch rep43 rep32
          (Bls.terminalKsSpecBls key arg).HonestAdversary A ∧
        ChainModels.HonestRootChildrenBls arg.setting P ByteNode @childrenOf (childOkVm kA kV)
          (Bls.advRoot P A)) →
      ChainModels.HonestRootChildrenBls arg.setting P ByteNode @childrenOf (childOkVm kA kV)
        (Bls.advRoot P A)) ∧
    KnowledgeSoundAgainst (ksLeaf arg.setting kA kV sysV TV)
      (LeafAcceptedHolds arg.setting kA kV sysV TV) 0 ∧
    (∀ (A : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep)) E,
      LeafAcceptedHolds arg.setting kA kV sysV TV
        (leafAdv (Bls.ksRootC arg.setting P ByteNode @childrenOf (childOkVm kA kV))
          kA kV sysV TV (fun _ cs => cs) (Bls.advRoot P A) E)) := by
  obtain ⟨hT, h43, h32, h21, _, hK, hB, hF, hC⟩ :=
    ChainModels.bls12381_chain_assumptions_honest key arg P anch g τOf rep43 rep32
  exact ⟨hT, h43, h32, h21, hK, hB, hF,
    ⟨fun A h => hC.terminal A h.1, fun A h => hC.stage43 A h.1, fun A h => hC.stage32 A h.1,
      fun A h => hC.stage21 A h.1, fun A h => hC.kzgCollision A h.1,
      fun A h => hC.blake3Collision A h.1, fun A h => hC.fold A h.1⟩,
    ChainModels.rootChildrenKnowledgeSoundBls_honest arg.setting P ByteNode @childrenOf
      (childOkVm kA kV),
    fun _ h => h.2, ksLeaf_knowledgeSound_acceptedHolds arg.setting kA kV sysV TV,
    fun _ _ => leafAcceptedHolds_of_acceptedVmHolds arg.setting kA kV sysV TV hAcc _⟩

end

end IxCCAiur.Compression.PipelineConsumer
