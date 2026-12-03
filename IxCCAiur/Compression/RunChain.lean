import IxCCAiur.Compression.TerminalChain
import IxCCAiur.Compression.ShplonkStageKs

/-! # The compiled L3 chain as a probability statement over one run (BN254 terminal)

The L3 verifier (`verify_l3_proof_from_root_claims`, `IxL3PlonkVerifier.sol`) receives root
claims `c` and a terminal proof, recomputes the terminal digest `S = pol.terminalDigest pin c`
from the pinned statement policy and root key pin, and runs the `verify_v1` PLONK verifier on
the two limbs of `S`. This module bounds, over a finite sample space `Ω` (setup trapdoor and
random-oracle tables), the probability that this verifier accepts while the chain conclusion
fails for the values extracted on that run.

## The run

An adversary `A` outputs `(c, proof, rep)`. Each stage is extracted from the previous one by a
knowledge-soundness step applied to a composed adversary (`A` followed by a deterministic
post-processing of its output), and the intermediate values are functions of the sample point
through `Classical.choose`:

* terminal → stage 4 (`CompressFinalNarrow`, packed KZG over BN254): `PlonkBsb22KnowledgeSound`
  and the compiler bridge `TerminalToStage4BN254`; `run4BN254` picks a stage-4 witness and its
  accepted input bytes;
* stage 4 → stage 3 (`CompressNarrowFixed`, `stepV1`): `ks43BN254`, a packed-SHPLONK stage;
  `run3BN254` picks the stage-3 witness and the bytes whose output accumulator is the
  predecessor checked by stage 4;
* stage 3 → stage 2 (`CompressGL`): `ks32BN254`, a packed-SHPLONK stage; `run2BN254`;
* stage 2 → stage 1 (`CompressWrap`, two-layer policy only): `ks21`, a FRI stage; `run1`;
* stage 1 (or 2) → root aggregation tree: `ksRoot`, a FRI stage.

The escape events are events of the run:

* `RunKzgCollision`: one of the (at most two) policy-byte pairs produced by the run is a
  BLAKE3 collision of the in-circuit hash;
* `RunBlake3Collision`: one of the statement-preimage or claims pairs produced by the run is a
  `Blake3.Pure.digest` collision;
* `RunFoldBad`: the stage-4 fold weight computed on the run lies in the (at most one-element) set
  of weights for which a failing current/predecessor pair folds to a passing accumulator.

Each is bounded by a named assumption applied to a reduction that runs `A` and outputs the
relevant values: `Blake3CollisionResistant`, `KzgBlake3CollisionResistant`,
`FoldChallengeBoundBN254`.

## What is assumed

Every stage verifier below the terminal is the pure port of a shipped stage program, which
evaluates the concrete BLAKE3 (`KzgWire.blake3Hash`, `Blake3.Pure`) inside the next stage's
circuit; the sample point `ω` supplies only the setup. No random-oracle argument crosses such
an in-circuit verification: an adversary that evaluates the concrete hash makes no oracle
queries. The assumptions about these verifiers, and about the native terminal with its concrete
SHA-256, are therefore heuristic: each is stated against an abstract adversary class (read: a
time bound) with a fixed error `ε`, and carries no query count. The chain composes adversaries,
so each composed adversary must lie in the class of the assumption it is fed to
(`ChainClosureBN254`). The compiler-correctness bridge is a separate open Prop
(`CompilerBridgesBN254`).

## Result

`l3_run_chain_sound_bn254`: for an adversary `A` of the top class,

  `Pr[native terminal verifier accepts (c, proof) ∧ ¬ L3RunConclusionBN254 (anchors ω) c]`
  `≤ εQ(tQ43) + εQ(tQ32) + εT + εI43 + εI32 + ε21 + εR + εK + εB + εF`,

where the two `εQ` terms are proved from `q`-DLOG via the AGM pairing step of the SHPLONK
stages (`ks43BN254_knowledgeSound`, `ks32BN254_knowledgeSound`, through
`ShplonkStageKs.shplonk_stage_knowledgeSound`) and the other terms are heuristic errors.
-/

set_option autoImplicit false

namespace IxCCAiur.Compression.RunChain

noncomputable section

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling (SmallCast smallCast_zmod trimZeros Ledger)
open Aiur.Tiling.Bridge (checkChipEnables encode Shaped)
open Aiur.Tiling.Grouped (allChips circuitNames)
open IxCC IxCC.AiurBackend
open IxCC.AiurBackend.CompressionIntrinsicsProof
  (GLF CompressionLowerBridge CompressionCert
   compressionCert_witness_goldilocks compressionCert_witness_bn254 compressionCert_witness_bls12381)
open Ix.Cert.Compression.Foreign (BN254Fr bn254FrModulus)
open Ix.Cert.Compression.NativeField (bn254FqModulus)
open Ix.Cert.Compression.OuterRelation (BilinearPairing)
open Ix.Cert.AiurCompression
open Ix.Cert.MultiStark (K)
open Ix.Cert.Aggr
open IxCCAiur.Compression.EndToEndChain
open IxCCAiur.Compression.KzgPairingSpec
open IxCCAiur.Compression.TerminalChain (TerminalToStage4BN254)
open IxCCAiur.Compression.ShplonkAgm (AgmRep HonestAnchors)
open IxCCAiur.Compression.ShplonkStageKs
open CompressWrapSpec (CompressWrapAccepted ofUInt8List)
open Ix.Cert.Crypto
open Polynomial

/-! ## Probability bookkeeping -/

theorem prob_false {Ω : Type} [Fintype Ω] : prob (fun _ : Ω => False) = 0 := by
  simp [prob]

/-- If every point of `P` lies in one of the events `Es`, then `Pr[P] ≤ Σ Pr[E]`. -/
theorem prob_le_sum_of_cover {Ω : Type} [Fintype Ω] :
    ∀ (Es : List (Ω → Prop)) (P : Ω → Prop), (∀ ω, P ω → ∃ E ∈ Es, E ω) →
      prob P ≤ (Es.map prob).sum
  | [], P, h => by
    have : prob P ≤ prob (fun _ : Ω => False) := prob_mono fun ω hp => by
      obtain ⟨E, hE, _⟩ := h ω hp
      simp at hE
    simpa [prob_false] using this
  | E :: Es, P, h => by
    have ih := prob_le_sum_of_cover Es (fun ω => P ω ∧ ¬ E ω) fun ω ⟨hp, hne⟩ => by
      obtain ⟨E', hE', hE'ω⟩ := h ω hp
      rcases List.mem_cons.mp hE' with rfl | hm
      · exact absurd hE'ω hne
      · exact ⟨E', hm, hE'ω⟩
    have h2 : prob P ≤ prob (fun ω => E ω ∨ (P ω ∧ ¬ E ω)) := prob_mono fun ω hp => by
      by_cases he : E ω
      · exact Or.inl he
      · exact Or.inr ⟨hp, he⟩
    have h1 := prob_or_le E (fun ω => P ω ∧ ¬ E ω)
    simp only [List.map_cons, List.sum_cons]
    linarith

/-! ## Collision resistance and the fold challenge -/

/-- **Named assumption (heuristic assumption about the concrete hash): collision resistance of
BLAKE3 (`Blake3.Pure.digest`) against the adversary class `𝒜`.** Every adversary in `𝒜`
outputs a colliding pair of byte strings with probability at most `ε`.

A collision of the fixed function exists (pigeonhole), so this cannot hold for the class of all
adversaries with `ε < 1`; `𝒜` must be read as a bound on running time. The value `ε` would take
for a time-`t` adversary if BLAKE3 behaved as a random oracle with 256-bit output is the
birthday bound `t² / 2^257`; that figure is a heuristic estimate. The chain uses the
assumption only for the reduction that runs the chain adversary and outputs the pair of byte
strings the run produced (`advBlake3`). -/
def Blake3CollisionResistant {Ω : Type} [Fintype Ω] (S : Setting Ω)
    (𝒜 : Adversary S (List UInt8 × List UInt8) → Prop) (ε : ℝ) : Prop :=
  ∀ B : Adversary S (List UInt8 × List UInt8), 𝒜 B →
    prob (fun ω => Blake3Collision (B.output ω).1 (B.output ω).2) ≤ ε

/-- **Named assumption (heuristic assumption about the concrete hash): collision resistance of
the in-circuit BLAKE3 (`KzgWire.blake3Hash`) against the adversary class `𝒜`.** Same form and
heuristic estimate as `Blake3CollisionResistant`, for the byte-list hash the stage programs
evaluate on policy bytes. -/
def KzgBlake3CollisionResistant {Ω : Type} [Fintype Ω] (S : Setting Ω)
    (𝒜 : Adversary S (KzgWire.ByteList × KzgWire.ByteList) → Prop) (ε : ℝ) : Prop :=
  ∀ B : Adversary S (KzgWire.ByteList × KzgWire.ByteList), 𝒜 B →
    prob (fun ω => KzgBlake3Collision (B.output ω).1 (B.output ω).2) ≤ ε

open Classical in
/-- The first pair of the list satisfying `C`, or `d`. -/
noncomputable def pickPair {α : Type} (C : α → α → Prop) (d : α × α) : List (α × α) → α × α
  | [] => d
  | p :: ps => if C p.1 p.2 then p else pickPair C d ps

theorem pickPair_spec {α : Type} (C : α → α → Prop) (d : α × α) :
    ∀ ps : List (α × α), (∃ p ∈ ps, C p.1 p.2) → C (pickPair C d ps).1 (pickPair C d ps).2
  | [], ⟨_, hp, _⟩ => by simp at hp
  | p :: ps, ⟨p', hp', hc⟩ => by
    simp only [pickPair]
    split_ifs with h
    · exact h
    · rcases List.mem_cons.mp hp' with rfl | hm
      · exact absurd hc h
      · exact pickPair_spec C d ps ⟨p', hm, hc⟩

/-- If no pair of the list and not the default satisfies `C`, neither does the picked pair. -/
theorem pickPair_not {α : Type} (C : α → α → Prop) (d : α × α) (hd : ¬ C d.1 d.2) :
    ∀ ps : List (α × α), (¬ ∃ p ∈ ps, C p.1 p.2) → ¬ C (pickPair C d ps).1 (pickPair C d ps).2
  | [], _ => hd
  | p :: ps, h => by
    simp only [pickPair]
    split_ifs with hp
    · exact fun _ => h ⟨p, List.mem_cons_self .., hp⟩
    · exact pickPair_not C d hd ps fun ⟨p', hm, hc⟩ => h ⟨p', List.mem_cons_of_mem _ hm, hc⟩

/-- The inputs of the stage-4 fold weight (`KzgPackedPure.foldWeight`): transcript, policy and
statement digests, stage, key digest, predecessor and current accumulator points. -/
structure FoldQuery where
  tr : KzgWire.KzgTranscript
  policyDigest : KzgWire.DigestWords
  statementDigest : KzgWire.DigestWords
  stage : Nat
  keyDigest : KzgWire.DigestWords
  prevA : KzgWire.G1Point
  prevB : KzgWire.G1Point
  curA : KzgWire.G1Point
  curB : KzgWire.G1Point

/-- The fold weight the verifier derives from `x` (a BLAKE3 output reduced into `Fr`). -/
def FoldQuery.weightNat (c : KzgWire.CurveParams) (x : FoldQuery) : Nat :=
  (KzgPackedPure.foldWeight c x.tr x.policyDigest x.statementDigest x.stage x.keyDigest
    x.prevA x.prevB x.curA x.curB).2

/-- The fold weight of `x` makes a failing pair pass: the folded accumulator passes the pairing
check although the current and predecessor pairs do not both pass. -/
def FoldBadBN254 (bp : BilinearPairing) (M : BN254G1Model bp) (anchors : bp.G2 × bp.G2)
    (x : FoldQuery) : Prop :=
  bn254DeferredVal bp anchors
      (bn254FoldStep bp (x.weightNat KzgWire.bn254CurveParams : BN254Fr)
        (M.toG x.prevA, M.toG x.prevB) (M.toG x.curA, M.toG x.curB)) = 1 ∧
    ¬ (bn254DeferredVal bp anchors (M.toG x.curA, M.toG x.curB) = 1 ∧
      bn254DeferredVal bp anchors (M.toG x.prevA, M.toG x.prevB) = 1)

/-- For fixed points and anchors, a bad weight lies in a set of at most one element of `Fr`. -/
theorem foldBadBN254_card {bp : BilinearPairing} {M : BN254G1Model bp} {anchors : bp.G2 × bp.G2}
    {x : FoldQuery} (h : FoldBadBN254 bp M anchors x) :
    (Finset.univ.filter fun w' : BN254Fr =>
      bn254DeferredVal bp anchors
        (bn254FoldStep bp w' (M.toG x.prevA, M.toG x.prevB) (M.toG x.curA, M.toG x.curB)) = 1).card
      ≤ 1 := by
  rcases bn254_foldStep_sound bp anchors _ _ _ h.1 with hboth | ⟨_, hcard⟩
  · exact absurd hboth h.2
  · exact hcard

/-- **Named assumption (heuristic assumption about the concrete hash): the stage-4 fold
challenge.** Every adversary in the class `𝒜` that outputs a fold query hits a bad weight
(`FoldBadBN254` on the anchors of the sample point) with probability at most `ε`.

The weight is the concrete BLAKE3 of a payload that contains every field of the query, in
particular both accumulator pairs, reduced into `Fr`. For each query the bad set has at most
one element (`foldBadBN254_card`). If BLAKE3 behaved as a random oracle, a time-`t` adversary
would hit it with probability about `t / r`, `r = |BN254 Fr| ≈ 2^254` (plus the reduction
bias); that figure is a heuristic estimate. -/
def FoldChallengeBoundBN254 {Ω : Type} [Fintype Ω] (S : Setting Ω) (bp : BilinearPairing)
    (M : BN254G1Model bp) (anch : S.SRS → bp.G2 × bp.G2)
    (𝒜 : Adversary S (Option FoldQuery) → Prop) (ε : ℝ) : Prop :=
  ∀ B : Adversary S (Option FoldQuery), 𝒜 B →
    prob (fun ω => ∃ x, B.output ω = some x ∧ FoldBadBN254 bp M (anch (S.srs ω)) x) ≤ ε

/-! ## Chain parameters and stage statements -/

/-- The fixed parameters of a compiled BN254 chain: pairing and `G1` model, stage-4 final
configuration, stage manifest, statement policy, and the root aggregation semantics. -/
structure ChainParamsBN254 where
  bp : BilinearPairing
  M : BN254G1Model bp
  cfg : KzgPackedPure.FinalConfig
  manifest : StageManifest
  pol : StatementPolicy
  sem : _root_.Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address K
    Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
  batchClaim : Nat → _root_.Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) →
    (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop
  claimsBindStmt : List UInt8 →
    _root_.Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address K
      Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry → Prop

namespace ChainParamsBN254

variable (P : ChainParamsBN254)

/-- Terminal limbs for root claims `c`. -/
abbrev lo (c : List UInt8) : Nat := (P.pol.terminalLimbs P.manifest.rootKeyPin c).1
abbrev hi (c : List UInt8) : Nat := (P.pol.terminalLimbs P.manifest.rootKeyPin c).2
/-- Stage-4 statement digest for root claims `c`. -/
abbrev stmt (c : List UInt8) : KzgWire.DigestWords :=
  (KzgPackedPure.statementFromLimbs (P.lo c) (P.hi c)).2
/-- Root statement words for root claims `c`. -/
abbrev rootWords (c : List UInt8) : List Nat := rootStatementWords P.manifest.rootKeyPin c
/-- Statement words published by stage 2 for root claims `c`. -/
abbrev glWords (c : List UInt8) : List Nat :=
  P.pol.terminalStatementWords P.manifest.rootKeyPin c

end ChainParamsBN254

/-- The packed-proof verification of stage 4 (or 3) on claims and proof bytes. -/
abbrev vrOf (c : KzgWire.CurveParams) (key : KzgWire.PackedKey) (claimsB proofB : List UInt8) :=
  KzgPackedPure.verifyPacked c key
    (KzgWire.readPackedProof c (uint8ListToByteList proofB)).proof
    (KzgWire.readClaims c (uint8ListToByteList claimsB)).claims

/-- The predecessor accumulator stage 4 reads from its claims. -/
abbrev prevAccOf (c : KzgWire.CurveParams) (cfg : KzgPackedPure.FinalConfig)
    (stmt : KzgWire.DigestWords) (claimsB : List UInt8) : KzgWire.G1Point × KzgWire.G1Point :=
  (KzgPackedPure.checkPredecessorNarrow c
    (KzgPackedPure.extractNarrowClaimValues
      (KzgWire.readClaims c (uint8ListToByteList claimsB)).claims cfg.headers).2
    cfg.policyDigest cfg.stage stmt).2

/-- The stage-4 result on input bytes `b = (policy, claims, proof)`. -/
abbrev final4 (P : ChainParamsBN254) (key : KzgWire.PackedKey) (c : List UInt8)
    (b : List UInt8 × List UInt8 × List UInt8) :=
  KzgPackedPure.verifyAccumulatorV1 KzgWire.bn254CurveParams P.cfg key (P.lo c) (P.hi c)
    (uint8ListToByteList b.1) (uint8ListToByteList b.2.1) (uint8ListToByteList b.2.2)

/-- Stage-4 witness type for root claims `c` and anchors. -/
abbrev Stage4Wit (P : ChainParamsBN254) (anchors : P.bp.G2 × P.bp.G2) (c : List UInt8) :=
  IxccKzgFinalStageBN254 P.bp P.M anchors P.cfg (P.lo c) (P.hi c)

/-- Stage-3 witness type for root claims `c`. -/
abbrev Stage3Wit (P : ChainParamsBN254) (c : List UInt8) :=
  IxccKzgStepV1StageBN254 P.bp P.M P.cfg.policyDigest (P.stmt c)

/-- A stage-4 witness comes with input bytes accepted by `verifyAccumulatorV1` under its key
whose folded accumulator passes the pairing check. -/
theorem stage4_bytes_exist_bn254 (P : ChainParamsBN254) {anchors : P.bp.G2 × P.bp.G2}
    {c : List UInt8} (s₄ : Stage4Wit P anchors c) :
    ∃ b : List UInt8 × List UInt8 × List UInt8,
      (final4 P s₄.key c b).ok = 1 ∧
      bn254DeferredVal P.bp anchors (P.M.toG (final4 P s₄.key c b).a,
        P.M.toG (final4 P s₄.key c b).b) = 1 := by
  obtain ⟨_, hromValid₄', wrows₄, hbound₄, hchecked₄⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_bn254 s₄.cert.compiled.circuit
      s₄.cert.physical s₄.cert.plan s₄.cert.depthPlanOk s₄.callableId s₄.idOk s₄.names s₄.fixedMaps
      s₄.romWidths s₄.hndRom s₄.logBlowup s₄.extDegree s₄.romLayout s₄.root s₄.traces s₄.hsat
      s₄.hrowsBound s₄.hbudget s₄.hromCap s₄.hromWidths s₄.hmemWidth s₄.hshaped s₄.hctxEmpty
  obtain ⟨ws₄, _, _, hres₄⟩ :=
    compressionCert_witness_bn254 s₄.cert s₄.hAssert s₄.hsio s₄.hkio s₄.bridge s₄.hchkQual
      s₄.hnd s₄.hwrap (Spec := fun pubArgs ws => pubArgs = s₄.pub →
        ∃ polB claimsB proofB : List UInt8,
          ws = [polB, claimsB, proofB] ∧
          (KzgPackedPure.verifyAccumulatorV1 KzgWire.bn254CurveParams P.cfg s₄.key (P.lo c) (P.hi c)
            (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).ok = 1 ∧
          bn254DeferredVal P.bp anchors
            (P.M.toG (KzgPackedPure.verifyAccumulatorV1 KzgWire.bn254CurveParams P.cfg s₄.key (P.lo c) (P.hi c)
              (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).a,
             P.M.toG (KzgPackedPure.verifyAccumulatorV1 KzgWire.bn254CurveParams P.cfg s₄.key (P.lo c) (P.hi c)
              (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).b) = 1)
      s₄.hSpec hromValid₄' s₄.signed s₄.rooted s₄.outside hbound₄ hchecked₄ s₄.arguments s₄.decoded
  obtain ⟨polB, claimsB, proofB, _, hAcc, hTerm⟩ := hres₄ rfl
  exact ⟨(polB, claimsB, proofB), hAcc, hTerm⟩

/-- A stage-2 witness over BN254 `Fr` comes with accepted `CompressWrap` bytes whose statement
words are the stage's public words. -/
theorem stage2_bytes_exist_bn254 {ws : List Nat}
    (s₂ : IxccCompressWrapStageOfWords Aiur.Library.Field.BN254.F ws) :
    ∃ b : List UInt8 × List UInt8 × List UInt8,
      CompressWrapAccepted 0 0 0 0 0 0 0 0
        (ws.getD 0 0) (ws.getD 1 0) (ws.getD 2 0) (ws.getD 3 0)
        (ws.getD 4 0) (ws.getD 5 0) (ws.getD 6 0) (ws.getD 7 0)
        (ofUInt8List b.1) (ofUInt8List b.2.1) (ofUInt8List b.2.2) ∧
      [ws.getD 0 0, ws.getD 1 0, ws.getD 2 0, ws.getD 3 0,
       ws.getD 4 0, ws.getD 5 0, ws.getD 6 0, ws.getD 7 0] =
        rootStatementWords (Blake3.Pure.digest b.1) b.2.1 := by
  obtain ⟨_, keyB₂, claimsB₂, proofB₂, hAcc₂, hStmt₂⟩ :=
    loweredStark_compressGL_sound_bn254 s₂.cert s₂.hAssert s₂.hsio s₂.hkio s₂.bridge
      s₂.hchLen s₂.hchkQual s₂.hnd s₂.hwrap s₂.href s₂.signed s₂.rooted s₂.outside
      s₂.arguments s₂.decoded s₂.callableId s₂.idOk s₂.names s₂.fixedMaps s₂.romWidths
      s₂.hndRom s₂.logBlowup s₂.extDegree s₂.romLayout s₂.traces s₂.hsat s₂.hrowsBound
      s₂.hbudget s₂.hromCap s₂.hromWidths s₂.hmemWidth s₂.hshaped s₂.hctxEmpty
  exact ⟨(keyB₂, claimsB₂, proofB₂), hAcc₂, hStmt₂⟩

/-- A stage-1 witness over Goldilocks comes with accepted `CompressWrap` bytes whose statement
words are the stage's public words. -/
theorem stage1_bytes_exist_goldilocks {ws : List Nat} (s₁ : IxccCompressWrapStageOfWords GLF ws) :
    ∃ b : List UInt8 × List UInt8 × List UInt8,
      CompressWrapAccepted 0 0 0 0 0 0 0 0
        (ws.getD 0 0) (ws.getD 1 0) (ws.getD 2 0) (ws.getD 3 0)
        (ws.getD 4 0) (ws.getD 5 0) (ws.getD 6 0) (ws.getD 7 0)
        (ofUInt8List b.1) (ofUInt8List b.2.1) (ofUInt8List b.2.2) ∧
      [ws.getD 0 0, ws.getD 1 0, ws.getD 2 0, ws.getD 3 0,
       ws.getD 4 0, ws.getD 5 0, ws.getD 6 0, ws.getD 7 0] =
        rootStatementWords (Blake3.Pure.digest b.1) b.2.1 := by
  obtain ⟨_, keyB₁, claimsB₁, proofB₁, hAcc₁, hStmt₁⟩ :=
    loweredStark_compressWrap_sound_goldilocks s₁.cert s₁.hAssert s₁.hsio s₁.hkio
      s₁.bridge s₁.hchLen s₁.hchkQual s₁.hnd s₁.hwrap s₁.href s₁.signed s₁.rooted
      s₁.outside s₁.arguments s₁.decoded s₁.callableId s₁.idOk s₁.names s₁.fixedMaps
      s₁.romWidths s₁.hndRom s₁.logBlowup s₁.extDegree s₁.romLayout s₁.traces s₁.hsat
      s₁.hrowsBound s₁.hbudget s₁.hromCap s₁.hromWidths s₁.hmemWidth s₁.hshaped s₁.hctxEmpty
  exact ⟨(keyB₁, claimsB₁, proofB₁), hAcc₁, hStmt₁⟩

/-! ## Extracted values of a run -/

/-- Data a stage-4 witness hands to stage 3: key and input bytes (policy, claims, proof). -/
abbrev Data4 := KzgWire.PackedKey × List UInt8 × List UInt8 × List UInt8

/-- Data a stage-3 witness hands to stage 2: key, key digest, stage index, input bytes. -/
abbrev Data3 := KzgWire.PackedKey × KzgWire.DigestWords × Nat × List UInt8 × List UInt8 × List UInt8

open Classical in
/-- A stage-4 witness for root claims `c` and its accepted input bytes, if one exists. -/
noncomputable def run4BN254 (P : ChainParamsBN254) (anchors : P.bp.G2 × P.bp.G2)
    (c : List UInt8) : Option Data4 :=
  if h : Nonempty (Stage4Wit P anchors c) then
    some ((Classical.choice h).key, Classical.choose (stage4_bytes_exist_bn254 P (Classical.choice h)))
  else none

theorem run4BN254_spec (P : ChainParamsBN254) {anchors : P.bp.G2 × P.bp.G2} {c : List UInt8}
    (h : Nonempty (Stage4Wit P anchors c)) :
    ∃ (s₄ : Stage4Wit P anchors c) (b : List UInt8 × List UInt8 × List UInt8),
      run4BN254 P anchors c = some (s₄.key, b) ∧
      (final4 P s₄.key c b).ok = 1 ∧
      bn254DeferredVal P.bp anchors (P.M.toG (final4 P s₄.key c b).a,
        P.M.toG (final4 P s₄.key c b).b) = 1 :=
  ⟨Classical.choice h, _, by unfold run4BN254; split <;> rfl,
    Classical.choose_spec (stage4_bytes_exist_bn254 P (Classical.choice h))⟩

/-- The stage-3 witness relation for stage-4 claims bytes `claimsB₄`: the stage-3 program with
witness `s₃` accepts input bytes `b₃` and outputs exactly the predecessor accumulator that
stage 4 reads from its claims. -/
def Carry43BN254 (P : ChainParamsBN254) (c : List UInt8) (claimsB₄ : List UInt8)
    (s₃ : Stage3Wit P c) (b₃ : List UInt8 × List UInt8 × List UInt8) : Prop :=
  (KzgPackedPure.stepV1 KzgWire.bn254CurveParams s₃.key s₃.keyDig P.cfg.policyDigest s₃.stage
      (P.stmt c) (uint8ListToByteList b₃.1) (uint8ListToByteList b₃.2.1)
      (uint8ListToByteList b₃.2.2)).ok = 1 ∧
  (P.M.toG (prevAccOf KzgWire.bn254CurveParams P.cfg (P.stmt c) claimsB₄).1,
   P.M.toG (prevAccOf KzgWire.bn254CurveParams P.cfg (P.stmt c) claimsB₄).2) =
  (P.M.toG (KzgPackedPure.stepV1 KzgWire.bn254CurveParams s₃.key s₃.keyDig P.cfg.policyDigest
      s₃.stage (P.stmt c) (uint8ListToByteList b₃.1) (uint8ListToByteList b₃.2.1)
      (uint8ListToByteList b₃.2.2)).a,
   P.M.toG (KzgPackedPure.stepV1 KzgWire.bn254CurveParams s₃.key s₃.keyDig P.cfg.policyDigest
      s₃.stage (P.stmt c) (uint8ListToByteList b₃.1) (uint8ListToByteList b₃.2.1)
      (uint8ListToByteList b₃.2.2)).b)

open Classical in
/-- The stage-3 witness and bytes extracted from stage-4 data, if they exist. -/
noncomputable def run3BN254 (P : ChainParamsBN254) (c : List UInt8) : Option Data4 → Option Data3
  | none => none
  | some (_, _, claimsB₄, _) =>
    if h : ∃ (s₃ : Stage3Wit P c) (b₃ : List UInt8 × List UInt8 × List UInt8),
        Carry43BN254 P c claimsB₄ s₃ b₃ then
      some ((Classical.choose h).key, (Classical.choose h).keyDig, (Classical.choose h).stage,
        Classical.choose (Classical.choose_spec h))
    else none

theorem run3BN254_spec (P : ChainParamsBN254) {c : List UInt8} {d : Option Data4}
    {key : KzgWire.PackedKey} {polB claimsB proofB : List UInt8}
    (hd : d = some (key, polB, claimsB, proofB))
    (h : ∃ (s₃ : Stage3Wit P c) (b₃ : List UInt8 × List UInt8 × List UInt8),
      Carry43BN254 P c claimsB s₃ b₃) :
    ∃ (s₃ : Stage3Wit P c) (b₃ : List UInt8 × List UInt8 × List UInt8),
      run3BN254 P c d = some (s₃.key, s₃.keyDig, s₃.stage, b₃) ∧ Carry43BN254 P c claimsB s₃ b₃ := by
  subst hd
  exact ⟨_, _, by simp only [run3BN254]; split <;> rfl,
    Classical.choose_spec (Classical.choose_spec h)⟩

open Classical in
/-- Accepted stage-2 bytes extracted from a stage-2 witness for root claims `c`. -/
noncomputable def run2BN254 (P : ChainParamsBN254) (c : List UInt8) :
    Option (List UInt8 × List UInt8 × List UInt8) :=
  if h : Nonempty (IxccCompressWrapStageOfWords Aiur.Library.Field.BN254.F (P.glWords c)) then
    some (Classical.choose (stage2_bytes_exist_bn254 (Classical.choice h)))
  else none

theorem run2BN254_spec (P : ChainParamsBN254) {c : List UInt8}
    (h : Nonempty (IxccCompressWrapStageOfWords Aiur.Library.Field.BN254.F (P.glWords c))) :
    ∃ b : List UInt8 × List UInt8 × List UInt8, run2BN254 P c = some b ∧
      CompressWrapAccepted 0 0 0 0 0 0 0 0
        ((P.glWords c).getD 0 0) ((P.glWords c).getD 1 0) ((P.glWords c).getD 2 0)
        ((P.glWords c).getD 3 0) ((P.glWords c).getD 4 0) ((P.glWords c).getD 5 0)
        ((P.glWords c).getD 6 0) ((P.glWords c).getD 7 0)
        (ofUInt8List b.1) (ofUInt8List b.2.1) (ofUInt8List b.2.2) ∧
      [(P.glWords c).getD 0 0, (P.glWords c).getD 1 0, (P.glWords c).getD 2 0,
       (P.glWords c).getD 3 0, (P.glWords c).getD 4 0, (P.glWords c).getD 5 0,
       (P.glWords c).getD 6 0, (P.glWords c).getD 7 0] =
        rootStatementWords (Blake3.Pure.digest b.1) b.2.1 :=
  ⟨_, by unfold run2BN254; split <;> rfl,
    Classical.choose_spec (stage2_bytes_exist_bn254 (Classical.choice h))⟩

open Classical in
/-- Accepted stage-1 bytes extracted from a Goldilocks stage-1 witness for root claims `c`. -/
noncomputable def run1 (P : ChainParamsBN254) (c : List UInt8) :
    Option (List UInt8 × List UInt8 × List UInt8) :=
  if h : Nonempty (IxccCompressWrapStageOfWords GLF (P.rootWords c)) then
    some (Classical.choose (stage1_bytes_exist_goldilocks (Classical.choice h)))
  else none

theorem run1_spec (P : ChainParamsBN254) {c : List UInt8}
    (h : Nonempty (IxccCompressWrapStageOfWords GLF (P.rootWords c))) :
    ∃ b : List UInt8 × List UInt8 × List UInt8, run1 P c = some b ∧
      CompressWrapAccepted 0 0 0 0 0 0 0 0
        ((P.rootWords c).getD 0 0) ((P.rootWords c).getD 1 0) ((P.rootWords c).getD 2 0)
        ((P.rootWords c).getD 3 0) ((P.rootWords c).getD 4 0) ((P.rootWords c).getD 5 0)
        ((P.rootWords c).getD 6 0) ((P.rootWords c).getD 7 0)
        (ofUInt8List b.1) (ofUInt8List b.2.1) (ofUInt8List b.2.2) ∧
      [(P.rootWords c).getD 0 0, (P.rootWords c).getD 1 0, (P.rootWords c).getD 2 0,
       (P.rootWords c).getD 3 0, (P.rootWords c).getD 4 0, (P.rootWords c).getD 5 0,
       (P.rootWords c).getD 6 0, (P.rootWords c).getD 7 0] =
        rootStatementWords (Blake3.Pure.digest b.1) b.2.1 :=
  ⟨_, by unfold run1; split <;> rfl,
    Classical.choose_spec (stage1_bytes_exist_goldilocks (Classical.choice h))⟩

/-! ## Stage arguments -/

/-- Statement of the stage-4 → stage-3 step: root claims and the stage-4 key, policy bytes and
claims bytes (absent when no stage-4 witness was extracted). -/
abbrev Stmt43 := List UInt8 × Option (KzgWire.PackedKey × List UInt8 × List UInt8)

/-- What stage 4 checks about the stage-3 proof `p`: `verifyAccumulatorV1` accepts, and both
the current pair (the packed-SHPLONK deferred pair of `p`) and the predecessor pair pass the
pairing check. -/
def Accept43BN254 (P : ChainParamsBN254) (anchors : P.bp.G2 × P.bp.G2) (x : Stmt43)
    (p : List UInt8) : Prop :=
  match x.2 with
  | none => False
  | some (key, polB, claimsB) =>
    (final4 P key x.1 (polB, claimsB, p)).ok = 1 ∧
    bn254DeferredVal P.bp anchors (P.M.toG (vrOf KzgWire.bn254CurveParams key claimsB p).a,
      P.M.toG (vrOf KzgWire.bn254CurveParams key claimsB p).b) = 1 ∧
    bn254DeferredVal P.bp anchors
      (P.M.toG (prevAccOf KzgWire.bn254CurveParams P.cfg (P.stmt x.1) claimsB).1,
       P.M.toG (prevAccOf KzgWire.bn254CurveParams P.cfg (P.stmt x.1) claimsB).2) = 1

/-- The stage-3 relation: a stage-3 witness whose output is the predecessor accumulator. -/
def Rel43BN254 (P : ChainParamsBN254) (x : Stmt43) : Prop :=
  match x.2 with
  | none => True
  | some (_, _, claimsB) =>
    ∃ (s₃ : Stage3Wit P x.1) (b₃ : List UInt8 × List UInt8 × List UInt8),
      Carry43BN254 P x.1 claimsB s₃ b₃

/-- The stage-4 → stage-3 step as an argument: the proof is the stage-3 proof bytes, the
representations are AGM polynomials for the `G1` points, the anchors are those of the setup. -/
def ks43BN254 {Ω : Type} (S : Setting Ω) (P : ChainParamsBN254) (anch : S.SRS → P.bp.G2 × P.bp.G2)
    (g : P.bp.G1) (τOf : Ω → BN254Fr) : KsSpec Ω where
  setting := S
  Stmt := Stmt43
  Proof := List UInt8
  Rep := KzgWire.G1Point → BN254Fr[X]
  Wit := Unit
  verify ω x p := Accept43BN254 P (anch (S.srs ω)) x p
  repValid ω o := ∀ Q, AgmRep P.M g (τOf ω) Q (o.2.2 Q)
  rel _ x _ := Rel43BN254 P x

/-- Statement of the stage-3 → stage-2 step: root claims and the stage-3 key, key digest, stage
index, policy and claims bytes. -/
abbrev Stmt32 :=
  List UInt8 × Option (KzgWire.PackedKey × KzgWire.DigestWords × Nat × List UInt8 × List UInt8)

/-- What stage 3 checks about the stage-2 proof `p`: `stepV1` accepts and the packed-SHPLONK
deferred pair passes the pairing check. -/
def Accept32BN254 (P : ChainParamsBN254) (anchors : P.bp.G2 × P.bp.G2) (x : Stmt32)
    (p : List UInt8) : Prop :=
  match x.2 with
  | none => False
  | some (key, kd, st, polB, claimsB) =>
    (KzgPackedPure.stepV1 KzgWire.bn254CurveParams key kd P.cfg.policyDigest st (P.stmt x.1)
      (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList p)).ok = 1 ∧
    bn254DeferredVal P.bp anchors (P.M.toG (vrOf KzgWire.bn254CurveParams key claimsB p).a,
      P.M.toG (vrOf KzgWire.bn254CurveParams key claimsB p).b) = 1

/-- The stage-2 relation: a compiled `CompressGL` witness over BN254 `Fr` on the terminal
statement words of the root claims. -/
def Rel32BN254 (P : ChainParamsBN254) (x : Stmt32) : Prop :=
  Nonempty (IxccCompressWrapStageOfWords Aiur.Library.Field.BN254.F (P.glWords x.1))

def ks32BN254 {Ω : Type} (S : Setting Ω) (P : ChainParamsBN254) (anch : S.SRS → P.bp.G2 × P.bp.G2)
    (g : P.bp.G1) (τOf : Ω → BN254Fr) : KsSpec Ω where
  setting := S
  Stmt := Stmt32
  Proof := List UInt8
  Rep := KzgWire.G1Point → BN254Fr[X]
  Wit := Unit
  verify ω x p := Accept32BN254 P (anch (S.srs ω)) x p
  repValid ω o := ∀ Q, AgmRep P.M g (τOf ω) Q (o.2.2 Q)
  rel _ x _ := Rel32BN254 P x

/-- What stage 2 checks about the stage-1 proof (two-layer policy): the wrap key digest is
pinned and `CompressWrapAccepted` holds on the wrap statement of the root claims. The
statement is `(root claims, wrap key bytes)`. -/
def Accept21 (P : ChainParamsBN254) (x : List UInt8 × List UInt8) (p : List UInt8) : Prop :=
  match P.pol with
  | .singleLayerDirect => False
  | .twoLayerWrap wp =>
    Blake3.Pure.digest x.2 = wp.wrapKeyDigest ∧
    CompressWrapAccepted 0 0 0 0 0 0 0 0
      ((wp.glStatementWords (P.rootWords x.1)).getD 0 0)
      ((wp.glStatementWords (P.rootWords x.1)).getD 1 0)
      ((wp.glStatementWords (P.rootWords x.1)).getD 2 0)
      ((wp.glStatementWords (P.rootWords x.1)).getD 3 0)
      ((wp.glStatementWords (P.rootWords x.1)).getD 4 0)
      ((wp.glStatementWords (P.rootWords x.1)).getD 5 0)
      ((wp.glStatementWords (P.rootWords x.1)).getD 6 0)
      ((wp.glStatementWords (P.rootWords x.1)).getD 7 0)
      (ofUInt8List x.2) (ofUInt8List (wp.claimsBytes (P.rootWords x.1))) (ofUInt8List p)

/-- The stage-1 relation: a compiled Goldilocks `CompressWrap` witness on the root words. -/
def Rel21 (P : ChainParamsBN254) (x : List UInt8 × List UInt8) : Prop :=
  Nonempty (IxccCompressWrapStageOfWords GLF (P.rootWords x.1))

/-- The stage-2 → stage-1 step (FRI over Goldilocks). -/
def ks21 {Ω : Type} (S : Setting Ω) (P : ChainParamsBN254) : KsSpec Ω where
  setting := S
  Stmt := List UInt8 × List UInt8
  Proof := List UInt8
  Rep := Unit
  Wit := Unit
  verify _ x p := Accept21 P x p
  repValid _ _ := True
  rel _ x _ := Rel21 P x

/-- What the outermost FRI stage checks about the root proof: the root key digest equals the
manifest pin and `CompressWrapAccepted` holds on the root statement of the claims. The
statement is `(root claims, root key bytes)`. -/
def AcceptRoot (P : ChainParamsBN254) (x : List UInt8 × List UInt8) (p : List UInt8) : Prop :=
  Blake3.Pure.digest x.2 = P.manifest.rootKeyPin ∧
  CompressWrapAccepted 0 0 0 0 0 0 0 0
    ((P.rootWords x.1).getD 0 0) ((P.rootWords x.1).getD 1 0) ((P.rootWords x.1).getD 2 0)
    ((P.rootWords x.1).getD 3 0) ((P.rootWords x.1).getD 4 0) ((P.rootWords x.1).getD 5 0)
    ((P.rootWords x.1).getD 6 0) ((P.rootWords x.1).getD 7 0)
    (ofUInt8List x.2) (ofUInt8List x.1) (ofUInt8List p)

/-- The root relation: an accepted `ix_aggr` tree whose root statement the claims bind. -/
def RelRoot (P : ChainParamsBN254) (x : List UInt8 × List UInt8) : Prop :=
  ∃ (rootStmt : _root_.Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address K
      Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry),
    Nonempty (AcceptedAggrTree P.sem P.batchClaim rootStmt) ∧ P.claimsBindStmt x.1 rootStmt

/-- The root step (FRI over Goldilocks, `ix_aggr` verifier). -/
def ksRoot {Ω : Type} (S : Setting Ω) (P : ChainParamsBN254) : KsSpec Ω where
  setting := S
  Stmt := List UInt8 × List UInt8
  Proof := List UInt8
  Rep := Unit
  Wit := Unit
  verify _ x p := AcceptRoot P x p
  repValid _ _ := True
  rel _ x _ := RelRoot P x

/-! ## Named stage assumptions -/

/-- Adversary classes for a stage argument `K`. -/
abbrev StageClass {Ω : Type} (K : KsSpec Ω) : Type := K.Adv → Prop

/-- **Named assumption (heuristic assumption about the concrete-hash verifier): the stage-4 →
stage-3 packed-SHPLONK step (BN254).**
What is extracted: for the stage-3 proof that stage 4 accepted (`verifyAccumulatorV1` and both
pairing checks), a compiled stage-3 witness (`IxccKzgStepV1Stage…`) and input bytes accepted by
`stepV1` under its key whose output accumulator is the predecessor stage 4 read
(`Carry43…`). The verifier is the pure port of the shipped stage-4 program with the concrete
BLAKE3 transcript; `ω` supplies only the setup anchors. Setting: algebraic group model over
the stage setup (representations `rep`), setup from a ceremony with one honest contributor.
For BN254 this Prop is derived (`ks43BN254_knowledgeSound`) from the proved `q`-DLOG pairing
step and the heuristic `ShplonkIopKnowledgeSound`. -/
def Stage43KnowledgeSoundBN254 {Ω : Type} [Fintype Ω] (S : Setting Ω) (P : ChainParamsBN254)
    (anch : S.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1) (τOf : Ω → BN254Fr)
    (𝒜 : StageClass (ks43BN254 S P anch g τOf)) (ε : ℝ) : Prop :=
  KnowledgeSoundAgainst (ks43BN254 S P anch g τOf) 𝒜 ε

/-- **Named assumption (heuristic assumption about the concrete-hash verifier): the stage-3 →
stage-2 packed-SHPLONK step (BN254).**
What is extracted: for the stage-2 proof that stage 3 accepted (`stepV1` and the pairing check
of its deferred pair), a compiled `CompressGL` witness over the scalar field on the terminal
statement words of the root claims. Verifier and setting as `Stage43KnowledgeSound…`; derived
for BN254 by `ks32BN254_knowledgeSound`. -/
def Stage32KnowledgeSoundBN254 {Ω : Type} [Fintype Ω] (S : Setting Ω) (P : ChainParamsBN254)
    (anch : S.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1) (τOf : Ω → BN254Fr)
    (𝒜 : StageClass (ks32BN254 S P anch g τOf)) (ε : ℝ) : Prop :=
  KnowledgeSoundAgainst (ks32BN254 S P anch g τOf) 𝒜 ε

/-- **Named assumption (heuristic assumption about the concrete-hash verifier): the stage-2 →
stage-1 FRI step (two-layer policy).**
What is extracted: for the `CompressWrap` proof stage 2 accepted on the wrap statement under the
pinned wrap key, a compiled Goldilocks `CompressWrap` witness on the root statement words.
The verifier is the pure port of the stage-2 program's STARK verifier with the concrete BLAKE3
transcript, run inside the stage-2 circuit. CertiFRI's random-oracle theorem covers a natively
verified proof only and does not apply; its single-proof figure is a heuristic estimate of
`ε` for adversaries of the class `𝒜`. -/
def Stage21KnowledgeSound {Ω : Type} [Fintype Ω] (S : Setting Ω) (P : ChainParamsBN254)
    (𝒜 : StageClass (ks21 S P)) (ε : ℝ) : Prop :=
  KnowledgeSoundAgainst (ks21 S P) 𝒜 ε

/-- **Named assumption (heuristic assumption about the concrete-hash verifier): the root FRI
step.**
What is extracted: for the root `CompressWrap` proof accepted under the pinned root key on the
root statement of `c`, an accepted `ix_aggr` tree whose root statement `c` binds. Verifier and
heuristic estimate as `Stage21KnowledgeSound`. The truth of the root statement rests on this
assumption. -/
def RootKnowledgeSound {Ω : Type} [Fintype Ω] (S : Setting Ω) (P : ChainParamsBN254)
    (𝒜 : StageClass (ksRoot S P)) (ε : ℝ) : Prop :=
  KnowledgeSoundAgainst (ksRoot S P) 𝒜 ε

/-! ## Outputs of the composed adversaries (as functions of setup anchors and root claims) -/

def stmt43Of (P : ChainParamsBN254) (anchors : P.bp.G2 × P.bp.G2) (c : List UInt8) : Stmt43 :=
  (c, (run4BN254 P anchors c).map fun d => (d.1, d.2.1, d.2.2.1))

def proof43Of (P : ChainParamsBN254) (anchors : P.bp.G2 × P.bp.G2) (c : List UInt8) :
    List UInt8 :=
  (run4BN254 P anchors c).elim [] fun d => d.2.2.2

noncomputable def d3Of (P : ChainParamsBN254) (anchors : P.bp.G2 × P.bp.G2) (c : List UInt8) :
    Option Data3 :=
  run3BN254 P c (run4BN254 P anchors c)

def stmt32Of (P : ChainParamsBN254) (anchors : P.bp.G2 × P.bp.G2) (c : List UInt8) : Stmt32 :=
  (c, (d3Of P anchors c).map fun d => (d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1))

def proof32Of (P : ChainParamsBN254) (anchors : P.bp.G2 × P.bp.G2) (c : List UInt8) :
    List UInt8 :=
  (d3Of P anchors c).elim [] fun d => d.2.2.2.2.2

def stmt21Of (P : ChainParamsBN254) (c : List UInt8) : List UInt8 × List UInt8 :=
  (c, (run2BN254 P c).elim [] fun b => b.1)

def proof21Of (P : ChainParamsBN254) (c : List UInt8) : List UInt8 :=
  (run2BN254 P c).elim [] fun b => b.2.2

/-- Root key and proof bytes of the run: from stage 2 (single layer) or stage 1 (two layers). -/
def rootBytesOf (P : ChainParamsBN254) (c : List UInt8) : List UInt8 × List UInt8 :=
  match P.pol with
  | .singleLayerDirect => ((run2BN254 P c).elim [] fun b => b.1, (run2BN254 P c).elim [] fun b => b.2.2)
  | .twoLayerWrap _ => ((run1 P c).elim [] fun b => b.1, (run1 P c).elim [] fun b => b.2.2)

/-- The policy-byte pair a stage hands to the in-circuit BLAKE3 against the manifest policy. -/
def policyPair (P : ChainParamsBN254) (polB : List UInt8) : KzgWire.ByteList × KzgWire.ByteList :=
  (uint8ListToByteList (chainPolicyToCert (KzgWire.readChainPolicy (uint8ListToByteList polB)).policy).encode,
   uint8ListToByteList P.manifest.policy.encode)

/-- The policy-byte pairs of the run (stages 4 and 3). -/
noncomputable def kzgPairsOf (P : ChainParamsBN254) (anchors : P.bp.G2 × P.bp.G2) (c : List UInt8) :
    List (KzgWire.ByteList × KzgWire.ByteList) :=
  ((run4BN254 P anchors c).elim [] fun d => [policyPair P d.2.1]) ++
    ((d3Of P anchors c).elim [] fun d => [policyPair P d.2.2.2.1])

/-- The `CompressWrap` statement preimage of a key digest and claims bytes. -/
def cwPre (k : Vector UInt8 32) (cl : List UInt8) : List UInt8 :=
  compressWrapPreimage k.toList (Blake3.Pure.digest cl).toList

/-- Statement-preimage and claims pairs between accepted bytes `(kb, cb)` and the expected key
digest `k` and claims `cl`, in both orders. -/
def wrapPairs (kb cb : List UInt8) (k : Vector UInt8 32) (cl : List UInt8) :
    List (List UInt8 × List UInt8) :=
  [(cwPre (Blake3.Pure.digest kb) cb, cwPre k cl), (cwPre k cl, cwPre (Blake3.Pure.digest kb) cb),
   (cb, cl), (cl, cb)]

/-- The BLAKE3 pairs of the run (stage 2, and stage 1 under the two-layer policy). -/
noncomputable def blakePairsOf (P : ChainParamsBN254) (c : List UInt8) :
    List (List UInt8 × List UInt8) :=
  match P.pol with
  | .singleLayerDirect =>
    (run2BN254 P c).elim [] fun b => wrapPairs b.1 b.2.1 P.manifest.rootKeyPin c
  | .twoLayerWrap wp =>
    ((run2BN254 P c).elim [] fun b =>
      wrapPairs b.1 b.2.1 wp.wrapKeyDigest (wp.claimsBytes (P.rootWords c))) ++
    ((run1 P c).elim [] fun b => wrapPairs b.1 b.2.1 P.manifest.rootKeyPin c)

/-- The stage-4 fold query of the run. -/
noncomputable def foldQueryOf (P : ChainParamsBN254) (anchors : P.bp.G2 × P.bp.G2)
    (c : List UInt8) : Option FoldQuery :=
  (run4BN254 P anchors c).map fun d =>
    { tr := (vrOf KzgWire.bn254CurveParams d.1 d.2.2.1 d.2.2.2).transcript
      policyDigest := P.cfg.policyDigest
      statementDigest := P.stmt c
      stage := P.cfg.stage
      keyDigest := P.cfg.keyDigest
      prevA := (prevAccOf KzgWire.bn254CurveParams P.cfg (P.stmt c) d.2.2.1).1
      prevB := (prevAccOf KzgWire.bn254CurveParams P.cfg (P.stmt c) d.2.2.1).2
      curA := (vrOf KzgWire.bn254CurveParams d.1 d.2.2.1 d.2.2.2).a
      curB := (vrOf KzgWire.bn254CurveParams d.1 d.2.2.1 d.2.2.2).b }

/-! ## The chain conclusion for one run -/

/-- The chain conclusion for root claims `c` and setup anchors: stage 4 (key-bound
`verifyAccumulatorV1`, manifest policy, `affine-u80` output), stage 3 (key-bound `stepV1`,
manifest policy), stage 2 (`CompressWrapAccepted` on the terminal words), stage 1 (two-layer:
`CompressWrapAccepted` on the root words under the pinned root key) and, under a root key whose
digest is the manifest pin, an accepted `ix_aggr` tree whose root statement `c` binds. -/
def L3RunConclusionBN254 (P : ChainParamsBN254) (anchors : P.bp.G2 × P.bp.G2) (c : List UInt8) :
    Prop :=
  (∃ (s₄ : Stage4Wit P anchors c) (polB₄ claimsB₄ proofB₄ : List UInt8),
    (extractWidthROM s₄.romWidths s₄.romLayout
      (romTracesOf s₄.callableId s₄.cert.plan s₄.fixedMaps s₄.logBlowup s₄.traces)).Valid ∧
    chainPolicyToCert (KzgWire.readChainPolicy (uint8ListToByteList polB₄)).policy =
      P.manifest.policy ∧
    KzgWire.seedBindsPackedKey KzgWire.bn254CurveParams s₄.key.seed s₄.key.circuits s₄.key.fixed = 1 ∧
    KzgWire.fListLen (final4 P s₄.key c (polB₄, claimsB₄, proofB₄)).affineWords =
      aiurTerminalOutputsBN254) ∧
  (∃ (s₃ : Stage3Wit P c) (polB₃ : List UInt8),
    (extractWidthROM s₃.romWidths s₃.romLayout
      (romTracesOf s₃.callableId s₃.cert.plan s₃.fixedMaps s₃.logBlowup s₃.traces)).Valid ∧
    chainPolicyToCert (KzgWire.readChainPolicy (uint8ListToByteList polB₃)).policy =
      P.manifest.policy ∧
    KzgWire.seedBindsPackedKey KzgWire.bn254CurveParams s₃.key.seed s₃.key.circuits s₃.key.fixed = 1) ∧
  (∃ keyB₂ claimsB₂ proofB₂ : List UInt8,
    CompressWrapAccepted 0 0 0 0 0 0 0 0
      ((P.glWords c).getD 0 0) ((P.glWords c).getD 1 0) ((P.glWords c).getD 2 0)
      ((P.glWords c).getD 3 0) ((P.glWords c).getD 4 0) ((P.glWords c).getD 5 0)
      ((P.glWords c).getD 6 0) ((P.glWords c).getD 7 0)
      (ofUInt8List keyB₂) (ofUInt8List claimsB₂) (ofUInt8List proofB₂)) ∧
  (P.pol.whenTwoLayer fun _ =>
    ∃ keyB₁ proofB₁ : List UInt8,
      Blake3.Pure.digest keyB₁ = P.manifest.rootKeyPin ∧
      CompressWrapAccepted 0 0 0 0 0 0 0 0
        ((P.rootWords c).getD 0 0) ((P.rootWords c).getD 1 0) ((P.rootWords c).getD 2 0)
        ((P.rootWords c).getD 3 0) ((P.rootWords c).getD 4 0) ((P.rootWords c).getD 5 0)
        ((P.rootWords c).getD 6 0) ((P.rootWords c).getD 7 0)
        (ofUInt8List keyB₁) (ofUInt8List c) (ofUInt8List proofB₁)) ∧
  ∃ (rootKeyBytes : List UInt8)
    (rootStmt : _root_.Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address K
      Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry),
    Blake3.Pure.digest rootKeyBytes = P.manifest.rootKeyPin ∧
    Nonempty (AcceptedAggrTree P.sem P.batchClaim rootStmt) ∧ P.claimsBindStmt c rootStmt

/-- The conjuncts of `L3RunConclusionBN254` below the root: stage 4, stage 3, stage 2 and, under
the two-layer policy, stage 1. -/
def L3RunNonRootConclusionBN254 (P : ChainParamsBN254) (anchors : P.bp.G2 × P.bp.G2)
    (c : List UInt8) : Prop :=
  (∃ (s₄ : Stage4Wit P anchors c) (polB₄ claimsB₄ proofB₄ : List UInt8),
    (extractWidthROM s₄.romWidths s₄.romLayout
      (romTracesOf s₄.callableId s₄.cert.plan s₄.fixedMaps s₄.logBlowup s₄.traces)).Valid ∧
    chainPolicyToCert (KzgWire.readChainPolicy (uint8ListToByteList polB₄)).policy =
      P.manifest.policy ∧
    KzgWire.seedBindsPackedKey KzgWire.bn254CurveParams s₄.key.seed s₄.key.circuits s₄.key.fixed = 1 ∧
    KzgWire.fListLen (final4 P s₄.key c (polB₄, claimsB₄, proofB₄)).affineWords =
      aiurTerminalOutputsBN254) ∧
  (∃ (s₃ : Stage3Wit P c) (polB₃ : List UInt8),
    (extractWidthROM s₃.romWidths s₃.romLayout
      (romTracesOf s₃.callableId s₃.cert.plan s₃.fixedMaps s₃.logBlowup s₃.traces)).Valid ∧
    chainPolicyToCert (KzgWire.readChainPolicy (uint8ListToByteList polB₃)).policy =
      P.manifest.policy ∧
    KzgWire.seedBindsPackedKey KzgWire.bn254CurveParams s₃.key.seed s₃.key.circuits s₃.key.fixed = 1) ∧
  (∃ keyB₂ claimsB₂ proofB₂ : List UInt8,
    CompressWrapAccepted 0 0 0 0 0 0 0 0
      ((P.glWords c).getD 0 0) ((P.glWords c).getD 1 0) ((P.glWords c).getD 2 0)
      ((P.glWords c).getD 3 0) ((P.glWords c).getD 4 0) ((P.glWords c).getD 5 0)
      ((P.glWords c).getD 6 0) ((P.glWords c).getD 7 0)
      (ofUInt8List keyB₂) (ofUInt8List claimsB₂) (ofUInt8List proofB₂)) ∧
  (P.pol.whenTwoLayer fun _ =>
    ∃ keyB₁ proofB₁ : List UInt8,
      Blake3.Pure.digest keyB₁ = P.manifest.rootKeyPin ∧
      CompressWrapAccepted 0 0 0 0 0 0 0 0
        ((P.rootWords c).getD 0 0) ((P.rootWords c).getD 1 0) ((P.rootWords c).getD 2 0)
        ((P.rootWords c).getD 3 0) ((P.rootWords c).getD 4 0) ((P.rootWords c).getD 5 0)
        ((P.rootWords c).getD 6 0) ((P.rootWords c).getD 7 0)
        (ofUInt8List keyB₁) (ofUInt8List c) (ofUInt8List proofB₁))

/-- The non-root conjuncts, an accepted root proof under key bytes `rk` and the root relation
for `(c, rk)` give the chain conclusion. -/
theorem l3RunConclusionBN254_of_root (P : ChainParamsBN254) {anchors : P.bp.G2 × P.bp.G2}
    {c rk rp : List UInt8} (hS : L3RunNonRootConclusionBN254 P anchors c)
    (hacc : AcceptRoot P (c, rk) rp) (hrel : RelRoot P (c, rk)) :
    L3RunConclusionBN254 P anchors c := by
  obtain ⟨h4, h3, h2, h1⟩ := hS
  obtain ⟨rootStmt, ht, hBind⟩ := hrel
  exact ⟨h4, h3, h2, h1, rk, rootStmt, hacc.1, ht, hBind⟩

/-! ## Deterministic core: no stage failure and no escape on a run gives the conclusion -/

theorem vector32_eq_of_list_eq {v₁ v₂ : Vector UInt8 32} (h : v₁.toList = v₂.toList) :
    v₁ = v₂ :=
  Vector.ext fun i hi => by
    have := congrArg (fun l => l[i]?) h
    simpa [Vector.getElem?_toList, hi] using this

theorem list_eq_eight_getD {ws : List Nat} (hlen : ws.length = 8) :
    [ws.getD 0 0, ws.getD 1 0, ws.getD 2 0, ws.getD 3 0,
     ws.getD 4 0, ws.getD 5 0, ws.getD 6 0, ws.getD 7 0] = ws := by
  rcases ws with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen ⊢

/-- A pair of accepted `CompressWrap` bytes whose statement equals the expected statement
`H(domain ‖ k ‖ H(cl))`: either the key digest is `k` and the claims are `cl`, or one of
`wrapPairs` is a BLAKE3 collision. -/
theorem wrap_binds_or_pair {kb cb : List UInt8} {k : Vector UInt8 32} {cl : List UInt8}
    (h : packBytes32ToU32Words (compressWrapStatementDigest k.toList (Blake3.Pure.digest cl).toList).toList =
      rootStatementWords (Blake3.Pure.digest kb) cb) :
    (∃ p ∈ wrapPairs kb cb k cl, Blake3Collision p.1 p.2) ∨
      (Blake3.Pure.digest kb = k ∧ cb = cl) := by
  simp only [rootStatementWords, rootStatementDigest] at h
  have hDigList := packBytes32ToU32Words_injective (by simp) (by simp) h
  have hDig := vector32_eq_of_list_eq hDigList
  rcases compressWrap_statement_binds_root_or_collision (by simp) (by simp) hDig with
    hCol | ⟨hKList, hCList⟩
  · exact Or.inl ⟨(cwPre k cl, cwPre (Blake3.Pure.digest kb) cb), by simp [wrapPairs], hCol⟩
  · have hK : Blake3.Pure.digest kb = k := (vector32_eq_of_list_eq hKList).symm
    have hC : Blake3.Pure.digest cl = Blake3.Pure.digest cb := vector32_eq_of_list_eq hCList
    by_cases hcb : cb = cl
    · exact Or.inr ⟨hK, hcb⟩
    · exact Or.inl ⟨(cb, cl), by simp [wrapPairs], hcb, hC.symm⟩

/-- The failure events of a run, as predicates of the setup anchors and the root claims. -/
def Fail43 (P : ChainParamsBN254) (anchors : P.bp.G2 × P.bp.G2) (c : List UInt8) : Prop :=
  Accept43BN254 P anchors (stmt43Of P anchors c) (proof43Of P anchors c) ∧
    ¬ Rel43BN254 P (stmt43Of P anchors c)

def Fail32 (P : ChainParamsBN254) (anchors : P.bp.G2 × P.bp.G2) (c : List UInt8) : Prop :=
  Accept32BN254 P anchors (stmt32Of P anchors c) (proof32Of P anchors c) ∧
    ¬ Rel32BN254 P (stmt32Of P anchors c)

def Fail21 (P : ChainParamsBN254) (c : List UInt8) : Prop :=
  Accept21 P (stmt21Of P c) (proof21Of P c) ∧ ¬ Rel21 P (stmt21Of P c)

def FailRoot (P : ChainParamsBN254) (c : List UInt8) : Prop :=
  AcceptRoot P (c, (rootBytesOf P c).1) (rootBytesOf P c).2 ∧ ¬ RelRoot P (c, (rootBytesOf P c).1)

def RunKzgCollision (P : ChainParamsBN254) (anchors : P.bp.G2 × P.bp.G2) (c : List UInt8) : Prop :=
  ∃ p ∈ kzgPairsOf P anchors c, KzgBlake3Collision p.1 p.2

def RunBlake3Collision (P : ChainParamsBN254) (c : List UInt8) : Prop :=
  ∃ p ∈ blakePairsOf P c, Blake3Collision p.1 p.2

def RunFoldBad (P : ChainParamsBN254) (anchors : P.bp.G2 × P.bp.G2) (c : List UInt8) : Prop :=
  ∃ x, foldQueryOf P anchors c = some x ∧ FoldBadBN254 P.bp P.M anchors x

/-- **Deterministic core of the run chain up to the root (BN254).** For root claims `c` with a
stage-4 witness, if no stage step below the root fails and no escape event occurs on the values
extracted from that witness, the non-root conjuncts of the chain conclusion hold and the root
proof of the run (`rootBytesOf`) is accepted under its key bytes on `c`. -/
theorem run_chain_core_to_root_bn254 {sha256 : List UInt8 → List UInt8} (P : ChainParamsBN254)
    (hPinned : ManifestPinned sha256 P.manifest)
    (hCfgPol : P.cfg.policyDigest =
      KzgWire.blake3HashWords (uint8ListToByteList P.manifest.policy.encode))
    (anchors : P.bp.G2 × P.bp.G2) (c : List UInt8)
    (h4 : Nonempty (Stage4Wit P anchors c))
    (n43 : ¬ Fail43 P anchors c) (n32 : ¬ Fail32 P anchors c) (n21 : ¬ Fail21 P c)
    (nK : ¬ RunKzgCollision P anchors c)
    (nB : ¬ RunBlake3Collision P c) (nF : ¬ RunFoldBad P anchors c) :
    L3RunNonRootConclusionBN254 P anchors c ∧
      AcceptRoot P (c, (rootBytesOf P c).1) (rootBytesOf P c).2 := by
  have ⟨hfrPos, hfrLt⟩ := bn254CurveParams_frMod_bounds
  -- Stage 4
  obtain ⟨s₄, ⟨polB₄', claimsB₄', proofB₄'⟩, hd4, hAcc₄, hTerm₄⟩ := run4BN254_spec P h4
  have hAcc₄' : (KzgPackedPure.verifyAccumulatorV1 KzgWire.bn254CurveParams P.cfg s₄.key
      (P.lo c) (P.hi c) (uint8ListToByteList polB₄') (uint8ListToByteList claimsB₄')
      (uint8ListToByteList proofB₄')).ok = 1 := hAcc₄
  have hTerm₄' : bn254DeferredVal P.bp anchors
      (P.M.toG (KzgPackedPure.verifyAccumulatorV1 KzgWire.bn254CurveParams P.cfg s₄.key
        (P.lo c) (P.hi c) (uint8ListToByteList polB₄') (uint8ListToByteList claimsB₄')
        (uint8ListToByteList proofB₄')).a,
       P.M.toG (KzgPackedPure.verifyAccumulatorV1 KzgWire.bn254CurveParams P.cfg s₄.key
        (P.lo c) (P.hi c) (uint8ListToByteList polB₄') (uint8ListToByteList claimsB₄')
        (uint8ListToByteList proofB₄')).b) = 1 := hTerm₄
  obtain ⟨hrom₄, _⟩ :=
    loweredStark_kzgPacked_sound_bn254 s₄.cert s₄.hAssert s₄.hsio s₄.hkio s₄.bridge s₄.hchkQual
      s₄.hnd s₄.hwrap P.M anchors s₄.hSpec s₄.signed s₄.rooted s₄.outside
      s₄.arguments s₄.decoded s₄.callableId s₄.idOk s₄.names s₄.fixedMaps s₄.romWidths s₄.hndRom
      s₄.logBlowup s₄.extDegree s₄.romLayout s₄.traces s₄.hsat s₄.hrowsBound s₄.hbudget s₄.hromCap
      s₄.hromWidths s₄.hmemWidth s₄.hshaped s₄.hctxEmpty
  obtain ⟨_, _, _, _, hPolHash₄, hppOk₄, _, _, _, hpAV₄, hpBV₄, _, hvrOk₄, hfdOk₄, hpairEq₄, haffEq₄⟩ :=
    verifyAccumulatorV1_sound hAcc₄'
  have hpolS₄ := readChainPolicy_sound hppOk₄
  have hpolEnc₄' : (chainPolicyToCert (KzgWire.readChainPolicy (uint8ListToByteList polB₄')).policy).encode = polB₄' := by
    rw [hpolS₄.2.2.2.2.2.2.2.2.2.2]; exact byteListToUInt8List_uint8ListToByteList polB₄'
  have hPolDigEq₄ : KzgWire.blake3HashWords (uint8ListToByteList
      (chainPolicyToCert (KzgWire.readChainPolicy (uint8ListToByteList polB₄')).policy).encode) =
      KzgWire.blake3HashWords (uint8ListToByteList P.manifest.policy.encode) := by
    rw [hpolEnc₄', hPolHash₄, hCfgPol]
  rcases kzg_policyDigest_binds_or_collision hpolS₄.2.2.2.2.2.2.2.2.2.1 hPinned.policy_wf hPolDigEq₄ with
    hColPol₄ | hPolEq₄
  · exact (nK ⟨policyPair P polB₄', by unfold kzgPairsOf; rw [hd4]; simp, hColPol₄⟩).elim
  obtain ⟨hkb₄', hvraV₄, hvrbV₄, _⟩ :=
    verifyPacked_shplonk_sound P.M.toG1GroupModel P.M.valid_of_g1Valid hfrPos hfrLt hvrOk₄
  obtain ⟨_, _, hfdaV₄, hfdbV₄, hfdStep₄⟩ :=
    foldAccumulator_sound_bn254 P.M (P.M.valid_of_g1Valid _ hpAV₄) (P.M.valid_of_g1Valid _ hpBV₄)
      hvraV₄ hvrbV₄ hfdOk₄
  obtain ⟨hpa₄, hpb₄⟩ := Prod.mk.inj hpairEq₄
  have haffS₄ := encodeAffinePairWords_bn254_sound
    (P.M.g1Valid_of_valid _ hfdaV₄) (P.M.g1Valid_of_valid _ hfdbV₄)
  -- The fold: no bad weight on the run, so the current and predecessor pairs both pass.
  have hFoldEq := hfdStep₄
  rw [← hpa₄, ← hpb₄] at hFoldEq
  have hFold1 := hTerm₄'
  rw [hFoldEq] at hFold1
  have hx : foldQueryOf P anchors c = some
      { tr := (vrOf KzgWire.bn254CurveParams s₄.key claimsB₄' proofB₄').transcript
        policyDigest := P.cfg.policyDigest
        statementDigest := P.stmt c
        stage := P.cfg.stage
        keyDigest := P.cfg.keyDigest
        prevA := (prevAccOf KzgWire.bn254CurveParams P.cfg (P.stmt c) claimsB₄').1
        prevB := (prevAccOf KzgWire.bn254CurveParams P.cfg (P.stmt c) claimsB₄').2
        curA := (vrOf KzgWire.bn254CurveParams s₄.key claimsB₄' proofB₄').a
        curB := (vrOf KzgWire.bn254CurveParams s₄.key claimsB₄' proofB₄').b } := by
    unfold foldQueryOf; rw [hd4]; rfl
  have hBoth : bn254DeferredVal P.bp anchors
        (P.M.toG (vrOf KzgWire.bn254CurveParams s₄.key claimsB₄' proofB₄').a,
         P.M.toG (vrOf KzgWire.bn254CurveParams s₄.key claimsB₄' proofB₄').b) = 1 ∧
      bn254DeferredVal P.bp anchors
        (P.M.toG (prevAccOf KzgWire.bn254CurveParams P.cfg (P.stmt c) claimsB₄').1,
         P.M.toG (prevAccOf KzgWire.bn254CurveParams P.cfg (P.stmt c) claimsB₄').2) = 1 := by
    by_contra hnot
    exact nF ⟨_, hx, hFold1, hnot⟩
  -- Stage 4 → stage 3
  have hR43 : Rel43BN254 P (stmt43Of P anchors c) := by
    by_contra hn
    refine n43 ⟨?_, hn⟩
    unfold stmt43Of proof43Of
    rw [hd4]
    exact ⟨hAcc₄, hBoth.1, hBoth.2⟩
  have hR43' : ∃ (s₃ : Stage3Wit P c) (b₃ : List UInt8 × List UInt8 × List UInt8),
      Carry43BN254 P c claimsB₄' s₃ b₃ := by
    unfold stmt43Of at hR43; rw [hd4] at hR43; exact hR43
  obtain ⟨s₃, ⟨polB₃', claimsB₃', proofB₃'⟩, hd3, hStepOk₃, hcarry⟩ := run3BN254_spec P hd4 hR43'
  have hStepOk₃' : (KzgPackedPure.stepV1 KzgWire.bn254CurveParams s₃.key s₃.keyDig P.cfg.policyDigest
      s₃.stage (P.stmt c) (uint8ListToByteList polB₃') (uint8ListToByteList claimsB₃')
      (uint8ListToByteList proofB₃')).ok = 1 := hStepOk₃
  have hcarry' : (P.M.toG (prevAccOf KzgWire.bn254CurveParams P.cfg (P.stmt c) claimsB₄').1,
      P.M.toG (prevAccOf KzgWire.bn254CurveParams P.cfg (P.stmt c) claimsB₄').2) =
      (P.M.toG (KzgPackedPure.stepV1 KzgWire.bn254CurveParams s₃.key s₃.keyDig P.cfg.policyDigest
        s₃.stage (P.stmt c) (uint8ListToByteList polB₃') (uint8ListToByteList claimsB₃')
        (uint8ListToByteList proofB₃')).a,
       P.M.toG (KzgPackedPure.stepV1 KzgWire.bn254CurveParams s₃.key s₃.keyDig P.cfg.policyDigest
        s₃.stage (P.stmt c) (uint8ListToByteList polB₃') (uint8ListToByteList claimsB₃')
        (uint8ListToByteList proofB₃')).b) := hcarry
  obtain ⟨hrom₃, _⟩ :=
    loweredStark_kzgPacked_stepV1_sound_bn254 s₃.cert s₃.hAssert s₃.hsio s₃.hkio s₃.bridge
      s₃.hchkQual s₃.hnd s₃.hwrap P.M s₃.hSpec s₃.signed s₃.rooted s₃.outside s₃.arguments
      s₃.decoded s₃.callableId s₃.idOk s₃.names s₃.fixedMaps s₃.romWidths s₃.hndRom
      s₃.logBlowup s₃.extDegree s₃.romLayout s₃.traces s₃.hsat s₃.hrowsBound s₃.hbudget
      s₃.hromCap s₃.hromWidths s₃.hmemWidth s₃.hshaped s₃.hctxEmpty
  obtain ⟨_, _, _, hPolHash₃', hppOk₃', _, _, _, _, hvrOk₃', hfdOk₃', hpairEq₃'⟩ := stepV1_sound hStepOk₃'
  have hpolS₃' := readChainPolicy_sound hppOk₃'
  have hpolEnc₃' : (chainPolicyToCert (KzgWire.readChainPolicy (uint8ListToByteList polB₃')).policy).encode = polB₃' := by
    rw [hpolS₃'.2.2.2.2.2.2.2.2.2.2]; exact byteListToUInt8List_uint8ListToByteList polB₃'
  have hPolDigEq₃ : KzgWire.blake3HashWords (uint8ListToByteList
      (chainPolicyToCert (KzgWire.readChainPolicy (uint8ListToByteList polB₃')).policy).encode) =
      KzgWire.blake3HashWords (uint8ListToByteList P.manifest.policy.encode) := by
    rw [hpolEnc₃', hPolHash₃', hCfgPol]
  rcases kzg_policyDigest_binds_or_collision hpolS₃'.2.2.2.2.2.2.2.2.2.1 hPinned.policy_wf hPolDigEq₃ with
    hColPol₃ | hPolEq₃
  · exact (nK ⟨policyPair P polB₃', by
      unfold kzgPairsOf; rw [show d3Of P anchors c = _ from hd3, hd4]; simp, hColPol₃⟩).elim
  obtain ⟨hkb₃', hvraV₃', hvrbV₃', _⟩ :=
    verifyPacked_shplonk_sound P.M.toG1GroupModel P.M.valid_of_g1Valid hfrPos hfrLt hvrOk₃'
  obtain ⟨_, _, _, _, hfdStep₃'⟩ :=
    foldAccumulator_sound_bn254 P.M P.M.valid_inf P.M.valid_inf hvraV₃' hvrbV₃' hfdOk₃'
  obtain ⟨hpa₃', hpb₃'⟩ := Prod.mk.inj hpairEq₃'
  have hCur1One : bn254DeferredVal P.bp anchors
      (P.M.toG (vrOf KzgWire.bn254CurveParams s₃.key claimsB₃' proofB₃').a,
       P.M.toG (vrOf KzgWire.bn254CurveParams s₃.key claimsB₃' proofB₃').b) = 1 := by
    have h1 := hBoth.2
    rw [hcarry', hpa₃', hpb₃', hfdStep₃', P.M.toG_inf,
      bn254DeferredVal_foldStep, bn254DeferredVal_zero, one_pow, mul_one] at h1
    exact h1
  -- Stage 3 → stage 2
  have hR32 : Rel32BN254 P (stmt32Of P anchors c) := by
    by_contra hn
    refine n32 ⟨?_, hn⟩
    unfold stmt32Of proof32Of
    rw [show d3Of P anchors c = _ from hd3]
    exact ⟨hStepOk₃', hCur1One⟩
  have hR32' : Nonempty (IxccCompressWrapStageOfWords Aiur.Library.Field.BN254.F (P.glWords c)) := hR32
  obtain ⟨⟨keyB₂, claimsB₂, proofB₂⟩, hd2, hAcc₂, hStmt₂⟩ := run2BN254_spec P hR32'
  have hGlLen : (P.glWords c).length = 8 :=
    P.pol.terminalStatementWords_length P.manifest.rootKeyPin c
  replace hStmt₂ := (list_eq_eight_getD hGlLen).symm.trans hStmt₂
  have hStage4 : ∃ (s₄ : Stage4Wit P anchors c) (polB₄ claimsB₄ proofB₄ : List UInt8),
      (extractWidthROM s₄.romWidths s₄.romLayout
        (romTracesOf s₄.callableId s₄.cert.plan s₄.fixedMaps s₄.logBlowup s₄.traces)).Valid ∧
      chainPolicyToCert (KzgWire.readChainPolicy (uint8ListToByteList polB₄)).policy =
        P.manifest.policy ∧
      KzgWire.seedBindsPackedKey KzgWire.bn254CurveParams s₄.key.seed s₄.key.circuits s₄.key.fixed = 1 ∧
      KzgWire.fListLen (KzgPackedPure.verifyAccumulatorV1 KzgWire.bn254CurveParams P.cfg s₄.key
        (P.lo c) (P.hi c) (uint8ListToByteList polB₄) (uint8ListToByteList claimsB₄)
        (uint8ListToByteList proofB₄)).affineWords = aiurTerminalOutputsBN254 :=
    ⟨s₄, polB₄', claimsB₄', proofB₄', hrom₄, hPolEq₄, hkb₄',
      by rw [haffEq₄, hpa₄, hpb₄]; exact haffS₄.1⟩
  have hStage3 : ∃ (s₃ : Stage3Wit P c) (polB₃ : List UInt8),
      (extractWidthROM s₃.romWidths s₃.romLayout
        (romTracesOf s₃.callableId s₃.cert.plan s₃.fixedMaps s₃.logBlowup s₃.traces)).Valid ∧
      chainPolicyToCert (KzgWire.readChainPolicy (uint8ListToByteList polB₃)).policy =
        P.manifest.policy ∧
      KzgWire.seedBindsPackedKey KzgWire.bn254CurveParams s₃.key.seed s₃.key.circuits s₃.key.fixed = 1 :=
    ⟨s₃, polB₃', hrom₃, hPolEq₃, hkb₃'⟩
  -- Statement binding, by policy
  cases hPolCase : P.pol with
  | singleLayerDirect =>
    have hW : P.glWords c = P.rootWords c := by
      simp only [ChainParamsBN254.glWords, StatementPolicy.terminalStatementWords, hPolCase,
        StatementPolicy.glStatementWords]
    rw [hW] at hStmt₂
    rcases wrap_binds_or_pair (kb := keyB₂) (cb := claimsB₂) (k := P.manifest.rootKeyPin) (cl := c)
        hStmt₂ with ⟨p, hp, hc⟩ | ⟨hRkPin, hClEq⟩
    · exact (nB ⟨p, by simp only [blakePairsOf, hPolCase, hd2, Option.elim]; exact hp, hc⟩).elim
    have hAccR : AcceptRoot P (c, keyB₂) proofB₂ := by
      refine ⟨hRkPin, ?_⟩
      have h := hAcc₂
      rw [hW, hClEq] at h
      exact h
    have hrb : rootBytesOf P c = (keyB₂, proofB₂) := by
      simp only [rootBytesOf, hPolCase, hd2, Option.elim]
    exact ⟨⟨hStage4, hStage3, ⟨keyB₂, claimsB₂, proofB₂, hAcc₂⟩,
      by simp only [StatementPolicy.whenTwoLayer, hPolCase]⟩, by rw [hrb]; exact hAccR⟩
  | twoLayerWrap wp =>
    have hW : P.glWords c = wp.glStatementWords (P.rootWords c) := by
      simp only [ChainParamsBN254.glWords, StatementPolicy.terminalStatementWords, hPolCase,
        StatementPolicy.glStatementWords]
    have hStmt₂' := hStmt₂
    rw [hW] at hStmt₂'
    rcases wrap_binds_or_pair (kb := keyB₂) (cb := claimsB₂) (k := wp.wrapKeyDigest)
        (cl := wp.claimsBytes (P.rootWords c)) hStmt₂' with ⟨p, hp, hc⟩ | ⟨hWkPin, hWcEq⟩
    · exact (nB ⟨p, by
        simp only [blakePairsOf, hPolCase, hd2, Option.elim, List.mem_append]; exact Or.inl hp,
        hc⟩).elim
    -- Stage 2 → stage 1
    have hR21 : Rel21 P (stmt21Of P c) := by
      by_contra hn
      refine n21 ⟨?_, hn⟩
      unfold stmt21Of proof21Of Accept21
      rw [hd2, hPolCase]
      refine ⟨hWkPin, ?_⟩
      have h := hAcc₂
      rw [hW, hWcEq] at h
      exact h
    have hR21' : Nonempty (IxccCompressWrapStageOfWords GLF (P.rootWords c)) := hR21
    obtain ⟨⟨keyB₁, claimsB₁, proofB₁⟩, hd1, hAcc₁, hStmt₁⟩ := run1_spec P hR21'
    have hRtLen : (P.rootWords c).length = 8 := rootStatementWords_length P.manifest.rootKeyPin c
    replace hStmt₁ := (list_eq_eight_getD hRtLen).symm.trans hStmt₁
    rcases wrap_binds_or_pair (kb := keyB₁) (cb := claimsB₁) (k := P.manifest.rootKeyPin) (cl := c)
        hStmt₁ with ⟨p, hp, hc⟩ | ⟨hRkPin, hRcEq⟩
    · exact (nB ⟨p, by
        simp only [blakePairsOf, hPolCase, hd1, Option.elim, List.mem_append]; exact Or.inr hp,
        hc⟩).elim
    have hAccR : AcceptRoot P (c, keyB₁) proofB₁ := by
      refine ⟨hRkPin, ?_⟩
      have h := hAcc₁
      rw [hRcEq] at h
      exact h
    have hrb : rootBytesOf P c = (keyB₁, proofB₁) := by
      simp only [rootBytesOf, hPolCase, hd1, Option.elim]
    exact ⟨⟨hStage4, hStage3, ⟨keyB₂, claimsB₂, proofB₂, hAcc₂⟩,
      by simp only [StatementPolicy.whenTwoLayer, hPolCase]; exact ⟨keyB₁, proofB₁, hRkPin, hAccR.2⟩⟩,
      by rw [hrb]; exact hAccR⟩

/-- **Deterministic core of the run chain (BN254).** For root claims `c` with a stage-4 witness,
if no stage step fails and no escape event occurs on the values extracted from that witness,
the chain conclusion holds. -/
theorem run_chain_core_bn254 {sha256 : List UInt8 → List UInt8} (P : ChainParamsBN254)
    (hPinned : ManifestPinned sha256 P.manifest)
    (hCfgPol : P.cfg.policyDigest =
      KzgWire.blake3HashWords (uint8ListToByteList P.manifest.policy.encode))
    (anchors : P.bp.G2 × P.bp.G2) (c : List UInt8)
    (h4 : Nonempty (Stage4Wit P anchors c))
    (n43 : ¬ Fail43 P anchors c) (n32 : ¬ Fail32 P anchors c) (n21 : ¬ Fail21 P c)
    (nR : ¬ FailRoot P c) (nK : ¬ RunKzgCollision P anchors c)
    (nB : ¬ RunBlake3Collision P c) (nF : ¬ RunFoldBad P anchors c) :
    L3RunConclusionBN254 P anchors c := by
  obtain ⟨hS, hacc⟩ := run_chain_core_to_root_bn254 P hPinned hCfgPol anchors c h4 n43 n32 n21 nK
    nB nF
  exact l3RunConclusionBN254_of_root P hS hacc (not_not.mp fun hn => nR ⟨hacc, hn⟩)

/-! ## The SHPLONK stages from `q`-DLOG and the IOP step -/

open Ix.Cert.Crypto.KzgAgm (PairingSetting KzgSetting QDlogHard) in
/-- The stage-4 → stage-3 step as a packed-SHPLONK opening: `verifyAccumulatorV1` runs
`verifyPacked` on the stage-3 proof, and the current pair is its deferred pair. -/
def view43BN254 {Ω : Type} (S : Setting Ω) (P : ChainParamsBN254)
    (anch : S.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1) (τOf : Ω → BN254Fr)
    (hHonest : ∀ ω, HonestAnchors P.bp g (anch (S.srs ω)) (τOf ω)) :
    ShplonkView (ks43BN254 S P anch g τOf) P.bp P.M where
  g := g
  anchors ω := anch (S.srs ω)
  τOf := τOf
  honest := hHonest
  opening x p := x.2.map fun d =>
    (d.1, (KzgWire.readPackedProof KzgWire.bn254CurveParams (uint8ListToByteList p)).proof,
      (KzgWire.readClaims KzgWire.bn254CurveParams (uint8ListToByteList d.2.2)).claims)
  accepts ω x p hv := by
    rcases x with ⟨c, _ | ⟨key, polB, claimsB⟩⟩
    · exact (hv : False).elim
    · obtain ⟨hok, hpair, _⟩ := hv
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hvrOk, _, _, _⟩ := verifyAccumulatorV1_sound hok
      exact ⟨_, rfl, hvrOk, hpair⟩
  rep r := r
  rep_valid _ _ h := h

/-- The stage-3 → stage-2 step as a packed-SHPLONK opening: `stepV1` runs `verifyPacked` on
the stage-2 proof. -/
def view32BN254 {Ω : Type} (S : Setting Ω) (P : ChainParamsBN254)
    (anch : S.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1) (τOf : Ω → BN254Fr)
    (hHonest : ∀ ω, HonestAnchors P.bp g (anch (S.srs ω)) (τOf ω)) :
    ShplonkView (ks32BN254 S P anch g τOf) P.bp P.M where
  g := g
  anchors ω := anch (S.srs ω)
  τOf := τOf
  honest := hHonest
  opening x p := x.2.map fun d =>
    (d.1, (KzgWire.readPackedProof KzgWire.bn254CurveParams (uint8ListToByteList p)).proof,
      (KzgWire.readClaims KzgWire.bn254CurveParams (uint8ListToByteList d.2.2.2.2)).claims)
  accepts ω x p hv := by
    rcases x with ⟨c, _ | ⟨key, kd, st, polB, claimsB⟩⟩
    · exact (hv : False).elim
    · obtain ⟨hok, hpair⟩ := hv
      obtain ⟨_, _, _, _, _, _, _, _, _, hvrOk, _, _⟩ := stepV1_sound hok
      exact ⟨_, rfl, hvrOk, hpair⟩
  rep r := r
  rep_valid _ _ h := h

open Ix.Cert.Crypto.KzgAgm (PairingSetting KzgSetting QDlogHard) in
/-- **Stage-4 → stage-3 knowledge soundness from `q`-DLOG and the SHPLONK IOP step.** The
pairing step is proved (`ShplonkStageKs.shplonk_stage_knowledgeSound`); the IOP step is the
heuristic assumption `ShplonkIopKnowledgeSound` for the class `𝒜` with error `εI`. -/
theorem ks43BN254_knowledgeSound {Ω : Type} [Fintype Ω] (S : Setting Ω) (P : ChainParamsBN254)
    (anch : S.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1) (τOf : Ω → BN254Fr)
    (hHonest : ∀ ω, HonestAnchors P.bp g (anch (S.srs ω)) (τOf ω))
    {PS : PairingSetting BN254Fr} {D : ℕ} (Kz : KzgSetting S PS D)
    (hτ : ∀ ω, Kz.τOf ω = τOf ω)
    {BudQ : ℕ → (S.SRS → OracleComp S.Q S.R BN254Fr) → Prop} {εQ : ℕ → ℝ}
    (hQ : QDlogHard Kz BudQ εQ)
    {𝒜 : StageClass (ks43BN254 S P anch g τOf)} {εI : ℝ}
    (hI : ShplonkIopKnowledgeSound (ks43BN254 S P anch g τOf) (view43BN254 S P anch g τOf hHonest)
      𝒜 εI)
    (tQ : ℕ)
    (hRed : ∀ A, 𝒜 A → BudQ tQ (rootReduction Kz (view43BN254 S P anch g τOf hHonest) A).run) :
    Stage43KnowledgeSoundBN254 S P anch g τOf 𝒜 (εQ tQ + εI) :=
  shplonk_stage_knowledgeSound _ _ Kz hτ hQ hI tQ hRed

open Ix.Cert.Crypto.KzgAgm (PairingSetting KzgSetting QDlogHard) in
/-- **Stage-3 → stage-2 knowledge soundness from `q`-DLOG and the SHPLONK IOP step.** -/
theorem ks32BN254_knowledgeSound {Ω : Type} [Fintype Ω] (S : Setting Ω) (P : ChainParamsBN254)
    (anch : S.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1) (τOf : Ω → BN254Fr)
    (hHonest : ∀ ω, HonestAnchors P.bp g (anch (S.srs ω)) (τOf ω))
    {PS : PairingSetting BN254Fr} {D : ℕ} (Kz : KzgSetting S PS D)
    (hτ : ∀ ω, Kz.τOf ω = τOf ω)
    {BudQ : ℕ → (S.SRS → OracleComp S.Q S.R BN254Fr) → Prop} {εQ : ℕ → ℝ}
    (hQ : QDlogHard Kz BudQ εQ)
    {𝒜 : StageClass (ks32BN254 S P anch g τOf)} {εI : ℝ}
    (hI : ShplonkIopKnowledgeSound (ks32BN254 S P anch g τOf) (view32BN254 S P anch g τOf hHonest)
      𝒜 εI)
    (tQ : ℕ)
    (hRed : ∀ A, 𝒜 A → BudQ tQ (rootReduction Kz (view32BN254 S P anch g τOf hHonest) A).run) :
    Stage32KnowledgeSoundBN254 S P anch g τOf 𝒜 (εQ tQ + εI) :=
  shplonk_stage_knowledgeSound _ _ Kz hτ hQ hI tQ hRed

/-! ## The composed adversaries -/

section Adversaries

variable {Ω : Type} {S : Setting Ω} {R : Type}

/-- The terminal adversary: run `A` and state the terminal digest of its root claims. -/
def advTerminal (P : ChainParamsBN254) (A : Adversary S (List UInt8 × List UInt8 × R)) :
    Adversary S (Vector UInt8 32 × List UInt8 × R) :=
  A.post fun _ o => (P.pol.terminalDigest P.manifest.rootKeyPin o.1, o.2.1, o.2.2)

/-- The stage-3 proof adversary: run `A`, then output the stage-4 data extracted for its root
claims together with the representation `rep` of the stage-3 proof points. -/
noncomputable def adv43 (P : ChainParamsBN254) (anch : S.SRS → P.bp.G2 × P.bp.G2)
    (rep : S.SRS → List UInt8 × List UInt8 × R → KzgWire.G1Point → BN254Fr[X])
    (A : Adversary S (List UInt8 × List UInt8 × R)) :
    Adversary S (Stmt43 × List UInt8 × (KzgWire.G1Point → BN254Fr[X])) :=
  A.post fun s o => (stmt43Of P (anch s) o.1, proof43Of P (anch s) o.1, rep s o)

/-- The stage-2 proof adversary. -/
noncomputable def adv32 (P : ChainParamsBN254) (anch : S.SRS → P.bp.G2 × P.bp.G2)
    (rep : S.SRS → List UInt8 × List UInt8 × R → KzgWire.G1Point → BN254Fr[X])
    (A : Adversary S (List UInt8 × List UInt8 × R)) :
    Adversary S (Stmt32 × List UInt8 × (KzgWire.G1Point → BN254Fr[X])) :=
  A.post fun s o => (stmt32Of P (anch s) o.1, proof32Of P (anch s) o.1, rep s o)

/-- The stage-1 proof adversary. -/
noncomputable def adv21 (P : ChainParamsBN254) (A : Adversary S (List UInt8 × List UInt8 × R)) :
    Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) :=
  A.post fun _ o => (stmt21Of P o.1, proof21Of P o.1, ())

/-- The root proof adversary. -/
noncomputable def advRoot (P : ChainParamsBN254) (A : Adversary S (List UInt8 × List UInt8 × R)) :
    Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) :=
  A.post fun _ o => ((o.1, (rootBytesOf P o.1).1), (rootBytesOf P o.1).2, ())

/-- The in-circuit BLAKE3 collision reduction: the first colliding policy pair of the run. -/
noncomputable def advKzg (P : ChainParamsBN254) (anch : S.SRS → P.bp.G2 × P.bp.G2)
    (A : Adversary S (List UInt8 × List UInt8 × R)) :
    Adversary S (KzgWire.ByteList × KzgWire.ByteList) :=
  A.post fun s o => pickPair KzgBlake3Collision (uint8ListToByteList [], uint8ListToByteList [])
    (kzgPairsOf P (anch s) o.1)

/-- The BLAKE3 collision reduction: the first colliding statement-preimage or claims pair. -/
noncomputable def advBlake3 (P : ChainParamsBN254) (A : Adversary S (List UInt8 × List UInt8 × R)) :
    Adversary S (List UInt8 × List UInt8) :=
  A.post fun _ o => pickPair Blake3Collision ([], []) (blakePairsOf P o.1)

/-- The fold-challenge adversary: the stage-4 fold query of the run. -/
noncomputable def advFold (P : ChainParamsBN254) (anch : S.SRS → P.bp.G2 × P.bp.G2)
    (A : Adversary S (List UInt8 × List UInt8 × R)) : Adversary S (Option FoldQuery) :=
  A.post fun s o => foldQueryOf P (anch s) o.1

end Adversaries

theorem prob_le_of_cover8 {Ω : Type} [Fintype Ω] {Q E1 E2 E3 E4 E5 E6 E7 E8 : Ω → Prop}
    (h : ∀ ω, Q ω → E1 ω ∨ E2 ω ∨ E3 ω ∨ E4 ω ∨ E5 ω ∨ E6 ω ∨ E7 ω ∨ E8 ω) :
    prob Q ≤ prob E1 + prob E2 + prob E3 + prob E4 + prob E5 + prob E6 + prob E7 + prob E8 := by
  have hc := prob_le_sum_of_cover [E1, E2, E3, E4, E5, E6, E7, E8] Q fun ω hq => by
    rcases h ω hq with h | h | h | h | h | h | h | h
    · exact ⟨E1, by simp, h⟩
    · exact ⟨E2, by simp, h⟩
    · exact ⟨E3, by simp, h⟩
    · exact ⟨E4, by simp, h⟩
    · exact ⟨E5, by simp, h⟩
    · exact ⟨E6, by simp, h⟩
    · exact ⟨E7, by simp, h⟩
    · exact ⟨E8, by simp, h⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hc
  linarith

/-! ## Open compiler bridges and closure of the adversary classes -/

/-- **Open compiler-correctness bridges of the BN254 chain.** Deterministic statements about
the compiled programs, separate from the cryptographic assumptions; not proved. -/
structure CompilerBridgesBN254 {Ω : Type} {sha256 : List UInt8 → List UInt8}
    (key : AiurScsTerminalKey sha256) (arg : TerminalArgument Ω) (P : ChainParamsBN254)
    (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2) : Prop where
  /-- The PLONK export of the stage-4 program is correct (`TerminalToStage4BN254`). -/
  terminalToStage4 : ∀ ω,
    TerminalToStage4BN254 key P.bp P.M (anch (arg.setting.srs ω)) P.cfg (arg.bsb22 ω)

/-- **Closure of the adversary classes under the chain's reductions (BN254).** Each composed
adversary of the chain (`advTerminal`, `adv43`, `adv32`, `adv21`, `advRoot`, the collision
pickers `advKzg`, `advBlake3` and the fold query `advFold`) of an adversary in the top class
`𝒜` lies in the class of the assumption it is fed to. With classes read as time bounds, each
reduction adds the time of a post-processing of the adversary's output. -/
structure ChainClosureBN254 {Ω : Type} {S : Setting Ω} {R : Type} (P : ChainParamsBN254)
    (anch : S.SRS → P.bp.G2 × P.bp.G2)
    (rep43 rep32 : S.SRS → List UInt8 × List UInt8 × R → KzgWire.G1Point → BN254Fr[X])
    (𝒜 : Adversary S (List UInt8 × List UInt8 × R) → Prop)
    (𝒜T : Adversary S (Vector UInt8 32 × List UInt8 × R) → Prop)
    (𝒜43 : Adversary S (Stmt43 × List UInt8 × (KzgWire.G1Point → BN254Fr[X])) → Prop)
    (𝒜32 : Adversary S (Stmt32 × List UInt8 × (KzgWire.G1Point → BN254Fr[X])) → Prop)
    (𝒜21 𝒜R : Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop)
    (𝒜K : Adversary S (KzgWire.ByteList × KzgWire.ByteList) → Prop)
    (𝒜B : Adversary S (List UInt8 × List UInt8) → Prop)
    (𝒜F : Adversary S (Option FoldQuery) → Prop) : Prop where
  terminal : ∀ A, 𝒜 A → 𝒜T (advTerminal P A)
  stage43 : ∀ A, 𝒜 A → 𝒜43 (adv43 P anch rep43 A)
  stage32 : ∀ A, 𝒜 A → 𝒜32 (adv32 P anch rep32 A)
  stage21 : ∀ A, 𝒜 A → 𝒜21 (adv21 P A)
  root : ∀ A, 𝒜 A → 𝒜R (advRoot P A)
  kzgCollision : ∀ A, 𝒜 A → 𝒜K (advKzg P anch A)
  blake3Collision : ∀ A, 𝒜 A → 𝒜B (advBlake3 P A)
  fold : ∀ A, 𝒜 A → 𝒜F (advFold P anch A)

/-- **Closure of the adversary classes below the root (BN254).** The fields of
`ChainClosureBN254` other than `root`: the composed adversaries fed to the terminal, the stage
assumptions below the root, the collision and the fold assumptions. -/
structure ChainClosureToRootBN254 {Ω : Type} {S : Setting Ω} {R : Type} (P : ChainParamsBN254)
    (anch : S.SRS → P.bp.G2 × P.bp.G2)
    (rep43 rep32 : S.SRS → List UInt8 × List UInt8 × R → KzgWire.G1Point → BN254Fr[X])
    (𝒜 : Adversary S (List UInt8 × List UInt8 × R) → Prop)
    (𝒜T : Adversary S (Vector UInt8 32 × List UInt8 × R) → Prop)
    (𝒜43 : Adversary S (Stmt43 × List UInt8 × (KzgWire.G1Point → BN254Fr[X])) → Prop)
    (𝒜32 : Adversary S (Stmt32 × List UInt8 × (KzgWire.G1Point → BN254Fr[X])) → Prop)
    (𝒜21 : Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop)
    (𝒜K : Adversary S (KzgWire.ByteList × KzgWire.ByteList) → Prop)
    (𝒜B : Adversary S (List UInt8 × List UInt8) → Prop)
    (𝒜F : Adversary S (Option FoldQuery) → Prop) : Prop where
  terminal : ∀ A, 𝒜 A → 𝒜T (advTerminal P A)
  stage43 : ∀ A, 𝒜 A → 𝒜43 (adv43 P anch rep43 A)
  stage32 : ∀ A, 𝒜 A → 𝒜32 (adv32 P anch rep32 A)
  stage21 : ∀ A, 𝒜 A → 𝒜21 (adv21 P A)
  kzgCollision : ∀ A, 𝒜 A → 𝒜K (advKzg P anch A)
  blake3Collision : ∀ A, 𝒜 A → 𝒜B (advBlake3 P A)
  fold : ∀ A, 𝒜 A → 𝒜F (advFold P anch A)

theorem ChainClosureBN254.toRoot {Ω : Type} {S : Setting Ω} {R : Type} {P : ChainParamsBN254}
    {anch : S.SRS → P.bp.G2 × P.bp.G2}
    {rep43 rep32 : S.SRS → List UInt8 × List UInt8 × R → KzgWire.G1Point → BN254Fr[X]}
    {𝒜 : Adversary S (List UInt8 × List UInt8 × R) → Prop}
    {𝒜T : Adversary S (Vector UInt8 32 × List UInt8 × R) → Prop}
    {𝒜43 : Adversary S (Stmt43 × List UInt8 × (KzgWire.G1Point → BN254Fr[X])) → Prop}
    {𝒜32 : Adversary S (Stmt32 × List UInt8 × (KzgWire.G1Point → BN254Fr[X])) → Prop}
    {𝒜21 𝒜R : Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop}
    {𝒜K : Adversary S (KzgWire.ByteList × KzgWire.ByteList) → Prop}
    {𝒜B : Adversary S (List UInt8 × List UInt8) → Prop}
    {𝒜F : Adversary S (Option FoldQuery) → Prop}
    (h : ChainClosureBN254 P anch rep43 rep32 𝒜 𝒜T 𝒜43 𝒜32 𝒜21 𝒜R 𝒜K 𝒜B 𝒜F) :
    ChainClosureToRootBN254 P anch rep43 rep32 𝒜 𝒜T 𝒜43 𝒜32 𝒜21 𝒜K 𝒜B 𝒜F :=
  ⟨h.terminal, h.stage43, h.stage32, h.stage21, h.kzgCollision, h.blake3Collision, h.fold⟩

/-! ## The run-chain theorem up to the root (BN254 terminal) -/

open Ix.Cert.Crypto.KzgAgm (PairingSetting KzgSetting QDlogHard) in
/-- **Soundness of the compiled L3 chain up to the root proof (BN254), over one run.**

With the hypotheses of `l3_run_chain_sound_bn254` except the root assumption, its error and its
closure field, the probability that the native terminal verifier accepts while either a
non-root conjunct of the chain conclusion fails (`L3RunNonRootConclusionBN254`: stages 4, 3, 2
and, two-layer, stage 1) or the root FRI verifier rejects the root adversary's output
(`(ksRoot …).verify` on `advRoot P A`, i.e. `AcceptRoot`) is at most

  `εQ tQ43 + εQ tQ32` (proved: `q`-DLOG via the AGM SHPLONK pairing step)
  `+ εT + εI43 + εI32 + ε21` (heuristic: native terminal and the crossings below the root)
  `+ εK + εB + εF` (heuristic: the two BLAKE3 collision terms and the fold challenge).

The root crossing is left to an assumption on `ksRoot`'s verifier stated by the caller. -/
theorem l3_run_chain_to_root_sound_bn254 {Ω : Type} [Fintype Ω]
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
    (A : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep)) (hA : 𝒜 A)
    (hAlgT : ∀ ω, arg.repValid ω ((advTerminal P A).output ω))
    (hAlg43 : ∀ ω Q, AgmRep P.M g (τOf ω) Q (rep43 (arg.setting.srs ω) (A.output ω) Q))
    (hAlg32 : ∀ ω Q, AgmRep P.M g (τOf ω) Q (rep32 (arg.setting.srs ω) (A.output ω) Q)) :
    prob (fun ω =>
      arg.plonkVerify ω key.vkBytes
        (terminalPublics (P.pol.terminalDigest P.manifest.rootKeyPin (A.output ω).1))
        (A.output ω).2.1 ∧
      ¬ (L3RunNonRootConclusionBN254 P (anch (arg.setting.srs ω)) (A.output ω).1 ∧
        (ksRoot arg.setting P).verify ω ((advRoot P A).output ω).1 ((advRoot P A).output ω).2.1)) ≤
    εQ tQ43 + εQ tQ32 + εT + εI43 + εI32 + ε21 + εK + εB + εF := by
  -- Terminal → stage 4
  have houtT : ∀ ω, (advTerminal P A).output ω =
      (P.pol.terminalDigest P.manifest.rootKeyPin (A.output ω).1, (A.output ω).2.1,
        (A.output ω).2.2) := fun ω => Adversary.output_post _ _ _
  have hET := KnowledgeSoundAgainst.consequence (K := terminalKsSpec key arg) hT (advTerminal P A)
    (closure.terminal A hA) hAlgT
    (fun ω => Nonempty (Stage4Wit P (anch (arg.setting.srs ω)) (A.output ω).1))
    (fun ω w hw => by
      erw [houtT] at hw
      have h := bridges.terminalToStage4 ω (P.pol.terminalDigest P.manifest.rootKeyPin (A.output ω).1) w hw
      rw [StatementPolicy.terminalPublicLimbs_digest] at h
      exact h)
  have hE1 : prob (fun ω =>
      arg.plonkVerify ω key.vkBytes
        (terminalPublics (P.pol.terminalDigest P.manifest.rootKeyPin (A.output ω).1))
        (A.output ω).2.1 ∧
      ¬ Nonempty (Stage4Wit P (anch (arg.setting.srs ω)) (A.output ω).1)) ≤ εT :=
    (prob_mono fun ω h => by
      show (terminalKsSpec key arg).verify ω _ _ ∧ _
      erw [houtT]; exact h).trans hET
  -- Stage 4 → stage 3: proved pairing step plus the heuristic IOP step
  have h43 := ks43BN254_knowledgeSound arg.setting P anch g τOf hHonest Kz hτ hQ
    (𝒜 := fun B => 𝒜43 B ∧
      BudQ tQ43 (rootReduction Kz (view43BN254 arg.setting P anch g τOf hHonest) B).run)
    (fun B hB hAlg => hI43 B hB.1 hAlg) tQ43 (fun _ hB => hB.2)
  have hout43 : ∀ ω, (adv43 P anch rep43 A).output ω =
      (stmt43Of P (anch (arg.setting.srs ω)) (A.output ω).1,
       proof43Of P (anch (arg.setting.srs ω)) (A.output ω).1,
       rep43 (arg.setting.srs ω) (A.output ω)) := fun ω => Adversary.output_post _ _ _
  have hE2 : prob (fun ω => Fail43 P (anch (arg.setting.srs ω)) (A.output ω).1) ≤
      εQ tQ43 + εI43 :=
    (prob_mono fun ω h => by
      show (ks43BN254 arg.setting P anch g τOf).verify ω _ _ ∧ _
      erw [hout43]; exact h).trans
    (KnowledgeSoundAgainst.consequence (K := ks43BN254 arg.setting P anch g τOf) h43
      (adv43 P anch rep43 A) ⟨closure.stage43 A hA, hRed43 A hA⟩
      (fun ω => by
        show (ks43BN254 arg.setting P anch g τOf).repValid ω _
        erw [hout43]; exact hAlg43 ω)
      (fun ω => Rel43BN254 P (stmt43Of P (anch (arg.setting.srs ω)) (A.output ω).1))
      (fun ω w hw => by erw [hout43] at hw; exact hw))
  -- Stage 3 → stage 2: proved pairing step plus the heuristic IOP step
  have h32 := ks32BN254_knowledgeSound arg.setting P anch g τOf hHonest Kz hτ hQ
    (𝒜 := fun B => 𝒜32 B ∧
      BudQ tQ32 (rootReduction Kz (view32BN254 arg.setting P anch g τOf hHonest) B).run)
    (fun B hB hAlg => hI32 B hB.1 hAlg) tQ32 (fun _ hB => hB.2)
  have hout32 : ∀ ω, (adv32 P anch rep32 A).output ω =
      (stmt32Of P (anch (arg.setting.srs ω)) (A.output ω).1,
       proof32Of P (anch (arg.setting.srs ω)) (A.output ω).1,
       rep32 (arg.setting.srs ω) (A.output ω)) := fun ω => Adversary.output_post _ _ _
  have hE3 : prob (fun ω => Fail32 P (anch (arg.setting.srs ω)) (A.output ω).1) ≤
      εQ tQ32 + εI32 :=
    (prob_mono fun ω h => by
      show (ks32BN254 arg.setting P anch g τOf).verify ω _ _ ∧ _
      erw [hout32]; exact h).trans
    (KnowledgeSoundAgainst.consequence (K := ks32BN254 arg.setting P anch g τOf) h32
      (adv32 P anch rep32 A) ⟨closure.stage32 A hA, hRed32 A hA⟩
      (fun ω => by
        show (ks32BN254 arg.setting P anch g τOf).repValid ω _
        erw [hout32]; exact hAlg32 ω)
      (fun ω => Rel32BN254 P (stmt32Of P (anch (arg.setting.srs ω)) (A.output ω).1))
      (fun ω w hw => by erw [hout32] at hw; exact hw))
  -- Stage 2 → stage 1
  have hout21 : ∀ ω, (adv21 P A).output ω =
      (stmt21Of P (A.output ω).1, proof21Of P (A.output ω).1, ()) :=
    fun ω => Adversary.output_post _ _ _
  have hE4 : prob (fun ω => Fail21 P (A.output ω).1) ≤ ε21 :=
    (prob_mono fun ω h => by
      show (ks21 arg.setting P).verify ω _ _ ∧ _
      erw [hout21]; exact h).trans
    (KnowledgeSoundAgainst.consequence (K := ks21 arg.setting P) h21 (adv21 P A)
      (closure.stage21 A hA) (fun _ => trivial)
      (fun ω => Rel21 P (stmt21Of P (A.output ω).1))
      (fun ω w hw => by erw [hout21] at hw; exact hw))
  -- Collisions and the fold challenge
  have hE6 : prob (fun ω => RunKzgCollision P (anch (arg.setting.srs ω)) (A.output ω).1) ≤ εK :=
    (prob_mono fun ω h => by
      show KzgBlake3Collision ((advKzg P anch A).output ω).1 ((advKzg P anch A).output ω).2
      rw [show (advKzg P anch A).output ω = _ from Adversary.output_post _ _ _]
      exact pickPair_spec _ _ _ h).trans
    (hK _ (closure.kzgCollision A hA))
  have hE7 : prob (fun ω => RunBlake3Collision P (A.output ω).1) ≤ εB :=
    (prob_mono fun ω h => by
      show Blake3Collision ((advBlake3 P A).output ω).1 ((advBlake3 P A).output ω).2
      rw [show (advBlake3 P A).output ω = _ from Adversary.output_post _ _ _]
      exact pickPair_spec _ _ _ h).trans
    (hB3 _ (closure.blake3Collision A hA))
  have hE8 : prob (fun ω => RunFoldBad P (anch (arg.setting.srs ω)) (A.output ω).1) ≤ εF :=
    (prob_mono fun ω h => by
      show ∃ x, (advFold P anch A).output ω = some x ∧ _
      rw [show (advFold P anch A).output ω = _ from Adversary.output_post _ _ _]
      exact h).trans
    (hF _ (closure.fold A hA))
  -- Cover; the root slot of the cover is empty
  have houtR : ∀ ω, (advRoot P A).output ω =
      (((A.output ω).1, (rootBytesOf P (A.output ω).1).1), (rootBytesOf P (A.output ω).1).2, ()) :=
    fun ω => Adversary.output_post _ _ _
  have hcover := prob_le_of_cover8
    (Q := fun ω =>
      arg.plonkVerify ω key.vkBytes
        (terminalPublics (P.pol.terminalDigest P.manifest.rootKeyPin (A.output ω).1))
        (A.output ω).2.1 ∧
      ¬ (L3RunNonRootConclusionBN254 P (anch (arg.setting.srs ω)) (A.output ω).1 ∧
        (ksRoot arg.setting P).verify ω ((advRoot P A).output ω).1 ((advRoot P A).output ω).2.1))
    (E1 := fun ω =>
      arg.plonkVerify ω key.vkBytes
        (terminalPublics (P.pol.terminalDigest P.manifest.rootKeyPin (A.output ω).1))
        (A.output ω).2.1 ∧
      ¬ Nonempty (Stage4Wit P (anch (arg.setting.srs ω)) (A.output ω).1))
    (E2 := fun ω => Fail43 P (anch (arg.setting.srs ω)) (A.output ω).1)
    (E3 := fun ω => Fail32 P (anch (arg.setting.srs ω)) (A.output ω).1)
    (E4 := fun ω => Fail21 P (A.output ω).1)
    (E5 := fun _ => False)
    (E6 := fun ω => RunKzgCollision P (anch (arg.setting.srs ω)) (A.output ω).1)
    (E7 := fun ω => RunBlake3Collision P (A.output ω).1)
    (E8 := fun ω => RunFoldBad P (anch (arg.setting.srs ω)) (A.output ω).1)
    (fun ω ⟨hTω, hCω⟩ => by
      by_cases h4 : Nonempty (Stage4Wit P (anch (arg.setting.srs ω)) (A.output ω).1)
      · by_contra hno
        simp only [not_or] at hno
        obtain ⟨_, n43, n32, n21, _, nK, nB, nF⟩ := hno
        obtain ⟨hS, hacc⟩ :=
          run_chain_core_to_root_bn254 P hPinned hCfgPol _ _ h4 n43 n32 n21 nK nB nF
        refine hCω ⟨hS, ?_⟩
        show (ksRoot arg.setting P).verify ω _ _
        erw [houtR]
        exact hacc
      · exact Or.inl ⟨hTω, h4⟩)
  have h0 : prob (fun _ : Ω => False) = 0 := prob_false
  linarith

/-! ## The run-chain theorem (BN254 terminal) -/

open Ix.Cert.Crypto.KzgAgm (PairingSetting KzgSetting QDlogHard) in
/-- **End-to-end soundness of the compiled L3 chain for the shipped `verify_v1` terminal over
BN254, as a probability over one run.**

The natively verified layer is the terminal PLONK only (`ix verify`, `l3_verifier.rs`,
`IxL3PlonkVerifier.sol`). For an adversary `A` in the class `𝒜` that outputs root claims `c`, a
terminal proof and its representations, the probability that the native terminal verifier
accepts (`arg.plonkVerify` on the limbs of `S = pol.terminalDigest pin c` with the pinned key
bytes) while the chain conclusion `L3RunConclusionBN254` (stages 4, 3, 2, 1 and the root
aggregation statement bound to `c`) fails for the setup anchors of the sample point is at most

  `εQ tQ43 + εQ tQ32` (proved: `q`-DLOG via the AGM SHPLONK pairing step at stages 4 → 3 and
  3 → 2)
  `+ εT + εI43 + εI32 + ε21 + εR` (heuristic: one per in-circuit crossing and the native
  terminal)
  `+ εK + εB + εF` (heuristic: the two BLAKE3 collision terms and the fold challenge).

Hypotheses:
* `bridges`: the open compiler-correctness bridges;
* `hHonest`, `Kz`, `hτ`, `hQ`: the setup model (honest anchors sharing the `q`-DLOG trapdoor)
  and `q`-DLOG, from which the first two terms are proved;
* `hT`, `hI43`, `hI32`, `h21`, `hR`, `hK`, `hB3`, `hF`: the heuristic assumptions about the
  concrete-hash verifiers, each for its adversary class and error;
* `closure`, `hRed43`, `hRed32`: the composed adversaries of `A` lie in those classes and the
  `q`-DLOG root-finding reductions within the `q`-DLOG budgets `tQ43`, `tQ32`;
* `hAlgT`, `hAlg43`, `hAlg32`: the algebraic representations of the run are correct. -/
theorem l3_run_chain_sound_bn254 {Ω : Type} [Fintype Ω] {sha256 : List UInt8 → List UInt8}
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
    {𝒜R : Adversary arg.setting ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop}
    {εR : ℝ} (hR : RootKnowledgeSound arg.setting P 𝒜R εR)
    {𝒜K : Adversary arg.setting (KzgWire.ByteList × KzgWire.ByteList) → Prop} {εK : ℝ}
    (hK : KzgBlake3CollisionResistant arg.setting 𝒜K εK)
    {𝒜B : Adversary arg.setting (List UInt8 × List UInt8) → Prop} {εB : ℝ}
    (hB3 : Blake3CollisionResistant arg.setting 𝒜B εB)
    {𝒜F : Adversary arg.setting (Option FoldQuery) → Prop} {εF : ℝ}
    (hF : FoldChallengeBoundBN254 arg.setting P.bp P.M anch 𝒜F εF)
    (rep43 rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep →
      KzgWire.G1Point → BN254Fr[X])
    {𝒜 : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep) → Prop}
    (closure : ChainClosureBN254 P anch rep43 rep32 𝒜 𝒜T 𝒜43 𝒜32 𝒜21 𝒜R 𝒜K 𝒜B 𝒜F)
    (tQ43 tQ32 : ℕ)
    (hRed43 : ∀ A, 𝒜 A → BudQ tQ43
      (rootReduction Kz (view43BN254 arg.setting P anch g τOf hHonest) (adv43 P anch rep43 A)).run)
    (hRed32 : ∀ A, 𝒜 A → BudQ tQ32
      (rootReduction Kz (view32BN254 arg.setting P anch g τOf hHonest) (adv32 P anch rep32 A)).run)
    (A : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep)) (hA : 𝒜 A)
    (hAlgT : ∀ ω, arg.repValid ω ((advTerminal P A).output ω))
    (hAlg43 : ∀ ω Q, AgmRep P.M g (τOf ω) Q (rep43 (arg.setting.srs ω) (A.output ω) Q))
    (hAlg32 : ∀ ω Q, AgmRep P.M g (τOf ω) Q (rep32 (arg.setting.srs ω) (A.output ω) Q)) :
    prob (fun ω =>
      arg.plonkVerify ω key.vkBytes
        (terminalPublics (P.pol.terminalDigest P.manifest.rootKeyPin (A.output ω).1))
        (A.output ω).2.1 ∧
      ¬ L3RunConclusionBN254 P (anch (arg.setting.srs ω)) (A.output ω).1) ≤
    εQ tQ43 + εQ tQ32 + εT + εI43 + εI32 + ε21 + εR + εK + εB + εF := by
  have hmain := l3_run_chain_to_root_sound_bn254 P anch g τOf hPinned hCfgPol bridges hHonest Kz hτ
    hQ hT hI43 hI32 h21 hK hB3 hF rep43 rep32 closure.toRoot tQ43 tQ32 hRed43 hRed32 A hA hAlgT
    hAlg43 hAlg32
  -- Root step
  have houtR : ∀ ω, (advRoot P A).output ω =
      (((A.output ω).1, (rootBytesOf P (A.output ω).1).1), (rootBytesOf P (A.output ω).1).2, ()) :=
    fun ω => Adversary.output_post _ _ _
  have hE5 : prob (fun ω => FailRoot P (A.output ω).1) ≤ εR :=
    (prob_mono fun ω h => by
      show (ksRoot arg.setting P).verify ω _ _ ∧ _
      erw [houtR]; exact h).trans
    (KnowledgeSoundAgainst.consequence (K := ksRoot arg.setting P) hR (advRoot P A)
      (closure.root A hA) (fun _ => trivial)
      (fun ω => RelRoot P ((A.output ω).1, (rootBytesOf P (A.output ω).1).1))
      (fun ω w hw => by erw [houtR] at hw; exact hw))
  -- A run whose non-root conjuncts hold and whose root proof is accepted fails the conclusion
  -- only through the root relation.
  have hcover : prob (fun ω =>
      arg.plonkVerify ω key.vkBytes
        (terminalPublics (P.pol.terminalDigest P.manifest.rootKeyPin (A.output ω).1))
        (A.output ω).2.1 ∧
      ¬ L3RunConclusionBN254 P (anch (arg.setting.srs ω)) (A.output ω).1) ≤
      prob (fun ω =>
        arg.plonkVerify ω key.vkBytes
          (terminalPublics (P.pol.terminalDigest P.manifest.rootKeyPin (A.output ω).1))
          (A.output ω).2.1 ∧
        ¬ (L3RunNonRootConclusionBN254 P (anch (arg.setting.srs ω)) (A.output ω).1 ∧
          (ksRoot arg.setting P).verify ω ((advRoot P A).output ω).1
            ((advRoot P A).output ω).2.1)) +
      prob (fun ω => FailRoot P (A.output ω).1) :=
    (prob_mono fun ω h => by
      obtain ⟨hTω, hCω⟩ := h
      by_cases hC : L3RunNonRootConclusionBN254 P (anch (arg.setting.srs ω)) (A.output ω).1 ∧
          (ksRoot arg.setting P).verify ω ((advRoot P A).output ω).1 ((advRoot P A).output ω).2.1
      · refine Or.inr ?_
        obtain ⟨hS, hv⟩ := hC
        have hacc : AcceptRoot P ((A.output ω).1, (rootBytesOf P (A.output ω).1).1)
            (rootBytesOf P (A.output ω).1).2 := by
          erw [houtR] at hv; exact hv
        exact ⟨hacc, fun hrel => hCω (l3RunConclusionBN254_of_root P hS hacc hrel)⟩
      · exact Or.inl ⟨hTω, hC⟩).trans (prob_or_le _ _)
  linarith

open Ix.Cert.Crypto.KzgAgm (PairingSetting KzgSetting QDlogHard) in
/-- **Headline bound with the proved level made explicit (BN254).** Under the hypotheses of
`l3_run_chain_sound_bn254` with `q`-DLOG for the BN254 setup at 100 bits
(`QDlogHard` with error `t ↦ t / 2^100`), the probability that the native terminal verifier
accepts while the chain conclusion fails is at most

  `(tQ43 + tQ32) / 2^100 + (εT + εI43 + εI32 + ε21 + εR) + (εK + εB + εF)`.

The first term is the proved part (AGM SHPLONK pairing step from `q`-DLOG at stages 4 → 3 and
3 → 2, with the 100-bit level a cryptanalytic estimate for the setup). The other terms are the
errors of the heuristic assumptions about the concrete-hash verifiers: native terminal PLONK,
the two in-circuit SHPLONK IOP steps, the two in-circuit STARK verifications, the two BLAKE3
collision terms and the fold challenge. -/
theorem l3_run_chain_sound_bn254_bits {Ω : Type} [Fintype Ω] {sha256 : List UInt8 → List UInt8}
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
    {𝒜R : Adversary arg.setting ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop}
    {εR : ℝ} (hR : RootKnowledgeSound arg.setting P 𝒜R εR)
    {𝒜K : Adversary arg.setting (KzgWire.ByteList × KzgWire.ByteList) → Prop} {εK : ℝ}
    (hK : KzgBlake3CollisionResistant arg.setting 𝒜K εK)
    {𝒜B : Adversary arg.setting (List UInt8 × List UInt8) → Prop} {εB : ℝ}
    (hB3 : Blake3CollisionResistant arg.setting 𝒜B εB)
    {𝒜F : Adversary arg.setting (Option FoldQuery) → Prop} {εF : ℝ}
    (hF : FoldChallengeBoundBN254 arg.setting P.bp P.M anch 𝒜F εF)
    (rep43 rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep →
      KzgWire.G1Point → BN254Fr[X])
    {𝒜 : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep) → Prop}
    (closure : ChainClosureBN254 P anch rep43 rep32 𝒜 𝒜T 𝒜43 𝒜32 𝒜21 𝒜R 𝒜K 𝒜B 𝒜F)
    (tQ43 tQ32 : ℕ)
    (hRed43 : ∀ A, 𝒜 A → BudQ tQ43
      (rootReduction Kz (view43BN254 arg.setting P anch g τOf hHonest) (adv43 P anch rep43 A)).run)
    (hRed32 : ∀ A, 𝒜 A → BudQ tQ32
      (rootReduction Kz (view32BN254 arg.setting P anch g τOf hHonest) (adv32 P anch rep32 A)).run)
    (A : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep)) (hA : 𝒜 A)
    (hAlgT : ∀ ω, arg.repValid ω ((advTerminal P A).output ω))
    (hAlg43 : ∀ ω Q, AgmRep P.M g (τOf ω) Q (rep43 (arg.setting.srs ω) (A.output ω) Q))
    (hAlg32 : ∀ ω Q, AgmRep P.M g (τOf ω) Q (rep32 (arg.setting.srs ω) (A.output ω) Q)) :
    prob (fun ω =>
      arg.plonkVerify ω key.vkBytes
        (terminalPublics (P.pol.terminalDigest P.manifest.rootKeyPin (A.output ω).1))
        (A.output ω).2.1 ∧
      ¬ L3RunConclusionBN254 P (anch (arg.setting.srs ω)) (A.output ω).1) ≤
    ((tQ43 : ℝ) + tQ32) / 2 ^ 100 + (εT + εI43 + εI32 + ε21 + εR) + (εK + εB + εF) := by
  have hmain := l3_run_chain_sound_bn254 P anch g τOf hPinned hCfgPol bridges hHonest Kz hτ hQ
    hT hI43 hI32 h21 hR hK hB3 hF rep43 rep32 closure tQ43 tQ32 hRed43 hRed32 A hA hAlgT hAlg43
    hAlg32
  have h2 : (tQ43 : ℝ) / 2 ^ 100 + (tQ32 : ℝ) / 2 ^ 100 = ((tQ43 : ℝ) + tQ32) / 2 ^ 100 := by
    ring
  linarith

end

end IxCCAiur.Compression.RunChain
