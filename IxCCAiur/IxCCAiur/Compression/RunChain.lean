import IxCCAiur.Compression.TerminalChain
import IxCCAiur.Compression.ShplonkStageKs

/-! # The compiled L3 chain as a probability statement over one run (BN254 terminal)

The L3 verifier (`verify_l3_proof_from_root_claims`, `IxL3PlonkVerifier.sol`) receives root
claims `c` and a terminal proof, recomputes the terminal digest `S = pol.terminalDigest pin c`
from the pinned statement policy and root key pin, and runs the `verify_v1` PLONK verifier on
the two limbs of `S`. This module bounds, over a finite sample space `Ω` (setup trapdoor and
random-oracle tables), the probability that this verifier accepts while the chain conclusion
fails.

## Composition of knowledge soundness

Every crossing is a knowledge-soundness assumption with an extractor class
(`KnowledgeSoundWith`): each algebraic adversary of the crossing's adversary class has an
extractor in the crossing's extractor class. The witness of each stage relation is what the
stage circuit's witness contains, namely the input bytes of the stage it verifies. The adversary
of each crossing runs the top adversary `A` and the extractors of the previous crossings:

* terminal (`PlonkBsb22KnowledgeSoundWith`): `advTerminal P A` states the terminal digest of
  `A`'s root claims; its extractor `ET` returns a wire assignment `w`, and the decoder `dec4`
  (the readout of the stage-4 input wires of the PLONK export) gives the stage-4 data
  `dec4 w : Data4` (key, policy, claims and proof bytes). The open compiler bridge
  (`TerminalToStage4DecBN254`) says that a satisfying `w` yields a compiled stage-4 witness
  under that key accepting those bytes;
* stage 4 → stage 3 (`CompressNarrowFixed`, `stepV1`; `ks43BN254`, packed SHPLONK):
  `adv43 … A ET` outputs the stage-4 key, policy and claims bytes as statement and the stage-3
  proof bytes; its extractor `E43` returns the stage-3 data `Data3`;
* stage 3 → stage 2 (`CompressGL`; `ks32BN254`, packed SHPLONK): `adv32 … A ET E43`; its
  extractor `E32` returns the `CompressWrap` bytes stage 2 verifies;
* stage 2 → stage 1 (`CompressWrap`, two-layer policy only; `ks21`, FRI): `adv21 … E32`; its
  extractor `E21` returns the root `CompressWrap` bytes;
* the root FRI step (`ksRoot`): `advRoot … E21` (or `… E32` under the single-layer policy).

The closure hypotheses (`ChainClosureToRootBN254`, `ChainClosureBN254`) ask each class to contain
the composition of `A` with extractors that lie in the previous extractor classes, never with
arbitrary functions.

The escape events are events of the run, computed from the same extracted data:

* `advKzg`: one of the two policy-byte pairs (stages 4 and 3) is a BLAKE3 collision of the
  in-circuit hash (`KzgBlake3CollisionResistant`);
* `advBlake3`: one of the statement-preimage or claims pairs (stage 2, and stage 1 under the
  two-layer policy) is a `Blake3.Pure.digest` collision (`Blake3CollisionResistant`);
* `advFold`: the stage-4 fold weight of the run lies in the (at most one-element) set of weights
  for which a failing current/predecessor pair folds to a passing accumulator
  (`FoldChallengeBoundBN254`).

## What is assumed

Every stage verifier below the terminal is the pure port of a shipped stage program, which
evaluates the concrete BLAKE3 (`KzgWire.blake3Hash`, `Blake3.Pure`) inside the next stage's
circuit; the sample point `ω` supplies only the setup. No random-oracle argument crosses such
an in-circuit verification. The assumptions about these verifiers, and about the native terminal
with its concrete SHA-256, are therefore heuristic: each is stated against an abstract adversary
class (read: a time bound) and an abstract extractor class (read: efficient extractors) with a
fixed error `ε`. The compiler-correctness bridge is a separate open Prop
(`CompilerBridgesBN254`).

## Result

`l3_run_chain_sound_bn254`: for an adversary `A` of the top class there are extractors
`ET, E43, E32, E21, ER` in their classes with

  `Pr[native terminal verifier accepts (c, proof) ∧ ¬ L3RunConclusionBN254 (anchors ω) c]`
  `≤ εQ(budget43 tA tET rc43 D) + εQ(budget32 tA tET tE43 rc32 D)`
  `  + εT + εI43 + εI32 + ε21 + εR + εK + εB + εF`,

where the two `εQ` terms come from `q`-DLOG through the AGM pairing step of the SHPLONK stages
(`ks43BN254_knowledgeSound`, `ks32BN254_knowledgeSound`, through
`ShplonkStageKs.shplonk_stage_knowledgeSound`): the reductions are proved correct, and that they
run within the budgets `budget43 tA tET rc43 D`, `budget32 tA tET tE43 rc32 D` is assumed
(`hRed43`, `hRed32`). The other terms are heuristic errors.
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
open IxCCAiur.Compression.TerminalChain
  (TerminalToStage4BN254 TerminalToStage4DecBN254 PlonkBsb22KnowledgeSoundWith)
open IxCCAiur.Compression.ShplonkAgm (AgmRep HonestAnchors bn254ShplonkCurve honestAnchors_bn254)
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

instance instDecidableBlake3Collision (a b : List UInt8) : Decidable (Blake3Collision a b) :=
  inferInstanceAs (Decidable (a ≠ b ∧ Blake3.Pure.digest a = Blake3.Pure.digest b))

instance instDecidableKzgBlake3Collision (a b : KzgWire.ByteList) :
    Decidable (KzgBlake3Collision a b) :=
  inferInstanceAs (Decidable (a ≠ b ∧ KzgWire.blake3Hash a = KzgWire.blake3Hash b))

/-- The first pair of the list satisfying the decidable relation `C`, or `d`. -/
def pickPair {α : Type} (C : α → α → Prop) [∀ a b, Decidable (C a b)] (d : α × α) :
    List (α × α) → α × α
  | [] => d
  | p :: ps => if C p.1 p.2 then p else pickPair C d ps

theorem pickPair_spec {α : Type} (C : α → α → Prop) [∀ a b, Decidable (C a b)] (d : α × α) :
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
theorem pickPair_not {α : Type} (C : α → α → Prop) [∀ a b, Decidable (C a b)] (d : α × α)
    (hd : ¬ C d.1 d.2) :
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


/-! ## Data extracted along a run -/

/-- Data stage 4 verifies: the stage-4 key and the policy, claims and proof bytes (the proof is
the stage-3 proof). -/
abbrev Data4 := KzgWire.PackedKey × List UInt8 × List UInt8 × List UInt8

/-- Data stage 3 verifies: key, key digest, stage index, and the policy, claims and proof bytes
(the proof is the stage-2 proof). -/
abbrev Data3 :=
  KzgWire.PackedKey × KzgWire.DigestWords × Nat × List UInt8 × List UInt8 × List UInt8

/-- Bytes a `CompressWrap` verification reads: key, claims and proof bytes. -/
abbrev WrapBytes := List UInt8 × List UInt8 × List UInt8

/-- The stage-3 program with the key, key digest and stage index of `d` accepts the input bytes
of `d` and outputs exactly the predecessor accumulator that stage 4 reads from its claims
`claimsB₄`. -/
def Carry43BN254 (P : ChainParamsBN254) (c : List UInt8) (claimsB₄ : List UInt8) (d : Data3) :
    Prop :=
  (KzgPackedPure.stepV1 KzgWire.bn254CurveParams d.1 d.2.1 P.cfg.policyDigest d.2.2.1
      (P.stmt c) (uint8ListToByteList d.2.2.2.1) (uint8ListToByteList d.2.2.2.2.1)
      (uint8ListToByteList d.2.2.2.2.2)).ok = 1 ∧
  (P.M.toG (prevAccOf KzgWire.bn254CurveParams P.cfg (P.stmt c) claimsB₄).1,
   P.M.toG (prevAccOf KzgWire.bn254CurveParams P.cfg (P.stmt c) claimsB₄).2) =
  (P.M.toG (KzgPackedPure.stepV1 KzgWire.bn254CurveParams d.1 d.2.1 P.cfg.policyDigest d.2.2.1
      (P.stmt c) (uint8ListToByteList d.2.2.2.1) (uint8ListToByteList d.2.2.2.2.1)
      (uint8ListToByteList d.2.2.2.2.2)).a,
   P.M.toG (KzgPackedPure.stepV1 KzgWire.bn254CurveParams d.1 d.2.1 P.cfg.policyDigest d.2.2.1
      (P.stmt c) (uint8ListToByteList d.2.2.2.1) (uint8ListToByteList d.2.2.2.2.1)
      (uint8ListToByteList d.2.2.2.2.2)).b)

/-! ## Stage arguments -/

/-- Statement of the stage-4 → stage-3 step: root claims and the stage-4 key, policy bytes and
claims bytes. -/
abbrev Stmt43 := List UInt8 × KzgWire.PackedKey × List UInt8 × List UInt8

/-- What stage 4 checks about the stage-3 proof `p`: `verifyAccumulatorV1` accepts, and both
the current pair (the packed-SHPLONK deferred pair of `p`) and the predecessor pair pass the
pairing check. -/
def Accept43BN254 (P : ChainParamsBN254) (anchors : P.bp.G2 × P.bp.G2) (x : Stmt43)
    (p : List UInt8) : Prop :=
  (final4 P x.2.1 x.1 (x.2.2.1, x.2.2.2, p)).ok = 1 ∧
  bn254DeferredVal P.bp anchors (P.M.toG (vrOf KzgWire.bn254CurveParams x.2.1 x.2.2.2 p).a,
    P.M.toG (vrOf KzgWire.bn254CurveParams x.2.1 x.2.2.2 p).b) = 1 ∧
  bn254DeferredVal P.bp anchors
    (P.M.toG (prevAccOf KzgWire.bn254CurveParams P.cfg (P.stmt x.1) x.2.2.2).1,
     P.M.toG (prevAccOf KzgWire.bn254CurveParams P.cfg (P.stmt x.1) x.2.2.2).2) = 1

/-- The stage-3 relation on the witness `w` (the data the stage-3 circuit verifies): a compiled
stage-3 witness with the key, key digest and stage index of `w`, and `w` carries the
predecessor accumulator stage 4 reads (`Carry43BN254`). -/
def Rel43BN254 (P : ChainParamsBN254) (x : Stmt43) (w : Data3) : Prop :=
  (∃ s₃ : Stage3Wit P x.1, s₃.key = w.1 ∧ s₃.keyDig = w.2.1 ∧ s₃.stage = w.2.2.1) ∧
  Carry43BN254 P x.1 x.2.2.2 w

/-- The stage-4 → stage-3 step as an argument: the proof is the stage-3 proof bytes, the
representations are AGM polynomials for the `G1` points, the anchors are those of the setup,
and the witness is the stage-3 data. -/
def ks43BN254 {Ω : Type} (S : Setting Ω) (P : ChainParamsBN254) (anch : S.SRS → P.bp.G2 × P.bp.G2)
    (g : P.bp.G1) (τOf : Ω → BN254Fr) : KsSpec Ω where
  setting := S
  Stmt := Stmt43
  Proof := List UInt8
  Rep := KzgWire.G1Point → BN254Fr[X]
  Wit := Data3
  verify ω x p := Accept43BN254 P (anch (S.srs ω)) x p
  repValid ω o := ∀ Q, AgmRep P.M g (τOf ω) Q (o.2.2 Q)
  rel _ x w := Rel43BN254 P x w

/-- Statement of the stage-3 → stage-2 step: root claims and the stage-3 key, key digest, stage
index, policy and claims bytes. -/
abbrev Stmt32 :=
  List UInt8 × KzgWire.PackedKey × KzgWire.DigestWords × Nat × List UInt8 × List UInt8

/-- What stage 3 checks about the stage-2 proof `p`: `stepV1` accepts and the packed-SHPLONK
deferred pair passes the pairing check. -/
def Accept32BN254 (P : ChainParamsBN254) (anchors : P.bp.G2 × P.bp.G2) (x : Stmt32)
    (p : List UInt8) : Prop :=
  (KzgPackedPure.stepV1 KzgWire.bn254CurveParams x.2.1 x.2.2.1 P.cfg.policyDigest x.2.2.2.1
    (P.stmt x.1) (uint8ListToByteList x.2.2.2.2.1) (uint8ListToByteList x.2.2.2.2.2)
    (uint8ListToByteList p)).ok = 1 ∧
  bn254DeferredVal P.bp anchors (P.M.toG (vrOf KzgWire.bn254CurveParams x.2.1 x.2.2.2.2.2 p).a,
    P.M.toG (vrOf KzgWire.bn254CurveParams x.2.1 x.2.2.2.2.2 p).b) = 1

/-- The stage-2 relation on the witness `w` (the `CompressWrap` bytes the stage-2 circuit
verifies): a compiled `CompressGL` witness over BN254 `Fr` on the terminal statement words of
the root claims exists, `CompressWrapAccepted` holds on those words and `w`, and the words are
the `CompressWrap` statement of `w`'s key and claims. -/
def Rel32BN254 (P : ChainParamsBN254) (x : Stmt32) (w : WrapBytes) : Prop :=
  Nonempty (IxccCompressWrapStageOfWords Aiur.Library.Field.BN254.F (P.glWords x.1)) ∧
  CompressWrapAccepted 0 0 0 0 0 0 0 0
    ((P.glWords x.1).getD 0 0) ((P.glWords x.1).getD 1 0) ((P.glWords x.1).getD 2 0)
    ((P.glWords x.1).getD 3 0) ((P.glWords x.1).getD 4 0) ((P.glWords x.1).getD 5 0)
    ((P.glWords x.1).getD 6 0) ((P.glWords x.1).getD 7 0)
    (ofUInt8List w.1) (ofUInt8List w.2.1) (ofUInt8List w.2.2) ∧
  P.glWords x.1 = rootStatementWords (Blake3.Pure.digest w.1) w.2.1

/-- The stage-3 → stage-2 step as an argument (witness: the stage-2 `CompressWrap` bytes). -/
def ks32BN254 {Ω : Type} (S : Setting Ω) (P : ChainParamsBN254) (anch : S.SRS → P.bp.G2 × P.bp.G2)
    (g : P.bp.G1) (τOf : Ω → BN254Fr) : KsSpec Ω where
  setting := S
  Stmt := Stmt32
  Proof := List UInt8
  Rep := KzgWire.G1Point → BN254Fr[X]
  Wit := WrapBytes
  verify ω x p := Accept32BN254 P (anch (S.srs ω)) x p
  repValid ω o := ∀ Q, AgmRep P.M g (τOf ω) Q (o.2.2 Q)
  rel _ x w := Rel32BN254 P x w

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

/-- The stage-1 relation on the witness `w` (the root `CompressWrap` bytes the stage-1 circuit
verifies): a compiled Goldilocks `CompressWrap` witness on the root words exists,
`CompressWrapAccepted` holds on the root words and `w`, and the root words are the
`CompressWrap` statement of `w`'s key and claims. -/
def Rel21 (P : ChainParamsBN254) (x : List UInt8 × List UInt8) (w : WrapBytes) : Prop :=
  Nonempty (IxccCompressWrapStageOfWords GLF (P.rootWords x.1)) ∧
  CompressWrapAccepted 0 0 0 0 0 0 0 0
    ((P.rootWords x.1).getD 0 0) ((P.rootWords x.1).getD 1 0) ((P.rootWords x.1).getD 2 0)
    ((P.rootWords x.1).getD 3 0) ((P.rootWords x.1).getD 4 0) ((P.rootWords x.1).getD 5 0)
    ((P.rootWords x.1).getD 6 0) ((P.rootWords x.1).getD 7 0)
    (ofUInt8List w.1) (ofUInt8List w.2.1) (ofUInt8List w.2.2) ∧
  P.rootWords x.1 = rootStatementWords (Blake3.Pure.digest w.1) w.2.1

/-- The stage-2 → stage-1 step (FRI over Goldilocks; witness: the root `CompressWrap` bytes). -/
def ks21 {Ω : Type} (S : Setting Ω) (P : ChainParamsBN254) : KsSpec Ω where
  setting := S
  Stmt := List UInt8 × List UInt8
  Proof := List UInt8
  Rep := Unit
  Wit := WrapBytes
  verify _ x p := Accept21 P x p
  repValid _ _ := True
  rel _ x w := Rel21 P x w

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
What is extracted, by an extractor of the class `ℰ`: for the stage-3 proof that stage 4 accepted
(`verifyAccumulatorV1` and both pairing checks), the stage-3 data (key, key digest, stage index
and input bytes) of a compiled stage-3 witness (`IxccKzgStepV1Stage…`) whose output accumulator
is the predecessor stage 4 read (`Carry43…`). The verifier is the pure port of the shipped
stage-4 program with the concrete BLAKE3 transcript; `ω` supplies only the setup anchors.
Setting: algebraic group model over the stage setup (representations `rep`), setup from a
ceremony with one honest contributor. For BN254 this Prop is derived
(`ks43BN254_knowledgeSound`) from the proved `q`-DLOG pairing step and the heuristic
`ShplonkIopKnowledgeSound`. -/
def Stage43KnowledgeSoundBN254 {Ω : Type} [Fintype Ω] (S : Setting Ω) (P : ChainParamsBN254)
    (anch : S.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1) (τOf : Ω → BN254Fr)
    (𝒜 : StageClass (ks43BN254 S P anch g τOf)) (ℰ : (ks43BN254 S P anch g τOf).ExtClass)
    (ε : ℝ) : Prop :=
  KnowledgeSoundWith (ks43BN254 S P anch g τOf) 𝒜 ℰ ε

/-- **Named assumption (heuristic assumption about the concrete-hash verifier): the stage-3 →
stage-2 packed-SHPLONK step (BN254).**
What is extracted, by an extractor of the class `ℰ`: for the stage-2 proof that stage 3 accepted
(`stepV1` and the pairing check of its deferred pair), the `CompressWrap` bytes verified by a
compiled `CompressGL` witness over the scalar field on the terminal statement words of the root
claims. Verifier and setting as `Stage43KnowledgeSound…`; derived for BN254 by
`ks32BN254_knowledgeSound`. -/
def Stage32KnowledgeSoundBN254 {Ω : Type} [Fintype Ω] (S : Setting Ω) (P : ChainParamsBN254)
    (anch : S.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1) (τOf : Ω → BN254Fr)
    (𝒜 : StageClass (ks32BN254 S P anch g τOf)) (ℰ : (ks32BN254 S P anch g τOf).ExtClass)
    (ε : ℝ) : Prop :=
  KnowledgeSoundWith (ks32BN254 S P anch g τOf) 𝒜 ℰ ε

/-- **Named assumption (heuristic assumption about the concrete-hash verifier): the stage-2 →
stage-1 FRI step (two-layer policy).**
What is extracted, by an extractor of the class `ℰ`: for the `CompressWrap` proof stage 2
accepted on the wrap statement under the pinned wrap key, the root `CompressWrap` bytes verified
by a compiled Goldilocks `CompressWrap` witness on the root statement words. The verifier is the
pure port of the stage-2 program's STARK verifier with the concrete BLAKE3 transcript, run
inside the stage-2 circuit. CertiFRI's random-oracle theorem covers a natively verified proof
only and does not apply; its single-proof figure is a heuristic estimate of `ε` for adversaries
of the class `𝒜`. -/
def Stage21KnowledgeSound {Ω : Type} [Fintype Ω] (S : Setting Ω) (P : ChainParamsBN254)
    (𝒜 : StageClass (ks21 S P)) (ℰ : (ks21 S P).ExtClass) (ε : ℝ) : Prop :=
  KnowledgeSoundWith (ks21 S P) 𝒜 ℰ ε

/-- **Named assumption (heuristic assumption about the concrete-hash verifier): the root FRI
step.**
What is established: for the root `CompressWrap` proof accepted under the pinned root key on the
root statement of `c`, an accepted `ix_aggr` tree whose root statement `c` binds exists (the
witness is trivial; `RunChain.ksRootC` returns the children). Verifier and heuristic estimate
as `Stage21KnowledgeSound`. The truth of the root statement rests on this assumption. -/
def RootKnowledgeSound {Ω : Type} [Fintype Ω] (S : Setting Ω) (P : ChainParamsBN254)
    (𝒜 : StageClass (ksRoot S P)) (ℰ : (ksRoot S P).ExtClass) (ε : ℝ) : Prop :=
  KnowledgeSoundWith (ksRoot S P) 𝒜 ℰ ε

/-! ## Outputs of the composed adversaries

Every composed adversary runs `A` (output `o = (c, proof, rep)`) and then a deterministic
post-processing that applies the extractors of the previous crossings to the outputs of the
previous composed adversaries. -/

/-- The statement of the stage-4 → stage-3 step for root claims `c` and stage-4 data `d`. -/
def stmt43Of (c : List UInt8) (d : Data4) : Stmt43 := (c, d.1, d.2.1, d.2.2.1)

/-- The statement of the stage-3 → stage-2 step for root claims `c` and stage-3 data `d`. -/
def stmt32Of (c : List UInt8) (d : Data3) : Stmt32 :=
  (c, d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1)

/-- Root key and proof bytes of the run: from the stage-2 bytes `d2` (single layer) or the
stage-1 bytes `d1` (two layers). -/
def rootBytesOf (P : ChainParamsBN254) (d2 d1 : WrapBytes) : List UInt8 × List UInt8 :=
  match P.pol with
  | .singleLayerDirect => (d2.1, d2.2.2)
  | .twoLayerWrap _ => (d1.1, d1.2.2)

section Outputs

variable {Ω : Type} {S : Setting Ω} {R : Type} (P : ChainParamsBN254)
  (dec4 : (Nat → BN254Fr) → Data4)
  (rep43 : S.SRS → List UInt8 × List UInt8 × R → Data4 → KzgWire.G1Point → BN254Fr[X])
  (rep32 : S.SRS → List UInt8 × List UInt8 × R → Data3 → KzgWire.G1Point → BN254Fr[X])
  (ET : Vector UInt8 32 × List UInt8 × R → Nat → BN254Fr)
  (E43 : Stmt43 × List UInt8 × (KzgWire.G1Point → BN254Fr[X]) → Data3)
  (E32 : Stmt32 × List UInt8 × (KzgWire.G1Point → BN254Fr[X]) → WrapBytes)
  (E21 : (List UInt8 × List UInt8) × List UInt8 × Unit → WrapBytes)
  (s : S.SRS) (o : List UInt8 × List UInt8 × R)

/-- The terminal statement, proof and representations of `A`'s output `o`. -/
def termOut : Vector UInt8 32 × List UInt8 × R :=
  (P.pol.terminalDigest P.manifest.rootKeyPin o.1, o.2.1, o.2.2)

/-- The stage-4 data decoded from the terminal extractor's wire assignment. -/
def d4Of : Data4 := dec4 (ET (termOut P o))

/-- The output of the stage-3 proof adversary. -/
def out43 : Stmt43 × List UInt8 × (KzgWire.G1Point → BN254Fr[X]) :=
  (stmt43Of o.1 (d4Of P dec4 ET o), (d4Of P dec4 ET o).2.2.2, rep43 s o (d4Of P dec4 ET o))

/-- The stage-3 data extracted by `E43`. -/
def d3Of : Data3 := E43 (out43 P dec4 rep43 ET s o)

/-- The output of the stage-2 proof adversary. -/
def out32 : Stmt32 × List UInt8 × (KzgWire.G1Point → BN254Fr[X]) :=
  (stmt32Of o.1 (d3Of P dec4 rep43 ET E43 s o), (d3Of P dec4 rep43 ET E43 s o).2.2.2.2.2,
    rep32 s o (d3Of P dec4 rep43 ET E43 s o))

/-- The stage-2 `CompressWrap` bytes extracted by `E32`. -/
def d2Of : WrapBytes := E32 (out32 P dec4 rep43 rep32 ET E43 s o)

/-- The output of the stage-1 proof adversary. -/
def out21 : (List UInt8 × List UInt8) × List UInt8 × Unit :=
  ((o.1, (d2Of P dec4 rep43 rep32 ET E43 E32 s o).1),
    (d2Of P dec4 rep43 rep32 ET E43 E32 s o).2.2, ())

/-- The root `CompressWrap` bytes extracted by `E21`. -/
def d1Of : WrapBytes := E21 (out21 P dec4 rep43 rep32 ET E43 E32 s o)

/-- The output of the root proof adversary. -/
def outRoot : (List UInt8 × List UInt8) × List UInt8 × Unit :=
  ((o.1, (rootBytesOf P (d2Of P dec4 rep43 rep32 ET E43 E32 s o)
      (d1Of P dec4 rep43 rep32 ET E43 E32 E21 s o)).1),
    (rootBytesOf P (d2Of P dec4 rep43 rep32 ET E43 E32 s o)
      (d1Of P dec4 rep43 rep32 ET E43 E32 E21 s o)).2, ())

end Outputs

/-! ## Escape values of a run -/

/-- The policy-byte pair a stage hands to the in-circuit BLAKE3 against the manifest policy. -/
def policyPair (P : ChainParamsBN254) (polB : List UInt8) : KzgWire.ByteList × KzgWire.ByteList :=
  (uint8ListToByteList (chainPolicyToCert (KzgWire.readChainPolicy KzgWire.bn254CurveParams (uint8ListToByteList polB)).policy).encode,
   uint8ListToByteList P.manifest.policy.encode)

/-- The policy-byte pairs of the run (stages 4 and 3). -/
def kzgPairsOf (P : ChainParamsBN254) (d4 : Data4) (d3 : Data3) :
    List (KzgWire.ByteList × KzgWire.ByteList) :=
  [policyPair P d4.2.1, policyPair P d3.2.2.2.1]

/-- The `CompressWrap` statement preimage of a key digest and claims bytes. -/
def cwPre (k : Vector UInt8 32) (cl : List UInt8) : List UInt8 :=
  compressWrapPreimage k.toList (Blake3.Pure.digest cl).toList

/-- Statement-preimage and claims pairs between accepted bytes `(kb, cb)` and the expected key
digest `k` and claims `cl`, in both orders. -/
def wrapPairs (kb cb : List UInt8) (k : Vector UInt8 32) (cl : List UInt8) :
    List (List UInt8 × List UInt8) :=
  [(cwPre (Blake3.Pure.digest kb) cb, cwPre k cl), (cwPre k cl, cwPre (Blake3.Pure.digest kb) cb),
   (cb, cl), (cl, cb)]

/-- The BLAKE3 pairs of the run (stage-2 bytes, and stage-1 bytes under the two-layer policy). -/
def blakePairsOf (P : ChainParamsBN254) (c : List UInt8) (d2 d1 : WrapBytes) :
    List (List UInt8 × List UInt8) :=
  match P.pol with
  | .singleLayerDirect => wrapPairs d2.1 d2.2.1 P.manifest.rootKeyPin c
  | .twoLayerWrap wp =>
    wrapPairs d2.1 d2.2.1 wp.wrapKeyDigest (wp.claimsBytes (P.rootWords c)) ++
      wrapPairs d1.1 d1.2.1 P.manifest.rootKeyPin c

/-- The stage-4 fold query of the run for root claims `c` and stage-4 data `d`. -/
def foldQueryOf (P : ChainParamsBN254) (c : List UInt8) (d : Data4) : FoldQuery :=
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
    chainPolicyToCert (KzgWire.readChainPolicy KzgWire.bn254CurveParams (uint8ListToByteList polB₄)).policy =
      P.manifest.policy ∧
    KzgWire.seedBindsPackedKey KzgWire.bn254CurveParams s₄.key.seed s₄.key.circuits s₄.key.fixed = 1 ∧
    KzgWire.fListLen (final4 P s₄.key c (polB₄, claimsB₄, proofB₄)).affineWords =
      aiurTerminalOutputsBN254) ∧
  (∃ (s₃ : Stage3Wit P c) (polB₃ : List UInt8),
    (extractWidthROM s₃.romWidths s₃.romLayout
      (romTracesOf s₃.callableId s₃.cert.plan s₃.fixedMaps s₃.logBlowup s₃.traces)).Valid ∧
    chainPolicyToCert (KzgWire.readChainPolicy KzgWire.bn254CurveParams (uint8ListToByteList polB₃)).policy =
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
    chainPolicyToCert (KzgWire.readChainPolicy KzgWire.bn254CurveParams (uint8ListToByteList polB₄)).policy =
      P.manifest.policy ∧
    KzgWire.seedBindsPackedKey KzgWire.bn254CurveParams s₄.key.seed s₄.key.circuits s₄.key.fixed = 1 ∧
    KzgWire.fListLen (final4 P s₄.key c (polB₄, claimsB₄, proofB₄)).affineWords =
      aiurTerminalOutputsBN254) ∧
  (∃ (s₃ : Stage3Wit P c) (polB₃ : List UInt8),
    (extractWidthROM s₃.romWidths s₃.romLayout
      (romTracesOf s₃.callableId s₃.cert.plan s₃.fixedMaps s₃.logBlowup s₃.traces)).Valid ∧
    chainPolicyToCert (KzgWire.readChainPolicy KzgWire.bn254CurveParams (uint8ListToByteList polB₃)).policy =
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

/-! ## Deterministic core: the stage relations on the extracted data and no escape give the
conclusion -/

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

/-- **Deterministic core of the run chain up to the root (BN254).** For root claims `c` and
extracted data `d4, d3, d2, d1` such that a compiled stage-4 witness under the key of `d4`
accepts the bytes of `d4` with a passing folded accumulator, each stage relation holds on the
next extracted data whenever the stage verifier accepts, and no escape value of the data is a
collision or a bad fold weight: the non-root conjuncts of the chain conclusion hold and the root
proof of the run (`rootBytesOf`) is accepted under its key bytes on `c`. -/
theorem run_chain_core_to_root_bn254 {sha256 : List UInt8 → List UInt8} (P : ChainParamsBN254)
    (hPinned : ManifestPinned sha256 P.manifest)
    (hCfgPol : P.cfg.policyDigest =
      KzgWire.blake3HashWords (uint8ListToByteList P.manifest.policy.encode))
    (anchors : P.bp.G2 × P.bp.G2) (c : List UInt8) (d4 : Data4) (d3 : Data3) (d2 d1 : WrapBytes)
    (h4 : ∃ s₄ : Stage4Wit P anchors c, s₄.key = d4.1 ∧
      (final4 P s₄.key c d4.2).ok = 1 ∧
      bn254DeferredVal P.bp anchors (P.M.toG (final4 P s₄.key c d4.2).a,
        P.M.toG (final4 P s₄.key c d4.2).b) = 1)
    (h43 : Accept43BN254 P anchors (stmt43Of c d4) d4.2.2.2 → Rel43BN254 P (stmt43Of c d4) d3)
    (h32 : Accept32BN254 P anchors (stmt32Of c d3) d3.2.2.2.2.2 →
      Rel32BN254 P (stmt32Of c d3) d2)
    (h21 : Accept21 P (c, d2.1) d2.2.2 → Rel21 P (c, d2.1) d1)
    (nK : ¬ ∃ p ∈ kzgPairsOf P d4 d3, KzgBlake3Collision p.1 p.2)
    (nB : ¬ ∃ p ∈ blakePairsOf P c d2 d1, Blake3Collision p.1 p.2)
    (nF : ¬ FoldBadBN254 P.bp P.M anchors (foldQueryOf P c d4)) :
    L3RunNonRootConclusionBN254 P anchors c ∧
      AcceptRoot P (c, (rootBytesOf P d2 d1).1) (rootBytesOf P d2 d1).2 := by
  have ⟨hfrPos, hfrLt⟩ := bn254CurveParams_frMod_bounds
  obtain ⟨key₄, polB₄', claimsB₄', proofB₄'⟩ := d4
  obtain ⟨key₃, kd₃, st₃, polB₃', claimsB₃', proofB₃'⟩ := d3
  obtain ⟨keyB₂, claimsB₂, proofB₂⟩ := d2
  obtain ⟨keyB₁, claimsB₁, proofB₁⟩ := d1
  -- Stage 4
  obtain ⟨s₄, rfl, hAcc₄, hTerm₄⟩ := h4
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
  have hpolEnc₄' : (chainPolicyToCert (KzgWire.readChainPolicy KzgWire.bn254CurveParams (uint8ListToByteList polB₄')).policy).encode = polB₄' := by
    rw [hpolS₄.2.2.2.2.2.2.2.2.2.2]; exact byteListToUInt8List_uint8ListToByteList polB₄'
  have hPolDigEq₄ : KzgWire.blake3HashWords (uint8ListToByteList
      (chainPolicyToCert (KzgWire.readChainPolicy KzgWire.bn254CurveParams (uint8ListToByteList polB₄')).policy).encode) =
      KzgWire.blake3HashWords (uint8ListToByteList P.manifest.policy.encode) := by
    rw [hpolEnc₄', hPolHash₄, hCfgPol]
  rcases kzg_policyDigest_binds_or_collision (hpolS₄.2.2.2.2.2.2.2.2.2.1 .bn254 rfl) hPinned.policy_wf hPolDigEq₄ with
    hColPol₄ | hPolEq₄
  · exact (nK ⟨policyPair P polB₄', by simp [kzgPairsOf], hColPol₄⟩).elim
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
  have hBoth : bn254DeferredVal P.bp anchors
        (P.M.toG (vrOf KzgWire.bn254CurveParams s₄.key claimsB₄' proofB₄').a,
         P.M.toG (vrOf KzgWire.bn254CurveParams s₄.key claimsB₄' proofB₄').b) = 1 ∧
      bn254DeferredVal P.bp anchors
        (P.M.toG (prevAccOf KzgWire.bn254CurveParams P.cfg (P.stmt c) claimsB₄').1,
         P.M.toG (prevAccOf KzgWire.bn254CurveParams P.cfg (P.stmt c) claimsB₄').2) = 1 := by
    by_contra hnot
    exact nF ⟨hFold1, hnot⟩
  -- Stage 4 → stage 3
  obtain ⟨⟨s₃, rfl, rfl, rfl⟩, hStepOk₃, hcarry⟩ := h43 ⟨hAcc₄, hBoth.1, hBoth.2⟩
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
  have hpolEnc₃' : (chainPolicyToCert (KzgWire.readChainPolicy KzgWire.bn254CurveParams (uint8ListToByteList polB₃')).policy).encode = polB₃' := by
    rw [hpolS₃'.2.2.2.2.2.2.2.2.2.2]; exact byteListToUInt8List_uint8ListToByteList polB₃'
  have hPolDigEq₃ : KzgWire.blake3HashWords (uint8ListToByteList
      (chainPolicyToCert (KzgWire.readChainPolicy KzgWire.bn254CurveParams (uint8ListToByteList polB₃')).policy).encode) =
      KzgWire.blake3HashWords (uint8ListToByteList P.manifest.policy.encode) := by
    rw [hpolEnc₃', hPolHash₃', hCfgPol]
  rcases kzg_policyDigest_binds_or_collision (hpolS₃'.2.2.2.2.2.2.2.2.2.1 .bn254 rfl) hPinned.policy_wf hPolDigEq₃ with
    hColPol₃ | hPolEq₃
  · exact (nK ⟨policyPair P polB₃', by simp [kzgPairsOf], hColPol₃⟩).elim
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
  obtain ⟨_, hAcc₂, hStmt₂⟩ := h32 ⟨hStepOk₃', hCur1One⟩
  have hAcc₂' : CompressWrapAccepted 0 0 0 0 0 0 0 0
      ((P.glWords c).getD 0 0) ((P.glWords c).getD 1 0) ((P.glWords c).getD 2 0)
      ((P.glWords c).getD 3 0) ((P.glWords c).getD 4 0) ((P.glWords c).getD 5 0)
      ((P.glWords c).getD 6 0) ((P.glWords c).getD 7 0)
      (ofUInt8List keyB₂) (ofUInt8List claimsB₂) (ofUInt8List proofB₂) := hAcc₂
  have hStmt₂' : P.glWords c = rootStatementWords (Blake3.Pure.digest keyB₂) claimsB₂ := hStmt₂
  have hStage4 : ∃ (s₄ : Stage4Wit P anchors c) (polB₄ claimsB₄ proofB₄ : List UInt8),
      (extractWidthROM s₄.romWidths s₄.romLayout
        (romTracesOf s₄.callableId s₄.cert.plan s₄.fixedMaps s₄.logBlowup s₄.traces)).Valid ∧
      chainPolicyToCert (KzgWire.readChainPolicy KzgWire.bn254CurveParams (uint8ListToByteList polB₄)).policy =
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
      chainPolicyToCert (KzgWire.readChainPolicy KzgWire.bn254CurveParams (uint8ListToByteList polB₃)).policy =
        P.manifest.policy ∧
      KzgWire.seedBindsPackedKey KzgWire.bn254CurveParams s₃.key.seed s₃.key.circuits s₃.key.fixed = 1 :=
    ⟨s₃, polB₃', hrom₃, hPolEq₃, hkb₃'⟩
  -- Statement binding, by policy
  cases hPolCase : P.pol with
  | singleLayerDirect =>
    have hW : P.glWords c = P.rootWords c := by
      simp only [ChainParamsBN254.glWords, StatementPolicy.terminalStatementWords, hPolCase,
        StatementPolicy.glStatementWords]
    rw [hW] at hStmt₂'
    rcases wrap_binds_or_pair (kb := keyB₂) (cb := claimsB₂) (k := P.manifest.rootKeyPin) (cl := c)
        hStmt₂' with ⟨p, hp, hc⟩ | ⟨hRkPin, hClEq⟩
    · exact (nB ⟨p, by simp only [blakePairsOf, hPolCase]; exact hp, hc⟩).elim
    have hAccR : AcceptRoot P (c, keyB₂) proofB₂ := by
      refine ⟨hRkPin, ?_⟩
      have h := hAcc₂'
      rw [hW, hClEq] at h
      exact h
    have hrb : rootBytesOf P (keyB₂, claimsB₂, proofB₂) (keyB₁, claimsB₁, proofB₁) =
        (keyB₂, proofB₂) := by
      simp only [rootBytesOf, hPolCase]
    exact ⟨⟨hStage4, hStage3, ⟨keyB₂, claimsB₂, proofB₂, hAcc₂'⟩,
      by simp only [StatementPolicy.whenTwoLayer, hPolCase]⟩, by rw [hrb]; exact hAccR⟩
  | twoLayerWrap wp =>
    have hW : P.glWords c = wp.glStatementWords (P.rootWords c) := by
      simp only [ChainParamsBN254.glWords, StatementPolicy.terminalStatementWords, hPolCase,
        StatementPolicy.glStatementWords]
    have hStmt₂'' := hStmt₂'
    rw [hW] at hStmt₂''
    rcases wrap_binds_or_pair (kb := keyB₂) (cb := claimsB₂) (k := wp.wrapKeyDigest)
        (cl := wp.claimsBytes (P.rootWords c)) hStmt₂'' with ⟨p, hp, hc⟩ | ⟨hWkPin, hWcEq⟩
    · exact (nB ⟨p, by
        simp only [blakePairsOf, hPolCase, List.mem_append]; exact Or.inl hp, hc⟩).elim
    -- Stage 2 → stage 1
    have hacc21 : Accept21 P (c, keyB₂) proofB₂ := by
      unfold Accept21
      rw [hPolCase]
      refine ⟨hWkPin, ?_⟩
      have h := hAcc₂'
      rw [hW, hWcEq] at h
      exact h
    obtain ⟨_, hAcc₁, hStmt₁⟩ := h21 hacc21
    have hAcc₁' : CompressWrapAccepted 0 0 0 0 0 0 0 0
        ((P.rootWords c).getD 0 0) ((P.rootWords c).getD 1 0) ((P.rootWords c).getD 2 0)
        ((P.rootWords c).getD 3 0) ((P.rootWords c).getD 4 0) ((P.rootWords c).getD 5 0)
        ((P.rootWords c).getD 6 0) ((P.rootWords c).getD 7 0)
        (ofUInt8List keyB₁) (ofUInt8List claimsB₁) (ofUInt8List proofB₁) := hAcc₁
    have hStmt₁' : P.rootWords c = rootStatementWords (Blake3.Pure.digest keyB₁) claimsB₁ :=
      hStmt₁
    rcases wrap_binds_or_pair (kb := keyB₁) (cb := claimsB₁) (k := P.manifest.rootKeyPin) (cl := c)
        hStmt₁' with ⟨p, hp, hc⟩ | ⟨hRkPin, hRcEq⟩
    · exact (nB ⟨p, by
        simp only [blakePairsOf, hPolCase, List.mem_append]; exact Or.inr hp, hc⟩).elim
    have hAccR : AcceptRoot P (c, keyB₁) proofB₁ := by
      refine ⟨hRkPin, ?_⟩
      have h := hAcc₁'
      rw [hRcEq] at h
      exact h
    have hrb : rootBytesOf P (keyB₂, claimsB₂, proofB₂) (keyB₁, claimsB₁, proofB₁) =
        (keyB₁, proofB₁) := by
      simp only [rootBytesOf, hPolCase]
    exact ⟨⟨hStage4, hStage3, ⟨keyB₂, claimsB₂, proofB₂, hAcc₂'⟩,
      by simp only [StatementPolicy.whenTwoLayer, hPolCase]; exact ⟨keyB₁, proofB₁, hRkPin, hAccR.2⟩⟩,
      by rw [hrb]; exact hAccR⟩

/-- **Deterministic core of the run chain (BN254).** The hypotheses of
`run_chain_core_to_root_bn254` and the root relation for the root bytes of the run whenever the
root verifier accepts give the chain conclusion. -/
theorem run_chain_core_bn254 {sha256 : List UInt8 → List UInt8} (P : ChainParamsBN254)
    (hPinned : ManifestPinned sha256 P.manifest)
    (hCfgPol : P.cfg.policyDigest =
      KzgWire.blake3HashWords (uint8ListToByteList P.manifest.policy.encode))
    (anchors : P.bp.G2 × P.bp.G2) (c : List UInt8) (d4 : Data4) (d3 : Data3) (d2 d1 : WrapBytes)
    (h4 : ∃ s₄ : Stage4Wit P anchors c, s₄.key = d4.1 ∧
      (final4 P s₄.key c d4.2).ok = 1 ∧
      bn254DeferredVal P.bp anchors (P.M.toG (final4 P s₄.key c d4.2).a,
        P.M.toG (final4 P s₄.key c d4.2).b) = 1)
    (h43 : Accept43BN254 P anchors (stmt43Of c d4) d4.2.2.2 → Rel43BN254 P (stmt43Of c d4) d3)
    (h32 : Accept32BN254 P anchors (stmt32Of c d3) d3.2.2.2.2.2 →
      Rel32BN254 P (stmt32Of c d3) d2)
    (h21 : Accept21 P (c, d2.1) d2.2.2 → Rel21 P (c, d2.1) d1)
    (hR : AcceptRoot P (c, (rootBytesOf P d2 d1).1) (rootBytesOf P d2 d1).2 →
      RelRoot P (c, (rootBytesOf P d2 d1).1))
    (nK : ¬ ∃ p ∈ kzgPairsOf P d4 d3, KzgBlake3Collision p.1 p.2)
    (nB : ¬ ∃ p ∈ blakePairsOf P c d2 d1, Blake3Collision p.1 p.2)
    (nF : ¬ FoldBadBN254 P.bp P.M anchors (foldQueryOf P c d4)) :
    L3RunConclusionBN254 P anchors c := by
  obtain ⟨hS, hacc⟩ :=
    run_chain_core_to_root_bn254 P hPinned hCfgPol anchors c d4 d3 d2 d1 h4 h43 h32 h21 nK nB nF
  exact l3RunConclusionBN254_of_root P hS hacc (hR hacc)

/-! ## The SHPLONK stages from `q`-DLOG and the IOP step -/

/-- The stage-4 → stage-3 step as a packed-SHPLONK opening: `verifyAccumulatorV1` runs
`verifyPacked` on the stage-3 proof, and the current pair is its deferred pair. -/
def view43BN254 {Ω : Type} (S : Setting Ω) (P : ChainParamsBN254)
    (anch : S.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1) (τOf : Ω → BN254Fr)
    (hHonest : ∀ ω, HonestAnchors P.bp g (anch (S.srs ω)) (τOf ω)) :
    ShplonkView (ks43BN254 S P anch g τOf) (bn254ShplonkCurve P.bp P.M) where
  g := g
  anchors ω := anch (S.srs ω)
  τOf := τOf
  honest ω := honestAnchors_bn254 P.M (hHonest ω)
  opening x p := some
    (x.2.1, (KzgWire.readPackedProof KzgWire.bn254CurveParams (uint8ListToByteList p)).proof,
      (KzgWire.readClaims KzgWire.bn254CurveParams (uint8ListToByteList x.2.2.2)).claims)
  accepts ω x p hv := by
    obtain ⟨hok, hpair, _⟩ := hv
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hvrOk, _, _, _⟩ := verifyAccumulatorV1_sound hok
    exact ⟨_, rfl, hvrOk, hpair⟩
  rep r := r
  rep_valid _ _ h := h

/-- The stage-3 → stage-2 step as a packed-SHPLONK opening: `stepV1` runs `verifyPacked` on
the stage-2 proof. -/
def view32BN254 {Ω : Type} (S : Setting Ω) (P : ChainParamsBN254)
    (anch : S.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1) (τOf : Ω → BN254Fr)
    (hHonest : ∀ ω, HonestAnchors P.bp g (anch (S.srs ω)) (τOf ω)) :
    ShplonkView (ks32BN254 S P anch g τOf) (bn254ShplonkCurve P.bp P.M) where
  g := g
  anchors ω := anch (S.srs ω)
  τOf := τOf
  honest ω := honestAnchors_bn254 P.M (hHonest ω)
  opening x p := some
    (x.2.1, (KzgWire.readPackedProof KzgWire.bn254CurveParams (uint8ListToByteList p)).proof,
      (KzgWire.readClaims KzgWire.bn254CurveParams (uint8ListToByteList x.2.2.2.2.2)).claims)
  accepts ω x p hv := by
    obtain ⟨hok, hpair⟩ := hv
    obtain ⟨_, _, _, _, _, _, _, _, _, hvrOk, _, _⟩ := stepV1_sound hok
    exact ⟨_, rfl, hvrOk, hpair⟩
  rep r := r
  rep_valid _ _ h := h

open Ix.Cert.Crypto.KzgAgm (PairingSetting KzgSetting QDlogHard) in
/-- **Stage-4 → stage-3 knowledge soundness from `q`-DLOG and the SHPLONK IOP step.** The
pairing step is proved (`ShplonkStageKs.shplonk_stage_knowledgeSound`); the IOP step is the
heuristic assumption `ShplonkIopKnowledgeSound` for the class `𝒜` with extractor class `ℰ` and
error `εI`. -/
theorem ks43BN254_knowledgeSound {Ω : Type} [Fintype Ω] (S : Setting Ω) (P : ChainParamsBN254)
    (anch : S.SRS → P.bp.G2 × P.bp.G2) (g : P.bp.G1) (τOf : Ω → BN254Fr)
    (hHonest : ∀ ω, HonestAnchors P.bp g (anch (S.srs ω)) (τOf ω))
    {PS : PairingSetting BN254Fr} {D : ℕ} (Kz : KzgSetting S PS D)
    (hτ : ∀ ω, Kz.τOf ω = τOf ω)
    {BudQ : ℕ → (S.SRS → OracleComp S.Q S.R BN254Fr) → Prop} {εQ : ℕ → ℝ}
    (hQ : QDlogHard Kz BudQ εQ)
    {𝒜 : StageClass (ks43BN254 S P anch g τOf)} {ℰ : (ks43BN254 S P anch g τOf).ExtClass}
    {εI : ℝ}
    (hI : ShplonkIopKnowledgeSound (ks43BN254 S P anch g τOf) (view43BN254 S P anch g τOf hHonest)
      𝒜 ℰ εI)
    (tQ : ℕ)
    (hRed : ∀ A, 𝒜 A → BudQ tQ (rootReduction Kz (view43BN254 S P anch g τOf hHonest) A).run) :
    Stage43KnowledgeSoundBN254 S P anch g τOf 𝒜 ℰ (εQ tQ + εI) :=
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
    {𝒜 : StageClass (ks32BN254 S P anch g τOf)} {ℰ : (ks32BN254 S P anch g τOf).ExtClass}
    {εI : ℝ}
    (hI : ShplonkIopKnowledgeSound (ks32BN254 S P anch g τOf) (view32BN254 S P anch g τOf hHonest)
      𝒜 ℰ εI)
    (tQ : ℕ)
    (hRed : ∀ A, 𝒜 A → BudQ tQ (rootReduction Kz (view32BN254 S P anch g τOf hHonest) A).run) :
    Stage32KnowledgeSoundBN254 S P anch g τOf 𝒜 ℰ (εQ tQ + εI) :=
  shplonk_stage_knowledgeSound _ _ Kz hτ hQ hI tQ hRed

/-! ## Budgets of the `q`-DLOG reductions

Lean has no model of running time: the `q`-DLOG assumption `QDlogHard Kz BudQ εQ` is stated for
an abstract budget predicate `BudQ`, and the hypotheses `hRed43`, `hRed32` of the run-chain
theorems, that the two reductions satisfy `BudQ` at the budgets below, are the only statements
about running time. -/

/-- The budget of the stage-4 → stage-3 reduction: the top adversary's budget `tA`, the terminal
extractor's budget `tET`, and the reduction's own work (`ReductionCost.total`) for SHPLONK
polynomials of degree at most `D + 1` over a setup of degree `D`. -/
def budget43 (tA tET : ℕ) (rc : ReductionCost) (D : ℕ) : ℕ := tA + tET + rc.total (D + 1)

/-- The budget of the stage-3 → stage-2 reduction: `tA`, `tET`, the stage-4 → stage-3
extractor's budget `tE43`, and the reduction's own work. -/
def budget32 (tA tET tE43 : ℕ) (rc : ReductionCost) (D : ℕ) : ℕ :=
  tA + tET + tE43 + rc.total (D + 1)

/-! ## The composed adversaries -/

section Adversaries

variable {Ω : Type} {S : Setting Ω} {R : Type} (P : ChainParamsBN254)
  (dec4 : (Nat → BN254Fr) → Data4)
  (rep43 : S.SRS → List UInt8 × List UInt8 × R → Data4 → KzgWire.G1Point → BN254Fr[X])
  (rep32 : S.SRS → List UInt8 × List UInt8 × R → Data3 → KzgWire.G1Point → BN254Fr[X])
  (A : Adversary S (List UInt8 × List UInt8 × R))
  (ET : Vector UInt8 32 × List UInt8 × R → Nat → BN254Fr)
  (E43 : Stmt43 × List UInt8 × (KzgWire.G1Point → BN254Fr[X]) → Data3)
  (E32 : Stmt32 × List UInt8 × (KzgWire.G1Point → BN254Fr[X]) → WrapBytes)
  (E21 : (List UInt8 × List UInt8) × List UInt8 × Unit → WrapBytes)

/-- The terminal adversary: run `A` and state the terminal digest of its root claims. -/
def advTerminal : Adversary S (Vector UInt8 32 × List UInt8 × R) :=
  A.post fun _ o => termOut P o

/-- The stage-3 proof adversary: run `A`, decode the stage-4 data from the wire assignment the
terminal extractor `ET` returns, and output its key, policy and claims bytes as statement, its
stage-3 proof bytes, and the representation `rep43` of the stage-3 proof points. -/
def adv43 : Adversary S (Stmt43 × List UInt8 × (KzgWire.G1Point → BN254Fr[X])) :=
  A.post (out43 P dec4 rep43 ET)

/-- The stage-2 proof adversary: the stage-3 data is what `E43` extracts from `adv43`. -/
def adv32 : Adversary S (Stmt32 × List UInt8 × (KzgWire.G1Point → BN254Fr[X])) :=
  A.post (out32 P dec4 rep43 rep32 ET E43)

/-- The stage-1 proof adversary: the stage-2 bytes are what `E32` extracts from `adv32`. -/
def adv21 : Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) :=
  A.post (out21 P dec4 rep43 rep32 ET E43 E32)

/-- The root proof adversary: the root bytes are the stage-2 bytes `E32` extracts (single
layer) or the stage-1 bytes `E21` extracts from `adv21` (two layers). -/
def advRoot : Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) :=
  A.post (outRoot P dec4 rep43 rep32 ET E43 E32 E21)

/-- The in-circuit BLAKE3 collision reduction: the first colliding policy pair of the run. -/
def advKzg : Adversary S (KzgWire.ByteList × KzgWire.ByteList) :=
  A.post fun s o => pickPair KzgBlake3Collision (uint8ListToByteList [], uint8ListToByteList [])
    (kzgPairsOf P (d4Of P dec4 ET o) (d3Of P dec4 rep43 ET E43 s o))

/-- The BLAKE3 collision reduction: the first colliding statement-preimage or claims pair. -/
def advBlake3 : Adversary S (List UInt8 × List UInt8) :=
  A.post fun s o => pickPair Blake3Collision ([], [])
    (blakePairsOf P o.1 (d2Of P dec4 rep43 rep32 ET E43 E32 s o)
      (d1Of P dec4 rep43 rep32 ET E43 E32 E21 s o))

/-- The fold-challenge adversary: the stage-4 fold query of the run. -/
def advFold : Adversary S (Option FoldQuery) :=
  A.post fun _ o => some (foldQueryOf P o.1 (d4Of P dec4 ET o))

theorem advTerminal_output (ω : Ω) :
    (advTerminal P A).output ω = termOut P (A.output ω) :=
  Adversary.output_post _ _ _

theorem adv43_output (ω : Ω) :
    (adv43 P dec4 rep43 A ET).output ω = out43 P dec4 rep43 ET (S.srs ω) (A.output ω) :=
  Adversary.output_post _ _ _

theorem adv32_output (ω : Ω) :
    (adv32 P dec4 rep43 rep32 A ET E43).output ω =
      out32 P dec4 rep43 rep32 ET E43 (S.srs ω) (A.output ω) :=
  Adversary.output_post _ _ _

theorem adv21_output (ω : Ω) :
    (adv21 P dec4 rep43 rep32 A ET E43 E32).output ω =
      out21 P dec4 rep43 rep32 ET E43 E32 (S.srs ω) (A.output ω) :=
  Adversary.output_post _ _ _

theorem advRoot_output (ω : Ω) :
    (advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω =
      outRoot P dec4 rep43 rep32 ET E43 E32 E21 (S.srs ω) (A.output ω) :=
  Adversary.output_post _ _ _

theorem advKzg_output (ω : Ω) :
    (advKzg P dec4 rep43 A ET E43).output ω =
      pickPair KzgBlake3Collision (uint8ListToByteList [], uint8ListToByteList [])
        (kzgPairsOf P (d4Of P dec4 ET (A.output ω)) (d3Of P dec4 rep43 ET E43 (S.srs ω) (A.output ω))) :=
  Adversary.output_post _ _ _

theorem advBlake3_output (ω : Ω) :
    (advBlake3 P dec4 rep43 rep32 A ET E43 E32 E21).output ω =
      pickPair Blake3Collision ([], [])
        (blakePairsOf P (A.output ω).1 (d2Of P dec4 rep43 rep32 ET E43 E32 (S.srs ω) (A.output ω))
          (d1Of P dec4 rep43 rep32 ET E43 E32 E21 (S.srs ω) (A.output ω))) :=
  Adversary.output_post _ _ _

theorem advFold_output (ω : Ω) :
    (advFold P dec4 A ET).output ω = some (foldQueryOf P (A.output ω).1 (d4Of P dec4 ET (A.output ω))) :=
  Adversary.output_post _ _ _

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
the compiled programs, separate from the cryptographic assumptions; not proved. `dec4` is the
readout of the stage-4 input wires of the PLONK export, part of the export-correctness bridge. -/
structure CompilerBridgesBN254 {Ω : Type} {sha256 : List UInt8 → List UInt8}
    (key : AiurScsTerminalKey sha256) (arg : TerminalArgument Ω) (P : ChainParamsBN254)
    (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2) (dec4 : (Nat → BN254Fr) → Data4) : Prop where
  /-- The PLONK export of the stage-4 program, with its input readout `dec4`, is correct
  (`TerminalToStage4DecBN254`). -/
  terminalToStage4 : ∀ ω,
    TerminalToStage4DecBN254 key P.bp P.M (anch (arg.setting.srs ω)) P.cfg (arg.bsb22 ω) dec4

/-- **Closure of the adversary classes under composition with in-class extractors, below the
root (BN254).** For an adversary `A` of the top class `𝒜`, each composed adversary of the chain
lies in the class of the assumption it is fed to, whenever the extractors it runs lie in the
extractor classes of the previous crossings: `advTerminal` in `𝒜T`; `adv43` with `ET ∈ ℰT` in
`𝒜43`; `adv32` with `ET ∈ ℰT`, `E43 ∈ ℰ43` in `𝒜32`; `adv21` with additionally `E32 ∈ ℰ32` in
`𝒜21`; the escape reductions `advKzg`, `advBlake3`, `advFold` with the extractors they run in
`𝒜K`, `𝒜B`, `𝒜F`. With classes read as time bounds, each composed adversary adds the time of
the extractors and of a post-processing of the outputs. -/
structure ChainClosureToRootBN254 {Ω : Type} {S : Setting Ω} {R : Type} (P : ChainParamsBN254)
    (dec4 : (Nat → BN254Fr) → Data4)
    (rep43 : S.SRS → List UInt8 × List UInt8 × R → Data4 → KzgWire.G1Point → BN254Fr[X])
    (rep32 : S.SRS → List UInt8 × List UInt8 × R → Data3 → KzgWire.G1Point → BN254Fr[X])
    (𝒜 : Adversary S (List UInt8 × List UInt8 × R) → Prop)
    (𝒜T : Adversary S (Vector UInt8 32 × List UInt8 × R) → Prop)
    (ℰT : Adversary S (Vector UInt8 32 × List UInt8 × R) →
      (Vector UInt8 32 × List UInt8 × R → Nat → BN254Fr) → Prop)
    (𝒜43 : Adversary S (Stmt43 × List UInt8 × (KzgWire.G1Point → BN254Fr[X])) → Prop)
    (ℰ43 : Adversary S (Stmt43 × List UInt8 × (KzgWire.G1Point → BN254Fr[X])) →
      (Stmt43 × List UInt8 × (KzgWire.G1Point → BN254Fr[X]) → Data3) → Prop)
    (𝒜32 : Adversary S (Stmt32 × List UInt8 × (KzgWire.G1Point → BN254Fr[X])) → Prop)
    (ℰ32 : Adversary S (Stmt32 × List UInt8 × (KzgWire.G1Point → BN254Fr[X])) →
      (Stmt32 × List UInt8 × (KzgWire.G1Point → BN254Fr[X]) → WrapBytes) → Prop)
    (𝒜21 : Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop)
    (ℰ21 : Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) →
      ((List UInt8 × List UInt8) × List UInt8 × Unit → WrapBytes) → Prop)
    (𝒜K : Adversary S (KzgWire.ByteList × KzgWire.ByteList) → Prop)
    (𝒜B : Adversary S (List UInt8 × List UInt8) → Prop)
    (𝒜F : Adversary S (Option FoldQuery) → Prop) : Prop where
  terminal : ∀ A, 𝒜 A → 𝒜T (advTerminal P A)
  stage43 : ∀ A ET, 𝒜 A → ℰT (advTerminal P A) ET → 𝒜43 (adv43 P dec4 rep43 A ET)
  stage32 : ∀ A ET E43, 𝒜 A → ℰT (advTerminal P A) ET → ℰ43 (adv43 P dec4 rep43 A ET) E43 →
    𝒜32 (adv32 P dec4 rep43 rep32 A ET E43)
  stage21 : ∀ A ET E43 E32, 𝒜 A → ℰT (advTerminal P A) ET →
    ℰ43 (adv43 P dec4 rep43 A ET) E43 → ℰ32 (adv32 P dec4 rep43 rep32 A ET E43) E32 →
    𝒜21 (adv21 P dec4 rep43 rep32 A ET E43 E32)
  kzgCollision : ∀ A ET E43, 𝒜 A → ℰT (advTerminal P A) ET →
    ℰ43 (adv43 P dec4 rep43 A ET) E43 → 𝒜K (advKzg P dec4 rep43 A ET E43)
  blake3Collision : ∀ A ET E43 E32 E21, 𝒜 A → ℰT (advTerminal P A) ET →
    ℰ43 (adv43 P dec4 rep43 A ET) E43 → ℰ32 (adv32 P dec4 rep43 rep32 A ET E43) E32 →
    ℰ21 (adv21 P dec4 rep43 rep32 A ET E43 E32) E21 →
    𝒜B (advBlake3 P dec4 rep43 rep32 A ET E43 E32 E21)
  fold : ∀ A ET, 𝒜 A → ℰT (advTerminal P A) ET → 𝒜F (advFold P dec4 A ET)

/-- **Closure of the adversary classes under composition with in-class extractors (BN254).**
The fields of `ChainClosureToRootBN254` and the root: `advRoot` with extractors in
`ℰT, ℰ43, ℰ32, ℰ21` lies in `𝒜R`. -/
structure ChainClosureBN254 {Ω : Type} {S : Setting Ω} {R : Type} (P : ChainParamsBN254)
    (dec4 : (Nat → BN254Fr) → Data4)
    (rep43 : S.SRS → List UInt8 × List UInt8 × R → Data4 → KzgWire.G1Point → BN254Fr[X])
    (rep32 : S.SRS → List UInt8 × List UInt8 × R → Data3 → KzgWire.G1Point → BN254Fr[X])
    (𝒜 : Adversary S (List UInt8 × List UInt8 × R) → Prop)
    (𝒜T : Adversary S (Vector UInt8 32 × List UInt8 × R) → Prop)
    (ℰT : Adversary S (Vector UInt8 32 × List UInt8 × R) →
      (Vector UInt8 32 × List UInt8 × R → Nat → BN254Fr) → Prop)
    (𝒜43 : Adversary S (Stmt43 × List UInt8 × (KzgWire.G1Point → BN254Fr[X])) → Prop)
    (ℰ43 : Adversary S (Stmt43 × List UInt8 × (KzgWire.G1Point → BN254Fr[X])) →
      (Stmt43 × List UInt8 × (KzgWire.G1Point → BN254Fr[X]) → Data3) → Prop)
    (𝒜32 : Adversary S (Stmt32 × List UInt8 × (KzgWire.G1Point → BN254Fr[X])) → Prop)
    (ℰ32 : Adversary S (Stmt32 × List UInt8 × (KzgWire.G1Point → BN254Fr[X])) →
      (Stmt32 × List UInt8 × (KzgWire.G1Point → BN254Fr[X]) → WrapBytes) → Prop)
    (𝒜21 : Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop)
    (ℰ21 : Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) →
      ((List UInt8 × List UInt8) × List UInt8 × Unit → WrapBytes) → Prop)
    (𝒜R : Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop)
    (𝒜K : Adversary S (KzgWire.ByteList × KzgWire.ByteList) → Prop)
    (𝒜B : Adversary S (List UInt8 × List UInt8) → Prop)
    (𝒜F : Adversary S (Option FoldQuery) → Prop) : Prop
    extends ChainClosureToRootBN254 P dec4 rep43 rep32 𝒜 𝒜T ℰT 𝒜43 ℰ43 𝒜32 ℰ32 𝒜21 ℰ21 𝒜K 𝒜B 𝒜F where
  root : ∀ A ET E43 E32 E21, 𝒜 A → ℰT (advTerminal P A) ET →
    ℰ43 (adv43 P dec4 rep43 A ET) E43 → ℰ32 (adv32 P dec4 rep43 rep32 A ET E43) E32 →
    ℰ21 (adv21 P dec4 rep43 rep32 A ET E43 E32) E21 →
    𝒜R (advRoot P dec4 rep43 rep32 A ET E43 E32 E21)

/-! ## The run-chain theorem up to the root (BN254 terminal) -/

open Ix.Cert.Crypto.KzgAgm (PairingSetting KzgSetting QDlogHard) in
/-- **Soundness of the compiled L3 chain up to the root proof (BN254), over one run.**

For an adversary `A` of the top class `𝒜` there are extractors `ET, E43, E32, E21` in the
extractor classes `ℰT, ℰ43, ℰ32, ℰ21` of the crossings such that the probability that the native
terminal verifier accepts while either a non-root conjunct of the chain conclusion fails
(`L3RunNonRootConclusionBN254`: stages 4, 3, 2 and, two-layer, stage 1) or the root FRI verifier
rejects the output of the root adversary built from those extractors (`(ksRoot …).verify` on
`advRoot …`, i.e. `AcceptRoot`) is at most

  `εQ (budget43 tA tET rc43 D) + εQ (budget32 tA tET tE43 rc32 D)` (`q`-DLOG through the
  proved AGM SHPLONK pairing step; the reductions within budget is the hypothesis `hRed*`)
  `+ εT + εI43 + εI32 + ε21` (heuristic: native terminal and the crossings below the root)
  `+ εK + εB + εF` (heuristic: the two BLAKE3 collision terms and the fold challenge).

`tA`, `tET`, `tE43` are budgets with the intended reading `𝒜 ⊆ time ≤ tA`, `ℰT ⊆ time ≤ tET`,
`ℰ43 ⊆ time ≤ tE43`; `rc43`, `rc32` are the reductions' own work. The hypotheses `hRed43`,
`hRed32` state that the `q`-DLOG reductions on `adv43` and `adv32` satisfy the budget predicate at
`budget43 tA tET rc43 D` and `budget32 tA tET tE43 rc32 D`; they are the only statements about
running time. The
root crossing is left to an assumption on `ksRoot`'s verifier stated by the caller. -/
theorem l3_run_chain_to_root_sound_bn254 {Ω : Type} [Fintype Ω]
    {sha256 : List UInt8 → List UInt8}
    {key : AiurScsTerminalKey sha256} {arg : TerminalArgument Ω}
    (P : ChainParamsBN254) (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2)
    (g : P.bp.G1) (τOf : Ω → BN254Fr)
    (hPinned : ManifestPinned sha256 P.manifest)
    (hCfgPol : P.cfg.policyDigest =
      KzgWire.blake3HashWords (uint8ListToByteList P.manifest.policy.encode))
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
    (A : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep)) (hA : 𝒜 A)
    (hAlgT : ∀ ω, arg.repValid ω ((advTerminal P A).output ω))
    (hAlg43 : ∀ ET, ℰT (advTerminal P A) ET → ∀ ω Q,
      AgmRep P.M g (τOf ω) Q
        (rep43 (arg.setting.srs ω) (A.output ω) (d4Of P dec4 ET (A.output ω)) Q))
    (hAlg32 : ∀ ET E43, ℰT (advTerminal P A) ET → ℰ43 (adv43 P dec4 rep43 A ET) E43 →
      ∀ ω Q, AgmRep P.M g (τOf ω) Q
        (rep32 (arg.setting.srs ω) (A.output ω)
          (d3Of P dec4 rep43 ET E43 (arg.setting.srs ω) (A.output ω)) Q)) :
    ∃ ET E43 E32 E21, ℰT (advTerminal P A) ET ∧ ℰ43 (adv43 P dec4 rep43 A ET) E43 ∧
      ℰ32 (adv32 P dec4 rep43 rep32 A ET E43) E32 ∧
      ℰ21 (adv21 P dec4 rep43 rep32 A ET E43 E32) E21 ∧
      prob (fun ω =>
        arg.plonkVerify ω key.vkBytes
          (terminalPublics (P.pol.terminalDigest P.manifest.rootKeyPin (A.output ω).1))
          (A.output ω).2.1 ∧
        ¬ (L3RunNonRootConclusionBN254 P (anch (arg.setting.srs ω)) (A.output ω).1 ∧
          (ksRoot arg.setting P).verify ω
            ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω).1
            ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω).2.1)) ≤
      εQ (budget43 tA tET rc43 D) + εQ (budget32 tA tET tE43 rc32 D) + εT + εI43 + εI32 + ε21 +
        εK + εB + εF := by
  -- Terminal
  obtain ⟨ET, hETc, hET⟩ := hT (advTerminal P A) (closure.terminal A hA) hAlgT
  -- Stage 4 → stage 3: proved pairing step plus the heuristic IOP step
  have hKS43 := ks43BN254_knowledgeSound arg.setting P anch g τOf hHonest Kz hτ hQ
    (𝒜 := fun B => 𝒜43 B ∧
      BudQ (budget43 tA tET rc43 D)
        (rootReduction Kz (view43BN254 arg.setting P anch g τOf hHonest) B).run)
    (ℰ := ℰ43) (fun B hB hAlg => hI43 B hB.1 hAlg) (budget43 tA tET rc43 D) (fun _ hB => hB.2)
  obtain ⟨E43, hE43c, hE43⟩ := hKS43 (adv43 P dec4 rep43 A ET)
    ⟨closure.stage43 A ET hA hETc, hRed43 A ET hA hETc⟩
    (fun ω => by
      show ∀ Q, AgmRep P.M g (τOf ω) Q (((adv43 P dec4 rep43 A ET).output ω).2.2 Q)
      erw [adv43_output]
      exact hAlg43 ET hETc ω)
  -- Stage 3 → stage 2: proved pairing step plus the heuristic IOP step
  have hKS32 := ks32BN254_knowledgeSound arg.setting P anch g τOf hHonest Kz hτ hQ
    (𝒜 := fun B => 𝒜32 B ∧
      BudQ (budget32 tA tET tE43 rc32 D)
        (rootReduction Kz (view32BN254 arg.setting P anch g τOf hHonest) B).run)
    (ℰ := ℰ32) (fun B hB hAlg => hI32 B hB.1 hAlg) (budget32 tA tET tE43 rc32 D) (fun _ hB => hB.2)
  obtain ⟨E32, hE32c, hE32⟩ := hKS32 (adv32 P dec4 rep43 rep32 A ET E43)
    ⟨closure.stage32 A ET E43 hA hETc hE43c, hRed32 A ET E43 hA hETc hE43c⟩
    (fun ω => by
      show ∀ Q, AgmRep P.M g (τOf ω) Q
        (((adv32 P dec4 rep43 rep32 A ET E43).output ω).2.2 Q)
      erw [adv32_output]
      exact hAlg32 ET E43 hETc hE43c ω)
  -- Stage 2 → stage 1
  obtain ⟨E21, hE21c, hE21⟩ := h21 (adv21 P dec4 rep43 rep32 A ET E43 E32)
    (closure.stage21 A ET E43 E32 hA hETc hE43c hE32c) (fun _ => trivial)
  -- Collisions and the fold challenge
  have hEK : prob (fun ω => KzgBlake3Collision ((advKzg P dec4 rep43 A ET E43).output ω).1
      ((advKzg P dec4 rep43 A ET E43).output ω).2) ≤ εK :=
    hK _ (closure.kzgCollision A ET E43 hA hETc hE43c)
  have hEB : prob (fun ω =>
      Blake3Collision ((advBlake3 P dec4 rep43 rep32 A ET E43 E32 E21).output ω).1
        ((advBlake3 P dec4 rep43 rep32 A ET E43 E32 E21).output ω).2) ≤ εB :=
    hB3 _ (closure.blake3Collision A ET E43 E32 E21 hA hETc hE43c hE32c hE21c)
  have hEF : prob (fun ω => ∃ x, (advFold P dec4 A ET).output ω = some x ∧
      FoldBadBN254 P.bp P.M (anch (arg.setting.srs ω)) x) ≤ εF :=
    hF _ (closure.fold A ET hA hETc)
  refine ⟨ET, E43, E32, E21, hETc, hE43c, hE32c, hE21c, ?_⟩
  -- Cover; the fifth slot of the cover is empty
  refine (prob_le_of_cover8
    (E1 := (terminalKsSpec key arg).FailEvent (advTerminal P A) ET)
    (E2 := (ks43BN254 arg.setting P anch g τOf).FailEvent (adv43 P dec4 rep43 A ET) E43)
    (E3 := (ks32BN254 arg.setting P anch g τOf).FailEvent
      (adv32 P dec4 rep43 rep32 A ET E43) E32)
    (E4 := (ks21 arg.setting P).FailEvent (adv21 P dec4 rep43 rep32 A ET E43 E32) E21)
    (E5 := fun _ => False)
    (E6 := fun ω => KzgBlake3Collision ((advKzg P dec4 rep43 A ET E43).output ω).1
      ((advKzg P dec4 rep43 A ET E43).output ω).2)
    (E7 := fun ω =>
      Blake3Collision ((advBlake3 P dec4 rep43 rep32 A ET E43 E32 E21).output ω).1
        ((advBlake3 P dec4 rep43 rep32 A ET E43 E32 E21).output ω).2)
    (E8 := fun ω => ∃ x, (advFold P dec4 A ET).output ω = some x ∧
      FoldBadBN254 P.bp P.M (anch (arg.setting.srs ω)) x)
    (fun ω hω => ?_)).trans ?_
  · obtain ⟨hTω, hCω⟩ := hω
    by_contra hno
    simp only [not_or] at hno
    obtain ⟨n1, n2, n3, n4, -, n6, n7, n8⟩ := hno
    have hsat : key.spec.scs.Satisfied (ET (termOut P (A.output ω)))
        (terminalPublics (P.pol.terminalDigest P.manifest.rootKeyPin (A.output ω).1))
        (arg.bsb22 ω) := by
      by_contra hn
      apply n1
      unfold KsSpec.FailEvent
      erw [advTerminal_output]
      exact ⟨hTω, hn⟩
    have h4 := bridges.terminalToStage4 ω _ _ hsat
    rw [StatementPolicy.terminalPublicLimbs_digest] at h4
    have hc43 : Accept43BN254 P (anch (arg.setting.srs ω))
        (stmt43Of (A.output ω).1 (d4Of P dec4 ET (A.output ω)))
        (d4Of P dec4 ET (A.output ω)).2.2.2 →
        Rel43BN254 P (stmt43Of (A.output ω).1 (d4Of P dec4 ET (A.output ω)))
          (d3Of P dec4 rep43 ET E43 (arg.setting.srs ω) (A.output ω)) := fun hacc => by
      by_contra hn
      apply n2
      unfold KsSpec.FailEvent
      erw [adv43_output]
      exact ⟨hacc, hn⟩
    have hc32 : Accept32BN254 P (anch (arg.setting.srs ω))
        (stmt32Of (A.output ω).1 (d3Of P dec4 rep43 ET E43 (arg.setting.srs ω) (A.output ω)))
        (d3Of P dec4 rep43 ET E43 (arg.setting.srs ω) (A.output ω)).2.2.2.2.2 →
        Rel32BN254 P
          (stmt32Of (A.output ω).1 (d3Of P dec4 rep43 ET E43 (arg.setting.srs ω) (A.output ω)))
          (d2Of P dec4 rep43 rep32 ET E43 E32 (arg.setting.srs ω) (A.output ω)) := fun hacc => by
      by_contra hn
      apply n3
      unfold KsSpec.FailEvent
      erw [adv32_output]
      exact ⟨hacc, hn⟩
    have hc21 : Accept21 P ((A.output ω).1,
        (d2Of P dec4 rep43 rep32 ET E43 E32 (arg.setting.srs ω) (A.output ω)).1)
        (d2Of P dec4 rep43 rep32 ET E43 E32 (arg.setting.srs ω) (A.output ω)).2.2 →
        Rel21 P ((A.output ω).1,
          (d2Of P dec4 rep43 rep32 ET E43 E32 (arg.setting.srs ω) (A.output ω)).1)
          (d1Of P dec4 rep43 rep32 ET E43 E32 E21 (arg.setting.srs ω) (A.output ω)) :=
      fun hacc => by
        by_contra hn
        apply n4
        unfold KsSpec.FailEvent
        erw [adv21_output]
        exact ⟨hacc, hn⟩
    have nK : ¬ ∃ p ∈ kzgPairsOf P (d4Of P dec4 ET (A.output ω))
        (d3Of P dec4 rep43 ET E43 (arg.setting.srs ω) (A.output ω)),
        KzgBlake3Collision p.1 p.2 := fun hex => n6 (by
      show KzgBlake3Collision ((advKzg P dec4 rep43 A ET E43).output ω).1
        ((advKzg P dec4 rep43 A ET E43).output ω).2
      erw [advKzg_output]
      exact pickPair_spec _ _ _ hex)
    have nB : ¬ ∃ p ∈ blakePairsOf P (A.output ω).1
        (d2Of P dec4 rep43 rep32 ET E43 E32 (arg.setting.srs ω) (A.output ω))
        (d1Of P dec4 rep43 rep32 ET E43 E32 E21 (arg.setting.srs ω) (A.output ω)),
        Blake3Collision p.1 p.2 := fun hex => n7 (by
      show Blake3Collision ((advBlake3 P dec4 rep43 rep32 A ET E43 E32 E21).output ω).1
        ((advBlake3 P dec4 rep43 rep32 A ET E43 E32 E21).output ω).2
      erw [advBlake3_output]
      exact pickPair_spec _ _ _ hex)
    have nF : ¬ FoldBadBN254 P.bp P.M (anch (arg.setting.srs ω))
        (foldQueryOf P (A.output ω).1 (d4Of P dec4 ET (A.output ω))) := fun hb =>
      n8 ⟨_, advFold_output P dec4 A ET ω, hb⟩
    obtain ⟨hS, hacc⟩ := run_chain_core_to_root_bn254 P hPinned hCfgPol
      (anch (arg.setting.srs ω)) (A.output ω).1 (d4Of P dec4 ET (A.output ω))
      (d3Of P dec4 rep43 ET E43 (arg.setting.srs ω) (A.output ω))
      (d2Of P dec4 rep43 rep32 ET E43 E32 (arg.setting.srs ω) (A.output ω))
      (d1Of P dec4 rep43 rep32 ET E43 E32 E21 (arg.setting.srs ω) (A.output ω))
      h4 hc43 hc32 hc21 nK nB nF
    refine hCω ⟨hS, ?_⟩
    show AcceptRoot P ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω).1
      ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω).2.1
    erw [advRoot_output]
    exact hacc
  · have h0 : prob (fun _ : Ω => False) = 0 := prob_false
    linarith

/-! ## The run-chain theorem (BN254 terminal) -/

open Ix.Cert.Crypto.KzgAgm (PairingSetting KzgSetting QDlogHard) in
/-- **End-to-end soundness of the compiled L3 chain for the shipped `verify_v1` terminal over
BN254, as a probability over one run.**

The natively verified layer is the terminal PLONK only (`ix verify`, `l3_verifier.rs`,
`IxL3PlonkVerifier.sol`). For an adversary `A` in the class `𝒜` that outputs root claims `c`, a
terminal proof and its representations, there are extractors `ET, E43, E32, E21, ER` in the
extractor classes of the crossings, each reading only the output of its composed adversary,
such that the probability that the native terminal verifier accepts (`arg.plonkVerify` on the
limbs of `S = pol.terminalDigest pin c` with the pinned key bytes) while the chain conclusion
`L3RunConclusionBN254` (stages 4, 3, 2, 1 and the root aggregation statement bound to `c`) fails
for the setup anchors of the sample point is at most

  `εQ (budget43 tA tET rc43 D) + εQ (budget32 tA tET tE43 rc32 D)` (`q`-DLOG through the
  proved AGM SHPLONK pairing step at stages 4 → 3 and 3 → 2, with the reductions within budget
  as hypotheses)
  `+ εT + εI43 + εI32 + ε21 + εR` (heuristic: one per in-circuit crossing and the native
  terminal)
  `+ εK + εB + εF` (heuristic: the two BLAKE3 collision terms and the fold challenge).

Hypotheses:
* `dec4`, `bridges`: the readout of the stage-4 input wires and the open compiler-correctness
  bridges;
* `hHonest`, `Kz`, `hτ`, `hQ`: the setup model (honest anchors sharing the `q`-DLOG trapdoor)
  and `q`-DLOG, from which the first two terms are proved;
* `hT`, `hI43`, `hI32`, `h21`, `hR`, `hK`, `hB3`, `hF`: the heuristic assumptions about the
  concrete-hash verifiers, each for its adversary class, extractor class and error;
* `closure`: each composed adversary of `A` with extractors in the previous extractor classes
  lies in the class of its assumption;
* `tA tET tE43`, `rc43`, `rc32`, `hRed43`, `hRed32`: budgets (intended reading: `𝒜`, `ℰT`,
  `ℰ43` within time `tA`, `tET`, `tE43`), the reductions' own work, and the hypothesis that the
  `q`-DLOG reductions of the composed stage adversaries satisfy the budget predicate at
  `budget43 tA tET rc43 D`, `budget32 tA tET tE43 rc32 D` (the only statements about running
  time; the reductions' correctness is proved, `ShplonkStageKs.rootReduction_correct`);
* `hAlgT`, `hAlg43`, `hAlg32`: the algebraic representations of the run are correct for
  extractors in the classes. -/
theorem l3_run_chain_sound_bn254 {Ω : Type} [Fintype Ω] {sha256 : List UInt8 → List UInt8}
    {key : AiurScsTerminalKey sha256} {arg : TerminalArgument Ω}
    (P : ChainParamsBN254) (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2)
    (g : P.bp.G1) (τOf : Ω → BN254Fr)
    (hPinned : ManifestPinned sha256 P.manifest)
    (hCfgPol : P.cfg.policyDigest =
      KzgWire.blake3HashWords (uint8ListToByteList P.manifest.policy.encode))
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
    {𝒜R : StageClass (ksRoot arg.setting P)} {ℰR : (ksRoot arg.setting P).ExtClass} {εR : ℝ}
    (hR : RootKnowledgeSound arg.setting P 𝒜R ℰR εR)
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
    (closure : ChainClosureBN254 P dec4 rep43 rep32 𝒜 𝒜T ℰT 𝒜43 ℰ43 𝒜32 ℰ32 𝒜21 ℰ21 𝒜R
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
        ¬ L3RunConclusionBN254 P (anch (arg.setting.srs ω)) (A.output ω).1) ≤
      εQ (budget43 tA tET rc43 D) + εQ (budget32 tA tET tE43 rc32 D) + εT + εI43 + εI32 + ε21 +
        εR + εK + εB + εF := by
  obtain ⟨ET, E43, E32, E21, hETc, hE43c, hE32c, hE21c, hmain⟩ :=
    l3_run_chain_to_root_sound_bn254 P anch g τOf hPinned hCfgPol dec4 bridges hHonest Kz hτ hQ
      hT hI43 hI32 h21 hK hB3 hF rep43 rep32 closure.toChainClosureToRootBN254 tA tET tE43
      rc43 rc32 hRed43 hRed32 A hA hAlgT hAlg43 hAlg32
  obtain ⟨ER, hERc, hER⟩ := hR (advRoot P dec4 rep43 rep32 A ET E43 E32 E21)
    (closure.root A ET E43 E32 E21 hA hETc hE43c hE32c hE21c) (fun _ => trivial)
  refine ⟨ET, E43, E32, E21, ER, hETc, hE43c, hE32c, hE21c, hERc, ?_⟩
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
          (ksRoot arg.setting P).verify ω
            ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω).1
            ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω).2.1)) +
      prob ((ksRoot arg.setting P).FailEvent (advRoot P dec4 rep43 rep32 A ET E43 E32 E21) ER) :=
    (prob_mono (fun ω h => by
      obtain ⟨hTω, hCω⟩ := h
      by_cases hC : L3RunNonRootConclusionBN254 P (anch (arg.setting.srs ω)) (A.output ω).1 ∧
          (ksRoot arg.setting P).verify ω
            ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω).1
            ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω).2.1
      · refine Or.inr ?_
        obtain ⟨hS, hv⟩ := hC
        refine ⟨hv, fun hrel => hCω ?_⟩
        have hv' := hv
        have hrel' := hrel
        change AcceptRoot P ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω).1
          ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω).2.1 at hv'
        change RelRoot P ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω).1 at hrel'
        erw [advRoot_output] at hv' hrel'
        exact l3RunConclusionBN254_of_root P hS hv' hrel'
      · exact Or.inl ⟨hTω, hC⟩)).trans (prob_or_le _ _)
  linarith

open Ix.Cert.Crypto.KzgAgm (PairingSetting KzgSetting QDlogHard) in
/-- **Headline bound with the proved level made explicit (BN254).** Under the hypotheses of
`l3_run_chain_sound_bn254` with `q`-DLOG for the BN254 setup at 100 bits
(`QDlogHard` with error `t ↦ t / 2^100`), there are extractors in the classes of the crossings
such that the probability that the native terminal verifier accepts while the chain conclusion
fails is at most

  `(budget43 tA tET rc43 D + budget32 tA tET tE43 rc32 D) / 2^100 + (εT + εI43 + εI32 + ε21 + εR) + (εK + εB + εF)`.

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
    {𝒜R : StageClass (ksRoot arg.setting P)} {ℰR : (ksRoot arg.setting P).ExtClass} {εR : ℝ}
    (hR : RootKnowledgeSound arg.setting P 𝒜R ℰR εR)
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
    (closure : ChainClosureBN254 P dec4 rep43 rep32 𝒜 𝒜T ℰT 𝒜43 ℰ43 𝒜32 ℰ32 𝒜21 ℰ21 𝒜R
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
        ¬ L3RunConclusionBN254 P (anch (arg.setting.srs ω)) (A.output ω).1) ≤
      ((budget43 tA tET rc43 D : ℝ) + budget32 tA tET tE43 rc32 D) / 2 ^ 100 + (εT + εI43 + εI32 + ε21 + εR) +
        (εK + εB + εF) := by
  obtain ⟨ET, E43, E32, E21, ER, h1, h2, h3, h4, h5, hmain⟩ :=
    l3_run_chain_sound_bn254 P anch g τOf hPinned hCfgPol dec4 bridges hHonest Kz hτ hQ hT hI43
      hI32 h21 hR hK hB3 hF rep43 rep32 closure tA tET tE43 rc43 rc32 hRed43 hRed32 A hA
      hAlgT hAlg43 hAlg32
  refine ⟨ET, E43, E32, E21, ER, h1, h2, h3, h4, h5, ?_⟩
  have h2' : (budget43 tA tET rc43 D : ℝ) / 2 ^ 100 + (budget32 tA tET tE43 rc32 D : ℝ) / 2 ^ 100 =
      ((budget43 tA tET rc43 D : ℝ) + budget32 tA tET tE43 rc32 D) / 2 ^ 100 := by
    ring
  linarith

end

end IxCCAiur.Compression.RunChain
