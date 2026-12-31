import IxCCAiur.Compression.WireBridge.NativeRootConsumer
import IxCCAiur.Compression.WireBridge.CompiledVerifierIngress
import IxCCAiur.Compression.Refine.EndToEnd.AggrChildren
import IxCCAiur.Compression.AggrEnvelopeSound
import IxCCAiur.CompiledSourceLink
import IxCCAiur.CompiledEndToEnd
import IxCCAiur.AggrEnvelopeObjReturn
import Ix.Cert.Aggr.RecursionPcdKinds

/-! # Compiled-aggregator native-root PCD headlines, children by kind (`Refine.EndToEnd.CompiledPcd`)

Generalizes `Ix.Cert.Aggr.RecursionPcdKinds` off the hardcoded hand-written
`MultiStark.aggregateProgram` to an arbitrary IxCC-compiled aggregator
`(sourceA : Aiur.Generic.Source Fp, entryA, linkA, kA, sysA, TA)` parameterized cleanly on the
compiled entry soundness interface (`CompiledAggrEntrySound sourceA entryA`), matching
`IxCC.AiurBackend.CompiledSourceLink` and `IxCC.AiurBackend.CompiledVerifierIngress`.

* `CompiledAggrEntrySound sourceA entryA`: every accepting unit call of `entryA` on two public
  digests produces an envelope `input` accepted by `AggrEnvelope.verify`.
* `CompiledAggrStepWitness sourceA entryA a b w`: an accepting `EvalFn` coupled with a decoded
  `AggrStepWitness` satisfying `VerifierEntries.aggrStreamsFit` and `AggregateStepAccepted`.
* `CompiledAggregateExecutionRel` and `CompiledAggrWitnessedRel`: generalize
  `RecursionPcdKinds.AggregateExecutionRel` and `RecursionPcdKinds.AggrWitnessedRel` to the
  compiled aggregator `(sourceA, entryA)`.
* `compiled_ix_aggregation_consumer_sound_pcd_tight_by_kind`: depth-1 tight two-key Johnson bound
  (`≤ ∑ i, twoKeyTightErr ... Q W i + κ Q`) plus compiled step extraction from `CheckedBatch`.
* `compiled_ix_aggregation_consumer_sound_pcd_depth_by_kind` and
  `compiled_ix_aggregation_consumer_sound_pcd_tight_depth_by_kind`: arbitrary-depth `d` knowledge-form
  PCD headlines over `CompiledAggrWitnessedRel` (loose and tight two-key root error, plus explicit
  concrete-`κ` corollaries). -/

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

namespace Refine.EndToEnd.CompiledPcd

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure AggregatePure
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdIxTight
open Ix.Cert.Aggr.RecursionPcdDepth Ix.Cert.Aggr.RecursionPcdKinds
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStarkRefinement
open Ix.Cert.IxVMBridge (IxVMLink ClaimsFor Digest8 Consumer2)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
  Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.GoldilocksExt3
open Cryptix.CertiFRI.Stark (Profile System)
open IxCC.AiurBackend.CompiledVerifierIngress
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open WireBridge.NativeRootConsumer

/-! ## Compiled aggregator entry interface -/

/-- Entry soundness contract for a compiled aggregator `(sourceA, entryA)`: every accepting unit
call on two public digests `(a, b)` yields an envelope stream accepted by `AggrEnvelope.verify`. -/
def CompiledAggrEntrySound (sourceA : Generic.Source Fp) (entryA : String) : Prop :=
  ∀ {a b : Digest8} {heap : Heap Fp},
    EvalFn sourceA.world entryA
      [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] [] (.tuple []) heap →
    ∃ input : ByteList,
      AggrEnvelope.verify (digest32OfDigest8 a) (digest32OfDigest8 b) input = 1

/-- Direct instantiation of `CompiledAggrEntrySound` from `CompiledEndToEnd.compiled_aggregation_eval_sound`
(unboxed `Field` return path). -/
theorem compiledAggrEntrySound_of_certified {front : IxCC.AiurBackend.Driver.Front} {i : Nat}
    (c : IxCC.AiurBackend.CertifiedPassChain.CertifiedAggregationLinked front i)
    (hNoFuel : c.P1 = c.levels.fir)
    (covered : c.levels.CoveredFO front.cfg front.cert i 3)
    (hsat : IxCC.AiurBackend.CompiledSourceLink.AggrEnvelopeRootSat c.levels.src c.sourceId c.ctors) :
    CompiledAggrEntrySound c.linked.prepared.environment.source
      IxCC.AiurBackend.AggrStreamABI.Entry.envelope.publicName :=
  fun ev =>
    let ⟨bs, hok⟩ := IxCC.AiurBackend.CompiledEndToEnd.compiled_aggregation_eval_sound
      c hNoFuel covered hsat ev
    ⟨WireBridge.ofBytes bs, hok⟩

/-- Direct instantiation of `CompiledAggrEntrySound` from
`AggrEnvelopeObjReturn.CertifiedAggregationObjLinked.eval_sound` (boxed `Obj::N(1)` return path). -/
theorem compiledAggrEntrySound_of_certifiedObj {front : IxCC.AiurBackend.Driver.Front} {i : Nat}
    (c : IxCC.AiurBackend.AggrEnvelopeObjReturn.CertifiedAggregationObjLinked front i)
    (hNoFuel : c.P1 = c.levels.fir)
    (covered : c.levels.CoveredFO front.cfg front.cert i 3)
    (hsat : IxCC.AiurBackend.CompiledSourceLink.AggrEnvelopeRootSat c.levels.src c.sourceId c.ctors) :
    CompiledAggrEntrySound c.linked.prepared.environment.source
      IxCC.AiurBackend.AggrStreamABI.Entry.envelope.publicName :=
  fun ev =>
    let ⟨bs, hok⟩ := c.eval_sound hNoFuel covered hsat ev
    ⟨WireBridge.ofBytes bs, hok⟩

/-- Witness that the compiled aggregator `(sourceA, entryA)` accepted `(a, b)` with decoded
envelope witness `w`, bounded streams, and full 19-shape `AggregateStepAccepted`. -/
def CompiledAggrStepWitness (sourceA : Generic.Source Fp) (entryA : String)
    (a b : Digest8) (w : AggrStepWitness) : Prop :=
  ∃ (heap : Heap Fp) (input : ByteList),
    EvalFn sourceA.world entryA
      [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] [] (.tuple []) heap ∧
    AggrEnvelope.decode input = some w ∧
    VerifierEntries.aggrStreamsFit w = true ∧
    AggregateSpec.AggregateStepAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) w

/-- Composes `CompiledAggrEntrySound` with `AggrEnvelope.verify_sound` to obtain a decoded
`AggrStepWitness` satisfying `AggregateStepAccepted`. -/
theorem compiledAggrStepWitness_of_eval {sourceA : Generic.Source Fp} {entryA : String}
    (hEntry : CompiledAggrEntrySound sourceA entryA)
    {a b : Digest8} {heap : Heap Fp}
    (ev : EvalFn sourceA.world entryA
      [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] [] (.tuple []) heap) :
    ∃ w : AggrStepWitness, CompiledAggrStepWitness sourceA entryA a b w := by
  obtain ⟨input, hok⟩ := hEntry ev
  obtain ⟨w, hdec, hfit, hacc⟩ := AggrEnvelope.verify_sound hok
  exact ⟨w, heap, input, ev, hdec, hfit, hacc⟩

/-- From an accepted native STARK batch for the compiled aggregator key `(kA, sysA, TA)` linked
by `linkA`, extracts a decoded `AggrStepWitness` satisfying `AggregateStepAccepted`. -/
theorem compiledAggrStepWitness_of_checkedBatch {sourceA : Generic.Source Fp} {entryA : String}
    {kA : Key} {sysA : System Goldilocks Digest} {TA : FixedTrace Goldilocks} {idxA : Nat}
    (linkA : DigestLink sourceA entryA kA sysA TA idxA) (unitA : linkA.result = .tuple [])
    (hEntry : CompiledAggrEntrySound sourceA entryA)
    {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray}
    (batch : CheckedBatch kA sysA TA idxA a b bytes) :
    ∃ w : AggrStepWitness, CompiledAggrStepWitness sourceA entryA a b w := by
  obtain ⟨heap, ev⟩ := unit_call linkA unitA batch
  exact compiledAggrStepWitness_of_eval hEntry ev

/-! ## Generalized compiled execution and witness relations -/

/-- **Compiled aggregator executions determine the children.** Generalizes
`Ix.Cert.Aggr.RecursionPcdKinds.AggregateExecutionRel` off the hardcoded hand-written
`MultiStark.aggregateProgram` to any compiled aggregator `(sourceA, entryA)`:
* `leaf`: a node not under the compiled aggregation key has no children;
* `execution`: every valid aggregation node is witnessed by an accepting execution of `entryA`
  on two public digests `(a, b)` decoding to an accepted `AggrStepWitness w` whose children are
  related to `R.children l n` by `execChildren a b w`. -/
structure CompiledAggregateExecutionRel
    (sourceA : Generic.Source Fp) (entryA : String)
    (isAggr : ByteNode → Prop) (R : RecSystem ByteAns ByteNode)
    (execChildren : Digest8 → Digest8 → AggrStepWitness → List ByteNode → Prop) : Prop where
  /-- A node not under the aggregation key has no children. -/
  leaf : ∀ l n, ¬ isAggr n → R.children l n = []
  /-- A valid aggregation witness on an accepted node is an accepting compiled execution yielding
  an accepted `AggrStepWitness` related to the node's children by `execChildren`. -/
  execution : ∀ l n, isAggr n → Accepts R.verifier l n → R.Good l n →
    ∃ (a b : Digest8) (w : AggrStepWitness),
      CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (R.children l n)

/-- **Witnessed inner node of a compiled aggregation tree.** Generalizes
`Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel` to any compiled aggregator `(sourceA, entryA)`. -/
def CompiledAggrWitnessedRel
    (sourceA : Generic.Source Fp) (entryA : String)
    (execChildren : Digest8 → Digest8 → AggrStepWitness → List ByteNode → Prop)
    (kA kV : Key) (n : ByteNode) (cs : List ByteNode) : Prop :=
  (IsAggrNode kA kV n ∧
    ∃ (a b : Digest8) (w : AggrStepWitness),
      CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w cs) ∨
  (¬ IsAggrNode kA kV n ∧ cs = [])

/-- **Consistency control (`compiledIxChildKnowledge_of_closed_by_kind`):** when every valid
witness satisfies `VmChildStatement` and every child of a valid witness is valid,
`ChildKnowledgeAfter` for `CompiledAggrWitnessedRel` holds at error `0`. -/
theorem compiledIxChildKnowledge_of_closed_by_kind {PA : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idx : ℕ} {sourceA : Generic.Source Fp} {entryA : String}
    {execChildren : Digest8 → Digest8 → AggrStepWitness → List ByteNode → Prop}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {K : Type} (setup : OracleComp ByteAns K) (Class : AdversaryClass ByteAns K ByteNode)
    (hAgg : CompiledAggregateExecutionRel sourceA entryA (IsAggrNode kA kV)
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls)
      execChildren)
    (hstmt : ∀ l n,
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l n → IsVmNode kA kV n → VmChildStatement kA kV sysV TV idx n)
    (hclosed : ∀ l n,
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l n → ∀ c ∈ children l n,
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l c ∧
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l c) :
    ChildKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls) Class
      (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idx)
      (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) fun _ _ => 0 := by
  refine childKnowledge_of_forall _ _ _ _ _ _ hstmt
    (fun l n hAcc hG _ => ?_) hclosed
  by_cases hA : IsAggrNode kA kV n
  · obtain ⟨a, b, w, hw, hch⟩ := hAgg.execution l n hA hAcc hG
    exact Or.inl ⟨hA, a, b, w, hw, hch⟩
  · exact Or.inr ⟨hA, hAgg.leaf l n hA⟩

/-! ## Depth-1 tight PCD headline for any compiled aggregator -/

/-- **Compiled-aggregator depth-1 tight PCD headline (`compiled_ix_aggregation_consumer_sound_pcd_tight_by_kind`):**
Over any compiled aggregator `(sourceA, entryA, linkA, kA, sysA, TA)` satisfying
`CompiledAggrEntrySound sourceA entryA` and any IxVM key link `L : IxVMLink kV sysV TV idxV`:
1. `verifyBatchBytes vkA` implies the keyed pinned verifier for `kA`;
2. every `CheckedBatch kA sysA TA idxA a b bytes` extracts a decoded `AggrStepWitness` satisfying
   `CompiledAggrStepWitness sourceA entryA a b w` (including `AggregateStepAccepted`);
3. for any recursive system `R` satisfying `CompiledAggregateExecutionRel sourceA entryA`,
   any adversary class `Class` with `ChildSoundAfter … (VmChildStatement …) κ`, and any load-bounded
   adversary with at most `Q` queries and loads `W`:
   `Pr[root accepted ∧ ConsumerFails kA kV idxV R.children (root r.1) 1 l] ≤ ∑ i, twoKeyTightErr … Q W i + κ Q`. -/
theorem compiled_ix_aggregation_consumer_sound_pcd_tight_by_kind
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest} {idxV : ℕ}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (L : IxVMLink kV sysV TV idxV) (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggrStepWitness, CompiledAggrStepWitness sourceA entryA a b w) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        CompiledAggregateExecutionRel sourceA entryA (IsAggrNode kA kV) R execChildren →
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℝ),
        ChildSoundAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (VmChildStatement kA kV sysV TV idxV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          prob (fun r l => r.2 = true ∧ ConsumerFails kA kV idxV R.children (root r.1) 1 l)
            (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
              (sysV.withFixedCommit default) TV) adv) root) [] ≤
            (∑ i, twoKeyTightErr (aiurProfile kA) (aiurProfile kV) (sysA.withFixedCommit default)
                (sysV.withFixedCommit default) TA TV NS R.verifier.queries Q W i) + κ Q := by
  obtain ⟨sysA', hsA', hpinA, -, -, -, hcongA, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  have eA : sysA' = sysA := Option.some.inj (hsA'.symm.trans hsA)
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysA'
  subst sysV'
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  refine ⟨fun c p m h => (hcongA _ _ c _ p).symm.trans (verifyBatchBytes_pinnedOf hdecA hpinA h),
    fun batch => compiledAggrStepWitness_of_checkedBatch linkA unitA hEntryA batch, ?_⟩
  obtain ⟨vA, hvA, vV, hvV, H⟩ := twoKey_rootKnowledge_tight proofMessagesBytes hwA hckA hksA hTA
    hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀ hwV hckV hksV hTV hmaV hblV
    hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R _ Class κ hC A adv Q hQ root hcl W hW _
  refine (prob_le_add_of_outcome
    (E₁ := fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
    (E₂ := fun r l => r.2 = true ∧ R.Good l (root r.1) ∧
      ∃ c ∈ R.children l (root r.1), ¬ VmChildStatement kA kV sysV TV idxV c)
    fun r l _ ⟨hacc, hE⟩ => ?_).trans
      (add_le_add (H children calls A adv Q W hQ root hW) (hC A adv Q hQ root hcl))
  by_cases hG : R.Good l (root r.1)
  · refine Or.inr ⟨hacc, hG, ?_⟩
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    exact not_consumerFails_of_statements L hall hE
  · exact Or.inl ⟨hacc, hG⟩

/-! ## Arbitrary-depth compiled PCD headlines (generic, loose, and tight) -/

/-- **Any depth, root error a parameter, for any compiled aggregator `(sourceA, entryA)`.** -/
theorem compiled_ix_consumer_depth_le_by_kind {PA : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idxV : ℕ} {sourceA : Generic.Source Fp} {entryA : String}
    {execChildren : Digest8 → Digest8 → AggrStepWitness → List ByteNode → Prop}
    {childrenR : Log ByteAns → ByteNode → List ByteNode}
    {callsR : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {K : Type} {setup : OracleComp ByteAns K} {Class : AdversaryClass ByteAns K ByteNode}
    {κ₀ : ℕ → ℝ} {κ : ℕ → ℕ → ℝ}
    (L : IxVMLink kV sysV TV idxV)
    (h₀ : RootKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR callsR) κ₀)
    (hK : ChildKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR callsR)
      Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
      (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ)
    {A : Type} (adv : K → OracleComp ByteAns A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → ByteNode) (hcl : Class A adv root) (d : ℕ) :
    ∃ (Valid : Log ByteAns → ByteNode → Prop) (children : Log ByteAns → ByteNode → List ByteNode),
      (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
        CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (children l n)) ∧
      (∀ l n, Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
        (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR
        callsR).Good l n → ¬ IsVmNode kA kV n → children l n = childrenR l n) ∧
      (∀ l n, IsVmNode kA kV n → children l n = []) ∧
      prob (fun r l => r.2 = true ∧ ConsumerFails kA kV idxV children (root r.1) d l)
        (experiment (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV)
          (afterSetup setup adv) root) [] ≤
        κ₀ Q + ∑ k : Fin d, κ k Q := by
  set R := twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR callsR
  obtain ⟨Valid, ch, hleaf, hwit, hgood, hlev⟩ := hK A adv Q hQ root hcl
  refine ⟨Valid, pruneLeaves (IsVmNode kA kV) ch,
    fun l n hv hL => by rw [pruneLeaves_of_not_leaf hL]; exact hwit l n hv hL,
    fun l n hA hG hL => by rw [pruneLeaves_of_not_leaf hL]; exact (hgood l n hA hG).2,
    fun l n hL => pruneLeaves_of_leaf hL, ?_⟩
  refine (prob_le_add_of_outcome (E₁ := fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
    (E₂ := fun r l => ∃ k : Fin d, r.2 = true ∧ R.Good l (root r.1) ∧
      (∀ p : List ℕ, p.length ≤ k.1 → ∀ m, nodeAt ch l (root r.1) p = some m → Valid l m) ∧
      ∃ p : List ℕ, p.length = k.1 + 1 ∧ ∃ m, nodeAt ch l (root r.1) p = some m ∧
        ¬ Valid l m) fun r l hr ⟨hacc, hF⟩ => ?_).trans
    (add_le_add (h₀ A adv Q hQ root) (prob_exists_key_le _ _ _ fun k => hlev k.1))
  by_cases hG : R.Good l (root r.1)
  · refine Or.inr ?_
    have hAcc : Accepts R.verifier l (root r.1) := accepts_of_outcome (root_stays_after hr hacc)
    by_contra hno
    have hall := valid_of_levels (children := ch) (Valid := Valid) (hgood l _ hAcc hG).1
      (d := d) fun k hk hk' => hno ⟨⟨k, hk⟩, hacc, hG, hk'⟩
    exact not_consumerFails_of_valid L hleaf
      (fun p hp m hm => hall p hp m (nodeAt_pruneLeaves hm)) hF
  · exact Or.inl ⟨hacc, hG⟩

/-- **Any depth, tight load-bounded root error, for any compiled aggregator `(sourceA, entryA)`.** -/
theorem compiled_ix_consumer_depth_le_load_by_kind {PA : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idxV : ℕ} {sourceA : Generic.Source Fp} {entryA : String}
    {execChildren : Digest8 → Digest8 → AggrStepWitness → List ByteNode → Prop}
    {childrenR : Log ByteAns → ByteNode → List ByteNode}
    {callsR : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {K ι : Type} {setup : OracleComp ByteAns K} {Class : AdversaryClass ByteAns K ByteNode}
    {wt : ι → DomainSep.KeyedInput → ℕ} {κ₀ : ℕ → (ι → ℕ) → ℝ} {κ : ℕ → ℕ → ℝ}
    (L : IxVMLink kV sysV TV idxV)
    (h₀ : RootKnowledgeAfterLoad setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR callsR) wt κ₀)
    (hK : ChildKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR callsR)
      Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
      (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ)
    {A : Type} (adv : K → OracleComp ByteAns A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    {W : ι → ℕ} (root : K × A → ByteNode) (hcl : Class A adv root)
    (hW : LoadBounded wt W A adv root) (d : ℕ) :
    ∃ (Valid : Log ByteAns → ByteNode → Prop) (children : Log ByteAns → ByteNode → List ByteNode),
      (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
        CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (children l n)) ∧
      (∀ l n, Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
        (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR
        callsR).Good l n → ¬ IsVmNode kA kV n → children l n = childrenR l n) ∧
      (∀ l n, IsVmNode kA kV n → children l n = []) ∧
      prob (fun r l => r.2 = true ∧ ConsumerFails kA kV idxV children (root r.1) d l)
        (experiment (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV)
          (afterSetup setup adv) root) [] ≤
        κ₀ Q W + ∑ k : Fin d, κ k Q := by
  set R := twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR callsR
  obtain ⟨Valid, ch, hleaf, hwit, hgood, hlev⟩ := hK A adv Q hQ root hcl
  refine ⟨Valid, pruneLeaves (IsVmNode kA kV) ch,
    fun l n hv hL => by rw [pruneLeaves_of_not_leaf hL]; exact hwit l n hv hL,
    fun l n hA hG hL => by rw [pruneLeaves_of_not_leaf hL]; exact (hgood l n hA hG).2,
    fun l n hL => pruneLeaves_of_leaf hL, ?_⟩
  refine (prob_le_add_of_outcome (E₁ := fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
    (E₂ := fun r l => ∃ k : Fin d, r.2 = true ∧ R.Good l (root r.1) ∧
      (∀ p : List ℕ, p.length ≤ k.1 → ∀ m, nodeAt ch l (root r.1) p = some m → Valid l m) ∧
      ∃ p : List ℕ, p.length = k.1 + 1 ∧ ∃ m, nodeAt ch l (root r.1) p = some m ∧
        ¬ Valid l m) fun r l hr ⟨hacc, hF⟩ => ?_).trans
    (add_le_add (h₀ A adv Q W hQ root hW) (prob_exists_key_le _ _ _ fun k => hlev k.1))
  by_cases hG : R.Good l (root r.1)
  · refine Or.inr ?_
    have hAcc : Accepts R.verifier l (root r.1) := accepts_of_outcome (root_stays_after hr hacc)
    by_contra hno
    have hall := valid_of_levels (children := ch) (Valid := Valid) (hgood l _ hAcc hG).1
      (d := d) fun k hk hk' => hno ⟨⟨k, hk⟩, hacc, hG, hk'⟩
    exact not_consumerFails_of_valid L hleaf
      (fun p hp m hm => hall p hp m (nodeAt_pruneLeaves hm)) hF
  · exact Or.inl ⟨hacc, hG⟩

/-- **Compiled-aggregator arbitrary-depth tight PCD headline
(`compiled_ix_aggregation_consumer_sound_pcd_tight_depth_by_kind`):**
Combines `twoKey_rootKnowledge_tight` with `compiled_ix_consumer_depth_le_load_by_kind` over any
compiled aggregator `(sourceA, entryA, linkA, kA, sysA, TA)` satisfying `CompiledAggrEntrySound`,
giving `Pr[root accepted ∧ ConsumerFails … d] ≤ ∑ i, twoKeyTightErr … Q W i + ∑ k : Fin d, κ k Q`. -/
theorem compiled_ix_aggregation_consumer_sound_pcd_tight_depth_by_kind
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest} {idxV : ℕ}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (L : IxVMLink kV sysV TV idxV) (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggrStepWitness, CompiledAggrStepWitness sourceA entryA a b w) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ ConsumerFails kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              (∑ i, twoKeyTightErr (aiurProfile kA) (aiurProfile kV) (sysA.withFixedCommit default)
                  (sysV.withFixedCommit default) TA TV NS R.verifier.queries Q W i) +
                ∑ k : Fin d, κ k Q := by
  obtain ⟨sysA', hsA', hpinA, -, -, -, hcongA, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  have eA : sysA' = sysA := Option.some.inj (hsA'.symm.trans hsA)
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysA'
  subst sysV'
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  refine ⟨fun c p m h => (hcongA _ _ c _ p).symm.trans (verifyBatchBytes_pinnedOf hdecA hpinA h),
    fun batch => compiledAggrStepWitness_of_checkedBatch linkA unitA hEntryA batch, ?_⟩
  obtain ⟨vA, hvA, vV, hvV, H⟩ := twoKey_rootKnowledge_tight proofMessagesBytes hwA hckA hksA hTA
    hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀ hwV hckV hksV hTV hmaV hblV
    hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R Class κ hK A adv Q hQ root hcl W hW d _
  exact compiled_ix_consumer_depth_le_load_by_kind L (H children calls) hK adv hQ root hcl hW d

/-- **Compiled-aggregator arbitrary-depth PCD headline (loose two-key root error,
`compiled_ix_aggregation_consumer_sound_pcd_depth_by_kind`)**: direct compiled analog of
`Ix.Cert.Aggr.RecursionPcdKinds.ix_aggregation_consumer_sound_pcd_depth_by_kind`. -/
theorem compiled_ix_aggregation_consumer_sound_pcd_depth_by_kind
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest} {idxV : ℕ}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (L : IxVMLink kV sysV TV idxV) (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggrStepWitness, CompiledAggrStepWitness sourceA entryA a b w) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root → ∀ d : ℕ,
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ ConsumerFails kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              (∑ i, twoKeyErr (aiurProfile kA) (aiurProfile kV) (sysA.withFixedCommit default)
                  (sysV.withFixedCommit default) TA TV
                  (vmKeyedErr (aiurProfile kV) (sysA.withFixedCommit default)
                    (sysV.withFixedCommit default) TA TV) i
                (NS + ((NS + (Q + R.verifier.queries)) + R.verifier.queries))) +
                ∑ k : Fin d, κ k Q := by
  obtain ⟨sysA', hsA', hpinA, -, -, -, hcongA, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  have eA : sysA' = sysA := Option.some.inj (hsA'.symm.trans hsA)
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysA'
  subst sysV'
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  refine ⟨fun c p m h => (hcongA _ _ c _ p).symm.trans (verifyBatchBytes_pinnedOf hdecA hpinA h),
    fun batch => compiledAggrStepWitness_of_checkedBatch linkA unitA hEntryA batch, ?_⟩
  obtain ⟨vA, hvA, vV, hvV, H⟩ := ix_knowledgeSoundAfter hwA hckA hksA hTA hmaA hblA hqnA hqpowA
    hcpowA hadmA hpinOkA hmainOkA hplainCA s₀ hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV
    hpinOkV hmainOkV hplainCV
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R Class κ hK A adv Q hQ root hcl d _
  have hS : (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default)
      TV).QueryBound (fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
        fixedRootQueries starkModel (sysV.withFixedCommit default) TV) :=
    queryBound_pairSetup (queryBound_keygenRootComp .v6Batch _ _)
      (queryBound_keygenRootComp .v6Batch _ _)
  exact compiled_ix_consumer_depth_le_by_kind L
    (rootKnowledgeAfter_of_knowledgeSoundAfter (R := R) hS H) hK adv hQ root hcl d

/-- **Explicit concrete-`κ` arithmetic corollary for depth `d`:**
When the proved two-key ROM root bound is at most `rootBound` and each recursive heuristic level
`k < d` satisfies `κ k Q ≤ levelBound`, the total failure probability is at most
`rootBound + (d : ℝ) * levelBound`. -/
theorem compiled_pcd_depth_budget_le {p rootBound levelBound : ℝ} {d : ℕ} {κ : ℕ → ℕ → ℝ} {Q : ℕ}
    (hp : p ≤ rootBound + ∑ k : Fin d, κ k Q)
    (hκ : ∀ k : Fin d, κ k Q ≤ levelBound) :
    p ≤ rootBound + (d : ℝ) * levelBound := by
  have hsum : (∑ k : Fin d, κ k Q) ≤ (d : ℝ) * levelBound := by
    calc (∑ k : Fin d, κ k Q) ≤ ∑ _k : Fin d, levelBound := Finset.sum_le_sum fun k _ => hκ k
      _ = (d : ℝ) * levelBound := by simp
  linarith

/-- info: 'Refine.EndToEnd.CompiledPcd.compiled_ix_aggregation_consumer_sound_pcd_tight_by_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ix_aggregation_consumer_sound_pcd_tight_by_kind

/-- info: 'Refine.EndToEnd.CompiledPcd.compiled_ix_aggregation_consumer_sound_pcd_tight_depth_by_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ix_aggregation_consumer_sound_pcd_tight_depth_by_kind

/-- info: 'Refine.EndToEnd.CompiledPcd.compiled_ix_aggregation_consumer_sound_pcd_depth_by_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ix_aggregation_consumer_sound_pcd_depth_by_kind

end Refine.EndToEnd.CompiledPcd
