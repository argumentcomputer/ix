import Ix.Cert.Aggr.RecursionPcdKinds
import Ix.Cert.Aggr.CompiledLeaf
import Ix.Cert.IxVMBridge.CompiledTwoRun
import CertiFriProofs.P3.BitsDischarge
import Ix.Cert.MultiStark.PinnedWeak
import CertiFriProofs.P3.VerifyBytesPinnedWeakExtract

set_option autoImplicit false
set_option exponentiation.threshold 300

/-! # Program-parametric aggregator relations and the weak-verifier two-key PCD core

The program-parametric execution and witness relations of the aggregator
(`AggregateExecutionRelFor`, `AggrWitnessedRelFor`) and the weak-verifier two-key root-knowledge
engine (`twoKey_rootKnowledge_tight_weak`, `parametric_childKnowledge_of_closed_weak`), for any
aggregator program. Nothing here depends on a particular aggregator program or key. -/

namespace Ix.Cert.Aggr.AggrPcdGeneric

open Ix.Cert.Aggr
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdIxTight
open Ix.Cert.Aggr.RecursionPcdDepth Ix.Cert.Aggr.RecursionPcdKinds
open Ix.Cert.MultiStark (Fp MAX_BATCH_ROWS)
open Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStarkRefinement
open Ix.Cert.IxVMBridge (IxVMLink ClaimsFor Digest8 Consumer2 batchClaimsFp claimFp
  CompiledIxVMExecBounded CompiledIxVMConsumer2Bounded
  compiledExecBounded_of_vmChildStatement compiledConsumer2Bounded_of_vmChildStatements)
open Ix.Cert.ProgramBridge (ProgramLink)
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec.Stark
open CertiFri.P3 CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
  CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.Wire CertiFri.P3.GoldilocksExt3
open CertiFri.P3.TightBound
open CertiFri.Stark (Profile System)

/-- Program-parametric generalization of `RecursionPcdKinds.AggregateExecutionRel`, covering both
`MultiStark.aggregateProgram` and `MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure`. -/
structure AggregateExecutionRelFor {prog : Aiur.Modules.Program Fp}
    (preparedA : Aiur.Modules.Prepared prog)
    (isAggr : ByteNode → Prop) (R : RecSystem ByteAns ByteNode)
    (argsOf : ByteArray → List (Aiur.SourceValue Fp))
    (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) : Prop where
  /-- A node not under the aggregation key has no children. -/
  leaf : ∀ l n, ¬ isAggr n → R.children l n = []
  /-- A valid aggregation witness is an accepting execution of `MultiStark::ix_aggr` whose
  recorded calls relate to the node's children by `execChildren`. -/
  execution : ∀ l n, isAggr n → R.Good l n →
    ∃ (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
      (cs : List (Aiur.Generic.SourceSemantics.Call Fp)),
      preparedA.ObsFn ixAggrEntry (argsOf n.2.1) value heap cs ∧ execChildren cs (R.children l n)

/-- Program-parametric generalization of `RecursionPcdKinds.AggrWitnessedRel`: either `n` is an
aggregation node witnessed by an accepting `MultiStark::ix_aggr` execution in `preparedA` whose
recorded calls relate to `cs` via `execChildren`, or `n` is not an aggregation node and `cs = []`. -/
def AggrWitnessedRelFor {prog : Aiur.Modules.Program Fp}
    (preparedA : Aiur.Modules.Prepared prog)
    (argsOf : ByteArray → List (Aiur.SourceValue Fp))
    (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
    (kA kV : Key) (n : ByteNode) (cs : List ByteNode) : Prop :=
  (IsAggrNode kA kV n ∧ ∃ (value : Aiur.SourceValue Fp)
      (heap : Aiur.Heap Fp)
      (calls : List (Aiur.Generic.SourceSemantics.Call Fp)),
      preparedA.ObsFn ixAggrEntry (argsOf n.2.1) value heap calls ∧ execChildren calls cs) ∨
    (¬ IsAggrNode kA kV n ∧ cs = [])

section WeakVerifier

open CertiFri.P3.VerifyBytesPinnedWeak
open CertiFri.P3.VerifyBytesPinnedExtractBase (ExtractedFieldPlainBaseValidBytes)
open CertiFri.P3.VerifyBytesPinnedExtractSim (LogInvalidAcceptedWith)

/-- Weak-verifier analogue of `Recursion.familyGate`: the node's key is in the family of `k₀` and
the weak pinned byte-level verifier (`Profile.verifyBytesPinnedWeakOf`) accepts the node against
some oracle. -/
noncomputable def familyGateWeak (P : Profile) (k₀ : Key) (msgsOf : ByteArray → ByteArray)
    (n : ByteNode) : Bool :=
  @decide ((∃ d, n.1 = encodeKey (keyWith k₀ d)) ∧
    ∃ G : DomainSep.KeyedInput → Digest,
      P.verifyBytesPinnedWeakOf G n.1 n.2.1 (msgsOf n.2.2) n.2.2 = true)
    (Classical.propDecidable _)

/-- Weak-verifier analogue of `Recursion.fixedNodeVerifier`: runs CertiFRI's computation `verifyM`
of `fixedCheckWeakOf` (`qlog = fun _ => 0`) on the node's attempt and checks `familyGateWeak`. -/
noncomputable def fixedNodeVerifierWeak (P : Profile) (k₀ : Key) (msgsOf : ByteArray → ByteArray)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {N : ℕ}
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hv : ComputesByteVerifier (fixedCheckWeakOf P k₀ sys T) N verifyM) :
    RomVerifier ByteAns ByteNode where
  verdict G n := fixedCheckWeakOf P k₀ sys T G (familyAttempt k₀ n) && familyGateWeak P k₀ msgsOf n
  verifyM n := (verifyM (familyAttempt k₀ n)).bind fun b => .pure (b && familyGateWeak P k₀ msgsOf n)
  queries := N
  run_eq n G := by rw [run_bind, hv.run_eq]; rfl
  queryBound n := queryBound_bind_pure (hv.queryBound (familyAttempt k₀ n)) _

/-- Weak-verifier node verifiers of the two families (`true` = aggregation, `false` = IxVM). -/
noncomputable def twoKeyVerifiersWeak (PA PV : Profile) (kA kV : Key)
    (msgsOf : ByteArray → ByteArray)
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA)
    (hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV) :
    Bool → RomVerifier ByteAns ByteNode := fun b =>
  bif b then fixedNodeVerifierWeak PA kA msgsOf hvA else fixedNodeVerifierWeak PV kV msgsOf hvV

/-- **Weak-verifier tree verifier**: dispatches on the node's key family and runs the family's
weak pinned verifier (`fixedNodeVerifierWeak`). -/
noncomputable def twoKeyVerifierWeak (PA PV : Profile) (kA kV : Key)
    (msgsOf : ByteArray → ByteArray)
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA)
    (hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV) :
    RomVerifier ByteAns ByteNode :=
  RomVerifier.dispatch (familyIdx kA kV) (twoKeyVerifiersWeak PA PV kA kV msgsOf hvA hvV)

/-- **Weak-verifier recursive system of the two-key tree**: same `Good` (`twoKeyGood`), `children`,
and `calls` as `twoKeyRecSystem`, with `twoKeyVerifierWeak` (`fixedCheckWeakOf` /
`Profile.verifyBytesPinnedWeakOf`) as the node verifier. -/
noncomputable def twoKeyRecSystemWeak (PA PV : Profile) (kA kV : Key)
    (msgsOf : ByteArray → ByteArray)
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA)
    (hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) : RecSystem ByteAns ByteNode where
  verifier := twoKeyVerifierWeak PA PV kA kV msgsOf hvA hvV
  Good := twoKeyGood PA PV kA kV sysA sysV TA TV
  children := children
  calls := calls

/-- Swapping the oracle of an acceptance for `Profile.verifyBytesPinnedWeakOf`: every check outside
`pinnedBatchCheckWeakOf` reads no oracle. -/
theorem verifyBytesPinnedWeakOf_of_pinnedBatchCheckWeakOf {P : Profile}
    {G G' : DomainSep.KeyedInput → Digest} {vk claims msgs proof : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} (hk : decodeKey vk = some key)
    (hs : key.toPinnedSystem = some sys)
    (h' : P.verifyBytesPinnedWeakOf G' vk claims msgs proof = true)
    (hG : P.pinnedBatchCheckWeakOf key sys G (pinnedBatchOf proof) = true) :
    P.verifyBytesPinnedWeakOf G vk claims msgs proof = true := by
  obtain ⟨hzk, hpin, key', sys', expected, ms, pb, hk', hs', hf, hc, hm, hb, -, -, hcl, hml,
    hadm⟩ := Profile.verifyBytesPinnedOf_acceptsWith (qlog := fun _ => 0) h'
  rw [hk] at hk'
  cases hk'
  rw [hs] at hs'
  cases hs'
  have hpb : pinnedBatchOf proof = pb := by simp [pinnedBatchOf, hb]
  rw [hpb] at hG
  simp only [Profile.pinnedBatchCheckWeakOf, Profile.pinnedBatchCheckOfWith,
    Bool.and_eq_true] at hG
  simp [Profile.verifyBytesPinnedWeakOf, Profile.verifyBytesPinnedOfWith, hzk, hpin, hk, hs, hf,
    hc, hm, hb, carriesStatement, hcl, hml, hadm, hG.1, hG.2]

/-- **`Pinned.verifyBatchBytesPinnedWeak` → CertiFRI `Profile.verifyBytesPinnedWeakOf`** on
`encodeKey k` against keyed BLAKE3. -/
theorem verifyBytesPinnedWeakOf_of_verifyBatchBytesPinnedWeak {vk : ByteArray} {k : Key}
    (hdec : decodeKey vk = some k) (hdec' : decodeKey (encodeKey k) = some k)
    {claimsBytes proofBytes : ByteArray}
    (h : Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vk claimsBytes proofBytes = true) :
    (aiurProfile k).verifyBytesPinnedWeakOf CertiFri.P3.Encoding.keyedDigest (encodeKey k)
      claimsBytes (proofMessagesBytes proofBytes) proofBytes = true := by
  unfold Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedQ at h
  rw [hdec] at h
  simp only [Bool.and_eq_true] at h
  have h1 : (aiurProfile k).verifyBytesPinnedWeakOf CertiFri.P3.Encoding.keyedDigest vk
      claimsBytes (proofMessagesBytes proofBytes) proofBytes = true := by
    rw [Profile.verifyBytesPinnedWeakOf_keyedDigest]
    exact h.2
  exact (verifyBytesPinnedOf_congr_key_weak (hdec.trans hdec'.symm)
    claimsBytes (proofMessagesBytes proofBytes) proofBytes).symm.trans h1

/-- Weak-verifier analogue of `RecursionPinnedTight.logInvalidAccepted_of_fixedNode`. -/
theorem logInvalidAcceptedWeak_of_fixedNodeWeak {P : Profile} {k₀ : Key}
    {msgsOf : ByteArray → ByteArray} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {N : ℕ} {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hv : ComputesByteVerifier (fixedCheckWeakOf P k₀ sys T) N verifyM)
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    {l : Log ByteAns} {n : ByteNode}
    (hacc : Outcome ((fixedNodeVerifierWeak P k₀ msgsOf hv).verifyM n) l true l)
    (hbad : ¬ keyGood P k₀ sys T l n) :
    LogInvalidAcceptedWith (fun _ => 0) P k₀ verifyM
      (fun l d pb => ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d pb) l := by
  obtain ⟨b, l₁, hb, hpure⟩ := outcome_bind.mp hacc
  obtain ⟨hbt, hl⟩ := hpure
  subst hl
  obtain ⟨rfl, hgate⟩ := Bool.and_eq_true_iff.mp hbt.symm
  unfold familyGateWeak at hgate
  obtain ⟨⟨d, hd⟩, G', hG'⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hgate
  have hvk := familyDigest_spec ⟨d, hd⟩
  let G₀ : DomainSep.KeyedInput → Digest := Log.toFun l fun _ => default
  have hG₀ : ∀ x y, l.dlookup x = some y → G₀ x = y := fun _ _ hxy => Log.toFun_of_dlookup _ hxy
  refine ⟨familyDigest k₀ n.1, byteStmt msgsOf n, hb, ⟨G₀, hG₀, ?_⟩, hbad⟩
  have h := (hv.run_eq _ G₀).symm.trans (hb.run_eq hG₀)
  simp only [fixedCheckWeakOf, fixedCheckOfWith, familyAttempt, Bool.and_eq_true] at h
  show P.verifyBytesPinnedWeakOf G₀ (encodeKey (keyWith k₀ (familyDigest k₀ n.1))) n.2.1
    (msgsOf n.2.2) n.2.2 = true
  rw [← hvk]
  exact verifyBytesPinnedWeakOf_of_pinnedBatchCheckWeakOf ((congrArg decodeKey hvk).trans (hdec _))
    (hsys _) hG' h.2

/-- **Weak-verifier root knowledge error of the two-key tree at CertiFRI's tight bound**: exact
weak analogue of `RecursionPinnedTight.twoKey_rootKnowledge_tight`, backed by
`verifyBytesPinnedWeak_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight`. -/
theorem twoKey_rootKnowledge_tight_weak {PA PV : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    (msgsOf : ByteArray → ByteArray)
    (hwA : kA.wireOk = true) (hckA : (keyWith kA default).check = true)
    (hksA : (keyWith kA default).toPinnedSystem = some sysA) (hTA : fixedTraceOk sysA TA = true)
    (hmaA : PA.multiArity = false) (hblA : PA.fri.logBlowup = 2)
    (hqnA : 128 ≤ PA.fri.numQueries) (hqpowA : PA.fri.queryPowBits = 20)
    (hcpowA : PA.fri.commitPowBits ≤ 64) (hadmA : sysA.admissible = true)
    (hpinOkA : CertiFri.Stark.Admissible.pinningOk Goldilocks.order 3 5 PA.bounds sysA = true)
    (hmainOkA : CertiFri.Stark.Admissible.mainWidthOk sysA = true)
    (hplainCA : CertiFri.Stark.Admissible.constraintsPlainOk sysA = true) (s₀ : Digest)
    (hwV : kV.wireOk = true) (hckV : (keyWith kV default).check = true)
    (hksV : (keyWith kV default).toPinnedSystem = some sysV) (hTV : fixedTraceOk sysV TV = true)
    (hmaV : PV.multiArity = false) (hblV : PV.fri.logBlowup = 2)
    (hqnV : 128 ≤ PV.fri.numQueries) (hqpowV : PV.fri.queryPowBits = 20)
    (hcpowV : PV.fri.commitPowBits ≤ 64) (hadmV : sysV.admissible = true)
    (hpinOkV : CertiFri.Stark.Admissible.pinningOk Goldilocks.order 3 5 PV.bounds sysV = true)
    (hmainOkV : CertiFri.Stark.Admissible.mainWidthOk sysV = true)
    (hplainCV : CertiFri.Stark.Admissible.constraintsPlainOk sysV = true) :
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) (nodeQueries PA sysA TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) (nodeQueries PV sysV TV) vV),
      ∀ (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        RootKnowledgeAfterLoad (twoKeySetup sysA TA sysV TV)
          (twoKeyRecSystemWeak PA PV kA kV msgsOf hvA hvV children calls) (twoKeyLoad PA PV)
          fun Q W => ∑ i, twoKeyTightErr PA PV sysA sysV TA TV
            (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV)
            (twoKeyVerifierWeak PA PV kA kV msgsOf hvA hvV).queries Q W i := by
  obtain ⟨vA, hvA, hA⟩ :=
    verifyBytesPinnedWeak_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight
      hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀
  obtain ⟨vV, hvV, hV⟩ :=
    verifyBytesPinnedWeak_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight
      hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV s₀
  refine ⟨vA, hvA, vV, hvV, fun children calls A adv Q W hQ root hW => ?_⟩
  set R := twoKeyRecSystemWeak PA PV kA kV msgsOf hvA hvV children calls
  set NS := fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV
  have hS : (twoKeySetup sysA TA sysV TV).QueryBound NS :=
    queryBound_pairSetup (queryBound_keygenRootComp .v6Batch sysA TA)
      (queryBound_keygenRootComp .v6Batch sysV TV)
  have hE := queryBound_experiment R.verifier (queryBound_afterSetup hS hQ) root
  have hL : ∀ i, (experiment R.verifier (afterSetup (twoKeySetup sysA TA sysV TV) adv) root).QueryCost
      (twoKeyLoad PA PV i)
      (NS * ((bif i then PA else PV).bounds.shards + 1) + W i +
        R.verifier.queries * ((bif i then PA else PV).bounds.shards + 1)) := fun i =>
    queryCost_experiment_afterSetup R.verifier hS
      (fun x => CertiFri.P3.TranscriptSim.transcriptLoad_le _ _ x) (hW i) root
  let bad : Bool → Log ByteAns → Prop := fun i l =>
    if i then LogInvalidAcceptedWith (fun _ => 0) PA kA vA
      (fun l d pb => ExtractedFieldPlainBaseValidBytes kA sysA TA PA.bounds (569 / 1024) l d pb) l
    else LogInvalidAcceptedWith (fun _ => 0) PV kV vV
      (fun l d pb => ExtractedFieldPlainBaseValidBytes kV sysV TV PV.bounds (569 / 1024) l d pb) l
  refine (prob_mono_of_outcome (E' := fun _ l => ∃ i, bad i l)
    fun r l hr ⟨hacc, hbad⟩ => ?_).trans (prob_exists_key_le (fun i _ l => bad i l) _ _ fun i => ?_)
  · cases i
    · exact hV _ _ _ _ hE (hL false)
    · exact hA _ _ _ _ hE (hL true)
  · have hst := root_stays_after hr hacc
    obtain ⟨i, hi, hg⟩ := exists_of_not_dispatchGood (idx := familyIdx kA kV)
      (Good := twoKeyGoods PA PV kA kV sysA sysV TA TV) hbad
    have hst' := RomVerifier.dispatch_verifyM
      (V := twoKeyVerifiersWeak PA PV kA kV msgsOf hvA hvV) (Y := ByteAns) hi
    change Outcome ((RomVerifier.dispatch (familyIdx kA kV)
      (twoKeyVerifiersWeak PA PV kA kV msgsOf hvA hvV)).verifyM (root r.1)) l true l at hst
    rw [hst'] at hst
    refine ⟨i, ?_⟩
    cases i
    · exact logInvalidAcceptedWeak_of_fixedNodeWeak hvV
        (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwV) hckV)
        (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hksV) hst hg
    · exact logInvalidAcceptedWeak_of_fixedNodeWeak hvA
        (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwA) hckA)
        (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hksA) hst hg

/-- **Non-vacuity control (closed tree at error `0`, weak verifier)**: under
`AggregateExecutionRelFor` on `twoKeyRecSystemWeak`, if every valid leaf satisfies `Holds` and
every child of a valid witness is valid, then `ChildKnowledgeAfter` holds with error `0`. -/
theorem parametric_childKnowledge_of_closed_weak {PA PV : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {prog : Aiur.Modules.Program Fp}
    {preparedA : Aiur.Modules.Prepared prog}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {K : Type} (setup : OracleComp ByteAns K) (Class : AdversaryClass ByteAns K ByteNode)
    {Holds : ByteNode → Prop}
    (hAgg : AggregateExecutionRelFor preparedA (IsAggrNode kA kV)
      (twoKeyRecSystemWeak PA PV kA kV proofMessagesBytes hvA hvV children calls) argsOf execChildren)
    (hstmt : ∀ l n,
      (twoKeyRecSystemWeak PA PV kA kV proofMessagesBytes hvA hvV children calls).Good l n →
        IsVmNode kA kV n → Holds n)
    (hclosed : ∀ l n,
      (twoKeyRecSystemWeak PA PV kA kV proofMessagesBytes hvA hvV children calls).Good l n →
        ∀ c ∈ children l n,
          (twoKeyRecSystemWeak PA PV kA kV proofMessagesBytes hvA hvV children calls).Good l c) :
    ChildKnowledgeAfter setup
      (twoKeyRecSystemWeak PA PV kA kV proofMessagesBytes hvA hvV children calls)
      Class (IsVmNode kA kV) Holds
      (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) fun _ _ => 0 := by
  refine childKnowledge_of_forall setup _ Class (IsVmNode kA kV) Holds
    (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) hstmt ?_ hclosed
  intro l n hG _
  by_cases hA : IsAggrNode kA kV n
  · obtain ⟨value, heap, cs, hobs, hch⟩ := hAgg.execution l n hA hG
    exact Or.inl ⟨hA, value, heap, cs, hobs, hch⟩
  · exact Or.inr ⟨hA, hAgg.leaf l n hA⟩

end WeakVerifier

end Ix.Cert.Aggr.AggrPcdGeneric
