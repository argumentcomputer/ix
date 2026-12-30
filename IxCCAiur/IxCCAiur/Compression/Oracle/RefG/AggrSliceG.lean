import IxCCAiur.Compression.Oracle.ObsFnGBridge
import IxCCAiur.Compression.Oracle.DerivedObsGAggr
import IxCCAiur.Compression.Oracle.DerivedObsGCore
import IxCCAiur.Compression.Oracle.LenientMirrorG
import IxCCAiur.Compression.Oracle.CallsLogBase
import IxCCAiur.Compression.Oracle.RefG.StarkVerifierG
import IxCCAiur.Compression.Oracle.Wb.FixedChildDomainG
import IxCCAiur.Compression.Refine.Aggr.Final
import IxCCAiur.Compression.Refine.Aggr.EntryLeavesClosed
import IxCCAiur.Compression.Refine.Aggr.FixedVerifier
import IxCCAiur.Compression.Refine.Aggr.FixedBatch

/-! # Oracle-Parametric Aggregation Child-Check and Entry Refinement (`RefineG.AggrSlice`)

Lifts the aggregation child-check and `MultiStark::ix_aggr` refinement slice
(`Refine.Aggr.{Core, Dec, Seg, ChildCheck, Cced, Shapes, Dyn, Slice, Headline, Weak,
Entry, Final, FixedVerifier, FixedDispatch}`) from `ObsFn` against concrete `keyedDigest`
to `Oracle.ObsFnGBridge.ObsFnV6 W G` against an arbitrary byte-level oracle
`G : CompressWrapPureG.ByteOracleFn`, tracking oracle query logs explicitly throughout.

## Structure

1. **Pure mirror core, canonical proof encoding, and log/infix helpers:**
   - `verifyBatchBytesCoreG_of_steps`, `verifyBatchBytesCoreGF_of_steps`,
     `verifyBatchBytesCoreGWithLog_snd_of_steps`, `aggrVerifyChildBytesGWithLog_snd_subset`.
   - `verifyBatchWithFloorGF_claims_eq`, `batchProofWf_of_acceptGF`,
     `verifyBatchBytesCoreGF_of_accept` (arbitrary oracle `G` and sampler fuel `fuel`).
2. **Static closure, drop-down to `ObsFn`, and `ObsFnG` world transfer:**
   - `obsG_calls_mem_of_body` and `obsG_calls_mem_of_closed` reusing `Refine.Aggr.Closed`.
   - `obsFnV6_toObsFn_of_leaf` and `obsFnV6_toObsFn_of_leafBody` dropping oracle-free
     sub-derivations back to `ObsFn W` with `log = []`.
   - `obsFnG_transfer` and `obsFnG_of_sharedCalls` moving `ObsFnG` across `Transfer.Agree`.
3. **Callback interfaces:**
   - `SliceLeavesGOn`, `SliceLeavesG`, `VerifyBatchAtLeafG`, `WeakLeafG`, `ChildWeakBridgeG`.
4. **Child-check observation predicates and `ix_aggr` slice:**
   - `ChildFactsG`, `CheckOkG`, `GoodG`, `IxAggrGoodGOn`, `IxAggrGoodG` exposing, for every
     child check, its `StarkVerifier::verify_batch` sub-derivation with sub-log `log' <:+: log`.
   - `ix_aggr_goodG_on` and `ix_aggr_goodG` (discharging `EntryLeaves` via `entryLeaves_closed`).
   - `ix_aggr_children_acceptedG`, `ix_aggr_children_weakAcceptedG`, `children_acceptedG`,
     and `children_weakAcceptedG` (with `_on` variants), exposing per-child sub-log inclusion
     and `CallsLogged` against the parent `ix_aggr` log.
5. **Direct child-verifier refinement (`FixedVerifier` lift):**
   - `ChildBatchGF`, `ChildObservedGF`, `ChildObservedGF.single`, `verify_child_observedGF`.
6. **Fixed-key dispatch lift (`FixedDispatchG`):**
   - `BatchObsG`, `verify_child_fixedG`, `fixed_batch_entryG`, `VerifyBatchFixedLeafG`,
     `verify_child_fixed_observedGF`.

All declarations carry explicit binders (no section `variable`s). -/

set_option autoImplicit false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace RefineG.AggrSlice

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (Stream)
open StarkWire CompressWrapPure CompressWrapPureG RecursionEntryPure
open Oracle.ObsFnGBridge
open CallsLogBase
open Refine.LenientG
open Refine (Canon natV RepBytes RepU64ListList repU64ListList_mono
  FieldArgsBounded callBound)
open Refine.Aggr (RepIface avcName readSystemName readClaimsName verifyBatchName
  loadSysName dynLinkName nextCall lastCall streamArg batchArg pinOf childAt checkIdx
  childDec idxOf_spec wordsV keyDigest nextCall_append_left nextCall_append_right
  lastCall_append_left lastCall_append_right lastCall_split nextCall_split
  find?_append_some find?_append_of_none find?_reverse_none repBytes_nil repLinked_load
  ne_of_leaf ne_avc_of_beq_false u64ListList_eq_single streamBytes_of_stream
  leafNames leafNames_closed innerNames innerNames_closed InnerSeg avcName_not_inner
  readClaims_body readSystem_body envelope_body AllIn Closed sourceCalls_toExpr
  obs_calls_mem_of_body obs_calls_mem_of_closed body_of_check
  ExternalCheck ofUInt8List_eq_ofBytes digestWordsEqNat_self EntryLeaves
  heap_extends_of_eq heap_extends_of_eq_symm heap_extends_snoc_eq heap_extends_snoc_eq_symm)
open Refine.Aggr.B2M16 (Addr64 RepAddr64 b2m16Addr b2m16KeyDigest allowedV64 allowedA64
  bytes_to_addr_b2m16_refines address64_eq_refines)
open Refine.StarkVerifier (SysOk OodKeyOk ClaimsTotalOk ClaimsShort readSystem_extra_ok
  read_claims_refines_lax claimsTotalOk_of_readClaimsLax closurePairsBoundsLeaf_closed
  pinsInputOk_of_pinsOk validBytes_encodeBatchProof
  shardHeaderListLen_eq shardProofListLen_eq batchClaims_toL
  circuitsL_toL extssL_toL oodLoop_round_bounds selectActiveCircuits_mem countOnes_le)
open Refine.ProofDes (headersL proofsL messagesL roundL openingsL stepsL extsL digestsL
  u64sssL countBound)
open Refine.SysDes (readClaimsLax)

open private Refine.StarkVerifier.frontierSortFuel_len
  Refine.StarkVerifier.dropIndexBits_len
  Refine.StarkVerifier.queryLoop_u64_and_sibs
  Refine.StarkVerifier.roundWf_of_bounded
  Refine.StarkVerifier.assertSameNatList_len
  Refine.StarkVerifier.heightsMax_heightsPrep_le
  Refine.StarkVerifier.extractStepSibs_mem
  Refine.StarkVerifier.mem_extractStepSibs
  Refine.StarkVerifier.oodLoop_ok01
  Refine.StarkVerifier.ne_zero_of_ite_zero
  Refine.StarkVerifier.pinnedOpenings_bounds
  Refine.StarkVerifier.ite_batch_ok_bb
  Refine.StarkVerifier.ofBytes_byteListToUInt8List
  Refine.StarkVerifier.assertSameClaims_lengths
  from IxCCAiur.Compression.Refine.StarkVerifier.BatchBoundsProof

open Refine.StarkVerifier (frontierSortFuel_len dropIndexBits_len queryLoop_u64_and_sibs
  roundWf_of_bounded assertSameNatList_len heightsMax_heightsPrep_le extractStepSibs_mem
  mem_extractStepSibs oodLoop_ok01 ne_zero_of_ite_zero pinnedOpenings_bounds ite_batch_ok_bb
  ofBytes_byteListToUInt8List assertSameClaims_lengths)

open private Refine.Aggr.nil_of_load
  from IxCCAiur.Compression.Refine.Aggr.FixedVerifier

open private Refine.Aggr.FixedDispatch.leafHelpers
  from IxCCAiur.Compression.Refine.Aggr.FixedDispatch

open private Refine.Aggr.bytesToAddrClosedNames
  Refine.Aggr.bytesToAddrClosedNames_closed
  Refine.Aggr.not_mem_bytesToAddrClosedNames
  from IxCCAiur.Compression.Refine.Aggr.Dyn

open Refine.Aggr (nil_of_load bytesToAddrClosedNames bytesToAddrClosedNames_closed
  not_mem_bytesToAddrClosedNames)

/-! ## Section 1: Pure Mirror Core, Canonical Encoding, and Log/Infix Helpers -/

theorem verifyBatchBytesCoreG_of_steps {G : ByteOracleFn} {kb cb pb : ByteList} {B : BatchProof}
    (hs : (readSystem kb).ok = 1) (hc : (readClaims cb).ok = 1)
    (hrt : readBatchProof (readSystem kb).val.params.pinning pb = ⟨1, B, .nil⟩)
    (hv : (verifyBatchWithFloorG G 1 (readSystem kb).val B).ok = 1)
    (ha : assertSameClaims (verifyBatchWithFloorG G 1 (readSystem kb).val B).claims
      (readClaims cb).val = 1) :
    verifyBatchBytesCoreG G 1 kb cb pb = 1 := by
  simp [verifyBatchBytesCoreG, hs, hc, hrt, hv, ha]

theorem verifyBatchBytesCoreGF_of_steps {G : ByteOracleFn} {fuel : Nat} {kb cb pb : ByteList}
    {B : BatchProof}
    (hs : (readSystem kb).ok = 1) (hc : (readClaims cb).ok = 1)
    (hrt : readBatchProof (readSystem kb).val.params.pinning pb = ⟨1, B, .nil⟩)
    (hv : (verifyBatchWithFloorGF G fuel 1 (readSystem kb).val B).ok = 1)
    (ha : assertSameClaims (verifyBatchWithFloorGF G fuel 1 (readSystem kb).val B).claims
      (readClaims cb).val = 1) :
    verifyBatchBytesCoreGF G fuel 1 kb cb pb = 1 := by
  simp [verifyBatchBytesCoreGF, hs, hc, hrt, hv, ha]

theorem verifyBatchBytesCoreGWithLog_snd_of_steps {G : ByteOracleFn} {kb cb pb : ByteList}
    {B : BatchProof}
    (hs : (readSystem kb).ok = 1) (hc : (readClaims cb).ok = 1)
    (hrt : readBatchProof (readSystem kb).val.params.pinning pb = ⟨1, B, .nil⟩) :
    (verifyBatchBytesCoreGWithLog G 1 kb cb pb).2 =
      (verifyBatchWithFloorGWithLog G 1 (readSystem kb).val B).2 := by
  simp [verifyBatchBytesCoreGWithLog, hs, hc, hrt, logMap]

theorem aggrVerifyChildBytesGWithLog_snd_subset {G : ByteOracleFn} (kind : Nat)
    (dV dA : Digest32Words) (kb cb pb : ByteList) {e : V6Entry}
    (he : e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA kb cb pb).2) :
    e ∈ (verifyBatchBytesCoreGWithLog G 1 kb cb pb).2 := by
  unfold aggrVerifyChildBytesGWithLog at he
  dsimp only at he
  split_ifs at he <;> first | simp [logPure] at he | exact he

theorem verifyBatchWithFloorGF_claims_eq {G : ByteOracleFn} {fuel enforceFloor : Nat}
    {S : SysKey} {B : BatchProof}
    (hAcc : (verifyBatchWithFloorGF G fuel enforceFloor S B).ok = 1) :
    (verifyBatchWithFloorGF G fuel enforceFloor S B).claims = batchClaims B.headers := by
  unfold verifyBatchWithFloorGF at hAcc ⊢
  dsimp only at hAcc ⊢
  set numShards := shardHeaderListLen B.headers
  by_cases h1 : (numShards == 0 || decide (numShards > 65536)) = true; · simp [h1] at hAcc
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
  by_cases h2 : (shardProofListLen B.proofs != numShards) = true; · simp [h2] at hAcc
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
  by_cases h3 : (lookupsCountOk S.circuits == 0) = true; · simp [h3] at hAcc
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
  by_cases h3b : (circuitCallPullsOk S.circuits == 0) = true; · simp [h3b] at hAcc
  simp only [h3b, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
  by_cases h4 : (batchRowsOk (circuitRowWeights S.circuits) B.headers 0 == 0) = true
  · simp [h4] at hAcc
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
  by_cases h5 : (rowBudgetOkWithFloor enforceFloor S B.headers == 0) = true; · simp [h5] at hAcc
  simp only [h5, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
  by_cases h6 : (assertClosurePairs B.messages u64Zero u64Zero 0 == 0) = true; · simp [h6] at hAcc
  simp only [h6, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
  by_cases h6b : (assertNoForbiddenMemseg S.circuits == 0) = true; · simp [h6b] at hAcc
  simp only [h6b, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
  set romWidths := systemRomWidths S.circuits
  set cw := assertClosureWidthsLoop B.messages romWidths 0
  by_cases h7 : (cw.fst == 0 || decide (cw.snd > numShards * natListLen romWidths)) = true
  · simp [h7] at hAcc
  simp only [h7, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
  by_cases h7b : (assertUnsegmentedRomShardsOk S.circuits B.headers == 0) = true
  · simp [h7b] at hAcc
  simp only [h7b, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
  set bch := batchChallengesGF G fuel S B.headers B.messages B.pinned
  by_cases h8 : (bch.ok == 0) = true; · simp [h8] at hAcc
  simp only [h8, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
  set mAcc := messagesAcc extZero B.messages bch.lch bch.fch
  by_cases h9 : (mAcc.ok == 0) = true; · simp [h9] at hAcc
  simp only [h9, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
  set total := verifyShardsWithFloorGF G fuel enforceFloor S B.headers B.proofs B.pinned 0
    bch.input bch.lch bch.fch bch.z0 mAcc.lastAcc
  by_cases h10 : (total.ok == 0 || extIsZero total.lastAcc == 0) = true; · simp [h10] at hAcc
  simp only [h10, Bool.false_eq_true, ↓reduceIte]

private theorem frontierLeavesG_len (G : ByteOracleFn) : ∀ (idxs : BitListList) (rows : U64List3)
    (lhs : NatList) (lm : Nat), (frontierLeavesG G idxs rows lhs lm).ok = 1 →
    frontierLen (frontierLeavesG G idxs rows lhs lm).nodes = bitListListLen idxs
  | .nil, rows, _, _, h => by cases rows <;> simp [frontierLeavesG, frontierLen, bitListListLen] at h ⊢
  | .cons b irest, rows, lhs, lm, h => by
    cases rows with
    | nil => simp [frontierLeavesG] at h
    | cons r rrest =>
      simp only [frontierLeavesG] at h ⊢
      split_ifs at h with hd
      · simp only [Bool.and_eq_true, beq_iff_eq] at hd
        simp [frontierLen, bitListListLen, frontierLeavesG_len G irest rrest lhs lm hd.2]

private theorem frontierLevelFuelG_bounds (G : ByteOracleFn) : ∀ (fuel : Nat) (nodes : FrontierList)
    (proof : DigestBytesList) (lhs : NatList) (nextLh : Nat),
    (frontierLevelFuelG G fuel nodes proof lhs nextLh).ok = 1 →
    frontierLen (frontierLevelFuelG G fuel nodes proof lhs nextLh).nodes ≤ frontierLen nodes ∧
      digestBytesListLen proof ≤
        frontierLen nodes + digestBytesListLen (frontierLevelFuelG G fuel nodes proof lhs nextLh).proof
  | 0, _, _, _, _, h => by simp [frontierLevelFuelG] at h
  | fuel + 1, .nil, proof, _, _, _ => by simp [frontierLevelFuelG, frontierLen]
  | fuel + 1, .cons a rest, proof, lhs, nextLh, h => by
    cases hb : a.bits with
    | nil => simp [frontierLevelFuelG, hb] at h
    | cons abit ap =>
      cases rest with
      | nil =>
        cases proof with
        | nil => simp [frontierLevelFuelG, hb] at h
        | cons sib prest =>
          simp only [frontierLevelFuelG, hb, frontierLen, digestBytesListLen] at h ⊢
          omega
      | cons b brest =>
        cases hbb : b.bits with
        | nil => simp [frontierLevelFuelG, hb, hbb] at h
        | cons bbit bp =>
          simp only [frontierLevelFuelG, hb, hbb] at h ⊢
          by_cases hpar : (bitsToNum ap == bitsToNum bp) = true
          · simp only [hpar, ↓reduceIte] at h ⊢
            split_ifs at h with hok
            · simp only [Bool.and_eq_true, beq_iff_eq] at hok
              obtain ⟨ih1, ih2⟩ := frontierLevelFuelG_bounds G fuel brest proof lhs nextLh hok.2
              simp only [frontierLen] at ih1 ⊢
              omega
          · simp only [hpar, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases proof with
            | nil => simp at h
            | cons sib prest =>
              dsimp only at h ⊢
              split_ifs at h with hok
              · simp only [Bool.and_eq_true, beq_iff_eq] at hok
                obtain ⟨ih1, ih2⟩ :=
                  frontierLevelFuelG_bounds G fuel (.cons b brest) prest lhs nextLh hok.2
                simp only [frontierLen, digestBytesListLen] at ih1 ih2 ⊢
                omega

private theorem frontierFoldG_bounds (G : ByteOracleFn) : ∀ (levels : Nat) (nodes : FrontierList)
    (proof : DigestBytesList) (lhs : NatList),
    (frontierFoldG G nodes proof lhs levels).ok = 1 →
    digestBytesListLen proof ≤
      levels * frontierLen nodes + digestBytesListLen (frontierFoldG G nodes proof lhs levels).proof
  | 0, nodes, proof, _, _ => by simp [frontierFoldG]
  | levels + 1, nodes, proof, lhs, h => by
    simp only [frontierFoldG] at h ⊢
    by_cases hs : (frontierLevelFuelG G (frontierLen nodes + 1) nodes proof lhs levels).ok = 0
    · simp [hs] at h
    · have hs1 : (frontierLevelFuelG G (frontierLen nodes + 1) nodes proof lhs levels).ok = 1 :=
        (WireBridgeG.CoreSpec.frontierLevelFuelG_ok_zero_or_one G _ _ _ _ _).resolve_left hs
      simp only [hs, beq_iff_eq, ↓reduceIte] at h ⊢
      obtain ⟨hnd, hpr⟩ := frontierLevelFuelG_bounds G _ nodes proof lhs levels hs1
      have ih := frontierFoldG_bounds G levels _ _ lhs h
      have hmul :
          levels * frontierLen (frontierLevelFuelG G (frontierLen nodes + 1) nodes proof lhs levels).nodes ≤
            levels * frontierLen nodes := Nat.mul_le_mul_left levels hnd
      have hadd : (levels + 1) * frontierLen nodes = frontierLen nodes + levels * frontierLen nodes := by
        ring
      omega

private theorem mmcsVerifyMultiG_proof_len (G : ByteOracleFn) {cap : DigestBytesList}
    {rows : U64List3} {lhs : NatList} {indices : BitListList} {proof : DigestBytesList}
    {logMax : Nat}
    (h : mmcsVerifyMultiG G cap rows lhs indices proof logMax = 1) :
    u64List3Len rows = bitListListLen indices ∧
      digestBytesListLen proof ≤ logMax * bitListListLen indices := by
  unfold mmcsVerifyMultiG at h
  dsimp only at h
  split_ifs at h with hlen hlv hso hfo
  simp only [bne_iff_ne, not_not] at hlen
  have hlv1 : (frontierLeavesG G indices rows lhs logMax).ok = 1 :=
    (WireBridgeG.CoreSpec.frontierLeavesG_ok_zero_or_one G _ _ _ _).resolve_left (by simpa using hlv)
  have hfo1 :
      (frontierFoldG G (frontierSortFuel (frontierLen (frontierLeavesG G indices rows lhs logMax).nodes + 2)
        (frontierLeavesG G indices rows lhs logMax).nodes).nodes proof lhs logMax).ok = 1 :=
    (WireBridgeG.CoreSpec.frontierFoldG_ok_zero_or_one G _ _ _ _).resolve_left (by simpa using hfo)
  have hnil :
      (frontierFoldG G (frontierSortFuel (frontierLen (frontierLeavesG G indices rows lhs logMax).nodes + 2)
        (frontierLeavesG G indices rows lhs logMax).nodes).nodes proof lhs logMax).proof = .nil := by
    cases heq : (frontierFoldG G _ proof lhs logMax).proof with
    | nil => rfl
    | cons _ _ => simp [heq] at h
  have h1 := frontierFoldG_bounds G logMax _ proof lhs hfo1
  rw [hnil, digestBytesListLen] at h1
  have h2 := frontierSortFuel_len (frontierLen (frontierLeavesG G indices rows lhs logMax).nodes + 2)
    (frontierLeavesG G indices rows lhs logMax).nodes
  have h3 := frontierLeavesG_len G indices rows lhs logMax hlv1
  have h4 := Nat.mul_le_mul_left logMax (h2.trans (le_of_eq h3))
  exact ⟨hlen, by omega⟩

private theorem verifyCommitMultiG_bounds (G : ByteOracleFn) :
    ∀ (steps : CommitPhaseMultiStepList) (comms : MerkleCapList) (allRows : U64List3)
      (indices : BitListList) (logCur maxLogArity : Nat),
      verifyCommitMultiG G steps comms allRows indices logCur maxLogArity = 1 →
      commitStepListLen steps ≤ logCur ∧
        ∀ st ∈ stepsL steps,
          st.logArity ≤ maxLogArity ∧
          extGlListListLen st.siblingValues = bitListListLen indices ∧
          digestBytesListLen st.openingProof ≤ logCur * bitListListLen indices
  | .nil, comms, _, _, _, _, h => by
    cases comms with
    | nil => exact ⟨by simp [commitStepListLen], fun _ hm => by simp [stepsL] at hm⟩
    | cons _ _ => simp [verifyCommitMultiG] at h
  | .cons st srest, comms, allRows, indices, logCur, maxLogArity, h => by
    cases comms with
    | nil => simp [verifyCommitMultiG] at h
    | cons c crest =>
      simp only [verifyCommitMultiG] at h
      split_ifs at h with h1 h2 h3 h4
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h1
      simp only [bne_iff_ne, not_not] at h2
      have h41 : mmcsVerifyMultiG G c (peelRoundRows allRows).roundRows
          (.cons (logCur - st.logArity) .nil)
          (dropIndexBits indices st.logArity) st.openingProof (logCur - st.logArity) = 1 :=
        (WireBridgeG.CoreSpec.mmcsVerifyMultiG_zero_or_one G _ _ _ _ _ _).resolve_left
          (by simpa using h4)
      obtain ⟨-, hpr⟩ := mmcsVerifyMultiG_proof_len G h41
      rw [dropIndexBits_len] at hpr
      have hmul : (logCur - st.logArity) * bitListListLen indices ≤
          logCur * bitListListLen indices := Nat.mul_le_mul_right _ (by omega)
      obtain ⟨ih1, ih2⟩ := verifyCommitMultiG_bounds G srest crest (peelRoundRows allRows).remRows
        (dropIndexBits indices st.logArity) (logCur - st.logArity) maxLogArity h
      rw [dropIndexBits_len] at ih2
      refine ⟨by simp [commitStepListLen]; omega, fun st' hm => ?_⟩
      simp only [stepsL, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact ⟨by omega, h2, le_trans hpr hmul⟩
      · obtain ⟨a, b, c⟩ := ih2 st' hm
        exact ⟨a, b, le_trans c (Nat.mul_le_mul_right _ (by omega))⟩

private theorem friProofWf_of_pcsFriTailG (G : ByteOracleFn)
    {lb lf mla nq qpb pin maxW maxOpen : Nat}
    {s1 s2 qo : OpenedRound} {po : PreprocessedOpt} {fp : FriProof}
    {s1c s2c qc pc : DigestBytesList} {pis : OptIdxList} {lds distinctHs : NatList}
    {zeta z0 : ExtGl} {colRes openRes betaRes : SampleExtNOut}
    (hLbPos : 1 ≤ lb) (hNqLt : nq < 2 ^ 16) (hLdsLt : lds.toL.length < 2 ^ 16)
    (hc1 : u64ListLen fp.commitPowWitnesses = merkleCapListLen fp.commitPhaseCommits)
    (hc2 : batchOpeningListLen fp.inputOpenings =
      3 + (match po with | .noPreprocessed => 0 | .somePreprocessed _ => 1))
    (hc3 : commitStepListLen fp.commitPhaseOpenings = merkleCapListLen fp.commitPhaseCommits)
    (hc4 : extGlListLen fp.finalPoly = pow2NatExact lf)
    (hW1 : ∀ m ∈ s1.toL, ∀ r ∈ m.toL, extGlListLen r ≤ 2 ^ 18)
    (hW2 : ∀ m ∈ s2.toL, ∀ r ∈ m.toL, extGlListLen r ≤ 2 ^ 18)
    (hWq : ∀ m ∈ qo.toL, ∀ r ∈ m.toL, extGlListLen r ≤ 2 ^ 18)
    (hWp : ∀ rd, po = .somePreprocessed rd → ∀ m ∈ rd.toL, ∀ r ∈ m.toL, extGlListLen r ≤ 2 ^ 18)
    (wfPfri : Refine.ProofDes.FriProofWf countBound fp)
    (h23 : pcsFriTailG G s1 s2 qo po fp s1c s2c qc pc pis lds zeta lb lf mla nq qpb pin z0
      distinctHs maxW maxOpen colRes openRes betaRes ≠ 0) :
    Refine.ProofDes.FriProofWf (2 ^ 32) fp := by
  obtain ⟨wfCc, wfCw, wfIo, wfCpo, wfFp, wfQpw⟩ := wfPfri
  unfold pcsFriTailG at h23
  dsimp only at h23
  obtain ⟨-, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
  obtain ⟨ht2, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
  obtain ⟨ht3, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
  set logGmax := sumNatList (extractStepArities fp.commitPhaseOpenings) + (lb + lf)
  have hLgLt : logGmax < 33 := by omega
  have hHfit1 : heightsFit lds lb logGmax = 1 := by
    have h01 : ∀ ls lb lg, heightsFit ls lb lg = 0 ∨ heightsFit ls lb lg = 1 := by
      intro ls; induction ls with
      | nil => intro _ _; exact .inr rfl
      | cons _ rest ih =>
        intro lb lg; simp only [heightsFit]; split_ifs; exact ih lb lg; exact .inl rfl
    exact (h01 _ _ _).resolve_left (by simpa using ht3)
  cases hIoEq : fp.inputOpenings with
  | nil => simp [hIoEq] at h23
  | cons boS1 io1 =>
    cases io1 with
    | nil => simp [hIoEq] at h23
    | cons boS2 io2 =>
      cases io2 with
      | nil => simp [hIoEq] at h23
      | cons boQ io3 =>
        simp only [hIoEq] at h23
        obtain ⟨hm1, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
        obtain ⟨hm2, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
        obtain ⟨hm3, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
        obtain ⟨hpc, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
        obtain ⟨hql, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
        have hVcm1 := (WireBridgeG.CoreSpec.verifyCommitMultiG_zero_or_one G _ _ _ _ _ _).resolve_left
          h23
        obtain ⟨hStepsLe, hStepsAll⟩ := verifyCommitMultiG_bounds G _ _ _ _ _ _ hVcm1
        have hM1 := mmcsVerifyMultiG_proof_len G
          ((WireBridgeG.CoreSpec.mmcsVerifyMultiG_zero_or_one G _ _ _ _ _ _).resolve_left
            (by simpa using hm1))
        have hM2 := mmcsVerifyMultiG_proof_len G
          ((WireBridgeG.CoreSpec.mmcsVerifyMultiG_zero_or_one G _ _ _ _ _ _).resolve_left
            (by simpa using hm2))
        have hM3 := mmcsVerifyMultiG_proof_len G
          ((WireBridgeG.CoreSpec.mmcsVerifyMultiG_zero_or_one G _ _ _ _ _ _).resolve_left
            (by simpa using hm3))
        rw [WireBridgeG.CoreSpec.sampleQueryIndicesG_len] at hM1 hM2 hM3
        have hPCheck_none : po = .noPreprocessed → io3 = .nil := by
          intro hPop; cases io3 with | nil => rfl | cons _ _ => simp [hPop] at hpc
        have hPCheck_some : ∀ rd, po = .somePreprocessed rd →
            ∃ boP, io3 = .cons boP .nil ∧
              u64List3Len boP.openedValues = nq ∧
              digestBytesListLen boP.openingProof ≤ 33 * nq := by
          intro rd hPop
          cases io3 with
          | nil => simp [hPop] at hpc
          | cons boP io4 =>
            cases io4 with
            | cons _ _ => simp [hPop] at hpc
            | nil =>
              simp only [hPop] at hpc
              have hMp := mmcsVerifyMultiG_proof_len G
                ((WireBridgeG.CoreSpec.mmcsVerifyMultiG_zero_or_one G _ _ _ _ _ _).resolve_left
                  (by simpa using hpc))
              rw [dropIndexBits_len, WireBridgeG.CoreSpec.sampleQueryIndicesG_len] at hMp
              have hLpLe := heightsMax_heightsPrep_le lds lb logGmax pis hHfit1
              have hmul : heightsMax (heightsPrep lds lb pis) * nq ≤ 33 * nq :=
                Nat.mul_le_mul_right _ (by omega)
              exact ⟨boP, rfl, hMp.1, le_trans hMp.2 hmul⟩
        have hSibsLens : ∀ m ∈ (extractStepSibs fp.commitPhaseOpenings).toL,
            m.toL.length = bitListListLen (sampleQueryIndicesG G
              (pcsCheckWitnessG G (obsLogArities (byteListAppend betaRes.state.input
                (extRowOnto fp.finalPoly .nil)) fp.commitPhaseOpenings) fp.queryPowWitness qpb).state
              nq logGmax) := by
          intro m hm
          obtain ⟨st, hst, rfl⟩ := mem_extractStepSibs _ m hm
          rw [← extssL_toL, ← Refine.ProofDes.extGlListListLen_eq]
          exact (hStepsAll st hst).2.1
        obtain ⟨hQ1, hQ2, hQ3, hQp, hQsibs⟩ := queryLoop_u64_and_sibs _ _ _ _ _ _ _ _ _ _ _ _ _ _
          _ _ _ _ _ _ _ _ _ (2 ^ 18) _ _ hW1 hW2 hWq hWp hSibsLens (by simpa using hql)
        have mkBoWf : ∀ (bo : BatchMultiOpening), Refine.ProofDes.BatchOpeningWf countBound bo →
            u64List3Len bo.openedValues = nq →
            digestBytesListLen bo.openingProof ≤ 33 * nq →
            (∀ x ∈ u64sssL bo.openedValues, x.toL.length ≤ lds.toL.length ∧
              ∀ r ∈ x.toL, r.toL.length ≤ 2 ^ 18) →
            Refine.ProofDes.BatchOpeningWf (2 ^ 32) bo := by
          intro bo ⟨⟨_, hboV⟩, ⟨_, hboP⟩⟩ hlen3 hlenP hall
          refine ⟨⟨by rw [← Refine.ProofDes.u64List3Len_eq]; omega, fun x hx => ?_⟩,
            ⟨by rw [← Refine.ProofDes.digestBytesListLen_eq]; omega, hboP⟩⟩
          obtain ⟨hxL, hxR⟩ := hall x hx
          exact ⟨by omega, fun r hr => ⟨by have := hxR r hr; omega, ((hboV x hx).2 r hr).2⟩⟩
        have hNrLt : merkleCapListLen fp.commitPhaseCommits < 33 := by omega
        have hFpLen : (extsL fp.finalPoly).length < 2 ^ 32 := by
          rw [← Refine.ProofDes.extGlListLen_eq, hc4, CompressWrapSpec.pow2NatExact_eq]
          have hLfLe : lf ≤ 31 := by omega
          calc 2 ^ lf ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) hLfLe
            _ < 2 ^ 32 := by decide
        have hPoCases : po = .noPreprocessed ∨ ∃ rd, po = .somePreprocessed rd :=
          match po with
          | .noPreprocessed => .inl rfl
          | .somePreprocessed rd => .inr ⟨rd, rfl⟩
        have hIoLenLt : (openingsL fp.inputOpenings).length < 2 ^ 32 := by
          rw [← Refine.ProofDes.batchOpeningListLen_eq, hc2]
          rcases hPoCases with hPop | ⟨rd, hPop⟩ <;> simp [hPop]
        refine ⟨⟨by rw [← Refine.ProofDes.merkleCapListLen_eq]; exact lt_trans hNrLt (by decide),
            wfCc.2⟩,
          ⟨by rw [← Refine.ProofDes.u64ListLen_eq]; omega, wfCw.2⟩,
          ⟨hIoLenLt, ?_⟩,
          ⟨by rw [← Refine.ProofDes.commitStepListLen_eq]; omega, ?_⟩,
          ⟨hFpLen, wfFp.2⟩, wfQpw⟩
        · intro bo hbo
          have hboWf := wfIo.2 bo hbo
          rw [hIoEq] at hbo
          simp only [openingsL, List.mem_cons] at hbo
          rcases hbo with rfl | rfl | rfl | hbo3
          · exact mkBoWf bo hboWf hM1.1
              (le_trans hM1.2 (Nat.mul_le_mul_right _ (Nat.le_of_lt hLgLt))) hQ1
          · exact mkBoWf bo hboWf hM2.1
              (le_trans hM2.2 (Nat.mul_le_mul_right _ (Nat.le_of_lt hLgLt))) hQ2
          · exact mkBoWf bo hboWf hM3.1
              (le_trans hM3.2 (Nat.mul_le_mul_right _ (Nat.le_of_lt hLgLt))) hQ3
          · rcases hPoCases with hPop | ⟨rd, hPop⟩
            · rw [hPCheck_none hPop] at hbo3; simp [openingsL] at hbo3
            · obtain ⟨boP, hio3, hlen3, hlenP⟩ := hPCheck_some rd hPop
              rw [hio3] at hbo3
              simp only [openingsL, List.mem_cons, List.not_mem_nil, or_false] at hbo3
              subst hbo3
              have hQp' := hQp rd hPop
              simp only [hPop, hio3] at hQp'
              exact mkBoWf bo hboWf hlen3 hlenP hQp'
        · intro st hst
          obtain ⟨hstAr, hstSib, hstPr⟩ := wfCpo.2 st hst
          obtain ⟨hArLe, hSibLen, hPrLe⟩ := hStepsAll st hst
          rw [WireBridgeG.CoreSpec.sampleQueryIndicesG_len] at hSibLen hPrLe
          refine ⟨hstAr, ⟨by rw [← Refine.ProofDes.extGlListListLen_eq]; omega, fun sib hsib => ?_⟩,
            ⟨by rw [← Refine.ProofDes.digestBytesListLen_eq]
                have := Nat.mul_le_mul_right nq (show logGmax ≤ 33 by omega)
                omega, hstPr.2⟩⟩
          have hsw := hstSib.2 sib hsib
          have hmem := extractStepSibs_mem fp.commitPhaseOpenings st hst
          have hle7 := hQsibs st.siblingValues hmem sib (by rw [← extssL_toL]; exact hsib)
          exact ⟨by rw [← Refine.ProofDes.extGlListLen_eq]; omega, hsw.2⟩

private theorem friProofWf_of_pcsFriVerifyGF (G : ByteOracleFn)
    {fuel lb lf mla nq cpb qpb pin : Nat}
    {inp : ByteList} {s1 s2 qo : OpenedRound} {po : PreprocessedOpt} {fp : FriProof}
    {s1c s2c qc pc : DigestBytesList} {pis : OptIdxList} {lds : NatList} {zeta z0 : ExtGl}
    (hLbPos : 1 ≤ lb) (hNqLt : nq < 2 ^ 16) (hLdsLt : lds.toL.length < 2 ^ 16)
    (hW1 : ∀ m ∈ s1.toL, ∀ r ∈ m.toL, extGlListLen r ≤ 2 ^ 18)
    (hW2 : ∀ m ∈ s2.toL, ∀ r ∈ m.toL, extGlListLen r ≤ 2 ^ 18)
    (hWq : ∀ m ∈ qo.toL, ∀ r ∈ m.toL, extGlListLen r ≤ 2 ^ 18)
    (hWp : ∀ rd, po = .somePreprocessed rd → ∀ m ∈ rd.toL, ∀ r ∈ m.toL, extGlListLen r ≤ 2 ^ 18)
    (wfPfri : Refine.ProofDes.FriProofWf countBound fp)
    (h23 : pcsFriVerifyGF G fuel inp s1 s2 qo po fp s1c s2c qc pc pis lds zeta lb lf mla nq
      cpb qpb pin z0 ≠ 0) :
    Refine.ProofDes.FriProofWf (2 ^ 32) fp := by
  unfold pcsFriVerifyGF at h23
  dsimp only at h23
  obtain ⟨hc1, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
  obtain ⟨hc2, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
  obtain ⟨hc3, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
  obtain ⟨hc4, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
  obtain ⟨-, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
  obtain ⟨-, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
  obtain ⟨-, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
  obtain ⟨-, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
  simp only [bne_iff_ne, not_not] at hc1 hc2 hc3 hc4
  exact friProofWf_of_pcsFriTailG G hLbPos hNqLt hLdsLt hc1 hc2 hc3 hc4 hW1 hW2 hWq hWp wfPfri h23

private theorem shardBoundsLeafGF_closed (G : ByteOracleFn) (fuel : Nat) {S : SysKey}
    {hd : ShardHeader} {shard : Nat} {q : ShardProof} {inp : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hS : SysOk S) (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hPinsSmall : S.params.pinning = 1 → pins.toL.length < 2 ^ 16 ∧
      ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17)
    (wfH : Refine.ProofDes.ShardHeaderWf countBound hd)
    (wfQ : Refine.ProofDes.ShardProofWf countBound q)
    (hacc : (verifyShardWithFloorGF G fuel 1 S hd shard q inp lch fch z0 pins).ok ≠ 0) :
    Refine.ProofDes.U8ListWf (2 ^ 32) hd.active ∧
      Refine.ProofDes.U8ListWf (2 ^ 32) hd.logDegrees ∧
      Refine.ProofDes.ShardProofWf (2 ^ 32) q := by
  unfold verifyShardWithFloorGF at hacc
  dsimp only at hacc
  by_cases h1 : (S.params.capHeight != 0) = true
  · simp only [h1, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h2 : (S.params.maxLogArity == 0 || decide (S.params.maxLogArity > 3)) = true
  · simp only [h2, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h3 : (decide (S.params.logBlowup < 1) || decide (S.params.numQueries < 1) ||
      decide (S.params.commitPowBits > 32) || decide (S.params.queryPowBits > 32)) = true
  · simp only [h3, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h4 : ((1 : Nat) != 0 && checkSecurityFloor S.params == 0) = true
  · simp only [h4, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at hacc
  set numCircuits := extGlListLen q.intermediateAccs
  by_cases h5 : (numCircuits == 0) = true
  · simp only [h5, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h5, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h6 : (openedRoundLen q.stage1Opened != numCircuits) = true
  · simp only [h6, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h6, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h7 : (openedRoundLen q.stage2Opened != numCircuits) = true
  · simp only [h7, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h7, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h8 : (openedRoundLen q.quotientOpened != numCircuits) = true
  · simp only [h8, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h8, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h9 : (assertBits q.active == 0) = true
  · simp only [h9, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h9, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h10 : (natListLen q.active != sysCircuitListLen S.circuits) = true
  · simp only [h10, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h10, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h11 : ((selectActiveCircuits S.circuits q.active).ok == 0 ||
      (selectActivePrep S.prepIndices q.active).ok == 0) = true
  · simp only [h11, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h11, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h12 : (sysCircuitListLen (selectActiveCircuits S.circuits q.active).circuits !=
      numCircuits) = true
  · simp only [h12, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h12, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h13 : (assertSameNatList hd.active q.active == 0) = true
  · simp only [h13, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h13, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h14 : (assertSameCap hd.stage1 q.commitments.stage1 == 0) = true
  · simp only [h14, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h14, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h15 : (assertSameNatList hd.logDegrees q.logDegrees == 0) = true
  · simp only [h15, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h15, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h16 : (assertLogDegreesOk q.logDegrees == 0) = true
  · simp only [h16, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h16, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h17 : (countOnes q.active != natListLen q.logDegrees) = true
  · simp only [h17, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h17, Bool.false_eq_true, ↓reduceIte] at hacc
  obtain ⟨-, hacc⟩ := ne_zero_of_ite_zero (f := VerifyShardOut.ok) hacc rfl
  set fs := shardFiatShamirGF G fuel inp shard q.commitments.stage2 q.commitments.quotient
    q.intermediateAccs
  by_cases h19 : (fs.ok == 0 || extIsZero fs.zeta == 1) = true
  · simp only [h19, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h19, Bool.false_eq_true, ↓reduceIte] at hacc
  set acc0Res := claimsAcc extZero hd.claims lch fch
  by_cases h20 : (acc0Res.ok == 0) = true
  · simp only [h20, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h20, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h21 : (oodLoop (selectActiveCircuits S.circuits q.active).circuits
      (selectActivePrep S.prepIndices q.active).prepIndices q.logDegrees q.intermediateAccs
      q.stage1Opened q.stage2Opened q.preprocessedOpened q.quotientOpened
      acc0Res.lastAcc lch fch fs.alpha fs.zeta == 0) = true
  · simp only [h21, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h21, Bool.false_eq_true, ↓reduceIte] at hacc
  set po := pinnedOpenings S.params.pinning z0 q.logDegrees S.params.logBlowup
    (selectActiveCircuits S.circuits q.active).circuits
    (selectActivePrep S.prepIndices q.active).prepIndices pins q.stage1Opened q.preprocessedOpened
  by_cases h22 : (po.ok == 0) = true
  · simp only [h22, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h22, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h23 : (pcsFriVerifyGF G fuel fs.postZetaInput po.stage1 q.stage2Opened
      q.quotientOpened po.prepOpt q.openingProof
      q.commitments.stage1 q.commitments.stage2 q.commitments.quotient
      (optCommitCap S.prepCommit) (selectActivePrep S.prepIndices q.active).prepIndices q.logDegrees
      fs.zeta S.params.logBlowup S.params.logFinalPolyLen S.params.maxLogArity S.params.numQueries
      S.params.commitPowBits S.params.queryPowBits S.params.pinning z0 == 0) = true
  · simp only [h23, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, not_or, not_not] at h3 h9 h10 h11 h12 h13 h15 h17 h21 h22 h23
  have hCircLt : S.circuits.toL.length < 2 ^ 16 := by
    rw [← circuitsL_toL]; exact hS.2.2.2.2.2.2.2.2.1
  have hCircLen : sysCircuitListLen S.circuits = S.circuits.toL.length := by
    generalize S.circuits = cs
    induction cs with
    | nil => rfl
    | cons _ rest ih => simp [sysCircuitListLen, SysCircuitList.toL, ih]; omega
  have hActLen : q.active.toL.length = S.circuits.toL.length := by
    rw [← Refine.ProofDes.natListLen_eq, h10, hCircLen]
  have hBits1 : assertBits q.active = 1 := by
    have h01 : ∀ xs : NatList, assertBits xs = 0 ∨ assertBits xs = 1 := by
      intro xs; induction xs with
      | nil => exact .inr rfl
      | cons _ rest ih => simp only [assertBits]; split_ifs; exact ih; exact .inl rfl
    exact (h01 _).resolve_left h9
  have hCoLe : countOnes q.active ≤ natListLen q.active := countOnes_le q.active hBits1
  have hLdsLen : q.logDegrees.toL.length ≤ S.circuits.toL.length := by
    rw [← Refine.ProofDes.natListLen_eq, ← h17]; rw [Refine.ProofDes.natListLen_eq] at hCoLe; omega
  have hHdActLen : hd.active.toL.length = q.active.toL.length := by
    have h01 : ∀ a b, assertSameNatList a b = 0 ∨ assertSameNatList a b = 1 := by
      intro a; induction a with
      | nil => intro b; cases b <;> simp [assertSameNatList]
      | cons _ ra ih =>
        intro b; cases b with
        | nil => exact .inl rfl
        | cons _ rb => simp only [assertSameNatList]; split_ifs; exact ih rb; exact .inl rfl
    exact assertSameNatList_len hd.active q.active ((h01 _ _).resolve_left h13)
  have hHdLdsLen : hd.logDegrees.toL.length = q.logDegrees.toL.length := by
    have h01 : ∀ a b, assertSameNatList a b = 0 ∨ assertSameNatList a b = 1 := by
      intro a; induction a with
      | nil => intro b; cases b <;> simp [assertSameNatList]
      | cons _ ra ih =>
        intro b; cases b with
        | nil => exact .inl rfl
        | cons _ rb => simp only [assertSameNatList]; split_ifs; exact ih rb; exact .inl rfl
    exact assertSameNatList_len hd.logDegrees q.logDegrees ((h01 _ _).resolve_left h15)
  have hAcOk : (selectActiveCircuits S.circuits q.active).ok = 1 := by
    have h01 : ∀ C A, (selectActiveCircuits C A).ok = 0 ∨ (selectActiveCircuits C A).ok = 1 := by
      intro C; induction C with
      | nil => intro A; cases A <;> simp [selectActiveCircuits]
      | cons _ cr ih =>
        intro A; cases A with
        | nil => exact .inl rfl
        | cons _ ar => simp only [selectActiveCircuits]; split_ifs; exact .inl rfl; exact ih ar; exact ih ar
    exact (h01 _ _).resolve_left h11.1
  obtain ⟨hAcLe, hAcMem⟩ := selectActiveCircuits_mem S.circuits q.active hAcOk
  have hAcWidths : ∀ c ∈ (selectActiveCircuits S.circuits q.active).circuits.toL,
      c.mainWidth < 2 ^ 16 ∧ c.prepWidth < 2 ^ 16 ∧ c.stage2Width < 2 ^ 18 := by
    intro c hc
    have hcm := hAcMem c hc
    have hw := hS.widths c (by rw [circuitsL_toL]; exact hcm)
    exact ⟨hw.1, hw.2, hS2w c hcm⟩
  have hOod1 := (oodLoop_ok01 _ _ _ _ _ _ _ _ _ _ _ _ _).resolve_left h21
  obtain ⟨hB1, hB2, hBq, hBp⟩ := oodLoop_round_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ hAcWidths hOod1
  have hAccsLen : (extsL q.intermediateAccs).length ≤ S.circuits.toL.length := by
    dsimp only [numCircuits] at h12
    rw [← Refine.ProofDes.extGlListLen_eq, ← h12]
    have hL : sysCircuitListLen (selectActiveCircuits S.circuits q.active).circuits =
        (selectActiveCircuits S.circuits q.active).circuits.toL.length := by
      generalize (selectActiveCircuits S.circuits q.active).circuits = cs
      induction cs with
      | nil => rfl
      | cons _ r ih => simp [sysCircuitListLen, SysCircuitList.toL, ih]; omega
    omega
  obtain ⟨wfPact, wfPcom, wfPacc, wfPlds, wfPfri, wfPq, wfPpo, wfPs1, wfPs2⟩ := wfQ
  have hPoBounds := pinnedOpenings_bounds hB1 hBp hPinsSmall h22
  have hFriWf := friProofWf_of_pcsFriVerifyGF G (by omega) hS.2.2.2.2.1 (by omega)
    hPoBounds.1
    (fun m hm r hr => by have := (hB2.2 m hm).2 r hr; omega)
    (fun m hm r hr => by have := (hBq.2 m hm).2 r hr; omega)
    hPoBounds.2 wfPfri h23
  refine ⟨⟨by omega, wfH.1.2⟩, ⟨by omega, wfH.2.2.1.2⟩,
    ⟨⟨by omega, wfPact.2⟩, wfPcom, ⟨by omega, wfPacc.2⟩,
      ⟨by omega, wfPlds.2⟩, hFriWf,
      roundWf_of_bounded hBq (by omega) (by omega) (by omega) wfPq,
      ?_,
      roundWf_of_bounded hB1 (by omega) (by omega) (by omega) wfPs1,
      roundWf_of_bounded hB2 (by omega) (by omega) (by omega) wfPs2⟩⟩
  cases hPpo : q.preprocessedOpened with
  | noPreprocessed => trivial
  | somePreprocessed rd =>
    rw [hPpo] at wfPpo
    exact roundWf_of_bounded (hBp rd hPpo) (by omega) (by omega) (by omega) wfPpo

private theorem verifyBatchGF_accept {G : ByteOracleFn} {fuel : Nat} {S : SysKey} {B : BatchProof}
    (h : (verifyBatchWithFloorGF G fuel 1 S B).ok = 1) :
    shardHeaderListLen B.headers ≤ 65536 ∧
      shardProofListLen B.proofs = shardHeaderListLen B.headers ∧
      assertClosurePairs B.messages u64Zero u64Zero 0 ≠ 0 ∧
      (batchChallengesGF G fuel S B.headers B.messages B.pinned).ok ≠ 0 ∧
      (verifyShardsWithFloorGF G fuel 1 S B.headers B.proofs B.pinned 0
        (batchChallengesGF G fuel S B.headers B.messages B.pinned).input
        (batchChallengesGF G fuel S B.headers B.messages B.pinned).lch
        (batchChallengesGF G fuel S B.headers B.messages B.pinned).fch
        (batchChallengesGF G fuel S B.headers B.messages B.pinned).z0
        (messagesAcc extZero B.messages
          (batchChallengesGF G fuel S B.headers B.messages B.pinned).lch
          (batchChallengesGF G fuel S B.headers B.messages B.pinned).fch).lastAcc).ok ≠ 0 := by
  unfold verifyBatchWithFloorGF at h
  dsimp +zetaHave only at h
  obtain ⟨h1, h⟩ := ite_batch_ok_bb h
  obtain ⟨h2, h⟩ := ite_batch_ok_bb h
  obtain ⟨_, h⟩ := ite_batch_ok_bb h
  obtain ⟨_, h⟩ := ite_batch_ok_bb h
  obtain ⟨_, h⟩ := ite_batch_ok_bb h
  obtain ⟨_, h⟩ := ite_batch_ok_bb h
  obtain ⟨h7, h⟩ := ite_batch_ok_bb h
  obtain ⟨_, h⟩ := ite_batch_ok_bb h
  obtain ⟨_, h⟩ := ite_batch_ok_bb h
  obtain ⟨_, h⟩ := ite_batch_ok_bb h
  obtain ⟨h10, h⟩ := ite_batch_ok_bb h
  obtain ⟨_, h⟩ := ite_batch_ok_bb h
  obtain ⟨h12, _⟩ := ite_batch_ok_bb h
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not,
    bne_eq_false_iff_eq] at h1 h2 h7 h10 h12
  exact ⟨by omega, h2, h7, h10, h12.1⟩

private theorem verifyShardsGF_accept {G : ByteOracleFn} {fuel : Nat} {S : SysKey}
    {inp : ByteList} {lch fch z0 : ExtGl} :
    ∀ (H : ShardHeaderList) (P : ShardProofList) (N : OpenedRound) (shard : Nat) (acc : ExtGl),
      (verifyShardsWithFloorGF G fuel 1 S H P N shard inp lch fch z0 acc).ok ≠ 0 →
      List.Forall₂ (fun hd q => ∃ sh pins,
        (pins = .nil ∨ pins ∈ N.toL) ∧
        (verifyShardWithFloorGF G fuel 1 S hd sh q inp lch fch z0 pins).ok ≠ 0)
        (headersL H) (proofsL P)
  | .nil, .nil, _, _, _, _ => by simp [headersL, proofsL]
  | .nil, .cons _ _, _, _, _, h => by simp [verifyShardsWithFloorGF] at h
  | .cons _ _, .nil, _, _, _, h => by simp [verifyShardsWithFloorGF] at h
  | .cons hd hr, .cons q pr, N, shard, acc, h => by
    simp only [verifyShardsWithFloorGF] at h
    split at h
    · simp at h
    · rename_i hne
      have hnp : nextPins N = .nil ∨ nextPins N ∈ N.toL := by
        cases N with
        | nil => exact .inl rfl
        | cons _ _ => exact .inr (by simp [nextPins, OpenedRound.toL])
      have hrest := verifyShardsGF_accept hr pr (restPins N) (shard + 1) _ h
      have hmono : ∀ hd' q',
          (∃ sh pins, (pins = .nil ∨ pins ∈ (restPins N).toL) ∧
            (verifyShardWithFloorGF G fuel 1 S hd' sh q' inp lch fch z0 pins).ok ≠ 0) →
          (∃ sh pins, (pins = .nil ∨ pins ∈ N.toL) ∧
            (verifyShardWithFloorGF G fuel 1 S hd' sh q' inp lch fch z0 pins).ok ≠ 0) := by
        rintro hd' q' ⟨sh, pins, hpm, hok⟩
        refine ⟨sh, pins, ?_, hok⟩
        rcases hpm with rfl | hm
        · exact .inl rfl
        · cases N with
          | nil => simp [restPins, OpenedRound.toL] at hm
          | cons _ _ =>
            simp only [restPins] at hm
            exact .inr (by simp [OpenedRound.toL, hm])
      exact .cons ⟨shard, nextPins N, hnp, by simpa using hne⟩ (hrest.imp hmono)

private theorem forall₂_left' {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {x}, x ∈ xs → ∃ y ∈ ys, R x y
  | [], [], _, _, hx => nomatch hx
  | _ :: _, _ :: _, .cons hr ht, _, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨y, hy, hxy⟩ := forall₂_left' ht hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

private theorem forall₂_right' {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {y}, y ∈ ys → ∃ x ∈ xs, R x y
  | [], [], _, _, hy => nomatch hy
  | _ :: _, _ :: _, .cons hr ht, _, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨x, hx, hxy⟩ := forall₂_right' ht hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

private theorem length_le_flatMap' {α β : Type} {f : α → List β} :
    ∀ {xs : List α} {x : α}, x ∈ xs → (f x).length ≤ (xs.flatMap f).length
  | [], _, hx => nomatch hx
  | a :: xs, x, hx => by
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := length_le_flatMap' (f := f) hx; omega

private theorem shardPinsOk_bit' : ∀ (C : SysCircuitList) (I : OptIdxList) (A : NatList)
    (P : ExtGlListList), shardPinsOk C I A P = 0 ∨ shardPinsOk C I A P = 1
  | .nil, _, _, .nil => .inr rfl
  | .nil, _, _, .cons _ _ => .inl rfl
  | .cons _ cr, .cons _ or_, .cons a ar, P => by
    unfold shardPinsOk
    by_cases ha : (a == 0) = true
    · simp only [ha, ↓reduceIte]; exact shardPinsOk_bit' cr or_ ar P
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      cases P with
      | nil => exact .inl rfl
      | cons _ pr =>
        dsimp only
        split_ifs
        · exact .inl rfl
        · exact shardPinsOk_bit' cr or_ ar pr
  | .cons _ _, .nil, _, _ => .inl rfl
  | .cons _ _, .cons _ _, .nil, _ => .inl rfl

private theorem pinsOk_bit' (C : SysCircuitList) (I : OptIdxList) :
    ∀ (H : ShardHeaderList) (N : OpenedRound),
      pinsOk C I H N = 0 ∨ pinsOk C I H N = 1
  | .nil, .nil => .inr rfl
  | .nil, .cons _ _ => .inl rfl
  | .cons _ _, .nil => .inl rfl
  | .cons hd hr, .cons pins nr => by
    simp only [pinsOk]
    split_ifs
    · exact .inl rfl
    · exact pinsOk_bit' C I hr nr

private theorem shardPinsOk_accept' : ∀ (C : SysCircuitList) (I : OptIdxList) (A : NatList)
    (P : ExtGlListList), shardPinsOk C I A P = 1 →
    P.toL.length ≤ C.toL.length ∧
      ∀ row ∈ P.toL, ∃ c ∈ C.toL, ∃ o : OptIdx, extGlListLen row = pinnedWidth c o
  | .nil, _, _, .nil, _ => ⟨Nat.le_refl 0, fun _ h => by simp [ExtGlListList.toL] at h⟩
  | .nil, _, _, .cons _ _, h => by simp [shardPinsOk] at h
  | .cons _ _, .nil, _, _, h => by simp [shardPinsOk] at h
  | .cons _ _, .cons _ _, .nil, _, h => by simp [shardPinsOk] at h
  | .cons c cr, .cons o or_, .cons a ar, P, h => by
    simp only [shardPinsOk] at h
    by_cases ha : (a == 0) = true
    · simp only [ha, ↓reduceIte] at h
      obtain ⟨hl, hr⟩ := shardPinsOk_accept' cr or_ ar P h
      exact ⟨by simp [SysCircuitList.toL]; omega, fun row hrow => by
        obtain ⟨c', hc', o', he⟩ := hr row hrow
        exact ⟨c', by simp [SysCircuitList.toL, hc'], o', he⟩⟩
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
      cases P with
      | nil => cases h
      | cons row pr =>
        dsimp only at h
        split_ifs at h with hw
        obtain ⟨hl, hr⟩ := shardPinsOk_accept' cr or_ ar pr h
        simp only [bne_iff_ne, not_not] at hw
        refine ⟨by simp [ExtGlListList.toL, SysCircuitList.toL]; omega, fun r' hr' => ?_⟩
        simp only [ExtGlListList.toL, List.mem_cons] at hr'
        rcases hr' with rfl | hr'
        · exact ⟨c, by simp [SysCircuitList.toL], o, hw⟩
        · obtain ⟨c', hc', o', he⟩ := hr r' hr'
          exact ⟨c', by simp [SysCircuitList.toL, hc'], o', he⟩

private theorem pinsOk_accept' (C : SysCircuitList) (I : OptIdxList) :
    ∀ (H : ShardHeaderList) (N : OpenedRound), pinsOk C I H N = 1 →
      N.toL.length = H.toL.length ∧
      ∀ ess ∈ N.toL, ∃ hd ∈ H.toL, shardPinsOk C I hd.active ess = 1
  | .nil, .nil, _ => ⟨rfl, fun _ h => by simp [OpenedRound.toL] at h⟩
  | .nil, .cons _ _, h => by simp [pinsOk] at h
  | .cons _ _, .nil, h => by simp [pinsOk] at h
  | .cons hd hr, .cons ess nr, h => by
    simp only [pinsOk] at h
    split_ifs at h with hs
    have hs1 : shardPinsOk C I hd.active ess = 1 :=
      (shardPinsOk_bit' C I hd.active ess).resolve_left (by simpa using hs)
    obtain ⟨hl, hall⟩ := pinsOk_accept' C I hr nr h
    refine ⟨by simp [OpenedRound.toL, ShardHeaderList.toL, hl], fun x hx => ?_⟩
    simp only [OpenedRound.toL, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨hd, by simp [ShardHeaderList.toL], hs1⟩
    · obtain ⟨hd', hh', hsp⟩ := hall x hx
      exact ⟨hd', by simp [ShardHeaderList.toL, hh'], hsp⟩

private theorem extGlListLen_eq' (es : ExtGlList) : extGlListLen es = es.toL.length := by
  induction es with
  | nil => rfl
  | cons _ r ih => simp [extGlListLen, ExtGlList.toL, ih]; omega

private theorem roundL_toL (N : OpenedRound) : roundL N = N.toL := by
  induction N with
  | nil => rfl
  | cons _ r ih => simp [roundL, OpenedRound.toL, ih]

private theorem extsL_toL (es : ExtGlList) : extsL es = es.toL := by
  induction es with
  | nil => rfl
  | cons _ r ih => simp [extsL, ExtGlList.toL, ih]

private theorem shardHeaderListLen_eq' (H : ShardHeaderList) :
    (headersL H).length = H.toL.length := by
  induction H with
  | nil => rfl
  | cons _ r ih => simp [headersL, ShardHeaderList.toL, ih]

/-- Every batch accepted by `verifyBatchWithFloorGF G fuel 1` satisfies
`Refine.ProofDes.BatchProofWf (2 ^ 32)`. -/
theorem batchProofWf_of_acceptGF {G : ByteOracleFn} {fuel : Nat} {S : SysKey} {B : BatchProof}
    (hacc : (verifyBatchWithFloorGF G fuel 1 S B).ok = 1) (hS : SysOk S)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hcl : ClaimsShort (batchClaims B.headers))
    (wf : Refine.ProofDes.BatchProofOk S.params.pinning B) :
    Refine.ProofDes.BatchProofWf (2 ^ 32) S.params.pinning B := by
  obtain ⟨hn, hpl, hpr, hch, hsh⟩ := verifyBatchGF_accept hacc
  obtain ⟨wfH, wfM, wfP, wfN⟩ := wf
  have fa := verifyShardsGF_accept _ _ _ _ _ hsh
  rw [shardHeaderListLen_eq] at hn
  rw [shardProofListLen_eq, shardHeaderListLen_eq] at hpl
  obtain ⟨hml, hargs⟩ := closurePairsBoundsLeaf_closed hpr
  have hPinsAll : S.params.pinning = 1 →
      ∀ pins ∈ B.pinned.toL,
        pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17 := by
    intro hp1
    have hpo : pinsOk S.circuits S.prepIndices B.headers B.pinned = 1 := by
      rcases pinsOk_bit' S.circuits S.prepIndices B.headers B.pinned with e | e
      · exfalso; apply hch; simp [batchChallengesGF, hp1, e]
      · exact e
    exact (pinsInputOk_of_pinsOk hS hn hpo).2
  have hPinsOf : ∀ {pins}, (pins = .nil ∨ pins ∈ B.pinned.toL) →
      S.params.pinning = 1 →
      pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17 := by
    intro pins hpm hp1
    rcases hpm with rfl | hm
    · exact ⟨by simp [ExtGlListList.toL], fun _ h => by simp [ExtGlListList.toL] at h⟩
    · exact hPinsAll hp1 pins hm
  refine ⟨⟨by omega, fun hd hm => ?_⟩, ⟨by omega, fun m hm => ?_⟩, ⟨by omega, fun q hm => ?_⟩, ?_⟩
  · obtain ⟨q, hq, sh, pins, hpm, hok⟩ := forall₂_left' fa hm
    obtain ⟨a1, a2, -⟩ :=
      shardBoundsLeafGF_closed G fuel hS hS2w (hPinsOf hpm) (wfH.2 hd hm) (wfP.2 q hq) hok
    obtain ⟨-, hcap, -, hcw, hlt⟩ := wfH.2 hd hm
    have hsub : ∀ xs ∈ hd.claims.toL, xs ∈ (batchClaims B.headers).toL := by
      intro xs hx; rw [batchClaims_toL]; exact List.mem_flatMap.mpr ⟨hd, hm, hx⟩
    have hlen : hd.claims.toL.length < 2 ^ 32 := by
      have := length_le_flatMap' (f := fun hd : ShardHeader => hd.claims.toL) hm
      rw [← batchClaims_toL] at this; have := hcl.1; omega
    exact ⟨a1, hcap, a2, ⟨hlen, fun xs hx => ⟨hcl.2 xs (hsub xs hx), (hcw.2 xs hx).2⟩⟩, hlt⟩
  · obtain ⟨⟨-, hu⟩, hlt, hok, hgl⟩ := wfM.2 m hm
    exact ⟨⟨by rw [hargs m hm]; omega, hu⟩, hlt, hok, hgl⟩
  · obtain ⟨hd, hd_mem, sh, pins, hpm, hok⟩ := forall₂_right' fa hm
    exact (shardBoundsLeafGF_closed G fuel hS hS2w (hPinsOf hpm) (wfH.2 hd hd_mem) (wfP.2 q hm)
      hok).2.2
  · rcases wfN with ⟨h0, hN⟩ | ⟨h1, hNw⟩
    · exact .inl ⟨h0, hN⟩
    · refine .inr ⟨h1, ?_⟩
      have hpo : pinsOk S.circuits S.prepIndices B.headers B.pinned = 1 := by
        rcases pinsOk_bit' S.circuits S.prepIndices B.headers B.pinned with e | e
        · exfalso; apply hch; simp [batchChallengesGF, h1, e]
        · exact e
      obtain ⟨hl, hall⟩ := pinsOk_accept' _ _ _ _ hpo
      rw [← shardHeaderListLen_eq', ← roundL_toL] at hl
      refine ⟨by omega, fun ess hm => ?_⟩
      obtain ⟨hd, -, hsp⟩ := hall ess (by rwa [← roundL_toL])
      obtain ⟨hrows, hrow⟩ := shardPinsOk_accept' _ _ _ _ hsp
      have hc := hS.2.2.2.2.2.2.2.2.1
      rw [circuitsL_toL] at hc
      rw [← extssL_toL] at hrows
      refine ⟨by omega, fun es he => ⟨?_, ((hNw.2 ess hm).2 es he).2⟩⟩
      obtain ⟨c, hcm, o, e⟩ := hrow es (by rwa [← extssL_toL])
      have hw := hS.widths c (by rw [circuitsL_toL]; exact hcm)
      rw [extsL_toL, ← extGlListLen_eq', e]; unfold pinnedWidth; split <;> omega

/-- From an accepted batch under `verifyBatchWithFloorGF G fuel 1`, produce a canonical proof
`ByteArray` accepted by `verifyBatchBytesCoreGF G fuel 1`. -/
theorem verifyBatchBytesCoreGF_of_accept {G : ByteOracleFn} {fuel : Nat} {kb cb : ByteList}
    {B : BatchProof}
    (hSys : (readSystem kb).ok = 1) (hCl : (readClaims cb).ok = 1)
    (hBok : Refine.ProofDes.BatchProofOk (readSystem kb).val.params.pinning B)
    (hAcc : (verifyBatchWithFloorGF G fuel 1 (readSystem kb).val B).ok = 1)
    (hSame : assertSameClaims (verifyBatchWithFloorGF G fuel 1 (readSystem kb).val B).claims
      (readClaims cb).val = 1)
    (hShort : ClaimsShort (readClaims cb).val) :
    ∃ pb : ByteArray,
      readBatchProof (readSystem kb).val.params.pinning (WireBridge.ofBytes pb.data.toList) =
        { ok := 1, val := B, rest := .nil } ∧
      verifyBatchBytesCoreGF G fuel 1 kb cb (WireBridge.ofBytes pb.data.toList) = 1 := by
  obtain ⟨hSok, -, hS2w, -, -⟩ := readSystem_extra_ok hSys
  have hBclaims := verifyBatchWithFloorGF_claims_eq hAcc
  rw [hBclaims] at hSame
  have hBshort : ClaimsShort (batchClaims B.headers) := by
    have hfa := assertSameClaims_lengths _ _ hSame
    refine ⟨by rw [hfa.length_eq]; exact hShort.1, fun c hc => ?_⟩
    obtain ⟨c', hc', heq⟩ := forall₂_left' hfa hc
    rw [heq]; exact hShort.2 c' hc'
  have wf32 := batchProofWf_of_acceptGF hAcc hSok hS2w hBshort hBok
  have hrt := Refine.ProofDes.readBatchProof_encode (le_refl (2 ^ 32)) wf32
  have hvb := validBytes_encodeBatchProof wf32
  let pb : ByteArray :=
    ⟨(CompressWrapSpec.byteListToUInt8List (encodeBatchProof (readSystem kb).val.params.pinning B)).toArray⟩
  have hpb : WireBridge.ofBytes pb.data.toList =
      encodeBatchProof (readSystem kb).val.params.pinning B := by
    simpa [pb] using ofBytes_byteListToUInt8List hvb
  refine ⟨pb, by rw [hpb]; exact hrt, ?_⟩
  unfold verifyBatchBytesCoreGF
  simp only [hSys, hCl, hpb, hrt, hAcc, hBclaims, hSame, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte]

/-! ### Infix helpers -/

private theorem infix_left_self {α : Type} (a b : List α) : a <:+: a ++ b :=
  (List.prefix_append a b).isInfix

private theorem infix_right_self {α : Type} (a b : List α) : b <:+: a ++ b :=
  (List.suffix_append a b).isInfix

private theorem infix_assoc_l {α : Type} {a b c d : List α} (h : a <:+: b ++ (c ++ d)) :
    a <:+: (b ++ c) ++ d := by
  simpa [List.append_assoc] using h

private theorem infix_of_append_right {α : Type} {a b c : List α} (h : a <:+: c) :
    a <:+: b ++ c :=
  h.trans (List.suffix_append b c).isInfix

/-- Prove `a <:+: b` for nested `++` expressions with `a` a leaf subterm of `b` in linear time. -/
local macro "solve_log_infix" : tactic =>
  `(tactic| (
    repeat (first
      | exact List.infix_rfl
      | exact infix_left_self _ _
      | exact infix_right_self _ _
      | refine infix_assoc_l ?_
      | refine infix_of_append_right ?_)
    done))

/-! ## Section 2: Static Closure, Drop-to-`ObsFn`, and `ObsFnG` World Transfer -/

/-- Every call recorded by an `ObsFnG` derivation lies in a closed set `S` when the root
function's prepared body has only call sites in `S`. -/
theorem obsG_calls_mem_of_body {α : Type} {world : World F} {S : String → Prop}
    {isOracle : String → Bool} {O : OracleSpec F α}
    (hS : Closed world S) {name : String} {args : List (SourceValue F)}
    {before after : Heap F} {result : SourceValue F} {calls : List (Call F)} {log : List α}
    (observed : ObsFnG world isOracle O name args before result after calls log)
    (hn : ∀ types locals expr, world.prepare name args = .ok (types, locals, expr) →
      AllIn S (sourceCalls types expr)) :
    ∀ c ∈ calls, S c.name := by
  revert hn
  induction observed using ObsFnG.rec
    (motive_1 := fun types _ e _ _ _ cs _ _ =>
      AllIn S (sourceCalls types e) → ∀ c ∈ cs, S c.name)
    (motive_2 := fun types _ es _ _ _ cs _ _ =>
      AllIn S (es.flatMap (sourceCalls types)) → ∀ c ∈ cs, S c.name)
    (motive_4 := fun types _ e _ _ _ _ cs _ _ =>
      AllIn S (sourceCalls types e) → ∀ c ∈ cs, S c.name)
    (motive_5 := fun types _ es _ _ _ _ cs _ _ =>
      AllIn S (es.flatMap (sourceCalls types)) → ∀ c ∈ cs, S c.name) with
  | literal _ c hc | var _ _ c hc | nil _ c hc => cases hc
  | oracle _ _ => intro _ c hc; cases hc
  | block _ ih h c hc | blockExit _ ih h c hc | «repeat» _ ih h c hc | index _ _ ih h c hc
  | slice _ _ ih h c hc | member _ _ ih h c hc
  | project _ _ ih h c hc | load _ _ ih h c hc | hint _ _ ih h c hc | neg _ _ ih h c hc
  | store _ ih h c hc
  | exit _ ih h c hc | exitPayload _ ih h c hc | fromBlock _ _ ih h c hc | fromRepeat _ ih h c hc
  | fromIndex _ ih h c hc
  | fromSlice _ ih h c hc | fromMember _ ih h c hc | fromProject _ ih h c hc
  | fromStore _ ih h c hc | fromLoad _ ih h c hc
  | fromHint _ ih h c hc | fromNeg _ ih h c hc =>
    simp only [sourceCalls] at h; exact ih h c hc
  | tuple _ ih h c hc | array _ ih h c hc | builtin _ _ ih h c hc | update _ _ ih h c hc
  | record _ ih h c hc | construct _ ih h c hc
  | constructAs _ ih h c hc | fromTuple _ ih h c hc | fromArray _ ih h c hc
  | fromBuiltin _ ih h c hc | fromUpdate _ ih h c hc
  | fromRecord _ ih h c hc | fromConstruct _ ih h c hc | fromConstructAs _ ih h c hc =>
    simp only [sourceCalls] at h; exact ih h c hc
  | global _ interpreted _ ih _ c hc | fromGlobal _ interpreted _ ih _ c hc =>
    exact ih (by rw [sourceCalls_toExpr [] _ _ le_rfl _ interpreted]; exact AllIn.nil S) c hc
  | letValue _ _ _ ih₁ ih₂ h c hc | binary _ _ _ ih₁ ih₂ h c hc | letBody _ _ _ ih₁ ih₂ h c hc
  | binaryRight _ _ ih₁ ih₂ h c hc =>
    simp only [sourceCalls] at h
    rcases List.mem_append.1 hc with hc | hc
    · exact ih₁ h.left c hc
    · exact ih₂ h.right c hc
  | fromLetValue _ ih h c hc | binaryLeft _ ih h c hc | fromMatchValue _ ih h c hc =>
    simp only [sourceCalls] at h; exact ih h.left c hc
  | matchValue _ selected _ ih₁ ih₂ h c hc | matchBody _ selected _ ih₁ ih₂ h c hc =>
    simp only [sourceCalls] at h
    obtain ⟨_, hmem, -⟩ := selectArm_mem selected
    rcases List.mem_append.1 hc with hc | hc
    · exact ih₁ h.left c hc
    · exact ih₂ (h.right.flatMap_mem (f := fun a => sourceCalls _ a.2) hmem) c hc
  | cons _ _ ih₁ ih₂ h c hc | tail _ _ ih₁ ih₂ h c hc =>
    rw [List.flatMap_cons] at h
    rcases List.mem_append.1 hc with hc | hc
    · exact ih₁ h.left c hc
    · exact ih₂ h.right c hc
  | head _ ih h c hc =>
    rw [List.flatMap_cons] at h
    exact ih h.left c hc
  | fromCall _ ih h c hc =>
    simp only [sourceCalls] at h; exact ih h.tail c hc
  | call _ _ ih₁ ih₂ h c hc =>
    simp only [sourceCalls] at h
    rcases List.mem_append.1 hc with hc | hc
    · exact ih₁ h.tail c hc
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact h _ (List.mem_cons_self ..)
      · exact ih₂ (fun _ _ _ hp => hS _ _ _ _ _ (h _ (List.mem_cons_self ..)) hp) c hc
  | intro _ prepared _ ih | returned _ prepared _ ih =>
    intro hn c hc
    exact ih (hn _ _ _ prepared) c hc

/-- Every call recorded by an `ObsFnG` derivation of a function in a closed set `S` stays in `S`. -/
theorem obsG_calls_mem_of_closed {α : Type} {world : World F} {S : String → Prop}
    {isOracle : String → Bool} {O : OracleSpec F α}
    (hS : Closed world S) {name : String} {args : List (SourceValue F)}
    {before after : Heap F} {result : SourceValue F} {calls : List (Call F)} {log : List α}
    (observed : ObsFnG world isOracle O name args before result after calls log)
    (hn : S name) : ∀ c ∈ calls, S c.name :=
  obsG_calls_mem_of_body hS observed fun _ _ _ hp => hS _ _ _ _ _ hn hp

private theorem leafNames_v6Free : leafNames.all (fun n => !v6IsOracle n) = true := by
  decide +kernel

private theorem v6IsOracle_false_of_leaf {n : String} (hn : n ∈ leafNames) :
    v6IsOracle n = false := by
  have h := List.all_eq_true.mp leafNames_v6Free n hn
  simpa using h

private theorem obsFnV6_toObsFn_of_leaf {G : ByteOracleFn} {name : String}
    (hn : name ∈ leafNames) {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G name args h r h' cs log) :
    ObsFn W name args h r h' cs ∧ log = [] :=
  obsFnG_v6_toObsFn_of_no_oracle ob (v6IsOracle_false_of_leaf hn) fun c hc =>
    v6IsOracle_false_of_leaf (obsG_calls_mem_of_closed leafNames_closed ob hn c hc)

private theorem obsFnV6_toObsFn_of_leafBody {G : ByteOracleFn} {name : String}
    (hroot : v6IsOracle name = false) {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G name args h r h' cs log)
    (hbody : ∀ types locals expr, W.prepare name args = .ok (types, locals, expr) →
      AllIn (· ∈ leafNames) (sourceCalls types expr)) :
    ObsFn W name args h r h' cs ∧ log = [] :=
  obsFnG_v6_toObsFn_of_no_oracle ob hroot fun c hc =>
    v6IsOracle_false_of_leaf (obsG_calls_mem_of_body leafNames_closed ob hbody c hc)

open private RefineG.StarkVerifier.drop_sym RefineG.StarkVerifier.isSafeSym
  from IxCCAiur.Compression.Oracle.RefG.StarkVerifierG

private theorem innerSeg_of_obsG {α : Type} {isOracle : String → Bool} {O : OracleSpec F α}
    {name : String} {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {cs : List (Call F)} {log : List α}
    (ob : ObsFnG W isOracle O name args h r h' cs log) (hn : name ∈ innerNames) :
    InnerSeg cs :=
  obsG_calls_mem_of_closed innerNames_closed ob hn

/-- Transfer an `ObsFnG` derivation from `w₁` to `w₂` when the two worlds agree on `S`,
preserving both `calls` and `log` identically (oracle steps do not inspect the world). -/
theorem obsFnG_transfer {α : Type} {w₁ w₂ : World F} {S : String → Prop}
    {isOracle : String → Bool} {O : OracleSpec F α}
    (ag : MultiStarkSource.Transfer.Agree w₁ w₂ S)
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List α}
    (ev : ObsFnG w₁ isOracle O name args before result after calls log) (hS : S name) :
    ObsFnG w₂ isOracle O name args before result after calls log := by
  revert hS
  induction ev using ObsFnG.rec
    (motive_1 := fun types locals e b r a cs lg _ =>
      MultiStarkSource.Transfer.Closed w₁ w₂ S types e →
        ObsExprG w₂ isOracle O types locals e b r a cs lg)
    (motive_2 := fun types locals es b vs a cs lg _ =>
      (∀ e ∈ es, MultiStarkSource.Transfer.Closed w₁ w₂ S types e) →
        ObsArgsG w₂ isOracle O types locals es b vs a cs lg)
    (motive_4 := fun types locals e b t r a cs lg _ =>
      MultiStarkSource.Transfer.Closed w₁ w₂ S types e →
        ObsExitG w₂ isOracle O types locals e b t r a cs lg)
    (motive_5 := fun types locals es b t r a cs lg _ =>
      (∀ e ∈ es, MultiStarkSource.Transfer.Closed w₁ w₂ S types e) →
        ObsArgsExitG w₂ isOracle O types locals es b t r a cs lg) with
  | literal _ => exact .literal
  | var lk _ => exact .var lk
  | nil _ => exact .nil
  | oracle ho spec => exact fun _ => .oracle ho spec
  | block _ ih hc => cases hc with | control hb => exact .block (ih hb)
  | blockExit _ ih hc => cases hc with | control hb => exact .blockExit (ih hb)
  | exit _ ih hc => cases hc with | control hb => exact .exit (ih hb)
  | exitPayload _ ih hc => cases hc with | control hb => exact .exitPayload (ih hb)
  | fromBlock hd _ ih hc => cases hc with | control hb => exact .fromBlock hd (ih hb)
  | global lk interp _ ih hc =>
    cases hc with | global hag hbody =>
      exact .global (hag ▸ lk) interp (ih (hbody _ _ lk interp))
  | fromGlobal lk interp _ ih hc =>
    cases hc with | global hag hbody =>
      exact .fromGlobal (hag ▸ lk) interp (ih (hbody _ _ lk interp))
  | tuple _ ih hc => cases hc with | tuple hi => exact .tuple (ih hi)
  | array _ ih hc => cases hc with | array hi => exact .array (ih hi)
  | «repeat» _ ih hc => cases hc with | «repeat» hv => exact .«repeat» (ih hv)
  | index _ hp ih hc => cases hc with | index hv => exact .index (ih hv) hp
  | slice _ hs ih hc => cases hc with | slice hv => exact .slice (ih hv) hs
  | builtin _ ha ih hc => cases hc with | builtin hi => exact .builtin (ih hi) ha
  | update _ hu ih hc => cases hc with | update hi => exact .update (ih hi) hu
  | record _ ih hc => cases hc with | record hi => exact .record (ih hi)
  | member _ hm ih hc => cases hc with | member hv => exact .member (ih hv) hm
  | construct _ ih hc => cases hc with | construct hi => exact .construct (ih hi)
  | constructAs _ ih hc => cases hc with | constructAs hi => exact .constructAs (ih hi)
  | project _ hp ih hc => cases hc with | project hv => exact .project (ih hv) hp
  | store _ ih hc => cases hc with | store hv => exact .store (ih hv)
  | load _ hl ih hc => cases hc with | load hv => exact .load (ih hv) hl
  | hint _ ht ih hc => cases hc with | hint hty hk => exact .hint (ih hk) (hty _ ▸ ht)
  | neg _ ho ih hc => cases hc with | neg hv => exact .neg (ih hv) ho
  | letValue _ hm _ ih₁ ih₂ hc =>
    cases hc with | letValue hp hv hb => exact .letValue (ih₁ hv) (hp _ _ ▸ hm) (ih₂ hb)
  | binary _ _ ho ih₁ ih₂ hc =>
    cases hc with | binary hl hr => exact .binary (ih₁ hl) (ih₂ hr) ho
  | call _ _ ih₁ ih₂ hc =>
    cases hc with | call hcal hi => exact .call (ih₁ hi) (ih₂ hcal)
  | matchValue _ hsel _ ih₁ ih₂ hc =>
    cases hc with | matchValue hv hp hb =>
      obtain ⟨p, hpm⟩ := MultiStarkSource.Transfer.selectArm_mem hsel
      exact .matchValue (ih₁ hv) (MultiStarkSource.Transfer.selectArm_agree hp ▸ hsel)
        (ih₂ (hb _ hpm))
  | cons _ _ ih₁ ih₂ hc =>
    exact .cons (ih₁ (hc _ List.mem_cons_self)) (ih₂ fun e he => hc e (List.mem_cons_of_mem _ he))
  | head _ ih hc => exact .head (ih (hc _ List.mem_cons_self))
  | tail _ _ ih₁ ih₂ hc =>
    exact .tail (ih₁ (hc _ List.mem_cons_self)) (ih₂ fun e he => hc e (List.mem_cons_of_mem _ he))
  | intro hno hprep _ ih =>
    intro hS
    exact .intro hno (ag.prepare _ hS _ ▸ hprep) (ih (ag.closed _ hS _ _ _ _ hprep))
  | returned hno hprep _ ih =>
    intro hS
    exact .returned hno (ag.prepare _ hS _ ▸ hprep) (ih (ag.closed _ hS _ _ _ _ hprep))
  | fromTuple _ ih hc => cases hc with | tuple hi => exact .fromTuple (ih hi)
  | fromArray _ ih hc => cases hc with | array hi => exact .fromArray (ih hi)
  | fromRepeat _ ih hc => cases hc with | «repeat» hv => exact .fromRepeat (ih hv)
  | fromIndex _ ih hc => cases hc with | index hv => exact .fromIndex (ih hv)
  | fromSlice _ ih hc => cases hc with | slice hv => exact .fromSlice (ih hv)
  | fromBuiltin _ ih hc => cases hc with | builtin hi => exact .fromBuiltin (ih hi)
  | fromUpdate _ ih hc => cases hc with | update hi => exact .fromUpdate (ih hi)
  | fromRecord _ ih hc => cases hc with | record hi => exact .fromRecord (ih hi)
  | fromMember _ ih hc => cases hc with | member hv => exact .fromMember (ih hv)
  | fromConstruct _ ih hc => cases hc with | construct hi => exact .fromConstruct (ih hi)
  | fromConstructAs _ ih hc => cases hc with | constructAs hi => exact .fromConstructAs (ih hi)
  | fromProject _ ih hc => cases hc with | project hv => exact .fromProject (ih hv)
  | fromStore _ ih hc => cases hc with | store hv => exact .fromStore (ih hv)
  | fromLoad _ ih hc => cases hc with | load hv => exact .fromLoad (ih hv)
  | fromHint _ ih hc => cases hc with | hint _ hk => exact .fromHint (ih hk)
  | fromNeg _ ih hc => cases hc with | neg hv => exact .fromNeg (ih hv)
  | fromLetValue _ ih hc => cases hc with | letValue _ hv _ => exact .fromLetValue (ih hv)
  | letBody _ hm _ ih₁ ih₂ hc =>
    cases hc with | letValue hp hv hb => exact .letBody (ih₁ hv) (hp _ _ ▸ hm) (ih₂ hb)
  | binaryLeft _ ih hc => cases hc with | binary hl _ => exact .binaryLeft (ih hl)
  | binaryRight _ _ ih₁ ih₂ hc =>
    cases hc with | binary hl hr => exact .binaryRight (ih₁ hl) (ih₂ hr)
  | fromCall _ ih hc => cases hc with | call _ hi => exact .fromCall (ih hi)
  | fromMatchValue _ ih hc => cases hc with | matchValue hv _ _ => exact .fromMatchValue (ih hv)
  | matchBody _ hsel _ ih₁ ih₂ hc =>
    cases hc with | matchValue hv hp hb =>
      obtain ⟨p, hpm⟩ := MultiStarkSource.Transfer.selectArm_mem hsel
      exact .matchBody (ih₁ hv) (MultiStarkSource.Transfer.selectArm_agree hp ▸ hsel)
        (ih₂ (hb _ hpm))

/-- Transfer an `ObsFnG` derivation along `MultiStarkSource.Transfer.sharedCalls`. -/
theorem obsFnG_of_sharedCalls {α : Type} {s₁ s₂ : Source F} {S : List String} {fuel : Nat}
    {isOracle : String → Bool} {O : OracleSpec F α}
    {name : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List α}
    (shared : MultiStarkSource.Transfer.sharedCalls s₁ s₂ S fuel = true) (mem : name ∈ S)
    (obs : ObsFnG s₁.world isOracle O name args h r h' cs log) :
    ObsFnG s₂.world isOracle O name args h r h' cs log :=
  obsFnG_transfer (MultiStarkSource.Transfer.sharedCalls_agree shared) obs mem

/-! ## Section 3: Callback Structures -/

/-- A predicate on an observed execution's recorded call list and oracle log (for example,
an oracle-parametric rejection-sampling bound `SampleBoundG G fuel`). -/
abbrev TracePred : Type := List (Call F) → List V6Entry → Prop

/-- Downward closure of a `TracePred` under call-list subsets and log infixes. -/
def TracePredMono (P : TracePred) : Prop :=
  ∀ {cs₁ cs₂ : List (Call F)} {l₁ l₂ : List V6Entry},
    cs₁ ⊆ cs₂ → l₁ <:+: l₂ → P cs₂ l₂ → P cs₁ l₁

/-- Oracle-parametric callee assumptions of the child check, parameterized by a trace predicate
`P` (such as a per-execution sampler bound). All eleven hash-free fields match
`Refine.Aggr.SliceLeaves R` verbatim; `verify_batchG` uses `ObsFnV6 W G`,
`verifyBatchWithFloorGF G fuel 1`, and exposes log inclusion when `fuel ≤ 64`. -/
structure SliceLeavesGOn (R : RepIface) (G : ByteOracleFn) (fuel : Nat) (P : TracePred) : Prop where
  repSys_mono : HeapMono₂ R.RepSys
  repBatch_mono : HeapMono₂ R.RepBatch
  absBatch_of_rep : ∀ {h : Heap F} {B : BatchProof} {v : SourceValue F},
    R.RepBatch h B v → R.absBatch h v = some B
  roundtrip : ∀ {pin : Nat} {B : BatchProof}, R.BatchOk pin B →
    readBatchProof pin (WireBridge.ofBytes (R.encodeProof pin B)) = ⟨1, B, .nil⟩
  read_byte_stream : ∀ {ch idx len r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    ObsFn W "StarkIO::read_byte_stream" [ch, idx, len] h r h' cs →
    FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧ ∃ l : List UInt8, l.length ≤ callBound ∧ Stream h' l r
  pack_hash : ∀ {l : List UInt8} {s d r : SourceValue F} {h h1 h2 : Heap F},
    Stream h l s → l.length < 2 ^ 64 →
    EvalFn W "Blake3::hash" [s] h d h1 → EvalFn W "Blake3::pack_digest" [d] h1 r h2 →
    Heap.Extends h h2 ∧ r = wordsV (keyDigest l)
  read_system : ∀ {s r : SourceValue F} {h h' : Heap F} {kb : ByteList},
    EvalFn W "SystemDeserialize::read_system" [s] h r h' → RepBytes h kb s →
    Heap.Extends h h' ∧ ∃ (sysV restV : SourceValue F) (rb : ByteList),
      r = .tuple [sysV, restV] ∧ RepBytes h' rb restV ∧
      (rb = .nil → (readSystem kb).ok = 1 ∧ R.RepSys h' (readSystem kb).val sysV)
  read_claims : ∀ {s r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {cb : ByteList},
    ObsFn W "StarkVerifier::read_claims" [s] h r h' cs → FieldArgsBounded cs callBound →
    RepBytes h cb s →
    Heap.Extends h h' ∧ ∃ (cv restV : SourceValue F) (rb : ByteList),
      r = .tuple [cv, restV] ∧ RepBytes h' rb restV ∧
      (rb = .nil → (readClaims cb).ok = 1 ∧ RepU64ListList h' (readClaims cb).val cv)
  sys_pinning : ∀ {sysV r : SourceValue F} {h h' : Heap F} {S : SysKey},
    EvalFn W "StarkVerifier::sys_pinning" [sysV] h r h' → R.RepSys h S sysV →
    h' = h ∧ r = natV S.params.pinning
  read_batch : ∀ {idx r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {kb : ByteList},
    ObsFn W "ProofDeserialize::read_batch" [idx, natV (readSystem kb).val.params.pinning] h r h'
      cs → FieldArgsBounded cs callBound → (readSystem kb).ok = 1 →
    Heap.Extends h h' ∧ ∃ (bv stop : SourceValue F) (B : BatchProof),
      r = .tuple [bv, stop] ∧ R.BatchOk (readSystem kb).val.params.pinning B ∧ R.RepBatch h' B bv
  verify_batchG : ∀ {sysV bv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
      {log : List V6Entry} {kb : ByteList} {B : BatchProof},
    ObsFnV6 W G "StarkVerifier::verify_batch" [sysV, bv] h r h' cs log →
    FieldArgsBounded cs callBound → P cs log →
    (readSystem kb).ok = 1 → R.RepSys h (readSystem kb).val sysV →
    R.BatchOk (readSystem kb).val.params.pinning B → R.RepBatch h B bv →
    Heap.Extends h h' ∧
      (verifyBatchWithFloorGF G fuel 1 (readSystem kb).val B).ok = 1 ∧
      RepU64ListList h' (verifyBatchWithFloorGF G fuel 1 (readSystem kb).val B).claims r ∧
      (fuel ≤ 64 → ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 (readSystem kb).val B).2, e ∈ log)
  assert_same_claims : ∀ {a b r : SourceValue F} {h h' : Heap F} {x y : U64ListList},
    EvalFn W "StarkVerifier::assert_same_claims" [a, b] h r h' →
    RepU64ListList h x a → RepU64ListList h y b →
    h' = h ∧ assertSameClaims x y = 1 ∧ r = .field 1

/-- Unconditional oracle-parametric callee assumptions of the child check (exact twin of
`Refine.Aggr.SliceLeaves R` with `ObsFnV6 W G`, `verifyBatchWithFloorGF G fuel 1`, and log
inclusion when `fuel ≤ 64`). -/
structure SliceLeavesG (R : RepIface) (G : ByteOracleFn) (fuel : Nat) : Prop where
  repSys_mono : HeapMono₂ R.RepSys
  repBatch_mono : HeapMono₂ R.RepBatch
  absBatch_of_rep : ∀ {h : Heap F} {B : BatchProof} {v : SourceValue F},
    R.RepBatch h B v → R.absBatch h v = some B
  roundtrip : ∀ {pin : Nat} {B : BatchProof}, R.BatchOk pin B →
    readBatchProof pin (WireBridge.ofBytes (R.encodeProof pin B)) = ⟨1, B, .nil⟩
  read_byte_stream : ∀ {ch idx len r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    ObsFn W "StarkIO::read_byte_stream" [ch, idx, len] h r h' cs →
    FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧ ∃ l : List UInt8, l.length ≤ callBound ∧ Stream h' l r
  pack_hash : ∀ {l : List UInt8} {s d r : SourceValue F} {h h1 h2 : Heap F},
    Stream h l s → l.length < 2 ^ 64 →
    EvalFn W "Blake3::hash" [s] h d h1 → EvalFn W "Blake3::pack_digest" [d] h1 r h2 →
    Heap.Extends h h2 ∧ r = wordsV (keyDigest l)
  read_system : ∀ {s r : SourceValue F} {h h' : Heap F} {kb : ByteList},
    EvalFn W "SystemDeserialize::read_system" [s] h r h' → RepBytes h kb s →
    Heap.Extends h h' ∧ ∃ (sysV restV : SourceValue F) (rb : ByteList),
      r = .tuple [sysV, restV] ∧ RepBytes h' rb restV ∧
      (rb = .nil → (readSystem kb).ok = 1 ∧ R.RepSys h' (readSystem kb).val sysV)
  read_claims : ∀ {s r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {cb : ByteList},
    ObsFn W "StarkVerifier::read_claims" [s] h r h' cs → FieldArgsBounded cs callBound →
    RepBytes h cb s →
    Heap.Extends h h' ∧ ∃ (cv restV : SourceValue F) (rb : ByteList),
      r = .tuple [cv, restV] ∧ RepBytes h' rb restV ∧
      (rb = .nil → (readClaims cb).ok = 1 ∧ RepU64ListList h' (readClaims cb).val cv)
  sys_pinning : ∀ {sysV r : SourceValue F} {h h' : Heap F} {S : SysKey},
    EvalFn W "StarkVerifier::sys_pinning" [sysV] h r h' → R.RepSys h S sysV →
    h' = h ∧ r = natV S.params.pinning
  read_batch : ∀ {idx r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {kb : ByteList},
    ObsFn W "ProofDeserialize::read_batch" [idx, natV (readSystem kb).val.params.pinning] h r h'
      cs → FieldArgsBounded cs callBound → (readSystem kb).ok = 1 →
    Heap.Extends h h' ∧ ∃ (bv stop : SourceValue F) (B : BatchProof),
      r = .tuple [bv, stop] ∧ R.BatchOk (readSystem kb).val.params.pinning B ∧ R.RepBatch h' B bv
  verify_batchG : ∀ {sysV bv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
      {log : List V6Entry} {kb : ByteList} {B : BatchProof},
    ObsFnV6 W G "StarkVerifier::verify_batch" [sysV, bv] h r h' cs log →
    FieldArgsBounded cs callBound →
    (readSystem kb).ok = 1 → R.RepSys h (readSystem kb).val sysV →
    R.BatchOk (readSystem kb).val.params.pinning B → R.RepBatch h B bv →
    Heap.Extends h h' ∧
      (verifyBatchWithFloorGF G fuel 1 (readSystem kb).val B).ok = 1 ∧
      RepU64ListList h' (verifyBatchWithFloorGF G fuel 1 (readSystem kb).val B).claims r ∧
      (fuel ≤ 64 → ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 (readSystem kb).val B).2, e ∈ log)
  assert_same_claims : ∀ {a b r : SourceValue F} {h h' : Heap F} {x y : U64ListList},
    EvalFn W "StarkVerifier::assert_same_claims" [a, b] h r h' →
    RepU64ListList h x a → RepU64ListList h y b →
    h' = h ∧ assertSameClaims x y = 1 ∧ r = .field 1

/-- Lift `SliceLeavesG R G fuel` to `SliceLeavesGOn R G fuel P` for any trace predicate `P`. -/
theorem SliceLeavesG.toOn {R : RepIface} {G : ByteOracleFn} {fuel : Nat}
    (L : SliceLeavesG R G fuel) (P : TracePred := fun _ _ => True) :
    SliceLeavesGOn R G fuel P where
  repSys_mono := L.repSys_mono
  repBatch_mono := L.repBatch_mono
  absBatch_of_rep := L.absBatch_of_rep
  roundtrip := L.roundtrip
  read_byte_stream := L.read_byte_stream
  pack_hash := L.pack_hash
  read_system := L.read_system
  read_claims := L.read_claims
  sys_pinning := L.sys_pinning
  read_batch := L.read_batch
  verify_batchG ob hb _ := L.verify_batchG ob hb
  assert_same_claims := L.assert_same_claims

/-- Reuse all eleven hash-free fields of an existing `Refine.Aggr.SliceLeaves R`, supplying only
the oracle-parametric `verify_batchG` obligation. -/
theorem SliceLeavesGOn.ofSliceLeaves {R : RepIface} (L : Refine.Aggr.SliceLeaves R)
    (G : ByteOracleFn) (fuel : Nat) (P : TracePred)
    (hvb : ∀ {sysV bv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
        {log : List V6Entry} {kb : ByteList} {B : BatchProof},
      ObsFnV6 W G "StarkVerifier::verify_batch" [sysV, bv] h r h' cs log →
      FieldArgsBounded cs callBound → P cs log →
      (readSystem kb).ok = 1 → R.RepSys h (readSystem kb).val sysV →
      R.BatchOk (readSystem kb).val.params.pinning B → R.RepBatch h B bv →
      Heap.Extends h h' ∧
        (verifyBatchWithFloorGF G fuel 1 (readSystem kb).val B).ok = 1 ∧
        RepU64ListList h' (verifyBatchWithFloorGF G fuel 1 (readSystem kb).val B).claims r ∧
        (fuel ≤ 64 → ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 (readSystem kb).val B).2, e ∈ log)) :
    SliceLeavesGOn R G fuel P where
  repSys_mono := L.repSys_mono
  repBatch_mono := L.repBatch_mono
  absBatch_of_rep := L.absBatch_of_rep
  roundtrip := L.roundtrip
  read_byte_stream := L.read_byte_stream
  pack_hash := L.pack_hash
  read_system := L.read_system
  read_claims := L.read_claims
  sys_pinning := L.sys_pinning
  read_batch := L.read_batch
  verify_batchG := hvb
  assert_same_claims := L.assert_same_claims

/-- Callback interface for `StarkVerifier::verify_batch_at` under `ObsFnV6 W G` (exact twin of
`Refine.StarkVerifier.verify_batch_at_refinesF` with log inclusion when `fuel ≤ 64`). -/
structure VerifyBatchAtLeafG (G : ByteOracleFn) (fuel : Nat) (P : TracePred) : Prop where
  verify_batch_atG : ∀ {S : SysKey} {C : U64ListList} {i : F}
      {sv lenv cv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry},
    Refine.RepSys h S sv → SysOk S →
    OodKeyOk S.circuits S.prepIndices →
    (∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18) →
    S.transcriptLimbs.toL.length < 2 ^ 20 →
    (digestsL (optCommitCap S.prepCommit)).length ≤ 1 →
    RepU64ListList h C cv → ClaimsTotalOk C (2 ^ 32) →
    ObsFnV6 W G "StarkVerifier::verify_batch_at" [sv, .field i, lenv, cv] h r h' cs log →
    FieldArgsBounded cs callBound → P cs log →
    Heap.Extends h h' ∧ r = .field 1 ∧
      ∃ B : BatchProof, Refine.ProofDes.BatchProofOk S.params.pinning B ∧
        (verifyBatchWithFloorGF G fuel 1 S B).ok = 1 ∧
        assertSameClaims (verifyBatchWithFloorGF G fuel 1 S B).claims C = 1 ∧
        (fuel ≤ 64 → ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 S B).2, e ∈ log)

/-- Oracle-parametric twin of `Refine.Aggr.WeakLeaf R`, replacing `ObsFn W` with `ObsFnV6 W G`
and `WireBridge.restDerivedBQ (fun _ => 0)` with
`WireBridgeG.FixedChild.restDerivedBQG (fun _ => 0) G`. -/
structure WeakLeafG (R : RepIface) (G : ByteOracleFn) : Prop where
  verify_batch_rest : ∀ {sysV bv r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)} {log : List V6Entry} {l : List UInt8} {B : BatchProof},
    ObsFnV6 W G "StarkVerifier::verify_batch" [sysV, bv] h r h' cs log →
    FieldArgsBounded cs callBound →
    (readSystem (WireBridge.ofBytes l)).ok = 1 →
    R.RepSys h (readSystem (WireBridge.ofBytes l)).val sysV →
    R.BatchOk (pinOf l) B → R.RepBatch h B bv →
    ∀ k, Cryptix.CertiFRI.P3.Wire.decodeKey ⟨l.toArray⟩ = some k →
      Ix.Cert.MultiStark.Pinned.keyOk k = true →
      WireBridgeG.FixedChild.restDerivedBQG (fun _ => 0) G ⟨l.toArray⟩
        ⟨(R.encodeProof (pinOf l) B).toArray⟩ k = true

/-- Exact oracle-parametric type of `WireBridge.verifyBatchBytesPinnedWeak_of_childAccepted` for an
arbitrary oracle `G`. Note that `aggrVerifyChildBytesG G kind` takes the child `kind : Nat`
(0 for `dV`, nonzero for `dA`) and hardcodes security floor `1`, while
`restDerivedBQG (fun _ => 0) G` takes `qlog` before `G`. -/
def ChildWeakBridgeG (G : ByteOracleFn) : Prop :=
  ∀ {dV dA : Digest32Words} {kb cb pb : ByteArray} {k : Cryptix.CertiFRI.P3.Wire.Key} {len : Nat},
    (∃ kind : Nat, aggrVerifyChildBytesG G kind dV dA
      (CompressWrapSpec.ofUInt8List kb.data.toList)
      (CompressWrapSpec.ofUInt8List cb.data.toList)
      (CompressWrapSpec.ofUInt8List pb.data.toList) = 1) →
    (AggregatePure.aggrOnlyClaim (readClaims (WireBridge.ofBytes cb.data.toList)).val).ok = 1 →
    u64ListLen
      (AggregatePure.aggrOnlyClaim (readClaims (WireBridge.ofBytes cb.data.toList)).val).claim =
      len →
    Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k →
    Ix.Cert.MultiStark.Pinned.keyOk k = true →
    Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
    WireBridge.keyRowWeightsMirrorOk k = true →
    Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true →
    Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true →
    WireBridgeG.FixedChild.restDerivedBQG (fun _ => 0) G kb pb k = true →
    WireBridgeG.FixedChild.verifyBatchBytesPinnedWeakOf G kb cb pb = true

/-! ## Section 4: `ChildFactsG`, `CheckOkG`, `GoodG`, and `IxAggrGoodG` -/

/-- Oracle-parametric twin of `Refine.Aggr.ChildFacts`: in addition to mirror acceptance under `G`,
single-claim acceptance, and the `StarkVerifier::verify_batch` sub-derivation, it exposes the
child sub-derivation's oracle trace `log' <:+: log` covering both
`(verifyBatchWithFloorGWithLog G 1 (readSystem kb).val B).2` and
`(verifyBatchBytesCoreGWithLog G 1 kb cb (encodeProof (pinOf kb) B)).2`. -/
def ChildFactsG (R : RepIface) (G : ByteOracleFn) (kb cb : List UInt8) (B : BatchProof)
    (cB : Call F) (log : List V6Entry) : Prop :=
  verifyBatchBytesCoreG G 1 (WireBridge.ofBytes kb) (WireBridge.ofBytes cb)
      (WireBridge.ofBytes (R.encodeProof (pinOf kb) B)) = 1 ∧
    (AggregatePure.aggrOnlyClaim (readClaims (WireBridge.ofBytes cb)).val).ok = 1 ∧
    (readSystem (WireBridge.ofBytes kb)).ok = 1 ∧ R.BatchOk (pinOf kb) B ∧
    ∃ (sysV bv r : SourceValue F) (h' : Heap F) (cs' : List (Call F)) (log' : List V6Entry),
      cB.args = [sysV, bv] ∧ R.RepSys cB.heap (readSystem (WireBridge.ofBytes kb)).val sysV ∧
      R.RepBatch cB.heap B bv ∧
      ObsFnV6 W G verifyBatchName cB.args cB.heap r h' cs' log' ∧
      FieldArgsBounded cs' callBound ∧
      log' <:+: log ∧
      (∀ e ∈ (verifyBatchWithFloorGWithLog G 1
          (readSystem (WireBridge.ofBytes kb)).val B).2, e ∈ log') ∧
      (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1 (WireBridge.ofBytes kb) (WireBridge.ofBytes cb)
          (WireBridge.ofBytes (R.encodeProof (pinOf kb) B))).2, e ∈ log')

/-- Oracle-parametric twin of `Refine.Aggr.CheckOk64`. -/
def CheckOkG (R : RepIface) (G : ByteOracleFn) (aV aA : Addr64)
    (cs : List (Call F)) (log : List V6Entry) (j : Nat) : Prop :=
  ∃ (cK cC cB : Call F) (kb cb : List UInt8) (B : BatchProof),
    lastCall (·.name == readSystemName) cs j = some cK ∧ streamArg cK = some kb ∧
    nextCall readClaimsName cs j = some cC ∧ streamArg cC = some cb ∧
    nextCall verifyBatchName cs j = some cB ∧ batchArg R cB = some B ∧
    ChildFactsG R G kb cb B cB log ∧
    (b2m16Addr kb = aV ∨ b2m16Addr kb = aA ∨
      ∃ cE, lastCall (fun c => c.name == loadSysName || c.name == dynLinkName) cs j = some cE ∧
        cE.name = dynLinkName)

/-- Every child check in `cs` accepts its child under `G`, with its sub-log embedded in `log`. -/
def GoodG (R : RepIface) (G : ByteOracleFn) (aV aA : Addr64)
    (cs : List (Call F)) (log : List V6Entry) : Prop :=
  ∀ j c, cs[j]? = some c → c.name = avcName → CheckOkG R G aV aA cs log j

/-- Every accepting `MultiStark::ix_aggr` execution under `ObsFnV6 W G` satisfying `P` reads a
144-byte allowed blob whose packed `B2M16` digest is its first public input, and satisfies
`GoodG`. -/
def IxAggrGoodGOn (R : RepIface) (G : ByteOracleFn) (P : TracePred) : Prop :=
  ∀ {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry},
    ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log →
    FieldArgsBounded cs callBound → P cs log →
    ∃ blob : List UInt8, blob.length = 144 ∧ ad = wordsV (b2m16KeyDigest blob) ∧
      GoodG R G (allowedV64 blob) (allowedA64 blob) cs log

/-- Oracle-parametric twin of `Refine.Aggr.IxAggrGood64 R`. -/
def IxAggrGoodG (R : RepIface) (G : ByteOracleFn) : Prop :=
  ∀ {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry},
    ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log →
    FieldArgsBounded cs callBound →
    ∃ blob : List UInt8, blob.length = 144 ∧ ad = wordsV (b2m16KeyDigest blob) ∧
      GoodG R G (allowedV64 blob) (allowedA64 blob) cs log

theorem ChildFactsG.mono_log {R : RepIface} {G : ByteOracleFn} {kb cb : List UInt8}
    {B : BatchProof} {cB : Call F} {log₁ log₂ : List V6Entry}
    (h : ChildFactsG R G kb cb B cB log₁) (hinf : log₁ <:+: log₂) :
    ChildFactsG R G kb cb B cB log₂ := by
  obtain ⟨h1, h2, h3, h4, sysV, bv, r, h', cs', log', ha, hrs, hrb, hov, hfb, hli, hsub, hsubC⟩ := h
  exact ⟨h1, h2, h3, h4, sysV, bv, r, h', cs', log', ha, hrs, hrb, hov, hfb, hli.trans hinf,
    hsub, hsubC⟩

theorem CheckOkG.mono_log {R : RepIface} {G : ByteOracleFn} {aV aA : Addr64}
    {cs : List (Call F)} {log₁ log₂ : List V6Entry} {j : Nat}
    (h : CheckOkG R G aV aA cs log₁ j) (hinf : log₁ <:+: log₂) :
    CheckOkG R G aV aA cs log₂ j := by
  obtain ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6, h7.mono_log hinf, h8⟩

theorem GoodG.mono_log {R : RepIface} {G : ByteOracleFn} {aV aA : Addr64}
    {cs : List (Call F)} {log₁ log₂ : List V6Entry}
    (h : GoodG R G aV aA cs log₁) (hinf : log₁ <:+: log₂) :
    GoodG R G aV aA cs log₂ :=
  fun j c hc hn => (h j c hc hn).mono_log hinf

theorem CheckOkG.append_left {R : RepIface} {G : ByteOracleFn} {aV aA : Addr64}
    {l r : List (Call F)} {log : List V6Entry} {j : Nat} (hj : j < l.length)
    (h : CheckOkG R G aV aA l log j) : CheckOkG R G aV aA (l ++ r) log j := by
  obtain ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨cK, cC, cB, kb, cb, B, ?_, h2, nextCall_append_left hj h3, h4,
    nextCall_append_left hj h5, h6, h7, ?_⟩
  · rw [lastCall_append_left hj.le]; exact h1
  · rcases h8 with h8 | h8 | ⟨cE, hE, hn⟩
    · exact Or.inl h8
    · exact Or.inr (Or.inl h8)
    · exact Or.inr (Or.inr ⟨cE, by rw [lastCall_append_left hj.le]; exact hE, hn⟩)

theorem CheckOkG.append_right {R : RepIface} {G : ByteOracleFn} {aV aA : Addr64}
    {l r : List (Call F)} {log : List V6Entry} {j : Nat}
    (h : CheckOkG R G aV aA r log j) : CheckOkG R G aV aA (l ++ r) log (l.length + j) := by
  obtain ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨cK, cC, cB, kb, cb, B, lastCall_append_right h1, h2,
    by rw [nextCall_append_right]; exact h3, h4,
    by rw [nextCall_append_right]; exact h5, h6, h7, ?_⟩
  rcases h8 with h8 | h8 | ⟨cE, hE, hn⟩
  · exact Or.inl h8
  · exact Or.inr (Or.inl h8)
  · exact Or.inr (Or.inr ⟨cE, lastCall_append_right hE, hn⟩)

theorem GoodG.append {R : RepIface} {G : ByteOracleFn} {aV aA : Addr64}
    {l r : List (Call F)} {log : List V6Entry}
    (hl : GoodG R G aV aA l log) (hr : GoodG R G aV aA r log) :
    GoodG R G aV aA (l ++ r) log := by
  intro j c hc hn
  by_cases hj : j < l.length
  · rw [List.getElem?_append_left hj] at hc
    exact (hl j c hc hn).append_left hj
  · obtain ⟨k, rfl⟩ : ∃ k, j = l.length + k := ⟨j - l.length, by omega⟩
    rw [List.getElem?_append_right (by omega), show l.length + k - l.length = k by omega] at hc
    exact (hr k c hc hn).append_right

theorem GoodG.nil (R : RepIface) (G : ByteOracleFn) (aV aA : Addr64)
    (log : List V6Entry) : GoodG R G aV aA [] log :=
  fun _ _ hc _ => by simp at hc

theorem GoodG.of_forall {R : RepIface} {G : ByteOracleFn} {aV aA : Addr64}
    {cs : List (Call F)} {log : List V6Entry} (h : ∀ c ∈ cs, c.name ≠ avcName) :
    GoodG R G aV aA cs log :=
  fun _ c hc hn => absurd hn (h c (List.mem_of_getElem? hc))

theorem GoodG.cons {R : RepIface} {G : ByteOracleFn} {aV aA : Addr64}
    {c : Call F} {cs : List (Call F)} {log : List V6Entry}
    (hc : c.name ≠ avcName) (h : GoodG R G aV aA cs log) : GoodG R G aV aA (c :: cs) log := by
  have : c :: cs = [c] ++ cs := rfl
  rw [this]
  exact GoodG.append (GoodG.of_forall (by simpa using hc)) h

private theorem goodG_of_inner {R : RepIface} {G : ByteOracleFn} {aV aA : Addr64}
    {cs : List (Call F)} {log : List V6Entry} (h : InnerSeg cs) : GoodG R G aV aA cs log :=
  GoodG.of_forall fun c hc he => avcName_not_inner (he ▸ h c hc)

private theorem goodG_of_split {R : RepIface} {G : ByteOracleFn} {aV aA : Addr64}
    {pre post : List (Call F)} {c : Call F} {log : List V6Entry}
    (hpre : ∀ x ∈ pre, x.name ≠ avcName) (hpost : ∀ x ∈ post, x.name ≠ avcName)
    (hok : CheckOkG R G aV aA (pre ++ c :: post) log pre.length) :
    GoodG R G aV aA (pre ++ c :: post) log := by
  intro j x hx hn
  rcases Nat.lt_trichotomy j pre.length with hj | rfl | hj
  · rw [List.getElem?_append_left hj] at hx
    exact absurd hn (hpre x (List.mem_of_getElem? hx))
  · exact hok
  · rw [List.getElem?_append_right (by omega)] at hx
    obtain ⟨k, hk⟩ : ∃ k, j - pre.length = k + 1 := ⟨j - pre.length - 1, by omega⟩
    rw [hk, List.getElem?_cons_succ] at hx
    exact absurd hn (hpost x (List.mem_of_getElem? hx))

private theorem goodG_of_split' {R : RepIface} {G : ByteOracleFn} {aV aA : Addr64}
    {pre post : List (Call F)} {c : Call F} {log : List V6Entry}
    (hpre : ∀ x ∈ pre, x.name ≠ avcName) (hpost : GoodG R G aV aA post log)
    (hok : CheckOkG R G aV aA (pre ++ c :: post) log pre.length) :
    GoodG R G aV aA (pre ++ c :: post) log := by
  intro j x hx hn
  rcases Nat.lt_trichotomy j pre.length with hj | rfl | hj
  · rw [List.getElem?_append_left hj] at hx
    exact absurd hn (hpre x (List.mem_of_getElem? hx))
  · exact hok
  · obtain ⟨k, rfl⟩ : ∃ k, j = (pre ++ [c]).length + k := ⟨j - pre.length - 1, by simp; omega⟩
    have hl : pre ++ c :: post = (pre ++ [c]) ++ post := by simp
    rw [hl] at hx ⊢
    rw [List.getElem?_append_right (by omega),
      show (pre ++ [c]).length + k - (pre ++ [c]).length = k by omega] at hx
    exact (hpost k x hx hn).append_right

private theorem core_log_subset_of_steps {G : ByteOracleFn} {kb cb pb : List UInt8}
    {B : BatchProof} {log' : List V6Entry}
    (hsys : (readSystem (WireBridge.ofBytes kb)).ok = 1)
    (hcok : (readClaims (WireBridge.ofBytes cb)).ok = 1)
    (hrt : readBatchProof (pinOf kb) (WireBridge.ofBytes pb) = ⟨1, B, .nil⟩)
    (hsub : ∀ e ∈ (verifyBatchWithFloorGWithLog G 1
        (readSystem (WireBridge.ofBytes kb)).val B).2, e ∈ log') :
    ∀ e ∈ (verifyBatchBytesCoreGWithLog G 1 (WireBridge.ofBytes kb) (WireBridge.ofBytes cb)
        (WireBridge.ofBytes pb)).2, e ∈ log' := by
  intro e he
  dsimp only [pinOf] at hrt
  rw [verifyBatchBytesCoreGWithLog_snd_of_steps hsys hcok hrt] at he
  exact hsub e he

/-! ## Section 5: Segments, Shapes, Dynamic Link, and `ix_aggr_goodG` -/

/-- **`StarkVerifier::verify_batch_at(sys, idx, len, claims)`** under `ObsFnV6 W G`. -/
theorem verify_batch_at_segG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {sysV idx len claimsV r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry} {kb : ByteList} {y : U64ListList}
    (ob : ObsFnV6 W G "StarkVerifier::verify_batch_at" [sysV, idx, len, claimsV] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log)
    (hsys : (readSystem kb).ok = 1) (hrs : R.RepSys h (readSystem kb).val sysV)
    (hy : RepU64ListList h y claimsV) :
    Heap.Extends h h' ∧ ∃ (cB : Call F) (B : BatchProof),
      cs.find? (·.name == verifyBatchName) = some cB ∧ batchArg R cB = some B ∧
      R.BatchOk (readSystem kb).val.params.pinning B ∧
      (verifyBatchWithFloorG G 1 (readSystem kb).val B).ok = 1 ∧
      assertSameClaims (verifyBatchWithFloorG G 1 (readSystem kb).val B).claims y = 1 ∧
      ∃ (bv r' : SourceValue F) (h'' : Heap F) (cs' : List (Call F)) (log' : List V6Entry),
        cB.args = [sysV, bv] ∧ R.RepSys cB.heap (readSystem kb).val sysV ∧
        R.RepBatch cB.heap B bv ∧
        ObsFnV6 W G verifyBatchName cB.args cB.heap r' h'' cs' log' ∧
        FieldArgsBounded cs' callBound ∧
        log' <:+: log ∧
        (∀ e ∈ (verifyBatchWithFloorGWithLog G 1 (readSystem kb).val B).2, e ∈ log') := by
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_batch_at».obsG rfl ob with
    ⟨m3, cs2, lg2, vpin, m1, cs1, lg1, batch, stop, vsum, found, m4, cs3, lg3,
      vas, m5, cs4, lg4, evp, evr, -, -, evv, eva, -, -, rfl, hcalls, hlog⟩
  subst hcalls hlog
  have evp0 := (obsFnV6_toObsFn_of_leaf (by decide +kernel) evp).1
  have evr0 := (obsFnV6_toObsFn_of_leaf (by decide +kernel) evr).1
  have eva0 := (obsFnV6_toObsFn_of_leaf (by decide +kernel) eva).1
  obtain ⟨rfl, rfl⟩ := L.sys_pinning evp0.erase hrs
  obtain ⟨e2, bv, stop', B, hbt, hok, hrb⟩ :=
    L.read_batch evr0 (hb.mono fun x hx => by simp [hx]) hsys
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hbt
  obtain ⟨rfl, rfl⟩ := hbt
  have hrs2 := L.repSys_mono e2 hrs
  have hinf3 : lg3 <:+: lg1 ++ (lg2 ++ (lg3 ++ lg4)) := by solve_log_infix
  have hfb3 : FieldArgsBounded cs3 callBound := hb.mono fun x hx => by simp [hx]
  have hP3 : P cs3 lg3 := hmono (fun x hx => by simp [hx]) hinf3 hP
  obtain ⟨e3, hvokF, hrcF, hlog3⟩ := L.verify_batchG evv hfb3 hP3 hsys hrs2 hok hrb
  have hveq : verifyBatchWithFloorG G 1 (readSystem kb).val B =
      verifyBatchWithFloorGF G fuel 1 (readSystem kb).val B :=
    verifyBatchWithFloorGF_eq_pureG_of_le hle (by omega)
  have hvok : (verifyBatchWithFloorG G 1 (readSystem kb).val B).ok = 1 := by rw [hveq]; exact hvokF
  have hrc : RepU64ListList m4 (verifyBatchWithFloorG G 1 (readSystem kb).val B).claims found := by
    rw [hveq]; exact hrcF
  obtain ⟨-, hasc, -⟩ :=
    L.assert_same_claims eva0.erase hrc (repU64ListList_mono (e2.trans e3) hy)
  have hl1 := obs_calls_mem_of_closed leafNames_closed evp0 (by decide +kernel)
  have hl2 := obs_calls_mem_of_closed leafNames_closed evr0 (by decide +kernel)
  refine ⟨e2.trans (e3.trans eva0.heap_extends),
    ⟨"StarkVerifier::verify_batch", [sysV, batch], m3⟩, B, ?_, ?_, hok, hvok, hasc,
    batch, _, _, _, _, rfl, hrs2, hrb, evv, hfb3, hinf3, hlog3 hle⟩
  · rw [List.find?_cons_of_neg (by simp [verifyBatchName]),
      find?_append_of_none (fun c hc => by simpa using (ne_of_leaf (hl1 c hc)).2.2.2.1),
      List.find?_cons_of_neg (by simp [verifyBatchName]),
      find?_append_of_none (fun c hc => by simpa using (ne_of_leaf (hl2 c hc)).2.2.2.1),
      List.find?_cons_of_pos (by simp [verifyBatchName])]
  · simp [batchArg, L.absBatch_of_rep hrb]

/-- **`Aggregation::aggr_verify_child(sys, key)`** under `ObsFnV6 W G`. -/
theorem verify_child_segG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {sysV keyV r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry} {kb : ByteList}
    (ob : ObsFnV6 W G "Aggregation::aggr_verify_child" [sysV, keyV] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log)
    (hsys : (readSystem kb).ok = 1) (hrs : R.RepSys h (readSystem kb).val sysV) :
    Heap.Extends h h' ∧ ∃ (cC cB : Call F) (cb : List UInt8) (B : BatchProof),
      cs.find? (·.name == readClaimsName) = some cC ∧ streamArg cC = some cb ∧
      cs.find? (·.name == verifyBatchName) = some cB ∧ batchArg R cB = some B ∧
      (readClaims (WireBridge.ofBytes cb)).ok = 1 ∧
      RepU64ListList h' (readClaims (WireBridge.ofBytes cb)).val r ∧
      R.BatchOk (readSystem kb).val.params.pinning B ∧
      (verifyBatchWithFloorG G 1 (readSystem kb).val B).ok = 1 ∧
      assertSameClaims (verifyBatchWithFloorG G 1 (readSystem kb).val B).claims
        (readClaims (WireBridge.ofBytes cb)).val = 1 ∧
      (∃ (bv r' : SourceValue F) (h'' : Heap F) (cs' : List (Call F)) (log' : List V6Entry),
        cB.args = [sysV, bv] ∧ R.RepSys cB.heap (readSystem kb).val sysV ∧
        R.RepBatch cB.heap B bv ∧
        ObsFnV6 W G verifyBatchName cB.args cB.heap r' h'' cs' log' ∧
        FieldArgsBounded cs' callBound ∧
        log' <:+: log ∧
        (∀ e ∈ (verifyBatchWithFloorGWithLog G 1 (readSystem kb).val B).2, e ∈ log')) ∧
      InnerSeg cs := by
  have hin : InnerSeg cs := fun c hc =>
    obsG_calls_mem_of_body innerNames_closed ob
      (body_of_check MultiStarkSource.Aggregate.Aggregation.aggr_verify_child.lookup
        (by decide +kernel) _) c hc
  rcases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_verify_child».obsG rfl ob with
    ⟨k1, idx, len, k2, cidx, clen, v3, m3, cs3, lg3, m4, cs4, lg4, cv, restV, v6, m6, cs6, lg6,
      -, -, -, -, ev3, ev4, ld5, ev6, -, rfl, rfl, hcalls, hlog⟩
  subst hcalls hlog
  have ev30 := (obsFnV6_toObsFn_of_leaf (by decide +kernel) ev3).1
  have ev40 := (obsFnV6_toObsFn_of_leafBody rfl ev4 (readClaims_body _)).1
  obtain ⟨e3, l, -, hs⟩ := L.read_byte_stream ev30 (hb.mono fun x hx => by simp [hx])
  obtain ⟨e4, cv', restV', rb, hv4, hrb, himp⟩ :=
    L.read_claims ev40 (hb.mono fun x hx => by simp [hx]) ⟨l, rfl, hs⟩
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv4
  obtain ⟨rfl, rfl⟩ := hv4
  obtain rfl := repBytes_nil hrb ld5
  obtain ⟨hcok, hcrep⟩ := himp rfl
  have hinf6 : lg6 <:+: lg3 ++ (lg4 ++ lg6) := by solve_log_infix
  obtain ⟨e6, cB, B, hfind, hbatch, hok, hvok, hasc, bv, r', h'', cs', log', hargs, hrs6, hrb6,
    hev6, hb6, hli6, hsub6⟩ :=
    verify_batch_at_segG L hmono hle ev6 (hb.mono fun x hx => by simp [hx])
      (hmono (fun x hx => by simp [hx]) hinf6 hP) hsys
      (L.repSys_mono (e3.trans e4) hrs) hcrep
  have hl3 := obs_calls_mem_of_closed leafNames_closed ev30 (by decide +kernel)
  have hl4 := obs_calls_mem_of_body leafNames_closed ev40 (readClaims_body _)
  refine ⟨e3.trans (e4.trans e6), ⟨"StarkVerifier::read_claims", [v3], m3⟩, cB, l, B, ?_,
    by simp [streamArg, streamBytes_of_stream hs], ?_, hbatch, hcok,
    repU64ListList_mono e6 hcrep, hok, hvok, hasc,
    ⟨bv, r', h'', cs', log', hargs, hrs6, hrb6, hev6, hb6, hli6.trans hinf6, hsub6⟩, hin⟩
  · rw [List.find?_cons_of_neg (by simp [readClaimsName]),
      find?_append_of_none (fun c hc => by simpa using (ne_of_leaf (hl3 c hc)).2.2.1),
      List.find?_cons_of_pos (by simp [readClaimsName])]
  · rw [List.find?_cons_of_neg (by simp [verifyBatchName]),
      find?_append_of_none (fun c hc => by simpa using (ne_of_leaf (hl3 c hc)).2.2.2.1),
      List.find?_cons_of_neg (by simp [verifyBatchName]),
      find?_append_of_none (fun c hc => by simpa using (ne_of_leaf (hl4 c hc)).2.2.2.1),
      List.find?_cons_of_neg (by simp [verifyBatchName]), hfind]

section HeapExtGTactic
open Lean Meta Elab Tactic

private def matchSnocG (e : Expr) : Option (Expr × Expr) :=
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``HAppend.hAppend, #[_, _, _, _, a, b] =>
    match b.getAppFn.constName?, b.getAppArgs with
    | some ``List.cons, #[_, v, tl] =>
      if tl.getAppFn.constName? == some ``List.nil then some (a, v) else none
    | _, _ => none
  | some ``List.append, #[_, a, b] =>
    match b.getAppFn.constName?, b.getAppArgs with
    | some ``List.cons, #[_, v, tl] =>
      if tl.getAppFn.constName? == some ``List.nil then some (a, v) else none
    | _, _ => none
  | _, _ => none

private def collectHeapEdgesG : MetaM (Array (Expr × Expr × Expr)) := do
  let lctx ← getLCtx
  let mut edges : Array (Expr × Expr × Expr) := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Oracle.ObsFnGBridge.ObsFnV6 9 then
      let args := ty.getAppArgs
      let pf ← mkAppM ``Oracle.ObsFnGBridge.obsFnG_v6_heap_extends #[d.toExpr]
      edges := edges.push (args[4]!, args[6]!, pf)
    else if ty.isAppOfArity ``Aiur.Generic.SourceSemantics.ObsFnG 14 then
      let args := ty.getAppArgs
      if args[5]!.isConstOf ``Oracle.ObsFnGBridge.v6IsOracle then
        let pf ← mkAppM ``Oracle.ObsFnGBridge.obsFnG_v6_heap_extends #[d.toExpr]
        edges := edges.push (args[9]!, args[11]!, pf)
    else if ty.isAppOfArity ``Aiur.Generic.SourceSemantics.ObsFn 10 then
      let args := ty.getAppArgs
      let pf ← mkAppM ``Aiur.Generic.SourceSemantics.ObsFn.heap_extends #[d.toExpr]
      edges := edges.push (args[6]!, args[8]!, pf)
    else if ty.isAppOfArity ``Aiur.Heap.Extends 3 then
      let args := ty.getAppArgs
      edges := edges.push (args[1]!, args[2]!, d.toExpr)
    else if ty.isAppOfArity ``Eq 3 then
      let args := ty.getAppArgs
      let eqTy := args[0]!
      if eqTy.isAppOf ``Aiur.Heap then
        let lhs := args[1]!
        let rhs := args[2]!
        edges := edges.push (lhs, rhs, ← mkAppM ``heap_extends_of_eq #[d.toExpr])
        edges := edges.push (rhs, lhs, ← mkAppM ``heap_extends_of_eq_symm #[d.toExpr])
        if let some (pre, _) := matchSnocG rhs then
          edges := edges.push (pre, lhs, ← mkAppM ``heap_extends_snoc_eq #[d.toExpr])
        if let some (pre, _) := matchSnocG lhs then
          edges := edges.push (pre, rhs, ← mkAppM ``heap_extends_snoc_eq_symm #[d.toExpr])
  return edges

private def findHeapExtChainG (t : Expr) (edges : Array (Expr × Expr × Expr))
    (isSrc : Expr → MetaM Bool) : MetaM (Option (Expr × Expr)) := do
  let initPf ← mkAppM ``Aiur.Heap.Extends.refl #[t]
  let mut visited : Array (Expr × Expr) := #[(t, initPf)]
  let mut qIdx : Nat := 0
  while qIdx < visited.size do
    let (cur, pfCur) := visited[qIdx]!
    qIdx := qIdx + 1
    if ← isSrc cur then
      return some (cur, pfCur)
    if let some (pre, val) := matchSnocG cur then
      let mut seen := false
      for (n, _) in visited do
        if n == pre then seen := true; break
      if !seen then
        let step ← mkAppM ``Aiur.Heap.Extends.snoc #[pre, val]
        let pfNew ← mkAppM ``Aiur.Heap.Extends.trans #[step, pfCur]
        visited := visited.push (pre, pfNew)
    for (u, w, ePf) in edges do
      if w == cur then
        let mut seen := false
        for (n, _) in visited do
          if n == u then seen := true; break
        if !seen then
          let pfNew ← mkAppM ``Aiur.Heap.Extends.trans #[ePf, pfCur]
          visited := visited.push (u, pfNew)
  return none

/-- Prove `Heap.Extends s t` by chaining `obsFnG_v6_heap_extends`, `ObsFn.heap_extends`,
`Heap.Extends`, heap equalities, and `Heap.Extends.snoc` steps present in the local context. -/
elab "solve_heap_extendsG" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some (src, dst) :=
    (if tgt.isAppOfArity ``Aiur.Heap.Extends 3 then
      let args := tgt.getAppArgs
      some (args[1]!, args[2]!)
    else none) | throwError "solve_heap_extendsG: target is not `Heap.Extends`, got {tgt}"
  let edges ← collectHeapEdgesG
  match ← findHeapExtChainG dst edges (fun cur => pure (cur == src) <||> withReducible (isDefEq cur src)) with
  | some (_, pf) => (← getMainGoal).assign pf
  | none => throwError "solve_heap_extendsG: no heap-extension chain from {src} to {dst}"

/-- Prove `RepAddr64 t a v` from a local `RepAddr64 h a v` by chaining `obsFnG_v6_heap_extends`,
`ObsFn.heap_extends`, `Heap.Extends`, heap equalities, and `Heap.Extends.snoc` steps in context. -/
elab "rep_addr64G" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some (t, a, v) :=
    (if tgt.isAppOfArity ``Refine.Aggr.B2M16.RepAddr64 3 then
      let args := tgt.getAppArgs
      some (args[0]!, args[1]!, args[2]!)
    else none) | throwError "rep_addr64G: target is not `RepAddr64`, got {tgt}"
  let lctx ← getLCtx
  let mut srcs : Array (Expr × Expr) := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Refine.Aggr.B2M16.RepAddr64 3 then
      let args := ty.getAppArgs
      if (args[1]! == a && args[2]! == v) ||
          (← withReducible (isDefEq args[1]! a) <&&> withReducible (isDefEq args[2]! v)) then
        srcs := srcs.push (args[0]!, d.toExpr)
  let edges ← collectHeapEdgesG
  let initPf ← mkAppM ``Aiur.Heap.Extends.refl #[t]
  let mut visited : Array (Expr × Expr) := #[(t, initPf)]
  let mut qIdx : Nat := 0
  let mut found : Option Expr := none
  while qIdx < visited.size && found.isNone do
    let (cur, pfCur) := visited[qIdx]!
    qIdx := qIdx + 1
    for (srcH, hRep) in srcs do
      if cur == srcH || (← withReducible (isDefEq cur srcH)) then
        found := some (← mkAppM ``Refine.Aggr.B2M16.RepAddr64.mono #[pfCur, hRep])
        break
    if found.isSome then break
    if let some (pre, val) := matchSnocG cur then
      let mut seen := false
      for (n, _) in visited do
        if n == pre then seen := true; break
      if !seen then
        let step ← mkAppM ``Aiur.Heap.Extends.snoc #[pre, val]
        let pfNew ← mkAppM ``Aiur.Heap.Extends.trans #[step, pfCur]
        visited := visited.push (pre, pfNew)
    for (u, w, ePf) in edges do
      if w == cur then
        let mut seen := false
        for (n, _) in visited do
          if n == u then seen := true; break
        if !seen then
          let pfNew ← mkAppM ``Aiur.Heap.Extends.trans #[ePf, pfCur]
          visited := visited.push (u, pfNew)
  match found with
  | some pf => (← getMainGoal).assign pf
  | none => throwError "rep_addr64G: no heap-extension chain to {t} for {a} / {v}"

end HeapExtGTactic

/-- **`Aggregation::aggr_load_sys(kind, ixvm_vk_addr, self_vk_addr)`** under `ObsFnV6 W G`
(oracle-free, 64-byte `B2M16`). -/
theorem load_sys_segG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) {aV aA : Addr64}
    {kindV dv da r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFnV6 W G "Aggregation::aggr_load_sys" [kindV, dv, da] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ (cK : Call F) (kb : List UInt8),
      cs.reverse.find? (·.name == readSystemName) = some cK ∧ streamArg cK = some kb ∧
      (readSystem (WireBridge.ofBytes kb)).ok = 1 ∧
      R.RepSys h' (readSystem (WireBridge.ofBytes kb)).val r ∧
      (b2m16Addr kb = aV ∨ b2m16Addr kb = aA) ∧
      ∀ c ∈ cs, c.name ∈ leafNames ∨ c.name = readSystemName := by
  have hall : ∀ c ∈ cs, c.name ∈ leafNames ∨ c.name = readSystemName :=
    obsG_calls_mem_of_body Refine.Aggr.closed_leaf_readSystem ob fun _ _ _ hp =>
      (body_of_check (L := readSystemName :: leafNames)
        MultiStarkSource.Aggregate.Aggregation.aggr_load_sys.lookup (by decide +kernel) _ _ _ _
        hp).mono fun _ h => (List.mem_cons.1 h).elim Or.inr Or.inl
  rcases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_load_sys».obsG rfl ob with
    ⟨k, sidx, slen, vb, m1, cs1, lg1, vd, mp, csP, lgP, vseg, mseg, csSeg, lgSeg,
      m7, cs7, lg7, sys, srest, -, -, ev1, evh, hseg, evs, ld, rfl, rfl, hcalls, hlog⟩
  subst hcalls hlog
  have ev10 := (obsFnV6_toObsFn_of_leaf (by decide +kernel) ev1).1
  have evh0 := (obsFnV6_toObsFn_of_leaf (by decide +kernel) evh).1
  have evs0 := (obsFnV6_toObsFn_of_leafBody rfl evs (readSystem_body _)).1
  obtain ⟨e1, l, hll, hs⟩ := L.read_byte_stream ev10 (hb.mono fun x hx => by simp [hx])
  obtain ⟨ep, hvd⟩ := bytes_to_addr_b2m16_refines (lt_of_le_of_lt hll (by decide)) hs evh0
  obtain ⟨hpin, rfl⟩ :
      (b2m16Addr l = aV ∨ b2m16Addr l = aA) ∧ mseg = mp := by
    cases hseg with
    | n0 vq m2 cs' lg' _ ev hq _ hm2 _ _ =>
      have ev0 := (obsFnV6_toObsFn_of_leaf (by decide +kernel) ev).1
      obtain ⟨hr, rfl⟩ := address64_eq_refines hvd (hdv.mono (e1.trans ep)) ev0
      have heq : b2m16Addr l = aV := by
        by_contra hne; rw [hr] at hq; simp [hne] at hq
      exact ⟨Or.inl heq, hm2⟩
    | other vq m2 cs' lg' _ ev hq _ hm2 _ _ =>
      have ev0 := (obsFnV6_toObsFn_of_leaf (by decide +kernel) ev).1
      obtain ⟨hr, rfl⟩ := address64_eq_refines hvd (hda.mono (e1.trans ep)) ev0
      have heq : b2m16Addr l = aA := by
        by_contra hne; rw [hr] at hq; simp [hne] at hq
      exact ⟨Or.inr heq, hm2⟩
  have hs' := Aiur.Library.Bytes.repByteStream_heapMono₂ _ ep hs
  obtain ⟨e7, sysV', restV, rb, hv, hrb, himp⟩ := L.read_system evs0.erase ⟨l, rfl, hs'⟩
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain rfl := repBytes_nil hrb ld
  obtain ⟨hok, hrep⟩ := himp rfl
  have hl7 := obs_calls_mem_of_body leafNames_closed evs0 (readSystem_body _)
  have hn7 : cs7.reverse.find? (·.name == readSystemName) = none :=
    List.find?_eq_none.2 fun c hc => by
      simpa using (ne_of_leaf (hl7 c (List.mem_reverse.1 hc))).2.1
  refine ⟨e1.trans (ep.trans e7), ⟨"SystemDeserialize::read_system", [vb], mseg⟩, l, ?_,
    by simp [streamArg, streamBytes_of_stream hs'], hok, hrep, hpin, hall⟩
  simp only [readSystemName] at hn7 ⊢
  simp [List.reverse_append, List.find?_append, hn7]

private theorem only_claim_okG {G : ByteOracleFn} {cv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry} {xss : U64ListList}
    (ev : ObsFnV6 W G "Aggregation::aggr_only_claim" [cv] h r h' cs log)
    (hrep : RepU64ListList h xss cv) : (AggregatePure.aggrOnlyClaim xss).ok = 1 :=
  Refine.Aggr.only_claim_ok (obsFnV6_toObsFn_of_leaf (by decide +kernel) ev).1 hrep

/-- Assemble `InnerSeg` for `ObsFnG` sub-derivations. -/
local macro "inner_segG" : tactic =>
  `(tactic| repeat (first
    | exact InnerSeg.nil
    | refine InnerSeg.append ?_ ?_
    | refine InnerSeg.cons (by dsimp only; decide +kernel) ?_
    | exact innerSeg_of_obsG (by assumption) (by decide +kernel)))

private theorem check_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {aV aA : Addr64} {kindV keyV dv da sysV vc voc : SourceValue F} {h mls mvc moc : Heap F}
    {csL csV csO rest : List (Call F)} {lgL lgV lgO log : List V6Entry}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (evL : ObsFnV6 W G "Aggregation::aggr_load_sys" [kindV, dv, da] h sysV mls csL lgL)
    (evV : ObsFnV6 W G "Aggregation::aggr_verify_child" [sysV, keyV] mls vc mvc csV lgV)
    (evO : ObsFnV6 W G "Aggregation::aggr_only_claim" [vc] mvc voc moc csO lgO)
    (hbL : FieldArgsBounded csL callBound) (hbV : FieldArgsBounded csV callBound)
    (hPV : P csV lgV) (hinfV : lgV <:+: log) (hrest : InnerSeg rest) :
    GoodG R G aV aA (⟨"Aggregation::aggr_load_sys", [kindV, dv, da], h⟩ :: (csL ++
      ⟨"Aggregation::aggr_verify_child", [sysV, keyV], mls⟩ :: (csV ++
        ⟨"Aggregation::aggr_only_claim", [vc], mvc⟩ :: (csO ++ rest)))) log := by
  obtain ⟨-, cK, kb, hK, hkb, hsys, hrs, hpin, hallL⟩ := load_sys_segG L hdv hda evL hbL
  obtain ⟨-, cC, cB, cb, B, hC, hcb, hB, hbatch, hcok, hcrep, hbok, hvok, hasc,
    ⟨bv, r', h'', cs', log', hargs, hrs6, hrb6, hev6, hb6, hli6, hsub6⟩, hinV⟩ :=
    verify_child_segG L hmono hle evV hbV hPV hsys hrs
  have hone := only_claim_okG evO hcrep
  have hinO : InnerSeg csO := innerSeg_of_obsG evO (by decide +kernel)
  refine goodG_of_split (pre := ⟨"Aggregation::aggr_load_sys", [kindV, dv, da], h⟩ :: csL)
    ?_ ?_ ?_
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [avcName]
    · rcases hallL x hx with hl | hl
      · exact (ne_of_leaf hl).1
      · rw [hl]; decide
  · intro x hx
    have hin : InnerSeg (csV ++ ⟨"Aggregation::aggr_only_claim", [vc], mvc⟩ :: (csO ++ rest)) :=
      hinV.append (InnerSeg.cons (by dsimp only; decide +kernel) (hinO.append hrest))
    intro he
    exact avcName_not_inner (he ▸ hin x hx)
  · refine ⟨cK, cC, cB, kb, cb, B, ?_, hkb, ?_, hcb, ?_, hbatch,
      ⟨verifyBatchBytesCoreG_of_steps hsys hcok (L.roundtrip hbok) hvok hasc, hone, hsys, hbok,
        ⟨_, bv, r', h'', cs', log', hargs, hrs6, hrb6, hev6, hb6, hli6.trans hinfV, hsub6,
          core_log_subset_of_steps hsys hcok (L.roundtrip hbok) hsub6⟩⟩, ?_⟩
    · rw [lastCall_split, List.reverse_cons]
      exact find?_append_some hK
    · rw [nextCall_split]
      exact find?_append_some hC
    · rw [nextCall_split]
      exact find?_append_some hB
    · rcases hpin with hp | hp
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)

private theorem cced_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {aV aA : Addr64} {kindV keyV dv da vi ai ad r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFnV6 W G "Aggregation::aggr_child_check_env_digest"
      [kindV, keyV, dv, da, vi, ai, ad] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) :
    GoodG R G aV aA cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_child_check_env_digest».obsG rfl ob <;>
    subst_vars <;>
  · refine check_goodG L hmono hle (by rep_addr64G) (by rep_addr64G)
      (by assumption) (by assumption) (by assumption)
      (hb.mono fun x hx => by simp [hx]) (hb.mono fun x hx => by simp [hx])
      ?_ ?_ (by inner_segG)
    · exact hmono (fun x hx => by simp [hx]) (by solve_log_infix) hP
    · solve_log_infix

private theorem goodG_append_fab {R : RepIface} {G : ByteOracleFn} {P : TracePred}
    {aV aA : Addr64} {l r : List (Call F)} {log : List V6Entry}
    (hmono : TracePredMono P)
    (hb : FieldArgsBounded (l ++ r) callBound) (hP : P (l ++ r) log)
    (hl : FieldArgsBounded l callBound → P l log → GoodG R G aV aA l log)
    (hr : FieldArgsBounded r callBound → P r log → GoodG R G aV aA r log) :
    GoodG R G aV aA (l ++ r) log :=
  GoodG.append
    (hl (hb.mono fun _ h => List.mem_append_left _ h)
      (hmono (fun _ h => List.mem_append_left _ h) List.infix_rfl hP))
    (hr (hb.mono fun _ h => List.mem_append_right _ h)
      (hmono (fun _ h => List.mem_append_right _ h) List.infix_rfl hP))

private theorem goodG_cons_fab {R : RepIface} {G : ByteOracleFn} {P : TracePred}
    {aV aA : Addr64} {n : String} {args : List (SourceValue F)} {h : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hmono : TracePredMono P)
    (hb : FieldArgsBounded (⟨n, args, h⟩ :: cs) callBound) (hP : P (⟨n, args, h⟩ :: cs) log)
    (hn : n ≠ avcName)
    (hcs : FieldArgsBounded cs callBound → P cs log → GoodG R G aV aA cs log) :
    GoodG R G aV aA (⟨n, args, h⟩ :: cs) log :=
  GoodG.cons hn
    (hcs (hb.mono fun _ hm => List.mem_cons_of_mem _ hm)
      (hmono (fun _ hm => List.mem_cons_of_mem _ hm) List.infix_rfl hP))

private theorem goodG_of_sub {R : RepIface} {G : ByteOracleFn} {P : TracePred}
    {aV aA : Addr64} {cs : List (Call F)} {lg log : List V6Entry}
    (hmono : TracePredMono P) (hP : P cs log)
    (hg : P cs lg → GoodG R G aV aA cs lg) (hinf : lg <:+: log) :
    GoodG R G aV aA cs log :=
  (hg (hmono (fun _ hx => hx) hinf hP)).mono_log hinf

local macro "good_segG_cced" L:term "," hm:ident "," hle:ident "," hb:ident "," hP:ident "," lg:ident : tactic =>
  `(tactic| (revert $hb $hP; repeat (first
    | (intro _ _; exact GoodG.nil _ _ _ _ _)
    | (intro hb' hP'; refine goodG_append_fab $hm hb' hP' ?_ ?_)
    | (intro hb' hP'; refine goodG_cons_fab $hm hb' hP'
        (by first | exact ne_avc_of_beq_false rfl | (dsimp only [avcName]; decide +kernel)) ?_)
    | (intro hb' hP';
        exact goodG_of_sub $hm hP'
          (fun hPs => by refine cced_goodG $L $hm $hle ?_ ?_ (by assumption) hb' hPs <;> rep_addr64G)
          (by try subst $lg; solve_log_infix))
    | (intro _ _; exact goodG_of_inner (innerSeg_of_obsG (by assumption) (by decide +kernel))))))

private theorem child_range_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {aV aA : Addr64} {key dv da vi ai ad r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFnV6 W G "Aggregation::aggr_child_range" [key, dv, da, vi, ai, ad] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) : GoodG R G aV aA cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_child_range».obsG rfl ob
  all_goals try subst cs
  all_goals good_segG_cced L, hmono, hle, hb, hP, log

private theorem bridge_cert_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {aV aA : Addr64} {sp bd cc dv da vi ai ad r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFnV6 W G "Aggregation::aggr_verify_bridge_cert"
      [sp, bd, cc, dv, da, vi, ai, ad] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) : GoodG R G aV aA cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_verify_bridge_cert».obsG rfl ob
  all_goals try subst cs
  all_goals good_segG_cced L, hmono, hle, hb, hP, log

local macro "good_segG" L:term "," hm:ident "," hle:ident "," hb:ident "," hP:ident "," lg:ident : tactic =>
  `(tactic| (revert $hb $hP; repeat (first
    | (intro _ _; exact GoodG.nil _ _ _ _ _)
    | (intro hb' hP'; refine goodG_append_fab $hm hb' hP' ?_ ?_)
    | (intro hb' hP'; refine goodG_cons_fab $hm hb' hP'
        (by first | exact ne_avc_of_beq_false rfl | (dsimp only [avcName]; decide +kernel)) ?_)
    | (intro hb' hP';
        exact goodG_of_sub $hm hP'
          (fun hPs => by refine cced_goodG $L $hm $hle ?_ ?_ (by assumption) hb' hPs <;> rep_addr64G)
          (by try subst $lg; solve_log_infix))
    | (intro hb' hP';
        exact goodG_of_sub $hm hP'
          (fun hPs => by refine child_range_goodG $L $hm $hle ?_ ?_ (by assumption) hb' hPs <;> rep_addr64G)
          (by try subst $lg; solve_log_infix))
    | (intro hb' hP';
        exact goodG_of_sub $hm hP'
          (fun hPs => by refine bridge_cert_goodG $L $hm $hle ?_ ?_ (by assumption) hb' hPs <;> rep_addr64G)
          (by try subst $lg; solve_log_infix))
    | (intro _ _; exact goodG_of_inner (innerSeg_of_obsG (by assumption) (by decide +kernel))))))

private theorem wrap_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {aV aA : Addr64} {kd dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFnV6 W G "Aggregation::aggr_wrap" [kd, dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) : GoodG R G aV aA cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_wrap».obsG rfl ob
  all_goals try subst cs
  all_goals good_segG L, hmono, hle, hb, hP, log

private theorem pair_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {aV aA : Addr64} {lk rk dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFnV6 W G "Aggregation::aggr_pair" [lk, rk, dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) : GoodG R G aV aA cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_pair».obsG rfl ob
  all_goals try subst cs
  all_goals good_segG L, hmono, hle, hb, hP, log

private theorem pair_structural_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat}
    {P : TracePred} (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {aV aA : Addr64} {lk rk dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFnV6 W G "Aggregation::aggr_pair_structural"
      [lk, rk, dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) : GoodG R G aV aA cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_pair_structural».obsG rfl ob
  all_goals try subst cs
  all_goals good_segG L, hmono, hle, hb, hP, log

private theorem discharge_binding_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat}
    {P : TracePred} (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {aV aA : Addr64} {kd dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFnV6 W G "Aggregation::aggr_discharge_binding"
      [kd, dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) : GoodG R G aV aA cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_discharge_binding».obsG rfl ob
  all_goals try subst cs
  all_goals good_segG L, hmono, hle, hb, hP, log

private theorem cross_binding_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {aV aA : Addr64} {dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFnV6 W G "Aggregation::aggr_cross_binding"
      [dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) : GoodG R G aV aA cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_cross_binding».obsG rfl ob
  all_goals try subst cs
  all_goals good_segG L, hmono, hle, hb, hP, log

private theorem catalog_join_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {aV aA : Addr64} {dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFnV6 W G "Aggregation::aggr_catalog_join"
      [dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) : GoodG R G aV aA cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_catalog_join».obsG rfl ob
  all_goals try subst cs
  all_goals good_segG L, hmono, hle, hb, hP, log

set_option maxHeartbeats 4000000 in
private theorem discharge_eval_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat}
    {P : TracePred} (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {aV aA : Addr64} {dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFnV6 W G "Aggregation::aggr_discharge_eval"
      [dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) : GoodG R G aV aA cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_discharge_eval».obsG rfl ob
  all_goals try subst cs
  all_goals good_segG L, hmono, hle, hb, hP, log

private theorem range_join_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {aV aA : Addr64} {dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFnV6 W G "Aggregation::aggr_range_join"
      [dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) : GoodG R G aV aA cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_range_join».obsG rfl ob
  all_goals try subst cs
  all_goals good_segG L, hmono, hle, hb, hP, log

private theorem range_root_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {aV aA : Addr64} {dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFnV6 W G "Aggregation::aggr_range_root"
      [dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) : GoodG R G aV aA cs log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_range_root».obsG rfl ob
  all_goals try subst cs
  all_goals good_segG L, hmono, hle, hb, hP, log

private theorem ext_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {aV aA : Addr64} {dargs : List (SourceValue F)} {h0 : Heap F}
    {sidx slen vb va sys srest venv vvc voc : SourceValue F}
    {h m1 m2 m7 menv mvc moc : Heap F}
    {cs1 cs2 cs7 csE csV csO post : List (Call F)}
    {lg1 lg2 lg7 lgE lgV lgO log : List V6Entry}
    (ev1 : ObsFnV6 W G "StarkIO::read_byte_stream" [.field 1, sidx, slen] h vb m1 cs1 lg1)
    (evA : ObsFnV6 W G "B2M16::bytes_to_addr" [vb] m1 va m2 cs2 lg2)
    (evS : ObsFnV6 W G "SystemDeserialize::read_system" [vb] m2 (.tuple [sys, srest]) m7 cs7 lg7)
    (ld : loadValue m7 srest =
      .ok (.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» "Nil" []))
    (evE : ObsFnV6 W G "Aggregation::aggr_assert_security_envelope" [sys] m7 venv menv csE lgE)
    (evV : ObsFnV6 W G "Aggregation::aggr_verify_child" [sys, .field 0] menv vvc mvc csV lgV)
    (evO : ObsFnV6 W G "Aggregation::aggr_only_claim" [vvc] mvc voc moc csO lgO)
    (hb1 : FieldArgsBounded cs1 callBound) (hbV : FieldArgsBounded csV callBound)
    (hPV : P csV lgV) (hinfV : lgV <:+: log) (hpost : GoodG R G aV aA post log) :
    GoodG R G aV aA (⟨"Aggregation::aggr_dynamic_link", dargs, h0⟩ ::
      ⟨"StarkIO::read_byte_stream", [.field 1, sidx, slen], h⟩ :: (cs1 ++
      ⟨"B2M16::bytes_to_addr", [vb], m1⟩ :: (cs2 ++
      ⟨"SystemDeserialize::read_system", [vb], m2⟩ :: (cs7 ++
      ⟨"Aggregation::aggr_assert_security_envelope", [sys], m7⟩ :: (csE ++
      ⟨"Aggregation::aggr_verify_child", [sys, .field 0], menv⟩ :: (csV ++
      ⟨"Aggregation::aggr_only_claim", [vvc], mvc⟩ :: (csO ++ post))))))) log := by
  have ev10 := (obsFnV6_toObsFn_of_leaf (by decide +kernel) ev1).1
  have evS0 := (obsFnV6_toObsFn_of_leafBody rfl evS (readSystem_body _)).1
  obtain ⟨e1, l, -, hs⟩ := L.read_byte_stream ev10 hb1
  have hs2 := Aiur.Library.Bytes.repByteStream_heapMono₂ _ (obsFnG_v6_heap_extends evA) hs
  obtain ⟨e7, sysV', restV, rb, hv, hrb, himp⟩ := L.read_system evS0.erase ⟨l, rfl, hs2⟩
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain rfl := repBytes_nil hrb ld
  obtain ⟨hsys, hrs⟩ := himp rfl
  obtain ⟨-, cC, cB, cb, B, hC, hcb, hB, hbatch, hcok, hcrep, hbok, hvok, hasc,
    ⟨bv, r', h'', cs', log', hargs, hrs6, hrb6, hev6, hb6, hli6, hsub6⟩, hinV⟩ :=
    verify_child_segG L hmono hle evV hbV hPV hsys
      (L.repSys_mono (obsFnG_v6_heap_extends evE) hrs)
  have hone := only_claim_okG evO hcrep
  have hinO : InnerSeg csO := innerSeg_of_obsG evO (by decide +kernel)
  have l1 := obs_calls_mem_of_closed leafNames_closed ev10 (by decide +kernel)
  have l2 : ∀ c ∈ cs2, c.name ∈ bytesToAddrClosedNames :=
    obsG_calls_mem_of_closed bytesToAddrClosedNames_closed evA (by decide +kernel)
  have l7 := obs_calls_mem_of_body leafNames_closed evS0 (readSystem_body _)
  have lE := obsG_calls_mem_of_body leafNames_closed evE (envelope_body _)
  have hsplit :
      (⟨"Aggregation::aggr_dynamic_link", dargs, h0⟩ ::
        ⟨"StarkIO::read_byte_stream", [.field 1, sidx, slen], h⟩ :: (cs1 ++
        ⟨"B2M16::bytes_to_addr", [vb], m1⟩ :: (cs2 ++
        ⟨"SystemDeserialize::read_system", [vb], m2⟩ :: (cs7 ++
        ⟨"Aggregation::aggr_assert_security_envelope", [sys], m7⟩ :: (csE ++
        ⟨"Aggregation::aggr_verify_child", [sys, .field 0], menv⟩ :: (csV ++
        ⟨"Aggregation::aggr_only_claim", [vvc], mvc⟩ :: (csO ++ post))))))) =
      (⟨"Aggregation::aggr_dynamic_link", dargs, h0⟩ ::
        ⟨"StarkIO::read_byte_stream", [.field 1, sidx, slen], h⟩ :: (cs1 ++
        ⟨"B2M16::bytes_to_addr", [vb], m1⟩ :: (cs2 ++
        ⟨"SystemDeserialize::read_system", [vb], m2⟩ :: (cs7 ++
        ⟨"Aggregation::aggr_assert_security_envelope", [sys], m7⟩ :: csE)))) ++
      ⟨"Aggregation::aggr_verify_child", [sys, .field 0], menv⟩ ::
        (csV ++ ⟨"Aggregation::aggr_only_claim", [vvc], mvc⟩ :: (csO ++ post)) := by
    simp [List.append_assoc]
  rw [hsplit]
  refine goodG_of_split' (pre := ⟨"Aggregation::aggr_dynamic_link", dargs, h0⟩ ::
      ⟨"StarkIO::read_byte_stream", [.field 1, sidx, slen], h⟩ :: (cs1 ++
      ⟨"B2M16::bytes_to_addr", [vb], m1⟩ :: (cs2 ++
      ⟨"SystemDeserialize::read_system", [vb], m2⟩ :: (cs7 ++
      ⟨"Aggregation::aggr_assert_security_envelope", [sys], m7⟩ :: csE))))
    ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | rfl | hx | rfl | hx | rfl | hx | rfl | hx
    · simp [avcName]
    · simp [avcName]
    · exact (ne_of_leaf (l1 x hx)).1
    · simp [avcName]
    · exact fun he => not_mem_bytesToAddrClosedNames.1 (he ▸ l2 x hx)
    · simp [avcName]
    · exact (ne_of_leaf (l7 x hx)).1
    · simp [avcName]
    · exact (ne_of_leaf (lE x hx)).1
  · exact (goodG_of_inner hinV).append
      (GoodG.cons (by simp [avcName]) ((goodG_of_inner hinO).append hpost))
  · refine ⟨⟨"SystemDeserialize::read_system", [vb], m2⟩, cC, cB, l, cb, B, ?_,
      by simp [streamArg, streamBytes_of_stream hs2], ?_, hcb, ?_, hbatch,
      ⟨verifyBatchBytesCoreG_of_steps hsys hcok (L.roundtrip hbok) hvok hasc, hone, hsys, hbok,
        ⟨_, bv, r', h'', cs', log', hargs, hrs6, hrb6, hev6, hb6, hli6.trans hinfV, hsub6,
          core_log_subset_of_steps hsys hcok (L.roundtrip hbok) hsub6⟩⟩,
      Or.inr (Or.inr ⟨⟨"Aggregation::aggr_dynamic_link", dargs, h0⟩, ?_, rfl⟩)⟩
    · rw [lastCall_split]
      have hE := find?_reverse_none (p := (·.name == readSystemName))
        fun c hc => by simpa using (ne_of_leaf (lE c hc)).2.1
      have h7 := find?_reverse_none (p := (·.name == readSystemName))
        fun c hc => by simpa using (ne_of_leaf (l7 c hc)).2.1
      simp only [List.reverse_append, List.reverse_cons, List.find?_append, List.find?_cons, hE, h7]
      simp [readSystemName]
    · rw [nextCall_split]; exact find?_append_some hC
    · rw [nextCall_split]; exact find?_append_some hB
    · rw [lastCall_split]
      have n1 := find?_reverse_none (p := fun c => c.name == loadSysName || c.name == dynLinkName)
        fun c hc => by simpa using ⟨(ne_of_leaf (l1 c hc)).2.2.2.2.1,
          (ne_of_leaf (l1 c hc)).2.2.2.2.2⟩
      have n2 := find?_reverse_none (p := fun c => c.name == loadSysName || c.name == dynLinkName)
        fun c hc => by
          simpa using ⟨fun he => not_mem_bytesToAddrClosedNames.2.1 (he ▸ l2 c hc),
            fun he => not_mem_bytesToAddrClosedNames.2.2 (he ▸ l2 c hc)⟩
      have n7 := find?_reverse_none (p := fun c => c.name == loadSysName || c.name == dynLinkName)
        fun c hc => by simpa using ⟨(ne_of_leaf (l7 c hc)).2.2.2.2.1,
          (ne_of_leaf (l7 c hc)).2.2.2.2.2⟩
      have nE := find?_reverse_none (p := fun c => c.name == loadSysName || c.name == dynLinkName)
        fun c hc => by simpa using ⟨(ne_of_leaf (lE c hc)).2.2.2.2.1,
          (ne_of_leaf (lE c hc)).2.2.2.2.2⟩
      simp only [List.reverse_append, List.reverse_cons, List.find?_append, List.find?_cons,
        n1, n2, n7, nE]
      simp [loadSysName, dynLinkName]

private theorem goodG_of_fab_sub {R : RepIface} {G : ByteOracleFn} {P : TracePred}
    {aV aA : Addr64} {sub cs : List (Call F)} {log : List V6Entry}
    (hmono : TracePredMono P) (hb : FieldArgsBounded cs callBound) (hP : P cs log)
    (hsub : ∀ x ∈ sub, x ∈ cs)
    (h : FieldArgsBounded sub callBound → P sub log → GoodG R G aV aA sub log) :
    GoodG R G aV aA sub log :=
  h (hb.mono hsub) (hmono hsub List.infix_rfl hP)

private theorem dynamic_link_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {aV aA : Addr64} {dv da vi ai ad od r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFnV6 W G "Aggregation::aggr_dynamic_link" [dv, da, vi, ai, ad, od] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) :
    GoodG R G aV aA (⟨"Aggregation::aggr_dynamic_link", [dv, da, vi, ai, ad, od], h⟩ :: cs) log := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_dynamic_link».obsG rfl ob <;>
    try subst cs
  · apply ext_goodG L hmono hle
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · exact hb.mono fun _ hx => List.mem_cons_of_mem _ (List.mem_append_left _ hx)
    · exact hb.mono fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))))))))
    · exact hmono (fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_append_left _ hx))))))))))
        (by try subst log; solve_log_infix) hP
    · try subst log; solve_log_infix
    · exact goodG_of_inner (by inner_segG)
  · apply ext_goodG L hmono hle
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · exact hb.mono fun _ hx => List.mem_cons_of_mem _ (List.mem_append_left _ hx)
    · exact hb.mono fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))))))))
    · exact hmono (fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_append_left _ hx))))))))))
        (by try subst log; solve_log_infix) hP
    · try subst log; solve_log_infix
    · refine goodG_of_fab_sub hmono hb hP
        (fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_append_right _
                (List.mem_cons_of_mem _ (List.mem_append_right _
                  (List.mem_cons_of_mem _ (List.mem_append_right _ hx))))))))))))
        fun hpost hPpost => ?_
      good_segG L, hmono, hle, hpost, hPpost, log

private theorem entry_blobG {G : ByteOracleFn} (E : EntryLeaves)
    {aidx vb dh vpd addr1 as1 w1 as2 addr2 as3 w2 astop : SourceValue F}
    {h m1 mh mpd m2 m3 m4 m5 : Heap F}
    {cs1 csh cspd c2 c3 c4 c5 : List (Call F)}
    {lg1 lgh lgpd lg2 lg3 lg4 lg5 : List V6Entry}
    (ev1 : ObsFnV6 W G "StarkIO::read_byte_stream" [.field 3, aidx, .field 144] h vb m1 cs1 lg1)
    (evh : ObsFnV6 W G "B2M16::hash" [vb] m1 dh mh csh lgh)
    (evp : ObsFnV6 W G "B2M16::pack_digest" [dh] mh vpd mpd cspd lgpd)
    (era1 : ObsFnV6 W G "Aggregation::aggr_read_address" [vb] mpd (.tuple [addr1, as1]) m2 c2 lg2)
    (eu1 : ObsFnV6 W G "ProofDeserialize::read_u64" [as1] m2 (.tuple [w1, as2]) m3 c3 lg3)
    (era2 : ObsFnV6 W G "Aggregation::aggr_read_address" [as2] m3 (.tuple [addr2, as3]) m4 c4 lg4)
    (eu2 : ObsFnV6 W G "ProofDeserialize::read_u64" [as3] m4 (.tuple [w2, astop]) m5 c5 lg5) :
    ∃ blob : List UInt8, blob.length = 144 ∧ vpd = wordsV (b2m16KeyDigest blob) ∧
      RepAddr64 m5 (allowedV64 blob) addr1 ∧ RepAddr64 m5 (allowedA64 blob) addr2 := by
  have ev10 := (obsFnV6_toObsFn_of_leaf (by decide +kernel) ev1).1
  have evh0 := (obsFnV6_toObsFn_of_leaf (by decide +kernel) evh).1
  have evp0 := (obsFnV6_toObsFn_of_leaf (by decide +kernel) evp).1
  have era10 := RefineG.StarkVerifier.drop_sym era1 (by decide +kernel)
  have eu10 := (obsFnV6_toObsFn_of_leaf (by decide +kernel) eu1).1
  have era20 := RefineG.StarkVerifier.drop_sym era2 (by decide +kernel)
  have eu20 := (obsFnV6_toObsFn_of_leaf (by decide +kernel) eu2).1
  exact Refine.Aggr.entry_blob E ev10 evh0 evp0 era10 eu10 era20 eu20

private theorem goodG_of_sub_dyn {R : RepIface} {G : ByteOracleFn} {P : TracePred}
    {aV aA : Addr64} {c : Call F} {cs : List (Call F)} {lg log : List V6Entry}
    (hmono : TracePredMono P) (hP : P (c :: cs) log)
    (hg : P cs lg → GoodG R G aV aA (c :: cs) lg) (hinf : lg <:+: log) :
    GoodG R G aV aA (c :: cs) log :=
  (hg (hmono (fun _ hx => List.mem_cons_of_mem _ hx) hinf hP)).mono_log hinf

local macro "good_segG_entry" L:term "," hm:ident "," hle:ident "," hb:ident "," hP:ident "," lg:ident : tactic =>
  `(tactic| (revert $hb $hP; repeat (first
    | (intro _ _; exact GoodG.nil _ _ _ _ _)
    | (intro hb' hP';
        exact goodG_of_sub_dyn $hm hP'
          (fun hPs => by
            refine dynamic_link_goodG $L $hm $hle ?_ ?_ (by assumption)
              (hb'.mono fun _ h => List.mem_cons_of_mem _ h) hPs <;> rep_addr64G)
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hP'; refine goodG_append_fab $hm hb' hP' ?_ ?_)
    | (intro hb' hP'; refine goodG_cons_fab $hm hb' hP'
        (by first | exact ne_avc_of_beq_false rfl | (dsimp only [avcName]; decide +kernel)) ?_)
    | (intro hb' hP';
        exact goodG_of_sub $hm hP'
          (fun hPs => by refine wrap_goodG $L $hm $hle ?_ ?_ (by assumption) hb' hPs <;> rep_addr64G)
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hP';
        exact goodG_of_sub $hm hP'
          (fun hPs => by refine pair_goodG $L $hm $hle ?_ ?_ (by assumption) hb' hPs <;> rep_addr64G)
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hP';
        exact goodG_of_sub $hm hP'
          (fun hPs => by refine pair_structural_goodG $L $hm $hle ?_ ?_ (by assumption) hb' hPs <;> rep_addr64G)
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hP';
        exact goodG_of_sub $hm hP'
          (fun hPs => by refine discharge_binding_goodG $L $hm $hle ?_ ?_ (by assumption) hb' hPs <;> rep_addr64G)
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hP';
        exact goodG_of_sub $hm hP'
          (fun hPs => by refine cross_binding_goodG $L $hm $hle ?_ ?_ (by assumption) hb' hPs <;> rep_addr64G)
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hP';
        exact goodG_of_sub $hm hP'
          (fun hPs => by refine catalog_join_goodG $L $hm $hle ?_ ?_ (by assumption) hb' hPs <;> rep_addr64G)
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hP';
        exact goodG_of_sub $hm hP'
          (fun hPs => by refine discharge_eval_goodG $L $hm $hle ?_ ?_ (by assumption) hb' hPs <;> rep_addr64G)
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hP';
        exact goodG_of_sub $hm hP'
          (fun hPs => by refine range_join_goodG $L $hm $hle ?_ ?_ (by assumption) hb' hPs <;> rep_addr64G)
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro hb' hP';
        exact goodG_of_sub $hm hP'
          (fun hPs => by refine range_root_goodG $L $hm $hle ?_ ?_ (by assumption) hb' hPs <;> rep_addr64G)
          (by exact List.IsInfix.trans (by solve_log_infix) $lg))
    | (intro _ _; exact goodG_of_inner (innerSeg_of_obsG (by assumption) (by decide +kernel))))))

set_option maxHeartbeats 4000000 in
/-- Every accepting `MultiStark::ix_aggr` execution under `ObsFnV6 W G` satisfying a downward-closed
trace predicate `P` checks every child against the 64-byte `B2M16` addresses the 144-byte allowed
blob pins, with each child's `verify_batch` sub-log embedded as an infix of the parent log. -/
theorem ix_aggr_goodG_on {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64) :
    IxAggrGoodGOn R G P := by
  intro ad od r h cs log ob hb hP
  generalize hlogAmb : log = logAmb at hP ⊢
  replace hlogAmb : log <:+: logAmb := hlogAmb ▸ List.infix_rfl
  cases MultiStarkSource.Aggregate.Obs.«MultiStark::ix_aggr».obsG rfl ob <;> subst_vars <;>
  · obtain ⟨blob, hl, had, hv, ha⟩ := entry_blobG Refine.Aggr.entryLeaves_closed
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption)
    exact ⟨blob, hl, had, by good_segG_entry L, hmono, hle, hb, hP, hlogAmb⟩

/-- **Every accepting `MultiStark::ix_aggr` execution under `ObsFnV6 W G` checks its children
against the 64-byte `B2M16` addresses the 144-byte allowed blob pins**, exposing each child's
sub-log as an infix of `log`. -/
theorem ix_aggr_goodG {R : RepIface} {G : ByteOracleFn} {fuel : Nat}
    (L : SliceLeavesG R G fuel) (hle : fuel ≤ 64) : IxAggrGoodG R G :=
  fun ob hb => ix_aggr_goodG_on (L.toOn (fun _ _ => True)) (fun _ _ _ => trivial) hle ob hb trivial

/-! ## Section 6: Headline Child Acceptance and Weak Acceptance -/

/-- Oracle-parametric twin of `Refine.Aggr.CoreAccepted`. -/
def CoreAcceptedG (G : ByteOracleFn) (n : ByteArray × ByteArray × ByteArray) : Prop :=
  verifyBatchBytesCoreG G 1
    (CompressWrapSpec.ofUInt8List n.1.data.toList)
    (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
    (CompressWrapSpec.ofUInt8List n.2.2.data.toList) = 1

/-- Oracle-parametric twin of `Refine.Aggr.ChildAcceptedInCircuit64`. -/
def ChildAcceptedInCircuitG (G : ByteOracleFn) (aV aA : Addr64)
    (n : Ix.Cert.Aggr.Recursion.ByteNode) : Prop :=
  (b2m16Addr n.1.data.toList = aV ∨ b2m16Addr n.1.data.toList = aA) ∧ CoreAcceptedG G n

private theorem checkOkG_child_accepted {R : RepIface} {G : ByteOracleFn} {aV aA : Addr64}
    {cs : List (Call F)} {log : List V6Entry} {j : Nat}
    (hok : CheckOkG R G aV aA cs log j) :
    ∃ (kb cb : List UInt8) (B : BatchProof) (childLog : List V6Entry),
      childAt R cs j = (kb, cb, R.encodeProof (pinOf kb) B) ∧
      childLog <:+: log ∧
      verifyBatchBytesCoreG G 1 (WireBridge.ofBytes kb) (WireBridge.ofBytes cb)
        (WireBridge.ofBytes (R.encodeProof (pinOf kb) B)) = 1 ∧
      (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1 (WireBridge.ofBytes kb) (WireBridge.ofBytes cb)
          (WireBridge.ofBytes (R.encodeProof (pinOf kb) B))).2, e ∈ childLog) ∧
      (b2m16Addr kb = aV ∨ b2m16Addr kb = aA ∨
        ∃ cE, lastCall (fun c => c.name == loadSysName || c.name == dynLinkName) cs j = some cE ∧
          cE.name = dynLinkName) := by
  obtain ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6,
    ⟨hcore, -, -, -, sysV, bv, r', h', cs', log', -, -, -, -, -, hli, -, hsubC⟩, hpin⟩ := hok
  exact ⟨kb, cb, B, log', by simp [childAt, h1, h2, h3, h4, h5, h6], hli, hcore, hsubC, hpin⟩

private theorem children_acceptedG_of_goodG {R : RepIface} {G : ByteOracleFn}
    {blob : List UInt8} {cs : List (Call F)} {log : List V6Entry}
    (hgood : GoodG R G (allowedV64 blob) (allowedA64 blob) cs log) :
    ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
      let n := childDec R cs i
      ∃ childLog : List V6Entry, childLog <:+: log ∧
        ((ChildAcceptedInCircuitG G (allowedV64 blob) (allowedA64 blob) n ∧
            (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1
                (CompressWrapSpec.ofUInt8List n.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog)) ∨
          (ExternalCheck cs i ∧ CoreAcceptedG G n ∧
            (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1
                (CompressWrapSpec.ofUInt8List n.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog))) ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List n.1.data.toList)
              (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog) ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List n.1.data.toList)
              (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ log) := by
  intro i hi
  obtain ⟨j, c, hidx, hc, hn⟩ := idxOf_spec (fun c : Call F => c.name == avcName) cs i hi
  obtain ⟨kb, cb, B, childLog, hchild, hli, hcore, hlogC, hpin⟩ :=
    checkOkG_child_accepted (hgood j c hc (by simpa using hn))
  have hdec : childDec R cs i =
      (⟨kb.toArray⟩, ⟨cb.toArray⟩, ⟨(R.encodeProof (pinOf kb) B).toArray⟩) := by
    simp only [childDec, checkIdx, hidx, hchild]
  dsimp only
  rw [hdec]
  have hcore' : CoreAcceptedG G
      (⟨kb.toArray⟩, ⟨cb.toArray⟩, ⟨(R.encodeProof (pinOf kb) B).toArray⟩) := by
    simpa only [CoreAcceptedG, ofUInt8List_eq_ofBytes] using hcore
  have hlogC' : ∀ e ∈ (verifyBatchBytesCoreGWithLog G 1 (CompressWrapSpec.ofUInt8List kb)
      (CompressWrapSpec.ofUInt8List cb)
      (CompressWrapSpec.ofUInt8List (R.encodeProof (pinOf kb) B))).2, e ∈ childLog := by
    simpa only [ofUInt8List_eq_ofBytes] using hlogC
  have hallChild : ∀ kind dV dA,
      ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA (CompressWrapSpec.ofUInt8List kb)
        (CompressWrapSpec.ofUInt8List cb)
        (CompressWrapSpec.ofUInt8List (R.encodeProof (pinOf kb) B))).2, e ∈ childLog :=
    fun kind dV dA _ he => hlogC' _ (aggrVerifyChildBytesGWithLog_snd_subset kind dV dA _ _ _ he)
  refine ⟨childLog, hli, ?_, hallChild, fun kind dV dA _ he => hli.subset (hallChild kind dV dA _ he)⟩
  rcases hpin with hV | hA | hE
  · exact Or.inl ⟨⟨Or.inl hV, hcore'⟩, hlogC'⟩
  · exact Or.inl ⟨⟨Or.inr hA, hcore'⟩, hlogC'⟩
  · obtain ⟨cE, hE, hEn⟩ := hE
    exact Or.inr ⟨⟨j, cE, hidx, hE, hEn⟩, hcore', hlogC'⟩

/-- **The children of an accepting `ix_aggr` execution under `ObsFnV6 W G` are accepted**, with
each child's query log extracted directly as an infix `childLog <:+: log` of the parent execution. -/
theorem ix_aggr_children_acceptedG_on {R : RepIface} {G : ByteOracleFn} {P : TracePred}
    (hG : IxAggrGoodGOn R G P)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) :
    ∃ blob : List UInt8, blob.length = 144 ∧ ad = wordsV (b2m16KeyDigest blob) ∧
      ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
        let n := childDec R cs i
        ∃ childLog : List V6Entry, childLog <:+: log ∧
          ((ChildAcceptedInCircuitG G (allowedV64 blob) (allowedA64 blob) n ∧
              (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1
                  (CompressWrapSpec.ofUInt8List n.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog)) ∨
            (ExternalCheck cs i ∧ CoreAcceptedG G n ∧
              (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1
                  (CompressWrapSpec.ofUInt8List n.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog))) ∧
          (∀ kind dV dA,
            ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List n.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog) ∧
          (∀ kind dV dA,
            ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List n.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ log) := by
  obtain ⟨blob, hlen, harg, hgood⟩ := hG ob hb hP
  exact ⟨blob, hlen, harg, children_acceptedG_of_goodG hgood⟩

/-- Oracle-parametric twin of `Refine.Aggr.ix_aggr_children_accepted64`. -/
theorem ix_aggr_children_acceptedG {R : RepIface} {G : ByteOracleFn}
    (hG : IxAggrGoodG R G)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log)
    (hb : FieldArgsBounded cs callBound) :
    ∃ blob : List UInt8, blob.length = 144 ∧ ad = wordsV (b2m16KeyDigest blob) ∧
      ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
        let n := childDec R cs i
        ∃ childLog : List V6Entry, childLog <:+: log ∧
          ((ChildAcceptedInCircuitG G (allowedV64 blob) (allowedA64 blob) n ∧
              (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1
                  (CompressWrapSpec.ofUInt8List n.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog)) ∨
            (ExternalCheck cs i ∧ CoreAcceptedG G n ∧
              (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1
                  (CompressWrapSpec.ofUInt8List n.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog))) ∧
          (∀ kind dV dA,
            ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List n.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog) ∧
          (∀ kind dV dA,
            ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List n.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ log) := by
  obtain ⟨blob, hlen, harg, hgood⟩ := hG ob hb
  exact ⟨blob, hlen, harg, children_acceptedG_of_goodG hgood⟩

private theorem checkOkG_of_goodG {R : RepIface} {G : ByteOracleFn} {aV aA : Addr64}
    {cs : List (Call F)} {log : List V6Entry} (hgood : GoodG R G aV aA cs log) {i : Nat}
    (hi : i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length) :
    ∃ (cB : Call F) (kb cb : List UInt8) (B : BatchProof),
      childDec R cs i = (⟨kb.toArray⟩, ⟨cb.toArray⟩, ⟨(R.encodeProof (pinOf kb) B).toArray⟩) ∧
      ChildFactsG R G kb cb B cB log := by
  obtain ⟨j, c, hidx, hc, hn⟩ := idxOf_spec (fun c : Call F => c.name == avcName) cs i hi
  obtain ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6, h7, -⟩ := hgood j c hc (by simpa using hn)
  exact ⟨cB, kb, cb, B, by simp [childDec, checkIdx, hidx, childAt, h1, h2, h3, h4, h5, h6], h7⟩

private theorem children_weakAcceptedG_of_goodG {R : RepIface} {G : ByteOracleFn}
    {aV aA : Addr64} {ad od r : SourceValue F} {h : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log)
    (hgood : GoodG R G aV aA cs log)
    (hChildWeak : ChildWeakBridgeG G) (W' : WeakLeafG R G) :
    ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
      let c := childDec R cs i
      ∃ (len : Nat) (childLog : List V6Entry), childLog <:+: log ∧
        (∀ kind dV' dA',
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV' dA'
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ childLog) ∧
        (∀ kind dV' dA',
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV' dA'
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ log) ∧
        (∀ kind dV' dA',
          Ix.Cert.Aggr.Recursion.CallsLogged
            (oracleTraceToLog
              (aggrVerifyChildBytesGWithLog G kind dV' dA'
                (CompressWrapSpec.ofUInt8List c.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2)
            (oracleTraceToLog log)) ∧
        (∀ k, Cryptix.CertiFRI.P3.Wire.decodeKey c.1 = some k →
          Ix.Cert.MultiStark.Pinned.keyOk k = true →
          Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
          WireBridge.keyRowWeightsMirrorOk k = true →
          Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk c.1 = true →
          Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true →
          WireBridgeG.FixedChild.verifyBatchBytesPinnedWeakOf G c.1 c.2.1 c.2.2 = true) := by
  intro i hi
  obtain ⟨cB, kb, cb, B, hdec, hcore, hone, hsys, hbok, sysV, bv, r', h', cs', log', hargs,
    hrs, hrb, hvb, hvbb, hli, -, hsubC⟩ := checkOkG_of_goodG hgood hi
  dsimp only
  rw [hdec]
  have hlogChild : ∀ kind dV' dA',
      ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV' dA'
        (CompressWrapSpec.ofUInt8List kb) (CompressWrapSpec.ofUInt8List cb)
        (CompressWrapSpec.ofUInt8List (R.encodeProof (pinOf kb) B))).2, e ∈ log' := by
    intro kind dV' dA' e he
    have heC := aggrVerifyChildBytesGWithLog_snd_subset kind dV' dA' _ _ _ he
    simp only [ofUInt8List_eq_ofBytes] at heC
    exact hsubC e heC
  have hlogParent : ∀ kind dV' dA',
      ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV' dA'
        (CompressWrapSpec.ofUInt8List kb) (CompressWrapSpec.ofUInt8List cb)
        (CompressWrapSpec.ofUInt8List (R.encodeProof (pinOf kb) B))).2, e ∈ log :=
    fun kind dV' dA' e he => hli.subset (hlogChild kind dV' dA' e he)
  refine ⟨u64ListLen (AggregatePure.aggrOnlyClaim (readClaims (WireBridge.ofBytes cb)).val).claim,
    log', hli, hlogChild, hlogParent,
    fun kind dV' dA' => obsFnG_v6_callsLogged_of_subset ob (hlogParent kind dV' dA'),
    fun k hk hkey hunseg hwt hbounds hclaim => ?_⟩
  rw [hargs] at hvb
  have hrest := W'.verify_batch_rest hvb hvbb hsys hrs hbok hrb k hk hkey
  refine hChildWeak (dV := keyDigest kb) (dA := keyDigest kb) ⟨0, ?_⟩ (by simpa using hone) rfl
    hk hkey hunseg hwt hbounds (by simpa using hclaim) hrest
  simp only [aggrVerifyChildBytesG, beq_self_eq_true, ↓reduceIte, ofUInt8List_eq_ofBytes]
  rw [show packDigest (blake3HashBytes (WireBridge.ofBytes kb)) = keyDigest kb from rfl,
    digestWordsEqNat_self]
  simpa using hcore

/-- Weak pinned acceptance of every decoded child under `IxAggrGoodGOn R G P`, together with
per-child sub-log inclusion and `CallsLogged` against the parent execution's oracle log. -/
theorem ix_aggr_children_weakAcceptedG_on {R : RepIface} {G : ByteOracleFn} {P : TracePred}
    (hG : IxAggrGoodGOn R G P)
    (hChildWeak : ChildWeakBridgeG G) (W' : WeakLeafG R G)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) :
    ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
      let c := childDec R cs i
      ∃ (len : Nat) (childLog : List V6Entry), childLog <:+: log ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ childLog) ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ log) ∧
        (∀ kind dV dA,
          Ix.Cert.Aggr.Recursion.CallsLogged
            (oracleTraceToLog
              (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List c.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2)
            (oracleTraceToLog log)) ∧
        (∀ k, Cryptix.CertiFRI.P3.Wire.decodeKey c.1 = some k →
          Ix.Cert.MultiStark.Pinned.keyOk k = true →
          Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
          WireBridge.keyRowWeightsMirrorOk k = true →
          Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk c.1 = true →
          Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true →
          WireBridgeG.FixedChild.verifyBatchBytesPinnedWeakOf G c.1 c.2.1 c.2.2 = true) := by
  obtain ⟨_, -, -, hgood⟩ := hG ob hb hP
  exact children_weakAcceptedG_of_goodG ob hgood hChildWeak W'

/-- Oracle-parametric twin of `Refine.Aggr.ix_aggr_children_weakAccepted`, additionally yielding
per-child sub-log inclusion and `CallsLogged` against the parent `ix_aggr` oracle log. -/
theorem ix_aggr_children_weakAcceptedG {R : RepIface} {G : ByteOracleFn}
    (hG : IxAggrGoodG R G)
    (hChildWeak : ChildWeakBridgeG G) (W' : WeakLeafG R G)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log)
    (hb : FieldArgsBounded cs callBound) :
    ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
      let c := childDec R cs i
      ∃ (len : Nat) (childLog : List V6Entry), childLog <:+: log ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ childLog) ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ log) ∧
        (∀ kind dV dA,
          Ix.Cert.Aggr.Recursion.CallsLogged
            (oracleTraceToLog
              (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List c.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2)
            (oracleTraceToLog log)) ∧
        (∀ k, Cryptix.CertiFRI.P3.Wire.decodeKey c.1 = some k →
          Ix.Cert.MultiStark.Pinned.keyOk k = true →
          Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
          WireBridge.keyRowWeightsMirrorOk k = true →
          Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk c.1 = true →
          Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true →
          WireBridgeG.FixedChild.verifyBatchBytesPinnedWeakOf G c.1 c.2.1 c.2.2 = true) := by
  obtain ⟨_, -, -, hgood⟩ := hG ob hb
  exact children_weakAcceptedG_of_goodG ob hgood hChildWeak W'

/-- Composed vertical slice from `SliceLeavesGOn` (`Refine.Aggr.Final.children_accepted` twin). -/
theorem children_acceptedG_on {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) :
    ∃ blob : List UInt8, blob.length = 144 ∧ ad = wordsV (b2m16KeyDigest blob) ∧
      ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
        let n := childDec R cs i
        ∃ childLog : List V6Entry, childLog <:+: log ∧
          ((ChildAcceptedInCircuitG G (allowedV64 blob) (allowedA64 blob) n ∧
              (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1
                  (CompressWrapSpec.ofUInt8List n.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog)) ∨
            (ExternalCheck cs i ∧ CoreAcceptedG G n ∧
              (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1
                  (CompressWrapSpec.ofUInt8List n.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog))) ∧
          (∀ kind dV dA,
            ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List n.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog) ∧
          (∀ kind dV dA,
            ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List n.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ log) :=
  ix_aggr_children_acceptedG_on (ix_aggr_goodG_on L hmono hle) ob hb hP

/-- Composed vertical slice from `SliceLeavesG` (`Refine.Aggr.Final.children_accepted` twin). -/
theorem children_acceptedG {R : RepIface} {G : ByteOracleFn} {fuel : Nat}
    (L : SliceLeavesG R G fuel) (hle : fuel ≤ 64)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log)
    (hb : FieldArgsBounded cs callBound) :
    ∃ blob : List UInt8, blob.length = 144 ∧ ad = wordsV (b2m16KeyDigest blob) ∧
      ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
        let n := childDec R cs i
        ∃ childLog : List V6Entry, childLog <:+: log ∧
          ((ChildAcceptedInCircuitG G (allowedV64 blob) (allowedA64 blob) n ∧
              (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1
                  (CompressWrapSpec.ofUInt8List n.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog)) ∨
            (ExternalCheck cs i ∧ CoreAcceptedG G n ∧
              (∀ e ∈ (verifyBatchBytesCoreGWithLog G 1
                  (CompressWrapSpec.ofUInt8List n.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                  (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog))) ∧
          (∀ kind dV dA,
            ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List n.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ childLog) ∧
          (∀ kind dV dA,
            ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List n.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List n.2.2.data.toList)).2, e ∈ log) :=
  ix_aggr_children_acceptedG (ix_aggr_goodG L hle) ob hb

/-- Composed weak vertical slice from `SliceLeavesGOn` (`Refine.Aggr.Final.children_weakAccepted`
twin). -/
theorem children_weakAcceptedG_on {R : RepIface} {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (L : SliceLeavesGOn R G fuel P) (hmono : TracePredMono P) (hle : fuel ≤ 64)
    (hChildWeak : ChildWeakBridgeG G) (W' : WeakLeafG R G)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log)
    (hb : FieldArgsBounded cs callBound) (hP : P cs log) :
    ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
      let c := childDec R cs i
      ∃ (len : Nat) (childLog : List V6Entry), childLog <:+: log ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ childLog) ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ log) ∧
        (∀ kind dV dA,
          Ix.Cert.Aggr.Recursion.CallsLogged
            (oracleTraceToLog
              (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List c.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2)
            (oracleTraceToLog log)) ∧
        (∀ k, Cryptix.CertiFRI.P3.Wire.decodeKey c.1 = some k →
          Ix.Cert.MultiStark.Pinned.keyOk k = true →
          Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
          WireBridge.keyRowWeightsMirrorOk k = true →
          Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk c.1 = true →
          Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true →
          WireBridgeG.FixedChild.verifyBatchBytesPinnedWeakOf G c.1 c.2.1 c.2.2 = true) :=
  ix_aggr_children_weakAcceptedG_on (ix_aggr_goodG_on L hmono hle) hChildWeak W' ob hb hP

/-- Composed weak vertical slice from `SliceLeavesG` (`Refine.Aggr.Final.children_weakAccepted`
twin). -/
theorem children_weakAcceptedG {R : RepIface} {G : ByteOracleFn} {fuel : Nat}
    (L : SliceLeavesG R G fuel) (hle : fuel ≤ 64)
    (hChildWeak : ChildWeakBridgeG G) (W' : WeakLeafG R G)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "MultiStark::ix_aggr" [ad, od] [] r h cs log)
    (hb : FieldArgsBounded cs callBound) :
    ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
      let c := childDec R cs i
      ∃ (len : Nat) (childLog : List V6Entry), childLog <:+: log ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ childLog) ∧
        (∀ kind dV dA,
          ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
              (CompressWrapSpec.ofUInt8List c.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
              (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2, e ∈ log) ∧
        (∀ kind dV dA,
          Ix.Cert.Aggr.Recursion.CallsLogged
            (oracleTraceToLog
              (aggrVerifyChildBytesGWithLog G kind dV dA
                (CompressWrapSpec.ofUInt8List c.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.1.data.toList)
                (CompressWrapSpec.ofUInt8List c.2.2.data.toList)).2)
            (oracleTraceToLog log)) ∧
        (∀ k, Cryptix.CertiFRI.P3.Wire.decodeKey c.1 = some k →
          Ix.Cert.MultiStark.Pinned.keyOk k = true →
          Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
          WireBridge.keyRowWeightsMirrorOk k = true →
          Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk c.1 = true →
          Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true →
          WireBridgeG.FixedChild.verifyBatchBytesPinnedWeakOf G c.1 c.2.1 c.2.2 = true) :=
  ix_aggr_children_weakAcceptedG (ix_aggr_goodG L hle) hChildWeak W' ob hb

/-! ## Section 7: Direct Child-Verifier Observation (`FixedVerifier` Lift) -/

/-- Oracle-parametric twin of `Refine.Aggr.ChildBatch`, recording query-log inclusion into `log`
whenever `fuel ≤ 64`. -/
def ChildBatchGF (G : ByteOracleFn) (fuel : Nat) (kb cb : ByteArray) (h : Heap F)
    (r : SourceValue F) (log : List V6Entry) : Prop :=
  let k := WireBridge.ofBytes kb.data.toList
  let c := WireBridge.ofBytes cb.data.toList
  (readClaims c).ok = 1 ∧ RepU64ListList h (readClaims c).val r ∧
  ∃ (B : BatchProof) (pb : ByteArray),
    Refine.ProofDes.BatchProofOk (readSystem k).val.params.pinning B ∧
    (verifyBatchWithFloorGF G fuel 1 (readSystem k).val B).ok = 1 ∧
    assertSameClaims (batchClaims B.headers) (readClaims c).val = 1 ∧
    readBatchProof (readSystem k).val.params.pinning (WireBridge.ofBytes pb.data.toList) =
      { ok := 1, val := B, rest := .nil } ∧
    verifyBatchBytesCoreGF G fuel 1 k c (WireBridge.ofBytes pb.data.toList) = 1 ∧
    (fuel ≤ 64 →
      ∀ e ∈ (verifyBatchBytesCoreGWithLog G 1 k c (WireBridge.ofBytes pb.data.toList)).2, e ∈ log)

/-- Oracle-parametric twin of `Refine.Aggr.ChildObserved`. -/
def ChildObservedGF (G : ByteOracleFn) (fuel : Nat) (kb : ByteArray) (h : Heap F)
    (r : SourceValue F) (log : List V6Entry) : Prop :=
  ∃ cb : ByteArray, cb.size ≤ 8 * callBound + 7 ∧
    (readClaimsLax (WireBridge.ofBytes cb.data.toList)).ok = 1 ∧
    (readClaimsLax (WireBridge.ofBytes cb.data.toList)).rest = .nil ∧
    RepU64ListList h (readClaimsLax (WireBridge.ofBytes cb.data.toList)).val r ∧
    (cb.size < 2 ^ 35 → ChildBatchGF G fuel kb cb h r log)

/-- Oracle-parametric twin of `Refine.Aggr.verify_child_observedF`. -/
theorem verify_child_observedGF {G : ByteOracleFn} {fuel : Nat} {P : TracePred}
    (V : VerifyBatchAtLeafG G fuel P) (hmono : TracePredMono P)
    {kb : ByteArray} {sv key r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_verify_child" [sv, key] h r h' cs log)
    (hb : FieldArgsBounded cs callBound)
    (hsys : (readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1)
    (hrs : Refine.RepSys h (readSystem (WireBridge.ofBytes kb.data.toList)).val sv)
    (hsamp : P cs log) :
    Heap.Extends h h' ∧ ChildObservedGF G fuel kb h' r log := by
  rcases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_verify_child».obsG rfl ob with
    ⟨k1, idx, len, k2, cidx, clen, v3, m3, cs3, lg3, m4, cs4, lg4, cv, restV, v6, m6, cs6, lg6,
      -, -, -, -, ev3, ev4, ld5, ev6, -, rfl, rfl, hcalls, hlog⟩
  subst hcalls hlog
  have ev30 := (obsFnV6_toObsFn_of_leaf (by decide +kernel) ev3).1
  have ev40 := (obsFnV6_toObsFn_of_leafBody rfl ev4 (readClaims_body _)).1
  obtain ⟨e3, l, hl, hs⟩ := Refine.Outer.read_byte_stream_bounded ev30
    (hb.mono fun x hx => by simp [hx])
  obtain ⟨e4, hc, cv', restV', ht, hrep, hr⟩ :=
    read_claims_refines_lax ev40 (show RepBytes m3 (WireBridge.ofBytes l) v3 from ⟨l, rfl, hs⟩)
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht
  obtain ⟨rfl, rfl⟩ := ht
  have hnil := nil_of_load hr ld5
  have ext := obsFnG_v6_heap_extends ev6
  have hout := repU64ListList_mono ext hrep
  let cb : ByteArray := ⟨l.toArray⟩
  have hsize : cb.size = l.length := by simp [cb, ByteArray.size]
  have heq : cb.data.toList = l := by simp [cb]
  refine ⟨e3.trans (e4.trans ext), cb, hsize ▸ hl, by rw [heq]; exact hc,
    by rw [heq]; exact hnil, by rw [heq]; exact hout, ?_⟩
  intro small
  rw [hsize] at small
  have hcl := Refine.SysDes.readClaims_of_lax hc hnil small
  have hct := claimsTotalOk_of_readClaimsLax hc hnil small
  obtain ⟨hsok, hood, hs2, htl, hcap⟩ := readSystem_extra_ok hsys
  obtain ⟨i, rfl⟩ : ∃ i, idx = .field i := by
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_batch_at».obsG rfl ev6 with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hadd, _⟩
    cases idx <;> simp [evalBinOp] at hadd ⊢
  have hinf6 : lg6 <:+: lg3 ++ (lg4 ++ lg6) := by solve_log_infix
  obtain ⟨-, -, B, hw, hv, hsame, hlogB⟩ := V.verify_batch_atG
    (Refine.repSys_mono (e3.trans e4) hrs) hsok hood hs2 htl hcap hrep hct ev6
    (hb.mono fun x hx => by simp [hx]) (hmono (fun x hx => by simp [hx]) hinf6 hsamp)
  rw [← hcl] at hc hct hsame hout
  obtain ⟨pb, hrb, hbv⟩ := verifyBatchBytesCoreGF_of_accept hsys hc hw hv hsame hct.toShort
  rw [verifyBatchWithFloorGF_claims_eq hv] at hsame
  unfold ChildBatchGF
  rw [heq]
  refine ⟨hc, hout, B, pb, hw, hv, hsame, hrb, hbv, fun hle e he => ?_⟩
  rw [verifyBatchBytesCoreGWithLog_snd_of_steps hsys hc hrb] at he
  exact hinf6.subset (hlogB hle e he)

/-- Single-claim length specialization (`Refine.Aggr.ChildObserved.single` twin). -/
theorem ChildObservedGF.single {G : ByteOracleFn} {fuel : Nat} {kb : ByteArray}
    {h : Heap F} {r : SourceValue F} {log : List V6Entry}
    (seen : ChildObservedGF G fuel kb h r log) :
    ∃ cb : ByteArray, cb.size ≤ 8 * callBound + 7 ∧
      (readClaimsLax (WireBridge.ofBytes cb.data.toList)).ok = 1 ∧
      (readClaimsLax (WireBridge.ofBytes cb.data.toList)).rest = .nil ∧
      RepU64ListList h (readClaimsLax (WireBridge.ofBytes cb.data.toList)).val r ∧
      ∀ c, (readClaimsLax (WireBridge.ofBytes cb.data.toList)).val = .cons c .nil →
        u64ListLen c ≤ 18 →
          cb.size = 16 + 8 * u64ListLen c ∧ ChildBatchGF G fuel kb cb h r log := by
  obtain ⟨cb, size, ok, rest, rep, batch⟩ := seen
  refine ⟨cb, size, ok, rest, rep, fun c one width => ?_⟩
  have len : cb.size = 16 + 8 * u64ListLen c := by
    simpa only [Array.length_toList, ByteArray.size] using
      Refine.Aggr.single_claim_length ok rest one
  exact ⟨len, batch (by omega)⟩

/-! ## Section 8: Fixed-Key Dispatch Lift (`FixedDispatchG`) -/

private theorem transferFixedLeafG {s : Source F} {G : ByteOracleFn} {name : String}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (shared : Refine.Aggr.FixedDispatch.checkLeaf s = true)
    (mem : name ∈ Refine.Aggr.FixedDispatch.leafHelpers)
    (ob : ObsFnV6 s.world G name args h r h' cs log) :
    ObsFnV6 W G name args h r h' cs log :=
  obsFnG_of_sharedCalls shared (List.mem_append_left _ mem) ob

private theorem transferFixedSourceG {s : Source F} {G : ByteOracleFn} {name : String}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (shared : Refine.StarkVerifier.FixedSource.check s = true)
    (mem : name ∈ Refine.StarkVerifier.FixedSource.roots)
    (ob : ObsFnV6 s.world G name args h r h' cs log) :
    ObsFnV6 W G name args h r h' cs log :=
  obsFnG_of_sharedCalls shared (List.mem_append_left _ mem) ob

/-- Oracle-parametric twin of `Refine.Aggr.FixedDispatch.BatchObs`, tracking the sub-log
`bl <:+: log` of `FixedIxvmKey::verify_batch_at_fixed`. -/
def BatchObsG (s : Source F) (G : ByteOracleFn) (dv : SourceValue F) (cb : ByteArray)
    (r : SourceValue F) (h h' : Heap F) (cs : List (Call F)) (log : List V6Entry) : Prop :=
  ∃ (u : SourceValue F) (a m : Heap F) (i n : F) (ds readers bs : List (Call F))
    (dl bl : List V6Entry),
    ObsFnV6 s.world G "FixedIxvmKey::assert_vk_digest" [dv] h u a ds dl ∧
    Heap.Extends a m ∧
    RepU64ListList m (readClaimsLax (WireBridge.ofBytes cb.data.toList)).val r ∧
    ObsFnV6 s.world G "FixedIxvmKey::verify_batch_at_fixed" [.field i, .field n, r]
      m (.field 1) h' bs bl ∧
    FieldArgsBounded bs callBound ∧ bs ⊆ cs ∧ bl <:+: log ∧
    cs = ⟨"FixedIxvmKey::assert_vk_digest", [dv], h⟩ :: (ds ++ readers ++
      ⟨"FixedIxvmKey::verify_batch_at_fixed", [.field i, .field n, r], m⟩ :: bs)

/-- Oracle-parametric twin of `Refine.Aggr.FixedDispatch.verify_child_fixed`. -/
theorem verify_child_fixedG {s : Source F} {G : ByteOracleFn}
    {dv key r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (lookup : s.program.sourceFunction? "Aggregation::aggr_verify_child_fixed" =
      some (Refine.Aggr.FixedDispatch.closureOf
        Refine.Aggr.FixedDispatch.Code.Aggregation.aggr_verify_child_fixed))
    (shared : Refine.Aggr.FixedDispatch.checkLeaf s = true)
    (ob : ObsFnV6 s.world G "Aggregation::aggr_verify_child_fixed" [dv, key] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ cb : ByteArray, cb.size ≤ 8 * callBound + 7 ∧
      (readClaimsLax (WireBridge.ofBytes cb.data.toList)).ok = 1 ∧
      (readClaimsLax (WireBridge.ofBytes cb.data.toList)).rest = .nil ∧
      RepU64ListList h' (readClaimsLax (WireBridge.ofBytes cb.data.toList)).val r ∧
      BatchObsG s G dv cb r h h' cs log := by
  have extAll := obsFnG_v6_heap_extends ob
  rcases Refine.Aggr.FixedDispatchG.Paths.«Aggregation::aggr_verify_child_fixed».obsG
      lookup rfl ob with
    ⟨u, a, ds, dl, k1, idx, len, k2, ci, cn, v, b, ss, sl, m, rs, rl, claims, rest,
      z, d, bs, bl, digest, ty, pair, -, -, stream, read, ld, batch, rfl, rfl, rfl, rfl, rfl⟩
  simp only [Generic.Ty.subst, Generic.Ty.toCore, List.map_cons, List.map_nil] at ty
  obtain ⟨i, n, he⟩ := Refine.Outer.hint_pair_fields (w := s) ty
  have eq := he.symm.trans pair
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at eq
  obtain ⟨rfl, rfl⟩ := eq
  have stream0 := (obsFnV6_toObsFn_of_leaf (by decide +kernel)
    (transferFixedLeafG shared (by decide +kernel) stream)).1
  have read0 := (obsFnV6_toObsFn_of_leafBody rfl
    (transferFixedLeafG shared (by decide +kernel) read) (readClaims_body _)).1
  obtain ⟨ext₁, l, size, bytes⟩ := Refine.Outer.read_byte_stream_bounded stream0
    (hb.mono fun x hx => by simp [hx])
  obtain ⟨ext₂, ok, _, _, hv, row, tail⟩ :=
    read_claims_refines_lax read0 (show RepBytes b (WireBridge.ofBytes l) v from ⟨l, rfl, bytes⟩)
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  have stop := nil_of_load tail ld
  let cb : ByteArray := ⟨l.toArray⟩
  have hsize : cb.size = l.length := by simp [cb, ByteArray.size]
  have heq : cb.data.toList = l := by simp [cb]
  refine ⟨extAll, cb, hsize ▸ size, by rw [heq]; exact ok, by rw [heq]; exact stop,
    by rw [heq]; exact repU64ListList_mono (obsFnG_v6_heap_extends batch) row,
    u, a, m, i, n, ds,
    ⟨"StarkIO::read_byte_stream", [.field 2, ci, cn], a⟩ ::
      (ss ++ ⟨"StarkVerifier::read_claims", [v], b⟩ :: rs), bs, dl, bl,
    digest, ext₁.trans ext₂, by rw [heq]; exact row, batch,
    hb.mono fun x hx => by simp [hx], fun x hx => by simp [hx], by solve_log_infix, ?_⟩
  simp only [List.append_assoc, List.cons_append]

/-- Oracle-parametric twin of `Refine.Aggr.FixedBatch.entry`, exposing the
`FixedIxvmKey::verify_batch_fixed` sub-derivation with sub-log `lv <:+: log`. -/
theorem fixed_batch_entryG {s : Source F} {G : ByteOracleFn}
    {dv r : SourceValue F} {cb : ByteArray} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (checked : Refine.Aggr.FixedBatch.check s = true)
    (shared : Refine.StarkVerifier.FixedSource.check s = true)
    (ob : BatchObsG s G dv cb r h h' cs log) :
    ∃ (B : BatchProof) (bv found : SourceValue F) (m t : Heap F)
      (vc sc : List (Call F)) (lv : List V6Entry),
      Refine.ProofDes.BatchProofOk 1 B ∧ Refine.RepBatch m B bv ∧
      ObsFnV6 s.world G "FixedIxvmKey::verify_batch_fixed" [bv] m found t vc lv ∧
      FieldArgsBounded vc callBound ∧ vc ⊆ cs ∧ lv <:+: log ∧
      ObsFn W "StarkVerifier::assert_same_claims" [found, r] t (.field 1) h' sc ∧
      Heap.Extends h m ∧ Heap.Extends m t ∧
      RepU64ListList t (readClaimsLax (WireBridge.ofBytes cb.data.toList)).val r ∧
      (∀ X, RepU64ListList t X found →
        h' = t ∧ assertSameClaims X (readClaimsLax (WireBridge.ofBytes cb.data.toList)).val = 1 ∧
        X = (readClaimsLax (WireBridge.ofBytes cb.data.toList)).val) := by
  obtain ⟨_, _, a, i, n, _, _, bs, _, bl, digest, ext, rows, batch, bound, sub, hli, _⟩ := ob
  rcases Refine.Aggr.FixedDispatchG.Paths.«FixedIxvmKey::verify_batch_at_fixed».obsG
      (Refine.Aggr.FixedBatch.lookups checked).1 rfl batch with
    ⟨m, rc, rl, bv, stop, _, found, t, vc, lv, _, _, sc, sl,
      read, add, pos, ver, same, rfl, _, rfl, calls, hlogB⟩
  have read0 := (obsFnV6_toObsFn_of_leaf (by decide +kernel)
    (transferFixedSourceG shared (by decide +kernel) read)).1
  have same0 := (obsFnV6_toObsFn_of_leaf (by decide +kernel)
    (transferFixedSourceG shared (by decide +kernel) same)).1
  obtain ⟨e, B, _, ok, rep, ret⟩ := Refine.ProofDes.read_batch_shape_rep
    (pin := 1) (i := i) (by unfold Canon; decide) read0.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ret
  obtain ⟨rfl, -⟩ := ret
  have subV : vc ⊆ bs := fun x hx => by rw [calls]; simp [hx]
  have hliV : lv <:+: bl := by rw [hlogB]; solve_log_infix
  have e' := obsFnG_v6_heap_extends ver
  have row := repU64ListList_mono (e.trans e') rows
  refine ⟨B, bv, found, m, t, vc, sc, lv, ok, rep, ver, bound.mono subV,
    fun x hx => sub (subV hx), hliV.trans hli, same0,
    (obsFnG_v6_heap_extends digest).trans (ext.trans e), e', row, ?_⟩
  intro X hx
  obtain ⟨eq, yes, _⟩ := Refine.Mmcs.assert_same_claims_refines same0.erase hx row
  exact ⟨eq, yes, (CompressWrapSpec.assertSameClaims_eq_one_iff _ _).mp yes⟩

/-- Callback interface for `FixedIxvmKey::verify_batch_fixed` under `ObsFnV6 s.world G` against a
pinned system `S` with `S.params.pinning = 1` (to be discharged by lifting `FixedShard` /
`FixedBatch` in a subsequent step). -/
structure VerifyBatchFixedLeafG (s : Source F) (G : ByteOracleFn) (fuel : Nat) (S : SysKey)
    (P : TracePred) : Prop where
  verify_batch_fixedG : ∀ {B : BatchProof} {bv found : SourceValue F} {m t : Heap F}
      {vc : List (Call F)} {lv : List V6Entry},
    Refine.ProofDes.BatchProofOk 1 B →
    Refine.RepBatch m B bv →
    ClaimsTotalOk (batchClaims B.headers) (2 ^ 32) →
    ObsFnV6 s.world G "FixedIxvmKey::verify_batch_fixed" [bv] m found t vc lv →
    FieldArgsBounded vc callBound → P vc lv →
    (verifyBatchWithFloorGF G fuel 1 S B).ok = 1 ∧
      RepU64ListList t (verifyBatchWithFloorGF G fuel 1 S B).claims found ∧
      (fuel ≤ 64 → ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 S B).2, e ∈ lv)

/-- Oracle-parametric observation of `Aggregation::aggr_verify_child_fixed`, reusing
`FixedDispatchG.Paths.«Aggregation::aggr_verify_child_fixed»` and
`FixedDispatchG.Paths.«FixedIxvmKey::verify_batch_at_fixed»` and isolating the fixed-key shard
loop behind `VerifyBatchFixedLeafG`. -/
theorem verify_child_fixed_observedGF {s : Source F} {G : ByteOracleFn} {fuel : Nat}
    {P : TracePred} {kb : ByteArray} {dv key r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (lookup : s.program.sourceFunction? "Aggregation::aggr_verify_child_fixed" =
      some (Refine.Aggr.FixedDispatch.closureOf
        Refine.Aggr.FixedDispatch.Code.Aggregation.aggr_verify_child_fixed))
    (leafOk : Refine.Aggr.FixedDispatch.checkLeaf s = true)
    (batchOk : Refine.Aggr.FixedBatch.check s = true)
    (shared : Refine.StarkVerifier.FixedSource.check s = true)
    (hsys : (readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1)
    (hpin1 : (readSystem (WireBridge.ofBytes kb.data.toList)).val.params.pinning = 1)
    (V : VerifyBatchFixedLeafG s G fuel (readSystem (WireBridge.ofBytes kb.data.toList)).val P)
    (hmono : TracePredMono P)
    (ob : ObsFnV6 s.world G "Aggregation::aggr_verify_child_fixed" [dv, key] h r h' cs log)
    (hb : FieldArgsBounded cs callBound) (hsamp : P cs log)
    (hcl : ∀ {B : BatchProof} {bv found : SourceValue F} {m t : Heap F}
        {vc : List (Call F)} {lv : List V6Entry},
      Refine.RepBatch m B bv →
      ObsFnV6 s.world G "FixedIxvmKey::verify_batch_fixed" [bv] m found t vc lv →
      RepU64ListList t (batchClaims B.headers) found) :
    Heap.Extends h h' ∧ ChildObservedGF G fuel kb h' r log := by
  obtain ⟨ext, cb, hsize, hok, hrest, hrep, hbo⟩ := verify_child_fixedG lookup leafOk ob hb
  refine ⟨ext, cb, hsize, hok, hrest, hrep, ?_⟩
  intro small
  have hsmallL : cb.data.toList.length < 2 ^ 35 := by
    rw [Array.length_toList]
    exact small
  have hclEq := Refine.SysDes.readClaims_of_lax hok hrest hsmallL
  have hct := claimsTotalOk_of_readClaimsLax hok hrest hsmallL
  obtain ⟨B, bv, found, m, t, vc, sc, lv, hBok1, hrepB, hver, hbv, hsubV, hliV, _, _, _, _, hsameOf⟩ :=
    fixed_batch_entryG batchOk shared hbo
  obtain ⟨-, hsame1, -⟩ := hsameOf (batchClaims B.headers) (hcl hrepB hver)
  have hBtotal : ClaimsTotalOk (batchClaims B.headers) (2 ^ 32) :=
    Refine.StarkVerifier.claimsTotalOk_of_same hsame1 hct
  obtain ⟨hvok, hrfound, hlogV⟩ := V.verify_batch_fixedG hBok1 hrepB hBtotal hver hbv
    (hmono hsubV hliV hsamp)
  obtain ⟨-, hsame2, -⟩ := hsameOf _ hrfound
  rw [← hclEq] at hok hct hsame2 hrep
  have hBok : Refine.ProofDes.BatchProofOk
      (readSystem (WireBridge.ofBytes kb.data.toList)).val.params.pinning B := by
    rw [hpin1]; exact hBok1
  obtain ⟨pb, hrb, hbvCore⟩ :=
    verifyBatchBytesCoreGF_of_accept hsys hok hBok hvok hsame2 hct.toShort
  rw [verifyBatchWithFloorGF_claims_eq hvok] at hsame2
  refine ⟨hok, hrep, B, pb, hBok, hvok, hsame2, hrb, hbvCore, fun hle e he => ?_⟩
  rw [verifyBatchBytesCoreGWithLog_snd_of_steps hsys hok hrb] at he
  exact hliV.subset (hlogV hle e he)

/-! ## Section 9: Axiom Audits -/

/-- info: 'RefineG.AggrSlice.verify_child_observedGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_child_observedGF

/-- info: 'RefineG.AggrSlice.ix_aggr_goodG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ix_aggr_goodG

/-- info: 'RefineG.AggrSlice.ix_aggr_children_acceptedG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ix_aggr_children_acceptedG

/-- info: 'RefineG.AggrSlice.ix_aggr_children_weakAcceptedG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ix_aggr_children_weakAcceptedG

/-- info: 'RefineG.AggrSlice.verify_child_fixed_observedGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_child_fixed_observedGF

end RefineG.AggrSlice
