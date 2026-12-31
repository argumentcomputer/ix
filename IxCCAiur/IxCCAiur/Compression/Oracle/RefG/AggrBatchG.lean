import IxCCAiur.Compression.Oracle.Wb.CoreSpecG
import IxCCAiur.Compression.Refine.StarkVerifier.SharedSource
import IxCCAiur.Compression.Oracle.ObsFnGBridge
import IxCCAiur.Compression.Oracle.LenientMirrorG
import IxCCAiur.Compression.Oracle.CallsLogBase
import IxCCAiur.Compression.Refine.StarkVerifier.BatchBoundsProof
import IxCCAiur.Compression.Refine.Aggr.FixedVerifier
import Ix.Cert.MultiStarkSource.WorldTransfer

/-! Shared batch decoding, proof bounds and observation transfer for the
narrow recursion verifier and aggregation. They use no aggregation entry,
dynamic-link callback or preparation of the fixed-key aggregation program. -/

set_option autoImplicit false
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

end RefineG.AggrSlice
