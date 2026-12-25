import IxCCAiur.Compression.Oracle.Wb.TranscriptG
import IxCCAiur.Compression.WireBridge.Runnable
import IxCCAiur.Compression.WireBridge.MmcsPath
import CryptixProofs.CertiFRI.P3.ByteLinkPinned

/-! # Oracle-Parametric Accept Spine (`WireBridgeG.AcceptG`)

Lifts every oracle-touching declaration (referencing the oracle-parameterized verifier mirror in
`CompressWrapPureG`, `challenger3V6Batch`, `v6InputMmcs`, or `v6FriMmcs`) across the six acceptance
modules of `WireBridge`:

1. `WireBridge.Accept` (`verifyRootBytesWithFloorG_assertClaims`, `verifyBatchWithFloorG_claims`,
   `verifyBatchWithFloorG_parts`, `verifyBatchWithFloorG_shards`, `verifyBatchBytesPinnedOf`,
   `verifyBatchBytesPinnedQOf`, `verifyBatchBytesPinnedOf_of_rootG`,
   `verifyBatchBytesPinnedQOf_of_rootG`),
2. `WireBridge.AcceptCore` (`verifyShardG_ood`, `constraintsOk_of_verifyShardG`),
3. `WireBridge.AcceptShard` (`shardOkPinned_of_verifyShardG`),
4. `WireBridge.AcceptBatch` (`verifyShardsG_at`, `batchChallengesG_pinned`, `zOfG`, `lcOfG`,
   `verifyBatchPinnedOf_of_parts`, `profile_verifyBatchPinnedOf`,
   `profile_verifyBatchPinnedOfWith`, `ShardObligationsQG`, `BatchObligationsQG`,
   `ShardObligationsG`, `BatchObligationsG`, `verifyBatchPinnedOfWith_of_rootG`,
   `verifyBatchPinnedOf_of_rootG`, `verifyBatchBytesPinnedOf_of_obligationsG`,
   `verifyBatchBytesPinnedQOf_of_obligationsG`),
5. `WireBridge.Residual` (`verifyBatchWithFloorG_total`, `verifyShardWithFloorG_lastAcc`,
   `verifyShardsG_lastAcc`, `residual_of_rootG`),
6. `WireBridge.Runnable` (`shardStateG`, `shardClaimsG`, `RunnableShardQG`, `RunnableChecksQG`,
   `RunnableShardG`, `RunnableChecksG`, `RunnableShardG.toQ`, `RunnableChecksG.toQ`, `PcsRunAllG`,
   `pins_fixedActive_of_rootG`, `verifyBatchBytesPinnedQOf_of_runnableG`,
   `verifyBatchBytesPinnedOf_of_runnableG`).

Every hash-free definition and lemma is reused directly from `WireBridge`, `CompressWrapSpec`, and
`CompressWrapCoreSpecG`. Minimal `G`-lifted internal helpers from `Decoders`, `Canonical`,
`MmcsCanonical`, `RowBudget`, `Compose`, `ComposePolicy`, `FixedActive`, `PrepAlign`, and
`PcsBridge` are kept `private` (and the shared MMCS/challenger/PCS-run abbreviations live under
`WireBridgeG.AcceptG`) so this module compiles standalone and imports cleanly alongside sibling
oracle-bridge modules without declaration-name collisions.
-/

set_option autoImplicit false

namespace WireBridgeG

open StarkWire CompressWrapPure CompressWrapSpec CompressWrapPureG CompressWrapCoreSpecG WireBridge
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

namespace AcceptG

/-- Oracle-parameterized `Cryptix.CertiFRI.P3.v6InputMmcs` for domain `.v6Batch`. -/
abbrev v6InputMmcsOf (G : ByteOracleFn) : Mmcs Goldilocks Digest :=
  prunedMmcs (ByteOracle.baseHasherOf .v6Batch G)

/-- Oracle-parameterized `Cryptix.CertiFRI.P3.v6FriMmcs` for domain `.v6Batch`. -/
abbrev v6FriMmcsOf (G : ByteOracleFn) : Mmcs GoldilocksExt3 Digest :=
  prunedMmcs (ByteOracle.ext3HasherOf .v6Batch G)

/-- Oracle-parameterized `Cryptix.CertiFRI.P3.challenger3V6Batch` for domain `.v6Batch`. -/
abbrev challenger3V6BatchOf (G : ByteOracleFn) :
    Challenger Cryptix.CertiFRI.P3.ChallengerState Goldilocks GoldilocksExt3 Digest :=
  ByteOracle.challengerOf .v6Batch G

/-- Oracle-parameterized `WireBridge.pcsChallenges`. -/
abbrev pcsChallengesOf (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) : TensorChallenges GoldilocksExt3 :=
  transcriptFromTensor (ByteOracle.challengerOf .v6Batch G) s params (claimShape claims)
    (claimValues claims) proof

/-- Oracle-parameterized `WireBridge.PcsRun`, scoped to `WireBridgeG.AcceptG` to avoid colliding
with sibling PCS-bridge modules. -/
structure PcsRunOf (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) : Prop where
  powOk : (pcsChallengesOf G s params claims proof).powOk = true
  input : inputChecks (v6InputMmcsOf G) params (claimShape claims) (claims.map (·.commitment))
    proof.inputOpenings (pcsChallengesOf G s params claims proof).indices = true
  queries : (pcsResults params claims proof (pcsChallengesOf G s params claims proof)).all (·.ok)
    = true
  commits : commitChecks (v6FriMmcsOf G) params.numQueries
    (logMaxHeight params.logBlowup (claimShape claims)) (numRounds params (claimShape claims))
    proof.commitPhaseCommits proof.commitPhaseOpenings
    (pcsChallengesOf G s params claims proof).indices
    ((pcsResults params claims proof (pcsChallengesOf G s params claims proof)).map (·.rows))
    = true

theorem v6InputMmcsOf_keyedDigest :
    v6InputMmcsOf Encoding.keyedDigest = v6InputMmcs := by
  unfold v6InputMmcsOf v6InputMmcs
  rw [ByteOracle.baseHasherOf_keyedDigest]

theorem v6FriMmcsOf_keyedDigest :
    v6FriMmcsOf Encoding.keyedDigest = v6FriMmcs := by
  unfold v6FriMmcsOf v6FriMmcs
  rw [ByteOracle.ext3HasherOf_keyedDigest]

theorem challenger3V6BatchOf_keyedDigest :
    challenger3V6BatchOf Encoding.keyedDigest = challenger3V6Batch :=
  rfl

end AcceptG

/-! ## Private `0`/`1` invariants and standalone helpers -/

private theorem ite_nat_01 {c : Prop} [Decidable c] {a b : Nat}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) : (if c then a else b) = 0 ∨ (if c then a else b) = 1 := by
  split <;> assumption

private theorem ite_batch_ne_zero {c : Prop} [Decidable c] {a : VerifyBatchOut}
    (h : (if c then ({ ok := 0, claims := .nil } : VerifyBatchOut) else a).ok ≠ 0) :
    ¬ c ∧ a.ok ≠ 0 := by
  by_cases hc : c
  · simp [hc] at h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

private theorem ite_shard_ok {c : Prop} [Decidable c] {t : VerifyShardOut}
    (h : (if c then ({ ok := 0, lastAcc := extZero } : VerifyShardOut) else t).ok = 1) :
    ¬ c ∧ t.ok = 1 := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

private theorem ite_nat_eq_one {c : Prop} [Decidable c] {t : Nat}
    (h : (if c then 0 else t) = 1) : ¬ c ∧ t = 1 := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

private theorem batchFiatShamirG_ok01 (G : ByteOracleFn) (tl : U64List) (prep : DigestBytesList)
    (hs : ShardHeaderList) (ms : BatchMessageList) :
    (batchFiatShamirG G tl prep hs ms).ok = 0 ∨ (batchFiatShamirG G tl prep hs ms).ok = 1 := by
  unfold batchFiatShamirG
  dsimp only
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem ite_batchCh_01 {c : Prop} [Decidable c] {t : BatchChOut}
    (h : t.ok = 0 ∨ t.ok = 1) :
    (if c then ({ ok := 0, z0 := extZero, lch := extZero, fch := extZero, input := .nil } :
      BatchChOut) else t).ok = 0 ∨
    (if c then ({ ok := 0, z0 := extZero, lch := extZero, fch := extZero, input := .nil } :
      BatchChOut) else t).ok = 1 := by
  split
  · exact Or.inl rfl
  · exact h

private theorem pinnedFiatShamirG_ok01 (G : ByteOracleFn) (tl : U64List) (prep : DigestBytesList)
    (hs : ShardHeaderList) (ms : BatchMessageList) (pinned : OpenedRound) :
    (pinnedFiatShamirG G tl prep hs ms pinned).ok = 0 ∨
      (pinnedFiatShamirG G tl prep hs ms pinned).ok = 1 := by
  rw [pinnedFiatShamirG_eq]
  apply ite_batchCh_01
  unfold lookupTailG
  apply ite_batchCh_01
  apply ite_batchCh_01
  exact Or.inr rfl

private theorem batchChallengesG_ok01 (G : ByteOracleFn) (sys : SysKey) (hs : ShardHeaderList)
    (ms : BatchMessageList) (pinned : OpenedRound) :
    (batchChallengesG G sys hs ms pinned).ok = 0 ∨
      (batchChallengesG G sys hs ms pinned).ok = 1 := by
  unfold batchChallengesG
  dsimp only
  split
  · split
    · exact Or.inl rfl
    · exact pinnedFiatShamirG_ok01 G _ _ _ _ _
  · cases pinned with
    | cons _ _ => exact Or.inl rfl
    | nil => exact batchFiatShamirG_ok01 G _ _ _ _

private theorem shardFiatShamirG_ok01 (G : ByteOracleFn) (input : ByteList) (shard : Nat)
    (s2 q : DigestBytesList) (accs : ExtGlList) :
    (shardFiatShamirG G input shard s2 q accs).ok = 0 ∨
      (shardFiatShamirG G input shard s2 q accs).ok = 1 := by
  unfold shardFiatShamirG
  dsimp only
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem ite_shard_01 {c : Prop} [Decidable c] {t : VerifyShardOut}
    (h : t.ok = 0 ∨ t.ok = 1) :
    (if c then ({ ok := 0, lastAcc := extZero } : VerifyShardOut) else t).ok = 0 ∨
      (if c then ({ ok := 0, lastAcc := extZero } : VerifyShardOut) else t).ok = 1 := by
  split
  · exact Or.inl rfl
  · exact h

private theorem verifyShardWithFloorG_ok01 (G : ByteOracleFn) (ef : Nat) (sys : SysKey)
    (header : StarkWire.ShardHeader) (shard : Nat) (proof : StarkWire.ShardProof)
    (input : ByteList) (lch fch z0 : ExtGl) (pins : ExtGlListList) :
    (verifyShardWithFloorG G ef sys header shard proof input lch fch z0 pins).ok = 0 ∨
      (verifyShardWithFloorG G ef sys header shard proof input lch fch z0 pins).ok = 1 := by
  unfold verifyShardWithFloorG
  repeat' apply ite_shard_01
  exact Or.inr rfl

private theorem verifyShardsWithFloorG_ok01 (G : ByteOracleFn) (ef : Nat) (sys : SysKey) :
    ∀ (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat)
      (input : ByteList) (lch fch z0 acc : ExtGl),
      (verifyShardsWithFloorG G ef sys headers proofs pinned shard input lch fch z0 acc).ok = 0 ∨
        (verifyShardsWithFloorG G ef sys headers proofs pinned shard input lch fch z0 acc).ok = 1
  | .nil, .nil, _, _, _, _, _, _, _ => Or.inr rfl
  | .nil, .cons _ _, _, _, _, _, _, _, _ => Or.inl rfl
  | .cons _ _, .nil, _, _, _, _, _, _, _ => Or.inl rfl
  | .cons _ hrest, .cons _ prest, _, _, _, _, _, _, _ => by
    unfold verifyShardsWithFloorG
    dsimp only
    split
    · exact Or.inl rfl
    · exact verifyShardsWithFloorG_ok01 G ef sys hrest prest _ _ _ _ _ _ _

private theorem mmcsVerifyMultiG_ok01 (G : ByteOracleFn) (c : DigestBytesList) (r : U64List3)
    (l : NatList) (i : BitListList) (p : DigestBytesList) (m : Nat) :
    mmcsVerifyMultiG G c r l i p m = 0 ∨ mmcsVerifyMultiG G c r l i p m = 1 := by
  unfold mmcsVerifyMultiG
  dsimp only
  repeat' split
  all_goals first
    | exact Or.inl rfl
    | (unfold digestBytesEq; split <;> [exact Or.inr rfl; exact Or.inl rfl])

private theorem verifyCommitMultiG_ok01 (G : ByteOracleFn) :
    ∀ (steps : CommitPhaseMultiStepList) (comms : MerkleCapList) (allRows : U64List3)
      (indices : BitListList) (logCur maxLogArity : Nat),
      verifyCommitMultiG G steps comms allRows indices logCur maxLogArity = 0 ∨
        verifyCommitMultiG G steps comms allRows indices logCur maxLogArity = 1
  | .nil, .nil, _, _, _, _ => Or.inr rfl
  | .nil, .cons _ _, _, _, _, _ => Or.inl rfl
  | .cons _ _, .nil, _, _, _, _ => Or.inl rfl
  | .cons _ srest, .cons _ crest, _, _, _, _ => by
    unfold verifyCommitMultiG
    dsimp only
    repeat' split
    all_goals first | exact Or.inl rfl | exact verifyCommitMultiG_ok01 G srest crest _ _ _ _

private theorem pcsFriVerifyG_ok01 (G : ByteOracleFn) (postZetaInput : ByteList)
    (stage1 stage2 qOpened : OpenedRound) (prepOpt : PreprocessedOpt)
    (opening : StarkWire.FriProof) (s1c s2c qc prepCommit : DigestBytesList)
    (prepIndices : OptIdxList) (logDegrees : NatList) (zeta : ExtGl)
    (logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat)
    (pinning : Nat) (z0 : ExtGl) :
    pcsFriVerifyG G postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c qc prepCommit
        prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries
        commitPowBits queryPowBits pinning z0 = 0 ∨
      pcsFriVerifyG G postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c qc prepCommit
        prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries
        commitPowBits queryPowBits pinning z0 = 1 := by
  unfold pcsFriVerifyG
  dsimp only
  repeat' apply ite_nat_01 (Or.inl rfl)
  cases opening.inputOpenings with
  | nil => exact Or.inl rfl
  | cons _ r1 =>
  cases r1 with
  | nil => exact Or.inl rfl
  | cons _ r2 =>
  cases r2 with
  | nil => exact Or.inl rfl
  | cons _ _ =>
    dsimp only
    repeat' apply ite_nat_01 (Or.inl rfl)
    exact verifyCommitMultiG_ok01 G _ _ _ _ _ _

private theorem flattenRowsChecked_ok01 :
    ∀ rows : U64ListList, (flattenRowsChecked rows).ok = 0 ∨ (flattenRowsChecked rows).ok = 1
  | .nil => Or.inr rfl
  | .cons _ _ => by simp only [flattenRowsChecked]; split <;> [exact Or.inr rfl; exact Or.inl rfl]

private theorem injectMaybeG_ok01 (G : ByteOracleFn) (rows : U64ListList) (lhs : NatList)
    (lh : Nat) (d : DigestBytes) :
    (injectMaybeG G rows lhs lh d).ok = 0 ∨ (injectMaybeG G rows lhs lh d).ok = 1 := by
  unfold injectMaybeG
  split
  · exact Or.inr rfl
  · exact flattenRowsChecked_ok01 _

private theorem frontierLeavesG_ok01 (G : ByteOracleFn) (lhs : NatList) (logMax : Nat) :
    ∀ indices rows, (frontierLeavesG G indices rows lhs logMax).ok = 0 ∨
      (frontierLeavesG G indices rows lhs logMax).ok = 1
  | .nil, .nil => Or.inr rfl
  | .nil, .cons _ _ => Or.inl rfl
  | .cons _ _, .nil => Or.inl rfl
  | .cons _ _, .cons _ _ => by
    unfold frontierLeavesG; dsimp only; split <;> [exact Or.inr rfl; exact Or.inl rfl]

private theorem frontierLevelFuelG_ok01 (G : ByteOracleFn) (lhs : NatList) (nextLh : Nat) :
    ∀ fuel nodes proof, (frontierLevelFuelG G fuel nodes proof lhs nextLh).ok = 0 ∨
      (frontierLevelFuelG G fuel nodes proof lhs nextLh).ok = 1
  | 0, _, _ => Or.inl rfl
  | _ + 1, .nil, _ => Or.inr rfl
  | _ + 1, .cons a rest, proof => by
    cases hba : a.bits with
    | nil => simp [frontierLevelFuelG, hba]
    | cons _ _ =>
      cases rest with
      | nil =>
        cases proof with
        | nil => simp [frontierLevelFuelG, hba]
        | cons _ _ => simpa [frontierLevelFuelG, hba] using injectMaybeG_ok01 G _ _ _ _
      | cons b _ =>
        cases hbb : b.bits with
        | nil => simp [frontierLevelFuelG, hba, hbb]
        | cons _ _ =>
          simp only [frontierLevelFuelG, hba, hbb]
          split
          · dsimp only; split <;> [exact Or.inr rfl; exact Or.inl rfl]
          · cases proof with
            | nil => exact Or.inl rfl
            | cons _ _ => dsimp only; split <;> [exact Or.inr rfl; exact Or.inl rfl]

private theorem frontierFoldG_ok01 (G : ByteOracleFn) (lhs : NatList) :
    ∀ levels nodes proof, (frontierFoldG G nodes proof lhs levels).ok = 0 ∨
      (frontierFoldG G nodes proof lhs levels).ok = 1
  | 0, _, _ => Or.inr rfl
  | levels + 1, nodes, proof => by
    unfold frontierFoldG
    dsimp only
    split
    · exact Or.inl rfl
    · exact frontierFoldG_ok01 G lhs levels _ _

private theorem bitsOk_of_assertBits : ∀ l : NatList, assertBits l ≠ 0 → BitsOk l
  | .nil, _ => fun _ h => by cases h
  | .cons b rest, h => by
    unfold assertBits at h
    by_cases hb : (b == 0 || b == 1) = true
    · rw [ite_eq_left hb] at h
      simp only [Bool.or_eq_true, beq_iff_eq] at hb
      intro e he
      simp only [natListToList, List.mem_cons] at he
      rcases he with rfl | he
      · omega
      · exact bitsOk_of_assertBits rest h e he
    · rw [ite_eq_right hb] at h; exact absurd rfl h

private theorem verifyRootBytesWithFloorG_decoders (G : ByteOracleFn)
    {ef r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G ef r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) :
    SysKeyRel (readSystem (ofBytes kb.data.toList)).val k ∧
      (∃ cs, Wire.decodeClaims cb = some cs ∧
        ClaimsRel (readClaims (ofBytes cb.data.toList)).val cs.toList) ∧
      (k.params.stage1Pinning = true →
        BatchCanonical (readBatchProof 1 (ofBytes pb.data.toList)).val →
        ∃ a, decodeBatchPinned pb = some a ∧
          PinnedBatchRel (readBatchProof 1 (ofBytes pb.data.toList)).val a) ∧
      (k.params.stage1Pinning = false →
        BatchCanonical (readBatchProof 0 (ofBytes pb.data.toList)).val →
        ∃ a, decodeBatch pb = some a ∧
          BatchRel (readBatchProof 0 (ofBytes pb.data.toList)).val a) := by
  unfold verifyRootBytesWithFloorG at hacc
  dsimp only at hacc
  obtain ⟨-, hacc⟩ := ite_nat_eq_one hacc
  obtain ⟨-, hacc⟩ := ite_nat_eq_one hacc
  obtain ⟨hsys, hacc⟩ := ite_nat_eq_one hacc
  obtain ⟨hcl, hacc⟩ := ite_nat_eq_one hacc
  obtain ⟨hba, -⟩ := ite_nat_eq_one hacc
  have hsys1 : (readSystem (ofBytes kb.data.toList)).ok = 1 :=
    (readSystem_ok01 _).resolve_left (by simpa using hsys)
  have hcl1 : (readClaims (ofBytes cb.data.toList)).ok = 1 :=
    (readClaims_ok01 _).resolve_left (by simpa using hcl)
  have hba1 : (readBatchProof (readSystem (ofBytes kb.data.toList)).val.params.pinning
      (ofBytes pb.data.toList)).ok = 1 :=
    (readBatchProof_ok01 _ _).resolve_left (by simpa using hba)
  have hrel := readSystem_decodeKey kb hk hsys1
  have hpin : (readSystem (ofBytes kb.data.toList)).val.params.pinning =
      if k.params.stage1Pinning then 1 else 0 := hrel.1.2.2.2.2.2.2.2
  refine ⟨hrel, readClaims_decodeClaims cb hcl1, ?_, ?_⟩
  · intro hp hC
    simp only [hpin, hp, ↓reduceIte] at hba1
    exact readBatchProof_decodeBatchPinned pb hba1 hC
  · intro hp hC
    simp only [hpin, hp, Bool.false_eq_true, ↓reduceIte] at hba1
    obtain ⟨a, ha, hr, _⟩ := readBatchProof_decodeBatch pb hba1 hC
    exact ⟨a, ha, hr⟩

/-! ## Private canonicality and policy helpers for arbitrary `G` -/

private theorem leafHashAtG_canon (G : ByteOracleFn) {rows : U64ListList} {lhs : NatList} {k : Nat}
    (h : (leafHashAtG G rows lhs k).ok = 1) : CanonWhere (· = k) rows lhs :=
  canonWhere_of_selectRows k rows lhs (flattenRowsChecked_words2Ok _ h)

private theorem injectMaybeG_canon (G : ByteOracleFn) {rows : U64ListList} {lhs : NatList}
    {k : Nat} {d : DigestBytes} (h : (injectMaybeG G rows lhs k d).ok = 1) :
    CanonWhere (· = k) rows lhs := by
  unfold injectMaybeG at h
  split at h
  · rename_i hh
    rw [beq_iff_eq, hasHeight_eq_natInList] at hh
    refine CanonWhere.of_forall rows lhs fun h' hm heq => ?_
    subst heq; rw [hh] at hm; cases hm
  · exact leafHashAtG_canon G h

private theorem frontierLevelFuelG_canon (G : ByteOracleFn) (lhs : NatList) (nextLh : Nat) :
    ∀ (fuel : Nat) (nodes : FrontierList) (proof : DigestBytesList),
      (frontierLevelFuelG G fuel nodes proof lhs nextLh).ok = 1 →
      (∀ p, FrontierMem p (frontierLevelFuelG G fuel nodes proof lhs nextLh).nodes →
        CanonWhere (· < nextLh) p.rows lhs) →
      ∀ n, FrontierMem n nodes → CanonWhere (· < nextLh + 1) n.rows lhs
  | 0, _, _, hok, _, _, _ => by simp [frontierLevelFuelG] at hok
  | _ + 1, .nil, _, _, _, _, hm => by cases hm
  | fuel + 1, .cons a rest, proof, hok, hp, n, hm => by
    cases hba : a.bits with
    | nil => simp [frontierLevelFuelG, hba] at hok
    | cons abit aParentBits =>
      cases rest with
      | nil =>
        cases proof with
        | nil => simp [frontierLevelFuelG, hba] at hok
        | cons sib prest =>
          simp only [frontierLevelFuelG, hba] at hok hp
          have haLt := hp _ (Or.inl rfl)
          dsimp only at haLt
          have haEq : CanonWhere (· = nextLh) a.rows lhs := injectMaybeG_canon G hok
          rcases hm with rfl | hm
          · exact CanonWhere.mono (fun _ h => by omega) (CanonWhere.or haLt haEq)
          · cases hm
      | cons b brest =>
        cases hbb : b.bits with
        | nil => simp [frontierLevelFuelG, hba, hbb] at hok
        | cons bbit bParentBits =>
          simp only [frontierLevelFuelG, hba, hbb] at hok hp
          by_cases hpar : (bitsToNum aParentBits == bitsToNum bParentBits) = true
          · simp only [hpar, ↓reduceIte] at hok hp
            have hflags : assertSameClaims (selectRowsLe a.rows lhs nextLh)
                  (selectRowsLe b.rows lhs nextLh) = 1 ∧
                (injectMaybeG G a.rows lhs nextLh (v6MerkleCompressG G a.digest b.digest)).ok = 1 ∧
                (frontierLevelFuelG G fuel brest proof lhs nextLh).ok = 1 := by
              split at hok
              · rename_i hc
                simpa only [Bool.and_eq_true, beq_iff_eq, and_assoc] using hc
              · cases hok
            have haLt := hp _ (Or.inl rfl)
            dsimp only at haLt
            have haEq : CanonWhere (· = nextLh) a.rows lhs := injectMaybeG_canon G hflags.2.1
            have haLe : CanonWhere (· ≤ nextLh) a.rows lhs :=
              CanonWhere.mono (fun _ h => by omega) (CanonWhere.or haLt haEq)
            rcases hm with rfl | hnb | hm
            · exact CanonWhere.mono (fun _ h => by omega) haLe
            · rw [hnb]
              have hsame := (assertSameClaims_eq_one_iff _ _).mp hflags.1
              have hw := selectRowsLe_words2Ok nextLh a.rows lhs haLe
              rw [hsame] at hw
              exact CanonWhere.mono (fun _ h => by omega) (canonWhere_of_selectRowsLe nextLh b.rows lhs hw)
            · exact frontierLevelFuelG_canon G lhs nextLh fuel brest proof hflags.2.2
                (fun p hpm => hp p (Or.inr hpm)) n hm
          · simp only [hpar, Bool.false_eq_true, ↓reduceIte] at hok hp
            cases proof with
            | nil => simp at hok
            | cons sib prest =>
              dsimp only at hok hp
              have hflags :
                  (injectMaybeG G a.rows lhs nextLh (compressOrderedG G abit a.digest sib)).ok = 1 ∧
                  (frontierLevelFuelG G fuel (.cons b brest) prest lhs nextLh).ok = 1 := by
                split at hok
                · rename_i hc
                  simpa only [Bool.and_eq_true, beq_iff_eq] using hc
                · cases hok
              have haLt := hp _ (Or.inl rfl)
              dsimp only at haLt
              have haEq : CanonWhere (· = nextLh) a.rows lhs := injectMaybeG_canon G hflags.1
              rcases hm with rfl | hm
              · exact CanonWhere.mono (fun _ h => by omega) (CanonWhere.or haLt haEq)
              · exact frontierLevelFuelG_canon G lhs nextLh fuel (.cons b brest) prest hflags.2
                  (fun p hpm => hp p (Or.inr hpm)) n hm

private theorem frontierFoldG_canon (G : ByteOracleFn) (lhs : NatList) :
    ∀ (levels : Nat) (nodes : FrontierList) (proof : DigestBytesList),
      (frontierFoldG G nodes proof lhs levels).ok = 1 →
      ∀ n, FrontierMem n nodes → CanonWhere (· < levels) n.rows lhs
  | 0, _, _, _, n, _ => CanonWhere.of_forall n.rows lhs fun _ _ h => Nat.not_lt_zero _ h
  | levels + 1, nodes, proof, hok, n, hm => by
    unfold frontierFoldG at hok
    dsimp only at hok
    by_cases hs0 : (frontierLevelFuelG G (frontierLen nodes + 1) nodes proof lhs levels).ok = 0
    · simp [hs0] at hok
    have hs1 := (frontierLevelFuelG_ok01 G lhs levels _ nodes proof).resolve_left hs0
    rw [ite_eq_right (by rw [beq_iff_eq]; exact hs0)] at hok
    exact frontierLevelFuelG_canon G lhs levels (frontierLen nodes + 1) nodes proof hs1
      (frontierFoldG_canon G lhs levels _ _ hok) n hm

private theorem frontierLeavesG_spec (G : ByteOracleFn) (lhs : NatList) (logMax : Nat) :
    ∀ (indices : BitListList) (rows : U64List3),
      ValidQueryIndices logMax indices →
      (frontierLeavesG G indices rows lhs logMax).ok = 1 →
      FrontierAllWF logMax (frontierLeavesG G indices rows lhs logMax).nodes ∧
        ∀ q ∈ u64List3ToList rows,
          ∃ n, FrontierMem n (frontierLeavesG G indices rows lhs logMax).nodes ∧
            n.rows = q ∧ CanonWhere (· = logMax) q lhs
  | .nil, .nil, _, _ => ⟨trivial, fun _ h => by cases h⟩
  | .nil, .cons _ _, _, hok => by simp [frontierLeavesG] at hok
  | .cons _ _, .nil, _, hok => by simp [frontierLeavesG] at hok
  | .cons bits irest, .cons r rrest, ⟨hvb, hlb, hvr⟩, hok => by
    unfold frontierLeavesG at hok ⊢
    dsimp only at hok ⊢
    have hflags : (leafHashAtG G r lhs logMax).ok = 1 ∧
        (frontierLeavesG G irest rrest lhs logMax).ok = 1 := by
      split at hok
      · rename_i hc
        simpa only [Bool.and_eq_true, beq_iff_eq] using hc
      · cases hok
    obtain ⟨hwf, hmem⟩ := frontierLeavesG_spec G lhs logMax irest rrest hvr hflags.2
    refine ⟨⟨⟨hvb, hlb, rfl⟩, hwf⟩, fun q hq => ?_⟩
    simp only [u64List3ToList, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨_, Or.inl rfl, rfl, leafHashAtG_canon G hflags.1⟩
    · obtain ⟨n, hnm, hnr, hnc⟩ := hmem q hq
      exact ⟨n, Or.inr hnm, hnr, hnc⟩

private theorem mmcsVerifyMultiG_words3Ok (G : ByteOracleFn) {cap : DigestBytesList}
    {rows : U64List3} {lhs : NatList} {indices : BitListList} {proof : DigestBytesList}
    {logMax : Nat} (hvIdx : ValidQueryIndices logMax indices)
    (hok : mmcsVerifyMultiG G cap rows lhs indices proof logMax = 1)
    (hle : ∀ h, natInList lhs h = 1 → h ≤ logMax)
    (hlen : ∀ q ∈ u64List3ToList rows, u64ListListLen q = natListLen lhs) :
    Words3Ok rows := by
  unfold mmcsVerifyMultiG at hok
  dsimp only at hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨hl0, hok⟩ := ite_nat_eq_one hok
  obtain ⟨hs0, hok⟩ := ite_nat_eq_one hok
  obtain ⟨hf0, -⟩ := ite_nat_eq_one hok
  have hl1 := (frontierLeavesG_ok01 G lhs logMax indices rows).resolve_left (by simpa using hl0)
  have hs1 := (WireBridge.Frontier.frontierSortFuel_ok_zero_or_one _ _).resolve_left
    (by simpa using hs0)
  have hf1 := (frontierFoldG_ok01 G lhs logMax _ proof).resolve_left (by simpa using hf0)
  obtain ⟨hwf, hmem⟩ := frontierLeavesG_spec G lhs logMax indices rows hvIdx hl1
  obtain ⟨-, -, hsort⟩ := WireBridge.Frontier.frontierSortFuel_sound logMax _ _ hwf
    (by omega) hs1
  have hfold := frontierFoldG_canon G lhs logMax _ proof hf1
  intro q hq
  obtain ⟨n, hnm, hnr, hnc⟩ := hmem q hq
  have hlt := hfold n ((hsort n).mpr hnm)
  rw [hnr] at hlt
  exact (CanonWhere.or hlt hnc).words2Ok (fun h hm => by have := hle h hm; omega) (hlen q hq)

private theorem chSampleBitsG_valid (G : ByteOracleFn) (st : CompressWrapPure.ChallengerState)
    {n : Nat} (hn : n ≤ 32) :
    bitListLen (chSampleBitsG G st n).bits = n ∧ ValidBits (chSampleBitsG G st n).bits := by
  unfold chSampleBitsG
  dsimp only
  apply takeBits_valid
  · exact validBits_byteBitsOnto _ (validBits_byteBitsOnto _ (validBits_byteBitsOnto _
      (validBits_byteBitsOnto _ trivial)))
  · simp only [bitListLen_byteBitsOnto, bitListLen]; omega

private theorem sampleQueryIndicesG_valid (G : ByteOracleFn) {logGmax : Nat} (hle : logGmax ≤ 32) :
    ∀ (st : CompressWrapPure.ChallengerState) (n : Nat),
      ValidQueryIndices logGmax (sampleQueryIndicesG G st n logGmax)
  | _, 0 => trivial
  | st, n + 1 => by
    simp only [sampleQueryIndicesG, ValidQueryIndices]
    obtain ⟨hl, hv⟩ := chSampleBitsG_valid G st hle
    exact ⟨hv, hl, sampleQueryIndicesG_valid G hle _ n⟩

private theorem pcsBetasG_sound (G : ByteOracleFn) :
    ∀ (input : ByteList) (comms : MerkleCapList) (witnesses : U64List) (bits : Nat),
      (pcsBetasG G input comms witnesses bits).ok = 1 →
      u64ListLen witnesses = merkleCapListLen comms ∧
      extGlListLen (pcsBetasG G input comms witnesses bits).vals = merkleCapListLen comms ∧
      PowWitnessesValid bits witnesses
  | _, .nil, .nil, _, _ => ⟨rfl, rfl, trivial⟩
  | _, .nil, .cons _ _, _, hok => by simp [pcsBetasG] at hok
  | _, .cons _ _, .nil, _, hok => by simp [pcsBetasG] at hok
  | input, .cons c crest, .cons w wrest, bits, hok => by
    unfold pcsBetasG at hok ⊢
    dsimp only at hok ⊢
    generalize hpw : pcsCheckWitnessG G (snocCap input c) w bits = pw at hok ⊢
    by_cases hpw0 : pw.ok = 0
    · simp [hpw0] at hok
    have hpw1 : pw.ok = 1 := (hpw ▸ pcsCheckWitnessG_ok01 G _ _ _).resolve_left hpw0
    rw [ite_eq_right (by rw [beq_iff_eq]; exact hpw0)] at hok ⊢
    generalize hsb : chSampleExtG G pw.state = sb at hok ⊢
    by_cases hsb0 : sb.ok = 0
    · simp [hsb0] at hok
    rw [ite_eq_right (by rw [beq_iff_eq]; exact hsb0)] at hok ⊢
    have ih := pcsBetasG_sound G sb.state.input crest wrest bits hok
    have hpws := pcsCheckWitnessG_sound G (hpw.symm ▸ hpw1)
    exact ⟨by simp [u64ListLen, merkleCapListLen, ih.1],
      by simp [extGlListLen, merkleCapListLen, ih.2.1],
      ⟨hpws.1, fun hb0 => (hpws.2.1 hb0).1, ih.2.2⟩⟩

private theorem pcsBetasG_ok01 (G : ByteOracleFn) :
    ∀ (input : ByteList) (comms : MerkleCapList) (witnesses : U64List) (bits : Nat),
      (pcsBetasG G input comms witnesses bits).ok = 0 ∨
        (pcsBetasG G input comms witnesses bits).ok = 1
  | _, .nil, .nil, _ => Or.inr rfl
  | _, .nil, .cons _ _, _ => Or.inl rfl
  | _, .cons _ _, .nil, _ => Or.inl rfl
  | input, .cons c crest, .cons w wrest, bits => by
    unfold pcsBetasG
    dsimp only
    split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · exact pcsBetasG_ok01 G _ crest wrest bits

private theorem pcsFriVerifyG_core (G : ByteOracleFn) {postZetaInput : ByteList}
    {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt}
    {opening : StarkWire.FriProof} {s1c s2c qc prepCommit : DigestBytesList}
    {prepIndices : OptIdxList} {logDegrees : NatList} {zeta : ExtGl}
    {logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat}
    {pinning : Nat} {z0 : ExtGl}
    (hok : pcsFriVerifyG G postZetaInput stage1 stage2 qOpened prepOpt opening
      s1c s2c qc prepCommit prepIndices logDegrees zeta
      logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits pinning z0 = 1) :
    u64ListLen opening.commitPowWitnesses = merkleCapListLen opening.commitPhaseCommits ∧
      commitStepListLen opening.commitPhaseOpenings = merkleCapListLen opening.commitPhaseCommits ∧
      extGlListLen opening.finalPoly = pow2NatSmall logFinalPolyLen ∧
      PowWitnessesValid commitPowBits opening.commitPowWitnesses ∧
      glLtPBytes opening.queryPowWitness = 1 ∧
      (queryPowBits = 0 → opening.queryPowWitness = u64Zero) ∧
      sumNatList (extractStepArities opening.commitPhaseOpenings) + (logBlowup + logFinalPolyLen)
        ≤ 32 ∧
      (∀ ld, natInList logDegrees ld = 1 →
        ld + logBlowup ≤
          sumNatList (extractStepArities opening.commitPhaseOpenings) +
            (logBlowup + logFinalPolyLen)) ∧
      (∀ o ∈ batchOpeningListToList opening.inputOpenings, OpeningOk o) := by
  unfold pcsFriVerifyG at hok
  dsimp only at hok
  obtain ⟨hcw, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨hco, hok⟩ := ite_nat_eq_one hok
  obtain ⟨hfp, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  generalize hbetaEq : pcsBetasG G _ opening.commitPhaseCommits opening.commitPowWitnesses
      commitPowBits = betaRes at hok
  by_cases hbeta0 : betaRes.ok = 0
  · simp [hbeta0] at hok
  have hbeta1 : betaRes.ok = 1 := (hbetaEq ▸ pcsBetasG_ok01 G _ _ _ _).resolve_left hbeta0
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hbeta0)] at hok
  obtain ⟨-, -, hpowV⟩ := pcsBetasG_sound G _ _ _ _ (hbetaEq.symm ▸ hbeta1)
  generalize hqpwEq : pcsCheckWitnessG G _ opening.queryPowWitness queryPowBits = qpwRes at hok
  by_cases hqpw0 : qpwRes.ok = 0
  · simp [hqpw0] at hok
  have hqpw1 : qpwRes.ok = 1 := (hqpwEq ▸ pcsCheckWitnessG_ok01 G _ _ _).resolve_left hqpw0
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hqpw0)] at hok
  obtain ⟨hqlt, hq0, -⟩ := pcsCheckWitnessG_sound G (hqpwEq.symm ▸ hqpw1)
  set logGmax := sumNatList (extractStepArities opening.commitPhaseOpenings) +
    (logBlowup + logFinalPolyLen)
  obtain ⟨hgm, hok⟩ := ite_nat_eq_one hok
  obtain ⟨hhf, hok⟩ := ite_nat_eq_one hok
  have hgmLe : logGmax ≤ 32 := by omega
  have hfit := heightsFit_le logBlowup logGmax logDegrees (by simpa using hhf)
  refine ⟨by simpa using hcw, by simpa using hco, by simpa using hfp, hpowV, hqlt,
    fun h => (hq0 h).1, hgmLe, hfit, ?_⟩
  set hall := heightsAll logDegrees logBlowup
  set indices := sampleQueryIndicesG G qpwRes.state numQueries logGmax
  have hvIdx : ValidQueryIndices logGmax indices := sampleQueryIndicesG_valid G hgmLe _ _
  have hallLe : ∀ h, natInList hall h = 1 → h ≤ logGmax := heightsAll_le logDegrees hfit
  cases hio : opening.inputOpenings with
  | nil => rw [hio] at hok; cases hok
  | cons boS1 io1 =>
  cases io1 with
  | nil => rw [hio] at hok; cases hok
  | cons boS2 io2 =>
  cases io2 with
  | nil => rw [hio] at hok; cases hok
  | cons boQ io3 =>
  rw [hio] at hok
  dsimp only at hok
  obtain ⟨hs1, hok⟩ := ite_nat_eq_one hok
  obtain ⟨hs2, hok⟩ := ite_nat_eq_one hok
  obtain ⟨hsq, hok⟩ := ite_nat_eq_one hok
  have hs1_1 := (mmcsVerifyMultiG_ok01 G _ _ _ _ _ _).resolve_left (by simpa using hs1)
  have hs2_1 := (mmcsVerifyMultiG_ok01 G _ _ _ _ _ _).resolve_left (by simpa using hs2)
  have hsq_1 := (mmcsVerifyMultiG_ok01 G _ _ _ _ _ _).resolve_left (by simpa using hsq)
  have hlenAll : natListLen hall = natListLen logDegrees := natListLen_heightsAll _ _
  have trace3 : ∀ (s1rows s2rows qrows : U64List3),
      (∀ q ∈ u64List3ToList s1rows, u64ListListLen q = natListLen logDegrees) →
      (∀ q ∈ u64List3ToList s2rows, u64ListListLen q = natListLen logDegrees) →
      (∀ q ∈ u64List3ToList qrows, u64ListListLen q = natListLen logDegrees) →
      s1rows = boS1.openedValues → s2rows = boS2.openedValues → qrows = boQ.openedValues →
      OpeningOk boS1 ∧ OpeningOk boS2 ∧ OpeningOk boQ := by
    intro s1rows s2rows qrows h1 h2 h3 e1 e2 e3
    subst e1 e2 e3
    exact ⟨mmcsVerifyMultiG_words3Ok G hvIdx hs1_1 hallLe (fun q hq => (h1 q hq).trans hlenAll.symm),
      mmcsVerifyMultiG_words3Ok G hvIdx hs2_1 hallLe (fun q hq => (h2 q hq).trans hlenAll.symm),
      mmcsVerifyMultiG_words3Ok G hvIdx hsq_1 hallLe (fun q hq => (h3 q hq).trans hlenAll.symm)⟩
  cases hpo : prepOpt with
  | noPreprocessed =>
    subst hpo
    cases io3 with
    | cons _ _ => simp at hok
    | nil =>
      dsimp only at hok
      obtain ⟨-, hok⟩ := ite_nat_eq_one hok
      obtain ⟨hql, -⟩ := ite_nat_eq_one hok
      obtain ⟨h1, h2, h3, -⟩ := queryLoop_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by simpa using hql)
      obtain ⟨o1, o2, o3⟩ := trace3 _ _ _ h1 h2 h3 rfl rfl rfl
      intro o ho
      simp only [batchOpeningListToList, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl <;> assumption
  | somePreprocessed round =>
    subst hpo
    cases io3 with
    | nil => simp at hok
    | cons boP io4 =>
    cases io4 with
    | cons _ _ => simp at hok
    | nil =>
      dsimp only at hok
      set ph := heightsPrep logDegrees logBlowup prepIndices
      set lp := heightsMax ph
      obtain ⟨hp0, hok⟩ := ite_nat_eq_one hok
      have hp1 := (mmcsVerifyMultiG_ok01 G _ _ _ _ _ _).resolve_left (by simpa using hp0)
      obtain ⟨hql, -⟩ := ite_nat_eq_one hok
      obtain ⟨h1, h2, h3, h4⟩ := queryLoop_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by simpa using hql)
      obtain ⟨o1, o2, o3⟩ := trace3 _ _ _ h1 h2 h3 rfl rfl rfl
      have hlpLe : lp ≤ logGmax := heightsMax_le ph logGmax (heightsPrep_le logDegrees prepIndices hfit)
      have hvP : ValidQueryIndices lp (dropIndexBits indices (logGmax - lp)) := by
        have := dropIndexBits_valid (logGmax - lp) indices hvIdx
        rwa [show logGmax - (logGmax - lp) = lp by omega] at this
      have o4 : OpeningOk boP :=
        mmcsVerifyMultiG_words3Ok G hvP hp1 (le_heightsMax ph) (h4 round rfl)
      intro o ho
      simp only [batchOpeningListToList, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl <;> assumption

private theorem verifyShardG_pcs (G : ByteOracleFn) {e : Nat} {sys : SysKey}
    {header : StarkWire.ShardHeader} {shard : Nat} {proof : StarkWire.ShardProof}
    {input : ByteList} {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G e sys header shard proof input lch fch z0 pins).ok = 1) :
    1 ≤ sys.params.numQueries ∧
      BitsOk proof.active ∧
      header.active = proof.active ∧
      header.logDegrees = proof.logDegrees ∧
      (selectActivePrep sys.prepIndices proof.active).ok = 1 ∧
      (match sys.prepCommit, proof.preprocessedOpened with
        | .noCommit, .noPreprocessed => True
        | .someCommit _, .somePreprocessed _ => True
        | _, _ => False) ∧
      oodLoop (selectActiveCircuits sys.circuits proof.active).circuits
        (selectActivePrep sys.prepIndices proof.active).prepIndices proof.logDegrees
        proof.intermediateAccs proof.stage1Opened proof.stage2Opened proof.preprocessedOpened
        proof.quotientOpened (claimsAcc extZero header.claims lch fch).lastAcc lch fch
        (shardFiatShamirG G input shard proof.commitments.stage2 proof.commitments.quotient
          proof.intermediateAccs).alpha
        (shardFiatShamirG G input shard proof.commitments.stage2 proof.commitments.quotient
          proof.intermediateAccs).zeta = 1 ∧
      let ac := selectActiveCircuits sys.circuits proof.active
      let ap := selectActivePrep sys.prepIndices proof.active
      let fs := shardFiatShamirG G input shard proof.commitments.stage2 proof.commitments.quotient
        proof.intermediateAccs
      let po := pinnedOpenings sys.params.pinning z0 proof.logDegrees sys.params.logBlowup
        ac.circuits ap.prepIndices pins proof.stage1Opened proof.preprocessedOpened
      pcsFriVerifyG G fs.postZetaInput po.stage1 proof.stage2Opened proof.quotientOpened
        po.prepOpt proof.openingProof proof.commitments.stage1 proof.commitments.stage2
        proof.commitments.quotient (optCommitCap sys.prepCommit) ap.prepIndices proof.logDegrees
        fs.zeta sys.params.logBlowup sys.params.logFinalPolyLen sys.params.maxLogArity
        sys.params.numQueries sys.params.commitPowBits sys.params.queryPowBits
        sys.params.pinning z0 = 1 := by
  unfold verifyShardWithFloorG at hok
  dsimp only at hok ⊢
  generalize selectActiveCircuits sys.circuits proof.active = ac at hok ⊢
  have hap01 := selectActivePrep_ok01 sys.prepIndices proof.active
  generalize selectActivePrep sys.prepIndices proof.active = ap at hok hap01 ⊢
  generalize shardFiatShamirG G input shard proof.commitments.stage2 proof.commitments.quotient
    proof.intermediateAccs = fs at hok ⊢
  generalize claimsAcc extZero header.claims lch fch = acc0Res at hok ⊢
  generalize pinnedOpenings sys.params.pinning z0 proof.logDegrees sys.params.logBlowup
    ac.circuits ap.prepIndices pins proof.stage1Opened proof.preprocessedOpened = po at hok ⊢
  have hood01 := oodLoop_zero_or_one ac.circuits ap.prepIndices proof.logDegrees
    proof.intermediateAccs proof.stage1Opened proof.stage2Opened proof.preprocessedOpened
    proof.quotientOpened acc0Res.lastAcc lch fch fs.alpha fs.zeta
  generalize oodLoop ac.circuits ap.prepIndices proof.logDegrees
    proof.intermediateAccs proof.stage1Opened proof.stage2Opened proof.preprocessedOpened
    proof.quotientOpened acc0Res.lastAcc lch fch fs.alpha fs.zeta = ov at hok hood01 ⊢
  have hpv01 := pcsFriVerifyG_ok01 G fs.postZetaInput po.stage1 proof.stage2Opened
    proof.quotientOpened po.prepOpt proof.openingProof proof.commitments.stage1
    proof.commitments.stage2 proof.commitments.quotient (optCommitCap sys.prepCommit)
    ap.prepIndices proof.logDegrees fs.zeta sys.params.logBlowup sys.params.logFinalPolyLen
    sys.params.maxLogArity sys.params.numQueries sys.params.commitPowBits sys.params.queryPowBits
    sys.params.pinning z0
  generalize pcsFriVerifyG G fs.postZetaInput po.stage1 proof.stage2Opened
    proof.quotientOpened po.prepOpt proof.openingProof proof.commitments.stage1
    proof.commitments.stage2 proof.commitments.quotient (optCommitCap sys.prepCommit)
    ap.prepIndices proof.logDegrees fs.zeta sys.params.logBlowup sys.params.logFinalPolyLen
    sys.params.maxLogArity sys.params.numQueries sys.params.commitPowBits sys.params.queryPowBits
    sys.params.pinning z0 = pv at hok hpv01 ⊢
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨h3, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨h9, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨h11, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨h13, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨h15, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨h18, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨h21, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨h23, -⟩ := ite_shard_ok hok
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h3 h9 h11 h13 h15 h21 h23
  refine ⟨by omega, bitsOk_of_assertBits _ h9,
    (assertSameNatList_eq_one_iff _ _).mp ((assertSameNatList_zero_or_one _ _).resolve_left h13),
    (assertSameNatList_eq_one_iff _ _).mp ((assertSameNatList_zero_or_one _ _).resolve_left h15),
    hap01.resolve_left h11.2, ?_, hood01.resolve_left h21, hpv01.resolve_left h23⟩
  cases hsc : sys.prepCommit <;> cases hsp : proof.preprocessedOpened <;>
    first | trivial | simp [hsc, hsp] at h18

private theorem verifyShardsWithFloorG_headers (G : ByteOracleFn) {sys : SysKey}
    (P : StarkWire.ShardHeader → Prop)
    (hP : ∀ (h : StarkWire.ShardHeader) (shard : Nat) (p : StarkWire.ShardProof) (input : ByteList)
      (lch fch z0 : ExtGl) (pins : ExtGlListList),
      (verifyShardWithFloorG G 1 sys h shard p input lch fch z0 pins).ok = 1 → P h) :
    ∀ (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat)
      (input : ByteList) (lch fch z0 acc : ExtGl),
      (verifyShardsWithFloorG G 1 sys headers proofs pinned shard input lch fch z0 acc).ok ≠ 0 →
      ∀ h ∈ shardHeaderListToList headers, P h
  | .nil, _, _, _, _, _, _, _, _, _ => fun _ h => by cases h
  | .cons _ _, .nil, _, _, _, _, _, _, _, hok => by simp [verifyShardsWithFloorG] at hok
  | .cons h hrest, .cons p prest, pinned, shard, input, lch, fch, z0, acc, hok => by
    unfold verifyShardsWithFloorG at hok
    dsimp only at hok
    by_cases hr0 : (verifyShardWithFloorG G 1 sys h shard p input lch fch z0 (nextPins pinned)).ok = 0
    · simp [hr0] at hok
    have hr1 := (verifyShardWithFloorG_ok01 G 1 sys h shard p input lch fch z0
      (nextPins pinned)).resolve_left hr0
    rw [ite_eq_right (by rw [beq_iff_eq]; exact hr0)] at hok
    intro x hx
    simp only [shardHeaderListToList, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hP _ _ _ _ _ _ _ _ hr1
    · exact verifyShardsWithFloorG_headers G P hP hrest prest _ _ _ _ _ _ _ hok x hx

private theorem verifyShardsWithFloorG_proofs (G : ByteOracleFn) {sys : SysKey}
    (P : StarkWire.ShardProof → Prop)
    (hP : ∀ (h : StarkWire.ShardHeader) (shard : Nat) (p : StarkWire.ShardProof) (input : ByteList)
      (lch fch z0 : ExtGl) (pins : ExtGlListList),
      (verifyShardWithFloorG G 1 sys h shard p input lch fch z0 pins).ok = 1 → P p) :
    ∀ (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat)
      (input : ByteList) (lch fch z0 acc : ExtGl),
      (shardProofListToList proofs).length = (shardHeaderListToList headers).length →
      (verifyShardsWithFloorG G 1 sys headers proofs pinned shard input lch fch z0 acc).ok ≠ 0 →
      ∀ p ∈ shardProofListToList proofs, P p
  | .nil, .nil, _, _, _, _, _, _, _, _, _ => fun _ h => by cases h
  | .nil, .cons _ _, _, _, _, _, _, _, _, hlen, _ => by
    simp [shardProofListToList, shardHeaderListToList] at hlen
  | .cons _ _, .nil, _, _, _, _, _, _, _, _, hok => by simp [verifyShardsWithFloorG] at hok
  | .cons h hrest, .cons p prest, pinned, shard, input, lch, fch, z0, acc, hlen, hok => by
    unfold verifyShardsWithFloorG at hok
    dsimp only at hok
    by_cases hr0 : (verifyShardWithFloorG G 1 sys h shard p input lch fch z0 (nextPins pinned)).ok = 0
    · simp [hr0] at hok
    have hr1 := (verifyShardWithFloorG_ok01 G 1 sys h shard p input lch fch z0
      (nextPins pinned)).resolve_left hr0
    rw [ite_eq_right (by rw [beq_iff_eq]; exact hr0)] at hok
    intro x hx
    simp only [shardProofListToList, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hP _ _ _ _ _ _ _ _ hr1
    · simp only [shardProofListToList, shardHeaderListToList, List.length_cons] at hlen
      exact verifyShardsWithFloorG_proofs G P hP hrest prest _ _ _ _ _ _ _ (by omega) hok x hx

private theorem verifyShardG_canonical (G : ByteOracleFn) {sys : SysKey}
    {header : StarkWire.ShardHeader} {shard : Nat} {proof : StarkWire.ShardProof}
    {input : ByteList} {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (htr : ∀ c, sys.prepCommit = .someCommit c → rankedCount sys.prepIndices ≠ 0)
    (hok : (verifyShardWithFloorG G 1 sys header shard proof input lch fch z0 pins).ok = 1) :
    HeaderOk header ∧ ShardOk proof := by
  obtain ⟨-, hbits, hact, -, hap, hpm, hood, hpcs⟩ := verifyShardG_pcs G hok
  obtain ⟨-, -, -, hpowV, hqlt, -, -, -, hop⟩ := pcsFriVerifyG_core G hpcs
  refine ⟨?_, hbits, ⟨wordsOk_of_powWitnessesValid _ _ hpowV, hop, hqlt⟩, ?_⟩
  · show BitsOk header.active; rw [hact]; exact hbits
  · cases hpo : proof.preprocessedOpened with
    | noPreprocessed => trivial
    | somePreprocessed r =>
      cases r with
      | cons _ _ => trivial
      | nil =>
        exfalso
        cases hpc : sys.prepCommit with
        | noCommit => simp [hpc, hpo] at hpm
        | someCommit c =>
          have hr : rankedCount (selectActivePrep sys.prepIndices proof.active).prepIndices ≠ 0 := by
            rw [selectActivePrep_rankedCount _ _ (by omega)]; exact htr c hpc
          rw [hpo, oodLoop_eq_zero_of_ranked _ _ hr] at hood
          cases hood

private theorem verifyRootBytesWithFloorG_canonical (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {keyBytes claimsBytes proofBytes : ByteList}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      keyBytes claimsBytes proofBytes = 1) :
    BatchCanonical (readBatchProof (readSystem keyBytes).val.params.pinning proofBytes).val := by
  unfold verifyRootBytesWithFloorG at hacc
  dsimp only at hacc
  obtain ⟨-, hacc⟩ := ite_nat_eq_one hacc
  obtain ⟨-, hacc⟩ := ite_nat_eq_one hacc
  obtain ⟨hsys, hacc⟩ := ite_nat_eq_one hacc
  obtain ⟨-, hacc⟩ := ite_nat_eq_one hacc
  obtain ⟨-, hacc⟩ := ite_nat_eq_one hacc
  obtain ⟨hvb, -⟩ := ite_nat_eq_one hacc
  have hsys1 := (WireBridge.readSystem_ok_zero_or_one keyBytes).resolve_left (by simpa using hsys)
  have htr : ∀ c, (readSystem keyBytes).val.prepCommit = .someCommit c →
      rankedCount (readSystem keyBytes).val.prepIndices ≠ 0 := fun c hc => by
    have h := readSystem_trailer keyBytes hsys1
    rw [hc] at h
    exact rankedCount_of_trailerOk h
  have hvb' : (verifyBatchWithFloorG G 1 (readSystem keyBytes).val
      (readBatchProof (readSystem keyBytes).val.params.pinning proofBytes).val).ok ≠ 0 := by
    simpa using hvb
  unfold verifyBatchWithFloorG at hvb'
  dsimp +zetaHave only at hvb'
  obtain ⟨-, hvb'⟩ := ite_batch_ne_zero hvb'
  obtain ⟨hp, hvb'⟩ := ite_batch_ne_zero hvb'
  obtain ⟨-, hvb'⟩ := ite_batch_ne_zero hvb'
  obtain ⟨-, hvb'⟩ := ite_batch_ne_zero hvb'
  obtain ⟨-, hvb'⟩ := ite_batch_ne_zero hvb'
  obtain ⟨-, hvb'⟩ := ite_batch_ne_zero hvb'
  obtain ⟨-, hvb'⟩ := ite_batch_ne_zero hvb'
  obtain ⟨-, hvb'⟩ := ite_batch_ne_zero hvb'
  obtain ⟨-, hvb'⟩ := ite_batch_ne_zero hvb'
  obtain ⟨-, hvb'⟩ := ite_batch_ne_zero hvb'
  obtain ⟨-, hvb'⟩ := ite_batch_ne_zero hvb'
  obtain ⟨-, hvb'⟩ := ite_batch_ne_zero hvb'
  obtain ⟨ht, -⟩ := ite_batch_ne_zero hvb'
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, not_not] at hp ht
  exact ⟨verifyShardsWithFloorG_headers G _ (fun _ _ _ _ _ _ _ _ h => (verifyShardG_canonical G htr h).1)
      _ _ _ _ _ _ _ _ _ ht.1,
    verifyShardsWithFloorG_proofs G _ (fun _ _ _ _ _ _ _ _ h => (verifyShardG_canonical G htr h).2)
      _ _ _ _ _ _ _ _ _ (by rw [← shardProofListLen_eq, ← shardHeaderListLen_eq, hp]) ht.1⟩

private theorem fixedActiveOk_bridgeG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {e : Nat} :
    ∀ (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound)
      (shard : Nat) (input : ByteList) (lch fch z0 acc : ExtGl)
      (hl : List (Stark.ShardHeader Goldilocks Digest)),
      LRel HeaderRel (shardHeaderListToList headers) hl →
      (verifyShardsWithFloorG G e m headers proofs pinned shard input lch fch z0 acc).ok = 1 →
      (hl.all fun h => (List.range sys.circuits.size).all fun ci =>
        h.active.getD ci false || !Admissible.hasFixed sys ci) = true
  | .nil, _, _, _, _, _, _, _, _, [], _, _ => rfl
  | .nil, _, _, _, _, _, _, _, _, _ :: _, hh', _ => by simp [shardHeaderListToList, LRel] at hh'
  | .cons _ _, _, _, _, _, _, _, _, _, [], hh', _ => by simp [shardHeaderListToList, LRel] at hh'
  | .cons _ _, .nil, _, _, _, _, _, _, _, _ :: _, _, hok' => by
    simp [verifyShardsWithFloorG] at hok'
  | .cons h hrest, .cons p prest, pinned, shard, input, lch, fch, z0, acc, ha :: hl,
      ⟨hha, hhr⟩, hok' => by
    unfold verifyShardsWithFloorG at hok'
    dsimp only at hok'
    split at hok'
    · cases hok'
    rename_i hr0
    have hr1 := (verifyShardWithFloorG_ok01 G e m h shard p input lch fch z0
      (nextPins pinned)).resolve_left (by simpa using hr0)
    have hsel : (selectActiveCircuits m.circuits p.active).ok = 1 ∧
        (selectActivePrep m.prepIndices p.active).ok = 1 ∧ h.active = p.active := by
      unfold verifyShardWithFloorG at hr1
      obtain ⟨-, hr1⟩ := ite_shard_ok hr1
      obtain ⟨-, hr1⟩ := ite_shard_ok hr1
      obtain ⟨-, hr1⟩ := ite_shard_ok hr1
      obtain ⟨-, hr1⟩ := ite_shard_ok hr1
      obtain ⟨-, hr1⟩ := ite_shard_ok hr1
      obtain ⟨-, hr1⟩ := ite_shard_ok hr1
      obtain ⟨-, hr1⟩ := ite_shard_ok hr1
      obtain ⟨-, hr1⟩ := ite_shard_ok hr1
      obtain ⟨-, hr1⟩ := ite_shard_ok hr1
      obtain ⟨-, hr1⟩ := ite_shard_ok hr1
      obtain ⟨hacp, hr1⟩ := ite_shard_ok hr1
      obtain ⟨-, hr1⟩ := ite_shard_ok hr1
      obtain ⟨hactEq, -⟩ := ite_shard_ok hr1
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hacp hactEq
      exact ⟨(selectActiveCircuits_ok01 _ _).resolve_left hacp.1,
        (selectActivePrep_ok01 _ _).resolve_left hacp.2,
        (assertSameNatList_eq_one_iff _ _).mp
          ((assertSameNatList_zero_or_one _ _).resolve_left hactEq)⟩
    obtain ⟨hsc, hsp, hact⟩ := hsel
    rw [← hact] at hsc hsp
    simp only [List.all_cons, fixedActive_header hrel hs hha.1 hsc hsp, Bool.true_and]
    exact fixedActiveOk_bridgeG G hrel hs hrest prest _ _ _ _ _ _ _ hl hhr hok'

private theorem fixedActiveOk_of_verifyShardsG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {e : Nat} {headers : ShardHeaderList} {proofs : ShardProofList} {pinned : OpenedRound}
    {shard : Nat} {input : ByteList} {lch fch z0 acc : ExtGl}
    {pre : BatchPreamble Goldilocks Digest}
    (hh : LRel HeaderRel (shardHeaderListToList headers) pre.headers.toList)
    (hok : (verifyShardsWithFloorG G e m headers proofs pinned shard input lch fch z0 acc).ok = 1) :
    Admissible.fixedActiveOk sys pre = true := by
  unfold Admissible.fixedActiveOk
  rw [← Array.all_toList]
  exact fixedActiveOk_bridgeG G hrel hs headers proofs pinned shard input lch fch z0 acc
    pre.headers.toList hh hok

private theorem verifyBatchG_row_msg_pow (G : ByteOracleFn) {sys : SysKey}
    {batch : StarkWire.BatchProof} (hok : (verifyBatchWithFloorG G 1 sys batch).ok ≠ 0) :
    batchRowsOk (circuitRowWeights sys.circuits) batch.headers 0 = 1 ∧
      rowBudgetOk sys batch.headers = 1 ∧
      (∀ h ∈ shardHeaderListToList batch.headers, ∀ ld, natInList h.logDegrees ld = 1 →
        ld + sys.params.logBlowup ≤ 32) ∧
      assertClosurePairs batch.messages u64Zero u64Zero 0 = 1 ∧
      (assertClosureWidthsLoop batch.messages (systemRomWidths sys.circuits) 0).fst ≠ 0 ∧
      (assertClosureWidthsLoop batch.messages (systemRomWidths sys.circuits) 0).snd ≤
        shardHeaderListLen batch.headers * natListLen (systemRomWidths sys.circuits) ∧
      (∀ p ∈ shardProofListToList batch.proofs, PowOk sys p) := by
  unfold verifyBatchWithFloorG at hok
  dsimp +zetaHave only at hok
  obtain ⟨-, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨hp, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨-, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨-, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨hrows, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨hbud, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨hcp, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨-, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨hcw, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨-, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨-, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨-, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨ht, -⟩ := ite_batch_ne_zero hok
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, not_or, not_not,
    Nat.not_lt] at hp hrows hbud hcp hcw ht
  refine ⟨(WireBridge.batchRowsOk_zero_or_one _ _ _).resolve_left hrows,
    (WireBridge.rowBudgetOk_zero_or_one _ _).resolve_left hbud,
    verifyShardsWithFloorG_headers G _ (fun _ _ _ _ _ _ _ _ hs => by
      obtain ⟨-, -, -, hld, -, -, -, hpcs⟩ := verifyShardG_pcs G hs
      obtain ⟨-, -, -, -, -, -, hgm, hfit, -⟩ := pcsFriVerifyG_core G hpcs
      intro ld hmem; rw [hld] at hmem; have := hfit ld hmem; omega) _ _ _ _ _ _ _ _ _ ht.1,
    (assertClosurePairs_zero_or_one _ _ _ _).resolve_left hcp,
    hcw.1, hcw.2,
    verifyShardsWithFloorG_proofs G _ (fun _ _ _ _ _ _ _ _ hs => by
      obtain ⟨-, -, -, -, -, -, -, hpcs⟩ := verifyShardG_pcs G hs
      obtain ⟨-, -, -, hpowV, -, hq0, -, -, -⟩ := pcsFriVerifyG_core G hpcs
      exact ⟨hpowV, hq0⟩) _ _ _ _ _ _ _ _ _
      (by rw [← shardProofListLen_eq, ← shardHeaderListLen_eq, hp]) ht.1⟩

private theorem verifyRootBytesWithFloorG_pinned_decode_rowBudget (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true) :
    (∃ cs, Wire.decodeClaims cb = some cs ∧
        ClaimsRel (readClaims (ofBytes cb.data.toList)).val cs.toList) ∧
      ∃ a S, decodeBatchPinned pb = some a ∧ k.toPinnedSystem = some S ∧
        PinnedBatchRel (readBatchProof 1 (ofBytes pb.data.toList)).val a ∧
        Stark.Admissible.rowBudgetOk S (Ix.Cert.MultiStark.Pinned.aiurProfile k).bounds
          a.batch.preamble = true := by
  obtain ⟨hpin, -, S, hps, hbs, -, -, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  have hadm : Ix.Cert.MultiStark.Pinned.keyAdmissionOk k = true := by
    simp only [Ix.Cert.MultiStark.Pinned.keyOk, Bool.and_eq_true] at hkey
    exact hkey.1.1.2
  obtain ⟨hrel, hcl, hpb, -⟩ := verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloorG_canonical G hacc
  rw [hp1] at hcan
  obtain ⟨a, ha, hrelB⟩ := hpb hpin hcan
  refine ⟨hcl, a, S, ha, hps, hrelB, ?_⟩
  have hvb : (verifyBatchWithFloorG G 1 (readSystem (ofBytes kb.data.toList)).val
      (readBatchProof (readSystem (ofBytes kb.data.toList)).val.params.pinning
        (ofBytes pb.data.toList)).val).ok ≠ 0 := by
    unfold verifyRootBytesWithFloorG at hacc; dsimp only at hacc
    obtain ⟨-, hacc⟩ := ite_nat_eq_one hacc
    obtain ⟨-, hacc⟩ := ite_nat_eq_one hacc
    obtain ⟨-, hacc⟩ := ite_nat_eq_one hacc
    obtain ⟨-, hacc⟩ := ite_nat_eq_one hacc
    obtain ⟨-, hacc⟩ := ite_nat_eq_one hacc
    obtain ⟨hv, -⟩ := ite_nat_eq_one hacc
    simpa using hv
  rw [hp1] at hvb
  obtain ⟨hrows, hbud, hlog, -⟩ := verifyBatchG_row_msg_pow G hvb
  exact rowBudgetOk_bridge hrel hps hbs hadm hp1 hrelB.1.1 hrows hbud hlog

private theorem verifyRootBytesWithFloorG_pinned_policy (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true) :
    ∃ a, decodeBatchPinned pb = some a ∧
      Ix.Cert.MultiStark.Pinned.messagesOk k a.batch.preamble.headers.size
        a.batch.preamble.messages = true ∧
      Ix.Cert.MultiStark.Pinned.batchRowsOk k a.batch.preamble = true ∧
      Ix.Cert.MultiStark.Pinned.powWitnessesOk k.params a.batch = true ∧
      Wire.decodeMessages (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) =
        some a.batch.preamble.messages ∧
      Ix.Cert.MultiStark.Pinned.batchPolicyOk k
        (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true := by
  obtain ⟨hpin, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloorG_canonical G hacc
  rw [hp1] at hcan
  obtain ⟨a, ha, hrelB⟩ := hpb hpin hcan
  have hvb : (verifyBatchWithFloorG G 1 (readSystem (ofBytes kb.data.toList)).val
      (readBatchProof (readSystem (ofBytes kb.data.toList)).val.params.pinning
        (ofBytes pb.data.toList)).val).ok ≠ 0 := by
    unfold verifyRootBytesWithFloorG at hacc; dsimp only at hacc
    obtain ⟨-, hacc⟩ := ite_nat_eq_one hacc
    obtain ⟨-, hacc⟩ := ite_nat_eq_one hacc
    obtain ⟨-, hacc⟩ := ite_nat_eq_one hacc
    obtain ⟨-, hacc⟩ := ite_nat_eq_one hacc
    obtain ⟨-, hacc⟩ := ite_nat_eq_one hacc
    obtain ⟨hv, -⟩ := ite_nat_eq_one hacc
    simpa using hv
  rw [hp1] at hvb
  have hnomem : Ix.Cert.MultiStark.Pinned.keyHasForbiddenMemseg k = false := by
    simp only [Ix.Cert.MultiStark.Pinned.keyOk, Bool.and_eq_true, Bool.not_eq_true'] at hkey
    exact hkey.2
  obtain ⟨hrows, -, -, hpairs, hw, hcount, hpowM⟩ := verifyBatchG_row_msg_pow G hvb
  have hH := hrelB.1.1
  have hlenH : (shardHeaderListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length =
      a.batch.preamble.headers.size := hH.length_eq
  have hmsg : Ix.Cert.MultiStark.Pinned.messagesOk k a.batch.preamble.headers.size
      a.batch.preamble.messages = true := by
    refine messagesOk_of_mirror hrel (keyRomWidthsMirrorOk_of_rowWeights hwt) hnomem hunseg
      hrelB.1.2.1 (readBatchProof_messagesBytes 1 _) hpairs hw ?_
    rw [← hlenH, ← shardHeaderListLen_eq]
    exact hcount
  have hrw := batchRowsOk_bridge hrel hwt hH hrows
  have hpow := powWitnessesOk_bridge hrel hrelB.1.2.2 hpowM
  have hdm := decodeMessages_proofMessagesBytes ha (messagesWireOk_of hrelB.1.2.1 hpairs)
  refine ⟨a, ha, hmsg, hrw, hpow, hdm, ?_⟩
  unfold Ix.Cert.MultiStark.Pinned.batchPolicyOk
  rw [hdm, ha]
  simp [hmsg, hrw, hpow]

/-! ## Section 1: `WireBridge.Accept` -/

/-- Oracle-parameterized `Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedQ`: replaces
`Profile.verifyBytesPinnedWith` with `Cryptix.CertiFRI.Stark.Profile.verifyBytesPinnedOfWith`. -/
def verifyBatchBytesPinnedQOf (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (G : ByteOracleFn) (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) : Bool :=
  match decodeKey vkBytes with
  | none => false
  | some key =>
    Ix.Cert.MultiStark.Pinned.keyOk key
      && Ix.Cert.MultiStark.Pinned.batchPolicyOk key messagesBytes proofBytes
      && (Ix.Cert.MultiStark.Pinned.aiurProfile key).verifyBytesPinnedOfWith qlog G
           vkBytes claimsBytes messagesBytes proofBytes

/-- Oracle-parameterized `Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned`:
`verifyBatchBytesPinnedQOf` at `Stark.quotientLog` and the proof's messages. -/
def verifyBatchBytesPinnedOf (G : ByteOracleFn)
    (vkBytes claimsBytes proofBytes : ByteArray) : Bool :=
  verifyBatchBytesPinnedQOf Stark.quotientLog G vkBytes claimsBytes
    (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes

theorem verifyBatchBytesPinnedOf_eq_q (G : ByteOracleFn)
    (vkBytes claimsBytes proofBytes : ByteArray) :
    verifyBatchBytesPinnedOf G vkBytes claimsBytes proofBytes =
      verifyBatchBytesPinnedQOf Stark.quotientLog G vkBytes claimsBytes
        (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes :=
  rfl

theorem verifyBatchBytesPinnedQOf_keyedDigest (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) :
    verifyBatchBytesPinnedQOf qlog Encoding.keyedDigest vkBytes claimsBytes messagesBytes
        proofBytes =
      Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedQ qlog vkBytes claimsBytes messagesBytes
        proofBytes := by
  unfold verifyBatchBytesPinnedQOf Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedQ
  cases decodeKey vkBytes with
  | none => rfl
  | some key =>
    simp only [Profile.verifyBytesPinnedOf_keyedDigestWith]

theorem verifyBatchBytesPinnedOf_keyedDigest (vkBytes claimsBytes proofBytes : ByteArray) :
    verifyBatchBytesPinnedOf Encoding.keyedDigest vkBytes claimsBytes proofBytes =
      Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned vkBytes claimsBytes proofBytes :=
  verifyBatchBytesPinnedQOf_keyedDigest Stark.quotientLog vkBytes claimsBytes
    (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes

theorem verifyBatchBytesPinnedQOf_to_profile {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {G : ByteOracleFn} {vkBytes claimsBytes messagesBytes proofBytes : ByteArray} {k : Key}
    (hk : decodeKey vkBytes = some k)
    (h : verifyBatchBytesPinnedQOf qlog G vkBytes claimsBytes messagesBytes proofBytes = true) :
    (Ix.Cert.MultiStark.Pinned.aiurProfile k).verifyBytesPinnedOfWith qlog G
      vkBytes claimsBytes messagesBytes proofBytes = true := by
  unfold verifyBatchBytesPinnedQOf at h
  simp only [hk, Bool.and_eq_true] at h
  exact h.2

theorem verifyBatchBytesPinnedOf_to_profile {G : ByteOracleFn}
    {vkBytes claimsBytes proofBytes : ByteArray} {k : Key}
    (hk : decodeKey vkBytes = some k)
    (h : verifyBatchBytesPinnedOf G vkBytes claimsBytes proofBytes = true) :
    (Ix.Cert.MultiStark.Pinned.aiurProfile k).verifyBytesPinnedOf G
      vkBytes claimsBytes (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
      true := by
  rw [Profile.verifyBytesPinnedOf_eq_with]
  exact verifyBatchBytesPinnedQOf_to_profile hk h

/-- Acceptance of `verifyBatchBytesPinnedQOf` from decoded objects, Ix's key and batch policy
checks, the profile's pinned preamble checks, and `ByteOracle.verifyBatchPinnedOfWith`. -/
theorem verifyBatchBytesPinnedQOf_of {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {G : ByteOracleFn} {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    {key : Key} {sys : System Goldilocks Digest} {expected : Array (Array Goldilocks)}
    {msgs : Array (Stark.BatchMessage Goldilocks)} {pb : PinnedBatch}
    (hk : decodeKey vkBytes = some key) (hkey : Ix.Cert.MultiStark.Pinned.keyOk key = true)
    (hs : key.toPinnedSystem = some sys) (hc : Wire.decodeClaims claimsBytes = some expected)
    (hm : Wire.decodeMessages messagesBytes = some msgs)
    (hb : decodeBatchPinned proofBytes = some pb)
    (hbatch : (Ix.Cert.MultiStark.Pinned.messagesOk key pb.batch.preamble.headers.size msgs
      && Ix.Cert.MultiStark.Pinned.batchRowsOk key pb.batch.preamble
      && Ix.Cert.MultiStark.Pinned.powWitnessesOk key.params pb.batch) = true)
    (hpre : (Ix.Cert.MultiStark.Pinned.aiurProfile key).pinnedPreambleChecks sys pb.batch = true)
    (hv : ByteOracle.verifyBatchPinnedOfWith qlog
      (Ix.Cert.MultiStark.Pinned.aiurProfile key).multiArity .v6Batch G
      (v6BatchInit key) sys pb = true)
    (hcl : Cryptix.CertiFRI.P3.batchClaims pb.batch = expected) (hml : pb.batch.preamble.messages = msgs)
    (hst : (Ix.Cert.MultiStark.Pinned.aiurProfile key).statementAdmitted sys expected msgs = true) :
    verifyBatchBytesPinnedQOf qlog G vkBytes claimsBytes messagesBytes proofBytes = true := by
  have hfri : sys.fri = (Ix.Cert.MultiStark.Pinned.aiurProfile key).fri := toPinnedSystem_fri hs
  have hpol : Ix.Cert.MultiStark.Pinned.batchPolicyOk key messagesBytes proofBytes = true := by
    simpa [Ix.Cert.MultiStark.Pinned.batchPolicyOk, hm, hb] using hbatch
  have hbytes : (Ix.Cert.MultiStark.Pinned.aiurProfile key).verifyBytesPinnedOfWith qlog G
      vkBytes claimsBytes messagesBytes proofBytes = true := by
    have hzk : (Ix.Cert.MultiStark.Pinned.aiurProfile key).zk = false := rfl
    have hp : (Ix.Cert.MultiStark.Pinned.aiurProfile key).stage1Pinning = true := rfl
    unfold Profile.verifyBytesPinnedOfWith
    simp only [hzk, hp, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hk, hs,
      hfri, ne_eq, not_true_eq_false, hc, hm, hb, hpre, hv, carriesStatement, hcl, hml,
      decide_true, Bool.and_self, hst]
  simp [verifyBatchBytesPinnedQOf, hk, hkey, hpol, hbytes]

/-- An accepting root verifier compared the claims of its batch with the claims bytes
(arbitrary `G`). -/
theorem verifyRootBytesWithFloorG_assertClaims (G : ByteOracleFn)
    {ef r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteList}
    (hacc : verifyRootBytesWithFloorG G ef r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      kb cb pb = 1) :
    (readSystem kb).ok = 1 ∧ (readBatchProof (readSystem kb).val.params.pinning pb).ok = 1 ∧
      (verifyBatchWithFloorG G ef (readSystem kb).val
          (readBatchProof (readSystem kb).val.params.pinning pb).val).ok ≠ 0 ∧
      assertSameClaims (verifyBatchWithFloorG G ef (readSystem kb).val
        (readBatchProof (readSystem kb).val.params.pinning pb).val).claims
        (readClaims cb).val = 1 := by
  unfold verifyRootBytesWithFloorG at hacc
  dsimp only at hacc
  split_ifs at hacc
  rename_i _ _ hs _ hb hv
  exact ⟨(readSystem_ok01 _).resolve_left (by simpa using hs),
    (readBatchProof_ok01 _ _).resolve_left (by simpa using hb), by simpa using hv, hacc⟩

/-- An accepted mirror batch returns the claims of its headers (arbitrary `G`). -/
theorem verifyBatchWithFloorG_claims (G : ByteOracleFn) {sys : SysKey}
    {batch : StarkWire.BatchProof} (h : (verifyBatchWithFloorG G 1 sys batch).ok ≠ 0) :
    (verifyBatchWithFloorG G 1 sys batch).claims = CompressWrapPure.batchClaims batch.headers := by
  unfold verifyBatchWithFloorG at h ⊢
  dsimp +zetaHave only at h ⊢
  repeat'
    (obtain ⟨hc, h⟩ := ite_batch_ne_zero h
     rw [ite_eq_right hc])

/-- **An accepted mirror batch (arbitrary `G`)**: between `1` and `65536` shards, one proof per
header, its challenges drawn, its messages' lookup sum defined, and every shard accepted. -/
theorem verifyBatchWithFloorG_parts (G : ByteOracleFn) {ef : Nat} {sys : SysKey}
    {batch : StarkWire.BatchProof} (h : (verifyBatchWithFloorG G ef sys batch).ok ≠ 0) :
    shardHeaderListLen batch.headers ≠ 0 ∧ shardHeaderListLen batch.headers ≤ 65536 ∧
      shardProofListLen batch.proofs = shardHeaderListLen batch.headers ∧
      (batchChallengesG G sys batch.headers batch.messages batch.pinned).ok = 1 ∧
      (messagesAcc extZero batch.messages
        (batchChallengesG G sys batch.headers batch.messages batch.pinned).lch
        (batchChallengesG G sys batch.headers batch.messages batch.pinned).fch).ok = 1 ∧
      (verifyShardsWithFloorG G ef sys batch.headers batch.proofs batch.pinned 0
        (batchChallengesG G sys batch.headers batch.messages batch.pinned).input
        (batchChallengesG G sys batch.headers batch.messages batch.pinned).lch
        (batchChallengesG G sys batch.headers batch.messages batch.pinned).fch
        (batchChallengesG G sys batch.headers batch.messages batch.pinned).z0
        (messagesAcc extZero batch.messages
          (batchChallengesG G sys batch.headers batch.messages batch.pinned).lch
          (batchChallengesG G sys batch.headers batch.messages batch.pinned).fch).lastAcc).ok
        = 1 := by
  unfold verifyBatchWithFloorG at h
  dsimp +zetaHave only at h
  obtain ⟨hn, h⟩ := ite_batch_ne_zero h
  obtain ⟨hp, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨hb, h⟩ := ite_batch_ne_zero h
  obtain ⟨hm, h⟩ := ite_batch_ne_zero h
  obtain ⟨ht, _⟩ := ite_batch_ne_zero h
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not,
    decide_eq_true_eq, Nat.not_lt] at hn hp hb hm ht
  exact ⟨hn.1, hn.2, hp,
    (batchChallengesG_ok01 G _ _ _ _).resolve_left hb,
    (CompressWrapSpec.messagesAcc_ok_zero_or_one _ _ _ _).resolve_left hm,
    (verifyShardsWithFloorG_ok01 G _ _ _ _ _ _ _ _ _ _ _).resolve_left ht.1⟩

/-- An accepted mirror batch accepted every shard from the challenges of its preamble
(arbitrary `G`). -/
theorem verifyBatchWithFloorG_shards (G : ByteOracleFn) {ef : Nat} {sys : SysKey}
    {batch : StarkWire.BatchProof} (h : (verifyBatchWithFloorG G ef sys batch).ok ≠ 0) :
    ∃ (input : ByteList) (lch fch z0 acc : ExtGl),
      (verifyShardsWithFloorG G ef sys batch.headers batch.proofs batch.pinned 0 input lch fch z0
        acc).ok = 1 :=
  ⟨_, _, _, _, _, (verifyBatchWithFloorG_parts G h).2.2.2.2.2⟩

/-- `verifyBatchBytesPinnedOf_of_rootG` for `verifyBatchBytesPinnedQOf qlog G`. -/
theorem verifyBatchBytesPinnedQOf_of_rootG {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (G : ByteOracleFn) {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hcov : ∀ a, decodeBatchPinned pb = some a → preambleClaimsOk k a.batch.preamble = true)
    (hcore : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
      ByteOracle.verifyBatchPinnedOfWith qlog
        (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity .v6Batch G
        (v6BatchInit k) S a = true) :
    verifyBatchBytesPinnedQOf qlog G kb cb
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true := by
  obtain ⟨a, ha, hmsg, hrows, hpow, hdm, -⟩ :=
    verifyRootBytesWithFloorG_pinned_policy G hacc hk hkey hunseg hwt
  obtain ⟨⟨cs, hcs, hcrel⟩, a', S, ha', hS, hrelB, hbud⟩ :=
    verifyRootBytesWithFloorG_pinned_decode_rowBudget G hacc hk hkey
  rw [ha] at ha'
  cases ha'
  obtain ⟨hpin, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨hrel, -, -, -⟩ := verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  obtain ⟨-, -, hvb, hsame⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hvb hsame
  have hcl : Cryptix.CertiFRI.P3.batchClaims a.batch = cs := by
    refine batchClaims_eq hrelB.1.1 hcrel ?_
    rw [← verifyBatchWithFloorG_claims G hvb]
    exact (CompressWrapSpec.assertSameClaims_eq_one_iff _ _).mp hsame
  obtain ⟨input, lch, fch, z0, acc, hsh⟩ := verifyBatchWithFloorG_shards G hvb
  have hfix : Stark.Admissible.fixedActiveOk S a.batch.preamble = true :=
    fixedActiveOk_of_verifyShardsG G hrel hS hrelB.1.1 hsh
  have hpre : (Ix.Cert.MultiStark.Pinned.aiurProfile k).pinnedPreambleChecks S a.batch = true := by
    simp only [Profile.pinnedPreambleChecks, Profile.preambleChecks, Bool.and_eq_true]
    refine ⟨⟨hcov a ha, ?_, ?_⟩, hbud⟩
    · show (!true || _) = true
      simpa using hfix
    · exact hpow
  exact verifyBatchBytesPinnedQOf_of hk hkey hS hcs hdm ha
    (by simp [hmsg, hrows, hpow]) hpre (hcore a S ha hS) hcl rfl
    (by simp [Profile.statementAdmitted, Ix.Cert.MultiStark.Pinned.aiurProfile])

/-- **The pinned byte-level verifier from the root verifier (arbitrary `G`).** Lifts
`WireBridge.verifyBatchBytesPinned_of_root` to `verifyRootBytesWithFloorG G` and
`verifyBatchBytesPinnedOf G`. -/
theorem verifyBatchBytesPinnedOf_of_rootG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hcov : ∀ a, decodeBatchPinned pb = some a → preambleClaimsOk k a.batch.preamble = true)
    (hcore : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
      ByteOracle.verifyBatchPinnedOf
        (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity .v6Batch G
        (v6BatchInit k) S a = true) :
    verifyBatchBytesPinnedOf G kb cb pb = true :=
  verifyBatchBytesPinnedQOf_of_rootG (qlog := Stark.quotientLog) G hacc hk hkey hunseg hwt hcov
    hcore

/-! ## Section 2: `WireBridge.AcceptCore` -/

/-- **An accepted mirror shard (arbitrary `G`)**: lifts `WireBridge.verifyShard_ood` to
`verifyShardWithFloorG G`. -/
theorem verifyShardG_ood (G : ByteOracleFn) {e : Nat} {sys : SysKey}
    {header : StarkWire.ShardHeader} {shard : Nat} {proof : StarkWire.ShardProof}
    {input : ByteList} {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G e sys header shard proof input lch fch z0 pins).ok = 1) :
    (selectActiveCircuits sys.circuits proof.active).ok = 1 ∧
      (selectActivePrep sys.prepIndices proof.active).ok = 1 ∧
      (shardFiatShamirG G input shard proof.commitments.stage2 proof.commitments.quotient
        proof.intermediateAccs).ok = 1 ∧
      (claimsAcc extZero header.claims lch fch).ok = 1 ∧
      oodLoop (selectActiveCircuits sys.circuits proof.active).circuits
        (selectActivePrep sys.prepIndices proof.active).prepIndices proof.logDegrees
        proof.intermediateAccs proof.stage1Opened proof.stage2Opened proof.preprocessedOpened
        proof.quotientOpened (claimsAcc extZero header.claims lch fch).lastAcc lch fch
        (shardFiatShamirG G input shard proof.commitments.stage2 proof.commitments.quotient
          proof.intermediateAccs).alpha
        (shardFiatShamirG G input shard proof.commitments.stage2 proof.commitments.quotient
          proof.intermediateAccs).zeta = 1 ∧
      header.active = proof.active ∧ header.stage1 = proof.commitments.stage1 ∧
      header.logDegrees = proof.logDegrees ∧
      natListLen proof.active = sysCircuitListLen sys.circuits := by
  unfold verifyShardWithFloorG at hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨h10, hok⟩ := ite_shard_ok hok
  obtain ⟨hacp, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨h13, hok⟩ := ite_shard_ok hok
  obtain ⟨h14, hok⟩ := ite_shard_ok hok
  obtain ⟨h15, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨hfs, hok⟩ := ite_shard_ok hok
  obtain ⟨hca, hok⟩ := ite_shard_ok hok
  obtain ⟨hood, -⟩ := ite_shard_ok hok
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hacp hfs hca hood h13 h14 h15
  exact ⟨(selectActiveCircuits_ok01 _ _).resolve_left hacp.1,
    (selectActivePrep_ok01 _ _).resolve_left hacp.2,
    (shardFiatShamirG_ok01 G _ _ _ _ _).resolve_left hfs.1,
    (CompressWrapSpec.claimsAcc_ok_zero_or_one _ _ _ _).resolve_left hca,
    (CompressWrapSpec.oodLoop_zero_or_one _ _ _ _ _ _ _ _ _ _ _ _ _).resolve_left hood,
    (CompressWrapSpec.assertSameNatList_eq_one_iff _ _).mp
      ((CompressWrapSpec.assertSameNatList_zero_or_one _ _).resolve_left h13),
    (CompressWrapSpec.assertSameCap_eq_one_iff _ _).mp
      ((CompressWrapSpec.assertSameCap_zero_or_one _ _).resolve_left h14),
    (CompressWrapSpec.assertSameNatList_eq_one_iff _ _).mp
      ((CompressWrapSpec.assertSameNatList_zero_or_one _ _).resolve_left h15),
    by simpa using h10⟩

/-- **The constraint checks of a shard (arbitrary `G`).** Lifts
`WireBridge.constraintsOk_of_verifyShard` to `verifyShardWithFloorG G` and
`ByteOracle.challengerOf .v6Batch G`. -/
theorem constraintsOk_of_verifyShardG (G : ByteOracleFn) {e : Nat} {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G e m header shard p input lch fch z0 pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P)
    {beta gamma : GoldilocksExt3} (hb : ExtRel lch beta) (hg : ExtRel fch gamma)
    {s : Cryptix.CertiFRI.P3.ChallengerState} (hch : ChallengerRel { input := input, output := .nil } s)
    (hsh : shard < 2 ^ 32)
    (hsz : ((ByteOracle.challengerOf .v6Batch G).observeAll
      ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    {acc : GoldilocksExt3}
    (hacc : toF3 (claimsAcc extZero header.claims lch fch).lastAcc = tm acc)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    (hprep : ∀ j, j < (activeIndices P.active).length →
      (prepRowsAt p.preprocessedOpened (selectActivePrep m.prepIndices p.active).prepIndices j).ok
        ≠ 0 →
      LookRel (prepRowsAt p.preprocessedOpened
          (selectActivePrep m.prepIndices p.active).prepIndices j).prep
          ((preprocessedRows sys P ((activeIndices P.active).getD j 0)).getD 0 #[]) ∧
        LookRel (prepRowsAt p.preprocessedOpened
          (selectActivePrep m.prepIndices p.active).prepIndices j).prepNext
          ((preprocessedRows sys P ((activeIndices P.active).getD j 0)).getD 1 #[])) :
    constraintsOk sys P beta gamma acc
      (mainChallenges (ByteOracle.challengerOf .v6Batch G)
        ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).alpha
      (mainChallenges (ByteOracle.challengerOf .v6Batch G)
        ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).zeta
      = true := by
  obtain ⟨hsc, hsp, hfs, -, hood, -⟩ := verifyShardG_ood G hok
  obtain ⟨hbits, -, hc2, hcq, haccs, hlds, -, hqo, -, hs1o, hs2o⟩ := hP
  obtain ⟨hal, hze, -⟩ := shardFiatShamirG_bridge G hch hsh hc2 hcq haccs hsz hfs
  obtain ⟨-, hcirc, -, hidx⟩ := hrel
  obtain ⟨hbl, -⟩ := fixedActive_of_select _ _ _ _ _ _ hcirc hidx hbits hsc hsp
  have hsize : P.active.size = k.circuits.size := by
    rw [← Array.length_toList, hbl, Array.length_toList]
  have hsel := select_rel m.circuits p.active k.circuits.toList P.active.toList 0
    (by simpa using hcirc) hbits hsc
  rw [← activeIndices_eq] at hsel
  have hsysc : sys.circuits = k.circuits.map KeyCircuit.toCircuit := (toPinnedSystem_fields hs).1
  have hlt : ∀ ci ∈ activeIndices P.active, ci < k.circuits.size := fun ci h =>
    hsize ▸ lt_of_mem_activeIndices' h
  refine constraintsOk_bridge hb hg hal hze hacc hsel ?_ ?_ (by simp) hlds haccs hs1o hs2o hqo
    ?_ hood
  · intro kc hkc
    obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hkc
    apply hK
    have hci' : ci < k.circuits.toList.length := by simpa using hlt ci hci
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hci', Option.getD_some]
    exact List.getElem_mem hci'
  · intro pos hpos
    have hget : (activeIndices P.active).getD pos 0 = (activeIndices P.active)[pos] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
    have hci := hlt _ (List.getElem_mem hpos)
    rw [hget, hsysc, circuits_getD_map hci]
    simp [List.getD_eq_getElem?_getD, hpos]
  · intro j hj hokj
    rw [hsel.length_eq, List.length_map] at hj
    exact hprep j hj hokj

/-! ## Section 3: `WireBridge.AcceptShard` -/

/-- **One shard (arbitrary `G`).** Lifts `WireBridge.shardOkPinned_of_verifyShard` to
`verifyShardWithFloorG G`, `AcceptG.v6InputMmcsOf G`, `AcceptG.v6FriMmcsOf G`, and
`ByteOracle.challengerOf .v6Batch G`. -/
theorem shardOkPinned_of_verifyShardG (G : ByteOracleFn) (ma : Bool) {e : Nat} {m : SysKey}
    {k : Key} {sys : System Goldilocks Digest} (hrel : SysKeyRel m k)
    (hs : k.toPinnedSystem = some sys) {header : StarkWire.ShardHeader} {shard : Nat}
    {p : StarkWire.ShardProof} {input : ByteList} {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G e m header shard p input lch fch z0m pins).ok = 1)
    {H : Stark.ShardHeader Goldilocks Digest} (hH : HeaderRel header H)
    {P : Wire.ShardProof} (hP : ShardRel p P)
    {beta gamma z0 : GoldilocksExt3} (hb : ExtRel lch beta) (hg : ExtRel fch gamma)
    {s : Cryptix.CertiFRI.P3.ChallengerState} (hch : ChallengerRel { input := input, output := .nil } s)
    (hsh : shard < 2 ^ 32)
    (hsz : ((ByteOracle.challengerOf .v6Batch G).observeAll
      ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    (hprep : ∀ j, j < (activeIndices P.active).length →
      (prepRowsAt p.preprocessedOpened (selectActivePrep m.prepIndices p.active).prepIndices j).ok
        ≠ 0 →
      LookRel (prepRowsAt p.preprocessedOpened
          (selectActivePrep m.prepIndices p.active).prepIndices j).prep
          ((preprocessedRows sys P ((activeIndices P.active).getD j 0)).getD 0 #[]) ∧
        LookRel (prepRowsAt p.preprocessedOpened
          (selectActivePrep m.prepIndices p.active).prepIndices j).prepNext
          ((preprocessedRows sys P ((activeIndices P.active).getD j 0)).getD 1 #[]))
    {pinsA : Array (Array GoldilocksExt3)}
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hshape : Stark.shapeOkWith qlog sys P = true)
    (hzeta : zetaOk P
      (mainChallenges (ByteOracle.challengerOf .v6Batch G)
        ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).zeta = true)
    (hpp : pinningPointOk sys.fri.logBlowup P z0 = true)
    (htc : tensorCapOk sys.fri (claimShape (openingClaimsPinned sys P
      (mainChallenges (ByteOracle.challengerOf .v6Batch G)
        ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).zeta
      z0 pinsA)) = true)
    (hpcs : (if ma then
        verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
          (ByteOracle.challengerOf .v6Batch G)
          (mainChallenges (ByteOracle.challengerOf .v6Batch G)
            ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).state sys.fri
          (openingClaimsPinned sys P (mainChallenges (ByteOracle.challengerOf .v6Batch G)
            ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).zeta z0 pinsA)
          P.openingProof
      else
        verifyClaimsFromTensor (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
          (ByteOracle.challengerOf .v6Batch G)
          (mainChallenges (ByteOracle.challengerOf .v6Batch G)
            ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).state sys.fri
          (openingClaimsPinned sys P (mainChallenges (ByteOracle.challengerOf .v6Batch G)
            ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).zeta z0 pinsA)
          P.openingProof)
      = true) :
    shardOkPinnedWith qlog ma (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
      (ByteOracle.challengerOf .v6Batch G) sys s beta gamma z0 shard H pinsA P = true := by
  obtain ⟨-, -, -, hca, -, hact, hs1, hld, -⟩ := verifyShardG_ood G hok
  obtain ⟨hacc1, hacc2⟩ := claimsAcc_bridge hb hg hH.2.2.2 hca
  have hcons := constraintsOk_of_verifyShardG G hrel hs hok hP hb hg hch hsh hsz hacc2.symm hK hprep
  have hA : H.active = P.active := by
    apply Array.ext'
    have h1 := hH.1
    rw [hact] at h1
    exact bits_unique h1 hP.1
  have hS : H.stage1Commit = P.stage1Commit := by
    have h1 := hH.2.1
    rw [hs1] at h1
    exact capRel_unique h1 hP.2.1
  have hL : H.logDegrees = P.logDegrees := by
    apply Array.ext'
    have h1 := hH.2.2.1
    rw [hld] at h1
    exact lrelEq_unique h1 hP.2.2.2.2.2.1
  unfold shardOkPinnedWith checkAfterChallengesPinned
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨hshape, hA⟩, hS⟩, hL⟩, hacc1, ⟨⟨⟨⟨hzeta, hpp⟩, htc⟩, hpcs⟩, hcons⟩⟩

/-! ## Section 4: `WireBridge.AcceptBatch` -/

/-- Every shard of an accepted run of `verifyShardsWithFloorG G` is accepted. -/
theorem verifyShardsG_at (G : ByteOracleFn) {e : Nat} {sys : SysKey} :
    ∀ (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat)
      (input : ByteList) (lch fch z0 acc : ExtGl),
      (verifyShardsWithFloorG G e sys headers proofs pinned shard input lch fch z0 acc).ok ≠ 0 →
      ∀ (i : Nat) (h : StarkWire.ShardHeader) (p : StarkWire.ShardProof),
        (shardHeaderListToList headers)[i]? = some h →
        (shardProofListToList proofs)[i]? = some p →
        (verifyShardWithFloorG G e sys h (shard + i) p input lch fch z0
          (nextPins (restPinsN pinned i))).ok = 1
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, hh, _ => by simp [shardHeaderListToList] at hh
  | .cons _ _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, hp => by
    simp [shardProofListToList] at hp
  | .cons h0 hrest, .cons p0 prest, pinned, shard, input, lch, fch, z0, acc, hok, i, h, p, hh,
      hp => by
    unfold verifyShardsWithFloorG at hok
    dsimp only at hok
    by_cases hr0 :
        (verifyShardWithFloorG G e sys h0 shard p0 input lch fch z0 (nextPins pinned)).ok = 0
    · simp [hr0] at hok
    have hr1 := (verifyShardWithFloorG_ok01 G e sys h0 shard p0 input lch fch z0
      (nextPins pinned)).resolve_left hr0
    rw [ite_eq_right (by rw [beq_iff_eq]; exact hr0)] at hok
    cases i with
    | zero =>
      simp only [shardHeaderListToList, shardProofListToList, List.getElem?_cons_zero,
        Option.some.injEq] at hh hp
      subst hh hp
      exact hr1
    | succ i =>
      simp only [shardHeaderListToList, shardProofListToList, List.getElem?_cons_succ] at hh hp
      have := verifyShardsG_at G hrest prest (restPins pinned) (shard + 1) input lch fch z0 _ hok
        i h p hh hp
      rw [show shard + 1 + i = shard + (i + 1) by omega] at this
      exact this

/-- Under pinning, accepted `batchChallengesG G` checked `pinsOk` and equals
`pinnedFiatShamirG G`. -/
theorem batchChallengesG_pinned (G : ByteOracleFn) {sys : SysKey} {hs : ShardHeaderList}
    {ms : BatchMessageList} {pinned : OpenedRound} (hp : sys.params.pinning = 1)
    (h : (batchChallengesG G sys hs ms pinned).ok = 1) :
    CompressWrapPure.pinsOk sys.circuits sys.prepIndices hs pinned = 1 ∧
      batchChallengesG G sys hs ms pinned =
        pinnedFiatShamirG G sys.transcriptLimbs (optCommitCap sys.prepCommit) hs ms pinned := by
  unfold batchChallengesG at h ⊢
  simp only [hp, beq_self_eq_true, ↓reduceIte] at h ⊢
  by_cases h0 : CompressWrapPure.pinsOk sys.circuits sys.prepIndices hs pinned = 0
  · simp [h0] at h
  · simp only [h0, beq_iff_eq, ↓reduceIte, and_true]
    exact (pinsOk_ok01 _ _ _ _).resolve_left h0

/-- The point `z₀` and the state after it under oracle `G`. -/
def zOfG (G : ByteOracleFn) (init : Cryptix.CertiFRI.P3.ChallengerState) (sys : System Goldilocks Digest)
    (a : PinnedBatch) : GoldilocksExt3 × Cryptix.CertiFRI.P3.ChallengerState :=
  (ByteOracle.challengerOf .v6Batch G).sampleExt
    ((ByteOracle.challengerOf .v6Batch G).observeAll init (batchFirstMessage sys a.batch.preamble))

/-- The lookup challenges `β`, `γ` and the state every shard forks from under oracle `G`. -/
def lcOfG (G : ByteOracleFn) (init : Cryptix.CertiFRI.P3.ChallengerState) (sys : System Goldilocks Digest)
    (a : PinnedBatch) : GoldilocksExt3 × GoldilocksExt3 × Cryptix.CertiFRI.P3.ChallengerState :=
  lookupChallenges (ByteOracle.challengerOf .v6Batch G)
    ((ByteOracle.challengerOf .v6Batch G).observeAll (zOfG G init sys a).2
      (pinnedMessage a.pinned))

theorem zOfG_keyedDigest (init : Cryptix.CertiFRI.P3.ChallengerState) (sys : System Goldilocks Digest)
    (a : PinnedBatch) : zOfG Encoding.keyedDigest init sys a = zOf init sys a :=
  rfl

theorem lcOfG_keyedDigest (init : Cryptix.CertiFRI.P3.ChallengerState) (sys : System Goldilocks Digest)
    (a : PinnedBatch) : lcOfG Encoding.keyedDigest init sys a = lcOf init sys a :=
  rfl

/-- **CertiFRI's pinned batch verifier, conjunct by conjunct (arbitrary `G`).** -/
theorem verifyBatchPinnedOf_of_parts {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (G : ByteOracleFn) (ma : Bool) (init : Cryptix.CertiFRI.P3.ChallengerState)
    (sys : System Goldilocks Digest) (a : PinnedBatch)
    (hne : a.batch.preamble.headers.size ≠ 0)
    (hsz : a.batch.preamble.headers.size = a.batch.proofs.size)
    (hpins : Cryptix.CertiFRI.Stark.pinsOk sys a.batch.preamble a.pinned = true)
    (hmsg : (messagesAccumulator (lcOfG G init sys a).1 (lcOfG G init sys a).2.1
      (msgsOf a)).1 = true)
    (hshards : ∀ (i : Nat) (H : Stark.ShardHeader Goldilocks Digest) (P : Wire.ShardProof),
      a.batch.preamble.headers[i]? = some H → a.batch.proofs[i]? = some P →
      shardOkPinnedWith qlog ma (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
        (ByteOracle.challengerOf .v6Batch G) sys
        (lcOfG G init sys a).2.2 (lcOfG G init sys a).1 (lcOfG G init sys a).2.1
        (zOfG G init sys a).1 i H (a.pinned.getD i #[]) P = true)
    (hres : (a.batch.proofs.foldl (fun total proof => total + residual proof)
      (messagesAccumulator (lcOfG G init sys a).1 (lcOfG G init sys a).2.1 (msgsOf a)).2 == 0)
      = true) :
    verifyBatchPinnedWith qlog ma (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
      (ByteOracle.challengerOf .v6Batch G) init sys a = true := by
  unfold verifyBatchPinnedWith
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨by rw [bne_iff_ne]; exact hne, by rw [beq_iff_eq]; exact hsz⟩, hpins⟩, ⟨hmsg, ?_⟩,
    hres⟩
  rw [List.all_eq_true]
  rintro ⟨⟨H, P⟩, i⟩ hmem
  have hget := List.mem_zipIdx_iff_getElem?.mp hmem
  dsimp only at hget
  obtain ⟨hi, hgi⟩ := List.getElem?_eq_some_iff.mp hget
  rw [List.getElem_zip] at hgi
  obtain ⟨h1, h2⟩ := Prod.mk.inj hgi
  have hm := hi
  rw [List.length_zip] at hm
  obtain ⟨hi1, hi2⟩ := Nat.lt_min.mp hm
  exact hshards i H P
    (Array.getElem?_toList.symm.trans ((List.getElem?_eq_getElem hi1).trans (congrArg some h1)))
    (Array.getElem?_toList.symm.trans ((List.getElem?_eq_getElem hi2).trans (congrArg some h2)))

theorem profile_verifyBatchPinnedOf (G : ByteOracleFn) (P : Profile)
    (init : Cryptix.CertiFRI.P3.ChallengerState) (sys : System Goldilocks Digest) (a : PinnedBatch) :
    ByteOracle.verifyBatchPinnedOf P.multiArity .v6Batch G init sys a =
      verifyBatchPinned P.multiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
        (ByteOracle.challengerOf .v6Batch G) init sys a :=
  rfl

theorem profile_verifyBatchPinnedOfWith (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (G : ByteOracleFn) (P : Profile) (init : Cryptix.CertiFRI.P3.ChallengerState)
    (sys : System Goldilocks Digest) (a : PinnedBatch) :
    ByteOracle.verifyBatchPinnedOfWith qlog P.multiArity .v6Batch G init sys a =
      verifyBatchPinnedWith qlog P.multiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
        (ByteOracle.challengerOf .v6Batch G) init sys a :=
  rfl

/-- Per-shard obligations beyond the mirror's acceptance under arbitrary oracle `G`. -/
structure ShardObligationsQG (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat) (G : ByteOracleFn)
    (ma : Bool) (m : SysKey) (sys : System Goldilocks Digest)
    (p : StarkWire.ShardProof) (P : Wire.ShardProof) (pinsA : Array (Array GoldilocksExt3))
    (z0 : GoldilocksExt3) (s : Cryptix.CertiFRI.P3.ChallengerState) (shard : Nat) : Prop where
  bufSize : ((ByteOracle.challengerOf .v6Batch G).observeAll
    ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard))
    (secondMessage P)).input.size ≤ 1024 * 2 ^ 64
  prep : PrepAligned m sys p P
  shape : Stark.shapeOkWith qlog sys P = true
  zeta : zetaOk P
    (mainChallenges (ByteOracle.challengerOf .v6Batch G)
      ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).zeta = true
  pinPoint : pinningPointOk sys.fri.logBlowup P z0 = true
  tensorCap : tensorCapOk sys.fri (claimShape (openingClaimsPinned sys P
    (mainChallenges (ByteOracle.challengerOf .v6Batch G)
      ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).zeta
    z0 pinsA)) = true
  pcs : (if ma then
      verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
        (ByteOracle.challengerOf .v6Batch G)
        (mainChallenges (ByteOracle.challengerOf .v6Batch G)
          ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).state sys.fri
        (openingClaimsPinned sys P (mainChallenges (ByteOracle.challengerOf .v6Batch G)
          ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).zeta z0 pinsA)
        P.openingProof
    else
      verifyClaimsFromTensor (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
        (ByteOracle.challengerOf .v6Batch G)
        (mainChallenges (ByteOracle.challengerOf .v6Batch G)
          ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).state sys.fri
        (openingClaimsPinned sys P (mainChallenges (ByteOracle.challengerOf .v6Batch G)
          ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).zeta z0 pinsA)
        P.openingProof)
    = true

/-- Batch obligations beyond the mirror's acceptance under arbitrary oracle `G`. -/
structure BatchObligationsQG (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat) (G : ByteOracleFn)
    (k : Key) (m : SysKey) (sys : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop where
  firstSize : ((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
    (batchFirstMessage sys a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64
  pinnedSize : ((ByteOracle.challengerOf .v6Batch G).observeAll (zOfG G (v6BatchInit k) sys a).2
    (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64
  residual : (a.batch.proofs.foldl (fun total proof => total + residual proof)
    (messagesAccumulator (lcOfG G (v6BatchInit k) sys a).1 (lcOfG G (v6BatchInit k) sys a).2.1
      (msgsOf a)).2 == 0) = true
  shards : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    ShardObligationsQG qlog G (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity m sys p P
      (a.pinned.getD i #[]) (zOfG G (v6BatchInit k) sys a).1
      (lcOfG G (v6BatchInit k) sys a).2.2 i

/-- `ShardObligationsQG` with the shipped shape check. -/
abbrev ShardObligationsG := ShardObligationsQG Stark.quotientLog

/-- `BatchObligationsQG` with the shipped shape check. -/
abbrev BatchObligationsG := BatchObligationsQG Stark.quotientLog

/-- **CertiFRI's pinned STARK verifier from the root verifier (arbitrary `G`).** Lifts
`WireBridge.verifyBatchPinnedQ_of_root` to `verifyRootBytesWithFloorG G` and
`ByteOracle.verifyBatchPinnedOfWith qlog`. -/
theorem verifyBatchPinnedOfWith_of_rootG {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (G : ByteOracleFn) {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S)
    (hob : BatchObligationsQG qlog G k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    ByteOracle.verifyBatchPinnedOfWith qlog
      (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity .v6Batch G
      (v6BatchInit k) S a = true := by
  obtain ⟨hpin, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloorG_canonical G hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'
  cases ha'
  obtain ⟨hsys1, hba1, hvb, -⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hba1 hvb
  obtain ⟨hn0, hn65, hplen, hbch, hmacc, hshs⟩ := verifyBatchWithFloorG_parts G hvb
  obtain ⟨hpins1, hbeq⟩ := batchChallengesG_pinned G hp1 hbch
  rw [hbeq] at hmacc hshs hbch
  obtain ⟨-, hlch, hfch, hch⟩ := pinnedFiatShamirG_of_bytes G kb pb hk hS hsys1 hba1 hrelB
    hob.firstSize hob.pinnedSize hbch
  have hHlen : (shardHeaderListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length =
      a.batch.preamble.headers.size := by
    rw [hrelB.1.1.length_eq, Array.length_toList]
  have hPlen : (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length =
      a.batch.proofs.size := by
    rw [hrelB.1.2.2.length_eq, Array.length_toList]
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  rw [profile_verifyBatchPinnedOfWith]
  refine verifyBatchPinnedOf_of_parts G _ _ _ _ ?_ ?_ ?_ ?_ ?_ hob.residual
  · rw [← hHlen, ← shardHeaderListLen_eq]
    exact hn0
  · rw [← hHlen, ← hPlen, ← shardHeaderListLen_eq, ← shardProofListLen_eq, hplen]
  · refine pinsOk_bridge_preamble hrel (decodeKey_check hk) hS hrelB.1.1 hrelB.2 ?_ hpins1
    refine verifyShardsWithFloorG_headers G _ (fun h _ _ _ _ _ _ _ hok => ?_) _ _ _ _ _ _ _ _ _ hne0
    obtain ⟨-, -, -, -, -, hact, -, -, hlen⟩ := verifyShardG_ood G hok
    rw [hact]
    exact hlen
  · exact (messagesAcc_bridge hlch hfch hrelB.1.2.1 hmacc).1
  · intro i H P hH hP'
    have hH' : a.batch.preamble.headers.toList[i]? = some H := by
      rw [Array.getElem?_toList]; exact hH
    have hP'' : a.batch.proofs.toList[i]? = some P := by
      rw [Array.getElem?_toList]; exact hP'
    obtain ⟨hiA, -⟩ := List.getElem?_eq_some_iff.mp hH'
    have hih : i < (shardHeaderListToList
        (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length := by
      rw [hHlen]; simpa using hiA
    have hip : i < (shardProofListToList
        (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length := by
      rw [← shardProofListLen_eq, hplen, shardHeaderListLen_eq]
      exact hih
    obtain ⟨H', hH1, hH⟩ := lrel_getElem_some hrelB.1.1 (List.getElem?_eq_getElem hih)
    obtain ⟨P', hP1, hP⟩ := lrel_getElem_some hrelB.1.2.2 (List.getElem?_eq_getElem hip)
    rw [hH'] at hH1
    rw [hP''] at hP1
    cases hH1
    cases hP1
    have hok := verifyShardsG_at G _ _ _ _ _ _ _ _ _ hne0 i _ _ (List.getElem?_eq_getElem hih)
      (List.getElem?_eq_getElem hip)
    rw [Nat.zero_add] at hok
    have hobi := hob.shards i _ _ (List.getElem?_eq_getElem hip) hP'
    have hsh : i < 2 ^ 32 := by
      have := shardHeaderListLen_eq (readBatchProof 1 (ofBytes pb.data.toList)).val.headers
      omega
    exact shardOkPinned_of_verifyShardG G _ hrel hS hok hH hP hlch hfch hch hsh hobi.bufSize hK
      hobi.prep hobi.shape hobi.zeta hobi.pinPoint hobi.tensorCap hobi.pcs

/-- `verifyBatchPinnedOfWith_of_rootG` with the shipped shape check. -/
theorem verifyBatchPinnedOf_of_rootG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S)
    (hob : BatchObligationsG G k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    ByteOracle.verifyBatchPinnedOf
      (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity .v6Batch G
      (v6BatchInit k) S a = true :=
  verifyBatchPinnedOfWith_of_rootG (qlog := Stark.quotientLog) G hacc hk hkey hK ha hS hob

/-- **The pinned byte-level verifier from the root verifier and obligations (arbitrary `G`).**
Lifts `WireBridge.verifyBatchBytesPinned_of_obligations`. -/
theorem verifyBatchBytesPinnedOf_of_obligationsG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hcov : ∀ a, decodeBatchPinned pb = some a → preambleClaimsOk k a.batch.preamble = true)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    (hob : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
      BatchObligationsG G k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    verifyBatchBytesPinnedOf G kb cb pb = true :=
  verifyBatchBytesPinnedOf_of_rootG G hacc hk hkey hunseg hwt hcov fun a S ha hS =>
    verifyBatchPinnedOf_of_rootG G hacc hk hkey hK ha hS (hob a S ha hS)

/-- `verifyBatchBytesPinnedOf_of_obligationsG` for `verifyBatchBytesPinnedQOf qlog G`. -/
theorem verifyBatchBytesPinnedQOf_of_obligationsG {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (G : ByteOracleFn) {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hcov : ∀ a, decodeBatchPinned pb = some a → preambleClaimsOk k a.batch.preamble = true)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    (hob : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
      BatchObligationsQG qlog G k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    verifyBatchBytesPinnedQOf qlog G kb cb
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true :=
  verifyBatchBytesPinnedQOf_of_rootG G hacc hk hkey hunseg hwt hcov fun a S ha hS =>
    verifyBatchPinnedOfWith_of_rootG G hacc hk hkey hK ha hS (hob a S ha hS)

/-! ## Section 5: `WireBridge.Residual` -/

/-- An accepted mirror batch ends its shard loop with a zero lookup sum (arbitrary `G`). -/
theorem verifyBatchWithFloorG_total (G : ByteOracleFn) {ef : Nat} {sys : SysKey}
    {batch : StarkWire.BatchProof} (h : (verifyBatchWithFloorG G ef sys batch).ok ≠ 0) :
    extIsZero (verifyShardsWithFloorG G ef sys batch.headers batch.proofs batch.pinned 0
        (batchChallengesG G sys batch.headers batch.messages batch.pinned).input
        (batchChallengesG G sys batch.headers batch.messages batch.pinned).lch
        (batchChallengesG G sys batch.headers batch.messages batch.pinned).fch
        (batchChallengesG G sys batch.headers batch.messages batch.pinned).z0
        (messagesAcc extZero batch.messages
          (batchChallengesG G sys batch.headers batch.messages batch.pinned).lch
          (batchChallengesG G sys batch.headers batch.messages batch.pinned).fch).lastAcc).lastAcc
      = 1 := by
  unfold verifyBatchWithFloorG at h
  dsimp +zetaHave only at h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨ht, _⟩ := ite_batch_ne_zero h
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at ht
  exact (WireBridge.extIsZero_zero_or_one _).resolve_left ht.2

/-- An accepted shard returns the last of its intermediate accumulators (arbitrary `G`). -/
theorem verifyShardWithFloorG_lastAcc (G : ByteOracleFn) {e : Nat} {sys : SysKey}
    {header : StarkWire.ShardHeader} {shard : Nat} {proof : StarkWire.ShardProof}
    {input : ByteList} {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G e sys header shard proof input lch fch z0 pins).ok = 1) :
    (verifyShardWithFloorG G e sys header shard proof input lch fch z0 pins).lastAcc =
      lastAcc proof.intermediateAccs := by
  revert hok
  unfold verifyShardWithFloorG
  dsimp only
  repeat refine ite_bad_lastAcc ?_
  intro _
  rfl

/-- **The shard loop's sum (arbitrary `G`)**: an accepted run of `verifyShardsWithFloorG G` from
`acc` returns, in the field model, `acc` plus the residuals of the related CertiFRI proofs. -/
theorem verifyShardsG_lastAcc (G : ByteOracleFn) {e : Nat} {sys : SysKey} :
    ∀ (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat)
      (input : ByteList) (lch fch z0 acc : ExtGl) (Ps : List Wire.ShardProof) (s : GoldilocksExt3),
      LRel ShardRel (shardProofListToList proofs) Ps → toF3 acc = GoldilocksExt3.toModel s →
      (verifyShardsWithFloorG G e sys headers proofs pinned shard input lch fch z0 acc).ok = 1 →
      toF3 (verifyShardsWithFloorG G e sys headers proofs pinned shard input lch fch z0 acc).lastAcc =
        GoldilocksExt3.toModel (Ps.foldl (fun total proof => total + Stark.residual proof) s)
  | .nil, .nil, _, _, _, _, _, _, _, [], _, _, hs, _ => by
    rw [verifyShardsWithFloorG]; exact hs
  | .nil, .nil, _, _, _, _, _, _, _, _ :: _, _, h, _, _ => by
    simp [shardProofListToList, LRel] at h
  | .nil, .cons _ _, _, _, _, _, _, _, _, _, _, _, _, hok => by
    rw [verifyShardsWithFloorG] at hok; cases hok
  | .cons _ _, .nil, _, _, _, _, _, _, _, _, _, _, _, hok => by
    rw [verifyShardsWithFloorG] at hok; cases hok
  | .cons _ _, .cons _ _, _, _, _, _, _, _, _, [], _, h, _, _ => by
    simp [shardProofListToList, LRel] at h
  | .cons h hrest, .cons p prest, pinned, shard, input, lch, fch, z0, acc, P :: Ps, s, hrel, hs,
      hok => by
    rw [verifyShardsWithFloorG] at hok ⊢
    dsimp only at hok ⊢
    split at hok
    · cases hok
    rename_i hr
    simp only [hr, Bool.false_eq_true, ↓reduceIte]
    have hr1 := (verifyShardWithFloorG_ok01 G e sys h shard p input lch fch z0
      (nextPins pinned)).resolve_left (by simpa using hr)
    have hs' : toF3 (extAdd acc
        (verifyShardWithFloorG G e sys h shard p input lch fch z0 (nextPins pinned)).lastAcc) =
        GoldilocksExt3.toModel (s + Stark.residual P) := by
      rw [toF3_extAdd, verifyShardWithFloorG_lastAcc G hr1, hs, residual_bridge hrel.1,
        GoldilocksExt3.toModel_add]
    rw [List.foldl_cons]
    exact verifyShardsG_lastAcc G hrest prest _ _ _ _ _ _ _ Ps _ hrel.2 hs' hok

/-- **CertiFRI's residual check from the root verifier (arbitrary `G`).** Lifts
`WireBridge.residual_of_root` to `verifyRootBytesWithFloorG G`. -/
theorem residual_of_rootG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S)
    (hfirst : ((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
      (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64)
    (hpinned : ((ByteOracle.challengerOf .v6Batch G).observeAll (zOfG G (v6BatchInit k) S a).2
      (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64) :
    (a.batch.proofs.foldl (fun total proof => total + residual proof)
      (messagesAccumulator (lcOfG G (v6BatchInit k) S a).1 (lcOfG G (v6BatchInit k) S a).2.1
        (msgsOf a)).2 == 0) = true := by
  obtain ⟨hpin, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloorG_canonical G hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'
  cases ha'
  obtain ⟨hsys1, hba1, hvb, -⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hba1 hvb
  have htot := verifyBatchWithFloorG_total G hvb
  obtain ⟨-, -, -, hbch, hmacc, hshs⟩ := verifyBatchWithFloorG_parts G hvb
  obtain ⟨-, hbeq⟩ := batchChallengesG_pinned G hp1 hbch
  rw [hbeq] at hmacc hshs hbch htot
  obtain ⟨-, hlch, hfch, -⟩ := pinnedFiatShamirG_of_bytes G kb pb hk hS hsys1 hba1 hrelB
    hfirst hpinned hbch
  have hm := (messagesAcc_bridge hlch hfch hrelB.1.2.1 hmacc).2
  have hsum := verifyShardsG_lastAcc G _ _ _ _ _ _ _ _ _ a.batch.proofs.toList _ hrelB.1.2.2 hm.symm
    hshs
  rw [(toF3_eq_zero_iff _).mpr htot, Array.foldl_toList] at hsum
  rw [GoldilocksExt3.beq_iff_toModel, GoldilocksExt3.toModel_zero]
  exact hsum.symm

/-! ## Private PCS-shape and `PrepAligned` helpers for `WireBridge.Runnable` -/

private theorem sampleIndices_v6Of (G : ByteOracleFn) (bits : Nat) :
    ∀ (count : Nat) (st : Cryptix.CertiFRI.P3.ChallengerState),
      ((ByteOracle.challengerOf .v6Batch G).sampleIndices bits count st).length = count ∧
        ∀ x ∈ (ByteOracle.challengerOf .v6Batch G).sampleIndices bits count st, x < 2 ^ bits
  | 0, _ => ⟨rfl, fun _ h => by cases h⟩
  | count + 1, st => by
    rw [Challenger.sampleIndices]
    obtain ⟨hl, hlt⟩ := sampleIndices_v6Of G bits count
      ((ByteOracle.challengerOf .v6Batch G).sampleBits st bits).2
    refine ⟨by rw [List.length_cons, hl], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.mod_lt _ (Nat.two_pow_pos bits)
    · exact hlt x hx

private theorem pcsChallengesOf_indices (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState)
    (params : FriParams) (claims : PcsClaims) (proof : PcsProof) :
    (AcceptG.pcsChallengesOf G s params claims proof).indices.size = params.numQueries ∧
      ∀ t, t < params.numQueries →
        (AcceptG.pcsChallengesOf G s params claims proof).indices.getD t 0 <
          2 ^ logMaxHeight params.logBlowup (claimShape claims) := by
  obtain ⟨st, hst⟩ : ∃ st, (AcceptG.pcsChallengesOf G s params claims proof).indices =
      ((ByteOracle.challengerOf .v6Batch G).sampleIndices
        (logMaxHeight params.logBlowup (claimShape claims)) params.numQueries st).toArray :=
    ⟨_, rfl⟩
  obtain ⟨hl, hlt⟩ := sampleIndices_v6Of G (logMaxHeight params.logBlowup (claimShape claims))
    params.numQueries st
  rw [hst]
  refine ⟨by rw [List.size_toArray, hl], fun t ht => ?_⟩
  exact hlt _ (getD_toArray_mem (hl.symm ▸ ht))

private theorem verifyClaimsFromTensor_of_partsOf (G : ByteOracleFn)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {params : FriParams} {claims : PcsClaims} {proof : PcsProof}
    (hw : widthsUniform claims = true)
    (hs : Fri.shapeOk (F := Goldilocks) params (claimShape claims) (claims.map (·.commitment))
      (claimPoints claims) (claimValues claims) proof = true)
    (hr : AcceptG.PcsRunOf G s params claims proof) :
    verifyClaimsFromTensor (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
      (ByteOracle.challengerOf .v6Batch G) s params claims proof = true := by
  have hlt : (List.range params.numQueries).all (fun t =>
      decide ((AcceptG.pcsChallengesOf G s params claims proof).indices.getD t 0 <
        2 ^ logMaxHeight params.logBlowup (claimShape claims))) = true := by
    rw [List.all_eq_true]
    intro t ht
    exact decide_eq_true ((pcsChallengesOf_indices G s params claims proof).2 t (List.mem_range.mp ht))
  have hn : ((AcceptG.pcsChallengesOf G s params claims proof).indices.size ==
      params.numQueries) = true :=
    beq_iff_eq.mpr (pcsChallengesOf_indices G s params claims proof).1
  show (widthsUniform claims && (Fri.shapeOk (F := Goldilocks) params (claimShape claims)
      (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) proof &&
    ((AcceptG.pcsChallengesOf G s params claims proof).powOk
      && ((AcceptG.pcsChallengesOf G s params claims proof).indices.size == params.numQueries)
      && (List.range params.numQueries).all (fun t =>
        decide ((AcceptG.pcsChallengesOf G s params claims proof).indices.getD t 0 <
          2 ^ logMaxHeight params.logBlowup (claimShape claims)))
      && inputChecks (AcceptG.v6InputMmcsOf G) params (claimShape claims)
        (claims.map (·.commitment)) proof.inputOpenings
        (AcceptG.pcsChallengesOf G s params claims proof).indices
      && (pcsResults params claims proof
        (AcceptG.pcsChallengesOf G s params claims proof)).all (·.ok)
      && commitChecks (AcceptG.v6FriMmcsOf G) params.numQueries
        (logMaxHeight params.logBlowup (claimShape claims)) (numRounds params (claimShape claims))
        proof.commitPhaseCommits proof.commitPhaseOpenings
        (AcceptG.pcsChallengesOf G s params claims proof).indices
        ((pcsResults params claims proof
          (AcceptG.pcsChallengesOf G s params claims proof)).map (·.rows))))) = true
  rw [hw, hs, hr.powOk, hn, hlt, hr.input, hr.queries, hr.commits]
  rfl

private theorem bitListListLen_sampleQueryIndicesG (G : ByteOracleFn) :
    ∀ (st : CompressWrapPure.ChallengerState) (n logGmax : Nat),
      bitListListLen (sampleQueryIndicesG G st n logGmax) = n
  | _, 0, _ => rfl
  | st, n + 1, logGmax => by
    simp only [sampleQueryIndicesG, bitListListLen,
      bitListListLen_sampleQueryIndicesG G _ n logGmax]
    omega

private theorem mmcsVerifyMultiG_len (G : ByteOracleFn) {cap : DigestBytesList} {rows : U64List3}
    {lhs : NatList} {indices : BitListList} {proof : DigestBytesList} {logMax : Nat}
    (h : mmcsVerifyMultiG G cap rows lhs indices proof logMax ≠ 0) :
    u64List3Len rows = bitListListLen indices := by
  unfold mmcsVerifyMultiG at h
  by_cases hl : (u64List3Len rows != bitListListLen indices) = true
  · rw [ite_eq_left hl] at h; exact absurd rfl h
  · simpa using hl

private theorem verifyCommitMultiG_sibs (G : ByteOracleFn) :
    ∀ (steps : CommitPhaseMultiStepList) (comms : MerkleCapList) (rows : U64List3)
      (indices : BitListList) (logCur maxLogArity : Nat),
      verifyCommitMultiG G steps comms rows indices logCur maxLogArity = 1 →
      ∀ st ∈ commitStepListToList steps, extGlListListLen st.siblingValues = bitListListLen indices
  | .nil, _, _, _, _, _, _ => by simp [commitStepListToList]
  | .cons _ _, .nil, _, _, _, _, h => by simp [verifyCommitMultiG] at h
  | .cons st srest, .cons c crest, rows, indices, logCur, mla, h => by
    intro st' hst'
    unfold verifyCommitMultiG at h
    dsimp only at h
    obtain ⟨-, h⟩ := ite_nat_eq_one h
    obtain ⟨h2, h⟩ := ite_nat_eq_one h
    obtain ⟨-, h⟩ := ite_nat_eq_one h
    obtain ⟨-, h⟩ := ite_nat_eq_one h
    simp only [commitStepListToList, List.mem_cons] at hst'
    rcases hst' with rfl | hst'
    · simpa using h2
    · rw [verifyCommitMultiG_sibs G srest crest _ _ _ _ h st' hst', bitListListLen_dropIndexBits]

private theorem pcsFriVerifyG_counts (G : ByteOracleFn) {postZetaInput : ByteList}
    {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt}
    {opening : StarkWire.FriProof} {s1c s2c qc prepCommit : DigestBytesList}
    {prepIndices : OptIdxList} {logDegrees : NatList} {zeta : ExtGl}
    {logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat}
    {pinning : Nat} {z0 : ExtGl}
    (hok : pcsFriVerifyG G postZetaInput stage1 stage2 qOpened prepOpt opening
      s1c s2c qc prepCommit prepIndices logDegrees zeta
      logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits pinning z0 = 1) :
    (∀ o ∈ batchOpeningListToList opening.inputOpenings, u64List3Len o.openedValues = numQueries)
      ∧ ∀ st ∈ commitStepListToList opening.commitPhaseOpenings,
        extGlListListLen st.siblingValues = numQueries := by
  unfold pcsFriVerifyG at hok
  dsimp only at hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  set logGmax := sumNatList (extractStepArities opening.commitPhaseOpenings) +
    (logBlowup + logFinalPolyLen)
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  have hlen : ∀ st, bitListListLen (sampleQueryIndicesG G st numQueries logGmax) = numQueries :=
    fun st => bitListListLen_sampleQueryIndicesG G st numQueries logGmax
  cases hio : opening.inputOpenings with
  | nil => rw [hio] at hok; cases hok
  | cons boS1 io1 =>
  cases io1 with
  | nil => rw [hio] at hok; cases hok
  | cons boS2 io2 =>
  cases io2 with
  | nil => rw [hio] at hok; cases hok
  | cons boQ io3 =>
  rw [hio] at hok
  dsimp only at hok
  obtain ⟨hs1, hok⟩ := ite_nat_eq_one hok
  obtain ⟨hs2, hok⟩ := ite_nat_eq_one hok
  obtain ⟨hsq, hok⟩ := ite_nat_eq_one hok
  have l1 := (mmcsVerifyMultiG_len G (by simpa using hs1)).trans (hlen _)
  have l2 := (mmcsVerifyMultiG_len G (by simpa using hs2)).trans (hlen _)
  have l3 := (mmcsVerifyMultiG_len G (by simpa using hsq)).trans (hlen _)
  cases hpo : prepOpt with
  | noPreprocessed =>
    subst hpo
    cases io3 with
    | cons _ _ => simp at hok
    | nil =>
      dsimp only at hok
      obtain ⟨-, hok⟩ := ite_nat_eq_one hok
      obtain ⟨-, hv⟩ := ite_nat_eq_one hok
      refine ⟨fun o ho => ?_, fun st hst =>
        (verifyCommitMultiG_sibs G _ _ _ _ _ _ hv st hst).trans (hlen _)⟩
      simp only [batchOpeningListToList, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl <;> assumption
  | somePreprocessed round =>
    subst hpo
    cases io3 with
    | nil => simp at hok
    | cons boP io4 =>
    cases io4 with
    | cons _ _ => simp at hok
    | nil =>
      dsimp only at hok
      obtain ⟨hp0, hok⟩ := ite_nat_eq_one hok
      have l4 := (mmcsVerifyMultiG_len G (by simpa using hp0)).trans
        ((bitListListLen_dropIndexBits _ _).trans (hlen _))
      obtain ⟨-, hv⟩ := ite_nat_eq_one hok
      refine ⟨fun o ho => ?_, fun st hst =>
        (verifyCommitMultiG_sibs G _ _ _ _ _ _ hv st hst).trans (hlen _)⟩
      simp only [batchOpeningListToList, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl <;> assumption

private theorem pcs_of_checksG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    {claims : PcsClaims} {wS1 wS2 wQ wP : NatList}
    (hshape : mirrorShapeOk wS1 wS2 wQ wP p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (htc : tensorCapOk sys.fri (claimShape claims) = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees claims P.openingProof = true)
    (hrun : AcceptG.PcsRunOf G s sys.fri claims P.openingProof) :
    (if (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity then
        verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
          (ByteOracle.challengerOf .v6Batch G) s sys.fri claims P.openingProof
      else
        verifyClaimsFromTensor (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
          (ByteOracle.challengerOf .v6Batch G) s sys.fri claims P.openingProof) = true := by
  obtain ⟨hnqPos, -, -, -, -, -, -, hpcs⟩ := verifyShardG_pcs G hok
  obtain ⟨hcw, hco, hfpLen, -⟩ := pcsFriVerifyG_core G hpcs
  obtain ⟨hcIn, hcSt⟩ := pcsFriVerifyG_counts G hpcs
  obtain ⟨-, hd, hf, hsch⟩ := (mirrorShapeOk_spec _ _ _ _ _ _ _ _ _).mp hshape
  obtain ⟨hma1, -, hstepsB⟩ := (foldScheduleOk_spec _ _).mp hsch
  obtain ⟨hlfp0, -⟩ := (finalPolyConstOk_spec _ _).mp hf
  have hfri := toPinnedSystem_fri hs
  have hlb : sys.fri.logBlowup = m.params.logBlowup := by rw [hfri, hrel.1.1]; rfl
  have hlfp : sys.fri.logFinalPolyLen = m.params.logFinalPolyLen := by
    rw [hfri, hrel.1.2.2.1]; rfl
  have hmla : sys.fri.maxLogArity = m.params.maxLogArity := by rw [hfri, hrel.1.2.2.2.1]; rfl
  have hnq : sys.fri.numQueries = m.params.numQueries := by rw [hfri, hrel.1.2.2.2.2.1]; rfl
  simp only [claimsShapeOk, Bool.and_eq_true] at hcl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hw, hflat⟩, hnp⟩, hpts⟩, hvals⟩, hio⟩, hrows⟩, hdeg1⟩, hdeg2⟩ := hcl
  have htc' := htc
  simp only [tensorCapOk, Bool.and_eq_true, decide_eq_true_eq] at htc'
  have hLD : natListToList p.logDegrees = P.logDegrees.toList := lrel_eq hP.2.2.2.2.2.1
  have hsd : ShapeDegrees p.logDegrees (claimShape claims) := by
    constructor
    · intro x hx
      rw [hLD]
      exact of_decide_eq_true (List.all_eq_true.mp hdeg1 x hx)
    · intro d hd'
      rw [hLD] at hd'
      obtain ⟨x, hx, hxd⟩ := List.any_eq_true.mp (List.all_eq_true.mp hdeg2 d hd')
      exact ⟨x, hx, beq_iff_eq.mp hxd⟩
  have hne : p.logDegrees ≠ .nil := by
    intro h0
    have hf0 : (claimShape claims).flatten ≠ [] := by simpa using hflat
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hf0
    have := hsd.1 x hx
    rw [h0] at this
    simp [natListToList] at this
  obtain ⟨-, hR, -⟩ := schedule_eq_scheduleOfShape hd hf hsch hlb hlfp hmla hsd hne
  obtain ⟨hFcaps, hFwit, hFio, hFsteps, hFfin, -⟩ := hP.2.2.2.2.2.2.1
  have hcaps : P.openingProof.commitPhaseCommits.size = proofNumRounds p.openingProof := by
    rw [← Array.length_toList, ← hFcaps.length_eq, len_merkleCapListToList]; rfl
  have hwit : P.openingProof.commitPowWitnesses.size = proofNumRounds p.openingProof := by
    rw [← Array.length_toList, ← hFwit.length_eq, ← u64ListLen_eq, hcw]; rfl
  have hops : P.openingProof.commitPhaseOpenings.size = proofNumRounds p.openingProof := by
    rw [← Array.length_toList, ← hFsteps.length_eq, len_commitStepListToList, hco]; rfl
  have hfin : P.openingProof.finalPoly.size = sys.fri.finalPolyLen := by
    have hp2 : pow2NatSmall m.params.logFinalPolyLen = 2 ^ m.params.logFinalPolyLen := by
      rw [hlfp0]; rfl
    rw [← Array.length_toList, ← hFfin.length_eq, len_extGlListToList, hfpLen, hp2,
      FriParams.finalPolyLen, hlfp]
  have htwo : TwoAdicOps.twoAdicity (F := Goldilocks) = 32 := rfl
  rw [multiArity_eq_false hrel hma1]
  refine verifyClaimsFromTensor_of_partsOf G hw ?_ hrun
  unfold Fri.shapeOk
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, hflat⟩, ?_⟩, ?_⟩, ?_⟩, hpts⟩, hvals⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
    beq_iff_eq.mpr hfin⟩, hio⟩, ?_⟩
  · rw [bne_iff_ne, hnq]; omega
  · rw [bne_iff_ne, hmla, hma1]; decide
  · rw [List.all_eq_true]
    intro x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨List.all_eq_true.mp hnp x hx, ?_⟩
    rw [FriParams.logFinalHeight, hlfp, hlfp0]
    omega
  · exact decide_eq_true (htc'.1.trans (le_of_eq htwo.symm))
  · rw [beq_iff_eq]; simp [claimShape]
  · rw [beq_iff_eq, hcaps, hR]
  · rw [beq_iff_eq, hwit, hR]
  · rw [beq_iff_eq, hops, hR]
  · rw [Array.all_eq_true]
    intro i hi
    have hmem : P.openingProof.commitPhaseOpenings[i] ∈
        P.openingProof.commitPhaseOpenings.toList := Array.getElem_mem_toList hi
    obtain ⟨st, hst, hsr⟩ := pcs_lrel_mem hFsteps hmem
    obtain ⟨hla, hsib⟩ := hstepsB st hst
    obtain ⟨hlaR, hsibR, -⟩ := hsr
    simp only [Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← hlaR, hla]
    · rw [← Array.length_toList, ← hsibR.length_eq, len_extGlListListToList, hcSt st hst, hnq]
    · rw [Array.all_eq_true]
      intro j hj
      have hmj := Array.getElem_mem_toList hj
      obtain ⟨sib, hsibm, hsibr⟩ := pcs_lrel_mem hsibR hmj
      obtain ⟨e, rfl⟩ := hsib sib hsibm
      have := hsibr.length_eq
      simp only [extGlListToList, List.length_cons, List.length_nil, Nat.zero_add,
        Array.length_toList] at this
      simp [← this]
  · rw [List.all_eq_true]
    intro b hb
    have hb' := List.all_eq_true.mp hrows b hb
    cases hob : P.openingProof.inputOpenings[b]? with
    | none => rw [hob] at hb'; cases hb'
    | some o =>
      rw [hob] at hb'
      simp only [Bool.and_eq_true, beq_iff_eq]
      refine ⟨?_, hb'⟩
      have hmo : o ∈ P.openingProof.inputOpenings.toList :=
        Array.mem_toList_iff.mpr (Array.mem_of_getElem? hob)
      obtain ⟨mo, hmo', hor⟩ := pcs_lrel_mem hFio hmo
      rw [← Array.length_toList, ← hor.1.length_eq, len_u64List3ToList, hcIn mo hmo', hnq]

private theorem prepAligned_of_rootG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S) :
    ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P →
      PrepAligned (readSystem (ofBytes kb.data.toList)).val S p P := by
  obtain ⟨hpin, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloorG_canonical G hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'
  cases ha'
  obtain ⟨hsys1, -, hvb, -⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hvb
  obtain ⟨-, -, hplen, -, -, hshs⟩ := verifyBatchWithFloorG_parts G hvb
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  have hrank : OptIdxRanked 0 (readSystem (ofBytes kb.data.toList)).val.prepIndices :=
    (readSystem_sound _ hsys1).2.2.2.2.2.1.prepIndices_ranked
  have hidx : LRel IdxRel (optIdxListToList (readSystem (ofBytes kb.data.toList)).val.prepIndices)
      S.preprocessedIndices.toList := by
    rw [(toPinnedSystem_fields hS).2]
    exact hrel.2.2.2
  intro i p P hp hP'
  have hip : i < (shardProofListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length :=
    (List.getElem?_eq_some_iff.mp hp).1
  have hih : i < (shardHeaderListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length := by
    rw [← shardHeaderListLen_eq, ← hplen, shardProofListLen_eq]
    exact hip
  have hok := verifyShardsG_at G _ _ _ _ _ _ _ _ _ hne0 i _ _ (List.getElem?_eq_getElem hih) hp
  obtain ⟨P', hP1, hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  have hP'' : a.batch.proofs.toList[i]? = some P := by
    rw [Array.getElem?_toList]; exact hP'
  rw [hP''] at hP1
  cases hP1
  exact prepAligned_of_parts hrank hidx (verifyShardG_ood G hok).2.1 hPrel.1
    hPrel.2.2.2.2.2.2.2.2.1

/-! ## Section 6: `WireBridge.Runnable` -/

/-- The state a shard's checks start from, after the shard index, under oracle `G`. -/
abbrev shardStateG (G : ByteOracleFn) (k : Key) (S : System Goldilocks Digest) (a : PinnedBatch)
    (i : Nat) : Cryptix.CertiFRI.P3.ChallengerState :=
  (ByteOracle.challengerOf .v6Batch G).observe (lcOfG G (v6BatchInit k) S a).2.2 (observeNat i)

/-- The opening claims of shard `i` with proof `P` under pinning and oracle `G`. -/
abbrev shardClaimsG (G : ByteOracleFn) (k : Key) (S : System Goldilocks Digest) (a : PinnedBatch)
    (i : Nat) (P : Wire.ShardProof) : PcsClaims :=
  openingClaimsPinned S P
    (mainChallenges (ByteOracle.challengerOf .v6Batch G) (shardStateG G k S a i) P).zeta
    (zOfG G (v6BatchInit k) S a).1 (a.pinned.getD i #[])

theorem shardStateG_keyedDigest (k : Key) (S : System Goldilocks Digest) (a : PinnedBatch)
    (i : Nat) : shardStateG Encoding.keyedDigest k S a i = shardState k S a i :=
  rfl

theorem shardClaimsG_keyedDigest (k : Key) (S : System Goldilocks Digest) (a : PinnedBatch)
    (i : Nat) (P : Wire.ShardProof) :
    shardClaimsG Encoding.keyedDigest k S a i P = shardClaims k S a i P :=
  rfl

/-- **The runnable checks of one shard (arbitrary `G`)**, parameterized by `qlog`. -/
structure RunnableShardQG (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat) (G : ByteOracleFn)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest) (a : PinnedBatch)
    (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof) : Prop where
  bufSize : ((ByteOracle.challengerOf .v6Batch G).observeAll (shardStateG G k S a i)
    (secondMessage P)).input.size ≤ 1024 * 2 ^ 64
  shape : Stark.shapeOkWith qlog S P = true
  zeta : zetaOk P
    (mainChallenges (ByteOracle.challengerOf .v6Batch G) (shardStateG G k S a i) P).zeta = true
  pinPoint : pinningPointOk S.fri.logBlowup P (zOfG G (v6BatchInit k) S a).1 = true
  tensorCap : tensorCapOk S.fri (claimShape (shardClaimsG G k S a i P)) = true
  layout : proofLayoutOk (claimShape (shardClaimsG G k S a i P)) P.openingProof = true
  mirrorShape : shardMirrorShapeOk m p = true

/-- **The runnable checks of a batch (arbitrary `G`)**, parameterized by `qlog`. -/
structure RunnableChecksQG (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat) (G : ByteOracleFn)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop where
  claimsCov : preambleClaimsOk k a.batch.preamble = true
  firstSize : ((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
    (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64
  pinnedSize : ((ByteOracle.challengerOf .v6Batch G).observeAll (zOfG G (v6BatchInit k) S a).2
    (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64
  shards : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    RunnableShardQG qlog G k m S a i p P

/-- **The runnable checks of one shard (arbitrary `G`)**, with the shipped shape check. -/
structure RunnableShardG (G : ByteOracleFn) (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (a : PinnedBatch) (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof) : Prop where
  bufSize : ((ByteOracle.challengerOf .v6Batch G).observeAll (shardStateG G k S a i)
    (secondMessage P)).input.size ≤ 1024 * 2 ^ 64
  shape : Stark.shapeOk S P = true
  zeta : zetaOk P
    (mainChallenges (ByteOracle.challengerOf .v6Batch G) (shardStateG G k S a i) P).zeta = true
  pinPoint : pinningPointOk S.fri.logBlowup P (zOfG G (v6BatchInit k) S a).1 = true
  tensorCap : tensorCapOk S.fri (claimShape (shardClaimsG G k S a i P)) = true
  layout : proofLayoutOk (claimShape (shardClaimsG G k S a i P)) P.openingProof = true
  mirrorShape : shardMirrorShapeOk m p = true

/-- **The runnable checks of a batch (arbitrary `G`)**, with the shipped shape check. -/
structure RunnableChecksG (G : ByteOracleFn) (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop where
  claimsCov : preambleClaimsOk k a.batch.preamble = true
  firstSize : ((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
    (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64
  pinnedSize : ((ByteOracle.challengerOf .v6Batch G).observeAll (zOfG G (v6BatchInit k) S a).2
    (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64
  shards : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    RunnableShardG G k m S a i p P

theorem RunnableShardG.toQ {G : ByteOracleFn} {k : Key} {m : SysKey}
    {S : System Goldilocks Digest} {a : PinnedBatch} {i : Nat} {p : StarkWire.ShardProof}
    {P : Wire.ShardProof} (h : RunnableShardG G k m S a i p P) :
    RunnableShardQG Stark.quotientLog G k m S a i p P :=
  ⟨h.bufSize, h.shape, h.zeta, h.pinPoint, h.tensorCap, h.layout, h.mirrorShape⟩

theorem RunnableChecksG.toQ {G : ByteOracleFn} {k : Key} {m : SysKey}
    {S : System Goldilocks Digest} {mb : StarkWire.BatchProof} {a : PinnedBatch}
    (h : RunnableChecksG G k m S mb a) :
    RunnableChecksQG Stark.quotientLog G k m S mb a :=
  ⟨h.claimsCov, h.firstSize, h.pinnedSize, fun i p P hp hP => (h.shards i p P hp hP).toQ⟩

/-- **The PCS run of every shard (arbitrary `G`)**: for every shard, `AcceptG.PcsRunOf G` at the
state after the shard's main challenges, on the shard's pinned opening claims. -/
def PcsRunAllG (G : ByteOracleFn) (k : Key) (S : System Goldilocks Digest) (a : PinnedBatch) :
    Prop :=
  ∀ (i : Nat) (P : Wire.ShardProof), a.batch.proofs[i]? = some P →
    AcceptG.PcsRunOf G
      (mainChallenges (ByteOracle.challengerOf .v6Batch G) (shardStateG G k S a i) P).state
      S.fri (shardClaimsG G k S a i P) P.openingProof

/-- **The pinned layout and fixed circuits of every shard (arbitrary `G`).** Lifts
`WireBridge.pins_fixedActive_of_root` to `verifyRootBytesWithFloorG G`. -/
theorem pins_fixedActive_of_rootG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S) :
    ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P →
      shardPinsOk S P.active (a.pinned.getD i #[]) = true ∧ FixedActive S P.active := by
  obtain ⟨hpin, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloorG_canonical G hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'
  cases ha'
  obtain ⟨-, -, hvb, -⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hvb
  obtain ⟨-, -, hplen, hbch, -, hshs⟩ := verifyBatchWithFloorG_parts G hvb
  obtain ⟨hpins1, hbeq⟩ := batchChallengesG_pinned G hp1 hbch
  rw [hbeq] at hshs
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  have hpinsOk : Cryptix.CertiFRI.Stark.pinsOk S a.batch.preamble a.pinned = true := by
    refine pinsOk_bridge_preamble hrel (decodeKey_check hk) hS hrelB.1.1 hrelB.2 ?_ hpins1
    refine verifyShardsWithFloorG_headers G _ (fun h _ _ _ _ _ _ _ hok => ?_) _ _ _ _ _ _ _ _ _ hne0
    obtain ⟨-, -, -, -, -, hact, -, -, hlen⟩ := verifyShardG_ood G hok
    rw [hact]
    exact hlen
  intro i p P hp hP'
  have hip : i < (shardProofListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length :=
    (List.getElem?_eq_some_iff.mp hp).1
  have hih : i < (shardHeaderListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length := by
    rw [← shardHeaderListLen_eq, ← hplen, shardProofListLen_eq]
    exact hip
  have hok := verifyShardsG_at G _ _ _ _ _ _ _ _ _ hne0 i _ _ (List.getElem?_eq_getElem hih) hp
  rw [Nat.zero_add] at hok
  obtain ⟨hsc, hsp, -, -, -, hactEq, -⟩ := verifyShardG_ood G hok
  obtain ⟨P', hP1, hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  have hP'' : a.batch.proofs.toList[i]? = some P := by
    rw [Array.getElem?_toList]; exact hP'
  rw [hP''] at hP1
  cases hP1
  obtain ⟨H, hH1, hH⟩ := lrel_getElem_some hrelB.1.1 (List.getElem?_eq_getElem hih)
  have hA : H.active = P.active := by
    apply Array.ext'
    have h1 := hH.1
    rw [hactEq] at h1
    exact bits_unique h1 hPrel.1
  have hiH : i < a.batch.preamble.headers.size := by
    have := (List.getElem?_eq_some_iff.mp hH1).1
    simpa using this
  refine ⟨?_, ?_⟩
  · unfold Cryptix.CertiFRI.Stark.pinsOk at hpinsOk
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hpinsOk
    obtain ⟨hsz, hall⟩ := hpinsOk
    have hiP : i < a.pinned.size := hsz ▸ hiH
    have hmem : (a.batch.preamble.headers.toList[i]'(by simpa using hiH),
        a.pinned.toList[i]'(by simpa using hiP)) ∈
        a.batch.preamble.headers.toList.zip a.pinned.toList := by
      rw [← List.getElem_zip (l := a.batch.preamble.headers.toList) (l' := a.pinned.toList)
        (i := i) (h := by simp [hiH, hiP])]
      exact List.getElem_mem _
    have h := hall _ hmem
    have hHi : a.batch.preamble.headers.toList[i]'(by simpa using hiH) = H := by
      have := hH1
      rw [List.getElem?_eq_getElem (by simpa using hiH)] at this
      exact Option.some.inj this
    rw [hHi, hA] at h
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hiP, Option.getD_some]
    simpa using h
  · intro ci hci hsome
    have hfa := fixedActive_header hrel hS (h := { H with active := P.active }) hPrel.1 hsc hsp
    rw [List.all_eq_true] at hfa
    have := hfa ci (List.mem_range.mpr hci)
    simp only [Admissible.hasFixed, hsome, Bool.true_or, Bool.not_true, Bool.or_false] at this
    exact this

/-- **CertiFRI's pinned byte-level verifier from the mirror, runnable checks, and PCS run
(arbitrary `G`, parameterized by `qlog`).** -/
theorem verifyBatchBytesPinnedQOf_of_runnableG {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (G : ByteOracleFn) {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
      RunnableChecksQG qlog G k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
      PcsRunAllG G k S a) :
    verifyBatchBytesPinnedQOf qlog G kb cb
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true := by
  obtain ⟨hpin, -, S₀, hS₀, -, -, hadm, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  have hfixed₀ : S₀.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloorG_canonical G hacc
  rw [hp1] at hcan
  obtain ⟨-, -, hvb, -⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hvb
  obtain ⟨-, -, hplen, -, -, hshs⟩ := verifyBatchWithFloorG_parts G hvb
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  refine verifyBatchBytesPinnedQOf_of_obligationsG G hacc hk hkey hunseg hwt
    (fun a ha => (hrun a S₀ ha hS₀).claimsCov) (keyCircuits_of_keyOk hk hkey) fun a S ha hS => ?_
  obtain rfl : S = S₀ := Option.some.inj (hS.symm.trans hS₀)
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'
  cases ha'
  have hr := hrun a S ha hS
  refine ⟨hr.firstSize, hr.pinnedSize,
    residual_of_rootG G hacc hk hkey ha hS hr.firstSize hr.pinnedSize, fun i p P hp hP' => ?_⟩
  have hs := hr.shards i p P hp hP'
  obtain ⟨hpins, hfa⟩ := pins_fixedActive_of_rootG G hacc hk hkey ha hS i p P hp hP'
  have hip : i < (shardProofListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length :=
    (List.getElem?_eq_some_iff.mp hp).1
  have hih : i < (shardHeaderListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length := by
    rw [← shardHeaderListLen_eq, ← hplen, shardProofListLen_eq]
    exact hip
  have hok := verifyShardsG_at G _ _ _ _ _ _ _ _ _ hne0 i _ _ (List.getElem?_eq_getElem hih) hp
  rw [Nat.zero_add] at hok
  obtain ⟨P', hP1, hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  have hP'' : a.batch.proofs.toList[i]? = some P := by
    rw [Array.getElem?_toList]; exact hP'
  rw [hP''] at hP1
  cases hP1
  exact ⟨hs.bufSize, prepAligned_of_rootG G hacc hk hkey ha hS i p P hp hP', hs.shape, hs.zeta,
    hs.pinPoint, hs.tensorCap,
    pcs_of_checksG G hrel hS hok hPrel hs.mirrorShape hs.tensorCap
      (claimsShapeOk_of_layoutWith hs.shape hfixed₀ hpins hfa hs.layout) (hpcs a S ha hS i P hP')⟩

/-- **CertiFRI's pinned byte-level verifier from the mirror, runnable checks, and PCS run
(arbitrary `G`).** Lifts `WireBridge.verifyBatchBytesPinned_of_runnable`. -/
theorem verifyBatchBytesPinnedOf_of_runnableG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
      RunnableChecksG G k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
      PcsRunAllG G k S a) :
    verifyBatchBytesPinnedOf G kb cb pb = true :=
  verifyBatchBytesPinnedQOf_of_runnableG (qlog := Stark.quotientLog) G hacc hk hkey hunseg hwt
    (fun a S ha hS => (hrun a S ha hS).toQ) hpcs

/-! ## Axiom checks -/

/-- info: 'WireBridgeG.verifyBatchBytesPinnedOf_of_rootG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytesPinnedOf_of_rootG

/-- info: 'WireBridgeG.verifyBatchBytesPinnedQOf_of_obligationsG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytesPinnedQOf_of_obligationsG

/-- info: 'WireBridgeG.residual_of_rootG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms residual_of_rootG

/-- info: 'WireBridgeG.verifyBatchBytesPinnedOf_of_runnableG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytesPinnedOf_of_runnableG

end WireBridgeG
