import IxCCAiur.Compression.WireBridge.ChildWeak

/-! # The common batch checks for a fixed IxVM child

The fixed controller gets its circuit weights from its table. It never
executes the generic key's call-pull loop. Factor the checks after this
choice so the fixed route can use the same proof bytes, challenges and
shards without assuming that the generic batch verifier accepted them.
-/

set_option autoImplicit false

namespace WireBridge.FixedChild

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

abbrev sys (kb : ByteArray) := (readSystem (ofBytes kb.data.toList)).val
abbrev proof (pb : ByteArray) := (readBatchProof 1 (ofBytes pb.data.toList)).val
abbrev claims (cb : ByteArray) := (readClaims (ofBytes cb.data.toList)).val

abbrev challenge (m : SysKey) (b : StarkWire.BatchProof) :=
  batchChallenges m b.headers b.messages b.pinned

abbrev initial (m : SysKey) (b : StarkWire.BatchProof) :=
  messagesAcc extZero b.messages (challenge m b).lch (challenge m b).fch

abbrev total (m : SysKey) (b : StarkWire.BatchProof) :=
  verifyShardsWithFloor 1 m b.headers b.proofs b.pinned 0 (challenge m b).input
    (challenge m b).lch (challenge m b).fch (challenge m b).z0 (initial m b).lastAcc

/-- The read results and common batch calculations for one set of bytes.
The row and closure-width checks are supplied separately by the fixed
table. The system bytes describe the externally authenticated key. -/
structure Run (kb cb pb : ByteArray) : Prop where
  keyRead : (readSystem (ofBytes kb.data.toList)).ok = 1
  claimRead : (readClaims (ofBytes cb.data.toList)).ok = 1
  batchRead : (readBatchProof 1 (ofBytes pb.data.toList)).ok = 1
  fit : VerifierEntries.streamsFit (ofBytes kb.data.toList) (ofBytes cb.data.toList)
    (ofBytes pb.data.toList) = true
  nonempty : shardHeaderListLen (proof pb).headers ≠ 0
  cap : shardHeaderListLen (proof pb).headers ≤ 65536
  count : shardProofListLen (proof pb).proofs = shardHeaderListLen (proof pb).headers
  budget : rowBudgetOk (sys kb) (proof pb).headers = 1
  pairs : assertClosurePairs (proof pb).messages u64Zero u64Zero 0 = 1
  challenges : (challenge (sys kb) (proof pb)).ok = 1
  messages : (initial (sys kb) (proof pb)).ok = 1
  accepted : (total (sys kb) (proof pb)).ok = 1
  balanced : extIsZero (total (sys kb) (proof pb)).lastAcc = 1
  same : assertSameClaims (CompressWrapPure.batchClaims (proof pb).headers) (claims cb) = 1
  only : (AggregatePure.aggrOnlyClaim (claims cb)).ok = 1
  width : u64ListLen (AggregatePure.aggrOnlyClaim (claims cb)).claim = 10

variable {kb cb pb : ByteArray} {k : Key} {a : PinnedBatch} {S : System Goldilocks Digest}

/-- Batch decoding and claim binding follow from the common calculations.
No child-validity or native verifier premise is used. -/
theorem Run.decoded (r : Run kb cb pb) :
    ∃ a, decodeBatchPinned pb = some a ∧ PinnedBatchRel (proof pb) a ∧
      Wire.decodeClaims cb = some (Cryptix.CertiFRI.P3.batchClaims a.batch) := by
  have htr : ∀ c, (sys kb).prepCommit = .someCommit c →
      rankedCount (sys kb).prepIndices ≠ 0 := by
    intro c hc
    have ht := readSystem_trailer _ r.keyRead
    rw [hc] at ht
    exact rankedCount_of_trailerOk ht
  have hcan : BatchCanonical (proof pb) :=
    verifyShardsWithFloor_canonical htr _ _ _ _ _ _ _ _ _ (ne_of_eq_of_ne r.accepted (by decide))
  obtain ⟨x, ha, hr⟩ := readBatchProof_decodeBatchPinned pb r.batchRead hcan
  obtain ⟨cs, hd, hcl⟩ := readClaims_decodeClaims cb r.claimRead
  exact ⟨x, ha, hr, (batchClaims_eq (b := x.batch) hr.1.1 hcl
    ((assertSameClaims_eq_one_iff _ _).mp r.same)) ▸ hd⟩

theorem Run.covered (r : Run kb cb pb)
    (hrel : SysKeyRel (sys kb) k) (hrelB : PinnedBatchRel (proof pb) a)
    (hw : Ix.Cert.MultiStark.KeyBounds.claimLenOk k 10 = true) :
    preambleClaimsOk k a.batch.preamble = true := by
  have hone := claimsAtMostOneOk_of_onlyClaim hrel r.only r.width hw
  have heq := (assertSameClaims_eq_one_iff _ _).mp r.same
  have hn65 := r.cap
  have hpairs := r.pairs
  have hflat := claimsRel_batchClaims _ _ hrelB.1.1
  rw [heq] at hflat
  obtain ⟨hA1, hAl⟩ := claimsRel_le hone hflat
  rw [messageLenMax_eq_maxLookupLen hrel] at hAl
  obtain ⟨hbS, hbC, hbM, hbL⟩ := aiurProfile_bounds k
  have hmlen := assertClosurePairs_len _ _ _ 0 (by decide) hpairs
  have hargs := assertClosurePairs_args _ _ _ _ hpairs
  simp only [preambleClaimsOk, Stark.Admissible.preambleCoveredOk, hbS, hbC, hbM, hbL,
    Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [← Array.length_toList, ← hrelB.1.1.length_eq, ← shardHeaderListLen_eq]
    simpa [Ix.Cert.MultiStark.MAX_BATCH_SHARDS] using hn65
  · intro i hi
    have hx := headers_of_flatMap_le hA1 hAl _ (Array.getElem_mem_toList hi)
    exact ⟨hx.1, fun j hj => hx.2 _ (Array.getElem_mem_toList hj)⟩
  · rw [← Array.length_toList, ← hrelB.1.2.1.length_eq]
    simp only [Ix.Cert.MultiStark.MAX_CLOSURE_PAIRS]
    omega
  · intro i hi
    obtain ⟨m, hm, hmrel⟩ := lrel_mem hrelB.1.2.1 (Array.getElem_mem_toList hi)
    obtain ⟨x, y, z, hxyz⟩ := hargs m hm
    rw [wordsRel_size hmrel.1, hxyz]
    simp [u64ListToList]

/-- Per-shard side conditions, indexed by the very header and proof checked
at that position. There is no second choice of transcript or proof. -/
def ShardTransfer (qlog : Circuit Goldilocks → Nat) (k : Key) (m : SysKey)
    (S : System Goldilocks Digest) (b : StarkWire.BatchProof) (a : PinnedBatch) : Prop :=
  ∀ (i : Nat) (h : StarkWire.ShardHeader) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    ChallengerRel { input := (challenge m b).input, output := .nil } (lcOf (v6BatchInit k) S a).2.2 →
    ExtRel (challenge m b).z0 (zOf (v6BatchInit k) S a).1 →
    i < 2 ^ 32 →
    (shardHeaderListToList b.headers)[i]? = some h →
    (shardProofListToList b.proofs)[i]? = some p →
    a.batch.proofs[i]? = some P →
    (verifyShardWithFloor 1 m h i p (challenge m b).input (challenge m b).lch
      (challenge m b).fch (challenge m b).z0 (nextPins (restPinsN b.pinned i))).ok = 1 →
    ShardObligationsQ qlog (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity m S p P
      (a.pinned.getD i #[]) (zOf (v6BatchInit k) S a).1 (lcOf (v6BatchInit k) S a).2.2 i

variable {qlog : Circuit Goldilocks → Nat}

/-- Assemble the pinned checks from the common shard calculations, including
the transcript bounds, the two lookup challenges and the final residual. -/
theorem Run.core (r : Run kb cb pb)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (ha : decodeBatchPinned pb = some a) (hS : k.toPinnedSystem = some S)
    (hrelB : PinnedBatchRel (proof pb) a)
    (transfer : ShardTransfer qlog k (sys kb) S (proof pb) a) :
    (Ix.Cert.MultiStark.Pinned.aiurProfile k).verifyBatchPinnedWith qlog (v6BatchInit k) S a =
      true := by
  have hrel := readSystem_decodeKey kb hk r.keyRead
  have hp1 : (sys kb).params.pinning = 1 := by
    change (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1
    rw [hrel.1.2.2.2.2.2.2.2, (Ix.Cert.MultiStark.Pinned.keyOk_checks hkey).1]; rfl
  have hbch := r.challenges
  unfold challenge at hbch
  obtain ⟨hpins, hbeq⟩ := batchChallenges_pinned hp1 hbch
  rw [hbeq] at hbch
  have hfs := pinnedFiatShamir_of_bytes kb pb hk hS r.keyRead r.batchRead hrelB
    (TranscriptBuffers.firstSize_of_streamsFit hk hS ha r.fit)
    (TranscriptBuffers.pinnedSize_of_streamsFit hk hS ha r.fit) hbch
  dsimp only at hfs
  unfold sys proof at hbeq
  rw [← hbeq] at hfs
  obtain ⟨hz, hlch, hfch, hch⟩ := hfs
  have hm := messagesAcc_bridge hlch hfch hrelB.1.2.1 r.messages
  have hshs := r.accepted
  have htot := r.balanced
  unfold total at hshs htot
  have hne := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  have hHlen := hrelB.1.1.length_eq
  have hPlen := hrelB.1.2.2.length_eq
  simp only [Array.length_toList] at hHlen hPlen
  rw [profile_verifyBatchPinnedWith]
  refine verifyBatchPinned_of_parts _ _ _ _ ?_ ?_ ?_ hm.1 ?_ ?_
  · rw [← hHlen, ← shardHeaderListLen_eq]
    exact r.nonempty
  · rw [← hHlen, ← hPlen, ← shardHeaderListLen_eq, ← shardProofListLen_eq, r.count]
  · refine pinsOk_bridge_preamble hrel (decodeKey_check hk) hS hrelB.1.1 hrelB.2 ?_ hpins
    refine verifyShardsWithFloor_headers _ (fun h _ _ _ _ _ _ _ hok => ?_) _ _ _ _ _ _ _ _ _ hne
    obtain ⟨-, -, -, -, -, hact, -, -, hlen⟩ := verifyShard_ood hok
    rw [hact]
    exact hlen
  · intro i H P hH hP
    have hi : i < (shardHeaderListToList (proof pb).headers).length := by
      rw [hHlen]; exact (Array.getElem?_eq_some_iff.mp hH).1
    have hj : i < (shardProofListToList (proof pb).proofs).length := by
      rw [hPlen]; exact (Array.getElem?_eq_some_iff.mp hP).1
    have hi' := List.getElem?_eq_getElem hi
    have hj' := List.getElem?_eq_getElem hj
    obtain ⟨H', ht, hh⟩ := lrel_getElem_some hrelB.1.1 hi'
    obtain ⟨P', hu, hp⟩ := lrel_getElem_some hrelB.1.2.2 hj'
    rw [Array.getElem?_toList, hH] at ht
    rw [Array.getElem?_toList, hP] at hu
    cases ht
    cases hu
    have hok := verifyShards_at _ _ _ _ _ _ _ _ _ hne i _ _ hi' hj'
    rw [Nat.zero_add] at hok
    have hsh : i < 2 ^ 32 := by
      have hc := r.cap
      rw [shardHeaderListLen_eq] at hc
      omega
    have o := transfer i _ _ _ hch hz hsh hi' hj' hP hok
    exact shardOkPinned_of_verifyShard _ hrel hS hok hh hp hlch hfch hch hsh o.bufSize
      (keyCircuits_of_keyOk hk hkey) o.prep o.shape o.zeta o.pinPoint o.tensorCap o.pcs
  · have hsum := verifyShards_lastAcc _ _ _ _ _ _ _ _ _ a.batch.proofs.toList _
      hrelB.1.2.2 hm.2.symm hshs
    rw [(toF3_eq_zero_iff _).mpr htot, Array.foldl_toList] at hsum
    rw [GoldilocksExt3.beq_iff_toModel, GoldilocksExt3.toModel_zero]
    exact hsum.symm


/-- Every proof-of-work witness has the encoding expected by the profile. -/
theorem Run.pow (r : Run kb cb pb) (hrel : SysKeyRel (sys kb) k)
    (hrelB : PinnedBatchRel (proof pb) a) :
    Ix.Cert.MultiStark.Pinned.powWitnessesOk k.params a.batch = true := by
  have he := r.count
  rw [shardProofListLen_eq, shardHeaderListLen_eq] at he
  exact powWitnessesOk_bridge hrel hrelB.1.2.2 (verifyShardsWithFloor_proofs _
    (fun _ _ _ _ _ _ _ _ hs => pow_of_shard hs) _ _ _ _ _ _ _ _ _ he
    (ne_of_eq_of_ne r.accepted (by decide)))

/-- A checked header's log height fits the evaluation domain size limit. -/
theorem Run.logHeight (r : Run kb cb pb) :
    ∀ h ∈ shardHeaderListToList (proof pb).headers, ∀ ld, natInList h.logDegrees ld = 1 →
      ld + (sys kb).params.logBlowup ≤ 32 :=
  verifyShardsWithFloor_headers _ (fun _ _ _ _ _ _ _ _ hs => verifyShard_logDegrees hs)
    _ _ _ _ _ _ _ _ _ (ne_of_eq_of_ne r.accepted (by decide))

/-- info: 'WireBridge.FixedChild.Run.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Run.decoded

/-- info: 'WireBridge.FixedChild.Run.core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Run.core

end WireBridge.FixedChild
