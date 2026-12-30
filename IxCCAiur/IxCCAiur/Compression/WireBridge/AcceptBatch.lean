import IxCCAiur.Compression.WireBridge.AcceptShard
import IxCCAiur.Compression.WireBridge.Pins

/-! # CertiFRI's pinned verifier from the root verifier (`WireBridge.AcceptBatch`)

`verifyBatchBytesPinned_of_obligations`: when the mirror's root verifier accepts the bytes of a
key, claims and proof, and CertiFRI decodes the key to a key `k` that passes `Pinned.keyOk`,
CertiFRI's pinned byte-level verifier `Pinned.verifyBatchBytesPinned` accepts the same bytes,
given exactly the following, each a precise statement about the decoded objects:

* `preambleClaimsOk` (CertiFRI's bound on the claims of a shard; `WireBridge.ClaimsBound`);
* `hK`: every circuit of `k` has operations reading earlier nodes, a lookup group size at least
  `1` and a constraint degree at most `33`;
* `BatchObligations`: the lengths of the two challenger buffers of the preamble, the sum of the
  residuals and the messages' lookup sum, and for every shard `ShardObligations`: the buffer
  after the shard's second message, the alignment of the fixed rows (`PrepAligned`), and the
  conjuncts of `shardOkPinned` that read the shape of the proof and the opening proof
  (`shapeOk`, `zetaOk`, `pinningPointOk`, `tensorCapOk` and the PCS check on
  `openingClaimsPinned`).

Everything else is proved from the mirror's acceptance: the decoders, the claims, the batch policy
and the preamble checks (`WireBridge.Accept`); the number of shards and of proofs, the layout of
the claimed values at `z₀` (`pinsOk_bridge_preamble`), the challenges `z₀`, `β`, `γ`
(`pinnedFiatShamir_of_bytes`), the messages' lookup sum being defined (`messagesAcc_bridge`), and
for every shard its header, its claims' lookup sum and its constraint checks
(`shardOkPinned_of_verifyShard`).
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-! ## The shards of the mirror's batch -/

/-- The claimed values at `z₀` of the shards from the `i`-th on. -/
def restPinsN : OpenedRound → Nat → OpenedRound
  | r, 0 => r
  | r, i + 1 => restPinsN (restPins r) i

/-- Every shard of an accepted run of `verifyShardsWithFloor` is accepted. -/
theorem verifyShards_at {e : Nat} {sys : SysKey} :
    ∀ (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat)
      (input : ByteList) (lch fch z0 acc : ExtGl),
      (verifyShardsWithFloor e sys headers proofs pinned shard input lch fch z0 acc).ok ≠ 0 →
      ∀ (i : Nat) (h : StarkWire.ShardHeader) (p : StarkWire.ShardProof),
        (shardHeaderListToList headers)[i]? = some h →
        (shardProofListToList proofs)[i]? = some p →
        (verifyShardWithFloor e sys h (shard + i) p input lch fch z0
          (nextPins (restPinsN pinned i))).ok = 1
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, hh, _ => by simp [shardHeaderListToList] at hh
  | .cons _ _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, hp => by
    simp [shardProofListToList] at hp
  | .cons h0 hrest, .cons p0 prest, pinned, shard, input, lch, fch, z0, acc, hok, i, h, p, hh,
      hp => by
    unfold verifyShardsWithFloor at hok
    dsimp only at hok
    by_cases hr0 : (verifyShardWithFloor e sys h0 shard p0 input lch fch z0 (nextPins pinned)).ok = 0
    · simp [hr0] at hok
    have hr1 := (CompressWrapSpec.verifyShardWithFloor_ok_zero_or_one e sys h0 shard p0 input lch
      fch z0 (nextPins pinned)).resolve_left hr0
    rw [ite_eq_right (by rw [beq_iff_eq]; exact hr0)] at hok
    cases i with
    | zero =>
      simp only [shardHeaderListToList, shardProofListToList, List.getElem?_cons_zero,
        Option.some.injEq] at hh hp
      subst hh hp
      exact hr1
    | succ i =>
      simp only [shardHeaderListToList, shardProofListToList, List.getElem?_cons_succ] at hh hp
      have := verifyShards_at hrest prest (restPins pinned) (shard + 1) input lch fch z0 _ hok i h
        p hh hp
      rw [show shard + 1 + i = shard + (i + 1) by omega] at this
      exact this

theorem pinsOk_ok01 (ms : SysCircuitList) (mi : OptIdxList) :
    ∀ (hs : ShardHeaderList) (pinned : OpenedRound),
      CompressWrapPure.pinsOk ms mi hs pinned = 0 ∨ CompressWrapPure.pinsOk ms mi hs pinned = 1
  | .nil, .nil => Or.inr (by simp [CompressWrapPure.pinsOk])
  | .nil, .cons _ _ => Or.inl (by simp [CompressWrapPure.pinsOk])
  | .cons _ _, .nil => Or.inl (by simp [CompressWrapPure.pinsOk])
  | .cons _ hr, .cons _ pr => by
    simp only [CompressWrapPure.pinsOk]
    split
    · exact Or.inl rfl
    · exact pinsOk_ok01 ms mi hr pr

/-- Under pinning, accepted batch challenges checked the layout of the claimed values and are
`pinnedFiatShamir`. -/
theorem batchChallenges_pinned {sys : SysKey} {hs : ShardHeaderList} {ms : BatchMessageList}
    {pinned : OpenedRound} (hp : sys.params.pinning = 1)
    (h : (batchChallenges sys hs ms pinned).ok = 1) :
    CompressWrapPure.pinsOk sys.circuits sys.prepIndices hs pinned = 1 ∧
      batchChallenges sys hs ms pinned =
        pinnedFiatShamir sys.transcriptLimbs (optCommitCap sys.prepCommit) hs ms pinned := by
  unfold batchChallenges at h ⊢
  simp only [hp, beq_self_eq_true, ↓reduceIte] at h ⊢
  by_cases h0 : CompressWrapPure.pinsOk sys.circuits sys.prepIndices hs pinned = 0
  · simp [h0] at h
  · simp only [h0, beq_iff_eq, ↓reduceIte, and_true]
    exact (pinsOk_ok01 _ _ _ _).resolve_left h0

theorem array_getD_of_lt {α : Type} (a : Array α) {i : Nat} (h : i < a.toList.length) (d : α) :
    a.getD i d = a.toList[i] := by
  rw [array_getD_eq_toList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h,
    Option.getD_some]

/-! ## CertiFRI's batch verifier -/

/-- The point `z₀` and the state after it. -/
def zOf (init : Cryptix.CertiFRI.P3.ChallengerState) (sys : System Goldilocks Digest) (a : PinnedBatch) :
    GoldilocksExt3 × Cryptix.CertiFRI.P3.ChallengerState :=
  challenger3V6Batch.sampleExt (challenger3V6Batch.observeAll init
    (batchFirstMessage sys a.batch.preamble))

/-- The lookup challenges `β`, `γ` and the state every shard forks from. -/
def lcOf (init : Cryptix.CertiFRI.P3.ChallengerState) (sys : System Goldilocks Digest) (a : PinnedBatch) :
    GoldilocksExt3 × GoldilocksExt3 × Cryptix.CertiFRI.P3.ChallengerState :=
  lookupChallenges challenger3V6Batch
    (challenger3V6Batch.observeAll (zOf init sys a).2 (pinnedMessage a.pinned))

/-- The messages of a batch as `messagesAccumulator` reads them. -/
def msgsOf (a : PinnedBatch) : List (Array Goldilocks × Goldilocks) :=
  a.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity)

/-- **CertiFRI's pinned batch verifier, conjunct by conjunct.** -/
theorem verifyBatchPinned_of_parts {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (ma : Bool) (init : Cryptix.CertiFRI.P3.ChallengerState)
    (sys : System Goldilocks Digest) (a : PinnedBatch)
    (hne : a.batch.preamble.headers.size ≠ 0)
    (hsz : a.batch.preamble.headers.size = a.batch.proofs.size)
    (hpins : Cryptix.CertiFRI.Stark.pinsOk sys a.batch.preamble a.pinned = true)
    (hmsg : (messagesAccumulator (lcOf init sys a).1 (lcOf init sys a).2.1 (msgsOf a)).1 = true)
    (hshards : ∀ (i : Nat) (H : Stark.ShardHeader Goldilocks Digest) (P : Wire.ShardProof),
      a.batch.preamble.headers[i]? = some H → a.batch.proofs[i]? = some P →
      shardOkPinnedWith qlog ma v6InputMmcs v6FriMmcs challenger3V6Batch sys
        (lcOf init sys a).2.2 (lcOf init sys a).1 (lcOf init sys a).2.1 (zOf init sys a).1 i H
        (a.pinned.getD i #[]) P = true)
    (hres : (a.batch.proofs.foldl (fun total proof => total + residual proof)
      (messagesAccumulator (lcOf init sys a).1 (lcOf init sys a).2.1 (msgsOf a)).2 == 0) = true) :
    verifyBatchPinnedWith qlog ma v6InputMmcs v6FriMmcs challenger3V6Batch init sys a = true := by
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

theorem profile_verifyBatchPinned (P : Profile) (init : Cryptix.CertiFRI.P3.ChallengerState)
    (sys : System Goldilocks Digest) (a : PinnedBatch) :
    P.verifyBatchPinned init sys a =
      verifyBatchPinned P.multiArity v6InputMmcs v6FriMmcs challenger3V6Batch init sys a := by
  unfold Profile.verifyBatchPinned verifyBatchTensorMultiArityPinned verifyBatchTensorPinned
  cases P.multiArity <;> rfl

theorem profile_verifyBatchPinnedWith (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (P : Profile)
    (init : Cryptix.CertiFRI.P3.ChallengerState) (sys : System Goldilocks Digest) (a : PinnedBatch) :
    P.verifyBatchPinnedWith qlog init sys a =
      verifyBatchPinnedWith qlog P.multiArity v6InputMmcs v6FriMmcs challenger3V6Batch init sys
        a := by
  unfold Profile.verifyBatchPinnedWith
  cases P.multiArity <;> rfl

/-! ## The obligations -/

/-- The fixed rows `oodLoop` hands each active position of the mirror's shard `p` are CertiFRI's
`preprocessedRows` of the circuit there. -/
def PrepAligned (m : SysKey) (sys : System Goldilocks Digest) (p : StarkWire.ShardProof)
    (P : Wire.ShardProof) : Prop :=
  ∀ j, j < (activeIndices P.active).length →
    (prepRowsAt p.preprocessedOpened (selectActivePrep m.prepIndices p.active).prepIndices j).ok
      ≠ 0 →
    LookRel (prepRowsAt p.preprocessedOpened
        (selectActivePrep m.prepIndices p.active).prepIndices j).prep
        ((preprocessedRows sys P ((activeIndices P.active).getD j 0)).getD 0 #[]) ∧
      LookRel (prepRowsAt p.preprocessedOpened
        (selectActivePrep m.prepIndices p.active).prepIndices j).prepNext
        ((preprocessedRows sys P ((activeIndices P.active).getD j 0)).getD 1 #[])

/-- What one shard needs beyond the mirror's acceptance: the challenger's buffer, the fixed rows,
and the conjuncts of `shardOkPinned` that read the shape of the proof and the opening proof, at
the challenges `mainChallenges` draws from the state `s` after the shard index. -/
structure ShardObligationsQ (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (ma : Bool) (m : SysKey) (sys : System Goldilocks Digest)
    (p : StarkWire.ShardProof) (P : Wire.ShardProof) (pinsA : Array (Array GoldilocksExt3))
    (z0 : GoldilocksExt3) (s : Cryptix.CertiFRI.P3.ChallengerState) (shard : Nat) : Prop where
  bufSize : (challenger3V6Batch.observeAll (challenger3V6Batch.observe s (observeNat shard))
    (secondMessage P)).input.size ≤ 1024 * 2 ^ 64
  prep : PrepAligned m sys p P
  shape : Stark.shapeOkWith qlog sys P = true
  zeta : zetaOk P
    (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
    = true
  pinPoint : pinningPointOk sys.fri.logBlowup P z0 = true
  tensorCap : tensorCapOk sys.fri (claimShape (openingClaimsPinned sys P
    (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
    z0 pinsA)) = true
  pcs : (if ma then
      verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch
        (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard))
          P).state sys.fri
        (openingClaimsPinned sys P (mainChallenges challenger3V6Batch
          (challenger3V6Batch.observe s (observeNat shard)) P).zeta z0 pinsA) P.openingProof
    else
      verifyClaimsFromTensor v6InputMmcs v6FriMmcs challenger3V6Batch
        (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard))
          P).state sys.fri
        (openingClaimsPinned sys P (mainChallenges challenger3V6Batch
          (challenger3V6Batch.observe s (observeNat shard)) P).zeta z0 pinsA) P.openingProof)
    = true

/-- What the batch needs beyond the mirror's acceptance: the challenger's buffers of the preamble,
the sum of the residuals, and `ShardObligations` for every shard. -/
structure BatchObligationsQ (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (sys : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop where
  firstSize : (challenger3V6Batch.observeAll (v6BatchInit k)
    (batchFirstMessage sys a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64
  pinnedSize : (challenger3V6Batch.observeAll (zOf (v6BatchInit k) sys a).2
    (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64
  residual : (a.batch.proofs.foldl (fun total proof => total + residual proof)
    (messagesAccumulator (lcOf (v6BatchInit k) sys a).1 (lcOf (v6BatchInit k) sys a).2.1
      (msgsOf a)).2 == 0) = true
  shards : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    ShardObligationsQ qlog (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity m sys p P
      (a.pinned.getD i #[]) (zOf (v6BatchInit k) sys a).1 (lcOf (v6BatchInit k) sys a).2.2 i

/-- `ShardObligationsQ` with the shipped shape check. -/
abbrev ShardObligations := ShardObligationsQ Stark.quotientLog

/-- `BatchObligationsQ` with the shipped shape check. -/
abbrev BatchObligations := BatchObligationsQ Stark.quotientLog

/-! ## The composition -/

/-- **CertiFRI's pinned STARK verifier from the root verifier**: the decoded batch `a` passes
`(aiurProfile k).verifyBatchPinned` under `k`'s system `S`, given `hK` and `BatchObligations`. -/
theorem verifyBatchPinnedQ_of_root {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S)
    (hob : BatchObligationsQ qlog k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    (Ix.Cert.MultiStark.Pinned.aiurProfile k).verifyBatchPinnedWith qlog (v6BatchInit k) S a =
      true := by
  obtain ⟨hpin, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloor_decoders hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloor_canonical hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'
  cases ha'
  obtain ⟨hsys1, hba1, hvb, -⟩ := verifyRootBytesWithFloor_assertClaims hacc
  rw [hp1] at hba1 hvb
  obtain ⟨hn0, hn65, hplen, hbch, hmacc, hshs⟩ := verifyBatchWithFloor_parts hvb
  obtain ⟨hpins1, hbeq⟩ := batchChallenges_pinned hp1 hbch
  rw [hbeq] at hmacc hshs hbch
  obtain ⟨-, hlch, hfch, hch⟩ := pinnedFiatShamir_of_bytes kb pb hk hS hsys1 hba1 hrelB
    hob.firstSize hob.pinnedSize hbch
  have hHlen : (shardHeaderListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length =
      a.batch.preamble.headers.size := by
    rw [hrelB.1.1.length_eq, Array.length_toList]
  have hPlen : (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length =
      a.batch.proofs.size := by
    rw [hrelB.1.2.2.length_eq, Array.length_toList]
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  rw [profile_verifyBatchPinnedWith]
  refine verifyBatchPinned_of_parts _ _ _ _ ?_ ?_ ?_ ?_ ?_ hob.residual
  · rw [← hHlen, ← shardHeaderListLen_eq]
    exact hn0
  · rw [← hHlen, ← hPlen, ← shardHeaderListLen_eq, ← shardProofListLen_eq, hplen]
  · refine pinsOk_bridge_preamble hrel (decodeKey_check hk) hS hrelB.1.1 hrelB.2 ?_ hpins1
    refine verifyShardsWithFloor_headers _ (fun h _ _ _ _ _ _ _ hok => ?_) _ _ _ _ _ _ _ _ _ hne0
    obtain ⟨-, -, -, -, -, hact, -, -, hlen⟩ := verifyShard_ood hok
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
    have hok := verifyShards_at _ _ _ _ _ _ _ _ _ hne0 i _ _ (List.getElem?_eq_getElem hih)
      (List.getElem?_eq_getElem hip)
    rw [Nat.zero_add] at hok
    have hobi := hob.shards i _ _ (List.getElem?_eq_getElem hip) hP'
    have hsh : i < 2 ^ 32 := by
      have := shardHeaderListLen_eq (readBatchProof 1 (ofBytes pb.data.toList)).val.headers
      omega
    exact shardOkPinned_of_verifyShard _ hrel hS hok hH hP hlch hfch hch hsh hobi.bufSize hK
      hobi.prep hobi.shape hobi.zeta hobi.pinPoint hobi.tensorCap hobi.pcs

/-- `verifyBatchPinnedQ_of_root` with the shipped shape check. -/
theorem verifyBatchPinned_of_root
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S)
    (hob : BatchObligations k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    (Ix.Cert.MultiStark.Pinned.aiurProfile k).verifyBatchPinned (v6BatchInit k) S a = true := by
  rw [Profile.verifyBatchPinned_eq_with]
  exact verifyBatchPinnedQ_of_root (qlog := Stark.quotientLog) hacc hk hkey hK ha hS hob

/-- **The pinned byte-level verifier from the root verifier, with the remaining obligations.**
If the mirror's root verifier accepts the bytes `kb`, `cb`, `pb` and CertiFRI decodes `kb` to a key
`k` that passes `Pinned.keyOk`, then `Pinned.verifyBatchBytesPinned` accepts `kb`, `cb`, `pb`,
given CertiFRI's claims bound `preambleClaimsOk`, the shape of `k`'s circuits `hK`, and
`BatchObligations` of the decoded batch. -/
theorem verifyBatchBytesPinned_of_obligations
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hcov : ∀ a, decodeBatchPinned pb = some a → preambleClaimsOk k a.batch.preamble = true)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    (hob : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
      BatchObligations k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true :=
  verifyBatchBytesPinned_of_root hacc hk hkey hunseg hwt hcov fun a S ha hS =>
    verifyBatchPinned_of_root hacc hk hkey hK ha hS (hob a S ha hS)


/-- `verifyBatchBytesPinned_of_obligations` for `Pinned.verifyBatchBytesPinnedQ qlog`. -/
theorem verifyBatchBytesPinnedQ_of_obligations {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hcov : ∀ a, decodeBatchPinned pb = some a → preambleClaimsOk k a.batch.preamble = true)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    (hob : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
      BatchObligationsQ qlog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedQ qlog kb cb
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true :=
  verifyBatchBytesPinnedQ_of_root hacc hk hkey hunseg hwt hcov fun a S ha hS =>
    verifyBatchPinnedQ_of_root hacc hk hkey hK ha hS (hob a S ha hS)

end WireBridge
