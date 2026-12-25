import IxCCAiur.Compression.WireBridge.PcsRun

/-! # The batch with `PcsRun` reduced (`WireBridge.PcsRunBatch`)

`ShardChecksM` is `ShardChecks` with the conjunct `PcsRun` replaced by what `pcs_of_mirror` takes:
the runnable checks `pcsLayoutOk`, `witnessBytesOk`, `pcsBufferOk` and the three agreement props,
for the mirror's PCS arguments of the shard. These read the mirror's challenger input, `z₀` and
claimed values of the shard, which `BatchChecksM` takes from the mirror's batch challenges.
`verifyBatchBytesPinned_of_mirrorChecks` is `verifyBatchBytesPinned_of_checks` with
`BatchChecksM` in place of `BatchChecks`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- What one shard needs beyond the mirror's acceptance, with `PcsRun` replaced: the conjuncts of
`ShardChecks` other than `run`, the runnable checks of `pcs_of_mirror` and the agreement props,
for the mirror's challenger input `input`, point `z0m` and claimed values `pins` of the shard. -/
structure ShardChecksM (m : SysKey) (sys : System Goldilocks Digest) (p : StarkWire.ShardProof)
    (P : Wire.ShardProof) (pinsA : Array (Array GoldilocksExt3)) (z0 : GoldilocksExt3)
    (s : Cryptix.CertiFRI.P3.ChallengerState) (shard : Nat) (minput : ByteList) (z0m : ExtGl)
    (pins : ExtGlListList) : Prop where
  bufSize : (challenger3V6Batch.observeAll (challenger3V6Batch.observe s (observeNat shard))
    (secondMessage P)).input.size ≤ 1024 * 2 ^ 64
  prep : PrepAligned m sys p P
  shape : shapeOk sys P = true
  zeta : zetaOk P
    (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
    = true
  pinPoint : pinningPointOk sys.fri.logBlowup P z0 = true
  tensorCap : tensorCapOk sys.fri (claimShape (openingClaimsPinned sys P
    (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
    z0 pinsA)) = true
  mirrorShape : shardMirrorShapeOk m p = true
  claims : claimsShapeOk sys.fri P.logDegrees (openingClaimsPinned sys P
    (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
    z0 pinsA) P.openingProof = true
  layout : pcsLayoutOk (shardPcsArgs m p minput shard z0m pins) sys.fri (openingClaimsPinned sys P
    (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
    z0 pinsA) = true
  witnessBytes : witnessBytesOk p.openingProof = true
  pcsBuffer : pcsBufferOk
    (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).state
    sys.fri (openingClaimsPinned sys P
      (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
      z0 pinsA) P.openingProof = true
  inputs : PcsInputAgree (shardPcsArgs m p minput shard z0m pins) sys.fri (openingClaimsPinned sys P
    (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
    z0 pinsA) P.openingProof
  queries : PcsQueriesAgree (shardPcsArgs m p minput shard z0m pins) sys.fri
    (openingClaimsPinned sys P
      (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
      z0 pinsA) P.openingProof
  commits : PcsCommitsAgree (shardPcsArgs m p minput shard z0m pins) sys.fri
    (openingClaimsPinned sys P
      (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
      z0 pinsA) P.openingProof

/-- What the batch needs beyond the mirror's acceptance: as `BatchChecks`, with `ShardChecksM`
for every shard at the mirror's batch challenges. -/
structure BatchChecksM (k : Key) (m : SysKey) (sys : System Goldilocks Digest)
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
    ShardChecksM m sys p P (a.pinned.getD i #[]) (zOf (v6BatchInit k) sys a).1
      (lcOf (v6BatchInit k) sys a).2.2 i
      (batchChallenges m mb.headers mb.messages mb.pinned).input
      (batchChallenges m mb.headers mb.messages mb.pinned).z0
      (nextPins (restPinsN mb.pinned i))

/-- `BatchChecksM` give `BatchObligations` for a batch the root verifier accepts. -/
theorem batchObligations_of_mirrorChecks
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S)
    (hc : BatchChecksM k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    BatchObligations k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a := by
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
  obtain ⟨-, hn65, hplen, hbch, -, hshs⟩ := verifyBatchWithFloor_parts hvb
  obtain ⟨-, hbeq⟩ := batchChallenges_pinned hp1 hbch
  have hbch' := hbch
  rw [hbeq] at hbch'
  obtain ⟨-, -, -, hch⟩ := pinnedFiatShamir_of_bytes kb pb hk hS hsys1 hba1 hrelB
    hc.firstSize hc.pinnedSize hbch'
  rw [← hbeq] at hch
  have hch2 : ChallengerRel
      { input := (batchChallenges (readSystem (ofBytes kb.data.toList)).val
          (readBatchProof 1 (ofBytes pb.data.toList)).val.headers
          (readBatchProof 1 (ofBytes pb.data.toList)).val.messages
          (readBatchProof 1 (ofBytes pb.data.toList)).val.pinned).input, output := .nil }
      (lcOf (v6BatchInit k) S a).2.2 := by
    unfold lcOf zOf
    exact hch
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  refine ⟨hc.firstSize, hc.pinnedSize, hc.residual, fun i p P hp hP' => ?_⟩
  have hci := hc.shards i p P hp hP'
  have hip : i < (shardProofListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length :=
    (List.getElem?_eq_some_iff.mp hp).1
  have hih : i < (shardHeaderListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length := by
    rw [← shardHeaderListLen_eq, ← hplen, shardProofListLen_eq]
    exact hip
  have hok := verifyShards_at _ _ _ _ _ _ _ _ _ hne0 i _ _ (List.getElem?_eq_getElem hih) hp
  rw [Nat.zero_add] at hok
  obtain ⟨P', hP1, hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  have hP'' : a.batch.proofs.toList[i]? = some P := by
    rw [Array.getElem?_toList]; exact hP'
  rw [hP''] at hP1
  cases hP1
  have hsh : i < 2 ^ 32 := by
    have := shardHeaderListLen_eq (readBatchProof 1 (ofBytes pb.data.toList)).val.headers
    omega
  exact ⟨hci.bufSize, hci.prep, hci.shape, hci.zeta, hci.pinPoint, hci.tensorCap,
    pcs_of_mirror hrel hS hok hPrel hch2 hsh hci.bufSize hci.mirrorShape hci.tensorCap hci.claims
      hci.layout hci.witnessBytes hci.pcsBuffer hci.inputs hci.queries hci.commits⟩

/-- **The pinned byte-level verifier from the root verifier, with `PcsRun` reduced.** As
`verifyBatchBytesPinned_of_checks`, with `BatchChecksM` in place of `BatchChecks`: every shard's
`PcsRun` is replaced by the runnable checks `pcsLayoutOk`, `witnessBytesOk`, `pcsBufferOk` and the
agreement props `PcsInputAgree`, `PcsQueriesAgree`, `PcsCommitsAgree` at the mirror's
challenges. -/
theorem verifyBatchBytesPinned_of_mirrorChecks
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hcov : ∀ a, decodeBatchPinned pb = some a → preambleClaimsOk k a.batch.preamble = true)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    (hc : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
      BatchChecksM k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true :=
  verifyBatchBytesPinned_of_obligations hacc hk hkey hunseg hwt hcov hK fun a S ha hS =>
    batchObligations_of_mirrorChecks hacc hk hkey ha hS (hc a S ha hS)

end WireBridge
