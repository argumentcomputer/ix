import IxCCAiur.Compression.WireBridge.MirrorToPinned
import IxCCAiur.Compression.WireBridge.MirrorClosed
import IxCCAiur.Compression.WireBridge.PcsCommitsAgree
import IxCCAiur.Compression.WireBridge.PcsInput
import IxCCAiur.Compression.WireBridge.AggrChildPolicy
import IxCCAiur.Compression.WireBridge.SampleGadget
import IxCCAiur.Compression.WireBridge.DeployedReadU64
import IxCCAiur.Compression.WireBridge.NativeRootConsumer

set_option pp.deepTerms true
set_option pp.maxSteps 100000000

set_option autoImplicit false

/-! # Audit surface of the mirror-to-CertiFRI bridge (`IxCCAiur.Compression.WireBridgeAudit`)

Full-statement locks (`#check` with deep terms, `#print` of the definitions the statements name)
and axiom pins for the bridge from the pure mirror's acceptance to CertiFRI's
`Pinned.verifyBatchBytesPinned`: the batch theorem with runnable checks only
(`verifyBatchBytesPinned_of_mirrorRunnable`, from `MirrorRunnableFull`; `verifyBatchBytesPinned_of_mirror`
with the PCS agreements as hypotheses) and its forms for the recursion entry and the aggregator's
child check, the PCS agreements (all proved: `PcsInputAgree`, and `PcsQueriesAgreeW`, `PcsCommitsAgreeW` from
`MirrorRosAgree`, itself from the pinned claims), the mirror acceptance of the IxVM children
of the aggregation program from its child check (`AggrMirrorRefines`), the transcript-sampler gadgets against the mirror, and the one deployed-function refinement
`recursion_read_u64_at_refines_readU64LE`. Every pinned theorem depends on
`[propext, Classical.choice, Quot.sound]` at most.
-/

/-- info: @WireBridge.verifyBatchBytesPinned_of_mirror : ∀ {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : ℕ}
  {kb cb pb : ByteArray} {k : Cryptix.CertiFRI.P3.Wire.Key},
  CompressWrapPure.verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) =
      1 →
    Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k →
      Ix.Cert.MultiStark.Pinned.keyOk k = true →
        Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
          WireBridge.keyRowWeightsMirrorOk k = true →
          WireBridge.MirrorRunnable kb pb k →
            WireBridge.MirrorPcsAgree kb pb k → Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true -/
#guard_msgs (whitespace := lax) in #check @WireBridge.verifyBatchBytesPinned_of_mirror
/-- info: @WireBridge.verifyBatchBytesPinned_of_mirrorTail : ∀ {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : ℕ}
  {kb cb pb : ByteArray} {k : Cryptix.CertiFRI.P3.Wire.Key},
  CompressWrapPure.verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) =
      1 →
    Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k →
      Ix.Cert.MultiStark.Pinned.keyOk k = true →
        Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
          WireBridge.keyRowWeightsMirrorOk k = true →
          WireBridge.MirrorRunnable kb pb k →
            WireBridge.MirrorPcsTail kb pb k → Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true -/
#guard_msgs (whitespace := lax) in #check @WireBridge.verifyBatchBytesPinned_of_mirrorTail
/-- info: @WireBridge.verifyBatchBytesPinned_of_recursionEntry_mirror : ∀ {sd cd : StarkWire.Digest32Words} {kb cb pb : ByteArray}
  {k : Cryptix.CertiFRI.P3.Wire.Key},
  RecursionEntryPure.verifyMultiStarkProofPure sd cd (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) =
      1 →
    Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k →
      Ix.Cert.MultiStark.Pinned.keyOk k = true →
        Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
          WireBridge.keyRowWeightsMirrorOk k = true →
          WireBridge.MirrorRunnable kb pb k →
            WireBridge.MirrorPcsAgree kb pb k →
              Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true ∧
                StarkWire.packDigest (StarkWire.blake3HashBytes (WireBridge.ofBytes kb.data.toList)) = sd ∧
                  StarkWire.packDigest (StarkWire.blake3HashBytes (WireBridge.ofBytes cb.data.toList)) = cd -/
#guard_msgs (whitespace := lax) in #check @WireBridge.verifyBatchBytesPinned_of_recursionEntry_mirror
/-- info: @WireBridge.verifyBatchBytesPinned_of_aggrChild_mirror : ∀ {kind : ℕ}
  {ixvmVkDigest selfVkDigest : StarkWire.Digest32Words} {kb cb pb : ByteArray} {k : Cryptix.CertiFRI.P3.Wire.Key},
  RecursionEntryPure.aggrVerifyChildBytes kind ixvmVkDigest selfVkDigest (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) =
      1 →
    Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k →
      Ix.Cert.MultiStark.Pinned.keyOk k = true →
        Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
          WireBridge.keyRowWeightsMirrorOk k = true →
          WireBridge.MirrorRunnable kb pb k →
            WireBridge.MirrorPcsAgree kb pb k →
              Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true ∧
                StarkWire.packDigest (StarkWire.blake3HashBytes (WireBridge.ofBytes kb.data.toList)) =
                  WireBridge.childVkDigest kind ixvmVkDigest selfVkDigest -/
#guard_msgs (whitespace := lax) in #check @WireBridge.verifyBatchBytesPinned_of_aggrChild_mirror
/-- info: def WireBridge.MirrorRunnable : ByteArray → ByteArray → Cryptix.CertiFRI.P3.Wire.Key → Prop :=
fun kb pb k =>
  ∀ (a : Cryptix.CertiFRI.P3.Wire.PinnedBatch) (S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest),
    Cryptix.CertiFRI.P3.Wire.decodeBatchPinned pb = some a →
      k.toPinnedSystem = some S →
        WireBridge.MirrorRunnableAt k (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val S
          (StarkWire.readBatchProof 1 (WireBridge.ofBytes pb.data.toList)).val a -/
#guard_msgs (whitespace := lax) in #print WireBridge.MirrorRunnable
/-- info: structure WireBridge.MirrorRunnableAt (k : Cryptix.CertiFRI.P3.Wire.Key) (m : StarkWire.SysKey)
  (S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest) (mb : StarkWire.BatchProof)
  (a : Cryptix.CertiFRI.P3.Wire.PinnedBatch) : Prop
number of parameters: 5
fields:
  WireBridge.MirrorRunnableAt.checks : WireBridge.RunnableChecks k m S mb a
  WireBridge.MirrorRunnableAt.pcs : ∀ (i : ℕ) (p : StarkWire.ShardProof) (P : Cryptix.CertiFRI.P3.Wire.ShardProof),
      (WireBridge.shardProofListToList mb.proofs)[i]? = some p →
        a.batch.proofs[i]? = some P → WireBridge.MirrorPcsShard k m S mb a i p P
constructor:
  WireBridge.MirrorRunnableAt.mk {k : Cryptix.CertiFRI.P3.Wire.Key} {m : StarkWire.SysKey}
    {S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {mb : StarkWire.BatchProof}
    {a : Cryptix.CertiFRI.P3.Wire.PinnedBatch} (checks : WireBridge.RunnableChecks k m S mb a)
    (pcs :
      ∀ (i : ℕ) (p : StarkWire.ShardProof) (P : Cryptix.CertiFRI.P3.Wire.ShardProof),
        (WireBridge.shardProofListToList mb.proofs)[i]? = some p →
          a.batch.proofs[i]? = some P → WireBridge.MirrorPcsShard k m S mb a i p P) :
    WireBridge.MirrorRunnableAt k m S mb a -/
#guard_msgs (whitespace := lax) in #print WireBridge.MirrorRunnableAt
/-- info: structure WireBridge.MirrorPcsShard (k : Cryptix.CertiFRI.P3.Wire.Key) (m : StarkWire.SysKey)
  (S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest) (mb : StarkWire.BatchProof)
  (a : Cryptix.CertiFRI.P3.Wire.PinnedBatch) (i : ℕ) (p : StarkWire.ShardProof) (P : Cryptix.CertiFRI.P3.Wire.ShardProof) : Prop
number of parameters: 8
fields:
  WireBridge.MirrorPcsShard.layout : WireBridge.pcsLayoutOk (WireBridge.mirrorShardArgs m mb i p) S.fri
        (WireBridge.shardClaims k S a i P) =
      true
  WireBridge.MirrorPcsShard.witnessBytes : WireBridge.witnessBytesOk p.openingProof = true
  WireBridge.MirrorPcsShard.pcsBuffer : WireBridge.pcsBufferOk
        (Cryptix.CertiFRI.Stark.mainChallenges Cryptix.CertiFRI.P3.challenger3V6Batch (WireBridge.shardState k S a i) P).state S.fri
        (WireBridge.shardClaims k S a i P) P.openingProof =
      true
constructor:
  WireBridge.MirrorPcsShard.mk {k : Cryptix.CertiFRI.P3.Wire.Key} {m : StarkWire.SysKey}
    {S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {mb : StarkWire.BatchProof}
    {a : Cryptix.CertiFRI.P3.Wire.PinnedBatch} {i : ℕ} {p : StarkWire.ShardProof} {P : Cryptix.CertiFRI.P3.Wire.ShardProof}
    (layout :
      WireBridge.pcsLayoutOk (WireBridge.mirrorShardArgs m mb i p) S.fri (WireBridge.shardClaims k S a i P) = true)
    (witnessBytes : WireBridge.witnessBytesOk p.openingProof = true)
    (pcsBuffer :
      WireBridge.pcsBufferOk
          (Cryptix.CertiFRI.Stark.mainChallenges Cryptix.CertiFRI.P3.challenger3V6Batch (WireBridge.shardState k S a i) P).state S.fri
          (WireBridge.shardClaims k S a i P) P.openingProof =
        true) :
    WireBridge.MirrorPcsShard k m S mb a i p P -/
#guard_msgs (whitespace := lax) in #print WireBridge.MirrorPcsShard
/-- info: def WireBridge.MirrorPcsAgree : ByteArray → ByteArray → Cryptix.CertiFRI.P3.Wire.Key → Prop :=
fun kb pb k =>
  ∀ (a : Cryptix.CertiFRI.P3.Wire.PinnedBatch) (S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest),
    Cryptix.CertiFRI.P3.Wire.decodeBatchPinned pb = some a →
      k.toPinnedSystem = some S →
        WireBridge.MirrorPcsAgreeAt k (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val S
          (StarkWire.readBatchProof 1 (WireBridge.ofBytes pb.data.toList)).val a -/
#guard_msgs (whitespace := lax) in #print WireBridge.MirrorPcsAgree
/-- info: structure WireBridge.MirrorPcsShardAgree (k : Cryptix.CertiFRI.P3.Wire.Key) (m : StarkWire.SysKey)
  (S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest) (mb : StarkWire.BatchProof)
  (a : Cryptix.CertiFRI.P3.Wire.PinnedBatch) (i : ℕ) (p : StarkWire.ShardProof) (P : Cryptix.CertiFRI.P3.Wire.ShardProof) : Prop
number of parameters: 8
fields:
  WireBridge.MirrorPcsShardAgree.inputs : WireBridge.PcsInputAgree (WireBridge.mirrorShardArgs m mb i p) S.fri
      (WireBridge.shardClaims k S a i P) P.openingProof
  WireBridge.MirrorPcsShardAgree.queries : WireBridge.PcsQueriesAgreeW (WireBridge.mirrorShardArgs m mb i p) S.fri
      (WireBridge.shardClaims k S a i P) P.openingProof
  WireBridge.MirrorPcsShardAgree.commits : WireBridge.PcsCommitsAgreeW (WireBridge.mirrorShardArgs m mb i p) S.fri
      (WireBridge.shardClaims k S a i P) P.openingProof
constructor:
  WireBridge.MirrorPcsShardAgree.mk {k : Cryptix.CertiFRI.P3.Wire.Key} {m : StarkWire.SysKey}
    {S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {mb : StarkWire.BatchProof}
    {a : Cryptix.CertiFRI.P3.Wire.PinnedBatch} {i : ℕ} {p : StarkWire.ShardProof} {P : Cryptix.CertiFRI.P3.Wire.ShardProof}
    (inputs :
      WireBridge.PcsInputAgree (WireBridge.mirrorShardArgs m mb i p) S.fri (WireBridge.shardClaims k S a i P)
        P.openingProof)
    (queries :
      WireBridge.PcsQueriesAgreeW (WireBridge.mirrorShardArgs m mb i p) S.fri (WireBridge.shardClaims k S a i P)
        P.openingProof)
    (commits :
      WireBridge.PcsCommitsAgreeW (WireBridge.mirrorShardArgs m mb i p) S.fri (WireBridge.shardClaims k S a i P)
        P.openingProof) :
    WireBridge.MirrorPcsShardAgree k m S mb a i p P -/
#guard_msgs (whitespace := lax) in #print WireBridge.MirrorPcsShardAgree
/-- info: def WireBridge.PcsTail : WireBridge.PcsArgs →
  Cryptix.CertiFRI.P3.ChallengerState → Cryptix.CertiFRI.FriParams → WireBridge.PcsClaims → WireBridge.PcsProof → Prop :=
fun a s params claims proof =>
  WireBridge.ChalAgree a (WireBridge.pcsChallenges s params claims proof) →
    Cryptix.CertiFRI.Fri.inputChecks Cryptix.CertiFRI.P3.v6InputMmcs params (Cryptix.CertiFRI.Fri.claimShape claims)
          (Array.map (fun x => x.commitment) claims) proof.inputOpenings
          (WireBridge.pcsChallenges s params claims proof).indices =
        true ∧
      ((WireBridge.pcsResults params claims proof (WireBridge.pcsChallenges s params claims proof)).all fun x => x.ok) =
          true ∧
        Cryptix.CertiFRI.Fri.commitChecks Cryptix.CertiFRI.P3.v6FriMmcs params.numQueries
            (Cryptix.CertiFRI.Fri.logMaxHeight params.logBlowup (Cryptix.CertiFRI.Fri.claimShape claims))
            (Cryptix.CertiFRI.Fri.numRounds params (Cryptix.CertiFRI.Fri.claimShape claims)) proof.commitPhaseCommits
            proof.commitPhaseOpenings (WireBridge.pcsChallenges s params claims proof).indices
            (Array.map (fun x => x.rows)
              (WireBridge.pcsResults params claims proof (WireBridge.pcsChallenges s params claims proof))) =
          true -/
#guard_msgs (whitespace := lax) in #print WireBridge.PcsTail
/-- info: def WireBridge.PcsInputAgree : WireBridge.PcsArgs →
  Cryptix.CertiFRI.FriParams → WireBridge.PcsClaims → WireBridge.PcsProof → Prop :=
fun a params claims proof =>
  ∀ (ch : Cryptix.CertiFRI.Fri.TensorChallenges Cryptix.CertiFRI.P3.GoldilocksExt3),
    WireBridge.ChalAgree a ch →
      Cryptix.CertiFRI.Fri.inputChecks Cryptix.CertiFRI.P3.v6InputMmcs params (Cryptix.CertiFRI.Fri.claimShape claims)
          (Array.map (fun x => x.commitment) claims) proof.inputOpenings ch.indices =
        true -/
#guard_msgs (whitespace := lax) in #print WireBridge.PcsInputAgree
/-- info: def WireBridge.PcsQueriesAgreeW : WireBridge.PcsArgs →
  Cryptix.CertiFRI.FriParams → WireBridge.PcsClaims → WireBridge.PcsProof → Prop :=
fun a params claims proof =>
  ∀ (ch : Cryptix.CertiFRI.Fri.TensorChallenges Cryptix.CertiFRI.P3.GoldilocksExt3),
    WireBridge.ChalAgree a ch →
      WireBridge.WeightsAgree params claims ch →
        ((WireBridge.pcsResults params claims proof ch).all fun x => x.ok) = true -/
#guard_msgs (whitespace := lax) in #print WireBridge.PcsQueriesAgreeW
/-- info: def WireBridge.PcsCommitsAgreeW : WireBridge.PcsArgs →
  Cryptix.CertiFRI.FriParams → WireBridge.PcsClaims → WireBridge.PcsProof → Prop :=
fun a params claims proof =>
  ∀ (ch : Cryptix.CertiFRI.Fri.TensorChallenges Cryptix.CertiFRI.P3.GoldilocksExt3),
    WireBridge.ChalAgree a ch →
      WireBridge.WeightsAgree params claims ch →
        Cryptix.CertiFRI.Fri.commitChecks Cryptix.CertiFRI.P3.v6FriMmcs params.numQueries
            (Cryptix.CertiFRI.Fri.logMaxHeight params.logBlowup (Cryptix.CertiFRI.Fri.claimShape claims))
            (Cryptix.CertiFRI.Fri.numRounds params (Cryptix.CertiFRI.Fri.claimShape claims)) proof.commitPhaseCommits
            proof.commitPhaseOpenings ch.indices
            (Array.map (fun x => x.rows) (WireBridge.pcsResults params claims proof ch)) =
          true -/
#guard_msgs (whitespace := lax) in #print WireBridge.PcsCommitsAgreeW
/-- info: def WireBridge.WeightsAgree : Cryptix.CertiFRI.FriParams →
  WireBridge.PcsClaims → Cryptix.CertiFRI.Fri.TensorChallenges Cryptix.CertiFRI.P3.GoldilocksExt3 → Prop :=
fun params claims ch =>
  ch.schedule.colWeights =
      Cryptix.CertiFRI.Fri.tensorWeights ch.schedule.colChallenges (Cryptix.CertiFRI.Fri.maxWidth (Cryptix.CertiFRI.Fri.claimShape claims)) ∧
    ch.schedule.openWeights =
      Cryptix.CertiFRI.Fri.tensorWeights ch.schedule.openChallenges
        (Cryptix.CertiFRI.Fri.maxOpeningsPerHeight params.logBlowup (Cryptix.CertiFRI.Fri.claimShape claims)) -/
#guard_msgs (whitespace := lax) in #print WireBridge.WeightsAgree
/-- info: structure WireBridge.ChalAgree (a : WireBridge.PcsArgs)
  (ch : Cryptix.CertiFRI.Fri.TensorChallenges Cryptix.CertiFRI.P3.GoldilocksExt3) : Prop
number of parameters: 2
fields:
  WireBridge.ChalAgree.col : WireBridge.LRel WireBridge.ExtRel (WireBridge.extGlListToList a.colRes.vals)
      ch.schedule.colChallenges.toList
  WireBridge.ChalAgree.open_ : WireBridge.LRel WireBridge.ExtRel (WireBridge.extGlListToList a.openRes.vals)
      ch.schedule.openChallenges.toList
  WireBridge.ChalAgree.betas : WireBridge.LRel WireBridge.ExtRel (WireBridge.extGlListToList a.betaRes.vals)
      ch.betas.toList
  WireBridge.ChalAgree.indices : WireBridge.LRel (fun bits i => StarkWire.bitsToNum bits = i)
      (WireBridge.bitListListToList a.indices) ch.indices.toList
  WireBridge.ChalAgree.valid : CompressWrapSpec.ValidQueryIndices a.logGmax a.indices
constructor:
  WireBridge.ChalAgree.mk {a : WireBridge.PcsArgs} {ch : Cryptix.CertiFRI.Fri.TensorChallenges Cryptix.CertiFRI.P3.GoldilocksExt3}
    (col :
      WireBridge.LRel WireBridge.ExtRel (WireBridge.extGlListToList a.colRes.vals) ch.schedule.colChallenges.toList)
    (open_ :
      WireBridge.LRel WireBridge.ExtRel (WireBridge.extGlListToList a.openRes.vals) ch.schedule.openChallenges.toList)
    (betas : WireBridge.LRel WireBridge.ExtRel (WireBridge.extGlListToList a.betaRes.vals) ch.betas.toList)
    (indices :
      WireBridge.LRel (fun bits i => StarkWire.bitsToNum bits = i) (WireBridge.bitListListToList a.indices)
        ch.indices.toList)
    (valid : CompressWrapSpec.ValidQueryIndices a.logGmax a.indices) : WireBridge.ChalAgree a ch -/
#guard_msgs (whitespace := lax) in #print WireBridge.ChalAgree
/-- info: def WireBridge.MirrorRosAgree : WireBridge.PcsArgs →
  Cryptix.CertiFRI.FriParams → WireBridge.PcsClaims → WireBridge.PcsProof → Prop :=
fun a params claims proof =>
  ∀ (ch : Cryptix.CertiFRI.Fri.TensorChallenges Cryptix.CertiFRI.P3.GoldilocksExt3),
    WireBridge.ChalAgree a ch →
      WireBridge.WeightsAgree params claims ch →
        ∀ (boS1 boS2 boQ : StarkWire.BatchMultiOpening) (io3 : StarkWire.BatchMultiOpeningList)
          (p : StarkWire.U64List3),
          a.opening.inputOpenings =
              StarkWire.BatchMultiOpeningList.cons boS1
                (StarkWire.BatchMultiOpeningList.cons boS2 (StarkWire.BatchMultiOpeningList.cons boQ io3)) →
            WireBridge.PrepRows a.prepOpt io3 p →
              ∀ t < params.numQueries,
                (WireBridge.queryBuckets (WireBridge.rowsAt boS1.openedValues t) (WireBridge.rowsAt boS2.openedValues t)
                        (WireBridge.rowsAt boQ.openedValues t) (WireBridge.prepRowAt a.prepOpt p t) a.initBuckets
                        a.colWeights a.stage1 a.stage2 a.qOpened a.prepOpt a.prepIndices a.logDegrees a.logBlowup
                        a.pinning).ok ≠
                    0 →
                  (CompressWrapPure.finalizeBuckets
                          (WireBridge.queryBuckets (WireBridge.rowsAt boS1.openedValues t)
                              (WireBridge.rowsAt boS2.openedValues t) (WireBridge.rowsAt boQ.openedValues t)
                              (WireBridge.prepRowAt a.prepOpt p t) a.initBuckets a.colWeights a.stage1 a.stage2
                              a.qOpened a.prepOpt a.prepIndices a.logDegrees a.logBlowup a.pinning).buckets
                          a.heightInfos (WireBridge.bitsAt a.indices t) a.logGmax a.logBlowup a.zeta a.pinning
                          a.z0).ok ≠
                      0 →
                    ∀ (b0 : CompressWrapPure.RollBucket) (roRest : CompressWrapPure.RollBucketList),
                      (CompressWrapPure.finalizeBuckets
                              (WireBridge.queryBuckets (WireBridge.rowsAt boS1.openedValues t)
                                  (WireBridge.rowsAt boS2.openedValues t) (WireBridge.rowsAt boQ.openedValues t)
                                  (WireBridge.prepRowAt a.prepOpt p t) a.initBuckets a.colWeights a.stage1 a.stage2
                                  a.qOpened a.prepOpt a.prepIndices a.logDegrees a.logBlowup a.pinning).buckets
                              a.heightInfos (WireBridge.bitsAt a.indices t) a.logGmax a.logBlowup a.zeta a.pinning
                              a.z0).rollBuckets =
                          CompressWrapPure.RollBucketList.cons b0 roRest →
                        b0.ro =
                            WireBridge.extGlOf
                              ((WireBridge.queryRos params (Cryptix.CertiFRI.Fri.claimShape claims)
                                    (WireBridge.pcsLevels params claims) ch.schedule (Cryptix.CertiFRI.Fri.claimPoints claims)
                                    (Cryptix.CertiFRI.Fri.claimValues claims) proof t (ch.indices.getD t 0)).getD
                                0 0) ∧
                          WireBridge.RollRel a.logGmax
                              (List.replicate (Cryptix.CertiFRI.Fri.numRounds params (Cryptix.CertiFRI.Fri.claimShape claims)) 1) roRest
                              (List.drop 1
                                (WireBridge.queryRos params (Cryptix.CertiFRI.Fri.claimShape claims)
                                    (WireBridge.pcsLevels params claims) ch.schedule (Cryptix.CertiFRI.Fri.claimPoints claims)
                                    (Cryptix.CertiFRI.Fri.claimValues claims) proof t (ch.indices.getD t 0)).toList) ∧
                            ((Cryptix.CertiFRI.Fri.pointRefs params.logBlowup (Cryptix.CertiFRI.Fri.claimShape claims)).zipIdx.all
                                fun x =>
                                match x with
                                | (q, pointIdx) =>
                                  !(Cryptix.CertiFRI.Fri.claimPoints claims).getD pointIdx 0 -
                                        Cryptix.CertiFRI.Fri.cosetPoint
                                          (Cryptix.CertiFRI.Fri.logMaxHeight params.logBlowup (Cryptix.CertiFRI.Fri.claimShape claims))
                                          (Cryptix.CertiFRI.Fri.logMaxHeight params.logBlowup (Cryptix.CertiFRI.Fri.claimShape claims) -
                                            q.logHeight)
                                          (ch.indices.getD t 0 >>>
                                            (Cryptix.CertiFRI.Fri.logMaxHeight params.logBlowup
                                                (Cryptix.CertiFRI.Fri.claimShape claims) -
                                              q.logHeight)) ==
                                      0) =
                              true -/
#guard_msgs (whitespace := lax) in #print WireBridge.MirrorRosAgree
/-- info: @WireBridge.pcsInputAgree_of_checks : ∀ {a : WireBridge.PcsArgs},
  a.Accepts →
    ∀ {params : Cryptix.CertiFRI.FriParams} {claims : WireBridge.PcsClaims} {proof : WireBridge.PcsProof},
      WireBridge.FriRel a.opening proof →
        params.numQueries = a.numQueries →
          WireBridge.inputLayoutOk a params claims proof = true →
            WireBridge.openedBytesOk a.opening = true → WireBridge.PcsInputAgree a params claims proof -/
#guard_msgs (whitespace := lax) in #check @WireBridge.pcsInputAgree_of_checks
/-- info: @WireBridge.mmcsVerifyMulti_prunedMmcs : ∀ {cap : StarkWire.DigestBytesList} {rows : StarkWire.U64List3}
  {lhs : StarkWire.NatList} {indices : StarkWire.BitListList} {proof : StarkWire.DigestBytesList} {logMax : ℕ}
  {root : Cryptix.CertiFRI.P3.Digest} {dims : Array Cryptix.CertiFRI.Dimensions} {idxs : Array ℕ}
  {opened : Array (Array (Array Cryptix.CertiFRI.P3.Goldilocks))} {pp : Cryptix.CertiFRI.P3.PrunedPaths Cryptix.CertiFRI.P3.Digest},
  WireBridge.CapRel cap root →
    WireBridge.HeightsRel lhs dims.toList →
      dims.size ≠ 0 →
        Cryptix.CertiFRI.Merkle.maxLogHeight dims.toList = logMax →
          WireBridge.LRel (fun bits i => StarkWire.bitsToNum bits = i) (WireBridge.bitListListToList indices)
              idxs.toList →
            WireBridge.LRel WireBridge.RowsRel (WireBridge.u64List3ToList rows) opened.toList →
              (∀ r ∈ opened.toList, Cryptix.CertiFRI.Merkle.widthsMatch dims.toList r.toList = true) →
                (∀ r ∈ opened.toList, 8 * (List.map Array.size r.toList).sum ≤ 1024 * 2 ^ 64) →
                  CompressWrapSpec.ValidQueryIndices logMax indices →
                    WireBridge.PathsRel proof pp →
                      CompressWrapPure.mmcsVerifyMulti cap rows lhs indices proof logMax = 1 →
                        (Cryptix.CertiFRI.P3.prunedMmcs WireBridge.v6Hasher).verifyMultiBatch root dims idxs opened pp = true -/
#guard_msgs (whitespace := lax) in #check @WireBridge.mmcsVerifyMulti_prunedMmcs
/-- info: @WireBridge.pcsQueriesAgreeW_of_rosAgree : ∀ {a : WireBridge.PcsArgs},
  a.Accepts →
    ∀ {params : Cryptix.CertiFRI.FriParams} {claims : WireBridge.PcsClaims} {proof : WireBridge.PcsProof},
      WireBridge.FriRel a.opening proof →
        ∀ {wS1 wS2 wQ wP : StarkWire.NatList},
          WireBridge.mirrorShapeOk wS1 wS2 wQ wP a.logDegrees a.logBlowup a.logFinalPolyLen a.maxLogArity a.opening =
              true →
            params.logBlowup = a.logBlowup →
              params.logFinalPolyLen = a.logFinalPolyLen →
                params.numQueries = a.numQueries →
                  WireBridge.ShapeDegrees a.logDegrees (Cryptix.CertiFRI.Fri.claimShape claims) →
                    WireBridge.PcsInputAgree a params claims proof →
                      WireBridge.MirrorRosAgree a params claims proof →
                        WireBridge.PcsQueriesAgreeW a params claims proof -/
#guard_msgs (whitespace := lax) in #check @WireBridge.pcsQueriesAgreeW_of_rosAgree
/-- info: @WireBridge.pcsCommitsAgreeW_of_rosAgree : ∀ {a : WireBridge.PcsArgs},
  a.Accepts →
    ∀ {params : Cryptix.CertiFRI.FriParams} {claims : WireBridge.PcsClaims} {proof : WireBridge.PcsProof},
      WireBridge.FriRel a.opening proof →
        ∀ {wS1 wS2 wQ wP : StarkWire.NatList},
          WireBridge.mirrorShapeOk wS1 wS2 wQ wP a.logDegrees a.logBlowup a.logFinalPolyLen a.maxLogArity a.opening =
              true →
            params.logBlowup = a.logBlowup →
              params.logFinalPolyLen = a.logFinalPolyLen →
                params.numQueries = a.numQueries →
                  WireBridge.ShapeDegrees a.logDegrees (Cryptix.CertiFRI.Fri.claimShape claims) →
                    WireBridge.MirrorRosAgree a params claims proof → WireBridge.PcsCommitsAgreeW a params claims proof -/
#guard_msgs (whitespace := lax) in #check @WireBridge.pcsCommitsAgreeW_of_rosAgree
/-- info: @WireBridge.pcsRun_of_rosAgree : ∀ {a : WireBridge.PcsArgs},
  a.Accepts →
    ∀ {s : Cryptix.CertiFRI.P3.ChallengerState} {o : StarkWire.ByteList},
      CompressWrapSpec.ChallengerRel { input := a.postZetaInput, output := o } s →
        ∀ {params : Cryptix.CertiFRI.FriParams} {claims : WireBridge.PcsClaims} {proof : WireBridge.PcsProof},
          WireBridge.FriRel a.opening proof →
            ∀ {wS1 wS2 wQ wP : StarkWire.NatList},
              WireBridge.mirrorShapeOk wS1 wS2 wQ wP a.logDegrees a.logBlowup a.logFinalPolyLen a.maxLogArity
                    a.opening =
                  true →
                params.logBlowup = a.logBlowup →
                  params.logFinalPolyLen = a.logFinalPolyLen →
                    params.maxLogArity = a.maxLogArity →
                      params.numQueries = a.numQueries →
                        params.commitPowBits = a.commitPowBits →
                          params.queryPowBits = a.queryPowBits →
                            a.commitPowBits ≤ 32 →
                              a.queryPowBits ≤ 32 →
                                WireBridge.ShapeDegrees a.logDegrees (Cryptix.CertiFRI.Fri.claimShape claims) →
                                  a.logDegrees ≠ StarkWire.NatList.nil →
                                    Cryptix.CertiFRI.Stark.tensorCapOk params (Cryptix.CertiFRI.Fri.claimShape claims) = true →
                                      WireBridge.pcsLayoutOk a params claims = true →
                                        WireBridge.witnessBytesOk a.opening = true →
                                          WireBridge.pcsBufferOk s params claims proof = true →
                                            WireBridge.PcsInputAgree a params claims proof →
                                              WireBridge.MirrorRosAgree a params claims proof →
                                                WireBridge.PcsRun s params claims proof -/
#guard_msgs (whitespace := lax) in #check @WireBridge.pcsRun_of_rosAgree
/-- info: WireBridge.pcsChallenges_weightsAgree : ∀ (s : Cryptix.CertiFRI.P3.ChallengerState) (params : Cryptix.CertiFRI.FriParams)
  (claims : WireBridge.PcsClaims) (proof : WireBridge.PcsProof),
  WireBridge.WeightsAgree params claims (WireBridge.pcsChallenges s params claims proof) -/
#guard_msgs (whitespace := lax) in #check @WireBridge.pcsChallenges_weightsAgree
/-- info: @WireBridge.verifyBatchBytesPinned_of_runnable : ∀ {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : ℕ}
  {kb cb pb : ByteArray} {k : Cryptix.CertiFRI.P3.Wire.Key},
  CompressWrapPure.verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) =
      1 →
    Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k →
      Ix.Cert.MultiStark.Pinned.keyOk k = true →
        Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
          WireBridge.keyRowWeightsMirrorOk k = true →
          (∀ (a : Cryptix.CertiFRI.P3.Wire.PinnedBatch) (S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest),
              Cryptix.CertiFRI.P3.Wire.decodeBatchPinned pb = some a →
                k.toPinnedSystem = some S →
                  WireBridge.RunnableChecks k (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val S
                    (StarkWire.readBatchProof 1 (WireBridge.ofBytes pb.data.toList)).val a) →
            (∀ (a : Cryptix.CertiFRI.P3.Wire.PinnedBatch) (S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest),
                Cryptix.CertiFRI.P3.Wire.decodeBatchPinned pb = some a → k.toPinnedSystem = some S → WireBridge.PcsRunAll k S a) →
              Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true -/
#guard_msgs (whitespace := lax) in #check @WireBridge.verifyBatchBytesPinned_of_runnable
/-- info: @WireBridge.keyCircuits_of_keyOk : ∀ {kb : ByteArray} {k : Cryptix.CertiFRI.P3.Wire.Key},
  Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k →
    Ix.Cert.MultiStark.Pinned.keyOk k = true →
      ∀ kc ∈ k.circuits.toList,
        WireBridge.GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧ kc.maxConstraintDegree ≤ 33 -/
#guard_msgs (whitespace := lax) in #check @WireBridge.keyCircuits_of_keyOk
/-- info: @WireBridge.residual_of_root : ∀ {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : ℕ} {kb cb pb : ByteArray}
  {k : Cryptix.CertiFRI.P3.Wire.Key},
  CompressWrapPure.verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) =
      1 →
    Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k →
      Ix.Cert.MultiStark.Pinned.keyOk k = true →
        ∀ {a : Cryptix.CertiFRI.P3.Wire.PinnedBatch} {S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
          Cryptix.CertiFRI.P3.Wire.decodeBatchPinned pb = some a →
            k.toPinnedSystem = some S →
              (Cryptix.CertiFRI.P3.challenger3V6Batch.observeAll (Cryptix.CertiFRI.P3.v6BatchInit k)
                        (Cryptix.CertiFRI.Stark.batchFirstMessage S a.batch.preamble)).input.size ≤
                  1024 * 2 ^ 64 →
                (Cryptix.CertiFRI.P3.challenger3V6Batch.observeAll (WireBridge.zOf (Cryptix.CertiFRI.P3.v6BatchInit k) S a).2
                          (Cryptix.CertiFRI.Stark.pinnedMessage a.pinned)).input.size ≤
                    1024 * 2 ^ 64 →
                  (Array.foldl (fun total proof => total + Cryptix.CertiFRI.Stark.residual proof)
                        (Cryptix.CertiFRI.Stark.messagesAccumulator (WireBridge.lcOf (Cryptix.CertiFRI.P3.v6BatchInit k) S a).1
                            (WireBridge.lcOf (Cryptix.CertiFRI.P3.v6BatchInit k) S a).2.1 (WireBridge.msgsOf a)).2
                        a.batch.proofs ==
                      0) =
                    true -/
#guard_msgs (whitespace := lax) in #check @WireBridge.residual_of_root
/-- info: @WireBridge.prepAligned_of_root : ∀ {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : ℕ} {kb cb pb : ByteArray}
  {k : Cryptix.CertiFRI.P3.Wire.Key},
  CompressWrapPure.verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) =
      1 →
    Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k →
      Ix.Cert.MultiStark.Pinned.keyOk k = true →
        ∀ {a : Cryptix.CertiFRI.P3.Wire.PinnedBatch} {S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
          Cryptix.CertiFRI.P3.Wire.decodeBatchPinned pb = some a →
            k.toPinnedSystem = some S →
              ∀ (i : ℕ) (p : StarkWire.ShardProof) (P : Cryptix.CertiFRI.P3.Wire.ShardProof),
                (WireBridge.shardProofListToList
                        (StarkWire.readBatchProof 1 (WireBridge.ofBytes pb.data.toList)).val.proofs)[i]? =
                    some p →
                  a.batch.proofs[i]? = some P →
                    WireBridge.PrepAligned (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val S p P -/
#guard_msgs (whitespace := lax) in #check @WireBridge.prepAligned_of_root
/-- info: @WireBridge.claimsShapeOk_of_layout : ∀ {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {P : Cryptix.CertiFRI.P3.Wire.ShardProof} {ζ z0 : Cryptix.CertiFRI.P3.GoldilocksExt3}
  {pins : Array (Array Cryptix.CertiFRI.P3.GoldilocksExt3)},
  Cryptix.CertiFRI.Stark.shapeOk sys P = true →
    sys.FixedOk →
      Cryptix.CertiFRI.Stark.shardPinsOk sys P.active pins = true →
        WireBridge.FixedActive sys P.active →
          WireBridge.proofLayoutOk (Cryptix.CertiFRI.Fri.claimShape (Cryptix.CertiFRI.Stark.openingClaimsPinned sys P ζ z0 pins))
                P.openingProof =
              true →
            WireBridge.claimsShapeOk sys.fri P.logDegrees (Cryptix.CertiFRI.Stark.openingClaimsPinned sys P ζ z0 pins)
                P.openingProof =
              true -/
#guard_msgs (whitespace := lax) in #check @WireBridge.claimsShapeOk_of_layout
/-- info: @WireBridge.verifyBatchBytesPinned_of_recursionEntry : ∀ {sd cd : StarkWire.Digest32Words} {kb cb pb : ByteArray}
  {k : Cryptix.CertiFRI.P3.Wire.Key},
  RecursionEntryPure.verifyMultiStarkProofPure sd cd (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) =
      1 →
    Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k →
      Ix.Cert.MultiStark.Pinned.keyOk k = true →
        Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
          WireBridge.keyRowWeightsMirrorOk k = true →
          (∀ (a : Cryptix.CertiFRI.P3.Wire.PinnedBatch),
              Cryptix.CertiFRI.P3.Wire.decodeBatchPinned pb = some a → WireBridge.preambleClaimsOk k a.batch.preamble = true) →
            (∀ kc ∈ k.circuits.toList,
                WireBridge.GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧ kc.maxConstraintDegree ≤ 33) →
              (∀ (a : Cryptix.CertiFRI.P3.Wire.PinnedBatch) (S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest),
                  Cryptix.CertiFRI.P3.Wire.decodeBatchPinned pb = some a →
                    k.toPinnedSystem = some S →
                      WireBridge.BatchChecks k (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val S
                        (StarkWire.readBatchProof 1 (WireBridge.ofBytes pb.data.toList)).val a) →
                Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true ∧
                  StarkWire.packDigest (StarkWire.blake3HashBytes (WireBridge.ofBytes kb.data.toList)) = sd ∧
                    StarkWire.packDigest (StarkWire.blake3HashBytes (WireBridge.ofBytes cb.data.toList)) = cd -/
#guard_msgs (whitespace := lax) in #check @WireBridge.verifyBatchBytesPinned_of_recursionEntry
/-- info: @WireBridge.recursionEntry_digests : ∀ {ef : ℕ} {sd cd : StarkWire.Digest32Words} {kb cb pb : ByteArray},
  RecursionEntryPure.verifyMultiStarkProofWithFloor ef sd cd (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) =
      1 →
    kb.size < 2 ^ 64 →
      cb.size < 2 ^ 64 →
        Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure kb) = WireBridge.digest8OfWords sd ∧
          Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb) = WireBridge.digest8OfWords cd -/
#guard_msgs (whitespace := lax) in #check @WireBridge.recursionEntry_digests
/-- info: WireBridge.verifyRootBytesWithFloor_stmt_eq_entry : ∀ (ef : ℕ) (kb cb pb : StarkWire.ByteList),
  CompressWrapPure.verifyRootBytesWithFloor ef 0 0 0 0 0 0 0 0 (StarkWire.computeStatementDigest kb cb).w0
      (StarkWire.computeStatementDigest kb cb).w1 (StarkWire.computeStatementDigest kb cb).w2
      (StarkWire.computeStatementDigest kb cb).w3 (StarkWire.computeStatementDigest kb cb).w4
      (StarkWire.computeStatementDigest kb cb).w5 (StarkWire.computeStatementDigest kb cb).w6
      (StarkWire.computeStatementDigest kb cb).w7 kb cb pb =
    RecursionEntryPure.verifyMultiStarkProofWithFloor ef (StarkWire.packDigest (StarkWire.blake3HashBytes kb))
      (StarkWire.packDigest (StarkWire.blake3HashBytes cb)) kb cb pb -/
#guard_msgs (whitespace := lax) in #check @WireBridge.verifyRootBytesWithFloor_stmt_eq_entry
/-- info: @WireBridge.verifyBatchBytesPinned_of_aggrChild : ∀ {kind : ℕ} {ixvmVkDigest selfVkDigest : StarkWire.Digest32Words}
  {kb cb pb : ByteArray} {k : Cryptix.CertiFRI.P3.Wire.Key},
  RecursionEntryPure.aggrVerifyChildBytes kind ixvmVkDigest selfVkDigest (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) =
      1 →
    Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k →
      Ix.Cert.MultiStark.Pinned.keyOk k = true →
        Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
          WireBridge.keyRowWeightsMirrorOk k = true →
          (∀ (a : Cryptix.CertiFRI.P3.Wire.PinnedBatch),
              Cryptix.CertiFRI.P3.Wire.decodeBatchPinned pb = some a → WireBridge.preambleClaimsOk k a.batch.preamble = true) →
            (∀ kc ∈ k.circuits.toList,
                WireBridge.GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧ kc.maxConstraintDegree ≤ 33) →
              (∀ (a : Cryptix.CertiFRI.P3.Wire.PinnedBatch) (S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest),
                  Cryptix.CertiFRI.P3.Wire.decodeBatchPinned pb = some a →
                    k.toPinnedSystem = some S →
                      WireBridge.BatchChecks k (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val S
                        (StarkWire.readBatchProof 1 (WireBridge.ofBytes pb.data.toList)).val a) →
                Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true ∧
                  StarkWire.packDigest (StarkWire.blake3HashBytes (WireBridge.ofBytes kb.data.toList)) =
                    WireBridge.childVkDigest kind ixvmVkDigest selfVkDigest -/
#guard_msgs (whitespace := lax) in #check @WireBridge.verifyBatchBytesPinned_of_aggrChild
/-- info: @WireBridge.aggrVerifyChildBytes_of_verifyChildDigest : ∀ {kind : ℕ} {ap : AggregatePure.AllowedParams}
  {allowedDigest : StarkWire.Digest32Words} {w : AggregatePure.ChildProofWitness},
  (AggregatePure.verifyChildDigestWithFloor 1 kind ap allowedDigest w).ok = 1 →
    RecursionEntryPure.aggrVerifyChildBytes kind ap.ixvmVkDigest ap.selfVkDigest w.vkBytes w.claimsBytes w.proofBytes =
      1 -/
#guard_msgs (whitespace := lax) in #check @WireBridge.aggrVerifyChildBytes_of_verifyChildDigest
/-- info: def WireBridge.AggrMirrorRefines : Aiur.Modules.Prepared MultiStark.aggregateProgram →
  (List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode) →
    Cryptix.CertiFRI.P3.Wire.Key → Cryptix.CertiFRI.P3.Wire.Key → Prop :=
fun preparedA childrenOf kA kV =>
  ∀ (args : List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)) (value : Aiur.SourceValue Ix.Cert.MultiStark.Fp)
    (heap : Aiur.Heap Ix.Cert.MultiStark.Fp) (cs : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)),
    preparedA.ObsFn Ix.Cert.Aggr.ixAggrEntry args value heap cs →
      ∀ c ∈ childrenOf cs, Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV c → WireBridge.MirrorAccepts c.1 c.2.1 c.2.2 -/
#guard_msgs (whitespace := lax) in #print WireBridge.AggrMirrorRefines
/-- info: def WireBridge.AggrChildBytesRefines : Aiur.Modules.Prepared MultiStark.aggregateProgram →
  (List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode) →
    Cryptix.CertiFRI.P3.Wire.Key → Cryptix.CertiFRI.P3.Wire.Key → StarkWire.Digest32Words → StarkWire.Digest32Words → Prop :=
fun preparedA childrenOf kA kV ixvmDig selfDig =>
  ∀ (args : List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)) (value : Aiur.SourceValue Ix.Cert.MultiStark.Fp)
    (heap : Aiur.Heap Ix.Cert.MultiStark.Fp) (cs : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)),
    preparedA.ObsFn Ix.Cert.Aggr.ixAggrEntry args value heap cs →
      ∀ c ∈ childrenOf cs,
        Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV c →
          RecursionEntryPure.aggrVerifyChildBytes 0 ixvmDig selfDig (WireBridge.ofBytes c.1.data.toList)
              (WireBridge.ofBytes c.2.1.data.toList) (WireBridge.ofBytes c.2.2.data.toList) =
            1 -/
#guard_msgs (whitespace := lax) in #print WireBridge.AggrChildBytesRefines
/-- info: @WireBridge.aggrMirrorRefines_of_childBytes : ∀ {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
  {childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode}
  {kA kV : Cryptix.CertiFRI.P3.Wire.Key} {ixvmDig selfDig : StarkWire.Digest32Words},
  WireBridge.AggrChildBytesRefines preparedA childrenOf kA kV ixvmDig selfDig →
    WireBridge.AggrMirrorRefines preparedA childrenOf kA kV -/
#guard_msgs (whitespace := lax) in #check @WireBridge.aggrMirrorRefines_of_childBytes
/-- info: @WireBridge.ch_sample_field_eq_chSampleGl : ∀ {st : CompressWrapPure.ChallengerState}
  {ip op r : Aiur.SourceValue MultiStark.F} {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "Transcript::ch_sample_field" [ip, op] h r h' →
    WireBridge.StreamRel st h ip op →
      (CompressWrapPure.chSampleGl st).ok = 1 →
        h.Extends h' ∧
          ∃ k a i' o',
            k < 64 ∧
              (∀ (fuel : ℕ),
                  Cryptix.CertiFRI.P3.ChallengerState.sampleBaseWith
                      (Cryptix.CertiFRI.P3.blake3Transcript Cryptix.CertiFRI.P3.DomainSep.v6Batch) fuel (WireBridge.gadgetState st) =
                    if k < fuel then some (a, WireBridge.gadgetState (CompressWrapPure.chSampleGl st).state)
                    else none) ∧
                a.val.toNat = (CompressWrapPure.chSampleGl st).val ∧
                  r =
                      Aiur.Value.tuple
                        [IxVM.Refinement.Ingress.u64v (UInt64.ofNat (CompressWrapPure.chSampleGl st).val), i', o'] ∧
                    WireBridge.StreamRel (CompressWrapPure.chSampleGl st).state h' i' o' -/
#guard_msgs (whitespace := lax) in #check @WireBridge.ch_sample_field_eq_chSampleGl
/-- info: @WireBridge.ch_sample_ext_eq_chSampleExt : ∀ {st : CompressWrapPure.ChallengerState}
  {ip op r : Aiur.SourceValue MultiStark.F} {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "Transcript::ch_sample_ext" [ip, op] h r h' →
    WireBridge.StreamRel st h ip op →
      (CompressWrapPure.chSampleExt st).ok = 1 →
        h.Extends h' ∧
          ∃ e i' o',
            Cryptix.CertiFRI.P3.ChallengerState.sampleExt3? (Cryptix.CertiFRI.P3.blake3Transcript Cryptix.CertiFRI.P3.DomainSep.v6Batch)
                  (WireBridge.gadgetState st) =
                some (e, WireBridge.gadgetState (CompressWrapPure.chSampleExt st).state) ∧
              e.c0.val.toNat = (CompressWrapPure.chSampleExt st).val.c0 ∧
                e.c1.val.toNat = (CompressWrapPure.chSampleExt st).val.c1 ∧
                  e.c2.val.toNat = (CompressWrapPure.chSampleExt st).val.c2 ∧
                    r =
                        Aiur.Value.tuple
                          [IxVM.Refinement.Ingress.u64v (UInt64.ofNat (CompressWrapPure.chSampleExt st).val.c0),
                            IxVM.Refinement.Ingress.u64v (UInt64.ofNat (CompressWrapPure.chSampleExt st).val.c1),
                            IxVM.Refinement.Ingress.u64v (UInt64.ofNat (CompressWrapPure.chSampleExt st).val.c2), i',
                            o'] ∧
                      WireBridge.StreamRel (CompressWrapPure.chSampleExt st).state h' i' o' -/
#guard_msgs (whitespace := lax) in #check @WireBridge.ch_sample_ext_eq_chSampleExt
/-- info: @WireBridge.Deployed.recursion_read_u64_at_refines_readU64LE : ∀ {i : MultiStark.F} {r : Aiur.SourceValue MultiStark.F}
  {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Recursion.W "ProofDeserialize::read_u64_at" [Aiur.Value.field i]
      h r h' →
    h' = h ∧
      ∃ bs,
        bs.length = 8 ∧
          ∀ (rest : List UInt8),
            (StarkWire.readU64LE (WireBridge.ofBytes (bs ++ rest))).ok = 1 ∧
              (StarkWire.readU64LE (WireBridge.ofBytes (bs ++ rest))).rest = WireBridge.ofBytes rest ∧
                r =
                  Aiur.Value.tuple
                    [WireBridge.Deployed.u64V (StarkWire.readU64LE (WireBridge.ofBytes (bs ++ rest))).val,
                      Aiur.Value.field (i + ↑bs.length)] -/
#guard_msgs (whitespace := lax) in #check @WireBridge.Deployed.recursion_read_u64_at_refines_readU64LE
/-- info: WireBridge.pcsLayoutOk_ex : WireBridge.pcsLayoutOk WireBridge.exArgs
    (have __src := default;
    { logBlowup := 1, logFinalPolyLen := __src.logFinalPolyLen, maxLogArity := __src.maxLogArity,
      numQueries := __src.numQueries, commitPowBits := __src.commitPowBits, queryPowBits := __src.queryPowBits })
    WireBridge.exClaims =
  true -/
#guard_msgs (whitespace := lax) in #check @WireBridge.pcsLayoutOk_ex
/-- info: WireBridge.witnessBytesOk_ex : WireBridge.witnessBytesOk
    (WireBridge.shapeProof 0 StarkWire.CommitPhaseMultiStepList.nil
      (StarkWire.ExtGlList.cons StarkWire.extZero StarkWire.ExtGlList.nil)) =
  true -/
#guard_msgs (whitespace := lax) in #check @WireBridge.witnessBytesOk_ex
/-- info: WireBridge.pcsBufferOk_ex : ∀ (proof : WireBridge.PcsProof),
  proof.finalPoly = #[] → WireBridge.pcsBufferOk default default #[] proof = true -/
#guard_msgs (whitespace := lax) in #check @WireBridge.pcsBufferOk_ex
/-- info: WireBridge.inputLayoutOk_ex : WireBridge.inputLayoutOk WireBridge.exInputArgs
    (have __src := default;
    { logBlowup := 1, logFinalPolyLen := __src.logFinalPolyLen, maxLogArity := __src.maxLogArity,
      numQueries := __src.numQueries, commitPowBits := __src.commitPowBits, queryPowBits := __src.queryPowBits })
    WireBridge.exClaims WireBridge.exInputProof =
  true -/
#guard_msgs (whitespace := lax) in #check @WireBridge.inputLayoutOk_ex
/-- info: WireBridge.openedBytesOk_ex : WireBridge.openedBytesOk
    (WireBridge.shapeProof 0 StarkWire.CommitPhaseMultiStepList.nil
      (StarkWire.ExtGlList.cons StarkWire.extZero StarkWire.ExtGlList.nil)) =
  true -/
#guard_msgs (whitespace := lax) in #check @WireBridge.openedBytesOk_ex
/-- info: WireBridge.verifyQueryMulti_rows_ex : 0 + 1 = [1].length ∧
  Cryptix.CertiFRI.Fri.cumLogArity [1] 0 ≤ 1 ∧
    WireBridge.natListToList (StarkWire.NatList.cons 1 StarkWire.NatList.nil) = List.drop 0 [1] ∧
      WireBridge.LRel WireBridge.ExtRel
          (WireBridge.extGlListToList (StarkWire.ExtGlList.cons (WireBridge.extGlOf 0) StarkWire.ExtGlList.nil))
          (List.drop 0 #[0].toList) ∧
        WireBridge.LRel WireBridge.ExtListRel
            (WireBridge.extGlListListToList
              (StarkWire.ExtGlListList.cons (StarkWire.ExtGlList.cons (WireBridge.extGlOf 0) StarkWire.ExtGlList.nil)
                StarkWire.ExtGlListList.nil))
            (List.map (fun k => (fun x => #[0]) (0 + k)) (List.range 1)) ∧
          WireBridge.RollRel (1 - Cryptix.CertiFRI.Fri.cumLogArity [1] 0) (List.drop 0 [1]) CompressWrapPure.RollBucketList.nil
              (List.drop (0 + 1) #[0, 0].toList) ∧
            (CompressWrapPure.verifyQueryMulti
                    (WireBridge.extGlOf (Cryptix.CertiFRI.Fri.foldChainMulti 1 [1] #[0, 0] (fun x => #[0]) #[0] 0 0).1)
                    (StarkWire.ExtGlList.cons (WireBridge.extGlOf 0) StarkWire.ExtGlList.nil)
                    (StarkWire.ExtGlListList.cons
                      (StarkWire.ExtGlList.cons (WireBridge.extGlOf 0) StarkWire.ExtGlList.nil)
                      StarkWire.ExtGlListList.nil)
                    (StarkWire.NatList.cons 1 StarkWire.NatList.nil)
                    (WireBridge.bitsOfNat (1 - Cryptix.CertiFRI.Fri.cumLogArity [1] 0) (0 >>> Cryptix.CertiFRI.Fri.cumLogArity [1] 0))
                    (1 - Cryptix.CertiFRI.Fri.cumLogArity [1] 0) CompressWrapPure.RollBucketList.nil 0 1).ok =
                1 ∧
              (WireBridge.u64ListListToList
                    (CompressWrapPure.verifyQueryMulti
                        (WireBridge.extGlOf (Cryptix.CertiFRI.Fri.foldChainMulti 1 [1] #[0, 0] (fun x => #[0]) #[0] 0 0).1)
                        (StarkWire.ExtGlList.cons (WireBridge.extGlOf 0) StarkWire.ExtGlList.nil)
                        (StarkWire.ExtGlListList.cons
                          (StarkWire.ExtGlList.cons (WireBridge.extGlOf 0) StarkWire.ExtGlList.nil)
                          StarkWire.ExtGlListList.nil)
                        (StarkWire.NatList.cons 1 StarkWire.NatList.nil)
                        (WireBridge.bitsOfNat (1 - Cryptix.CertiFRI.Fri.cumLogArity [1] 0)
                          (0 >>> Cryptix.CertiFRI.Fri.cumLogArity [1] 0))
                        (1 - Cryptix.CertiFRI.Fri.cumLogArity [1] 0) CompressWrapPure.RollBucketList.nil 0 1).rows).length =
                1 -/
#guard_msgs (whitespace := lax) in #check @WireBridge.verifyQueryMulti_rows_ex
/-- info: @WireBridge.aggrChildBytesRefines_of_noVm : ∀ {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
  {kA kV : Cryptix.CertiFRI.P3.Wire.Key}
  {childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode}
  (ixvmDig selfDig : StarkWire.Digest32Words),
  (∀ (cs : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)),
      ∀ c ∈ childrenOf cs, ¬Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV c) →
    WireBridge.AggrChildBytesRefines preparedA childrenOf kA kV ixvmDig selfDig -/
#guard_msgs (whitespace := lax) in #check @WireBridge.aggrChildBytesRefines_of_noVm
/-- info: 'WireBridge.verifyBatchBytesPinned_of_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WireBridge.verifyBatchBytesPinned_of_mirror
/-- info: 'WireBridge.verifyBatchBytesPinned_of_recursionEntry_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WireBridge.verifyBatchBytesPinned_of_recursionEntry_mirror
/-- info: 'WireBridge.verifyBatchBytesPinned_of_aggrChild_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WireBridge.verifyBatchBytesPinned_of_aggrChild_mirror
/-- info: 'WireBridge.pcsInputAgree_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WireBridge.pcsInputAgree_of_checks
/-- info: 'WireBridge.pcsRun_of_rosAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WireBridge.pcsRun_of_rosAgree
/-- info: 'WireBridge.aggrMirrorRefines_of_childBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WireBridge.aggrMirrorRefines_of_childBytes
/-- info: 'WireBridge.ch_sample_field_eq_chSampleGl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WireBridge.ch_sample_field_eq_chSampleGl
/-- info: 'WireBridge.ch_sample_ext_eq_chSampleExt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WireBridge.ch_sample_ext_eq_chSampleExt
/-- info: 'WireBridge.Deployed.recursion_read_u64_at_refines_readU64LE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WireBridge.Deployed.recursion_read_u64_at_refines_readU64LE
/-- info: 'WireBridge.recursionEntry_digests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WireBridge.recursionEntry_digests

/-! ## Mirror to CertiFRI with runnable checks only -/

/-- info: @WireBridge.verifyBatchBytesPinned_of_mirrorRunnable : ∀ {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : ℕ}
  {kb cb pb : ByteArray} {k : Cryptix.CertiFRI.P3.Wire.Key},
  CompressWrapPure.verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) =
      1 →
    Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k →
      Ix.Cert.MultiStark.Pinned.keyOk k = true →
        Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
          WireBridge.keyRowWeightsMirrorOk k = true →
          WireBridge.MirrorRunnableFull kb pb k → Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true -/
#guard_msgs (whitespace := lax) in #check @WireBridge.verifyBatchBytesPinned_of_mirrorRunnable
/-- info: @WireBridge.verifyBatchBytesPinned_of_recursionEntry_mirrorRunnable : ∀ {sd cd : StarkWire.Digest32Words}
  {kb cb pb : ByteArray} {k : Cryptix.CertiFRI.P3.Wire.Key},
  RecursionEntryPure.verifyMultiStarkProofPure sd cd (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) =
      1 →
    Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k →
      Ix.Cert.MultiStark.Pinned.keyOk k = true →
        Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
          WireBridge.keyRowWeightsMirrorOk k = true →
          WireBridge.MirrorRunnableFull kb pb k →
            Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true ∧
              StarkWire.packDigest (StarkWire.blake3HashBytes (WireBridge.ofBytes kb.data.toList)) = sd ∧
                StarkWire.packDigest (StarkWire.blake3HashBytes (WireBridge.ofBytes cb.data.toList)) = cd -/
#guard_msgs (whitespace := lax) in #check @WireBridge.verifyBatchBytesPinned_of_recursionEntry_mirrorRunnable
/-- info: @WireBridge.verifyBatchBytesPinned_of_aggrChild_mirrorRunnable : ∀ {kind : ℕ}
  {ixvmVkDigest selfVkDigest : StarkWire.Digest32Words} {kb cb pb : ByteArray} {k : Cryptix.CertiFRI.P3.Wire.Key},
  RecursionEntryPure.aggrVerifyChildBytes kind ixvmVkDigest selfVkDigest (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) =
      1 →
    Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k →
      Ix.Cert.MultiStark.Pinned.keyOk k = true →
        Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
          WireBridge.keyRowWeightsMirrorOk k = true →
          WireBridge.MirrorRunnableFull kb pb k →
            Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true ∧
              StarkWire.packDigest (StarkWire.blake3HashBytes (WireBridge.ofBytes kb.data.toList)) =
                WireBridge.childVkDigest kind ixvmVkDigest selfVkDigest -/
#guard_msgs (whitespace := lax) in #check @WireBridge.verifyBatchBytesPinned_of_aggrChild_mirrorRunnable
/-- info: def WireBridge.MirrorRunnableFull : ByteArray → ByteArray → Cryptix.CertiFRI.P3.Wire.Key → Prop :=
fun kb pb k =>
  ∀ (a : Cryptix.CertiFRI.P3.Wire.PinnedBatch) (S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest),
    Cryptix.CertiFRI.P3.Wire.decodeBatchPinned pb = some a →
      k.toPinnedSystem = some S →
        WireBridge.MirrorRunnableFullAt k (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val S
          (StarkWire.readBatchProof 1 (WireBridge.ofBytes pb.data.toList)).val a -/
#guard_msgs (whitespace := lax) in #print WireBridge.MirrorRunnableFull
/-- info: structure WireBridge.MirrorRunnableFullAt (k : Cryptix.CertiFRI.P3.Wire.Key) (m : StarkWire.SysKey)
  (S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest) (mb : StarkWire.BatchProof)
  (a : Cryptix.CertiFRI.P3.Wire.PinnedBatch) : Prop
number of parameters: 5
fields:
  WireBridge.MirrorRunnableFullAt.base : WireBridge.MirrorRunnableAt k m S mb a
  WireBridge.MirrorRunnableFullAt.inputs : ∀ (i : ℕ) (p : StarkWire.ShardProof) (P : Cryptix.CertiFRI.P3.Wire.ShardProof),
      (WireBridge.shardProofListToList mb.proofs)[i]? = some p →
        a.batch.proofs[i]? = some P → WireBridge.MirrorInputShard k m S mb a i p P
constructor:
  WireBridge.MirrorRunnableFullAt.mk {k : Cryptix.CertiFRI.P3.Wire.Key} {m : StarkWire.SysKey}
    {S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {mb : StarkWire.BatchProof}
    {a : Cryptix.CertiFRI.P3.Wire.PinnedBatch} (base : WireBridge.MirrorRunnableAt k m S mb a)
    (inputs :
      ∀ (i : ℕ) (p : StarkWire.ShardProof) (P : Cryptix.CertiFRI.P3.Wire.ShardProof),
        (WireBridge.shardProofListToList mb.proofs)[i]? = some p →
          a.batch.proofs[i]? = some P → WireBridge.MirrorInputShard k m S mb a i p P) :
    WireBridge.MirrorRunnableFullAt k m S mb a -/
#guard_msgs (whitespace := lax) in #print WireBridge.MirrorRunnableFullAt
/-- info: structure WireBridge.MirrorInputShard (k : Cryptix.CertiFRI.P3.Wire.Key) (m : StarkWire.SysKey)
  (S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest) (mb : StarkWire.BatchProof)
  (a : Cryptix.CertiFRI.P3.Wire.PinnedBatch) (i : ℕ) (p : StarkWire.ShardProof) (P : Cryptix.CertiFRI.P3.Wire.ShardProof) : Prop
number of parameters: 8
fields:
  WireBridge.MirrorInputShard.inputLayout : WireBridge.inputLayoutOk (WireBridge.mirrorShardArgs m mb i p) S.fri
        (WireBridge.shardClaims k S a i P) P.openingProof =
      true
  WireBridge.MirrorInputShard.openedBytes : WireBridge.openedBytesOk p.openingProof = true
constructor:
  WireBridge.MirrorInputShard.mk {k : Cryptix.CertiFRI.P3.Wire.Key} {m : StarkWire.SysKey}
    {S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {mb : StarkWire.BatchProof}
    {a : Cryptix.CertiFRI.P3.Wire.PinnedBatch} {i : ℕ} {p : StarkWire.ShardProof} {P : Cryptix.CertiFRI.P3.Wire.ShardProof}
    (inputLayout :
      WireBridge.inputLayoutOk (WireBridge.mirrorShardArgs m mb i p) S.fri (WireBridge.shardClaims k S a i P)
          P.openingProof =
        true)
    (openedBytes : WireBridge.openedBytesOk p.openingProof = true) : WireBridge.MirrorInputShard k m S mb a i p P -/
#guard_msgs (whitespace := lax) in #print WireBridge.MirrorInputShard
/-- info: structure WireBridge.RunnableChecks (k : Cryptix.CertiFRI.P3.Wire.Key) (m : StarkWire.SysKey)
  (S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest) (mb : StarkWire.BatchProof)
  (a : Cryptix.CertiFRI.P3.Wire.PinnedBatch) : Prop
number of parameters: 5
fields:
  WireBridge.RunnableChecks.claimsCov : WireBridge.preambleClaimsOk k a.batch.preamble = true
  WireBridge.RunnableChecks.firstSize : (Cryptix.CertiFRI.P3.challenger3V6Batch.observeAll (Cryptix.CertiFRI.P3.v6BatchInit k)
            (Cryptix.CertiFRI.Stark.batchFirstMessage S a.batch.preamble)).input.size ≤
      1024 * 2 ^ 64
  WireBridge.RunnableChecks.pinnedSize : (Cryptix.CertiFRI.P3.challenger3V6Batch.observeAll
            (WireBridge.zOf (Cryptix.CertiFRI.P3.v6BatchInit k) S a).2 (Cryptix.CertiFRI.Stark.pinnedMessage a.pinned)).input.size ≤
      1024 * 2 ^ 64
  WireBridge.RunnableChecks.shards : ∀ (i : ℕ) (p : StarkWire.ShardProof) (P : Cryptix.CertiFRI.P3.Wire.ShardProof),
      (WireBridge.shardProofListToList mb.proofs)[i]? = some p →
        a.batch.proofs[i]? = some P → WireBridge.RunnableShard k m S a i p P
constructor:
  WireBridge.RunnableChecks.mk {k : Cryptix.CertiFRI.P3.Wire.Key} {m : StarkWire.SysKey}
    {S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {mb : StarkWire.BatchProof}
    {a : Cryptix.CertiFRI.P3.Wire.PinnedBatch} (claimsCov : WireBridge.preambleClaimsOk k a.batch.preamble = true)
    (firstSize :
      (Cryptix.CertiFRI.P3.challenger3V6Batch.observeAll (Cryptix.CertiFRI.P3.v6BatchInit k)
              (Cryptix.CertiFRI.Stark.batchFirstMessage S a.batch.preamble)).input.size ≤
        1024 * 2 ^ 64)
    (pinnedSize :
      (Cryptix.CertiFRI.P3.challenger3V6Batch.observeAll (WireBridge.zOf (Cryptix.CertiFRI.P3.v6BatchInit k) S a).2
              (Cryptix.CertiFRI.Stark.pinnedMessage a.pinned)).input.size ≤
        1024 * 2 ^ 64)
    (shards :
      ∀ (i : ℕ) (p : StarkWire.ShardProof) (P : Cryptix.CertiFRI.P3.Wire.ShardProof),
        (WireBridge.shardProofListToList mb.proofs)[i]? = some p →
          a.batch.proofs[i]? = some P → WireBridge.RunnableShard k m S a i p P) :
    WireBridge.RunnableChecks k m S mb a -/
#guard_msgs (whitespace := lax) in #print WireBridge.RunnableChecks
/-- info: structure WireBridge.RunnableShard (k : Cryptix.CertiFRI.P3.Wire.Key) (m : StarkWire.SysKey)
  (S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest) (a : Cryptix.CertiFRI.P3.Wire.PinnedBatch) (i : ℕ)
  (p : StarkWire.ShardProof) (P : Cryptix.CertiFRI.P3.Wire.ShardProof) : Prop
number of parameters: 7
fields:
  WireBridge.RunnableShard.bufSize : (Cryptix.CertiFRI.P3.challenger3V6Batch.observeAll (WireBridge.shardState k S a i)
            (Cryptix.CertiFRI.Stark.secondMessage P)).input.size ≤
      1024 * 2 ^ 64
  WireBridge.RunnableShard.shape : Cryptix.CertiFRI.Stark.shapeOk S P = true
  WireBridge.RunnableShard.zeta : Cryptix.CertiFRI.Stark.zetaOk P
        (Cryptix.CertiFRI.Stark.mainChallenges Cryptix.CertiFRI.P3.challenger3V6Batch (WireBridge.shardState k S a i) P).zeta =
      true
  WireBridge.RunnableShard.pinPoint : Cryptix.CertiFRI.Stark.pinningPointOk S.fri.logBlowup P
        (WireBridge.zOf (Cryptix.CertiFRI.P3.v6BatchInit k) S a).1 =
      true
  WireBridge.RunnableShard.tensorCap : Cryptix.CertiFRI.Stark.tensorCapOk S.fri
        (Cryptix.CertiFRI.Fri.claimShape (WireBridge.shardClaims k S a i P)) =
      true
  WireBridge.RunnableShard.layout : WireBridge.proofLayoutOk
        (Cryptix.CertiFRI.Fri.claimShape (WireBridge.shardClaims k S a i P)) P.openingProof =
      true
  WireBridge.RunnableShard.mirrorShape : WireBridge.shardMirrorShapeOk m p = true
constructor:
  WireBridge.RunnableShard.mk {k : Cryptix.CertiFRI.P3.Wire.Key} {m : StarkWire.SysKey}
    {S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {a : Cryptix.CertiFRI.P3.Wire.PinnedBatch} {i : ℕ}
    {p : StarkWire.ShardProof} {P : Cryptix.CertiFRI.P3.Wire.ShardProof}
    (bufSize :
      (Cryptix.CertiFRI.P3.challenger3V6Batch.observeAll (WireBridge.shardState k S a i)
              (Cryptix.CertiFRI.Stark.secondMessage P)).input.size ≤
        1024 * 2 ^ 64)
    (shape : Cryptix.CertiFRI.Stark.shapeOk S P = true)
    (zeta :
      Cryptix.CertiFRI.Stark.zetaOk P
          (Cryptix.CertiFRI.Stark.mainChallenges Cryptix.CertiFRI.P3.challenger3V6Batch (WireBridge.shardState k S a i) P).zeta =
        true)
    (pinPoint :
      Cryptix.CertiFRI.Stark.pinningPointOk S.fri.logBlowup P (WireBridge.zOf (Cryptix.CertiFRI.P3.v6BatchInit k) S a).1 = true)
    (tensorCap : Cryptix.CertiFRI.Stark.tensorCapOk S.fri (Cryptix.CertiFRI.Fri.claimShape (WireBridge.shardClaims k S a i P)) = true)
    (layout :
      WireBridge.proofLayoutOk (Cryptix.CertiFRI.Fri.claimShape (WireBridge.shardClaims k S a i P)) P.openingProof = true)
    (mirrorShape : WireBridge.shardMirrorShapeOk m p = true) : WireBridge.RunnableShard k m S a i p P -/
#guard_msgs (whitespace := lax) in #print WireBridge.RunnableShard
/-- info: @WireBridge.mirrorRosAgree_of_pinned : ∀ {a : WireBridge.PcsArgs} {params : Cryptix.CertiFRI.FriParams}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {P : Cryptix.CertiFRI.P3.Wire.ShardProof}
  {ζ z0 : Cryptix.CertiFRI.P3.GoldilocksExt3} {pins : Array (Array Cryptix.CertiFRI.P3.GoldilocksExt3)},
  a.Accepts →
    a.pinning = 1 →
      params.logBlowup = a.logBlowup →
        params.logFinalPolyLen = 0 →
          params.numQueries = a.numQueries →
            Cryptix.CertiFRI.Fri.logMaxHeight params.logBlowup
                  (Cryptix.CertiFRI.Fri.claimShape (Cryptix.CertiFRI.Stark.openingClaimsPinned sys P ζ z0 pins)) =
                a.logGmax →
              WireBridge.ShapeDegrees a.logDegrees
                  (Cryptix.CertiFRI.Fri.claimShape (Cryptix.CertiFRI.Stark.openingClaimsPinned sys P ζ z0 pins)) →
                WireBridge.pcsLayoutOk a params (Cryptix.CertiFRI.Stark.openingClaimsPinned sys P ζ z0 pins) = true →
                  WireBridge.ExtRel a.zeta ζ →
                    WireBridge.ExtRel a.z0 z0 →
                      Cryptix.CertiFRI.Stark.shapeOk sys P = true →
                        sys.FixedOk →
                          Cryptix.CertiFRI.Stark.shardPinsOk sys P.active pins = true →
                            WireBridge.natListToList a.logDegrees = P.logDegrees.toList →
                              WireBridge.RoundRel a.stage2 P.stage2Opened →
                                WireBridge.RoundRel a.qOpened P.quotientOpened →
                                  WireBridge.FriRel a.opening P.openingProof →
                                    WireBridge.Stage1ClaimsRel a.stage1 sys P pins →
                                      WireBridge.FixedClaimsRel a.logDegrees a.prepIndices ζ z0
                                          (List.drop 3 (Cryptix.CertiFRI.Stark.openingClaimsPinned sys P ζ z0 pins).toList)
                                          a.prepOpt →
                                        WireBridge.MirrorRosAgree a params
                                          (Cryptix.CertiFRI.Stark.openingClaimsPinned sys P ζ z0 pins) P.openingProof -/
#guard_msgs (whitespace := lax) in #check @WireBridge.mirrorRosAgree_of_pinned
/-- info: @WireBridge.stage1ClaimsRel_of_pinned : ∀ {m : StarkWire.SysKey} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  WireBridge.SysKeyRel m k →
    k.check = true →
      k.toPinnedSystem = some sys →
        ∀ {p : StarkWire.ShardProof} {P : Cryptix.CertiFRI.P3.Wire.ShardProof},
          WireBridge.ShardRel p P →
            Cryptix.CertiFRI.Stark.shapeOk sys P = true →
              (CompressWrapPure.selectActiveCircuits m.circuits p.active).ok = 1 →
                (CompressWrapPure.selectActivePrep m.prepIndices p.active).ok = 1 →
                  ∀ {pinsM : StarkWire.ExtGlListList} {pins : Array (Array Cryptix.CertiFRI.P3.GoldilocksExt3)},
                    WireBridge.ExtListListRel pinsM pins →
                      Cryptix.CertiFRI.Stark.shardPinsOk sys P.active pins = true →
                        ∀ {z0 : StarkWire.ExtGl} {lb : ℕ},
                          (CompressWrapPure.pinnedOpenings 1 z0 p.logDegrees lb
                                  (CompressWrapPure.selectActiveCircuits m.circuits p.active).circuits
                                  (CompressWrapPure.selectActivePrep m.prepIndices p.active).prepIndices pinsM
                                  p.stage1Opened p.preprocessedOpened).ok =
                              1 →
                            WireBridge.Stage1ClaimsRel
                              (CompressWrapPure.pinnedOpenings 1 z0 p.logDegrees lb
                                  (CompressWrapPure.selectActiveCircuits m.circuits p.active).circuits
                                  (CompressWrapPure.selectActivePrep m.prepIndices p.active).prepIndices pinsM
                                  p.stage1Opened p.preprocessedOpened).stage1
                              sys P pins -/
#guard_msgs (whitespace := lax) in #check @WireBridge.stage1ClaimsRel_of_pinned
/-- info: @WireBridge.fixedClaimsRel_of_pinned : ∀ {m : StarkWire.SysKey} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  WireBridge.SysKeyRel m k →
    k.check = true →
      k.toPinnedSystem = some sys →
        CompressWrapSpec.OptIdxRanked 0 m.prepIndices →
          ∀ {p : StarkWire.ShardProof} {P : Cryptix.CertiFRI.P3.Wire.ShardProof},
            WireBridge.ShardRel p P →
              Cryptix.CertiFRI.Stark.shapeOk sys P = true →
                WireBridge.FixedActive sys P.active →
                  (CompressWrapPure.selectActiveCircuits m.circuits p.active).ok = 1 →
                    (CompressWrapPure.selectActivePrep m.prepIndices p.active).ok = 1 →
                      (m.prepCommit = StarkWire.OptCommit.noCommit ∧
                            p.preprocessedOpened = StarkWire.PreprocessedOpt.noPreprocessed ∨
                          ∃ c r,
                            m.prepCommit = StarkWire.OptCommit.someCommit c ∧
                              p.preprocessedOpened = StarkWire.PreprocessedOpt.somePreprocessed r) →
                        ∀ {pinsM : StarkWire.ExtGlListList} {pins : Array (Array Cryptix.CertiFRI.P3.GoldilocksExt3)},
                          WireBridge.ExtListListRel pinsM pins →
                            Cryptix.CertiFRI.Stark.shardPinsOk sys P.active pins = true →
                              ∀ {z0m : StarkWire.ExtGl} {lb : ℕ},
                                (CompressWrapPure.pinnedOpenings 1 z0m p.logDegrees lb
                                        (CompressWrapPure.selectActiveCircuits m.circuits p.active).circuits
                                        (CompressWrapPure.selectActivePrep m.prepIndices p.active).prepIndices pinsM
                                        p.stage1Opened p.preprocessedOpened).ok =
                                    1 →
                                  ∀ (ζ z0 : Cryptix.CertiFRI.P3.GoldilocksExt3),
                                    WireBridge.FixedClaimsRel p.logDegrees
                                      (CompressWrapPure.selectActivePrep m.prepIndices p.active).prepIndices ζ z0
                                      (List.drop 3 (Cryptix.CertiFRI.Stark.openingClaimsPinned sys P ζ z0 pins).toList)
                                      (CompressWrapPure.pinnedOpenings 1 z0m p.logDegrees lb
                                          (CompressWrapPure.selectActiveCircuits m.circuits p.active).circuits
                                          (CompressWrapPure.selectActivePrep m.prepIndices p.active).prepIndices pinsM
                                          p.stage1Opened p.preprocessedOpened).prepOpt -/
#guard_msgs (whitespace := lax) in #check @WireBridge.fixedClaimsRel_of_pinned
/-- info: WireBridge.pinnedOpenings_some_ex : (CompressWrapPure.pinnedOpenings 1 StarkWire.extOne StarkWire.NatList.nil 1
      StarkWire.SysCircuitList.nil StarkWire.OptIdxList.nil StarkWire.ExtGlListList.nil StarkWire.OpenedRound.nil
      (StarkWire.PreprocessedOpt.somePreprocessed StarkWire.OpenedRound.nil)).ok =
  1 -/
#guard_msgs (whitespace := lax) in #check @WireBridge.pinnedOpenings_some_ex
/-- info: 'WireBridge.verifyBatchBytesPinned_of_mirrorRunnable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WireBridge.verifyBatchBytesPinned_of_mirrorRunnable
/-- info: 'WireBridge.verifyBatchBytesPinned_of_recursionEntry_mirrorRunnable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WireBridge.verifyBatchBytesPinned_of_recursionEntry_mirrorRunnable
/-- info: 'WireBridge.verifyBatchBytesPinned_of_aggrChild_mirrorRunnable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WireBridge.verifyBatchBytesPinned_of_aggrChild_mirrorRunnable

/-! ## The natively verified aggregation root down to the IxVM consumer statements (`WireBridge.NativeRootConsumer`) -/

/-- info: def WireBridge.NativeRootConsumer.childAcceptedInCircuit : StarkWire.Digest32Words →
  StarkWire.Digest32Words → Ix.Cert.Aggr.Recursion.ByteNode → Prop :=
fun dV dA n =>
  ∃ kind,
    RecursionEntryPure.aggrVerifyChildBytes kind dV dA (WireBridge.ofBytes n.1.data.toList)
        (WireBridge.ofBytes n.2.1.data.toList) (WireBridge.ofBytes n.2.2.data.toList) =
      1 -/
#guard_msgs (whitespace := lax) in #print WireBridge.NativeRootConsumer.childAcceptedInCircuit
/-- info: @WireBridge.NativeRootConsumer.vmChildStatement_of_pinned : ∀ {kA kV : Cryptix.CertiFRI.P3.Wire.Key}
  {sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {idx : ℕ},
  kV.toPinnedSystem = some sysV →
    kV.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sysV TV] →
      (∀ (e : Cryptix.CertiFRI.P3.Digest),
          Cryptix.CertiFRI.P3.Wire.decodeKey (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kV e)) =
            some (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kV e)) →
        sysV.FixedOk →
          Ix.Cert.MultiStark.Pinned.keyOk kV = true →
            ∀ {c : Ix.Cert.Aggr.Recursion.ByteNode},
              (∀ (k : Cryptix.CertiFRI.P3.Wire.Key),
                  Cryptix.CertiFRI.P3.Wire.decodeKey c.1 = some k →
                    Ix.Cert.MultiStark.Pinned.keyOk k = true →
                      Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned c.1 c.2.1 c.2.2 = true) →
                Ix.Cert.Aggr.RecursionPcdIx.VmChildHolds kA kV sysV TV c →
                  Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx c -/
#guard_msgs (whitespace := lax) in #check @WireBridge.NativeRootConsumer.vmChildStatement_of_pinned
/-- info: 'WireBridge.NativeRootConsumer.vmChildStatement_of_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WireBridge.NativeRootConsumer.vmChildStatement_of_pinned
/-- info: @WireBridge.NativeRootConsumer.vmChildStatement_of_runnable : ∀ {kA kV : Cryptix.CertiFRI.P3.Wire.Key}
  {sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {idx : ℕ},
  kV.toPinnedSystem = some sysV →
    kV.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sysV TV] →
      (∀ (e : Cryptix.CertiFRI.P3.Digest),
          Cryptix.CertiFRI.P3.Wire.decodeKey (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kV e)) =
            some (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kV e)) →
        sysV.FixedOk →
          Ix.Cert.MultiStark.Pinned.keyOk kV = true →
            Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom kV = false →
              WireBridge.keyRowWeightsMirrorOk kV = true →
              ∀ {dV dA : StarkWire.Digest32Words} {c : Ix.Cert.Aggr.Recursion.ByteNode},
                (∀ (k : Cryptix.CertiFRI.P3.Wire.Key),
                    Cryptix.CertiFRI.P3.Wire.decodeKey c.1 = some k → WireBridge.MirrorRunnableFull c.1 c.2.2 k) →
                  WireBridge.NativeRootConsumer.childAcceptedInCircuit dV dA c →
                    Ix.Cert.Aggr.RecursionPcdIx.VmChildHolds kA kV sysV TV c →
                      Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx c -/
#guard_msgs (whitespace := lax) in #check @WireBridge.NativeRootConsumer.vmChildStatement_of_runnable
/-- info: 'WireBridge.NativeRootConsumer.vmChildStatement_of_runnable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WireBridge.NativeRootConsumer.vmChildStatement_of_runnable
/-- info: @WireBridge.NativeRootConsumer.vmChildStatement_of_strict : ∀ {kA kV : Cryptix.CertiFRI.P3.Wire.Key}
  {sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {idx : ℕ},
  kV.toPinnedSystem = some sysV →
    kV.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sysV TV] →
      (∀ (e : Cryptix.CertiFRI.P3.Digest),
          Cryptix.CertiFRI.P3.Wire.decodeKey (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kV e)) =
            some (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kV e)) →
        sysV.FixedOk →
          Ix.Cert.MultiStark.Pinned.keyOk kV = true →
            Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom kV = false →
              WireBridge.keyRowWeightsMirrorOk kV = true →
              ∀ {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : ℕ} {c : Ix.Cert.Aggr.Recursion.ByteNode},
                WireBridge.verifyRootBytesStrict r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 c.1 c.2.1 c.2.2 = true →
                  Ix.Cert.Aggr.RecursionPcdIx.VmChildHolds kA kV sysV TV c →
                    Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx c -/
#guard_msgs (whitespace := lax) in #check @WireBridge.NativeRootConsumer.vmChildStatement_of_strict
/-- info: 'WireBridge.NativeRootConsumer.vmChildStatement_of_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WireBridge.NativeRootConsumer.vmChildStatement_of_strict
/-- info: @WireBridge.NativeRootConsumer.ix_aggregation_consumer_sound_pcd_tight : ∀ {vkA vkV : ByteArray}
  {kA kV : Cryptix.CertiFRI.P3.Wire.Key} {TA : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
  {sysA sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {groups : List (String × List String)}
  {id : String → Except String ℕ} {cert : IxVM_A.CompiledCert id} {ex : Aiur.Execution.Export IxVM_A.F},
  Cryptix.CertiFRI.P3.Wire.decodeKey vkA = some kA →
    (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkA TA false true =
        true →
      kA.toPinnedSystem = some sysA →
        Cryptix.CertiFRI.P3.Wire.decodeKey vkV = some kV →
          Ix.Cert.MultiStark.FormalKey.buildExported groups = Except.ok ⟨id, cert⟩ →
            IxVM_A.source.exportExecution [IxVM_A.entry] = Except.ok ex →
              Ix.Cert.MultiStark.FormalKey.formalKeyOfCert cert ex = Except.ok kV →
                kV.toPinnedSystem = some sysV →
                  Ix.Cert.IxVMBridge.rootChecksB cert
                        (Ix.Cert.MultiStark.FormalKey.callableIndexOf
                          (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
                        Ix.Cert.MultiStark.FormalKey.entryIndex =
                      true →
                    ∀ {TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
                      TV =
                          Ix.Cert.MultiStark.FixedTables.fixedTrace sysV
                            (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val
                                (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)).fixedTables →
                        (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary
                              vkV TV false true =
                            true →
                          Ix.Cert.MultiStark.Pinned.keyOk kV = true →
                            Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom kV = false →
                              WireBridge.keyRowWeightsMirrorOk kV = true →
                                ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                  ((∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                                        Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? =
                                            true →
                                          (Ix.Cert.MultiStark.Pinned.aiurProfile kA).verifyBytesPinnedOf
                                              Cryptix.CertiFRI.P3.Encoding.keyedDigest (Cryptix.CertiFRI.P3.Wire.encodeKey kA)
                                              claimsBytes (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes)
                                              proofBytes =
                                            true) ∧
                                      ∃ vA,
                                        ∃ (hvA :
                                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf
                                              (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA
                                              (sysA.withFixedCommit default) TA)
                                            (Ix.Cert.Aggr.RecursionPinned.nodeQueries
                                              (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (sysA.withFixedCommit default)
                                              TA)
                                            vA),
                                          ∃ vV,
                                            ∃ (hvV :
                                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf
                                                  (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV
                                                  (sysV.withFixedCommit default) TV)
                                                (Ix.Cert.Aggr.RecursionPinned.nodeQueries
                                                  (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                  (sysV.withFixedCommit default) TV)
                                                vV),
                                              ∀
                                                (children :
                                                  Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
                                                    Ix.Cert.Aggr.Recursion.ByteNode →
                                                      List Ix.Cert.Aggr.Recursion.ByteNode)
                                                (calls :
                                                  Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
                                                    Ix.Cert.Aggr.Recursion.ByteNode →
                                                      Ix.Cert.Aggr.Recursion.ByteNode →
                                                        Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns),
                                                have R :=
                                                  Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem
                                                    (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                    (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                                                    Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls;
                                                ∀
                                                  (Class :
                                                    Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns
                                                      (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest)
                                                      Ix.Cert.Aggr.Recursion.ByteNode)
                                                  (κ : ℕ → ℝ),
                                                  Ix.Cert.Aggr.Recursion.ChildSoundAfter
                                                      (Ix.Cert.Aggr.RecursionPinned.twoKeySetup
                                                        (sysA.withFixedCommit default) TA (sysV.withFixedCommit default)
                                                        TV)
                                                      R Class
                                                      (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV
                                                        Ix.Cert.MultiStark.FormalKey.entryIndex)
                                                      κ →
                                                    ∀ (A : Type)
                                                      (adv :
                                                        Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest →
                                                          Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                      (Q : ℕ),
                                                      (∀ (k : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest),
                                                          (adv k).QueryBound Q) →
                                                        ∀
                                                          (root :
                                                            (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A →
                                                              Ix.Cert.Aggr.Recursion.ByteNode),
                                                          Class A adv root →
                                                            ∀ (W : Bool → ℕ),
                                                              Ix.Cert.Aggr.Recursion.LoadBounded
                                                                  (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad
                                                                    (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                                    (Ix.Cert.MultiStark.Pinned.aiurProfile kV))
                                                                  W A adv root →
                                                                have NS :=
                                                                  Cryptix.CertiFRI.Exec.Stark.fixedRootQueries
                                                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                                      (sysA.withFixedCommit default) TA +
                                                                    Cryptix.CertiFRI.Exec.Stark.fixedRootQueries
                                                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                                      (sysV.withFixedCommit default) TV;
                                                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                                    (fun r l =>
                                                                      r.2 = true ∧
                                                                        Ix.Cert.Aggr.RecursionConsumer.ConsumerFails kA
                                                                          kV Ix.Cert.MultiStark.FormalKey.entryIndex
                                                                          R.children (root r.1) 1 l)
                                                                    (Ix.Cert.Aggr.Recursion.experiment R.verifier
                                                                      (Ix.Cert.Aggr.Recursion.afterSetup
                                                                        (Ix.Cert.Aggr.RecursionPinned.twoKeySetup
                                                                          (sysA.withFixedCommit default) TA
                                                                          (sysV.withFixedCommit default) TV)
                                                                        adv)
                                                                      root)
                                                                    [] ≤
                                                                  ∑ i,
                                                                      Ix.Cert.Aggr.RecursionPinnedTight.twoKeyTightErr
                                                                        (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                                        (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                                        (sysA.withFixedCommit default)
                                                                        (sysV.withFixedCommit default) TA TV NS
                                                                        R.verifier.queries Q W i +
                                                                    κ Q) ∧
                                    ∀ (dV dA : StarkWire.Digest32Words) (c : Ix.Cert.Aggr.Recursion.ByteNode),
                                      (∀ (k : Cryptix.CertiFRI.P3.Wire.Key),
                                          Cryptix.CertiFRI.P3.Wire.decodeKey c.1 = some k →
                                            WireBridge.MirrorRunnableFull c.1 c.2.2 k) →
                                        WireBridge.NativeRootConsumer.childAcceptedInCircuit dV dA c →
                                          Ix.Cert.Aggr.RecursionPcdIx.VmChildHolds kA kV sysV TV c →
                                            Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV
                                              Ix.Cert.MultiStark.FormalKey.entryIndex c -/
#guard_msgs (whitespace := lax) in #check @WireBridge.NativeRootConsumer.ix_aggregation_consumer_sound_pcd_tight
/-- info: 'WireBridge.NativeRootConsumer.ix_aggregation_consumer_sound_pcd_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WireBridge.NativeRootConsumer.ix_aggregation_consumer_sound_pcd_tight
