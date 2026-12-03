import IxCCAiur.Compression.WireBridge.Runnable
import IxCCAiur.Compression.WireBridge.PcsRunBatch
import IxCCAiur.Compression.WireBridge.AggrChildEntry

/-! # From the mirror accepts to `verifyBatchBytesPinned` (`WireBridge.MirrorToPinned`)

`verifyBatchBytesPinned_of_mirror` takes, beyond the mirror's acceptance and the decoded key
passing `Pinned.keyOk`, only two kinds of hypotheses on the decoded objects:

* `MirrorRunnable`: runnable checks, each a `Bool` equation or a size bound. These are those of
  `RunnableChecks` and, for every shard, `pcsLayoutOk`, `witnessBytesOk` and `pcsBufferOk` at the
  mirror's PCS arguments of the shard (`mirrorShardArgs`) and CertiFRI's pinned opening claims.
* `MirrorPcsAgree`: for every shard, the three residual props `PcsInputAgree`, `PcsQueriesAgree`
  and `PcsCommitsAgree` at the same arguments.

Every other conjunct of `BatchChecksM` is derived: the residual sum (`residual_of_root`),
`PrepAligned` (`prepAligned_of_root`), `claimsShapeOk` (`claimsShapeOk_of_layout` with
`pins_fixedActive_of_root`) and the key's circuit shapes (`keyCircuits_of_keyOk`). The challenger
of every shard is related to the mirror's by the mirror's acceptance, and `PcsRun` follows from
`pcsRun_of_agree` (through `verifyBatchBytesPinned_of_mirrorChecks`).

`verifyBatchBytesPinned_of_recursionEntry_mirror` and `verifyBatchBytesPinned_of_aggrChild_mirror`
are the same statement for the recursion entry's mirror and for the aggregator's child check.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec RecursionEntryPure
open CertiFri CertiFri.Fri CertiFri.Stark CertiFri.P3 CertiFri.P3.Wire

/-- The mirror's PCS arguments of shard `i` (proof `p`) of the batch `mb` under the key `m`:
`shardPcsArgs` at the challenger input and the point `z₀` of the mirror's batch challenges and at
the shard's claimed values. -/
abbrev mirrorShardArgs (m : SysKey) (mb : StarkWire.BatchProof) (i : Nat)
    (p : StarkWire.ShardProof) : PcsArgs :=
  shardPcsArgs m p (batchChallenges m mb.headers mb.messages mb.pinned).input i
    (batchChallenges m mb.headers mb.messages mb.pinned).z0 (nextPins (restPinsN mb.pinned i))

/-- The runnable PCS checks of one shard: `pcsLayoutOk` on the mirror's PCS arguments and
CertiFRI's pinned opening claims, `witnessBytesOk` on the mirror's opening proof, and
`pcsBufferOk` at CertiFRI's state after the shard's main challenges. -/
structure MirrorPcsShard (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) (i : Nat) (p : StarkWire.ShardProof)
    (P : Wire.ShardProof) : Prop where
  layout : pcsLayoutOk (mirrorShardArgs m mb i p) S.fri (shardClaims k S a i P) = true
  witnessBytes : witnessBytesOk p.openingProof = true
  pcsBuffer : pcsBufferOk (mainChallenges challenger3V6Batch (shardState k S a i) P).state S.fri
    (shardClaims k S a i P) P.openingProof = true

/-- **The runnable checks on the decoded objects**: `RunnableChecks`, and `MirrorPcsShard` for
every shard. -/
structure MirrorRunnableAt (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop where
  checks : RunnableChecks k m S mb a
  pcs : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    MirrorPcsShard k m S mb a i p P

/-- The three residual PCS props of one shard at the mirror's PCS arguments and CertiFRI's pinned
opening claims. -/
structure MirrorPcsShardAgree (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) (i : Nat) (p : StarkWire.ShardProof)
    (P : Wire.ShardProof) : Prop where
  inputs : PcsInputAgree (mirrorShardArgs m mb i p) S.fri (shardClaims k S a i P) P.openingProof
  queries : PcsQueriesAgree (mirrorShardArgs m mb i p) S.fri (shardClaims k S a i P)
    P.openingProof
  commits : PcsCommitsAgree (mirrorShardArgs m mb i p) S.fri (shardClaims k S a i P)
    P.openingProof

/-- `MirrorPcsShardAgree` for every shard of the decoded objects. -/
def MirrorPcsAgreeAt (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop :=
  ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    MirrorPcsShardAgree k m S mb a i p P

/-- **The runnable checks of the bytes `kb`, `pb` under the decoded key `k`**: `MirrorRunnableAt`
on the mirror's decoded key and batch and CertiFRI's decoded pinned batch and system. -/
def MirrorRunnable (kb pb : ByteArray) (k : Key) : Prop :=
  ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
    MirrorRunnableAt k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a

/-- **The residual PCS props of the bytes `kb`, `pb` under the decoded key `k`**:
`MirrorPcsAgreeAt` on the same decoded objects. -/
def MirrorPcsAgree (kb pb : ByteArray) (k : Key) : Prop :=
  ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
    MirrorPcsAgreeAt k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a

/-- **CertiFRI's pinned byte-level verifier from the mirror.** If the mirror's root verifier
accepts `kb`, `cb`, `pb`, CertiFRI decodes `kb` to a key `k` passing `Pinned.keyOk`, the runnable
checks `MirrorRunnable` pass and the residual PCS props `MirrorPcsAgree` hold, then
`Pinned.verifyBatchBytesPinned kb cb pb` accepts. -/
theorem verifyBatchBytesPinned_of_mirror
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hrun : MirrorRunnable kb pb k) (hagree : MirrorPcsAgree kb pb k) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true := by
  obtain ⟨-, -, S₀, hS₀, -, -, hadm, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  have hfixed₀ : S₀.FixedOk := (CertiFri.Stark.System.admissible_sound hadm).1
  refine verifyBatchBytesPinned_of_mirrorChecks hacc hk hkey
    (fun a ha => (hrun a S₀ ha hS₀).checks.claimsCov) (keyCircuits_of_keyOk hk hkey)
    fun a S ha hS => ?_
  obtain rfl : S = S₀ := Option.some.inj (hS.symm.trans hS₀)
  have hr := hrun a S ha hS
  refine ⟨hr.checks.firstSize, hr.checks.pinnedSize,
    residual_of_root hacc hk hkey ha hS hr.checks.firstSize hr.checks.pinnedSize,
    fun i p P hp hP => ?_⟩
  have hs := hr.checks.shards i p P hp hP
  have hq := hr.pcs i p P hp hP
  have hg := hagree a S ha hS i p P hp hP
  obtain ⟨hpins, hfa⟩ := pins_fixedActive_of_root hacc hk hkey ha hS i p P hp hP
  exact ⟨hs.bufSize, prepAligned_of_root hacc hk hkey ha hS i p P hp hP, hs.shape, hs.zeta,
    hs.pinPoint, hs.tensorCap, hs.mirrorShape,
    claimsShapeOk_of_layout hs.shape hfixed₀ hpins hfa hs.layout, hq.layout, hq.witnessBytes,
    hq.pcsBuffer, hg.inputs, hg.queries, hg.commits⟩

/-- **The recursion entry's mirror gives CertiFRI's pinned verifier.** As
`verifyBatchBytesPinned_of_mirror`, for an accepting run of `verifyMultiStarkProofPure sd cd`;
the two public digests are the mirror's packed BLAKE3 digests of the key and claims bytes. -/
theorem verifyBatchBytesPinned_of_recursionEntry_mirror
    {sd cd : Digest32Words} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyMultiStarkProofPure sd cd
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hrun : MirrorRunnable kb pb k) (hagree : MirrorPcsAgree kb pb k) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd := by
  obtain ⟨hs, hcl, -⟩ := verifyMultiStarkProofWithFloor_eq_one_iff.1 hacc
  exact ⟨verifyBatchBytesPinned_of_mirror (recursionEntry_mirrorAccepts hacc) hk hkey hrun hagree,
    hs, hcl⟩

/-- **A child the aggregator's mirror accepts passes CertiFRI's pinned verifier.** As
`verifyBatchBytesPinned_of_mirror`, for an accepting `aggrVerifyChildBytes`; the child's key bytes
hash to the expected key digest. -/
theorem verifyBatchBytesPinned_of_aggrChild_mirror
    {kind : Nat} {ixvmVkDigest selfVkDigest : Digest32Words} {kb cb pb : ByteArray} {k : Key}
    (hacc : aggrVerifyChildBytes kind ixvmVkDigest selfVkDigest
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hrun : MirrorRunnable kb pb k) (hagree : MirrorPcsAgree kb pb k) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) =
        childVkDigest kind ixvmVkDigest selfVkDigest := by
  rw [aggrVerifyChildBytes_eq_entry] at hacc
  obtain ⟨hpinned, hs, -⟩ :=
    verifyBatchBytesPinned_of_recursionEntry_mirror hacc hk hkey hrun hagree
  exact ⟨hpinned, hs⟩

/-! ## Satisfiability of the runnable PCS checks

`pcsLayoutOk_ex` and `witnessBytesOk_ex` exhibit instances of the first two; `pcsBufferOk_ex`
exhibits one of the third. -/

/-- `pcsBufferOk` holds from the default challenger state on no claims, for every opening proof
with an empty final polynomial. -/
theorem pcsBufferOk_ex (proof : PcsProof) (h : proof.finalPoly = #[]) :
    pcsBufferOk default (default : FriParams) #[] proof = true := by
  simp only [pcsBufferOk, h]
  decide +kernel

end WireBridge
