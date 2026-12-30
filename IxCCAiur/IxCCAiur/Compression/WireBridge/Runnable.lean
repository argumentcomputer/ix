import IxCCAiur.Compression.WireBridge.ClaimsLayout
import IxCCAiur.Compression.WireBridge.KeyCircuits
import IxCCAiur.Compression.WireBridge.PrepAlign
import IxCCAiur.Compression.WireBridge.Residual
import CryptixProofs.CertiFRI.Exec.Stark.AdmissibleSound

/-! # The pinned verifier from the mirror, runnable checks and the PCS run (`WireBridge.Runnable`)

`verifyBatchBytesPinned_of_checks` takes, beyond the mirror's acceptance, the key's circuit
shapes `hK`, CertiFRI's claims bound `preambleClaimsOk`, and `BatchChecks`. Of these:

* `hK` follows from `decodeKey` and `keyOk` (`keyCircuits_of_keyOk`);
* the residual sum follows from the mirror's global LogUp closure (`residual_of_root`);
* `PrepAligned` follows from the decoders and `selectActivePrep` (`prepAligned_of_root`);
* `claimsShapeOk` follows from `shapeOk`, `sys.FixedOk` (from `keyOk`), the layout of the claimed
  values at `z₀` (`shardPinsOk`, from the mirror's `pinsOk`), every circuit with a fixed trace being
  active (from the mirror's `selectActivePrep`) and the runnable `proofLayoutOk`
  (`claimsShapeOk_of_layout`).

What remains is `RunnableChecks`, checks on the objects CertiFRI decodes (and `shardMirrorShapeOk`
on the mirror's), and `PcsRunAll`, the checks of `verifyWithTensor` at CertiFRI's challenges for
every shard (`PcsRun`). `verifyBatchBytesPinned_of_runnable` is the composition.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- The state a shard's checks start from, after the shard index: the lookup challenges' state
observed with `observeNat i`. -/
abbrev shardState (k : Key) (S : System Goldilocks Digest) (a : PinnedBatch) (i : Nat) :
    Cryptix.CertiFRI.P3.ChallengerState :=
  challenger3V6Batch.observe (lcOf (v6BatchInit k) S a).2.2 (observeNat i)

/-- The opening claims of shard `i` with proof `P` under pinning. -/
abbrev shardClaims (k : Key) (S : System Goldilocks Digest) (a : PinnedBatch) (i : Nat)
    (P : Wire.ShardProof) : PcsClaims :=
  openingClaimsPinned S P (mainChallenges challenger3V6Batch (shardState k S a i) P).zeta
    (zOf (v6BatchInit k) S a).1 (a.pinned.getD i #[])

/-- **The runnable checks of one shard**: the challenger buffer after the shard's second message,
CertiFRI's `shapeOk`, `zetaOk`, `pinningPointOk`, `tensorCapOk`, the input-opening layout
`proofLayoutOk` against the claims' shape, and `shardMirrorShapeOk` on the mirror's shard. -/
structure RunnableShardQ (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest) (a : PinnedBatch)
    (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof) : Prop where
  bufSize : (challenger3V6Batch.observeAll (shardState k S a i) (secondMessage P)).input.size
    ≤ 1024 * 2 ^ 64
  shape : Stark.shapeOkWith qlog S P = true
  zeta : zetaOk P (mainChallenges challenger3V6Batch (shardState k S a i) P).zeta = true
  pinPoint : pinningPointOk S.fri.logBlowup P (zOf (v6BatchInit k) S a).1 = true
  tensorCap : tensorCapOk S.fri (claimShape (shardClaims k S a i P)) = true
  layout : proofLayoutOk (claimShape (shardClaims k S a i P)) P.openingProof = true
  mirrorShape : shardMirrorShapeOk m p = true

/-- **The runnable checks of a batch**: CertiFRI's claims bound `preambleClaimsOk`, the two
challenger buffers of the preamble, and `RunnableShard` for every shard. -/
structure RunnableChecksQ (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop where
  claimsCov : preambleClaimsOk k a.batch.preamble = true
  firstSize : (challenger3V6Batch.observeAll (v6BatchInit k)
    (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64
  pinnedSize : (challenger3V6Batch.observeAll (zOf (v6BatchInit k) S a).2
    (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64
  shards : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    RunnableShardQ qlog k m S a i p P

/-- **The runnable checks of one shard**: the challenger buffer after the shard's second message,
CertiFRI's `shapeOk`, `zetaOk`, `pinningPointOk`, `tensorCapOk`, the input-opening layout
`proofLayoutOk` against the claims' shape, and `shardMirrorShapeOk` on the mirror's shard. -/
structure RunnableShard (k : Key) (m : SysKey) (S : System Goldilocks Digest) (a : PinnedBatch)
    (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof) : Prop where
  bufSize : (challenger3V6Batch.observeAll (shardState k S a i) (secondMessage P)).input.size
    ≤ 1024 * 2 ^ 64
  shape : Stark.shapeOk S P = true
  zeta : zetaOk P (mainChallenges challenger3V6Batch (shardState k S a i) P).zeta = true
  pinPoint : pinningPointOk S.fri.logBlowup P (zOf (v6BatchInit k) S a).1 = true
  tensorCap : tensorCapOk S.fri (claimShape (shardClaims k S a i P)) = true
  layout : proofLayoutOk (claimShape (shardClaims k S a i P)) P.openingProof = true
  mirrorShape : shardMirrorShapeOk m p = true

/-- **The runnable checks of a batch**: CertiFRI's claims bound `preambleClaimsOk`, the two
challenger buffers of the preamble, and `RunnableShard` for every shard. -/
structure RunnableChecks (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop where
  claimsCov : preambleClaimsOk k a.batch.preamble = true
  firstSize : (challenger3V6Batch.observeAll (v6BatchInit k)
    (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64
  pinnedSize : (challenger3V6Batch.observeAll (zOf (v6BatchInit k) S a).2
    (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64
  shards : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    RunnableShard k m S a i p P

theorem RunnableShard.toQ {k : Key} {m : SysKey} {S : System Goldilocks Digest} {a : PinnedBatch}
    {i : Nat} {p : StarkWire.ShardProof} {P : Wire.ShardProof} (h : RunnableShard k m S a i p P) :
    RunnableShardQ Stark.quotientLog k m S a i p P :=
  ⟨h.bufSize, h.shape, h.zeta, h.pinPoint, h.tensorCap, h.layout, h.mirrorShape⟩

theorem RunnableChecks.toQ {k : Key} {m : SysKey} {S : System Goldilocks Digest}
    {mb : StarkWire.BatchProof} {a : PinnedBatch} (h : RunnableChecks k m S mb a) :
    RunnableChecksQ Stark.quotientLog k m S mb a :=
  ⟨h.claimsCov, h.firstSize, h.pinnedSize, fun i p P hp hP => (h.shards i p P hp hP).toQ⟩

/-- **The PCS run of every shard** (the residual proof obligation): for every shard, `PcsRun` at
the state after the shard's main challenges, on the shard's pinned opening claims. -/
def PcsRunAll (k : Key) (S : System Goldilocks Digest) (a : PinnedBatch) : Prop :=
  ∀ (i : Nat) (P : Wire.ShardProof), a.batch.proofs[i]? = some P →
    PcsRun (mainChallenges challenger3V6Batch (shardState k S a i) P).state S.fri
      (shardClaims k S a i P) P.openingProof

/-- **The pinned layout and the fixed circuits of every shard**: for a batch the root verifier
accepts, the claimed values at `z₀` of every shard pass `shardPinsOk` at the proof's bitmap, and
the bitmap leaves no circuit with a fixed trace inactive. -/
theorem pins_fixedActive_of_root
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S) :
    ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P →
      shardPinsOk S P.active (a.pinned.getD i #[]) = true ∧ FixedActive S P.active := by
  obtain ⟨hpin, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloor_decoders hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloor_canonical hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'
  cases ha'
  obtain ⟨-, -, hvb, -⟩ := verifyRootBytesWithFloor_assertClaims hacc
  rw [hp1] at hvb
  obtain ⟨-, -, hplen, hbch, -, hshs⟩ := verifyBatchWithFloor_parts hvb
  obtain ⟨hpins1, hbeq⟩ := batchChallenges_pinned hp1 hbch
  rw [hbeq] at hshs
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  have hpinsOk : Cryptix.CertiFRI.Stark.pinsOk S a.batch.preamble a.pinned = true := by
    refine pinsOk_bridge_preamble hrel (decodeKey_check hk) hS hrelB.1.1 hrelB.2 ?_ hpins1
    refine verifyShardsWithFloor_headers _ (fun h _ _ _ _ _ _ _ hok => ?_) _ _ _ _ _ _ _ _ _ hne0
    obtain ⟨-, -, -, -, -, hact, -, -, hlen⟩ := verifyShard_ood hok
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
  have hok := verifyShards_at _ _ _ _ _ _ _ _ _ hne0 i _ _ (List.getElem?_eq_getElem hih) hp
  rw [Nat.zero_add] at hok
  obtain ⟨hsc, hsp, hactEq⟩ := verifyShard_select hok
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

/-- **CertiFRI's pinned byte-level verifier from the mirror, runnable checks and the PCS run.**
If the mirror's root verifier accepts the bytes `kb`, `cb`, `pb`, CertiFRI decodes `kb` to a key
`k` passing `Pinned.keyOk`, the decoded batch passes `RunnableChecks`, and every shard's PCS run
passes `PcsRunAll`, then `Pinned.verifyBatchBytesPinned kb cb pb` accepts. -/
theorem verifyBatchBytesPinned_of_runnable
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
      RunnableChecks k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hpcs : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S → PcsRunAll k S a) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true := by
  obtain ⟨-, -, S₀, hS₀, -, -, hadm, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  have hfixed₀ : S₀.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  refine verifyBatchBytesPinned_of_checks hacc hk hkey hunseg hwt (fun a ha => (hrun a S₀ ha hS₀).claimsCov)
    (keyCircuits_of_keyOk hk hkey) fun a S ha hS => ?_
  obtain rfl : S = S₀ := Option.some.inj (hS.symm.trans hS₀)
  have hr := hrun a S ha hS
  refine ⟨hr.firstSize, hr.pinnedSize,
    residual_of_root hacc hk hkey ha hS hr.firstSize hr.pinnedSize, fun i p P hp hP => ?_⟩
  have hs := hr.shards i p P hp hP
  obtain ⟨hpins, hfa⟩ := pins_fixedActive_of_root hacc hk hkey ha hS i p P hp hP
  exact ⟨hs.bufSize, prepAligned_of_root hacc hk hkey ha hS i p P hp hP, hs.shape, hs.zeta,
    hs.pinPoint, hs.tensorCap, hs.mirrorShape,
    claimsShapeOk_of_layout hs.shape hfixed₀ hpins hfa hs.layout, hpcs a S ha hS i P hP⟩

end WireBridge
