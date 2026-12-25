import IxCCAiur.Compression.WireBridge.Runnable
import IxCCAiur.Compression.WireBridge.PcsRunBatch
import IxCCAiur.Compression.WireBridge.AggrChildEntry
import IxCCAiur.Compression.WireBridge.TensorWeights

/-! # From the mirror accepts to `verifyBatchBytesPinned` (`WireBridge.MirrorToPinned`)

`verifyBatchBytesPinned_of_mirror` takes, beyond the mirror's acceptance and the decoded key
passing `Pinned.keyOk`, only two kinds of hypotheses on the decoded objects:

* `MirrorRunnable`: runnable checks, each a `Bool` equation or a size bound. These are those of
  `RunnableChecks` and, for every shard, `pcsLayoutOk`, `witnessBytesOk` and `pcsBufferOk` at the
  mirror's PCS arguments of the shard (`mirrorShardArgs`) and CertiFRI's pinned opening claims.
* `MirrorPcsAgree`: for every shard, the three residual props `PcsInputAgree`,
  `PcsQueriesAgreeW` and `PcsCommitsAgreeW` at the same arguments (the last two at challenges
  whose tensor weights are those of their challenges, `WeightsAgree`).

Every other conjunct of `BatchChecksM` is derived: the residual sum (`residual_of_root`),
`PrepAligned` (`prepAligned_of_root`), `claimsShapeOk` (`claimsShapeOk_of_layout` with
`pins_fixedActive_of_root`) and the key's circuit shapes (`keyCircuits_of_keyOk`). The challenger
of every shard is related to the mirror's by the mirror's acceptance, which makes CertiFRI's PCS
challenges pass proof of work and agree with the mirror's (`pcsChallenges_agree`).

The three residual props are used only at CertiFRI's own challenges. `PcsTail` is that weakest
form (the conjunction of the three at `pcsChallenges`, given agreement), and
`verifyBatchBytesPinned_of_mirrorTail` takes it in place of `MirrorPcsAgree`; any formulation of
the residual props that implies `PcsTail` at every shard gives the pinned verifier through it.

`verifyBatchBytesPinned_of_recursionEntry_mirror` and `verifyBatchBytesPinned_of_aggrChild_mirror`
are the same statement for the recursion entry's mirror and for the aggregator's child check.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec RecursionEntryPure
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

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
structure MirrorRunnableAtQ (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop where
  checks : RunnableChecksQ qlog k m S mb a
  pcs : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    MirrorPcsShard k m S mb a i p P

/-- **The runnable checks on the decoded objects**: `RunnableChecks`, and `MirrorPcsShard` for
every shard. -/
structure MirrorRunnableAt (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop where
  checks : RunnableChecks k m S mb a
  pcs : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    MirrorPcsShard k m S mb a i p P

theorem MirrorRunnableAt.toQ {k : Key} {m : SysKey} {S : System Goldilocks Digest}
    {mb : StarkWire.BatchProof} {a : PinnedBatch} (h : MirrorRunnableAt k m S mb a) :
    MirrorRunnableAtQ Stark.quotientLog k m S mb a :=
  ⟨h.checks.toQ, h.pcs⟩

/-- The three residual PCS props of one shard at the mirror's PCS arguments and CertiFRI's pinned
opening claims. -/
structure MirrorPcsShardAgree (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) (i : Nat) (p : StarkWire.ShardProof)
    (P : Wire.ShardProof) : Prop where
  inputs : PcsInputAgree (mirrorShardArgs m mb i p) S.fri (shardClaims k S a i P) P.openingProof
  queries : PcsQueriesAgreeW (mirrorShardArgs m mb i p) S.fri (shardClaims k S a i P)
    P.openingProof
  commits : PcsCommitsAgreeW (mirrorShardArgs m mb i p) S.fri (shardClaims k S a i P)
    P.openingProof

/-- `MirrorPcsShardAgree` for every shard of the decoded objects. -/
def MirrorPcsAgreeAt (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop :=
  ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    MirrorPcsShardAgree k m S mb a i p P

/-- **The runnable checks of the bytes `kb`, `pb` under the decoded key `k`**: `MirrorRunnableAt`
on the mirror's decoded key and batch and CertiFRI's decoded pinned batch and system. -/
def MirrorRunnableQ (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat) (kb pb : ByteArray)
    (k : Key) : Prop :=
  ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
    MirrorRunnableAtQ qlog k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a

/-- **The runnable checks of the bytes `kb`, `pb` under the decoded key `k`**: `MirrorRunnableAt`
on the mirror's decoded key and batch and CertiFRI's decoded pinned batch and system. -/
def MirrorRunnable (kb pb : ByteArray) (k : Key) : Prop :=
  ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
    MirrorRunnableAt k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a

theorem MirrorRunnable.toQ {kb pb : ByteArray} {k : Key} (h : MirrorRunnable kb pb k) :
    MirrorRunnableQ Stark.quotientLog kb pb k :=
  fun a S ha hS => (h a S ha hS).toQ

/-- **The residual PCS props of the bytes `kb`, `pb` under the decoded key `k`**:
`MirrorPcsAgreeAt` on the same decoded objects. -/
def MirrorPcsAgree (kb pb : ByteArray) (k : Key) : Prop :=
  ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
    MirrorPcsAgreeAt k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a

/-! ## The PCS tail at CertiFRI's own challenges -/

/-- **The PCS tail**: if CertiFRI's challenges `pcsChallenges s params claims proof` agree with
the mirror's, the three conjuncts of `PcsRun` other than proof of work hold at them. Each of
`PcsInputAgree`, `PcsQueriesAgree`, `PcsCommitsAgree` quantifies its conjunct over every agreeing
challenge; the tail asks for them only at CertiFRI's own challenges. -/
def PcsTail (a : PcsArgs) (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) : Prop :=
  ChalAgree a (pcsChallenges s params claims proof) →
    inputChecks v6InputMmcs params (claimShape claims) (claims.map (·.commitment))
        proof.inputOpenings (pcsChallenges s params claims proof).indices = true ∧
      (pcsResults params claims proof (pcsChallenges s params claims proof)).all (·.ok) = true ∧
      commitChecks v6FriMmcs params.numQueries (logMaxHeight params.logBlowup (claimShape claims))
        (numRounds params (claimShape claims)) proof.commitPhaseCommits proof.commitPhaseOpenings
        (pcsChallenges s params claims proof).indices
        ((pcsResults params claims proof (pcsChallenges s params claims proof)).map (·.rows))
        = true

theorem pcsTail_of_agree {a : PcsArgs} {s : Cryptix.CertiFRI.P3.ChallengerState} {params : FriParams}
    {claims : PcsClaims} {proof : PcsProof} (hin : PcsInputAgree a params claims proof)
    (hq : PcsQueriesAgree a params claims proof) (hc : PcsCommitsAgree a params claims proof) :
    PcsTail a s params claims proof :=
  fun hag => ⟨hin _ hag, hq _ hag, hc _ hag⟩

/-- CertiFRI's own challenges satisfy `WeightsAgree` (`pcsChallenges_weightsAgree`), so the
weight-conditioned props give the tail. -/
theorem pcsTail_of_agreeW {a : PcsArgs} {s : Cryptix.CertiFRI.P3.ChallengerState} {params : FriParams}
    {claims : PcsClaims} {proof : PcsProof} (hin : PcsInputAgree a params claims proof)
    (hq : PcsQueriesAgreeW a params claims proof) (hc : PcsCommitsAgreeW a params claims proof) :
    PcsTail a s params claims proof :=
  fun hag => ⟨hin _ hag, hq _ hag (pcsChallenges_weightsAgree s params claims proof),
    hc _ hag (pcsChallenges_weightsAgree s params claims proof)⟩

/-- **The PCS check of one shard from the mirror and the PCS tail.** As `pcs_of_mirror`, with
the three agreement props replaced by `PcsTail` at the state after the shard's main
challenges. -/
theorem pcs_of_mirror_tail {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloor 1 m header shard p input lch fch z0m pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hch : ChallengerRel { input := input, output := .nil } s) (hsh : shard < 2 ^ 32)
    (hbuf : (challenger3V6Batch.observeAll (challenger3V6Batch.observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    {claims : PcsClaims}
    (hshape : shardMirrorShapeOk m p = true)
    (htc : tensorCapOk sys.fri (claimShape claims) = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees claims P.openingProof = true)
    (hlay : pcsLayoutOk (shardPcsArgs m p input shard z0m pins) sys.fri claims = true)
    (hwb : witnessBytesOk p.openingProof = true)
    (hpb : pcsBufferOk (mainChallenges challenger3V6Batch
      (challenger3V6Batch.observe s (observeNat shard)) P).state sys.fri claims P.openingProof
      = true)
    (htail : PcsTail (shardPcsArgs m p input shard z0m pins) (mainChallenges challenger3V6Batch
      (challenger3V6Batch.observe s (observeNat shard)) P).state sys.fri claims P.openingProof) :
    (if (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity then
        verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch
          (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard))
            P).state sys.fri claims P.openingProof
      else
        verifyClaimsFromTensor v6InputMmcs v6FriMmcs challenger3V6Batch
          (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard))
            P).state sys.fri claims P.openingProof) = true := by
  have hsa := verifyShard_core_sound (show (verifyShard m header shard p input lch fch z0m pins).ok = 1
    from hok)
  have hacc : (shardPcsArgs m p input shard z0m pins).Accepts := hsa.pcs_accepted.raw_accepted
  obtain ⟨-, -, ⟨o, hrelZ⟩⟩ := shardFiatShamir_bridge hch hsh hP.2.2.1 hP.2.2.2.1
    hP.2.2.2.2.1 hbuf hsa.fs_ok
  have hfri := toPinnedSystem_fri hs
  have hlb : sys.fri.logBlowup = m.params.logBlowup := by rw [hfri, hrel.1.1]; rfl
  have hlfp : sys.fri.logFinalPolyLen = m.params.logFinalPolyLen := by
    rw [hfri, hrel.1.2.2.1]; rfl
  have hmla : sys.fri.maxLogArity = m.params.maxLogArity := by rw [hfri, hrel.1.2.2.2.1]; rfl
  have hnq : sys.fri.numQueries = m.params.numQueries := by rw [hfri, hrel.1.2.2.2.2.1]; rfl
  have hcb : sys.fri.commitPowBits = m.params.commitPowBits := by
    rw [hfri, hrel.1.2.2.2.2.2.1]; rfl
  have hqb : sys.fri.queryPowBits = m.params.queryPowBits := by
    rw [hfri, hrel.1.2.2.2.2.2.2.1]; rfl
  have hcl' := hcl
  simp only [claimsShapeOk, Bool.and_eq_true] at hcl'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hflat⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hdeg1⟩, hdeg2⟩ := hcl'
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
  obtain ⟨hpow, hag⟩ := pcsChallenges_agree hacc hrelZ hP.2.2.2.2.2.2.1 hshape hlb hlfp hmla hnq
    hcb hqb hsa.securityFloor.commitPow_le hsa.securityFloor.queryPow_le hsd hne htc hlay hwb hpb
  obtain ⟨hin, hq, hc⟩ := htail hag
  exact pcs_of_checks hrel hs hok hP hshape htc hcl ⟨hpow, hin, hq, hc⟩

/-- `PcsTail` for every shard of the decoded objects, at the mirror's PCS arguments, CertiFRI's
state after the shard's main challenges and its pinned opening claims. -/
def MirrorPcsTailAt (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop :=
  ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    PcsTail (mirrorShardArgs m mb i p) (mainChallenges challenger3V6Batch (shardState k S a i) P).state
      S.fri (shardClaims k S a i P) P.openingProof

/-- `MirrorPcsTailAt` on the objects decoded from `kb`, `pb` under the decoded key `k`. -/
def MirrorPcsTail (kb pb : ByteArray) (k : Key) : Prop :=
  ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
    MirrorPcsTailAt k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a

theorem mirrorPcsTail_of_agree {kb pb : ByteArray} {k : Key} (h : MirrorPcsAgree kb pb k) :
    MirrorPcsTail kb pb k := fun a S ha hS i p P hp hP =>
  have hg := h a S ha hS i p P hp hP
  pcsTail_of_agreeW hg.inputs hg.queries hg.commits

/-! ## The batch -/

/-- `MirrorRunnable` and `MirrorPcsTail` give `BatchObligations` for a batch the root verifier
accepts. -/
theorem batchObligations_of_mirrorTail {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S)
    (hr : MirrorRunnableAtQ qlog k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (htail : MirrorPcsTailAt k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    BatchObligationsQ qlog k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a := by
  obtain ⟨hpin, -, S₀, hS₀, -, -, hadm, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain rfl : S = S₀ := Option.some.inj (hS.symm.trans hS₀)
  have hfixed : S.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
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
    hr.checks.firstSize hr.checks.pinnedSize hbch'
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
  refine ⟨hr.checks.firstSize, hr.checks.pinnedSize,
    residual_of_root hacc hk hkey ha hS hr.checks.firstSize hr.checks.pinnedSize,
    fun i p P hp hP' => ?_⟩
  have hs := hr.checks.shards i p P hp hP'
  have hq := hr.pcs i p P hp hP'
  obtain ⟨hpins, hfa⟩ := pins_fixedActive_of_root hacc hk hkey ha hS i p P hp hP'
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
  exact ⟨hs.bufSize, prepAligned_of_root hacc hk hkey ha hS i p P hp hP', hs.shape, hs.zeta,
    hs.pinPoint, hs.tensorCap,
    pcs_of_mirror_tail hrel hS hok hPrel hch2 hsh hs.bufSize hs.mirrorShape hs.tensorCap
      (claimsShapeOk_of_layoutWith hs.shape hfixed hpins hfa hs.layout) hq.layout hq.witnessBytes
      hq.pcsBuffer (htail i p P hp hP')⟩

/-- **CertiFRI's pinned byte-level verifier from the mirror and the PCS tail.** If the mirror's
root verifier accepts `kb`, `cb`, `pb`, CertiFRI decodes `kb` to a key `k` passing `Pinned.keyOk`,
the runnable checks `MirrorRunnable` pass and every shard's `PcsTail` holds, then
`Pinned.verifyBatchBytesPinned kb cb pb` accepts. -/
theorem verifyBatchBytesPinned_of_mirrorTail
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : MirrorRunnable kb pb k) (htail : MirrorPcsTail kb pb k) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true := by
  obtain ⟨-, -, S₀, hS₀, -, -, -, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  exact verifyBatchBytesPinned_of_obligations hacc hk hkey hunseg hwt
    (fun a ha => (hrun a S₀ ha hS₀).checks.claimsCov) (keyCircuits_of_keyOk hk hkey)
    fun a S ha hS => batchObligations_of_mirrorTail hacc hk hkey ha hS (hrun a S ha hS).toQ
      (htail a S ha hS)

/-- `verifyBatchBytesPinned_of_mirrorTail` for `Pinned.verifyBatchBytesPinnedQ qlog`. -/
theorem verifyBatchBytesPinnedQ_of_mirrorTail {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : MirrorRunnableQ qlog kb pb k) (htail : MirrorPcsTail kb pb k) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedQ qlog kb cb
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true := by
  obtain ⟨-, -, S₀, hS₀, -, -, -, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  exact verifyBatchBytesPinnedQ_of_obligations hacc hk hkey hunseg hwt
    (fun a ha => (hrun a S₀ ha hS₀).checks.claimsCov) (keyCircuits_of_keyOk hk hkey)
    fun a S ha hS => batchObligations_of_mirrorTail hacc hk hkey ha hS (hrun a S ha hS)
      (htail a S ha hS)

/-- **CertiFRI's pinned byte-level verifier from the mirror.** If the mirror's root verifier
accepts `kb`, `cb`, `pb`, CertiFRI decodes `kb` to a key `k` passing `Pinned.keyOk`, the runnable
checks `MirrorRunnable` pass and the residual PCS props `MirrorPcsAgree` hold, then
`Pinned.verifyBatchBytesPinned kb cb pb` accepts. -/
theorem verifyBatchBytesPinned_of_mirror
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : MirrorRunnable kb pb k) (hagree : MirrorPcsAgree kb pb k) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true :=
  verifyBatchBytesPinned_of_mirrorTail hacc hk hkey hunseg hwt hrun (mirrorPcsTail_of_agree hagree)

/-- **The recursion entry's mirror gives CertiFRI's pinned verifier.** As
`verifyBatchBytesPinned_of_mirror`, for an accepting run of `verifyMultiStarkProofPure sd cd`;
the two public digests are the mirror's packed BLAKE3 digests of the key and claims bytes. -/
theorem verifyBatchBytesPinned_of_recursionEntry_mirror
    {sd cd : Digest32Words} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyMultiStarkProofPure sd cd
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : MirrorRunnable kb pb k) (hagree : MirrorPcsAgree kb pb k) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd := by
  obtain ⟨hs, hcl, -⟩ := verifyMultiStarkProofWithFloor_eq_one_iff.1 hacc
  exact ⟨verifyBatchBytesPinned_of_mirror (recursionEntry_mirrorAccepts hacc) hk hkey hunseg hwt hrun hagree,
    hs, hcl⟩

/-- **A child the aggregator's mirror accepts passes CertiFRI's pinned verifier.** As
`verifyBatchBytesPinned_of_mirror`, for an accepting `aggrVerifyChildBytes`; the child's key bytes
hash to the expected key digest. -/
theorem verifyBatchBytesPinned_of_aggrChild_mirror
    {kind : Nat} {ixvmVkDigest selfVkDigest : Digest32Words} {kb cb pb : ByteArray} {k : Key}
    (hacc : aggrVerifyChildBytes kind ixvmVkDigest selfVkDigest
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : MirrorRunnable kb pb k) (hagree : MirrorPcsAgree kb pb k) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) =
        childVkDigest kind ixvmVkDigest selfVkDigest := by
  rw [aggrVerifyChildBytes_eq_entry] at hacc
  obtain ⟨hpinned, hs, -⟩ :=
    verifyBatchBytesPinned_of_recursionEntry_mirror hacc hk hkey hunseg hwt hrun hagree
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
