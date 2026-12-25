import IxCCAiur.Compression.WireBridge.MirrorToPinned
import IxCCAiur.Compression.WireBridge.PinnedFixed
import IxCCAiur.Compression.WireBridge.PcsInput
import IxCCAiur.Compression.WireBridge.PcsCommitsAgree
import IxCCAiur.Compression.WireBridge.FixedActive

/-! # From the mirror accepts and runnable checks to `verifyBatchBytesPinned` (`WireBridge.MirrorClosed`)

`verifyBatchBytesPinned_of_mirrorRunnable` takes, beyond the mirror's acceptance and the decoded
key passing `Pinned.keyOk`, only runnable checks on the decoded objects (`MirrorRunnableFull`):
those of `MirrorRunnable` and, for every shard, `inputLayoutOk` and `openedBytesOk`
(`MirrorInputShard`). The PCS tail `PcsTail` of every shard, which
`verifyBatchBytesPinned_of_mirrorTail` takes as a hypothesis, is derived:

* the input commitments by `pcsInputAgree_of_checks`;
* the queries and the commit-phase commitments by `pcsQueriesAgreeW_of_rosAgree` and
  `pcsCommitsAgreeW_of_rosAgree`, from `MirrorRosAgree` at CertiFRI's pinned claims
  (`mirrorRosAgree_of_pinned`);
* the main batch's claimed values by `stage1ClaimsRel_of_pinned` and the fixed batch's by
  `fixedClaimsRel_of_pinned`, from the mirror's acceptance of the shard, the key relation, the
  ranking of the key's indices (`readSystem`), the claimed values at `z₀` related to CertiFRI's and
  every circuit with a fixed trace active (`pins_fixedActive_of_root`);
* the points `ζ` and `z₀` from the transcripts (`shardFiatShamir_bridge`,
  `pinnedFiatShamir_of_bytes`).

`verifyBatchBytesPinned_of_recursionEntry_mirrorRunnable` and
`verifyBatchBytesPinned_of_aggrChild_mirrorRunnable` are the same statement for the recursion
entry's mirror and for the aggregator's child check.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec RecursionEntryPure
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-! ## The PCS tail at the pinned claims -/

/-- **The PCS tail at CertiFRI's pinned claims.** For PCS arguments the mirror accepts under
pinning, the hypotheses of `pcsQueriesAgreeW_of_pinned` other than `PcsInputAgree`, and the
runnable checks `inputLayoutOk` and `openedBytesOk`, `PcsTail` holds from every state. -/
theorem pcsTail_of_pinned {a : PcsArgs} (hacc : a.Accepts) {params : FriParams}
    {sys : System Goldilocks Digest} {P : Wire.ShardProof} {ζ z0 : GoldilocksExt3}
    {pins : Array (Array GoldilocksExt3)} (hF : FriRel a.opening P.openingProof)
    {wS1 wS2 wQ wP : NatList}
    (hshape : mirrorShapeOk wS1 wS2 wQ wP a.logDegrees a.logBlowup a.logFinalPolyLen
      a.maxLogArity a.opening = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hnq : params.numQueries = a.numQueries)
    (hsd : ShapeDegrees a.logDegrees (claimShape (openingClaimsPinned sys P ζ z0 pins)))
    (hinl : inputLayoutOk a params (openingClaimsPinned sys P ζ z0 pins) P.openingProof = true)
    (hbytes : openedBytesOk a.opening = true) (hpin : a.pinning = 1)
    (hlay : pcsLayoutOk a params (openingClaimsPinned sys P ζ z0 pins) = true)
    (hz : ExtRel a.zeta ζ) (hz0 : ExtRel a.z0 z0)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog sys P = true) (hfixed : sys.FixedOk)
    (hpins : Stark.shardPinsOk sys P.active pins = true)
    (hLD : natListToList a.logDegrees = P.logDegrees.toList)
    (hS2 : RoundRel a.stage2 P.stage2Opened) (hQ : RoundRel a.qOpened P.quotientOpened)
    (hS1 : Stage1ClaimsRel a.stage1 sys P pins)
    (hFix : FixedClaimsRel a.logDegrees a.prepIndices ζ z0
      ((openingClaimsPinned sys P ζ z0 pins).toList.drop 3) a.prepOpt)
    (s : Cryptix.CertiFRI.P3.ChallengerState) :
    PcsTail a s params (openingClaimsPinned sys P ζ z0 pins) P.openingProof := by
  have hin := pcsInputAgree_of_checks hacc hF hnq hinl hbytes
  obtain ⟨-, hd, hf, hsch⟩ := (mirrorShapeOk_spec _ _ _ _ _ _ _ _ _).mp hshape
  have hlfa : a.logFinalPolyLen = 0 := ((finalPolyConstOk_spec _ _).mp hf).1
  have hn : logMaxHeight params.logBlowup (claimShape (openingClaimsPinned sys P ζ z0 pins)) =
      a.logGmax := by
    rw [hlb, logMaxHeight_of_treeDepthOk hsd hd]
    exact (logGmax_of_shape hsch hf).symm
  have hros := mirrorRosAgree_of_pinnedWith hacc hpin hlb (hfp.trans hlfa) hnq hn hsd hlay hz hz0 hsh
    hfixed hpins hLD hS2 hQ hF hS1 hFix
  exact pcsTail_of_agreeW hin (pcsQueriesAgreeW_of_rosAgree hacc hF hshape hlb hfp hnq hsd hin hros)
    (pcsCommitsAgreeW_of_rosAgree hacc hF hshape hlb hfp hnq hsd hros)

/-- The log-degrees of claims passing `claimsShapeOk` are the mirror's. -/
theorem shapeDegrees_of_claimsShapeOk {p : StarkWire.ShardProof} {P : Wire.ShardProof}
    (hP : ShardRel p P) {params : FriParams} {claims : PcsClaims}
    (hcl : claimsShapeOk params P.logDegrees claims P.openingProof = true) :
    ShapeDegrees p.logDegrees (claimShape claims) := by
  have hcl' := hcl
  simp only [claimsShapeOk, Bool.and_eq_true] at hcl'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hdeg1⟩, hdeg2⟩ := hcl'
  have hLD : natListToList p.logDegrees = P.logDegrees.toList := lrel_eq hP.2.2.2.2.2.1
  constructor
  · intro x hx
    rw [hLD]
    exact of_decide_eq_true (List.all_eq_true.mp hdeg1 x hx)
  · intro d hd'
    rw [hLD] at hd'
    obtain ⟨x, hx, hxd⟩ := List.any_eq_true.mp (List.all_eq_true.mp hdeg2 d hd')
    exact ⟨x, hx, beq_iff_eq.mp hxd⟩

/-- **The PCS tail of one shard from the mirror.** For a shard the mirror's `verifyShardWithFloor`
accepts under pinning, from the input `input`, at the point `z0m` and with the claimed values
`pinsM`, against a CertiFRI shard proof related to it (`ShardRel`) and a CertiFRI state related to
`input`: under a ranked key related to CertiFRI's, `z0m` and `pinsM` related to CertiFRI's `z0`
and `pins`, the runnable checks of the shard and every circuit with a fixed trace active, the PCS
tail holds at CertiFRI's pinned claims. -/
theorem pcsTail_of_shard {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hchk : k.check = true) (hs : k.toPinnedSystem = some sys)
    (hrank : OptIdxRanked 0 m.prepIndices) (hfixed : sys.FixedOk) (hp1 : m.params.pinning = 1)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pinsM : ExtGlListList}
    (hok : (verifyShardWithFloor 1 m header shard p input lch fch z0m pinsM).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hch : ChallengerRel { input := input, output := .nil } s) (hsh : shard < 2 ^ 32)
    (hbuf : (challenger3V6Batch.observeAll (challenger3V6Batch.observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    {z0 : GoldilocksExt3} (hz0 : ExtRel z0m z0)
    {pins : Array (Array GoldilocksExt3)} (hpr : ExtListListRel pinsM pins)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hshape : Stark.shapeOkWith qlog sys P = true)
    (hpins : Stark.shardPinsOk sys P.active pins = true)
    (hfa : FixedActive sys P.active) (hmshape : shardMirrorShapeOk m p = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees (openingClaimsPinned sys P
      (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
      z0 pins) P.openingProof = true)
    (hlay : pcsLayoutOk (shardPcsArgs m p input shard z0m pinsM) sys.fri (openingClaimsPinned sys P
      (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
      z0 pins) = true)
    (hinl : inputLayoutOk (shardPcsArgs m p input shard z0m pinsM) sys.fri
      (openingClaimsPinned sys P
        (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
        z0 pins) P.openingProof = true)
    (hbytes : openedBytesOk p.openingProof = true) (t : Cryptix.CertiFRI.P3.ChallengerState) :
    PcsTail (shardPcsArgs m p input shard z0m pinsM) t sys.fri (openingClaimsPinned sys P
      (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
      z0 pins) P.openingProof := by
  have hsa := verifyShard_core_sound (show (verifyShard m header shard p input lch fch z0m pinsM).ok = 1
    from hok)
  have hacc : (shardPcsArgs m p input shard z0m pinsM).Accepts := hsa.pcs_accepted.raw_accepted
  obtain ⟨-, hz, -⟩ := shardFiatShamir_bridge hch hsh hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.1 hbuf
    hsa.fs_ok
  have hfri := toPinnedSystem_fri hs
  have hlb : sys.fri.logBlowup = m.params.logBlowup := by rw [hfri, hrel.1.1]; rfl
  have hlfp : sys.fri.logFinalPolyLen = m.params.logFinalPolyLen := by
    rw [hfri, hrel.1.2.2.1]; rfl
  have hnq : sys.fri.numQueries = m.params.numQueries := by rw [hfri, hrel.1.2.2.2.2.1]; rfl
  obtain ⟨hsc, hsp, -⟩ := verifyShard_select hok
  have hpo : (pinnedOpenings 1 z0m p.logDegrees m.params.logBlowup
      (selectActiveCircuits m.circuits p.active).circuits
      (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
      p.preprocessedOpened).ok = 1 := by
    have h := hsa.pinned_openings_ok
    rwa [hp1] at h
  have hS1 := stage1ClaimsRel_of_pinnedWith hrel hchk hs hP hshape hsc hsp hpr hpins hpo
  have hFix := fixedClaimsRel_of_pinnedWith hrel hchk hs hrank hP hshape hfa hsc hsp
    hsa.prep_presence_match hpr hpins hpo
    (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta z0
  refine pcsTail_of_pinned hacc hP.2.2.2.2.2.2.1 hmshape hlb hlfp hnq
    (shapeDegrees_of_claimsShapeOk hP hcl) hinl hbytes hp1 hlay hz hz0 hshape hfixed hpins
    (lrel_eq hP.2.2.2.2.2.1) hP.2.2.2.2.2.2.2.2.2.2 hP.2.2.2.2.2.2.2.1 ?_ ?_ t
  · show Stage1ClaimsRel (pinnedOpenings m.params.pinning z0m p.logDegrees m.params.logBlowup
      (selectActiveCircuits m.circuits p.active).circuits
      (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
      p.preprocessedOpened).stage1 sys P pins
    rw [hp1]
    exact hS1
  · show FixedClaimsRel p.logDegrees (selectActivePrep m.prepIndices p.active).prepIndices _ z0 _
      (pinnedOpenings m.params.pinning z0m p.logDegrees m.params.logBlowup
        (selectActiveCircuits m.circuits p.active).circuits
        (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
        p.preprocessedOpened).prepOpt
    rw [hp1]
    exact hFix

/-! ## The claimed values of a shard -/

theorem restPinsN_nil : ∀ i : Nat, restPinsN .nil i = .nil
  | 0 => rfl
  | i + 1 => restPinsN_nil i

theorem nextPins_restPinsN_rel : ∀ (r : OpenedRound) (A : List (Array (Array GoldilocksExt3))),
    LRel ExtListListRel (openedRoundToList r) A →
      ∀ i, ExtListListRel (nextPins (restPinsN r i)) (A.getD i #[])
  | .nil, [], _, i => by
    rw [restPinsN_nil]
    cases i <;> exact trivial
  | .nil, _ :: _, h, _ => absurd h id
  | .cons _ _, [], h, _ => absurd h id
  | .cons _ _, _ :: _, h, 0 => h.1
  | .cons _ xs, _ :: Bs, h, i + 1 => nextPins_restPinsN_rel xs Bs h.2 i

/-- **The claimed values of a shard**: the mirror's claimed values of shard `i` are related to
CertiFRI's, for related batches of claimed values. -/
theorem pins_rel {r : OpenedRound} {A : Array (Array (Array GoldilocksExt3))} (h : RoundRel r A)
    (i : Nat) : ExtListListRel (nextPins (restPinsN r i)) (A.getD i #[]) := by
  rw [array_getD_toList]
  exact nextPins_restPinsN_rel r A.toList h i

/-! ## The runnable checks -/

/-- The runnable input checks of one shard: `inputLayoutOk` on the mirror's PCS arguments,
CertiFRI's pinned claims and CertiFRI's opening proof, and `openedBytesOk` on the mirror's opening
proof. -/
structure MirrorInputShard (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) (i : Nat) (p : StarkWire.ShardProof)
    (P : Wire.ShardProof) : Prop where
  inputLayout : inputLayoutOk (mirrorShardArgs m mb i p) S.fri (shardClaims k S a i P)
    P.openingProof = true
  openedBytes : openedBytesOk p.openingProof = true

/-- **All runnable checks on the decoded objects**: `MirrorRunnableAt`, and `MirrorInputShard`
for every shard. -/
structure MirrorRunnableFullAtQ (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop where
  base : MirrorRunnableAtQ qlog k m S mb a
  inputs : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    MirrorInputShard k m S mb a i p P

/-- **All runnable checks on the decoded objects**: `MirrorRunnableAt`, and `MirrorInputShard`
for every shard. -/
structure MirrorRunnableFullAt (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop where
  base : MirrorRunnableAt k m S mb a
  inputs : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    MirrorInputShard k m S mb a i p P

theorem MirrorRunnableFullAt.toQ {k : Key} {m : SysKey} {S : System Goldilocks Digest}
    {mb : StarkWire.BatchProof} {a : PinnedBatch} (h : MirrorRunnableFullAt k m S mb a) :
    MirrorRunnableFullAtQ Stark.quotientLog k m S mb a :=
  ⟨h.base.toQ, h.inputs⟩

/-- **All runnable checks of the bytes `kb`, `pb` under the decoded key `k`**:
`MirrorRunnableFullAt` on the mirror's decoded key and batch and CertiFRI's decoded pinned batch
and system. -/
def MirrorRunnableFullQ (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat) (kb pb : ByteArray)
    (k : Key) : Prop :=
  ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
    MirrorRunnableFullAtQ qlog k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a

/-- **All runnable checks of the bytes `kb`, `pb` under the decoded key `k`**:
`MirrorRunnableFullAt` on the mirror's decoded key and batch and CertiFRI's decoded pinned batch
and system. -/
def MirrorRunnableFull (kb pb : ByteArray) (k : Key) : Prop :=
  ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
    MirrorRunnableFullAt k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a

theorem MirrorRunnableFull.toQ {kb pb : ByteArray} {k : Key} (h : MirrorRunnableFull kb pb k) :
    MirrorRunnableFullQ Stark.quotientLog kb pb k :=
  fun a S ha hS => (h a S ha hS).toQ

theorem mirrorRunnable_of_full {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {kb pb : ByteArray}
    {k : Key} (h : MirrorRunnableFullQ qlog kb pb k) : MirrorRunnableQ qlog kb pb k :=
  fun a S ha hS => (h a S ha hS).base

/-! ## The batch -/

/-- **The PCS tail of every shard from the mirror and the runnable checks.** -/
theorem mirrorPcsTail_of_runnable {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hrun : MirrorRunnableFullQ qlog kb pb k) : MirrorPcsTail kb pb k := by
  intro a S ha hS i p P hp hP'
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
  have hr := hrun a S ha hS
  obtain ⟨hz0, -, -, hch⟩ := pinnedFiatShamir_of_bytes kb pb hk hS hsys1 hba1 hrelB
    hr.base.checks.firstSize hr.base.checks.pinnedSize hbch'
  rw [← hbeq] at hch hz0
  have hch2 : ChallengerRel
      { input := (batchChallenges (readSystem (ofBytes kb.data.toList)).val
          (readBatchProof 1 (ofBytes pb.data.toList)).val.headers
          (readBatchProof 1 (ofBytes pb.data.toList)).val.messages
          (readBatchProof 1 (ofBytes pb.data.toList)).val.pinned).input, output := .nil }
      (lcOf (v6BatchInit k) S a).2.2 := by
    unfold lcOf zOf
    exact hch
  have hz0' : ExtRel (batchChallenges (readSystem (ofBytes kb.data.toList)).val
      (readBatchProof 1 (ofBytes pb.data.toList)).val.headers
      (readBatchProof 1 (ofBytes pb.data.toList)).val.messages
      (readBatchProof 1 (ofBytes pb.data.toList)).val.pinned).z0 (zOf (v6BatchInit k) S a).1 := by
    unfold zOf
    exact hz0
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  have hs := hr.base.checks.shards i p P hp hP'
  have hq := hr.base.pcs i p P hp hP'
  have hin := hr.inputs i p P hp hP'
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
  have hrank : OptIdxRanked 0 (readSystem (ofBytes kb.data.toList)).val.prepIndices :=
    (readSystem_sound _ hsys1).2.2.2.2.2.1.prepIndices_ranked
  exact pcsTail_of_shard hrel (decodeKey_check hk) hS hrank hfixed hp1 hok hPrel hch2 hsh
    hs.bufSize hz0' (pins_rel hrelB.2 i) hs.shape hpins hfa hs.mirrorShape
    (claimsShapeOk_of_layoutWith hs.shape hfixed hpins hfa hs.layout) hq.layout hin.inputLayout
    hin.openedBytes _

/-- **CertiFRI's pinned byte-level verifier from the mirror and runnable checks.** If the mirror's
root verifier accepts `kb`, `cb`, `pb`, CertiFRI decodes `kb` to a key `k` passing `Pinned.keyOk`
and the runnable checks `MirrorRunnableFull` pass, then `Pinned.verifyBatchBytesPinned kb cb pb`
accepts. -/
theorem verifyBatchBytesPinned_of_mirrorRunnable
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : MirrorRunnableFull kb pb k) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true := by
  rw [Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned_eq_q]
  exact verifyBatchBytesPinnedQ_of_mirrorTail hacc hk hkey hunseg hwt (mirrorRunnable_of_full hrun.toQ)
    (mirrorPcsTail_of_runnable hacc hk hkey hrun.toQ)

/-- **The recursion entry's mirror and runnable checks give CertiFRI's pinned verifier.** As
`verifyBatchBytesPinned_of_mirrorRunnable`, for an accepting run of `verifyMultiStarkProofPure sd
cd`; the two public digests are the mirror's packed BLAKE3 digests of the key and claims bytes. -/
theorem verifyBatchBytesPinned_of_recursionEntry_mirrorRunnable
    {sd cd : Digest32Words} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyMultiStarkProofPure sd cd
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : MirrorRunnableFull kb pb k) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd := by
  obtain ⟨hs, hcl, -⟩ := verifyMultiStarkProofWithFloor_eq_one_iff.1 hacc
  exact ⟨verifyBatchBytesPinned_of_mirrorRunnable (recursionEntry_mirrorAccepts hacc) hk hkey
    hunseg hwt hrun, hs, hcl⟩

/-- **A child the aggregator's mirror accepts passes CertiFRI's pinned verifier**, given the
runnable checks. As `verifyBatchBytesPinned_of_mirrorRunnable`, for an accepting
`aggrVerifyChildBytes`; the child's key bytes hash to the expected key digest. -/
theorem verifyBatchBytesPinned_of_aggrChild_mirrorRunnable
    {kind : Nat} {ixvmVkDigest selfVkDigest : Digest32Words} {kb cb pb : ByteArray} {k : Key}
    (hacc : aggrVerifyChildBytes kind ixvmVkDigest selfVkDigest
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : MirrorRunnableFull kb pb k) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) =
        childVkDigest kind ixvmVkDigest selfVkDigest := by
  rw [aggrVerifyChildBytes_eq_entry] at hacc
  obtain ⟨hpinned, hs, -⟩ :=
    verifyBatchBytesPinned_of_recursionEntry_mirrorRunnable hacc hk hkey hunseg hwt hrun
  exact ⟨hpinned, hs⟩

/-- `verifyBatchBytesPinned_of_mirrorRunnable` for `Pinned.verifyBatchBytesPinnedQ qlog`: the
runtime checks with the shape check `shapeOkWith qlog` give CertiFRI's verifier with the same
shape check. -/
theorem verifyBatchBytesPinnedQ_of_mirrorRunnable {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : MirrorRunnableFullQ qlog kb pb k) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedQ qlog kb cb
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true :=
  verifyBatchBytesPinnedQ_of_mirrorTail hacc hk hkey hunseg hwt (mirrorRunnable_of_full hrun)
    (mirrorPcsTail_of_runnable hacc hk hkey hrun)

/-- **A child the aggregator's mirror accepts passes CertiFRI's pinned verifier without the
quotient-domain bound**, given the runtime checks with the weak shape check. -/
theorem verifyBatchBytesPinnedWeak_of_aggrChild_mirrorRunnable
    {kind : Nat} {ixvmVkDigest selfVkDigest : Digest32Words} {kb cb pb : ByteArray} {k : Key}
    (hacc : aggrVerifyChildBytes kind ixvmVkDigest selfVkDigest
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : MirrorRunnableFullQ (fun _ => 0) kb pb k) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak kb cb pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) =
        childVkDigest kind ixvmVkDigest selfVkDigest := by
  rw [aggrVerifyChildBytes_eq_entry] at hacc
  obtain ⟨hs, hcl, -⟩ := verifyMultiStarkProofWithFloor_eq_one_iff.1 hacc
  exact ⟨verifyBatchBytesPinnedQ_of_mirrorRunnable (qlog := fun _ => 0)
    (recursionEntry_mirrorAccepts hacc) hk hkey hunseg hwt hrun, hs⟩

end WireBridge

namespace WireBridge

open StarkWire CompressWrapPure

/-! ## Non-vacuity

`inputLayoutOk_ex` and `openedBytesOk_ex` (`WireBridge.PcsInput`) exhibit instances of the two
runnable checks `MirrorInputShard` adds. `pinnedOpenings_some_ex` exhibits an accepted
`pinnedOpenings` under pinning with a fixed round, the case `fixedClaimsRel_of_pinned` covers
beyond `fixedClaimsRel_none`. -/

/-- `pinnedOpenings` accepts under pinning with a fixed round: no active circuit, empty stage-1
and fixed rounds, and `z₀ = 1`. -/
theorem pinnedOpenings_some_ex :
    (pinnedOpenings 1 extOne .nil 1 .nil .nil .nil .nil (.somePreprocessed .nil)).ok = 1 := by
  decide

end WireBridge
