import IxCCAiur.Compression.Oracle.Wb.MmcsG
import IxCCAiur.Compression.Oracle.Wb.CoreSpecG
import IxCCAiur.Compression.Oracle.Wb.TranscriptG
import IxCCAiur.Compression.Oracle.Wb.AcceptG
import IxCCAiur.Compression.Oracle.Wb.StructG
import IxCCAiur.Compression.Oracle.Wb.EntryBuffersG
import IxCCAiur.Compression.Oracle.Wb.PcsBridgeRunG
import IxCCAiur.Compression.Oracle.Wb.PcsInputCommitG
import IxCCAiur.Compression.Oracle.Wb.FixedChildDomainG
import IxCCAiur.Compression.Oracle.Wb.MirrorStrictG
import IxCCAiur.Compression.Oracle.CallsLog
import IxCCAiur.Compression.WireBridge.ChildWeak

/-! # Oracle-Parametric `ChildWeak` and Closed `CallsLog` Completeness (`WireBridgeG.ChildWeak`)

Lifts the public `WireBridge.ChildWeak` surface (Sections 1–7) from concrete keyed BLAKE3 to an
arbitrary byte-level oracle `G : CompressWrapPureG.ByteOracleFn`, and instantiates
`Oracle.CallsLog.PinnedRosAgreeHookG` via `WireBridgeG.MirrorStrict.mirrorRosAgreeG_of_pinnedWith`
to close `Oracle.CallsLog`'s child query-coverage and `twoKeyEntryRecSystemWeakM` acceptance
theorems unconditionally.

All hash-free helpers are reused directly from `WireBridge.ChildWeak`, and the oracle-parametric
shard-level lemmas (`shapeOkWeak_of_verifyShardG`, `shardMirrorShapeOk_of_verifyShardG`,
`zetaOk_of_verifyShardG`) are reused directly from `WireBridgeG.FixedChild`. All declarations carry
explicit binders (zero section `variable`s). Standard axioms only
(`[propext, Classical.choice, Quot.sound]`).

## Contents

1. **Row 11 buffer predicates and unconditional Rows 5 & 13 mirror lemmas:**
   `shardBuffersOkG`, `challengerBuffersAtOkG`, `challengerBuffersOkG` (with `_keyedDigest`
   identities), `rows5_13_unconditional_of_rootG`, `restDerivedBQG_weak_of_buffers`,
   `challengerBuffersOkG_of_sizeLt`, and `restDerivedBQG_weak_of_sizeLt`.
2. **Oracle-parametric `ChildWeak` headlines:**
   `verifyBatchBytesPinnedWeakOf_of_childAcceptedG` (matching the exact signature of
   `ChildWeakBridgeG G`), `childAccepted_rows5_13_unconditionalG`,
   `verifyBatchBytesPinnedWeakOf_of_childAccepted_buffersG`,
   `verifyBatchBytesPinnedWeakOf_of_childAccepted_sizeLtG`,
   `verifyBatchBytesPinnedWeakOf_of_childAccepted_streamsFitG`, and
   `recursiveChildGatesG_of_childAcceptedG_closed`.
3. **Unconditional `Oracle.CallsLog` closure:**
   `pinnedRosAgreeHookG_closed`, `batchRosHookG_closed`,
   `aggrVerifyChildBytesGWithLog_covers_closed`,
   `verifyBatchBytesCoreGWithLog_covers_closed`,
   `runG_covers_pinnedBatchCheckWeakQueries_closed`,
   `verifyBatchWithFloorGWithLog_covers_of_fixedAccepted_closed`,
   `twoKeyEntryRecSystemWeakM_accepts_aggr_closed`,
   `twoKeyEntryRecSystemWeakM_accepts_vm_closed`,
   `twoKeyEntryRecSystemWeakM_accepts_vm_of_fixedTrace_closed`, and
   `twoKeyEntryRecSystemWeakM_accepts_vm_of_runGTrace_closed`.
-/

set_option autoImplicit false

namespace WireBridgeG.ChildWeak

open StarkWire CompressWrapPure CompressWrapSpec CompressWrapPureG RecursionEntryPure WireBridge
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle
  Cryptix.CertiFRI.P3.Encoding
open Cryptix.CertiFRI.Exec.Stark (FixedTrace)
open Cryptix.CertiFRI.Oracle (Log)
open Cryptix.CertiFRI.Oracle.OracleComp (Outcome)
open Cryptix.CertiFRI.P3.ByteLinkPinned (pinnedBatchOf)
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed (keyWith)
open CallsLogBase (oracleTraceToLog aggrVerifyChildBytesGWithLog
  verifyBatchBytesCoreGWithLog verifyBatchWithFloorGWithLog)
open Ix.Cert.MultiStark.Pinned (aiurProfile aiurProfile_keyWith keyOk keyOk_checks
  keyHasUnsegmentedRom batchPolicyOk proofMessagesBytes)
open Ix.Cert.MultiStark.FixedTables (programKeyBoundsOk)
open Ix.Cert.MultiStark.KeyBounds (tensorKeyOk claimLenOk)
open Ix.Cert.Aggr.Recursion (CallsLogged ByteNode)
open Ix.Cert.Aggr.RecursionPinned (twoKeySetup)
open Ix.Cert.Aggr.RecursionIx (IsAggrNode IsVmNode)
open Ix.Cert.Aggr.RecursionPcdDepth (entryClaimOk)
open Ix.Cert.Aggr.FixedCheckM (pinnedBatchCheckWeakQueries twoKeyEntryRecSystemWeakM)

open private WireBridge.cw_readBatchProof_bytesOk WireBridge.cw_pinningPointOk_of_pinnedOpenings
  from IxCCAiur.Compression.WireBridge.ChildWeak

/-! ## Section 1: Row 11 Buffer Bounds and Unconditional Rows 5 & 13 Lemmas -/

/-- Oracle-parameterized `WireBridge.shardBuffersOk`: per-shard challenger buffer bounds (the
second-message buffer and the PCS transcript buffer both fit within `1024 * 2^64` bytes). -/
def shardBuffersOkG (G : ByteOracleFn) (k : Key) (S : System Goldilocks Digest) (a : PinnedBatch)
    (i : Nat) (P : Wire.ShardProof) : Bool :=
  decide (((challengerOf .v6Batch G).observeAll (shardStateG G k S a i)
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    && pcsBufferOk (mainChallenges (challengerOf .v6Batch G) (shardStateG G k S a i) P).state
      S.fri (WireBridgeG.shardClaimsG G k S a i P) P.openingProof

theorem shardBuffersOkG_keyedDigest (k : Key) (S : System Goldilocks Digest) (a : PinnedBatch)
    (i : Nat) (P : Wire.ShardProof) :
    shardBuffersOkG Encoding.keyedDigest k S a i P = shardBuffersOk k S a i P :=
  rfl

/-- Oracle-parameterized `WireBridge.challengerBuffersAtOk`: isolates the four Row 11 challenger
buffer bounds (`firstSize`, `pinnedSize`, and per-shard `shardSize` and `pcsBufferOk`). -/
def challengerBuffersAtOkG (G : ByteOracleFn) (k : Key) (S : System Goldilocks Digest)
    (a : PinnedBatch) : Bool :=
  decide (((challengerOf .v6Batch G).observeAll (v6BatchInit k)
      (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64)
    && decide (((challengerOf .v6Batch G).observeAll (zOfG G (v6BatchInit k) S a).2
      (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64)
    && (List.range a.batch.proofs.size).all fun i =>
      match a.batch.proofs[i]? with
      | some P => shardBuffersOkG G k S a i P
      | none => false

theorem challengerBuffersAtOkG_keyedDigest (k : Key) (S : System Goldilocks Digest)
    (a : PinnedBatch) :
    challengerBuffersAtOkG Encoding.keyedDigest k S a = challengerBuffersAtOk k S a :=
  rfl

/-- Oracle-parameterized `WireBridge.challengerBuffersOk`: the four Row 11 challenger buffer bounds
on decoded proof bytes `pb` under key `k`, returning `false` when decoding fails. -/
def challengerBuffersOkG (G : ByteOracleFn) (pb : ByteArray) (k : Key) : Bool :=
  match decodeBatchPinned pb, k.toPinnedSystem with
  | some a, some S => challengerBuffersAtOkG G k S a
  | _, _ => false

theorem challengerBuffersOkG_keyedDigest (pb : ByteArray) (k : Key) :
    challengerBuffersOkG Encoding.keyedDigest pb k = challengerBuffersOk pb k :=
  rfl

/-- **Unconditional Rows 5 & 13 mirror lemmas (zero Row 11 buffer bounds):** from accepting
`verifyRootBytesWithFloorG G 1`, `decodeKey kb = some k`, and `Pinned.keyOk k = true` alone, the
batch decodes to `a` and `k.toPinnedSystem = some S` with matching shard count, and every shard
satisfies `Stark.shapeOkWith (fun _ => 0) S P = true`, `shardMirrorShapeOk`, `witnessBytesOk`,
`openedBytesOk`, and mirror `pinningPointOk` (lifts `WireBridge.rows5_13_unconditional_of_root` to
arbitrary `G`). -/
theorem rows5_13_unconditional_of_rootG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : keyOk k = true) :
    ∃ (a : PinnedBatch) (S : System Goldilocks Digest),
      decodeBatchPinned pb = some a ∧
      k.toPinnedSystem = some S ∧
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length =
        a.batch.proofs.size ∧
      ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
        (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? =
          some p →
        a.batch.proofs[i]? = some P →
        Stark.shapeOkWith (fun _ => 0) S P = true ∧
        shardMirrorShapeOk (readSystem (ofBytes kb.data.toList)).val p = true ∧
        witnessBytesOk p.openingProof = true ∧
        openedBytesOk p.openingProof = true ∧
        CompressWrapPure.pinningPointOk
          (batchChallengesG G (readSystem (ofBytes kb.data.toList)).val
            (readBatchProof 1 (ofBytes pb.data.toList)).val.headers
            (readBatchProof 1 (ofBytes pb.data.toList)).val.messages
            (readBatchProof 1 (ofBytes pb.data.toList)).val.pinned).z0
          p.logDegrees (readSystem (ofBytes kb.data.toList)).val.params.logBlowup = 1 := by
  obtain ⟨hpin, -, S, hS, -, -, -, -, -⟩ := keyOk_checks hkey
  obtain ⟨hrel, -, hpb, -⟩ := Struct.verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := Struct.verifyRootBytesWithFloorG_canonical G hacc
  rw [hp1] at hcan
  obtain ⟨a, ha, hrelB⟩ := hpb hpin hcan
  obtain ⟨hsys1, hba1, hvb, -⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hba1 hvb
  obtain ⟨-, -, hplen, -, -, hshs⟩ := verifyBatchWithFloorG_parts G hvb
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  have hrank : OptIdxRanked 0 (readSystem (ofBytes kb.data.toList)).val.prepIndices :=
    (readSystem_sound _ hsys1).2.2.2.2.2.1.prepIndices_ranked
  have htr : ∀ c, (readSystem (ofBytes kb.data.toList)).val.prepCommit = .someCommit c →
      rankedCount (readSystem (ofBytes kb.data.toList)).val.prepIndices ≠ 0 := by
    intro c hc
    have htr0 := readSystem_trailer (ofBytes kb.data.toList) hsys1
    rw [hc] at htr0
    exact rankedCount_of_trailerOk htr0
  have hbytesAll := WireBridge.cw_readBatchProof_bytesOk hba1
  have hlenEq : (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length =
      a.batch.proofs.size := by
    rw [hrelB.1.2.2.length_eq, Array.length_toList]
  refine ⟨a, S, ha, hS, hlenEq, fun i p P hp hP => ?_⟩
  have hip : i < (shardProofListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length :=
    (List.getElem?_eq_some_iff.mp hp).1
  have hih : i < (shardHeaderListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length := by
    rw [← shardHeaderListLen_eq, ← hplen, shardProofListLen_eq]; exact hip
  have hok := verifyShardsG_at G _ _ _ _ _ _ _ _ _ hne0 i _ _ (List.getElem?_eq_getElem hih) hp
  rw [Nat.zero_add] at hok
  obtain ⟨P', hP1, hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  rw [Array.getElem?_toList, hP] at hP1
  cases hP1
  obtain ⟨-, hfa⟩ := pins_fixedActive_of_rootG G hacc hk hkey ha hS i p P hp hP
  have hshape : Stark.shapeOkWith (fun _ => 0) S P = true :=
    FixedChild.shapeOkWeak_of_verifyShardG G hrel hS (decodeKey_check hk) hkey hrank htr hok
      hPrel hfa
  have hmshape : shardMirrorShapeOk (readSystem (ofBytes kb.data.toList)).val p = true :=
    FixedChild.shardMirrorShapeOk_of_verifyShardG G hrel hkey hok
  obtain ⟨hwit, hopen⟩ := hbytesAll p (List.mem_of_getElem? hp)
  have hpinMirror : CompressWrapPure.pinningPointOk
      (batchChallengesG G (readSystem (ofBytes kb.data.toList)).val
        (readBatchProof 1 (ofBytes pb.data.toList)).val.headers
        (readBatchProof 1 (ofBytes pb.data.toList)).val.messages
        (readBatchProof 1 (ofBytes pb.data.toList)).val.pinned).z0
      p.logDegrees (readSystem (ofBytes kb.data.toList)).val.params.logBlowup = 1 := by
    have hsa := CoreSpec.verifyShardG_core_sound G hok
    have hpo1 := hsa.pinned_openings_ok
    rw [hp1] at hpo1
    exact WireBridge.cw_pinningPointOk_of_pinnedOpenings hpo1
  exact ⟨hshape, hmshape, hwit, hopen, hpinMirror⟩

/-- **Derive `restDerivedBQG (fun _ => 0)` from mirror root acceptance and `challengerBuffersOkG`:**
discharges every Row 5 and Row 13 conjunct (`Stark.shapeOkWeak`, `zetaOk`, `pinningPointOk`,
`shardMirrorShapeOk`, `witnessBytesOk`, `openedBytesOk`, and matching shard count), retaining only
the four Row 11 challenger buffer bounds (lifts `WireBridge.restDerivedBQ_weak_of_buffers` to
arbitrary `G`). -/
theorem restDerivedBQG_weak_of_buffers (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (hbufs : challengerBuffersOkG G pb k = true) :
    FixedChild.restDerivedBQG (fun _ => 0) G kb pb k = true := by
  obtain ⟨hpin, -, S, hS, -, -, -, -, -⟩ := keyOk_checks hkey
  obtain ⟨hrel, -, hpb, -⟩ := Struct.verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := Struct.verifyRootBytesWithFloorG_canonical G hacc
  rw [hp1] at hcan
  obtain ⟨a, ha, hrelB⟩ := hpb hpin hcan
  obtain ⟨hsys1, hba1, hvb, -⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hba1 hvb
  obtain ⟨-, hn65, hplen, hbch, -, hshs⟩ := verifyBatchWithFloorG_parts G hvb
  obtain ⟨-, hbeq⟩ := batchChallengesG_pinned G hp1 hbch
  have hbch' := hbch
  rw [hbeq] at hbch'
  unfold challengerBuffersOkG at hbufs
  rw [ha, hS] at hbufs
  unfold challengerBuffersAtOkG at hbufs
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hbufs
  obtain ⟨⟨hfirst, hpinned⟩, hshardBufs⟩ := hbufs
  obtain ⟨hz0, -, -, hch⟩ := pinnedFiatShamirG_of_bytes G kb pb hk hS hsys1 hba1 hrelB
    hfirst hpinned hbch'
  rw [← hbeq] at hch hz0
  have hch2 : ChallengerRel
      { input := (batchChallengesG G (readSystem (ofBytes kb.data.toList)).val
          (readBatchProof 1 (ofBytes pb.data.toList)).val.headers
          (readBatchProof 1 (ofBytes pb.data.toList)).val.messages
          (readBatchProof 1 (ofBytes pb.data.toList)).val.pinned).input, output := .nil }
      (lcOfG G (v6BatchInit k) S a).2.2 := hch
  have hz0' : ExtRel (batchChallengesG G (readSystem (ofBytes kb.data.toList)).val
      (readBatchProof 1 (ofBytes pb.data.toList)).val.headers
      (readBatchProof 1 (ofBytes pb.data.toList)).val.messages
      (readBatchProof 1 (ofBytes pb.data.toList)).val.pinned).z0
      (zOfG G (v6BatchInit k) S a).1 := hz0
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  obtain ⟨a', S', ha', hS', hlenEq, hall⟩ := rows5_13_unconditional_of_rootG G hacc hk hkey
  cases Option.some.inj (ha'.symm.trans ha)
  cases Option.some.inj (hS'.symm.trans hS)
  unfold FixedChild.restDerivedBQG
  rw [ha, hS]
  unfold FixedChild.restDerivedAtBQG
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨hfirst, hpinned⟩, hlenEq⟩, fun i hi => ?_⟩
  have hp : (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? =
      some ((shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]'hi) :=
    List.getElem?_eq_getElem hi
  set p := (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]'hi
  obtain ⟨P, hP1, hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  have hP : a.batch.proofs[i]? = some P := by
    rw [← Array.getElem?_toList]; exact hP1
  change (match (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]?,
      a.batch.proofs[i]? with
    | some p, some P => FixedChild.shardCoreBQG (fun _ => 0) G k
        (readSystem (ofBytes kb.data.toList)).val S a i p P
    | _, _ => false) = true
  simp only [hp, hP]
  have hsb := hshardBufs i (hlenEq ▸ hi)
  simp only [hP, shardBuffersOkG, Bool.and_eq_true, decide_eq_true_eq] at hsb
  obtain ⟨hbuf, hpcsBuf⟩ := hsb
  have hih : i < (shardHeaderListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length := by
    rw [← shardHeaderListLen_eq, ← hplen, shardProofListLen_eq]; exact hi
  have hok := verifyShardsG_at G _ _ _ _ _ _ _ _ _ hne0 i _ _ (List.getElem?_eq_getElem hih) hp
  rw [Nat.zero_add] at hok
  have hsh : i < 2 ^ 32 := by
    have := shardHeaderListLen_eq (readBatchProof 1 (ofBytes pb.data.toList)).val.headers
    omega
  obtain ⟨hshape, hmshape, hwit, hopen, hpinMirror⟩ := hall i p P hp hP
  have hcount : (activeIndices P.active).length ≤ P.logDegrees.size := by
    unfold Stark.shapeOkWith at hshape
    simp only [Bool.and_eq_true, beq_iff_eq] at hshape
    omega
  have hzeta : zetaOk P
      (mainChallenges (challengerOf .v6Batch G) (shardStateG G k S a i) P).zeta = true :=
    FixedChild.zetaOk_of_verifyShardG G hok hPrel hch2 hsh hbuf hcount
  have hpp : Cryptix.CertiFRI.Stark.pinningPointOk S.fri.logBlowup P
      (zOfG G (v6BatchInit k) S a).1 = true := by
    have hlbEq : S.fri.logBlowup = (readSystem (ofBytes kb.data.toList)).val.params.logBlowup := by
      rw [toPinnedSystem_fri hS, hrel.1.1]; rfl
    rw [hlbEq]
    exact pinningPointOk_bridge hz0' (lrel_eq hPrel.2.2.2.2.2.1) hcount hpinMirror
  unfold FixedChild.shardCoreBQG
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨hbuf, hshape⟩, hzeta⟩, hpp⟩, hmshape⟩, hwit⟩, hpcsBuf⟩, hopen⟩

/-- **Row 11 challenger buffer bounds from 40-bit key and proof lengths:** mirror root acceptance,
`kb.size < 2 ^ 40`, `pb.size < 2 ^ 40`, and key checks imply `challengerBuffersOkG G pb k = true`
(no bound on `cb.size` is needed; lifts `WireBridge.challengerBuffersOk_of_sizeLt` to arbitrary
`G`). -/
theorem challengerBuffersOkG_of_sizeLt (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (hbounds : programKeyBoundsOk kb = true) :
    challengerBuffersOkG G pb k = true := by
  obtain ⟨-, -, S₀, hS₀, -, -, hadm, -, -⟩ := keyOk_checks hkey
  have hfixed : S₀.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  obtain ⟨a, S, ha, hS, hlenEq, hall⟩ := rows5_13_unconditional_of_rootG G hacc hk hkey
  cases Option.some.inj (hS.symm.trans hS₀)
  have hfit := Oracle.CallsLog.streamsFit_of_key_proof_lt hkb hpb
  have hfirst := EntryBuffers.firstSize_of_streamsFitG G hk hS₀ ha hfit
  have hpinned := EntryBuffers.pinnedSize_of_streamsFitG G hk hS₀ ha hfit
  have htb : tensorKeyOk S₀ 3 = true := by
    simpa only [programKeyBoundsOk, hk, hS₀] using hbounds
  unfold challengerBuffersOkG
  rw [ha, hS₀]
  unfold challengerBuffersAtOkG
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨hfirst, hpinned⟩, fun i hi => ?_⟩
  have hP : a.batch.proofs[i]? = some (a.batch.proofs[i]'hi) := Array.getElem?_eq_getElem hi
  set P := a.batch.proofs[i]'hi
  have hiM : i < (shardProofListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length := hlenEq.symm ▸ hi
  have hp : (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? =
      some ((shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]'hiM) :=
    List.getElem?_eq_getElem hiM
  set p := (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]'hiM
  simp only [hP, shardBuffersOkG, Bool.and_eq_true, decide_eq_true_eq]
  have hshape := (hall i p P hp hP).1
  obtain ⟨hpins, -⟩ := pins_fixedActive_of_rootG G hacc hk hkey ha hS₀ i p P hp hP
  have hbuf := EntryBuffers.shardSize_of_streamsFitG G i hk hS₀ ha (Array.mem_of_getElem? hP) hfit
  have htc : tensorCapOk S₀.fri (claimShape (WireBridgeG.shardClaimsG G k S₀ a i P)) = true :=
    MirrorStrict.tensorCap_of_boundsG G hacc hk hkey ha hS₀ htb hp hP hshape
  have hpcsBuf := EntryBuffers.pcsBufferOk_of_streamsFitG G hk hS₀ ha hP hfit hshape hfixed
    hpins htc
  exact ⟨hbuf, hpcsBuf⟩

/-- **Derive `restDerivedBQG (fun _ => 0)` from 40-bit key and proof lengths:** mirror root
acceptance, `kb.size < 2 ^ 40`, `pb.size < 2 ^ 40`, and key checks discharge every batch-level and
per-shard obligation of `restDerivedBQG (fun _ => 0)` (lifts `WireBridge.restDerivedBQ_weak_of_sizeLt`
to arbitrary `G`). -/
theorem restDerivedBQG_weak_of_sizeLt (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (hbounds : programKeyBoundsOk kb = true) :
    FixedChild.restDerivedBQG (fun _ => 0) G kb pb k = true :=
  restDerivedBQG_weak_of_buffers G hacc hk hkey
    (challengerBuffersOkG_of_sizeLt G hacc hkb hpb hk hkey hbounds)

/-! ## Section 2: `ChildWeak` Headlines (Arbitrary `G`) -/

/-- **A child accepted by `aggrVerifyChildBytesG G` passes `verifyBatchBytesPinnedWeakOf G`**
given `restDerivedBQG (fun _ => 0)` (lifts `WireBridge.verifyBatchBytesPinnedWeak_of_childAccepted`
to arbitrary `G`; matches `ChildWeakBridgeG G` verbatim). -/
theorem verifyBatchBytesPinnedWeakOf_of_childAcceptedG (G : ByteOracleFn)
    {dV dA : Digest32Words} {kb cb pb : ByteArray} {k : Cryptix.CertiFRI.P3.Wire.Key} {len : Nat}
    (hacc : ∃ kind : Nat, aggrVerifyChildBytesG G kind dV dA
      (CompressWrapSpec.ofUInt8List kb.data.toList)
      (CompressWrapSpec.ofUInt8List cb.data.toList)
      (CompressWrapSpec.ofUInt8List pb.data.toList) = 1)
    (hone : (AggregatePure.aggrOnlyClaim (readClaims (WireBridge.ofBytes cb.data.toList)).val).ok = 1)
    (hlen : u64ListLen
      (AggregatePure.aggrOnlyClaim (readClaims (WireBridge.ofBytes cb.data.toList)).val).claim =
      len)
    (hk : Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k)
    (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : WireBridge.keyRowWeightsMirrorOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true)
    (hclaim : Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true)
    (hrest : WireBridgeG.FixedChild.restDerivedBQG (fun _ => 0) G kb pb k = true) :
    WireBridgeG.FixedChild.verifyBatchBytesPinnedWeakOf G kb cb pb = true := by
  obtain ⟨kind, hchild⟩ := hacc
  simp only [← ofBytes_eq_ofUInt8List] at hchild
  have hroot := (EntryBuffers.aggrVerifyChildBytesG_mirrorAccepts G hchild).2
  obtain ⟨hrel, -, -, -⟩ := Struct.verifyRootBytesWithFloorG_decoders G hroot hk
  have hcl := claimsAtMostOneOk_of_onlyClaim hrel hone hlen hclaim
  have h : MirrorStrict.verifyRootBytesStrictDerivedWeakG G 0 0 0 0 0 0 0 0
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w0
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w1
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w2
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w3
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w4
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w5
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w6
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w7
      kb cb pb = true := by
    simp only [MirrorStrict.verifyRootBytesStrictDerivedWeakG,
      MirrorStrict.verifyRootBytesStrictDerivedQG, MirrorStrict.restDerivedBQG,
      hk, hroot, hcl, hrest, beq_self_eq_true, Bool.and_self]
  exact MirrorStrict.verifyBatchBytesPinnedWeakOf_of_strictDerivedG G h hk hkey hunseg hwt hbounds

/-- **Unconditional Rows 5 & 13 mirror lemmas for an aggregator-accepted child** (lifts
`WireBridge.childAccepted_rows5_13_unconditional` to arbitrary `G`). -/
theorem childAccepted_rows5_13_unconditionalG (G : ByteOracleFn) {dV dA : Digest32Words}
    {kb cb pb : ByteArray} {k : Key}
    (hacc : ∃ kind : Nat, aggrVerifyChildBytesG G kind dV dA (ofUInt8List kb.data.toList)
      (ofUInt8List cb.data.toList) (ofUInt8List pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : keyOk k = true) :
    ∃ (a : PinnedBatch) (S : System Goldilocks Digest),
      decodeBatchPinned pb = some a ∧
      k.toPinnedSystem = some S ∧
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length =
        a.batch.proofs.size ∧
      ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
        (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? =
          some p →
        a.batch.proofs[i]? = some P →
        Stark.shapeOkWith (fun _ => 0) S P = true ∧
        shardMirrorShapeOk (readSystem (ofBytes kb.data.toList)).val p = true ∧
        witnessBytesOk p.openingProof = true ∧
        openedBytesOk p.openingProof = true ∧
        CompressWrapPure.pinningPointOk
          (batchChallengesG G (readSystem (ofBytes kb.data.toList)).val
            (readBatchProof 1 (ofBytes pb.data.toList)).val.headers
            (readBatchProof 1 (ofBytes pb.data.toList)).val.messages
            (readBatchProof 1 (ofBytes pb.data.toList)).val.pinned).z0
          p.logDegrees (readSystem (ofBytes kb.data.toList)).val.params.logBlowup = 1 := by
  obtain ⟨kind, hchild⟩ := hacc
  simp only [← ofBytes_eq_ofUInt8List] at hchild
  exact rows5_13_unconditional_of_rootG G
    (EntryBuffers.aggrVerifyChildBytesG_mirrorAccepts G hchild).2 hk hkey

/-- **A child accepted by `aggrVerifyChildBytesG G` passes `verifyBatchBytesPinnedWeakOf G`**
with Rows 5 & 13 discharged, retaining only `challengerBuffersOkG G pb k = true` (lifts
`WireBridge.verifyBatchBytesPinnedWeak_of_childAccepted_buffers` to arbitrary `G`). -/
theorem verifyBatchBytesPinnedWeakOf_of_childAccepted_buffersG (G : ByteOracleFn)
    {dV dA : Digest32Words} {kb cb pb : ByteArray} {k : Key} {len : Nat}
    (hacc : ∃ kind : Nat, aggrVerifyChildBytesG G kind dV dA (ofUInt8List kb.data.toList)
      (ofUInt8List cb.data.toList) (ofUInt8List pb.data.toList) = 1)
    (hone : (AggregatePure.aggrOnlyClaim (readClaims (ofBytes cb.data.toList)).val).ok = 1)
    (hlen : u64ListLen
      (AggregatePure.aggrOnlyClaim (readClaims (ofBytes cb.data.toList)).val).claim = len)
    (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (hunseg : keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hbounds : programKeyBoundsOk kb = true)
    (hclaim : claimLenOk k len = true)
    (hbufs : challengerBuffersOkG G pb k = true) :
    FixedChild.verifyBatchBytesPinnedWeakOf G kb cb pb = true := by
  obtain ⟨kind, hchild⟩ := hacc
  have hchild' : aggrVerifyChildBytesG G kind dV dA (ofBytes kb.data.toList)
      (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 := by
    simpa only [ofBytes_eq_ofUInt8List] using hchild
  have hroot := (EntryBuffers.aggrVerifyChildBytesG_mirrorAccepts G hchild').2
  exact verifyBatchBytesPinnedWeakOf_of_childAcceptedG G ⟨kind, hchild⟩ hone hlen hk hkey hunseg
    hwt hbounds hclaim (restDerivedBQG_weak_of_buffers G hroot hk hkey hbufs)

/-- **A child accepted by `aggrVerifyChildBytesG G` passes `verifyBatchBytesPinnedWeakOf G`**
with `restDerivedBQG (fun _ => 0)` discharged completely from `kb.size < 2 ^ 40` and
`pb.size < 2 ^ 40` (no bound on `cb.size` is needed; lifts
`WireBridge.verifyBatchBytesPinnedWeak_of_childAccepted_sizeLt` to arbitrary `G`). -/
theorem verifyBatchBytesPinnedWeakOf_of_childAccepted_sizeLtG (G : ByteOracleFn)
    {dV dA : Digest32Words} {kb cb pb : ByteArray} {k : Key} {len : Nat}
    (hacc : ∃ kind : Nat, aggrVerifyChildBytesG G kind dV dA (ofUInt8List kb.data.toList)
      (ofUInt8List cb.data.toList) (ofUInt8List pb.data.toList) = 1)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hone : (AggregatePure.aggrOnlyClaim (readClaims (ofBytes cb.data.toList)).val).ok = 1)
    (hlen : u64ListLen
      (AggregatePure.aggrOnlyClaim (readClaims (ofBytes cb.data.toList)).val).claim = len)
    (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (hunseg : keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hbounds : programKeyBoundsOk kb = true)
    (hclaim : claimLenOk k len = true) :
    FixedChild.verifyBatchBytesPinnedWeakOf G kb cb pb = true := by
  obtain ⟨kind, hchild⟩ := hacc
  have hchild' : aggrVerifyChildBytesG G kind dV dA (ofBytes kb.data.toList)
      (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 := by
    simpa only [ofBytes_eq_ofUInt8List] using hchild
  have hrest := Oracle.CallsLog.restDerivedBQG_weak_of_aggrChildG G hk hkey hbounds hchild' hkb hpb
  exact verifyBatchBytesPinnedWeakOf_of_childAcceptedG G ⟨kind, hchild⟩ hone hlen hk hkey hunseg
    hwt hbounds hclaim hrest

/-- **A child accepted by `aggrVerifyChildBytesG G` passes `verifyBatchBytesPinnedWeakOf G`**
with `restDerivedBQG (fun _ => 0)` discharged from `VerifierEntries.streamsFit` (lifts
`WireBridge.verifyBatchBytesPinnedWeak_of_childAccepted_streamsFit` to arbitrary `G`). -/
theorem verifyBatchBytesPinnedWeakOf_of_childAccepted_streamsFitG (G : ByteOracleFn)
    {dV dA : Digest32Words} {kb cb pb : ByteArray} {k : Key} {len : Nat}
    (hacc : ∃ kind : Nat, aggrVerifyChildBytesG G kind dV dA (ofUInt8List kb.data.toList)
      (ofUInt8List cb.data.toList) (ofUInt8List pb.data.toList) = 1)
    (hfit : VerifierEntries.streamsFit (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = true)
    (hone : (AggregatePure.aggrOnlyClaim (readClaims (ofBytes cb.data.toList)).val).ok = 1)
    (hlen : u64ListLen
      (AggregatePure.aggrOnlyClaim (readClaims (ofBytes cb.data.toList)).val).claim = len)
    (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (hunseg : keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hbounds : programKeyBoundsOk kb = true)
    (hclaim : claimLenOk k len = true) :
    FixedChild.verifyBatchBytesPinnedWeakOf G kb cb pb = true := by
  simp only [VerifierEntries.streamsFit, Bool.and_eq_true] at hfit
  have hkb : kb.size < 2 ^ 40 := by
    have h1 := ((VerifierEntries.inputFits_iff _).mp hfit.1.1).1
    simpa only [byteListLen_ofBytes, Array.length_toList, ByteArray.size] using h1
  have hpb : pb.size < 2 ^ 40 := by
    have h2 := ((VerifierEntries.inputFits_iff _).mp hfit.2).1
    simpa only [byteListLen_ofBytes, Array.length_toList, ByteArray.size] using h2
  exact verifyBatchBytesPinnedWeakOf_of_childAccepted_sizeLtG G hacc hkb hpb hone hlen hk hkey
    hunseg hwt hbounds hclaim

private theorem u64ListLen_of_u64ListRel : ∀ {xs : U64List} {ys : List Goldilocks},
    U64ListRel xs ys → u64ListLen xs = ys.length
  | .nil, [], _ => rfl
  | .nil, _ :: _, h => absurd h id
  | .cons _ _, [], h => absurd h id
  | .cons _ xr, _ :: yr, ⟨_, hr⟩ => by
    simp only [u64ListLen, List.length_cons, u64ListLen_of_u64ListRel hr]; omega

/-- **Closed `FixedChild.recursiveChildGatesG_of_childAcceptedG`:** discharges `hChildWeak`
unconditionally via `verifyBatchBytesPinnedWeakOf_of_childAccepted_sizeLtG`, recovering the
single-claim 18-word check directly from `BoundClaimG`. -/
theorem recursiveChildGatesG_of_childAcceptedG_closed (G : ByteOracleFn)
    {vkA k c p : ByteArray} {ixvmDig ad od : Digest32Words}
    {kA kV : Key} {rootA : Digest} {idxA : Nat}
    (hdecA : decodeKey vkA = some kA) (hrA : kA.preprocessedCommit = some #[rootA])
    (haggr : IsAggrNode kA kV (vkA, c, p))
    (hacc : aggrVerifyChildBytesG G 1 ixvmDig (FixedChild.keyDigestG vkA.data.toList)
      (ofBytes k.data.toList) (ofBytes c.data.toList) (ofBytes p.data.toList) = 1)
    (hcsize : c.size = 160) (hclaim : FixedChild.BoundClaimG idxA (k, c, p) ad od)
    (hvkSize : vkA.size < 2 ^ 40)
    (hkeyA : keyOk kA = true) (hunsegA : keyHasUnsegmentedRom kA = false)
    (hwtA : keyRowWeightsMirrorOk kA = true)
    (hboundsA : programKeyBoundsOk vkA = true)
    (hclaimLen : claimLenOk kA 18 = true) :
    FixedChild.ByteCollision [ofBytes k.data.toList, ofBytes vkA.data.toList] ∨
      FixedChild.RecursiveChildGatesG G kA kV idxA vkA ad od (k, c, p) := by
  by_cases hkeq : k = vkA
  · subst hkeq
    refine FixedChild.recursiveChildGatesG_of_childAcceptedG hdecA hrA haggr hacc hcsize hclaim
      fun hacc' hp => ?_
    have hroot := (EntryBuffers.aggrVerifyChildBytesG_mirrorAccepts G hacc').2
    obtain ⟨-, ⟨cs, hcsDec, hcsRel⟩, -, -⟩ := Struct.verifyRootBytesWithFloorG_decoders G hroot hdecA
    obtain ⟨a, b, ⟨row, hrowDec, hrowWords⟩, -, -⟩ := hclaim
    cases Option.some.inj (hcsDec.symm.trans hrowDec)
    cases hrc : (readClaims (ofBytes c.data.toList)).val with
    | nil => rw [hrc] at hcsRel; exact absurd hcsRel id
    | cons w wr =>
      cases wr with
      | cons _ _ => rw [hrc] at hcsRel; exact absurd hcsRel.2 id
      | nil =>
        rw [hrc] at hcsRel
        have hrowLen : row.toList.length = 18 := by
          have := congrArg List.length hrowWords
          rw [List.length_map, (Ix.Cert.ProgramBridge.claimFpOf_digestPair_layout idxA a b).1] at this
          exact this
        have hone : (AggregatePure.aggrOnlyClaim (readClaims (ofBytes c.data.toList)).val).ok = 1 := by
          simp [hrc, AggregatePure.aggrOnlyClaim]
        have hlen : u64ListLen
            (AggregatePure.aggrOnlyClaim (readClaims (ofBytes c.data.toList)).val).claim = 18 := by
          simpa [hrc, AggregatePure.aggrOnlyClaim, hrowLen] using
            u64ListLen_of_u64ListRel hcsRel.1
        have haccU : aggrVerifyChildBytesG G 1 ixvmDig (FixedChild.keyDigestG k.data.toList)
            (ofUInt8List k.data.toList) (ofUInt8List c.data.toList)
            (ofUInt8List p.data.toList) = 1 := by
          simpa only [← ofBytes_eq_ofUInt8List] using hacc'
        exact verifyBatchBytesPinnedWeakOf_of_childAccepted_sizeLtG G ⟨1, haccU⟩ hvkSize hp
          hone hlen hdecA hkeyA hunsegA hwtA hboundsA hclaimLen
  · exact .inl (FixedChild.keyDigestG_eq_of_ne_gives_collision
      (by simpa [FixedChild.keyDigestG, childVkDigest] using
        (EntryBuffers.aggrVerifyChildBytesG_mirrorAccepts G hacc).1) hkeq)

/-! ## Section 3: Unconditional `Oracle.CallsLog` Closure -/

/-- Unconditional instantiation of `Oracle.CallsLog.PinnedRosAgreeHookG` via
`WireBridgeG.MirrorStrict.mirrorRosAgreeG_of_pinnedWith`. -/
theorem pinnedRosAgreeHookG_closed (G : ByteOracleFn)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat} :
    Oracle.CallsLog.PinnedRosAgreeHookG G qlog :=
  fun hacc hpin hlb hlf hnq hn hsd hlay hz hz0 hsh hfixed hpins hLD hS2 hQ hF hS1 hFix =>
    MirrorStrict.mirrorRosAgreeG_of_pinnedWith G hacc hpin hlb hlf hnq hn hsd hlay hz hz0
      (qlog := qlog) hsh hfixed hpins hLD hS2 hQ hF hS1 hFix

/-- Unconditional per-batch reduced-opening hook `Oracle.CallsLog.BatchRosHookG`. -/
theorem batchRosHookG_closed (G : ByteOracleFn)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {k : Key} {S : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    {m : SysKey} {mb : StarkWire.BatchProof} {a : PinnedBatch} :
    Oracle.CallsLog.BatchRosHookG G qlog k S m mb a :=
  Oracle.CallsLog.pinnedRosAgreeHookG_toBatch (pinnedRosAgreeHookG_closed G) k S m mb a

/-- **Unconditional child-verifier query coverage** (no `BatchRosHookG` parameter). -/
theorem aggrVerifyChildBytesGWithLog_covers_closed (G : ByteOracleFn) {kind : Nat}
    {ixvmVkDigest selfVkDigest : Digest32Words}
    {P : Profile} {k : Key} {S : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {a : PinnedBatch}
    {kb cb pb : ByteArray}
    (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (hbounds : programKeyBoundsOk kb = true)
    (hS : k.toPinnedSystem = some S) (ha : decodeBatchPinned pb = some a)
    (hma : P.multiArity = false)
    (hacc : aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40) :
    pinnedBatchCheckWeakQueries P k S G a ⊆
      (aggrVerifyChildBytesGWithLog G kind ixvmVkDigest selfVkDigest
        (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2.map
        Prod.fst :=
  Oracle.CallsLog.aggrVerifyChildBytesGWithLog_covers_of_childAccepted G hk hkey hbounds hS ha
    hma hacc hkb hpb (batchRosHookG_closed G)

/-- **Unconditional core byte-level verifier query coverage** (no `BatchRosHookG` parameter). -/
theorem verifyBatchBytesCoreGWithLog_covers_closed (G : ByteOracleFn)
    {P : Profile} {k : Key} {S : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {a : PinnedBatch}
    {kb cb pb : ByteArray}
    (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (hbounds : programKeyBoundsOk kb = true)
    (hS : k.toPinnedSystem = some S) (ha : decodeBatchPinned pb = some a)
    (hma : P.multiArity = false)
    (hacc : verifyBatchBytesCoreG G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40) :
    pinnedBatchCheckWeakQueries P k S G a ⊆
      (verifyBatchBytesCoreGWithLog G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
        (ofBytes pb.data.toList)).2.map Prod.fst :=
  Oracle.CallsLog.verifyBatchBytesCoreGWithLog_covers_of_accepted G hk hkey hbounds hS ha hma
    hacc hkb hpb (batchRosHookG_closed G)

/-- **Unconditional fixed-key leaf query coverage over `RunG`** (no `BatchRosHookG` parameter). -/
theorem runG_covers_pinnedBatchCheckWeakQueries_closed (G : ByteOracleFn)
    {P : Profile} {k : Key} {S : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {a : PinnedBatch}
    {kb cb pb : ByteArray}
    (r : FixedChild.RunG G kb cb pb)
    (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (hbounds : programKeyBoundsOk kb = true)
    (hS : k.toPinnedSystem = some S) (ha : decodeBatchPinned pb = some a)
    (hma : P.multiArity = false) :
    pinnedBatchCheckWeakQueries P k S G a ⊆ (Oracle.CallsLog.runGTrace G kb pb).map Prod.fst :=
  Oracle.CallsLog.runG_covers_pinnedBatchCheckWeakQueries G r hk hkey hbounds hS ha hma
    (batchRosHookG_closed G)

/-- **Unconditional fixed-key leaf query coverage over `verifyBatchWithFloorGWithLog G 1`**
(no `BatchRosHookG` parameter). -/
theorem verifyBatchWithFloorGWithLog_covers_of_fixedAccepted_closed (G : ByteOracleFn)
    {P : Profile} {k : Key} {S : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {a : PinnedBatch}
    {kb cb pb : ByteArray}
    (r : FixedChild.RunG G kb cb pb)
    (hok : (verifyBatchWithFloorG G 1 (WireBridge.FixedChild.sys kb)
      (WireBridge.FixedChild.proof pb)).ok = 1)
    (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (hbounds : programKeyBoundsOk kb = true)
    (hS : k.toPinnedSystem = some S) (ha : decodeBatchPinned pb = some a)
    (hma : P.multiArity = false) :
    pinnedBatchCheckWeakQueries P k S G a ⊆
      (verifyBatchWithFloorGWithLog G 1 (WireBridge.FixedChild.sys kb)
        (WireBridge.FixedChild.proof pb)).2.map Prod.fst :=
  Oracle.CallsLog.verifyBatchWithFloorGWithLog_covers_of_fixedAccepted G r hok hk hkey hbounds hS
    ha hma (batchRosHookG_closed G)

private theorem weak_profile_and_policy_of_family {G : ByteOracleFn}
    {k₀ : Key} {d : Digest} {c : ByteNode}
    (hdec : decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hvk : c.1 = encodeKey (keyWith k₀ d))
    (hkey : keyOk k₀ = true)
    (hweak0 : FixedChild.verifyBatchBytesPinnedWeakOf G c.1 c.2.1 c.2.2 = true) :
    (aiurProfile k₀).verifyBytesPinnedWeakOf G c.1 c.2.1 (proofMessagesBytes c.2.2) c.2.2 = true ∧
      batchPolicyOk k₀ (proofMessagesBytes c.2.2) c.2.2 = true := by
  have hkc : decodeKey c.1 = some (keyWith k₀ d) := by rw [hvk]; exact hdec
  obtain ⟨-, -, _, -, hbs, -, -, -, -⟩ := keyOk_checks hkey
  have hprof : aiurProfile (keyWith k₀ d) = aiurProfile k₀ := aiurProfile_keyWith hbs d
  exact ⟨hprof ▸ FixedChild.verifyBatchBytesPinnedWeakOf_to_profile hkc hweak0,
    batchPolicyOk_keyWith k₀ d _ _ ▸
      FixedChild.verifyBatchBytesPinnedWeakOf_to_batchPolicy hkc hweak0⟩

/-- **Closed aggregation-child acceptance in `twoKeyEntryRecSystemWeakM`:** combines
`verifyBatchBytesPinnedWeakOf_of_childAccepted_sizeLtG`,
`Oracle.CallsLog.twoKeyEntryRecSystemWeakM_accepts_aggr_of_trace`, and `batchRosHookG_closed`.
Requires no `BatchRosHookG`, `verifyBytesPinnedWeakOf`, or `batchPolicyOk` hypothesis. -/
theorem twoKeyEntryRecSystemWeakM_accepts_aggr_closed (G : ByteOracleFn)
    {PV : Profile} {kA kV : Key} {rootA : Digest}
    {sysA sysV : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {idxA : Nat}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hdecA : ∀ e, decodeKey (encodeKey (keyWith kA e)) = some (keyWith kA e))
    (hsysA : ∀ e, (keyWith kA e).toPinnedSystem = some (sysA.withFixedCommit e))
    {l₀ l : Log ByteAns} {tr : OracleTrace} {k : Digest × Digest} {c : ByteNode}
    {kind : Nat} {ixvmVkDigest selfVkDigest : Digest32Words} {len : Nat}
    (hsetup : Outcome (twoKeySetup sysA TA sysV TV) [] k l₀) (hpre : l₀ <+: l)
    (hvk : c.1 = encodeKey (keyWith kA k.1))
    (hrootA : kA.preprocessedCommit = some #[rootA])
    (hkeyA : keyOk kA = true)
    (hunsegA : keyHasUnsegmentedRom kA = false)
    (hwtA : keyRowWeightsMirrorOk kA = true)
    (htbA : tensorKeyOk sysA 3 = true)
    (hclaimA : claimLenOk kA len = true)
    (hkb : c.1.size < 2 ^ 40) (hpb : c.2.2.size < 2 ^ 40)
    (hone : (AggregatePure.aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).ok = 1)
    (hlen : u64ListLen
      (AggregatePure.aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).claim = len)
    (hacc : aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest
      (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList) = 1)
    (hsub : ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind ixvmVkDigest selfVkDigest
      (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList)).2,
      e ∈ tr)
    (hG : ∀ x y, l.dlookup x = some y → G x = y)
    (hlogged : CallsLogged (oracleTraceToLog tr) l)
    (hentry : entryClaimOk idxA c = true) :
    Outcome ((twoKeyEntryRecSystemWeakM (aiurProfile kA) PV kA kV proofMessagesBytes
      sysA sysV TA TV idxA children calls).verifier.verifyM c) l true l := by
  have hkc : decodeKey c.1 = some (keyWith kA k.1) := by rw [hvk]; exact hdecA k.1
  have hkeyAd : keyOk (keyWith kA k.1) = true := keyOk_family hrootA hkeyA k.1
  have hbounds : programKeyBoundsOk c.1 = true := by
    rw [hvk]; exact Oracle.CallsLog.programKeyBoundsOk_encodeKey_keyWith hdecA hsysA htbA k.1
  have haccU : aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest
      (ofUInt8List c.1.data.toList) (ofUInt8List c.2.1.data.toList)
      (ofUInt8List c.2.2.data.toList) = 1 := by
    simpa only [← ofBytes_eq_ofUInt8List] using hacc
  have hweak0 := verifyBatchBytesPinnedWeakOf_of_childAccepted_sizeLtG G ⟨kind, haccU⟩ hkb hpb
    hone hlen hkc hkeyAd (by rw [keyHasUnsegmentedRom_keyWith]; exact hunsegA)
    (by rw [keyRowWeightsMirrorOk_keyWith]; exact hwtA) hbounds hclaimA
  obtain ⟨hweak, hpol⟩ := weak_profile_and_policy_of_family (hdecA k.1) hvk hkeyA hweak0
  exact Oracle.CallsLog.twoKeyEntryRecSystemWeakM_accepts_aggr_of_trace G hdecA hsysA hsetup hpre
    hvk hkeyAd htbA (Oracle.CallsLog.aiurProfile_multiArity_eq_false hkeyA) hkb hpb hacc
    (batchRosHookG_closed G) hsub hG hlogged hweak hpol hentry

/-- **Closed IxVM-child acceptance in `twoKeyEntryRecSystemWeakM`** (via
`aggrVerifyChildBytesG G kind` and `IsVmNode`): combines
`verifyBatchBytesPinnedWeakOf_of_childAccepted_sizeLtG`,
`Oracle.CallsLog.twoKeyEntryRecSystemWeakM_accepts_vm_of_trace`, and `batchRosHookG_closed`. -/
theorem twoKeyEntryRecSystemWeakM_accepts_vm_closed (G : ByteOracleFn)
    {PA : Profile} {kA kV : Key} {rootV : Digest}
    {sysA sysV : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {idxA : Nat}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hdecV : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hsysV : ∀ e, (keyWith kV e).toPinnedSystem = some (sysV.withFixedCommit e))
    {l₀ l : Log ByteAns} {tr : OracleTrace} {k : Digest × Digest} {c : ByteNode}
    {kind : Nat} {ixvmVkDigest selfVkDigest : Digest32Words} {len : Nat}
    (hsetup : Outcome (twoKeySetup sysA TA sysV TV) [] k l₀) (hpre : l₀ <+: l)
    (hvm : IsVmNode kA kV c) (hvk : c.1 = encodeKey (keyWith kV k.2))
    (hrootV : kV.preprocessedCommit = some #[rootV])
    (hkeyV : keyOk kV = true)
    (hunsegV : keyHasUnsegmentedRom kV = false)
    (hwtV : keyRowWeightsMirrorOk kV = true)
    (htbV : tensorKeyOk sysV 3 = true)
    (hclaimV : claimLenOk kV len = true)
    (hkb : c.1.size < 2 ^ 40) (hpb : c.2.2.size < 2 ^ 40)
    (hone : (AggregatePure.aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).ok = 1)
    (hlen : u64ListLen
      (AggregatePure.aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).claim = len)
    (hacc : aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest
      (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList) = 1)
    (hsub : ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind ixvmVkDigest selfVkDigest
      (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList)).2,
      e ∈ tr)
    (hG : ∀ x y, l.dlookup x = some y → G x = y)
    (hlogged : CallsLogged (oracleTraceToLog tr) l) :
    Outcome ((twoKeyEntryRecSystemWeakM PA (aiurProfile kV) kA kV proofMessagesBytes
      sysA sysV TA TV idxA children calls).verifier.verifyM c) l true l := by
  have hkc : decodeKey c.1 = some (keyWith kV k.2) := by rw [hvk]; exact hdecV k.2
  have hkeyVd : keyOk (keyWith kV k.2) = true := keyOk_family hrootV hkeyV k.2
  have hbounds : programKeyBoundsOk c.1 = true := by
    rw [hvk]; exact Oracle.CallsLog.programKeyBoundsOk_encodeKey_keyWith hdecV hsysV htbV k.2
  have haccU : aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest
      (ofUInt8List c.1.data.toList) (ofUInt8List c.2.1.data.toList)
      (ofUInt8List c.2.2.data.toList) = 1 := by
    simpa only [← ofBytes_eq_ofUInt8List] using hacc
  have hweak0 := verifyBatchBytesPinnedWeakOf_of_childAccepted_sizeLtG G ⟨kind, haccU⟩ hkb hpb
    hone hlen hkc hkeyVd (by rw [keyHasUnsegmentedRom_keyWith]; exact hunsegV)
    (by rw [keyRowWeightsMirrorOk_keyWith]; exact hwtV) hbounds hclaimV
  obtain ⟨hweak, hpol⟩ := weak_profile_and_policy_of_family (hdecV k.2) hvk hkeyV hweak0
  exact Oracle.CallsLog.twoKeyEntryRecSystemWeakM_accepts_vm_of_trace G hdecV hsysV hsetup hpre
    hvm hvk hkeyVd htbV (Oracle.CallsLog.aiurProfile_multiArity_eq_false hkeyV) hkb hpb hacc
    (batchRosHookG_closed G) hsub hG hlogged hweak hpol

/-- **Closed fixed-key IxVM-leaf acceptance in `twoKeyEntryRecSystemWeakM`** (via
`verifyBatchWithFloorG G 1`, `FixedChild.checkKey`, `FixedChild.acceptsG`, and `IsVmNode`):
combines `MirrorStrict.fixedChild_pinnedWeak_of_acceptsG`,
`Oracle.CallsLog.twoKeyEntryRecSystemWeakM_accepts_vm_of_fixedTrace`, and
`batchRosHookG_closed`. -/
theorem twoKeyEntryRecSystemWeakM_accepts_vm_of_fixedTrace_closed (G : ByteOracleFn)
    {PA : Profile} {kA kV : Key} {rootV : Digest}
    {sysA sysV : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {idxA : Nat}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hdecV : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hsysV : ∀ e, (keyWith kV e).toPinnedSystem = some (sysV.withFixedCommit e))
    {l₀ l : Log ByteAns} {tr : OracleTrace} {k : Digest × Digest} {c : ByteNode}
    (hsetup : Outcome (twoKeySetup sysA TA sysV TV) [] k l₀) (hpre : l₀ <+: l)
    (hvm : IsVmNode kA kV c) (hvk : c.1 = encodeKey (keyWith kV k.2))
    (hrootV : kV.preprocessedCommit = some #[rootV])
    (hcheckKey : WireBridge.FixedChild.checkKey c.1 = true)
    (hacc : FixedChild.acceptsG G c.1 c.2.1 c.2.2 = true)
    (hok : (verifyBatchWithFloorG G 1 (WireBridge.FixedChild.sys c.1)
      (WireBridge.FixedChild.proof c.2.2)).ok = 1)
    (hsub : ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 (WireBridge.FixedChild.sys c.1)
      (WireBridge.FixedChild.proof c.2.2)).2, e ∈ tr)
    (hG : ∀ x y, l.dlookup x = some y → G x = y)
    (hlogged : CallsLogged (oracleTraceToLog tr) l) :
    Outcome ((twoKeyEntryRecSystemWeakM PA (aiurProfile kV) kA kV proofMessagesBytes
      sysA sysV TA TV idxA children calls).verifier.verifyM c) l true l := by
  have hkc : decodeKey c.1 = some (keyWith kV k.2) := by rw [hvk]; exact hdecV k.2
  obtain ⟨_, k', -, hk', hchecks⟩ := WireBridge.FixedChild.checkKey_spec.mp hcheckKey
  cases Option.some.inj (hk'.symm.trans hkc)
  simp only [WireBridge.FixedChild.keyChecks, Bool.and_eq_true] at hchecks
  have hkeyVd : keyOk (keyWith kV k.2) = true := hchecks.1.1.1.1.1
  have htbV : tensorKeyOk sysV 3 = true := by
    have hb : programKeyBoundsOk c.1 = true := hchecks.1.2
    simp only [programKeyBoundsOk, hkc, hsysV k.2] at hb
    exact hb
  have hkeyV : keyOk kV = true := by
    rw [← keyWith_self hrootV, keyOk_keyWith kV rootV k.2]
    exact hkeyVd
  have hweak0 := MirrorStrict.fixedChild_pinnedWeak_of_acceptsG G hcheckKey hacc
  obtain ⟨hweak, hpol⟩ := weak_profile_and_policy_of_family (hdecV k.2) hvk hkeyV hweak0
  exact Oracle.CallsLog.twoKeyEntryRecSystemWeakM_accepts_vm_of_fixedTrace G hdecV hsysV hsetup
    hpre hvm hvk (FixedChild.runG_of_acceptsG hacc) hok hkeyVd htbV
    (Oracle.CallsLog.aiurProfile_multiArity_eq_false hkeyV) (batchRosHookG_closed G) hsub hG
    hlogged hweak hpol

/-- **Closed fixed-key IxVM-leaf acceptance in `twoKeyEntryRecSystemWeakM`** directly over
`Oracle.CallsLog.runGTrace` (no outer `verifyBatchWithFloorG` wrapper needed). -/
theorem twoKeyEntryRecSystemWeakM_accepts_vm_of_runGTrace_closed (G : ByteOracleFn)
    {PA : Profile} {kA kV : Key} {rootV : Digest}
    {sysA sysV : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {idxA : Nat}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hdecV : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hsysV : ∀ e, (keyWith kV e).toPinnedSystem = some (sysV.withFixedCommit e))
    {l₀ l : Log ByteAns} {tr : OracleTrace} {k : Digest × Digest} {c : ByteNode}
    (hsetup : Outcome (twoKeySetup sysA TA sysV TV) [] k l₀) (hpre : l₀ <+: l)
    (hvm : IsVmNode kA kV c) (hvk : c.1 = encodeKey (keyWith kV k.2))
    (hrootV : kV.preprocessedCommit = some #[rootV])
    (hcheckKey : WireBridge.FixedChild.checkKey c.1 = true)
    (hacc : FixedChild.acceptsG G c.1 c.2.1 c.2.2 = true)
    (hsub : ∀ e ∈ Oracle.CallsLog.runGTrace G c.1 c.2.2, e ∈ tr)
    (hG : ∀ x y, l.dlookup x = some y → G x = y)
    (hlogged : CallsLogged (oracleTraceToLog tr) l) :
    Outcome ((twoKeyEntryRecSystemWeakM PA (aiurProfile kV) kA kV proofMessagesBytes
      sysA sysV TA TV idxA children calls).verifier.verifyM c) l true l := by
  have hkc : decodeKey c.1 = some (keyWith kV k.2) := by rw [hvk]; exact hdecV k.2
  obtain ⟨_, k', -, hk', hchecks⟩ := WireBridge.FixedChild.checkKey_spec.mp hcheckKey
  cases Option.some.inj (hk'.symm.trans hkc)
  simp only [WireBridge.FixedChild.keyChecks, Bool.and_eq_true] at hchecks
  have hkeyVd : keyOk (keyWith kV k.2) = true := hchecks.1.1.1.1.1
  have htbV : tensorKeyOk sysV 3 = true := by
    have hb : programKeyBoundsOk c.1 = true := hchecks.1.2
    simp only [programKeyBoundsOk, hkc, hsysV k.2] at hb
    exact hb
  have hkeyV : keyOk kV = true := by
    rw [← keyWith_self hrootV, keyOk_keyWith kV rootV k.2]
    exact hkeyVd
  have hweak0 := MirrorStrict.fixedChild_pinnedWeak_of_acceptsG G hcheckKey hacc
  obtain ⟨hweak, hpol⟩ := weak_profile_and_policy_of_family (hdecV k.2) hvk hkeyV hweak0
  exact Oracle.CallsLog.twoKeyEntryRecSystemWeakM_accepts_vm_of_runGTrace G hdecV hsysV hsetup
    hpre hvm hvk (FixedChild.runG_of_acceptsG hacc) hkeyVd htbV
    (Oracle.CallsLog.aiurProfile_multiArity_eq_false hkeyV) (batchRosHookG_closed G) hsub hG
    hlogged hweak hpol

/-! ## Section 4: Axiom Locks -/

/-- info: 'WireBridgeG.ChildWeak.verifyBatchBytesPinnedWeakOf_of_childAcceptedG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytesPinnedWeakOf_of_childAcceptedG

/-- info: 'WireBridgeG.ChildWeak.verifyBatchBytesPinnedWeakOf_of_childAccepted_sizeLtG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytesPinnedWeakOf_of_childAccepted_sizeLtG

/-- info: 'WireBridgeG.ChildWeak.twoKeyEntryRecSystemWeakM_accepts_aggr_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoKeyEntryRecSystemWeakM_accepts_aggr_closed

/-- info: 'WireBridgeG.ChildWeak.twoKeyEntryRecSystemWeakM_accepts_vm_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoKeyEntryRecSystemWeakM_accepts_vm_closed

/-- info: 'WireBridgeG.ChildWeak.twoKeyEntryRecSystemWeakM_accepts_vm_of_fixedTrace_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoKeyEntryRecSystemWeakM_accepts_vm_of_fixedTrace_closed

end WireBridgeG.ChildWeak
