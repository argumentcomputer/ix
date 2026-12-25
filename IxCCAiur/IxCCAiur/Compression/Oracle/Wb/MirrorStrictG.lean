import IxCCAiur.Compression.Oracle.CompressWrapPureG
import IxCCAiur.Compression.Oracle.CompressWrapCoreSpecG
import IxCCAiur.Compression.Oracle.Wb.MmcsG
import IxCCAiur.Compression.Oracle.Wb.CoreSpecG
import IxCCAiur.Compression.Oracle.Wb.TranscriptG
import IxCCAiur.Compression.Oracle.Wb.AcceptG
import IxCCAiur.Compression.Oracle.Wb.StructG
import IxCCAiur.Compression.Oracle.Wb.EntryBuffersG
import IxCCAiur.Compression.Oracle.Wb.PcsBridgeRunG
import IxCCAiur.Compression.Oracle.Wb.PcsInputCommitG
import IxCCAiur.Compression.Oracle.Wb.FixedChildDomainG
import IxCCAiur.Compression.WireBridge.RosAgree
import IxCCAiur.Compression.WireBridge.PinnedRos
import IxCCAiur.Compression.WireBridge.MirrorToPinned
import IxCCAiur.Compression.WireBridge.MirrorClosed
import IxCCAiur.Compression.WireBridge.InputLayoutDerived
import IxCCAiur.Compression.WireBridge.MirrorFixture
import IxCCAiur.Compression.WireBridge.StrictEntry
import IxCCAiur.Compression.WireBridge.StrictKeyed
import IxCCAiur.Compression.WireBridge.StrictDerived

/-! # Oracle-Parametric `RosAgree`, `MirrorToPinned`, `MirrorClosed`, `InputLayoutDerived`, `MirrorFixture`, and `Strict*` (`WireBridgeG.MirrorStrict`)

Lifts every `.v6Batch`-oracle-touching declaration across `WireBridge.RosAgree`,
`WireBridge.PinnedRos`, `WireBridge.MirrorToPinned`, `WireBridge.MirrorClosed`,
`WireBridge.InputLayoutDerived`, `WireBridge.MirrorFixture`, `WireBridge.StrictEntry`,
`WireBridge.StrictKeyed`, and `WireBridge.StrictDerived` from concrete keyed BLAKE3 to an
arbitrary byte-level oracle `G : CompressWrapPureG.ByteOracleFn`
(`Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest`). Outer unkeyed `blake3HashBytes`
and `computeStatementDigest` checks remain concrete.

All hash-free definitions and lemmas are reused directly from `WireBridge.*`, and existing
oracle-parametric definitions and theorems from `WireBridgeG.*` (`Struct`, `CoreSpec`,
`EntryBuffers`, `AcceptG`, `PcsBridgeRun`, `PcsInputCommit`, `FixedChild`) are reused without
duplication. In addition, `fixedChildPcsRunBridgeG` closes `FixedChild.FixedChildPcsRunBridge`
for every `G`, giving unconditional weak and strong fixed-child acceptance theorems.

Every declaration takes `G : ByteOracleFn` as its explicit first parameter, with zero section
`variable`s.

## Contents

1. **Compatibility bridges:** conversions between `PcsInputCommit.ChalAgreeG` (transparent
   conjunction) and `PcsBridgeRun.ChalAgreeG` (structure), and between the matching agreement
   predicates, plus `keyedDigest` specialization helpers for `Struct.PcsArgs.*G` and `pcsBufferOkG`.
2. **Reduced-opening agreement (`WireBridge.RosAgree`, `WireBridge.PinnedRos`):**
   `PcsItemsAgreeG`, `mirrorRosAgreeG_of_items`, `pcsItemsAgreeG_of_pinnedWith`,
   `mirrorRosAgreeG_of_pinnedWith`, `mirrorRosAgreeG_of_pinned`, and `pcsQueriesAgreeWG_of_pinned`.
3. **Mirror to pinned (`WireBridge.MirrorToPinned`):** `MirrorPcsShardG`, `MirrorRunnableAtQG`,
   `MirrorRunnableAtG`, `MirrorPcsShardAgreeG`, `MirrorPcsAgreeAtG`, `MirrorRunnableQG`,
   `MirrorRunnableG`, `MirrorPcsAgreeG`, `PcsTailG`, `pcs_of_mirror_tailG`, `MirrorPcsTailAtG`,
   `MirrorPcsTailG`, `mirrorPcsTailG_of_agree`, `batchObligations_of_mirrorTailG`, and
   `verifyBatchBytesPinned{Of,QOf,WeakOf}_of_{mirrorTail,mirror,recursionEntry_mirror,aggrChild_mirror}G`.
4. **Closed mirror (`WireBridge.MirrorClosed`):** `pcsTailG_of_pinned`, `pcsTailG_of_shard`,
   `pcsRunOf_of_shardG`, `MirrorInputShardG`, `MirrorRunnableFullAtQG`, `MirrorRunnableFullAtG`,
   `MirrorRunnableFullQG`, `MirrorRunnableFullG`, `mirrorRunnableG_of_full`,
   `mirrorPcsTailG_of_runnable`, and
   `verifyBatchBytesPinned{Of,QOf,WeakOf}_of_{mirrorRunnable,recursionEntry_mirrorRunnable,aggrChild_mirrorRunnable}G`.
5. **Input layout derived (`WireBridge.InputLayoutDerived`):** `observeAll_ext_sizeG`,
   `widths_bound_of_pcsBufferOkG`, `batchLayoutOk_ofG`, `inputLayoutOk_of_shardG`, and
   `inputLayoutOk_of_rootG`.
6. **Boolean runnable bundle & fixture entry points (`WireBridge.MirrorFixture`):**
   `shardBQG`, `fullAtBQG`, `mirrorRunnableFullBQG`, `fullAt_of_bG`, `mirrorRunnableFull_of_bG`,
   `rootAcceptsG`, `entryAcceptsG`, `runnableG`, and `keyedDigest` specializations.
7. **Strict entry (`WireBridge.StrictEntry`):** `preambleClaimsOk_of_claimsAtMostOneG`,
   `restAtBQG`, `fullAtBG_eq`, `restRunnableBQG`, `verifyRootBytesStrictQG`,
   `verifyBatchBytesPinned{QOf,Of}_of_strictG`, and `strictAcceptsG`.
8. **Keyed strict entry (`WireBridge.StrictKeyed`):** `shardRestBQG`, `shardBG_eq`,
   `restKeyedAtBQG`, `restKeyedBQG`, `verifyRootBytesStrictKeyedQG`, `tensorCap_of_boundsG`,
   `verifyBatchBytesPinned{QOf,Of}_of_strictKeyedG`, and `strictKeyedAcceptsG`.
9. **Derived strict entry (`WireBridge.StrictDerived`):** `shardCoreBQG`, `shardRestBG_eq`,
   `restDerivedAtBQG`, `restDerivedBQG`, `verifyRootBytesStrictDerivedQG`,
   `verifyRootBytesStrictDerivedG`, `verifyRootBytesStrictDerivedWeakG`,
   `verifyBatchBytesPinned{QOf,Of,WeakOf}_of_strictDerivedG`, and `strictDerivedAcceptsG`.
10. **Fixed-child PCS-bridge closure:** `fixedChildPcsRunBridgeG`, `fixedChildPcsBridgeG`,
    `fixedChild_runG_pinned`, `fixedChild_pinnedWeak_of_acceptsG`,
    `fixedChild_pinned_of_domainG`, and `fixedChild_pinned_of_log23G`.
-/

set_option autoImplicit false

namespace WireBridgeG.MirrorStrict

open StarkWire CompressWrapPure CompressWrapSpec CompressWrapPureG RecursionEntryPure WireBridge
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

/-! ## Section 1: Compatibility Bridges and Helpers -/

/-- Convert transparent `PcsInputCommit.ChalAgreeG` to the structure `PcsBridgeRun.ChalAgreeG`. -/
theorem chalAgreeG_toRun (G : ByteOracleFn) {a : PcsArgs} {ch : TensorChallenges GoldilocksExt3}
    (h : PcsInputCommit.ChalAgreeG G a ch) : PcsBridgeRun.ChalAgreeG G a ch :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Convert the structure `PcsBridgeRun.ChalAgreeG` to transparent `PcsInputCommit.ChalAgreeG`. -/
theorem chalAgreeG_ofRun (G : ByteOracleFn) {a : PcsArgs} {ch : TensorChallenges GoldilocksExt3}
    (h : PcsBridgeRun.ChalAgreeG G a ch) : PcsInputCommit.ChalAgreeG G a ch :=
  ⟨h.col, h.open_, h.betas, h.indices, h.valid⟩

/-- `PcsInputCommit.ChalAgreeG` is logically equivalent to `PcsBridgeRun.ChalAgreeG`. -/
theorem chalAgreeG_iff_run (G : ByteOracleFn) (a : PcsArgs) (ch : TensorChallenges GoldilocksExt3) :
    PcsInputCommit.ChalAgreeG G a ch ↔ PcsBridgeRun.ChalAgreeG G a ch :=
  ⟨chalAgreeG_toRun G, chalAgreeG_ofRun G⟩

theorem pcsInputAgreeG_iff_run (G : ByteOracleFn) (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) :
    PcsInputCommit.PcsInputAgreeG G a params claims proof ↔
      PcsBridgeRun.PcsInputAgreeG G a params claims proof :=
  ⟨fun h ch hag => h ch (chalAgreeG_ofRun G hag),
   fun h ch hag => h ch (chalAgreeG_toRun G hag)⟩

theorem pcsQueriesAgreeG_iff_run (G : ByteOracleFn) (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) :
    PcsInputCommit.PcsQueriesAgreeG G a params claims proof ↔
      PcsBridgeRun.PcsQueriesAgreeG G a params claims proof :=
  ⟨fun h ch hag => h ch (chalAgreeG_ofRun G hag),
   fun h ch hag => h ch (chalAgreeG_toRun G hag)⟩

theorem pcsQueriesAgreeWG_iff_run (G : ByteOracleFn) (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) :
    PcsInputCommit.PcsQueriesAgreeWG G a params claims proof ↔
      PcsBridgeRun.PcsQueriesAgreeWG G a params claims proof :=
  ⟨fun h ch hag hw => h ch (chalAgreeG_ofRun G hag) hw,
   fun h ch hag hw => h ch (chalAgreeG_toRun G hag) hw⟩

theorem pcsCommitsAgreeG_iff_run (G : ByteOracleFn) (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) :
    PcsInputCommit.PcsCommitsAgreeG G a params claims proof ↔
      PcsBridgeRun.PcsCommitsAgreeG G a params claims proof :=
  ⟨fun h ch hag => h ch (chalAgreeG_ofRun G hag),
   fun h ch hag => h ch (chalAgreeG_toRun G hag)⟩

theorem pcsCommitsAgreeWG_iff_run (G : ByteOracleFn) (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) :
    PcsInputCommit.PcsCommitsAgreeWG G a params claims proof ↔
      PcsBridgeRun.PcsCommitsAgreeWG G a params claims proof :=
  ⟨fun h ch hag hw => h ch (chalAgreeG_ofRun G hag) hw,
   fun h ch hag hw => h ch (chalAgreeG_toRun G hag) hw⟩

theorem colWeightsG_keyedDigest (a : PcsArgs) :
    Struct.PcsArgs.colWeightsG Encoding.keyedDigest a = a.colWeights := by
  change CompressWrapPure.tensorWeights
      (EntryBuffers.pcsColResG Encoding.keyedDigest a).vals a.maxW = _
  rw [EntryBuffers.pcsColResG_keyedDigest]
  rfl

theorem openWeightsG_keyedDigest (a : PcsArgs) :
    Struct.PcsArgs.openWeightsG Encoding.keyedDigest a = a.openWeights := by
  change CompressWrapPure.tensorWeights
      (EntryBuffers.pcsOpenResG Encoding.keyedDigest a).vals a.maxOpen = _
  rw [EntryBuffers.pcsOpenResG_keyedDigest]
  rfl

theorem initBucketsG_keyedDigest (a : PcsArgs) :
    Struct.PcsArgs.initBucketsG Encoding.keyedDigest a = a.initBuckets := by
  simp only [Struct.PcsArgs.initBucketsG, PcsArgs.initBuckets, openWeightsG_keyedDigest]

theorem shardPcsArgsG_keyedDigest (m : SysKey) (p : StarkWire.ShardProof) (input : ByteList)
    (shard : Nat) (z0 : ExtGl) (pins : ExtGlListList) :
    Struct.shardPcsArgsG Encoding.keyedDigest m p input shard z0 pins =
      shardPcsArgs m p input shard z0 pins := by
  unfold Struct.shardPcsArgsG shardPcsArgs
  simp only [shardFiatShamirG_keyedDigest]

theorem mirrorShardArgsG_keyedDigest (m : SysKey) (mb : StarkWire.BatchProof) (i : Nat)
    (p : StarkWire.ShardProof) :
    Struct.mirrorShardArgsG Encoding.keyedDigest m mb i p = mirrorShardArgs m mb i p := by
  unfold Struct.mirrorShardArgsG mirrorShardArgs
  simp only [batchChallengesG_keyedDigest, shardPcsArgsG_keyedDigest]

/-- Oracle-parameterized alias of `WireBridge.pcsBufferOk`; equals `pcsBufferOk` for every `G`
because `observeAll` does not query the oracle. -/
abbrev pcsBufferOkG (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) : Bool :=
  decide (((ByteOracle.challengerOf .v6Batch G).observeAll s
      ((claimValues claims).toList.map Observation.ext)).input.size
    + 24 * proof.finalPoly.size + 8 * numRounds params (claimShape claims) + 80
      ≤ 1024 * 2 ^ 64)

theorem pcsBufferOkG_eq (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) :
    pcsBufferOkG G s params claims proof = pcsBufferOk s params claims proof := by
  apply Bool.eq_iff_iff.mpr
  rw [EntryBuffers.pcsBufferOk_eq_true_iff_G G, pcsBufferOkG, decide_eq_true_eq]

/-! ## Section 2: Reduced-Opening Agreement (`WireBridge.RosAgree`, `WireBridge.PinnedRos`) -/

/-- Oracle-parametric `WireBridge.PcsItemsAgree`: at every query whose batch openings the mirror
accepts under oracle `G` and for any column weights, CertiFRI's opening groups equal the mirror's
openings (`ItemsAgree`). -/
abbrev PcsItemsAgreeG (G : ByteOracleFn) (a : PcsArgs) (params : FriParams) (claims : PcsClaims)
    (proof : PcsProof) : Prop :=
  ∀ (boS1 boS2 boQ : BatchMultiOpening) (io3 : BatchMultiOpeningList) (p : U64List3),
    a.opening.inputOpenings = .cons boS1 (.cons boS2 (.cons boQ io3)) →
    PrepRows a.prepOpt io3 p →
  ∀ t, t < params.numQueries →
    (queryBuckets (rowsAt boS1.openedValues t) (rowsAt boS2.openedValues t)
      (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t) (Struct.PcsArgs.initBucketsG G a)
      (Struct.PcsArgs.colWeightsG G a) a.stage1 a.stage2 a.qOpened a.prepOpt a.prepIndices
      a.logDegrees a.logBlowup a.pinning).ok ≠ 0 →
  ∀ cw : List Fp3Model,
    ItemsAgree cw params.logBlowup (claimShape claims) (claimPoints claims) (claimValues claims)
      (queryRows proof t) a.zeta a.z0 (a.queryItemsAt cw boS1 boS2 boQ p t)

theorem pcsItemsAgreeG_keyedDigest_iff (a : PcsArgs) (params : FriParams) (claims : PcsClaims)
    (proof : PcsProof) :
    PcsItemsAgreeG Encoding.keyedDigest a params claims proof ↔
      PcsItemsAgree a params claims proof := by
  simp only [PcsItemsAgreeG, PcsItemsAgree, initBucketsG_keyedDigest, colWeightsG_keyedDigest]

/-- **`PcsInputCommit.MirrorRosAgreeG` from the agreement of the openings** (lifts
`WireBridge.mirrorRosAgree_of_items` to arbitrary `G`). -/
theorem mirrorRosAgreeG_of_items (G : ByteOracleFn) {a : PcsArgs} {params : FriParams}
    {claims : PcsClaims} {proof : PcsProof} (hacc : Struct.PcsArgs.AcceptsG G a)
    (hpin : a.pinning = 1) (hlb : params.logBlowup = a.logBlowup) (hlf : params.logFinalPolyLen = 0)
    (hnq : params.numQueries = a.numQueries)
    (hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax)
    (hsd : ShapeDegrees a.logDegrees (claimShape claims))
    (hlay : pcsLayoutOk a params claims = true)
    (hitems : PcsItemsAgreeG G a params claims proof) :
    PcsInputCommit.MirrorRosAgreeG G a params claims proof := by
  intro ch hag hw boS1 boS2 boQ io3 p hio hprep t ht hqb hfin b0 roRest hrb
  simp only [pcsLayoutOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    beq_iff_eq] at hlay
  obtain ⟨⟨⟨-, -⟩, hW⟩, hO⟩ := hlay
  obtain ⟨-, -, -, -, hgm33, -, -⟩ := EntryBuffers.pcsAcceptsG_spec G hacc
  set Wl := (extGlListToList (Struct.PcsArgs.openWeightsG G a)).map toF3 with hWldef
  set cw := (extGlListToList (Struct.PcsArgs.colWeightsG G a)).map toF3 with hcwdef
  have hWl : Wl = ch.schedule.openWeights.toList.map GoldilocksExt3.toModel := by
    rw [hWldef, Struct.PcsArgs.openWeightsG, tensorWeights_model _ ch.schedule.openChallenges.toList
      _ (map_toF3_of_lrel hag.2.1), hw.2, hO]
    rfl
  have hcw : cw = ch.schedule.colWeights.toList.map GoldilocksExt3.toModel := by
    rw [hcwdef, Struct.PcsArgs.colWeightsG, tensorWeights_model _ ch.schedule.colChallenges.toList _
      (map_toF3_of_lrel hag.1), hw.1, hW]
    rfl
  have hsorted := collectHeightsDesc_sorted a.logDegrees .nil a.logBlowup List.Pairwise.nil
  have hinit : BucketsOk Wl [] (Struct.PcsArgs.initBucketsG G a) :=
    bucketsOk_buildInitBuckets (Struct.PcsArgs.openWeightsG G a) a.heights
      (hsorted.imp fun h => Nat.ne_of_gt h)
  obtain ⟨hB, hheights⟩ := queryBuckets_spec Wl hqb hinit
  generalize hQB : queryBuckets (rowsAt boS1.openedValues t) (rowsAt boS2.openedValues t)
    (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t) (Struct.PcsArgs.initBucketsG G a)
    (Struct.PcsArgs.colWeightsG G a) a.stage1 a.stage2 a.qOpened a.prepOpt a.prepIndices
    a.logDegrees a.logBlowup a.pinning = qb at hqb hfin hrb hB hheights
  rw [show a.heightInfos = buildHeightInfos a.heights a.logBlowup a.zeta from rfl] at hfin hrb
  rw [show bucketHeights (Struct.PcsArgs.initBucketsG G a) = natListToList a.heights from
    bucketHeights_buildInitBuckets _ _] at hheights
  have hlenIdx : bitListListLen (Struct.PcsArgs.indicesG G a) = a.numQueries :=
    Struct.bitListListLen_sampleQueryIndicesG G _ _ _
  have hidxLen : ch.indices.toList.length = a.numQueries := by
    rw [← hag.2.2.2.1.length_eq]
    exact (len_bitListListToList _).trans hlenIdx
  have hbits : bitsAt (Struct.PcsArgs.indicesG G a) t =
      bitsOfNat a.logGmax (ch.indices.getD t 0 >>> (a.logGmax - a.logGmax)) := by
    rw [bitsAt_eq_bitsOfNat (lg := a.logGmax) (Struct.PcsArgs.indicesG G a) ch.indices.toList
      hag.2.2.2.1 hag.2.2.2.2 t (by omega), Nat.sub_self, Nat.shiftRight_zero]
    congr 1
    rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  rw [hbits, hpin] at hfin hrb
  have hmemH : ∀ h ∈ natListToList a.heights, ∃ ld ∈ natListToList a.logDegrees,
      h = ld + a.logBlowup := by
    intro h hh
    rcases mem_collectHeightsDesc_inv a.logDegrees .nil a.logBlowup h hh with hh | hh
    · simp [natListToList] at hh
    · exact hh
  have hmaxeq := logMaxHeight_eq hsd params.logBlowup
  rw [natListToList_heightsAll] at hmaxeq
  have hle : ∀ h ∈ natListToList a.heights, h ≤ a.logGmax := by
    intro h hh
    obtain ⟨ld, hld, rfl⟩ := hmemH h hh
    rw [← hn, hmaxeq, hlb]
    exact WireBridge.le_foldr_max_of_mem (List.mem_map_of_mem hld)
  have hfr := finalizeBuckets_spec a.zeta a.z0 a.logBlowup a.logGmax (ch.indices.getD t 0)
    (by omega) a.heights _ a.logGmax hheights hsorted hle le_rfl hfin
  rw [hrb] at hfr
  have hne : natListToList a.logDegrees ≠ [] := by
    intro h0
    have hh0 : natListToList a.heights = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro h hh
      obtain ⟨ld, hld, -⟩ := hmemH h hh
      rw [h0] at hld
      cases hld
    rw [hh0] at hheights
    have hbl := hfr.length_eq
    unfold bucketHeights at hheights
    rw [List.map_eq_nil_iff] at hheights
    rw [hheights] at hbl
    simp [rollBucketListToList] at hbl
  have htop : logMaxHeight params.logBlowup (claimShape claims) ∈ bucketHeights qb.buckets := by
    rw [hheights, hmaxeq, hlb]
    obtain ⟨y, hy, hyeq⟩ := List.mem_map.mp
      (foldr_max_mem _ (by simpa using hne) :
        ((natListToList a.logDegrees).map (· + a.logBlowup)).foldr max 0 ∈
          (natListToList a.logDegrees).map (· + a.logBlowup))
    rw [← hyeq]
    exact (mem_collectHeightsDesc a.logDegrees .nil a.logBlowup).2 y hy
  have hrange : ∀ h ∈ bucketHeights qb.buckets, params.logBlowup ≤ h ∧
      h ≤ logMaxHeight params.logBlowup (claimShape claims) := by
    intro h hh
    rw [hheights] at hh
    refine ⟨?_, by rw [hn]; exact hle h hh⟩
    obtain ⟨ld, -, rfl⟩ := hmemH h hh
    omega
  have hag' := hitems boS1 boS2 boQ io3 p hio hprep t ht (by rw [hQB]; exact hqb) cw
  rw [← hn, ← hlb] at hfr
  have hsorted' : (bucketHeights qb.buckets).Pairwise (· > ·) := by
    rw [hheights]; exact hsorted
  obtain ⟨h1, h2, h3⟩ := rosAgree_core (sched := ch.schedule) (idx := ch.indices.getD t 0)
    (by omega) hlf hWl hcw hB hsorted' hrange htop hfr hag'
  exact ⟨h1, hn ▸ h2, h3⟩

/-- **`PcsItemsAgreeG` at CertiFRI's pinned opening claims**, independent of the folding schedule
and `logFinalPolyLen` (lifts `WireBridge.pcsItemsAgree_of_pinnedWith` to arbitrary `G`). -/
theorem pcsItemsAgreeG_of_pinnedWith (G : ByteOracleFn) {a : PcsArgs} {params : FriParams}
    {sys : System Goldilocks Digest} {P : Wire.ShardProof} {ζ z0 : GoldilocksExt3}
    {pins : Array (Array GoldilocksExt3)} (hpin : a.pinning = 1)
    (hlb : params.logBlowup = a.logBlowup)
    (hn33 : logMaxHeight params.logBlowup (claimShape (openingClaimsPinned sys P ζ z0 pins)) < 33)
    (hsd : ShapeDegrees a.logDegrees (claimShape (openingClaimsPinned sys P ζ z0 pins)))
    (hz : ExtRel a.zeta ζ) (hz0 : ExtRel a.z0 z0)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog sys P = true) (hfixed : sys.FixedOk)
    (hpins : shardPinsOk sys P.active pins = true)
    (hLD : natListToList a.logDegrees = P.logDegrees.toList)
    (hS2 : RoundRel a.stage2 P.stage2Opened) (hQ : RoundRel a.qOpened P.quotientOpened)
    (hF : FriRel a.opening P.openingProof)
    (hS1 : Stage1ClaimsRel a.stage1 sys P pins)
    (hFix : FixedClaimsRel a.logDegrees a.prepIndices ζ z0
      ((openingClaimsPinned sys P ζ z0 pins).toList.drop 3) a.prepOpt) :
    PcsItemsAgreeG G a params (openingClaimsPinned sys P ζ z0 pins) P.openingProof := by
  intro boS1 boS2 boQ io3 p hio hprep t _ hqb cw
  rw [hpin] at hqb
  obtain ⟨s1, s2, s3, sP⟩ := queryBuckets_shape hqb
  have hmaxeq := logMaxHeight_eq hsd params.logBlowup
  rw [natListToList_heightsAll] at hmaxeq
  have hld33 : ∀ ld ∈ natListToList a.logDegrees, ld < 33 := by
    intro ld hld
    have := WireBridge.le_foldr_max_of_mem (List.mem_map_of_mem (f := (· + params.logBlowup)) hld)
    rw [← hmaxeq] at this
    omega
  have hsh' := hsh
  unfold Stark.shapeOkWith at hsh'
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ne_eq] at hsh'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hlen⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hsh'
  have hLDlen : (natListToList a.logDegrees).length = P.logDegrees.size := by
    rw [hLD, Array.length_toList]
  have hfl : ∀ (R : Nat → Nat → Array (Array GoldilocksExt3)),
      natListToList a.logDegrees =
        ((activeIndices P.active).zipIdx.map fun x => (P.logDegrees.getD x.2 0, R x.1 x.2)).map
          (·.1) := by
    intro R
    rw [List.map_map, hLD]
    exact (zipIdx_map_getD _ _ _ hlen.symm).symm
  have hmem : ∀ (R : Nat → Nat → Array (Array GoldilocksExt3)),
      ∀ q ∈ (activeIndices P.active).zipIdx.map (fun x => (P.logDegrees.getD x.2 0, R x.1 x.2)),
        q.1 < 33 := by
    intro R q hq
    apply hld33
    rw [hfl R]
    exact List.mem_map_of_mem hq
  have hio' := hF.2.2.1
  rw [hio] at hio'
  simp only [batchOpeningListToList] at hio'
  cases hIO : P.openingProof.inputOpenings.toList with
  | nil => rw [hIO] at hio'; exact absurd hio' id
  | cons O1 r1 =>
  cases r1 with
  | nil => rw [hIO] at hio'; exact absurd hio'.2 id
  | cons O2 r2 =>
  cases r2 with
  | nil => rw [hIO] at hio'; exact absurd hio'.2.2 id
  | cons O3 rest =>
  rw [hIO] at hio'
  obtain ⟨hO1, hO2, hO3, hrest⟩ := hio'
  have hg : ∀ (b : Nat) (O : BatchOpening Goldilocks (PrunedPaths Digest)),
      P.openingProof.inputOpenings.toList[b]? = some O →
      (queryRows P.openingProof t).getD b #[] = O.openedValues.getD t #[] :=
    fun b O h => queryRows_getD P.openingProof t b h
  have r1 := rowsAgree_of_words (queryRows P.openingProof t) 0 _ (hg 0 O1 (by rw [hIO]; rfl)) 3 0
    a.logDegrees _ a.stage1 s1 (by rw [List.drop_zero]; exact words2_rowsAt _ _ hO1.1 t)
  have r2 := rowsAgree_of_words (queryRows P.openingProof t) 1 _ (hg 1 O2 (by rw [hIO]; rfl)) 2 0
    a.logDegrees _ a.stage2 s2 (by rw [List.drop_zero]; exact words2_rowsAt _ _ hO2.1 t)
  have r3 := rowsAgree_of_words (queryRows P.openingProof t) 2 _ (hg 2 O3 (by rw [hIO]; rfl)) 1 0
    a.logDegrees _ a.qOpened s3 (by rw [List.drop_zero]; exact words2_rowsAt _ _ hO3.1 t)
  have hcl := toList_openingClaimsPinned sys P ζ z0 pins
  have hsz2 : (activeIndices P.active).length = P.stage2Opened.size := by
    rw [← hlen, ← hLDlen, roundShape_length s2, hS2.length_eq, Array.length_toList]
  have hsz3 : (activeIndices P.active).length = P.quotientOpened.size := by
    rw [← hlen, ← hLDlen, roundShape_length s3, hQ.length_eq, Array.length_toList]
  have h1 := claimRoundAgree_of_list a.zeta a.z0 a.logBlowup 3
    (fun ld => [ζ, nextPoint (F := Goldilocks) ld ζ, z0])
    ((activeIndices P.active).zipIdx.map fun x =>
      (P.logDegrees.getD x.2 0, stage1Rows sys P pins x.1 x.2)) a.logDegrees _ a.stage1
    (fun q hq => ⟨by simp, (pts_slots hz hz0 a.logBlowup
      (hmem (fun ci pos => stage1Rows sys P pins ci pos) q hq)).1⟩)
    (hfl (fun ci pos => stage1Rows sys P pins ci pos))
    (by rw [List.map_map]; exact hS1) s1
  have e2 : ((activeIndices P.active).zipIdx.map fun x =>
      (P.logDegrees.getD x.2 0, P.stage2Opened.getD x.2 #[])).map (·.2) =
      P.stage2Opened.toList := by
    rw [List.map_map]; exact zipIdx_map_getD _ _ _ hsz2
  have e3 : ((activeIndices P.active).zipIdx.map fun x =>
      (P.logDegrees.getD x.2 0, P.quotientOpened.getD x.2 #[])).map (·.2) =
      P.quotientOpened.toList := by
    rw [List.map_map]; exact zipIdx_map_getD _ _ _ hsz3
  have h2 := claimRoundAgree_of_list a.zeta a.z0 a.logBlowup 2
    (fun ld => [ζ, nextPoint (F := Goldilocks) ld ζ])
    ((activeIndices P.active).zipIdx.map fun x =>
      (P.logDegrees.getD x.2 0, P.stage2Opened.getD x.2 #[])) a.logDegrees _ a.stage2
    (fun q hq => ⟨by simp, (pts_slots hz hz0 a.logBlowup
      (hmem (fun _ pos => P.stage2Opened.getD pos #[]) q hq)).2.1⟩)
    (hfl (fun _ pos => P.stage2Opened.getD pos #[]))
    (by rw [e2]; exact hS2) s2
  have h3 := claimRoundAgree_of_list a.zeta a.z0 a.logBlowup 1
    (fun _ => [ζ])
    ((activeIndices P.active).zipIdx.map fun x =>
      (P.logDegrees.getD x.2 0, P.quotientOpened.getD x.2 #[])) a.logDegrees _ a.qOpened
    (fun q hq => ⟨by simp, (pts_slots hz hz0 a.logBlowup
      (hmem (fun _ pos => P.quotientOpened.getD pos #[]) q hq)).2.2⟩)
    (hfl (fun _ pos => P.quotientOpened.getD pos #[]))
    (by rw [e3]; exact hQ) s3
  rw [hlb]
  refine itemsAgree_of_rounds cw a.zeta a.z0 a.logBlowup
    (Cryptix.CertiFRI.Exec.Stark.widthsUniform_openingClaimsPinnedWith sys P hsh hfixed ζ z0 pins hpins)
    hcl h1 r1 h2 r2 h3 r3 ?_
  cases hpo : a.prepOpt with
  | noPreprocessed =>
    rw [hpo] at hFix
    exact hFix
  | somePreprocessed round =>
    rw [hpo] at hFix sP hprep
    obtain ⟨c4, fl, hc4, hm4, hld4, hr4⟩ := hFix
    obtain ⟨boP, rfl, rfl⟩ := hprep
    cases rest with
    | nil => exact absurd hrest id
    | cons O4 rest4 =>
    obtain ⟨hO4, -⟩ := hrest
    refine ⟨c4, hc4, ?_, ?_⟩
    · rw [hm4]
      refine claimRoundAgree_of_list a.zeta a.z0 a.logBlowup 3
        (fun ld => [ζ, nextPoint (F := Goldilocks) ld ζ, z0]) fl _ _ round
        (fun q hq => ⟨by simp, (pts_slots hz hz0 a.logBlowup ?_).1⟩) hld4 hr4 sP
      apply hld33
      apply mem_prepLds
      rw [hld4]
      exact List.mem_map_of_mem hq
    · exact rowsAgree_of_words (queryRows P.openingProof t) 3 _ (hg 3 O4 (by rw [hIO]; rfl)) 3 0
        _ _ round sP (by rw [List.drop_zero]; exact words2_rowsAt _ _ hO4.1 t)

/-- **`MirrorRosAgreeG` at CertiFRI's pinned opening claims**, parameterized by `qlog` (lifts
`WireBridge.mirrorRosAgree_of_pinnedWith` to arbitrary `G`). -/
theorem mirrorRosAgreeG_of_pinnedWith (G : ByteOracleFn) {a : PcsArgs} {params : FriParams}
    {sys : System Goldilocks Digest} {P : Wire.ShardProof} {ζ z0 : GoldilocksExt3}
    {pins : Array (Array GoldilocksExt3)} (hacc : Struct.PcsArgs.AcceptsG G a)
    (hpin : a.pinning = 1) (hlb : params.logBlowup = a.logBlowup) (hlf : params.logFinalPolyLen = 0)
    (hnq : params.numQueries = a.numQueries)
    (hn : logMaxHeight params.logBlowup (claimShape (openingClaimsPinned sys P ζ z0 pins)) =
      a.logGmax)
    (hsd : ShapeDegrees a.logDegrees (claimShape (openingClaimsPinned sys P ζ z0 pins)))
    (hlay : pcsLayoutOk a params (openingClaimsPinned sys P ζ z0 pins) = true)
    (hz : ExtRel a.zeta ζ) (hz0 : ExtRel a.z0 z0)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog sys P = true) (hfixed : sys.FixedOk)
    (hpins : shardPinsOk sys P.active pins = true)
    (hLD : natListToList a.logDegrees = P.logDegrees.toList)
    (hS2 : RoundRel a.stage2 P.stage2Opened) (hQ : RoundRel a.qOpened P.quotientOpened)
    (hF : FriRel a.opening P.openingProof)
    (hS1 : Stage1ClaimsRel a.stage1 sys P pins)
    (hFix : FixedClaimsRel a.logDegrees a.prepIndices ζ z0
      ((openingClaimsPinned sys P ζ z0 pins).toList.drop 3) a.prepOpt) :
    PcsInputCommit.MirrorRosAgreeG G a params (openingClaimsPinned sys P ζ z0 pins)
      P.openingProof := by
  have hgm33 := (EntryBuffers.pcsAcceptsG_spec G hacc).2.2.2.2.1
  exact mirrorRosAgreeG_of_items G hacc hpin hlb hlf hnq hn hsd hlay
    (pcsItemsAgreeG_of_pinnedWith G hpin hlb (by omega) hsd hz hz0 hsh hfixed hpins hLD hS2 hQ hF
      hS1 hFix)

/-- `mirrorRosAgreeG_of_pinnedWith` with the shipped shape check (lifts
`WireBridge.mirrorRosAgree_of_pinned`). -/
theorem mirrorRosAgreeG_of_pinned (G : ByteOracleFn) {a : PcsArgs} {params : FriParams}
    {sys : System Goldilocks Digest} {P : Wire.ShardProof} {ζ z0 : GoldilocksExt3}
    {pins : Array (Array GoldilocksExt3)} (hacc : Struct.PcsArgs.AcceptsG G a)
    (hpin : a.pinning = 1) (hlb : params.logBlowup = a.logBlowup) (hlf : params.logFinalPolyLen = 0)
    (hnq : params.numQueries = a.numQueries)
    (hn : logMaxHeight params.logBlowup (claimShape (openingClaimsPinned sys P ζ z0 pins)) =
      a.logGmax)
    (hsd : ShapeDegrees a.logDegrees (claimShape (openingClaimsPinned sys P ζ z0 pins)))
    (hlay : pcsLayoutOk a params (openingClaimsPinned sys P ζ z0 pins) = true)
    (hz : ExtRel a.zeta ζ) (hz0 : ExtRel a.z0 z0)
    (hsh : Stark.shapeOk sys P = true) (hfixed : sys.FixedOk)
    (hpins : shardPinsOk sys P.active pins = true)
    (hLD : natListToList a.logDegrees = P.logDegrees.toList)
    (hS2 : RoundRel a.stage2 P.stage2Opened) (hQ : RoundRel a.qOpened P.quotientOpened)
    (hF : FriRel a.opening P.openingProof)
    (hS1 : Stage1ClaimsRel a.stage1 sys P pins)
    (hFix : FixedClaimsRel a.logDegrees a.prepIndices ζ z0
      ((openingClaimsPinned sys P ζ z0 pins).toList.drop 3) a.prepOpt) :
    PcsInputCommit.MirrorRosAgreeG G a params (openingClaimsPinned sys P ζ z0 pins)
      P.openingProof :=
  mirrorRosAgreeG_of_pinnedWith G (qlog := Stark.quotientLog) hacc hpin hlb hlf hnq hn hsd hlay hz
    hz0 hsh hfixed hpins hLD hS2 hQ hF hS1 hFix

/-- **`PcsQueriesAgreeWG` at CertiFRI's pinned opening claims** (lifts
`WireBridge.pcsQueriesAgreeW_of_pinned` to arbitrary `G`). -/
theorem pcsQueriesAgreeWG_of_pinned (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) {params : FriParams} {sys : System Goldilocks Digest}
    {P : Wire.ShardProof} {ζ z0 : GoldilocksExt3} {pins : Array (Array GoldilocksExt3)}
    (hF : FriRel a.opening P.openingProof) {wS1 wS2 wQ wP : NatList}
    (hshape : mirrorShapeOk wS1 wS2 wQ wP a.logDegrees a.logBlowup a.logFinalPolyLen
      a.maxLogArity a.opening = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hnq : params.numQueries = a.numQueries)
    (hsd : ShapeDegrees a.logDegrees (claimShape (openingClaimsPinned sys P ζ z0 pins)))
    (hin : PcsInputCommit.PcsInputAgreeG G a params (openingClaimsPinned sys P ζ z0 pins)
      P.openingProof)
    (hpin : a.pinning = 1)
    (hlay : pcsLayoutOk a params (openingClaimsPinned sys P ζ z0 pins) = true)
    (hz : ExtRel a.zeta ζ) (hz0 : ExtRel a.z0 z0)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog sys P = true) (hfixed : sys.FixedOk)
    (hpins : shardPinsOk sys P.active pins = true)
    (hLD : natListToList a.logDegrees = P.logDegrees.toList)
    (hS2 : RoundRel a.stage2 P.stage2Opened) (hQ : RoundRel a.qOpened P.quotientOpened)
    (hS1 : Stage1ClaimsRel a.stage1 sys P pins)
    (hFix : FixedClaimsRel a.logDegrees a.prepIndices ζ z0
      ((openingClaimsPinned sys P ζ z0 pins).toList.drop 3) a.prepOpt) :
    PcsInputCommit.PcsQueriesAgreeWG G a params (openingClaimsPinned sys P ζ z0 pins)
      P.openingProof := by
  obtain ⟨-, hd, hf, hsch⟩ := (mirrorShapeOk_spec _ _ _ _ _ _ _ _ _).mp hshape
  have hlfa : a.logFinalPolyLen = 0 := ((finalPolyConstOk_spec _ _).mp hf).1
  have hn : logMaxHeight params.logBlowup (claimShape (openingClaimsPinned sys P ζ z0 pins)) =
      a.logGmax := by
    rw [hlb, logMaxHeight_of_treeDepthOk hsd hd]
    exact (logGmax_of_shape hsch hf).symm
  exact PcsInputCommit.pcsQueriesAgreeWG_of_rosAgree G hacc hF hshape hlb hfp hnq hsd hin
    (mirrorRosAgreeG_of_pinnedWith G hacc hpin hlb (hfp.trans hlfa) hnq hn hsd hlay hz hz0 hsh
      hfixed hpins hLD hS2 hQ hF hS1 hFix)

/-! ## Section 3: Mirror to Pinned (`WireBridge.MirrorToPinned`) -/

/-- Re-export of `WireBridgeG.Struct.mirrorShardArgsG`. -/
abbrev mirrorShardArgsG := Struct.mirrorShardArgsG

/-- Re-export of `WireBridgeG.FixedChild.MirrorPcsShardG`. -/
abbrev MirrorPcsShardG := FixedChild.MirrorPcsShardG

/-- Oracle-parameterized `WireBridge.MirrorRunnableAtQ`, definitionally equal to
`WireBridgeG.FixedChild.MirrorRunnableAtQG qlog G`. -/
abbrev MirrorRunnableAtQG (G : ByteOracleFn) (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest) (mb : StarkWire.BatchProof)
    (a : PinnedBatch) : Prop :=
  FixedChild.MirrorRunnableAtQG qlog G k m S mb a

/-- Oracle-parameterized `WireBridge.MirrorRunnableAt` with the shipped shape check. -/
structure MirrorRunnableAtG (G : ByteOracleFn) (k : Key) (m : SysKey)
    (S : System Goldilocks Digest) (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop where
  checks : RunnableChecksG G k m S mb a
  pcs : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    MirrorPcsShardG G k m S mb a i p P

theorem MirrorRunnableAtG.toQ (G : ByteOracleFn) {k : Key} {m : SysKey}
    {S : System Goldilocks Digest} {mb : StarkWire.BatchProof} {a : PinnedBatch}
    (h : MirrorRunnableAtG G k m S mb a) :
    MirrorRunnableAtQG G Stark.quotientLog k m S mb a :=
  ⟨h.checks.toQ, h.pcs⟩

/-- Oracle-parameterized `WireBridge.MirrorPcsShardAgree`. -/
structure MirrorPcsShardAgreeG (G : ByteOracleFn) (k : Key) (m : SysKey)
    (S : System Goldilocks Digest) (mb : StarkWire.BatchProof) (a : PinnedBatch) (i : Nat)
    (p : StarkWire.ShardProof) (P : Wire.ShardProof) : Prop where
  inputs : PcsInputCommit.PcsInputAgreeG G (mirrorShardArgsG G m mb i p) S.fri
    (shardClaimsG G k S a i P) P.openingProof
  queries : PcsInputCommit.PcsQueriesAgreeWG G (mirrorShardArgsG G m mb i p) S.fri
    (shardClaimsG G k S a i P) P.openingProof
  commits : PcsInputCommit.PcsCommitsAgreeWG G (mirrorShardArgsG G m mb i p) S.fri
    (shardClaimsG G k S a i P) P.openingProof

/-- Oracle-parameterized `WireBridge.MirrorPcsAgreeAt`. -/
def MirrorPcsAgreeAtG (G : ByteOracleFn) (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop :=
  ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    MirrorPcsShardAgreeG G k m S mb a i p P

/-- Oracle-parameterized `WireBridge.MirrorRunnableQ`. -/
def MirrorRunnableQG (G : ByteOracleFn) (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (kb pb : ByteArray) (k : Key) : Prop :=
  ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
    MirrorRunnableAtQG G qlog k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a

/-- Oracle-parameterized `WireBridge.MirrorRunnable`. -/
def MirrorRunnableG (G : ByteOracleFn) (kb pb : ByteArray) (k : Key) : Prop :=
  ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
    MirrorRunnableAtG G k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a

theorem MirrorRunnableG.toQ (G : ByteOracleFn) {kb pb : ByteArray} {k : Key}
    (h : MirrorRunnableG G kb pb k) :
    MirrorRunnableQG G Stark.quotientLog kb pb k :=
  fun a S ha hS => (h a S ha hS).toQ G

/-- Oracle-parameterized `WireBridge.MirrorPcsAgree`. -/
def MirrorPcsAgreeG (G : ByteOracleFn) (kb pb : ByteArray) (k : Key) : Prop :=
  ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
    MirrorPcsAgreeAtG G k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a

/-- Re-export of `WireBridgeG.PcsInputCommit.PcsTailG`. -/
abbrev PcsTailG := PcsInputCommit.PcsTailG

/-- Derive `AcceptG.PcsRunOf G` for one shard from an accepted `verifyShardWithFloorG G` and
`PcsTailG`. -/
theorem pcsRunOf_of_mirror_tailG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hch : ChallengerRel { input := input, output := .nil } s) (hsh : shard < 2 ^ 32)
    (hbuf : ((ByteOracle.challengerOf .v6Batch G).observeAll
      ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    {claims : PcsClaims} (hshape : shardMirrorShapeOk m p = true)
    (htc : tensorCapOk sys.fri (claimShape claims) = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees claims P.openingProof = true)
    (hlay : pcsLayoutOk (Struct.shardPcsArgsG G m p input shard z0m pins) sys.fri claims = true)
    (hwb : witnessBytesOk p.openingProof = true)
    (hpb : pcsBufferOk (mainChallenges (ByteOracle.challengerOf .v6Batch G)
      ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).state sys.fri claims
      P.openingProof = true)
    (htail : PcsTailG G (Struct.shardPcsArgsG G m p input shard z0m pins)
      (mainChallenges (ByteOracle.challengerOf .v6Batch G)
        ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).state sys.fri claims
      P.openingProof) :
    AcceptG.PcsRunOf G (mainChallenges (ByteOracle.challengerOf .v6Batch G)
      ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).state sys.fri claims
      P.openingProof := by
  have hsa := CoreSpec.verifyShardG_core_sound G
    (show (verifyShardG G m header shard p input lch fch z0m pins).ok = 1 from hok)
  have hacc : Struct.PcsArgs.AcceptsG G (Struct.shardPcsArgsG G m p input shard z0m pins) :=
    hsa.pcs_accepted.raw_accepted
  obtain ⟨-, -, ⟨o, hrelZ⟩⟩ := shardFiatShamirG_bridge G hch hsh hP.2.2.1 hP.2.2.2.1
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
  obtain ⟨hpow, hag⟩ := PcsInputCommit.pcsChallengesG_agree G hacc hrelZ hP.2.2.2.2.2.2.1 hshape
    hlb hlfp hmla hnq hcb hqb hsa.securityFloor.commitPow_le hsa.securityFloor.queryPow_le hsd hne
    htc hlay hwb hpb
  obtain ⟨hin, hq, hc⟩ := htail hag
  exact ⟨hpow, hin, hq, hc⟩

/-- **The PCS check of one shard from the mirror and `PcsTailG`** (lifts
`WireBridge.pcs_of_mirror_tail` to arbitrary `G`). -/
theorem pcs_of_mirror_tailG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hch : ChallengerRel { input := input, output := .nil } s) (hsh : shard < 2 ^ 32)
    (hbuf : ((ByteOracle.challengerOf .v6Batch G).observeAll
      ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    {claims : PcsClaims} (hshape : shardMirrorShapeOk m p = true)
    (htc : tensorCapOk sys.fri (claimShape claims) = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees claims P.openingProof = true)
    (hlay : pcsLayoutOk (Struct.shardPcsArgsG G m p input shard z0m pins) sys.fri claims = true)
    (hwb : witnessBytesOk p.openingProof = true)
    (hpb : pcsBufferOk (mainChallenges (ByteOracle.challengerOf .v6Batch G)
      ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).state sys.fri claims
      P.openingProof = true)
    (htail : PcsTailG G (Struct.shardPcsArgsG G m p input shard z0m pins)
      (mainChallenges (ByteOracle.challengerOf .v6Batch G)
        ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).state sys.fri claims
      P.openingProof) :
    (if (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity then
        verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
          (ByteOracle.challengerOf .v6Batch G)
          (mainChallenges (ByteOracle.challengerOf .v6Batch G)
            ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).state sys.fri
          claims P.openingProof
      else
        verifyClaimsFromTensor (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
          (ByteOracle.challengerOf .v6Batch G)
          (mainChallenges (ByteOracle.challengerOf .v6Batch G)
            ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).state sys.fri
          claims P.openingProof) = true :=
  PcsBridgeRun.pcs_of_checksG G hrel hs hok hP hshape htc hcl
    (pcsRunOf_of_mirror_tailG G hrel hs hok hP hch hsh hbuf hshape htc hcl hlay hwb hpb htail)

/-- Oracle-parameterized `WireBridge.MirrorPcsTailAt`. -/
def MirrorPcsTailAtG (G : ByteOracleFn) (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop :=
  ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    PcsTailG G (mirrorShardArgsG G m mb i p)
      (mainChallenges (ByteOracle.challengerOf .v6Batch G) (shardStateG G k S a i) P).state S.fri
      (shardClaimsG G k S a i P) P.openingProof

/-- Oracle-parameterized `WireBridge.MirrorPcsTail`. -/
def MirrorPcsTailG (G : ByteOracleFn) (kb pb : ByteArray) (k : Key) : Prop :=
  ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
    MirrorPcsTailAtG G k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a

theorem mirrorPcsTailG_of_agree (G : ByteOracleFn) {kb pb : ByteArray} {k : Key}
    (h : MirrorPcsAgreeG G kb pb k) : MirrorPcsTailG G kb pb k := fun a S ha hS i p P hp hP =>
  have hg := h a S ha hS i p P hp hP
  PcsInputCommit.pcsTailG_of_agreeW hg.inputs hg.queries hg.commits

/-- `MirrorRunnableAtQG` and `MirrorPcsTailAtG` yield `BatchObligationsQG` (lifts
`WireBridge.batchObligations_of_mirrorTail` to arbitrary `G`). -/
theorem batchObligations_of_mirrorTailG (G : ByteOracleFn)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S)
    (hr : MirrorRunnableAtQG G qlog k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (htail : MirrorPcsTailAtG G k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    BatchObligationsQG qlog G k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a := by
  obtain ⟨hpin, -, S₀, hS₀, -, -, hadm, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain rfl : S = S₀ := Option.some.inj (hS.symm.trans hS₀)
  have hfixed : S.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  obtain ⟨hrel, -, hpb, -⟩ := Struct.verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := Struct.verifyRootBytesWithFloorG_canonical G hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'
  cases ha'
  obtain ⟨hsys1, hba1, hvb, -⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hba1 hvb
  obtain ⟨-, hn65, hplen, hbch, -, hshs⟩ := verifyBatchWithFloorG_parts G hvb
  obtain ⟨-, hbeq⟩ := batchChallengesG_pinned G hp1 hbch
  have hbch' := hbch
  rw [hbeq] at hbch'
  obtain ⟨-, -, -, hch⟩ := pinnedFiatShamirG_of_bytes G kb pb hk hS hsys1 hba1 hrelB
    hr.checks.firstSize hr.checks.pinnedSize hbch'
  rw [← hbeq] at hch
  have hch2 : ChallengerRel
      { input := (batchChallengesG G (readSystem (ofBytes kb.data.toList)).val
          (readBatchProof 1 (ofBytes pb.data.toList)).val.headers
          (readBatchProof 1 (ofBytes pb.data.toList)).val.messages
          (readBatchProof 1 (ofBytes pb.data.toList)).val.pinned).input, output := .nil }
      (lcOfG G (v6BatchInit k) S a).2.2 := by
    unfold lcOfG zOfG
    exact hch
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  refine ⟨hr.checks.firstSize, hr.checks.pinnedSize,
    residual_of_rootG G hacc hk hkey ha hS hr.checks.firstSize hr.checks.pinnedSize,
    fun i p P hp hP' => ?_⟩
  have hs := hr.checks.shards i p P hp hP'
  have hq := hr.pcs i p P hp hP'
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
  have hsh : i < 2 ^ 32 := by
    have := shardHeaderListLen_eq (readBatchProof 1 (ofBytes pb.data.toList)).val.headers
    omega
  exact ⟨hs.bufSize, Struct.prepAligned_of_rootG G hacc hk hkey ha hS i p P hp hP', hs.shape,
    hs.zeta, hs.pinPoint, hs.tensorCap,
    pcs_of_mirror_tailG G hrel hS hok hPrel hch2 hsh hs.bufSize hs.mirrorShape hs.tensorCap
      (claimsShapeOk_of_layoutWith hs.shape hfixed hpins hfa hs.layout) hq.layout hq.witnessBytes
      hq.pcsBuffer (htail i p P hp hP')⟩

/-- **CertiFRI's pinned verifier from the mirror and `MirrorPcsTailG`** (lifts
`WireBridge.verifyBatchBytesPinned_of_mirrorTail` to arbitrary `G`). -/
theorem verifyBatchBytesPinnedOf_of_mirrorTailG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : MirrorRunnableG G kb pb k) (htail : MirrorPcsTailG G kb pb k) :
    verifyBatchBytesPinnedOf G kb cb pb = true := by
  obtain ⟨-, -, S₀, hS₀, -, -, -, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  exact verifyBatchBytesPinnedOf_of_obligationsG G hacc hk hkey hunseg hwt
    (fun a ha => (hrun a S₀ ha hS₀).checks.claimsCov) (keyCircuits_of_keyOk hk hkey)
    fun a S ha hS => batchObligations_of_mirrorTailG G hacc hk hkey ha hS ((hrun a S ha hS).toQ G)
      (htail a S ha hS)

/-- `verifyBatchBytesPinnedOf_of_mirrorTailG` for `verifyBatchBytesPinnedQOf qlog G` (lifts
`WireBridge.verifyBatchBytesPinnedQ_of_mirrorTail`). -/
theorem verifyBatchBytesPinnedQOf_of_mirrorTailG (G : ByteOracleFn)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : MirrorRunnableQG G qlog kb pb k) (htail : MirrorPcsTailG G kb pb k) :
    verifyBatchBytesPinnedQOf qlog G kb cb
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true := by
  obtain ⟨-, -, S₀, hS₀, -, -, -, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  exact verifyBatchBytesPinnedQOf_of_obligationsG G hacc hk hkey hunseg hwt
    (fun a ha => (hrun a S₀ ha hS₀).checks.claimsCov) (keyCircuits_of_keyOk hk hkey)
    fun a S ha hS => batchObligations_of_mirrorTailG G hacc hk hkey ha hS (hrun a S ha hS)
      (htail a S ha hS)

/-- Weak (`qlog = fun _ => 0`) specialization of `verifyBatchBytesPinnedQOf_of_mirrorTailG`. -/
theorem verifyBatchBytesPinnedWeakOf_of_mirrorTailG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : MirrorRunnableQG G (fun _ => 0) kb pb k) (htail : MirrorPcsTailG G kb pb k) :
    FixedChild.verifyBatchBytesPinnedWeakOf G kb cb pb = true :=
  verifyBatchBytesPinnedQOf_of_mirrorTailG G hacc hk hkey hunseg hwt hrun htail

/-- **CertiFRI's pinned verifier from the mirror and `MirrorPcsAgreeG`** (lifts
`WireBridge.verifyBatchBytesPinned_of_mirror` to arbitrary `G`). -/
theorem verifyBatchBytesPinnedOf_of_mirrorG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : MirrorRunnableG G kb pb k) (hagree : MirrorPcsAgreeG G kb pb k) :
    verifyBatchBytesPinnedOf G kb cb pb = true :=
  verifyBatchBytesPinnedOf_of_mirrorTailG G hacc hk hkey hunseg hwt hrun
    (mirrorPcsTailG_of_agree G hagree)

/-- `Q`-parameterized twin of `verifyBatchBytesPinnedOf_of_mirrorG`. -/
theorem verifyBatchBytesPinnedQOf_of_mirrorG (G : ByteOracleFn)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : MirrorRunnableQG G qlog kb pb k) (hagree : MirrorPcsAgreeG G kb pb k) :
    verifyBatchBytesPinnedQOf qlog G kb cb
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true :=
  verifyBatchBytesPinnedQOf_of_mirrorTailG G hacc hk hkey hunseg hwt hrun
    (mirrorPcsTailG_of_agree G hagree)

/-- Weak (`qlog = fun _ => 0`) twin of `verifyBatchBytesPinnedOf_of_mirrorG`. -/
theorem verifyBatchBytesPinnedWeakOf_of_mirrorG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : MirrorRunnableQG G (fun _ => 0) kb pb k) (hagree : MirrorPcsAgreeG G kb pb k) :
    FixedChild.verifyBatchBytesPinnedWeakOf G kb cb pb = true :=
  verifyBatchBytesPinnedQOf_of_mirrorG G hacc hk hkey hunseg hwt hrun hagree

/-- **Recursion entry mirror to CertiFRI's pinned verifier** (lifts
`WireBridge.verifyBatchBytesPinned_of_recursionEntry_mirror` to arbitrary `G`, keeping outer
`blake3HashBytes` concrete). -/
theorem verifyBatchBytesPinnedOf_of_recursionEntry_mirrorG (G : ByteOracleFn)
    {sd cd : Digest32Words} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyMultiStarkProofPureG G sd cd
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : MirrorRunnableG G kb pb k) (hagree : MirrorPcsAgreeG G kb pb k) :
    verifyBatchBytesPinnedOf G kb cb pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd := by
  obtain ⟨hs, hcl, -⟩ := (EntryBuffers.verifyMultiStarkProofWithFloorG_eq_one_iff G).1 hacc
  exact ⟨verifyBatchBytesPinnedOf_of_mirrorG G (EntryBuffers.recursionEntryG_mirrorAccepts G hacc)
    hk hkey hunseg hwt hrun hagree, hs, hcl⟩

/-- **Aggregator child mirror to CertiFRI's pinned verifier** (lifts
`WireBridge.verifyBatchBytesPinned_of_aggrChild_mirror` to arbitrary `G`, keeping outer
`blake3HashBytes` concrete). -/
theorem verifyBatchBytesPinnedOf_of_aggrChild_mirrorG (G : ByteOracleFn)
    {kind : Nat} {ixvmVkDigest selfVkDigest : Digest32Words} {kb cb pb : ByteArray} {k : Key}
    (hacc : aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : MirrorRunnableG G kb pb k) (hagree : MirrorPcsAgreeG G kb pb k) :
    verifyBatchBytesPinnedOf G kb cb pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) =
        childVkDigest kind ixvmVkDigest selfVkDigest := by
  rw [EntryBuffers.aggrVerifyChildBytesG_eq_entry G] at hacc
  obtain ⟨hpinned, hs, -⟩ :=
    verifyBatchBytesPinnedOf_of_recursionEntry_mirrorG G hacc hk hkey hunseg hwt hrun hagree
  exact ⟨hpinned, hs⟩

/-! ## Section 4: Closed Mirror (`WireBridge.MirrorClosed`) -/

/-- **The PCS tail at CertiFRI's pinned claims** (lifts `WireBridge.pcsTail_of_pinned` to arbitrary
`G`). -/
theorem pcsTailG_of_pinned (G : ByteOracleFn) {a : PcsArgs} (hacc : Struct.PcsArgs.AcceptsG G a)
    {params : FriParams} {sys : System Goldilocks Digest} {P : Wire.ShardProof}
    {ζ z0 : GoldilocksExt3} {pins : Array (Array GoldilocksExt3)}
    (hF : FriRel a.opening P.openingProof) {wS1 wS2 wQ wP : NatList}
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
    PcsTailG G a s params (openingClaimsPinned sys P ζ z0 pins) P.openingProof := by
  have hin := PcsInputCommit.pcsInputAgreeG_of_checks G hacc hF hnq hinl hbytes
  obtain ⟨-, hd, hf, hsch⟩ := (mirrorShapeOk_spec _ _ _ _ _ _ _ _ _).mp hshape
  have hlfa : a.logFinalPolyLen = 0 := ((finalPolyConstOk_spec _ _).mp hf).1
  have hn : logMaxHeight params.logBlowup (claimShape (openingClaimsPinned sys P ζ z0 pins)) =
      a.logGmax := by
    rw [hlb, logMaxHeight_of_treeDepthOk hsd hd]
    exact (logGmax_of_shape hsch hf).symm
  have hros := mirrorRosAgreeG_of_pinnedWith G hacc hpin hlb (hfp.trans hlfa) hnq hn hsd hlay hz
    hz0 hsh hfixed hpins hLD hS2 hQ hF hS1 hFix
  exact PcsInputCommit.pcsTailG_of_agreeW hin
    (PcsInputCommit.pcsQueriesAgreeWG_of_rosAgree G hacc hF hshape hlb hfp hnq hsd hin hros)
    (PcsInputCommit.pcsCommitsAgreeWG_of_rosAgree G hacc hF hshape hlb hfp hnq hsd hros)

/-- **The PCS tail of one shard from the mirror** (lifts `WireBridge.pcsTail_of_shard` to arbitrary
`G`). -/
theorem pcsTailG_of_shard (G : ByteOracleFn) {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hchk : k.check = true)
    (hs : k.toPinnedSystem = some sys) (hrank : OptIdxRanked 0 m.prepIndices)
    (hfixed : sys.FixedOk) (hp1 : m.params.pinning = 1)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pinsM : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pinsM).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hch : ChallengerRel { input := input, output := .nil } s) (hsh : shard < 2 ^ 32)
    (hbuf : ((ByteOracle.challengerOf .v6Batch G).observeAll
      ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    {z0 : GoldilocksExt3} (hz0 : ExtRel z0m z0)
    {pins : Array (Array GoldilocksExt3)} (hpr : ExtListListRel pinsM pins)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hshape : Stark.shapeOkWith qlog sys P = true)
    (hpins : Stark.shardPinsOk sys P.active pins = true)
    (hfa : FixedActive sys P.active) (hmshape : shardMirrorShapeOk m p = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees (openingClaimsPinned sys P
      (mainChallenges (ByteOracle.challengerOf .v6Batch G)
        ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).zeta
      z0 pins) P.openingProof = true)
    (hlay : pcsLayoutOk (Struct.shardPcsArgsG G m p input shard z0m pinsM) sys.fri
      (openingClaimsPinned sys P
        (mainChallenges (ByteOracle.challengerOf .v6Batch G)
          ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).zeta
        z0 pins) = true)
    (hinl : inputLayoutOk (Struct.shardPcsArgsG G m p input shard z0m pinsM) sys.fri
      (openingClaimsPinned sys P
        (mainChallenges (ByteOracle.challengerOf .v6Batch G)
          ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).zeta
        z0 pins) P.openingProof = true)
    (hbytes : openedBytesOk p.openingProof = true) (t : Cryptix.CertiFRI.P3.ChallengerState) :
    PcsTailG G (Struct.shardPcsArgsG G m p input shard z0m pinsM) t sys.fri
      (openingClaimsPinned sys P
        (mainChallenges (ByteOracle.challengerOf .v6Batch G)
          ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).zeta
        z0 pins) P.openingProof := by
  have hsa := CoreSpec.verifyShardG_core_sound G
    (show (verifyShardG G m header shard p input lch fch z0m pinsM).ok = 1 from hok)
  have hacc : Struct.PcsArgs.AcceptsG G (Struct.shardPcsArgsG G m p input shard z0m pinsM) :=
    hsa.pcs_accepted.raw_accepted
  obtain ⟨-, hz, -⟩ := shardFiatShamirG_bridge G hch hsh hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.1 hbuf
    hsa.fs_ok
  have hfri := toPinnedSystem_fri hs
  have hlb : sys.fri.logBlowup = m.params.logBlowup := by rw [hfri, hrel.1.1]; rfl
  have hlfp : sys.fri.logFinalPolyLen = m.params.logFinalPolyLen := by
    rw [hfri, hrel.1.2.2.1]; rfl
  have hnq : sys.fri.numQueries = m.params.numQueries := by rw [hfri, hrel.1.2.2.2.2.1]; rfl
  obtain ⟨hsc, hsp, -⟩ := Struct.verifyShardG_select G hok
  have hpo : (pinnedOpenings 1 z0m p.logDegrees m.params.logBlowup
      (selectActiveCircuits m.circuits p.active).circuits
      (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
      p.preprocessedOpened).ok = 1 := by
    have h := hsa.pinned_openings_ok
    rwa [hp1] at h
  have hS1 := stage1ClaimsRel_of_pinnedWith hrel hchk hs hP hshape hsc hsp hpr hpins hpo
  have hFix := fixedClaimsRel_of_pinnedWith hrel hchk hs hrank hP hshape hfa hsc hsp
    hsa.prep_presence_match hpr hpins hpo
    (mainChallenges (ByteOracle.challengerOf .v6Batch G)
      ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).zeta z0
  refine pcsTailG_of_pinned G hacc hP.2.2.2.2.2.2.1 hmshape hlb hlfp hnq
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

/-- Full `AcceptG.PcsRunOf G` for one shard from the mirror and runnable checks. -/
theorem pcsRunOf_of_shardG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hchk : k.check = true)
    (hs : k.toPinnedSystem = some sys) (hrank : OptIdxRanked 0 m.prepIndices)
    (hfixed : sys.FixedOk) (hp1 : m.params.pinning = 1)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pinsM : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pinsM).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hch : ChallengerRel { input := input, output := .nil } s) (hsh : shard < 2 ^ 32)
    (hbuf : ((ByteOracle.challengerOf .v6Batch G).observeAll
      ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    {z0 : GoldilocksExt3} (hz0 : ExtRel z0m z0)
    {pins : Array (Array GoldilocksExt3)} (hpr : ExtListListRel pinsM pins)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hshape : Stark.shapeOkWith qlog sys P = true)
    (hpins : Stark.shardPinsOk sys P.active pins = true)
    (hfa : FixedActive sys P.active) (hmshape : shardMirrorShapeOk m p = true)
    (htc : tensorCapOk sys.fri (claimShape (openingClaimsPinned sys P
      (mainChallenges (ByteOracle.challengerOf .v6Batch G)
        ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).zeta
      z0 pins)) = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees (openingClaimsPinned sys P
      (mainChallenges (ByteOracle.challengerOf .v6Batch G)
        ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).zeta
      z0 pins) P.openingProof = true)
    (hlay : pcsLayoutOk (Struct.shardPcsArgsG G m p input shard z0m pinsM) sys.fri
      (openingClaimsPinned sys P
        (mainChallenges (ByteOracle.challengerOf .v6Batch G)
          ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).zeta
        z0 pins) = true)
    (hwb : witnessBytesOk p.openingProof = true)
    (hpb : pcsBufferOk (mainChallenges (ByteOracle.challengerOf .v6Batch G)
      ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).state sys.fri
      (openingClaimsPinned sys P
        (mainChallenges (ByteOracle.challengerOf .v6Batch G)
          ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).zeta
        z0 pins) P.openingProof = true)
    (hinl : inputLayoutOk (Struct.shardPcsArgsG G m p input shard z0m pinsM) sys.fri
      (openingClaimsPinned sys P
        (mainChallenges (ByteOracle.challengerOf .v6Batch G)
          ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).zeta
        z0 pins) P.openingProof = true)
    (hbytes : openedBytesOk p.openingProof = true) :
    AcceptG.PcsRunOf G (mainChallenges (ByteOracle.challengerOf .v6Batch G)
      ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).state sys.fri
      (openingClaimsPinned sys P
        (mainChallenges (ByteOracle.challengerOf .v6Batch G)
          ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) P).zeta
        z0 pins) P.openingProof :=
  pcsRunOf_of_mirror_tailG G hrel hs hok hP hch hsh hbuf hmshape htc hcl hlay hwb hpb
    (pcsTailG_of_shard G hrel hchk hs hrank hfixed hp1 hok hP hch hsh hbuf hz0 hpr hshape hpins hfa
      hmshape hcl hlay hinl hbytes _)

/-- Re-export of `WireBridgeG.FixedChild.MirrorInputShardG`. -/
abbrev MirrorInputShardG := FixedChild.MirrorInputShardG

/-- Oracle-parameterized `WireBridge.MirrorRunnableFullAtQ`, definitionally equal to
`WireBridgeG.FixedChild.MirrorRunnableFullAtQG qlog G`. -/
abbrev MirrorRunnableFullAtQG (G : ByteOracleFn) (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest) (mb : StarkWire.BatchProof)
    (a : PinnedBatch) : Prop :=
  FixedChild.MirrorRunnableFullAtQG qlog G k m S mb a

/-- Oracle-parameterized `WireBridge.MirrorRunnableFullAt` with the shipped shape check. -/
structure MirrorRunnableFullAtG (G : ByteOracleFn) (k : Key) (m : SysKey)
    (S : System Goldilocks Digest) (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop where
  base : MirrorRunnableAtG G k m S mb a
  inputs : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    MirrorInputShardG G k m S mb a i p P

theorem MirrorRunnableFullAtG.toQ (G : ByteOracleFn) {k : Key} {m : SysKey}
    {S : System Goldilocks Digest} {mb : StarkWire.BatchProof} {a : PinnedBatch}
    (h : MirrorRunnableFullAtG G k m S mb a) :
    MirrorRunnableFullAtQG G Stark.quotientLog k m S mb a :=
  ⟨h.base.toQ G, h.inputs⟩

/-- Oracle-parameterized `WireBridge.MirrorRunnableFullQ`. -/
def MirrorRunnableFullQG (G : ByteOracleFn) (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (kb pb : ByteArray) (k : Key) : Prop :=
  ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
    MirrorRunnableFullAtQG G qlog k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a

/-- Oracle-parameterized `WireBridge.MirrorRunnableFull`. -/
def MirrorRunnableFullG (G : ByteOracleFn) (kb pb : ByteArray) (k : Key) : Prop :=
  ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
    MirrorRunnableFullAtG G k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a

theorem MirrorRunnableFullG.toQ (G : ByteOracleFn) {kb pb : ByteArray} {k : Key}
    (h : MirrorRunnableFullG G kb pb k) :
    MirrorRunnableFullQG G Stark.quotientLog kb pb k :=
  fun a S ha hS => (h a S ha hS).toQ G

theorem mirrorRunnableG_of_full (G : ByteOracleFn) {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {kb pb : ByteArray} {k : Key} (h : MirrorRunnableFullQG G qlog kb pb k) :
    MirrorRunnableQG G qlog kb pb k :=
  fun a S ha hS => (h a S ha hS).base

/-- **The PCS tail of every shard from the mirror and runnable checks** (lifts
`WireBridge.mirrorPcsTail_of_runnable` to arbitrary `G`). -/
theorem mirrorPcsTailG_of_runnable (G : ByteOracleFn)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hrun : MirrorRunnableFullQG G qlog kb pb k) : MirrorPcsTailG G kb pb k := by
  intro a S ha hS i p P hp hP'
  obtain ⟨hpin, -, S₀, hS₀, -, -, hadm, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain rfl : S = S₀ := Option.some.inj (hS.symm.trans hS₀)
  have hfixed : S.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  obtain ⟨hrel, -, hpb, -⟩ := Struct.verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := Struct.verifyRootBytesWithFloorG_canonical G hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'
  cases ha'
  obtain ⟨hsys1, hba1, hvb, -⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hba1 hvb
  obtain ⟨-, hn65, hplen, hbch, -, hshs⟩ := verifyBatchWithFloorG_parts G hvb
  obtain ⟨-, hbeq⟩ := batchChallengesG_pinned G hp1 hbch
  have hbch' := hbch
  rw [hbeq] at hbch'
  have hr := hrun a S ha hS
  obtain ⟨hz0, -, -, hch⟩ := pinnedFiatShamirG_of_bytes G kb pb hk hS hsys1 hba1 hrelB
    hr.base.checks.firstSize hr.base.checks.pinnedSize hbch'
  rw [← hbeq] at hch hz0
  have hch2 : ChallengerRel
      { input := (batchChallengesG G (readSystem (ofBytes kb.data.toList)).val
          (readBatchProof 1 (ofBytes pb.data.toList)).val.headers
          (readBatchProof 1 (ofBytes pb.data.toList)).val.messages
          (readBatchProof 1 (ofBytes pb.data.toList)).val.pinned).input, output := .nil }
      (lcOfG G (v6BatchInit k) S a).2.2 := by
    unfold lcOfG zOfG
    exact hch
  have hz0' : ExtRel (batchChallengesG G (readSystem (ofBytes kb.data.toList)).val
      (readBatchProof 1 (ofBytes pb.data.toList)).val.headers
      (readBatchProof 1 (ofBytes pb.data.toList)).val.messages
      (readBatchProof 1 (ofBytes pb.data.toList)).val.pinned).z0
      (zOfG G (v6BatchInit k) S a).1 := by
    unfold zOfG
    exact hz0
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  have hs := hr.base.checks.shards i p P hp hP'
  have hq := hr.base.pcs i p P hp hP'
  have hin := hr.inputs i p P hp hP'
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
  have hsh : i < 2 ^ 32 := by
    have := shardHeaderListLen_eq (readBatchProof 1 (ofBytes pb.data.toList)).val.headers
    omega
  have hrank : OptIdxRanked 0 (readSystem (ofBytes kb.data.toList)).val.prepIndices :=
    (readSystem_sound _ hsys1).2.2.2.2.2.1.prepIndices_ranked
  exact pcsTailG_of_shard G hrel (decodeKey_check hk) hS hrank hfixed hp1 hok hPrel hch2 hsh
    hs.bufSize hz0' (pins_rel hrelB.2 i) hs.shape hpins hfa hs.mirrorShape
    (claimsShapeOk_of_layoutWith hs.shape hfixed hpins hfa hs.layout) hq.layout hin.inputLayout
    hin.openedBytes _

/-- **CertiFRI's pinned verifier from the mirror and runnable checks**, `Q`-parameterized (lifts
`WireBridge.verifyBatchBytesPinnedQ_of_mirrorRunnable` to arbitrary `G`). -/
theorem verifyBatchBytesPinnedQOf_of_mirrorRunnableG (G : ByteOracleFn)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : MirrorRunnableFullQG G qlog kb pb k) :
    verifyBatchBytesPinnedQOf qlog G kb cb
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true :=
  verifyBatchBytesPinnedQOf_of_mirrorTailG G hacc hk hkey hunseg hwt (mirrorRunnableG_of_full G hrun)
    (mirrorPcsTailG_of_runnable G hacc hk hkey hrun)

/-- **CertiFRI's pinned verifier from the mirror and runnable checks** (lifts
`WireBridge.verifyBatchBytesPinned_of_mirrorRunnable` to arbitrary `G`). -/
theorem verifyBatchBytesPinnedOf_of_mirrorRunnableG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : MirrorRunnableFullG G kb pb k) :
    verifyBatchBytesPinnedOf G kb cb pb = true := by
  rw [verifyBatchBytesPinnedOf_eq_q]
  exact verifyBatchBytesPinnedQOf_of_mirrorRunnableG G hacc hk hkey hunseg hwt (hrun.toQ G)

/-- Weak (`qlog = fun _ => 0`) specialization of `verifyBatchBytesPinnedQOf_of_mirrorRunnableG`. -/
theorem verifyBatchBytesPinnedWeakOf_of_mirrorRunnableG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : MirrorRunnableFullQG G (fun _ => 0) kb pb k) :
    FixedChild.verifyBatchBytesPinnedWeakOf G kb cb pb = true :=
  verifyBatchBytesPinnedQOf_of_mirrorRunnableG G hacc hk hkey hunseg hwt hrun

/-- **Recursion entry mirror and runnable checks to CertiFRI's pinned verifier** (lifts
`WireBridge.verifyBatchBytesPinned_of_recursionEntry_mirrorRunnable` to arbitrary `G`). -/
theorem verifyBatchBytesPinnedOf_of_recursionEntry_mirrorRunnableG (G : ByteOracleFn)
    {sd cd : Digest32Words} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyMultiStarkProofPureG G sd cd
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : MirrorRunnableFullG G kb pb k) :
    verifyBatchBytesPinnedOf G kb cb pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd := by
  obtain ⟨hs, hcl, -⟩ := (EntryBuffers.verifyMultiStarkProofWithFloorG_eq_one_iff G).1 hacc
  exact ⟨verifyBatchBytesPinnedOf_of_mirrorRunnableG G
    (EntryBuffers.recursionEntryG_mirrorAccepts G hacc) hk hkey hunseg hwt hrun, hs, hcl⟩

/-- **Aggregator child mirror and runnable checks to CertiFRI's pinned verifier** (lifts
`WireBridge.verifyBatchBytesPinned_of_aggrChild_mirrorRunnable` to arbitrary `G`). -/
theorem verifyBatchBytesPinnedOf_of_aggrChild_mirrorRunnableG (G : ByteOracleFn)
    {kind : Nat} {ixvmVkDigest selfVkDigest : Digest32Words} {kb cb pb : ByteArray} {k : Key}
    (hacc : aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : MirrorRunnableFullG G kb pb k) :
    verifyBatchBytesPinnedOf G kb cb pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) =
        childVkDigest kind ixvmVkDigest selfVkDigest := by
  rw [EntryBuffers.aggrVerifyChildBytesG_eq_entry G] at hacc
  obtain ⟨hpinned, hs, -⟩ :=
    verifyBatchBytesPinnedOf_of_recursionEntry_mirrorRunnableG G hacc hk hkey hunseg hwt hrun
  exact ⟨hpinned, hs⟩

/-- **Aggregator child mirror and weak runnable checks to CertiFRI's weak pinned verifier** (lifts
`WireBridge.verifyBatchBytesPinnedWeak_of_aggrChild_mirrorRunnable` to arbitrary `G`). -/
theorem verifyBatchBytesPinnedWeakOf_of_aggrChild_mirrorRunnableG (G : ByteOracleFn)
    {kind : Nat} {ixvmVkDigest selfVkDigest : Digest32Words} {kb cb pb : ByteArray} {k : Key}
    (hacc : aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hrun : MirrorRunnableFullQG G (fun _ => 0) kb pb k) :
    FixedChild.verifyBatchBytesPinnedWeakOf G kb cb pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) =
        childVkDigest kind ixvmVkDigest selfVkDigest := by
  rw [EntryBuffers.aggrVerifyChildBytesG_eq_entry G] at hacc
  obtain ⟨hs, -, -⟩ := (EntryBuffers.verifyMultiStarkProofWithFloorG_eq_one_iff G).1 hacc
  exact ⟨verifyBatchBytesPinnedWeakOf_of_mirrorRunnableG G
    (EntryBuffers.recursionEntryG_mirrorAccepts G hacc) hk hkey hunseg hwt hrun, hs⟩

/-! ## Section 5: Input Layout Derived (`WireBridge.InputLayoutDerived`) -/

/-- Oracle-parameterized `WireBridge.observeAll_ext_size`. -/
theorem observeAll_ext_sizeG (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState)
    (l : List GoldilocksExt3) :
    ((ByteOracle.challengerOf .v6Batch G).observeAll s (l.map Observation.ext)).input.size =
      s.input.size + 24 * l.length := by
  rw [CompressWrapCoreSpecG.challengerOf_observeAll_eq G]
  exact observeAll_ext_size s l

/-- Oracle-parameterized `WireBridge.widths_bound_of_pcsBufferOk`. -/
theorem widths_bound_of_pcsBufferOkG (G : ByteOracleFn) {s : Cryptix.CertiFRI.P3.ChallengerState}
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof}
    (hbuf : pcsBufferOkG G s params claims proof = true)
    {c : CommitmentOpening GoldilocksExt3 Digest} (hc : c ∈ claims.toList) :
    8 * (c.matrices.toList.map claimedWidth).sum ≤ 1024 * 2 ^ 64 :=
  widths_bound_of_pcsBufferOk (pcsBufferOkG_eq G s params claims proof ▸ hbuf) hc

/-- Oracle-parameterized `WireBridge.batchLayoutOk_of`. -/
theorem batchLayoutOk_ofG (G : ByteOracleFn) {a : PcsArgs} {params : FriParams}
    {claims : PcsClaims} {b : Nat} {c : CommitmentOpening GoldilocksExt3 Digest}
    {o : BatchOpening Goldilocks (PrunedPaths Digest)} (hc : claims[b]? = some c)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {proof : PcsProof}
    (hbuf : pcsBufferOkG G s params claims proof = true)
    (hcap : batchCap a b = .cons (digestBytesOf c.commitment) .nil)
    (hne : (batchDims params.logBlowup ((claimShape claims).getD b [])).size ≠ 0)
    (hh : (batchDims params.logBlowup ((claimShape claims).getD b [])).toList.map (·.logHeight) =
      natListToList (batchHeights a b))
    (hdepth : (natListToList (batchHeights a b)).foldr max 0 = batchDepth a b)
    {bo : BatchMultiOpening} {w : NatList} (hrel : OpeningRel bo o) (hw : OpeningWidths bo w)
    (hwd : natListToList w =
      (batchDims params.logBlowup ((claimShape claims).getD b [])).toList.map (·.width)) :
    batchLayoutOk a params (claimShape claims) b c o = true :=
  batchLayoutOk_of hc (pcsBufferOkG_eq G s params claims proof ▸ hbuf) hcap hne hh hdepth hrel hw
    hwd

/-- Oracle-parameterized `WireBridge.inputLayoutOk_of_shard` (delegates directly to
`WireBridgeG.FixedChild.inputLayoutOk_of_shardG`). -/
theorem inputLayoutOk_of_shardG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hchk : k.check = true)
    (hs : k.toPinnedSystem = some sys) (hrank : OptIdxRanked 0 m.prepIndices)
    (hfixed : sys.FixedOk) (hp1 : m.params.pinning = 1)
    (hK : ∀ kc ∈ k.circuits.toList, kc.maxConstraintDegree ≤ 33)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pinsM : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pinsM).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) (hprep : PrepOk p.preprocessedOpened)
    {ζ z0 : GoldilocksExt3} {pins : Array (Array GoldilocksExt3)} (hpr : ExtListListRel pinsM pins)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hshape : Stark.shapeOkWith qlog sys P = true)
    (hpins : Stark.shardPinsOk sys P.active pins = true)
    (hfa : FixedActive sys P.active) (hmshape : shardMirrorShapeOk m p = true)
    (hlay : proofLayoutOk (claimShape (openingClaimsPinned sys P ζ z0 pins)) P.openingProof = true)
    {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hbuf : pcsBufferOk s sys.fri (openingClaimsPinned sys P ζ z0 pins) P.openingProof = true) :
    inputLayoutOk (Struct.shardPcsArgsG G m p input shard z0m pinsM) sys.fri
      (openingClaimsPinned sys P ζ z0 pins) P.openingProof = true :=
  FixedChild.inputLayoutOk_of_shardG G hrel hchk hs hrank hfixed hp1 hK hok hP hprep hpr hshape
    hpins hfa hmshape hlay hbuf

/-- **`inputLayoutOk` of every shard of an accepted root batch** (lifts
`WireBridge.inputLayoutOk_of_root` to arbitrary `G`). -/
theorem inputLayoutOk_of_rootG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S) {i : Nat} {p : StarkWire.ShardProof} {P : Wire.ShardProof}
    (hp : (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? =
      some p)
    (hP' : a.batch.proofs[i]? = some P) {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog S P = true)
    (hms : shardMirrorShapeOk (readSystem (ofBytes kb.data.toList)).val p = true)
    (hlay : proofLayoutOk (claimShape (shardClaimsG G k S a i P)) P.openingProof = true)
    (hbuf : pcsBufferOk (mainChallenges (ByteOracle.challengerOf .v6Batch G)
      (shardStateG G k S a i) P).state S.fri (shardClaimsG G k S a i P) P.openingProof = true) :
    inputLayoutOk (mirrorShardArgsG G (readSystem (ofBytes kb.data.toList)).val
      (readBatchProof 1 (ofBytes pb.data.toList)).val i p) S.fri (shardClaimsG G k S a i P)
      P.openingProof = true := by
  obtain ⟨hpin, -, S₀, hS₀, -, -, hadm, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain rfl : S = S₀ := Option.some.inj (hS.symm.trans hS₀)
  have hfixed : S.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  have hK : ∀ kc ∈ k.circuits.toList, kc.maxConstraintDegree ≤ 33 :=
    fun kc hkc => (keyCircuits_of_keyOk hk hkey kc hkc).2.2
  obtain ⟨hrel, -, hpb, -⟩ := Struct.verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := Struct.verifyRootBytesWithFloorG_canonical G hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'
  cases ha'
  obtain ⟨hsys1, -, hvb, -⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hvb
  obtain ⟨-, -, hplen, -, -, hshs⟩ := verifyBatchWithFloorG_parts G hvb
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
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
  have hrank : OptIdxRanked 0 (readSystem (ofBytes kb.data.toList)).val.prepIndices :=
    (readSystem_sound _ hsys1).2.2.2.2.2.1.prepIndices_ranked
  have hprep : PrepOk p.preprocessedOpened := (hcan.2 p (List.mem_of_getElem? hp)).2.2
  exact FixedChild.inputLayoutOk_of_shardG G hrel (decodeKey_check hk) hS hrank hfixed hp1 hK hok
    hPrel hprep (pins_rel hrelB.2 i) hsh hpins hfa hms hlay hbuf

/-! ## Section 6: Boolean Runnable Checks and Fixtures (`WireBridge.MirrorFixture`) -/

/-- Oracle-parameterized `WireBridge.MirrorFixture.shardBQ`. -/
def shardBQG (G : ByteOracleFn) (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest) (mb : StarkWire.BatchProof)
    (a : PinnedBatch) (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof) : Bool :=
  decide (((ByteOracle.challengerOf .v6Batch G).observeAll (shardStateG G k S a i)
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    && Stark.shapeOkWith qlog S P
    && zetaOk P
      (mainChallenges (ByteOracle.challengerOf .v6Batch G) (shardStateG G k S a i) P).zeta
    && pinningPointOk S.fri.logBlowup P (zOfG G (v6BatchInit k) S a).1
    && tensorCapOk S.fri (claimShape (shardClaimsG G k S a i P))
    && proofLayoutOk (claimShape (shardClaimsG G k S a i P)) P.openingProof
    && shardMirrorShapeOk m p
    && pcsLayoutOk (mirrorShardArgsG G m mb i p) S.fri (shardClaimsG G k S a i P)
    && witnessBytesOk p.openingProof
    && pcsBufferOk
      (mainChallenges (ByteOracle.challengerOf .v6Batch G) (shardStateG G k S a i) P).state S.fri
      (shardClaimsG G k S a i P) P.openingProof
    && inputLayoutOk (mirrorShardArgsG G m mb i p) S.fri (shardClaimsG G k S a i P) P.openingProof
    && openedBytesOk p.openingProof

/-- Oracle-parameterized `WireBridge.MirrorFixture.fullAtBQ`. -/
def fullAtBQG (G : ByteOracleFn) (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest) (mb : StarkWire.BatchProof)
    (a : PinnedBatch) : Bool :=
  preambleClaimsOk k a.batch.preamble
    && decide (((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
      (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64)
    && decide (((ByteOracle.challengerOf .v6Batch G).observeAll (zOfG G (v6BatchInit k) S a).2
      (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64)
    && (shardProofListToList mb.proofs).length == a.batch.proofs.size
    && (List.range (shardProofListToList mb.proofs).length).all fun i =>
      match (shardProofListToList mb.proofs)[i]?, a.batch.proofs[i]? with
      | some p, some P => shardBQG G qlog k m S mb a i p P
      | _, _ => false

/-- `shardBQG` with the shipped shape check. -/
abbrev shardBG (G : ByteOracleFn) := shardBQG G Stark.quotientLog

/-- `fullAtBQG` with the shipped shape check. -/
abbrev fullAtBG (G : ByteOracleFn) := fullAtBQG G Stark.quotientLog

/-- Oracle-parameterized `WireBridge.MirrorFixture.mirrorRunnableFullBQ`. -/
def mirrorRunnableFullBQG (G : ByteOracleFn) (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (kb pb : ByteArray) (k : Key) : Bool :=
  match decodeBatchPinned pb, k.toPinnedSystem with
  | some a, some S =>
    fullAtBQG G qlog k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a
  | _, _ => false

/-- `mirrorRunnableFullBQG` with the shipped shape check. -/
abbrev mirrorRunnableFullBG (G : ByteOracleFn) := mirrorRunnableFullBQG G Stark.quotientLog

theorem fullAt_of_bG (G : ByteOracleFn) {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {k : Key} {m : SysKey} {S : System Goldilocks Digest}
    {mb : StarkWire.BatchProof} {a : PinnedBatch} (h : fullAtBQG G qlog k m S mb a = true) :
    MirrorRunnableFullAtQG G qlog k m S mb a := by
  simp only [fullAtBQG, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨hcl, hfs⟩, hps⟩, -⟩, hall⟩ := h
  have hsh : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
      (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
      shardBQG G qlog k m S mb a i p P = true := by
    intro i p P hp hP
    have hi := hall i (List.getElem?_eq_some_iff.mp hp).1
    rw [hp, hP] at hi
    exact hi
  have hs : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
      (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
      RunnableShardQG qlog G k m S a i p P ∧ MirrorPcsShardG G k m S mb a i p P ∧
        MirrorInputShardG G k m S mb a i p P := by
    intro i p P hp hP
    have h := hsh i p P hp hP
    simp only [shardBQG, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbuf, hshape⟩, hz⟩, hpp⟩, htc⟩, hlay⟩, hms⟩, hpl⟩, hwb⟩, hpb⟩, hin⟩,
      hob⟩ := h
    exact ⟨⟨hbuf, hshape, hz, hpp, htc, hlay, hms⟩, ⟨hpl, hwb, hpb⟩, ⟨hin, hob⟩⟩
  exact ⟨⟨⟨hcl, hfs, hps, fun i p P hp hP => (hs i p P hp hP).1⟩,
    fun i p P hp hP => (hs i p P hp hP).2.1⟩, fun i p P hp hP => (hs i p P hp hP).2.2⟩

/-- Soundness of `mirrorRunnableFullBQG` (lifts `WireBridge.MirrorFixture.mirrorRunnableFull_of_b`
to arbitrary `G`). -/
theorem mirrorRunnableFull_of_bG (G : ByteOracleFn)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat} {kb pb : ByteArray} {k : Key}
    (h : mirrorRunnableFullBQG G qlog kb pb k = true) :
    MirrorRunnableFullQG G qlog kb pb k := by
  intro a S ha hS
  simp only [mirrorRunnableFullBQG, ha, hS] at h
  exact fullAt_of_bG G h

theorem mirrorRunnableFullBG_sound (G : ByteOracleFn) {kb pb : ByteArray} {k : Key}
    (h : mirrorRunnableFullBG G kb pb k = true) :
    MirrorRunnableFullG G kb pb k := by
  intro a S ha hS
  have hf := mirrorRunnableFull_of_bG G h a S ha hS
  exact ⟨⟨⟨hf.base.checks.claimsCov, hf.base.checks.firstSize, hf.base.checks.pinnedSize,
      fun i p P hp hP =>
        have hs := hf.base.checks.shards i p P hp hP
        ⟨hs.bufSize, hs.shape, hs.zeta, hs.pinPoint, hs.tensorCap, hs.layout, hs.mirrorShape⟩⟩,
    hf.base.pcs⟩, hf.inputs⟩

/-- Oracle-parameterized `WireBridge.MirrorFixture.rootAccepts` (keeps `computeStatementDigest`
concrete). -/
def rootAcceptsG (G : ByteOracleFn) (f : MirrorFixture.Fixture) : Nat :=
  let st := computeStatementDigest (ofBytes f.key.data.toList) (ofBytes f.claims.data.toList)
  verifyRootBytesWithFloorG G 1 0 0 0 0 0 0 0 0 st.w0 st.w1 st.w2 st.w3 st.w4 st.w5 st.w6 st.w7
    (ofBytes f.key.data.toList) (ofBytes f.claims.data.toList) (ofBytes f.proof.data.toList)

/-- Oracle-parameterized `WireBridge.MirrorFixture.entryAccepts` (keeps plain `blake3HashBytes`
concrete). -/
def entryAcceptsG (G : ByteOracleFn) (f : MirrorFixture.Fixture) : Nat :=
  verifyMultiStarkProofPureG G (packDigest (blake3HashBytes (ofBytes f.key.data.toList)))
    (packDigest (blake3HashBytes (ofBytes f.claims.data.toList)))
    (ofBytes f.key.data.toList) (ofBytes f.claims.data.toList) (ofBytes f.proof.data.toList)

/-- Oracle-parameterized `WireBridge.MirrorFixture.runnable`. -/
def runnableG (G : ByteOracleFn) (f : MirrorFixture.Fixture) : Bool :=
  match decodeKey f.key with
  | some k => mirrorRunnableFullBG G f.key f.proof k
  | none => false

theorem rootAcceptsG_eq_entryAcceptsG (G : ByteOracleFn) (f : MirrorFixture.Fixture) :
    rootAcceptsG G f = entryAcceptsG G f :=
  EntryBuffers.verifyRootBytesWithFloorG_stmt_eq_entry G 1 _ _ _

theorem shardBQG_keyedDigest (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest) (mb : StarkWire.BatchProof)
    (a : PinnedBatch) (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof) :
    shardBQG Encoding.keyedDigest qlog k m S mb a i p P =
      MirrorFixture.shardBQ qlog k m S mb a i p P := by
  unfold shardBQG MirrorFixture.shardBQ
  simp only [mirrorShardArgsG_keyedDigest]
  rfl

theorem fullAtBQG_keyedDigest (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest) (mb : StarkWire.BatchProof)
    (a : PinnedBatch) :
    fullAtBQG Encoding.keyedDigest qlog k m S mb a =
      MirrorFixture.fullAtBQ qlog k m S mb a := by
  unfold fullAtBQG MirrorFixture.fullAtBQ
  simp only [shardBQG_keyedDigest]
  rfl

theorem mirrorRunnableFullBQG_keyedDigest (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (kb pb : ByteArray) (k : Key) :
    mirrorRunnableFullBQG Encoding.keyedDigest qlog kb pb k =
      MirrorFixture.mirrorRunnableFullBQ qlog kb pb k := by
  unfold mirrorRunnableFullBQG MirrorFixture.mirrorRunnableFullBQ
  simp only [fullAtBQG_keyedDigest]
  rfl

theorem rootAcceptsG_keyedDigest (f : MirrorFixture.Fixture) :
    rootAcceptsG Encoding.keyedDigest f = MirrorFixture.rootAccepts f :=
  verifyRootBytesWithFloorG_keyedDigest 1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem entryAcceptsG_keyedDigest (f : MirrorFixture.Fixture) :
    entryAcceptsG Encoding.keyedDigest f = MirrorFixture.entryAccepts f :=
  verifyMultiStarkProofPureG_keyedDigest _ _ _ _ _

theorem runnableG_keyedDigest (f : MirrorFixture.Fixture) :
    runnableG Encoding.keyedDigest f = MirrorFixture.runnable f := by
  unfold runnableG MirrorFixture.runnable
  simp only [mirrorRunnableFullBG, MirrorFixture.mirrorRunnableFullB,
    mirrorRunnableFullBQG_keyedDigest]
  rfl

/-- An accepting fixture under `rootAcceptsG`, key checks, and `runnableG` passes
`verifyBatchBytesPinnedOf G`. -/
theorem verifyBatchBytesPinnedOf_of_fixtureG (G : ByteOracleFn) (f : MirrorFixture.Fixture)
    {k : Key} (hk : decodeKey f.key = some k) (hacc : rootAcceptsG G f = 1)
    (hkey : MirrorFixture.keyChecks f = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true) (hrun : runnableG G f = true) :
    verifyBatchBytesPinnedOf G f.key f.claims f.proof = true := by
  simp only [MirrorFixture.keyChecks, hk] at hkey
  simp only [runnableG, hk] at hrun
  exact verifyBatchBytesPinnedOf_of_mirrorRunnableG G hacc hk hkey hunseg hwt
    (mirrorRunnableFullBG_sound G hrun)

/-- An accepting fixture under `entryAcceptsG`, key checks, and `runnableG` passes
`verifyBatchBytesPinnedOf G`. -/
theorem verifyBatchBytesPinnedOf_of_entryFixtureG (G : ByteOracleFn) (f : MirrorFixture.Fixture)
    {k : Key} (hk : decodeKey f.key = some k) (hacc : entryAcceptsG G f = 1)
    (hkey : MirrorFixture.keyChecks f = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true) (hrun : runnableG G f = true) :
    verifyBatchBytesPinnedOf G f.key f.claims f.proof = true :=
  verifyBatchBytesPinnedOf_of_fixtureG G f hk
    ((rootAcceptsG_eq_entryAcceptsG G f).trans hacc) hkey hunseg hwt hrun

/-! ## Section 7: Strict Root Entry (`WireBridge.StrictEntry`) -/

/-- **CertiFRI's claims bound from at most one claim** (lifts
`WireBridge.preambleClaimsOk_of_claimsAtMostOne` to arbitrary `G`). -/
theorem preambleClaimsOk_of_claimsAtMostOneG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    {a : PinnedBatch} (ha : decodeBatchPinned pb = some a) :
    preambleClaimsOk k a.batch.preamble = true := by
  obtain ⟨hpin, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨hrel, -, hpb, -⟩ := Struct.verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := Struct.verifyRootBytesWithFloorG_canonical G hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'
  cases ha'
  obtain ⟨-, -, hvb, hsame⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hvb hsame
  obtain ⟨-, hn65, -⟩ := verifyBatchWithFloorG_parts G hvb
  obtain ⟨hpairs, -⟩ := Struct.verifyBatchG_messageChecks G hvb
  rw [verifyBatchWithFloorG_claims G hvb] at hsame
  have heq := (assertSameClaims_eq_one_iff _ _).mp hsame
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

/-- Oracle-parameterized `WireBridge.restAtBQ`. -/
def restAtBQG (G : ByteOracleFn) (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest) (mb : StarkWire.BatchProof)
    (a : PinnedBatch) : Bool :=
  decide (((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
      (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64)
    && decide (((ByteOracle.challengerOf .v6Batch G).observeAll (zOfG G (v6BatchInit k) S a).2
      (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64)
    && (shardProofListToList mb.proofs).length == a.batch.proofs.size
    && (List.range (shardProofListToList mb.proofs).length).all fun i =>
      match (shardProofListToList mb.proofs)[i]?, a.batch.proofs[i]? with
      | some p, some P => shardBQG G qlog k m S mb a i p P
      | _, _ => false

/-- `restAtBQG` with the shipped shape check. -/
abbrev restAtBG (G : ByteOracleFn) := restAtBQG G Stark.quotientLog

theorem fullAtBG_eq (G : ByteOracleFn) (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) :
    fullAtBQG G qlog k m S mb a =
      (preambleClaimsOk k a.batch.preamble && restAtBQG G qlog k m S mb a) := by
  simp only [fullAtBQG, restAtBQG, Bool.and_assoc]

/-- Oracle-parameterized `WireBridge.restRunnableBQ`. -/
def restRunnableBQG (G : ByteOracleFn) (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (kb pb : ByteArray) (k : Key) : Bool :=
  match decodeBatchPinned pb, k.toPinnedSystem with
  | some a, some S =>
    restAtBQG G qlog k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a
  | _, _ => false

/-- Oracle-parameterized `WireBridge.verifyRootBytesStrictQ`. -/
def verifyRootBytesStrictQG (G : ByteOracleFn) (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (kb cb pb : ByteArray) : Bool :=
  verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) == 1
    && claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val == 1
    && match decodeKey kb with
      | some k => restRunnableBQG G qlog kb pb k
      | none => false

/-- `restRunnableBQG` with the shipped shape check. -/
abbrev restRunnableBG (G : ByteOracleFn) := restRunnableBQG G Stark.quotientLog

/-- `verifyRootBytesStrictQG` with the shipped shape check. -/
abbrev verifyRootBytesStrictG (G : ByteOracleFn) := verifyRootBytesStrictQG G Stark.quotientLog

/-- **Strict entry to CertiFRI's pinned verifier**, `Q`-parameterized (lifts
`WireBridge.verifyBatchBytesPinnedQ_of_strict` to arbitrary `G`). -/
theorem verifyBatchBytesPinnedQOf_of_strictG (G : ByteOracleFn)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (h : verifyRootBytesStrictQG G qlog r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 kb cb pb =
      true)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true) :
    verifyBatchBytesPinnedQOf qlog G kb cb
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true := by
  simp only [verifyRootBytesStrictQG, hk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hacc, hone⟩, hrest⟩ := h
  refine verifyBatchBytesPinnedQOf_of_mirrorRunnableG G hacc hk hkey hunseg hwt
    (mirrorRunnableFull_of_bG G ?_)
  unfold mirrorRunnableFullBQG
  unfold restRunnableBQG at hrest
  cases ha : decodeBatchPinned pb with
  | none => simp [ha] at hrest
  | some a =>
    cases hS : k.toPinnedSystem with
    | none => simp [ha, hS] at hrest
    | some S =>
      simp only [ha, hS] at hrest ⊢
      rw [fullAtBG_eq, preambleClaimsOk_of_claimsAtMostOneG G hacc hk hkey hone ha, hrest]
      rfl

/-- `verifyBatchBytesPinnedQOf_of_strictG` with the shipped shape check (lifts
`WireBridge.verifyBatchBytesPinned_of_strict`). -/
theorem verifyBatchBytesPinnedOf_of_strictG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (h : verifyRootBytesStrictG G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 kb cb pb = true)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true) :
    verifyBatchBytesPinnedOf G kb cb pb = true := by
  rw [verifyBatchBytesPinnedOf_eq_q]
  exact verifyBatchBytesPinnedQOf_of_strictG G (qlog := Stark.quotientLog) h hk hkey hunseg hwt

/-- Oracle-parameterized `WireBridge.MirrorFixture.strictAccepts`. -/
def strictAcceptsG (G : ByteOracleFn) (f : MirrorFixture.Fixture) : Bool :=
  let st := computeStatementDigest (ofBytes f.key.data.toList) (ofBytes f.claims.data.toList)
  verifyRootBytesStrictG G 0 0 0 0 0 0 0 0 st.w0 st.w1 st.w2 st.w3 st.w4 st.w5 st.w6 st.w7
    f.key f.claims f.proof

theorem restAtBQG_keyedDigest (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest) (mb : StarkWire.BatchProof)
    (a : PinnedBatch) :
    restAtBQG Encoding.keyedDigest qlog k m S mb a = restAtBQ qlog k m S mb a := by
  unfold restAtBQG restAtBQ
  simp only [shardBQG_keyedDigest]
  rfl

theorem restRunnableBQG_keyedDigest (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (kb pb : ByteArray) (k : Key) :
    restRunnableBQG Encoding.keyedDigest qlog kb pb k = restRunnableBQ qlog kb pb k := by
  unfold restRunnableBQG restRunnableBQ
  simp only [restAtBQG_keyedDigest]
  rfl

theorem verifyRootBytesStrictQG_keyedDigest (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat) (kb cb pb : ByteArray) :
    verifyRootBytesStrictQG Encoding.keyedDigest qlog r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6
        s7 kb cb pb =
      verifyRootBytesStrictQ qlog r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 kb cb pb := by
  unfold verifyRootBytesStrictQG verifyRootBytesStrictQ
  simp only [verifyRootBytesWithFloorG_keyedDigest, restRunnableBQG_keyedDigest]
  rfl

theorem strictAcceptsG_keyedDigest (f : MirrorFixture.Fixture) :
    strictAcceptsG Encoding.keyedDigest f = MirrorFixture.strictAccepts f :=
  verifyRootBytesStrictQG_keyedDigest Stark.quotientLog _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-! ## Section 8: Keyed Strict Root Entry (`WireBridge.StrictKeyed`) -/

/-- Oracle-parameterized `WireBridge.shardRestBQ` (`shardBQG` without the tensor cap). -/
def shardRestBQG (G : ByteOracleFn) (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest) (mb : StarkWire.BatchProof)
    (a : PinnedBatch) (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof) : Bool :=
  decide (((ByteOracle.challengerOf .v6Batch G).observeAll (shardStateG G k S a i)
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    && Stark.shapeOkWith qlog S P
    && zetaOk P
      (mainChallenges (ByteOracle.challengerOf .v6Batch G) (shardStateG G k S a i) P).zeta
    && pinningPointOk S.fri.logBlowup P (zOfG G (v6BatchInit k) S a).1
    && proofLayoutOk (claimShape (shardClaimsG G k S a i P)) P.openingProof
    && shardMirrorShapeOk m p
    && pcsLayoutOk (mirrorShardArgsG G m mb i p) S.fri (shardClaimsG G k S a i P)
    && witnessBytesOk p.openingProof
    && pcsBufferOk
      (mainChallenges (ByteOracle.challengerOf .v6Batch G) (shardStateG G k S a i) P).state S.fri
      (shardClaimsG G k S a i P) P.openingProof
    && inputLayoutOk (mirrorShardArgsG G m mb i p) S.fri (shardClaimsG G k S a i P) P.openingProof
    && openedBytesOk p.openingProof

theorem shardBG_eq (G : ByteOracleFn) (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) (i : Nat) (p : StarkWire.ShardProof)
    (P : Wire.ShardProof) :
    shardBQG G qlog k m S mb a i p P =
      (tensorCapOk S.fri (claimShape (shardClaimsG G k S a i P)) &&
        shardRestBQG G qlog k m S mb a i p P) := by
  unfold shardBQG shardRestBQG
  cases tensorCapOk S.fri (claimShape (shardClaimsG G k S a i P)) <;> simp

/-- Oracle-parameterized `WireBridge.restKeyedAtBQ`. -/
def restKeyedAtBQG (G : ByteOracleFn) (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Bool :=
  decide (((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
      (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64)
    && decide (((ByteOracle.challengerOf .v6Batch G).observeAll (zOfG G (v6BatchInit k) S a).2
      (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64)
    && (shardProofListToList mb.proofs).length == a.batch.proofs.size
    && (List.range (shardProofListToList mb.proofs).length).all fun i =>
      match (shardProofListToList mb.proofs)[i]?, a.batch.proofs[i]? with
      | some p, some P => shardRestBQG G qlog k m S mb a i p P
      | _, _ => false

/-- `shardRestBQG` with the shipped shape check. -/
abbrev shardRestBG (G : ByteOracleFn) := shardRestBQG G Stark.quotientLog

/-- `restKeyedAtBQG` with the shipped shape check. -/
abbrev restKeyedAtBG (G : ByteOracleFn) := restKeyedAtBQG G Stark.quotientLog

/-- Oracle-parameterized `WireBridge.restKeyedBQ`. -/
def restKeyedBQG (G : ByteOracleFn) (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (kb pb : ByteArray) (k : Key) : Bool :=
  match decodeBatchPinned pb, k.toPinnedSystem with
  | some a, some S =>
    restKeyedAtBQG G qlog k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a
  | _, _ => false

/-- Oracle-parameterized `WireBridge.verifyRootBytesStrictKeyedQ`. -/
def verifyRootBytesStrictKeyedQG (G : ByteOracleFn)
    (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (kb cb pb : ByteArray) : Bool :=
  verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) == 1
    && claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val == 1
    && match decodeKey kb with
      | some k => restKeyedBQG G qlog kb pb k
      | none => false

/-- `restKeyedBQG` with the shipped shape check. -/
abbrev restKeyedBG (G : ByteOracleFn) := restKeyedBQG G Stark.quotientLog

/-- `verifyRootBytesStrictKeyedQG` with the shipped shape check. -/
abbrev verifyRootBytesStrictKeyedG (G : ByteOracleFn) :=
  verifyRootBytesStrictKeyedQG G Stark.quotientLog

/-- **The per-shard tensor cap under a key passing `keyOk` and `tensorKeyOk`** (lifts
`WireBridge.tensorCap_of_bounds` to arbitrary `G`). -/
theorem tensorCap_of_boundsG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S) (hb : Ix.Cert.MultiStark.KeyBounds.tensorKeyOk S 3 = true)
    {i : Nat} {p : StarkWire.ShardProof} {P : Wire.ShardProof}
    (hp : (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? =
      some p)
    (hP : a.batch.proofs[i]? = some P) {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hshape : Stark.shapeOkWith qlog S P = true) :
    tensorCapOk S.fri (claimShape (shardClaimsG G k S a i P)) = true := by
  obtain ⟨-, -, S₀, hS₀, -, -, hadm, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain rfl : S = S₀ := Option.some.inj (hS.symm.trans hS₀)
  obtain ⟨hfixed, hheight, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  obtain ⟨hpins, -⟩ := pins_fixedActive_of_rootG G hacc hk hkey ha hS i p P hp hP
  exact Ix.Cert.MultiStark.KeyBounds.tensorCapOk_of_keyOk S P hb hshape hfixed hheight _ _ _ hpins

/-- **Keyed strict entry to CertiFRI's pinned verifier**, `Q`-parameterized (lifts
`WireBridge.verifyBatchBytesPinnedQ_of_strictKeyed` to arbitrary `G`). -/
theorem verifyBatchBytesPinnedQOf_of_strictKeyedG (G : ByteOracleFn)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (h : verifyRootBytesStrictKeyedQG G qlog r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 kb cb
      pb = true)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true) :
    verifyBatchBytesPinnedQOf qlog G kb cb
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true := by
  simp only [verifyRootBytesStrictKeyedQG, hk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hacc, hone⟩, hrest⟩ := h
  refine verifyBatchBytesPinnedQOf_of_strictG G (r0 := r0) (r1 := r1) (r2 := r2) (r3 := r3)
    (r4 := r4) (r5 := r5) (r6 := r6) (r7 := r7) (s0 := s0) (s1 := s1) (s2 := s2) (s3 := s3)
    (s4 := s4) (s5 := s5) (s6 := s6) (s7 := s7) ?_ hk hkey hunseg hwt
  simp only [verifyRootBytesStrictQG, hk, hacc, hone, beq_self_eq_true, Bool.true_and]
  unfold Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk at hbounds
  rw [hk] at hbounds
  unfold restKeyedBQG at hrest
  unfold restRunnableBQG
  cases ha : decodeBatchPinned pb with
  | none => simp [ha] at hrest
  | some a =>
    cases hS : k.toPinnedSystem with
    | none => simp [ha, hS] at hrest
    | some S =>
      simp only [hS] at hbounds
      simp only [ha, hS] at hrest ⊢
      unfold restKeyedAtBQG at hrest
      unfold restAtBQG
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hrest ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hrest
      refine ⟨⟨⟨h1, h2⟩, h3⟩, fun i hi => ?_⟩
      have hi' := h4 i hi
      cases hp : (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]?
        with
      | none => simp [hp] at hi'
      | some p =>
        cases hP : a.batch.proofs[i]? with
        | none => simp [hp, hP] at hi'
        | some P =>
          simp only [hp, hP] at hi' ⊢
          rw [shardBG_eq, hi', Bool.and_true]
          have hshape : Stark.shapeOkWith qlog S P = true := by
            simp only [shardRestBQG, Bool.and_eq_true] at hi'
            exact hi'.1.1.1.1.1.1.1.1.1.2
          exact tensorCap_of_boundsG G hacc hk hkey ha hS hbounds hp hP hshape

/-- `verifyBatchBytesPinnedQOf_of_strictKeyedG` with the shipped shape check (lifts
`WireBridge.verifyBatchBytesPinned_of_strictKeyed`). -/
theorem verifyBatchBytesPinnedOf_of_strictKeyedG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (h : verifyRootBytesStrictKeyedG G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 kb cb pb =
      true)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true) :
    verifyBatchBytesPinnedOf G kb cb pb = true := by
  rw [verifyBatchBytesPinnedOf_eq_q]
  exact verifyBatchBytesPinnedQOf_of_strictKeyedG G (qlog := Stark.quotientLog) h hk hkey hunseg
    hwt hbounds

/-- Oracle-parameterized `WireBridge.MirrorFixture.strictKeyedAccepts`. -/
def strictKeyedAcceptsG (G : ByteOracleFn) (f : MirrorFixture.Fixture) : Bool :=
  let st := computeStatementDigest (ofBytes f.key.data.toList) (ofBytes f.claims.data.toList)
  verifyRootBytesStrictKeyedG G 0 0 0 0 0 0 0 0 st.w0 st.w1 st.w2 st.w3 st.w4 st.w5 st.w6 st.w7
    f.key f.claims f.proof

theorem shardRestBQG_keyedDigest (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest) (mb : StarkWire.BatchProof)
    (a : PinnedBatch) (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof) :
    shardRestBQG Encoding.keyedDigest qlog k m S mb a i p P =
      shardRestBQ qlog k m S mb a i p P := by
  unfold shardRestBQG shardRestBQ
  simp only [mirrorShardArgsG_keyedDigest]
  rfl

theorem restKeyedAtBQG_keyedDigest (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest) (mb : StarkWire.BatchProof)
    (a : PinnedBatch) :
    restKeyedAtBQG Encoding.keyedDigest qlog k m S mb a =
      restKeyedAtBQ qlog k m S mb a := by
  unfold restKeyedAtBQG restKeyedAtBQ
  simp only [shardRestBQG_keyedDigest]
  rfl

theorem restKeyedBQG_keyedDigest (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (kb pb : ByteArray) (k : Key) :
    restKeyedBQG Encoding.keyedDigest qlog kb pb k = restKeyedBQ qlog kb pb k := by
  unfold restKeyedBQG restKeyedBQ
  simp only [restKeyedAtBQG_keyedDigest]
  rfl

theorem verifyRootBytesStrictKeyedQG_keyedDigest (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat) (kb cb pb : ByteArray) :
    verifyRootBytesStrictKeyedQG Encoding.keyedDigest qlog r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4
        s5 s6 s7 kb cb pb =
      verifyRootBytesStrictKeyedQ qlog r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 kb cb pb :=
  by
  unfold verifyRootBytesStrictKeyedQG verifyRootBytesStrictKeyedQ
  simp only [verifyRootBytesWithFloorG_keyedDigest, restKeyedBQG_keyedDigest]
  rfl

theorem strictKeyedAcceptsG_keyedDigest (f : MirrorFixture.Fixture) :
    strictKeyedAcceptsG Encoding.keyedDigest f = MirrorFixture.strictKeyedAccepts f :=
  verifyRootBytesStrictKeyedQG_keyedDigest Stark.quotientLog _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-! ## Section 9: Derived Strict Root Entry (`WireBridge.StrictDerived`) -/

/-- Oracle-parameterized `WireBridge.shardCoreBQ`, definitionally equal to
`WireBridgeG.FixedChild.shardCoreBQG qlog G`. -/
abbrev shardCoreBQG (G : ByteOracleFn) (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest) (a : PinnedBatch) (i : Nat)
    (p : StarkWire.ShardProof) (P : Wire.ShardProof) : Bool :=
  FixedChild.shardCoreBQG qlog G k m S a i p P

theorem shardRestBG_eq (G : ByteOracleFn) (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) (i : Nat) (p : StarkWire.ShardProof)
    (P : Wire.ShardProof) :
    shardRestBQG G qlog k m S mb a i p P =
      (proofLayoutOk (claimShape (shardClaimsG G k S a i P)) P.openingProof
        && pcsLayoutOk (mirrorShardArgsG G m mb i p) S.fri (shardClaimsG G k S a i P)
        && inputLayoutOk (mirrorShardArgsG G m mb i p) S.fri (shardClaimsG G k S a i P)
          P.openingProof
        && shardCoreBQG G qlog k m S a i p P) := by
  unfold shardRestBQG shardCoreBQG FixedChild.shardCoreBQG
  cases proofLayoutOk (claimShape (shardClaimsG G k S a i P)) P.openingProof <;>
    cases pcsLayoutOk (mirrorShardArgsG G m mb i p) S.fri (shardClaimsG G k S a i P) <;>
    cases inputLayoutOk (mirrorShardArgsG G m mb i p) S.fri (shardClaimsG G k S a i P)
      P.openingProof <;>
    simp

/-- Oracle-parameterized `WireBridge.restDerivedAtBQ`, definitionally equal to
`WireBridgeG.FixedChild.restDerivedAtBQG qlog G`. -/
abbrev restDerivedAtBQG (G : ByteOracleFn) (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Bool :=
  FixedChild.restDerivedAtBQG qlog G k m S mb a

/-- Oracle-parameterized `WireBridge.restDerivedBQ`, definitionally equal to
`WireBridgeG.FixedChild.restDerivedBQG qlog G`. -/
abbrev restDerivedBQG (G : ByteOracleFn) (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (kb pb : ByteArray) (k : Key) : Bool :=
  FixedChild.restDerivedBQG qlog G kb pb k

/-- Oracle-parameterized `WireBridge.verifyRootBytesStrictDerivedQ`. -/
def verifyRootBytesStrictDerivedQG (G : ByteOracleFn)
    (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (kb cb pb : ByteArray) : Bool :=
  verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) == 1
    && claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val == 1
    && match decodeKey kb with
      | some k => restDerivedBQG G qlog kb pb k
      | none => false

/-- `verifyRootBytesStrictDerivedQG` with the shipped shape check. -/
abbrev verifyRootBytesStrictDerivedG (G : ByteOracleFn) :=
  verifyRootBytesStrictDerivedQG G Stark.quotientLog

/-- `verifyRootBytesStrictDerivedQG` with the weak shape check `Stark.shapeOkWeak`. -/
abbrev verifyRootBytesStrictDerivedWeakG (G : ByteOracleFn) :=
  verifyRootBytesStrictDerivedQG G (fun _ => 0)

/-- **Derived strict entry to CertiFRI's pinned verifier**, `Q`-parameterized (lifts
`WireBridge.verifyBatchBytesPinnedQ_of_strictDerived` to arbitrary `G`). -/
theorem verifyBatchBytesPinnedQOf_of_strictDerivedG (G : ByteOracleFn)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (h : verifyRootBytesStrictDerivedQG G qlog r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      kb cb pb = true)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true) :
    verifyBatchBytesPinnedQOf qlog G kb cb
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true := by
  simp only [verifyRootBytesStrictDerivedQG, hk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hacc, hone⟩, hrest⟩ := h
  refine verifyBatchBytesPinnedQOf_of_strictKeyedG G (r0 := r0) (r1 := r1) (r2 := r2) (r3 := r3)
    (r4 := r4) (r5 := r5) (r6 := r6) (r7 := r7) (s0 := s0) (s1 := s1) (s2 := s2) (s3 := s3)
    (s4 := s4) (s5 := s5) (s6 := s6) (s7 := s7) ?_ hk hkey hunseg hwt hbounds
  simp only [verifyRootBytesStrictKeyedQG, hk, hacc, hone, beq_self_eq_true, Bool.true_and]
  unfold restDerivedBQG FixedChild.restDerivedBQG at hrest
  unfold restKeyedBQG
  cases ha : decodeBatchPinned pb with
  | none => simp [ha] at hrest
  | some a =>
    cases hS : k.toPinnedSystem with
    | none => simp [ha, hS] at hrest
    | some S =>
      simp only [ha, hS] at hrest ⊢
      unfold FixedChild.restDerivedAtBQG at hrest
      unfold restKeyedAtBQG
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hrest ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hrest
      refine ⟨⟨⟨h1, h2⟩, h3⟩, fun i hi => ?_⟩
      have hi' := h4 i hi
      split at hi'
      · rename_i p P hp hP
        simp only [hp, hP]
        have hcore := hi'
        simp only [FixedChild.shardCoreBQG, Bool.and_eq_true] at hcore
        obtain ⟨⟨⟨⟨⟨⟨⟨-, hshape⟩, -⟩, -⟩, hms⟩, -⟩, hbuf⟩, -⟩ := hcore
        have hlay : proofLayoutOk (claimShape (shardClaimsG G k S a i P)) P.openingProof = true :=
          Struct.proofLayoutOk_of_rootG G hacc hk hkey ha hS hp hP hshape
        have hpcsLay : pcsLayoutOk (mirrorShardArgsG G (readSystem (ofBytes kb.data.toList)).val
            (readBatchProof 1 (ofBytes pb.data.toList)).val i p) S.fri (shardClaimsG G k S a i P) =
            true :=
          Struct.pcsLayoutOk_shardClaimsG G hacc hk hkey ha hS hp hP hshape
        rw [shardRestBG_eq, hlay, hpcsLay,
          inputLayoutOk_of_rootG G hacc hk hkey ha hS hp hP hshape hms hlay hbuf,
          Bool.true_and, Bool.true_and, Bool.true_and]
        exact hi'
      · exact absurd hi' (by simp)

/-- `verifyBatchBytesPinnedQOf_of_strictDerivedG` with the shipped shape check (lifts
`WireBridge.verifyBatchBytesPinned_of_strictDerived`). -/
theorem verifyBatchBytesPinnedOf_of_strictDerivedG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (h : verifyRootBytesStrictDerivedG G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 kb cb
      pb = true)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true) :
    verifyBatchBytesPinnedOf G kb cb pb = true := by
  rw [verifyBatchBytesPinnedOf_eq_q]
  exact verifyBatchBytesPinnedQOf_of_strictDerivedG G (qlog := Stark.quotientLog) h hk hkey hunseg
    hwt hbounds

/-- **Weak derived strict entry to CertiFRI's weak pinned verifier** (lifts
`WireBridge.verifyBatchBytesPinnedWeak_of_strictDerived` to arbitrary `G`). -/
theorem verifyBatchBytesPinnedWeakOf_of_strictDerivedG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (h : verifyRootBytesStrictDerivedWeakG G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 kb cb
      pb = true)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true) :
    FixedChild.verifyBatchBytesPinnedWeakOf G kb cb pb = true :=
  verifyBatchBytesPinnedQOf_of_strictDerivedG G (qlog := fun _ => 0) h hk hkey hunseg hwt hbounds

/-- Oracle-parameterized `WireBridge.MirrorFixture.strictDerivedAccepts`. -/
def strictDerivedAcceptsG (G : ByteOracleFn) (f : MirrorFixture.Fixture) : Bool :=
  let st := computeStatementDigest (ofBytes f.key.data.toList) (ofBytes f.claims.data.toList)
  verifyRootBytesStrictDerivedG G 0 0 0 0 0 0 0 0 st.w0 st.w1 st.w2 st.w3 st.w4 st.w5 st.w6 st.w7
    f.key f.claims f.proof

theorem verifyRootBytesStrictDerivedQG_keyedDigest
    (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat) (kb cb pb : ByteArray) :
    verifyRootBytesStrictDerivedQG Encoding.keyedDigest qlog r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3
        s4 s5 s6 s7 kb cb pb =
      verifyRootBytesStrictDerivedQ qlog r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 kb cb
        pb := by
  unfold verifyRootBytesStrictDerivedQG verifyRootBytesStrictDerivedQ
  simp only [verifyRootBytesWithFloorG_keyedDigest, restDerivedBQG,
    FixedChild.restDerivedBQG_keyedDigest]
  rfl

theorem strictDerivedAcceptsG_keyedDigest (f : MirrorFixture.Fixture) :
    strictDerivedAcceptsG Encoding.keyedDigest f = MirrorFixture.strictDerivedAccepts f :=
  verifyRootBytesStrictDerivedQG_keyedDigest Stark.quotientLog _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-! ## Section 10: Fixed-Child PCS-Bridge Closure -/

/-- Discharge `WireBridgeG.FixedChild.FixedChildPcsRunBridge` unconditionally for every oracle `G`
from `FixedChild.RunG`, `decodeKey`, and `Pinned.keyOk`. -/
theorem fixedChildPcsRunBridgeG (G : ByteOracleFn) {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {kb cb pb : ByteArray} {k : Key} (r : FixedChild.RunG G kb cb pb) (hk : decodeKey kb = some k)
    (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true) :
    FixedChild.FixedChildPcsRunBridge qlog G kb pb k := by
  intro a S _ha hS hrelB hfull i h p P hch hz0 hsh hh hp hP hok
  obtain ⟨hpin, -, S₀, hS₀, -, -, hadm, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain rfl : S = S₀ := Option.some.inj (hS.symm.trans hS₀)
  have hfixed : S.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  have hrel := readSystem_decodeKey kb hk r.keyRead
  have hrank := (readSystem_sound _ r.keyRead).2.2.2.2.2.1.prepIndices_ranked
  have hp1 : (WireBridge.FixedChild.sys kb).params.pinning = 1 := by
    change (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  obtain ⟨P', hP', hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  rw [Array.getElem?_toList, hP] at hP'; cases hP'
  obtain ⟨hpins, hfa⟩ := FixedChild.pins_fixedActive_of_fixedG G hrel (decodeKey_check hk) hS hp1
    hrelB r.challenges hh hp hP hok
  have hs := hfull.base.checks.shards i p P hp hP
  have hq := hfull.base.pcs i p P hp hP
  have hin := hfull.inputs i p P hp hP
  exact pcsRunOf_of_shardG G hrel (decodeKey_check hk) hS hrank hfixed hp1 hok hPrel hch hsh
    hs.bufSize hz0 (pins_rel hrelB.2 i) hs.shape hpins hfa hs.mirrorShape hs.tensorCap
    (claimsShapeOk_of_layoutWith hs.shape hfixed hpins hfa hs.layout) hq.layout hq.witnessBytes
    hq.pcsBuffer hin.inputLayout hin.openedBytes

/-- Discharge `WireBridgeG.FixedChild.FixedChildPcsBridge` unconditionally for every oracle `G`. -/
theorem fixedChildPcsBridgeG (G : ByteOracleFn) {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {kb cb pb : ByteArray} {k : Key} (r : FixedChild.RunG G kb cb pb) (hk : decodeKey kb = some k)
    (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true) :
    FixedChild.FixedChildPcsBridge qlog G kb pb k :=
  FixedChild.fixedChildPcsBridge_of_run r hk hkey (fixedChildPcsRunBridgeG G r hk hkey)

/-- Unconditional oracle-parametric `FixedChild.RunG.pinned`. -/
theorem fixedChild_runG_pinned (G : ByteOracleFn) {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {kb cb pb : ByteArray} {k : Key} {tbl : MultiStark.FixedIxvmKey.FlatIxvmTables}
    (r : FixedChild.RunG G kb cb pb) (hk : decodeKey kb = some k)
    (checks : WireBridge.FixedChild.keyChecks tbl kb k = true)
    (t : WireBridge.FixedChild.TableChecks tbl pb)
    (rest : FixedChild.restDerivedBQG qlog G kb pb k = true) :
    verifyBatchBytesPinnedQOf qlog G kb cb
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true := by
  have hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true := by
    simp only [WireBridge.FixedChild.keyChecks, Bool.and_eq_true] at checks
    exact checks.1.1.1.1.1
  exact r.pinned_of_pcsRun hk checks t rest (fixedChildPcsRunBridgeG G r hk hkey)

/-- Unconditional weak pinned acceptance under oracle `G` from `FixedChild.checkKey` and
`FixedChild.acceptsG`. -/
theorem fixedChild_pinnedWeak_of_acceptsG (G : ByteOracleFn) {kb cb pb : ByteArray}
    (key : WireBridge.FixedChild.checkKey kb = true)
    (acc : FixedChild.acceptsG G kb cb pb = true) :
    FixedChild.verifyBatchBytesPinnedWeakOf G kb cb pb = true := by
  obtain ⟨_, k₀, _, hk₀, checks⟩ := WireBridge.FixedChild.checkKey_spec.mp key
  have hkey : Ix.Cert.MultiStark.Pinned.keyOk k₀ = true := by
    simp only [WireBridge.FixedChild.keyChecks, Bool.and_eq_true] at checks
    exact checks.1.1.1.1.1
  exact FixedChild.pinnedWeak_of_acceptsG_of_pcsRun key acc fun k hk => by
    cases Option.some.inj (hk.symm.trans hk₀)
    exact fixedChildPcsRunBridgeG G (FixedChild.runG_of_acceptsG acc) hk₀ hkey

/-- Unconditional strong pinned acceptance under oracle `G` from `FixedChild.checkKey`,
`FixedChild.acceptsG`, and `batchQuotientDomainOk`. -/
theorem fixedChild_pinned_of_domainG (G : ByteOracleFn) {kb cb pb : ByteArray} {k : Key}
    (key : WireBridge.FixedChild.checkKey kb = true)
    (acc : FixedChild.acceptsG G kb cb pb = true)
    (hk : decodeKey kb = some k) (dom : batchQuotientDomainOk k pb = true) :
    verifyBatchBytesPinnedOf G kb cb pb = true :=
  FixedChild.verifyBatchBytesPinnedOf_of_weak_domain hk
    (fixedChild_pinnedWeak_of_acceptsG G key acc) dom

/-- Unconditional strong pinned acceptance under oracle `G` from `FixedChild.checkKey`,
`FixedChild.acceptsG`, and `batchLogDegLeB 23`. -/
theorem fixedChild_pinned_of_log23G (G : ByteOracleFn) {kb cb pb : ByteArray}
    (key : WireBridge.FixedChild.checkKey kb = true)
    (acc : FixedChild.acceptsG G kb cb pb = true)
    (deg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true) :
    verifyBatchBytesPinnedOf G kb cb pb = true := by
  obtain ⟨-, k, -, hk, -⟩ := WireBridge.FixedChild.checkKey_spec.mp key
  exact FixedChild.verifyBatchBytesPinnedOf_of_weak_log23 hk
    (fixedChild_pinnedWeak_of_acceptsG G key acc) deg

/-! ## Section 11: Axiom Locks -/

/-- info: 'WireBridgeG.MirrorStrict.mirrorRosAgreeG_of_pinnedWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mirrorRosAgreeG_of_pinnedWith

/-- info: 'WireBridgeG.MirrorStrict.verifyBatchBytesPinnedOf_of_mirrorRunnableG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytesPinnedOf_of_mirrorRunnableG

/-- info: 'WireBridgeG.MirrorStrict.verifyBatchBytesPinnedOf_of_strictDerivedG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytesPinnedOf_of_strictDerivedG

/-- info: 'WireBridgeG.MirrorStrict.verifyBatchBytesPinnedWeakOf_of_strictDerivedG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytesPinnedWeakOf_of_strictDerivedG

/-- info: 'WireBridgeG.MirrorStrict.fixedChild_pinnedWeak_of_acceptsG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedChild_pinnedWeak_of_acceptsG

end WireBridgeG.MirrorStrict
