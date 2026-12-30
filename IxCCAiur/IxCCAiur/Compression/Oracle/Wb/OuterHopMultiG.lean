import IxCCAiur.Compression.Oracle.Wb.MmcsG
import IxCCAiur.Compression.Oracle.Wb.CoreSpecG
import IxCCAiur.Compression.Oracle.Wb.TranscriptG
import IxCCAiur.Compression.Oracle.Wb.AcceptG
import IxCCAiur.Compression.Oracle.Wb.StructG
import IxCCAiur.Compression.Oracle.Wb.EntryBuffersG
import IxCCAiur.Compression.Oracle.Wb.PcsInputCommitG
import IxCCAiur.Compression.Oracle.Wb.PcsMultiBaseG
import IxCCAiur.Compression.WireBridge.PcsQueriesMulti
import IxCCAiur.Compression.WireBridge.RosAgreeMulti
import IxCCAiur.Compression.WireBridge.PcsCommitsMulti
import IxCCAiur.Compression.WireBridge.PcsRunMulti
import IxCCAiur.Compression.WireBridge.OuterHopBudget

/-! # Oracle-Parametric Multi-Arity Opening-Proof Agreement and Outer-Hop Budget (`WireBridgeG.OuterHopMulti`)

Lifts the oracle-tainted declarations of the multi-arity opening-proof agreement modules
(`WireBridge.PcsQueriesMulti`, `WireBridge.RosAgreeMulti`, `WireBridge.PcsCommitsMulti`,
`WireBridge.PcsRunMulti`) and the seven oracle-tainted budget/policy extraction theorems of
`WireBridge.OuterHopBudget` from concrete Protocol `v6` keyed BLAKE3 to an arbitrary byte-level
oracle `G : CompressWrapPureG.ByteOracleFn`, targeting `WireBridgeG.PcsMulti.PcsRunMultiOf G` and
`verifyClaimsFromTensorMultiArity`.

## Reuse and Boundary

All hash-free definitions and lemmas are reused directly from `WireBridge.*` without duplication:
* `WireBridge.PcsQueriesMulti`: `queryRosMulti`, `pcsLevelsMulti`, `pcsResultsMulti`,
  `checkQueryTensorMulti_ok_of_mirror`, `sibsAt_relMulti`, `range_map_siblingsMulti`.
* `WireBridge.RosAgreeMulti`: `rollRel_of_heightsMulti`, `verifyQueryMulti_buckets_hit`,
  `toModel_queryRosMulti`, `size_queryRosMulti`, `rosAgreeMulti_core`.
* `WireBridge.PcsCommitsMulti`: `flatExtList`, `flatRowMulti`, `flatRow4`, `flatRow8`,
  `u64ListLen_flatRowMulti`, `rowsRel_flatRowMulti`, `rowsRel_flatten4`, `rowsRel_flatten8`,
  `flatRow2_eq_flatRowMulti`, `flatRow4_eq_flatRowMulti`, `flatRow8_eq_flatRowMulti`,
  `flatten4_reconEvals4`, `flatten8_reconEvals8`, `chainRow_size`, `checkQueryTensorMulti_rows_size`,
  `verifyQueryMulti_rows_multi`, `queryRowsMulti_of_mirror`, `RowsFromMulti`,
  `peelRoundRows_rel_multi`, and `verifyQueryMulti_rows_multi_ex`.
* `WireBridge.OuterHopBudget`: all 50 hash-free profile, row-budget, unsegmented-ROM, message-policy,
  and preamble-coverage definitions and theorems (only the 7 lemmas invoking `verifyShardWithFloor`,
  `verifyBatchWithFloor`, or `verifyRootBytesWithFloor` are lifted below).
* `WireBridge.PcsRunMulti`: `pcsChallengesMulti_weightsAgree` is already lifted as
  `WireBridgeG.PcsMulti.pcsChallengesMultiG_weightsAgree`.

## Contents

1. **Transparent predicates (`abbrev`) and `ChalAgreeG` adapter:** reuses the transparent
   `PcsInputCommit.ChalAgreeG` and `PcsInputCommit.PcsInputAgreeG` directly, bridges to
   `PcsMulti.ChalAgreeG`, and defines `PcsQueriesAgreeMultiG`, `PcsQueriesAgreeMultiWG`,
   `PcsCommitsAgreeMultiG`, `PcsCommitsAgreeMultiWG`, `MirrorRosAgreeMultiAtG`,
   `MirrorRosAgreeMultiG`, and `PcsItemsAgreeG`. Note that `WireBridgeG.v6InputMmcsOf G`,
   `WireBridgeG.v6FriMmcsOf G`, and `WireBridgeG.challenger3V6BatchOf G` are definitionally equal
   (`rfl`) to `AcceptG.v6InputMmcsOf G`, `AcceptG.v6FriMmcsOf G`, and
   `AcceptG.challenger3V6BatchOf G`.
2. **Multi-arity query agreement (`WireBridge.PcsQueriesMulti`):** `queriesOkMultiG_of_rosAgree`
   and `pcsQueriesAgreeMultiWG_of_rosAgree`.
3. **Multi-arity reduced-opening agreement (`WireBridge.RosAgreeMulti`):**
   `mirrorRosAgreeMultiG_of_items`, `pcsItemsAgreeG_of_pinnedWith`,
   `mirrorRosAgreeMultiG_of_pinnedWith`, `mirrorRosAgreeMultiG_of_pinned`, and
   `pcsQueriesAgreeMultiWG_of_pinned`.
4. **Multi-arity commit-phase openings (`WireBridge.PcsCommitsMulti`):**
   `commitRound_prunedMmcs_widthG`, `commitRound_prunedMmcs_multiG`,
   `verifyCommitMultiG_rounds_multi`, `commitChecksMultiG_of_verifyCommitMultiG`,
   `commitChecksMultiG_of_pcsArgs`, and `commitChecksMultiG_of_claims`.
5. **Multi-arity `PcsRunMultiOf G` and shard PCS checks (`WireBridge.PcsRunMulti`):**
   `pcsQueriesAgreeMultiWG_of`, `pcsCommitsAgreeMultiWG_of`, `pcsCommitsAgreeMultiWG_of_rosAgree`,
   `pcsCommitsAgreeMultiWG_of_pinned`, `pcsRunMultiOf_of_agree`, `pcsRunMultiOf_of_agreeW`,
   `pcsRunMultiOf_of_rosAgree`, `pcsRunMultiOf_of_pinned`,
   `verifyClaimsFromTensorMultiArity_of_pinnedG`, `pcsRunMultiOf_of_mirrorG`,
   `verifyClaimsFromTensorMultiArity_of_mirror_multiG`, `pcs_of_mirror_multiWG`,
   `pcs_of_mirror_multiG`, `pcsRunMultiOf_of_shard_pinned`,
   `verifyClaimsFromTensorMultiArity_of_mirror_pinnedG`, and `pcs_of_mirror_pinned_multiG`.
6. **Outer-hop budget and policy extraction (`WireBridge.OuterHopBudget`):**
   `verifyShardG_floorParams`, `verifyBatchG_floorParams`, `verifyBatchG_keyLogBlowup_le`,
   `verifyBatchG_unsegmentedRomOk`, `preambleCoveredOk_segG`, `preambleCoveredOk_tiling2G`, and
   `verifyRootBytesWithFloorG_outerPolicy`.
7. **`keyedDigest` specialization lemmas and `#print axioms` guards.**
-/

set_option autoImplicit false

namespace WireBridgeG.OuterHopMulti

open StarkWire CompressWrapPure CompressWrapSpec CompressWrapPureG CompressWrapCoreSpecG
open WireBridge
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding
open Cryptix.CertiFRI.Exec.Stark

/-! ## Private Helpers -/

private theorem len_extractStepArities : ∀ steps : CommitPhaseMultiStepList,
    (natListToList (extractStepArities steps)).length = commitStepListLen steps
  | .nil => rfl
  | .cons _ rest => by
    simp only [extractStepArities, natListToList, List.length_cons, commitStepListLen,
      len_extractStepArities rest]
    omega

private theorem prepRows_unique {prepOpt : PreprocessedOpt} {io3 : BatchMultiOpeningList}
    {p₁ p₂ : U64List3} (h₁ : PrepRows prepOpt io3 p₁) (h₂ : PrepRows prepOpt io3 p₂) :
    p₁ = p₂ := by
  cases prepOpt with
  | noPreprocessed => exact h₁.2.trans h₂.2.symm
  | somePreprocessed _ =>
    obtain ⟨b₁, hb₁, hp₁⟩ := h₁
    obtain ⟨b₂, hb₂, hp₂⟩ := h₂
    obtain rfl : b₁ = b₂ := by simpa using hb₁.symm.trans hb₂
    exact hp₁.trans hp₂.symm

private theorem lrel_rowsRel_round_multi {i nq : Nat}
    {rowsC : Array (List (Array GoldilocksExt3))} (hrc : rowsC.size = nq) {L : List U64ListList}
    (h : LRel (fun q cr => q = .cons (flatRowMulti (cr.getD i #[])) .nil) L rowsC.toList) :
    LRel RowsRel L (((Array.ofFn (n := nq) fun t =>
        #[(rowsC.getD t.val []).getD i #[]]).map
        fun r => (flatRows r.toList).toArray).toList) := by
  have heq : ((Array.ofFn (n := nq) fun t =>
        #[(rowsC.getD t.val []).getD i #[]]).map
        fun r => (flatRows r.toList).toArray).toList =
      rowsC.toList.map fun cr => #[flatten3 (cr.getD i #[])] := by
    subst hrc
    apply List.ext_getElem
    · simp
    · intro t _ _
      simp [flatRows, Array.getD_eq_getD_getElem?]
  rw [heq]
  exact LRel.map_right _ (fun _ _ hq => by rw [hq]; exact rowsRel_flatRowMulti _) h

private theorem widths_round_multi {lh nq i w : Nat}
    {rowsC : Array (List (Array GoldilocksExt3))}
    (hw : ∀ t, t < nq → ((rowsC.getD t []).getD i #[]).size = w) :
    ∀ r ∈ (Array.ofFn (n := nq) fun t => #[(rowsC.getD t.val []).getD i #[]]).toList,
      Merkle.widthsMatch [⟨w, lh⟩] r.toList = true := by
  intro r hr
  simp only [Array.toList_ofFn, List.mem_ofFn] at hr
  obtain ⟨t, rfl⟩ := hr
  simp only [Merkle.widthsMatch, Bool.and_eq_true, beq_iff_eq, and_true]
  exact hw t.val t.isLt

private theorem ite_nat01 {c : Prop} [Decidable c] {a b : Nat}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (if c then a else b) = 0 ∨ (if c then a else b) = 1 := by
  split <;> assumption

private theorem checkSecurityFloor_zero_or_one (p : SysParams) :
    checkSecurityFloor p = 0 ∨ checkSecurityFloor p = 1 := by
  unfold checkSecurityFloor
  dsimp only
  repeat (first | apply ite_nat01 | exact Or.inl rfl | exact Or.inr rfl)

private theorem assertUnsegmentedRomShardsOk_zero_or_one (cs : SysCircuitList)
    (hs : ShardHeaderList) :
    assertUnsegmentedRomShardsOk cs hs = 0 ∨ assertUnsegmentedRomShardsOk cs hs = 1 := by
  unfold assertUnsegmentedRomShardsOk
  repeat (first | apply ite_nat01 | exact Or.inl rfl | exact Or.inr rfl)

/-! ## Section 1: Transparent Predicates and `ChalAgreeG` Adapter -/

/-- Convert `PcsMulti.ChalAgreeG` to the transparent conjunction `PcsInputCommit.ChalAgreeG`. -/
theorem chalAgreeG_of_pcsMulti {G : ByteOracleFn} {a : PcsArgs}
    {ch : TensorChallenges GoldilocksExt3} (h : PcsMulti.ChalAgreeG G a ch) :
    PcsInputCommit.ChalAgreeG G a ch :=
  ⟨h.col, h.open_, h.betas, h.indices, h.valid⟩

/-- Convert the transparent conjunction `PcsInputCommit.ChalAgreeG` to `PcsMulti.ChalAgreeG`. -/
theorem chalAgreeG_to_pcsMulti {G : ByteOracleFn} {a : PcsArgs}
    {ch : TensorChallenges GoldilocksExt3} (h : PcsInputCommit.ChalAgreeG G a ch) :
    PcsMulti.ChalAgreeG G a ch :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Equivalence between `PcsInputCommit.ChalAgreeG` and `PcsMulti.ChalAgreeG`. -/
theorem chalAgreeG_iff_pcsMulti (G : ByteOracleFn) (a : PcsArgs)
    (ch : TensorChallenges GoldilocksExt3) :
    PcsInputCommit.ChalAgreeG G a ch ↔ PcsMulti.ChalAgreeG G a ch :=
  ⟨chalAgreeG_to_pcsMulti, chalAgreeG_of_pcsMulti⟩

/-- Oracle-parametric `WireBridge.PcsQueriesAgreeMulti`: at any CertiFRI challenges agreeing with
`pcsFriVerifyG G`, every query passes `checkQueryTensorMulti` along `arities`. -/
abbrev PcsQueriesAgreeMultiG (G : ByteOracleFn) (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (arities : List Nat) (proof : PcsProof) : Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3, PcsInputCommit.ChalAgreeG G a ch →
    (pcsResultsMulti params claims arities proof ch).all (·.ok) = true

/-- Oracle-parametric `WireBridge.PcsQueriesAgreeMultiW`: at any CertiFRI challenges agreeing with
`pcsFriVerifyG G` whose schedule weights satisfy `WeightsAgree`, every query passes
`checkQueryTensorMulti` along `arities`. -/
abbrev PcsQueriesAgreeMultiWG (G : ByteOracleFn) (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (arities : List Nat) (proof : PcsProof) : Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3, PcsInputCommit.ChalAgreeG G a ch →
    WeightsAgree params claims ch →
    (pcsResultsMulti params claims arities proof ch).all (·.ok) = true

/-- Oracle-parametric `WireBridge.PcsCommitsAgreeMulti`: at any CertiFRI challenges agreeing with
`pcsFriVerifyG G`, the rows of CertiFRI's multi-arity fold chains open against the commit-phase
commitments under `WireBridgeG.v6FriMmcsOf G`. -/
abbrev PcsCommitsAgreeMultiG (G : ByteOracleFn) (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (arities : List Nat) (proof : PcsProof) : Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3, PcsInputCommit.ChalAgreeG G a ch →
    commitChecksMulti (WireBridgeG.v6FriMmcsOf G) params.numQueries
      (logMaxHeight params.logBlowup (claimShape claims)) arities
      proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
      ((pcsResultsMulti params claims arities proof ch).map (·.rows)) = true

/-- Oracle-parametric `WireBridge.PcsCommitsAgreeMultiW`: weight-conditioned counterpart of
`PcsCommitsAgreeMultiG`. -/
abbrev PcsCommitsAgreeMultiWG (G : ByteOracleFn) (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (arities : List Nat) (proof : PcsProof) : Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3, PcsInputCommit.ChalAgreeG G a ch →
    WeightsAgree params claims ch →
    commitChecksMulti (WireBridgeG.v6FriMmcsOf G) params.numQueries
      (logMaxHeight params.logBlowup (claimShape claims)) arities
      proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
      ((pcsResultsMulti params claims arities proof ch).map (·.rows)) = true

/-- Pointwise multi-arity reduced-opening agreement at a single CertiFRI challenge tuple `ch` under
oracle `G` (body of `WireBridge.MirrorRosAgreeMulti` lifted to `Struct.PcsArgs.*G`). -/
abbrev MirrorRosAgreeMultiAtG (G : ByteOracleFn) (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (arities : List Nat) (proof : PcsProof)
    (ch : TensorChallenges GoldilocksExt3) : Prop :=
  ∀ (boS1 boS2 boQ : BatchMultiOpening) (io3 : BatchMultiOpeningList) (p : U64List3),
    a.opening.inputOpenings = .cons boS1 (.cons boS2 (.cons boQ io3)) →
    PrepRows a.prepOpt io3 p →
  ∀ t, t < params.numQueries →
    (queryBuckets (rowsAt boS1.openedValues t) (rowsAt boS2.openedValues t)
      (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t) (Struct.PcsArgs.initBucketsG G a)
      (Struct.PcsArgs.colWeightsG G a) a.stage1 a.stage2 a.qOpened a.prepOpt a.prepIndices
      a.logDegrees a.logBlowup a.pinning).ok ≠ 0 →
    (finalizeBuckets (queryBuckets (rowsAt boS1.openedValues t) (rowsAt boS2.openedValues t)
      (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t) (Struct.PcsArgs.initBucketsG G a)
      (Struct.PcsArgs.colWeightsG G a) a.stage1 a.stage2 a.qOpened a.prepOpt a.prepIndices
      a.logDegrees a.logBlowup a.pinning).buckets
      a.heightInfos (bitsAt (Struct.PcsArgs.indicesG G a) t) a.logGmax a.logBlowup a.zeta
      a.pinning a.z0).ok ≠ 0 →
  ∀ (b0 : RollBucket) (roRest : RollBucketList),
    (finalizeBuckets (queryBuckets (rowsAt boS1.openedValues t) (rowsAt boS2.openedValues t)
      (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t) (Struct.PcsArgs.initBucketsG G a)
      (Struct.PcsArgs.colWeightsG G a) a.stage1 a.stage2 a.qOpened a.prepOpt a.prepIndices
      a.logDegrees a.logBlowup a.pinning).buckets
      a.heightInfos (bitsAt (Struct.PcsArgs.indicesG G a) t) a.logGmax a.logBlowup a.zeta
      a.pinning a.z0).rollBuckets
      = .cons b0 roRest →
    b0.ro = extGlOf ((queryRosMulti params (claimShape claims) arities
      (pcsLevelsMulti params claims arities) ch.schedule (claimPoints claims) (claimValues claims)
      proof t (ch.indices.getD t 0)).getD 0 0) ∧
    RollRel a.logGmax arities roRest
      ((queryRosMulti params (claimShape claims) arities (pcsLevelsMulti params claims arities)
        ch.schedule (claimPoints claims) (claimValues claims) proof t
        (ch.indices.getD t 0)).toList.drop 1) ∧
    (pointRefs params.logBlowup (claimShape claims)).zipIdx.all (fun (q, pointIdx) =>
      !((claimPoints claims).getD pointIdx 0 -
        cosetPoint (F := Goldilocks) (logMaxHeight params.logBlowup (claimShape claims))
          (logMaxHeight params.logBlowup (claimShape claims) - q.logHeight)
          (ch.indices.getD t 0 >>>
            (logMaxHeight params.logBlowup (claimShape claims) - q.logHeight)) == 0)) = true

/-- Oracle-parametric `WireBridge.MirrorRosAgreeMulti`. -/
abbrev MirrorRosAgreeMultiG (G : ByteOracleFn) (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (arities : List Nat) (proof : PcsProof) : Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3, PcsInputCommit.ChalAgreeG G a ch →
    WeightsAgree params claims ch →
    MirrorRosAgreeMultiAtG G a params claims arities proof ch

/-- Oracle-parametric `WireBridge.PcsItemsAgree`: opening-item agreement using
`Struct.PcsArgs.initBucketsG G a` and `Struct.PcsArgs.colWeightsG G a`. -/
abbrev PcsItemsAgreeG (G : ByteOracleFn) (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) : Prop :=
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

/-! ## Section 2: Multi-Arity Query Agreement (`WireBridge.PcsQueriesMulti`) -/

/-- Pointwise multi-arity query agreement at a single CertiFRI challenge tuple `ch` under oracle `G`.
-/
theorem queriesOkMultiG_of_rosAgree (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) {params : FriParams} {claims : PcsClaims}
    {arities : List Nat} {proof : PcsProof} (hF : FriRel a.opening proof)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hnq : params.numQueries = a.numQueries)
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    (hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax)
    {ch : TensorChallenges GoldilocksExt3}
    (hbet : LRel ExtRel (extGlListToList (Struct.PcsArgs.betaResG G a).vals) ch.betas.toList)
    (hidx : LRel (fun bits i => bitsToNum bits = i)
      (bitListListToList (Struct.PcsArgs.indicesG G a)) ch.indices.toList)
    (hval : ValidQueryIndices a.logGmax (Struct.PcsArgs.indicesG G a))
    (hin : inputChecks (WireBridgeG.v6InputMmcsOf G) params (claimShape claims)
      (claims.map (·.commitment)) proof.inputOpenings ch.indices = true)
    (hros : MirrorRosAgreeMultiAtG G a params claims arities proof ch) :
    (pcsResultsMulti params claims arities proof ch).all (·.ok) = true := by
  obtain ⟨-, -, -, -, hgm33, -, -⟩ := EntryBuffers.pcsAcceptsG_spec G hacc
  have hlfh : params.logFinalHeight = a.logBlowup + a.logFinalPolyLen := by
    rw [FriParams.logFinalHeight, hlb, hfp]
  obtain ⟨boS1, boS2, boQ, io3, p, hio, hprep, hloop⟩ := Struct.acceptsG_queryLoop G hacc
  obtain ⟨-, hsibLen⟩ := PcsInputCommit.pcsFriVerifyG_counts G hacc
  have hlenIdx : bitListListLen (Struct.PcsArgs.indicesG G a) = a.numQueries :=
    Struct.bitListListLen_sampleQueryIndicesG G _ _ _
  have hidxLen : ch.indices.toList.length = a.numQueries := by
    rw [← hidx.length_eq]
    exact (len_bitListListToList _).trans hlenIdx
  have hstepsLen : proof.commitPhaseOpenings.size = arities.length := by
    rw [← Array.length_toList, ← hF.2.2.2.1.length_eq, len_commitStepListToList,
      ← len_extractStepArities, har]
  unfold pcsResultsMulti
  rw [Array.all_eq_true]
  intro t ht
  have ht' : t < params.numQueries := by simpa using ht
  rw [Array.getElem_ofFn]
  have hq := queryLoop_nth (extractStepArities a.opening.commitPhaseOpenings)
    (Struct.PcsArgs.initBucketsG G a) a.heightInfos (Struct.PcsArgs.colWeightsG G a) a.stage1
    a.stage2 a.qOpened a.prepIndices a.logDegrees a.zeta a.logBlowup a.logGmax
    (a.logBlowup + a.logFinalPolyLen) a.maxLogArity (Struct.PcsArgs.betaResG G a).vals
    a.opening.finalPoly a.pinning a.z0 a.prepOpt (Struct.PcsArgs.indicesG G a) _ _ _ _ _ hloop t
    (by omega)
  obtain ⟨hqb, hfin, b0, roRest, hrb, hb0h, hvq, hfinal⟩ := verifyOneQuery_spec hq
  have hz := finalizeBuckets_zeroAt _ _ _ _ _ _ _ _ hfin
  rw [hrb] at hz
  obtain ⟨h0, hroll, hdis⟩ := hros boS1 boS2 boQ io3 p hio hprep t ht' hqb hfin b0 roRest hrb
  have hbits : bitsAt (Struct.PcsArgs.indicesG G a) t =
      bitsOfNat a.logGmax (ch.indices.getD t 0) := by
    rw [bitsAt_eq_bitsOfNat (lg := a.logGmax) (Struct.PcsArgs.indicesG G a) ch.indices.toList hidx
      hval t (by omega)]
    congr 1
    rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  have hsib : LRel ExtListRel
      (extGlListListToList (sibsAt (extractStepSibs a.opening.commitPhaseOpenings) t))
      ((List.range arities.length).map fun i => siblingsMulti proof i t) := by
    rw [← hstepsLen, range_map_siblingsMulti]
    exact sibsAt_relMulti t _ _ hF.2.2.2.1 (fun st hst => by rw [hsibLen st hst]; omega)
  have hwid := Ix.Cert.MultiStark.widthsOk_of_inputChecks_prunedMmcs hin ht'
  rw [hbits, ← hlfh] at hvq hfinal
  exact checkQueryTensorMulti_ok_of_mirror hn (by omega) har hb0h h0 hroll
    (fun _ => by rwa [hlb]) hbet hsib hF.2.2.2.2.1 hvq hfinal hwid hdis

/-- **Every query of CertiFRI's multi-arity tensor check from an accepted `pcsFriVerifyG G` run**
(lifts `WireBridge.pcsQueriesAgreeMultiW_of_rosAgree` to arbitrary `G`). -/
theorem pcsQueriesAgreeMultiWG_of_rosAgree (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) {params : FriParams} {claims : PcsClaims}
    {arities : List Nat} {proof : PcsProof} (hF : FriRel a.opening proof)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hnq : params.numQueries = a.numQueries)
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    (hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax)
    (hin : PcsInputCommit.PcsInputAgreeG G a params claims proof)
    (hros : MirrorRosAgreeMultiG G a params claims arities proof) :
    PcsQueriesAgreeMultiWG G a params claims arities proof :=
  fun ch hag hw =>
    queriesOkMultiG_of_rosAgree G hacc hF hlb hfp hnq har hn hag.2.2.1 hag.2.2.2.1 hag.2.2.2.2
      (hin ch hag) (hros ch hag hw)

/-! ## Section 3: Multi-Arity Reduced-Opening Agreement (`WireBridge.RosAgreeMulti`) -/

/-- **`MirrorRosAgreeMultiG` from `PcsItemsAgreeG`** (lifts `WireBridge.mirrorRosAgreeMulti_of_items`
to arbitrary `G`). -/
theorem mirrorRosAgreeMultiG_of_items (G : ByteOracleFn) {a : PcsArgs} {params : FriParams}
    {claims : PcsClaims} {arities : List Nat} {proof : PcsProof}
    (hacc : Struct.PcsArgs.AcceptsG G a) (hpin : a.pinning = 1)
    (hlb : params.logBlowup = a.logBlowup) (hnq : params.numQueries = a.numQueries)
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    (hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax)
    (hsd : ShapeDegrees a.logDegrees (claimShape claims))
    (hlay : pcsLayoutOk a params claims = true)
    (hitems : PcsItemsAgreeG G a params claims proof) :
    MirrorRosAgreeMultiG G a params claims arities proof := by
  intro ch hag hw boS1 boS2 boQ io3 p hio hprep t ht hqb hfin b0 roRest hrb
  obtain ⟨boS1', boS2', boQ', io3', p', hio', hprep', hloop⟩ := Struct.acceptsG_queryLoop G hacc
  obtain ⟨rfl, rfl, rfl, rfl⟩ : boS1 = boS1' ∧ boS2 = boS2' ∧ boQ = boQ' ∧ io3 = io3' := by
    simpa using hio.symm.trans hio'
  obtain rfl := prepRows_unique hprep hprep'
  have hlenIdx : bitListListLen (Struct.PcsArgs.indicesG G a) = a.numQueries :=
    Struct.bitListListLen_sampleQueryIndicesG G _ _ _
  have hq := queryLoop_nth (extractStepArities a.opening.commitPhaseOpenings)
    (Struct.PcsArgs.initBucketsG G a) a.heightInfos (Struct.PcsArgs.colWeightsG G a) a.stage1
    a.stage2 a.qOpened a.prepIndices a.logDegrees a.zeta a.logBlowup a.logGmax
    (a.logBlowup + a.logFinalPolyLen) a.maxLogArity (Struct.PcsArgs.betaResG G a).vals
    a.opening.finalPoly a.pinning a.z0 a.prepOpt (Struct.PcsArgs.indicesG G a) _ _ _ _ _ hloop t
    (by omega)
  obtain ⟨-, -, b0', roRest', hrb', hb0h, hvq, -⟩ := verifyOneQuery_spec hq
  obtain ⟨rfl, rfl⟩ : b0 = b0' ∧ roRest = roRest' := by simpa using hrb.symm.trans hrb'
  obtain ⟨hsum, hpos, hrbhits⟩ := verifyQueryMulti_buckets_hit _ _ _ _ _ _ _ _ _ hvq
  rw [har] at hsum hpos hrbhits
  simp only [pcsLayoutOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    beq_iff_eq] at hlay
  obtain ⟨⟨⟨-, -⟩, hW⟩, hO⟩ := hlay
  obtain ⟨-, -, -, -, hgm33, -, -⟩ := EntryBuffers.pcsAcceptsG_spec G hacc
  set Wl := (extGlListToList (Struct.PcsArgs.openWeightsG G a)).map toF3 with hWldef
  set cw := (extGlListToList (Struct.PcsArgs.colWeightsG G a)).map toF3 with hcwdef
  have hWl : Wl = ch.schedule.openWeights.toList.map GoldilocksExt3.toModel := by
    rw [hWldef, Struct.PcsArgs.openWeightsG,
      tensorWeights_model _ ch.schedule.openChallenges.toList _ (map_toF3_of_lrel hag.2.1),
      hw.2, hO]
    rfl
  have hcw : cw = ch.schedule.colWeights.toList.map GoldilocksExt3.toModel := by
    rw [hcwdef, Struct.PcsArgs.colWeightsG,
      tensorWeights_model _ ch.schedule.colChallenges.toList _ (map_toF3_of_lrel hag.1),
      hw.1, hW]
    rfl
  have hsorted := collectHeightsDesc_sorted a.logDegrees .nil a.logBlowup List.Pairwise.nil
  have hinit : BucketsOk Wl [] (Struct.PcsArgs.initBucketsG G a) :=
    bucketsOk_buildInitBuckets (Struct.PcsArgs.openWeightsG G a) a.heights
      (hsorted.imp fun h => Nat.ne_of_gt h)
  obtain ⟨hB, hheights⟩ := queryBuckets_spec Wl hqb hinit
  generalize hQB : queryBuckets (rowsAt boS1.openedValues t) (rowsAt boS2.openedValues t)
    (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t) (Struct.PcsArgs.initBucketsG G a)
    (Struct.PcsArgs.colWeightsG G a) a.stage1 a.stage2 a.qOpened a.prepOpt a.prepIndices
    a.logDegrees a.logBlowup a.pinning = qb
    at hqb hfin hrb hB hheights
  rw [show a.heightInfos = buildHeightInfos a.heights a.logBlowup a.zeta from rfl] at hfin hrb
  rw [show bucketHeights (Struct.PcsArgs.initBucketsG G a) = natListToList a.heights from
    bucketHeights_buildInitBuckets _ _] at hheights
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
  have hbh := lrel_finRel_heights hfr
  rw [rollBucketListToList, List.map_cons] at hbh
  have hhits : ∀ h ∈ bucketHeights qb.buckets, ∃ r ≤ arities.length,
      h + cumLogArity arities r = logMaxHeight params.logBlowup (claimShape claims) := by
    intro h hh
    rw [hn]
    unfold bucketHeights at hh
    rw [← hbh, List.mem_cons] at hh
    rcases hh with rfl | hm
    · exact ⟨0, Nat.zero_le _, by simp [hb0h]⟩
    · obtain ⟨rb, hrbm, rfl⟩ := List.mem_map.mp hm
      obtain ⟨k, hk, hkeq⟩ := hrbhits rb hrbm
      have hcle : cumLogArity arities (k + 1) ≤ a.logGmax :=
        le_trans (cumLogArity_le_sum arities (k + 1)) hsum
      exact ⟨k + 1, hk, by omega⟩
  have htop : logMaxHeight params.logBlowup (claimShape claims) ∈ bucketHeights qb.buckets := by
    rw [hn]
    unfold bucketHeights
    rw [← hbh, List.mem_cons]
    exact Or.inl hb0h.symm
  have hag' := hitems boS1 boS2 boQ io3 p hio hprep t ht (by rw [hQB]; exact hqb) cw
  rw [← hn, ← hlb] at hfr
  have hsorted' : (bucketHeights qb.buckets).Pairwise (· > ·) := by
    rw [hheights]; exact hsorted
  obtain ⟨h1, h2, h3⟩ := rosAgreeMulti_core (sched := ch.schedule) (idx := ch.indices.getD t 0)
    hWl hcw hB hsorted' (by rw [hn]; exact hsum) (fun x hx => (hpos x hx).1) hhits htop hfr hag'
  exact ⟨h1, by rwa [← hn], h3⟩

/-- **`PcsItemsAgreeG` at CertiFRI's pinned opening claims**, independent of the folding schedule
and `logFinalPolyLen` (lifts `WireBridge.pcsItemsAgree_of_pinnedWith` to arbitrary `G`). -/
theorem pcsItemsAgreeG_of_pinnedWith (G : ByteOracleFn) {a : PcsArgs} {params : FriParams}
    {sys : System Goldilocks Digest} {P : Wire.ShardProof} {ζ z0 : GoldilocksExt3}
    {pins : Array (Array GoldilocksExt3)}
    (hpin : a.pinning = 1) (hlb : params.logBlowup = a.logBlowup)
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
    (widthsUniform_openingClaimsPinnedWith sys P hsh hfixed ζ z0 pins hpins) hcl h1 r1 h2 r2 h3 r3
    ?_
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
    | cons O4 _ =>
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

/-- **`MirrorRosAgreeMultiG` at CertiFRI's pinned opening claims**, parameterized by `qlog`
(lifts `WireBridge.mirrorRosAgreeMulti_of_pinnedWith` to arbitrary `G`). -/
theorem mirrorRosAgreeMultiG_of_pinnedWith (G : ByteOracleFn) {a : PcsArgs} {params : FriParams}
    {sys : System Goldilocks Digest} {P : Wire.ShardProof} {ζ z0 : GoldilocksExt3}
    {pins : Array (Array GoldilocksExt3)} {arities : List Nat}
    (hacc : Struct.PcsArgs.AcceptsG G a) (hpin : a.pinning = 1)
    (hlb : params.logBlowup = a.logBlowup) (hnq : params.numQueries = a.numQueries)
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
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
    MirrorRosAgreeMultiG G a params (openingClaimsPinned sys P ζ z0 pins) arities
      P.openingProof := by
  obtain ⟨-, -, -, -, hgm33, -, -⟩ := EntryBuffers.pcsAcceptsG_spec G hacc
  exact mirrorRosAgreeMultiG_of_items G hacc hpin hlb hnq har hn hsd hlay
    (pcsItemsAgreeG_of_pinnedWith G hpin hlb (by omega) hsd hz hz0 hsh hfixed hpins hLD hS2 hQ hF
      hS1 hFix)

/-- `mirrorRosAgreeMultiG_of_pinnedWith` with the shipped shape check `Stark.quotientLog`. -/
theorem mirrorRosAgreeMultiG_of_pinned (G : ByteOracleFn) {a : PcsArgs} {params : FriParams}
    {sys : System Goldilocks Digest} {P : Wire.ShardProof} {ζ z0 : GoldilocksExt3}
    {pins : Array (Array GoldilocksExt3)} {arities : List Nat}
    (hacc : Struct.PcsArgs.AcceptsG G a) (hpin : a.pinning = 1)
    (hlb : params.logBlowup = a.logBlowup) (hnq : params.numQueries = a.numQueries)
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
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
    MirrorRosAgreeMultiG G a params (openingClaimsPinned sys P ζ z0 pins) arities
      P.openingProof :=
  mirrorRosAgreeMultiG_of_pinnedWith (qlog := Stark.quotientLog) G hacc hpin hlb hnq har hn hsd
    hlay hz hz0 hsh hfixed hpins hLD hS2 hQ hF hS1 hFix

/-- **Every multi-arity query of CertiFRI's tensor check at the pinned claims, under oracle `G`**
(lifts `WireBridge.pcsQueriesAgreeMultiW_of_pinned` to arbitrary `G`). -/
theorem pcsQueriesAgreeMultiWG_of_pinned (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) {params : FriParams} {sys : System Goldilocks Digest}
    {P : Wire.ShardProof} {ζ z0 : GoldilocksExt3} {pins : Array (Array GoldilocksExt3)}
    {arities : List Nat} (hF : FriRel a.opening P.openingProof)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hnq : params.numQueries = a.numQueries)
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    (hn : logMaxHeight params.logBlowup (claimShape (openingClaimsPinned sys P ζ z0 pins)) =
      a.logGmax)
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
    PcsQueriesAgreeMultiWG G a params (openingClaimsPinned sys P ζ z0 pins) arities
      P.openingProof :=
  pcsQueriesAgreeMultiWG_of_rosAgree G hacc hF hlb hfp hnq har hn hin
    (mirrorRosAgreeMultiG_of_pinnedWith G hacc hpin hlb hnq har hn hsd hlay hz hz0 hsh hfixed hpins
      hLD hS2 hQ hF hS1 hFix)

/-! ## Section 4: Multi-Arity Commit-Phase Openings (`WireBridge.PcsCommitsMulti`) -/

/-- **One commit-phase opening of width `w` under arbitrary `G`** (lifts
`WireBridge.commitRound_prunedMmcs_width` to `mmcsVerifyMultiG G` and
`WireBridgeG.v6FriMmcsOf G`). -/
theorem commitRound_prunedMmcs_widthG (G : ByteOracleFn) {cap : DigestBytesList} {rr : U64List3}
    {lh w : Nat} {Ind : BitListList} {mproof : DigestBytesList} {root : Digest} {chIdx : Array Nat}
    {nq k : Nat} {rows : Array (Array (Array GoldilocksExt3))} {pp : PrunedPaths Digest}
    (hwB : 24 * w ≤ 1024 * 2 ^ 64)
    (hcap : CapRel cap root)
    (hI : LRel (fun bits i => bitsToNum bits = i >>> k) (bitListListToList Ind) chIdx.toList)
    (hnq : chIdx.size = nq)
    (hrows : LRel RowsRel (u64List3ToList rr)
      (rows.map fun r => (flatRows r.toList).toArray).toList)
    (hwid : ∀ r ∈ rows.toList, Merkle.widthsMatch [⟨w, lh⟩] r.toList = true)
    (hvIdx : ValidQueryIndices lh Ind) (hpp : PathsRel mproof pp)
    (hok : mmcsVerifyMultiG G cap rr (.cons lh .nil) Ind mproof lh = 1) :
    (WireBridgeG.v6FriMmcsOf G).verifyMultiBatch root #[⟨w, lh⟩]
      (Array.ofFn (n := nq) fun t => chIdx.getD t.val 0 >>> k) rows pp = true := by
  show (prunedMmcs (ByteOracle.ext3HasherOf .v6Batch G)).verifyMultiBatch root #[⟨w, lh⟩] _ rows pp
    = true
  rw [PcsInputCommit.prunedMmcs_ext3Of]
  have hfd : (flatDims (#[⟨w, lh⟩] : Array Dimensions).toList).toArray = #[⟨3 * w, lh⟩] := by
    simp [flatDims]
  rw [hfd]
  have hwid' : ∀ r ∈ (rows.map fun r => (flatRows r.toList).toArray).toList,
      Merkle.widthsMatch (#[⟨3 * w, lh⟩] : Array Dimensions).toList r.toList = true ∧
        8 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64 := by
    intro r hr
    simp only [Array.toList_map, List.mem_map] at hr
    obtain ⟨r0, hr0, rfl⟩ := hr
    have hw := hwid r0 hr0
    have hwf := (widthsMatch_flat [⟨w, lh⟩] r0.toList).trans hw
    simp only [flatDims, List.map_cons, List.map_nil] at hwf
    refine ⟨by simpa using hwf, ?_⟩
    rcases hrl : flatRows r0.toList with _ | ⟨row, _ | ⟨_, _⟩⟩ <;> rw [hrl] at hwf
    · simp [Merkle.widthsMatch] at hwf
    · simp [Merkle.widthsMatch] at hwf ⊢; omega
    · simp [Merkle.widthsMatch] at hwf
  exact PcsInputCommit.batch_prunedMmcsG G hcap (by simp [HeightsRel, natListToList]) (by simp)
    (by simp [Merkle.maxLogHeight]) hI hnq hrows (fun r hr => (hwid' r hr).1)
    (fun r hr => (hwid' r hr).2) hvIdx hpp hok

/-- **One multi-arity commit-phase opening of width `2 ^ a` for `a ≤ 3` under arbitrary `G`**
(lifts `WireBridge.commitRound_prunedMmcs_multi`). -/
theorem commitRound_prunedMmcs_multiG (G : ByteOracleFn) {cap : DigestBytesList} {rr : U64List3}
    {lh a : Nat} {Ind : BitListList} {mproof : DigestBytesList} {root : Digest} {chIdx : Array Nat}
    {nq k : Nat} {rows : Array (Array (Array GoldilocksExt3))} {pp : PrunedPaths Digest}
    (ha : a ≤ 3)
    (hcap : CapRel cap root)
    (hI : LRel (fun bits i => bitsToNum bits = i >>> k) (bitListListToList Ind) chIdx.toList)
    (hnq : chIdx.size = nq)
    (hrows : LRel RowsRel (u64List3ToList rr)
      (rows.map fun r => (flatRows r.toList).toArray).toList)
    (hwid : ∀ r ∈ rows.toList, Merkle.widthsMatch [⟨2 ^ a, lh⟩] r.toList = true)
    (hvIdx : ValidQueryIndices lh Ind) (hpp : PathsRel mproof pp)
    (hok : mmcsVerifyMultiG G cap rr (.cons lh .nil) Ind mproof lh = 1) :
    (WireBridgeG.v6FriMmcsOf G).verifyMultiBatch root #[⟨2 ^ a, lh⟩]
      (Array.ofFn (n := nq) fun t => chIdx.getD t.val 0 >>> k) rows pp = true :=
  commitRound_prunedMmcs_widthG G (by match a, ha with | 0, _ | 1, _ | 2, _ | 3, _ => decide)
    hcap hI hnq hrows hwid hvIdx hpp hok

/-- **The rounds of an accepted `verifyCommitMultiG G`**, from round `i` of `arities`
(lifts `WireBridge.verifyCommitMulti_rounds_multi` to arbitrary `G`). -/
theorem verifyCommitMultiG_rounds_multi (G : ByteOracleFn) {proof : PcsProof} {n nq mla : Nat}
    {arities : List Nat} {chIdx : Array Nat} (hn : n ≤ 32) (hnq : chIdx.size = nq)
    {rowsC : Array (List (Array GoldilocksExt3))} (hrc : rowsC.size = nq)
    (hwid : ∀ t, t < nq → ∀ j, j < arities.length →
      ((rowsC.getD t []).getD j #[]).size = 2 ^ arities.getD j 1) :
    ∀ (steps : CommitPhaseMultiStepList) (comms : MerkleCapList) (allRows : U64List3)
      (indices : BitListList) (i : Nat),
      LRel StepRel (commitStepListToList steps) (proof.commitPhaseOpenings.toList.drop i) →
      LRel CapRel (merkleCapListToList comms) (proof.commitPhaseCommits.toList.drop i) →
      natListToList (extractStepArities steps) = arities.drop i →
      LRel (fun bits idx => bitsToNum bits = idx >>> cumLogArity arities i)
        (bitListListToList indices) chIdx.toList →
      ValidQueryIndices (n - cumLogArity arities i) indices →
      LRel (RowsFromMulti i) (u64List3ToList allRows) rowsC.toList →
      verifyCommitMultiG G steps comms allRows indices (n - cumLogArity arities i) mla = 1 →
      ∀ k, k < commitStepListLen steps →
        ∃ root opening, proof.commitPhaseCommits[i + k]? = some root ∧
          proof.commitPhaseOpenings[i + k]? = some opening ∧
          (WireBridgeG.v6FriMmcsOf G).verifyMultiBatch root
            #[⟨2 ^ arities.getD (i + k) 1, n - cumLogArity arities (i + k + 1)⟩]
            (Array.ofFn (n := nq) fun t =>
              chIdx.getD t.val 0 >>> cumLogArity arities (i + k + 1))
            (Array.ofFn (n := nq) fun t => #[(rowsC.getD t.val []).getD (i + k) #[]])
            opening.openingProof = true
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, hk => by simp [commitStepListLen] at hk
  | .cons _ _, .nil, _, _, _, _, _, _, _, _, _, h, _, _ => by simp [verifyCommitMultiG] at h
  | .cons st srest, .cons c crest, allRows, indices, i, hst, hcap, har, hidx, hval, hrows, h,
      k, hk => by
    generalize hdo : proof.commitPhaseOpenings.toList.drop i = dos at hst
    generalize hdc : proof.commitPhaseCommits.toList.drop i = dcs at hcap
    cases dos with
    | nil => exact hst.elim
    | cons o os =>
    cases dcs with
    | nil => exact hcap.elim
    | cons root roots =>
    obtain ⟨hso, hst⟩ := hst
    obtain ⟨hcr, hcap⟩ := hcap
    have hdropA : arities.drop i = st.logArity :: natListToList (extractStepArities srest) :=
      har.symm
    have hi : i < arities.length := by
      by_contra hge
      rw [List.drop_eq_nil_of_le (by omega)] at hdropA
      cases hdropA
    have haGet : arities[i] = st.logArity := by
      rw [List.drop_eq_getElem_cons hi, List.cons.injEq] at hdropA
      exact hdropA.1
    have haGetD : arities.getD i 1 = st.logArity := by
      rw [List.getD_eq_getElem _ _ hi, haGet]
    have har' : natListToList (extractStepArities srest) = arities.drop (i + 1) :=
      (drop_succ_of arities i st.logArity _ hdropA).symm
    have hC : cumLogArity arities (i + 1) = cumLogArity arities i + st.logArity := by
      rw [cumLogArity_succ arities hi, haGet]
    have hnxt : n - cumLogArity arities i - st.logArity = n - cumLogArity arities (i + 1) := by
      rw [hC]; omega
    simp only [verifyCommitMultiG] at h
    by_cases h1 : (st.logArity == 0 || decide (st.logArity > mla) ||
        decide (n - cumLogArity arities i < st.logArity)) = true
    · rw [ite_eq_left h1] at h; cases h
    rw [ite_eq_right h1] at h
    have haLe : st.logArity ≤ 32 := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h1
      omega
    by_cases h2 : (extGlListListLen st.siblingValues != bitListListLen indices) = true
    · rw [ite_eq_left h2] at h; cases h
    rw [ite_eq_right h2] at h
    by_cases h3 : ((peelRoundRows allRows).ok == 0) = true
    · rw [ite_eq_left h3] at h; cases h
    rw [ite_eq_right h3] at h
    by_cases h4 : (mmcsVerifyMultiG G c (peelRoundRows allRows).roundRows
        (.cons (n - cumLogArity arities i - st.logArity) .nil)
        (dropIndexBits indices st.logArity) st.openingProof
        (n - cumLogArity arities i - st.logArity) == 0) = true
    · rw [ite_eq_left h4] at h; cases h
    rw [ite_eq_right h4] at h
    have hpeel : (peelRoundRows allRows).ok ≠ 0 := by simpa using h3
    obtain ⟨hround, hrem⟩ := peelRoundRows_rel_multi i allRows rowsC.toList hrows hpeel
    have hmm : mmcsVerifyMultiG G c (peelRoundRows allRows).roundRows
        (.cons (n - cumLogArity arities (i + 1)) .nil)
        (dropIndexBits indices st.logArity) st.openingProof
        (n - cumLogArity arities (i + 1)) = 1 := by
      rw [← hnxt]
      exact (Struct.mmcsVerifyMultiG_zero_or_one G c (peelRoundRows allRows).roundRows
        (.cons (n - cumLogArity arities i - st.logArity) .nil)
        (dropIndexBits indices st.logArity) st.openingProof
        (n - cumLogArity arities i - st.logArity)).resolve_left (by simpa using h4)
    have hidx' : LRel (fun bits idx => bitsToNum bits = idx >>> cumLogArity arities (i + 1))
        (bitListListToList (dropIndexBits indices st.logArity)) chIdx.toList := by
      rw [hC]
      exact lrel_dropIndexBits_shift st.logArity (cumLogArity arities i) indices chIdx.toList
        hval hidx
    have hval' : ValidQueryIndices (n - cumLogArity arities (i + 1))
        (dropIndexBits indices st.logArity) := by
      rw [← hnxt]
      exact dropIndexBits_valid st.logArity indices hval
    cases k with
    | zero =>
      refine ⟨root, o, array_getElem?_of_drop _ i root roots hdc,
        array_getElem?_of_drop _ i o os hdo, ?_⟩
      simp only [Nat.add_zero]
      have hwB : 24 * 2 ^ arities.getD i 1 ≤ 1024 * 2 ^ 64 := by
        rw [haGetD]
        have hpow : 2 ^ st.logArity ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) haLe
        omega
      exact commitRound_prunedMmcs_widthG G hwB hcr hidx' hnq
        (lrel_rowsRel_round_multi hrc hround)
        (widths_round_multi fun t ht => hwid t ht i hi) hval' hso.2.2 hmm
    | succ k =>
      have hdo' : proof.commitPhaseOpenings.toList.drop (i + 1) = os := drop_succ_of _ i o os hdo
      have hdc' : proof.commitPhaseCommits.toList.drop (i + 1) = roots :=
        drop_succ_of _ i root roots hdc
      have ih := verifyCommitMultiG_rounds_multi G hn hnq hrc hwid srest crest
        (peelRoundRows allRows).remRows (dropIndexBits indices st.logArity) (i + 1)
        (by rw [hdo']; exact hst) (by rw [hdc']; exact hcap) har' hidx' hval' hrem
        (by rw [← hnxt]; exact h) k (by simp [commitStepListLen] at hk; omega)
      rw [show i + (k + 1) = i + 1 + k by omega]
      exact ih

/-- **`commitChecksMulti (WireBridgeG.v6FriMmcsOf G)` from an accepted `verifyCommitMultiG G`**
(lifts `WireBridge.commitChecksMulti_of_verifyCommitMulti`). -/
theorem commitChecksMultiG_of_verifyCommitMultiG (G : ByteOracleFn) {proof : PcsProof}
    {n nq mla : Nat} {arities : List Nat} {chIdx : Array Nat}
    {rowsC : Array (List (Array GoldilocksExt3))} {steps : CommitPhaseMultiStepList}
    {comms : MerkleCapList} {allRows : U64List3} {indices : BitListList}
    (hn : n ≤ 32) (hnq : chIdx.size = nq) (hrc : rowsC.size = nq)
    (hst : LRel StepRel (commitStepListToList steps) proof.commitPhaseOpenings.toList)
    (hcap : LRel CapRel (merkleCapListToList comms) proof.commitPhaseCommits.toList)
    (har : natListToList (extractStepArities steps) = arities)
    (hidx : LRel (fun bits idx => bitsToNum bits = idx) (bitListListToList indices) chIdx.toList)
    (hval : ValidQueryIndices n indices)
    (hrows : LRel (RowsFromMulti 0) (u64List3ToList allRows) rowsC.toList)
    (hwid : ∀ t, t < nq → ∀ i, i < arities.length →
      ((rowsC.getD t []).getD i #[]).size = 2 ^ arities.getD i 1)
    (hok : verifyCommitMultiG G steps comms allRows indices n mla = 1) :
    commitChecksMulti (WireBridgeG.v6FriMmcsOf G) nq n arities proof.commitPhaseCommits
      proof.commitPhaseOpenings chIdx rowsC = true := by
  have hlen : commitStepListLen steps = arities.length := by
    rw [← len_extractStepArities, har]
  have hrounds := verifyCommitMultiG_rounds_multi G (proof := proof) (n := n) (nq := nq)
    (mla := mla) (arities := arities) hn hnq hrc hwid steps comms allRows indices 0
    (by rw [List.drop_zero]; exact hst) (by rw [List.drop_zero]; exact hcap)
    (by rw [List.drop_zero]; exact har) (by simpa using hidx) (by simpa using hval) hrows
    (by simpa using hok)
  unfold commitChecksMulti
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range, ← hlen] at hi
  obtain ⟨root, op, h1, h2, h3⟩ := hrounds i hi
  rw [Nat.zero_add] at h1 h2 h3
  split
  · rename_i r o hr ho
    obtain rfl : r = root := Option.some.inj (hr.symm.trans h1)
    obtain rfl : o = op := Option.some.inj (ho.symm.trans h2)
    exact h3
  · rename_i hne
    exact (hne root op h1 h2).elim

/-- **Multi-arity `commitChecksMulti` from an accepted `pcsFriVerifyG G` run** (lifts
`WireBridge.commitChecksMulti_of_pcsArgs` to arbitrary `G`). -/
theorem commitChecksMultiG_of_pcsArgs (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) {params : FriParams} {shape : ClaimShape}
    {arities : List Nat} {levels : Nat → List OpeningRef} {points values : Array GoldilocksExt3}
    {proof : PcsProof} (hF : FriRel a.opening proof)
    (hn : logMaxHeight params.logBlowup shape = a.logGmax)
    (hnq : params.numQueries = a.numQueries)
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    {ch : TensorChallenges GoldilocksExt3}
    (hbet : LRel ExtRel (extGlListToList (Struct.PcsArgs.betaResG G a).vals) ch.betas.toList)
    (hidx : LRel (fun bits i => bitsToNum bits = i)
      (bitListListToList (Struct.PcsArgs.indicesG G a)) ch.indices.toList)
    (hval : ValidQueryIndices a.logGmax (Struct.PcsArgs.indicesG G a))
    (hros : ∀ (boS1 boS2 boQ : BatchMultiOpening) (io3 : BatchMultiOpeningList) (p : U64List3),
      a.opening.inputOpenings = .cons boS1 (.cons boS2 (.cons boQ io3)) →
      PrepRows a.prepOpt io3 p →
      ∀ t, t < params.numQueries →
        (queryBuckets (rowsAt boS1.openedValues t) (rowsAt boS2.openedValues t)
          (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t) (Struct.PcsArgs.initBucketsG G a)
          (Struct.PcsArgs.colWeightsG G a) a.stage1 a.stage2 a.qOpened a.prepOpt a.prepIndices
          a.logDegrees a.logBlowup a.pinning).ok ≠ 0 →
        (finalizeBuckets (queryBuckets (rowsAt boS1.openedValues t) (rowsAt boS2.openedValues t)
          (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t) (Struct.PcsArgs.initBucketsG G a)
          (Struct.PcsArgs.colWeightsG G a) a.stage1 a.stage2 a.qOpened a.prepOpt a.prepIndices
          a.logDegrees a.logBlowup a.pinning).buckets
          a.heightInfos (bitsAt (Struct.PcsArgs.indicesG G a) t) a.logGmax a.logBlowup a.zeta
          a.pinning a.z0).ok ≠ 0 →
        ∀ (b0 : RollBucket) (roRest : RollBucketList),
          (finalizeBuckets (queryBuckets (rowsAt boS1.openedValues t) (rowsAt boS2.openedValues t)
            (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t) (Struct.PcsArgs.initBucketsG G a)
            (Struct.PcsArgs.colWeightsG G a) a.stage1 a.stage2 a.qOpened a.prepOpt a.prepIndices
            a.logDegrees a.logBlowup a.pinning).buckets
            a.heightInfos (bitsAt (Struct.PcsArgs.indicesG G a) t) a.logGmax a.logBlowup a.zeta
            a.pinning a.z0).rollBuckets = .cons b0 roRest →
          b0.ro = extGlOf ((reducedOpeningsTensorMulti (F := Goldilocks)
            (logMaxHeight params.logBlowup shape) arities levels ch.schedule points values
            (queryRows proof t) (ch.indices.getD t 0)).getD 0 0) ∧
          RollRel a.logGmax arities roRest
            ((reducedOpeningsTensorMulti (F := Goldilocks)
              (logMaxHeight params.logBlowup shape) arities levels ch.schedule points values
              (queryRows proof t) (ch.indices.getD t 0)).toList.drop 1)) :
    commitChecksMulti (WireBridgeG.v6FriMmcsOf G) params.numQueries
      (logMaxHeight params.logBlowup shape) arities
      proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
      ((Array.ofFn (n := params.numQueries) fun t =>
          checkQueryTensorMulti (F := Goldilocks) params shape arities levels points values proof
            ch t.val (ch.indices.getD t.val 0)).map (·.rows)) = true := by
  obtain ⟨-, -, -, -, hgm33, -, -⟩ := EntryBuffers.pcsAcceptsG_spec G hacc
  have hn32 : a.logGmax ≤ 32 := by omega
  obtain ⟨boS1, boS2, boQ, io3, p, hio, hprep, hloop, hcomm⟩ :=
    PcsInputCommit.acceptsG_queryLoop_commit G hacc
  obtain ⟨-, hsibLen⟩ := PcsInputCommit.pcsFriVerifyG_counts G hacc
  have hlenIdx : bitListListLen (Struct.PcsArgs.indicesG G a) = a.numQueries :=
    Struct.bitListListLen_sampleQueryIndicesG G _ _ _
  have hidxLen : ch.indices.toList.length = a.numQueries := by
    rw [← hidx.length_eq]
    exact (len_bitListListToList _).trans hlenIdx
  have hstepsLen : proof.commitPhaseOpenings.size = arities.length := by
    rw [← Array.length_toList, ← hF.2.2.2.1.length_eq, len_commitStepListToList,
      ← len_extractStepArities, har]
  obtain ⟨hlenRows, hnth⟩ := queryLoop_rows (extractStepArities a.opening.commitPhaseOpenings)
    (Struct.PcsArgs.initBucketsG G a) a.heightInfos (Struct.PcsArgs.colWeightsG G a) a.stage1
    a.stage2 a.qOpened a.prepIndices a.logDegrees a.zeta a.logBlowup a.logGmax
    (a.logBlowup + a.logFinalPolyLen) a.maxLogArity (Struct.PcsArgs.betaResG G a).vals
    a.opening.finalPoly a.pinning a.z0 a.prepOpt (Struct.PcsArgs.indicesG G a) _ _ _ _ _ hloop
  set results := Array.ofFn (n := params.numQueries) fun t =>
    checkQueryTensorMulti (F := Goldilocks) params shape arities levels points values proof ch
      t.val (ch.indices.getD t.val 0)
  have hrowsRel : LRel (RowsFromMulti 0)
      (u64List3ToList (Struct.PcsArgs.queryLoopOnG G a boS1.openedValues boS2.openedValues
        boQ.openedValues p).allRows) (results.map (·.rows)).toList := by
    unfold Struct.PcsArgs.queryLoopOnG
    apply lrel_of_rowsAt
    · rw [hlenRows]
      simp [results, hlenIdx, hnq]
    · intro t ht
      have ht' : t < params.numQueries := by simpa [results] using ht
      have hgt : (results.map (·.rows)).toList[t] =
          (checkQueryTensorMulti (F := Goldilocks) params shape arities levels points values proof
            ch t (ch.indices.getD t 0)).rows := by
        simp only [Array.getElem_toList, Array.getElem_map, results, Array.getElem_ofFn]
      unfold RowsFromMulti
      rw [hgt, List.drop_zero, hnth t (by omega)]
      have hq := queryLoop_nth (extractStepArities a.opening.commitPhaseOpenings)
        (Struct.PcsArgs.initBucketsG G a) a.heightInfos (Struct.PcsArgs.colWeightsG G a) a.stage1
        a.stage2 a.qOpened a.prepIndices a.logDegrees a.zeta a.logBlowup a.logGmax
        (a.logBlowup + a.logFinalPolyLen) a.maxLogArity (Struct.PcsArgs.betaResG G a).vals
        a.opening.finalPoly a.pinning a.z0 a.prepOpt (Struct.PcsArgs.indicesG G a) _ _ _ _ _ hloop
        t (by omega)
      obtain ⟨hqb, hfin, b0, roRest, hrb, -, hvq, -⟩ := verifyOneQuery_spec hq
      obtain ⟨h0, hroll⟩ := hros boS1 boS2 boQ io3 p hio hprep t ht' hqb hfin b0 roRest hrb
      have hbits : bitsAt (Struct.PcsArgs.indicesG G a) t =
          bitsOfNat a.logGmax (ch.indices.getD t 0) := by
        rw [bitsAt_eq_bitsOfNat (lg := a.logGmax) (Struct.PcsArgs.indicesG G a) ch.indices.toList
          hidx hval t (by omega)]
        congr 1
        rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
      have hsib : LRel ExtListRel
          (extGlListListToList (sibsAt (extractStepSibs a.opening.commitPhaseOpenings) t))
          ((List.range arities.length).map fun i => siblingsMulti proof i t) := by
        rw [← hstepsLen, range_map_siblingsMulti]
        exact sibsAt_relMulti t _ _ hF.2.2.2.1
          (fun st hst => by rw [hsibLen st hst]; omega)
      rw [verifyOneQuery_rows hq hrb]
      rw [hbits] at hvq ⊢
      rw [hn] at h0 hroll
      exact queryRowsMulti_of_mirror hn hn32 har h0 hroll hbet hsib hvq
  have hwid : ∀ t, t < params.numQueries → ∀ i, i < arities.length →
      (((results.map (·.rows)).getD t []).getD i #[]).size = 2 ^ arities.getD i 1 := by
    intro t ht i hi
    have hgt : (results.map (·.rows)).getD t [] =
        (checkQueryTensorMulti (F := Goldilocks) params shape arities levels points values proof
          ch t (ch.indices.getD t 0)).rows := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [results, ht]),
        Option.getD_some]
      simp [results]
    rw [hgt]
    exact checkQueryTensorMulti_rows_size params shape arities levels points values proof ch t
      (ch.indices.getD t 0) i hi
  exact commitChecksMultiG_of_verifyCommitMultiG G (by omega)
    (by rw [← Array.length_toList, hidxLen, hnq]) (by simp [results]) hF.2.2.2.1 hF.1 har hidx
    (hn.symm ▸ hval) hrowsRel hwid (hn.symm ▸ hcomm)

/-- **Multi-arity `commitChecksMulti` at `PcsClaims` and `PcsInputCommit.ChalAgreeG`** (lifts
`WireBridge.commitChecksMulti_of_claims` to arbitrary `G`). -/
theorem commitChecksMultiG_of_claims (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) {params : FriParams} {claims : PcsClaims}
    {arities : List Nat} {levels : Nat → List OpeningRef} {proof : PcsProof}
    (hF : FriRel a.opening proof)
    (hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax)
    (hnq : params.numQueries = a.numQueries)
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    {ch : TensorChallenges GoldilocksExt3} (hag : PcsInputCommit.ChalAgreeG G a ch)
    (hros : ∀ (boS1 boS2 boQ : BatchMultiOpening) (io3 : BatchMultiOpeningList) (p : U64List3),
      a.opening.inputOpenings = .cons boS1 (.cons boS2 (.cons boQ io3)) →
      PrepRows a.prepOpt io3 p →
      ∀ t, t < params.numQueries →
        (queryBuckets (rowsAt boS1.openedValues t) (rowsAt boS2.openedValues t)
          (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t) (Struct.PcsArgs.initBucketsG G a)
          (Struct.PcsArgs.colWeightsG G a) a.stage1 a.stage2 a.qOpened a.prepOpt a.prepIndices
          a.logDegrees a.logBlowup a.pinning).ok ≠ 0 →
        (finalizeBuckets (queryBuckets (rowsAt boS1.openedValues t) (rowsAt boS2.openedValues t)
          (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t) (Struct.PcsArgs.initBucketsG G a)
          (Struct.PcsArgs.colWeightsG G a) a.stage1 a.stage2 a.qOpened a.prepOpt a.prepIndices
          a.logDegrees a.logBlowup a.pinning).buckets
          a.heightInfos (bitsAt (Struct.PcsArgs.indicesG G a) t) a.logGmax a.logBlowup a.zeta
          a.pinning a.z0).ok ≠ 0 →
        ∀ (b0 : RollBucket) (roRest : RollBucketList),
          (finalizeBuckets (queryBuckets (rowsAt boS1.openedValues t) (rowsAt boS2.openedValues t)
            (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t) (Struct.PcsArgs.initBucketsG G a)
            (Struct.PcsArgs.colWeightsG G a) a.stage1 a.stage2 a.qOpened a.prepOpt a.prepIndices
            a.logDegrees a.logBlowup a.pinning).buckets
            a.heightInfos (bitsAt (Struct.PcsArgs.indicesG G a) t) a.logGmax a.logBlowup a.zeta
            a.pinning a.z0).rollBuckets = .cons b0 roRest →
          b0.ro = extGlOf ((reducedOpeningsTensorMulti (F := Goldilocks)
            (logMaxHeight params.logBlowup (claimShape claims)) arities levels ch.schedule
            (claimPoints claims) (claimValues claims) (queryRows proof t)
            (ch.indices.getD t 0)).getD 0 0) ∧
          RollRel a.logGmax arities roRest
            ((reducedOpeningsTensorMulti (F := Goldilocks)
              (logMaxHeight params.logBlowup (claimShape claims)) arities levels ch.schedule
              (claimPoints claims) (claimValues claims) (queryRows proof t)
              (ch.indices.getD t 0)).toList.drop 1)) :
    commitChecksMulti (WireBridgeG.v6FriMmcsOf G) params.numQueries
      (logMaxHeight params.logBlowup (claimShape claims)) arities
      proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
      ((Array.ofFn (n := params.numQueries) fun t =>
          checkQueryTensorMulti (F := Goldilocks) params (claimShape claims) arities levels
            (claimPoints claims) (claimValues claims) proof ch t.val
            (ch.indices.getD t.val 0)).map (·.rows)) = true :=
  commitChecksMultiG_of_pcsArgs G hacc hF hn hnq har hag.2.2.1 hag.2.2.2.1 hag.2.2.2.2 hros

/-! ## Section 5: `PcsRunMultiOf G` and Shard PCS Checks (`WireBridge.PcsRunMulti`) -/

/-- Unconditional `PcsQueriesAgreeMultiG` implies weight-conditioned `PcsQueriesAgreeMultiWG`. -/
theorem pcsQueriesAgreeMultiWG_of {G : ByteOracleFn} {a : PcsArgs} {params : FriParams}
    {claims : PcsClaims} {arities : List Nat} {proof : PcsProof}
    (h : PcsQueriesAgreeMultiG G a params claims arities proof) :
    PcsQueriesAgreeMultiWG G a params claims arities proof :=
  fun ch hag _ => h ch hag

/-- Unconditional `PcsCommitsAgreeMultiG` implies weight-conditioned `PcsCommitsAgreeMultiWG`. -/
theorem pcsCommitsAgreeMultiWG_of {G : ByteOracleFn} {a : PcsArgs} {params : FriParams}
    {claims : PcsClaims} {arities : List Nat} {proof : PcsProof}
    (h : PcsCommitsAgreeMultiG G a params claims arities proof) :
    PcsCommitsAgreeMultiWG G a params claims arities proof :=
  fun ch hag _ => h ch hag

/-- **`PcsCommitsAgreeMultiWG` from an accepted `pcsFriVerifyG G` run and
`MirrorRosAgreeMultiG`** (lifts `WireBridge.pcsCommitsAgreeMultiW_of_rosAgree`). -/
theorem pcsCommitsAgreeMultiWG_of_rosAgree (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) {params : FriParams} {claims : PcsClaims}
    {arities : List Nat} {proof : PcsProof} (hF : FriRel a.opening proof)
    (hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax)
    (hnq : params.numQueries = a.numQueries)
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    (hros : MirrorRosAgreeMultiG G a params claims arities proof) :
    PcsCommitsAgreeMultiWG G a params claims arities proof := by
  intro ch hag hw
  exact commitChecksMultiG_of_claims G (levels := pcsLevelsMulti params claims arities)
    hacc hF hn hnq har hag fun boS1 boS2 boQ io3 p hio hprep t ht hqb hfin b0 roRest hrb => by
      obtain ⟨h0, hroll, -⟩ := hros ch hag hw boS1 boS2 boQ io3 p hio hprep t ht hqb hfin b0 roRest
        hrb
      exact ⟨h0, hroll⟩

/-- **`PcsCommitsAgreeMultiWG` at CertiFRI's pinned opening claims** (lifts
`WireBridge.pcsCommitsAgreeMultiW_of_pinned` to arbitrary `G`). -/
theorem pcsCommitsAgreeMultiWG_of_pinned (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) {params : FriParams} {sys : System Goldilocks Digest}
    {P : Wire.ShardProof} {ζ z0 : GoldilocksExt3} {pins : Array (Array GoldilocksExt3)}
    {arities : List Nat} (hF : FriRel a.opening P.openingProof)
    (hlb : params.logBlowup = a.logBlowup) (hnq : params.numQueries = a.numQueries)
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    (hn : logMaxHeight params.logBlowup (claimShape (openingClaimsPinned sys P ζ z0 pins)) =
      a.logGmax)
    (hsd : ShapeDegrees a.logDegrees (claimShape (openingClaimsPinned sys P ζ z0 pins)))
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
    PcsCommitsAgreeMultiWG G a params (openingClaimsPinned sys P ζ z0 pins) arities
      P.openingProof :=
  pcsCommitsAgreeMultiWG_of_rosAgree G hacc hF hn hnq har
    (mirrorRosAgreeMultiG_of_pinnedWith G hacc hpin hlb hnq har hn hsd hlay hz hz0 hsh hfixed hpins
      hLD hS2 hQ hF hS1 hFix)

/-- **`PcsMulti.PcsRunMultiOf G` from an accepted `pcsFriVerifyG G` run** (unconditional query and
commit-phase agreement, lifts `WireBridge.pcsRunMulti_of_agree`). -/
theorem pcsRunMultiOf_of_agree (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof} (hF : FriRel a.opening proof)
    (hnq0 : 0 < a.numQueries)
    (hc : canonicalScheduleOkProof a.logDegrees a.logBlowup a.logFinalPolyLen a.maxLogArity a.opening
      = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hma : params.maxLogArity = a.maxLogArity) (hnq : params.numQueries = a.numQueries)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (hsd : ShapeDegrees a.logDegrees (claimShape claims))
    (htc : tensorCapOk params (claimShape claims) = true)
    (hlay : pcsLayoutOk a params claims = true) (hwb : witnessBytesOk a.opening = true)
    (hbuf : pcsBufferOk s params claims proof = true)
    (hin : PcsInputCommit.PcsInputAgreeG G a params claims proof)
    (hq : PcsQueriesAgreeMultiG G a params claims (scheduleOfShape params (claimShape claims))
      proof)
    (hcm : PcsCommitsAgreeMultiG G a params claims (scheduleOfShape params (claimShape claims))
      proof) :
    PcsMulti.PcsRunMultiOf G s params claims proof := by
  have har : natListToList (extractStepArities a.opening.commitPhaseOpenings) =
      scheduleOfShape params (claimShape claims) :=
    (arities_eq_scheduleOfShape hc hlb hfp hma hsd).symm
  have hv : scheduleValid params (claimShape claims)
      (scheduleOfShape params (claimShape claims)) = true :=
    har ▸ PcsMulti.scheduleValid_of_pcsFriVerifyG G hacc hnq0 hlb hfp hma hsd
  obtain ⟨hpow, hag⟩ := PcsMulti.pcsChallengesMultiG_agree_of_schedule G hacc hrel hF har hv hlb
    hfp hnq hcb hqb hcb32 hqb32 htc hlay hwb hbuf
  have hag' := chalAgreeG_of_pcsMulti hag
  exact ⟨hpow, hin _ hag', hq _ hag', hcm _ hag'⟩

/-- **`PcsMulti.PcsRunMultiOf G` from an accepted `pcsFriVerifyG G` run** with weight-conditioned
query and commit-phase agreement and `pcsBufferOkMulti` (lifts `WireBridge.pcsRunMulti_of_agreeW`).
-/
theorem pcsRunMultiOf_of_agreeW (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof} (hF : FriRel a.opening proof)
    (hnq0 : 0 < a.numQueries)
    (hc : canonicalScheduleOkProof a.logDegrees a.logBlowup a.logFinalPolyLen a.maxLogArity a.opening
      = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hma : params.maxLogArity = a.maxLogArity) (hnq : params.numQueries = a.numQueries)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (hsd : ShapeDegrees a.logDegrees (claimShape claims))
    (htc : tensorCapOk params (claimShape claims) = true)
    (hlay : pcsLayoutOk a params claims = true) (hwb : witnessBytesOk a.opening = true)
    (hbuf : pcsBufferOkMulti s claims (scheduleOfShape params (claimShape claims)) proof = true)
    (hin : PcsInputCommit.PcsInputAgreeG G a params claims proof)
    (hq : PcsQueriesAgreeMultiWG G a params claims (scheduleOfShape params (claimShape claims))
      proof)
    (hcm : PcsCommitsAgreeMultiWG G a params claims (scheduleOfShape params (claimShape claims))
      proof) :
    PcsMulti.PcsRunMultiOf G s params claims proof := by
  have har : natListToList (extractStepArities a.opening.commitPhaseOpenings) =
      scheduleOfShape params (claimShape claims) :=
    (arities_eq_scheduleOfShape hc hlb hfp hma hsd).symm
  have hv : scheduleValid params (claimShape claims)
      (scheduleOfShape params (claimShape claims)) = true :=
    har ▸ PcsMulti.scheduleValid_of_pcsFriVerifyG G hacc hnq0 hlb hfp hma hsd
  have hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax :=
    a.logMaxHeight_eq_logGmax_of_scheduleValid har hlb hfp hv
  obtain ⟨hpow, hag⟩ := PcsMulti.pcsChallengesMultiG_agree G hacc hrel hF har hn hnq hcb hqb hcb32
    hqb32 htc hlay hwb hbuf
  have hag' := chalAgreeG_of_pcsMulti hag
  have hw := PcsMulti.pcsChallengesMultiG_weightsAgree G s params claims
    (scheduleOfShape params (claimShape claims)) proof
  exact ⟨hpow, hin _ hag', hq _ hag' hw, hcm _ hag' hw⟩

/-- **`PcsMulti.PcsRunMultiOf G` from an accepted `pcsFriVerifyG G` run and
`MirrorRosAgreeMultiG`** (lifts `WireBridge.pcsRunMulti_of_rosAgree`). -/
theorem pcsRunMultiOf_of_rosAgree (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof} (hF : FriRel a.opening proof)
    (hnq0 : 0 < a.numQueries)
    (hc : canonicalScheduleOkProof a.logDegrees a.logBlowup a.logFinalPolyLen a.maxLogArity a.opening
      = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hma : params.maxLogArity = a.maxLogArity) (hnq : params.numQueries = a.numQueries)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (hsd : ShapeDegrees a.logDegrees (claimShape claims))
    (htc : tensorCapOk params (claimShape claims) = true)
    (hlay : pcsLayoutOk a params claims = true) (hwb : witnessBytesOk a.opening = true)
    (hbuf : pcsBufferOkMulti s claims (scheduleOfShape params (claimShape claims)) proof = true)
    (hin : PcsInputCommit.PcsInputAgreeG G a params claims proof)
    (hros : MirrorRosAgreeMultiG G a params claims (scheduleOfShape params (claimShape claims))
      proof) :
    PcsMulti.PcsRunMultiOf G s params claims proof := by
  have har : natListToList (extractStepArities a.opening.commitPhaseOpenings) =
      scheduleOfShape params (claimShape claims) :=
    (arities_eq_scheduleOfShape hc hlb hfp hma hsd).symm
  have hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax := by
    rw [hlb]
    exact logMaxHeight_eq_proofLogGmax hsd (PcsMulti.treeDepthOkMulti_of_pcsFriVerifyG G hacc hnq0)
  exact pcsRunMultiOf_of_agreeW G hacc hrel hF hnq0 hc hlb hfp hma hnq hcb hqb hcb32 hqb32 hsd htc
    hlay hwb hbuf hin
    (pcsQueriesAgreeMultiWG_of_rosAgree G hacc hF hlb hfp hnq har hn hin hros)
    (pcsCommitsAgreeMultiWG_of_rosAgree G hacc hF hn hnq har hros)

/-- **`PcsMulti.PcsRunMultiOf G` at CertiFRI's pinned opening claims** (lifts
`WireBridge.pcsRunMulti_of_pinned` to arbitrary `G`). -/
theorem pcsRunMultiOf_of_pinned (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {sys : System Goldilocks Digest} {P : Wire.ShardProof}
    {ζ z0 : GoldilocksExt3} {pins : Array (Array GoldilocksExt3)}
    (hF : FriRel a.opening P.openingProof) (hnq0 : 0 < a.numQueries)
    (hc : canonicalScheduleOkProof a.logDegrees a.logBlowup a.logFinalPolyLen a.maxLogArity a.opening
      = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hma : params.maxLogArity = a.maxLogArity) (hnq : params.numQueries = a.numQueries)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (hsd : ShapeDegrees a.logDegrees (claimShape (openingClaimsPinned sys P ζ z0 pins)))
    (htc : tensorCapOk params (claimShape (openingClaimsPinned sys P ζ z0 pins)) = true)
    (hlay : pcsLayoutOk a params (openingClaimsPinned sys P ζ z0 pins) = true)
    (hwb : witnessBytesOk a.opening = true)
    (hbuf : pcsBufferOkMulti s (openingClaimsPinned sys P ζ z0 pins)
      (scheduleOfShape params (claimShape (openingClaimsPinned sys P ζ z0 pins))) P.openingProof
      = true)
    (hinl : inputLayoutOk a params (openingClaimsPinned sys P ζ z0 pins) P.openingProof = true)
    (hbytes : openedBytesOk a.opening = true) (hpin : a.pinning = 1)
    (hz : ExtRel a.zeta ζ) (hz0 : ExtRel a.z0 z0)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog sys P = true) (hfixed : sys.FixedOk)
    (hpins : Stark.shardPinsOk sys P.active pins = true)
    (hLD : natListToList a.logDegrees = P.logDegrees.toList)
    (hS2 : RoundRel a.stage2 P.stage2Opened) (hQ : RoundRel a.qOpened P.quotientOpened)
    (hS1 : Stage1ClaimsRel a.stage1 sys P pins)
    (hFix : FixedClaimsRel a.logDegrees a.prepIndices ζ z0
      ((openingClaimsPinned sys P ζ z0 pins).toList.drop 3) a.prepOpt) :
    PcsMulti.PcsRunMultiOf G s params (openingClaimsPinned sys P ζ z0 pins) P.openingProof := by
  have har : natListToList (extractStepArities a.opening.commitPhaseOpenings) =
      scheduleOfShape params (claimShape (openingClaimsPinned sys P ζ z0 pins)) :=
    (arities_eq_scheduleOfShape hc hlb hfp hma hsd).symm
  have hn : logMaxHeight params.logBlowup (claimShape (openingClaimsPinned sys P ζ z0 pins)) =
      a.logGmax := by
    rw [hlb]
    exact logMaxHeight_eq_proofLogGmax hsd (PcsMulti.treeDepthOkMulti_of_pcsFriVerifyG G hacc hnq0)
  have hin := PcsInputCommit.pcsInputAgreeG_of_checks G hacc hF hnq hinl hbytes
  exact pcsRunMultiOf_of_agreeW G hacc hrel hF hnq0 hc hlb hfp hma hnq hcb hqb hcb32 hqb32 hsd htc
    hlay hwb hbuf hin
    (pcsQueriesAgreeMultiWG_of_pinned G hacc hF hlb hfp hnq har hn hsd hin hpin hlay hz hz0 hsh
      hfixed hpins hLD hS2 hQ hS1 hFix)
    (pcsCommitsAgreeMultiWG_of_pinned G hacc hF hlb hnq har hn hsd hpin hlay hz hz0 hsh hfixed
      hpins hLD hS2 hQ hS1 hFix)

/-- **`verifyClaimsFromTensorMultiArity` at CertiFRI's pinned opening claims directly from an
accepted `Struct.PcsArgs.AcceptsG G` run** (lifts
`WireBridge.verifyClaimsFromTensorMultiArity_of_pinned`). -/
theorem verifyClaimsFromTensorMultiArity_of_pinnedG (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {sys : System Goldilocks Digest} {P : Wire.ShardProof}
    {ζ z0 : GoldilocksExt3} {pins : Array (Array GoldilocksExt3)}
    (hF : FriRel a.opening P.openingProof) (hnq0 : 0 < a.numQueries) (hma1 : 1 ≤ a.maxLogArity)
    (hc : canonicalScheduleOkProof a.logDegrees a.logBlowup a.logFinalPolyLen a.maxLogArity a.opening
      = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hma : params.maxLogArity = a.maxLogArity) (hnq : params.numQueries = a.numQueries)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (hLD : natListToList a.logDegrees = P.logDegrees.toList)
    (hcl : claimsShapeOk params P.logDegrees (openingClaimsPinned sys P ζ z0 pins) P.openingProof
      = true)
    (htc : tensorCapOk params (claimShape (openingClaimsPinned sys P ζ z0 pins)) = true)
    (hlay : pcsLayoutOk a params (openingClaimsPinned sys P ζ z0 pins) = true)
    (hwb : witnessBytesOk a.opening = true)
    (hbuf : pcsBufferOkMulti s (openingClaimsPinned sys P ζ z0 pins)
      (scheduleOfShape params (claimShape (openingClaimsPinned sys P ζ z0 pins))) P.openingProof
      = true)
    (hinl : inputLayoutOk a params (openingClaimsPinned sys P ζ z0 pins) P.openingProof = true)
    (hbytes : openedBytesOk a.opening = true) (hpin : a.pinning = 1)
    (hz : ExtRel a.zeta ζ) (hz0 : ExtRel a.z0 z0)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog sys P = true) (hfixed : sys.FixedOk)
    (hpins : Stark.shardPinsOk sys P.active pins = true)
    (hS2 : RoundRel a.stage2 P.stage2Opened) (hQ : RoundRel a.qOpened P.quotientOpened)
    (hS1 : Stage1ClaimsRel a.stage1 sys P pins)
    (hFix : FixedClaimsRel a.logDegrees a.prepIndices ζ z0
      ((openingClaimsPinned sys P ζ z0 pins).toList.drop 3) a.prepOpt) :
    verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
      (AcceptG.challenger3V6BatchOf G) s params (openingClaimsPinned sys P ζ z0 pins)
      P.openingProof = true :=
  PcsMulti.verifyClaimsFromTensorMultiArity_of_pcsArgsG G hacc hnq0 hma1 hc hF hlb hfp hma hnq
    hLD hcl
    (pcsRunMultiOf_of_pinned G hacc hrel hF hnq0 hc hlb hfp hma hnq hcb hqb hcb32 hqb32
      (shapeDegrees_of_claimsShapeOk_of_eq hLD hcl) htc hlay hwb hbuf hinl hbytes hpin hz hz0 hsh
      hfixed hpins hLD hS2 hQ hS1 hFix)

/-! ### One Shard -/

/-- **`PcsMulti.PcsRunMultiOf G` for one shard from `verifyShardWithFloorG G 1`**, given
input agreement (`PcsInputCommit.PcsInputAgreeG`) and weight-conditioned multi-arity query and
commit-phase agreement (`PcsQueriesAgreeMultiWG`, `PcsCommitsAgreeMultiWG`). -/
theorem pcsRunMultiOf_of_mirrorG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hch : ChallengerRel { input := input, output := .nil } s) (hsh : shard < 2 ^ 32)
    (hbuf : ((AcceptG.challenger3V6BatchOf G).observeAll
      ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    {claims : PcsClaims}
    (hc : canonicalScheduleOkProof p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (htc : tensorCapOk sys.fri (claimShape claims) = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees claims P.openingProof = true)
    (hlay : pcsLayoutOk (Struct.shardPcsArgsG G m p input shard z0m pins) sys.fri claims = true)
    (hwb : witnessBytesOk p.openingProof = true)
    (hpb : pcsBufferOkMulti (mainChallenges (AcceptG.challenger3V6BatchOf G)
      ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).state claims
      (scheduleOfShape sys.fri (claimShape claims)) P.openingProof = true)
    (hin : PcsInputCommit.PcsInputAgreeG G (Struct.shardPcsArgsG G m p input shard z0m pins)
      sys.fri claims P.openingProof)
    (hq : PcsQueriesAgreeMultiWG G (Struct.shardPcsArgsG G m p input shard z0m pins) sys.fri
      claims (scheduleOfShape sys.fri (claimShape claims)) P.openingProof)
    (hcm : PcsCommitsAgreeMultiWG G (Struct.shardPcsArgsG G m p input shard z0m pins) sys.fri
      claims (scheduleOfShape sys.fri (claimShape claims)) P.openingProof) :
    PcsMulti.PcsRunMultiOf G
      (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).state
      sys.fri claims P.openingProof := by
  have hsa := CoreSpec.verifyShardG_core_sound G
    (show (verifyShardG G m header shard p input lch fch z0m pins).ok = 1 from hok)
  have hacc : Struct.PcsArgs.AcceptsG G (Struct.shardPcsArgsG G m p input shard z0m pins) :=
    hsa.pcs_accepted.raw_accepted
  obtain ⟨-, -, ⟨o, hrelZ⟩⟩ := WireBridgeG.shardFiatShamirG_bridge G hch hsh hP.2.2.1 hP.2.2.2.1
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
  have hsd := shapeDegrees_of_claimsShapeOk hP hcl
  exact pcsRunMultiOf_of_agreeW G hacc hrelZ hP.2.2.2.2.2.2.1 hsa.securityFloor.numQueries_pos hc
    hlb hlfp hmla hnq hcb hqb hsa.securityFloor.commitPow_le hsa.securityFloor.queryPow_le hsd htc
    hlay hwb hpb hin hq hcm

/-- **`verifyClaimsFromTensorMultiArity` for one shard from `verifyShardWithFloorG G 1`**, given
weight-conditioned agreement and `pcsBufferOkMulti` (lifts
`WireBridge.verifyClaimsFromTensorMultiArity_of_mirror_multi`). -/
theorem verifyClaimsFromTensorMultiArity_of_mirror_multiG (G : ByteOracleFn) {m : SysKey}
    {k : Key} {sys : System Goldilocks Digest} (hrel : SysKeyRel m k)
    (hs : k.toPinnedSystem = some sys) {header : StarkWire.ShardHeader} {shard : Nat}
    {p : StarkWire.ShardProof} {input : ByteList} {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hch : ChallengerRel { input := input, output := .nil } s) (hsh : shard < 2 ^ 32)
    (hbuf : ((AcceptG.challenger3V6BatchOf G).observeAll
      ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    {claims : PcsClaims}
    (hc : canonicalScheduleOkProof p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (htc : tensorCapOk sys.fri (claimShape claims) = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees claims P.openingProof = true)
    (hlay : pcsLayoutOk (Struct.shardPcsArgsG G m p input shard z0m pins) sys.fri claims = true)
    (hwb : witnessBytesOk p.openingProof = true)
    (hpb : pcsBufferOkMulti (mainChallenges (AcceptG.challenger3V6BatchOf G)
      ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).state claims
      (scheduleOfShape sys.fri (claimShape claims)) P.openingProof = true)
    (hin : PcsInputCommit.PcsInputAgreeG G (Struct.shardPcsArgsG G m p input shard z0m pins)
      sys.fri claims P.openingProof)
    (hq : PcsQueriesAgreeMultiWG G (Struct.shardPcsArgsG G m p input shard z0m pins) sys.fri
      claims (scheduleOfShape sys.fri (claimShape claims)) P.openingProof)
    (hcm : PcsCommitsAgreeMultiWG G (Struct.shardPcsArgsG G m p input shard z0m pins) sys.fri
      claims (scheduleOfShape sys.fri (claimShape claims)) P.openingProof) :
    verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
      (AcceptG.challenger3V6BatchOf G)
      (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).state
      sys.fri claims P.openingProof = true :=
  PcsMulti.verifyClaimsFromTensorMultiArity_of_mirrorG G hrel hs hok hP hc hcl
    (pcsRunMultiOf_of_mirrorG G hrel hs hok hP hch hsh hbuf hc htc hcl hlay hwb hpb hin hq hcm)

/-- **The PCS check of one shard from `verifyShardWithFloorG G 1` (weight-conditioned, uniform
over `1 ≤ maxLogArity ≤ 3`)** (lifts `WireBridge.pcs_of_mirror_multiW`). -/
theorem pcs_of_mirror_multiWG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hch : ChallengerRel { input := input, output := .nil } s) (hsh : shard < 2 ^ 32)
    (hbuf : ((AcceptG.challenger3V6BatchOf G).observeAll
      ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    {claims : PcsClaims}
    (hc : canonicalScheduleOkProof p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (htc : tensorCapOk sys.fri (claimShape claims) = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees claims P.openingProof = true)
    (hlay : pcsLayoutOk (Struct.shardPcsArgsG G m p input shard z0m pins) sys.fri claims = true)
    (hwb : witnessBytesOk p.openingProof = true)
    (hpb : pcsBufferOkMulti (mainChallenges (AcceptG.challenger3V6BatchOf G)
      ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).state claims
      (scheduleOfShape sys.fri (claimShape claims)) P.openingProof = true)
    (hin : PcsInputCommit.PcsInputAgreeG G (Struct.shardPcsArgsG G m p input shard z0m pins)
      sys.fri claims P.openingProof)
    (hq : PcsQueriesAgreeMultiWG G (Struct.shardPcsArgsG G m p input shard z0m pins) sys.fri
      claims (scheduleOfShape sys.fri (claimShape claims)) P.openingProof)
    (hcm : PcsCommitsAgreeMultiWG G (Struct.shardPcsArgsG G m p input shard z0m pins) sys.fri
      claims (scheduleOfShape sys.fri (claimShape claims)) P.openingProof) :
    (if (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity then
        verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
          (AcceptG.challenger3V6BatchOf G)
          (mainChallenges (AcceptG.challenger3V6BatchOf G)
            ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).state
          sys.fri claims P.openingProof
      else
        verifyClaimsFromTensor (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
          (AcceptG.challenger3V6BatchOf G)
          (mainChallenges (AcceptG.challenger3V6BatchOf G)
            ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).state
          sys.fri claims P.openingProof) = true := by
  have hsa := CoreSpec.verifyShardG_core_sound G
    (show (verifyShardG G m header shard p input lch fch z0m pins).ok = 1 from hok)
  exact PcsMulti.verifyClaimsFromTensor_dispatch_of_multiArityG G hrel hs hsa.maxLogArity_bounds.1
    (verifyClaimsFromTensorMultiArity_of_mirror_multiG G hrel hs hok hP hch hsh hbuf hc htc hcl
      hlay hwb hpb hin hq hcm)

/-- **The PCS check of one shard from `verifyShardWithFloorG G 1` (uniform over
`1 ≤ maxLogArity ≤ 3`)** (lifts `WireBridge.pcs_of_mirror_multi`). -/
theorem pcs_of_mirror_multiG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hch : ChallengerRel { input := input, output := .nil } s) (hsh : shard < 2 ^ 32)
    (hbuf : ((AcceptG.challenger3V6BatchOf G).observeAll
      ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    {claims : PcsClaims}
    (hc : canonicalScheduleOkProof p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (htc : tensorCapOk sys.fri (claimShape claims) = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees claims P.openingProof = true)
    (hlay : pcsLayoutOk (Struct.shardPcsArgsG G m p input shard z0m pins) sys.fri claims = true)
    (hwb : witnessBytesOk p.openingProof = true)
    (hpb : pcsBufferOk (mainChallenges (AcceptG.challenger3V6BatchOf G)
      ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).state sys.fri claims
      P.openingProof = true)
    (hin : PcsInputCommit.PcsInputAgreeG G (Struct.shardPcsArgsG G m p input shard z0m pins)
      sys.fri claims P.openingProof)
    (hq : PcsQueriesAgreeMultiG G (Struct.shardPcsArgsG G m p input shard z0m pins) sys.fri
      claims (scheduleOfShape sys.fri (claimShape claims)) P.openingProof)
    (hcm : PcsCommitsAgreeMultiG G (Struct.shardPcsArgsG G m p input shard z0m pins) sys.fri
      claims (scheduleOfShape sys.fri (claimShape claims)) P.openingProof) :
    (if (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity then
        verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
          (AcceptG.challenger3V6BatchOf G)
          (mainChallenges (AcceptG.challenger3V6BatchOf G)
            ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).state
          sys.fri claims P.openingProof
      else
        verifyClaimsFromTensor (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
          (AcceptG.challenger3V6BatchOf G)
          (mainChallenges (AcceptG.challenger3V6BatchOf G)
            ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).state
          sys.fri claims P.openingProof) = true :=
  pcs_of_mirror_multiWG G hrel hs hok hP hch hsh hbuf hc htc hcl hlay hwb
    (pcsBufferOkMulti_of_scheduleOfShape hpb) hin (pcsQueriesAgreeMultiWG_of hq)
    (pcsCommitsAgreeMultiWG_of hcm)

/-- **`PcsMulti.PcsRunMultiOf G` for one shard at CertiFRI's pinned opening claims**, discharging
input, query, and commit-phase agreement from the shard's runnable checks and key relations (lifts
`WireBridge.pcsRunMulti_of_shard_pinned`). -/
theorem pcsRunMultiOf_of_shard_pinned (G : ByteOracleFn) {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hchk : k.check = true)
    (hs : k.toPinnedSystem = some sys) (hrank : OptIdxRanked 0 m.prepIndices)
    (hfixed : sys.FixedOk) (hp1 : m.params.pinning = 1)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pinsM : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pinsM).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hch : ChallengerRel { input := input, output := .nil } s) (hsh : shard < 2 ^ 32)
    (hbuf : ((AcceptG.challenger3V6BatchOf G).observeAll
      ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    {z0 : GoldilocksExt3} (hz0 : ExtRel z0m z0)
    {pins : Array (Array GoldilocksExt3)} (hpr : ExtListListRel pinsM pins)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hshape : Stark.shapeOkWith qlog sys P = true)
    (hpins : Stark.shardPinsOk sys P.active pins = true)
    (hfa : FixedActive sys P.active)
    (hc : canonicalScheduleOkProof p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (htc : tensorCapOk sys.fri (claimShape (openingClaimsPinned sys P
      (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta
      z0 pins)) = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees (openingClaimsPinned sys P
      (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta
      z0 pins) P.openingProof = true)
    (hlay : pcsLayoutOk (Struct.shardPcsArgsG G m p input shard z0m pinsM) sys.fri
      (openingClaimsPinned sys P
        (mainChallenges (AcceptG.challenger3V6BatchOf G)
          ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta
        z0 pins) = true)
    (hwb : witnessBytesOk p.openingProof = true)
    (hpb : pcsBufferOkMulti
      (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).state
      (openingClaimsPinned sys P (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta z0 pins)
      (scheduleOfShape sys.fri (claimShape (openingClaimsPinned sys P
        (mainChallenges (AcceptG.challenger3V6BatchOf G)
          ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta
        z0 pins))) P.openingProof = true)
    (hinl : inputLayoutOk (Struct.shardPcsArgsG G m p input shard z0m pinsM) sys.fri
      (openingClaimsPinned sys P
        (mainChallenges (AcceptG.challenger3V6BatchOf G)
          ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta
        z0 pins) P.openingProof = true)
    (hbytes : openedBytesOk p.openingProof = true) :
    PcsMulti.PcsRunMultiOf G
      (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).state sys.fri
      (openingClaimsPinned sys P (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta z0 pins)
      P.openingProof := by
  have hsa := CoreSpec.verifyShardG_core_sound G
    (show (verifyShardG G m header shard p input lch fch z0m pinsM).ok = 1 from hok)
  have hacc : Struct.PcsArgs.AcceptsG G (Struct.shardPcsArgsG G m p input shard z0m pinsM) :=
    hsa.pcs_accepted.raw_accepted
  obtain ⟨-, hz, ⟨o, hrelZ⟩⟩ := WireBridgeG.shardFiatShamirG_bridge G hch hsh hP.2.2.1 hP.2.2.2.1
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
    (mainChallenges (AcceptG.challenger3V6BatchOf G)
      ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta z0
  refine pcsRunMultiOf_of_pinned G hacc hrelZ hP.2.2.2.2.2.2.1 hsa.securityFloor.numQueries_pos hc
    hlb hlfp hmla hnq hcb hqb hsa.securityFloor.commitPow_le hsa.securityFloor.queryPow_le
    (shapeDegrees_of_claimsShapeOk hP hcl) htc hlay hwb hpb hinl hbytes hp1 hz hz0 hshape hfixed
    hpins (lrel_eq hP.2.2.2.2.2.1) hP.2.2.2.2.2.2.2.2.2.2 hP.2.2.2.2.2.2.2.1 ?_ ?_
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

/-- **`verifyClaimsFromTensorMultiArity` for one shard at CertiFRI's pinned opening claims** (lifts
`WireBridge.verifyClaimsFromTensorMultiArity_of_mirror_pinned` to arbitrary `G`). -/
theorem verifyClaimsFromTensorMultiArity_of_mirror_pinnedG (G : ByteOracleFn) {m : SysKey}
    {k : Key} {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hchk : k.check = true)
    (hs : k.toPinnedSystem = some sys) (hrank : OptIdxRanked 0 m.prepIndices)
    (hfixed : sys.FixedOk) (hp1 : m.params.pinning = 1)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pinsM : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pinsM).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hch : ChallengerRel { input := input, output := .nil } s) (hsh : shard < 2 ^ 32)
    (hbuf : ((AcceptG.challenger3V6BatchOf G).observeAll
      ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    {z0 : GoldilocksExt3} (hz0 : ExtRel z0m z0)
    {pins : Array (Array GoldilocksExt3)} (hpr : ExtListListRel pinsM pins)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hshape : Stark.shapeOkWith qlog sys P = true)
    (hpins : Stark.shardPinsOk sys P.active pins = true)
    (hfa : FixedActive sys P.active)
    (hc : canonicalScheduleOkProof p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (htc : tensorCapOk sys.fri (claimShape (openingClaimsPinned sys P
      (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta
      z0 pins)) = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees (openingClaimsPinned sys P
      (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta
      z0 pins) P.openingProof = true)
    (hlay : pcsLayoutOk (Struct.shardPcsArgsG G m p input shard z0m pinsM) sys.fri
      (openingClaimsPinned sys P
        (mainChallenges (AcceptG.challenger3V6BatchOf G)
          ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta
        z0 pins) = true)
    (hwb : witnessBytesOk p.openingProof = true)
    (hpb : pcsBufferOkMulti
      (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).state
      (openingClaimsPinned sys P (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta z0 pins)
      (scheduleOfShape sys.fri (claimShape (openingClaimsPinned sys P
        (mainChallenges (AcceptG.challenger3V6BatchOf G)
          ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta
        z0 pins))) P.openingProof = true)
    (hinl : inputLayoutOk (Struct.shardPcsArgsG G m p input shard z0m pinsM) sys.fri
      (openingClaimsPinned sys P
        (mainChallenges (AcceptG.challenger3V6BatchOf G)
          ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta
        z0 pins) P.openingProof = true)
    (hbytes : openedBytesOk p.openingProof = true) :
    verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
      (AcceptG.challenger3V6BatchOf G)
      (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).state
      sys.fri (openingClaimsPinned sys P (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta z0 pins)
      P.openingProof = true :=
  PcsMulti.verifyClaimsFromTensorMultiArity_of_mirrorG G hrel hs hok hP hc hcl
    (pcsRunMultiOf_of_shard_pinned G hrel hchk hs hrank hfixed hp1 hok hP hch hsh hbuf hz0 hpr
      hshape hpins hfa hc htc hcl hlay hwb hpb hinl hbytes)

/-- **Unified pinned shard PCS check from `verifyShardWithFloorG G 1` (uniform over
`1 ≤ maxLogArity ≤ 3`)**, discharging input, query, and commit-phase agreement at
`openingClaimsPinned` (lifts `WireBridge.pcs_of_mirror_pinned_multi`). -/
theorem pcs_of_mirror_pinned_multiG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hchk : k.check = true)
    (hs : k.toPinnedSystem = some sys) (hrank : OptIdxRanked 0 m.prepIndices)
    (hfixed : sys.FixedOk) (hp1 : m.params.pinning = 1)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pinsM : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pinsM).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hch : ChallengerRel { input := input, output := .nil } s) (hsh : shard < 2 ^ 32)
    (hbuf : ((AcceptG.challenger3V6BatchOf G).observeAll
      ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    {z0 : GoldilocksExt3} (hz0 : ExtRel z0m z0)
    {pins : Array (Array GoldilocksExt3)} (hpr : ExtListListRel pinsM pins)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hshape : Stark.shapeOkWith qlog sys P = true)
    (hpins : Stark.shardPinsOk sys P.active pins = true)
    (hfa : FixedActive sys P.active)
    (hc : canonicalScheduleOkProof p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (htc : tensorCapOk sys.fri (claimShape (openingClaimsPinned sys P
      (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta
      z0 pins)) = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees (openingClaimsPinned sys P
      (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta
      z0 pins) P.openingProof = true)
    (hlay : pcsLayoutOk (Struct.shardPcsArgsG G m p input shard z0m pinsM) sys.fri
      (openingClaimsPinned sys P
        (mainChallenges (AcceptG.challenger3V6BatchOf G)
          ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta
        z0 pins) = true)
    (hwb : witnessBytesOk p.openingProof = true)
    (hpb : pcsBufferOkMulti
      (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).state
      (openingClaimsPinned sys P (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta z0 pins)
      (scheduleOfShape sys.fri (claimShape (openingClaimsPinned sys P
        (mainChallenges (AcceptG.challenger3V6BatchOf G)
          ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta
        z0 pins))) P.openingProof = true)
    (hinl : inputLayoutOk (Struct.shardPcsArgsG G m p input shard z0m pinsM) sys.fri
      (openingClaimsPinned sys P
        (mainChallenges (AcceptG.challenger3V6BatchOf G)
          ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta
        z0 pins) P.openingProof = true)
    (hbytes : openedBytesOk p.openingProof = true) :
    (if (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity then
        verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
          (AcceptG.challenger3V6BatchOf G)
          (mainChallenges (AcceptG.challenger3V6BatchOf G)
            ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).state
          sys.fri (openingClaimsPinned sys P (mainChallenges (AcceptG.challenger3V6BatchOf G)
            ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta z0 pins)
          P.openingProof
      else
        verifyClaimsFromTensor (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
          (AcceptG.challenger3V6BatchOf G)
          (mainChallenges (AcceptG.challenger3V6BatchOf G)
            ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).state
          sys.fri (openingClaimsPinned sys P (mainChallenges (AcceptG.challenger3V6BatchOf G)
            ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta z0 pins)
          P.openingProof) = true :=
  PcsMulti.pcs_of_checks_multiG G hrel hs hok hP hc hcl
    (pcsRunMultiOf_of_shard_pinned G hrel hchk hs hrank hfixed hp1 hok hP hch hsh hbuf hz0 hpr
      hshape hpins hfa hc htc hcl hlay hwb hpb hinl hbytes)

/-! ## Section 6: Outer-Hop Budget and Policy Extraction (`WireBridge.OuterHopBudget`) -/

/-- An accepted production shard under oracle `G` checks the security floor and parameter bounds
(lifts `WireBridge.verifyShard_floorParams`). -/
theorem verifyShardG_floorParams (G : ByteOracleFn) {sys : SysKey} {header : StarkWire.ShardHeader}
    {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList} {lch fch z0 : ExtGl}
    {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 sys header shard p input lch fch z0 pins).ok = 1) :
    sys.params.capHeight = 0 ∧ 1 ≤ sys.params.maxLogArity ∧ sys.params.maxLogArity ≤ 3 ∧
      1 ≤ sys.params.logBlowup ∧ sys.params.logBlowup ≤ 4 ∧ 1 ≤ sys.params.numQueries ∧
      checkSecurityFloor sys.params = 1 := by
  unfold verifyShardWithFloorG at hok
  dsimp only at hok
  by_cases hc : (sys.params.capHeight != 0) = true
  · simp only [hc, ↓reduceIte] at hok; cases hok
  rw [ite_eq_right hc] at hok
  by_cases hma : (sys.params.maxLogArity == 0 || sys.params.maxLogArity > 3) = true
  · simp only [hma, ↓reduceIte] at hok; cases hok
  rw [ite_eq_right hma] at hok
  by_cases hbase : (sys.params.logBlowup < 1 || sys.params.numQueries < 1 ||
      sys.params.commitPowBits > 32 || sys.params.queryPowBits > 32) = true
  · simp only [hbase, ↓reduceIte] at hok; cases hok
  rw [ite_eq_right hbase] at hok
  by_cases hfl : ((1 : Nat) != 0 && checkSecurityFloor sys.params == 0) = true
  · simp only [hfl, ↓reduceIte] at hok; cases hok
  simp only [Bool.not_eq_true] at hc hma hfl
  have hfl1 : checkSecurityFloor sys.params = 1 := by
    apply (checkSecurityFloor_zero_or_one _).resolve_left
    simpa [Bool.and_eq_false_iff, beq_eq_false_iff_ne] using hfl
  obtain ⟨hlb1, hlb4, hnq1, -, -, -⟩ := checkSecurityFloor_params hfl1
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, gt_iff_lt,
    Nat.not_lt] at hma
  exact ⟨by simpa [bne_eq_false_iff_eq] using hc, by omega, hma.2, hlb1, hlb4, hnq1, hfl1⟩

/-- Every accepted production batch under oracle `G` has at least one accepted shard, so its
parameters satisfy the security-floor bounds (lifts `WireBridge.verifyBatch_floorParams`). -/
theorem verifyBatchG_floorParams (G : ByteOracleFn) {sys : SysKey} {batch : StarkWire.BatchProof}
    (hok : (verifyBatchWithFloorG G 1 sys batch).ok ≠ 0) :
    sys.params.capHeight = 0 ∧ 1 ≤ sys.params.maxLogArity ∧ sys.params.maxLogArity ≤ 3 ∧
      1 ≤ sys.params.logBlowup ∧ sys.params.logBlowup ≤ 4 ∧ 1 ≤ sys.params.numQueries ∧
      checkSecurityFloor sys.params = 1 := by
  obtain ⟨hn0, -, hplen, -, -, hshs⟩ := WireBridgeG.verifyBatchWithFloorG_parts G hok
  have h0h : 0 < (shardHeaderListToList batch.headers).length := by
    rw [← shardHeaderListLen_eq]; omega
  have h0p : 0 < (shardProofListToList batch.proofs).length := by
    rw [← shardProofListLen_eq, hplen]; omega
  exact verifyShardG_floorParams G (WireBridgeG.verifyShardsG_at G _ _ _ _ _ _ _ _ _
    (by rw [hshs]; decide) 0 _ _ (List.getElem?_eq_getElem h0h) (List.getElem?_eq_getElem h0p))

/-- Key-side parameter bounds extracted from an accepted production batch under oracle `G`
(lifts `WireBridge.verifyBatch_keyLogBlowup_le`). -/
theorem verifyBatchG_keyLogBlowup_le (G : ByteOracleFn) {m : SysKey} {k : Key}
    {mb : StarkWire.BatchProof} (hrel : SysKeyRel m k)
    (hok : (verifyBatchWithFloorG G 1 m mb).ok ≠ 0) :
    k.params.logBlowup ≤ 4 ∧ 1 ≤ k.params.numQueries := by
  obtain ⟨-, -, -, -, hlb4, hnq1, -⟩ := verifyBatchG_floorParams G hok
  exact ⟨by rw [← hrel.1.1]; exact hlb4, by rw [← hrel.1.2.2.2.2.1]; exact hnq1⟩

/-- An accepted mirror batch under oracle `G` passes `assertUnsegmentedRomShardsOk` (lifts
`WireBridge.verifyBatch_unsegmentedRomOk`). -/
theorem verifyBatchG_unsegmentedRomOk (G : ByteOracleFn) {sys : SysKey}
    {batch : StarkWire.BatchProof} (hok : (verifyBatchWithFloorG G 1 sys batch).ok ≠ 0) :
    assertUnsegmentedRomShardsOk sys.circuits batch.headers = 1 := by
  refine (assertUnsegmentedRomShardsOk_zero_or_one _ _).resolve_left fun h0 => hok ?_
  simp [verifyBatchWithFloorG, h0]

/-- Segmented-hop preamble coverage (`outerSegBounds k S L`, up to `2 ^ 16` shards) under oracle
`G` (lifts `WireBridge.preambleCoveredOk_seg`). -/
theorem preambleCoveredOk_segG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {S : System Goldilocks Digest} {L : Nat} (hrel : SysKeyRel m k) {mb : StarkWire.BatchProof}
    {pre : BatchPreamble Goldilocks Digest} (hvb : (verifyBatchWithFloorG G 1 m mb).ok ≠ 0)
    (hH : LRel HeaderRel (shardHeaderListToList mb.headers) pre.headers.toList)
    (hM : LRel MessageRel (batchMessageListToList mb.messages) pre.messages.toList)
    (hone : claimsAtMostOneOk m (CompressWrapPure.batchClaims mb.headers) = 1) :
    Admissible.preambleCoveredOk (outerSegBounds k S L) pre = true := by
  obtain ⟨-, hn65, -⟩ := WireBridgeG.verifyBatchWithFloorG_parts G hvb
  obtain ⟨hpairs, -⟩ := Struct.verifyBatchG_messageChecks G hvb
  have hmlen := assertClosurePairs_len _ _ _ 0 (by decide) hpairs
  refine preambleCoveredOk_of_batch hrel hH hM hone hpairs ?_ (Nat.le_refl 1) ?_ (Nat.le_refl _)
  · rw [← Array.length_toList, ← hH.length_eq, ← shardHeaderListLen_eq]
    simpa [outerSegBounds, Ix.Cert.MultiStark.Pinned.aiurSizeBounds, Ix.Cert.MultiStark.MAX_BATCH_SHARDS] using hn65
  · rw [← Array.length_toList, ← hM.length_eq]
    simp only [outerSegBounds, Ix.Cert.MultiStark.Pinned.aiurSizeBounds, Ix.Cert.MultiStark.MAX_CLOSURE_PAIRS]
    omega

/-- Tiling2-hop preamble coverage (`outerTiling2BoundsAt k S L`, 1 shard and 0 messages) under
oracle `G` (lifts `WireBridge.preambleCoveredOk_tiling2`). -/
theorem preambleCoveredOk_tiling2G (G : ByteOracleFn) {m : SysKey} {k : Key}
    {S : System Goldilocks Digest} {L : Nat} (hrel : SysKeyRel m k) {mb : StarkWire.BatchProof}
    {pre : BatchPreamble Goldilocks Digest} (hvb : (verifyBatchWithFloorG G 1 m mb).ok ≠ 0)
    (hH : LRel HeaderRel (shardHeaderListToList mb.headers) pre.headers.toList)
    (hM : LRel MessageRel (batchMessageListToList mb.messages) pre.messages.toList)
    (hone : claimsAtMostOneOk m (CompressWrapPure.batchClaims mb.headers) = 1)
    (hmk : mirrorKeyHasUnsegmentedRom k = true)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hempty : (Ix.Cert.MultiStark.Pinned.keyRomWidths k).isEmpty = true) :
    Admissible.preambleCoveredOk (outerTiling2BoundsAt k S L) pre = true ∧
      pre.headers.size = 1 ∧ pre.messages = #[] := by
  obtain ⟨hpairs, hw, hcount⟩ := Struct.verifyBatchG_messageChecks G hvb
  have hs1 := headers_size_one_of_mirrorUnsegmentedRom hrel hH
    (verifyBatchG_unsegmentedRomOk G hvb) hmk
  have hm0 := messages_empty_of_noRomWidths hrel hrom hempty hM hw hcount
  refine ⟨preambleCoveredOk_of_batch hrel hH hM hone hpairs ?_ (Nat.le_refl 1) ?_ (Nat.le_refl _),
    hs1, hm0⟩
  · simp [outerTiling2BoundsAt, outerTiling2SizeBounds, hs1]
  · simp [outerTiling2BoundsAt, outerTiling2SizeBounds, hm0]

/-- **Outer-hop batch policy from `verifyRootBytesWithFloorG G 1`** without requiring
`Pinned.keyOk` (lifts `WireBridge.verifyRootBytesWithFloor_outerPolicy` to arbitrary `G`). -/
theorem verifyRootBytesWithFloorG_outerPolicy (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hpin : k.params.stage1Pinning = true)
    (hnomem : Ix.Cert.MultiStark.Pinned.keyHasForbiddenMemseg k = false)
    (hunsegOk : keyUnsegmentedRomMirrorOk k = true)
    (hwt : keyRowWeightsMirrorOk k = true) :
    ∃ a, decodeBatchPinned pb = some a ∧
      PinnedBatchRel (readBatchProof 1 (ofBytes pb.data.toList)).val a ∧
      Ix.Cert.MultiStark.Pinned.messagesOk k a.batch.preamble.headers.size
        a.batch.preamble.messages = true ∧
      Ix.Cert.MultiStark.Pinned.batchRowsOk k a.batch.preamble = true ∧
      Ix.Cert.MultiStark.Pinned.powWitnessesOk k.params a.batch = true ∧
      Wire.decodeMessages (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) =
        some a.batch.preamble.messages ∧
      Ix.Cert.MultiStark.Pinned.batchPolicyOk k
        (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true := by
  obtain ⟨hrel, -, hpb, -⟩ := Struct.verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := Struct.verifyRootBytesWithFloorG_canonical G hacc
  rw [hp1] at hcan
  obtain ⟨a, ha, hrelB⟩ := hpb hpin hcan
  obtain ⟨-, -, hvb, -⟩ := WireBridgeG.verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hvb
  obtain ⟨hrows, -, -⟩ := Struct.verifyBatchG_rowChecks G hvb
  obtain ⟨hpairs, hw, hcount⟩ := Struct.verifyBatchG_messageChecks G hvb
  have hH := hrelB.1.1
  have hlenH :
      (shardHeaderListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length =
        a.batch.preamble.headers.size := hH.length_eq
  have hmsg : Ix.Cert.MultiStark.Pinned.messagesOk k a.batch.preamble.headers.size
      a.batch.preamble.messages = true := by
    refine messagesOk_of_mirror_gen hrel (keyRomWidthsMirrorOk_of_rowWeights hwt) hnomem
      (fun hu => ?_) hrelB.1.2.1 (readBatchProof_messagesBytes 1 _)
      hpairs hw ?_
    · have hmk : mirrorKeyHasUnsegmentedRom k = true := by
        simpa [keyUnsegmentedRomMirrorOk, hu] using hunsegOk
      exact headers_size_one_of_mirrorUnsegmentedRom hrel hH
        (verifyBatchG_unsegmentedRomOk G hvb) hmk
    · rw [← hlenH, ← shardHeaderListLen_eq]; exact hcount
  have hrw := batchRowsOk_bridge hrel hwt hH hrows
  have hpow := powWitnessesOk_bridge hrel hrelB.1.2.2 (Struct.verifyBatchG_pow G hvb)
  have hdm := decodeMessages_proofMessagesBytes ha (messagesWireOk_of hrelB.1.2.1 hpairs)
  refine ⟨a, ha, hrelB, hmsg, hrw, hpow, hdm, ?_⟩
  unfold Ix.Cert.MultiStark.Pinned.batchPolicyOk
  rw [hdm, ha]
  simp [hmsg, hrw, hpow]

/-! ## Section 7: `keyedDigest` Specialization and Axiom Checks -/

theorem pcsQueriesAgreeMultiG_keyedDigest_iff (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (arities : List Nat) (proof : PcsProof) :
    PcsQueriesAgreeMultiG keyedDigest a params claims arities proof ↔
      PcsQueriesAgreeMulti a params claims arities proof :=
  forall_congr' fun ch => imp_congr_left (PcsInputCommit.chalAgreeG_keyedDigest_iff a ch)

theorem pcsQueriesAgreeMultiWG_keyedDigest_iff (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (arities : List Nat) (proof : PcsProof) :
    PcsQueriesAgreeMultiWG keyedDigest a params claims arities proof ↔
      PcsQueriesAgreeMultiW a params claims arities proof :=
  forall_congr' fun ch => imp_congr_left (PcsInputCommit.chalAgreeG_keyedDigest_iff a ch)

theorem pcsCommitsAgreeMultiG_keyedDigest_iff (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (arities : List Nat) (proof : PcsProof) :
    PcsCommitsAgreeMultiG keyedDigest a params claims arities proof ↔
      PcsCommitsAgreeMulti a params claims arities proof := by
  unfold PcsCommitsAgreeMultiG PcsCommitsAgreeMulti WireBridgeG.v6FriMmcsOf
  rw [WireBridgeG.v6Ext3HasherOf_keyedDigest]
  exact forall_congr' fun ch => imp_congr_left (PcsInputCommit.chalAgreeG_keyedDigest_iff a ch)

theorem pcsCommitsAgreeMultiWG_keyedDigest_iff (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (arities : List Nat) (proof : PcsProof) :
    PcsCommitsAgreeMultiWG keyedDigest a params claims arities proof ↔
      PcsCommitsAgreeMultiW a params claims arities proof := by
  unfold PcsCommitsAgreeMultiWG PcsCommitsAgreeMultiW WireBridgeG.v6FriMmcsOf
  rw [WireBridgeG.v6Ext3HasherOf_keyedDigest]
  exact forall_congr' fun ch => imp_congr_left (PcsInputCommit.chalAgreeG_keyedDigest_iff a ch)

theorem mirrorRosAgreeMultiG_keyedDigest_iff (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (arities : List Nat) (proof : PcsProof) :
    MirrorRosAgreeMultiG keyedDigest a params claims arities proof ↔
      MirrorRosAgreeMulti a params claims arities proof := by
  have hc : Struct.PcsArgs.colWeightsG keyedDigest a = a.colWeights := by
    show CompressWrapPure.tensorWeights (EntryBuffers.pcsColResG keyedDigest a).vals a.maxW = _
    rw [EntryBuffers.pcsColResG_keyedDigest]; rfl
  have hi : Struct.PcsArgs.initBucketsG keyedDigest a = a.initBuckets := by
    show buildInitBuckets a.heights
      (CompressWrapPure.tensorWeights (EntryBuffers.pcsOpenResG keyedDigest a).vals a.maxOpen) = _
    rw [EntryBuffers.pcsOpenResG_keyedDigest]; rfl
  have hidx : Struct.PcsArgs.indicesG keyedDigest a = a.indices :=
    EntryBuffers.pcsIndicesG_keyedDigest a
  unfold MirrorRosAgreeMultiG MirrorRosAgreeMultiAtG MirrorRosAgreeMulti
  rw [hc, hi, hidx]
  exact forall_congr' fun ch => imp_congr_left (PcsInputCommit.chalAgreeG_keyedDigest_iff a ch)

theorem pcsItemsAgreeG_keyedDigest_iff (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) :
    PcsItemsAgreeG keyedDigest a params claims proof ↔
      PcsItemsAgree a params claims proof := by
  have hc : Struct.PcsArgs.colWeightsG keyedDigest a = a.colWeights := by
    show CompressWrapPure.tensorWeights (EntryBuffers.pcsColResG keyedDigest a).vals a.maxW = _
    rw [EntryBuffers.pcsColResG_keyedDigest]; rfl
  have hi : Struct.PcsArgs.initBucketsG keyedDigest a = a.initBuckets := by
    show buildInitBuckets a.heights
      (CompressWrapPure.tensorWeights (EntryBuffers.pcsOpenResG keyedDigest a).vals a.maxOpen) = _
    rw [EntryBuffers.pcsOpenResG_keyedDigest]; rfl
  unfold PcsItemsAgreeG PcsItemsAgree
  rw [hc, hi]

/-- info: 'WireBridgeG.OuterHopMulti.mirrorRosAgreeMultiG_of_pinnedWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mirrorRosAgreeMultiG_of_pinnedWith

/-- info: 'WireBridgeG.OuterHopMulti.commitChecksMultiG_of_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms commitChecksMultiG_of_claims

/-- info: 'WireBridgeG.OuterHopMulti.pcsRunMultiOf_of_shard_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcsRunMultiOf_of_shard_pinned

/-- info: 'WireBridgeG.OuterHopMulti.pcs_of_mirror_pinned_multiG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcs_of_mirror_pinned_multiG

end WireBridgeG.OuterHopMulti
