import IxCCAiur.Compression.Oracle.Wb.MmcsG
import IxCCAiur.Compression.Oracle.Wb.CoreSpecG
import IxCCAiur.Compression.Oracle.Wb.TranscriptG
import IxCCAiur.Compression.Oracle.Wb.AcceptG
import IxCCAiur.Compression.Oracle.Wb.StructG
import IxCCAiur.Compression.Oracle.Wb.EntryBuffersG
import IxCCAiur.Compression.WireBridge.ShapeChecksMulti
import IxCCAiur.Compression.WireBridge.PcsTranscriptMulti
import IxCCAiur.Compression.WireBridge.PcsBridgeMulti
import IxCCAiur.Compression.WireBridge.TensorWeights

/-! # Oracle-Parametric Multi-Arity Opening-Proof Base (`WireBridgeG.PcsMulti`)

Lifts the oracle-tainted declarations of the multi-arity (`1 ≤ maxLogArity ≤ 3`, arbitrary
`logFinalPolyLen`) opening-proof base modules — `WireBridge.ShapeChecksMulti`,
`WireBridge.PcsTranscriptMulti`, and `WireBridge.PcsBridgeMulti` — from concrete keyed BLAKE3 to an
arbitrary byte-level oracle `G : CompressWrapPureG.ByteOracleFn`, reusing:

* `AcceptG.v6InputMmcsOf G`, `AcceptG.v6FriMmcsOf G`, and `AcceptG.challenger3V6BatchOf G`
  (`Cryptix.CertiFRI.P3.ByteOracle.challengerOf .v6Batch G`), together with `AcceptG.PcsRunOf`,
  `WireBridgeG.ShardObligationsQG`, `WireBridgeG.BatchObligationsQG`, and
  `WireBridgeG.shardOkPinned_of_verifyShardG`.
* `Struct.PcsArgs.AcceptsG` and the transparent `Struct.PcsArgs.{colResG,openResG,betaResG,inp2G,
  qpwResG,indicesG,colWeightsG,openWeightsG,initBucketsG,queryLoopOnG}` abbreviations, plus
  `Struct.shardPcsArgsG`, `Struct.acceptsG_queryLoop`, and `Struct.bitListListLen_sampleQueryIndicesG`.
* `EntryBuffers.{sampleExtNG_bridge,commitPhaseLG,commitPhaseG_eq,pcsBetasG_bridge,pcsBetasG_sound,
  sampleQueryIndicesG_bridge,pcsAcceptsG_spec}` and the stream-fit buffer bounds
  `EntryBuffers.{pcsSize_of_streamsFitG,pcsBufferOk_of_streamsFitG,rangeSizes_of_streamsFitG}`.
* `CoreSpec.{pcsFriVerifyG_sound,verifyShardG_core_sound}` and `WireBridgeG.mmcsVerifyMultiG_len`.
* Every hash-free definition and lemma directly from `WireBridge.*` (schedule/arity/shape checks,
  `obsLogArities_*`, `finalMessageMulti_*`, `pcsBufferOkMulti`, `WeightsAgree`, `pcsLayoutOk`,
  `witnessBytesOk`, `pcsResultsMulti`, `multiArity_*`, `shardCanonicalScheduleOk`,
  `shardMirrorShapeOkMulti`, `shapeDegrees_of_claimsShapeOk_of_eq`).

Note that `WireBridge.ChalAgree` references the concrete oracle projections `PcsArgs.colRes`,
`openRes`, `betaRes`, and `indices`; this module therefore introduces the oracle-parametric
counterpart `ChalAgreeG` built directly over `Struct.PcsArgs.{colResG,openResG,betaResG,indicesG}`.
-/

set_option autoImplicit false

namespace WireBridgeG.PcsMulti

open StarkWire CompressWrapPure CompressWrapSpec CompressWrapPureG CompressWrapCoreSpecG WireBridge
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

/-! ## Section 1: Oracle-parametric PCS counts and sampled-index bounds -/

private theorem ite_nat_eq_one {c : Prop} [Decidable c] {t : Nat}
    (h : (if c then (0 : Nat) else t) = 1) : ¬ c ∧ t = 1 := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h
    cases h
  · rw [ite_eq_right hc] at h
    exact ⟨hc, h⟩

private theorem mem_le_sum : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.sum
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := mem_le_sum h
      omega

private theorem extGlListListToList_sibsAt_extract (t : Nat) :
    ∀ steps : CommitPhaseMultiStepList,
      extGlListListToList (sibsAt (extractStepSibs steps) t) =
        (commitStepListToList steps).map fun st => sibAt st.siblingValues t
  | .nil => rfl
  | .cons st rest => by
    simp only [extractStepSibs, sibsAt, extGlListListToList, commitStepListToList, List.map_cons,
      extGlListListToList_sibsAt_extract t rest]

private def mkPcsArgs (postZetaInput : ByteList) (stage1 stage2 qOpened : OpenedRound)
    (prepOpt : PreprocessedOpt) (opening : StarkWire.FriProof)
    (s1c s2c qc prepCommit : DigestBytesList) (prepIndices : OptIdxList)
    (logDegrees : NatList) (zeta : ExtGl)
    (logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat)
    (pinning : Nat) (z0 : ExtGl) : PcsArgs :=
  { postZetaInput, stage1, stage2, qOpened, prepOpt, opening, s1c, s2c, qc, prepCommit,
    prepIndices, logDegrees, zeta, logBlowup, logFinalPolyLen, maxLogArity, numQueries,
    commitPowBits, queryPowBits, pinning, z0 }

/-- An accepting `verifyCommitMultiG` run gives every commit-phase step one sibling row per query
index. -/
theorem verifyCommitMultiG_sibs (G : ByteOracleFn) :
    ∀ (steps : CommitPhaseMultiStepList) (comms : MerkleCapList) (rows : U64List3)
      (indices : BitListList) (logCur maxLogArity : Nat),
      verifyCommitMultiG G steps comms rows indices logCur maxLogArity = 1 →
      ∀ st ∈ commitStepListToList steps,
        extGlListListLen st.siblingValues = bitListListLen indices
  | .nil, _, _, _, _, _, _ => by simp [commitStepListToList]
  | .cons _ _, .nil, _, _, _, _, h => by simp [verifyCommitMultiG] at h
  | .cons st srest, .cons c crest, rows, indices, logCur, mla, h => by
    intro st' hst'
    unfold verifyCommitMultiG at h
    dsimp only at h
    obtain ⟨-, h⟩ := ite_nat_eq_one h
    obtain ⟨h2, h⟩ := ite_nat_eq_one h
    obtain ⟨-, h⟩ := ite_nat_eq_one h
    obtain ⟨-, h⟩ := ite_nat_eq_one h
    simp only [commitStepListToList, List.mem_cons] at hst'
    rcases hst' with rfl | hst'
    · simpa using h2
    · rw [verifyCommitMultiG_sibs G srest crest _ _ _ _ h st' hst', bitListListLen_dropIndexBits]

/-- Oracle-parameterized `WireBridge.pcsFriVerify_counts`: every input batch opening and every
commit-phase step of an accepted `pcsFriVerifyG G` run has `numQueries` entries. -/
theorem pcsFriVerifyG_counts (G : ByteOracleFn) {postZetaInput : ByteList}
    {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt}
    {opening : StarkWire.FriProof} {s1c s2c qc prepCommit : DigestBytesList}
    {prepIndices : OptIdxList} {logDegrees : NatList} {zeta : ExtGl}
    {logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat}
    {pinning : Nat} {z0 : ExtGl}
    (hok : pcsFriVerifyG G postZetaInput stage1 stage2 qOpened prepOpt opening
      s1c s2c qc prepCommit prepIndices logDegrees zeta
      logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits pinning z0 = 1) :
    (∀ o ∈ batchOpeningListToList opening.inputOpenings, u64List3Len o.openedValues = numQueries)
      ∧ ∀ st ∈ commitStepListToList opening.commitPhaseOpenings,
        extGlListListLen st.siblingValues = numQueries := by
  unfold pcsFriVerifyG at hok
  dsimp only at hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  set logGmax := sumNatList (extractStepArities opening.commitPhaseOpenings) +
    (logBlowup + logFinalPolyLen)
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  have hlen : ∀ st, bitListListLen (sampleQueryIndicesG G st numQueries logGmax) = numQueries :=
    fun st => Struct.bitListListLen_sampleQueryIndicesG G logGmax st numQueries
  cases hio : opening.inputOpenings with
  | nil => rw [hio] at hok; cases hok
  | cons boS1 io1 =>
  cases io1 with
  | nil => rw [hio] at hok; cases hok
  | cons boS2 io2 =>
  cases io2 with
  | nil => rw [hio] at hok; cases hok
  | cons boQ io3 =>
  rw [hio] at hok
  dsimp only at hok
  obtain ⟨hs1, hok⟩ := ite_nat_eq_one hok
  obtain ⟨hs2, hok⟩ := ite_nat_eq_one hok
  obtain ⟨hsq, hok⟩ := ite_nat_eq_one hok
  have l1 := (mmcsVerifyMultiG_len G (by simpa using hs1)).trans (hlen _)
  have l2 := (mmcsVerifyMultiG_len G (by simpa using hs2)).trans (hlen _)
  have l3 := (mmcsVerifyMultiG_len G (by simpa using hsq)).trans (hlen _)
  cases hpo : prepOpt with
  | noPreprocessed =>
    subst hpo
    cases io3 with
    | cons _ _ => simp at hok
    | nil =>
      dsimp only at hok
      obtain ⟨-, hok⟩ := ite_nat_eq_one hok
      obtain ⟨-, hv⟩ := ite_nat_eq_one hok
      refine ⟨fun o ho => ?_, fun st hst =>
        (verifyCommitMultiG_sibs G _ _ _ _ _ _ hv st hst).trans (hlen _)⟩
      simp only [batchOpeningListToList, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl <;> assumption
  | somePreprocessed round =>
    subst hpo
    cases io3 with
    | nil => simp at hok
    | cons boP io4 =>
    cases io4 with
    | cons _ _ => simp at hok
    | nil =>
      dsimp only at hok
      obtain ⟨hp0, hok⟩ := ite_nat_eq_one hok
      have l4 := (mmcsVerifyMultiG_len G (by simpa using hp0)).trans
        ((bitListListLen_dropIndexBits _ _).trans (hlen _))
      obtain ⟨-, hv⟩ := ite_nat_eq_one hok
      refine ⟨fun o ho => ?_, fun st hst =>
        (verifyCommitMultiG_sibs G _ _ _ _ _ _ hv st hst).trans (hlen _)⟩
      simp only [batchOpeningListToList, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl <;> assumption

/-- Oracle-parameterized `WireBridge.sampleIndices_v6`: `sampleIndices` returns `count` indices,
each strictly below `2 ^ bits`. -/
theorem sampleIndices_v6Of (G : ByteOracleFn) (bits : Nat) :
    ∀ (count : Nat) (st : Cryptix.CertiFRI.P3.ChallengerState),
      ((AcceptG.challenger3V6BatchOf G).sampleIndices bits count st).length = count ∧
        ∀ x ∈ (AcceptG.challenger3V6BatchOf G).sampleIndices bits count st, x < 2 ^ bits
  | 0, _ => ⟨rfl, fun _ h => by cases h⟩
  | count + 1, st => by
    rw [Challenger.sampleIndices]
    obtain ⟨hl, hlt⟩ := sampleIndices_v6Of G bits count
      ((AcceptG.challenger3V6BatchOf G).sampleBits st bits).2
    refine ⟨by rw [List.length_cons, hl], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.mod_lt _ (Nat.two_pow_pos bits)
    · exact hlt x hx

/-! ## Section 2: `WireBridge.ShapeChecksMulti` (oracle-tainted declarations) -/

/-- Oracle-parameterized `WireBridge.finalPolyLenOk_of_pcsFriVerify`. -/
theorem finalPolyLenOk_of_pcsFriVerifyG (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) :
    finalPolyLenOk a.logFinalPolyLen a.opening = true := by
  rw [finalPolyLenOk_spec, (EntryBuffers.pcsAcceptsG_spec G hacc).2.2.2.2.2.1, pow2NatExact_eq]

private theorem first_query_heightsG (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) (hnq : 0 < a.numQueries) :
    a.logDegrees ≠ .nil ∧
    (natListToList (heightsAll a.logDegrees a.logBlowup)).foldr max 0 = a.logGmax ∧
    (∀ ar ∈ natListToList (extractStepArities a.opening.commitPhaseOpenings),
      1 ≤ ar ∧ ar ≤ a.maxLogArity ∧ ar ≤ 3) ∧
    (natListToList (extractStepArities a.opening.commitPhaseOpenings)).sum +
        (a.logBlowup + a.logFinalPolyLen) = a.logGmax ∧
    ∀ ld ∈ natListToList a.logDegrees,
      a.logBlowup + a.logFinalPolyLen ≤ ld + a.logBlowup ∧ ld + a.logBlowup ≤ a.logGmax ∧
        ∃ r ≤ (natListToList (extractStepArities a.opening.commitPhaseOpenings)).length,
          ld + a.logBlowup +
            Fri.cumLogArity (natListToList (extractStepArities a.opening.commitPhaseOpenings)) r =
              a.logGmax := by
  obtain ⟨boS1, boS2, boQ, io3, p, -, -, hloop⟩ := Struct.acceptsG_queryLoop G hacc
  have hlen : bitListListLen (Struct.PcsArgs.indicesG G a) = a.numQueries :=
    Struct.bitListListLen_sampleQueryIndicesG G _ _ _
  have hq := queryLoop_nth (extractStepArities a.opening.commitPhaseOpenings)
    (Struct.PcsArgs.initBucketsG G a) a.heightInfos (Struct.PcsArgs.colWeightsG G a) a.stage1
    a.stage2 a.qOpened a.prepIndices a.logDegrees a.zeta a.logBlowup a.logGmax
    (a.logBlowup + a.logFinalPolyLen) a.maxLogArity (Struct.PcsArgs.betaResG G a).vals
    a.opening.finalPoly a.pinning a.z0 a.prepOpt (Struct.PcsArgs.indicesG G a) boS1.openedValues
    boS2.openedValues boQ.openedValues p (extractStepSibs a.opening.commitPhaseOpenings) hloop 0
    (by omega)
  exact verifyOneQuery_heights_spec hq

/-- `logDegrees` is nonempty whenever `pcsFriVerifyG G` accepts with at least one query. -/
theorem logDegrees_ne_nil_of_pcsFriVerifyG (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) (hnq : 0 < a.numQueries) : a.logDegrees ≠ .nil :=
  (first_query_heightsG G hacc hnq).1

/-- `treeDepthOkMulti` follows from an accepted `pcsFriVerifyG G` run with at least one query. -/
theorem treeDepthOkMulti_of_pcsFriVerifyG (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) (hnq : 0 < a.numQueries) :
    treeDepthOkMulti a.logDegrees a.logBlowup a.logFinalPolyLen a.opening = true :=
  beq_iff_eq.mpr (first_query_heightsG G hacc hnq).2.1

/-- Every matrix height of an accepted `pcsFriVerifyG G` run is at least
`p.logFinalHeight`. -/
theorem allHeightsGeFinal_argsG (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) (hnq : 0 < a.numQueries)
    {p : FriParams} {shape : Fri.ClaimShape}
    (hlb : p.logBlowup = a.logBlowup) (hfp : p.logFinalPolyLen = a.logFinalPolyLen)
    (hsh : ShapeDegrees a.logDegrees shape) :
    ∀ m ∈ shape.flatten, p.logFinalHeight ≤ m.logDegree + p.logBlowup := by
  intro m hm
  rw [FriParams.logFinalHeight, hlb, hfp]
  exact ((first_query_heightsG G hacc hnq).2.2.2.2 m.logDegree (hsh.1 m hm)).1

/-- Mirror-level version of `allHeightsGeFinal_argsG` on `a.logDegrees`. -/
theorem allHeightsGeFinal_of_pcsArgsG (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) (hnq : 0 < a.numQueries) :
    ∀ ld ∈ natListToList a.logDegrees, a.logBlowup + a.logFinalPolyLen ≤ ld + a.logBlowup :=
  fun ld hld => ((first_query_heightsG G hacc hnq).2.2.2.2 ld hld).1

/-- Oracle-parameterized `WireBridge.allHeightsGeFinal`. -/
theorem allHeightsGeFinalG (G : ByteOracleFn) {postZetaInput : ByteList}
    {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt}
    {opening : StarkWire.FriProof} {s1c s2c qc prepCommit : DigestBytesList}
    {prepIndices : OptIdxList} {logDegrees : NatList} {zeta : ExtGl}
    {logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat}
    {pinning : Nat} {z0 : ExtGl} {p : FriParams} {shape : Fri.ClaimShape}
    (hok : pcsFriVerifyG G postZetaInput stage1 stage2 qOpened prepOpt opening
      s1c s2c qc prepCommit prepIndices logDegrees zeta
      logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits pinning z0 = 1)
    (hnq : 0 < numQueries)
    (hlb : p.logBlowup = logBlowup) (hfp : p.logFinalPolyLen = logFinalPolyLen)
    (hsh : ShapeDegrees logDegrees shape) :
    ∀ m ∈ shape.flatten, p.logFinalHeight ≤ m.logDegree + p.logBlowup :=
  allHeightsGeFinal_argsG G
    (a := mkPcsArgs postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c qc prepCommit
      prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries
      commitPowBits queryPowBits pinning z0) hok hnq hlb hfp hsh

/-- `Fri.scheduleValid` directly from an accepted `pcsFriVerifyG G` run with `numQueries > 0`. -/
theorem scheduleValid_of_pcsFriVerifyG (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) (hnq : 0 < a.numQueries)
    {p : FriParams} {shape : Fri.ClaimShape}
    (hlb : p.logBlowup = a.logBlowup) (hfp : p.logFinalPolyLen = a.logFinalPolyLen)
    (hma : p.maxLogArity = a.maxLogArity) (hsh : ShapeDegrees a.logDegrees shape) :
    Fri.scheduleValid p shape (natListToList (extractStepArities a.opening.commitPhaseOpenings)) =
      true := by
  obtain ⟨-, hmax, hAb, hAs, hcov⟩ := first_query_heightsG G hacc hnq
  have hn : Fri.logMaxHeight p.logBlowup shape = a.logGmax := by
    rw [hlb, logMaxHeight_eq hsh, hmax]
  rw [scheduleValid_iff, hn, FriParams.logFinalHeight, hlb, hfp, hma]
  refine ⟨fun ar har => ⟨(hAb ar har).1, (hAb ar har).2.1⟩, hAs, fun m hm => ?_⟩
  exact (hcov m.logDegree (hsh.1 m hm)).2.2

/-- Every commit-phase step of an accepted `pcsFriVerifyG G` run with `numQueries > 0` passes
`stepsMultiOk`. -/
theorem stepsMultiOk_of_pcsFriVerifyG (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) (hnq : 0 < a.numQueries) :
    stepsMultiOk a.maxLogArity a.opening.commitPhaseOpenings = true := by
  rw [stepsMultiOk_spec]
  have hAb := (first_query_heightsG G hacc hnq).2.2.1
  obtain ⟨-, hcSt⟩ := pcsFriVerifyG_counts G hacc
  obtain ⟨boS1, boS2, boQ, io3, p, -, -, hloop⟩ := Struct.acceptsG_queryLoop G hacc
  have hlenIdx : bitListListLen (Struct.PcsArgs.indicesG G a) = a.numQueries :=
    Struct.bitListListLen_sampleQueryIndicesG G _ _ _
  intro st hst
  refine ⟨?_, fun s hs => ?_⟩
  · apply hAb st.logArity
    rw [natListToList_extractStepArities]
    exact List.mem_map.mpr ⟨st, hst, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hst
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hs
    have htq : t < a.numQueries := by
      rw [← hcSt _ hst, ← len_extGlListListToList]; exact ht
    have hq := queryLoop_nth (extractStepArities a.opening.commitPhaseOpenings)
      (Struct.PcsArgs.initBucketsG G a) a.heightInfos (Struct.PcsArgs.colWeightsG G a) a.stage1
      a.stage2 a.qOpened a.prepIndices a.logDegrees a.zeta a.logBlowup a.logGmax
      (a.logBlowup + a.logFinalPolyLen) a.maxLogArity (Struct.PcsArgs.betaResG G a).vals
      a.opening.finalPoly a.pinning a.z0 a.prepOpt (Struct.PcsArgs.indicesG G a) boS1.openedValues
      boS2.openedValues boQ.openedValues p (extractStepSibs a.opening.commitPhaseOpenings) hloop t
      (by omega)
    obtain ⟨-, -, b0, roRest, -, -, hvq, -⟩ := verifyOneQuery_spec hq
    have hlrel := (verifyQueryMulti_arities_and_roRest _ _ _ _ _ _ _ _ _ hvq).2.2.1
    rw [natListToList_extractStepArities, extGlListListToList_sibsAt_extract] at hlrel
    have hitem := LRel.getElem hlrel i (by simpa using hi) (by simpa using hi)
    simp only [List.getElem_map, sibAt_eq_getD, List.getD_eq_getElem _ _ ht] at hitem
    exact hitem

/-- All proof-level multi-arity shape checks follow from an accepted `pcsFriVerifyG G` run once
`numQueries > 0`, `maxLogArity ∈ {1, 2, 3}`, and `canonicalScheduleOk = true`. -/
theorem pcsFriVerifyG_shapeMulti (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) (hnq : 0 < a.numQueries)
    (hma1 : 1 ≤ a.maxLogArity) (hma3 : a.maxLogArity ≤ 3)
    (hc : canonicalScheduleOkProof a.logDegrees a.logBlowup a.logFinalPolyLen a.maxLogArity
      a.opening = true) :
    treeDepthOkMulti a.logDegrees a.logBlowup a.logFinalPolyLen a.opening = true ∧
    finalPolyLenOk a.logFinalPolyLen a.opening = true ∧
    foldScheduleOkMulti a.logDegrees a.logBlowup a.logFinalPolyLen a.maxLogArity
      a.opening = true ∧
    a.logDegrees ≠ .nil ∧
    ∀ ld ∈ natListToList a.logDegrees, a.logBlowup + a.logFinalPolyLen ≤ ld + a.logBlowup := by
  refine ⟨treeDepthOkMulti_of_pcsFriVerifyG G hacc hnq, finalPolyLenOk_of_pcsFriVerifyG G hacc, ?_,
    logDegrees_ne_nil_of_pcsFriVerifyG G hacc hnq,
    fun ld hld => ((first_query_heightsG G hacc hnq).2.2.2.2 ld hld).1⟩
  rw [foldScheduleOkMulti_spec]
  exact ⟨⟨hma1, hma3⟩, (EntryBuffers.pcsAcceptsG_spec G hacc).2.2.2.2.2.2,
    stepsMultiOk_of_pcsFriVerifyG G hacc hnq, hc⟩

/-- **`Cryptix.CertiFRI.Fri.shapeOkMultiArity` at `Fri.scheduleOfShape` from an accepted `pcsFriVerifyG G`
run**, parametric in `canonicalScheduleOk = true` and `claimsShapeOk = true`. -/
theorem friShapeOkMultiArity_of_pcsArgsG (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) (hnq0 : 0 < a.numQueries) (hma1 : 1 ≤ a.maxLogArity)
    (hc : canonicalScheduleOkProof a.logDegrees a.logBlowup a.logFinalPolyLen a.maxLogArity
      a.opening = true)
    {params : FriParams} {logDegreesArr : Array Nat} {claims : PcsClaims} {proof : PcsProof}
    (hF : FriRel a.opening proof)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hma : params.maxLogArity = a.maxLogArity) (hnq : params.numQueries = a.numQueries)
    (hLD : natListToList a.logDegrees = logDegreesArr.toList)
    (hcl : claimsShapeOk params logDegreesArr claims proof = true) :
    Fri.shapeOkMultiArity (F := Goldilocks) (Fri.scheduleOfShape params (Fri.claimShape claims))
      params (Fri.claimShape claims) (claims.map (·.commitment))
      (Fri.claimPoints claims) (Fri.claimValues claims) proof = true := by
  have hpcs := CoreSpec.pcsFriVerifyG_sound G hacc
  obtain ⟨hcIn, hcSt⟩ := pcsFriVerifyG_counts G hacc
  have hstM := (stepsMultiOk_spec _ _).mp (stepsMultiOk_of_pcsFriVerifyG G hacc hnq0)
  have hsd : ShapeDegrees a.logDegrees (Fri.claimShape claims) :=
    shapeDegrees_of_claimsShapeOk_of_eq hLD hcl
  simp only [claimsShapeOk, Bool.and_eq_true] at hcl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hflat⟩, hnp⟩, hpts⟩, hvals⟩, hio⟩, hrows⟩, -⟩, -⟩ := hcl
  have har : Fri.scheduleOfShape params (Fri.claimShape claims) =
      natListToList (extractStepArities a.opening.commitPhaseOpenings) :=
    arities_eq_scheduleOfShape hc hlb hfp hma hsd
  have hge := allHeightsGeFinal_argsG G hacc hnq0 hlb hfp hsd
  have hsv := scheduleValid_of_pcsFriVerifyG G hacc hnq0 hlb hfp hma hsd
  have htd := treeDepthOkMulti_of_pcsFriVerifyG G hacc hnq0
  have hn : Fri.logMaxHeight params.logBlowup (Fri.claimShape claims) = a.logGmax := by
    rw [hlb]; exact logMaxHeight_eq_proofLogGmax hsd htd
  have hgm33 := (EntryBuffers.pcsAcceptsG_spec G hacc).2.2.2.2.1
  have htwo : TwoAdicOps.twoAdicity (F := Goldilocks) = 32 := rfl
  obtain ⟨hFcaps, hFwit, hFio, hFsteps, hFfin, -⟩ := hF
  have hrLen : (Fri.scheduleOfShape params (Fri.claimShape claims)).length =
      proofNumRounds a.opening := by
    rw [har, length_extractStepArities, hpcs.commitOpen_count]; rfl
  have hcaps : proof.commitPhaseCommits.size = proofNumRounds a.opening := by
    rw [← Array.length_toList, ← hFcaps.length_eq, len_merkleCapListToList]; rfl
  have hwit : proof.commitPowWitnesses.size = proofNumRounds a.opening := by
    rw [← Array.length_toList, ← hFwit.length_eq, ← u64ListLen_eq, hpcs.commitPow_count]; rfl
  have hops : proof.commitPhaseOpenings.size = proofNumRounds a.opening := by
    rw [← Array.length_toList, ← hFsteps.length_eq, len_commitStepListToList,
      hpcs.commitOpen_count]; rfl
  have hfin : proof.finalPoly.size = params.finalPolyLen :=
    finalPolySize_of_finalPolyLenOk hFfin (finalPolyLenOk_of_pcsFriVerifyG G hacc) hfp
  unfold Fri.shapeOkMultiArity
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, hflat⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hpts⟩, hvals⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
    beq_iff_eq.mpr hfin⟩, hio⟩, ?_⟩
  · rw [bne_iff_ne, hnq]; omega
  · rw [bne_iff_ne, hma]; omega
  · rw [List.all_eq_true]
    intro x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨List.all_eq_true.mp hnp x hx, hge x hx⟩
  · exact decide_eq_true (by omega)
  · rw [har]; exact hsv
  · rw [beq_iff_eq]; simp [Fri.claimShape]
  · rw [beq_iff_eq, hcaps, hrLen]
  · rw [beq_iff_eq, hwit, hrLen]
  · rw [beq_iff_eq, hops, hrLen]
  · rw [List.all_eq_true]
    intro i hi
    have hiR : i < proofNumRounds a.opening := hrLen ▸ List.mem_range.mp hi
    have hiP : i < proof.commitPhaseOpenings.size := hops.symm ▸ hiR
    have hiM : i < (commitStepListToList a.opening.commitPhaseOpenings).length := by
      rw [hFsteps.length_eq, Array.length_toList]; exact hiP
    rw [Array.getElem?_eq_getElem hiP]
    dsimp only
    let st := (commitStepListToList a.opening.commitPhaseOpenings)[i]
    have hstMem : st ∈ commitStepListToList a.opening.commitPhaseOpenings := List.getElem_mem hiM
    have hsr : StepRel st proof.commitPhaseOpenings[i] :=
      LRel.getElem hFsteps i hiM (by simpa using hiP)
    have haI : (Fri.scheduleOfShape params (Fri.claimShape claims)).getD i 1 = st.logArity := by
      rw [har, natListToList_extractStepArities,
        List.getD_eq_getElem _ _ (by simpa using hiM), List.getElem_map]
    obtain ⟨hlaR, hsibR, -⟩ := hsr
    simp only [Bool.and_eq_true, beq_iff_eq, haI]
    refine ⟨⟨hlaR.symm, ?_⟩, ?_⟩
    · rw [← Array.length_toList, ← hsibR.length_eq, len_extGlListListToList, hcSt st hstMem, hnq]
    · rw [Array.all_eq_true]
      intro j hj
      obtain ⟨sib, hsibMem, hsibRel⟩ := pcs_lrel_mem hsibR (Array.getElem_mem_toList hj)
      rw [beq_iff_eq, ← Array.length_toList, ← hsibRel.length_eq, len_extGlListToList,
        (hstM st hstMem).2 sib hsibMem]
  · rw [List.all_eq_true]
    intro b hb
    have hb' := List.all_eq_true.mp hrows b hb
    cases hob : proof.inputOpenings[b]? with
    | none => rw [hob] at hb'; cases hb'
    | some o =>
      rw [hob] at hb'
      simp only [Bool.and_eq_true, beq_iff_eq]
      refine ⟨?_, hb'⟩
      obtain ⟨mo, hmo', hor⟩ := pcs_lrel_mem hFio
        (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hob))
      rw [← Array.length_toList, ← hor.1.length_eq, len_u64List3ToList, hcIn mo hmo', hnq]

/-! ## Section 3: `WireBridge.PcsTranscriptMulti` (oracle-tainted declarations) -/

/-- `WireBridge.pcsBufferOkMulti` reads only `observeAll`, so it expresses the exact same buffer
bound for `AcceptG.challenger3V6BatchOf G` under every oracle `G`. -/
theorem pcsBufferOkMulti_eq_true_iff_G (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState)
    (claims : PcsClaims) (arities : List Nat) (proof : PcsProof) :
    pcsBufferOkMulti s claims arities proof = true ↔
      ((AcceptG.challenger3V6BatchOf G).observeAll s
          ((claimValues claims).toList.map Observation.ext)).input.size
        + 24 * proof.finalPoly.size + 8 * arities.length + 80
          ≤ 1024 * 2 ^ 64 := by
  unfold pcsBufferOkMulti
  rw [challengerOf_observeAll_eq G, decide_eq_true_eq]

/-- The challenges of CertiFRI's multi-arity PCS run from `s` along schedule `arities` under
`ByteOracle.challengerOf .v6Batch G`. -/
abbrev pcsChallengesMultiG (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState)
    (params : FriParams) (claims : PcsClaims) (arities : List Nat) (proof : PcsProof) :
    TensorChallenges GoldilocksExt3 :=
  transcriptFromTensorMulti (AcceptG.challenger3V6BatchOf G) s params (claimShape claims)
    arities (claimValues claims) proof

theorem pcsChallengesMultiG_keyedDigest (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams)
    (claims : PcsClaims) (arities : List Nat) (proof : PcsProof) :
    pcsChallengesMultiG keyedDigest s params claims arities proof =
      pcsChallengesMulti s params claims arities proof :=
  rfl

/-- The challenges of CertiFRI's multi-arity PCS run under arbitrary `G` agree on the tensor
weights (`WireBridge.WeightsAgree`). -/
theorem pcsChallengesMultiG_weightsAgree (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState)
    (params : FriParams) (claims : PcsClaims) (arities : List Nat) (proof : PcsProof) :
    WeightsAgree params claims (pcsChallengesMultiG G s params claims arities proof) :=
  ⟨rfl, rfl⟩

/-- The query indices of `pcsChallengesMultiG G`: one per query, each in the first domain. -/
theorem pcsChallengesMultiG_indices (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState)
    (params : FriParams) (claims : PcsClaims) (arities : List Nat) (proof : PcsProof) :
    (pcsChallengesMultiG G s params claims arities proof).indices.size = params.numQueries ∧
      ∀ t, t < params.numQueries →
        (pcsChallengesMultiG G s params claims arities proof).indices.getD t 0 <
          2 ^ logMaxHeight params.logBlowup (claimShape claims) := by
  obtain ⟨st, hst⟩ : ∃ st, (pcsChallengesMultiG G s params claims arities proof).indices =
      ((AcceptG.challenger3V6BatchOf G).sampleIndices
        (logMaxHeight params.logBlowup (claimShape claims)) params.numQueries st).toArray :=
    ⟨_, rfl⟩
  obtain ⟨hl, hlt⟩ := sampleIndices_v6Of G (logMaxHeight params.logBlowup (claimShape claims))
    params.numQueries st
  rw [hst]
  refine ⟨by rw [List.size_toArray, hl], fun t ht => ?_⟩
  exact hlt _ (getD_toArray_mem (hl.symm ▸ ht))

/-- On the binary schedule `List.replicate (numRounds params (claimShape claims)) 1`,
`pcsChallengesMultiG G` equals `AcceptG.pcsChallengesOf G` (and `EntryBuffers.pcsChallengesG G`). -/
theorem pcsChallengesMultiG_replicate_one (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState)
    (params : FriParams) (claims : PcsClaims) (proof : PcsProof) :
    pcsChallengesMultiG G s params claims (List.replicate (numRounds params (claimShape claims)) 1)
        proof =
      AcceptG.pcsChallengesOf G s params claims proof := by
  simp only [pcsChallengesMultiG, AcceptG.pcsChallengesOf, AcceptG.challenger3V6BatchOf,
    transcriptFromTensorMulti, transcriptFromTensor, transcriptTailTensorMulti,
    transcriptTailTensor, List.length_replicate, finalMessageMulti_replicate_one]

/-- **Commit phase at `arities.length` rounds (arbitrary `G`)**: connects `pcsBetasG G` directly to
CertiFRI's `commitPhase ... arities.length`, reusing `EntryBuffers.pcsBetasG_bridge` and
`EntryBuffers.commitPhaseG_eq`. -/
theorem commitPhaseG_bridge_arities (G : ByteOracleFn) {bits : Nat} (hbits : bits ≤ 32)
    {comms : MerkleCapList} {ws : U64List}
    {commits : Array Digest} {witnesses : Array Goldilocks} {arities : List Nat}
    {input o : ByteList} {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hrel : ChallengerRel { input := input, output := o } s)
    (hc : LRel CapRel (merkleCapListToList comms) commits.toList)
    (hw : WordsRel ws witnesses)
    (hv : AllValid (u64ListToList ws))
    (hR : arities.length = merkleCapListLen comms)
    (hsz : byteListLen input + 40 ≤ 1024 * 2 ^ 64)
    (hok : (pcsBetasG G input comms ws bits).ok = 1) :
    let cp := commitPhase (AcceptG.challenger3V6BatchOf G) bits commits witnesses arities.length s
    cp.2.1 = true ∧
      LRel ExtRel (extGlListToList (pcsBetasG G input comms ws bits).vals) cp.1.toList ∧
      (∃ o', ChallengerRel
        { input := (pcsBetasG G input comms ws bits).state.input, output := o' } cp.2.2) ∧
      byteListLen (pcsBetasG G input comms ws bits).state.input ≤ max (byteListLen input) 32 := by
  obtain ⟨hbT, hbV, ⟨o', hrelB⟩, hbL⟩ := EntryBuffers.pcsBetasG_bridge G bits hbits comms ws
    commits.toList witnesses.toList input o s hrel hc hw hv hsz hok
  have hcsz : commits.size = merkleCapListLen comms := by
    rw [← Array.length_toList, ← hc.length_eq, len_merkleCapListToList]
  have hwsz : witnesses.size = merkleCapListLen comms := by
    rw [← Array.length_toList, ← hw.length_eq, ← u64ListLen_eq,
      (EntryBuffers.pcsBetasG_sound G _ _ _ _ hok).1]
  have hcp := EntryBuffers.commitPhaseG_eq G bits commits witnesses arities.length s
    (by omega) (by omega)
  rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)] at hcp
  dsimp only [AcceptG.challenger3V6BatchOf]
  rw [hcp]
  exact ⟨hbT, by simpa using hbV, ⟨o', hrelB⟩, hbL⟩

/-- **Final message and log-arities (arbitrary `G`)**: from related post-commit states, absorbing
the mirror's `finalPoly` and `commitPhaseOpenings` log-arities yields `ChallengerRel` with
CertiFRI's `observeAll` of `finalMessageMulti arities fp`. -/
theorem finalMessageMultiG_bridge (G : ByteOracleFn) {input o : ByteList}
    {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hrel : ChallengerRel { input := input, output := o } s)
    {mfp : ExtGlList} {fp : Array GoldilocksExt3} (hfp : ExtListRel mfp fp)
    (hfpne : fp.size ≠ 0)
    {steps : CommitPhaseMultiStepList} {arities : List Nat}
    (har : natListToList (extractStepArities steps) = arities)
    (hb : ∀ a ∈ arities, a < 2 ^ 32)
    (hsz : byteListLen input + 24 * fp.size + 8 * arities.length ≤ 1024 * 2 ^ 64) :
    ChallengerRel
      { input := obsLogArities (byteListAppend input (extRowOnto mfp .nil)) steps
        output := .nil }
      ((AcceptG.challenger3V6BatchOf G).observeAll s (finalMessageMulti arities fp)) := by
  have hs' := challengerOf_observeAll_ne_nil G s _ (finalMessageMulti_ne_nil arities hfpne)
  have hBsz := rel_size hrel
  dsimp only at hBsz
  have habs := challengerRel_absorb hrel (obs3ListBytes
    (finalMessageMulti arities fp : List (Observation Goldilocks GoldilocksExt3 Digest))) (by
      rw [observeBytes_size, finalMessageMulti_size hb fp, hBsz]
      omega)
  rw [← hs'] at habs
  have hinp : obsLogArities (byteListAppend input (extRowOnto mfp .nil)) steps =
      byteListAppend input (ofUInt8List (obs3ListBytes
        (finalMessageMulti arities fp)).data.toList) := by
    rw [obsLogArities_arities _ har hb, show (ByteList.nil) = ofUInt8List [] from rfl,
      onto_extRow _ _ _ hfp, byteListAppend_assoc, ← ofUInt8List_append,
      finalMessageMulti_bytes hb fp, List.append_nil]
  rw [hinp]
  exact habs

/-- Oracle-parameterized `WireBridge.ChalAgree`: CertiFRI tensor challenges matching the column,
opening, and folding challenges and query index bits drawn by `pcsFriVerifyG G`. -/
structure ChalAgreeG (G : ByteOracleFn) (a : PcsArgs)
    (ch : TensorChallenges GoldilocksExt3) : Prop where
  col : LRel ExtRel (extGlListToList (Struct.PcsArgs.colResG G a).vals)
    ch.schedule.colChallenges.toList
  open_ : LRel ExtRel (extGlListToList (Struct.PcsArgs.openResG G a).vals)
    ch.schedule.openChallenges.toList
  betas : LRel ExtRel (extGlListToList (Struct.PcsArgs.betaResG G a).vals) ch.betas.toList
  indices : LRel (fun bits i => bitsToNum bits = i) (bitListListToList (Struct.PcsArgs.indicesG G a))
    ch.indices.toList
  valid : ValidQueryIndices a.logGmax (Struct.PcsArgs.indicesG G a)

theorem chalAgreeG_keyedDigest_iff (a : PcsArgs) (ch : TensorChallenges GoldilocksExt3) :
    ChalAgreeG keyedDigest a ch ↔ ChalAgree a ch := by
  have hc : Struct.PcsArgs.colResG keyedDigest a = a.colRes := EntryBuffers.pcsColResG_keyedDigest a
  have ho : Struct.PcsArgs.openResG keyedDigest a = a.openRes :=
    EntryBuffers.pcsOpenResG_keyedDigest a
  have hb : Struct.PcsArgs.betaResG keyedDigest a = a.betaRes :=
    EntryBuffers.pcsBetaResG_keyedDigest a
  have hi : Struct.PcsArgs.indicesG keyedDigest a = a.indices :=
    EntryBuffers.pcsIndicesG_keyedDigest a
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    rw [hc] at h1; rw [ho] at h2; rw [hb] at h3; rw [hi] at h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨hc.symm ▸ h1, ho.symm ▸ h2, hb.symm ▸ h3, hi.symm ▸ h4, hi.symm ▸ h5⟩

/-- **The multi-arity opening proof's transcript, mirror against CertiFRI (arbitrary `G`).** From
related states after `ζ`, an accepted `pcsFriVerifyG G` run reproduces `pcsChallengesMultiG G`:
every proof-of-work check passes, the column, opening, and folding challenges match the mirror's,
and the query indices are the values of the mirror's index bits. -/
theorem pcsChallengesMultiG_bridge (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {claims : PcsClaims} {arities : List Nat} {proof : PcsProof}
    (hF : FriRel a.opening proof)
    (hobs : a.obs = ofUInt8List
      (obs3ListBytes ((claimValues claims).toList.map Observation.ext)).data.toList)
    (hne : (claimValues claims).size ≠ 0)
    (hkc : CompressWrapPure.tensorNumChallenges a.maxW =
      Fri.tensorNumChallenges (maxWidth (claimShape claims)))
    (hko : CompressWrapPure.tensorNumChallenges a.maxOpen =
      Fri.tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)))
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    (hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hnq : params.numQueries = a.numQueries)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (hvw : AllValid (u64ListToList a.opening.commitPowWitnesses))
    (hvq : ValidU64Bytes a.opening.queryPowWitness)
    (hsz : ((AcceptG.challenger3V6BatchOf G).observeAll s
        ((claimValues claims).toList.map Observation.ext)).input.size
      + 24 * proof.finalPoly.size + 8 * arities.length + 80
        ≤ 1024 * 2 ^ 64) :
    (pcsChallengesMultiG G s params claims arities proof).powOk = true ∧
      LRel ExtRel (extGlListToList (Struct.PcsArgs.colResG G a).vals)
        (pcsChallengesMultiG G s params claims arities proof).schedule.colChallenges.toList ∧
      LRel ExtRel (extGlListToList (Struct.PcsArgs.openResG G a).vals)
        (pcsChallengesMultiG G s params claims arities proof).schedule.openChallenges.toList ∧
      LRel ExtRel (extGlListToList (Struct.PcsArgs.betaResG G a).vals)
        (pcsChallengesMultiG G s params claims arities proof).betas.toList ∧
      LRel (fun bits i => bitsToNum bits = i) (bitListListToList (Struct.PcsArgs.indicesG G a))
        (pcsChallengesMultiG G s params claims arities proof).indices.toList ∧
      ValidQueryIndices a.logGmax (Struct.PcsArgs.indicesG G a) := by
  obtain ⟨hc1, ho1, hb1, hq1, hg33, hfpl, hcs⟩ := EntryBuffers.pcsAcceptsG_spec G hacc
  obtain ⟨hFc, hFw, -, -, hFfp, hFq⟩ := hF
  have hR : arities.length = merkleCapListLen a.opening.commitPhaseCommits := by
    rw [← har, extractStepArities_length, hcs]
  have hlt32 : ∀ x ∈ arities, x < 2 ^ 32 := by
    intro x hx
    have hgm := a.logGmax_eq_of_arities har
    have := mem_le_sum hx
    omega
  set C := AcceptG.challenger3V6BatchOf G
  have hvne : (claimValues claims).toList.map Observation.ext ≠
      ([] : List (Observation Goldilocks GoldilocksExt3 Digest)) := by
    intro h
    apply hne
    have := congrArg List.length h
    simpa using this
  set s1 := C.observeAll s ((claimValues claims).toList.map Observation.ext)
  have hs1' : s1 = s.observeBytes (obs3ListBytes ((claimValues claims).toList.map
      Observation.ext)) := challengerOf_observeAll_ne_nil G s _ hvne
  have hrel1 : ChallengerRel { input := byteListAppend a.postZetaInput a.obs, output := .nil } s1 := by
    have := challengerRel_absorb hrel (obs3ListBytes ((claimValues claims).toList.map
      Observation.ext)) (by rw [← hs1']; omega)
    rw [← hs1', ← hobs] at this
    exact this
  have hsz1 := rel_size hrel1
  dsimp only at hsz1
  obtain ⟨hcolV, hrelC, hcolL⟩ := EntryBuffers.sampleExtNG_bridge G
    (CompressWrapPure.tensorNumChallenges a.maxW)
    { input := byteListAppend a.postZetaInput a.obs, output := .nil } s1 hrel1 (Or.inl rfl) hc1
  rw [show sampleExtMany C (CompressWrapPure.tensorNumChallenges a.maxW) s1 =
    sampleExtMany C (Fri.tensorNumChallenges (maxWidth (claimShape claims))) s1
    by rw [hkc]] at hcolV hrelC
  set s1c := (sampleExtMany C (Fri.tensorNumChallenges (maxWidth (claimShape claims))) s1).2
  have hcolO : (Struct.PcsArgs.colResG G a).state.output = .nil ∨
      byteListLen (Struct.PcsArgs.colResG G a).state.input = 32 := by
    rcases hcolL with ⟨-, h⟩ | h
    · left; exact (congrArg CompressWrapPure.ChallengerState.output h).trans rfl
    · right; exact h
  have hcolLen : byteListLen (Struct.PcsArgs.colResG G a).state.input ≤ s1.input.size + 32 := by
    rcases hcolL with ⟨-, h⟩ | h
    · have : (Struct.PcsArgs.colResG G a).state.input = byteListAppend a.postZetaInput a.obs :=
        congrArg CompressWrapPure.ChallengerState.input h
      rw [this, ← hsz1]; omega
    · have : byteListLen (Struct.PcsArgs.colResG G a).state.input = 32 := h
      omega
  obtain ⟨hopV, hrelO, hopL⟩ := EntryBuffers.sampleExtNG_bridge G
    (CompressWrapPure.tensorNumChallenges a.maxOpen)
    (Struct.PcsArgs.colResG G a).state s1c hrelC hcolO ho1
  rw [show sampleExtMany C (CompressWrapPure.tensorNumChallenges a.maxOpen) s1c =
    sampleExtMany C
      (Fri.tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims))) s1c
    by rw [hko]] at hopV hrelO
  set s2 := (sampleExtMany C
    (Fri.tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims))) s1c).2
  have hopLen : byteListLen (Struct.PcsArgs.openResG G a).state.input ≤ s1.input.size + 32 := by
    rcases hopL with ⟨-, h⟩ | h
    · have : (Struct.PcsArgs.openResG G a).state.input = (Struct.PcsArgs.colResG G a).state.input :=
        congrArg CompressWrapPure.ChallengerState.input h
      rw [this]; exact hcolLen
    · have : byteListLen (Struct.PcsArgs.openResG G a).state.input = 32 := h
      omega
  have hopLen' : byteListLen (Struct.PcsArgs.openResG G a).state.input + 40 ≤ 1024 * 2 ^ 64 := by
    omega
  obtain ⟨hbT, hbV, ⟨o2, hrelB⟩, hbL⟩ := commitPhaseG_bridge_arities G hcb32 hrelO hFc hFw hvw hR
    hopLen' hb1
  change byteListLen (Struct.PcsArgs.betaResG G a).state.input ≤
    max (byteListLen (Struct.PcsArgs.openResG G a).state.input) 32 at hbL
  set cp := commitPhase C a.commitPowBits proof.commitPhaseCommits proof.commitPowWitnesses
    arities.length s2
  have hfpne : proof.finalPoly.size ≠ 0 := by
    have := hFfp.length_eq
    rw [len_extGlListToList, hfpl, Array.length_toList] at this
    have := pow2NatExact_pos a.logFinalPolyLen
    omega
  have hBsz : byteListLen (Struct.PcsArgs.betaResG G a).state.input ≤ s1.input.size + 32 := by
    omega
  set s3 := C.observeAll cp.2.2 (finalMessageMulti arities proof.finalPoly) with hs3
  have hrel3 : ChallengerRel { input := Struct.PcsArgs.inp2G G a, output := .nil } s3 :=
    finalMessageMultiG_bridge G (s := cp.2.2) hrelB hFfp hfpne har hlt32
      (show byteListLen (Struct.PcsArgs.betaResG G a).state.input + 24 * proof.finalPoly.size +
          8 * arities.length ≤ 1024 * 2 ^ 64 by omega)
  have hCsz : cp.2.2.input.size = byteListLen (Struct.PcsArgs.betaResG G a).state.input := by
    have := rel_size hrelB; exact this
  have hs3sz : s3.input.size = cp.2.2.input.size + 24 * proof.finalPoly.size + 8 * arities.length := by
    have hs3' := challengerOf_observeAll_ne_nil G cp.2.2 _ (finalMessageMulti_ne_nil arities hfpne)
    rw [hs3]
    change (ByteOracle.challengerOf .v6Batch G).observeAll _ _ = _ at hs3'
    rw [hs3', observeBytes_size, finalMessageMulti_size hlt32]
    omega
  obtain ⟨hpowT, hrelQ, -, -⟩ := pcsCheckWitnessG_bridge G hrel3 hqb32 hFq hvq (by omega) hq1
  obtain ⟨hidx, hvalid⟩ := EntryBuffers.sampleQueryIndicesG_bridge G a.logGmax (by omega)
    a.numQueries (Struct.PcsArgs.qpwResG G a).state
    (C.checkWitness s3 a.queryPowBits proof.queryPowWitness).2 hrelQ
  have hch : pcsChallengesMultiG G s params claims arities proof =
      { schedule := (TensorSchedule.sample C s1 (maxWidth (claimShape claims))
          (maxOpeningsPerHeight params.logBlowup (claimShape claims))).1
        betas := (commitPhase C params.commitPowBits proof.commitPhaseCommits
          proof.commitPowWitnesses arities.length s2).1
        powOk := (commitPhase C params.commitPowBits proof.commitPhaseCommits
          proof.commitPowWitnesses arities.length s2).2.1 &&
          (C.checkWitness (C.observeAll
            (commitPhase C params.commitPowBits proof.commitPhaseCommits
              proof.commitPowWitnesses arities.length s2).2.2
            (finalMessageMulti arities proof.finalPoly))
            params.queryPowBits proof.queryPowWitness).1
        indices := (C.sampleIndices
          (logMaxHeight params.logBlowup (claimShape claims)) params.numQueries
          (C.checkWitness (C.observeAll
            (commitPhase C params.commitPowBits proof.commitPhaseCommits
              proof.commitPowWitnesses arities.length s2).2.2
            (finalMessageMulti arities proof.finalPoly))
            params.queryPowBits proof.queryPowWitness).2).toArray } := rfl
  rw [hch, hcb, hqb, hnq, hn]
  refine ⟨?_, hcolV, hopV, hbV, ?_, hvalid⟩
  · change (cp.2.1 && (C.checkWitness s3 a.queryPowBits proof.queryPowWitness).1) = true
    rw [hbT, hpowT]; rfl
  · show LRel _ (bitListListToList (Struct.PcsArgs.indicesG G a))
      (C.sampleIndices a.logGmax a.numQueries
        (C.checkWitness s3 a.queryPowBits proof.queryPowWitness).2).toArray.toList
    rw [List.toList_toArray]
    exact hidx

/-- **The challenges of an accepted `pcsFriVerifyG G` run agree with `pcsChallengesMultiG G`**,
discharging the challenge counts, observation bytes, witness bytes, and buffer bound from the
runnable checks `tensorCapOk`, `pcsLayoutOk`, `witnessBytesOk`, and `pcsBufferOkMulti`. -/
theorem pcsChallengesMultiG_agree (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {claims : PcsClaims} {arities : List Nat} {proof : PcsProof}
    (hF : FriRel a.opening proof)
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    (hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax)
    (hnq : params.numQueries = a.numQueries)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (htc : tensorCapOk params (claimShape claims) = true)
    (hlay : pcsLayoutOk a params claims = true) (hwb : witnessBytesOk a.opening = true)
    (hbuf : pcsBufferOkMulti s claims arities proof = true) :
    (pcsChallengesMultiG G s params claims arities proof).powOk = true ∧
      ChalAgreeG G a (pcsChallengesMultiG G s params claims arities proof) := by
  simp only [pcsLayoutOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    beq_iff_eq] at hlay
  obtain ⟨⟨⟨hobs, hvne⟩, hW⟩, hO⟩ := hlay
  simp only [tensorCapOk, defaultTensorChallengeCap, Bool.and_eq_true, decide_eq_true_eq] at htc
  have hkc : CompressWrapPure.tensorNumChallenges a.maxW =
      Fri.tensorNumChallenges (maxWidth (claimShape claims)) := by
    rw [hW]
    exact tensorNumChallenges_eq (le_of_tensorNumChallenges_le (le_trans (Nat.le_add_right _ _)
      (of_decide_eq_true htc.2)))
  have hko : CompressWrapPure.tensorNumChallenges a.maxOpen =
      Fri.tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)) := by
    rw [hO]
    exact tensorNumChallenges_eq (le_of_tensorNumChallenges_le (le_trans (Nat.le_add_left _ _)
      (of_decide_eq_true htc.2)))
  obtain ⟨hwv, hqv⟩ := witnessBytesOk_spec hwb
  obtain ⟨hpow, hcol, hopen, hbet, hidx, hval⟩ := pcsChallengesMultiG_bridge G hacc hrel hF hobs
    hvne hkc hko har hn hcb hqb hnq hcb32 hqb32 hwv hqv
    ((pcsBufferOkMulti_eq_true_iff_G G s claims arities proof).mp hbuf)
  exact ⟨hpow, ⟨hcol, hopen, hbet, hidx, hval⟩⟩

/-- Convenience specialization of `pcsChallengesMultiG_agree` when `scheduleValid` and the binary
buffer check `pcsBufferOk` are in hand. -/
theorem pcsChallengesMultiG_agree_of_schedule (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {claims : PcsClaims} {arities : List Nat} {proof : PcsProof}
    (hF : FriRel a.opening proof)
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    (hv : scheduleValid params (claimShape claims) arities = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hnq : params.numQueries = a.numQueries)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (htc : tensorCapOk params (claimShape claims) = true)
    (hlay : pcsLayoutOk a params claims = true) (hwb : witnessBytesOk a.opening = true)
    (hbuf : pcsBufferOk s params claims proof = true) :
    (pcsChallengesMultiG G s params claims arities proof).powOk = true ∧
      ChalAgreeG G a (pcsChallengesMultiG G s params claims arities proof) :=
  pcsChallengesMultiG_agree G hacc hrel hF har
    (a.logMaxHeight_eq_logGmax_of_scheduleValid har hlb hfp hv)
    hnq hcb hqb hcb32 hqb32 htc hlay hwb (pcsBufferOkMulti_of_scheduleValid hbuf hv)

/-! ### Multi-arity stream-fit buffer bounds (arbitrary `G`) -/

/-- `EntryBuffers.shardInputG` and `WireBridgeG.shardStateG` are definitionally equal. -/
theorem shardInputG_eq_shardStateG (G : ByteOracleFn) (k : Key) (S : System Goldilocks Digest)
    (a : PinnedBatch) (i : Nat) :
    EntryBuffers.shardInputG G k S a i = WireBridgeG.shardStateG G k S a i :=
  rfl

/-- `EntryBuffers.shardClaimsG` and `WireBridgeG.shardClaimsG` are definitionally equal. -/
theorem shardClaimsG_eq_accept (G : ByteOracleFn) (k : Key) (S : System Goldilocks Digest)
    (a : PinnedBatch) (i : Nat) (p : Wire.ShardProof) :
    EntryBuffers.shardClaimsG G k S a i p = WireBridgeG.shardClaimsG G k S a i p :=
  rfl

/-- Multi-arity counterpart of `EntryBuffers.pcsSize_of_streamsFitG` for any schedule of length at
most `numRounds`. -/
theorem pcsSizeMulti_of_streamsFitG (G : ByteOracleFn) {kb b : ByteArray}
    {publicClaims : StarkWire.ByteList} {k : Key} {S : System Goldilocks Digest} {a : PinnedBatch}
    {p : Wire.ShardProof} (i : Nat)
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (ha : decodeBatchPinned b = some a) (hp : p ∈ a.batch.proofs)
    (hf : VerifierEntries.streamsFit (ofBytes kb.data.toList) publicClaims
      (ofBytes b.data.toList) = true)
    (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) (hw : widthsUniform claims = true)
    (ht : tensorCapOk S.fri (claimShape claims) = true)
    {arities : List Nat} (hle : arities.length ≤ numRounds S.fri (claimShape claims)) :
    ((AcceptG.challenger3V6BatchOf G).observeAll
        (mainChallenges (AcceptG.challenger3V6BatchOf G) (EntryBuffers.shardInputG G k S a i)
          p).state
        ((claimValues claims).toList.map Observation.ext)).input.size
      + 24 * p.openingProof.finalPoly.size + 8 * arities.length + 80 ≤ 1024 * 2 ^ 64 := by
  have h := EntryBuffers.pcsSize_of_streamsFitG G i hk hs ha hp hf claims hw ht
  dsimp only [AcceptG.challenger3V6BatchOf]
  omega

/-- Multi-arity counterpart of `EntryBuffers.pcsBufferOk_of_streamsFitG` for any schedule of length
at most `numRounds`. -/
theorem pcsBufferOkMulti_of_streamsFitG (G : ByteOracleFn) {qlog : Circuit Goldilocks → Nat}
    {kb b : ByteArray} {publicClaims : StarkWire.ByteList} {k : Key}
    {S : System Goldilocks Digest} {a : PinnedBatch} {p : Wire.ShardProof} {i : Nat}
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (ha : decodeBatchPinned b = some a) (hp : a.batch.proofs[i]? = some p)
    (hf : VerifierEntries.streamsFit (ofBytes kb.data.toList) publicClaims
      (ofBytes b.data.toList) = true)
    (hshape : shapeOkWith qlog S p = true) (hfixed : S.FixedOk)
    (hpins : shardPinsOk S p.active (a.pinned.getD i #[]) = true)
    (ht : tensorCapOk S.fri (claimShape (WireBridgeG.shardClaimsG G k S a i p)) = true)
    {arities : List Nat}
    (hle : arities.length ≤
      numRounds S.fri (claimShape (WireBridgeG.shardClaimsG G k S a i p))) :
    pcsBufferOkMulti
      (mainChallenges (AcceptG.challenger3V6BatchOf G) (WireBridgeG.shardStateG G k S a i) p).state
      (WireBridgeG.shardClaimsG G k S a i p) arities p.openingProof = true :=
  pcsBufferOkMulti_of_le_numRounds
    (EntryBuffers.pcsBufferOk_of_streamsFitG G hk hs ha hp hf hshape hfixed hpins ht) hle

/-- `pcsBufferOkMulti` for the canonical schedule `scheduleOfShape` from `streamsFit` (arbitrary
`G`). -/
theorem pcsBufferOkMulti_scheduleOfShape_of_streamsFitG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat} {kb b : ByteArray} {publicClaims : StarkWire.ByteList}
    {k : Key} {S : System Goldilocks Digest} {a : PinnedBatch} {p : Wire.ShardProof} {i : Nat}
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (ha : decodeBatchPinned b = some a) (hp : a.batch.proofs[i]? = some p)
    (hf : VerifierEntries.streamsFit (ofBytes kb.data.toList) publicClaims
      (ofBytes b.data.toList) = true)
    (hshape : shapeOkWith qlog S p = true) (hfixed : S.FixedOk)
    (hpins : shardPinsOk S p.active (a.pinned.getD i #[]) = true)
    (ht : tensorCapOk S.fri (claimShape (WireBridgeG.shardClaimsG G k S a i p)) = true) :
    pcsBufferOkMulti
      (mainChallenges (AcceptG.challenger3V6BatchOf G) (WireBridgeG.shardStateG G k S a i) p).state
      (WireBridgeG.shardClaimsG G k S a i p)
      (scheduleOfShape S.fri (claimShape (WireBridgeG.shardClaimsG G k S a i p)))
      p.openingProof = true :=
  pcsBufferOkMulti_of_scheduleOfShape
    (EntryBuffers.pcsBufferOk_of_streamsFitG G hk hs ha hp hf hshape hfixed hpins ht)

/-- Multi-arity counterpart of `EntryBuffers.rangeSizes_of_streamsFitG` for any schedule of length
at most `numRounds`. -/
theorem rangeSizesMulti_of_streamsFitG (G : ByteOracleFn) {qlog : Circuit Goldilocks → Nat}
    {kb : ByteArray} {preBytes shardBytes : List UInt8} {k : Key}
    {S : System Goldilocks Digest} {a : PinnedBatch} {p : Wire.ShardProof} (i : Nat)
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (hr : WireBridge.TranscriptBuffers.RangeWire preBytes shardBytes a) (hp : p ∈ a.batch.proofs)
    (hf : VerifierEntries.streamsFit (ofBytes kb.data.toList) (ofBytes preBytes)
      (ofBytes shardBytes) = true)
    (hshape : shapeOkWith qlog S p = true) (hfixed : S.FixedOk)
    (hpins : shardPinsOk S p.active (a.pinned.getD i #[]) = true)
    (ht : tensorCapOk S.fri (claimShape (WireBridgeG.shardClaimsG G k S a i p)) = true)
    {arities : List Nat}
    (hle : arities.length ≤
      numRounds S.fri (claimShape (WireBridgeG.shardClaimsG G k S a i p))) :
    ((AcceptG.challenger3V6BatchOf G).observeAll (v6BatchInit k)
        (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64 ∧
      (EntryBuffers.afterPinsG G k S a).input.size ≤ 1024 * 2 ^ 64 ∧
      ((AcceptG.challenger3V6BatchOf G).observeAll (EntryBuffers.shardInputG G k S a i)
        (secondMessage p)).input.size ≤ 1024 * 2 ^ 64 ∧
      pcsBufferOkMulti
        (mainChallenges (AcceptG.challenger3V6BatchOf G) (WireBridgeG.shardStateG G k S a i)
          p).state
        (WireBridgeG.shardClaimsG G k S a i p) arities p.openingProof = true := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    EntryBuffers.rangeSizes_of_streamsFitG G i hk hs hr hp hf hshape hfixed hpins ht
  exact ⟨h1, h2, h3, pcsBufferOkMulti_of_le_numRounds h4 hle⟩

/-- `rangeSizesMulti_of_streamsFitG` instantiated at the canonical schedule `scheduleOfShape`. -/
theorem rangeSizesMulti_scheduleOfShape_of_streamsFitG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat} {kb : ByteArray} {preBytes shardBytes : List UInt8}
    {k : Key} {S : System Goldilocks Digest} {a : PinnedBatch} {p : Wire.ShardProof} (i : Nat)
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (hr : WireBridge.TranscriptBuffers.RangeWire preBytes shardBytes a) (hp : p ∈ a.batch.proofs)
    (hf : VerifierEntries.streamsFit (ofBytes kb.data.toList) (ofBytes preBytes)
      (ofBytes shardBytes) = true)
    (hshape : shapeOkWith qlog S p = true) (hfixed : S.FixedOk)
    (hpins : shardPinsOk S p.active (a.pinned.getD i #[]) = true)
    (ht : tensorCapOk S.fri (claimShape (WireBridgeG.shardClaimsG G k S a i p)) = true) :
    ((AcceptG.challenger3V6BatchOf G).observeAll (v6BatchInit k)
        (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64 ∧
      (EntryBuffers.afterPinsG G k S a).input.size ≤ 1024 * 2 ^ 64 ∧
      ((AcceptG.challenger3V6BatchOf G).observeAll (EntryBuffers.shardInputG G k S a i)
        (secondMessage p)).input.size ≤ 1024 * 2 ^ 64 ∧
      pcsBufferOkMulti
        (mainChallenges (AcceptG.challenger3V6BatchOf G) (WireBridgeG.shardStateG G k S a i)
          p).state
        (WireBridgeG.shardClaimsG G k S a i p)
        (scheduleOfShape S.fri (claimShape (WireBridgeG.shardClaimsG G k S a i p)))
        p.openingProof = true :=
  rangeSizesMulti_of_streamsFitG G i hk hs hr hp hf hshape hfixed hpins ht
    (scheduleOfShape_length_le_numRounds S.fri _)

/-! ## Section 4: `WireBridge.PcsBridgeMulti` (oracle-tainted declarations) -/

/-- Unified dispatch for all `1 ≤ m.params.maxLogArity` under arbitrary `G`:
`verifyClaimsFromTensorMultiArity` closes the PCS branch selected by `(aiurProfile k).multiArity`. -/
theorem verifyClaimsFromTensor_dispatch_of_multiArityG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    (hma1 : 1 ≤ m.params.maxLogArity) {s : Cryptix.CertiFRI.P3.ChallengerState} {claims : PcsClaims}
    {proof : PcsProof}
    (hm : verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
      (AcceptG.challenger3V6BatchOf G) s sys.fri claims proof = true) :
    (if (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity then
        verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
          (AcceptG.challenger3V6BatchOf G) s sys.fri claims proof
      else
        verifyClaimsFromTensor (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
          (AcceptG.challenger3V6BatchOf G) s sys.fri claims proof) = true := by
  by_cases hgt : 1 < m.params.maxLogArity
  · rw [multiArity_eq_true hrel hgt]
    exact hm
  · have h1 : m.params.maxLogArity = 1 := by omega
    have hsys1 : sys.fri.maxLogArity = 1 := by
      rw [toPinnedSystem_fri hs]
      exact hrel.1.2.2.2.1.symm.trans h1
    rw [multiArity_eq_false hrel h1]
    exact (verifyClaimsFromTensor_eq_multiArity hsys1 (by decide) (AcceptG.v6InputMmcsOf G)
      (AcceptG.v6FriMmcsOf G) (AcceptG.challenger3V6BatchOf G) s claims proof).trans hm

/-- **The checks of `verifyWithTensorMulti`** at `pcsChallengesMultiG G` under the canonical
schedule `scheduleOfShape params (claimShape claims)`, other than the count and range of the query
indices (`pcsChallengesMultiG_indices`). -/
structure PcsRunMultiOf (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) : Prop where
  powOk : (pcsChallengesMultiG G s params claims (scheduleOfShape params (claimShape claims))
    proof).powOk = true
  input : inputChecks (AcceptG.v6InputMmcsOf G) params (claimShape claims)
    (claims.map (·.commitment)) proof.inputOpenings
    (pcsChallengesMultiG G s params claims (scheduleOfShape params (claimShape claims))
      proof).indices = true
  queries : (pcsResultsMulti params claims (scheduleOfShape params (claimShape claims)) proof
    (pcsChallengesMultiG G s params claims (scheduleOfShape params (claimShape claims))
      proof)).all (·.ok) = true
  commits : commitChecksMulti (AcceptG.v6FriMmcsOf G) params.numQueries
    (logMaxHeight params.logBlowup (claimShape claims))
    (scheduleOfShape params (claimShape claims))
    proof.commitPhaseCommits proof.commitPhaseOpenings
    (pcsChallengesMultiG G s params claims (scheduleOfShape params (claimShape claims))
      proof).indices
    ((pcsResultsMulti params claims (scheduleOfShape params (claimShape claims)) proof
      (pcsChallengesMultiG G s params claims (scheduleOfShape params (claimShape claims))
        proof)).map (·.rows)) = true

theorem pcsRunMultiOf_keyedDigest_iff (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) :
    PcsRunMultiOf keyedDigest s params claims proof ↔ PcsRunMulti s params claims proof := by
  have hi : inputChecks (AcceptG.v6InputMmcsOf keyedDigest) params (claimShape claims)
      (claims.map (·.commitment)) proof.inputOpenings =
      inputChecks v6InputMmcs params (claimShape claims) (claims.map (·.commitment))
        proof.inputOpenings := by
    unfold AcceptG.v6InputMmcsOf v6InputMmcs
    rw [ByteOracle.baseHasherOf_keyedDigest]
  have hc : commitChecksMulti (AcceptG.v6FriMmcsOf keyedDigest) params.numQueries
      (logMaxHeight params.logBlowup (claimShape claims))
      (scheduleOfShape params (claimShape claims))
      proof.commitPhaseCommits proof.commitPhaseOpenings =
      commitChecksMulti v6FriMmcs params.numQueries
        (logMaxHeight params.logBlowup (claimShape claims))
        (scheduleOfShape params (claimShape claims))
        proof.commitPhaseCommits proof.commitPhaseOpenings := by
    unfold AcceptG.v6FriMmcsOf v6FriMmcs
    rw [ByteOracle.ext3HasherOf_keyedDigest]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by rwa [hi] at h2, h3, by rwa [hc] at h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by rwa [hi], h3, by rwa [hc]⟩

/-- **`verifyWithTensorMulti` from `PcsRunMultiOf G`**, discharging the query-index count and domain
bound via `pcsChallengesMultiG_indices`. -/
theorem verifyWithTensorMulti_of_pcsRunMultiG (G : ByteOracleFn)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {params : FriParams} {claims : PcsClaims} {proof : PcsProof}
    (hr : PcsRunMultiOf G s params claims proof) :
    verifyWithTensorMulti (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G) params
      (claimShape claims) (scheduleOfShape params (claimShape claims)) (claims.map (·.commitment))
      (claimPoints claims) (claimValues claims) proof
      (pcsChallengesMultiG G s params claims (scheduleOfShape params (claimShape claims)) proof) =
      true := by
  set arities := scheduleOfShape params (claimShape claims)
  set ch := pcsChallengesMultiG G s params claims arities proof
  have hlt : (List.range params.numQueries).all (fun t =>
      decide (ch.indices.getD t 0 <
        2 ^ logMaxHeight params.logBlowup (claimShape claims))) = true := by
    rw [List.all_eq_true]
    intro t ht
    exact decide_eq_true ((pcsChallengesMultiG_indices G s params claims arities proof).2 t
      (List.mem_range.mp ht))
  have hn : (ch.indices.size == params.numQueries) = true :=
    beq_iff_eq.mpr (pcsChallengesMultiG_indices G s params claims arities proof).1
  show (ch.powOk
    && (ch.indices.size == params.numQueries)
    && (List.range params.numQueries).all (fun t =>
      decide (ch.indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup (claimShape claims)))
    && inputChecks (AcceptG.v6InputMmcsOf G) params (claimShape claims) (claims.map (·.commitment))
      proof.inputOpenings ch.indices
    && (pcsResultsMulti params claims arities proof ch).all (·.ok)
    && commitChecksMulti (AcceptG.v6FriMmcsOf G) params.numQueries
      (logMaxHeight params.logBlowup (claimShape claims)) arities
      proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
      ((pcsResultsMulti params claims arities proof ch).map (·.rows))) = true
  rw [hr.powOk, hn, hlt, hr.input, hr.queries, hr.commits]
  rfl

/-- **`verifyClaimsFromTensorMultiArity`, conjunct by conjunct (arbitrary `G`).** -/
theorem verifyClaimsFromTensorMultiArity_of_partsG (G : ByteOracleFn)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {params : FriParams} {claims : PcsClaims} {proof : PcsProof}
    (hw : widthsUniform claims = true)
    (hs : Fri.shapeOkMultiArity (F := Goldilocks)
      (scheduleOfShape params (claimShape claims)) params (claimShape claims)
      (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) proof = true)
    (hr : PcsRunMultiOf G s params claims proof) :
    verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
      (AcceptG.challenger3V6BatchOf G) s params claims proof = true := by
  show (widthsUniform claims && (Fri.shapeOkMultiArity (F := Goldilocks)
      (scheduleOfShape params (claimShape claims)) params (claimShape claims)
      (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) proof &&
    verifyWithTensorMulti (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G) params
      (claimShape claims) (scheduleOfShape params (claimShape claims)) (claims.map (·.commitment))
      (claimPoints claims) (claimValues claims) proof
      (pcsChallengesMultiG G s params claims (scheduleOfShape params (claimShape claims)) proof))) =
    true
  rw [hw, hs, verifyWithTensorMulti_of_pcsRunMultiG G hr]
  rfl

/-- **`verifyClaimsFromTensorMultiArity` directly from an accepted `Struct.PcsArgs.AcceptsG G`
run**, parametric in `canonicalScheduleOk = true`, `claimsShapeOk = true`, and
`PcsRunMultiOf G`. -/
theorem verifyClaimsFromTensorMultiArity_of_pcsArgsG (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) (hnq0 : 0 < a.numQueries) (hma1 : 1 ≤ a.maxLogArity)
    (hc : canonicalScheduleOkProof a.logDegrees a.logBlowup a.logFinalPolyLen a.maxLogArity a.opening =
      true)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {params : FriParams} {logDegreesArr : Array Nat}
    {claims : PcsClaims} {proof : PcsProof} (hF : FriRel a.opening proof)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hma : params.maxLogArity = a.maxLogArity) (hnq : params.numQueries = a.numQueries)
    (hLD : natListToList a.logDegrees = logDegreesArr.toList)
    (hcl : claimsShapeOk params logDegreesArr claims proof = true)
    (hrun : PcsRunMultiOf G s params claims proof) :
    verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
      (AcceptG.challenger3V6BatchOf G) s params claims proof = true := by
  have hw : widthsUniform claims = true := by
    simp only [claimsShapeOk, Bool.and_eq_true] at hcl
    exact hcl.1.1.1.1.1.1.1.1
  exact verifyClaimsFromTensorMultiArity_of_partsG G hw
    (friShapeOkMultiArity_of_pcsArgsG G hacc hnq0 hma1 hc hF hlb hfp hma hnq hLD hcl) hrun

/-- **`Fri.shapeOkMultiArity` from an accepted shard under arbitrary `G`**, parametric in
`canonicalScheduleOk = true` and `claimsShapeOk = true`. -/
theorem friShapeOkMultiArity_of_mirrorG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {claims : PcsClaims}
    (hc : canonicalScheduleOkProof p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees claims P.openingProof = true) :
    Fri.shapeOkMultiArity (F := Goldilocks) (scheduleOfShape sys.fri (claimShape claims)) sys.fri
      (claimShape claims) (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
      P.openingProof = true := by
  have hsa := CoreSpec.verifyShardG_core_sound G
    (show (verifyShardG G m header shard p input lch fch z0m pins).ok = 1 from hok)
  have hfri := toPinnedSystem_fri hs
  exact friShapeOkMultiArity_of_pcsArgsG G (a := Struct.shardPcsArgsG G m p input shard z0m pins)
    hsa.pcs_accepted.raw_accepted hsa.securityFloor.numQueries_pos hsa.maxLogArity_bounds.1 hc
    hP.2.2.2.2.2.2.1
    (by change sys.fri.logBlowup = m.params.logBlowup; rw [hfri, hrel.1.1]; rfl)
    (by change sys.fri.logFinalPolyLen = m.params.logFinalPolyLen; rw [hfri, hrel.1.2.2.1]; rfl)
    (by change sys.fri.maxLogArity = m.params.maxLogArity; rw [hfri, hrel.1.2.2.2.1]; rfl)
    (by change sys.fri.numQueries = m.params.numQueries; rw [hfri, hrel.1.2.2.2.2.1]; rfl)
    (lrel_eq hP.2.2.2.2.2.1) hcl

/-- **`verifyClaimsFromTensorMultiArity` for one shard from the mirror under arbitrary `G`**,
parametric in `canonicalScheduleOk = true`, `claimsShapeOk = true`, and `PcsRunMultiOf G`. -/
theorem verifyClaimsFromTensorMultiArity_of_mirrorG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    {claims : PcsClaims}
    (hc : canonicalScheduleOkProof p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees claims P.openingProof = true)
    (hrun : PcsRunMultiOf G s sys.fri claims P.openingProof) :
    verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
      (AcceptG.challenger3V6BatchOf G) s sys.fri claims P.openingProof = true := by
  have hw : widthsUniform claims = true := by
    simp only [claimsShapeOk, Bool.and_eq_true] at hcl
    exact hcl.1.1.1.1.1.1.1.1
  exact verifyClaimsFromTensorMultiArity_of_partsG G hw
    (friShapeOkMultiArity_of_mirrorG G hrel hs hok hP hc hcl) hrun

/-- **The PCS check of one shard from the mirror (uniform over `1 ≤ maxLogArity ≤ 3`, arbitrary
`G`).** For a shard `verifyShardWithFloorG G 1` accepts, the PCS conjunct of
`checkAfterChallengesPinned` holds at state `s` given `canonicalScheduleOk`, `claimsShapeOk`, and
`PcsRunMultiOf G`. -/
theorem pcs_of_checks_multiG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    {claims : PcsClaims}
    (hc : canonicalScheduleOkProof p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees claims P.openingProof = true)
    (hrun : PcsRunMultiOf G s sys.fri claims P.openingProof) :
    (if (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity then
        verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
          (AcceptG.challenger3V6BatchOf G) s sys.fri claims P.openingProof
      else
        verifyClaimsFromTensor (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
          (AcceptG.challenger3V6BatchOf G) s sys.fri claims P.openingProof) = true := by
  have hsa := CoreSpec.verifyShardG_core_sound G
    (show (verifyShardG G m header shard p input lch fch z0m pins).ok = 1 from hok)
  exact verifyClaimsFromTensor_dispatch_of_multiArityG G hrel hs hsa.maxLogArity_bounds.1
    (verifyClaimsFromTensorMultiArity_of_mirrorG G hrel hs hok hP hc hcl hrun)

private theorem pcsChallengesOf_indices (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState)
    (params : FriParams) (claims : PcsClaims) (proof : PcsProof) :
    (AcceptG.pcsChallengesOf G s params claims proof).indices.size = params.numQueries ∧
      ∀ t, t < params.numQueries →
        (AcceptG.pcsChallengesOf G s params claims proof).indices.getD t 0 <
          2 ^ logMaxHeight params.logBlowup (claimShape claims) := by
  obtain ⟨st, hst⟩ : ∃ st, (AcceptG.pcsChallengesOf G s params claims proof).indices =
      ((AcceptG.challenger3V6BatchOf G).sampleIndices
        (logMaxHeight params.logBlowup (claimShape claims)) params.numQueries st).toArray :=
    ⟨_, rfl⟩
  obtain ⟨hl, hlt⟩ := sampleIndices_v6Of G (logMaxHeight params.logBlowup (claimShape claims))
    params.numQueries st
  rw [hst]
  refine ⟨by rw [List.size_toArray, hl], fun t ht => ?_⟩
  exact hlt _ (getD_toArray_mem (hl.symm ▸ ht))

/-- Oracle-parameterized `WireBridge.pcs_of_checks` for the binary branch (`maxLogArity = 1`),
taking `AcceptG.PcsRunOf G`. -/
theorem pcs_of_checks_binaryG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    {claims : PcsClaims} {wS1 wS2 wQ wP : NatList}
    (hshape : mirrorShapeOk wS1 wS2 wQ wP p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (htc : tensorCapOk sys.fri (claimShape claims) = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees claims P.openingProof = true)
    (hrun : AcceptG.PcsRunOf G s sys.fri claims P.openingProof) :
    (if (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity then
        verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
          (AcceptG.challenger3V6BatchOf G) s sys.fri claims P.openingProof
      else
        verifyClaimsFromTensor (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
          (AcceptG.challenger3V6BatchOf G) s sys.fri claims P.openingProof) = true := by
  have hsa := CoreSpec.verifyShardG_core_sound G
    (show (verifyShardG G m header shard p input lch fch z0m pins).ok = 1 from hok)
  obtain ⟨hcIn, hcSt⟩ := pcsFriVerifyG_counts G hsa.pcs_accepted.raw_accepted
  obtain ⟨-, hd, hf, hsch⟩ := (mirrorShapeOk_spec _ _ _ _ _ _ _ _ _).mp hshape
  obtain ⟨hma1, -, hstepsB⟩ := (foldScheduleOk_spec _ _).mp hsch
  obtain ⟨hlfp0, -⟩ := (finalPolyConstOk_spec _ _).mp hf
  have hfri := toPinnedSystem_fri hs
  have hlb : sys.fri.logBlowup = m.params.logBlowup := by rw [hfri, hrel.1.1]; rfl
  have hlfp : sys.fri.logFinalPolyLen = m.params.logFinalPolyLen := by
    rw [hfri, hrel.1.2.2.1]; rfl
  have hmla : sys.fri.maxLogArity = m.params.maxLogArity := by rw [hfri, hrel.1.2.2.2.1]; rfl
  have hnq : sys.fri.numQueries = m.params.numQueries := by rw [hfri, hrel.1.2.2.2.2.1]; rfl
  have hLD : natListToList p.logDegrees = P.logDegrees.toList := lrel_eq hP.2.2.2.2.2.1
  have hsd : ShapeDegrees p.logDegrees (claimShape claims) :=
    shapeDegrees_of_claimsShapeOk_of_eq hLD hcl
  simp only [claimsShapeOk, Bool.and_eq_true] at hcl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hw, hflat⟩, hnp⟩, hpts⟩, hvals⟩, hio⟩, hrows⟩, -⟩, -⟩ := hcl
  have htc' := htc
  simp only [tensorCapOk, Bool.and_eq_true, decide_eq_true_eq] at htc'
  have hne : p.logDegrees ≠ .nil := by
    intro h0
    have hf0 : (claimShape claims).flatten ≠ [] := by simpa using hflat
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hf0
    have := hsd.1 x hx
    rw [h0] at this
    simp [natListToList] at this
  obtain ⟨-, hR, -⟩ := schedule_eq_scheduleOfShape hd hf hsch hlb hlfp hmla hsd hne
  obtain ⟨hFcaps, hFwit, hFio, hFsteps, hFfin, -⟩ := hP.2.2.2.2.2.2.1
  have hcaps : P.openingProof.commitPhaseCommits.size = proofNumRounds p.openingProof := by
    rw [← Array.length_toList, ← hFcaps.length_eq, len_merkleCapListToList]; rfl
  have hwit : P.openingProof.commitPowWitnesses.size = proofNumRounds p.openingProof := by
    rw [← Array.length_toList, ← hFwit.length_eq, ← u64ListLen_eq,
      hsa.pcs_accepted.commitPow_count]; rfl
  have hops : P.openingProof.commitPhaseOpenings.size = proofNumRounds p.openingProof := by
    rw [← Array.length_toList, ← hFsteps.length_eq, len_commitStepListToList,
      hsa.pcs_accepted.commitOpen_count]; rfl
  have hfin : P.openingProof.finalPoly.size = sys.fri.finalPolyLen := by
    rw [← Array.length_toList, ← hFfin.length_eq, len_extGlListToList,
      hsa.pcs_accepted.finalPoly_len, FriParams.finalPolyLen, hlfp]
  have htwo : TwoAdicOps.twoAdicity (F := Goldilocks) = 32 := rfl
  have hnqPos := hsa.securityFloor.numQueries_pos
  have hshOk : Fri.shapeOk (F := Goldilocks) sys.fri (claimShape claims)
      (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) P.openingProof = true := by
    unfold Fri.shapeOk
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, hflat⟩, ?_⟩, ?_⟩, ?_⟩, hpts⟩, hvals⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
      beq_iff_eq.mpr hfin⟩, hio⟩, ?_⟩
    · rw [bne_iff_ne, hnq]; omega
    · rw [bne_iff_ne, hmla, hma1]; decide
    · rw [List.all_eq_true]
      intro x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨List.all_eq_true.mp hnp x hx, ?_⟩
      rw [FriParams.logFinalHeight, hlfp, hlfp0]
      omega
    · exact decide_eq_true (htc'.1.trans (le_of_eq htwo.symm))
    · rw [beq_iff_eq]; simp [claimShape]
    · rw [beq_iff_eq, hcaps, hR]
    · rw [beq_iff_eq, hwit, hR]
    · rw [beq_iff_eq, hops, hR]
    · rw [Array.all_eq_true]
      intro i hi
      obtain ⟨st, hst, hsr⟩ := pcs_lrel_mem hFsteps (Array.getElem_mem_toList hi)
      obtain ⟨hla, hsib⟩ := hstepsB st hst
      obtain ⟨hlaR, hsibR, -⟩ := hsr
      simp only [Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [← hlaR, hla]
      · rw [← Array.length_toList, ← hsibR.length_eq, len_extGlListListToList, hcSt st hst, hnq]
      · rw [Array.all_eq_true]
        intro j hj
        obtain ⟨sib, hsibm, hsibr⟩ := pcs_lrel_mem hsibR (Array.getElem_mem_toList hj)
        obtain ⟨e, rfl⟩ := hsib sib hsibm
        have := hsibr.length_eq
        simp only [extGlListToList, List.length_cons, List.length_nil, Nat.zero_add,
          Array.length_toList] at this
        simp [← this]
    · rw [List.all_eq_true]
      intro b hb
      have hb' := List.all_eq_true.mp hrows b hb
      cases hob : P.openingProof.inputOpenings[b]? with
      | none => rw [hob] at hb'; cases hb'
      | some o =>
        rw [hob] at hb'
        simp only [Bool.and_eq_true, beq_iff_eq]
        refine ⟨?_, hb'⟩
        obtain ⟨mo, hmo', hor⟩ := pcs_lrel_mem hFio
          (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hob))
        rw [← Array.length_toList, ← hor.1.length_eq, len_u64List3ToList, hcIn mo hmo', hnq]
  rw [multiArity_eq_false hrel hma1]
  have hlt : (List.range sys.fri.numQueries).all (fun t =>
      decide ((AcceptG.pcsChallengesOf G s sys.fri claims P.openingProof).indices.getD t 0 <
        2 ^ logMaxHeight sys.fri.logBlowup (claimShape claims))) = true := by
    rw [List.all_eq_true]
    intro t ht
    exact decide_eq_true ((pcsChallengesOf_indices G s sys.fri claims P.openingProof).2 t
      (List.mem_range.mp ht))
  have hidxLen : ((AcceptG.pcsChallengesOf G s sys.fri claims P.openingProof).indices.size ==
      sys.fri.numQueries) = true :=
    beq_iff_eq.mpr (pcsChallengesOf_indices G s sys.fri claims P.openingProof).1
  show (widthsUniform claims && (Fri.shapeOk (F := Goldilocks) sys.fri (claimShape claims)
      (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) P.openingProof &&
    ((AcceptG.pcsChallengesOf G s sys.fri claims P.openingProof).powOk
      && ((AcceptG.pcsChallengesOf G s sys.fri claims P.openingProof).indices.size ==
        sys.fri.numQueries)
      && (List.range sys.fri.numQueries).all (fun t =>
        decide ((AcceptG.pcsChallengesOf G s sys.fri claims P.openingProof).indices.getD t 0 <
          2 ^ logMaxHeight sys.fri.logBlowup (claimShape claims)))
      && inputChecks (AcceptG.v6InputMmcsOf G) sys.fri (claimShape claims)
        (claims.map (·.commitment)) P.openingProof.inputOpenings
        (AcceptG.pcsChallengesOf G s sys.fri claims P.openingProof).indices
      && (pcsResults sys.fri claims P.openingProof
        (AcceptG.pcsChallengesOf G s sys.fri claims P.openingProof)).all (·.ok)
      && commitChecks (AcceptG.v6FriMmcsOf G) sys.fri.numQueries
        (logMaxHeight sys.fri.logBlowup (claimShape claims))
        (numRounds sys.fri (claimShape claims))
        P.openingProof.commitPhaseCommits P.openingProof.commitPhaseOpenings
        (AcceptG.pcsChallengesOf G s sys.fri claims P.openingProof).indices
        ((pcsResults sys.fri claims P.openingProof
          (AcceptG.pcsChallengesOf G s sys.fri claims P.openingProof)).map (·.rows))))) = true
  rw [hw, hshOk, hrun.powOk, hidxLen, hlt, hrun.input, hrun.queries, hrun.commits]
  rfl

/-- **Arity-dispatching shard PCS check (arbitrary `G`)**, routing `maxLogArity = 1`
(`multiArity = false`) to `pcs_of_checks_binaryG` and `1 < maxLogArity ≤ 3`
(`multiArity = true`) to `pcs_of_checks_multiG`. -/
theorem pcs_of_checks_anyG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    {claims : PcsClaims}
    (hcl : claimsShapeOk sys.fri P.logDegrees claims P.openingProof = true)
    (hbin : m.params.maxLogArity = 1 →
      shardMirrorShapeOk m p = true ∧
      tensorCapOk sys.fri (claimShape claims) = true ∧
      AcceptG.PcsRunOf G s sys.fri claims P.openingProof)
    (hmulti : 1 < m.params.maxLogArity →
      shardCanonicalScheduleOk m p = true ∧
      PcsRunMultiOf G s sys.fri claims P.openingProof) :
    (if (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity then
        verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
          (AcceptG.challenger3V6BatchOf G) s sys.fri claims P.openingProof
      else
        verifyClaimsFromTensor (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
          (AcceptG.challenger3V6BatchOf G) s sys.fri claims P.openingProof) = true := by
  have hsa := CoreSpec.verifyShardG_core_sound G
    (show (verifyShardG G m header shard p input lch fch z0m pins).ok = 1 from hok)
  by_cases hgt : 1 < m.params.maxLogArity
  · obtain ⟨hc, hrun⟩ := hmulti hgt
    exact pcs_of_checks_multiG G hrel hs hok hP hc hcl hrun
  · obtain ⟨hshape, htc, hrun⟩ := hbin (by have := hsa.maxLogArity_bounds.1; omega)
    exact pcs_of_checks_binaryG G hrel hs hok hP hshape htc hcl hrun

/-! ### Shard and batch obligations (arbitrary `G`) -/

/-- Oracle-parameterized `WireBridge.ShardChecksMultiQ`. -/
structure ShardChecksMultiQG (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat) (G : ByteOracleFn)
    (m : SysKey) (sys : System Goldilocks Digest) (p : StarkWire.ShardProof)
    (P : Wire.ShardProof) (pinsA : Array (Array GoldilocksExt3)) (z0 : GoldilocksExt3)
    (s : Cryptix.CertiFRI.P3.ChallengerState) (shard : Nat) : Prop where
  bufSize : ((AcceptG.challenger3V6BatchOf G).observeAll
    ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard))
    (secondMessage P)).input.size ≤ 1024 * 2 ^ 64
  prep : PrepAligned m sys p P
  shape : Stark.shapeOkWith qlog sys P = true
  zeta : zetaOk P
    (mainChallenges (AcceptG.challenger3V6BatchOf G)
      ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta = true
  pinPoint : pinningPointOk sys.fri.logBlowup P z0 = true
  tensorCap : tensorCapOk sys.fri (claimShape (openingClaimsPinned sys P
    (mainChallenges (AcceptG.challenger3V6BatchOf G)
      ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta
    z0 pinsA)) = true
  canonicalSchedule : canonicalScheduleOkProof p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
    m.params.maxLogArity p.openingProof = true
  claims : claimsShapeOk sys.fri P.logDegrees (openingClaimsPinned sys P
    (mainChallenges (AcceptG.challenger3V6BatchOf G)
      ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta
    z0 pinsA) P.openingProof = true
  run : PcsRunMultiOf G
    (mainChallenges (AcceptG.challenger3V6BatchOf G)
      ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).state
    sys.fri (openingClaimsPinned sys P
      (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta
      z0 pinsA) P.openingProof

/-- Oracle-parameterized `WireBridge.BatchChecksMultiQ`: `ShardChecksMultiQG` for every shard. -/
structure BatchChecksMultiQG (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat) (G : ByteOracleFn)
    (k : Key) (m : SysKey) (sys : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop where
  firstSize : ((AcceptG.challenger3V6BatchOf G).observeAll (v6BatchInit k)
    (batchFirstMessage sys a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64
  pinnedSize : ((AcceptG.challenger3V6BatchOf G).observeAll (zOfG G (v6BatchInit k) sys a).2
    (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64
  residual : (a.batch.proofs.foldl (fun total proof => total + residual proof)
    (messagesAccumulator (lcOfG G (v6BatchInit k) sys a).1 (lcOfG G (v6BatchInit k) sys a).2.1
      (msgsOf a)).2 == 0) = true
  shards : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    ShardChecksMultiQG qlog G m sys p P (a.pinned.getD i #[]) (zOfG G (v6BatchInit k) sys a).1
      (lcOfG G (v6BatchInit k) sys a).2.2 i

/-- `ShardChecksMultiQG` with the shipped shape check. -/
abbrev ShardChecksMultiG := ShardChecksMultiQG Stark.quotientLog

/-- `BatchChecksMultiQG` with the shipped shape check. -/
abbrev BatchChecksMultiG := BatchChecksMultiQG Stark.quotientLog

/-- Reduces `ShardChecksMultiQG` to `WireBridgeG.ShardObligationsQG` for an accepted shard under
arbitrary `G` (uniform over `1 ≤ maxLogArity ≤ 3`). -/
theorem shardObligations_of_checksMultiG {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (G : ByteOracleFn) {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P)
    {pinsA : Array (Array GoldilocksExt3)} {z0 : GoldilocksExt3}
    {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hc : ShardChecksMultiQG qlog G m sys p P pinsA z0 s shard) :
    ShardObligationsQG qlog G (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity m sys p P
      pinsA z0 s shard :=
  ⟨hc.bufSize, hc.prep, hc.shape, hc.zeta, hc.pinPoint, hc.tensorCap,
    pcs_of_checks_multiG G hrel hs hok hP hc.canonicalSchedule hc.claims hc.run⟩

/-- **One pinned shard from `verifyShardWithFloorG G 1` with the multi-arity PCS check reduced**
(uniform over `1 ≤ m.params.maxLogArity ≤ 3`, matching `(aiurProfile k).multiArity`), composing
`WireBridgeG.shardOkPinned_of_verifyShardG` with `pcs_of_checks_multiG`. -/
theorem shardOkPinned_of_verifyShardMultiG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pins).ok = 1)
    {H : Stark.ShardHeader Goldilocks Digest} (hH : HeaderRel header H)
    {P : Wire.ShardProof} (hP : ShardRel p P)
    {beta gamma z0 : GoldilocksExt3} (hb : ExtRel lch beta) (hg : ExtRel fch gamma)
    {s : Cryptix.CertiFRI.P3.ChallengerState} (hch : ChallengerRel { input := input, output := .nil } s)
    (hsh : shard < 2 ^ 32)
    (hsz : ((AcceptG.challenger3V6BatchOf G).observeAll
      ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    (hprep : PrepAligned m sys p P)
    {pinsA : Array (Array GoldilocksExt3)}
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hshape : Stark.shapeOkWith qlog sys P = true)
    (hzeta : zetaOk P
      (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta = true)
    (hpp : pinningPointOk sys.fri.logBlowup P z0 = true)
    (htc : tensorCapOk sys.fri (claimShape (openingClaimsPinned sys P
      (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta
      z0 pinsA)) = true)
    (hc : canonicalScheduleOkProof p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees (openingClaimsPinned sys P
      (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta
      z0 pinsA) P.openingProof = true)
    (hrun : PcsRunMultiOf G
      (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).state
      sys.fri (openingClaimsPinned sys P
        (mainChallenges (AcceptG.challenger3V6BatchOf G)
          ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta
        z0 pinsA) P.openingProof) :
    shardOkPinnedWith qlog (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity
      (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G) (AcceptG.challenger3V6BatchOf G)
      sys s beta gamma z0 shard H pinsA P = true :=
  shardOkPinned_of_verifyShardG G (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity hrel hs hok
    hH hP hb hg hch hsh hsz hK hprep hshape hzeta hpp htc
    (pcs_of_checks_multiG G hrel hs hok hP hc hcl hrun)

/-- Convenience variant of `shardOkPinned_of_verifyShardMultiG` targeting `ma := true` directly via
`verifyClaimsFromTensorMultiArity_of_mirrorG` (for profiles whose `multiArity` flag is `true`). -/
theorem shardOkPinned_of_verifyShardMultiArityG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pins).ok = 1)
    {H : Stark.ShardHeader Goldilocks Digest} (hH : HeaderRel header H)
    {P : Wire.ShardProof} (hP : ShardRel p P)
    {beta gamma z0 : GoldilocksExt3} (hb : ExtRel lch beta) (hg : ExtRel fch gamma)
    {s : Cryptix.CertiFRI.P3.ChallengerState} (hch : ChallengerRel { input := input, output := .nil } s)
    (hsh : shard < 2 ^ 32)
    (hsz : ((AcceptG.challenger3V6BatchOf G).observeAll
      ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    (hprep : PrepAligned m sys p P)
    {pinsA : Array (Array GoldilocksExt3)}
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hshape : Stark.shapeOkWith qlog sys P = true)
    (hzeta : zetaOk P
      (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta = true)
    (hpp : pinningPointOk sys.fri.logBlowup P z0 = true)
    (htc : tensorCapOk sys.fri (claimShape (openingClaimsPinned sys P
      (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta
      z0 pinsA)) = true)
    (hc : canonicalScheduleOkProof p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees (openingClaimsPinned sys P
      (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta
      z0 pinsA) P.openingProof = true)
    (hrun : PcsRunMultiOf G
      (mainChallenges (AcceptG.challenger3V6BatchOf G)
        ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).state
      sys.fri (openingClaimsPinned sys P
        (mainChallenges (AcceptG.challenger3V6BatchOf G)
          ((AcceptG.challenger3V6BatchOf G).observe s (observeNat shard)) P).zeta
        z0 pinsA) P.openingProof) :
    shardOkPinnedWith qlog true
      (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G) (AcceptG.challenger3V6BatchOf G)
      sys s beta gamma z0 shard H pinsA P = true :=
  shardOkPinned_of_verifyShardG G true hrel hs hok hH hP hb hg hch hsh hsz hK hprep hshape hzeta
    hpp htc (verifyClaimsFromTensorMultiArity_of_mirrorG G hrel hs hok hP hc hcl hrun)

/-- Bundled `ShardChecksMultiQG` wrapper around `shardOkPinned_of_verifyShardMultiG`. -/
theorem shardOkPinned_of_checksMultiG {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (G : ByteOracleFn) {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pins).ok = 1)
    {H : Stark.ShardHeader Goldilocks Digest} (hH : HeaderRel header H)
    {P : Wire.ShardProof} (hP : ShardRel p P)
    {beta gamma z0 : GoldilocksExt3} (hb : ExtRel lch beta) (hg : ExtRel fch gamma)
    {s : Cryptix.CertiFRI.P3.ChallengerState} (hch : ChallengerRel { input := input, output := .nil } s)
    (hsh : shard < 2 ^ 32)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    {pinsA : Array (Array GoldilocksExt3)}
    (hc : ShardChecksMultiQG qlog G m sys p P pinsA z0 s shard) :
    shardOkPinnedWith qlog (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity
      (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G) (AcceptG.challenger3V6BatchOf G)
      sys s beta gamma z0 shard H pinsA P = true :=
  shardOkPinned_of_verifyShardMultiG G hrel hs hok hH hP hb hg hch hsh hc.bufSize hK hc.prep
    hc.shape hc.zeta hc.pinPoint hc.tensorCap hc.canonicalSchedule hc.claims hc.run

/-- `BatchChecksMultiQG` yields `WireBridgeG.BatchObligationsQG` for a batch the root verifier
accepts under arbitrary `G`, covering all `1 ≤ maxLogArity ≤ 3` uniformly. -/
theorem batchObligations_of_checks_multiG {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (G : ByteOracleFn) {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S)
    (hc : BatchChecksMultiQG qlog G k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    BatchObligationsQG qlog G k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a := by
  obtain ⟨hpin, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨hrel, -, hpb, -⟩ := Struct.verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := Struct.verifyRootBytesWithFloorG_canonical G hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'
  cases ha'
  obtain ⟨-, -, hvb, -⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hvb
  obtain ⟨-, -, hplen, -, -, hshs⟩ := verifyBatchWithFloorG_parts G hvb
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  refine ⟨hc.firstSize, hc.pinnedSize, hc.residual, fun i p P hp hP' => ?_⟩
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
  exact shardObligations_of_checksMultiG G hrel hS hok hPrel (hc.shards i p P hp hP')

/-- **The pinned byte-level verifier from the root verifier with the multi-arity PCS check reduced
(arbitrary `G`).** Lifts `WireBridge.verifyBatchBytesPinned_of_checks_multi`. -/
theorem verifyBatchBytesPinnedOf_of_checks_multiG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hcov : ∀ a, decodeBatchPinned pb = some a → preambleClaimsOk k a.batch.preamble = true)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    (hc : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
      BatchChecksMultiG G k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    verifyBatchBytesPinnedOf G kb cb pb = true :=
  verifyBatchBytesPinnedOf_of_obligationsG G hacc hk hkey hunseg hwt hcov hK fun a S ha hS =>
    batchObligations_of_checks_multiG G hacc hk hkey ha hS (hc a S ha hS)

/-- `verifyBatchBytesPinnedOf_of_checks_multiG` for `verifyBatchBytesPinnedQOf qlog G`. -/
theorem verifyBatchBytesPinnedQOf_of_checks_multiG {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (G : ByteOracleFn) {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hcov : ∀ a, decodeBatchPinned pb = some a → preambleClaimsOk k a.batch.preamble = true)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    (hc : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
      BatchChecksMultiQG qlog G k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    verifyBatchBytesPinnedQOf qlog G kb cb
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true :=
  verifyBatchBytesPinnedQOf_of_obligationsG G hacc hk hkey hunseg hwt hcov hK fun a S ha hS =>
    batchObligations_of_checks_multiG G hacc hk hkey ha hS (hc a S ha hS)

/-! ## Section 5: Axiom-fence checks -/

/-- info: 'WireBridgeG.PcsMulti.friShapeOkMultiArity_of_pcsArgsG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms friShapeOkMultiArity_of_pcsArgsG

/-- info: 'WireBridgeG.PcsMulti.pcsChallengesMultiG_agree_of_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcsChallengesMultiG_agree_of_schedule

/-- info: 'WireBridgeG.PcsMulti.shardOkPinned_of_verifyShardMultiG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shardOkPinned_of_verifyShardMultiG

/-- info: 'WireBridgeG.PcsMulti.verifyBatchBytesPinnedQOf_of_checks_multiG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytesPinnedQOf_of_checks_multiG

end WireBridgeG.PcsMulti
