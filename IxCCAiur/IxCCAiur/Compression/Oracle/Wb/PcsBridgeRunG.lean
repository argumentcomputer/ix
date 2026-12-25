import IxCCAiur.Compression.Oracle.CompressWrapPureG
import IxCCAiur.Compression.Oracle.CompressWrapCoreSpecG
import IxCCAiur.Compression.Oracle.Wb.MmcsG
import IxCCAiur.Compression.Oracle.Wb.CoreSpecG
import IxCCAiur.Compression.Oracle.Wb.TranscriptG
import IxCCAiur.Compression.Oracle.Wb.AcceptG
import IxCCAiur.Compression.Oracle.Wb.StructG
import IxCCAiur.Compression.Oracle.Wb.EntryBuffersG
import IxCCAiur.Compression.WireBridge.PcsRunBatch
import IxCCAiur.Compression.WireBridge.TensorWeights

/-! # Oracle-Parametric PCS Bridge, PCS Run, Batch Checks, and Tensor Weights (`WireBridgeG.PcsBridgeRun`)

Lifts every byte-oracle-, challenger-, and MMCS-touching declaration of four `WireBridge` modules
to an arbitrary byte-level oracle `G : CompressWrapPureG.ByteOracleFn`, reusing the existing
`Oracle.Wb.*` bridges (`MmcsG`, `CoreSpecG`, `TranscriptG`, `AcceptG`, `StructG`, `EntryBuffersG`)
and all hash-free definitions and lemmas directly from `WireBridge.*`:

1. **PCS bridge (`WireBridge.PcsBridge`)** and entry-point compositions:
   - transparent `abbrev` wrappers (`v6InputMmcsG`, `v6FriMmcsG`, `challenger3V6BatchG`,
     `pcsChallengesG`, `PcsRunG`, `PcsArgsAcceptsG`, `shardPcsArgsG`) with definitional-equality
     lemmas (`rfl`) tying them to `AcceptG`, `MmcsG`, `TranscriptG`, `Struct`, and `EntryBuffers`;
   - `sampleIndices_v6G`, `pcsChallengesG_indices`, `verifyClaimsFromTensor_of_partsG`,
     `mmcsVerifyMultiG_len`, `verifyCommitMultiG_sibs`, `pcsFriVerifyG_counts`,
     `friShapeOk_of_mirrorG`, `pcs_of_checksG`;
   - `ShardChecksQG`, `BatchChecksQG`, `ShardChecksG`, `BatchChecksG`,
     `batchObligations_of_checksG`, `verifyBatchBytesPinnedOf_of_checksG`,
     `verifyBatchBytesPinnedQOf_of_checksG`;
   - `verifyBatchBytesPinnedQOf_of_recursionEntryG`, `verifyBatchBytesPinnedOf_of_recursionEntryG`,
     `verifyBatchBytesPinnedQOf_of_aggrChildG`, `verifyBatchBytesPinnedOf_of_aggrChildG`.
2. **PCS run (`WireBridge.PcsRun`)**:
   - `ChalAgreeG`, `PcsInputAgreeG`, `PcsQueriesAgreeG`, `PcsCommitsAgreeG`;
   - `pcsChallengesG_agree`, `pcsRunG_of_agree`, `pcs_of_mirrorG`.
3. **Batch with reduced PCS run (`WireBridge.PcsRunBatch`)**:
   - `ShardChecksMQG`, `BatchChecksMQG`, `ShardChecksMG`, `BatchChecksMG`,
     `batchObligations_of_mirrorChecksG`, `verifyBatchBytesPinnedQOf_of_mirrorChecksG`,
     `verifyBatchBytesPinnedOf_of_mirrorChecksG`.
4. **Tensor-weight-conditioned PCS run (`WireBridge.TensorWeights`)**:
   - `pcsChallengesG_weightsAgree`, `PcsQueriesAgreeWG`, `PcsCommitsAgreeWG`,
     `pcsQueriesAgreeG_of_W`, `pcsCommitsAgreeG_of_W`, `pcsRunG_of_agreeW`.

Hash-free definitions and lemmas (`PcsClaims`, `PcsProof`, `toPinnedSystem_fri`,
`multiArity_eq_false`, `pcsResults`, `getD_toArray_mem`, `claimsShapeOk`, `shardMirrorShapeOk`,
`wordBytesOk`, `witnessBytesOk`, `pcsLayoutOk`, `pcsBufferOk`, `tensorWeightsLoop`, `tensorStep`,
`tensorWeights_model`, `WeightsAgree`, and the concrete examples) are reused directly from
`WireBridge.*`.
-/

set_option autoImplicit false

namespace WireBridgeG.PcsBridgeRun

open StarkWire CompressWrapPure CompressWrapSpec CompressWrapPureG CompressWrapCoreSpecG
open WireBridge
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

/-! ## Section 1: Transparent Oracle-Parametric Wrappers and Definitional Equalities -/

/-- Oracle-parameterized `v6InputMmcs` for domain `.v6Batch`. -/
abbrev v6InputMmcsG (G : ByteOracleFn) : Mmcs Goldilocks Digest :=
  AcceptG.v6InputMmcsOf G

/-- Oracle-parameterized `v6FriMmcs` for domain `.v6Batch`. -/
abbrev v6FriMmcsG (G : ByteOracleFn) : Mmcs GoldilocksExt3 Digest :=
  AcceptG.v6FriMmcsOf G

/-- Oracle-parameterized `challenger3V6Batch` for domain `.v6Batch`. -/
abbrev challenger3V6BatchG (G : ByteOracleFn) :
    Challenger Cryptix.CertiFRI.P3.ChallengerState Goldilocks GoldilocksExt3 Digest :=
  AcceptG.challenger3V6BatchOf G

/-- Oracle-parameterized `WireBridge.pcsChallenges`. -/
abbrev pcsChallengesG (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) : TensorChallenges GoldilocksExt3 :=
  AcceptG.pcsChallengesOf G s params claims proof

/-- Oracle-parameterized `WireBridge.PcsRun`. -/
abbrev PcsRunG (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) : Prop :=
  AcceptG.PcsRunOf G s params claims proof

/-- Oracle-parameterized `WireBridge.PcsArgs.Accepts`. -/
abbrev PcsArgsAcceptsG (G : ByteOracleFn) (a : PcsArgs) : Prop :=
  Struct.PcsArgs.AcceptsG G a

/-- Oracle-parameterized `WireBridge.shardPcsArgs`. -/
abbrev shardPcsArgsG (G : ByteOracleFn) (m : SysKey) (p : StarkWire.ShardProof) (input : ByteList)
    (shard : Nat) (z0 : ExtGl) (pins : ExtGlListList) : PcsArgs :=
  Struct.shardPcsArgsG G m p input shard z0 pins

theorem v6InputMmcsG_eq_acceptG (G : ByteOracleFn) :
    v6InputMmcsG G = AcceptG.v6InputMmcsOf G := rfl

theorem v6InputMmcsG_eq_mmcsG (G : ByteOracleFn) :
    v6InputMmcsG G = WireBridgeG.v6InputMmcsOf G := rfl

theorem v6FriMmcsG_eq_acceptG (G : ByteOracleFn) :
    v6FriMmcsG G = AcceptG.v6FriMmcsOf G := rfl

theorem v6FriMmcsG_eq_mmcsG (G : ByteOracleFn) :
    v6FriMmcsG G = WireBridgeG.v6FriMmcsOf G := rfl

theorem challenger3V6BatchG_eq_acceptG (G : ByteOracleFn) :
    challenger3V6BatchG G = AcceptG.challenger3V6BatchOf G := rfl

theorem challenger3V6BatchG_eq_mmcsG (G : ByteOracleFn) :
    challenger3V6BatchG G = WireBridgeG.challenger3V6BatchOf G := rfl

theorem challenger3V6BatchG_eq_transcriptG (G : ByteOracleFn) :
    challenger3V6BatchG G = TranscriptG.challenger3V6BatchOf G := rfl

theorem pcsChallengesG_eq_acceptG (G : ByteOracleFn) :
    pcsChallengesG G = AcceptG.pcsChallengesOf G := rfl

theorem pcsChallengesG_eq_entryBuffers (G : ByteOracleFn) :
    pcsChallengesG G = EntryBuffers.pcsChallengesG G := rfl

theorem pcsRunG_eq_acceptG (G : ByteOracleFn) :
    PcsRunG G = AcceptG.PcsRunOf G := rfl

theorem pcsArgsAcceptsG_eq_struct (G : ByteOracleFn) :
    PcsArgsAcceptsG G = Struct.PcsArgs.AcceptsG G := rfl

theorem pcsArgsAcceptsG_eq_entryBuffers (G : ByteOracleFn) :
    PcsArgsAcceptsG G = EntryBuffers.pcsAcceptsG G := rfl

theorem pcsColResG_eq_entryBuffers (G : ByteOracleFn) :
    Struct.PcsArgs.colResG G = EntryBuffers.pcsColResG G := rfl

theorem pcsOpenResG_eq_entryBuffers (G : ByteOracleFn) :
    Struct.PcsArgs.openResG G = EntryBuffers.pcsOpenResG G := rfl

theorem pcsBetaResG_eq_entryBuffers (G : ByteOracleFn) :
    Struct.PcsArgs.betaResG G = EntryBuffers.pcsBetaResG G := rfl

theorem pcsInp2G_eq_entryBuffers (G : ByteOracleFn) :
    Struct.PcsArgs.inp2G G = EntryBuffers.pcsInp2G G := rfl

theorem pcsQpwResG_eq_entryBuffers (G : ByteOracleFn) :
    Struct.PcsArgs.qpwResG G = EntryBuffers.pcsQpwResG G := rfl

theorem pcsIndicesG_eq_entryBuffers (G : ByteOracleFn) :
    Struct.PcsArgs.indicesG G = EntryBuffers.pcsIndicesG G := rfl

theorem zOfG_eq_struct (G : ByteOracleFn) :
    WireBridgeG.zOfG G = Struct.zOfG G := rfl

theorem lcOfG_eq_struct (G : ByteOracleFn) :
    WireBridgeG.lcOfG G = Struct.lcOfG G := rfl

theorem shardPcsArgsG_eq_struct (G : ByteOracleFn) :
    shardPcsArgsG G = Struct.shardPcsArgsG G := rfl

/-! ## Section 2: PCS Bridge (`WireBridge.PcsBridge`) -/

/-- The oracle-parameterized challenger draws `count` indices, each below `2 ^ bits`. -/
theorem sampleIndices_v6G (G : ByteOracleFn) (bits : Nat) :
    ∀ (count : Nat) (st : Cryptix.CertiFRI.P3.ChallengerState),
      ((challenger3V6BatchG G).sampleIndices bits count st).length = count ∧
        ∀ x ∈ (challenger3V6BatchG G).sampleIndices bits count st, x < 2 ^ bits
  | 0, _ => ⟨rfl, fun _ h => by cases h⟩
  | count + 1, st => by
    rw [Challenger.sampleIndices]
    obtain ⟨hl, hlt⟩ := sampleIndices_v6G G bits count
      ((challenger3V6BatchG G).sampleBits st bits).2
    refine ⟨by rw [List.length_cons, hl], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.mod_lt _ (Nat.two_pow_pos bits)
    · exact hlt x hx

/-- The query indices of `pcsChallengesG G`: one per query, each in the first domain. -/
theorem pcsChallengesG_indices (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState)
    (params : FriParams) (claims : PcsClaims) (proof : PcsProof) :
    (pcsChallengesG G s params claims proof).indices.size = params.numQueries ∧
      ∀ t, t < params.numQueries → (pcsChallengesG G s params claims proof).indices.getD t 0 <
        2 ^ logMaxHeight params.logBlowup (claimShape claims) := by
  obtain ⟨st, hst⟩ : ∃ st, (pcsChallengesG G s params claims proof).indices =
      ((challenger3V6BatchG G).sampleIndices (logMaxHeight params.logBlowup (claimShape claims))
        params.numQueries st).toArray := ⟨_, rfl⟩
  obtain ⟨hl, hlt⟩ := sampleIndices_v6G G (logMaxHeight params.logBlowup (claimShape claims))
    params.numQueries st
  rw [hst]
  refine ⟨by rw [List.size_toArray, hl], fun t ht => ?_⟩
  exact hlt _ (getD_toArray_mem (hl.symm ▸ ht))

/-- `verifyClaimsFromTensor` under oracle `G`, conjunct by conjunct. -/
theorem verifyClaimsFromTensor_of_partsG (G : ByteOracleFn) {s : Cryptix.CertiFRI.P3.ChallengerState}
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof}
    (hw : widthsUniform claims = true)
    (hs : Fri.shapeOk (F := Goldilocks) params (claimShape claims) (claims.map (·.commitment))
      (claimPoints claims) (claimValues claims) proof = true)
    (hr : PcsRunG G s params claims proof) :
    verifyClaimsFromTensor (v6InputMmcsG G) (v6FriMmcsG G) (challenger3V6BatchG G)
      s params claims proof = true := by
  have hlt : (List.range params.numQueries).all (fun t =>
      decide ((pcsChallengesG G s params claims proof).indices.getD t 0 <
        2 ^ logMaxHeight params.logBlowup (claimShape claims))) = true := by
    rw [List.all_eq_true]
    intro t ht
    exact decide_eq_true ((pcsChallengesG_indices G s params claims proof).2 t (List.mem_range.mp ht))
  have hn : ((pcsChallengesG G s params claims proof).indices.size == params.numQueries) = true :=
    beq_iff_eq.mpr (pcsChallengesG_indices G s params claims proof).1
  show (widthsUniform claims && (Fri.shapeOk (F := Goldilocks) params (claimShape claims)
      (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) proof &&
    ((pcsChallengesG G s params claims proof).powOk
      && ((pcsChallengesG G s params claims proof).indices.size == params.numQueries)
      && (List.range params.numQueries).all (fun t =>
        decide ((pcsChallengesG G s params claims proof).indices.getD t 0 <
          2 ^ logMaxHeight params.logBlowup (claimShape claims)))
      && inputChecks (v6InputMmcsG G) params (claimShape claims) (claims.map (·.commitment))
        proof.inputOpenings (pcsChallengesG G s params claims proof).indices
      && (pcsResults params claims proof (pcsChallengesG G s params claims proof)).all (·.ok)
      && commitChecks (v6FriMmcsG G) params.numQueries
        (logMaxHeight params.logBlowup (claimShape claims)) (numRounds params (claimShape claims))
        proof.commitPhaseCommits proof.commitPhaseOpenings
        (pcsChallengesG G s params claims proof).indices
        ((pcsResults params claims proof (pcsChallengesG G s params claims proof)).map
          (·.rows))))) = true
  rw [hw, hs, hr.powOk, hn, hlt, hr.input, hr.queries, hr.commits]
  rfl

/-- An accepted `mmcsVerifyMultiG G` check has one row set per query index. -/
theorem mmcsVerifyMultiG_len (G : ByteOracleFn) {cap : DigestBytesList} {rows : U64List3}
    {lhs : NatList} {indices : BitListList} {proof : DigestBytesList} {logMax : Nat}
    (h : mmcsVerifyMultiG G cap rows lhs indices proof logMax ≠ 0) :
    u64List3Len rows = bitListListLen indices :=
  WireBridgeG.mmcsVerifyMultiG_len G h

/-- Every step an accepted `verifyCommitMultiG G` walks has one sibling row per query index. -/
theorem verifyCommitMultiG_sibs (G : ByteOracleFn) :
    ∀ (steps : CommitPhaseMultiStepList) (comms : MerkleCapList) (rows : U64List3)
      (indices : BitListList) (logCur maxLogArity : Nat),
      verifyCommitMultiG G steps comms rows indices logCur maxLogArity = 1 →
      ∀ st ∈ commitStepListToList steps, extGlListListLen st.siblingValues = bitListListLen indices
  | .nil, _, _, _, _, _, _ => by simp [commitStepListToList]
  | .cons _ _, .nil, _, _, _, _, h => by simp [verifyCommitMultiG] at h
  | .cons st srest, .cons c crest, rows, indices, logCur, mla, h => by
    intro st' hst'
    simp only [verifyCommitMultiG] at h
    by_cases h1 : (st.logArity == 0 || decide (st.logArity > mla) || decide (logCur < st.logArity))
      = true
    · rw [ite_eq_left h1] at h; cases h
    rw [ite_eq_right h1] at h
    by_cases h2 : (extGlListListLen st.siblingValues != bitListListLen indices) = true
    · rw [ite_eq_left h2] at h; cases h
    rw [ite_eq_right h2] at h
    by_cases h3 : ((peelRoundRows rows).ok == 0) = true
    · rw [ite_eq_left h3] at h; cases h
    rw [ite_eq_right h3] at h
    by_cases h4 : (mmcsVerifyMultiG G c (peelRoundRows rows).roundRows
        (.cons (logCur - st.logArity) .nil) (dropIndexBits indices st.logArity) st.openingProof
        (logCur - st.logArity) == 0) = true
    · rw [ite_eq_left h4] at h; cases h
    rw [ite_eq_right h4] at h
    simp only [commitStepListToList, List.mem_cons] at hst'
    rcases hst' with rfl | hst'
    · simpa using h2
    · rw [verifyCommitMultiG_sibs G srest crest _ _ _ _ h st' hst', bitListListLen_dropIndexBits]

/-- In an accepted `pcsFriVerifyG G` run, every input batch has rows for `numQueries` queries and
every commit-phase step has `numQueries` sibling rows. -/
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
  have hstep : ∀ {c : Prop} [Decidable c] {t : Nat}, (if c then 0 else t) = 1 → ¬ c ∧ t = 1 := by
    intro c _ t h
    by_cases hc : c
    · rw [ite_eq_left hc] at h; cases h
    · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩
  obtain ⟨-, hok⟩ := hstep hok
  obtain ⟨-, hok⟩ := hstep hok
  obtain ⟨-, hok⟩ := hstep hok
  obtain ⟨-, hok⟩ := hstep hok
  obtain ⟨-, hok⟩ := hstep hok
  obtain ⟨-, hok⟩ := hstep hok
  obtain ⟨-, hok⟩ := hstep hok
  obtain ⟨-, hok⟩ := hstep hok
  obtain ⟨-, hok⟩ := hstep hok
  set logGmax := sumNatList (extractStepArities opening.commitPhaseOpenings) +
    (logBlowup + logFinalPolyLen)
  obtain ⟨-, hok⟩ := hstep hok
  obtain ⟨-, hok⟩ := hstep hok
  have hlen : ∀ st, bitListListLen (sampleQueryIndicesG G st numQueries logGmax) = numQueries :=
    fun st => CoreSpec.sampleQueryIndicesG_len G st numQueries logGmax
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
  obtain ⟨hs1, hok⟩ := hstep hok
  obtain ⟨hs2, hok⟩ := hstep hok
  obtain ⟨hsq, hok⟩ := hstep hok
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
      obtain ⟨-, hok⟩ := hstep hok
      obtain ⟨-, hv⟩ := hstep hok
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
      obtain ⟨hp0, hok⟩ := hstep hok
      have l4 := (mmcsVerifyMultiG_len G (by simpa using hp0)).trans
        ((bitListListLen_dropIndexBits _ _).trans (hlen _))
      obtain ⟨-, hv⟩ := hstep hok
      refine ⟨fun o ho => ?_, fun st hst =>
        (verifyCommitMultiG_sibs G _ _ _ _ _ _ hv st hst).trans (hlen _)⟩
      simp only [batchOpeningListToList, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl <;> assumption

private theorem shapeDegrees_of_claims {p : StarkWire.ShardProof} {P : Wire.ShardProof}
    {params : FriParams} {claims : PcsClaims} (hP : ShardRel p P)
    (hcl : claimsShapeOk params P.logDegrees claims P.openingProof = true) :
    ShapeDegrees p.logDegrees (claimShape claims) ∧ p.logDegrees ≠ .nil := by
  simp only [claimsShapeOk, Bool.and_eq_true] at hcl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hflat⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hdeg1⟩, hdeg2⟩ := hcl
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
  refine ⟨hsd, fun h0 => ?_⟩
  have hf0 : (claimShape claims).flatten ≠ [] := by simpa using hflat
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hf0
  have := hsd.1 x hx
  rw [h0] at this
  simp [natListToList] at this

/-- `Fri.shapeOk` from an accepted `verifyShardWithFloorG G 1` run under `mirrorShapeOk`,
`tensorCapOk`, and `claimsShapeOk`. -/
theorem friShapeOk_of_mirrorG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {claims : PcsClaims}
    {wS1 wS2 wQ wP : NatList}
    (hshape : mirrorShapeOk wS1 wS2 wQ wP p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (htc : tensorCapOk sys.fri (claimShape claims) = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees claims P.openingProof = true) :
    Fri.shapeOk (F := Goldilocks) sys.fri (claimShape claims) (claims.map (·.commitment))
      (claimPoints claims) (claimValues claims) P.openingProof = true := by
  have hsa := CoreSpec.verifyShardG_core_sound G
    (show (verifyShardG G m header shard p input lch fch z0m pins).ok = 1 from hok)
  have hpcs := hsa.pcs_accepted
  obtain ⟨hcIn, hcSt⟩ := pcsFriVerifyG_counts G hpcs.raw_accepted
  obtain ⟨-, hd, hf, hsch⟩ := (mirrorShapeOk_spec _ _ _ _ _ _ _ _ _).mp hshape
  obtain ⟨hma1, -, hstepsB⟩ := (foldScheduleOk_spec _ _).mp hsch
  obtain ⟨hlfp0, -⟩ := (finalPolyConstOk_spec _ _).mp hf
  have hfri := toPinnedSystem_fri hs
  have hlb : sys.fri.logBlowup = m.params.logBlowup := by rw [hfri, hrel.1.1]; rfl
  have hlfp : sys.fri.logFinalPolyLen = m.params.logFinalPolyLen := by
    rw [hfri, hrel.1.2.2.1]; rfl
  have hmla : sys.fri.maxLogArity = m.params.maxLogArity := by rw [hfri, hrel.1.2.2.2.1]; rfl
  have hnq : sys.fri.numQueries = m.params.numQueries := by rw [hfri, hrel.1.2.2.2.2.1]; rfl
  obtain ⟨hsd, hne⟩ := shapeDegrees_of_claims hP hcl
  simp only [claimsShapeOk, Bool.and_eq_true] at hcl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hflat⟩, hnp⟩, hpts⟩, hvals⟩, hio⟩, hrows⟩, -⟩, -⟩ := hcl
  have htc' := htc
  simp only [tensorCapOk, Bool.and_eq_true, decide_eq_true_eq] at htc'
  obtain ⟨-, hR, -⟩ := schedule_eq_scheduleOfShape hd hf hsch hlb hlfp hmla hsd hne
  obtain ⟨hFcaps, hFwit, hFio, hFsteps, hFfin, -⟩ := hP.2.2.2.2.2.2.1
  have hcaps : P.openingProof.commitPhaseCommits.size = proofNumRounds p.openingProof := by
    rw [← Array.length_toList, ← hFcaps.length_eq, len_merkleCapListToList]; rfl
  have hwit : P.openingProof.commitPowWitnesses.size = proofNumRounds p.openingProof := by
    rw [← Array.length_toList, ← hFwit.length_eq, ← u64ListLen_eq, hpcs.commitPow_count]; rfl
  have hops : P.openingProof.commitPhaseOpenings.size = proofNumRounds p.openingProof := by
    rw [← Array.length_toList, ← hFsteps.length_eq, len_commitStepListToList,
      hpcs.commitOpen_count]; rfl
  have hfin : P.openingProof.finalPoly.size = sys.fri.finalPolyLen := by
    rw [← Array.length_toList, ← hFfin.length_eq, len_extGlListToList, hpcs.finalPoly_len,
      FriParams.finalPolyLen, hlfp]
  have htwo : TwoAdicOps.twoAdicity (F := Goldilocks) = 32 := rfl
  unfold Fri.shapeOk
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, hflat⟩, ?_⟩, ?_⟩, ?_⟩, hpts⟩, hvals⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
    beq_iff_eq.mpr hfin⟩, hio⟩, ?_⟩
  · rw [bne_iff_ne, hnq]; have := hsa.securityFloor.numQueries_pos; omega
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
    have hmem : P.openingProof.commitPhaseOpenings[i] ∈
        P.openingProof.commitPhaseOpenings.toList := Array.getElem_mem_toList hi
    obtain ⟨st, hst, hsr⟩ := pcs_lrel_mem hFsteps hmem
    obtain ⟨hla, hsib⟩ := hstepsB st hst
    obtain ⟨hlaR, hsibR, -⟩ := hsr
    simp only [Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← hlaR, hla]
    · rw [← Array.length_toList, ← hsibR.length_eq, len_extGlListListToList, hcSt st hst, hnq]
    · rw [Array.all_eq_true]
      intro j hj
      have hmj := Array.getElem_mem_toList hj
      obtain ⟨sib, hsibm, hsibr⟩ := pcs_lrel_mem hsibR hmj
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
      have hmo : o ∈ P.openingProof.inputOpenings.toList :=
        Array.mem_toList_iff.mpr (Array.mem_of_getElem? hob)
      obtain ⟨mo, hmo', hor⟩ := pcs_lrel_mem hFio hmo
      rw [← Array.length_toList, ← hor.1.length_eq, len_u64List3ToList, hcIn mo hmo', hnq]

/-- The PCS check of one shard under oracle `G` from `verifyShardWithFloorG G 1`, `mirrorShapeOk`,
`tensorCapOk`, `claimsShapeOk`, and `PcsRunG G`. -/
theorem pcs_of_checksG (G : ByteOracleFn) {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    {claims : PcsClaims} {wS1 wS2 wQ wP : NatList}
    (hshape : mirrorShapeOk wS1 wS2 wQ wP p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (htc : tensorCapOk sys.fri (claimShape claims) = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees claims P.openingProof = true)
    (hrun : PcsRunG G s sys.fri claims P.openingProof) :
    (if (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity then
        verifyClaimsFromTensorMultiArity (v6InputMmcsG G) (v6FriMmcsG G) (challenger3V6BatchG G)
          s sys.fri claims P.openingProof
      else
        verifyClaimsFromTensor (v6InputMmcsG G) (v6FriMmcsG G) (challenger3V6BatchG G)
          s sys.fri claims P.openingProof) = true := by
  obtain ⟨-, -, -, hsch⟩ := (mirrorShapeOk_spec _ _ _ _ _ _ _ _ _).mp hshape
  rw [multiArity_eq_false hrel ((foldScheduleOk_spec _ _).mp hsch).1]
  have hw : widthsUniform claims = true := by
    simp only [claimsShapeOk, Bool.and_eq_true] at hcl
    exact hcl.1.1.1.1.1.1.1.1
  exact verifyClaimsFromTensor_of_partsG G hw
    (friShapeOk_of_mirrorG G hrel hs hok hP hshape htc hcl) hrun

/-- Per-shard checks beyond the mirror's acceptance under oracle `G`, with the PCS check replaced
by `shardMirrorShapeOk`, `claimsShapeOk`, and `PcsRunG G`, parameterized by `qlog`. -/
structure ShardChecksQG (G : ByteOracleFn) (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (m : SysKey) (sys : System Goldilocks Digest) (p : StarkWire.ShardProof)
    (P : Wire.ShardProof) (pinsA : Array (Array GoldilocksExt3)) (z0 : GoldilocksExt3)
    (s : Cryptix.CertiFRI.P3.ChallengerState) (shard : Nat) : Prop where
  bufSize : ((challenger3V6BatchG G).observeAll
    ((challenger3V6BatchG G).observe s (observeNat shard))
    (secondMessage P)).input.size ≤ 1024 * 2 ^ 64
  prep : PrepAligned m sys p P
  shape : Stark.shapeOkWith qlog sys P = true
  zeta : zetaOk P
    (mainChallenges (challenger3V6BatchG G)
      ((challenger3V6BatchG G).observe s (observeNat shard)) P).zeta = true
  pinPoint : pinningPointOk sys.fri.logBlowup P z0 = true
  tensorCap : tensorCapOk sys.fri (claimShape (openingClaimsPinned sys P
    (mainChallenges (challenger3V6BatchG G)
      ((challenger3V6BatchG G).observe s (observeNat shard)) P).zeta z0 pinsA)) = true
  mirrorShape : shardMirrorShapeOk m p = true
  claims : claimsShapeOk sys.fri P.logDegrees (openingClaimsPinned sys P
    (mainChallenges (challenger3V6BatchG G)
      ((challenger3V6BatchG G).observe s (observeNat shard)) P).zeta z0 pinsA)
    P.openingProof = true
  run : PcsRunG G
    (mainChallenges (challenger3V6BatchG G)
      ((challenger3V6BatchG G).observe s (observeNat shard)) P).state
    sys.fri (openingClaimsPinned sys P
      (mainChallenges (challenger3V6BatchG G)
        ((challenger3V6BatchG G).observe s (observeNat shard)) P).zeta z0 pinsA)
    P.openingProof

/-- Batch checks beyond the mirror's acceptance under oracle `G`, with `ShardChecksQG` for every
shard, parameterized by `qlog`. -/
structure BatchChecksQG (G : ByteOracleFn) (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (sys : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop where
  firstSize : ((challenger3V6BatchG G).observeAll (v6BatchInit k)
    (batchFirstMessage sys a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64
  pinnedSize : ((challenger3V6BatchG G).observeAll (WireBridgeG.zOfG G (v6BatchInit k) sys a).2
    (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64
  residual : (a.batch.proofs.foldl (fun total proof => total + residual proof)
    (messagesAccumulator (WireBridgeG.lcOfG G (v6BatchInit k) sys a).1
      (WireBridgeG.lcOfG G (v6BatchInit k) sys a).2.1 (msgsOf a)).2 == 0) = true
  shards : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    ShardChecksQG G qlog m sys p P (a.pinned.getD i #[])
      (WireBridgeG.zOfG G (v6BatchInit k) sys a).1
      (WireBridgeG.lcOfG G (v6BatchInit k) sys a).2.2 i

/-- `ShardChecksQG` with the shipped shape check `Stark.quotientLog`. -/
abbrev ShardChecksG (G : ByteOracleFn) := ShardChecksQG G Stark.quotientLog

/-- `BatchChecksQG` with the shipped shape check `Stark.quotientLog`. -/
abbrev BatchChecksG (G : ByteOracleFn) := BatchChecksQG G Stark.quotientLog

/-- `BatchChecksQG G qlog` implies `WireBridgeG.BatchObligationsQG qlog G` for a batch accepted by
`verifyRootBytesWithFloorG G 1`. -/
theorem batchObligations_of_checksG (G : ByteOracleFn)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S)
    (hc : BatchChecksQG G qlog k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    WireBridgeG.BatchObligationsQG qlog G k (readSystem (ofBytes kb.data.toList)).val S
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
  obtain ⟨-, -, hvb, -⟩ := WireBridgeG.verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hvb
  obtain ⟨-, -, hplen, -, -, hshs⟩ := WireBridgeG.verifyBatchWithFloorG_parts G hvb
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
  have hok := WireBridgeG.verifyShardsG_at G _ _ _ _ _ _ _ _ _ hne0 i _ _
    (List.getElem?_eq_getElem hih) hp
  rw [Nat.zero_add] at hok
  obtain ⟨P', hP1, hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  have hP'' : a.batch.proofs.toList[i]? = some P := by
    rw [Array.getElem?_toList]; exact hP'
  rw [hP''] at hP1
  cases hP1
  exact ⟨hci.bufSize, hci.prep, hci.shape, hci.zeta, hci.pinPoint, hci.tensorCap,
    pcs_of_checksG G hrel hS hok hPrel hci.mirrorShape hci.tensorCap hci.claims hci.run⟩

/-- Oracle-parameterized pinned byte-level verifier from `verifyRootBytesWithFloorG G 1` and
`BatchChecksG G`. -/
theorem verifyBatchBytesPinnedOf_of_checksG (G : ByteOracleFn)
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
      BatchChecksG G k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    WireBridgeG.verifyBatchBytesPinnedOf G kb cb pb = true :=
  WireBridgeG.verifyBatchBytesPinnedOf_of_obligationsG G hacc hk hkey hunseg hwt hcov hK
    fun a S ha hS => batchObligations_of_checksG G hacc hk hkey ha hS (hc a S ha hS)

/-- `verifyBatchBytesPinnedOf_of_checksG` for `WireBridgeG.verifyBatchBytesPinnedQOf qlog G`. -/
theorem verifyBatchBytesPinnedQOf_of_checksG (G : ByteOracleFn)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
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
      BatchChecksQG G qlog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    WireBridgeG.verifyBatchBytesPinnedQOf qlog G kb cb
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true :=
  WireBridgeG.verifyBatchBytesPinnedQOf_of_obligationsG G hacc hk hkey hunseg hwt hcov hK
    fun a S ha hS => batchObligations_of_checksG G hacc hk hkey ha hS (hc a S ha hS)

/-- An accepting `verifyMultiStarkProofPureG G` run yields
`WireBridgeG.verifyBatchBytesPinnedQOf qlog G` together with the concrete packed BLAKE3 digests of
the key and claims bytes. -/
theorem verifyBatchBytesPinnedQOf_of_recursionEntryG (G : ByteOracleFn)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {sd cd : Digest32Words} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyMultiStarkProofPureG G sd cd
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hcov : ∀ a, decodeBatchPinned pb = some a → preambleClaimsOk k a.batch.preamble = true)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    (hc : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
      BatchChecksQG G qlog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    WireBridgeG.verifyBatchBytesPinnedQOf qlog G kb cb
        (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd := by
  obtain ⟨hroot, hs, hcl⟩ := EntryBuffers.recursionEntryG_mirrorAccepts_digests G hacc
  exact ⟨verifyBatchBytesPinnedQOf_of_checksG G hroot hk hkey hunseg hwt hcov hK hc, hs, hcl⟩

/-- An accepting `verifyMultiStarkProofPureG G` run yields `WireBridgeG.verifyBatchBytesPinnedOf G`
together with the concrete packed BLAKE3 digests of the key and claims bytes. -/
theorem verifyBatchBytesPinnedOf_of_recursionEntryG (G : ByteOracleFn)
    {sd cd : Digest32Words} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyMultiStarkProofPureG G sd cd
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hcov : ∀ a, decodeBatchPinned pb = some a → preambleClaimsOk k a.batch.preamble = true)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    (hc : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
      BatchChecksG G k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    WireBridgeG.verifyBatchBytesPinnedOf G kb cb pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd :=
  verifyBatchBytesPinnedQOf_of_recursionEntryG G hacc hk hkey hunseg hwt hcov hK hc

/-- An accepting `aggrVerifyChildBytesG G` run yields
`WireBridgeG.verifyBatchBytesPinnedQOf qlog G` together with the child key-digest pin. -/
theorem verifyBatchBytesPinnedQOf_of_aggrChildG (G : ByteOracleFn)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {kind : Nat} {ixvmVkDigest selfVkDigest : Digest32Words} {kb cb pb : ByteArray} {k : Key}
    (hacc : aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hcov : ∀ a, decodeBatchPinned pb = some a → preambleClaimsOk k a.batch.preamble = true)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    (hc : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
      BatchChecksQG G qlog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    WireBridgeG.verifyBatchBytesPinnedQOf qlog G kb cb
        (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) =
        childVkDigest kind ixvmVkDigest selfVkDigest := by
  obtain ⟨hpin, hroot⟩ := EntryBuffers.aggrVerifyChildBytesG_mirrorAccepts G hacc
  exact ⟨verifyBatchBytesPinnedQOf_of_checksG G hroot hk hkey hunseg hwt hcov hK hc, hpin⟩

/-- An accepting `aggrVerifyChildBytesG G` run yields `WireBridgeG.verifyBatchBytesPinnedOf G`
together with the child key-digest pin. -/
theorem verifyBatchBytesPinnedOf_of_aggrChildG (G : ByteOracleFn)
    {kind : Nat} {ixvmVkDigest selfVkDigest : Digest32Words} {kb cb pb : ByteArray} {k : Key}
    (hacc : aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hcov : ∀ a, decodeBatchPinned pb = some a → preambleClaimsOk k a.batch.preamble = true)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    (hc : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
      BatchChecksG G k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    WireBridgeG.verifyBatchBytesPinnedOf G kb cb pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) =
        childVkDigest kind ixvmVkDigest selfVkDigest :=
  verifyBatchBytesPinnedQOf_of_aggrChildG G hacc hk hkey hunseg hwt hcov hK hc

/-! ## Section 3: PCS Run (`WireBridge.PcsRun`) -/

/-- CertiFRI tensor challenges that agree with the oracle-parameterized mirror's column, opening,
and folding challenges (`ExtRel`) and query index bits, of `logGmax` valid bits each. -/
structure ChalAgreeG (G : ByteOracleFn) (a : PcsArgs)
    (ch : TensorChallenges GoldilocksExt3) : Prop where
  col : LRel ExtRel (extGlListToList (Struct.PcsArgs.colResG G a).vals)
    ch.schedule.colChallenges.toList
  open_ : LRel ExtRel (extGlListToList (Struct.PcsArgs.openResG G a).vals)
    ch.schedule.openChallenges.toList
  betas : LRel ExtRel (extGlListToList (Struct.PcsArgs.betaResG G a).vals) ch.betas.toList
  indices : LRel (fun bits i => bitsToNum bits = i)
    (bitListListToList (Struct.PcsArgs.indicesG G a)) ch.indices.toList
  valid : ValidQueryIndices a.logGmax (Struct.PcsArgs.indicesG G a)

/-- At any tensor challenges agreeing with the mirror under oracle `G`, CertiFRI's input commitment
checks (`inputChecks (v6InputMmcsG G)`) pass. -/
def PcsInputAgreeG (G : ByteOracleFn) (a : PcsArgs) (params : FriParams) (claims : PcsClaims)
    (proof : PcsProof) : Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3, ChalAgreeG G a ch →
    inputChecks (v6InputMmcsG G) params (claimShape claims) (claims.map (·.commitment))
      proof.inputOpenings ch.indices = true

/-- At any tensor challenges agreeing with the mirror under oracle `G`, every query passes
CertiFRI's `checkQueryTensor`. -/
def PcsQueriesAgreeG (G : ByteOracleFn) (a : PcsArgs) (params : FriParams) (claims : PcsClaims)
    (proof : PcsProof) : Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3, ChalAgreeG G a ch →
    (pcsResults params claims proof ch).all (·.ok) = true

/-- At any tensor challenges agreeing with the mirror under oracle `G`, CertiFRI's commit-phase
commitment checks (`commitChecks (v6FriMmcsG G)`) pass. -/
def PcsCommitsAgreeG (G : ByteOracleFn) (a : PcsArgs) (params : FriParams) (claims : PcsClaims)
    (proof : PcsProof) : Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3, ChalAgreeG G a ch →
    commitChecks (v6FriMmcsG G) params.numQueries (logMaxHeight params.logBlowup (claimShape claims))
      (numRounds params (claimShape claims)) proof.commitPhaseCommits proof.commitPhaseOpenings
      ch.indices ((pcsResults params claims proof ch).map (·.rows)) = true

/-- The challenges of an accepted `pcsFriVerifyG G` run agree with `pcsChallengesG G` and pass
every proof-of-work check. -/
theorem pcsChallengesG_agree (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof} (hF : FriRel a.opening proof)
    {wS1 wS2 wQ wP : NatList}
    (hshape : mirrorShapeOk wS1 wS2 wQ wP a.logDegrees a.logBlowup a.logFinalPolyLen
      a.maxLogArity a.opening = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hma : params.maxLogArity = a.maxLogArity) (hnq : params.numQueries = a.numQueries)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (hsd : ShapeDegrees a.logDegrees (claimShape claims)) (hne : a.logDegrees ≠ .nil)
    (htc : tensorCapOk params (claimShape claims) = true)
    (hlay : pcsLayoutOk a params claims = true) (hwb : witnessBytesOk a.opening = true)
    (hbuf : pcsBufferOk s params claims proof = true) :
    (pcsChallengesG G s params claims proof).powOk = true ∧
      ChalAgreeG G a (pcsChallengesG G s params claims proof) := by
  obtain ⟨-, hd, hf, hsch⟩ := (mirrorShapeOk_spec _ _ _ _ _ _ _ _ _).mp hshape
  obtain ⟨hn, hR, -⟩ := schedule_eq_scheduleOfShape hd hf hsch hlb hfp hma hsd hne
  obtain ⟨-, -, hstepsB⟩ := (foldScheduleOk_spec _ _).mp hsch
  have hgm := logGmax_of_shape (logBlowup := a.logBlowup) hsch hf
  simp only [pcsLayoutOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    beq_iff_eq] at hlay
  obtain ⟨⟨⟨hobs, hvne⟩, hW⟩, hO⟩ := hlay
  have htc' := htc
  simp only [tensorCapOk, defaultTensorChallengeCap, Bool.and_eq_true, decide_eq_true_eq] at htc'
  have hkc : CompressWrapPure.tensorNumChallenges a.maxW =
      Fri.tensorNumChallenges (maxWidth (claimShape claims)) := by
    rw [hW]
    exact tensorNumChallenges_eq
      (le_of_tensorNumChallenges_le (le_trans (Nat.le_add_right _ _) (of_decide_eq_true htc'.2)))
  have hko : CompressWrapPure.tensorNumChallenges a.maxOpen =
      Fri.tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)) := by
    rw [hO]
    exact tensorNumChallenges_eq
      (le_of_tensorNumChallenges_le (le_trans (Nat.le_add_left _ _) (of_decide_eq_true htc'.2)))
  obtain ⟨hwv, hqv⟩ := witnessBytesOk_spec hwb
  obtain ⟨hpow, hcol, hopen, hbet, hidx, hval⟩ := EntryBuffers.pcsChallengesG_bridge G hacc hrel hF
    hobs hvne hkc hko hR (by rw [hn, PcsArgs.logGmax, hgm]) hcb hqb hnq hcb32 hqb32
    (fun st hst => (hstepsB st hst).1) hwv hqv
    ((EntryBuffers.pcsBufferOk_eq_true_iff_G G s params claims proof).mp hbuf)
  exact ⟨hpow, ⟨hcol, hopen, hbet, hidx, hval⟩⟩

/-- `PcsRunG G` from an accepted `pcsFriVerifyG G` run, the mirror's shape and runnable checks,
and `PcsInputAgreeG G`, `PcsQueriesAgreeG G`, `PcsCommitsAgreeG G`. -/
theorem pcsRunG_of_agree (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof} (hF : FriRel a.opening proof)
    {wS1 wS2 wQ wP : NatList}
    (hshape : mirrorShapeOk wS1 wS2 wQ wP a.logDegrees a.logBlowup a.logFinalPolyLen
      a.maxLogArity a.opening = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hma : params.maxLogArity = a.maxLogArity) (hnq : params.numQueries = a.numQueries)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (hsd : ShapeDegrees a.logDegrees (claimShape claims)) (hne : a.logDegrees ≠ .nil)
    (htc : tensorCapOk params (claimShape claims) = true)
    (hlay : pcsLayoutOk a params claims = true) (hwb : witnessBytesOk a.opening = true)
    (hbuf : pcsBufferOk s params claims proof = true)
    (hin : PcsInputAgreeG G a params claims proof) (hq : PcsQueriesAgreeG G a params claims proof)
    (hc : PcsCommitsAgreeG G a params claims proof) :
    PcsRunG G s params claims proof := by
  obtain ⟨hpow, hag⟩ := pcsChallengesG_agree G hacc hrel hF hshape hlb hfp hma hnq hcb hqb hcb32
    hqb32 hsd hne htc hlay hwb hbuf
  exact ⟨hpow, hin _ hag, hq _ hag, hc _ hag⟩

/-- The PCS check of one shard under oracle `G` from `verifyShardWithFloorG G 1`, related
challenger states, the runnable checks `pcsLayoutOk`, `witnessBytesOk`, `pcsBufferOk`, and the
three agreement predicates `PcsInputAgreeG G`, `PcsQueriesAgreeG G`, `PcsCommitsAgreeG G`. -/
theorem pcs_of_mirrorG (G : ByteOracleFn) {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hch : ChallengerRel { input := input, output := .nil } s) (hsh : shard < 2 ^ 32)
    (hbuf : ((challenger3V6BatchG G).observeAll
      ((challenger3V6BatchG G).observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    {claims : PcsClaims}
    (hshape : shardMirrorShapeOk m p = true)
    (htc : tensorCapOk sys.fri (claimShape claims) = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees claims P.openingProof = true)
    (hlay : pcsLayoutOk (shardPcsArgsG G m p input shard z0m pins) sys.fri claims = true)
    (hwb : witnessBytesOk p.openingProof = true)
    (hpb : pcsBufferOk (mainChallenges (challenger3V6BatchG G)
      ((challenger3V6BatchG G).observe s (observeNat shard)) P).state sys.fri claims P.openingProof
      = true)
    (hin : PcsInputAgreeG G (shardPcsArgsG G m p input shard z0m pins) sys.fri claims
      P.openingProof)
    (hq : PcsQueriesAgreeG G (shardPcsArgsG G m p input shard z0m pins) sys.fri claims
      P.openingProof)
    (hc : PcsCommitsAgreeG G (shardPcsArgsG G m p input shard z0m pins) sys.fri claims
      P.openingProof) :
    (if (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity then
        verifyClaimsFromTensorMultiArity (v6InputMmcsG G) (v6FriMmcsG G) (challenger3V6BatchG G)
          (mainChallenges (challenger3V6BatchG G)
            ((challenger3V6BatchG G).observe s (observeNat shard)) P).state sys.fri claims
          P.openingProof
      else
        verifyClaimsFromTensor (v6InputMmcsG G) (v6FriMmcsG G) (challenger3V6BatchG G)
          (mainChallenges (challenger3V6BatchG G)
            ((challenger3V6BatchG G).observe s (observeNat shard)) P).state sys.fri claims
          P.openingProof) = true := by
  have hsa := CoreSpec.verifyShardG_core_sound G
    (show (verifyShardG G m header shard p input lch fch z0m pins).ok = 1 from hok)
  have hacc : Struct.PcsArgs.AcceptsG G (shardPcsArgsG G m p input shard z0m pins) :=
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
  obtain ⟨hsd, hne⟩ := shapeDegrees_of_claims hP hcl
  have hrun := pcsRunG_of_agree G hacc hrelZ hP.2.2.2.2.2.2.1 hshape hlb hlfp hmla hnq hcb hqb
    hsa.securityFloor.commitPow_le hsa.securityFloor.queryPow_le hsd hne htc hlay hwb hpb hin hq hc
  exact pcs_of_checksG G hrel hs hok hP hshape htc hcl hrun

/-! ## Section 4: Batch with Reduced PCS Run (`WireBridge.PcsRunBatch`) -/

/-- Per-shard checks beyond the mirror's acceptance under oracle `G`, with `PcsRunG G` replaced by
`pcsLayoutOk`, `witnessBytesOk`, `pcsBufferOk`, and the three agreement predicates, parameterized
by `qlog`. -/
structure ShardChecksMQG (G : ByteOracleFn) (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (m : SysKey) (sys : System Goldilocks Digest) (p : StarkWire.ShardProof)
    (P : Wire.ShardProof) (pinsA : Array (Array GoldilocksExt3)) (z0 : GoldilocksExt3)
    (s : Cryptix.CertiFRI.P3.ChallengerState) (shard : Nat) (minput : ByteList) (z0m : ExtGl)
    (pins : ExtGlListList) : Prop where
  bufSize : ((challenger3V6BatchG G).observeAll
    ((challenger3V6BatchG G).observe s (observeNat shard))
    (secondMessage P)).input.size ≤ 1024 * 2 ^ 64
  prep : PrepAligned m sys p P
  shape : Stark.shapeOkWith qlog sys P = true
  zeta : zetaOk P
    (mainChallenges (challenger3V6BatchG G)
      ((challenger3V6BatchG G).observe s (observeNat shard)) P).zeta = true
  pinPoint : pinningPointOk sys.fri.logBlowup P z0 = true
  tensorCap : tensorCapOk sys.fri (claimShape (openingClaimsPinned sys P
    (mainChallenges (challenger3V6BatchG G)
      ((challenger3V6BatchG G).observe s (observeNat shard)) P).zeta z0 pinsA)) = true
  mirrorShape : shardMirrorShapeOk m p = true
  claims : claimsShapeOk sys.fri P.logDegrees (openingClaimsPinned sys P
    (mainChallenges (challenger3V6BatchG G)
      ((challenger3V6BatchG G).observe s (observeNat shard)) P).zeta z0 pinsA)
    P.openingProof = true
  layout : pcsLayoutOk (shardPcsArgsG G m p minput shard z0m pins) sys.fri
    (openingClaimsPinned sys P
      (mainChallenges (challenger3V6BatchG G)
        ((challenger3V6BatchG G).observe s (observeNat shard)) P).zeta z0 pinsA) = true
  witnessBytes : witnessBytesOk p.openingProof = true
  pcsBuffer : pcsBufferOk
    (mainChallenges (challenger3V6BatchG G)
      ((challenger3V6BatchG G).observe s (observeNat shard)) P).state
    sys.fri (openingClaimsPinned sys P
      (mainChallenges (challenger3V6BatchG G)
        ((challenger3V6BatchG G).observe s (observeNat shard)) P).zeta z0 pinsA)
    P.openingProof = true
  inputs : PcsInputAgreeG G (shardPcsArgsG G m p minput shard z0m pins) sys.fri
    (openingClaimsPinned sys P
      (mainChallenges (challenger3V6BatchG G)
        ((challenger3V6BatchG G).observe s (observeNat shard)) P).zeta z0 pinsA)
    P.openingProof
  queries : PcsQueriesAgreeG G (shardPcsArgsG G m p minput shard z0m pins) sys.fri
    (openingClaimsPinned sys P
      (mainChallenges (challenger3V6BatchG G)
        ((challenger3V6BatchG G).observe s (observeNat shard)) P).zeta z0 pinsA)
    P.openingProof
  commits : PcsCommitsAgreeG G (shardPcsArgsG G m p minput shard z0m pins) sys.fri
    (openingClaimsPinned sys P
      (mainChallenges (challenger3V6BatchG G)
        ((challenger3V6BatchG G).observe s (observeNat shard)) P).zeta z0 pinsA)
    P.openingProof

/-- Batch checks beyond the mirror's acceptance under oracle `G`, with `ShardChecksMQG` for every
shard at the mirror's batch challenges, parameterized by `qlog`. -/
structure BatchChecksMQG (G : ByteOracleFn) (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (sys : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop where
  firstSize : ((challenger3V6BatchG G).observeAll (v6BatchInit k)
    (batchFirstMessage sys a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64
  pinnedSize : ((challenger3V6BatchG G).observeAll (WireBridgeG.zOfG G (v6BatchInit k) sys a).2
    (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64
  residual : (a.batch.proofs.foldl (fun total proof => total + residual proof)
    (messagesAccumulator (WireBridgeG.lcOfG G (v6BatchInit k) sys a).1
      (WireBridgeG.lcOfG G (v6BatchInit k) sys a).2.1 (msgsOf a)).2 == 0) = true
  shards : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    ShardChecksMQG G qlog m sys p P (a.pinned.getD i #[])
      (WireBridgeG.zOfG G (v6BatchInit k) sys a).1
      (WireBridgeG.lcOfG G (v6BatchInit k) sys a).2.2 i
      (batchChallengesG G m mb.headers mb.messages mb.pinned).input
      (batchChallengesG G m mb.headers mb.messages mb.pinned).z0
      (nextPins (restPinsN mb.pinned i))

/-- `ShardChecksMQG` with the shipped shape check `Stark.quotientLog`. -/
abbrev ShardChecksMG (G : ByteOracleFn) := ShardChecksMQG G Stark.quotientLog

/-- `BatchChecksMQG` with the shipped shape check `Stark.quotientLog`. -/
abbrev BatchChecksMG (G : ByteOracleFn) := BatchChecksMQG G Stark.quotientLog

/-- `BatchChecksMQG G qlog` implies `WireBridgeG.BatchObligationsQG qlog G` for a batch accepted by
`verifyRootBytesWithFloorG G 1`. -/
theorem batchObligations_of_mirrorChecksG (G : ByteOracleFn)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S)
    (hc : BatchChecksMQG G qlog k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    WireBridgeG.BatchObligationsQG qlog G k (readSystem (ofBytes kb.data.toList)).val S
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
  obtain ⟨hsys1, hba1, hvb, -⟩ := WireBridgeG.verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hba1 hvb
  obtain ⟨-, hn65, hplen, hbch, -, hshs⟩ := WireBridgeG.verifyBatchWithFloorG_parts G hvb
  obtain ⟨-, hbeq⟩ := WireBridgeG.batchChallengesG_pinned G hp1 hbch
  have hbch' := hbch
  rw [hbeq] at hbch'
  obtain ⟨-, -, -, hch⟩ := WireBridgeG.pinnedFiatShamirG_of_bytes G kb pb hk hS hsys1 hba1 hrelB
    hc.firstSize hc.pinnedSize hbch'
  rw [← hbeq] at hch
  have hch2 : ChallengerRel
      { input := (batchChallengesG G (readSystem (ofBytes kb.data.toList)).val
          (readBatchProof 1 (ofBytes pb.data.toList)).val.headers
          (readBatchProof 1 (ofBytes pb.data.toList)).val.messages
          (readBatchProof 1 (ofBytes pb.data.toList)).val.pinned).input, output := .nil }
      (WireBridgeG.lcOfG G (v6BatchInit k) S a).2.2 := by
    unfold WireBridgeG.lcOfG WireBridgeG.zOfG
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
  have hok := WireBridgeG.verifyShardsG_at G _ _ _ _ _ _ _ _ _ hne0 i _ _
    (List.getElem?_eq_getElem hih) hp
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
    pcs_of_mirrorG G hrel hS hok hPrel hch2 hsh hci.bufSize hci.mirrorShape hci.tensorCap
      hci.claims hci.layout hci.witnessBytes hci.pcsBuffer hci.inputs hci.queries hci.commits⟩

/-- Oracle-parameterized pinned byte-level verifier (for `qlog`) from
`verifyRootBytesWithFloorG G 1` and `BatchChecksMQG G qlog`. -/
theorem verifyBatchBytesPinnedQOf_of_mirrorChecksG (G : ByteOracleFn)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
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
      BatchChecksMQG G qlog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    WireBridgeG.verifyBatchBytesPinnedQOf qlog G kb cb
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true :=
  WireBridgeG.verifyBatchBytesPinnedQOf_of_obligationsG G hacc hk hkey hunseg hwt hcov hK
    fun a S ha hS => batchObligations_of_mirrorChecksG G hacc hk hkey ha hS (hc a S ha hS)

/-- Oracle-parameterized pinned byte-level verifier from `verifyRootBytesWithFloorG G 1` and
`BatchChecksMG G`. -/
theorem verifyBatchBytesPinnedOf_of_mirrorChecksG (G : ByteOracleFn)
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
      BatchChecksMG G k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    WireBridgeG.verifyBatchBytesPinnedOf G kb cb pb = true :=
  verifyBatchBytesPinnedQOf_of_mirrorChecksG G hacc hk hkey hunseg hwt hcov hK hc

/-! ## Section 5: Tensor-Weight-Conditioned Agreement (`WireBridge.TensorWeights`) -/

/-- The challenges of `pcsChallengesG G` agree on their tensor weights. -/
theorem pcsChallengesG_weightsAgree (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState)
    (params : FriParams) (claims : PcsClaims) (proof : PcsProof) :
    WeightsAgree params claims (pcsChallengesG G s params claims proof) :=
  ⟨rfl, rfl⟩

/-- Every query passes `checkQueryTensor` at any challenges agreeing with the mirror under
oracle `G` whose weights satisfy `WeightsAgree`. -/
def PcsQueriesAgreeWG (G : ByteOracleFn) (a : PcsArgs) (params : FriParams) (claims : PcsClaims)
    (proof : PcsProof) : Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3, ChalAgreeG G a ch → WeightsAgree params claims ch →
    (pcsResults params claims proof ch).all (·.ok) = true

/-- CertiFRI's commit-phase commitment checks (`commitChecks (v6FriMmcsG G)`) pass at any
challenges agreeing with the mirror under oracle `G` whose weights satisfy `WeightsAgree`. -/
def PcsCommitsAgreeWG (G : ByteOracleFn) (a : PcsArgs) (params : FriParams) (claims : PcsClaims)
    (proof : PcsProof) : Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3, ChalAgreeG G a ch → WeightsAgree params claims ch →
    commitChecks (v6FriMmcsG G) params.numQueries (logMaxHeight params.logBlowup (claimShape claims))
      (numRounds params (claimShape claims)) proof.commitPhaseCommits proof.commitPhaseOpenings
      ch.indices ((pcsResults params claims proof ch).map (·.rows)) = true

theorem pcsQueriesAgreeG_of_W (G : ByteOracleFn) {a : PcsArgs} {params : FriParams}
    {claims : PcsClaims} {proof : PcsProof} (h : PcsQueriesAgreeG G a params claims proof) :
    PcsQueriesAgreeWG G a params claims proof :=
  fun ch hag _ => h ch hag

theorem pcsCommitsAgreeG_of_W (G : ByteOracleFn) {a : PcsArgs} {params : FriParams}
    {claims : PcsClaims} {proof : PcsProof} (h : PcsCommitsAgreeG G a params claims proof) :
    PcsCommitsAgreeWG G a params claims proof :=
  fun ch hag _ => h ch hag

/-- `PcsRunG G` from an accepted `pcsFriVerifyG G` run, with query and commit-phase agreements
conditioned on `WeightsAgree`. -/
theorem pcsRunG_of_agreeW (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof} (hF : FriRel a.opening proof)
    {wS1 wS2 wQ wP : NatList}
    (hshape : mirrorShapeOk wS1 wS2 wQ wP a.logDegrees a.logBlowup a.logFinalPolyLen
      a.maxLogArity a.opening = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hma : params.maxLogArity = a.maxLogArity) (hnq : params.numQueries = a.numQueries)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (hsd : ShapeDegrees a.logDegrees (claimShape claims)) (hne : a.logDegrees ≠ .nil)
    (htc : tensorCapOk params (claimShape claims) = true)
    (hlay : pcsLayoutOk a params claims = true) (hwb : witnessBytesOk a.opening = true)
    (hbuf : pcsBufferOk s params claims proof = true)
    (hin : PcsInputAgreeG G a params claims proof) (hq : PcsQueriesAgreeWG G a params claims proof)
    (hc : PcsCommitsAgreeWG G a params claims proof) :
    PcsRunG G s params claims proof := by
  obtain ⟨hpow, hag⟩ := pcsChallengesG_agree G hacc hrel hF hshape hlb hfp hma hnq hcb hqb hcb32
    hqb32 hsd hne htc hlay hwb hbuf
  have hw := pcsChallengesG_weightsAgree G s params claims proof
  exact ⟨hpow, hin _ hag, hq _ hag hw, hc _ hag hw⟩

/-! ## Section 6: Concrete `keyedDigest` Specializations -/

theorem pcsRunG_keyedDigest (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) :
    PcsRunG keyedDigest s params claims proof ↔ PcsRun s params claims proof := by
  constructor
  · intro h
    refine ⟨h.powOk, ?_, h.queries, ?_⟩
    · have hi := h.input
      unfold AcceptG.v6InputMmcsOf at hi
      unfold v6InputMmcs
      rwa [ByteOracle.baseHasherOf_keyedDigest] at hi
    · have hc := h.commits
      unfold AcceptG.v6FriMmcsOf at hc
      unfold v6FriMmcs
      rwa [ByteOracle.ext3HasherOf_keyedDigest] at hc
  · intro h
    refine ⟨h.powOk, ?_, h.queries, ?_⟩
    · have hi := h.input
      unfold v6InputMmcs at hi
      unfold AcceptG.v6InputMmcsOf
      rwa [ByteOracle.baseHasherOf_keyedDigest]
    · have hc := h.commits
      unfold v6FriMmcs at hc
      unfold AcceptG.v6FriMmcsOf
      rwa [ByteOracle.ext3HasherOf_keyedDigest]

theorem chalAgreeG_keyedDigest (a : PcsArgs) (ch : TensorChallenges GoldilocksExt3) :
    ChalAgreeG keyedDigest a ch ↔ ChalAgree a ch := by
  have hc : Struct.PcsArgs.colResG keyedDigest a = a.colRes :=
    EntryBuffers.pcsColResG_keyedDigest a
  have ho : Struct.PcsArgs.openResG keyedDigest a = a.openRes :=
    EntryBuffers.pcsOpenResG_keyedDigest a
  have hb : Struct.PcsArgs.betaResG keyedDigest a = a.betaRes :=
    EntryBuffers.pcsBetaResG_keyedDigest a
  have hi : Struct.PcsArgs.indicesG keyedDigest a = a.indices :=
    EntryBuffers.pcsIndicesG_keyedDigest a
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨hc ▸ h1, ho ▸ h2, hb ▸ h3, hi ▸ h4, hi ▸ h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨hc.symm ▸ h1, ho.symm ▸ h2, hb.symm ▸ h3, hi.symm ▸ h4, hi.symm ▸ h5⟩

theorem pcsInputAgreeG_keyedDigest (a : PcsArgs) (params : FriParams) (claims : PcsClaims)
    (proof : PcsProof) :
    PcsInputAgreeG keyedDigest a params claims proof ↔ PcsInputAgree a params claims proof := by
  unfold PcsInputAgreeG PcsInputAgree v6InputMmcsG AcceptG.v6InputMmcsOf v6InputMmcs
  simp only [chalAgreeG_keyedDigest]
  rw [ByteOracle.baseHasherOf_keyedDigest]

theorem pcsQueriesAgreeG_keyedDigest (a : PcsArgs) (params : FriParams) (claims : PcsClaims)
    (proof : PcsProof) :
    PcsQueriesAgreeG keyedDigest a params claims proof ↔ PcsQueriesAgree a params claims proof := by
  simp only [PcsQueriesAgreeG, PcsQueriesAgree, chalAgreeG_keyedDigest]

theorem pcsCommitsAgreeG_keyedDigest (a : PcsArgs) (params : FriParams) (claims : PcsClaims)
    (proof : PcsProof) :
    PcsCommitsAgreeG keyedDigest a params claims proof ↔ PcsCommitsAgree a params claims proof := by
  unfold PcsCommitsAgreeG PcsCommitsAgree v6FriMmcsG AcceptG.v6FriMmcsOf v6FriMmcs
  simp only [chalAgreeG_keyedDigest]
  rw [ByteOracle.ext3HasherOf_keyedDigest]

theorem pcsQueriesAgreeWG_keyedDigest (a : PcsArgs) (params : FriParams) (claims : PcsClaims)
    (proof : PcsProof) :
    PcsQueriesAgreeWG keyedDigest a params claims proof ↔
      PcsQueriesAgreeW a params claims proof := by
  simp only [PcsQueriesAgreeWG, PcsQueriesAgreeW, chalAgreeG_keyedDigest]

theorem pcsCommitsAgreeWG_keyedDigest (a : PcsArgs) (params : FriParams) (claims : PcsClaims)
    (proof : PcsProof) :
    PcsCommitsAgreeWG keyedDigest a params claims proof ↔
      PcsCommitsAgreeW a params claims proof := by
  unfold PcsCommitsAgreeWG PcsCommitsAgreeW v6FriMmcsG AcceptG.v6FriMmcsOf v6FriMmcs
  simp only [chalAgreeG_keyedDigest]
  rw [ByteOracle.ext3HasherOf_keyedDigest]

/-! ## Section 7: Axiom Checks -/

/-- info: 'WireBridgeG.PcsBridgeRun.verifyBatchBytesPinnedOf_of_checksG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytesPinnedOf_of_checksG

/-- info: 'WireBridgeG.PcsBridgeRun.verifyBatchBytesPinnedOf_of_recursionEntryG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytesPinnedOf_of_recursionEntryG

/-- info: 'WireBridgeG.PcsBridgeRun.verifyBatchBytesPinnedOf_of_aggrChildG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytesPinnedOf_of_aggrChildG

/-- info: 'WireBridgeG.PcsBridgeRun.pcs_of_mirrorG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcs_of_mirrorG

/-- info: 'WireBridgeG.PcsBridgeRun.verifyBatchBytesPinnedOf_of_mirrorChecksG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytesPinnedOf_of_mirrorChecksG

end WireBridgeG.PcsBridgeRun
