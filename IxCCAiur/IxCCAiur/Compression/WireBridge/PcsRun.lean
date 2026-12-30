import IxCCAiur.Compression.WireBridge.PcsTranscript

/-! # `PcsRun` from the mirror's PCS check (`WireBridge.PcsRun`)

`PcsRun` asks four things of CertiFRI's run of `verifyWithTensor` at the challenges
`pcsChallenges` draws: the proof-of-work checks, the input commitments, every query's checks and
the commit-phase commitments. This module derives it from an accepted mirror PCS check.

* **The challenges** (`pcsChallenges_bridge`). The mirror and CertiFRI run the same transcript:
  from related states after `ζ` the schedule challenges, the folding challenges and the query
  indices are the mirror's (`ChalAgree`), and every proof-of-work check passes. This closes
  `powOk`. It needs the shape checks of the mirror (`mirrorShapeOk`: the round count, the
  first-domain size and the binary schedule), the claims' log-degrees (`ShapeDegrees`), the
  tensor cap (`tensorCapOk`), and three runnable checks: `pcsLayoutOk` (the mirror absorbs the
  bytes of CertiFRI's claimed values, and the two count the same widest matrix and the same
  largest number of openings at one height), `witnessBytesOk` (the grinding witnesses are words
  of bytes) and `pcsBufferOk` (the challenger's buffer stays within BLAKE3's counter range).
* **The remaining three conjuncts** are deterministic once the challenges are fixed. They are
  stated at any CertiFRI challenges that agree with the mirror's (`PcsInputAgree`,
  `PcsQueriesAgree`, `PcsCommitsAgree`); `pcsRun_of_agree` takes them as hypotheses.

`pcs_of_mirror` is `pcs_of_checks` with `PcsRun` replaced by these, for the PCS arguments of a
shard the mirror accepts (`shardPcsArgs`) from a challenger state related to the mirror's.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

/-! ## Runnable checks -/

/-- Every byte of a word is below `256`. -/
def wordBytesOk (x : U64Bytes) : Bool :=
  decide (x.b0 < 256 ∧ x.b1 < 256 ∧ x.b2 < 256 ∧ x.b3 < 256 ∧ x.b4 < 256 ∧ x.b5 < 256 ∧
    x.b6 < 256 ∧ x.b7 < 256)

theorem validU64Bytes_of_wordBytesOk {x : U64Bytes} (h : wordBytesOk x = true) :
    ValidU64Bytes x := by
  unfold ValidU64Bytes
  exact of_decide_eq_true h

/-- The grinding witnesses of the opening proof are words of bytes. -/
def witnessBytesOk (f : StarkWire.FriProof) : Bool :=
  (u64ListToList f.commitPowWitnesses).all wordBytesOk && wordBytesOk f.queryPowWitness

theorem witnessBytesOk_spec {f : StarkWire.FriProof} (h : witnessBytesOk f = true) :
    AllValid (u64ListToList f.commitPowWitnesses) ∧ ValidU64Bytes f.queryPowWitness := by
  simp only [witnessBytesOk, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun x hx => validU64Bytes_of_wordBytesOk (h.1 x hx), validU64Bytes_of_wordBytesOk h.2⟩

/-- **The layout of the opened values**, a runnable check on the mirror's PCS arguments and
CertiFRI's claims: the mirror absorbs, after `ζ`, the bytes of CertiFRI's claimed values in
CertiFRI's order (batch, matrix, point, column), there is a claimed value, and the widest opened
matrix and the largest number of (matrix, point) openings at one height are CertiFRI's
`maxWidth` and `maxOpeningsPerHeight`. -/
def pcsLayoutOk (a : PcsArgs) (params : FriParams) (claims : PcsClaims) : Bool :=
  decide (a.obs = ofUInt8List
      (obs3ListBytes ((claimValues claims).toList.map Observation.ext)).data.toList)
    && (claimValues claims).size != 0
    && a.maxW == maxWidth (claimShape claims)
    && a.maxOpen == maxOpeningsPerHeight params.logBlowup (claimShape claims)

/-- CertiFRI's challenger buffer stays within BLAKE3's counter range through the opening
proof's transcript. -/
def pcsBufferOk (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams) (claims : PcsClaims)
    (proof : PcsProof) : Bool :=
  decide ((challenger3V6Batch.observeAll s
      ((claimValues claims).toList.map Observation.ext)).input.size
    + 24 * proof.finalPoly.size + 8 * numRounds params (claimShape claims) + 80
      ≤ 1024 * 2 ^ 64)

/-! ## Agreeing challenges -/

/-- CertiFRI tensor challenges that are the mirror's: the column, opening and folding challenges
are the mirror's elements, and the query indices are the values of the mirror's index bits, of
`logGmax` valid bits each. -/
structure ChalAgree (a : PcsArgs) (ch : TensorChallenges GoldilocksExt3) : Prop where
  col : LRel ExtRel (extGlListToList a.colRes.vals) ch.schedule.colChallenges.toList
  open_ : LRel ExtRel (extGlListToList a.openRes.vals) ch.schedule.openChallenges.toList
  betas : LRel ExtRel (extGlListToList a.betaRes.vals) ch.betas.toList
  indices : LRel (fun bits i => bitsToNum bits = i) (bitListListToList a.indices)
    ch.indices.toList
  valid : ValidQueryIndices a.logGmax a.indices

/-- **The input commitments at the mirror's indices**: at any challenges that agree with the
mirror's, CertiFRI's checks of the input commitments (`inputChecks` with `prunedMmcs`) pass. -/
def PcsInputAgree (a : PcsArgs) (params : FriParams) (claims : PcsClaims) (proof : PcsProof) :
    Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3, ChalAgree a ch →
    inputChecks v6InputMmcs params (claimShape claims) (claims.map (·.commitment))
      proof.inputOpenings ch.indices = true

/-- **The queries at the mirror's challenges**: at any challenges that agree with the mirror's,
every query passes CertiFRI's `checkQueryTensor`. -/
def PcsQueriesAgree (a : PcsArgs) (params : FriParams) (claims : PcsClaims) (proof : PcsProof) :
    Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3, ChalAgree a ch →
    (pcsResults params claims proof ch).all (·.ok) = true

/-- **The commit-phase commitments at the mirror's challenges**: at any challenges that agree
with the mirror's, the rows of CertiFRI's fold chains open against the commit-phase
commitments (`commitChecks` with `prunedMmcs`). -/
def PcsCommitsAgree (a : PcsArgs) (params : FriParams) (claims : PcsClaims) (proof : PcsProof) :
    Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3, ChalAgree a ch →
    commitChecks v6FriMmcs params.numQueries (logMaxHeight params.logBlowup (claimShape claims))
      (numRounds params (claimShape claims)) proof.commitPhaseCommits proof.commitPhaseOpenings
      ch.indices ((pcsResults params claims proof ch).map (·.rows)) = true

/-! ## `PcsRun` -/

/-- **The challenges of an accepted mirror PCS check are CertiFRI's.** From related states after
`ζ`, under the mirror's shape checks and the runnable checks, CertiFRI's `pcsChallenges` passes
every proof-of-work check and agrees with the mirror's challenges. -/
theorem pcsChallenges_agree {a : PcsArgs} (hacc : a.Accepts)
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
    (pcsChallenges s params claims proof).powOk = true ∧
      ChalAgree a (pcsChallenges s params claims proof) := by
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
    exact tensorNumChallenges_eq (le_of_tensorNumChallenges_le (le_trans (Nat.le_add_right _ _) (of_decide_eq_true htc'.2)))
  have hko : CompressWrapPure.tensorNumChallenges a.maxOpen =
      Fri.tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)) := by
    rw [hO]
    exact tensorNumChallenges_eq (le_of_tensorNumChallenges_le (le_trans (Nat.le_add_left _ _) (of_decide_eq_true htc'.2)))
  obtain ⟨hwv, hqv⟩ := witnessBytesOk_spec hwb
  obtain ⟨hpow, hcol, hopen, hbet, hidx, hval⟩ := pcsChallenges_bridge hacc hrel hF hobs hvne
    hkc hko hR (by rw [hn, PcsArgs.logGmax, hgm]) hcb hqb hnq hcb32 hqb32
    (fun st hst => (hstepsB st hst).1) hwv hqv (of_decide_eq_true hbuf)
  exact ⟨hpow, ⟨hcol, hopen, hbet, hidx, hval⟩⟩

/-- **`PcsRun` from an accepted mirror PCS check.** From related states after `ζ`, under the
mirror's shape checks, the claims' log-degrees, the tensor cap and the runnable checks
`pcsLayoutOk`, `witnessBytesOk`, `pcsBufferOk`, the proof-of-work conjunct holds, and the other
three hold given `PcsInputAgree`, `PcsQueriesAgree` and `PcsCommitsAgree`. -/
theorem pcsRun_of_agree {a : PcsArgs} (hacc : a.Accepts)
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
    (hin : PcsInputAgree a params claims proof) (hq : PcsQueriesAgree a params claims proof)
    (hc : PcsCommitsAgree a params claims proof) :
    PcsRun s params claims proof := by
  obtain ⟨hpow, hag⟩ := pcsChallenges_agree hacc hrel hF hshape hlb hfp hma hnq hcb hqb hcb32
    hqb32 hsd hne htc hlay hwb hbuf
  exact ⟨hpow, hin _ hag, hq _ hag, hc _ hag⟩/-! ## One shard -/

/-- The arguments of the mirror's PCS check of the shard `p` under the key `m`, from the
challenger input `input`, at the shard index `shard`, the point `z0` and the claimed values
`pins` (`verifyShard`). -/
def shardPcsArgs (m : SysKey) (p : StarkWire.ShardProof) (input : ByteList) (shard : Nat)
    (z0 : ExtGl) (pins : ExtGlListList) : PcsArgs where
  postZetaInput := (shardFiatShamir input shard p.commitments.stage2 p.commitments.quotient
    p.intermediateAccs).postZetaInput
  stage1 := (pinnedOpenings m.params.pinning z0 p.logDegrees m.params.logBlowup
    (selectActiveCircuits m.circuits p.active).circuits
    (selectActivePrep m.prepIndices p.active).prepIndices pins p.stage1Opened
    p.preprocessedOpened).stage1
  stage2 := p.stage2Opened
  qOpened := p.quotientOpened
  prepOpt := (pinnedOpenings m.params.pinning z0 p.logDegrees m.params.logBlowup
    (selectActiveCircuits m.circuits p.active).circuits
    (selectActivePrep m.prepIndices p.active).prepIndices pins p.stage1Opened
    p.preprocessedOpened).prepOpt
  opening := p.openingProof
  s1c := p.commitments.stage1
  s2c := p.commitments.stage2
  qc := p.commitments.quotient
  prepCommit := optCommitCap m.prepCommit
  prepIndices := (selectActivePrep m.prepIndices p.active).prepIndices
  logDegrees := p.logDegrees
  zeta := (shardFiatShamir input shard p.commitments.stage2 p.commitments.quotient
    p.intermediateAccs).zeta
  logBlowup := m.params.logBlowup
  logFinalPolyLen := m.params.logFinalPolyLen
  maxLogArity := m.params.maxLogArity
  numQueries := m.params.numQueries
  commitPowBits := m.params.commitPowBits
  queryPowBits := m.params.queryPowBits
  pinning := m.params.pinning
  z0 := z0

/-- **The PCS check of one shard from the mirror, with `PcsRun` reduced.** For a shard the
mirror's `verifyShardWithFloor` accepts from the input `input`, and a CertiFRI state `s` related
to it, the PCS conjunct of `checkAfterChallengesPinned` holds at the state `mainChallenges` reaches
after the shard index, under the conditions of `pcs_of_checks` other than `PcsRun`, the runnable
checks `pcsLayoutOk`, `witnessBytesOk`, `pcsBufferOk`, and `PcsInputAgree`, `PcsQueriesAgree`,
`PcsCommitsAgree` for the shard's PCS arguments. -/
theorem pcs_of_mirror {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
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
    (hin : PcsInputAgree (shardPcsArgs m p input shard z0m pins) sys.fri claims P.openingProof)
    (hq : PcsQueriesAgree (shardPcsArgs m p input shard z0m pins) sys.fri claims P.openingProof)
    (hc : PcsCommitsAgree (shardPcsArgs m p input shard z0m pins) sys.fri claims
      P.openingProof) :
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
  have hrun := pcsRun_of_agree hacc hrelZ hP.2.2.2.2.2.2.1 hshape hlb hlfp hmla hnq hcb hqb
    hsa.securityFloor.commitPow_le hsa.securityFloor.queryPow_le hsd hne htc hlay hwb hpb hin hq hc
  exact pcs_of_checks hrel hs hok hP hshape htc hcl hrun/-! ## Satisfiability of the runnable checks -/

/-- A round of one matrix opened at two points, one zero column. -/
def exRound2 : OpenedRound :=
  .cons (.cons (.cons (extGlOf 0) .nil) (.cons (.cons (extGlOf 0) .nil) .nil)) .nil

/-- A round of one matrix opened at one point, one zero column. -/
def exRound1 : OpenedRound := .cons (.cons (.cons (extGlOf 0) .nil) .nil) .nil

/-- The mirror's PCS arguments of one circuit of log-degree `0`, unpinned and without a fixed
trace, opened at `ζ`, `ζ·g` (main, stage 2) and `ζ` (quotient), every value zero. -/
def exArgs : PcsArgs where
  postZetaInput := .nil
  stage1 := exRound2
  stage2 := exRound2
  qOpened := exRound1
  prepOpt := .noPreprocessed
  opening := shapeProof 0 .nil (.cons extZero .nil)
  s1c := .nil
  s2c := .nil
  qc := .nil
  prepCommit := .nil
  prepIndices := .cons .noIdx .nil
  logDegrees := .cons 0 .nil
  zeta := extZero
  logBlowup := 1
  logFinalPolyLen := 0
  maxLogArity := 1
  numQueries := 1
  commitPowBits := 0
  queryPowBits := 0
  pinning := 0
  z0 := extZero

/-- CertiFRI's claims of the same openings. -/
def exClaims : PcsClaims :=
  #[⟨default, #[⟨0, #[⟨0, #[0]⟩, ⟨0, #[0]⟩]⟩]⟩, ⟨default, #[⟨0, #[⟨0, #[0]⟩, ⟨0, #[0]⟩]⟩]⟩,
    ⟨default, #[⟨0, #[⟨0, #[0]⟩]⟩]⟩]

/-- `pcsLayoutOk` holds on claims laid out as the mirror's rounds. -/
theorem pcsLayoutOk_ex : pcsLayoutOk exArgs { (default : FriParams) with logBlowup := 1 } exClaims
    = true := by
  decide +kernel

/-- `witnessBytesOk` holds on a proof with no commit-phase witness and a zero query witness. -/
theorem witnessBytesOk_ex : witnessBytesOk (shapeProof 0 .nil (.cons extZero .nil)) = true := by
  decide

end WireBridge
