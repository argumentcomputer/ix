import IxCCAiur.Compression.Oracle.CompressWrapPureG
import IxCCAiur.Compression.Oracle.CompressWrapCoreSpecG
import IxCCAiur.Compression.WireBridge.Decoders
import IxCCAiur.Compression.WireBridge.PrepAlign
import IxCCAiur.Compression.WireBridge.Compose
import IxCCAiur.Compression.WireBridge.FixedActive
import IxCCAiur.Compression.WireBridge.RowBudget
import IxCCAiur.Compression.WireBridge.PcsLayoutDerived
import IxCCAiur.Compression.WireBridge.ProofLayoutDerived
import IxCCAiur.Compression.WireBridge.PcsQueryLoop
import IxCCAiur.Compression.WireBridge.ShapeChecks
import IxCCAiur.Compression.WireBridge.ComposePolicy
import IxCCAiur.Compression.WireBridge.Canonical

/-! # Oracle-Parametric Structural `WireBridge` Lemmas (`WireBridgeG.Struct`)

Lifts the structural `WireBridge` declarations across the eleven pure-verifier structural modules
(`Decoders`, `PrepAlign`, `Compose`, `FixedActive`, `RowBudget`, `PcsLayoutDerived`,
`ProofLayoutDerived`, `PcsQueryLoop`, `ShapeChecks`, `ComposePolicy`, and `Canonical`) from
concrete keyed BLAKE3 to an arbitrary byte-level oracle
`G : CompressWrapPureG.ByteOracleFn`, matching `CompressWrapPureG` and
`Cryptix.CertiFRI.P3.ByteOracle.challengerOf .v6Batch G`.

All hash-free definitions and lemmas are reused directly from the existing `WireBridge.*` modules.
Oracle-parameterized wrapper abbreviations (`PcsArgs.*G`, `shardPcsArgsG`, `mirrorShardArgsG`,
`zOfG`, `lcOfG`, `shardStateG`, `shardClaimsG`) are declared as `abbrev` strictly inside
`namespace WireBridgeG.Struct` so callers can unify them definitionally without polluting
`WireBridge` or `WireBridgeG`.

Zero `sorry`, zero `axiom`, zero `native_decide`, zero `bv_decide`, zero `partial`/`unsafe`;
standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false
set_option linter.unusedTactic false

namespace WireBridgeG.Struct

open StarkWire CompressWrapPure CompressWrapSpec CompressWrapPureG CompressWrapCoreSpecG WireBridge
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Exec.Stark

/-! ## Section 1: Minimal Private Structural Helpers for `CompressWrapPureG` -/

private theorem ite_ok01 {α : Type} (f : α → Nat) {c : Prop} [Decidable c] {a b : α}
    (ha : f a = 0 ∨ f a = 1) (hb : f b = 0 ∨ f b = 1) :
    f (if c then a else b) = 0 ∨ f (if c then a else b) = 1 := by
  by_cases hc : c <;> simp [hc, ha, hb]

private theorem ite_nat01 {c : Prop} [Decidable c] {a b : Nat}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (if c then a else b) = 0 ∨ (if c then a else b) = 1 := by
  by_cases hc : c <;> simp [hc, ha, hb]

private theorem ite_nat_eq_one {c : Prop} [Decidable c] {t : Nat}
    (h : (if c then 0 else t) = 1) : ¬ c ∧ t = 1 := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

private theorem ite_shard_ok {c : Prop} [Decidable c] {t : VerifyShardOut}
    (h : (if c then ({ ok := 0, lastAcc := extZero } : VerifyShardOut) else t).ok = 1) :
    ¬ c ∧ t.ok = 1 := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

private theorem ite_batch_ne_zero {c : Prop} [Decidable c] {t : VerifyBatchOut}
    (h : (if c then ({ ok := 0, claims := .nil } : VerifyBatchOut) else t).ok ≠ 0) :
    ¬ c ∧ t.ok ≠ 0 := by
  by_cases hc : c
  · simp [hc] at h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

private theorem batchFiatShamirG_ok01 (G : ByteOracleFn) (tlimbs : U64List)
    (prep : DigestBytesList) (headers : ShardHeaderList) (messages : BatchMessageList) :
    (batchFiatShamirG G tlimbs prep headers messages).ok = 0 ∨
      (batchFiatShamirG G tlimbs prep headers messages).ok = 1 := by
  unfold batchFiatShamirG
  dsimp only
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem pinnedFiatShamirG_ok01 (G : ByteOracleFn) (tlimbs : U64List)
    (prep : DigestBytesList) (headers : ShardHeaderList) (messages : BatchMessageList)
    (pinned : OpenedRound) :
    (pinnedFiatShamirG G tlimbs prep headers messages pinned).ok = 0 ∨
      (pinnedFiatShamirG G tlimbs prep headers messages pinned).ok = 1 := by
  unfold pinnedFiatShamirG
  dsimp only
  exact ite_ok01 BatchChOut.ok (Or.inl rfl)
    (ite_ok01 BatchChOut.ok (Or.inl rfl) (ite_ok01 BatchChOut.ok (Or.inl rfl) (Or.inr rfl)))

private theorem batchChallengesG_ok01 (G : ByteOracleFn) (sys : SysKey)
    (headers : ShardHeaderList) (messages : BatchMessageList) (pinned : OpenedRound) :
    (batchChallengesG G sys headers messages pinned).ok = 0 ∨
      (batchChallengesG G sys headers messages pinned).ok = 1 := by
  unfold batchChallengesG
  dsimp only
  split
  · split
    · exact Or.inl rfl
    · exact pinnedFiatShamirG_ok01 G _ _ _ _ _
  · cases pinned with
    | cons _ _ => exact Or.inl rfl
    | nil => exact batchFiatShamirG_ok01 G _ _ _ _

private theorem shardFiatShamirG_ok01 (G : ByteOracleFn) (input : ByteList) (shard : Nat)
    (s2 q : DigestBytesList) (accs : ExtGlList) :
    (shardFiatShamirG G input shard s2 q accs).ok = 0 ∨
      (shardFiatShamirG G input shard s2 q accs).ok = 1 := by
  unfold shardFiatShamirG
  dsimp only
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem verifyShardWithFloorG_ok01 (G : ByteOracleFn) (e : Nat) (sys : SysKey)
    (header : StarkWire.ShardHeader) (shard : Nat) (proof : StarkWire.ShardProof)
    (input : ByteList) (lch fch z0 : ExtGl) (pins : ExtGlListList) :
    (verifyShardWithFloorG G e sys header shard proof input lch fch z0 pins).ok = 0 ∨
      (verifyShardWithFloorG G e sys header shard proof input lch fch z0 pins).ok = 1 := by
  unfold verifyShardWithFloorG
  dsimp only
  repeat' apply ite_ok01 VerifyShardOut.ok (Or.inl rfl)
  exact Or.inr rfl

private theorem verifyShardsWithFloorG_ok01 (G : ByteOracleFn) (e : Nat) (sys : SysKey) :
    ∀ (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat)
      (input : ByteList) (lch fch z0 acc : ExtGl),
      (verifyShardsWithFloorG G e sys headers proofs pinned shard input lch fch z0 acc).ok = 0 ∨
        (verifyShardsWithFloorG G e sys headers proofs pinned shard input lch fch z0 acc).ok = 1
  | .nil, .nil, _, _, _, _, _, _, _ => Or.inr rfl
  | .nil, .cons _ _, _, _, _, _, _, _, _ => Or.inl rfl
  | .cons _ _, .nil, _, _, _, _, _, _, _ => Or.inl rfl
  | .cons _ hrest, .cons _ prest, pinned, shard, input, lch, fch, z0, acc => by
    unfold verifyShardsWithFloorG
    dsimp only
    split
    · exact Or.inl rfl
    · exact verifyShardsWithFloorG_ok01 G e sys hrest prest _ _ _ _ _ _ _

private theorem pcsCheckWitnessG_canon (G : ByteOracleFn) {input : ByteList} {witness : U64Bytes}
    {bits : Nat} (hok : (pcsCheckWitnessG G input witness bits).ok = 1) :
    glLtPBytes witness = 1 ∧ (bits = 0 → witness = u64Zero) := by
  unfold pcsCheckWitnessG at hok
  by_cases hlt : glLtPBytes witness = 0
  · simp [hlt] at hok
  have hlt1 : glLtPBytes witness = 1 :=
    (CompressWrapSpec.glLtPBytes_zero_or_one witness).resolve_left hlt
  refine ⟨hlt1, fun hb0 => ?_⟩
  subst hb0
  simp only [show (glLtPBytes witness == 0) = false by rw [hlt1]; rfl, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hz : u64BytesEq witness u64Zero = 0
  · simp [hz] at hok
  exact (u64BytesEq_eq_one_iff witness u64Zero).mp
    ((by
      unfold u64BytesEq
      split <;> [exact Or.inr rfl; exact Or.inl rfl] :
      u64BytesEq witness u64Zero = 0 ∨ u64BytesEq witness u64Zero = 1).resolve_left hz)

private theorem pcsBetasG_powValid (G : ByteOracleFn) :
    ∀ (input : ByteList) (comms : MerkleCapList) (witnesses : U64List) (bits : Nat),
      (pcsBetasG G input comms witnesses bits).ok ≠ 0 → PowWitnessesValid bits witnesses
  | _, .nil, .nil, _, _ => trivial
  | _, .nil, .cons _ _, _, hok => by simp [pcsBetasG] at hok
  | _, .cons _ _, .nil, _, hok => by simp [pcsBetasG] at hok
  | input, .cons c crest, .cons w wrest, bits, hok => by
    unfold pcsBetasG at hok
    dsimp only at hok
    by_cases hpw : (pcsCheckWitnessG G (snocCap input c) w bits).ok = 0
    · simp [hpw] at hok
    have hpw1 := (pcsCheckWitnessG_ok01 G (snocCap input c) w bits).resolve_left hpw
    obtain ⟨hlt, hz⟩ := pcsCheckWitnessG_canon G hpw1
    rw [ite_eq_right (by rw [beq_iff_eq]; exact hpw)] at hok
    by_cases hsb : (chSampleExtG G (pcsCheckWitnessG G (snocCap input c) w bits).state).ok = 0
    · simp [hsb] at hok
    rw [ite_eq_right (by rw [beq_iff_eq]; exact hsb)] at hok
    exact ⟨hlt, hz, pcsBetasG_powValid G _ crest wrest bits hok⟩

private theorem mmcsVerifyMultiG_ok01 (G : ByteOracleFn) (c : DigestBytesList) (r : U64List3)
    (l : NatList) (i : BitListList) (p : DigestBytesList) (m : Nat) :
    mmcsVerifyMultiG G c r l i p m = 0 ∨ mmcsVerifyMultiG G c r l i p m = 1 := by
  unfold mmcsVerifyMultiG
  dsimp only
  repeat (first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | split
    | (unfold digestBytesEq; split <;> [exact Or.inr rfl; exact Or.inl rfl]))

private theorem verifyCommitMultiG_ok01 (G : ByteOracleFn) :
    ∀ (steps : CommitPhaseMultiStepList) (comms : MerkleCapList) (allRows : U64List3)
      (indices : BitListList) (logCur maxLogArity : Nat),
      verifyCommitMultiG G steps comms allRows indices logCur maxLogArity = 0 ∨
        verifyCommitMultiG G steps comms allRows indices logCur maxLogArity = 1
  | .nil, .nil, _, _, _, _ => Or.inr rfl
  | .nil, .cons _ _, _, _, _, _ => Or.inl rfl
  | .cons _ _, .nil, _, _, _, _ => Or.inl rfl
  | .cons _ srest, .cons _ crest, allRows, indices, logCur, maxLogArity => by
    unfold verifyCommitMultiG
    dsimp only
    repeat (first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | exact verifyCommitMultiG_ok01 G srest crest _ _ _ _
      | split)

private theorem pcsFriVerifyG_ok01 (G : ByteOracleFn) (postZetaInput : ByteList)
    (stage1 stage2 qOpened : OpenedRound) (prepOpt : PreprocessedOpt) (opening : StarkWire.FriProof)
    (s1c s2c qc prepCommit : DigestBytesList) (prepIndices : OptIdxList) (logDegrees : NatList)
    (zeta : ExtGl) (logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat)
    (pinning : Nat) (z0 : ExtGl) :
    pcsFriVerifyG G postZetaInput stage1 stage2 qOpened prepOpt opening
      s1c s2c qc prepCommit prepIndices logDegrees zeta
      logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits pinning z0 = 0 ∨
    pcsFriVerifyG G postZetaInput stage1 stage2 qOpened prepOpt opening
      s1c s2c qc prepCommit prepIndices logDegrees zeta
      logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits pinning z0 = 1 := by
  unfold pcsFriVerifyG
  dsimp only
  iterate 11 apply ite_nat01 (Or.inl rfl)
  cases opening.inputOpenings with
  | nil => exact Or.inl rfl
  | cons _ io1 =>
  cases io1 with
  | nil => exact Or.inl rfl
  | cons _ io2 =>
  cases io2 with
  | nil => exact Or.inl rfl
  | cons _ _ =>
  dsimp only
  iterate 5 apply ite_nat01 (Or.inl rfl)
  exact verifyCommitMultiG_ok01 G _ _ _ _ _ _

private structure PcsCoreG (opening : StarkWire.FriProof) (logDegrees : NatList)
    (logBlowup logFinalPolyLen commitPowBits queryPowBits : Nat) : Prop where
  logGmax_lt_33 :
    sumNatList (extractStepArities opening.commitPhaseOpenings) + (logBlowup + logFinalPolyLen) < 33
  heightsFit_ne_zero :
    heightsFit logDegrees logBlowup
      (sumNatList (extractStepArities opening.commitPhaseOpenings) +
        (logBlowup + logFinalPolyLen)) ≠ 0
  commitPow_valid : PowWitnessesValid commitPowBits opening.commitPowWitnesses
  queryPow_ltP : glLtPBytes opening.queryPowWitness = 1
  queryPow_zero : queryPowBits = 0 → opening.queryPowWitness = u64Zero

private theorem pcsFriVerifyG_core (G : ByteOracleFn) {postZetaInput : ByteList}
    {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt} {opening : StarkWire.FriProof}
    {s1c s2c qc prepCommit : DigestBytesList} {prepIndices : OptIdxList} {logDegrees : NatList}
    {zeta : ExtGl} {logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat}
    {pinning : Nat} {z0 : ExtGl}
    (hok : pcsFriVerifyG G postZetaInput stage1 stage2 qOpened prepOpt opening
      s1c s2c qc prepCommit prepIndices logDegrees zeta
      logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits pinning z0 = 1) :
    PcsCoreG opening logDegrees logBlowup logFinalPolyLen commitPowBits queryPowBits := by
  unfold pcsFriVerifyG at hok
  dsimp only at hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  generalize hcolEq : sampleExtNG G _ _ = colRes at hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  generalize hopenEq : sampleExtNG G colRes.state _ = openRes at hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  generalize hbetaEq : pcsBetasG G openRes.state.input opening.commitPhaseCommits
    opening.commitPowWitnesses commitPowBits = betaRes at hok
  obtain ⟨hbeta, hok⟩ := ite_nat_eq_one hok
  generalize hqpwEq : pcsCheckWitnessG G _ opening.queryPowWitness queryPowBits = qpwRes at hok
  obtain ⟨hqpw, hok⟩ := ite_nat_eq_one hok
  obtain ⟨hgm, hok⟩ := ite_nat_eq_one hok
  obtain ⟨hhf, -⟩ := ite_nat_eq_one hok
  have hbeta' : betaRes.ok ≠ 0 := by simpa [beq_iff_eq] using hbeta
  rw [← hbetaEq] at hbeta'
  have hqpw' : (pcsCheckWitnessG G
      (obsLogArities (byteListAppend betaRes.state.input (extRowOnto opening.finalPoly .nil))
        opening.commitPhaseOpenings)
      opening.queryPowWitness queryPowBits).ok = 1 := by
    refine (pcsCheckWitnessG_ok01 G _ _ _).resolve_left ?_
    rw [hqpwEq]
    simpa [beq_iff_eq] using hqpw
  obtain ⟨hlt, hqz⟩ := pcsCheckWitnessG_canon G hqpw'
  exact ⟨by omega, by simpa [beq_iff_eq] using hhf, pcsBetasG_powValid G _ _ _ _ hbeta', hlt, hqz⟩

private structure ShardCoreG (G : ByteOracleFn) (sys : SysKey) (header : StarkWire.ShardHeader)
    (shard : Nat) (proof : StarkWire.ShardProof) (input : ByteList) (lch fch z0 : ExtGl)
    (pins : ExtGlListList) : Prop where
  active_bits : AllBits proof.active
  active_len : natListLen proof.active = sysCircuitListLen sys.circuits
  select_circuits_ok : (selectActiveCircuits sys.circuits proof.active).ok = 1
  select_prep_ok : (selectActivePrep sys.prepIndices proof.active).ok = 1
  active_match : header.active = proof.active
  stage1_match : header.stage1 = proof.commitments.stage1
  logDegrees_match : header.logDegrees = proof.logDegrees
  prep_presence_match :
    (sys.prepCommit = .noCommit ∧ proof.preprocessedOpened = .noPreprocessed) ∨
      ∃ c r, sys.prepCommit = .someCommit c ∧ proof.preprocessedOpened = .somePreprocessed r
  fs_ok : (shardFiatShamirG G input shard proof.commitments.stage2 proof.commitments.quotient
    proof.intermediateAccs).ok = 1
  ood_ok : oodLoop (selectActiveCircuits sys.circuits proof.active).circuits
    (selectActivePrep sys.prepIndices proof.active).prepIndices proof.logDegrees
    proof.intermediateAccs proof.stage1Opened proof.stage2Opened proof.preprocessedOpened
    proof.quotientOpened (claimsAcc extZero header.claims lch fch).lastAcc lch fch
    (shardFiatShamirG G input shard proof.commitments.stage2 proof.commitments.quotient
      proof.intermediateAccs).alpha
    (shardFiatShamirG G input shard proof.commitments.stage2 proof.commitments.quotient
      proof.intermediateAccs).zeta = 1
  pinned_openings_ok :
    (pinnedOpenings sys.params.pinning z0 proof.logDegrees sys.params.logBlowup
      (selectActiveCircuits sys.circuits proof.active).circuits
      (selectActivePrep sys.prepIndices proof.active).prepIndices pins
      proof.stage1Opened proof.preprocessedOpened).ok = 1
  pcs_ok :
    let fs := shardFiatShamirG G input shard proof.commitments.stage2 proof.commitments.quotient
      proof.intermediateAccs
    let po := pinnedOpenings sys.params.pinning z0 proof.logDegrees sys.params.logBlowup
      (selectActiveCircuits sys.circuits proof.active).circuits
      (selectActivePrep sys.prepIndices proof.active).prepIndices pins
      proof.stage1Opened proof.preprocessedOpened
    pcsFriVerifyG G fs.postZetaInput po.stage1 proof.stage2Opened proof.quotientOpened po.prepOpt
      proof.openingProof proof.commitments.stage1 proof.commitments.stage2
      proof.commitments.quotient (optCommitCap sys.prepCommit)
      (selectActivePrep sys.prepIndices proof.active).prepIndices proof.logDegrees fs.zeta
      sys.params.logBlowup sys.params.logFinalPolyLen sys.params.maxLogArity
      sys.params.numQueries sys.params.commitPowBits sys.params.queryPowBits
      sys.params.pinning z0 = 1

private theorem verifyShardWithFloorG_core (G : ByteOracleFn) {e : Nat} {sys : SysKey}
    {header : StarkWire.ShardHeader} {shard : Nat} {proof : StarkWire.ShardProof}
    {input : ByteList} {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G e sys header shard proof input lch fch z0 pins).ok = 1) :
    ShardCoreG G sys header shard proof input lch fch z0 pins := by
  unfold verifyShardWithFloorG at hok
  dsimp only at hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨hbits, hok⟩ := ite_shard_ok hok
  obtain ⟨hal, hok⟩ := ite_shard_ok hok
  obtain ⟨hacp, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨hact, hok⟩ := ite_shard_ok hok
  obtain ⟨hs1, hok⟩ := ite_shard_ok hok
  obtain ⟨hld, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨hpm, hok⟩ := ite_shard_ok hok
  obtain ⟨hfs, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨hood, hok⟩ := ite_shard_ok hok
  obtain ⟨hpo, hok⟩ := ite_shard_ok hok
  obtain ⟨hpcs, -⟩ := ite_shard_ok hok
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not] at hbits hal hacp hact
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hs1 hld hfs hood
  simp only [beq_iff_eq] at hpo hpcs
  have hprep : (sys.prepCommit = .noCommit ∧ proof.preprocessedOpened = .noPreprocessed) ∨
      ∃ c r, sys.prepCommit = .someCommit c ∧ proof.preprocessedOpened = .somePreprocessed r := by
    cases hpc : sys.prepCommit <;> cases hpp : proof.preprocessedOpened
    · exact Or.inl ⟨rfl, rfl⟩
    · simp [hpc, hpp] at hpm
    · simp [hpc, hpp] at hpm
    · exact Or.inr ⟨_, _, rfl, rfl⟩
  exact
    { active_bits := assertBits_sound _ ((assertBits_zero_or_one _).resolve_left hbits)
      active_len := hal
      select_circuits_ok := (selectActiveCircuits_ok01 _ _).resolve_left hacp.1
      select_prep_ok := (selectActivePrep_ok01 _ _).resolve_left hacp.2
      active_match := (assertSameNatList_eq_one_iff _ _).mp
        ((assertSameNatList_zero_or_one _ _).resolve_left hact)
      stage1_match := (assertSameCap_eq_one_iff _ _).mp
        ((assertSameCap_zero_or_one _ _).resolve_left hs1)
      logDegrees_match := (assertSameNatList_eq_one_iff _ _).mp
        ((assertSameNatList_zero_or_one _ _).resolve_left hld)
      prep_presence_match := hprep
      fs_ok := (shardFiatShamirG_ok01 G _ _ _ _ _).resolve_left hfs.1
      ood_ok := (oodLoop_zero_or_one _ _ _ _ _ _ _ _ _ _ _ _ _).resolve_left hood
      pinned_openings_ok := (pinnedOpenings_ok_zero_or_one _ _ _ _ _ _ _ _ _).resolve_left hpo
      pcs_ok := (pcsFriVerifyG_ok01 G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).resolve_left hpcs }

private theorem verifyRootBytesWithFloorG_assertClaims (G : ByteOracleFn)
    {ef r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteList}
    (hacc : verifyRootBytesWithFloorG G ef r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      kb cb pb = 1) :
    (readSystem kb).ok = 1 ∧ (readBatchProof (readSystem kb).val.params.pinning pb).ok = 1 ∧
      (verifyBatchWithFloorG G ef (readSystem kb).val
        (readBatchProof (readSystem kb).val.params.pinning pb).val).ok ≠ 0 ∧
      assertSameClaims (verifyBatchWithFloorG G ef (readSystem kb).val
        (readBatchProof (readSystem kb).val.params.pinning pb).val).claims
        (readClaims cb).val = 1 := by
  unfold verifyRootBytesWithFloorG at hacc
  dsimp only at hacc
  obtain ⟨-, hacc⟩ := ite_nat_eq_one hacc
  obtain ⟨-, hacc⟩ := ite_nat_eq_one hacc
  obtain ⟨hs, hacc⟩ := ite_nat_eq_one hacc
  obtain ⟨-, hacc⟩ := ite_nat_eq_one hacc
  obtain ⟨hb, hacc⟩ := ite_nat_eq_one hacc
  obtain ⟨hv, hacc⟩ := ite_nat_eq_one hacc
  exact ⟨(readSystem_ok01 _).resolve_left (by simpa [beq_iff_eq] using hs),
    (readBatchProof_ok01 _ _).resolve_left (by simpa [beq_iff_eq] using hb),
    by simpa [beq_iff_eq] using hv, hacc⟩

private theorem verifyBatchWithFloorG_parts (G : ByteOracleFn) {ef : Nat} {sys : SysKey}
    {batch : StarkWire.BatchProof} (h : (verifyBatchWithFloorG G ef sys batch).ok ≠ 0) :
    shardHeaderListLen batch.headers ≠ 0 ∧ shardHeaderListLen batch.headers ≤ 65536 ∧
      shardProofListLen batch.proofs = shardHeaderListLen batch.headers ∧
      (batchChallengesG G sys batch.headers batch.messages batch.pinned).ok = 1 ∧
      (messagesAcc extZero batch.messages
        (batchChallengesG G sys batch.headers batch.messages batch.pinned).lch
        (batchChallengesG G sys batch.headers batch.messages batch.pinned).fch).ok = 1 ∧
      (verifyShardsWithFloorG G ef sys batch.headers batch.proofs batch.pinned 0
        (batchChallengesG G sys batch.headers batch.messages batch.pinned).input
        (batchChallengesG G sys batch.headers batch.messages batch.pinned).lch
        (batchChallengesG G sys batch.headers batch.messages batch.pinned).fch
        (batchChallengesG G sys batch.headers batch.messages batch.pinned).z0
        (messagesAcc extZero batch.messages
          (batchChallengesG G sys batch.headers batch.messages batch.pinned).lch
          (batchChallengesG G sys batch.headers batch.messages batch.pinned).fch).lastAcc).ok =
        1 := by
  unfold verifyBatchWithFloorG at h
  dsimp +zetaHave only at h
  obtain ⟨hn, h⟩ := ite_batch_ne_zero h
  obtain ⟨hp, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨hb, h⟩ := ite_batch_ne_zero h
  obtain ⟨hm, h⟩ := ite_batch_ne_zero h
  obtain ⟨ht, _⟩ := ite_batch_ne_zero h
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not,
    decide_eq_true_eq, Nat.not_lt] at hn hp hb hm ht
  exact ⟨hn.1, hn.2, hp,
    (batchChallengesG_ok01 G _ _ _ _).resolve_left hb,
    (messagesAcc_ok_zero_or_one _ _ _ _).resolve_left hm,
    (verifyShardsWithFloorG_ok01 G _ _ _ _ _ _ _ _ _ _ _).resolve_left ht.1⟩

private theorem verifyShardsG_at (G : ByteOracleFn) {e : Nat} {sys : SysKey} :
    ∀ (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat)
      (input : ByteList) (lch fch z0 acc : ExtGl),
      (verifyShardsWithFloorG G e sys headers proofs pinned shard input lch fch z0 acc).ok ≠ 0 →
      ∀ (i : Nat) (h : StarkWire.ShardHeader) (p : StarkWire.ShardProof),
        (shardHeaderListToList headers)[i]? = some h →
        (shardProofListToList proofs)[i]? = some p →
        (verifyShardWithFloorG G e sys h (shard + i) p input lch fch z0
          (nextPins (restPinsN pinned i))).ok = 1
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, hh, _ => by simp [shardHeaderListToList] at hh
  | .cons _ _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, hp => by simp [shardProofListToList] at hp
  | .cons h0 hrest, .cons p0 prest, pinned, shard, input, lch, fch, z0, acc, hok, i, h, p, hh,
      hp => by
    unfold verifyShardsWithFloorG at hok
    dsimp only at hok
    by_cases hr0 : (verifyShardWithFloorG G e sys h0 shard p0 input lch fch z0
        (nextPins pinned)).ok = 0
    · simp [hr0] at hok
    have hr1 := (verifyShardWithFloorG_ok01 G e sys h0 shard p0 input lch fch z0
      (nextPins pinned)).resolve_left hr0
    rw [ite_eq_right (by rw [beq_iff_eq]; exact hr0)] at hok
    cases i with
    | zero =>
      simp only [shardHeaderListToList, shardProofListToList, List.getElem?_cons_zero,
        Option.some.injEq] at hh hp
      subst hh hp
      exact hr1
    | succ i =>
      simp only [shardHeaderListToList, shardProofListToList, List.getElem?_cons_succ] at hh hp
      have := verifyShardsG_at G hrest prest (restPins pinned) (shard + 1) input lch fch z0 _ hok i
        h p hh hp
      rwa [show shard + 1 + i = shard + (i + 1) by omega] at this

private theorem batchChallengesG_pinned (G : ByteOracleFn) {sys : SysKey} {hs : ShardHeaderList}
    {ms : BatchMessageList} {pinned : OpenedRound} (hp : sys.params.pinning = 1)
    (h : (batchChallengesG G sys hs ms pinned).ok = 1) :
    CompressWrapPure.pinsOk sys.circuits sys.prepIndices hs pinned = 1 := by
  unfold batchChallengesG at h
  simp only [hp, beq_self_eq_true, ↓reduceIte] at h
  by_cases h0 : CompressWrapPure.pinsOk sys.circuits sys.prepIndices hs pinned = 0
  · simp [h0] at h
  exact (pinsOk_ok01 _ _ _ _).resolve_left h0

/-! ### Minimal `MmcsCanonical` Helpers for Arbitrary `G` -/

private theorem leafHashAtG_canon (G : ByteOracleFn) {rows : U64ListList} {lhs : NatList} {k : Nat}
    (h : (leafHashAtG G rows lhs k).ok = 1) : CanonWhere (· = k) rows lhs := by
  unfold leafHashAtG at h
  rw [v6MerkleLeafHashCheckedG_ok G] at h
  exact canonWhere_of_selectRows k rows lhs (flattenRowsChecked_words2Ok _ h)

private theorem injectMaybeG_canon (G : ByteOracleFn) {rows : U64ListList} {lhs : NatList} {k : Nat}
    {d : DigestBytes} (h : (injectMaybeG G rows lhs k d).ok = 1) :
    CanonWhere (· = k) rows lhs := by
  unfold injectMaybeG at h
  split at h
  · rename_i hh
    rw [beq_iff_eq, hasHeight_eq_natInList] at hh
    refine CanonWhere.of_forall rows lhs fun h' hm heq => ?_
    subst heq
    rw [hh] at hm
    cases hm
  · exact leafHashAtG_canon G h

private theorem injectMaybeG_ok01 (G : ByteOracleFn) (rows : U64ListList) (lhs : NatList)
    (k : Nat) (d : DigestBytes) :
    (injectMaybeG G rows lhs k d).ok = 0 ∨ (injectMaybeG G rows lhs k d).ok = 1 := by
  unfold injectMaybeG
  split
  · exact Or.inr rfl
  · dsimp only [leafHashAtG]
    rw [v6MerkleLeafHashCheckedG_ok G]
    cases selectRows rows lhs k with
    | nil => exact Or.inr rfl
    | cons _ _ =>
      simp only [flattenRowsChecked]
      split <;> [exact Or.inr rfl; exact Or.inl rfl]

private theorem frontierLeavesG_ok01 (G : ByteOracleFn) :
    ∀ (indices : BitListList) (rows : U64List3) (lhs : NatList) (logMax : Nat),
      (frontierLeavesG G indices rows lhs logMax).ok = 0 ∨
        (frontierLeavesG G indices rows lhs logMax).ok = 1
  | .nil, .nil, _, _ => Or.inr rfl
  | .nil, .cons _ _, _, _ => Or.inl rfl
  | .cons _ _, .nil, _, _ => Or.inl rfl
  | .cons _ _, .cons _ _, _, _ => by
    unfold frontierLeavesG
    dsimp only
    split <;> [exact Or.inr rfl; exact Or.inl rfl]

private theorem frontierSortFuel_ok01 :
    ∀ (fuel : Nat) (xs : FrontierList),
      (frontierSortFuel fuel xs).ok = 0 ∨ (frontierSortFuel fuel xs).ok = 1
  | 0, _ => Or.inr rfl
  | _ + 1, .nil => Or.inr rfl
  | _ + 1, .cons _ .nil => Or.inr rfl
  | _ + 1, .cons _ (.cons _ _) => by
    unfold frontierSortFuel
    dsimp only
    split <;> [exact Or.inr rfl; exact Or.inl rfl]

private theorem frontierLevelFuelG_ok01 (G : ByteOracleFn) :
    ∀ (fuel : Nat) (nodes : FrontierList) (proof : DigestBytesList) (lhs : NatList) (nextLh : Nat),
      (frontierLevelFuelG G fuel nodes proof lhs nextLh).ok = 0 ∨
        (frontierLevelFuelG G fuel nodes proof lhs nextLh).ok = 1
  | 0, _, _, _, _ => Or.inl rfl
  | _ + 1, .nil, _, _, _ => Or.inr rfl
  | _ + 1, .cons a rest, proof, lhs, nextLh => by
    cases ha : a.bits with
    | nil => simp [frontierLevelFuelG, ha]
    | cons _ _ =>
      cases rest with
      | nil =>
        cases proof with
        | nil => simp [frontierLevelFuelG, ha]
        | cons _ _ =>
          simp only [frontierLevelFuelG, ha]
          exact injectMaybeG_ok01 G _ _ _ _
      | cons b _ =>
        cases hb : b.bits with
        | nil => simp [frontierLevelFuelG, ha, hb]
        | cons _ _ =>
          simp only [frontierLevelFuelG, ha, hb]
          apply ite_ok01 FrontierFoldRes.ok
          · exact ite_nat01 (Or.inr rfl) (Or.inl rfl)
          · cases proof with
            | nil => exact Or.inl rfl
            | cons _ _ => exact ite_nat01 (Or.inr rfl) (Or.inl rfl)

private theorem frontierFoldG_ok01 (G : ByteOracleFn) :
    ∀ (nodes : FrontierList) (proof : DigestBytesList) (lhs : NatList) (levels : Nat),
      (frontierFoldG G nodes proof lhs levels).ok = 0 ∨
        (frontierFoldG G nodes proof lhs levels).ok = 1
  | _, _, _, 0 => Or.inr rfl
  | nodes, proof, lhs, levels + 1 => by
    unfold frontierFoldG
    dsimp only
    split
    · exact Or.inl rfl
    · exact frontierFoldG_ok01 G _ _ lhs levels

private theorem frontierSplit_mem :
    ∀ (xs : FrontierList) {z : FrontierNode}, FrontierMem z xs →
      FrontierMem z (frontierSplit xs).left ∨ FrontierMem z (frontierSplit xs).right
  | .nil, _, hz => hz.elim
  | .cons _ .nil, _, hz => Or.inl hz
  | .cons _ (.cons _ rest), _, hz => by
    rcases hz with rfl | rfl | hz
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · rcases frontierSplit_mem rest hz with hl | hr
      · exact Or.inl (Or.inr hl)
      · exact Or.inr (Or.inr hr)

private theorem frontierMergeFuel_rows {P : U64ListList → Prop} :
    ∀ (fuel : Nat) (xs ys : FrontierList),
      (frontierMergeFuel fuel xs ys).ok = 1 →
      (∀ z, FrontierMem z (frontierMergeFuel fuel xs ys).nodes → P z.rows) →
      (∀ z, FrontierMem z xs → P z.rows) ∧ (∀ z, FrontierMem z ys → P z.rows)
  | 0, _, _, hok, _ => by simp [frontierMergeFuel] at hok
  | _ + 1, .nil, _, _, hp => ⟨fun _ h => h.elim, hp⟩
  | _ + 1, .cons _ _, .nil, _, hp => ⟨hp, fun _ h => h.elim⟩
  | fuel + 1, .cons x xr, .cons y yr, hok, hp => by
    unfold frontierMergeFuel at hok hp
    dsimp only at hok hp
    by_cases hlt : x.idx < y.idx
    · simp only [hlt, ↓reduceIte] at hok hp
      obtain ⟨ihx, ihy⟩ := frontierMergeFuel_rows fuel xr (.cons y yr) hok
        (fun z hz => hp z (Or.inr hz))
      refine ⟨fun z hz => ?_, ihy⟩
      rcases hz with rfl | hz
      · exact hp z (Or.inl rfl)
      · exact ihx z hz
    · simp only [hlt, ↓reduceIte] at hok hp
      by_cases heq : x.idx = y.idx
      · simp only [heq, beq_self_eq_true, ↓reduceIte] at hok hp
        by_cases hde : digestBytesEq x.digest y.digest = 1 ∧ assertSameClaims x.rows y.rows = 1
        · have hrows : x.rows = y.rows := (assertSameClaims_eq_one_iff x.rows y.rows).mp hde.2
          have hrok : (frontierMergeFuel fuel xr yr).ok = 1 := by
            by_contra hr
            simp only [hde.1, hde.2, beq_self_eq_true, Bool.and_self, ↓reduceIte,
              Bool.true_and, show ((frontierMergeFuel fuel xr yr).ok == 1) = false by
                simpa using hr, Bool.false_eq_true] at hok
            cases hok
          have hx : P x.rows := hp x (Or.inl rfl)
          obtain ⟨ihx, ihy⟩ := frontierMergeFuel_rows fuel xr yr hrok
            (fun z hz => hp z (Or.inr hz))
          refine ⟨fun z hz => ?_, fun z hz => ?_⟩
          · rcases hz with rfl | hz
            · exact hx
            · exact ihx z hz
          · rcases hz with rfl | hz
            · exact hrows ▸ hx
            · exact ihy z hz
        · have hfb : (digestBytesEq x.digest y.digest == 1 && assertSameClaims x.rows y.rows == 1) =
              false := by
            cases hd : digestBytesEq x.digest y.digest == 1
            · rfl
            · cases hc : assertSameClaims x.rows y.rows == 1
              · rfl
              · exact absurd ⟨beq_iff_eq.mp hd, beq_iff_eq.mp hc⟩ hde
          simp only [hfb, Bool.false_eq_true, ↓reduceIte, show ((0 : Nat) == 1) = false from rfl,
            Bool.false_and] at hok
          cases hok
      · simp only [show (x.idx == y.idx) = false by simpa using heq, Bool.false_eq_true,
          ↓reduceIte] at hok hp
        obtain ⟨ihx, ihy⟩ := frontierMergeFuel_rows fuel (.cons x xr) yr hok
          (fun z hz => hp z (Or.inr hz))
        refine ⟨ihx, fun z hz => ?_⟩
        rcases hz with rfl | hz
        · exact hp z (Or.inl rfl)
        · exact ihy z hz

private theorem frontierSortFuel_rows {P : U64ListList → Prop} :
    ∀ (fuel : Nat) (xs : FrontierList),
      (frontierSortFuel fuel xs).ok = 1 →
      (∀ z, FrontierMem z (frontierSortFuel fuel xs).nodes → P z.rows) →
      ∀ z, FrontierMem z xs → P z.rows
  | 0, _, _, hp => hp
  | _ + 1, .nil, _, _ => fun _ h => h.elim
  | _ + 1, .cons _ .nil, _, hp => hp
  | fuel + 1, .cons x (.cons y rest), hok, hp => by
    unfold frontierSortFuel at hok hp
    dsimp only at hok hp
    split at hok
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨hpl, hpr⟩ := frontierMergeFuel_rows _ _ _ hc.2 hp
      have hl := frontierSortFuel_rows fuel (frontierSplit (.cons x (.cons y rest))).left hc.1.1 hpl
      have hr := frontierSortFuel_rows fuel (frontierSplit (.cons x (.cons y rest))).right hc.1.2 hpr
      intro z hz
      exact (frontierSplit_mem (.cons x (.cons y rest)) hz).elim (hl z) (hr z)
    · cases hok

private theorem frontierLevelFuelG_canon (G : ByteOracleFn) (lhs : NatList) (nextLh : Nat) :
    ∀ (fuel : Nat) (nodes : FrontierList) (proof : DigestBytesList),
      (frontierLevelFuelG G fuel nodes proof lhs nextLh).ok = 1 →
      (∀ z, FrontierMem z (frontierLevelFuelG G fuel nodes proof lhs nextLh).nodes →
        CanonWhere (· < nextLh) z.rows lhs) →
      ∀ z, FrontierMem z nodes → CanonWhere (· < nextLh + 1) z.rows lhs
  | 0, _, _, hok, _ => by simp [frontierLevelFuelG] at hok
  | _ + 1, .nil, _, _, _ => fun _ h => h.elim
  | fuel + 1, .cons a rest, proof, hok, hp => by
    have stepA : ∀ d, (injectMaybeG G a.rows lhs nextLh d).ok = 1 →
        CanonWhere (· < nextLh) a.rows lhs → CanonWhere (· ≤ nextLh) a.rows lhs :=
      fun d hinj hlt => CanonWhere.mono (fun h hle => by omega)
        (CanonWhere.or hlt (injectMaybeG_canon G hinj))
    cases ha : a.bits with
    | nil => simp [frontierLevelFuelG, ha] at hok
    | cons abit aParentBits =>
      cases rest with
      | nil =>
        cases proof with
        | nil => simp [frontierLevelFuelG, ha] at hok
        | cons sib prest =>
          simp only [frontierLevelFuelG, ha] at hok hp
          have haLt := hp _ (Or.inl rfl)
          dsimp only at haLt
          have haLe := stepA _ hok haLt
          intro z hz
          rcases hz with rfl | hz
          · exact CanonWhere.mono (fun h hlt => by omega) haLe
          · exact hz.elim
      | cons b brest =>
        cases hb : b.bits with
        | nil => simp [frontierLevelFuelG, ha, hb] at hok
        | cons bbit bParentBits =>
          simp only [frontierLevelFuelG, ha, hb] at hok hp
          by_cases hpar : bitsToNum aParentBits = bitsToNum bParentBits
          · simp only [hpar, beq_self_eq_true, ↓reduceIte] at hok hp
            split at hok
            · rename_i hc
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              have haLt := hp _ (Or.inl rfl)
              dsimp only at haLt
              have haLe := stepA _ hc.1.2 haLt
              have hsel := (assertSameClaims_eq_one_iff _ _).mp hc.1.1
              have hbLe : CanonWhere (· ≤ nextLh) b.rows lhs :=
                canonWhere_of_selectRowsLe nextLh b.rows lhs
                  (hsel ▸ selectRowsLe_words2Ok nextLh a.rows lhs haLe)
              have ih := frontierLevelFuelG_canon G lhs nextLh fuel brest proof hc.2
                (fun z hz => hp z (Or.inr hz))
              intro z hz
              rcases hz with rfl | rfl | hz
              · exact CanonWhere.mono (fun h hlt => by omega) haLe
              · exact CanonWhere.mono (fun h hlt => by omega) hbLe
              · exact ih z hz
            · cases hok
          · simp only [show (bitsToNum aParentBits == bitsToNum bParentBits) = false by
              simpa using hpar, Bool.false_eq_true, ↓reduceIte] at hok hp
            cases proof with
            | nil => cases hok
            | cons sib prest =>
              dsimp only at hok hp
              split at hok
              · rename_i hc
                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                have haLt := hp _ (Or.inl rfl)
                dsimp only at haLt
                have haLe := stepA _ hc.1 haLt
                have ih := frontierLevelFuelG_canon G lhs nextLh fuel (.cons b brest) prest hc.2
                  (fun z hz => hp z (Or.inr hz))
                intro z hz
                rcases hz with rfl | hz
                · exact CanonWhere.mono (fun h hlt => by omega) haLe
                · exact ih z hz
              · cases hok

private theorem frontierFoldG_canon (G : ByteOracleFn) (lhs : NatList) :
    ∀ (levels : Nat) (nodes : FrontierList) (proof : DigestBytesList),
      (frontierFoldG G nodes proof lhs levels).ok = 1 →
      ∀ z, FrontierMem z nodes → CanonWhere (· < levels) z.rows lhs
  | 0, _, _, _ => fun z _ => CanonWhere.of_forall z.rows lhs fun _ _ h => Nat.not_lt_zero _ h
  | levels + 1, nodes, proof, hok => by
    unfold frontierFoldG at hok
    dsimp only at hok
    by_cases hs0 : (frontierLevelFuelG G (frontierLen nodes + 1) nodes proof lhs levels).ok = 0
    · simp [hs0] at hok
    have hs1 := (frontierLevelFuelG_ok01 G _ _ _ _ _).resolve_left hs0
    rw [ite_eq_right (by rw [beq_iff_eq]; exact hs0)] at hok
    exact frontierLevelFuelG_canon G lhs levels _ nodes proof hs1
      (frontierFoldG_canon G lhs levels _ _ hok)

private theorem frontierLeavesG_rows (G : ByteOracleFn) (lhs : NatList) (logMax : Nat) :
    ∀ (indices : BitListList) (rows : U64List3),
      (frontierLeavesG G indices rows lhs logMax).ok = 1 →
      ∀ q ∈ u64List3ToList rows,
        CanonWhere (· = logMax) q lhs ∧
          ∃ z, FrontierMem z (frontierLeavesG G indices rows lhs logMax).nodes ∧ z.rows = q
  | .nil, .nil, _, _, hq => by cases hq
  | .nil, .cons _ _, hok, _, _ => by simp [frontierLeavesG] at hok
  | .cons _ _, .nil, _, _, hq => by cases hq
  | .cons _ irest, .cons r rrest, hok, q, hq => by
    unfold frontierLeavesG at hok
    dsimp only at hok
    split at hok
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp only [u64List3ToList, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨leafHashAtG_canon G hc.1, _, Or.inl rfl, rfl⟩
      · obtain ⟨hcan, z, hz, hzr⟩ := frontierLeavesG_rows G lhs logMax irest rrest hc.2 q hq
        exact ⟨hcan, z, Or.inr hz, hzr⟩
    · cases hok

private theorem mmcsVerifyMultiG_words3Ok (G : ByteOracleFn) {cap : DigestBytesList}
    {rows : U64List3} {lhs : NatList} {indices : BitListList} {proof : DigestBytesList}
    {logMax : Nat} (hok : mmcsVerifyMultiG G cap rows lhs indices proof logMax = 1)
    (hle : ∀ h, natInList lhs h = 1 → h ≤ logMax)
    (hlen : ∀ q ∈ u64List3ToList rows, u64ListListLen q = natListLen lhs) :
    Words3Ok rows := by
  unfold mmcsVerifyMultiG at hok
  dsimp only at hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨hlv0, hok⟩ := ite_nat_eq_one hok
  obtain ⟨hso0, hok⟩ := ite_nat_eq_one hok
  obtain ⟨hfo0, -⟩ := ite_nat_eq_one hok
  have hlv1 := (frontierLeavesG_ok01 G _ _ _ _).resolve_left (by simpa [beq_iff_eq] using hlv0)
  have hso1 := (frontierSortFuel_ok01 _ _).resolve_left (by simpa [beq_iff_eq] using hso0)
  have hfo1 := (frontierFoldG_ok01 G _ _ _ _).resolve_left (by simpa [beq_iff_eq] using hfo0)
  have hsorted : ∀ z, FrontierMem z (frontierLeavesG G indices rows lhs logMax).nodes →
      CanonWhere (· < logMax) z.rows lhs :=
    frontierSortFuel_rows (P := fun r => CanonWhere (· < logMax) r lhs) _ _ hso1
      (frontierFoldG_canon G lhs logMax _ proof hfo1)
  intro q hq
  obtain ⟨heq, z, hz, hzr⟩ := frontierLeavesG_rows G lhs logMax indices rows hlv1 q hq
  have hlt : CanonWhere (· < logMax) q lhs := hzr ▸ hsorted z hz
  exact (CanonWhere.or hlt heq).words2Ok (fun h hm => by have := hle h hm; omega) (hlen q hq)

/-! ## Section 2: Transparent Oracle-Parametric `PcsArgs` & Shard Abbreviations -/

/-- Oracle-parameterized `WireBridge.PcsArgs.Accepts`. -/
abbrev PcsArgs.AcceptsG (G : ByteOracleFn) (a : PcsArgs) : Prop :=
  pcsFriVerifyG G a.postZetaInput a.stage1 a.stage2 a.qOpened a.prepOpt a.opening a.s1c a.s2c a.qc
    a.prepCommit a.prepIndices a.logDegrees a.zeta a.logBlowup a.logFinalPolyLen a.maxLogArity
    a.numQueries a.commitPowBits a.queryPowBits a.pinning a.z0 = 1

/-- Oracle-parameterized `WireBridge.PcsArgs.colRes`. -/
abbrev PcsArgs.colResG (G : ByteOracleFn) (a : PcsArgs) : SampleExtNOut :=
  sampleExtNG G { input := byteListAppend a.postZetaInput a.obs, output := .nil }
    (CompressWrapPure.tensorNumChallenges a.maxW)

/-- Oracle-parameterized `WireBridge.PcsArgs.openRes`. -/
abbrev PcsArgs.openResG (G : ByteOracleFn) (a : PcsArgs) : SampleExtNOut :=
  sampleExtNG G (PcsArgs.colResG G a).state (CompressWrapPure.tensorNumChallenges a.maxOpen)

/-- Oracle-parameterized `WireBridge.PcsArgs.betaRes`. -/
abbrev PcsArgs.betaResG (G : ByteOracleFn) (a : PcsArgs) : SampleExtNOut :=
  pcsBetasG G (PcsArgs.openResG G a).state.input a.opening.commitPhaseCommits
    a.opening.commitPowWitnesses a.commitPowBits

/-- Oracle-parameterized `WireBridge.PcsArgs.inp2`. -/
abbrev PcsArgs.inp2G (G : ByteOracleFn) (a : PcsArgs) : ByteList :=
  obsLogArities (byteListAppend (PcsArgs.betaResG G a).state.input
    (extRowOnto a.opening.finalPoly .nil)) a.opening.commitPhaseOpenings

/-- Oracle-parameterized `WireBridge.PcsArgs.qpwRes`. -/
abbrev PcsArgs.qpwResG (G : ByteOracleFn) (a : PcsArgs) : PowCheckOut :=
  pcsCheckWitnessG G (PcsArgs.inp2G G a) a.opening.queryPowWitness a.queryPowBits

/-- Oracle-parameterized `WireBridge.PcsArgs.indices`. -/
abbrev PcsArgs.indicesG (G : ByteOracleFn) (a : PcsArgs) : BitListList :=
  sampleQueryIndicesG G (PcsArgs.qpwResG G a).state a.numQueries a.logGmax

/-- Oracle-parameterized `WireBridge.shardPcsArgs`. -/
abbrev shardPcsArgsG (G : ByteOracleFn) (m : SysKey) (p : StarkWire.ShardProof) (input : ByteList)
    (shard : Nat) (z0 : ExtGl) (pins : ExtGlListList) : PcsArgs where
  postZetaInput := (shardFiatShamirG G input shard p.commitments.stage2 p.commitments.quotient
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
  zeta := (shardFiatShamirG G input shard p.commitments.stage2 p.commitments.quotient
    p.intermediateAccs).zeta
  logBlowup := m.params.logBlowup
  logFinalPolyLen := m.params.logFinalPolyLen
  maxLogArity := m.params.maxLogArity
  numQueries := m.params.numQueries
  commitPowBits := m.params.commitPowBits
  queryPowBits := m.params.queryPowBits
  pinning := m.params.pinning
  z0 := z0

/-- Oracle-parameterized `WireBridge.mirrorShardArgs`. -/
abbrev mirrorShardArgsG (G : ByteOracleFn) (m : SysKey) (mb : StarkWire.BatchProof) (i : Nat)
    (p : StarkWire.ShardProof) : PcsArgs :=
  shardPcsArgsG G m p (batchChallengesG G m mb.headers mb.messages mb.pinned).input i
    (batchChallengesG G m mb.headers mb.messages mb.pinned).z0 (nextPins (restPinsN mb.pinned i))

/-- Oracle-parameterized `WireBridge.zOf` under `ByteOracle.challengerOf .v6Batch G`. -/
abbrev zOfG (G : ByteOracleFn) (init : Cryptix.CertiFRI.P3.ChallengerState)
    (sys : System Goldilocks Digest) (a : PinnedBatch) :
    GoldilocksExt3 × Cryptix.CertiFRI.P3.ChallengerState :=
  let ch := ByteOracle.challengerOf .v6Batch G
  ch.sampleExt (ch.observeAll init (batchFirstMessage sys a.batch.preamble))

/-- Oracle-parameterized `WireBridge.lcOf` under `ByteOracle.challengerOf .v6Batch G`. -/
abbrev lcOfG (G : ByteOracleFn) (init : Cryptix.CertiFRI.P3.ChallengerState)
    (sys : System Goldilocks Digest) (a : PinnedBatch) :
    GoldilocksExt3 × GoldilocksExt3 × Cryptix.CertiFRI.P3.ChallengerState :=
  let ch := ByteOracle.challengerOf .v6Batch G
  lookupChallenges ch (ch.observeAll (zOfG G init sys a).2 (pinnedMessage a.pinned))

/-- Oracle-parameterized `WireBridge.shardState` under `ByteOracle.challengerOf .v6Batch G`. -/
abbrev shardStateG (G : ByteOracleFn) (k : Key) (S : System Goldilocks Digest) (a : PinnedBatch)
    (i : Nat) : Cryptix.CertiFRI.P3.ChallengerState :=
  (ByteOracle.challengerOf .v6Batch G).observe (lcOfG G (v6BatchInit k) S a).2.2 (observeNat i)

/-- Oracle-parameterized `WireBridge.shardClaims` under `ByteOracle.challengerOf .v6Batch G`. -/
abbrev shardClaimsG (G : ByteOracleFn) (k : Key) (S : System Goldilocks Digest) (a : PinnedBatch)
    (i : Nat) (P : Wire.ShardProof) : PcsClaims :=
  openingClaimsPinned S P
    (mainChallenges (ByteOracle.challengerOf .v6Batch G) (shardStateG G k S a i) P).zeta
    (zOfG G (v6BatchInit k) S a).1 (a.pinned.getD i #[])

/-! ## Section 3: `WireBridge.Decoders` -/

/-- Oracle-parameterized `WireBridge.verifyRootBytesWithFloor_decoders`. -/
theorem verifyRootBytesWithFloorG_decoders (G : ByteOracleFn)
    {ef r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G ef r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) :
    SysKeyRel (readSystem (ofBytes kb.data.toList)).val k ∧
      (∃ cs, Wire.decodeClaims cb = some cs ∧
        ClaimsRel (readClaims (ofBytes cb.data.toList)).val cs.toList) ∧
      (k.params.stage1Pinning = true →
        BatchCanonical (readBatchProof 1 (ofBytes pb.data.toList)).val →
        ∃ a, decodeBatchPinned pb = some a ∧
          PinnedBatchRel (readBatchProof 1 (ofBytes pb.data.toList)).val a) ∧
      (k.params.stage1Pinning = false →
        BatchCanonical (readBatchProof 0 (ofBytes pb.data.toList)).val →
        ∃ a, decodeBatch pb = some a ∧
          BatchRel (readBatchProof 0 (ofBytes pb.data.toList)).val a) := by
  unfold verifyRootBytesWithFloorG at hacc
  dsimp only at hacc
  obtain ⟨-, hacc⟩ := ite_nat_eq_one hacc
  obtain ⟨-, hacc⟩ := ite_nat_eq_one hacc
  obtain ⟨hsys, hacc⟩ := ite_nat_eq_one hacc
  obtain ⟨hcl, hacc⟩ := ite_nat_eq_one hacc
  obtain ⟨hba, -⟩ := ite_nat_eq_one hacc
  have hsys1 : (readSystem (ofBytes kb.data.toList)).ok = 1 :=
    (readSystem_ok01 _).resolve_left (by simpa [beq_iff_eq] using hsys)
  have hcl1 : (readClaims (ofBytes cb.data.toList)).ok = 1 :=
    (readClaims_ok01 _).resolve_left (by simpa [beq_iff_eq] using hcl)
  have hba1 : (readBatchProof (readSystem (ofBytes kb.data.toList)).val.params.pinning
      (ofBytes pb.data.toList)).ok = 1 :=
    (readBatchProof_ok01 _ _).resolve_left (by simpa [beq_iff_eq] using hba)
  have hrel := readSystem_decodeKey kb hk hsys1
  have hpin : (readSystem (ofBytes kb.data.toList)).val.params.pinning =
      if k.params.stage1Pinning then 1 else 0 := hrel.1.2.2.2.2.2.2.2
  refine ⟨hrel, readClaims_decodeClaims cb hcl1, ?_, ?_⟩
  · intro hp hC
    simp only [hpin, hp, ↓reduceIte] at hba1
    exact readBatchProof_decodeBatchPinned pb hba1 hC
  · intro hp hC
    simp only [hpin, hp, Bool.false_eq_true, ↓reduceIte] at hba1
    obtain ⟨a, ha, hr, _⟩ := readBatchProof_decodeBatch pb hba1 hC
    exact ⟨a, ha, hr⟩

/-! ## Section 4: `WireBridge.Canonical` -/

/-- Oracle-parameterized `WireBridge.chSampleBits_valid`. -/
theorem chSampleBitsG_valid (G : ByteOracleFn) (st : CompressWrapPure.ChallengerState) {n : Nat}
    (hn : n ≤ 32) :
    bitListLen (chSampleBitsG G st n).bits = n ∧ ValidBits (chSampleBitsG G st n).bits := by
  unfold chSampleBitsG
  dsimp only
  apply takeBits_valid
  · exact validBits_byteBitsOnto _ (validBits_byteBitsOnto _ (validBits_byteBitsOnto _
      (validBits_byteBitsOnto _ trivial)))
  · simp only [bitListLen_byteBitsOnto, bitListLen]; omega

/-- Oracle-parameterized `WireBridge.sampleQueryIndices_valid`. -/
theorem sampleQueryIndicesG_valid (G : ByteOracleFn) {logGmax : Nat} (hle : logGmax ≤ 32) :
    ∀ (st : CompressWrapPure.ChallengerState) (n : Nat),
      ValidQueryIndices logGmax (sampleQueryIndicesG G st n logGmax)
  | _, 0 => trivial
  | st, n + 1 => by
    simp only [sampleQueryIndicesG, ValidQueryIndices]
    obtain ⟨hl, hv⟩ := chSampleBitsG_valid G st hle
    exact ⟨hv, hl, sampleQueryIndicesG_valid G hle _ n⟩

/-- Oracle-parameterized `WireBridge.mmcsVerifyMulti_zero_or_one`. -/
theorem mmcsVerifyMultiG_zero_or_one (G : ByteOracleFn) (c : DigestBytesList) (r : U64List3)
    (l : NatList) (i : BitListList) (p : DigestBytesList) (m : Nat) :
    mmcsVerifyMultiG G c r l i p m = 0 ∨ mmcsVerifyMultiG G c r l i p m = 1 :=
  mmcsVerifyMultiG_ok01 G c r l i p m

/-- Oracle-parameterized `WireBridge.pcsFriVerify_openingsOk`. -/
theorem pcsFriVerifyG_openingsOk (G : ByteOracleFn) {postZetaInput : ByteList}
    {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt} {opening : StarkWire.FriProof}
    {s1c s2c qc prepCommit : DigestBytesList} {prepIndices : OptIdxList}
    {logDegrees : NatList} {zeta : ExtGl}
    {logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat}
    {pinning : Nat} {z0 : ExtGl}
    (hok : pcsFriVerifyG G postZetaInput stage1 stage2 qOpened prepOpt opening
      s1c s2c qc prepCommit prepIndices logDegrees zeta
      logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits pinning z0 = 1) :
    ∀ o ∈ batchOpeningListToList opening.inputOpenings, OpeningOk o := by
  unfold pcsFriVerifyG at hok
  dsimp only at hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  generalize hcolEq : sampleExtNG G _ _ = colRes at hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  generalize hopenEq : sampleExtNG G colRes.state _ = openRes at hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  generalize hbetaEq : pcsBetasG G openRes.state.input opening.commitPhaseCommits
    opening.commitPowWitnesses commitPowBits = betaRes at hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  generalize hqpwEq : pcsCheckWitnessG G _ opening.queryPowWitness queryPowBits = qpwRes at hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  set logGmax := sumNatList (extractStepArities opening.commitPhaseOpenings) +
    (logBlowup + logFinalPolyLen)
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨hhf, hok⟩ := ite_nat_eq_one hok
  have hfit := heightsFit_le logBlowup logGmax logDegrees (by simpa [beq_iff_eq] using hhf)
  set hall := heightsAll logDegrees logBlowup
  set indices := sampleQueryIndicesG G qpwRes.state numQueries logGmax
  have hallLe : ∀ h, natInList hall h = 1 → h ≤ logGmax := heightsAll_le logDegrees hfit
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
  have hs1_1 := (mmcsVerifyMultiG_zero_or_one G _ _ _ _ _ _).resolve_left
    (by simpa [beq_iff_eq] using hs1)
  obtain ⟨hs2, hok⟩ := ite_nat_eq_one hok
  have hs2_1 := (mmcsVerifyMultiG_zero_or_one G _ _ _ _ _ _).resolve_left
    (by simpa [beq_iff_eq] using hs2)
  obtain ⟨hsq, hok⟩ := ite_nat_eq_one hok
  have hsq_1 := (mmcsVerifyMultiG_zero_or_one G _ _ _ _ _ _).resolve_left
    (by simpa [beq_iff_eq] using hsq)
  have hlenAll : natListLen hall = natListLen logDegrees := natListLen_heightsAll _ _
  have trace3 : ∀ (s1rows s2rows qrows : U64List3),
      (∀ q ∈ u64List3ToList s1rows, u64ListListLen q = natListLen logDegrees) →
      (∀ q ∈ u64List3ToList s2rows, u64ListListLen q = natListLen logDegrees) →
      (∀ q ∈ u64List3ToList qrows, u64ListListLen q = natListLen logDegrees) →
      s1rows = boS1.openedValues → s2rows = boS2.openedValues → qrows = boQ.openedValues →
      OpeningOk boS1 ∧ OpeningOk boS2 ∧ OpeningOk boQ := by
    intro s1rows s2rows qrows h1 h2 h3 e1 e2 e3
    subst e1 e2 e3
    exact ⟨mmcsVerifyMultiG_words3Ok G hs1_1 hallLe (fun q hq => (h1 q hq).trans hlenAll.symm),
      mmcsVerifyMultiG_words3Ok G hs2_1 hallLe (fun q hq => (h2 q hq).trans hlenAll.symm),
      mmcsVerifyMultiG_words3Ok G hsq_1 hallLe (fun q hq => (h3 q hq).trans hlenAll.symm)⟩
  cases hpo : prepOpt with
  | noPreprocessed =>
    subst hpo
    cases io3 with
    | cons _ _ => simp at hok
    | nil =>
      dsimp only at hok
      generalize hql : queryLoop indices _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = qLoop
        at hok
      by_cases hq0 : qLoop.ok = 0
      · simp [hq0] at hok
      subst hql
      obtain ⟨h1, h2, h3, -⟩ := queryLoop_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hq0
      obtain ⟨o1, o2, o3⟩ := trace3 _ _ _ h1 h2 h3 rfl rfl rfl
      intro o ho
      simp only [batchOpeningListToList, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl
      · exact o1
      · exact o2
      · exact o3
  | somePreprocessed round =>
    subst hpo
    cases io3 with
    | nil => simp at hok
    | cons boP io4 =>
    cases io4 with
    | cons _ _ => simp at hok
    | nil =>
      dsimp only at hok
      set ph := heightsPrep logDegrees logBlowup prepIndices
      set lp := heightsMax ph
      obtain ⟨hp0, hok⟩ := ite_nat_eq_one hok
      have hp1 := (mmcsVerifyMultiG_zero_or_one G _ _ _ _ _ _).resolve_left
        (by simpa [beq_iff_eq] using hp0)
      generalize hql : queryLoop indices _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = qLoop
        at hok
      by_cases hq0 : qLoop.ok = 0
      · simp [hq0] at hok
      subst hql
      obtain ⟨h1, h2, h3, h4⟩ := queryLoop_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hq0
      obtain ⟨o1, o2, o3⟩ := trace3 _ _ _ h1 h2 h3 rfl rfl rfl
      have o4 : OpeningOk boP :=
        mmcsVerifyMultiG_words3Ok G hp1 (le_heightsMax ph) (h4 round rfl)
      intro o ho
      simp only [batchOpeningListToList, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl
      · exact o1
      · exact o2
      · exact o3
      · exact o4

/-- Oracle-parameterized `WireBridge.verifyShard_canonical`. -/
theorem verifyShardG_canonical (G : ByteOracleFn) {sys : SysKey} {header : StarkWire.ShardHeader}
    {shard : Nat} {proof : StarkWire.ShardProof} {input : ByteList} {lch fch z0 : ExtGl}
    {pins : ExtGlListList}
    (htr : ∀ c, sys.prepCommit = .someCommit c → rankedCount sys.prepIndices ≠ 0)
    (hok : (verifyShardWithFloorG G 1 sys header shard proof input lch fch z0 pins).ok = 1) :
    HeaderOk header ∧ ShardOk proof := by
  have hsa := verifyShardWithFloorG_core G hok
  have hbits := bitsOk_of_allBits _ hsa.active_bits
  have hpcs := pcsFriVerifyG_core G hsa.pcs_ok
  refine ⟨?_, hbits, ⟨wordsOk_of_powWitnessesValid _ _ hpcs.commitPow_valid,
    pcsFriVerifyG_openingsOk G hsa.pcs_ok, hpcs.queryPow_ltP⟩, ?_⟩
  · show BitsOk header.active
    rw [hsa.active_match]; exact hbits
  · cases hpo : proof.preprocessedOpened with
    | noPreprocessed => trivial
    | somePreprocessed r =>
      cases r with
      | cons _ _ => trivial
      | nil =>
        exfalso
        obtain ⟨c, hpc⟩ : ∃ c, sys.prepCommit = .someCommit c := by
          rcases hsa.prep_presence_match with ⟨_, h⟩ | ⟨c, _, hc, _⟩
          · rw [hpo] at h; cases h
          · exact ⟨c, hc⟩
        have hap : (selectActivePrep sys.prepIndices proof.active).ok ≠ 0 := by
          rw [hsa.select_prep_ok]; decide
        have hr : rankedCount (selectActivePrep sys.prepIndices proof.active).prepIndices ≠ 0 := by
          rw [selectActivePrep_rankedCount _ _ hap]; exact htr c hpc
        have hood := hsa.ood_ok
        rw [hpo, oodLoop_eq_zero_of_ranked _ _ hr] at hood
        cases hood

/-- Oracle-parameterized `WireBridge.verifyShardsWithFloor_canonical`. -/
theorem verifyShardsWithFloorG_canonical (G : ByteOracleFn) {sys : SysKey}
    (htr : ∀ c, sys.prepCommit = .someCommit c → rankedCount sys.prepIndices ≠ 0) :
    ∀ (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat)
      (input : ByteList) (lch fch z0 acc : ExtGl),
      (verifyShardsWithFloorG G 1 sys headers proofs pinned shard input lch fch z0 acc).ok ≠ 0 →
      (∀ h ∈ shardHeaderListToList headers, HeaderOk h) ∧
        ∀ p ∈ shardProofListToList proofs, ShardOk p
  | .nil, .nil, _, _, _, _, _, _, _, _ =>
    ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | .nil, .cons _ _, _, _, _, _, _, _, _, hok => by simp [verifyShardsWithFloorG] at hok
  | .cons _ _, .nil, _, _, _, _, _, _, _, hok => by simp [verifyShardsWithFloorG] at hok
  | .cons h hrest, .cons p prest, pinned, shard, input, lch, fch, z0, acc, hok => by
    unfold verifyShardsWithFloorG at hok
    dsimp only at hok
    by_cases hr0 : (verifyShardWithFloorG G 1 sys h shard p input lch fch z0
        (nextPins pinned)).ok = 0
    · simp [hr0] at hok
    have hr1 := (verifyShardWithFloorG_ok01 G 1 sys h shard p input lch fch z0
      (nextPins pinned)).resolve_left hr0
    rw [ite_eq_right (by rw [beq_iff_eq]; exact hr0)] at hok
    obtain ⟨hh, hp⟩ := verifyShardG_canonical G htr hr1
    obtain ⟨ihh, ihp⟩ := verifyShardsWithFloorG_canonical G htr hrest prest _ _ _ _ _ _ _ hok
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · simp only [shardHeaderListToList, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hh
      · exact ihh x hx
    · simp only [shardProofListToList, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hp
      · exact ihp x hx

/-- Oracle-parameterized `WireBridge.verifyBatch_batchCanonical`. -/
theorem verifyBatchG_batchCanonical (G : ByteOracleFn) {sys : SysKey} {batch : StarkWire.BatchProof}
    (htr : ∀ c, sys.prepCommit = .someCommit c → rankedCount sys.prepIndices ≠ 0)
    (hok : (verifyBatchWithFloorG G 1 sys batch).ok ≠ 0) : BatchCanonical batch := by
  by_contra hC
  have hz : ∀ (input : ByteList) (lch fch z0 acc : ExtGl),
      (verifyShardsWithFloorG G 1 sys batch.headers batch.proofs batch.pinned 0 input lch fch z0
        acc).ok = 0 := fun input lch fch z0 acc =>
    (verifyShardsWithFloorG_ok01 G 1 sys _ _ _ _ _ _ _ _ _).resolve_right fun h1 =>
      hC (verifyShardsWithFloorG_canonical G htr _ _ _ _ _ _ _ _ _ (by rw [h1]; decide))
  apply hok
  simp [verifyBatchWithFloorG, hz]

/-- Oracle-parameterized `WireBridge.verifyRootBytesWithFloor_canonical`. -/
theorem verifyRootBytesWithFloorG_canonical (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {keyBytes claimsBytes proofBytes : ByteList}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      keyBytes claimsBytes proofBytes = 1) :
    BatchCanonical
      (readBatchProof (readSystem keyBytes).val.params.pinning proofBytes).val := by
  obtain ⟨hsys, -, hvb, -⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  have htr : ∀ c, (readSystem keyBytes).val.prepCommit = .someCommit c →
      rankedCount (readSystem keyBytes).val.prepIndices ≠ 0 := fun c hc => by
    have h := readSystem_trailer keyBytes hsys
    rw [hc] at h
    exact rankedCount_of_trailerOk h
  exact verifyBatchG_batchCanonical G htr hvb

/-! ## Section 5: `WireBridge.FixedActive` -/

/-- Oracle-parameterized `WireBridge.verifyShard_select`. -/
theorem verifyShardG_select (G : ByteOracleFn) {e : Nat} {sys : SysKey}
    {header : StarkWire.ShardHeader} {shard : Nat} {proof : StarkWire.ShardProof}
    {input : ByteList} {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G e sys header shard proof input lch fch z0 pins).ok = 1) :
    (selectActiveCircuits sys.circuits proof.active).ok = 1 ∧
      (selectActivePrep sys.prepIndices proof.active).ok = 1 ∧ header.active = proof.active := by
  have hsa := verifyShardWithFloorG_core G hok
  exact ⟨hsa.select_circuits_ok, hsa.select_prep_ok, hsa.active_match⟩

/-- Oracle-parameterized `WireBridge.fixedActiveOk_bridge`. -/
theorem fixedActiveOk_bridgeG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {e : Nat} :
    ∀ (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat)
      (input : ByteList) (lch fch z0 acc : ExtGl)
      (hl : List (Stark.ShardHeader Goldilocks Digest)),
      LRel HeaderRel (shardHeaderListToList headers) hl →
      (verifyShardsWithFloorG G e m headers proofs pinned shard input lch fch z0 acc).ok = 1 →
      (hl.all fun h => (List.range sys.circuits.size).all fun ci =>
        h.active.getD ci false || !Admissible.hasFixed sys ci) = true
  | .nil, _, _, _, _, _, _, _, _, [], _, _ => rfl
  | .nil, _, _, _, _, _, _, _, _, _ :: _, hh, _ => by simp [shardHeaderListToList, LRel] at hh
  | .cons _ _, _, _, _, _, _, _, _, _, [], hh, _ => by simp [shardHeaderListToList, LRel] at hh
  | .cons h hrest, proofs, pinned, shard, input, lch, fch, z0, acc, ha :: hl, hh, hok => by
    obtain ⟨hha, hhr⟩ := hh
    cases proofs with
    | nil => simp [verifyShardsWithFloorG] at hok
    | cons p prest =>
    unfold verifyShardsWithFloorG at hok
    dsimp only at hok
    split at hok
    · cases hok
    rename_i hr0
    have hr1 : (verifyShardWithFloorG G e m h shard p input lch fch z0 (nextPins pinned)).ok = 1 :=
      (verifyShardWithFloorG_ok01 G e m h shard p input lch fch z0 (nextPins pinned)).resolve_left
        (by simpa [beq_iff_eq] using hr0)
    obtain ⟨hsc, hsp, hact⟩ := verifyShardG_select G hr1
    rw [← hact] at hsc hsp
    have hone := fixedActive_header hrel hs hha.1 hsc hsp
    have ih := fixedActiveOk_bridgeG G hrel hs hrest prest _ _ _ _ _ _ _ hl hhr hok
    simp only [List.all_cons, hone, Bool.true_and]
    exact ih

/-- Oracle-parameterized `WireBridge.fixedActiveOk_of_verifyShards`. -/
theorem fixedActiveOk_of_verifyShardsG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {e : Nat} {headers : ShardHeaderList} {proofs : ShardProofList} {pinned : OpenedRound}
    {shard : Nat} {input : ByteList} {lch fch z0 acc : ExtGl}
    {pre : BatchPreamble Goldilocks Digest}
    (hh : LRel HeaderRel (shardHeaderListToList headers) pre.headers.toList)
    (hok : (verifyShardsWithFloorG G e m headers proofs pinned shard input lch fch z0 acc).ok = 1) :
    Admissible.fixedActiveOk sys pre = true := by
  unfold Admissible.fixedActiveOk
  rw [← Array.all_toList]
  exact fixedActiveOk_bridgeG G hrel hs headers proofs pinned shard input lch fch z0 acc
    pre.headers.toList hh hok

/-! ## Section 6: `WireBridge.RowBudget` -/

/-- Oracle-parameterized `WireBridge.verifyShardsWithFloor_headers`. -/
theorem verifyShardsWithFloorG_headers (G : ByteOracleFn) {sys : SysKey}
    (P : StarkWire.ShardHeader → Prop)
    (hP : ∀ (h : StarkWire.ShardHeader) (shard : Nat) (p : StarkWire.ShardProof) (input : ByteList)
      (lch fch z0 : ExtGl) (pins : ExtGlListList),
      (verifyShardWithFloorG G 1 sys h shard p input lch fch z0 pins).ok = 1 → P h) :
    ∀ (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat)
      (input : ByteList) (lch fch z0 acc : ExtGl),
      (verifyShardsWithFloorG G 1 sys headers proofs pinned shard input lch fch z0 acc).ok ≠ 0 →
      ∀ h ∈ shardHeaderListToList headers, P h
  | .nil, _, _, _, _, _, _, _, _, _ => fun _ h => by cases h
  | .cons _ _, .nil, _, _, _, _, _, _, _, hok => by simp [verifyShardsWithFloorG] at hok
  | .cons h hrest, .cons p prest, pinned, shard, input, lch, fch, z0, acc, hok => by
    unfold verifyShardsWithFloorG at hok
    dsimp only at hok
    by_cases hr0 : (verifyShardWithFloorG G 1 sys h shard p input lch fch z0
        (nextPins pinned)).ok = 0
    · simp [hr0] at hok
    have hr1 := (verifyShardWithFloorG_ok01 G 1 sys h shard p input lch fch z0
      (nextPins pinned)).resolve_left hr0
    rw [ite_eq_right (by rw [beq_iff_eq]; exact hr0)] at hok
    intro x hx
    simp only [shardHeaderListToList, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hP _ _ _ _ _ _ _ _ hr1
    · exact verifyShardsWithFloorG_headers G P hP hrest prest _ _ _ _ _ _ _ hok x hx

/-- Oracle-parameterized `WireBridge.verifyShard_logDegrees`. -/
theorem verifyShardG_logDegrees (G : ByteOracleFn) {sys : SysKey} {h : StarkWire.ShardHeader}
    {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList} {lch fch z0 : ExtGl}
    {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 sys h shard p input lch fch z0 pins).ok = 1) :
    ∀ ld, natInList h.logDegrees ld = 1 → ld + sys.params.logBlowup ≤ 32 := by
  have hsa := verifyShardWithFloorG_core G hok
  have hpcs := pcsFriVerifyG_core G hsa.pcs_ok
  intro ld hld
  rw [hsa.logDegrees_match] at hld
  have h1 := heightsFit_le sys.params.logBlowup _ p.logDegrees hpcs.heightsFit_ne_zero ld hld
  have h2 := hpcs.logGmax_lt_33
  omega

/-- Oracle-parameterized `WireBridge.verifyBatch_rowChecks`. -/
theorem verifyBatchG_rowChecks (G : ByteOracleFn) {sys : SysKey} {batch : StarkWire.BatchProof}
    (hok : (verifyBatchWithFloorG G 1 sys batch).ok ≠ 0) :
    batchRowsOk (circuitRowWeights sys.circuits) batch.headers 0 = 1 ∧
      rowBudgetOk sys batch.headers = 1 ∧
      ∀ h ∈ shardHeaderListToList batch.headers, ∀ ld, natInList h.logDegrees ld = 1 →
        ld + sys.params.logBlowup ≤ 32 := by
  refine ⟨?_, ?_, ?_⟩
  · refine (WireBridge.batchRowsOk_zero_or_one _ _ _).resolve_left fun h0 => hok ?_
    simp [verifyBatchWithFloorG, h0]
  · refine (WireBridge.rowBudgetOk_zero_or_one _ _).resolve_left fun h0 => hok ?_
    change rowBudgetOkWithFloor 1 sys batch.headers = 0 at h0
    simp [verifyBatchWithFloorG, h0]
  · by_contra hC
    have hz : ∀ (input : ByteList) (lch fch z0 acc : ExtGl),
        (verifyShardsWithFloorG G 1 sys batch.headers batch.proofs batch.pinned 0 input lch fch z0
          acc).ok = 0 := fun input lch fch z0 acc =>
      (verifyShardsWithFloorG_ok01 G 1 sys _ _ _ _ _ _ _ _ _).resolve_right fun h1 =>
        hC (verifyShardsWithFloorG_headers G _
          (fun _ _ _ _ _ _ _ _ hs => verifyShardG_logDegrees G hs)
          _ _ _ _ _ _ _ _ _ (by rw [h1]; decide))
    apply hok
    simp [verifyBatchWithFloorG, hz]

/-! ## Section 7: `WireBridge.Compose` -/

/-- Oracle-parameterized `WireBridge.verifyRootBytesWithFloor_pinned_decode_rowBudget`. -/
theorem verifyRootBytesWithFloorG_pinned_decode_rowBudget (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true) :
    (∃ cs, Wire.decodeClaims cb = some cs ∧
        ClaimsRel (readClaims (ofBytes cb.data.toList)).val cs.toList) ∧
      ∃ a S, decodeBatchPinned pb = some a ∧ k.toPinnedSystem = some S ∧
        PinnedBatchRel (readBatchProof 1 (ofBytes pb.data.toList)).val a ∧
        Stark.Admissible.rowBudgetOk S (Ix.Cert.MultiStark.Pinned.aiurProfile k).bounds
          a.batch.preamble = true := by
  obtain ⟨hpin, -, S, hps, hbs, -, -, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  have hadm : Ix.Cert.MultiStark.Pinned.keyAdmissionOk k = true := by
    simp only [Ix.Cert.MultiStark.Pinned.keyOk, Bool.and_eq_true] at hkey
    exact hkey.1.1.2
  obtain ⟨hrel, hcl, hpb, -⟩ := verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloorG_canonical G hacc
  rw [hp1] at hcan
  obtain ⟨a, ha, hrelB⟩ := hpb hpin hcan
  refine ⟨hcl, a, S, ha, hps, hrelB, ?_⟩
  obtain ⟨-, -, hvb, -⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hvb
  obtain ⟨hrows, hbud, hlog⟩ := verifyBatchG_rowChecks G hvb
  exact rowBudgetOk_bridge hrel hps hbs hadm hp1 hrelB.1.1 hrows hbud hlog

/-! ## Section 8: `WireBridge.ComposePolicy` -/

/-- Oracle-parameterized `WireBridge.verifyBatch_messageChecks`. -/
theorem verifyBatchG_messageChecks (G : ByteOracleFn) {sys : SysKey} {batch : StarkWire.BatchProof}
    (hok : (verifyBatchWithFloorG G 1 sys batch).ok ≠ 0) :
    assertClosurePairs batch.messages u64Zero u64Zero 0 = 1 ∧
      (assertClosureWidthsLoop batch.messages (systemRomWidths sys.circuits) 0).fst ≠ 0 ∧
      (assertClosureWidthsLoop batch.messages (systemRomWidths sys.circuits) 0).snd ≤
        shardHeaderListLen batch.headers * natListLen (systemRomWidths sys.circuits) := by
  refine ⟨?_, ?_, ?_⟩
  · refine (assertClosurePairs_zero_or_one _ _ _ _).resolve_left fun h0 => hok ?_
    simp [verifyBatchWithFloorG, h0]
  · intro h0
    apply hok
    simp [verifyBatchWithFloorG, h0]
  · refine Nat.le_of_not_lt fun hlt => hok ?_
    simp [verifyBatchWithFloorG, hlt]

/-- Oracle-parameterized `WireBridge.pow_of_shard`. -/
theorem pow_of_shardG (G : ByteOracleFn) {sys : SysKey} {h : StarkWire.ShardHeader} {shard : Nat}
    {p : StarkWire.ShardProof} {input : ByteList} {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 sys h shard p input lch fch z0 pins).ok = 1) : PowOk sys p := by
  have hsa := verifyShardWithFloorG_core G hok
  have hpcs := pcsFriVerifyG_core G hsa.pcs_ok
  exact ⟨hpcs.commitPow_valid, hpcs.queryPow_zero⟩

/-- Oracle-parameterized `WireBridge.verifyShardsWithFloor_proofs`. -/
theorem verifyShardsWithFloorG_proofs (G : ByteOracleFn) {sys : SysKey}
    (P : StarkWire.ShardProof → Prop)
    (hP : ∀ (h : StarkWire.ShardHeader) (shard : Nat) (p : StarkWire.ShardProof) (input : ByteList)
      (lch fch z0 : ExtGl) (pins : ExtGlListList),
      (verifyShardWithFloorG G 1 sys h shard p input lch fch z0 pins).ok = 1 → P p) :
    ∀ (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat)
      (input : ByteList) (lch fch z0 acc : ExtGl),
      (shardProofListToList proofs).length = (shardHeaderListToList headers).length →
      (verifyShardsWithFloorG G 1 sys headers proofs pinned shard input lch fch z0 acc).ok ≠ 0 →
      ∀ p ∈ shardProofListToList proofs, P p
  | .nil, .nil, _, _, _, _, _, _, _, _, _ => fun _ h => by cases h
  | .nil, .cons _ _, _, _, _, _, _, _, _, hlen, _ => by
    simp [shardProofListToList, shardHeaderListToList] at hlen
  | .cons _ _, .nil, _, _, _, _, _, _, _, _, hok => by simp [verifyShardsWithFloorG] at hok
  | .cons h hrest, .cons p prest, pinned, shard, input, lch, fch, z0, acc, hlen, hok => by
    unfold verifyShardsWithFloorG at hok
    dsimp only at hok
    by_cases hr0 : (verifyShardWithFloorG G 1 sys h shard p input lch fch z0
        (nextPins pinned)).ok = 0
    · simp [hr0] at hok
    have hr1 := (verifyShardWithFloorG_ok01 G 1 sys h shard p input lch fch z0
      (nextPins pinned)).resolve_left hr0
    rw [ite_eq_right (by rw [beq_iff_eq]; exact hr0)] at hok
    intro x hx
    simp only [shardProofListToList, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hP _ _ _ _ _ _ _ _ hr1
    · simp only [shardProofListToList, shardHeaderListToList, List.length_cons] at hlen
      exact verifyShardsWithFloorG_proofs G P hP hrest prest _ _ _ _ _ _ _ (by omega) hok x hx

/-- Oracle-parameterized `WireBridge.verifyBatch_pow`. -/
theorem verifyBatchG_pow (G : ByteOracleFn) {sys : SysKey} {batch : StarkWire.BatchProof}
    (hok : (verifyBatchWithFloorG G 1 sys batch).ok ≠ 0) :
    ∀ p ∈ shardProofListToList batch.proofs, PowOk sys p := by
  have hlen : (shardProofListToList batch.proofs).length =
      (shardHeaderListToList batch.headers).length := by
    by_contra hne
    apply hok
    have hne' : shardProofListLen batch.proofs ≠ shardHeaderListLen batch.headers := by
      rw [shardProofListLen_eq, shardHeaderListLen_eq]; exact hne
    simp [verifyBatchWithFloorG, hne']
  by_contra hC
  have hz : ∀ (input : ByteList) (lch fch z0 acc : ExtGl),
      (verifyShardsWithFloorG G 1 sys batch.headers batch.proofs batch.pinned 0 input lch fch z0
        acc).ok = 0 := fun input lch fch z0 acc =>
    (verifyShardsWithFloorG_ok01 G 1 sys _ _ _ _ _ _ _ _ _).resolve_right fun h1 =>
      hC (verifyShardsWithFloorG_proofs G _ (fun _ _ _ _ _ _ _ _ hs => pow_of_shardG G hs)
        _ _ _ _ _ _ _ _ _ hlen (by rw [h1]; decide))
  apply hok
  simp [verifyBatchWithFloorG, hz]

/-- Oracle-parameterized `WireBridge.verifyRootBytesWithFloor_pinned_policy`. -/
theorem verifyRootBytesWithFloorG_pinned_policy (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true) :
    ∃ a, decodeBatchPinned pb = some a ∧
      Ix.Cert.MultiStark.Pinned.messagesOk k a.batch.preamble.headers.size
        a.batch.preamble.messages = true ∧
      Ix.Cert.MultiStark.Pinned.batchRowsOk k a.batch.preamble = true ∧
      Ix.Cert.MultiStark.Pinned.powWitnessesOk k.params a.batch = true ∧
      Wire.decodeMessages (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) =
        some a.batch.preamble.messages ∧
      Ix.Cert.MultiStark.Pinned.batchPolicyOk k
        (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true := by
  obtain ⟨hpin, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloorG_canonical G hacc
  rw [hp1] at hcan
  obtain ⟨a, ha, hrelB⟩ := hpb hpin hcan
  obtain ⟨-, -, hvb, -⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hvb
  have hnomem : Ix.Cert.MultiStark.Pinned.keyHasForbiddenMemseg k = false := by
    simp only [Ix.Cert.MultiStark.Pinned.keyOk, Bool.and_eq_true, Bool.not_eq_true'] at hkey
    exact hkey.2
  obtain ⟨hrows, -, -⟩ := verifyBatchG_rowChecks G hvb
  obtain ⟨hpairs, hw, hcount⟩ := verifyBatchG_messageChecks G hvb
  have hH := hrelB.1.1
  have hlenH : (shardHeaderListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length =
      a.batch.preamble.headers.size := hH.length_eq
  have hmsg : Ix.Cert.MultiStark.Pinned.messagesOk k a.batch.preamble.headers.size
      a.batch.preamble.messages = true := by
    refine messagesOk_of_mirror hrel (keyRomWidthsMirrorOk_of_rowWeights hwt) hnomem hunseg
      hrelB.1.2.1 (readBatchProof_messagesBytes 1 _) hpairs hw ?_
    rw [← hlenH, ← shardHeaderListLen_eq]
    exact hcount
  have hrw := batchRowsOk_bridge hrel hwt hH hrows
  have hpow := powWitnessesOk_bridge hrel hrelB.1.2.2 (verifyBatchG_pow G hvb)
  have hdm := decodeMessages_proofMessagesBytes ha (messagesWireOk_of hrelB.1.2.1 hpairs)
  refine ⟨a, ha, hmsg, hrw, hpow, hdm, ?_⟩
  unfold Ix.Cert.MultiStark.Pinned.batchPolicyOk
  rw [hdm, ha]
  simp [hmsg, hrw, hpow]

/-! ## Section 9: `WireBridge.PrepAlign` -/

/-- Oracle-parameterized `WireBridge.prepAligned_of_root`. -/
theorem prepAligned_of_rootG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S) :
    ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P →
      PrepAligned (readSystem (ofBytes kb.data.toList)).val S p P := by
  obtain ⟨hpin, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloorG_canonical G hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'
  cases ha'
  obtain ⟨hsys1, -, hvb, -⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hvb
  obtain ⟨-, -, hplen, -, -, hshs⟩ := verifyBatchWithFloorG_parts G hvb
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  have hrank : OptIdxRanked 0 (readSystem (ofBytes kb.data.toList)).val.prepIndices :=
    (readSystem_sound _ hsys1).2.2.2.2.2.1.prepIndices_ranked
  have hidx : LRel IdxRel (optIdxListToList (readSystem (ofBytes kb.data.toList)).val.prepIndices)
      S.preprocessedIndices.toList := by
    rw [(toPinnedSystem_fields hS).2]
    exact hrel.2.2.2
  intro i p P hp hP'
  have hip : i < (shardProofListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length :=
    (List.getElem?_eq_some_iff.mp hp).1
  have hih : i < (shardHeaderListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length := by
    rw [← shardHeaderListLen_eq, ← hplen, shardProofListLen_eq]
    exact hip
  have hok := verifyShardsG_at G _ _ _ _ _ _ _ _ _ hne0 i _ _ (List.getElem?_eq_getElem hih) hp
  obtain ⟨P', hP1, hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  have hP'' : a.batch.proofs.toList[i]? = some P := by
    rw [Array.getElem?_toList]; exact hP'
  rw [hP''] at hP1
  cases hP1
  exact prepAligned_of_parts hrank hidx (verifyShardWithFloorG_core G hok).select_prep_ok hPrel.1
    hPrel.2.2.2.2.2.2.2.2.1

/-! ## Section 10: `WireBridge.PcsLayoutDerived` -/

private theorem pins_fixedActive_of_rootG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S) :
    ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P →
      shardPinsOk S P.active (a.pinned.getD i #[]) = true ∧ FixedActive S P.active := by
  obtain ⟨hpin, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloorG_canonical G hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'
  cases ha'
  obtain ⟨-, -, hvb, -⟩ := verifyRootBytesWithFloorG_assertClaims G hacc
  rw [hp1] at hvb
  obtain ⟨-, -, hplen, hbch, -, hshs⟩ := verifyBatchWithFloorG_parts G hvb
  have hpins1 := batchChallengesG_pinned G hp1 hbch
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  have hpinsOk : Cryptix.CertiFRI.Stark.pinsOk S a.batch.preamble a.pinned = true := by
    refine pinsOk_bridge_preamble hrel (decodeKey_check hk) hS hrelB.1.1 hrelB.2 ?_ hpins1
    refine verifyShardsWithFloorG_headers G _ (fun h _ _ _ _ _ _ _ hok => ?_) _ _ _ _ _ _ _ _ _ hne0
    have hsa := verifyShardWithFloorG_core G hok
    rw [hsa.active_match]
    exact hsa.active_len
  intro i p P hp hP'
  have hip : i < (shardProofListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length :=
    (List.getElem?_eq_some_iff.mp hp).1
  have hih : i < (shardHeaderListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length := by
    rw [← shardHeaderListLen_eq, ← hplen, shardProofListLen_eq]
    exact hip
  have hok := verifyShardsG_at G _ _ _ _ _ _ _ _ _ hne0 i _ _ (List.getElem?_eq_getElem hih) hp
  rw [Nat.zero_add] at hok
  obtain ⟨hsc, hsp, hactEq⟩ := verifyShardG_select G hok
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

/-- Oracle-parameterized `WireBridge.pcsLayoutOk_of_shard`. -/
theorem pcsLayoutOk_of_shardG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hchk : k.check = true)
    (hs : k.toPinnedSystem = some sys) (hrank : OptIdxRanked 0 m.prepIndices)
    (hp1 : m.params.pinning = 1) (hmw : Stark.Admissible.mainWidthOk sys = true)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pinsM : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pinsM).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P)
    {pins : Array (Array GoldilocksExt3)} (hpr : ExtListListRel pinsM pins)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hshape : Stark.shapeOkWith qlog sys P = true)
    (hpins : Stark.shardPinsOk sys P.active pins = true)
    (hfa : FixedActive sys P.active) (ζ z0 : GoldilocksExt3) :
    pcsLayoutOk (shardPcsArgsG G m p input shard z0m pinsM) sys.fri
      (openingClaimsPinned sys P ζ z0 pins) = true := by
  have hsa := verifyShardWithFloorG_core G hok
  have hfri := toPinnedSystem_fri hs
  have hlb : sys.fri.logBlowup = m.params.logBlowup := by rw [hfri, hrel.1.1]; rfl
  obtain ⟨hsc, hsp, -⟩ := verifyShardG_select G hok
  have hpo : (pinnedOpenings 1 z0m p.logDegrees m.params.logBlowup
      (selectActiveCircuits m.circuits p.active).circuits
      (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
      p.preprocessedOpened).ok = 1 := by
    have h := hsa.pinned_openings_ok
    rwa [hp1] at h
  have hS1 := stage1ClaimsRel_of_pinnedWith hrel hchk hs hP hshape hsc hsp hpr hpins hpo
  have hFix := fixedClaimsRel_of_pinnedWith hrel hchk hs hrank hP hshape hfa hsc hsp
    hsa.prep_presence_match hpr hpins hpo ζ z0
  have hLD : natListToList p.logDegrees = P.logDegrees.toList := lrel_eq hP.2.2.2.2.2.1
  have hPI : (optIdxListToList (selectActivePrep m.prepIndices p.active).prepIndices).length =
      (natListToList p.logDegrees).length := by
    have hf := congrArg List.length (flags_select _ _ _ hP.1 hsp)
    rw [List.length_map, List.length_map, ← activeIndices_eq_activeList] at hf
    obtain ⟨-, hlds, -, -⟩ := shapeOk_facts hshape
    rw [hf, hLD]
    exact hlds.symm.trans Array.length_toList.symm
  refine pcsLayoutOk_of_rels (a := shardPcsArgsG G m p input shard z0m pinsM) (params := sys.fri)
    (ζ := ζ) (z0 := z0) (pins := pins) hp1 hlb hshape hmw hLD hPI ?_ hP.2.2.2.2.2.2.2.2.2.2
    hP.2.2.2.2.2.2.2.1 ?_ ?_
  · show Stage1ClaimsRel (pinnedOpenings m.params.pinning z0m p.logDegrees m.params.logBlowup
      (selectActiveCircuits m.circuits p.active).circuits
      (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
      p.preprocessedOpened).stage1 sys P pins
    rw [hp1]
    exact hS1
  · show FixedClaimsRel p.logDegrees (selectActivePrep m.prepIndices p.active).prepIndices ζ z0 _
      (pinnedOpenings m.params.pinning z0m p.logDegrees m.params.logBlowup
        (selectActiveCircuits m.circuits p.active).circuits
        (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
        p.preprocessedOpened).prepOpt
    rw [hp1]
    exact hFix
  · show PcsLayout.PrepThree (pinnedOpenings m.params.pinning z0m p.logDegrees m.params.logBlowup
        (selectActiveCircuits m.circuits p.active).circuits
        (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
        p.preprocessedOpened).prepOpt
    rw [hp1]
    exact prepThree_of_pinned hpo

/-- Oracle-parameterized `WireBridge.pcsLayoutOk_of_root`. -/
theorem pcsLayoutOk_of_rootG (G : ByteOracleFn)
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
    (ζ z0 : GoldilocksExt3) :
    pcsLayoutOk (mirrorShardArgsG G (readSystem (ofBytes kb.data.toList)).val
        (readBatchProof 1 (ofBytes pb.data.toList)).val i p) S.fri
      (openingClaimsPinned S P ζ z0 (a.pinned.getD i #[])) = true := by
  obtain ⟨hpin, -, S₀, hS₀, -, -, -, -, hmw⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain rfl : S = S₀ := Option.some.inj (hS.symm.trans hS₀)
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloorG_canonical G hacc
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
  exact pcsLayoutOk_of_shardG G hrel (decodeKey_check hk) hS hrank hp1 hmw hok hPrel
    (pins_rel hrelB.2 i) hsh hpins hfa ζ z0

/-- Oracle-parameterized `WireBridge.pcsLayoutOk_shardClaims`. -/
theorem pcsLayoutOk_shardClaimsG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S) {i : Nat} {p : StarkWire.ShardProof} {P : Wire.ShardProof}
    (hp : (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? =
      some p)
    (hP' : a.batch.proofs[i]? = some P) {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog S P = true) :
    pcsLayoutOk (mirrorShardArgsG G (readSystem (ofBytes kb.data.toList)).val
        (readBatchProof 1 (ofBytes pb.data.toList)).val i p) S.fri
      (shardClaimsG G k S a i P) = true :=
  pcsLayoutOk_of_rootG G hacc hk hkey ha hS hp hP' hsh _ _

/-! ## Section 11: `WireBridge.ProofLayoutDerived` -/

/-- Oracle-parameterized `WireBridge.accepts_rowCounts`. -/
theorem acceptsG_rowCounts (G : ByteOracleFn) {a : PcsArgs} (hok : PcsArgs.AcceptsG G a) :
    ∃ boS1 boS2 boQ io3,
      a.opening.inputOpenings = .cons boS1 (.cons boS2 (.cons boQ io3)) ∧
      (∀ q ∈ u64List3ToList boS1.openedValues, u64ListListLen q = natListLen a.logDegrees) ∧
      (∀ q ∈ u64List3ToList boS2.openedValues, u64ListListLen q = natListLen a.logDegrees) ∧
      (∀ q ∈ u64List3ToList boQ.openedValues, u64ListListLen q = natListLen a.logDegrees) ∧
      (a.prepOpt = .noPreprocessed → io3 = .nil) ∧
      (∀ r, a.prepOpt = .somePreprocessed r → ∃ boP, io3 = .cons boP .nil ∧
        ∀ q ∈ u64List3ToList boP.openedValues,
          u64ListListLen q = natListLen (heightsPrep a.logDegrees a.logBlowup a.prepIndices)) := by
  unfold PcsArgs.AcceptsG pcsFriVerifyG at hok
  dsimp only at hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  generalize hcolEq : sampleExtNG G _ _ = colRes at hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  generalize hopenEq : sampleExtNG G colRes.state _ = openRes at hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  generalize hbetaEq : pcsBetasG G openRes.state.input a.opening.commitPhaseCommits
    a.opening.commitPowWitnesses a.commitPowBits = betaRes at hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  generalize hqpwEq : pcsCheckWitnessG G _ a.opening.queryPowWitness a.queryPowBits = qpwRes at hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  set logGmax := sumNatList (extractStepArities a.opening.commitPhaseOpenings) +
    (a.logBlowup + a.logFinalPolyLen)
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  set indices := sampleQueryIndicesG G qpwRes.state a.numQueries logGmax
  cases hio : a.opening.inputOpenings with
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
  refine ⟨boS1, boS2, boQ, io3, rfl, ?_⟩
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  cases hpo : a.prepOpt with
  | noPreprocessed =>
    rw [hpo] at hok
    cases io3 with
    | cons _ _ => simp at hok
    | nil =>
      dsimp only at hok
      generalize hql : queryLoop indices _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = qLoop
        at hok
      by_cases hq0 : qLoop.ok = 0
      · simp [hq0] at hok
      subst hql
      obtain ⟨h1, h2, h3, -⟩ := queryLoop_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hq0
      exact ⟨h1, h2, h3, fun _ => rfl, fun r hr => by cases hr⟩
  | somePreprocessed round =>
    rw [hpo] at hok
    cases io3 with
    | nil => simp at hok
    | cons boP io4 =>
    cases io4 with
    | cons _ _ => simp at hok
    | nil =>
      dsimp only at hok
      obtain ⟨-, hok⟩ := ite_nat_eq_one hok
      generalize hql : queryLoop indices _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = qLoop
        at hok
      by_cases hq0 : qLoop.ok = 0
      · simp [hq0] at hok
      subst hql
      obtain ⟨h1, h2, h3, h4⟩ := queryLoop_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hq0
      refine ⟨h1, h2, h3, fun h => (by cases h), fun r hr => ?_⟩
      cases hr
      exact ⟨boP, rfl, h4 round rfl⟩

/-- Oracle-parameterized `WireBridge.proofLayoutOk_of_accepts`. -/
theorem proofLayoutOk_of_acceptsG (G : ByteOracleFn) {pa : PcsArgs} (hacc : PcsArgs.AcceptsG G pa)
    {proof : PcsProof} (hF : FriRel pa.opening proof) {claims : PcsClaims} {ζ z0 : GoldilocksExt3}
    (hA : (claimShape claims).map List.length =
      natListLen pa.logDegrees :: natListLen pa.logDegrees :: natListLen pa.logDegrees ::
        (claims.toList.drop 3).map (·.matrices.size))
    (hFix : FixedClaimsRel pa.logDegrees pa.prepIndices ζ z0 (claims.toList.drop 3) pa.prepOpt) :
    proofLayoutOk (claimShape claims) proof = true := by
  obtain ⟨boS1, boS2, boQ, io3, hio, h1, h2, h3, hn, hs⟩ := acceptsG_rowCounts G hacc
  have hL := hF.2.2.1
  rw [hio] at hL
  have hlen := hL.length_eq
  have hshl : (claimShape claims).length = ((claimShape claims).map List.length).length :=
    (List.length_map _).symm
  cases hpo : pa.prepOpt with
  | noPreprocessed =>
    have hio3 := hn hpo
    subst hio3
    rw [hpo] at hFix
    have hd : claims.toList.drop 3 = [] := hFix
    rw [hd] at hA
    refine proofLayoutOk_of_counts ?_ ?_
    · rw [hshl, hA, ← Array.length_toList, ← hlen]
      rfl
    · rw [hA]
      refine rows_of_lrel hL ?_
      intro b m c hm hc
      match b with
      | 0 =>
        simp only [batchOpeningListToList, List.getElem?_cons_zero, Option.some.injEq] at hm hc
        subst hm hc; exact h1
      | 1 =>
        simp only [batchOpeningListToList, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hm hc
        subst hm hc; exact h2
      | 2 =>
        simp only [batchOpeningListToList, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hm hc
        subst hm hc; exact h3
      | _ + 3 => simp at hc
  | somePreprocessed r =>
    obtain ⟨boP, hio3, h4⟩ := hs r hpo
    subst hio3
    rw [hpo] at hFix
    obtain ⟨c4, fl, hd, hmat, hlds, -⟩ := hFix
    have hc4 : c4.matrices.size =
        natListLen (heightsPrep pa.logDegrees pa.logBlowup pa.prepIndices) := by
      rw [natListLen_heightsPrep, ← natListLen_toList, hlds, List.length_map, ← Array.length_toList,
        hmat, List.length_map]
    rw [hd] at hA
    simp only [List.map_cons, List.map_nil] at hA
    rw [hc4] at hA
    refine proofLayoutOk_of_counts ?_ ?_
    · rw [hshl, hA, ← Array.length_toList, ← hlen]
      rfl
    · rw [hA]
      refine rows_of_lrel hL ?_
      intro b m c hm hc
      match b with
      | 0 =>
        simp only [batchOpeningListToList, List.getElem?_cons_zero, Option.some.injEq] at hm hc
        subst hm hc; exact h1
      | 1 =>
        simp only [batchOpeningListToList, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hm hc
        subst hm hc; exact h2
      | 2 =>
        simp only [batchOpeningListToList, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hm hc
        subst hm hc; exact h3
      | 3 =>
        simp only [batchOpeningListToList, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hm hc
        subst hm hc; exact h4
      | _ + 4 => simp at hc

/-- Oracle-parameterized `WireBridge.proofLayoutOk_of_shard`. -/
theorem proofLayoutOk_of_shardG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hchk : k.check = true)
    (hs : k.toPinnedSystem = some sys) (hrank : OptIdxRanked 0 m.prepIndices)
    (hfixed : sys.FixedOk) (hp1 : m.params.pinning = 1)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pinsM : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pinsM).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P)
    {pins : Array (Array GoldilocksExt3)} (hpr : ExtListListRel pinsM pins)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hshape : Stark.shapeOkWith qlog sys P = true)
    (hpins : Stark.shardPinsOk sys P.active pins = true)
    (hfa : FixedActive sys P.active) (ζ z0 : GoldilocksExt3) :
    proofLayoutOk (claimShape (openingClaimsPinned sys P ζ z0 pins)) P.openingProof = true := by
  have hsa := verifyShardWithFloorG_core G hok
  have hacc : PcsArgs.AcceptsG G (shardPcsArgsG G m p input shard z0m pinsM) := hsa.pcs_ok
  obtain ⟨hsc, hsp, -⟩ := verifyShardG_select G hok
  have hpo : (pinnedOpenings 1 z0m p.logDegrees m.params.logBlowup
      (selectActiveCircuits m.circuits p.active).circuits
      (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
      p.preprocessedOpened).ok = 1 := by
    have h := hsa.pinned_openings_ok
    rwa [hp1] at h
  have hFix := fixedClaimsRel_of_pinnedWith hrel hchk hs hrank hP hshape hfa hsc hsp
    hsa.prep_presence_match hpr hpins hpo ζ z0
  have hLD : natListLen p.logDegrees = P.logDegrees.size := by
    rw [← natListLen_toList, lrel_eq hP.2.2.2.2.2.1, Array.length_toList]
  refine proofLayoutOk_of_acceptsG G hacc hP.2.2.2.2.2.2.1 (ζ := ζ) (z0 := z0) ?_ ?_
  · show _ = natListLen p.logDegrees :: natListLen p.logDegrees :: natListLen p.logDegrees :: _
    rw [hLD]
    exact lengths_openingClaimsPinned hshape hfixed ζ z0 hpins
  · show FixedClaimsRel p.logDegrees (selectActivePrep m.prepIndices p.active).prepIndices ζ z0 _
      (pinnedOpenings m.params.pinning z0m p.logDegrees m.params.logBlowup
        (selectActiveCircuits m.circuits p.active).circuits
        (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
        p.preprocessedOpened).prepOpt
    rw [hp1]
    exact hFix

/-- Oracle-parameterized `proofLayoutOk` of every shard of an accepted root run at arbitrary
evaluation points `ζ` and `z0`. -/
theorem proofLayoutOk_of_root_atG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S) {i : Nat} {p : StarkWire.ShardProof} {P : Wire.ShardProof}
    (hp : (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? =
      some p)
    (hP' : a.batch.proofs[i]? = some P) {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog S P = true) (ζ z0 : GoldilocksExt3) :
    proofLayoutOk (claimShape (openingClaimsPinned S P ζ z0 (a.pinned.getD i #[])))
      P.openingProof = true := by
  obtain ⟨hpin, -, S₀, hS₀, -, -, hadm, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain rfl : S = S₀ := Option.some.inj (hS.symm.trans hS₀)
  have hfixed : S.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloorG_decoders G hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloorG_canonical G hacc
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
  exact proofLayoutOk_of_shardG G hrel (decodeKey_check hk) hS hrank hfixed hp1 hok hPrel
    (pins_rel hrelB.2 i) hsh hpins hfa ζ z0

/-- Oracle-parameterized `WireBridge.proofLayoutOk_of_root`. -/
theorem proofLayoutOk_of_rootG (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S) {i : Nat} {p : StarkWire.ShardProof} {P : Wire.ShardProof}
    (hp : (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? =
      some p)
    (hP' : a.batch.proofs[i]? = some P) {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog S P = true) :
    proofLayoutOk (claimShape (shardClaimsG G k S a i P)) P.openingProof = true :=
  proofLayoutOk_of_root_atG G hacc hk hkey ha hS hp hP' hsh _ _

/-! ## Section 12: `WireBridge.PcsQueryLoop` -/

/-- Oracle-parameterized `WireBridge.PcsArgs.colWeights`. -/
abbrev PcsArgs.colWeightsG (G : ByteOracleFn) (a : PcsArgs) : ExtGlList :=
  CompressWrapPure.tensorWeights (PcsArgs.colResG G a).vals a.maxW

/-- Oracle-parameterized `WireBridge.PcsArgs.openWeights`. -/
abbrev PcsArgs.openWeightsG (G : ByteOracleFn) (a : PcsArgs) : ExtGlList :=
  CompressWrapPure.tensorWeights (PcsArgs.openResG G a).vals a.maxOpen

/-- Oracle-parameterized `WireBridge.PcsArgs.initBuckets`. -/
abbrev PcsArgs.initBucketsG (G : ByteOracleFn) (a : PcsArgs) : BucketList :=
  buildInitBuckets a.heights (PcsArgs.openWeightsG G a)

/-- Oracle-parameterized `WireBridge.PcsArgs.queryLoopOn`. -/
abbrev PcsArgs.queryLoopOnG (G : ByteOracleFn) (a : PcsArgs) (s1 s2 q p : U64List3) :
    QueryLoopOut :=
  queryLoop (PcsArgs.indicesG G a) s1 s2 q p (extractStepSibs a.opening.commitPhaseOpenings)
    (extractStepArities a.opening.commitPhaseOpenings) (PcsArgs.initBucketsG G a) a.heightInfos
    (PcsArgs.colWeightsG G a) a.stage1 a.stage2 a.qOpened a.prepOpt a.prepIndices a.logDegrees
    a.zeta a.logBlowup a.logGmax (a.logBlowup + a.logFinalPolyLen) a.maxLogArity
    (PcsArgs.betaResG G a).vals a.opening.finalPoly a.pinning a.z0

/-- Oracle-parameterized `WireBridge.accepts_queryLoop`. -/
theorem acceptsG_queryLoop (G : ByteOracleFn) {a : PcsArgs} (hok : PcsArgs.AcceptsG G a) :
    ∃ (boS1 boS2 boQ : BatchMultiOpening) (io3 : BatchMultiOpeningList) (p : U64List3),
      a.opening.inputOpenings = .cons boS1 (.cons boS2 (.cons boQ io3)) ∧
      PrepRows a.prepOpt io3 p ∧
      (PcsArgs.queryLoopOnG G a boS1.openedValues boS2.openedValues boQ.openedValues p).ok ≠ 0 := by
  unfold PcsArgs.AcceptsG pcsFriVerifyG at hok
  dsimp only at hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  generalize hcolEq : sampleExtNG G _ _ = colRes at hok
  have hcolA : PcsArgs.colResG G a = colRes := hcolEq
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  generalize hopenEq : sampleExtNG G colRes.state _ = openRes at hok
  have hopenA : PcsArgs.openResG G a = openRes := by rw [← hopenEq, ← hcolA]; rfl
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  generalize hbetaEq : pcsBetasG G openRes.state.input a.opening.commitPhaseCommits
    a.opening.commitPowWitnesses a.commitPowBits = betaRes at hok
  have hbetaA : PcsArgs.betaResG G a = betaRes := by rw [← hbetaEq, ← hopenA]
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  generalize hqpwEq : pcsCheckWitnessG G _ a.opening.queryPowWitness a.queryPowBits = qpwRes at hok
  have hqpwA : PcsArgs.qpwResG G a = qpwRes := by rw [← hqpwEq, ← hbetaA]
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  have hidxA : PcsArgs.indicesG G a = sampleQueryIndicesG G qpwRes.state a.numQueries a.logGmax := by
    rw [← hqpwA]
  rw [show sumNatList (extractStepArities a.opening.commitPhaseOpenings) +
    (a.logBlowup + a.logFinalPolyLen) = a.logGmax from rfl] at hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  cases hio : a.opening.inputOpenings with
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
  refine ⟨boS1, boS2, boQ, io3, ?_⟩
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  cases hpo : a.prepOpt with
  | noPreprocessed =>
    rw [hpo] at hok
    cases io3 with
    | cons _ _ => simp at hok
    | nil =>
      dsimp only at hok
      refine ⟨.nil, rfl, ⟨rfl, rfl⟩, ?_⟩
      unfold PcsArgs.queryLoopOnG PcsArgs.initBucketsG WireBridge.PcsArgs.heightInfos
        PcsArgs.colWeightsG PcsArgs.openWeightsG WireBridge.PcsArgs.heights
        WireBridge.PcsArgs.maxW WireBridge.PcsArgs.maxOpen
      rw [hidxA, hcolA, hopenA, hbetaA, hpo]
      intro hz
      simp [hz] at hok
  | somePreprocessed round =>
    rw [hpo] at hok
    cases io3 with
    | nil => simp at hok
    | cons boP io4 =>
    cases io4 with
    | cons _ _ => simp at hok
    | nil =>
      dsimp only at hok
      obtain ⟨-, hok⟩ := ite_nat_eq_one hok
      refine ⟨boP.openedValues, rfl, ⟨boP, rfl, rfl⟩, ?_⟩
      unfold PcsArgs.queryLoopOnG PcsArgs.initBucketsG WireBridge.PcsArgs.heightInfos
        PcsArgs.colWeightsG PcsArgs.openWeightsG WireBridge.PcsArgs.heights
        WireBridge.PcsArgs.maxW WireBridge.PcsArgs.maxOpen
      rw [hidxA, hcolA, hopenA, hbetaA, hpo]
      intro hz
      simp [hz] at hok

/-! ## Section 13: `WireBridge.ShapeChecks` -/

/-- Oracle-parameterized `WireBridge.bitListListLen_sampleQueryIndices`. -/
theorem bitListListLen_sampleQueryIndicesG (G : ByteOracleFn) (logGmax : Nat) :
    ∀ (st : CompressWrapPure.ChallengerState) (n : Nat),
      bitListListLen (sampleQueryIndicesG G st n logGmax) = n
  | _, 0 => rfl
  | st, n + 1 => by
    simp only [sampleQueryIndicesG, bitListListLen]
    rw [bitListListLen_sampleQueryIndicesG G logGmax _ n]
    omega

/-- Oracle-parameterized `WireBridge.pcsFriVerify_queries`. -/
theorem pcsFriVerifyG_queries (G : ByteOracleFn) {postZetaInput : ByteList}
    {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt} {opening : StarkWire.FriProof}
    {s1c s2c qc prepCommit : DigestBytesList} {prepIndices : OptIdxList}
    {logDegrees : NatList} {zeta : ExtGl}
    {logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat}
    {pinning : Nat} {z0 : ExtGl}
    (hok : pcsFriVerifyG G postZetaInput stage1 stage2 qOpened prepOpt opening
      s1c s2c qc prepCommit prepIndices logDegrees zeta
      logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits pinning z0 = 1) :
    ∃ (indices : BitListList) (betas : ExtGlList),
      bitListListLen indices = numQueries ∧
      ∀ bits ∈ bitListListToList indices,
        ∃ (qSibs : ExtGlListList) (b0 : RollBucket) (roRest : RollBucketList),
          ZeroAt logBlowup (.cons b0 roRest) ∧
          b0.height = sumNatList (extractStepArities opening.commitPhaseOpenings) +
            (logBlowup + logFinalPolyLen) ∧
          (verifyQueryMulti b0.ro betas qSibs (extractStepArities opening.commitPhaseOpenings) bits
            (sumNatList (extractStepArities opening.commitPhaseOpenings) +
              (logBlowup + logFinalPolyLen))
            roRest (logBlowup + logFinalPolyLen) maxLogArity).ok ≠ 0 := by
  unfold pcsFriVerifyG at hok
  dsimp only at hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  generalize hcolEq : sampleExtNG G _ _ = colRes at hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  generalize hopenEq : sampleExtNG G colRes.state _ = openRes at hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  generalize hbetaEq : pcsBetasG G openRes.state.input opening.commitPhaseCommits
    opening.commitPowWitnesses commitPowBits = betaRes at hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  generalize hqpwEq : pcsCheckWitnessG G _ opening.queryPowWitness queryPowBits = qpwRes at hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  set logGmax := sumNatList (extractStepArities opening.commitPhaseOpenings) +
    (logBlowup + logFinalPolyLen)
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  set indices := sampleQueryIndicesG G qpwRes.state numQueries logGmax
  refine ⟨indices, betaRes.vals, bitListListLen_sampleQueryIndicesG G _ _ _, ?_⟩
  have fromLoop : ∀ (s1rows s2rows qrows prows : U64List3) (stepSibs : OpenedRound)
      (initBuckets : BucketList) (heightInfos : HeightInfoList) (colWs : ExtGlList)
      (stage1' stage2' qOpened' : OpenedRound) (prepOpt' : PreprocessedOpt)
      (prepIndices' : OptIdxList) (logDegrees' : NatList) (zeta' : ExtGl) (finalPoly : ExtGlList)
      (pinning' : Nat) (z0' : ExtGl),
      (queryLoop indices s1rows s2rows qrows prows stepSibs
        (extractStepArities opening.commitPhaseOpenings) initBuckets heightInfos colWs
        stage1' stage2' qOpened' prepOpt' prepIndices' logDegrees' zeta' logBlowup logGmax
        (logBlowup + logFinalPolyLen) maxLogArity betaRes.vals finalPoly pinning' z0').ok ≠ 0 →
      ∀ bits ∈ bitListListToList indices,
        ∃ (qSibs : ExtGlListList) (b0 : RollBucket) (roRest : RollBucketList),
          ZeroAt logBlowup (.cons b0 roRest) ∧ b0.height = logGmax ∧
          (verifyQueryMulti b0.ro betaRes.vals qSibs (extractStepArities opening.commitPhaseOpenings)
            bits logGmax roRest (logBlowup + logFinalPolyLen) maxLogArity).ok ≠ 0 := by
    intro s1rows s2rows qrows prows stepSibs initBuckets heightInfos colWs stage1' stage2'
      qOpened' prepOpt' prepIndices' logDegrees' zeta' finalPoly pinning' z0' hq bits hb
    obtain ⟨rS1, rS2, rQ, rP, qSibs, hv⟩ :=
      queryLoop_queries _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq bits hb
    obtain ⟨b0, roRest, hz, hh, hvq⟩ := verifyOneQuery_roll hv
    exact ⟨qSibs, b0, roRest, hz, hh, hvq⟩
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
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  obtain ⟨-, hok⟩ := ite_nat_eq_one hok
  cases hpo : prepOpt with
  | noPreprocessed =>
    subst hpo
    cases io3 with
    | cons _ _ => simp at hok
    | nil =>
      dsimp only at hok
      generalize hql : queryLoop indices _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = qLoop
        at hok
      by_cases hq0 : qLoop.ok = 0
      · simp [hq0] at hok
      subst hql
      exact fromLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq0
  | somePreprocessed round =>
    subst hpo
    cases io3 with
    | nil => simp at hok
    | cons boP io4 =>
    cases io4 with
    | cons _ _ => simp at hok
    | nil =>
      dsimp only at hok
      obtain ⟨-, hok⟩ := ite_nat_eq_one hok
      generalize hql : queryLoop indices _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = qLoop
        at hok
      by_cases hq0 : qLoop.ok = 0
      · simp [hq0] at hok
      subst hql
      exact fromLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq0

/-- Oracle-parameterized `WireBridge.pcsFriVerify_shape`. -/
theorem pcsFriVerifyG_shape (G : ByteOracleFn) {postZetaInput : ByteList}
    {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt} {opening : StarkWire.FriProof}
    {s1c s2c qc prepCommit : DigestBytesList} {prepIndices : OptIdxList}
    {logDegrees : NatList} {zeta : ExtGl}
    {logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat}
    {pinning : Nat} {z0 : ExtGl} {wS1 wS2 wQ wP : NatList}
    (hok : pcsFriVerifyG G postZetaInput stage1 stage2 qOpened prepOpt opening
      s1c s2c qc prepCommit prepIndices logDegrees zeta
      logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits pinning z0 = 1)
    (hshape : mirrorShapeOk wS1 wS2 wQ wP logDegrees logBlowup logFinalPolyLen maxLogArity
      opening = true) :
    (LRel OpeningWidths (batchOpeningListToList opening.inputOpenings) [wS1, wS2, wQ] ∨
      LRel OpeningWidths (batchOpeningListToList opening.inputOpenings) [wS1, wS2, wQ, wP]) ∧
    (natListToList (heightsAll logDegrees logBlowup)).foldr max 0 =
      proofNumRounds opening + logBlowup ∧
    natListToList (extractStepArities opening.commitPhaseOpenings) =
      List.replicate (proofNumRounds opening) 1 ∧
    maxLogArity = 1 ∧
    (logFinalPolyLen = 0 ∧ ∃ c, opening.finalPoly = .cons c .nil) ∧
    ∃ (indices : BitListList) (betas : ExtGlList),
      bitListListLen indices = numQueries ∧
      ∀ bits ∈ bitListListToList indices,
        ∃ (qSibs : ExtGlListList) (b0 : RollBucket) (roRest : RollBucketList),
          ZeroAt logBlowup (.cons b0 roRest) ∧
          b0.height = proofNumRounds opening + logBlowup ∧
          (verifyQueryMulti b0.ro betas qSibs (extractStepArities opening.commitPhaseOpenings) bits
            (proofNumRounds opening + logBlowup) roRest logBlowup maxLogArity).ok ≠ 0 := by
  obtain ⟨hw, hd, hf, hs⟩ := (mirrorShapeOk_spec _ _ _ _ _ _ _ _ _).mp hshape
  have hf' := (finalPolyConstOk_spec _ _).mp hf
  have hgm := logGmax_of_shape (logBlowup := logBlowup) hs hf
  obtain ⟨indices, betas, hlen, hq⟩ := pcsFriVerifyG_queries G hok
  refine ⟨(inputWidthsOk_spec _ _ _ _ _).mp hw, ?_, arities_of_foldScheduleOk hs,
    ((foldScheduleOk_spec _ _).mp hs).1, hf', indices, betas, hlen, fun bits hb => ?_⟩
  · unfold treeDepthOk depthOk at hd
    exact beq_iff_eq.mp hd
  · obtain ⟨qSibs, b0, roRest, hz, hh, hv⟩ := hq bits hb
    rw [hgm, hf'.1, Nat.add_zero] at hv
    rw [hgm] at hh
    exact ⟨qSibs, b0, roRest, hz, hh, hv⟩

/-! ## Section 14: Axiom-Fence Sanity Checks -/

/-- info: 'WireBridgeG.Struct.verifyRootBytesWithFloorG_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyRootBytesWithFloorG_canonical

/-- info: 'WireBridgeG.Struct.verifyRootBytesWithFloorG_pinned_decode_rowBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyRootBytesWithFloorG_pinned_decode_rowBudget

/-- info: 'WireBridgeG.Struct.verifyRootBytesWithFloorG_pinned_policy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyRootBytesWithFloorG_pinned_policy

/-- info: 'WireBridgeG.Struct.prepAligned_of_rootG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prepAligned_of_rootG

/-- info: 'WireBridgeG.Struct.pcsLayoutOk_shardClaimsG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcsLayoutOk_shardClaimsG

/-- info: 'WireBridgeG.Struct.proofLayoutOk_of_rootG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms proofLayoutOk_of_rootG

/-- info: 'WireBridgeG.Struct.acceptsG_queryLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms acceptsG_queryLoop

/-- info: 'WireBridgeG.Struct.pcsFriVerifyG_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcsFriVerifyG_shape

end WireBridgeG.Struct
