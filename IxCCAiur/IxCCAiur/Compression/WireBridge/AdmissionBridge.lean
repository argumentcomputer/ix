import IxCCAiur.Compression.CompressWrapSpec
import IxCCAiur.Compression.WireBridge.ComposePolicy
import IxCCAiur.Compression.WireBridge.AcceptBatch
import IxCCAiur.Compression.WireBridge.PcsBridge

/-! # Stage 1 `AdmissionSpec` Refinement Bridge (`WireBridge.AdmissionBridge`)

Connects the in-circuit / pure-mirror validators (`StarkWire.readSystem`, `CompressWrapPure`,
`CompressWrapSpec.BatchAccepted`, `CompressWrapCoreSpec.PcsFriAccepted`, and `RowBudgetSpec`)
directly to Stage 1's canonical single-source admission predicates
`Ix.Cert.MultiStark.AdmissionSpec.KeyAdmitted` and
`Ix.Cert.MultiStark.AdmissionSpec.PreambleAdmitted`:

* **Vectors A / D / E (`SystemDeserialize`)**: `readSystem_deserialize_checks` and
  `readSystemStrict_deserialize_checks` extract stage-1 pinning, blowup bounds (`1 ≤ logBlowup ≤ 4`),
  preprocessed trailer consistency, quotient-degree bounds (`assertCircuitsQdOk`), per-circuit
  `mainWidth > 0`, `1 ≤ lookupGroupSize ≤ 8`, `(prepWidth == 0) = (prepHeight == 0)`, and
  `validateSysCircuit = 1` (plus `circuitsPlainBoundsOk` for `readSystemStrict`).
* **Vector B (`pcsFriVerify` `kCol + kOpen ≤ 32`)**: `shardsTensorChallengesLe32_of_accepted`
  projects `PcsFriAccepted.tensor_challenges_le_32` onto every shard of an accepted batch.
* **Vector C (`rowBudgetOkWithFloor` `headersClaimsStats` / `effLen`)**: `rowBudgetOk_vectorC`
  extracts the exact `headersClaimsStats`/`effLen` inequalities from `rowBudgetOkWithFloor` and
  connects them via `RowBudgetSpec.rowBudgetOk_implies_circuitBudgetOk` and
  `WireBridge.rowBudgetOk_bridge` to CertiFRI's `Admissible.rowBudgetOk`.
* **Key & Preamble Admission (`KeyAdmitted` & `PreambleAdmitted`)**:
  `verifyRootBytesWithFloor_refines_keyAdmitted` and
  `verifyRootBytesWithFloor_refines_preambleAdmitted` prove that mirror root acceptance on a
  `decodeKey`/`Pinned.keyOk` key (with `keyHasUnsegmentedRom = false` and `keyRowWeightsMirrorOk`)
  refines Stage 1's `AdmissionSpec.KeyAdmitted` (including `systemHasForbiddenMemseg = false` and
  all four CertiFRI admissibility obligations alongside `BatchAccepted.no_forbidden_memseg`) and
  `AdmissionSpec.PreambleAdmitted` (both without and with the QROM preprocessed height cap
  `some (32 - k.params.logBlowup)`), feeding directly into Stage 1's anti-wraparound theorem
  `AdmissionSpec.batch_send_sum_no_wrap`. -/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark (MAX_BATCH_ROWS checkClosurePairs)

/-! ## Section 1: `SystemDeserialize` Vector A / D / E Checks -/

/-- Structural and degree-validation checks enforced by `StarkWire.readSysCircuit` on every
circuit decoded by `SystemDeserialize` (Vectors A, D, E). -/
structure SysCircuitDeserializeChecks (c : SysCircuit) : Prop where
  mainWidth_pos : 0 < c.mainWidth
  lookupGroupSize_bounds : 1 ≤ c.lookupGroupSize ∧ c.lookupGroupSize ≤ 8
  prepZeroMatch : (c.prepWidth == 0) = (c.prepHeight == 0)
  validated : validateSysCircuit c.nodes c.nodeCount c.zeros c.lookups c.lookupGroupSize c.maxDegree = 1

/-- Key-level checks enforced by `StarkWire.readSystem` (`SystemDeserialize::read_system`,
Vectors A, D, E). -/
structure SysKeyDeserializeChecks (sys : SysKey) : Prop where
  pinning_eq_one : sys.params.pinning = 1
  logBlowup_bounds : 1 ≤ sys.params.logBlowup ∧ sys.params.logBlowup ≤ 4
  trailer_ok : trailerOk sys.prepCommit sys.circuits sys.prepIndices = 1
  circuits_qd_ok : assertCircuitsQdOk sys.circuits (pow2Lb sys.params.logBlowup) = 1
  circuits_qd_le : ∀ c ∈ sysCircuitListToList sys.circuits,
    sysQuotientDegreeOf c.maxDegree ≤ pow2Lb sys.params.logBlowup
  circuits_valid : ∀ c ∈ sysCircuitListToList sys.circuits, SysCircuitDeserializeChecks c

theorem validateSysCircuit_zero_or_one (nodes : SysNodeList) (ncount : Nat)
    (zeros : NatList) (lks : SysLookupList) (k md : Nat) :
    validateSysCircuit nodes ncount zeros lks k md = 0 ∨
      validateSysCircuit nodes ncount zeros lks k md = 1 := by
  unfold validateSysCircuit
  dsimp only
  repeat' split
  all_goals first | exact Or.inl rfl | exact Or.inr rfl

theorem trailerShapeOk_zero_or_one : ∀ (cs : SysCircuitList) (idxs : OptIdxList),
    trailerShapeOk cs idxs = 0 ∨ trailerShapeOk cs idxs = 1
  | .nil, .nil => Or.inr rfl
  | .nil, .cons _ _ => Or.inl rfl
  | .cons _ _, .nil => Or.inl rfl
  | .cons c rest, .cons .noIdx irest => by
    simp only [trailerShapeOk]
    split
    · exact trailerShapeOk_zero_or_one rest irest
    · exact Or.inl rfl
  | .cons c rest, .cons (.someIdx _) irest => by
    simp only [trailerShapeOk]
    split
    · exact Or.inl rfl
    · exact trailerShapeOk_zero_or_one rest irest

theorem trailerOk_zero_or_one (commit : OptCommit) (cs : SysCircuitList) (idxs : OptIdxList) :
    trailerOk commit cs idxs = 0 ∨ trailerOk commit cs idxs = 1 := by
  cases commit with
  | noCommit => exact trailerShapeOk_zero_or_one cs idxs
  | someCommit _ =>
    simp only [trailerOk]
    split
    · exact Or.inl rfl
    · exact trailerShapeOk_zero_or_one cs idxs

theorem assertCircuitsQdOk_zero_or_one : ∀ (cs : SysCircuitList) (maxQd : Nat),
    assertCircuitsQdOk cs maxQd = 0 ∨ assertCircuitsQdOk cs maxQd = 1
  | .nil, _ => Or.inr rfl
  | .cons c rest, maxQd => by
    simp only [assertCircuitsQdOk]
    split
    · exact assertCircuitsQdOk_zero_or_one rest maxQd
    · exact Or.inl rfl

theorem assertCircuitsQdOk_forall : ∀ {cs : SysCircuitList} {maxQd : Nat},
    assertCircuitsQdOk cs maxQd = 1 →
    ∀ c ∈ sysCircuitListToList cs, sysQuotientDegreeOf c.maxDegree ≤ maxQd
  | .nil, _, _, _, hc => by cases hc
  | .cons c rest, maxQd, h, x, hx => by
    simp only [assertCircuitsQdOk] at h
    split at h
    · rename_i hle
      simp only [sysCircuitListToList, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hle
      · exact assertCircuitsQdOk_forall h x hx
    · cases h

/-- Acceptance by `StarkWire.readSysCircuit` enforces all per-circuit Vector A / D / E checks. -/
theorem readSysCircuit_deserialize_checks {s : ByteList} (h : (readSysCircuit s).ok = 1) :
    SysCircuitDeserializeChecks (readSysCircuit s).val := by
  unfold readSysCircuit at h ⊢
  dsimp only at h ⊢
  generalize hrmw : readU16Limb s = rmw at h ⊢
  generalize hrpw : readU16Limb rmw.rest = rpw at h ⊢
  generalize hrph : readU32Limb rpw.rest = rph at h ⊢
  generalize hrmd : readU16Limb rph.rest = rmd at h ⊢
  generalize hrk : readU8 rmd.rest = rk at h ⊢
  generalize hrnc : readU16LE rk.rest = rnc at h ⊢
  generalize hrlp : readU16LE rnc.rest = rlp at h ⊢
  split at h
  · simp at h
  rename_i hhdr
  simp only [hhdr, Bool.false_eq_true, ↓reduceIte] at h ⊢
  generalize hrnodes : readSysNodesN rlp.rest rnc.val 0 = rnodes at h ⊢
  generalize hrzc : readU16LE rnodes.rest = rzc at h ⊢
  generalize hrzeros : readNodeIdsN rzc.rest rzc.val = rzeros at h ⊢
  generalize hrlc : readU16LE rzeros.rest = rlc at h ⊢
  generalize hrlks : readSysLookupsN rlc.rest rlc.val = rlks at h ⊢
  split at h
  · simp at h
  rename_i hbody
  simp only [hbody, Bool.false_eq_true, ↓reduceIte] at h ⊢
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, not_or] at hhdr hbody
  have hmw : rmw.val ≠ 0 := hhdr.1.1.1.1.1.2
  have hk0 : rk.val ≠ 0 := hhdr.1.1.1.1.2
  have hk9 : ¬ rk.val ≥ 9 := hhdr.1.1.1.2
  have hprep : (rpw.val == 0) = (rph.val == 0) := by
    have hp := hhdr.1.2
    cases h1 : (rpw.val == 0) <;> cases h2 : (rph.val == 0) <;> simp_all
  have hval1 : validateSysCircuit rnodes.val rnc.val rzeros.val rlks.val rk.val rmd.val = 1 :=
    (validateSysCircuit_zero_or_one _ _ _ _ _ _).resolve_left hbody.2
  exact ⟨by dsimp only; omega, ⟨by dsimp only; omega, by dsimp only; omega⟩, hprep, hval1⟩

theorem readSysCircuit_ok_zero_or_one (s : ByteList) :
    (readSysCircuit s).ok = 0 ∨ (readSysCircuit s).ok = 1 := by
  unfold readSysCircuit
  dsimp only
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem readSysCircuitsN_deserialize_checks : ∀ (n : Nat) (s : ByteList),
    (readSysCircuitsN s n).ok = 1 →
    ∀ c ∈ sysCircuitListToList (readSysCircuitsN s n).val, SysCircuitDeserializeChecks c
  | 0, _, _, _, hc => by cases hc
  | n + 1, s, h, c, hc => by
    unfold readSysCircuitsN at h hc
    dsimp only at h hc
    split at h
    · simp at h
    rename_i hrc
    simp only [hrc, Bool.false_eq_true, ↓reduceIte] at hc
    have hrc1 : (readSysCircuit s).ok = 1 :=
      (readSysCircuit_ok_zero_or_one s).resolve_left (by simpa [beq_iff_eq] using hrc)
    simp only [sysCircuitListToList, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact readSysCircuit_deserialize_checks hrc1
    · exact readSysCircuitsN_deserialize_checks n (readSysCircuit s).rest h c hc

theorem readSysCircuitsN_ok_zero_or_one : ∀ (n : Nat) (s : ByteList),
    (readSysCircuitsN s n).ok = 0 ∨ (readSysCircuitsN s n).ok = 1
  | 0, _ => Or.inr rfl
  | n + 1, s => by
    unfold readSysCircuitsN
    dsimp only
    split
    · exact Or.inl rfl
    · exact readSysCircuitsN_ok_zero_or_one n (readSysCircuit s).rest

/-- **Vector A / D / E `SystemDeserialize` soundness**: any key accepted by `StarkWire.readSystem`
satisfies stage-1 pinning, `1 ≤ logBlowup ≤ 4`, `trailerOk = 1`, `assertCircuitsQdOk = 1`
(every circuit's quotient degree `≤ 2^logBlowup`), and `SysCircuitDeserializeChecks` on every
circuit. -/
theorem readSystem_deserialize_checks {s : ByteList} (h : (readSystem s).ok = 1) :
    SysKeyDeserializeChecks (readSystem s).val := by
  unfold readSystem at h ⊢
  dsimp only at h ⊢
  generalize hrProto : readU16LE s = rProto at h ⊢
  generalize hrExt : readU16LE rProto.rest = rExt at h ⊢
  generalize hrBatch : readU16LE rExt.rest = rBatch at h ⊢
  generalize hrVk : readDigest rBatch.rest = rVk at h ⊢
  generalize hrParams : readSysParams rVk.rest = rParams at h ⊢
  generalize hrn : readU16Limb rParams.rest = rn at h ⊢
  by_cases hhdr : (rProto.ok * rExt.ok * rBatch.ok * rVk.ok * rParams.ok * rn.ok == 0 ||
      rProto.val != 7 || rExt.val != 3 || rBatch.val != 1 || rParams.val.pinning != 1) = true
  · rw [ite_eq_left hhdr] at h; cases h
  rw [ite_eq_right hhdr] at h ⊢
  set rCircs := readSysCircuitsN rn.rest rn.val
  set rCommit := readOptCommit rCircs.rest
  cases hcv : rCommit.val <;> (
    simp only [hcv] at h ⊢
    set rIdxs := readOptIdxN rCommit.rest _ rn.val 0
    by_cases hprod : (rCircs.ok * rCommit.ok * rIdxs.ok == 0) = true
    · rw [ite_eq_left hprod] at h; cases h
    rw [ite_eq_right hprod] at h ⊢
    cases hrest : rIdxs.rest with
    | cons _ _ => simp [hrest] at h
    | nil =>
      simp only [hrest] at h ⊢
      split at h
      · simp at h
      rename_i htail
      simp only [htail, Bool.false_eq_true, ↓reduceIte] at h ⊢
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, not_not,
        Nat.mul_eq_zero] at hhdr hprod htail
      have hpin : rParams.val.pinning = 1 := hhdr.2
      have hcircs1 : rCircs.ok = 1 :=
        (readSysCircuitsN_ok_zero_or_one rn.val rn.rest).resolve_left hprod.1.1
      have htr1 : trailerOk _ rCircs.val rIdxs.val = 1 :=
        (trailerOk_zero_or_one _ _ _).resolve_left htail.1.1.1.1.1
      have hlb1 : ¬ rParams.val.logBlowup < 1 := htail.1.1.2
      have hlb4 : ¬ rParams.val.logBlowup > 4 := htail.1.2
      have hqd1 : assertCircuitsQdOk rCircs.val (pow2Lb rParams.val.logBlowup) = 1 :=
        (assertCircuitsQdOk_zero_or_one _ _).resolve_left htail.2
      exact
        { pinning_eq_one := hpin
          logBlowup_bounds := ⟨by dsimp only; omega, by dsimp only; omega⟩
          trailer_ok := htr1
          circuits_qd_ok := hqd1
          circuits_qd_le := assertCircuitsQdOk_forall hqd1
          circuits_valid := readSysCircuitsN_deserialize_checks rn.val rn.rest hcircs1 })

/-- Acceptance by `StarkWire.readSystemStrict` enforces all `readSystem` Vector A / D / E checks
plus exact `circuitsPlainBoundsOk` (`Admissible.constraintsPlainOk` + `Var`/`Public` bounds). -/
theorem readSystemStrict_deserialize_checks {s : ByteList} (h : (readSystemStrict s).ok = 1) :
    SysKeyDeserializeChecks (readSystemStrict s).val ∧
      circuitsPlainBoundsOk (readSystemStrict s).val.circuits = true := by
  unfold readSystemStrict at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hc
    simp only [hc, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨readSystem_deserialize_checks hc.1, hc.2⟩
  · simp at h

/-! ## Section 2: Vector B (`pcsFriVerify` `kCol + kOpen ≤ 32`) & Vector C (`rowBudgetOkWithFloor`) -/

/-- **Vector B per-shard tensor-challenge bound (`kCol + kOpen ≤ 32`)**: the mirror's
`pcsFriVerify` bound on column-folding challenges plus opening-batching challenges for a single
shard. -/
def ShardTensorChallengesLe32 (sys : SysKey) (p : StarkWire.ShardProof)
    (z0 : ExtGl) (pins : ExtGlListList) : Prop :=
  let ac := selectActiveCircuits sys.circuits p.active
  let ap := selectActivePrep sys.prepIndices p.active
  let po := pinnedOpenings sys.params.pinning z0 p.logDegrees sys.params.logBlowup
    ac.circuits ap.prepIndices pins p.stage1Opened p.preprocessedOpened
  let distinctHs := collectHeightsDesc p.logDegrees sys.params.logBlowup .nil
  let maxW0 := roundMaxWidth po.stage1 0
  let maxW1 := roundMaxWidth p.stage2Opened maxW0
  let maxW2 := roundMaxWidth p.quotientOpened maxW1
  let maxW := match po.prepOpt with
    | .noPreprocessed => maxW2
    | .somePreprocessed pr => roundMaxWidth pr maxW2
  let maxOpen := maxOpeningsAcrossHeights distinctHs sys.params.logBlowup p.logDegrees
    po.prepOpt ap.prepIndices sys.params.pinning 0
  tensorNumChallenges maxW + tensorNumChallenges maxOpen ≤ 32

/-- **Vector B batch-wide tensor-challenge bound**: every shard in `(headers, proofs)` satisfies
`ShardTensorChallengesLe32` (`kCol + kOpen ≤ 32`). -/
def ShardsTensorChallengesLe32 (sys : SysKey) :
    ShardHeaderList → ShardProofList → OpenedRound → ExtGl → Prop
  | .nil, .nil, _, _ => True
  | .cons _ hrest, .cons p prest, pinned, z0 =>
    ShardTensorChallengesLe32 sys p z0 (nextPins pinned) ∧
    ShardsTensorChallengesLe32 sys hrest prest (restPins pinned) z0
  | _, _, _, _ => False

theorem shardsTensorChallengesLe32_of_accepted {sys : SysKey} :
    ∀ {headers : ShardHeaderList} {proofs : ShardProofList} {pinned : OpenedRound}
      {shard : Nat} {input : ByteList} {lch fch z0 : ExtGl},
      ShardsAllAccepted sys headers proofs pinned shard input lch fch z0 →
      ShardsTensorChallengesLe32 sys headers proofs pinned z0
  | .nil, .nil, _, _, _, _, _, _, _ => trivial
  | .nil, .cons _ _, _, _, _, _, _, _, h => False.elim h
  | .cons _ _, .nil, _, _, _, _, _, _, h => False.elim h
  | .cons _ _, .cons _ _, _, _, _, _, _, _, ⟨hsa, hrest⟩ =>
    ⟨hsa.pcs_accepted.tensor_challenges_le_32, shardsTensorChallengesLe32_of_accepted hrest⟩

/-- **Vector C `rowBudgetOkWithFloor` postcondition**: exact `headersClaimsStats`/`effLen`
accounting enforced in-circuit by `CompressWrapPure.rowBudgetOkWithFloor`. -/
structure MirrorRowBudgetVectorC (sys : SysKey) (headers : ShardHeaderList) : Prop where
  rowsCap_pos : 0 < rowsBudgetOfPreset sys.params.logBlowup sys.params.numQueries
  rows_le_preset : (batchBudgetRows sys.circuits headers).fst ≤
    rowsBudgetOfPreset sys.params.logBlowup sys.params.numQueries
  rows_le_global : (batchBudgetRows sys.circuits headers).fst ≤ Ix.Cert.MultiStark.Pinned.rowsBudget
  effLen_ge_msgMax :
    let stats := headersClaimsStats headers 0 3
    messageLenMax sys.circuits 3 ≤
      (if messageLenMax sys.circuits 3 < stats.snd then stats.snd else messageLenMax sys.circuits 3)
  gamma_budget_effLen :
    let stats := headersClaimsStats headers 0 3
    let claimBound := (if stats.fst < 65536 then 65536 else stats.fst) + 131072
    let effLen := if messageLenMax sys.circuits 3 < stats.snd then stats.snd else messageLenMax sys.circuits 3
    ((batchBudgetRows sys.circuits headers).snd + claimBound) * 2 * effLen ≤
      Ix.Cert.MultiStark.Pinned.roundBudget

private theorem ite_bool_zero_one_eq_one_iff {b : Bool} :
    (if b = true then 0 else 1) = 1 ↔ b = false := by
  cases b <;> decide

/-- Extract exact Vector C `headersClaimsStats` / `effLen` bounds from `rowBudgetOk = 1`. -/
theorem rowBudgetOk_vectorC {sys : SysKey} {headers : ShardHeaderList}
    (hpin : sys.params.pinning = 1) (hok : rowBudgetOk sys headers = 1) :
    MirrorRowBudgetVectorC sys headers := by
  have hcap_le : rowsBudgetOfPreset sys.params.logBlowup sys.params.numQueries ≤ rowsBudgetNat :=
    RowBudgetSpec.rowsBudgetOfPreset_le_rowsBudgetNat _ _
  have hR : rowsBudgetNat = Ix.Cert.MultiStark.Pinned.rowsBudget := by
    rw [RowBudgetSpec.rowsBudgetNat_eq, Ix.Cert.MultiStark.Pinned.rowsBudget_eq]
  have hB : shardRoundBudget = Ix.Cert.MultiStark.Pinned.roundBudget := by
    rw [RowBudgetSpec.shardRoundBudget_eq, Ix.Cert.MultiStark.Pinned.roundBudget_eq]
  unfold rowBudgetOk rowBudgetOkWithFloor at hok
  dsimp +zetaHave only at hok
  simp only [hpin, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hok
  have hf := ite_bool_zero_one_eq_one_iff.mp hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, gt_iff_lt,
    Nat.not_lt] at hf
  obtain ⟨⟨⟨hcapNe, hrowsLe⟩, _⟩, hgamLe⟩ := hf
  refine
    { rowsCap_pos := Nat.pos_of_ne_zero hcapNe
      rows_le_preset := hrowsLe
      rows_le_global := by rw [← hR]; exact Nat.le_trans hrowsLe hcap_le
      effLen_ge_msgMax := by
        dsimp only
        by_cases hlt : messageLenMax sys.circuits 3 < (headersClaimsStats headers 0 3).snd
        · simp [hlt]; omega
        · simp [hlt]
      gamma_budget_effLen := by rw [← hB]; exact hgamLe }

/-! ## Section 3: Exact Parity Between `Pinned` and Stage 1 `AdmissionSpec` -/

private theorem foldl_romWidths_eq_forIn :
    ∀ (l : List KeyCircuit) (init : Array Nat),
      l.foldl (fun out c =>
        match Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? c with
        | some w => if out.contains w then out else out.push w
        | none => out) init =
      forIn (m := Id) (l.map Ix.Cert.MultiStark.Pinned.KeyCircuit.toAdmissionView) init fun c __s =>
        match Ix.Cert.MultiStark.AdmissionSpec.circuitMemsegWidth? c with
        | some w =>
          if (!__s.contains w) = true then ForInStep.yield (__s.push w) else ForInStep.yield __s
        | _ => ForInStep.yield __s
  | [], _ => rfl
  | c :: cs, init => by
    simp only [List.foldl_cons, List.map_cons, List.forIn_cons]
    dsimp only [Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth?]
    cases Ix.Cert.MultiStark.AdmissionSpec.circuitMemsegWidth?
        (Ix.Cert.MultiStark.Pinned.KeyCircuit.toAdmissionView c) with
    | none => exact foldl_romWidths_eq_forIn cs init
    | some w =>
      cases h : init.contains w <;>
        (simp only [h, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
         exact foldl_romWidths_eq_forIn cs _)

/-- `Pinned.keyRomWidths k` equals `AdmissionSpec.romWidthsOfCircuits` on
`k.circuits.map KeyCircuit.toAdmissionView`. -/
theorem keyRomWidths_eq_romWidthsOfCircuits (k : Key) :
    Ix.Cert.MultiStark.Pinned.keyRomWidths k =
      Ix.Cert.MultiStark.AdmissionSpec.romWidthsOfCircuits
        (k.circuits.map Ix.Cert.MultiStark.Pinned.KeyCircuit.toAdmissionView) := by
  unfold Ix.Cert.MultiStark.Pinned.keyRomWidths Ix.Cert.MultiStark.AdmissionSpec.romWidthsOfCircuits
  dsimp only [Id.run, Pure.pure, Bind.bind]
  rw [← Array.foldl_toList, ← Array.forIn_toList, Array.toList_map]
  exact foldl_romWidths_eq_forIn k.circuits.toList #[]

/-- `Pinned.keyHasUnsegmentedRom k` equals `AdmissionSpec.systemHasUnsegmentedRom` on
`k.circuits.map KeyCircuit.toAdmissionView`. -/
theorem keyHasUnsegmentedRom_eq_systemHasUnsegmentedRom (k : Key) :
    Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k =
      Ix.Cert.MultiStark.AdmissionSpec.systemHasUnsegmentedRom
        (k.circuits.map Ix.Cert.MultiStark.Pinned.KeyCircuit.toAdmissionView) := by
  unfold Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom
    Ix.Cert.MultiStark.AdmissionSpec.systemHasUnsegmentedRom
    Ix.Cert.MultiStark.Pinned.keyCircuitHasUnsegmentedRomPull
  rw [← Array.any_toList, ← Array.any_toList, Array.toList_map, List.any_map]
  rfl

/-- `Pinned.keyHasForbiddenMemseg k` equals `AdmissionSpec.systemHasForbiddenMemseg` on
`k.circuits.map KeyCircuit.toAdmissionView`. -/
theorem keyHasForbiddenMemseg_eq_systemHasForbiddenMemseg (k : Key) :
    Ix.Cert.MultiStark.Pinned.keyHasForbiddenMemseg k =
      Ix.Cert.MultiStark.AdmissionSpec.systemHasForbiddenMemseg
        (k.circuits.map Ix.Cert.MultiStark.Pinned.KeyCircuit.toAdmissionView) := by
  rfl

private theorem nat_le_pow2_log2_of_and_pred_zero :
    ∀ (n : Nat), n &&& (n - 1) = 0 → n ≤ 2 ^ Nat.log2 n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hand
    by_cases hn0 : n = 0
    · subst hn0; decide
    by_cases hn1 : n = 1
    · subst hn1; decide
    have hge2 : 2 ≤ n := by omega
    have heven : n % 2 = 0 := by
      by_contra hodd
      have hm_ne : n / 2 ≠ 0 := by omega
      have hex : ∃ i, (n / 2).testBit i = true := by
        by_contra hall
        apply hm_ne
        apply Nat.eq_of_testBit_eq
        intro i
        have hfi : (n / 2).testBit i ≠ true := fun ht => hall ⟨i, ht⟩
        cases hb : (n / 2).testBit i
        · simp
        · exact absurd hb hfi
      obtain ⟨i, hi⟩ := hex
      have hdiv_nm1 : (n - 1) / 2 = n / 2 := by omega
      have hbit_and : (n &&& (n - 1)).testBit (i + 1) = true := by
        rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, hdiv_nm1, hi]; rfl
      rw [hand] at hbit_and
      simp at hbit_and
    have hand_m : (n / 2) &&& (n / 2 - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hdiv_nm1 : (n - 1) / 2 = n / 2 - 1 := by omega
      have h := congrArg (fun x => x.testBit (i + 1)) hand
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, hdiv_nm1, Nat.zero_testBit] at h
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact h
    have ihm := ih (n / 2) (by omega) hand_m
    have hlog : Nat.log2 n = Nat.log2 (n / 2) + 1 := by
      rw [Nat.log2_def, ite_eq_left (by simp [hge2])]
    rw [hlog, Nat.pow_succ]
    omega

private theorem array_mapM_option_some_forall {α β : Type} {f : α → Option β} :
    ∀ {arr : Array α} {res : Array β},
      arr.mapM f = some res → ∀ a ∈ arr.toList, (f a).isSome = true := by
  intro arr res h
  rw [Array.mapM_eq_mapM_toList] at h
  have : ∀ (l : List α) (ys : List β), l.mapM f = some ys → ∀ a ∈ l, (f a).isSome = true := by
    intro l
    induction l with
    | nil => intro _ _ _ ha; cases ha
    | cons x xs ih =>
      intro ys hm a ha
      simp only [List.mapM_cons, bind, Option.bind] at hm
      cases hfx : f x with
      | none => simp [hfx] at hm
      | some y =>
        simp only [hfx] at hm
        cases hxs : xs.mapM f with
        | none => simp [hxs] at hm
        | some ys' =>
          simp only [List.mem_cons] at ha
          rcases ha with rfl | ha
          · simp [hfx]
          · exact ih ys' hxs a ha
  cases hl : arr.toList.mapM f with
  | none => simp [hl] at h
  | some ys => exact this arr.toList ys hl

private theorem keyCircuit_validate_prepHeight_pow2 {lb : Nat} {c : KeyCircuit}
    (h : (KeyCircuit.validate lb c).isSome = true) :
    c.preprocessedHeight = 0 ∨ c.preprocessedHeight &&& (c.preprocessedHeight - 1) = 0 := by
  unfold KeyCircuit.validate at h
  dsimp only at h
  by_cases h0 : c.preprocessedHeight = 0
  · exact Or.inl h0
  · right
    have h0b : (c.preprocessedHeight == 0) = false := beq_false_of_ne h0
    simp only [h0b, Bool.false_eq_true, ↓reduceIte] at h
    by_contra hne
    have hneb : ((c.preprocessedHeight &&& (c.preprocessedHeight - 1)) != 0) = true := by
      simp [bne_iff_ne, hne]
    simp [hneb] at h

/-- Every circuit of a `Key.check`-validated, `System.admissible` pinned key has
`preprocessedHeight ≤ 2 ^ (32 - k.params.logBlowup)` (matching `PreambleAdmitted`'s QROM cap). -/
theorem keyCircuits_preprocessedHeight_le_pow2_cap {k : Key} {S : Stark.System Goldilocks Digest}
    (hcheck : k.check = true) (hS : k.toPinnedSystem = some S) (hAdm : S.admissible = true) :
    ∀ c ∈ (k.circuits.map Ix.Cert.MultiStark.Pinned.KeyCircuit.toAdmissionView).toList,
      c.preprocessedHeight ≤ 2 ^ (32 - k.params.logBlowup) := by
  have hmaxLog : S.maxLogDegree = 32 - k.params.logBlowup := pinnedSystem_maxLogDegree hS
  have hcircs : S.circuits = k.circuits.map KeyCircuit.toCircuit := by
    unfold Key.toPinnedSystem Key.buildSystem at hS
    split at hS
    · split at hS
      · cases hS
      · simp only [Option.map_eq_some_iff] at hS
        obtain ⟨_, _, rfl⟩ := hS
        rfl
    · cases hS
  have hheight : Stark.Admissible.heightOk S = true := by
    simp only [Stark.System.admissible, Bool.and_eq_true] at hAdm
    exact hAdm.1.2
  have hvalAll : ∀ kc ∈ k.circuits.toList, (KeyCircuit.validate k.params.logBlowup kc).isSome = true := by
    unfold Key.check at hcheck
    simp only [Bool.and_eq_true] at hcheck
    cases hm : k.circuits.mapM (KeyCircuit.validate k.params.logBlowup) with
    | none => simp [hm] at hcheck
    | some _ => exact array_mapM_option_some_forall hm
  intro c hc
  rw [Array.toList_map, List.mem_map] at hc
  obtain ⟨kc, hkc, rfl⟩ := hc
  obtain ⟨i, hi, hki⟩ := List.getElem_of_mem hkc
  have hiArr : i < k.circuits.size := by simpa using hi
  have hiS : i < S.circuits.size := by rw [hcircs, Array.size_map]; exact hiArr
  unfold Stark.Admissible.heightOk at hheight
  rw [List.all_eq_true] at hheight
  have hlogi := hheight i (List.mem_range.mpr hiS)
  simp only [decide_eq_true_eq] at hlogi
  have hget : S.circuits.getD i default = kc.toCircuit := by
    simp only [Array.getD, hiS, ↓reduceDIte]
    change S.circuits[i]'hiS = kc.toCircuit
    simp only [← Array.getElem_toList, hcircs, Array.toList_map, List.getElem_map, hki]
  rw [hget, hmaxLog] at hlogi
  have hph_log : Nat.log2 kc.preprocessedHeight ≤ 32 - k.params.logBlowup := hlogi
  show kc.preprocessedHeight ≤ 2 ^ (32 - k.params.logBlowup)
  rcases keyCircuit_validate_prepHeight_pow2 (hvalAll kc hkc) with h0 | hpow
  · rw [h0]; exact Nat.zero_le _
  · exact Nat.le_trans (nat_le_pow2_log2_of_and_pred_zero kc.preprocessedHeight hpow)
      (Nat.pow_le_pow_right (by decide) hph_log)

/-- Canonical Stage 1 `AdmissionSpec.PreambleAdmissionSummary` of a decoded CertiFRI batch preamble
for key `k`, row cap `rowCap`, and optional QROM preprocessed height cap `maxLogDegreeCap`. -/
def preambleAdmissionSummaryOf (k : Key) (pre : Stark.BatchPreamble Goldilocks Digest)
    (rowCap : Nat := MAX_BATCH_ROWS) (maxLogDegreeCap : Option Nat := none) :
    Ix.Cert.MultiStark.AdmissionSpec.PreambleAdmissionSummary :=
  let widths := Ix.Cert.MultiStark.Pinned.keyRomWidths k
  let numPairs := pre.messages.size / 2
  { shards := pre.headers.size
    rowCap := rowCap
    weightedRows := (pre.headers.toList.map (Ix.Cert.MultiStark.Pinned.shardRows k)).sum
    closurePairsOk :=
      checkClosurePairs (pre.messages.map fun m => { args := m.args, multiplicity := m.multiplicity })
    numClosurePairs := numPairs
    closureWidthsInKey :=
      (List.range numPairs).all fun i =>
        match pre.messages[2 * i]?.bind (·.args[1]?) with
        | some w => widths.contains w.toNat
        | none => false
    maxLogDegreeCap := maxLogDegreeCap }

/-! ## Section 4: Headline Mirror → Stage 1 `AdmissionSpec` Refinement Theorems -/

private theorem verifyRootBytesWithFloor_mirror_accepted
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hpin : k.params.stage1Pinning = true) :
    (readSystem (ofBytes kb.data.toList)).ok = 1 ∧
      SysKeyRel (readSystem (ofBytes kb.data.toList)).val k ∧
      BatchAccepted (readSystem (ofBytes kb.data.toList)).val
        (readBatchProof 1 (ofBytes pb.data.toList)).val := by
  have hsys1 : (readSystem (ofBytes kb.data.toList)).ok = 1 := by
    refine (readSystem_ok01 _).resolve_left fun h0 => ?_
    unfold verifyRootBytesWithFloor at hacc
    simp [h0] at hacc
  have hrel := readSystem_decodeKey kb hk hsys1
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hvb_ne : (verifyBatchWithFloor 1 (readSystem (ofBytes kb.data.toList)).val
      (readBatchProof 1 (ofBytes pb.data.toList)).val).ok ≠ 0 := by
    intro hz
    apply absurd hacc
    unfold verifyRootBytesWithFloor
    simp [hp1, hz]
  have hvb1 : (verifyBatch (readSystem (ofBytes kb.data.toList)).val
      (readBatchProof 1 (ofBytes pb.data.toList)).val).ok = 1 :=
    (verifyBatchWithFloor_ok_zero_or_one 1 _ _).resolve_left hvb_ne
  exact ⟨hsys1, hrel, verifyBatch_sound hvb1⟩

/-- **Mirror → Stage 1 `AdmissionSpec.KeyAdmitted` Bridge**: whenever the mirror root verifier
`verifyRootBytesWithFloor 1` accepts `(kb, cb, pb)` and `kb` decodes to a `Pinned.keyOk` key `k`:
1. `AdmissionSpec.KeyAdmitted (Pinned.Key.toAdmissionSummary k) = true`, including
   `AdmissionSpec.systemHasForbiddenMemseg = false` (Beta-31 Vector 1);
2. the mirror key satisfies `SysKeyRel sys k` and all `SystemDeserialize` Vector A / D / E checks
   (`SysKeyDeserializeChecks sys`);
3. the mirror batch satisfies full `BatchAccepted sys batch`, including
   `assertNoForbiddenMemseg sys.circuits = 1`;
4. the pinned CertiFRI system `S` satisfies all four CertiFRI admissibility obligations
   (`System.admissible`, `Admissible.pinningOk` at `L = 5`, `Admissible.mainWidthOk`, and
   `Admissible.constraintsPlainOk`). -/
theorem verifyRootBytesWithFloor_refines_keyAdmitted
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true) :
    let sys := (readSystem (ofBytes kb.data.toList)).val
    let batch := (readBatchProof 1 (ofBytes pb.data.toList)).val
    Ix.Cert.MultiStark.AdmissionSpec.KeyAdmitted (Ix.Cert.MultiStark.Pinned.Key.toAdmissionSummary k) = true ∧
      Ix.Cert.MultiStark.AdmissionSpec.systemHasForbiddenMemseg
        (k.circuits.map Ix.Cert.MultiStark.Pinned.KeyCircuit.toAdmissionView) = false ∧
      SysKeyRel sys k ∧
      SysKeyDeserializeChecks sys ∧
      BatchAccepted sys batch ∧
      ∃ S, Ix.Cert.MultiStark.Pinned.pinnedBuild k = some S ∧ k.toPinnedSystem = some S ∧
        S.admissible = true ∧
        Stark.Admissible.pinningOk Goldilocks.order 3 5 (Ix.Cert.MultiStark.Pinned.aiurBoundsOf k S) S = true ∧
        Stark.Admissible.mainWidthOk S = true ∧
        Stark.Admissible.constraintsPlainOk S = true := by
  have hcheck : k.check = true := decodeKey_check hk
  have hka : Ix.Cert.MultiStark.AdmissionSpec.KeyAdmitted
      (Ix.Cert.MultiStark.Pinned.Key.toAdmissionSummary k) = true :=
    Ix.Cert.MultiStark.Pinned.keyOk_implies_keyAdmitted hcheck hkey
  have hnomem : Ix.Cert.MultiStark.AdmissionSpec.systemHasForbiddenMemseg
      (k.circuits.map Ix.Cert.MultiStark.Pinned.KeyCircuit.toAdmissionView) = false :=
    Ix.Cert.MultiStark.AdmissionSpec.KeyAdmitted_no_forbidden_memseg hka
  obtain ⟨hpin, -, S, hps, hbs, -, -, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨hsys1, hrel, hba⟩ := verifyRootBytesWithFloor_mirror_accepted hacc hk hpin
  obtain ⟨hsAdm, hsPin, hsMw, hsPlain⟩ :=
    Ix.Cert.MultiStark.Pinned.keyAdmitted_implies_certifri_admissible hbs hka
  exact ⟨hka, hnomem, hrel, readSystem_deserialize_checks hsys1, hba,
    S, hbs, hps, hsAdm, hsPin, hsMw, hsPlain⟩

/-- **Mirror → Stage 1 `AdmissionSpec.PreambleAdmitted` Bridge (Vectors A–E unified)**:
whenever `verifyRootBytesWithFloor 1` accepts `(kb, cb, pb)` on a `decodeKey`/`Pinned.keyOk` key `k`
with `Pinned.keyHasUnsegmentedRom k = false` and `WireBridge.keyRowWeightsMirrorOk k = true`, the
decoded CertiFRI batch `a` and pinned system `S` satisfy:
1. Stage 1 `AdmissionSpec.KeyAdmitted (Pinned.Key.toAdmissionSummary k) = true`;
2. Stage 1 `AdmissionSpec.PreambleAdmitted` BOTH without a QROM degree cap (`none`) AND with the
   full QROM preprocessed-height cap `some (32 - k.params.logBlowup)`;
3. full mirror `BatchAccepted sys batch` (including `assertNoForbiddenMemseg sys.circuits = 1`);
4. Vector B `ShardsTensorChallengesLe32` (`kCol + kOpen ≤ 32`) on every shard;
5. Vector C `MirrorRowBudgetVectorC` (`headersClaimsStats`/`effLen`), `Pinned.circuitBudgetOk`, and
   CertiFRI `Stark.Admissible.rowBudgetOk`;
6. Vector A / D / E `SysKeyDeserializeChecks sys`. -/
theorem verifyRootBytesWithFloor_refines_preambleAdmitted
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true) :
    let sys := (readSystem (ofBytes kb.data.toList)).val
    let batch := (readBatchProof 1 (ofBytes pb.data.toList)).val
    ∃ a S, decodeBatchPinned pb = some a ∧ k.toPinnedSystem = some S ∧ PinnedBatchRel batch a ∧
      Ix.Cert.MultiStark.AdmissionSpec.KeyAdmitted
        (Ix.Cert.MultiStark.Pinned.Key.toAdmissionSummary k) = true ∧
      Ix.Cert.MultiStark.AdmissionSpec.PreambleAdmitted
        (Ix.Cert.MultiStark.Pinned.Key.toAdmissionSummary k)
        (preambleAdmissionSummaryOf k a.batch.preamble MAX_BATCH_ROWS none) = true ∧
      Ix.Cert.MultiStark.AdmissionSpec.PreambleAdmitted
        (Ix.Cert.MultiStark.Pinned.Key.toAdmissionSummary k)
        (preambleAdmissionSummaryOf k a.batch.preamble MAX_BATCH_ROWS
          (some (32 - k.params.logBlowup))) = true ∧
      BatchAccepted sys batch ∧
      ShardsTensorChallengesLe32 sys batch.headers batch.proofs batch.pinned
        (batchChallenges sys batch.headers batch.messages batch.pinned).z0 ∧
      MirrorRowBudgetVectorC sys batch.headers ∧
      Ix.Cert.MultiStark.Pinned.circuitBudgetOk k S
        (batchBudgetRows sys.circuits batch.headers).fst
        (batchBudgetRows sys.circuits batch.headers).snd = true ∧
      Stark.Admissible.rowBudgetOk S (Ix.Cert.MultiStark.Pinned.aiurProfile k).bounds
        a.batch.preamble = true ∧
      SysKeyDeserializeChecks sys := by
  have hcheck : k.check = true := decodeKey_check hk
  obtain ⟨hka, -, hrel, hdes, hba, S, hbs, hps, hsAdm, -, -, -⟩ :=
    verifyRootBytesWithFloor_refines_keyAdmitted hacc hk hkey
  obtain ⟨-, a, S', ha, hps', hrelB, hrowBud⟩ :=
    verifyRootBytesWithFloor_pinned_decode_rowBudget hacc hk hkey
  have hSeq : S' = S := Option.some.inj (hps'.symm.trans hps)
  subst S'
  obtain ⟨a', ha', hmsg, hrows, -, -, -⟩ :=
    verifyRootBytesWithFloor_pinned_policy hacc hk hkey hunseg hwt
  have haeq : a' = a := Option.some.inj (ha'.symm.trans ha)
  subst a'
  have hshPos : 0 < a.batch.preamble.headers.size := by
    have hlen : shardHeaderListLen (readBatchProof 1 (ofBytes pb.data.toList)).val.headers =
        a.batch.preamble.headers.size := by
      rw [shardHeaderListLen_eq]
      exact hrelB.1.1.length_eq
    have h1 := hba.numShards_bounds.1
    omega
  have hmsgParts := hmsg
  simp only [Ix.Cert.MultiStark.Pinned.messagesOk, Bool.and_eq_true, decide_eq_true_eq] at hmsgParts
  have hrowsLe : (a.batch.preamble.headers.toList.map (Ix.Cert.MultiStark.Pinned.shardRows k)).sum ≤
      MAX_BATCH_ROWS := by
    simpa [Ix.Cert.MultiStark.Pinned.batchRowsOk, decide_eq_true_eq] using hrows
  have hkc : (Ix.Cert.MultiStark.Pinned.Key.toAdmissionSummary k).circuits =
      k.circuits.map Ix.Cert.MultiStark.Pinned.KeyCircuit.toAdmissionView := rfl
  have hpreNone : Ix.Cert.MultiStark.AdmissionSpec.PreambleAdmitted
      (Ix.Cert.MultiStark.Pinned.Key.toAdmissionSummary k)
      (preambleAdmissionSummaryOf k a.batch.preamble MAX_BATCH_ROWS none) = true := by
    unfold Ix.Cert.MultiStark.AdmissionSpec.PreambleAdmitted preambleAdmissionSummaryOf
    dsimp only
    rw [hkc, ← keyRomWidths_eq_romWidthsOfCircuits k, ← keyHasUnsegmentedRom_eq_systemHasUnsegmentedRom k]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hka, hshPos⟩, Nat.le_refl _⟩, hrowsLe⟩, hmsgParts.1.1⟩,
      hmsgParts.1.2.1.1⟩, hmsgParts.2⟩, Bool.or_comm _ _ ▸ hmsgParts.1.2.2⟩, trivial⟩
  have hprepCap : (k.circuits.map Ix.Cert.MultiStark.Pinned.KeyCircuit.toAdmissionView).all
      (fun c => decide (c.preprocessedHeight ≤ 2 ^ (32 - k.params.logBlowup))) = true := by
    rw [Array.all_eq_true']
    intro c hc
    rw [decide_eq_true_eq]
    exact keyCircuits_preprocessedHeight_le_pow2_cap hcheck hps hsAdm c
      (Array.mem_toList_iff.mpr hc)
  have hpreCap : Ix.Cert.MultiStark.AdmissionSpec.PreambleAdmitted
      (Ix.Cert.MultiStark.Pinned.Key.toAdmissionSummary k)
      (preambleAdmissionSummaryOf k a.batch.preamble MAX_BATCH_ROWS
        (some (32 - k.params.logBlowup))) = true := by
    unfold Ix.Cert.MultiStark.AdmissionSpec.PreambleAdmitted preambleAdmissionSummaryOf
    dsimp only
    rw [hkc, ← keyRomWidths_eq_romWidthsOfCircuits k, ← keyHasUnsegmentedRom_eq_systemHasUnsegmentedRom k]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hka, hshPos⟩, Nat.le_refl _⟩, hrowsLe⟩, hmsgParts.1.1⟩,
      hmsgParts.1.2.1.1⟩, hmsgParts.2⟩, Bool.or_comm _ _ ▸ hmsgParts.1.2.2⟩, ?_⟩
    simpa using hprepCap
  have hvecC : MirrorRowBudgetVectorC (readSystem (ofBytes kb.data.toList)).val
      (readBatchProof 1 (ofBytes pb.data.toList)).val.headers :=
    rowBudgetOk_vectorC hdes.pinning_eq_one hba.row_budget_ok
  have hcbud : Ix.Cert.MultiStark.Pinned.circuitBudgetOk k S
      (batchBudgetRows (readSystem (ofBytes kb.data.toList)).val.circuits
        (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).fst
      (batchBudgetRows (readSystem (ofBytes kb.data.toList)).val.circuits
        (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).snd = true :=
    RowBudgetSpec.rowBudgetOk_implies_circuitBudgetOk _ _ hdes.pinning_eq_one k S
      (messageLenMax_eq_lenBound hrel hps) hba.row_budget_ok
  exact ⟨a, S, ha, hps, hrelB, hka, hpreNone, hpreCap, hba,
    shardsTensorChallengesLe32_of_accepted hba.shards_accepted, hvecC, hcbud, hrowBud, hdes⟩

/-- **External Dynamic VK Admission Corollary (Finding 61 Vector 1)**: a mirror-accepted
`Pinned.keyOk` key free of unsegmented ROMs and unsafe dynamic-VK weight shapes satisfies Stage 1's
`AdmissionSpec.ExternalDynamicKeyAdmitted`. -/
theorem verifyRootBytesWithFloor_refines_externalDynamicKeyAdmitted
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hdyn : Ix.Cert.MultiStark.AdmissionSpec.systemHasDynamicVkUnsafeWeight
      (k.circuits.map Ix.Cert.MultiStark.Pinned.KeyCircuit.toAdmissionView) = false) :
    Ix.Cert.MultiStark.AdmissionSpec.ExternalDynamicKeyAdmitted
      (Ix.Cert.MultiStark.Pinned.Key.toAdmissionSummary k) = true := by
  obtain ⟨hka, -⟩ := verifyRootBytesWithFloor_refines_keyAdmitted hacc hk hkey
  unfold Ix.Cert.MultiStark.AdmissionSpec.ExternalDynamicKeyAdmitted
  simp only [Ix.Cert.MultiStark.Pinned.Key.toAdmissionSummary, Bool.and_eq_true, Bool.not_eq_true']
  rw [← keyHasUnsegmentedRom_eq_systemHasUnsegmentedRom k]
  exact ⟨⟨hka, hunseg⟩, hdyn⟩

/-- **End-to-End LogUp Anti-Wraparound Corollary**: any batch accepted by the mirror root verifier
on a `Pinned.keyOk` key (with `keyHasUnsegmentedRom = false` and `keyRowWeightsMirrorOk = true`)
satisfies Stage 1's `AdmissionSpec.batch_send_sum_no_wrap` bound over Goldilocks `p`: across all
shards and weighted rows, total positive send multiplicities `≤ MAX_ROW_SEND_SUM` cannot wrap
modulo `GOLDILOCKS_P_NAT`. -/
theorem verifyRootBytesWithFloor_admission_anti_wraparound
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true) :
    ∃ a, decodeBatchPinned pb = some a ∧
      ∀ rowSum, rowSum ≤ Ix.Cert.MultiStark.AdmissionSpec.MAX_ROW_SEND_SUM →
        (a.batch.preamble.headers.toList.map (Ix.Cert.MultiStark.Pinned.shardRows k)).sum * rowSum <
          Ix.Cert.MultiStark.AdmissionSpec.GOLDILOCKS_P_NAT := by
  obtain ⟨a, _, ha, _, _, _, hpre, -⟩ :=
    verifyRootBytesWithFloor_refines_preambleAdmitted hacc hk hkey hunseg hwt
  obtain ⟨_, _, _, hle, _⟩ := Ix.Cert.MultiStark.AdmissionSpec.PreambleAdmitted_spec hpre
  exact ⟨a, ha, fun rowSum hrs => Ix.Cert.MultiStark.AdmissionSpec.batch_send_sum_no_wrap hle hrs⟩

/-! ## Section 5: Axiom Fences -/

/-- info: 'WireBridge.readSystem_deserialize_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms readSystem_deserialize_checks

/-- info: 'WireBridge.readSystemStrict_deserialize_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms readSystemStrict_deserialize_checks

/-- info: 'WireBridge.rowBudgetOk_vectorC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rowBudgetOk_vectorC

/-- info: 'WireBridge.keyRomWidths_eq_romWidthsOfCircuits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyRomWidths_eq_romWidthsOfCircuits

/-- info: 'WireBridge.verifyRootBytesWithFloor_refines_keyAdmitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyRootBytesWithFloor_refines_keyAdmitted

/-- info: 'WireBridge.verifyRootBytesWithFloor_refines_preambleAdmitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyRootBytesWithFloor_refines_preambleAdmitted

/-- info: 'WireBridge.verifyRootBytesWithFloor_refines_externalDynamicKeyAdmitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyRootBytesWithFloor_refines_externalDynamicKeyAdmitted

/-- info: 'WireBridge.verifyRootBytesWithFloor_admission_anti_wraparound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyRootBytesWithFloor_admission_anti_wraparound

end WireBridge
