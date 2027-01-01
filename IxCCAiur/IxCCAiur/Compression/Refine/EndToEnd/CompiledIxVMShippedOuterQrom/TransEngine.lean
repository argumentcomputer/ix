import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMShippedOuterQrom.CompositionInfra

/-!
# Transparent 1-Shard `OuterCompact` Dominating-Domain `FieldPlainBase` QRO Engine
(`Refine.EndToEnd.CompiledIxVMShippedOuterQrom.TransEngine`)

Submodule 2 of `Refine.EndToEnd.CompiledIxVMShippedOuterQrom`:
- Unpruned single-proof transcript congruence (`PrivateSingleHelpers`, `UnprunedSingleCongr`);
- Concrete-bridge single-shard witness extraction and round-by-round soundness
  (`SingleWitnessAndRbr`, both uncapped and runtime-capped);
- Dominating-domain multi-keygen Standard-QRO theorems for shipped transparent 1-shard
  `OuterCompact` (`TransparentOuterDomEngine`, `OuterCompact64Shape`,
  `outerCompact_imported_fixedKeygenFieldBase_stdQro61_5_shared`, and
  `outerCompact_shape64_fixedKeygenFieldBase_stdQro64_shared`).
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMShippedOuterQrom

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.Sponge Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Pruned Cryptix.CertiFRI.PcsRbr
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.P3.KeyChecked
open Cryptix.CertiFRI.Exec.Transcript (answer)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge
open Ix.Cert.Security
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.BigNatWholeProof (BigPtrEqClockBudgetRelative)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (CertifiedCutoverReport evaluateCertifiedCutoverChecks certifiedCutoverChecks_opt_implies_hyps
   checkActivePtrEqCtorBounded activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain
open IxCCAiur.IxVM.CompiledEndToEnd
open IxCCAiur.IxVM.CompiledDriverBridge
open IxCCAiur.IxVM.Wire (DigestWords Addr64)
open IxCCAiur.IxVM.IxonWire (WRoleTable)
open IxCCAiur.Frontend (verifyElabIxonLitePure)
open IxCCAiur.Frontend.CompiledEndToEnd
  (CertifiedFrontendLinkedBelow CompiledElabIxonLiteConclusion FrontendIxVMComposedConclusion
   VerifiedFrontendProgramBoundedArgsWithCap verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow
   frontendIxVMComposedConclusion_of_conclusions)
open Refine.EndToEnd.CompiledIxVMQrom
open Refine.EndToEnd.CompiledIxVMOuterQrom
open Refine.EndToEnd.CompiledIxVMFullQrom
open Refine.EndToEnd.CompressWrapMultiHopE2E hiding ShippedOuterProgram
open Refine.EndToEnd.ShippedCompressWrapMultiHopE2E

/-! ### 1A. Transparent 1-Shard `OuterCompact` Dominating-Domain `FieldPlainBase` QRO Engine -/

section PrivateSingleHelpers

variable {F EF D_dig K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

omit [FieldOps EF] [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq EF] in
private theorem claimValues_size_eq_of_widthsUniform_s {claims : Array (CommitmentOpening EF D_dig)}
    (hwu : widthsUniform claims = true) :
    (claimValues claims).size =
      ((claimShape claims).flatten.map fun ms => ms.numPoints * ms.width).sum := by
  simp only [widthsUniform, Array.all_eq_true] at hwu
  unfold claimValues claimShape
  rw [List.size_toArray, List.length_flatMap, List.map_flatten, List.sum_flatten]
  simp only [List.map_map, Function.comp_def]
  have hlist : ∀ (cs : List (CommitmentOpening EF D_dig)),
      (∀ c ∈ cs, ∀ m ∈ c.matrices.toList, ∀ p ∈ m.points.toList, p.values.size = claimedWidth m) →
      (cs.map fun c => (c.matrices.toList.flatMap fun m =>
        m.points.toList.flatMap (·.values.toList)).length).sum =
      (cs.map fun c => (c.matrices.toList.map fun m => m.points.size * claimedWidth m).sum).sum := by
    intro cs hcs
    congr 1
    refine List.map_congr_left fun c hc => ?_
    rw [List.length_flatMap]
    congr 1
    refine List.map_congr_left fun m hm => ?_
    rw [List.length_flatMap]
    have hpts : ∀ (ps : List (PointOpening EF)),
        (∀ p ∈ ps, p.values.size = claimedWidth m) →
        (ps.map fun p => p.values.size).sum = ps.length * claimedWidth m := by
      intro ps hps
      induction ps with
      | nil => simp
      | cons p rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        rw [hps p List.mem_cons_self, ih fun q hq => hps q (List.mem_cons_of_mem p hq)]
        omega
    simpa [Array.length_toList] using hpts m.points.toList (hcs c hc m hm)
  exact hlist claims.toList fun c hc m hm p hp => by
    obtain ⟨ic, hic, rfl⟩ := List.mem_iff_getElem.mp hc
    have hic' : ic < claims.size := by simpa using hic
    obtain ⟨im, him, rfl⟩ := List.mem_iff_getElem.mp hm
    have him' : im < claims[ic].matrices.size := by simpa using him
    obtain ⟨ip, hip, rfl⟩ := List.mem_iff_getElem.mp hp
    have hip' : ip < claims[ic].matrices[im].points.size := by simpa using hip
    exact beq_iff_eq.mp (hwu ic hic' im him' ip hip')


end PrivateSingleHelpers

section UnprunedSingleCongr

variable {F EF D_dig K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D_dig] in
private theorem fsTranscriptA_eq_of_outcome_deriveSpongeA_s
    (s₀ : D_dig)
    (next : ∀ i, Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) i →
      RawMsg F EF D_dig)
    (digCap : ℕ → ℕ) (k r : ℕ) (hr : deriveSpongeQueries digCap k ≤ r)
    {l₀ l' : Log (STAnsSponge F EF D_dig K fslots slots width)}
    {sc : SpongeChain F EF D_dig K fslots slots width}
    {t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) k}
    (hder : Outcome (deriveSpongeA s₀ next digCap k) l₀ (some (sc, t)) l')
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (hf₁ : ∀ x y, l'.dlookup x = some y → f₁ x = y)
    (hf₂ : ∀ x y, l'.dlookup x = some y → f₂ x = y) :
    fsTranscriptA (spongeToFS s₀ f₁) next k = fsTranscriptA (spongeToFS s₀ f₂) next k := by
  have h1 := (outcome_deriveSpongeA (l_fin := l') (r := r) f₁ hder hf₁ hr).2.2.1
  have h2 := (outcome_deriveSpongeA (l_fin := l') (r := r) f₂ hder hf₂ hr).2.2.1
  exact h1.symm.trans h2

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem answer_eq_of_fsTranscriptA_eq_s
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    {next : ∀ i, Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) i →
      RawMsg F EF D_dig}
    {k : ℕ} (heq : fsTranscriptA f₁ next k = fsTranscriptA f₂ next k) :
    (∀ j < k, next j (fsTranscriptA f₁ next j) = next j (fsTranscriptA f₂ next j)) ∧
    (∀ j < k, answer f₁ (fun i => next i (fsTranscriptA f₁ next i)) j =
      answer f₂ (fun i => next i (fsTranscriptA f₂ next i)) j) ∧
    (∀ j < k, answer f₁ (fun i => next i (fsTranscriptA f₁ next i)) j =
      answer f₂ (fun i => next i (fsTranscriptA f₁ next i)) j) := by
  have hmsg : ∀ j < k, next j (fsTranscriptA f₁ next j) = next j (fsTranscriptA f₂ next j) := by
    intro j hj
    have h1 := getElem?_msgs_fsTranscriptA_S f₁ next hj
    have h2 := getElem?_msgs_fsTranscriptA_S f₂ next hj
    rw [heq] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have hans : ∀ j < k, answer f₁ (fun i => next i (fsTranscriptA f₁ next i)) j =
      answer f₂ (fun i => next i (fsTranscriptA f₂ next i)) j := by
    intro j hj
    rw [← tAnsAt_chalsOf_fsTranscriptA_S f₁ next hj, ← tAnsAt_chalsOf_fsTranscriptA_S f₂ next hj, heq]
  have hfst : ∀ j ≤ k, fsTranscript f₂ (fun i => next i (fsTranscriptA f₂ next i)) j =
      fsTranscript f₂ (fun i => next i (fsTranscriptA f₁ next i)) j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have h1 := ih (Nat.le_of_succ_le hj)
      have h2 := hmsg j (Nat.lt_of_succ_le hj)
      simp only [fsTranscript]
      rw [h1, ← h2]
  have hans1 : ∀ j < k, answer f₁ (fun i => next i (fsTranscriptA f₁ next i)) j =
      answer f₂ (fun i => next i (fsTranscriptA f₁ next i)) j := by
    intro j hj
    rw [hans j hj]
    unfold answer
    dsimp only
    rw [hfst j (Nat.le_of_lt hj), ← hmsg j hj]
  exact ⟨hmsg, hans, hans1⟩

omit [TwoAdicOps F] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
  [DecidableEq F] [DecidableEq EF] in
private theorem uChallengerTensor_sampleExt_congr_s
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig}
    {s : UStateTensor F EF D_dig} {i nf nb : ℕ} {sq : Bool}
    (h : UAtTensor ms s i (ms i) sq nf nb)
    (hans : answer f₁ ms i = answer f₂ ms i) :
    (uChallengerTensor f₁ m).sampleExt s = (uChallengerTensor f₂ m).sampleExt s := by
  have h1 := (h.sampleExt f₁ m).1
  have h2 := (h.sampleExt f₂ m).1
  refine Prod.ext ?_ rfl
  rw [h1, h2, hans]

omit [TwoAdicOps F] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
  [DecidableEq F] [DecidableEq EF] in
private theorem uChallengerTensor_sampleBits_congr_s
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig}
    {s : UStateTensor F EF D_dig} {i nf nb : ℕ} {sq : Bool}
    (h : UAtTensor ms s i (ms i) sq nf nb) (b : ℕ)
    (hans : answer f₁ ms i = answer f₂ ms i) :
    (uChallengerTensor f₁ m).sampleBits s b = (uChallengerTensor f₂ m).sampleBits s b := by
  have h1 := (h.sampleBits f₁ m b).1
  have h2 := (h.sampleBits f₂ m b).1
  refine Prod.ext ?_ rfl
  rw [h1, h2, hans]

omit [TwoAdicOps F] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
  [DecidableEq F] [DecidableEq EF] in
private theorem uChallengerTensor_sampleExtMany_congr_s
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig} :
    ∀ (cnt : ℕ) {s : UStateTensor F EF D_dig} {i nf nb : ℕ} {sq : Bool},
      UAtTensor ms s i (ms i) sq nf nb →
      answer f₁ ms i = answer f₂ ms i →
      sampleExtMany (uChallengerTensor f₁ m) cnt s = sampleExtMany (uChallengerTensor f₂ m) cnt s
  | 0, _, _, _, _, _, _, _ => rfl
  | cnt + 1, s, i, nf, nb, sq, h, hans => by
      unfold sampleExtMany
      rw [uChallengerTensor_sampleExt_congr_s m h hans]
      have h' := (h.sampleExt f₂ m).2
      rcases hstep : (uChallengerTensor f₂ m).sampleExt s with ⟨r, s'⟩
      rw [hstep] at h'
      dsimp only
      rw [uChallengerTensor_sampleExtMany_congr_s m cnt h' hans]

omit [TwoAdicOps F] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
  [DecidableEq F] [DecidableEq EF] in
private theorem uChallengerTensor_checkWitness_congr_s
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig}
    {s : UStateTensor F EF D_dig} {i : ℕ} {cur : RawMsg F EF D_dig}
    (h : UAtTensor ms s i cur false 0 0) (b : ℕ) (w : F)
    (hms : ms i = cur ++ if b = 0 then [] else [.base w])
    (hans : answer f₁ ms i = answer f₂ ms i) :
    (uChallengerTensor f₁ m).checkWitness s b w = (uChallengerTensor f₂ m).checkWitness s b w := by
  by_cases hb : b = 0
  · simp only [Challenger.checkWitness, hb, ↓reduceIte]; rfl
  · rw [ite_eq_right hb] at hms
    have h' := h.observe f₁ m (.base w)
    rw [← hms] at h'
    have hobs_eq : (uChallengerTensor f₁ m).observe s (.base w) =
        (uChallengerTensor f₂ m).observe s (.base w) := rfl
    have hsb := uChallengerTensor_sampleBits_congr_s m h' b hans
    unfold Challenger.checkWitness
    simp only [hb, ↓reduceIte, hobs_eq] at hsb ⊢
    change (true && ((uChallengerTensor f₁ m).sampleBits _ b).1 == 0,
        ((uChallengerTensor f₁ m).sampleBits _ b).2) =
      (true && ((uChallengerTensor f₂ m).sampleBits _ b).1 == 0,
        ((uChallengerTensor f₂ m).sampleBits _ b).2)
    rw [hsb]

omit [TwoAdicOps F] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
  [DecidableEq F] [DecidableEq EF] in
private theorem uChallengerTensor_sampleIndices_congr_s
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig}
    {s : UStateTensor F EF D_dig} {i nf nb : ℕ} {sq : Bool}
    (h : UAtTensor ms s i (ms i) sq nf nb) (b count : ℕ)
    (hans : answer f₁ ms i = answer f₂ ms i) :
    (uChallengerTensor f₁ m).sampleIndices b count s =
      (uChallengerTensor f₂ m).sampleIndices b count s := by
  rw [h.sampleIndices f₁ m b count, h.sampleIndices f₂ m b count, hans]

omit [TwoAdicOps F] [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem uChallengerTensor_commitPhase_congr_s
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig}
    (cpb : ℕ) (commits : Array D_dig) (witnesses : Array F) (i₀ : ℕ) :
    ∀ (r : ℕ) {s : UStateTensor F EF D_dig} {nf nb : ℕ},
      UAtTensor ms s i₀ (ms i₀) true nf nb →
      (∀ i < r, ms (i₀ + 1 + i) = .digest (commits.getD i default) ::
        (if cpb = 0 then [] else [.base (witnesses.getD i 0)])) →
      (∀ i < r, answer f₁ ms (i₀ + 1 + i) = answer f₂ ms (i₀ + 1 + i)) →
      commitPhase (uChallengerTensor f₁ m) cpb commits witnesses r s =
        commitPhase (uChallengerTensor f₂ m) cpb commits witnesses r s
  | 0, _, _, _, _, _, _ => rfl
  | r + 1, s, nf, nb, h, hms, hans => by
      have hih := uChallengerTensor_commitPhase_congr_s m cpb commits witnesses i₀ r h
        (fun i hi => hms i (Nat.lt_succ_of_lt hi))
        (fun i hi => hans i (Nat.lt_succ_of_lt hi))
      obtain ⟨_, _, nf', nb', hs⟩ :=
        commitPhase_ufreeTensor f₂ m cpb commits witnesses r i₀
          (fun i hi => hms i (Nat.lt_succ_of_lt hi)) h
      have e : i₀ + r + 1 = i₀ + 1 + r := Nat.add_right_comm i₀ r 1
      have h1 := hs.observe_next f₂ m (.digest (commits.getD r default))
      rw [e] at h1
      have hcw := uChallengerTensor_checkWitness_congr_s m h1 cpb (witnesses.getD r 0)
        (hms r (Nat.lt_succ_self r)) (hans r (Nat.lt_succ_self r))
      have h2 := (h1.checkWitness f₂ m cpb (witnesses.getD r 0) (hms r (Nat.lt_succ_self r))).2
      have hse := uChallengerTensor_sampleExt_congr_s m h2 (hans r (Nat.lt_succ_self r))
      unfold commitPhase
      rw [hih]
      change let prev := commitPhase (uChallengerTensor f₂ m) cpb commits witnesses r s
        let s' := (uChallengerTensor f₂ m).observe prev.2.2 (.digest (commits.getD r default))
        let pow := (uChallengerTensor f₁ m).checkWitness s' cpb (witnesses.getD r 0)
        let beta := (uChallengerTensor f₁ m).sampleExt pow.2
        (prev.1.push beta.1, prev.2.1 && pow.1, beta.2) = _
      dsimp only
      rw [hcw, hse]

omit [TwoAdicOps F] [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem uChallengerTensor_transcriptTailMulti_congr_s
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig}
    (params : FriParams) (shape : ClaimShape) (arities : List ℕ)
    {InputProof CommitProof : Type} (proof : FriProof F EF D_dig InputProof CommitProof)
    (i₀ : ℕ) {s : UStateTensor F EF D_dig}
    (h : UAtTensor ms s i₀ (ms i₀) false 0 0)
    (hpos : 0 < tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape))
    (hmC : ∀ i < arities.length,
      ms (i₀ + 1 + i) = .digest (proof.commitPhaseCommits.getD i default) ::
        (if params.commitPowBits = 0 then [] else [.base (proof.commitPowWitnesses.getD i 0)]))
    (hmF : ms (i₀ + 1 + arities.length) =
      finalMessageMulti arities proof.finalPoly ++
        (if params.queryPowBits = 0 then [] else [.base proof.queryPowWitness]))
    (hfinal : proof.finalPoly.size ≠ 0)
    (hans : ∀ j ≤ arities.length + 1, answer f₁ ms (i₀ + j) = answer f₂ ms (i₀ + j)) :
    transcriptTailTensorMulti (uChallengerTensor f₁ m) s params shape arities proof =
      transcriptTailTensorMulti (uChallengerTensor f₂ m) s params shape arities proof := by
  have hsched : TensorSchedule.sample (uChallengerTensor f₁ m) s (maxWidth shape)
      (maxOpeningsPerHeight params.logBlowup shape) =
      TensorSchedule.sample (uChallengerTensor f₂ m) s (maxWidth shape)
        (maxOpeningsPerHeight params.logBlowup shape) := by
    unfold TensorSchedule.sample; dsimp only
    rw [uChallengerTensor_sampleExtMany_congr_s m (tensorNumChallenges (maxWidth shape))
      h (by simpa using hans 0 (Nat.zero_le _))]
    have hs1 := (h.sampleExtMany f₂ m (tensorNumChallenges (maxWidth shape))).2
    rw [uChallengerTensor_sampleExtMany_congr_s m
      (tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape))
      hs1 (by simpa using hans 0 (Nat.zero_le _))]
  obtain ⟨_, _, _, _, h1⟩ :=
    tensorSchedule_ufreeTensor f₂ m (maxWidth shape)
      (maxOpeningsPerHeight params.logBlowup shape) i₀ hpos h
  have hcom := uChallengerTensor_commitPhase_congr_s (f₁ := f₁) (f₂ := f₂) m params.commitPowBits
    proof.commitPhaseCommits proof.commitPowWitnesses i₀ arities.length h1 hmC
    (fun i hi => by rw [show i₀ + 1 + i = i₀ + (i + 1) by omega]; exact hans (i + 1) (by omega))
  obtain ⟨_, _, nf, nb, h2⟩ :=
    commitPhase_ufreeTensor f₂ m params.commitPowBits proof.commitPhaseCommits
      proof.commitPowWitnesses arities.length i₀ hmC h1
  have hne : finalMessageMulti (F := F) (D := D_dig) arities proof.finalPoly ≠ [] := by
    intro h0
    have hlen := congrArg List.length h0
    simp only [finalMessageMulti, List.length_append, List.length_map, Array.length_toList,
      List.length_nil] at hlen
    omega
  have e : i₀ + arities.length + 1 = i₀ + 1 + arities.length :=
    Nat.add_right_comm i₀ arities.length 1
  have h3 := h2.observeAll_next f₂ m hne
  rw [e] at h3
  have hansF : answer f₁ ms (i₀ + 1 + arities.length) = answer f₂ ms (i₀ + 1 + arities.length) := by
    have := hans (arities.length + 1) le_rfl
    rwa [show i₀ + (arities.length + 1) = i₀ + 1 + arities.length by omega] at this
  have hcw := uChallengerTensor_checkWitness_congr_s m h3 params.queryPowBits proof.queryPowWitness
    hmF hansF
  have h4 := (h3.checkWitness f₂ m params.queryPowBits proof.queryPowWitness hmF).2
  have hidx := uChallengerTensor_sampleIndices_congr_s m h4 (logMaxHeight params.logBlowup shape)
    params.numQueries hansF
  unfold transcriptTailTensorMulti; dsimp only
  rw [hsched, hcom]
  have hobsAll_eq : ∀ s' l', (uChallengerTensor f₁ m).observeAll s' l' =
      (uChallengerTensor f₂ m).observeAll s' l' := fun _ _ => rfl
  simp only [hobsAll_eq] at hcw ⊢
  rw [hcw, hidx]

omit [Inhabited D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem verifyWithTensor_multi_input_of_run_s {P : Compiled.MultiParams K} {W Mopen : ℕ}
    {coord : ∀ j, Fin (P.numClaims j) → Fin Mopen × Fin W}
    {pf : Compiled.MultiProof K D_dig P.batches P.queries}
    {msg : ℕ → Compiled.Msg K D_dig P.batches}
    {rT : PcsRbr.TensorChal K W Mopen} {βM : ℕ → K} {idxM : Fin P.queries → ℕ}
    {g : ∀ x, HashOnlyAnswer K D_dig x}
    (h : (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit) W Mopen coord pf msg rT βM
      idxM).run g = true) :
    ∀ b : Fin P.batches,
      Merkle.verifyOpenings (hasherOf g) ((msg 0).inputRoots b) (P.dims b)
        (Array.ofFn fun k => idxM k >>> (P.n - Merkle.maxLogHeight (P.dims b).toList))
        (Array.ofFn (pf.inputRows b)) (Array.ofFn (pf.inputPaths b)) = true := by
  rw [Compiled.MultiParams.run_verifyWithTensor] at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact fun b => h.1.1 b (List.mem_finRange b)

omit [Inhabited D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem verifyWithTensor_multi_commit_of_run_s {P : Compiled.MultiParams K} {W Mopen : ℕ}
    {coord : ∀ j, Fin (P.numClaims j) → Fin Mopen × Fin W}
    {pf : Compiled.MultiProof K D_dig P.batches P.queries}
    {msg : ℕ → Compiled.Msg K D_dig P.batches}
    {rT : PcsRbr.TensorChal K W Mopen} {βM : ℕ → K} {idxM : Fin P.queries → ℕ}
    {g : ∀ x, HashOnlyAnswer K D_dig x}
    (h : (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit) W Mopen coord pf msg rT βM
      idxM).run g = true) :
    ∀ i < P.rounds,
      Merkle.verifyOpenings (hasherOf g) (msg (i + 1)).commitRoot (P.commitDims i)
        (Array.ofFn fun k => idxM k >>> P.cum (i + 1))
        (Array.ofFn fun k => #[P.encRow (P.commitRowTensor W Mopen coord pf (msg 0) rT βM (idxM k) k i)])
        (Array.ofFn (pf.commitPaths i)) = true := by
  rw [Compiled.MultiParams.run_verifyWithTensor] at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact fun i hi => h.2 i (List.mem_range.mpr hi)

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
/-- Transfer `inputChecks` on an UNPRUNED `merkleMmcs` proof from `f₁` to `f₂` given
`P.verifyWithTensor` running to `true` on `f₂`. -/
private theorem inputChecks_merkle_congr_single
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (hcap : 0 < sys.fri.maxLogArity)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (proof : Proof F EF D_dig (Array (List D_dig)) (Array (List D_dig)))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F))
    (ζ : EF) (ch : TensorChallenges EF)
    (idxM : Fin sys.fri.numQueries → ℕ)
    (msg0 : Compiled.Msg K D_dig (starkShape sys M.extData.d proof.active proof.logDegrees).length)
    (hmsg0 : msg0 = viewMulti M.toFieldModel sys.fri
      (starkShape sys M.extData.d proof.active proof.logDegrees)
      (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
      (messagesMulti sys.fri (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        ((openingClaims sys proof ζ).map (·.commitment))
        (claimPoints (openingClaims sys proof ζ))
        (claimValues (openingClaims sys proof ζ)) proof.openingProof 0))
    (hidxM : ∀ k, idxM k = ch.indices.getD k.val 0)
    (hin₁ : Fri.inputChecks (merkleMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
      sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)
      ((openingClaims sys proof ζ).map (·.commitment))
      proof.openingProof.inputOpenings ch.indices = true)
    (hverIn₂ : ∀ b : Fin (modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).batches,
      Merkle.verifyOpenings (hasherOf (spongeToFS s₀ f₂)) (msg0.inputRoots b)
        ((modelParamsMulti M.toFieldModel sys.fri
          (starkShape sys M.extData.d proof.active proof.logDegrees)
          (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
          (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
          (scheduleOfShape_sum_le hcap)).dims b)
        (Array.ofFn fun k => idxM k >>>
          ((modelParamsMulti M.toFieldModel sys.fri
            (starkShape sys M.extData.d proof.active proof.logDegrees)
            (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
            (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
            (scheduleOfShape_sum_le hcap)).n -
            Merkle.maxLogHeight ((modelParamsMulti M.toFieldModel sys.fri
              (starkShape sys M.extData.d proof.active proof.logDegrees)
              (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
              (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
              (scheduleOfShape_sum_le hcap)).dims b).toList))
        (Array.ofFn ((modelProofMulti M.toFieldModel sys.fri
          (starkShape sys M.extData.d proof.active proof.logDegrees)
          proof.openingProof).inputRows b))
        (Array.ofFn ((modelProofMulti M.toFieldModel sys.fri
          (starkShape sys M.extData.d proof.active proof.logDegrees)
          proof.openingProof).inputPaths b)) = true) :
    Fri.inputChecks (merkleMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
      sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)
      ((openingClaims sys proof ζ).map (·.commitment))
      proof.openingProof.inputOpenings ch.indices = true := by
  let fFS₂ := spongeToFS s₀ f₂
  let shape := starkShape sys M.extData.d proof.active proof.logDegrees
  let arities := scheduleOfShape sys.fri shape
  let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  refine Exec.CompletenessChecks.inputChecks_of_open
    (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₂))) fun b hb => ?_
  have hbP : b < P.batches := hb
  simp only [Fri.inputChecks, List.all_eq_true, List.mem_range] at hin₁
  have hb1 := hin₁ b hb
  split at hb1
  · next root o hroot ho =>
    obtain ⟨hrowsSz, hpathsSz⟩ := Exec.Checks.size_of_verifyOpenings hb1
    rw [Array.size_ofFn] at hrowsSz hpathsSz
    have ho' : proof.openingProof.inputOpenings[b]? = some o := ho
    have hidx_eq : (Array.ofFn fun k : Fin P.queries =>
          idxM k >>> (P.n - Merkle.maxLogHeight (P.dims ⟨b, hbP⟩).toList)) =
        (Array.ofFn (n := sys.fri.numQueries) fun k =>
          ch.indices.getD k.val 0 >>>
            (logMaxHeight sys.fri.logBlowup shape -
              Merkle.maxLogHeight (batchDims sys.fri.logBlowup (shape.getD b [])).toList)) := by
      congr 1; funext k; rw [hidxM k]; rfl
    have hroot_eq : msg0.inputRoots ⟨b, hbP⟩ = root := by
      rw [hmsg0]
      simp only [viewMulti, messagesMulti, ite_true, Exec.Checks.digestsIn_firstMessage,
        List.getD_eq_getElem?_getD, Array.getElem?_toList, hroot, Option.getD_some]
    have hrowsEq : Array.ofFn
          ((modelProofMulti M.toFieldModel sys.fri shape proof.openingProof).inputRows ⟨b, hbP⟩) =
        o.openedValues.map fun r => r.map fun row => row.map M.base.toModel := by
      refine Array.ext (by simp [hrowsSz]) fun t h1 h2 => ?_
      have ht : t < o.openedValues.size := by rw [Array.size_ofFn] at h1; omega
      simp only [Array.getElem_ofFn, Array.getElem_map, modelProofMulti, queryRows]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, ho']
      dsimp only [Option.map, Option.getD]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht]
      rfl
    have hpathsEq : Array.ofFn
          ((modelProofMulti M.toFieldModel sys.fri shape proof.openingProof).inputPaths ⟨b, hbP⟩) =
        o.openingProof := by
      refine Array.ext (by simp [hpathsSz]) fun t h1 h2 => ?_
      simp only [Array.getElem_ofFn, modelProofMulti, ho']
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some]
    have hver_b : Merkle.verifyOpenings (hasherOf fFS₂) (msg0.inputRoots ⟨b, hbP⟩) (P.dims ⟨b, hbP⟩)
        (Array.ofFn fun k : Fin P.queries =>
          idxM k >>> (P.n - Merkle.maxLogHeight (P.dims ⟨b, hbP⟩).toList))
        (Array.ofFn ((modelProofMulti M.toFieldModel sys.fri shape proof.openingProof).inputRows ⟨b, hbP⟩))
        (Array.ofFn ((modelProofMulti M.toFieldModel sys.fri shape proof.openingProof).inputPaths ⟨b, hbP⟩)) = true :=
      hverIn₂ ⟨b, hbP⟩
    rw [hroot_eq, hrowsEq, hpathsEq, hidx_eq] at hver_b
    refine ⟨root, o, hroot, ho, ?_⟩
    exact (Exec.Checks.verifyOpenings_inputHasher M.toFieldModel (hasherOf fFS₂) _ _ _ _ _).trans
      hver_b
  · exact absurd hb1 (by simp)

attribute [local irreducible] levelClaims in
omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
/-- Transfer `commitChecksMulti` on an UNPRUNED `merkleMmcs` proof from `f₁` to `f₂`. -/
private theorem commitChecksMulti_merkle_congr_single
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (hcap : 0 < sys.fri.maxLogArity)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (proof : Proof F EF D_dig (Array (List D_dig)) (Array (List D_dig)))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F))
    (ζ : EF) (ch : TensorChallenges EF)
    (rT : TensorChal K (maxWidth (starkShape sys M.extData.d proof.active proof.logDegrees))
      (maxOpeningsPerHeight sys.fri.logBlowup (starkShape sys M.extData.d proof.active proof.logDegrees)))
    (βM : ℕ → K) (idxM : Fin sys.fri.numQueries → ℕ)
    (msgM : ℕ → Compiled.Msg K D_dig (starkShape sys M.extData.d proof.active proof.logDegrees).length)
    (hmsgM : ∀ j, msgM j = viewMulti M.toFieldModel sys.fri
      (starkShape sys M.extData.d proof.active proof.logDegrees)
      (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
      (messagesMulti sys.fri (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        ((openingClaims sys proof ζ).map (·.commitment))
        (claimPoints (openingClaims sys proof ζ))
        (claimValues (openingClaims sys proof ζ)) proof.openingProof j))
    (hfs : Fri.shapeOkMultiArity (F := F)
      (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
      sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)
      ((openingClaims sys proof ζ).map (·.commitment))
      (claimPoints (openingClaims sys proof ζ)) (claimValues (openingClaims sys proof ζ))
      proof.openingProof = true)
    (hag : AgreesTensorMulti M.toFieldModel sys.fri
      (starkShape sys M.extData.d proof.active proof.logDegrees)
      (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
      ((openingClaims sys proof ζ).map (·.commitment))
      (claimPoints (openingClaims sys proof ζ)) (claimValues (openingClaims sys proof ζ))
      proof.openingProof ch msgM rT βM idxM)
    (hok_all : ∀ k : Fin sys.fri.numQueries,
      (queryResultTensorMulti (F := F) sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (claimPoints (openingClaims sys proof ζ)) (claimValues (openingClaims sys proof ζ))
        proof.openingProof ch k.val).ok = true)
    (hcom₁ : commitChecksMulti (merkleMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
      sys.fri.numQueries
      (logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d proof.active proof.logDegrees))
      (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
      proof.openingProof.commitPhaseCommits proof.openingProof.commitPhaseOpenings ch.indices
      ((Array.ofFn fun k : Fin sys.fri.numQueries =>
        queryResultTensorMulti (F := F) sys.fri
          (starkShape sys M.extData.d proof.active proof.logDegrees)
          (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
          (claimPoints (openingClaims sys proof ζ)) (claimValues (openingClaims sys proof ζ))
          proof.openingProof ch k.val).map (·.rows)) = true)
    (hverCom₂ : ∀ i < (modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds,
      Merkle.verifyOpenings (hasherOf (spongeToFS s₀ f₂)) (msgM (i + 1)).commitRoot
        ((modelParamsMulti M.toFieldModel sys.fri
          (starkShape sys M.extData.d proof.active proof.logDegrees)
          (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
          (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
          (scheduleOfShape_sum_le hcap)).commitDims i)
        (Array.ofFn fun k => idxM k >>>
          ((modelParamsMulti M.toFieldModel sys.fri
            (starkShape sys M.extData.d proof.active proof.logDegrees)
            (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
            (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
            (scheduleOfShape_sum_le hcap)).cum (i + 1)))
        (Array.ofFn fun k => #[(modelParamsMulti M.toFieldModel sys.fri
          (starkShape sys M.extData.d proof.active proof.logDegrees)
          (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
          (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
          (scheduleOfShape_sum_le hcap)).encRow
          ((modelParamsMulti M.toFieldModel sys.fri
            (starkShape sys M.extData.d proof.active proof.logDegrees)
            (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
            (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
            (scheduleOfShape_sum_le hcap)).commitRowTensor
            (maxWidth (starkShape sys M.extData.d proof.active proof.logDegrees))
            (maxOpeningsPerHeight sys.fri.logBlowup
              (starkShape sys M.extData.d proof.active proof.logDegrees))
            (tensorCoordMulti sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)
              (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)))
            (modelProofMulti M.toFieldModel sys.fri
              (starkShape sys M.extData.d proof.active proof.logDegrees) proof.openingProof)
            (msgM 0) rT βM (idxM k) k i)])
        (Array.ofFn ((modelProofMulti M.toFieldModel sys.fri
          (starkShape sys M.extData.d proof.active proof.logDegrees)
          proof.openingProof).commitPaths i)) = true) :
    commitChecksMulti (merkleMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
      sys.fri.numQueries
      (logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d proof.active proof.logDegrees))
      (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
      proof.openingProof.commitPhaseCommits proof.openingProof.commitPhaseOpenings ch.indices
      ((Array.ofFn fun k : Fin sys.fri.numQueries =>
        queryResultTensorMulti (F := F) sys.fri
          (starkShape sys M.extData.d proof.active proof.logDegrees)
          (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
          (claimPoints (openingClaims sys proof ζ)) (claimValues (openingClaims sys proof ζ))
          proof.openingProof ch k.val).map (·.rows)) = true := by
  let fFS₂ := spongeToFS s₀ f₂
  let shape := starkShape sys M.extData.d proof.active proof.logDegrees
  let arities := scheduleOfShape sys.fri shape
  let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  let W := maxWidth shape
  let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
  simp only [commitChecksMulti, List.all_eq_true, List.mem_range] at hcom₁ ⊢
  intro i hi
  have hiP : i < P.rounds := hi
  have hi1 := hcom₁ i hi
  split at hi1
  · next root o hroot ho =>
    split
    · next root' o' hroot' ho'' =>
      rcases Option.some.inj (hroot.symm.trans hroot') with rfl
      rcases Option.some.inj (ho.symm.trans ho'') with rfl
      have ho' : proof.openingProof.commitPhaseOpenings[i]? = some o := ho
      obtain ⟨_, hpathsSz⟩ := Exec.Checks.size_of_verifyOpenings hi1
      rw [Array.size_ofFn] at hpathsSz
      have hroot_eq : (msgM (i + 1)).commitRoot = root := by
        rw [hmsgM (i + 1)]
        simp only [viewMulti, messagesMulti, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, Nat.succ_le_iff.mpr hi, Nat.add_sub_cancel]
        simp only [List.getD_eq_getElem?_getD, digestsIn, List.filterMap, Array.getD_eq_getD_getElem?,
          hroot, Option.getD_some, List.getElem?_cons_zero]
      have hidx_eq : (Array.ofFn fun k : Fin P.queries => idxM k >>> P.cum (i + 1)) =
          (Array.ofFn fun k : Fin sys.fri.numQueries =>
            ch.indices.getD k.val 0 >>> cumLogArity arities (i + 1)) := by
        congr 1; funext k; rw [hag.index k]; rfl
      have ha_eq : arities.getD i 1 = P.logArity i := by
        dsimp only [P, modelParamsMulti, Compiled.MultiParams.logArity]
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi]
      have hdims_eq : #[Dimensions.mk (2 ^ arities.getD i 1)
          (logMaxHeight sys.fri.logBlowup shape - cumLogArity arities (i + 1))].map
            (scaleWidth M.leafWidth) = P.commitDims i := by
        rw [ha_eq]
        simp only [List.map_toArray, List.map_cons, List.map_nil, scaleWidth]
        rfl
      have hrows_eq :
          (Array.ofFn (n := sys.fri.numQueries) fun k =>
            #[(queryResultTensorMulti (F := F) sys.fri shape arities
              (claimPoints (openingClaims sys proof ζ)) (claimValues (openingClaims sys proof ζ))
              proof.openingProof ch k.val).rows.getD i #[]]).map
            (fun r => r.map fun row => Compiled.encRow M.leafEnc (row.map M.ext.toModel)) =
          Array.ofFn fun k : Fin P.queries =>
            #[P.encRow (P.commitRowTensor W Mopen (tensorCoordMulti sys.fri shape arities)
              (modelProofMulti M.toFieldModel sys.fri shape proof.openingProof)
              (msgM 0) rT βM (idxM k) k i)] := by
        refine Array.ext (by simp [P, modelParamsMulti]) fun k hk1 hk2 => ?_
        have hkP : k < P.queries := by rw [Array.size_map, Array.size_ofFn] at hk1; exact hk1
        simp only [Array.getElem_map, Array.getElem_ofFn]
        have hqr := rows_queryResultTensorMulti M.toFieldModel sys.fri shape arities
          (M.wellFormed sys.fri shape htwo) (scheduleOfShape_pos hcap)
          (scheduleOfShape_sum_le hcap) hfs hag ⟨k, hkP⟩ (hok_all ⟨k, hkP⟩) hi
        have hmap1 : ∀ (x : Array EF),
            Array.map (fun row => Compiled.encRow M.leafEnc (Array.map M.ext.toModel row)) #[x] =
              #[Compiled.encRow M.leafEnc (Array.map M.ext.toModel x)] := fun x => by simp
        rw [hmap1]
        exact congrArg (fun x => #[Compiled.encRow M.leafEnc x]) hqr
      have hpaths_eq : Array.ofFn
            ((modelProofMulti M.toFieldModel sys.fri shape proof.openingProof).commitPaths i) =
          o.openingProof := by
        refine Array.ext (by simp [hpathsSz]) fun t h1 h2 => ?_
        simp only [Array.getElem_ofFn, modelProofMulti, ho']
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some]
      have hver_i : Merkle.verifyOpenings (hasherOf fFS₂) (msgM (i + 1)).commitRoot
          (P.commitDims i)
          (Array.ofFn fun k : Fin P.queries => idxM k >>> P.cum (i + 1))
          (Array.ofFn fun k : Fin P.queries =>
            #[P.encRow (P.commitRowTensor W Mopen (tensorCoordMulti sys.fri shape arities)
              (modelProofMulti M.toFieldModel sys.fri shape proof.openingProof)
              (msgM 0) rT βM (idxM k) k i)])
          (Array.ofFn ((modelProofMulti M.toFieldModel sys.fri shape proof.openingProof).commitPaths i)) =
          true := hverCom₂ i hiP
      rw [hroot_eq, ← hdims_eq, hidx_eq, ← hrows_eq, hpaths_eq] at hver_i
      have hrows_simp :
          (Array.ofFn (n := sys.fri.numQueries) fun t =>
            #[(((Array.ofFn fun k : Fin sys.fri.numQueries =>
                queryResultTensorMulti (F := F) sys.fri shape arities
                  (claimPoints (openingClaims sys proof ζ)) (claimValues (openingClaims sys proof ζ))
                  proof.openingProof ch k.val).map (·.rows)).getD t.val []).getD i #[]]) =
          (Array.ofFn (n := sys.fri.numQueries) fun k =>
            #[(queryResultTensorMulti (F := F) sys.fri shape arities
                (claimPoints (openingClaims sys proof ζ)) (claimValues (openingClaims sys proof ζ))
                proof.openingProof ch k.val).rows.getD i #[]]) := by
        congr 1; funext t; simp only [Exec.Checks.getD_map_ofFn]
      dsimp only [merkleMmcs]
      rw [hrows_simp]
      exact (Exec.Checks.verifyOpenings_friHasher M.toFieldModel (hasherOf fFS₂) _ _ _ _ _).trans
        hver_i
    · next hne => exact absurd ho (hne root o hroot)
  · exact absurd hi1 (by simp)

omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Helper 1: `lookupChallenges` and `mainChallenges` congruence + derived transcript facts. -/
private theorem lookupAndMain_congr_single
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (inPaths comPaths : Array (Array (List D_dig))) (m0 : RawMsg F EF D_dig)
    {R : ℕ}
    (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) (4 + (R + 2)))
    (htl₁ : t = fsTranscriptA (spongeToFS s₀ f₁)
      (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 []) (4 + (R + 2)))
    (htl₂ : t = fsTranscriptA (spongeToFS s₀ f₂)
      (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 []) (4 + (R + 2))) :
    let fFS₁ := spongeToFS s₀ f₁
    let fFS₂ := spongeToFS s₀ f₂
    let next0 := nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width)
      M sys (pproof.withPaths #[] #[]) m0 []
    let ms₁ := fun j => next0 j (fsTranscriptA fFS₁ next0 j)
    let proof := pproof.withPaths inPaths comPaths
    let lc₁ := lookupChallenges (uChallengerTensor fFS₁ M.toFieldModel)
      ((uChallengerTensor fFS₁ M.toFieldModel).observeAll UStateTensor.init m0)
    let lc₂ := lookupChallenges (uChallengerTensor fFS₂ M.toFieldModel)
      ((uChallengerTensor fFS₂ M.toFieldModel).observeAll UStateTensor.init m0)
    let mc₁ := mainChallenges (uChallengerTensor fFS₁ M.toFieldModel) lc₁.2.2 proof
    let mc₂ := mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) lc₁.2.2 proof
    lc₁ = lc₂ ∧ mc₁ = mc₂ ∧
      mc₁.zeta = Function.surjInv M.surj (answer fFS₁ ms₁ 3).field ∧
      mc₁.zeta = rep M (tFieldAt (chalsOf t) 3) ∧
      UAtTensor ms₁ mc₁.state 3 (ms₁ 3) true 1 0 ∧
      (∀ j < 4 + (R + 2), tAnsAt (chalsOf t) j = answer fFS₁ ms₁ j) ∧
      (∀ j < 4 + (R + 2), answer fFS₁ ms₁ j = answer fFS₂ ms₁ j) ∧
      (∀ j, tLastField (fsTranscriptA fFS₁ next0 (j + 1)) = (answer fFS₁ ms₁ j).field) := by
  set fFS₁ := spongeToFS s₀ f₁
  set fFS₂ := spongeToFS s₀ f₂
  set next0 := nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width)
    M sys (pproof.withPaths #[] #[]) m0 []
  set ms₁ := fun j => next0 j (fsTranscriptA fFS₁ next0 j)
  let proof := pproof.withPaths inPaths comPaths
  have a0₁ : UAtTensor ms₁ ((uChallengerTensor fFS₁ M.toFieldModel).observeAll UStateTensor.init m0)
      0 m0 false 0 0 := UAtTensor.init.observeAll fFS₁ M.toFieldModel m0
  have hβ0₁ := (UAtTensor.sampleExt_zero fFS₁ M.toFieldModel a0₁).1
  obtain ⟨_, hγ₁, hs₁⟩ := lookupChallenges_ufreeTensor M fFS₁ m0 (ms := ms₁) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0₁.symm)
  have htr_eq : fsTranscriptA fFS₁ next0 (4 + (R + 2)) =
      fsTranscriptA fFS₂ next0 (4 + (R + 2)) := htl₁.symm.trans htl₂
  obtain ⟨_, _, hans_ms1⟩ := answer_eq_of_fsTranscriptA_eq_s htr_eq
  have hlast₁ : ∀ j, tLastField (fsTranscriptA fFS₁ next0 (j + 1)) = (answer fFS₁ ms₁ j).field :=
    fun j => by
      show UTensorAns.field (fFS₁ (.chal (fsTranscriptA fFS₁ next0 j)
          (next0 j (fsTranscriptA fFS₁ next0 j)))) =
        UTensorAns.field (fFS₁ (.chal (fsTranscript fFS₁ ms₁ j)
          (next0 j (fsTranscriptA fFS₁ next0 j))))
      rw [← fsTranscriptA_eq_fsTranscript]
  have hta : ∀ j < 4 + (R + 2), tAnsAt (chalsOf t) j = answer fFS₁ ms₁ j := by
    have hlen_ch : ∀ {n : ℕ}
        (tr : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) n),
        (chalsOf tr).length = n := by
      intro n tr; induction tr with
      | nil => rfl
      | snoc _ _ _ ih => show (chalsOf _ ++ [_]).length = _; rw [List.length_append, ih, List.length_singleton]
    have hch_at : ∀ n (k : ℕ), k < n →
        tAnsAt (chalsOf (fsTranscript fFS₁ ms₁ n)) k = answer fFS₁ ms₁ k := by
      intro n; induction n with
      | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
      | succ n ih =>
        intro k hk
        show ((chalsOf (fsTranscript fFS₁ ms₁ n) ++ [answer fFS₁ ms₁ n])[k]?).getD _ = answer fFS₁ ms₁ k
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hEq
        · rw [List.getElem?_append_left (by rw [hlen_ch]; exact hlt)]; exact ih k hlt
        · subst hEq
          have heq := List.getElem?_concat_length (l := chalsOf (fsTranscript fFS₁ ms₁ k))
            (a := answer fFS₁ ms₁ k)
          rw [hlen_ch] at heq; rw [heq]; rfl
    intro j hj
    rw [htl₁, fsTranscriptA_eq_fsTranscript fFS₁ next0 _]
    exact hch_at _ j hj
  have hlc_eq : lookupChallenges (uChallengerTensor fFS₁ M.toFieldModel)
      ((uChallengerTensor fFS₁ M.toFieldModel).observeAll UStateTensor.init m0) =
    lookupChallenges (uChallengerTensor fFS₂ M.toFieldModel)
      ((uChallengerTensor fFS₂ M.toFieldModel).observeAll UStateTensor.init m0) := by
    have hobs : (uChallengerTensor fFS₁ M.toFieldModel).observeAll UStateTensor.init m0 =
        (uChallengerTensor fFS₂ M.toFieldModel).observeAll UStateTensor.init m0 := rfl
    have hse0 := uChallengerTensor_sampleExt_congr_s M.toFieldModel a0₁ (hans_ms1 0 (by omega))
    rw [hobs] at hse0
    have a0' := (a0₁.sampleExt_zero fFS₂ M.toFieldModel).2
    have hobs1 : (uChallengerTensor fFS₁ M.toFieldModel).observe
          ((uChallengerTensor fFS₂ M.toFieldModel).sampleExt
            ((uChallengerTensor fFS₂ M.toFieldModel).observeAll UStateTensor.init m0)).2
          (.ext ((uChallengerTensor fFS₂ M.toFieldModel).sampleExt
            ((uChallengerTensor fFS₂ M.toFieldModel).observeAll UStateTensor.init m0)).1) =
        (uChallengerTensor fFS₂ M.toFieldModel).observe
          ((uChallengerTensor fFS₂ M.toFieldModel).sampleExt
            ((uChallengerTensor fFS₂ M.toFieldModel).observeAll UStateTensor.init m0)).2
          (.ext ((uChallengerTensor fFS₂ M.toFieldModel).sampleExt
            ((uChallengerTensor fFS₂ M.toFieldModel).observeAll UStateTensor.init m0)).1) := rfl
    have a1 : UAtTensor ms₁ ((uChallengerTensor fFS₂ M.toFieldModel).observe
        ((uChallengerTensor fFS₂ M.toFieldModel).sampleExt
          ((uChallengerTensor fFS₂ M.toFieldModel).observeAll UStateTensor.init m0)).2
        (.ext ((uChallengerTensor fFS₂ M.toFieldModel).sampleExt
          ((uChallengerTensor fFS₂ M.toFieldModel).observeAll UStateTensor.init m0)).1))
        1 (ms₁ 1) false 0 0 := by
      have h1' := a0'.observe_next fFS₂ M.toFieldModel
        (.ext ((uChallengerTensor fFS₂ M.toFieldModel).sampleExt
          ((uChallengerTensor fFS₂ M.toFieldModel).observeAll UStateTensor.init m0)).1)
      have hms1_eq : ms₁ 1 = [.ext ((uChallengerTensor fFS₂ M.toFieldModel).sampleExt
          ((uChallengerTensor fFS₂ M.toFieldModel).observeAll UStateTensor.init m0)).1] := by
        rw [← hse0, ← hobs]
        exact congrArg (fun x => [Observation.ext x]) hβ0₁.symm
      rw [← hms1_eq] at h1'
      exact h1'
    have hse1 := uChallengerTensor_sampleExt_congr_s M.toFieldModel a1 (hans_ms1 1 (by omega))
    dsimp only [lookupChallenges]
    rw [hobs, hse0, hobs1, hse1]
    rfl
  set lc := lookupChallenges (uChallengerTensor fFS₁ M.toFieldModel)
    ((uChallengerTensor fFS₁ M.toFieldModel).observeAll UStateTensor.init m0)
  have h2₁ : ms₁ 2 = .ext lc.2.1 :: ([] ++ secondMessage proof) := by
    show Observation.ext (rep M (tLastField (fsTranscriptA fFS₁ next0 2))) ::
      ([] ++ secondMessage (pproof.withPaths #[] #[])) = _
    dsimp only [Stark.rep]
    rw [hlast₁ 1, ← hγ₁]; rfl
  have ha2 : UAtTensor ms₁ ((uChallengerTensor fFS₁ M.toFieldModel).observeAll lc.2.2
      (secondMessage proof)) 2 (ms₁ 2) false 0 0 := by
    rw [h2₁]; exact hs₁.observeAll fFS₁ M.toFieldModel _
  obtain ⟨_, ha2'⟩ := ha2.sampleExt_zero fFS₁ M.toFieldModel
  have ha3 : UAtTensor ms₁ ((uChallengerTensor fFS₁ M.toFieldModel).observe
      ((uChallengerTensor fFS₁ M.toFieldModel).sampleExt
        ((uChallengerTensor fFS₁ M.toFieldModel).observeAll lc.2.2 (secondMessage proof))).2
      (.digest proof.quotientCommit)) 3 (ms₁ 3) false 0 0 :=
    ha2'.observe_next fFS₁ M.toFieldModel _
  obtain ⟨hζ₁, ha3'⟩ := ha3.sampleExt_zero fFS₁ M.toFieldModel
  have hmc_eq : mainChallenges (uChallengerTensor fFS₁ M.toFieldModel) lc.2.2 proof =
      mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) lc.2.2 proof := by
    have hobs2 : (uChallengerTensor fFS₁ M.toFieldModel).observeAll lc.2.2 (secondMessage proof) =
        (uChallengerTensor fFS₂ M.toFieldModel).observeAll lc.2.2 (secondMessage proof) := rfl
    have hse2 := uChallengerTensor_sampleExt_congr_s M.toFieldModel ha2 (hans_ms1 2 (by omega))
    rw [hobs2] at hse2
    have hobs3 : (uChallengerTensor fFS₁ M.toFieldModel).observe
          ((uChallengerTensor fFS₂ M.toFieldModel).sampleExt
            ((uChallengerTensor fFS₂ M.toFieldModel).observeAll lc.2.2 (secondMessage proof))).2
          (.digest proof.quotientCommit) =
        (uChallengerTensor fFS₂ M.toFieldModel).observe
          ((uChallengerTensor fFS₂ M.toFieldModel).sampleExt
            ((uChallengerTensor fFS₂ M.toFieldModel).observeAll lc.2.2 (secondMessage proof))).2
          (.digest proof.quotientCommit) := rfl
    have ha3_2 : UAtTensor ms₁ ((uChallengerTensor fFS₂ M.toFieldModel).observe
        ((uChallengerTensor fFS₂ M.toFieldModel).sampleExt
          ((uChallengerTensor fFS₂ M.toFieldModel).observeAll lc.2.2 (secondMessage proof))).2
        (.digest proof.quotientCommit)) 3 (ms₁ 3) false 0 0 := by
      rw [← hse2, ← hobs2]; exact ha3
    have hse3 := uChallengerTensor_sampleExt_congr_s M.toFieldModel ha3_2 (hans_ms1 3 (by omega))
    dsimp only [mainChallenges]
    rw [hobs2, hse2, hobs3, hse3]
  have hζ_t : (mainChallenges (uChallengerTensor fFS₁ M.toFieldModel) lc.2.2 proof).zeta =
      rep M (tFieldAt (chalsOf t) 3) := by
    dsimp only [mainChallenges]
    show _ = rep M (tAnsAt (chalsOf t) 3).field
    rw [hζ₁, hta 3 (by omega)]; rfl
  exact ⟨hlc_eq, hmc_eq, hζ₁, hζ_t, ha3', hta, hans_ms1, hlast₁⟩

omit [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Helper 2a: an accepted `shapeOk` + `widthsUniform` proof has nonempty `claimValues`. -/
private theorem claimValues_ne_nil_single
    (M : StarkModel F EF K) (sys : System F D_dig)
    {IP CP : Type} (proof : Proof F EF D_dig IP CP) (ζ : EF)
    (hshape : Stark.shapeOk sys proof = true)
    (hwu : widthsUniform (openingClaims sys proof ζ) = true) :
    (claimValues (openingClaims sys proof ζ)).toList.map
      (Observation.ext (F := F) (D := D_dig)) ≠ [] := by
  let shape := starkShape sys M.extData.d proof.active proof.logDegrees
  have hsh : claimShape (openingClaims sys proof ζ) = shape := by
    rw [claimShape_openingClaims sys proof hshape ζ, ← M.degree_eq]
  have hact_ne : ¬ (activeIndices proof.active).isEmpty := by
    have h := hshape
    simp only [Stark.shapeOk, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact Bool.eq_false_iff.mp h.1.1.1.1.1.1.1.1.1.2
  intro h0
  have hsz0 : (claimValues (openingClaims sys proof ζ)).size = 0 := by
    have h1 := congrArg List.length (List.map_eq_nil_iff.mp h0)
    simpa using h1
  have hsz_eq := claimValues_size_eq_of_widthsUniform_s hwu
  rw [hsz0, hsh] at hsz_eq
  cases hact : activeIndices proof.active with
  | nil => rw [hact] at hact_ne; simp at hact_ne
  | cons ci rest =>
    have hpos_q : 0 < (sys.circuits.getD ci default).quotientDegree * M.extData.d :=
      Nat.mul_pos (Nat.pos_of_isPowerOfTwo (Nat.isPowerOfTwo_nextPowerOfTwo _)) M.extData.d_pos
    have hmem_ms : MatrixShape.mk (proof.logDegrees.getD 0 0)
        ((sys.circuits.getD ci default).quotientDegree * M.extData.d) 1 ∈ shape.flatten := by
      refine List.mem_flatten.mpr ⟨traceShapes (activeIndices proof.active) proof.logDegrees
          (fun c => (sys.circuits.getD c default).quotientDegree * M.extData.d) 1, ?_, ?_⟩
      · unfold shape starkShape
        exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · rw [hact]; unfold traceShapes; simp [List.zipIdx_cons]
    have hle_sum : 1 * ((sys.circuits.getD ci default).quotientDegree * M.extData.d) ≤
        (shape.flatten.map fun ms => ms.numPoints * ms.width).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨_, hmem_ms, rfl⟩)
    omega

attribute [local irreducible] levelClaims in
omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Helper 2b: `transcriptFromTensorMulti` congruence + `UAtTensor` at round 4. -/
private theorem transcript_eq_single
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (inPaths comPaths : Array (Array (List D_dig))) (m0 : RawMsg F EF D_dig)
    (hshape : Stark.shapeOk sys pproof = true)
    (ζ : EF) (st : UStateTensor F EF D_dig) :
    let fFS₁ := spongeToFS s₀ f₁
    let fFS₂ := spongeToFS s₀ f₂
    let next0 := nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width)
      M sys (pproof.withPaths #[] #[]) m0 []
    let ms₁ := fun j => next0 j (fsTranscriptA fFS₁ next0 j)
    let proof := pproof.withPaths inPaths comPaths
    let shape := starkShape sys M.extData.d pproof.active pproof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let claims := openingClaims sys proof ζ
    let ch₁ := transcriptFromTensorMulti (uChallengerTensor fFS₁ M.toFieldModel) st
      sys.fri shape arities (claimValues claims) proof.openingProof
    let ch₂ := transcriptFromTensorMulti (uChallengerTensor fFS₂ M.toFieldModel) st
      sys.fri shape arities (claimValues claims) proof.openingProof
    ζ = Function.surjInv M.surj (answer fFS₁ ms₁ 3).field →
    UAtTensor ms₁ st 3 (ms₁ 3) true 1 0 →
    (∀ j < 4 + (arities.length + 2), answer fFS₁ ms₁ j = answer fFS₂ ms₁ j) →
    (∀ j, tLastField (fsTranscriptA fFS₁ next0 (j + 1)) = (answer fFS₁ ms₁ j).field) →
    widthsUniform claims = true →
    Fri.shapeOkMultiArity (F := F) arities sys.fri shape (claims.map (·.commitment))
      (claimPoints claims) (claimValues claims) proof.openingProof = true →
    ch₁ = ch₂ ∧
      UAtTensor ms₁ ((uChallengerTensor fFS₁ M.toFieldModel).observeAll st
        ((claimValues claims).toList.map (Observation.ext (F := F) (D := D_dig))))
        4 (ms₁ 4) false 0 0 ∧
      0 < tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup shape) ∧
      (∀ i < arities.length,
        ms₁ (4 + 1 + i) = .digest (proof.openingProof.commitPhaseCommits.getD i default) ::
          (if sys.fri.commitPowBits = 0 then []
            else [.base (proof.openingProof.commitPowWitnesses.getD i 0)])) ∧
      ms₁ (4 + 1 + arities.length) =
        finalMessageMulti arities proof.openingProof.finalPoly ++
          (if sys.fri.queryPowBits = 0 then [] else [.base proof.openingProof.queryPowWitness]) ∧
      proof.openingProof.finalPoly.size ≠ 0 := by
  intro fFS₁ fFS₂ next0 ms₁ proof shape arities claims ch₁ ch₂
    hζ_val ha3' hans_ms1 hlast₁ hwu₁ hfs
  have hshapeP : Stark.shapeOk sys proof = true := hshape
  have hact_ne : ¬ (activeIndices proof.active).isEmpty := by
    have h := hshapeP
    simp only [Stark.shapeOk, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact Bool.eq_false_iff.mp h.1.1.1.1.1.1.1.1.1.2
  have hcv_ne : (claimValues claims).toList.map (Observation.ext (F := F) (D := D_dig)) ≠ [] :=
    claimValues_ne_nil_single M sys proof ζ hshapeP hwu₁
  have ha4_0 := ha3'.observeAll_next fFS₁ M.toFieldModel hcv_ne
  have hms4 : ms₁ 4 = (claimValues claims).toList.map (Observation.ext (F := F) (D := D_dig)) := by
    show (claimValues (openingClaims sys (pproof.withPaths #[] #[])
      (rep M (tLastField (fsTranscriptA fFS₁ next0 4))))).toList.map _ = _
    dsimp only [Stark.rep]
    rw [hlast₁ 3, ← hζ_val]; rfl
  have ha4 : UAtTensor ms₁ ((uChallengerTensor fFS₁ M.toFieldModel).observeAll st
      ((claimValues claims).toList.map (Observation.ext (F := F) (D := D_dig))))
      4 (ms₁ 4) false 0 0 :=
    ⟨ha4_0.round, ha4_0.hist, ha4_0.cur.trans hms4.symm, ha4_0.squeezed, ha4_0.nfields, ha4_0.nbits⟩
  have hpos : 0 < tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup shape) :=
    pos_tensorChallenges_starkShape sys M.extData.d hact_ne proof.logDegrees
  have hfinal : proof.openingProof.finalPoly.size ≠ 0 := by
    have hfs' := hfs
    simp only [Fri.shapeOkMultiArity, Bool.and_eq_true, beq_iff_eq] at hfs'
    rw [hfs'.1.1.2]; exact (Nat.two_pow_pos _).ne'
  have hmC : ∀ i < arities.length,
      ms₁ (4 + 1 + i) = .digest (proof.openingProof.commitPhaseCommits.getD i default) ::
        (if sys.fri.commitPowBits = 0 then []
          else [.base (proof.openingProof.commitPowWitnesses.getD i 0)]) := by
    intro i hi
    rw [show 4 + 1 + i = i + 5 by omega]
    show messagesMulti sys.fri arities #[] #[] #[] (pproof.withPaths #[] #[]).openingProof (i + 1) = _
    rw [messagesMulti, ite_eq_right (Nat.succ_ne_zero i), ite_eq_left (Nat.succ_le_of_lt hi),
      Nat.add_sub_cancel]; rfl
  have hmF : ms₁ (4 + 1 + arities.length) =
      finalMessageMulti arities proof.openingProof.finalPoly ++
        (if sys.fri.queryPowBits = 0 then [] else [.base proof.openingProof.queryPowWitness]) := by
    rw [show 4 + 1 + arities.length = arities.length + 5 by omega]
    show messagesMulti sys.fri arities #[] #[] #[] (pproof.withPaths #[] #[]).openingProof
      (arities.length + 1) = _
    rw [messagesMulti, ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.not_succ_le_self _)]; rfl
  have hch_eq : ch₁ = ch₂ :=
    uChallengerTensor_transcriptTailMulti_congr_s M.toFieldModel sys.fri shape arities
      proof.openingProof 4 ha4 hpos hmC hmF hfinal
      (fun j hj => hans_ms1 (4 + j) (by omega))
  exact ⟨hch_eq, ha4, hpos, hmC, hmF, hfinal⟩

omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Helper 2c: `AgreesTensorMulti` from round-4 `UAtTensor` (with abstract `ms₁` so the kernel
never unfolds `nextMsgTensorMulti` or `fsTranscriptA`). -/
private theorem agrees_tensorMulti_single
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    {f₁ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (proof : Proof F EF D_dig (Array (List D_dig)) (Array (List D_dig)))
    (ζ : EF) (st : UStateTensor F EF D_dig) (ms₁ : ℕ → RawMsg F EF D_dig) :
    let fFS₁ := spongeToFS s₀ f₁
    let shape := starkShape sys M.extData.d proof.active proof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let claims := openingClaims sys proof ζ
    let ch₁ := transcriptFromTensorMulti (uChallengerTensor fFS₁ M.toFieldModel) st
      sys.fri shape arities (claimValues claims) proof.openingProof
    ∀ (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) (4 + (arities.length + 2))),
      (∀ j < 4 + (arities.length + 2), tAnsAt (chalsOf t) j = answer fFS₁ ms₁ j) →
      UAtTensor ms₁ ((uChallengerTensor fFS₁ M.toFieldModel).observeAll st
        ((claimValues claims).toList.map (Observation.ext (F := F) (D := D_dig))))
        4 (ms₁ 4) false 0 0 →
      0 < tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup shape) →
      (∀ i < arities.length,
        ms₁ (4 + 1 + i) = .digest (proof.openingProof.commitPhaseCommits.getD i default) ::
          (if sys.fri.commitPowBits = 0 then []
            else [.base (proof.openingProof.commitPowWitnesses.getD i 0)])) →
      ms₁ (4 + 1 + arities.length) =
        finalMessageMulti arities proof.openingProof.finalPoly ++
          (if sys.fri.queryPowBits = 0 then [] else [.base proof.openingProof.queryPowWitness]) →
      proof.openingProof.finalPoly.size ≠ 0 →
      AgreesTensorMulti M.toFieldModel sys.fri shape arities (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) proof.openingProof ch₁
        (fun j => viewMulti M.toFieldModel sys.fri shape arities
          (messagesMulti sys.fri arities (claims.map (·.commitment))
            (claimPoints claims) (claimValues claims) proof.openingProof j))
        (tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
          (tAnsAt (chalsOf t) 4))
        (fun i => if i < arities.length then tFieldAt (chalsOf t) (5 + i) else 0)
        (fun k => (tAnsAt (chalsOf t) (5 + arities.length)).bits
          (k.val + if sys.fri.queryPowBits = 0 then 0 else 1)
          (logMaxHeight sys.fri.logBlowup shape)) := by
  intro fFS₁ shape arities claims ch₁ t hta ha4 hpos hmC hmF hfinal
  obtain ⟨tcol, topen, tcolW, topenW, tβ, _, tidx⟩ :=
    transcriptTailTensorMulti_ufreeTensor fFS₁ M.toFieldModel sys.fri shape arities
      proof.openingProof 4 ha4 hpos hmC hmF hfinal
  change ch₁.schedule.colChallenges = _ at tcol
  change ch₁.schedule.openChallenges = _ at topen
  change ch₁.betas = _ at tβ
  change ch₁.indices = _ at tidx
  have hcolSz : ch₁.schedule.colChallenges.size = tensorNumChallenges (maxWidth shape) := by
    rw [tcol, List.size_toArray, List.length_map, List.length_range]
  have hopenSz : ch₁.schedule.openChallenges.size =
      tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup shape) := by
    rw [topen, List.size_toArray, List.length_map, List.length_range]
  refine
    { msg := fun _ _ => rfl
      colSize := hcolSz
      openSize := hopenSz
      colWeights := tcolW
      openWeights := topenW
      colChals := fun b => ?_
      openChals := fun b => ?_
      beta := fun i hi => ?_
      index := fun k => ?_ }
  · dsimp only [tensorChalOfAns]
    rw [hta 4 (by omega)]
    have hlt : b.val < ch₁.schedule.colChallenges.size := by rw [hcolSz]; exact b.isLt
    have hg : ch₁.schedule.colChallenges[b.val]'hlt =
        Function.surjInv M.surj ((answer fFS₁ ms₁ 4).fieldAt b.val) := by
      have := Transcript.getD_map_range (fun k =>
        Function.surjInv M.surj ((answer fFS₁ ms₁ 4).fieldAt k))
        (tensorNumChallenges (maxWidth shape)) b.val 0
      rw [ite_eq_left b.isLt] at this
      rw [← this, ← tcol, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hg, Function.surjInv_eq M.surj]
  · dsimp only [tensorChalOfAns]
    rw [hta 4 (by omega)]
    have hlt : b.val < ch₁.schedule.openChallenges.size := by rw [hopenSz]; exact b.isLt
    have hg : ch₁.schedule.openChallenges[b.val]'hlt =
        Function.surjInv M.surj ((answer fFS₁ ms₁ 4).fieldAt
          (tensorNumChallenges (maxWidth shape) + b.val)) := by
      have := Transcript.getD_map_range (fun k =>
        Function.surjInv M.surj ((answer fFS₁ ms₁ 4).fieldAt
          (tensorNumChallenges (maxWidth shape) + k)))
        (tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup shape)) b.val 0
      rw [ite_eq_left b.isLt] at this
      rw [← this, ← topen, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hg, Function.surjInv_eq M.surj]
  · rw [ite_eq_left hi, tFieldAt, hta (5 + i) (by omega), tβ,
      Transcript.getD_map_range, ite_eq_left hi, Function.surjInv_eq M.surj]
  · rw [hta (5 + arities.length) (by omega), tidx, Transcript.getD_map_range,
      ite_eq_left k.isLt]

/-- Opaque-to-unification wrapper around `(P.verifyWithTensor ...).run g` so `levelClaims` is
elaborated ONCE instead of re-checked across congruence helpers. -/
private noncomputable def singleVerMultiRun
    (M : StarkModel F EF K) (sys : System F D_dig) (hcap : 0 < sys.fri.maxLogArity)
    (proof : Proof F EF D_dig (Array (List D_dig)) (Array (List D_dig)))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F))
    (msgM : ℕ → Compiled.Msg K D_dig (starkShape sys M.extData.d proof.active proof.logDegrees).length)
    (rT : TensorChal K (maxWidth (starkShape sys M.extData.d proof.active proof.logDegrees))
      (maxOpeningsPerHeight sys.fri.logBlowup (starkShape sys M.extData.d proof.active proof.logDegrees)))
    (βM : ℕ → K) (idxM : Fin sys.fri.numQueries → ℕ)
    (g : ∀ x, MerkleAnswer Empty (fun _ => PUnit) K D_dig x) : Bool :=
  let shape := starkShape sys M.extData.d proof.active proof.logDegrees
  let arities := scheduleOfShape sys.fri shape
  let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit)
    (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
    (tensorCoordMulti sys.fri shape arities)
    (modelProofMulti M.toFieldModel sys.fri shape proof.openingProof)
    msgM rT βM idxM).run g

omit [DecidableEq F] [DecidableEq EF] in
/-- Helper 3a: `verifyWithTensorMulti = true` implies `singleVerMultiRun = true`. -/
private theorem singleVerMultiRun_of_verifyWithTensorMulti
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (hcap : 0 < sys.fri.maxLogArity)
    {f : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (proof : Proof F EF D_dig (Array (List D_dig)) (Array (List D_dig)))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F))
    (ζ : EF) (ch : TensorChallenges EF) :
    let fFS := spongeToFS s₀ f
    let shape := starkShape sys M.extData.d proof.active proof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let claims := openingClaims sys proof ζ
    let msgM : ℕ → Compiled.Msg K D_dig shape.length := fun j =>
      viewMulti M.toFieldModel sys.fri shape arities
        (messagesMulti sys.fri arities (claims.map (·.commitment))
          (claimPoints claims) (claimValues claims) proof.openingProof j)
    ∀ (rT : TensorChal K W Mopen) (βM : ℕ → K) (idxM : Fin sys.fri.numQueries → ℕ),
      Fri.shapeOkMultiArity (F := F) arities sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) proof.openingProof = true →
      AgreesTensorMulti M.toFieldModel sys.fri shape arities (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) proof.openingProof ch msgM rT βM idxM →
      verifyWithTensorMulti
        (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS))) sys.fri shape arities
        (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
        proof.openingProof ch = true →
      singleVerMultiRun M sys hcap proof htwo msgM rT βM idxM (Cryptix.CertiFRI.Sponge.projHashFun f) = true := by
  intro fFS shape arities W Mopen claims msgM rT βM idxM hfs hag hvt
  let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  obtain ⟨_, hmc⟩ := modelChecksTensorMulti_of_verifyWithTensorMulti M.toFieldModel sys.fri
    shape arities (M.wellFormed sys.fri shape htwo) (scheduleOfShape_pos hcap)
    (scheduleOfShape_sum_le hcap) (hasherOf fFS) hfs hag hvt
  have hmc' : modelChecksTensorMulti P W Mopen (tensorCoordMulti sys.fri shape arities)
      (hasherOf (Cryptix.CertiFRI.Sponge.projHashFun f))
      (modelProofMulti M.toFieldModel sys.fri shape proof.openingProof) msgM rT βM idxM = true := by
    rw [← hasherOf_spongeToFS s₀ f]
    exact hmc
  exact (P.run_verifyWithTensor _ _ _ (Cryptix.CertiFRI.Sponge.projHashFun f) _ _ _ _ _).trans hmc'

omit [DecidableEq F] [DecidableEq EF] in
/-- Helper 3b: transfer `verifyWithTensorMulti` on an UNPRUNED `merkleMmcs` proof from `f₁` to `f₂`
given `singleVerMultiRun ... f₂ = true`. -/
private theorem verifyWithTensorMulti_congr_single
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (hcap : 0 < sys.fri.maxLogArity)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (proof : Proof F EF D_dig (Array (List D_dig)) (Array (List D_dig)))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F))
    (ζ : EF) (ch : TensorChallenges EF) :
    let fFS₁ := spongeToFS s₀ f₁
    let fFS₂ := spongeToFS s₀ f₂
    let shape := starkShape sys M.extData.d proof.active proof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let claims := openingClaims sys proof ζ
    let msgM : ℕ → Compiled.Msg K D_dig shape.length := fun j =>
      viewMulti M.toFieldModel sys.fri shape arities
        (messagesMulti sys.fri arities (claims.map (·.commitment))
          (claimPoints claims) (claimValues claims) proof.openingProof j)
    ∀ (rT : TensorChal K W Mopen) (βM : ℕ → K) (idxM : Fin sys.fri.numQueries → ℕ),
      Fri.shapeOkMultiArity (F := F) arities sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) proof.openingProof = true →
      AgreesTensorMulti M.toFieldModel sys.fri shape arities (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) proof.openingProof ch msgM rT βM idxM →
      singleVerMultiRun M sys hcap proof htwo msgM rT βM idxM (Cryptix.CertiFRI.Sponge.projHashFun f₂) = true →
      verifyWithTensorMulti
        (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri shape arities
        (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
        proof.openingProof ch = true →
      verifyWithTensorMulti
        (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₂))) sys.fri shape arities
        (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
        proof.openingProof ch = true := by
  intro fFS₁ fFS₂ shape arities W Mopen claims msgM rT βM idxM hfs hag hverRun₂ hvt₁
  have hsp := hvt₁
  unfold verifyWithTensorMulti at hsp ⊢
  simp only [Bool.and_eq_true] at hsp ⊢
  obtain ⟨⟨⟨⟨⟨hpow, hidxSz⟩, hidxLt⟩, hin₁⟩, hqOk⟩, hcom₁⟩ := hsp
  have hok_all : ∀ k : Fin sys.fri.numQueries,
      (queryResultTensorMulti (F := F) sys.fri shape arities (claimPoints claims)
        (claimValues claims) proof.openingProof ch k.val).ok = true := fun k => by
    have h := Array.all_eq_true.mp hqOk k.val (by rw [Array.size_ofFn]; exact k.isLt)
    rwa [Array.getElem_ofFn] at h
  have hhash₂ : hasherOf (Cryptix.CertiFRI.Sponge.projHashFun f₂) = hasherOf fFS₂ :=
    (hasherOf_spongeToFS s₀ f₂).symm
  refine ⟨⟨⟨⟨⟨hpow, hidxSz⟩, hidxLt⟩, ?_⟩, hqOk⟩, ?_⟩
  · exact inputChecks_merkle_congr_single s₀ M sys hcap proof htwo ζ ch idxM (msgM 0) rfl
      (fun k => hag.index k) hin₁
      (fun b => by rw [← hhash₂]; exact verifyWithTensor_multi_input_of_run_s hverRun₂ b)
  · exact commitChecksMulti_merkle_congr_single s₀ M sys hcap proof htwo ζ ch rT βM idxM
      msgM (fun _ => rfl) hfs hag hok_all hcom₁
      (fun i hi => by rw [← hhash₂]; exact verifyWithTensor_multi_commit_of_run_s hverRun₂ i hi)

omit [DecidableEq F] [DecidableEq EF] in
/-- Helper 3c: transfer `checkAfterChallengesTensorMultiArity` on an unpruned `proof` from `f₁`
to `f₂` given equal lookup/main/FRI challenges, `AgreesTensorMulti`, and equal `singleVerMultiRun`
(isolated from `nextMsgTensorMulti`/`fsTranscriptA` for fast kernel checking). -/
private theorem checkAfterChallenges_step2_single
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (hcap : 0 < sys.fri.maxLogArity)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (proof : Proof F EF D_dig (Array (List D_dig)) (Array (List D_dig)))
    (hshape : Stark.shapeOk sys proof = true)
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F))
    (lc₁ lc₂ : EF × EF × UStateTensor F EF D_dig) (acc : EF) :
    let fFS₁ := spongeToFS s₀ f₁
    let fFS₂ := spongeToFS s₀ f₂
    let shape := starkShape sys M.extData.d proof.active proof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let mc := mainChallenges (uChallengerTensor fFS₁ M.toFieldModel) lc₁.2.2 proof
    let claims := openingClaims sys proof mc.zeta
    let ch := transcriptFromTensorMulti (uChallengerTensor fFS₁ M.toFieldModel) mc.state
      sys.fri shape arities (claimValues claims) proof.openingProof
    let msgM := fun j => viewMulti M.toFieldModel sys.fri shape arities
      (messagesMulti sys.fri arities (claims.map (·.commitment)) (claimPoints claims)
        (claimValues claims) proof.openingProof j)
    ∀ (rT : TensorChal K (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape))
      (βM : ℕ → K) (idxM : Fin sys.fri.numQueries → ℕ),
      lc₁ = lc₂ →
      mc = mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) lc₁.2.2 proof →
      ch = transcriptFromTensorMulti (uChallengerTensor fFS₂ M.toFieldModel) mc.state
        sys.fri shape arities (claimValues claims) proof.openingProof →
      AgreesTensorMulti M.toFieldModel sys.fri shape arities (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) proof.openingProof ch msgM rT βM idxM →
      singleVerMultiRun M sys hcap proof htwo msgM rT βM idxM (Cryptix.CertiFRI.Sponge.projHashFun f₁) =
        singleVerMultiRun M sys hcap proof htwo msgM rT βM idxM (Cryptix.CertiFRI.Sponge.projHashFun f₂) →
      checkAfterChallengesTensorMultiArity
        (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁)))
        (uChallengerTensor fFS₁ M.toFieldModel) sys proof lc₁.2.2 lc₁.1 lc₁.2.1 acc = true →
      checkAfterChallengesTensorMultiArity
        (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₂)))
        (uChallengerTensor fFS₂ M.toFieldModel) sys proof lc₂.2.2 lc₂.1 lc₂.2.1 acc = true := by
  intro fFS₁ fFS₂ shape arities mc claims ch msgM rT βM idxM hlc_eq hmc_eq hch_eq hag hverEq' hcheckUnp₁
  have hsh : claimShape claims = shape := by
    rw [claimShape_openingClaims sys proof hshape mc.zeta, ← M.degree_eq]
  have hcheck1' := hcheckUnp₁
  simp only [checkAfterChallengesTensorMultiArity, Bool.and_eq_true,
    verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity,
    verifyFromTensorWithSchedule] at hcheck1'
  obtain ⟨⟨⟨hzetaOk₁, htcap₁⟩, ⟨hwu₁, hfs₁, hvt₁⟩⟩, hcons₁⟩ := hcheck1'
  have hfs : Fri.shapeOkMultiArity (F := F) arities sys.fri shape
      (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
      proof.openingProof = true := by
    have haux : ∀ sh, sh = shape →
        Fri.shapeOkMultiArity (F := F) (scheduleOfShape sys.fri sh) sys.fri sh
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
          proof.openingProof = true →
        Fri.shapeOkMultiArity (F := F) arities sys.fri shape
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
          proof.openingProof = true := by rintro _ rfl h; exact h
    exact haux (claimShape claims) hsh hfs₁
  have hvt₁_sh : verifyWithTensorMulti
      (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
      (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri shape arities
      (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
      proof.openingProof ch = true := by
    have haux : ∀ sh, sh = shape →
        verifyWithTensorMulti
          (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
          (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri sh
          (scheduleOfShape sys.fri sh) (claims.map (·.commitment)) (claimPoints claims)
          (claimValues claims) proof.openingProof
          (transcriptFromTensorMulti (uChallengerTensor fFS₁ M.toFieldModel) mc.state sys.fri
            sh (scheduleOfShape sys.fri sh) (claimValues claims) proof.openingProof) = true →
        verifyWithTensorMulti
          (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
          (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri shape arities
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
          proof.openingProof ch = true := by rintro _ rfl h; exact h
    exact haux (claimShape claims) hsh hvt₁
  have hverRun₁ := singleVerMultiRun_of_verifyWithTensorMulti s₀ M sys hcap proof htwo mc.zeta ch
    rT βM idxM hfs hag hvt₁_sh
  have hvt₂_sh := verifyWithTensorMulti_congr_single s₀ M sys hcap proof htwo mc.zeta ch
    rT βM idxM hfs hag (hverEq'.symm.trans hverRun₁) hvt₁_sh
  have hlc_aux : ∀ lc', lc₁ = lc' →
      checkAfterChallengesTensorMultiArity
        (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₂)))
        (uChallengerTensor fFS₂ M.toFieldModel) sys proof lc₁.2.2 lc₁.1 lc₁.2.1 acc = true →
      checkAfterChallengesTensorMultiArity
        (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₂)))
        (uChallengerTensor fFS₂ M.toFieldModel) sys proof lc'.2.2 lc'.1 lc'.2.1 acc = true := by
    rintro _ rfl h; exact h
  have hmc_aux : ∀ mc', mc = mc' →
      (zetaOk proof mc.zeta &&
        tensorCapOk sys.fri (claimShape (openingClaims sys proof mc.zeta)) &&
        verifyClaimsFromTensorMultiArity
          (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
          (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₂)))
          (uChallengerTensor fFS₂ M.toFieldModel) mc.state sys.fri
          (openingClaims sys proof mc.zeta) proof.openingProof &&
        constraintsOk sys proof lc₁.1 lc₁.2.1 acc mc.alpha mc.zeta) = true →
      (zetaOk proof mc'.zeta &&
        tensorCapOk sys.fri (claimShape (openingClaims sys proof mc'.zeta)) &&
        verifyClaimsFromTensorMultiArity
          (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
          (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₂)))
          (uChallengerTensor fFS₂ M.toFieldModel) mc'.state sys.fri
          (openingClaims sys proof mc'.zeta) proof.openingProof &&
        constraintsOk sys proof lc₁.1 lc₁.2.1 acc mc'.alpha mc'.zeta) = true := by
    rintro _ rfl h; exact h
  refine hlc_aux lc₂ hlc_eq ?_
  unfold checkAfterChallengesTensorMultiArity
  refine hmc_aux (mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) lc₁.2.2 proof) hmc_eq ?_
  simp only [Bool.and_eq_true, verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity,
    verifyFromTensorWithSchedule]
  refine ⟨⟨⟨hzetaOk₁, htcap₁⟩, hwu₁, hfs₁, ?_⟩, hcons₁⟩
  have haux : ∀ sh, sh = shape →
      verifyWithTensorMulti
        (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₂))) sys.fri shape arities
        (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
        proof.openingProof ch = true →
      verifyWithTensorMulti
        (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₂))) sys.fri sh
        (scheduleOfShape sys.fri sh) (claims.map (·.commitment)) (claimPoints claims)
        (claimValues claims) proof.openingProof
        (transcriptFromTensorMulti (uChallengerTensor fFS₂ M.toFieldModel) mc.state sys.fri
          sh (scheduleOfShape sys.fri sh) (claimValues claims) proof.openingProof) = true := by
    rintro _ rfl h; rwa [← hch_eq]
  exact haux (claimShape claims) hsh hvt₂_sh

omit [DecidableEq F] [DecidableEq EF] in
/-- **Clean unpruned single-proof transfer**: transfers `lookupChallenges` equality and
`checkAfterChallengesTensorMultiArity` on `pproof.withPaths inPaths comPaths` from `f₁` to `f₂`,
given matching derived transcripts `htl₁`/`htl₂` and equal `singleVerMultiRun` outcomes `hverEq`. -/
private theorem checkAfterChallenges_unpruned_congr_single
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (hcap : 0 < sys.fri.maxLogArity)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (inPaths comPaths : Array (Array (List D_dig))) (m0 : RawMsg F EF D_dig)
    (hshape : Stark.shapeOk sys pproof = true)
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d pproof.active pproof.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F)) :
    let fFS₁ := spongeToFS s₀ f₁
    let fFS₂ := spongeToFS s₀ f₂
    let proof := pproof.withPaths inPaths comPaths
    let shape := starkShape sys M.extData.d pproof.active pproof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let lc₁ := lookupChallenges (uChallengerTensor fFS₁ M.toFieldModel)
      ((uChallengerTensor fFS₁ M.toFieldModel).observeAll UStateTensor.init m0)
    let lc₂ := lookupChallenges (uChallengerTensor fFS₂ M.toFieldModel)
      ((uChallengerTensor fFS₂ M.toFieldModel).observeAll UStateTensor.init m0)
    ∀ (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) (4 + (arities.length + 2))),
      t = fsTranscriptA fFS₁ (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 []) (4 + (arities.length + 2)) →
      t = fsTranscriptA fFS₂ (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 []) (4 + (arities.length + 2)) →
      (let ζ := rep M (tFieldAt (chalsOf t) 3)
       let c := openingClaims sys proof ζ
       let msgM := fun j => viewMulti M.toFieldModel sys.fri shape arities
         (messagesMulti sys.fri arities (c.map (·.commitment)) (claimPoints c) (claimValues c)
           proof.openingProof j)
       let rT := tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
         (tAnsAt (chalsOf t) 4)
       let βM := fun i => if i < arities.length then tFieldAt (chalsOf t) (5 + i) else 0
       let idxM : Fin sys.fri.numQueries → ℕ := fun k => (tAnsAt (chalsOf t) (5 + arities.length)).bits
         (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) (logMaxHeight sys.fri.logBlowup shape)
       singleVerMultiRun M sys hcap proof htwo msgM rT βM idxM (Cryptix.CertiFRI.Sponge.projHashFun f₁) =
         singleVerMultiRun M sys hcap proof htwo msgM rT βM idxM (Cryptix.CertiFRI.Sponge.projHashFun f₂)) →
      ∀ (acc : EF),
        checkAfterChallengesTensorMultiArity
          (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
          (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁)))
          (uChallengerTensor fFS₁ M.toFieldModel) sys proof lc₁.2.2 lc₁.1 lc₁.2.1 acc = true →
        lc₁ = lc₂ ∧
          checkAfterChallengesTensorMultiArity
            (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
            (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₂)))
            (uChallengerTensor fFS₂ M.toFieldModel) sys proof lc₂.2.2 lc₂.1 lc₂.2.1 acc = true := by
  intro fFS₁ fFS₂ proof shape arities lc₁ lc₂ t htl₁ htl₂ hverEq acc hcheckUnp₁
  set mc := mainChallenges (uChallengerTensor fFS₁ M.toFieldModel) lc₁.2.2 proof
  set claims := openingClaims sys proof mc.zeta
  have hsh : claimShape claims = shape := by
    rw [claimShape_openingClaims sys proof hshape mc.zeta, ← M.degree_eq]; rfl
  have hcheck1' := hcheckUnp₁
  simp only [checkAfterChallengesTensorMultiArity, Bool.and_eq_true,
    verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity,
    verifyFromTensorWithSchedule] at hcheck1'
  obtain ⟨⟨⟨_, _⟩, ⟨hwu₁, hfs₁, _⟩⟩, _⟩ := hcheck1'
  have hfs : Fri.shapeOkMultiArity (F := F) arities sys.fri shape
      (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
      proof.openingProof = true := by
    have haux : ∀ sh, sh = shape →
        Fri.shapeOkMultiArity (F := F) (scheduleOfShape sys.fri sh) sys.fri sh
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
          proof.openingProof = true →
        Fri.shapeOkMultiArity (F := F) arities sys.fri shape
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
          proof.openingProof = true := by rintro _ rfl h; exact h
    exact haux (claimShape claims) hsh hfs₁
  obtain ⟨hlc_eq, hmc_eq, hζ_val, hζ_t, ha3', hta, hans_ms1, hlast₁⟩ :=
    lookupAndMain_congr_single s₀ M sys pproof inPaths comPaths m0 t htl₁ htl₂
  obtain ⟨hch_eq, ha4, hpos, hmC, hmF, hfinal⟩ :=
    transcript_eq_single s₀ M sys pproof inPaths comPaths m0 hshape
      mc.zeta mc.state hζ_val ha3' hans_ms1 hlast₁ hwu₁ hfs
  have hag := agrees_tensorMulti_single s₀ M sys proof mc.zeta mc.state _ t hta ha4 hpos hmC hmF hfinal
  let rT := tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
    (tAnsAt (chalsOf t) 4)
  let βM : ℕ → K := fun i => if i < arities.length then tFieldAt (chalsOf t) (5 + i) else 0
  let idxM : Fin sys.fri.numQueries → ℕ := fun k => (tAnsAt (chalsOf t) (5 + arities.length)).bits
    (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) (logMaxHeight sys.fri.logBlowup shape)
  have hverEq' :
      singleVerMultiRun M sys hcap proof htwo
        (fun j => viewMulti M.toFieldModel sys.fri shape arities
          (messagesMulti sys.fri arities (claims.map (·.commitment)) (claimPoints claims)
            (claimValues claims) proof.openingProof j))
        rT βM idxM (Cryptix.CertiFRI.Sponge.projHashFun f₁) =
      singleVerMultiRun M sys hcap proof htwo
        (fun j => viewMulti M.toFieldModel sys.fri shape arities
          (messagesMulti sys.fri arities (claims.map (·.commitment)) (claimPoints claims)
            (claimValues claims) proof.openingProof j))
        rT βM idxM (Cryptix.CertiFRI.Sponge.projHashFun f₂) := by
    have haux : ∀ z : EF, mc.zeta = z →
        singleVerMultiRun M sys hcap proof htwo
          (fun j => viewMulti M.toFieldModel sys.fri shape arities
            (messagesMulti sys.fri arities ((openingClaims sys proof z).map (·.commitment))
              (claimPoints (openingClaims sys proof z))
              (claimValues (openingClaims sys proof z)) proof.openingProof j))
          rT βM idxM (Cryptix.CertiFRI.Sponge.projHashFun f₁) =
        singleVerMultiRun M sys hcap proof htwo
          (fun j => viewMulti M.toFieldModel sys.fri shape arities
            (messagesMulti sys.fri arities ((openingClaims sys proof z).map (·.commitment))
              (claimPoints (openingClaims sys proof z))
              (claimValues (openingClaims sys proof z)) proof.openingProof j))
          rT βM idxM (Cryptix.CertiFRI.Sponge.projHashFun f₂) →
        singleVerMultiRun M sys hcap proof htwo
          (fun j => viewMulti M.toFieldModel sys.fri shape arities
            (messagesMulti sys.fri arities (claims.map (·.commitment)) (claimPoints claims)
              (claimValues claims) proof.openingProof j))
          rT βM idxM (Cryptix.CertiFRI.Sponge.projHashFun f₁) =
        singleVerMultiRun M sys hcap proof htwo
          (fun j => viewMulti M.toFieldModel sys.fri shape arities
            (messagesMulti sys.fri arities (claims.map (·.commitment)) (claimPoints claims)
              (claimValues claims) proof.openingProof j))
          rT βM idxM (Cryptix.CertiFRI.Sponge.projHashFun f₂) := by
      intro z hz h; rw [← hz] at h; exact h
    exact haux _ hζ_t hverEq
  exact ⟨hlc_eq, checkAfterChallenges_step2_single s₀ M sys hcap proof hshape htwo lc₁ lc₂ acc
    rT βM idxM hlc_eq hmc_eq hch_eq hag hverEq' hcheckUnp₁⟩

end UnprunedSingleCongr

/-! ## 3. Concrete-Bridge Unconditional Standard-QRO Soundness (1-Shard Single Proofs) -/

section SingleWitnessAndRbr

variable {F EF D_dig K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

omit [DecidableEq F] [DecidableEq EF] in
/-- Extract `SingleShardSoundJ` from `¬ ShardCFailJ`, round-0/1 non-vanishing of `balPoly` on
every unbalanced `w01` tuple, and the verifier's residual check. -/
private theorem singleShardSoundJ_of_good_and_bal_single {InputProof CommitProof : Type}
    (M : StarkModel F EF K) (sys : System F D_dig) (θ : ℝ)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    {com : Compiled.Committed K D_dig} {pre : BatchPreamble F D_dig} {hdr : ShardHeader F D_dig}
    {proof : Proof F EF D_dig InputProof CommitProof}
    (hshape : Stark.shapeOk sys proof = true)
    (hact : hdr.active = proof.active) (hst1 : hdr.stage1Commit = proof.stage1Commit)
    (hlog : hdr.logDegrees = proof.logDegrees)
    (β γ : EF)
    (hclaims : (claimsAccumulator β γ hdr.claims).1 = true)
    (hmsgs : (messagesAccumulator β γ
      (pre.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true)
    (hsumZero : M.ext.toModel (messagesAccumulator β γ
        (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 +
      M.ext.toModel (Stark.residual proof) = 0)
    (hgood : ¬ ShardCFailJ M sys θ com proof.active proof.logDegrees proof.stage1Commit
      proof.stage2Commit proof.quotientCommit (M.ext.toModel β) (M.ext.toModel γ)
      (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
      (proof.intermediateAccumulators.map M.ext.toModel))
    (hbal : ∀ U : ShardTuple sys hdr.active w01 K,
      InShardBall M sys com hdr.active hdr.logDegrees hdr.stage1Commit default default θ w01 U →
      ¬ Balanced (allTupleItems M sys pre hdr U) →
      ((balPoly (allTupleItems M sys pre hdr U)).eval (Polynomial.C (M.ext.toModel β))).eval
        (M.ext.toModel γ) ≠ 0) :
    SingleShardSoundJ M sys θ com pre hdr proof.stage2Commit proof.quotientCommit
      (M.ext.toModel β) (M.ext.toModel γ)
      (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
      (proof.intermediateAccumulators.map M.ext.toModel) := by
  obtain ⟨act, st1, logs, claims⟩ := hdr
  dsimp only at hact hst1 hlog hclaims hbal ⊢
  subst hact hst1 hlog
  unfold ShardCFailJ at hgood
  push Not at hgood
  obtain ⟨V, hVball, hVok⟩ := hgood
  refine ⟨V, hVball, hVok, ?_⟩
  set U := projShard01 sys V
  have hUball0 : InShardBall M sys com proof.active proof.logDegrees proof.stage1Commit
      proof.stage2Commit proof.quotientCommit θ w01 U :=
    inShardBall_projShardLE (W₁ := w01) (W₂ := w12) (fun c => by unfold w01 w12; omega) hVball
  have hUball : InShardBall M sys com proof.active proof.logDegrees proof.stage1Commit
      default default θ w01 U :=
    (inShardBall01_congr rfl (fun _ _ => rfl)).mp hUball0
  by_contra hnb
  obtain ⟨hne, hsum⟩ := of_eval_balPoly_ne_zero (hbal U hUball hnb)
  have hres := toModel_residual_of_shardTupleWith (qlog := Stark.quotientLog) (M := M) (sys := sys)
    (hdr := ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩)
    hplain h2 hshape rfl rfl htwo hclaims V hVok
    (fun it hit => hne it (by rw [allTupleItems]; exact List.mem_append_left _ hit))
  have hm : M.ext.toModel (messagesAccumulator β γ
      (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 =
      lookupSum (M.ext.toModel β) (M.ext.toModel γ)
        (pre.messages.toList.map fun m =>
          (M.base.toModel m.multiplicity, m.args.toList.map M.base.toModel)) :=
    (messagesAccumulator_model M _ _ _ hmsgs).2.trans (congrArg _ List.map_map)
  refine hsum ?_
  rw [allTupleItems, lookupSum_append, ← hres, ← hm, add_comm]
  exact hsumZero

/-- Helper: extract a 1-shard witness from `checkAfterChallenges_unpruned_congr_single` +
`shard_goodTensorMultiSpongeJ1_of_derive_verify` on `fD` inside a good log `l'`. -/
private theorem single_witness_of_goodLog_and_outcome
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (hcap : 0 < sys.fri.maxLogArity)
    (θ : ℝ) (B : Bounds)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {l' : Log (STAnsSponge F EF D_dig K fslots slots width)}
    (hgood : GoodLogSponge
      (sdoomedTensorMultiJ1L M sys hcap (singleVariant sys B) θ B)
      s₀ (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l')
    {fH fD : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (hfD : ∀ x y, l'.dlookup x = some y → fD x = y)
    (a : SAttemptPruned F EF D_dig)
    {l₀ l_ver : Log (STAnsSponge F EF D_dig K fslots slots width)}
    {b : Bool}
    (hout_ver : Outcome (shardCompTensorMultiPrunedSponge s₀ M sys hcap B a.proof
      (firstMessage sys a.proof a.claims) []) l₀ b l_ver)
    (hlH : ∀ q v, l_ver.dlookup q = some v → fH q = v)
    (hlD : ∀ q v, l_ver.dlookup q = some v → l'.dlookup q = some v)
    (haccH : verifyTensorMultiArityPrunedSpongeAccepts s₀ M sys fH a = true)
    (hcov : CoveredPruned B a) :
    PreOk sys B a.preamble ∧
      Stark.shapeOk sys a.proof = true ∧
      ∃ (β γ acc0 : K) (accs : Array K),
        SingleShardSoundJ M sys θ (M.baseRows (spongeCommittedRow l'))
          a.preamble ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩
          a.proof.stage2Commit a.proof.quotientCommit β γ acc0 accs := by
  have hlD_fD : ∀ q v, l_ver.dlookup q = some v → fD q = v := fun q v hqv =>
    hfD q v (hlD q v hqv)
  set fFSH := spongeToFS s₀ fH
  set fFSD := spongeToFS s₀ fD
  set m0 := firstMessage sys a.proof a.claims
  have haccH' := haccH
  simp only [verifyTensorMultiArityPrunedSpongeAccepts, verifyTensorMultiArityPrunedAccepts,
    Stark.verifyTensorMultiArity, Bool.and_eq_true] at haccH'
  obtain ⟨⟨hshape, hres⟩, hclaimsH, hcheckH⟩ := haccH'
  set next0 := nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width)
    M sys (a.proof.withPaths #[] #[]) m0 []
  set msH := fun j => next0 j (fsTranscriptA fFSH next0 j)
  have a0H : UAtTensor msH ((uChallengerTensor fFSH M.toFieldModel).observeAll
      UStateTensor.init m0) 0 m0 false 0 0 := UAtTensor.init.observeAll fFSH M.toFieldModel m0
  have hβ0H := (UAtTensor.sampleExt_zero fFSH M.toFieldModel a0H).1
  obtain ⟨_, hγH, hsH⟩ := lookupChallenges_ufreeTensor M fFSH m0 (ms := msH) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0H.symm)
  obtain ⟨htwo_p, inPaths, comPaths, hrestRunH, hcheckUnpH⟩ :=
    unprune_of_checkAfterChallengesTensorMultiArity_pruned M sys hcap fFSH a.proof m0 []
      hshape _ _ _ _ hγH hsH hcheckH
  let proof := a.proof.withPaths inPaths comPaths
  have hnextEq : nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width)
      M sys proof m0 [] = next0 := by
    funext j t; rcases j with _ | _ | _ | _ | _ | _ <;> rfl
  unfold shardCompTensorMultiPrunedSponge at hout_ver
  rw [dite_eq_left htwo_p, outcome_bind] at hout_ver
  obtain ⟨optD, l_d, hder_v, hrest1⟩ := hout_ver
  have hm0_dig : (digestsIn m0).length ≤ B.shards + 1 :=
    digestsIn_firstMessage_le (EF := EF) sys B hshards a.proof a.claims
  cases optD with
  | none =>
    obtain ⟨_, rfl⟩ := outcome_pure.mp hrest1
    exact absurd (outcome_deriveSpongeA_ne_none fH hder_v hlH
      (fun j _ => digestsIn_nextMsgTensorMulti_le M sys B _ m0 [] hm0_dig
        (fun _ ho => absurd ho List.not_mem_nil) j _)) False.elim
  | some p =>
    rcases p with ⟨sc, t⟩
    rw [outcome_bind] at hrest1
    obtain ⟨optR, l_r, hrestOut, hver_v⟩ := hrest1
    have hfl_d_H : ∀ x y, l_d.dlookup x = some y → fH x = y := fun x y hxy =>
      hlH x y (dlookup_of_prefix hxy (hrestOut.prefix.trans hver_v.prefix))
    have hfl_d_D : ∀ x y, l_d.dlookup x = some y → fD x = y := fun x y hxy =>
      hlD_fD x y (dlookup_of_prefix hxy (hrestOut.prefix.trans hver_v.prefix))
    have hfl_r_H : ∀ x y, l_r.dlookup x = some y → fH x = y := fun x y hxy =>
      hlH x y (dlookup_of_prefix hxy hver_v.prefix)
    have hrounds_le : (scheduleOfShape sys.fri
        (starkShape sys M.extData.d a.proof.active a.proof.logDegrees)).length ≤
        TwoAdicOps.twoAdicity (F := F) := by
      have hP := (modelParamsMulti M.toFieldModel sys.fri _ _
        (M.wellFormed sys.fri _ htwo_p) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds_le
      exact hP.trans htwo_p
    have hr_le : deriveSpongeQueries (starkSpongeDigCap B)
        (4 + ((scheduleOfShape sys.fri
          (starkShape sys M.extData.d a.proof.active a.proof.logDegrees)).length + 2)) ≤
        starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)) :=
      deriveSpongeQueries_mono _ (by omega)
    have htl₁ := (outcome_deriveSpongeA (l_fin := l_d)
      (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      fH hder_v hfl_d_H hr_le).2.2.1
    have htl₂ := (outcome_deriveSpongeA (l_fin := l_d)
      (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      fD hder_v hfl_d_D hr_le).2.2.1
    have hoptEq : optR = some (inPaths, comPaths) := by
      have h1 := hrestOut.run_eq hfl_r_H
      rw [run_restoreShardPathsMultiHashM s₀ M sys hcap fH a.proof htwo_p t, htl₁] at h1
      exact h1.symm.trans hrestRunH
    subst hoptEq
    have hverEq := by
      have h1 := hver_v.run_eq hlH
      have h2 := hver_v.run_eq hlD_fD
      rw [Cryptix.CertiFRI.Sponge.run_mapHashToSponge] at h1 h2
      exact h1.trans h2.symm
    obtain ⟨hlc_eq, hcheckUnpD⟩ :=
      checkAfterChallenges_unpruned_congr_single s₀ M sys hcap a.proof inPaths comPaths m0
        hshape htwo_p t htl₁ htl₂ hverEq _ hcheckUnpH
    have hclaimsD : (claimsAccumulator
        (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
          ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).1
        (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
          ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).2.1
        a.claims).1 = true := by
      rw [← hlc_eq]; exact hclaimsH
    have hcheckUnpD' : checkAfterChallengesTensorMultiArity
        (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFSD)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf fFSD)))
        (uChallengerTensor fFSD M.toFieldModel) sys proof
        (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
          ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).2.2
        (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
          ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).1
        (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
          ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).2.1
        (claimsAccumulator
          (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
            ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).1
          (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
            ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).2.1
          a.claims).2 = true := by
      rw [← hlc_eq] at hcheckUnpD ⊢; exact hcheckUnpD
    have hder : Outcome (deriveSpongeA s₀
        (nextMsgTensorMulti M sys proof m0 []) (starkSpongeDigCap B) _) l' (some (sc, t)) l' := by
      rw [hnextEq]
      exact outcome_of_dlookup_subset hder_v fun q v hqv =>
        hlD q v (dlookup_of_prefix hqv (hrestOut.prefix.trans hver_v.prefix))
    have hver : Outcome (mapHashToSponge _) l' b l' :=
      outcome_of_dlookup_subset hver_v fun q v hqv => hlD q v hqv
    have hhdr := headerOk_of_shapeOkS sys B hshape hcov.claims hcov.claim_len
    have hdec : (singleVariant (EF := EF) sys B).dec0 m0 = some a.preamble := by
      dsimp only [m0]
      rw [firstMessage_eq]
      exact singleVariant_dec0 M.base hN hcast hhdr
    have hpre : PreOk sys B a.preamble :=
      ⟨hshards, fun h hh => by rwa [List.mem_singleton.mp (Array.mem_toList_iff.mpr hh)],
        Nat.zero_le _, fun m hm => absurd hm (Array.not_mem_empty m)⟩
    have hdigs := digestsIn_firstMessage_eq (EF := EF) sys a.proof a.claims
    set next := nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width)
      M sys proof m0 []
    set ms := fun j => next j (fsTranscriptA fFSD next j)
    have a0 : UAtTensor ms ((uChallengerTensor fFSD M.toFieldModel).observeAll
        UStateTensor.init m0) 0 m0 false 0 0 :=
      UAtTensor.init.observeAll fFSD M.toFieldModel _
    have hβ0 := (UAtTensor.sampleExt_zero fFSD M.toFieldModel a0).1
    obtain ⟨hβ, hγ, hs⟩ := lookupChallenges_ufreeTensor M fFSD m0 (ms := ms) rfl
      (congrArg (fun x => [Observation.ext x]) hβ0.symm)
    obtain ⟨hgoodC, hbal⟩ := shard_goodTensorMultiSpongeJ1_of_derive_verify s₀ M sys hcap
      θ B (singleVariant sys B) hfixed hheightOk hlb hθρ hgood hfD proof m0 []
      (fun _ ho => absurd ho List.not_mem_nil) htwo_p hder (List.prefix_refl l') hver
      (List.prefix_refl l') hdec hpre
      (hdr := ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩)
      rfl rfl rfl rfl
      (by rw [hdigs]; exact List.mem_append_right _ List.mem_cons_self)
      (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
      hshape _ _ _ _ hβ hγ hs rfl hcheckUnpD'
    set lu := lookupOfTensorPruned M sys fFSD a
    have hsumZero : M.ext.toModel (messagesAccumulator lu.1 lu.2
        (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 +
        M.ext.toModel (Stark.residual a.proof) = 0 := by
      have hmsg0 : (messagesAccumulator lu.1 lu.2
          (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 = 0 := rfl
      rw [hmsg0, M.ext.map_zero, zero_add]
      exact ((M.ext.beq_iff _ _).mp hres).trans M.ext.map_zero
    refine ⟨hpre, hshape, M.ext.toModel lu.1, M.ext.toModel lu.2,
      M.ext.toModel (claimsAccumulator lu.1 lu.2 a.claims).2,
      a.proof.intermediateAccumulators.map M.ext.toModel, ?_⟩
    exact singleShardSoundJ_of_good_and_bal_single M sys θ hplain h2
      ((Nat.le_add_right _ _).trans htwo) hshape rfl rfl rfl
      lu.1 lu.2 hclaimsD rfl hsumZero hgoodC (hbal rfl)

omit [DecidableEq F] [DecidableEq EF] in
private theorem rbr_sdoomedTensorMultiJ1L_poly [Fintype K]
    (M : StarkModel F EF K) (sys : System F D_dig) (hcap : 0 < sys.fri.maxLogArity)
    (θ : ℝ) (B : Bounds)
    (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D_dig K) (hs : SupportedJ M sys v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti M sys hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 M sys B L εpcs i ≤ εmax) :
    RbrSound (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      (collapseDoomed (sdoomedTensorMultiJ1L (fslots := fslots) (slots := slots) (width := width)
        M sys hcap (singleVariant sys B) θ B))
      (fun _ => εmax) :=
  rbrSound_collapseDoomed h0
    (fun msgs _ hlen hd m =>
      (fractionLE_sdoomedTensorMultiJ1L hheightOk htwo hεpcs hθ0 hθ1 hgap hL hfslots hslots
        hcommit hquery hwidth hpcs hlen m hd).mono_right (hε msgs.length))
    (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))

omit [DecidableEq F] [DecidableEq EF] in
private theorem rbr_sdoomedTensorMultiJ1FamS_poly [Fintype K]
    (M : StarkModel F EF K) (sys : System F D_dig) (hcap : 0 < sys.fri.maxLogArity)
    (θ : ℝ) (B : Bounds)
    (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D_dig) (v : ShardView F EF D_dig K)
      (hs : SupportedJ M (sys.withFixedCommit d) v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri (v.shape M (sys.withFixedCommit d))))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M (sys.withFixedCommit d) hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 M sys B L εpcs i ≤ εmax) :
    RbrSound (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      (collapseDoomed (doomedAll (sdoomedTensorMultiJ1FamS (fslots := fslots) (slots := slots)
        (width := width) M sys hcap θ B)))
      (fun _ => εmax) :=
  rbrSound_collapseDoomed h0
    (hstep_doomedAll (keyedFamily_sdoomedTensorMultiJ1FamS (fslots := fslots) (slots := slots)
      (width := width) (EF := EF) M sys hcap θ B) h0
      fun d msgs _ hlen hd m =>
        (fractionLE_sdoomedTensorMultiJ1L (sys := sys.withFixedCommit d) hheightOk htwo hεpcs hθ0
          hθ1 hgap hL hfslots hslots hcommit hquery hwidth (hpcs d) hlen m hd).mono_right
          (hε msgs.length))
    (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))

omit [DecidableEq F] [DecidableEq EF] in
private theorem singleShardSoundJ_of_good_and_bal_singleWith {qlog : Stark.Circuit F → ℕ}
    {InputProof CommitProof : Type}
    (M : StarkModel F EF K) (sys : System F D_dig) (θ : ℝ)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    {com : Compiled.Committed K D_dig} {pre : BatchPreamble F D_dig} {hdr : ShardHeader F D_dig}
    {proof : Proof F EF D_dig InputProof CommitProof}
    (hshape : Stark.shapeOkWith qlog sys proof = true)
    (hact : hdr.active = proof.active) (hst1 : hdr.stage1Commit = proof.stage1Commit)
    (hlog : hdr.logDegrees = proof.logDegrees)
    (β γ : EF)
    (hclaims : (claimsAccumulator β γ hdr.claims).1 = true)
    (hmsgs : (messagesAccumulator β γ
      (pre.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true)
    (hsumZero : M.ext.toModel (messagesAccumulator β γ
        (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 +
      M.ext.toModel (Stark.residual proof) = 0)
    (hgood : ¬ ShardCFailJ M sys θ com proof.active proof.logDegrees proof.stage1Commit
      proof.stage2Commit proof.quotientCommit (M.ext.toModel β) (M.ext.toModel γ)
      (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
      (proof.intermediateAccumulators.map M.ext.toModel))
    (hbal : ∀ U : ShardTuple sys hdr.active w01 K,
      InShardBall M sys com hdr.active hdr.logDegrees hdr.stage1Commit default default θ w01 U →
      ¬ Balanced (allTupleItems M sys pre hdr U) →
      ((balPoly (allTupleItems M sys pre hdr U)).eval (Polynomial.C (M.ext.toModel β))).eval
        (M.ext.toModel γ) ≠ 0) :
    SingleShardSoundJ M sys θ com pre hdr proof.stage2Commit proof.quotientCommit
      (M.ext.toModel β) (M.ext.toModel γ)
      (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
      (proof.intermediateAccumulators.map M.ext.toModel) := by
  obtain ⟨act, st1, logs, claims⟩ := hdr
  dsimp only at hact hst1 hlog hclaims hbal ⊢
  subst hact hst1 hlog
  unfold ShardCFailJ at hgood
  push Not at hgood
  obtain ⟨V, hVball, hVok⟩ := hgood
  refine ⟨V, hVball, hVok, ?_⟩
  set U := projShard01 sys V
  have hUball0 : InShardBall M sys com proof.active proof.logDegrees proof.stage1Commit
      proof.stage2Commit proof.quotientCommit θ w01 U :=
    inShardBall_projShardLE (W₁ := w01) (W₂ := w12) (fun c => by unfold w01 w12; omega) hVball
  have hUball : InShardBall M sys com proof.active proof.logDegrees proof.stage1Commit
      default default θ w01 U :=
    (inShardBall01_congr rfl (fun _ _ => rfl)).mp hUball0
  by_contra hnb
  obtain ⟨hne, hsum⟩ := of_eval_balPoly_ne_zero (hbal U hUball hnb)
  have hres := toModel_residual_of_shardTupleWith (qlog := qlog) (M := M) (sys := sys)
    (hdr := ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩)
    hplain h2 hshape rfl rfl htwo hclaims V hVok
    (fun it hit => hne it (by rw [allTupleItems]; exact List.mem_append_left _ hit))
  have hm : M.ext.toModel (messagesAccumulator β γ
      (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 =
      lookupSum (M.ext.toModel β) (M.ext.toModel γ)
        (pre.messages.toList.map fun m =>
          (M.base.toModel m.multiplicity, m.args.toList.map M.base.toModel)) :=
    (messagesAccumulator_model M _ _ _ hmsgs).2.trans (congrArg _ List.map_map)
  refine hsum ?_
  rw [allTupleItems, lookupSum_append, ← hres, ← hm, add_comm]
  exact hsumZero

private theorem single_witness_of_goodLog_and_outcome_withCap
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (cap : ℕ)
    (hcap : 0 < sys.fri.maxLogArity)
    (θ : ℝ) (B : Bounds)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : (systemWithMaxLogDegree sys cap).HeightOk)
    (htwo : cap + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE (systemWithMaxLogDegree sys cap) B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {l' : Log (STAnsSponge F EF D_dig K fslots slots width)}
    (hgood : GoodLogSponge
      (sdoomedTensorMultiJ1LWith (qlog := fun _ => 0) M (systemWithMaxLogDegree sys cap)
        hcap (singleVariant (systemWithMaxLogDegree sys cap) B) θ B)
      s₀ (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l')
    {fH fD : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (hfD : ∀ x y, l'.dlookup x = some y → fD x = y)
    (a : SAttemptPruned F EF D_dig)
    {l₀ l_ver : Log (STAnsSponge F EF D_dig K fslots slots width)}
    {b : Bool}
    (hout_ver : Outcome (shardCompTensorMultiPrunedSponge s₀ M sys hcap B a.proof
      (firstMessage sys a.proof a.claims) []) l₀ b l_ver)
    (hlH : ∀ q v, l_ver.dlookup q = some v → fH q = v)
    (hlD : ∀ q v, l_ver.dlookup q = some v → l'.dlookup q = some v)
    (haccH : verifyTensorMultiArityPrunedSpongeAccepts s₀ M sys fH a = true)
    (hdegCap : ∀ d ∈ a.proof.logDegrees, d ≤ cap)
    (hcov : CoveredPruned B a) :
    let sysCap := systemWithMaxLogDegree sys cap
    PreOk sysCap B a.preamble ∧
      Stark.shapeOkWith (fun _ => 0) sysCap a.proof = true ∧
      ∃ (β γ acc0 : K) (accs : Array K),
        SingleShardSoundJ M sysCap θ (M.baseRows (spongeCommittedRow l'))
          a.preamble ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩
          a.proof.stage2Commit a.proof.quotientCommit β γ acc0 accs := by
  set sysCap := systemWithMaxLogDegree sys cap
  have hlD_fD : ∀ q v, l_ver.dlookup q = some v → fD q = v := fun q v hqv =>
    hfD q v (hlD q v hqv)
  set fFSH := spongeToFS s₀ fH
  set fFSD := spongeToFS s₀ fD
  set m0 := firstMessage sys a.proof a.claims
  have haccH' := haccH
  simp only [verifyTensorMultiArityPrunedSpongeAccepts, verifyTensorMultiArityPrunedAccepts,
    Stark.verifyTensorMultiArity, Bool.and_eq_true] at haccH'
  obtain ⟨⟨hshape_orig, hres⟩, hclaimsH, hcheckH⟩ := haccH'
  have hshape_weak : Stark.shapeOkWith (fun _ => 0) sysCap a.proof = true :=
    shapeOkWeak_withMaxLogDegree_of_shapeOk hshape_orig hdegCap
  set next0 := nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width)
    M sys (a.proof.withPaths #[] #[]) m0 []
  set msH := fun j => next0 j (fsTranscriptA fFSH next0 j)
  have a0H : UAtTensor msH ((uChallengerTensor fFSH M.toFieldModel).observeAll
      UStateTensor.init m0) 0 m0 false 0 0 :=
    UAtTensor.init.observeAll fFSH M.toFieldModel m0
  have hβ0H := (UAtTensor.sampleExt_zero fFSH M.toFieldModel a0H).1
  obtain ⟨_, hγH, hsH⟩ := lookupChallenges_ufreeTensor M fFSH m0 (ms := msH) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0H.symm)
  obtain ⟨htwo_p, inPaths, comPaths, hrestRunH, hcheckUnpH⟩ :=
    unprune_of_checkAfterChallengesTensorMultiArity_pruned M sys hcap fFSH a.proof m0 []
      hshape_orig _ _ _ _ hγH hsH hcheckH
  let proof := a.proof.withPaths inPaths comPaths
  have hnextEq : nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width)
      M sys proof m0 [] = next0 := by
    funext j t; rcases j with _ | _ | _ | _ | _ | _ <;> rfl
  unfold shardCompTensorMultiPrunedSponge at hout_ver
  rw [dite_eq_left htwo_p, outcome_bind] at hout_ver
  obtain ⟨optD, l_d, hder_v, hrest1⟩ := hout_ver
  have hm0_dig : (digestsIn m0).length ≤ B.shards + 1 :=
    digestsIn_firstMessage_le (EF := EF) sys B hshards a.proof a.claims
  cases optD with
  | none =>
    obtain ⟨_, rfl⟩ := outcome_pure.mp hrest1
    exact absurd (outcome_deriveSpongeA_ne_none fH hder_v hlH
      (fun j _ => digestsIn_nextMsgTensorMulti_le M sys B _ m0 [] hm0_dig
        (fun _ ho => absurd ho List.not_mem_nil) j _)) False.elim
  | some p =>
    rcases p with ⟨sc, t⟩
    rw [outcome_bind] at hrest1
    obtain ⟨optR, l_r, hrestOut, hver_v⟩ := hrest1
    have hfl_d_H : ∀ x y, l_d.dlookup x = some y → fH x = y := fun x y hxy =>
      hlH x y (dlookup_of_prefix hxy (hrestOut.prefix.trans hver_v.prefix))
    have hfl_d_D : ∀ x y, l_d.dlookup x = some y → fD x = y := fun x y hxy =>
      hlD_fD x y (dlookup_of_prefix hxy (hrestOut.prefix.trans hver_v.prefix))
    have hfl_r_H : ∀ x y, l_r.dlookup x = some y → fH x = y := fun x y hxy =>
      hlH x y (dlookup_of_prefix hxy hver_v.prefix)
    have hrounds_le : (scheduleOfShape sys.fri
        (starkShape sys M.extData.d a.proof.active a.proof.logDegrees)).length ≤
        TwoAdicOps.twoAdicity (F := F) := by
      have hP := (modelParamsMulti M.toFieldModel sys.fri _ _
        (M.wellFormed sys.fri _ htwo_p) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds_le
      exact hP.trans htwo_p
    have hr_le : deriveSpongeQueries (starkSpongeDigCap B)
        (4 + ((scheduleOfShape sys.fri
          (starkShape sys M.extData.d a.proof.active a.proof.logDegrees)).length + 2)) ≤
        starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)) :=
      deriveSpongeQueries_mono _ (by omega)
    have htl₁ := (outcome_deriveSpongeA (l_fin := l_d)
      (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      fH hder_v hfl_d_H hr_le).2.2.1
    have htl₂ := (outcome_deriveSpongeA (l_fin := l_d)
      (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      fD hder_v hfl_d_D hr_le).2.2.1
    have hoptEq : optR = some (inPaths, comPaths) := by
      have h1 := hrestOut.run_eq hfl_r_H
      rw [run_restoreShardPathsMultiHashM s₀ M sys hcap fH a.proof htwo_p t, htl₁] at h1
      exact h1.symm.trans hrestRunH
    subst hoptEq
    have hverEq := by
      have h1 := hver_v.run_eq hlH
      have h2 := hver_v.run_eq hlD_fD
      rw [Cryptix.CertiFRI.Sponge.run_mapHashToSponge] at h1 h2
      exact h1.trans h2.symm
    obtain ⟨hlc_eq, hcheckUnpD⟩ :=
      checkAfterChallenges_unpruned_congr_single s₀ M sys hcap a.proof inPaths comPaths m0
        hshape_orig htwo_p t htl₁ htl₂ hverEq _ hcheckUnpH
    have hclaimsD : (claimsAccumulator
        (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
          ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).1
        (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
          ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).2.1
        a.claims).1 = true := by
      rw [← hlc_eq]; exact hclaimsH
    have hcheckUnpD' : checkAfterChallengesTensorMultiArity
        (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFSD)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf fFSD)))
        (uChallengerTensor fFSD M.toFieldModel) sysCap proof
        (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
          ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).2.2
        (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
          ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).1
        (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
          ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).2.1
        (claimsAccumulator
          (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
            ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).1
          (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
            ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).2.1
          a.claims).2 = true := by
      dsimp only [sysCap]
      rw [← hlc_eq] at hcheckUnpD ⊢
      exact hcheckUnpD
    have hder : Outcome (deriveSpongeA s₀
        (nextMsgTensorMulti M sysCap proof m0 []) (starkSpongeDigCap B) _)
        l' (some (sc, t)) l' := by
      dsimp only [sysCap]
      rw [nextMsgTensorMulti_systemWithMaxLogDegree, hnextEq]
      exact outcome_of_dlookup_subset hder_v fun q v hqv =>
        hlD q v (dlookup_of_prefix hqv (hrestOut.prefix.trans hver_v.prefix))
    have hver : Outcome (mapHashToSponge _) l' b l' :=
      outcome_of_dlookup_subset hver_v fun q v hqv => hlD q v hqv
    have hhdr := headerOk_of_shapeOkSWith (qlog := fun _ => 0) sysCap B hshape_weak
      hcov.claims hcov.claim_len
    have hdec : (singleVariant (EF := EF) sysCap B).dec0 m0 = some a.preamble := by
      dsimp only [m0, sysCap]
      rw [← firstMessage_systemWithMaxLogDegree sys cap a.proof a.claims, firstMessage_eq]
      exact singleVariant_dec0 M.base hN hcast hhdr
    have hpre : PreOk sysCap B a.preamble :=
      ⟨hshards, fun h hh => by rwa [List.mem_singleton.mp (Array.mem_toList_iff.mpr hh)],
        Nat.zero_le _, fun m hm => absurd hm (Array.not_mem_empty m)⟩
    have hdigs : digestsIn m0 =
        (match sysCap.preprocessedCommit with | some c => [c] | none => []) ++
          [a.proof.stage1Commit] := by
      dsimp only [m0, sysCap]
      rw [← firstMessage_systemWithMaxLogDegree sys cap a.proof a.claims]
      have h := digestsIn_firstMessage_eq (EF := EF) (systemWithMaxLogDegree sys cap) a.proof a.claims
      cases hc : sys.preprocessedCommit <;>
        simpa [Option.toList, systemWithMaxLogDegree, hc] using h
    set next := nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width)
      M sysCap proof m0 []
    set ms := fun j => next j (fsTranscriptA fFSD next j)
    have a0 : UAtTensor ms ((uChallengerTensor fFSD M.toFieldModel).observeAll
        UStateTensor.init m0) 0 m0 false 0 0 :=
      UAtTensor.init.observeAll fFSD M.toFieldModel _
    have hβ0 := (UAtTensor.sampleExt_zero fFSD M.toFieldModel a0).1
    obtain ⟨hβ, hγ, hs⟩ := lookupChallenges_ufreeTensor M fFSD m0 (ms := ms) rfl
      (congrArg (fun x => [Observation.ext x]) hβ0.symm)
    obtain ⟨hgoodC, hbal⟩ := shard_goodTensorMultiSpongeJ1_of_derive_verifyWith
      (qlog := fun _ => 0) s₀ M sysCap hcap
      θ B (singleVariant sysCap B) hfixed hheightOk hlb hθρ hgood hfD proof m0 []
      (fun _ ho => absurd ho List.not_mem_nil) htwo_p hder (List.prefix_refl l') hver
      (List.prefix_refl l') hdec hpre
      (hdr := ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩)
      rfl rfl rfl rfl
      (by rw [hdigs]; exact List.mem_append_right _ List.mem_cons_self)
      (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
      hshape_weak _ _ _ _ hβ hγ hs rfl hcheckUnpD'
    set lu := lookupOfTensorPruned M sysCap fFSD a
    have hsumZero : M.ext.toModel (messagesAccumulator lu.1 lu.2
        (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 +
        M.ext.toModel (Stark.residual a.proof) = 0 := by
      have hmsg0 : (messagesAccumulator lu.1 lu.2
          (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 = 0 := rfl
      rw [hmsg0, M.ext.map_zero, zero_add]
      exact ((M.ext.beq_iff _ _).mp hres).trans M.ext.map_zero
    refine ⟨hpre, hshape_weak, M.ext.toModel lu.1, M.ext.toModel lu.2,
      M.ext.toModel (claimsAccumulator lu.1 lu.2 a.claims).2,
      a.proof.intermediateAccumulators.map M.ext.toModel, ?_⟩
    exact singleShardSoundJ_of_good_and_bal_singleWith (qlog := fun _ => 0) M sysCap θ
      hplain h2 (by change cap ≤ TwoAdicOps.twoAdicity (F := F); omega) hshape_weak rfl rfl rfl
      lu.1 lu.2 hclaimsD rfl hsumZero hgoodC (hbal rfl)

omit [DecidableEq F] [DecidableEq EF] in
private theorem rbr_sdoomedTensorMultiJ1FamSWith_poly {qlog : Stark.Circuit F → ℕ} [Fintype K]
    (M : StarkModel F EF K) (sys : System F D_dig) (hcap : 0 < sys.fri.maxLogArity)
    (θ : ℝ) (B : Bounds)
    (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D_dig) (v : ShardView F EF D_dig K)
      (hs : SupportedJ M (sys.withFixedCommit d) v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri (v.shape M (sys.withFixedCommit d))))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M (sys.withFixedCommit d) hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 M sys B L εpcs i ≤ εmax) :
    RbrSound (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      (collapseDoomed (doomedAll (sdoomedTensorMultiJ1FamSWith (qlog := qlog)
        (fslots := fslots) (slots := slots) (width := width) M sys hcap θ B)))
      (fun _ => εmax) :=
  rbrSound_collapseDoomed h0
    (hstep_doomedAll (keyedFamily_sdoomedTensorMultiJ1FamSWith (qlog := qlog)
      (fslots := fslots) (slots := slots) (width := width) (EF := EF) M sys hcap θ B) h0
      fun d msgs _ hlen hd m =>
        (fractionLE_sdoomedTensorMultiJ1LWith (qlog := qlog) (sys := sys.withFixedCommit d)
          hheightOk htwo hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit hquery hwidth (hpcs d)
          hlen m hd).mono_right (hε msgs.length))
    (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))

end SingleWitnessAndRbr

section TransparentOuterDomEngine

/-- **Dominating-domain multi-keygen Standard-QRO soundness for transparent 1-shard proofs
yielding `OneShardStatementHoldsFieldBase`** (with base-field coefficients, over ANY dominating
`(stepMax, chunkMax, rowMax)` and ANY multi-circuit `keygenComp` computing `sharedFixedRootH`). -/
theorem stdQro_verifySingleMulti_fixedKeygenFieldBase_dom_aux
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ) (B : BatchBounds)
    (hstepMax : starkSpongeMaxSteps B.toBounds 32 ≤ stepMax)
    (hchunkMax : singleSpongeChunkMax sys B.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_all : ℕ) (hNT_all : keygenComp.QueryBound NT_all)
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ 32)
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B.toBounds N) (hNp : N < Goldilocks.order)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : fslotsBound sys 3 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (hpcs : ∀ (d : Digest) (v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model)
      (hs : SupportedJ starkModel (sys.withFixedCommit d) v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri (v.shape starkModel (sys.withFixedCommit d))))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti starkModel (sys.withFixedCommit d) hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 starkModel sys B.toBounds L εpcs i ≤ εmax)
    (hT : fixedTraceOk sys T = true)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout k, IsUnitary (advU dout k))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : shardQueriesPrunedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      SAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d)
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
        CoveredPruned B.toBounds (attempt dout a) ∧
        ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt dout a).preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d)
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
          CoveredPruned B.toBounds (attempt dout a) ∧
          ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt dout a).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      32 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  intro NT
  set stepOwn := starkSpongeMaxSteps B.toBounds 32
  let bridge := concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
    stepMax chunkMax rowMax
  let encQuery := concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
    stepMax chunkMax rowMax
  let rootCompSponge : OracleComp
      (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Digest :=
    merkleRootComp spongeIface (fixedMats starkModel sys T)
  let verCompSponge : D_out →
      (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Bool :=
    fun dout a =>
      rootCompSponge.bind fun _ =>
        shardCompTensorMultiPrunedSponge s₀ starkModel (sys.withFixedCommit (projD dout)) hcap
          B.toBounds (attempt dout a).proof
          (firstMessage (sys.withFixedCommit (projD dout))
            (attempt dout a).proof (attempt dout a).claims) []
  let verComp : D_out →
      (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
        PinnedSpongeAns fslots slots width) Bool :=
    fun dout a => bridge.compileComp encQuery (verCompSponge dout a)
  have hVerQb : ∀ dout a, (verComp dout a).QueryBound (Nv + NT) := fun dout a => by
    have h1 : rootCompSponge.QueryBound NT := queryBound_merkleRootComp spongeIface _
    have h2 : (shardCompTensorMultiPrunedSponge (fslots := fslots) (slots := slots) (width := width)
        s₀ starkModel (sys.withFixedCommit (projD dout)) hcap B.toBounds (attempt dout a).proof
        (firstMessage (sys.withFixedCommit (projD dout))
          (attempt dout a).proof (attempt dout a).claims) []).QueryBound Nv :=
      (queryBound_shardCompTensorMultiPrunedSponge s₀ starkModel
        (sys.withFixedCommit (projD dout)) hcap B.toBounds _ _ _).mono hNv
    exact queryBound_compileComp bridge encQuery ((h1.bind fun _ => h2).mono (by omega))
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  have hNonemptyX : Nonempty (SharedSpongeQuery stepMax chunkMax rowMax) := by
    by_contra h
    have hemp : (Finset.univ : Finset (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))) = ∅ := by
      ext ⟨x, _⟩; exact False.elim (h ⟨x⟩)
    unfold IsUnitState sqNorm at hψ0
    rw [hemp, Finset.sum_empty] at hψ0; norm_num at hψ0
  let x0 : SharedSpongeQuery stepMax chunkMax rowMax := Classical.arbitrary _
  have hkeyed := keyedFamily_sdoomedTensorMultiJ1FamS (fslots := fslots) (slots := slots)
    (width := width) (EF := GoldilocksExt3) starkModel sys hcap θ B.toBounds
  let doomedFam := sdoomedTensorMultiJ1FamS (fslots := fslots) (slots := slots) (width := width)
    starkModel sys hcap θ B.toBounds
  let BadDB : (SharedSpongeQuery stepMax chunkMax rowMax →
      Option (PinnedSpongeAns fslots slots width)) → Prop :=
    DbHasSpongeBad bridge s₀ stepOwn (collapseDoomed (doomedAll doomedFam))
  have hrbr : RbrSound stepOwn (collapseDoomed (doomedAll doomedFam)) (fun _ => εmax) :=
    rbr_sdoomedTensorMultiJ1FamS_poly starkModel sys hcap θ B.toBounds hheightOk htwo hθ0 hθ1 hgap hL
      hεpcs h0 hfslots hslots hcommit hquery hwidth hpcs hε
  have hcardD : (Fintype.card Digest : ℝ) = (2 : ℝ) ^ 256 := by
    rw [Cryptix.CertiFRI.P3.card_digest]; norm_num
  have hBad : ∀ (W_co : Type) [Fintype W_co]
      (alg : QQueryAlgorithm
        (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_co))
        (SharedSpongeQuery stepMax chunkMax rowMax) (PinnedSpongeAns fslots slots width)),
      (∀ k, alg.oracleU k = compressedOracle (permOracleV pinnedOpY)) →
      measProb (fun s => BadDB s.2) (runAlg alg (NT_all + Q + (Nv + NT))) ≤
        32 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 2 * εmax +
          96 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 := by
    intro W_co _ alg halg
    have hco := compressed_oracle_sponge_bad_bound bridge
      (concreteSpongeBridge_hObs Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
        stepMax chunkMax rowMax)
      (concreteSpongeBridge_hExtract Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
        stepMax chunkMax rowMax)
      (s₀ := s₀) hrbr (fun _ _ => le_rfl) h0 (isUnitary_permOracleV pinnedOpY) alg halg
      (NT_all + Q + (Nv + NT))
    rw [hcardD] at hco
    have hq_eq : NT_all + Q + (Nv + NT) = Q + Nv + NT + NT_all := by omega
    rw [← hq_eq]; exact hco
  have hImp : ∀ (dout : D_out)
      (a : SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux))
      (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width)
      (D : SharedSpongeQuery stepMax chunkMax rowMax → Option (PinnedSpongeAns fslots slots width))
      (trX : Fin (Nv + NT) → Option (SharedSpongeQuery stepMax chunkMax rowMax))
      (trY : Fin (Nv + NT) → PinnedSpongeAns fslots slots width),
      dout = keygenComp.run H →
      (verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit (projD dout))
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
        CoveredPruned B.toBounds (attempt dout a) ∧
        ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt dout a).preamble) →
      (∀ k : Fin (Nv + NT), trX k = nextQueryAt (trYFun pinnedY0 trY) k.val (verComp dout a)) →
      (∀ (k : Fin (Nv + NT)) (x : SharedSpongeQuery stepMax chunkMax rowMax),
        trX k = some x → H x = trY k) →
      (∀ (k : Fin (Nv + NT)) (x : SharedSpongeQuery stepMax chunkMax rowMax),
        trX k = some x → D x = some (trY k)) →
      BadDB D := by
    intro dout a H D trX trY hd_eq ⟨haccH, hcov, hnot⟩ hTrNext hTrH hRec
    by_contra hnotBad
    set d := projD dout
    set sys' := sys.withFixedCommit d
    set sa := attempt dout a
    have hStep : ∀ k < Nv + NT, ∀ x,
        nextQueryAt (trYFun pinnedY0 trY) k (verComp dout a) = some x →
        trYFun pinnedY0 trY k = H x := by
      intro k hk x hq
      simp only [trYFun, hk, ↓reduceDIte]
      exact (hTrH ⟨k, hk⟩ x (by rw [hTrNext ⟨k, hk⟩]; exact hq)).symm
    obtain ⟨lX, houtX, hlX_H, hXTr⟩ :=
      exists_outcome_of_verTrace (hVerQb dout a) H (trYFun pinnedY0 trY) hStep
    have hlX_D : ∀ x y, lX.dlookup x = some y → D x = some y := by
      intro x y hxy
      obtain ⟨k, hk, hqk, hyk⟩ := hXTr x y hxy
      have htx : trX ⟨k, hk⟩ = some x := by rw [hTrNext ⟨k, hk⟩]; exact hqk
      have hy : trY ⟨k, hk⟩ = y := by simpa [trYFun, hk] using hyk
      rw [← hy]
      exact hRec ⟨k, hk⟩ x htx
    have hdom_root : CompInDomain encQuery rootCompSponge
        (sharedSpongeOracle stepMax chunkMax rowMax H) :=
      compInDomain_merkleRootComp_fixedMats starkModel sys T 3
        ((Nat.le_max_left _ _).trans hrowMax) _
    have hdom_sh : CompInDomain encQuery
        (shardCompTensorMultiPrunedSponge s₀ starkModel sys' hcap B.toBounds sa.proof
          (firstMessage sys' sa.proof sa.claims) [])
        (sharedSpongeOracle stepMax chunkMax rowMax H) :=
      compInDomain_concreteEncQuery_mono_shipped hstepMax hchunkMax hrowMax
        (compInDomain_shardCompMultiSingle_of_accepts s₀ starkModel sys' hcap B.toBounds
          (sharedSpongeOracle stepMax chunkMax rowMax H) sa haccH hcov)
    have hdom : CompInDomain encQuery (verCompSponge dout a)
        (sharedSpongeOracle stepMax chunkMax rowMax H) := by
      dsimp only [verCompSponge]
      rw [compInDomain_bind]
      exact ⟨hdom_root, hdom_sh⟩
    obtain ⟨l_ver, hout_ver, hlH_all, hlD_all⟩ :=
      outcome_of_compileComp_recorded bridge encQuery
        (concreteSpongeBridge_hEnc Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
          stepMax chunkMax rowMax)
        (concreteSpongeBridge_hObsSome Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
          stepMax chunkMax rowMax)
        houtX hlX_H hlX_D hdom
    obtain ⟨r_out, l_root, hroot_ver, hsh_ver⟩ := outcome_bind.mp hout_ver
    have hr_eq_d : r_out = d := by
      have hr1 := hroot_ver.run_eq fun q v hqv =>
        hlH_all q v (dlookup_of_prefix hqv hsh_ver.prefix)
      rw [run_merkleRootComp_eq] at hr1
      have hdg : d = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H := by
        dsimp only [d]; rw [hd_eq]; exact hkg_proj H
      rw [hdg, sharedFixedRootH, root_inputHasher_fixedMatsF]
      exact hr1.symm
    obtain ⟨l', _, hlu, _, hgood⟩ :=
      goodLogSponge_of_not_dbBad bridge (doomedAll doomedFam) s₀ stepOwn D hnotBad
    have hlD : ∀ q v, l_ver.dlookup q = some v → l'.dlookup q = some v := fun q v hqv => by
      rw [hlu q]; exact hlD_all q v hqv
    let f_D : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q :=
      fun q => ((bridge.dbLog D).dlookup q).getD
        (sharedSpongeOracle stepMax chunkMax rowMax H q)
    have hfD : ∀ q v, l'.dlookup q = some v → f_D q = v := fun q v h => by
      simp [f_D, ← hlu q, h]
    have hrootD : Outcome rootCompSponge l' r_out l' :=
      outcome_of_dlookup_subset hroot_ver fun q v hqv =>
        hlD q v (dlookup_of_prefix hqv hsh_ver.prefix)
    have hknown : TreeKnown l' d (fixedMats starkModel sys' T) :=
      hr_eq_d ▸ outcome_spongeMerkleRoot hrootD
    have hl_nocol : ¬ LogCollision spongeHashObs l' :=
      not_logCollision_sponge_of_not_jointHit hgood.2
    have hgood_d : GoodLogSponge (doomedFam d) s₀ stepOwn l' :=
      goodLogSponge_of_doomedAll hkeyed hgood d
    have hN' : BoundsLE sys' B.toBounds N :=
      ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
    obtain ⟨hpre', hshape, β, γ, acc0, accs, V, hVball, hVok, hVbal⟩ :=
      single_witness_of_goodLog_and_outcome s₀ starkModel sys' hcap θ B.toBounds hplain
        Fp3Model.two_ne_zero hfixed hheightOk htwo hshards hN' (Fp3Model.natCast_inj_le hNp)
        hlb hθρ hgood_d hfD sa hsh_ver hlH_all hlD haccH hcov
    have hhdr1 : sa.preamble.headers =
        #[⟨sa.proof.active, sa.proof.stage1Commit, sa.proof.logDegrees, sa.claims⟩] := rfl
    have hok' : HeaderOk sys' B.toBounds
        ⟨sa.proof.active, sa.proof.stage1Commit, sa.proof.logDegrees, sa.claims⟩ :=
      hpre'.header _ (by rw [hhdr1]; simp)
    have hpre : PreOk sys B.toBounds sa.preamble :=
      ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
        (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
        (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
    have htwoH : logMaxHeight sys'.fri.logBlowup
        (starkShape sys' starkModel.extData.d sa.proof.active sa.proof.logDegrees) ≤ 32 :=
      (logMaxHeight_le_of_headerOk (M := starkModel) (sys := sys') hheightOk hok').trans htwo
    exact hnot (oneShardStatementHoldsFieldBase_of_witness hpre hhdr1
      (fun i j => hVball.1 i j)
      (fun i hfix j hj => inShardBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl_nocol
        (heights_of_shapeOk hshape rfl rfl) htwoH hθ hVball i hfix j hj)
      hVok hVbal (inShardBall_coeff_mem_base (sys := sys') starkModel hVball htwoH hθ))
  exact stdQro_preKeygen_compressedOracle_bound keygenComp d0 NT_all hNT_all verComp
    pinnedOpY x0 pinnedY0 concreteOpY_y0 hAdvU hψ0 Q (Nv + NT)
    (fun dout a H =>
      verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit (projD dout))
        (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
      CoveredPruned B.toBounds (attempt dout a) ∧
      ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt dout a).preamble)
    BadDB hImp hBad


private theorem compactSingle_fieldPlainBase_event_imp {fslots slots width : ℕ}
    {P : Profile} {s₀ : Digest} {k : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {d₀ d : Digest}
    {f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q}
    {pubBytes pfBytes : ByteArray}
    (hw : k.wireOk = true)
    (hck_def : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).check = true)
    (hks : k.toSystem = some sys) (hroot : k.preprocessedCommit = some #[d₀])
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (htwo : sys.maxLogDegree ≤ 32)
    (haccC : verifyCompactSingleSpongeAccepts P s₀ f
      (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d)) pubBytes pfBytes = true)
    (hnotP : ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
      (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
        pubBytes pfBytes).preamble) :
    let att := compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
      pubBytes pfBytes
    verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) f att = true ∧
      CoveredPruned P.bounds.toBounds att ∧
      ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds att.preamble := by
  have hdec_d : decodeKey (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d)) =
      some (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d) :=
    Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw) hck_def d
  have hks_d : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d).toSystem = some (sys.withFixedCommit d) :=
    Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.toSystem_keyWith hks hroot d
  obtain ⟨_, _, _, hver, hcov, _⟩ := verifyCompactSingleSpongeAccepts_spec hdec_d hks_d haccC
  have hshape_eq : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d).compactShape =
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape :=
    compactShape_keyWith k d
  rw [hshape_eq] at hver hcov
  refine ⟨hver, hcov, fun hfield => hnotP ?_⟩
  set att := compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
    pubBytes pfBytes
  have hh := shardPairs_heights_of_singleAccepts_shipped hver
  have hshape : Stark.shapeOk (sys.withFixedCommit d) att.proof = true := by
    simp only [verifyTensorMultiArityPrunedSpongeAccepts,
      verifyTensorMultiArityPrunedAccepts, Stark.verifyTensorMultiArity,
      Bool.and_eq_true] at hver
    exact hver.1.1
  have hhdrOk := headerOk_of_shapeOkS (sys.withFixedCommit d) P.bounds.toBounds hshape
    hcov.claims hcov.claim_len
  have hdeg_sh : ∀ q ∈ shardPairs att.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
    intro q hq
    have hqEq : q.2.1 = ⟨att.proof.active, att.proof.stage1Commit, att.proof.logDegrees, att.claims⟩ := by
      simpa [SAttemptPruned.preamble] using (header_mem_of_mem_shardPairs hq).1
    rw [hqEq]
    exact (hhdrOk.logDegree_le q.2.2.2).trans htwo
  exact hfield.plainBase (φ := Fp3Model.embedHom)
    Fp3Model.embedHom_injective (fun _ => rfl) hplainC hT hh hdeg_sh

private theorem outerCompact_fixedKeygenFieldBase_core
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (P : Profile) (s₀ : Digest) (k : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (θ : ℝ) {d₀ : Digest}
    (hstepMax : starkSpongeMaxSteps P.bounds.toBounds 32 ≤ stepMax)
    (hchunkMax : singleSpongeChunkMax sys P.bounds.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_all : ℕ) (hNT_all : keygenComp.QueryBound NT_all)
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hroot : k.preprocessedCommit = some #[d₀])
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hplainC : Admissible.constraintsPlainOk sys = true)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ 32)
    (hshards1 : P.bounds.shards = 1) {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N)
    (hNp : N < Goldilocks.order)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (hpcs : ∀ (d : Digest) (v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model)
      (hs : SupportedJ starkModel (sys.withFixedCommit d) v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri (v.shape starkModel (sys.withFixedCommit d))))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti starkModel (sys.withFixedCommit d) hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 starkModel sys P.bounds.toBounds L εpcs i ≤ εmax)
    (hT : fixedTraceOk sys T = true)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout j, IsUnitary (advU dout j))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
    (output : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      ByteArray × ByteArray)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        verifyCompactSingleSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
          (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
          (output dout a).1 (output dout a).2 = true ∧
        ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
            (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
              (output dout a).1 (output dout a).2).preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyCompactSingleSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
            (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
              (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      32 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  let attempt : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      SAttemptPruned Goldilocks GoldilocksExt3 Digest :=
    fun dout a => compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
      (output dout a).1 (output dout a).2
  have hmain := stdQro_verifySingleMulti_fixedKeygenFieldBase_dom_aux s₀ sys T hcap θ P.bounds
    hstepMax hchunkMax hrowMax keygenComp d0 projD NT_all hNT_all hkg_proj
    hplain hfixed hheightOk htwo hshards1.ge hN hNp hlb hθ0 hθ1 hgap hL hεpcs h0
    hfslots hslots hcommit hquery hwidth hpcs hε hT hAdvU hψ0 Q Nv hNv attempt
  have hck_def : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).check = true := by
    rw [Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.keyWith_check k default d₀,
      Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.keyWith_eq_self hroot]
    exact hck
  have hmono :
      (∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyCompactSingleSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
            (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
              (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q)) ≤
      (∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d)
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
          CoveredPruned P.bounds.toBounds (attempt dout a) ∧
          ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds (attempt dout a).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q)) := by
    refine Finset.sum_le_sum fun H _ => measProb_mono (fun a ha => ?_) _
    exact compactSingle_fieldPlainBase_event_imp hw hck_def hks hroot hplainC hT
      ((Nat.le_add_right _ _).trans htwo) ha.1 ha.2
  exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans hmain

/-- **Full-cap (`~61.5b`) dominating-domain multi-keygen Standard-QRO soundness for shipped
transparent 1-shard `OuterCompact` (`verifyCompactSingleSpongeAccepts`)** driven directly by
`P.keyChecksOneShardImported pre vkBytes T false true = true`, yielding
**`OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds`**! -/
theorem outerCompact_imported_fixedKeygenFieldBase_stdQro61_5_shared
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    {P : Profile} (pre : Preset) (hpre : pre = .balanced ∨ pre = .fast ∨ pre = .ultraZk)
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hks : k.toSystem = some sys)
    (hchk : P.keyChecksOneShardImported pre vkBytes T false true = true)
    (s₀ : Digest)
    (hstepMax : starkSpongeMaxSteps P.bounds.toBounds 32 ≤ stepMax)
    (hchunkMax : singleSpongeChunkMax sys P.bounds.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (fixedRootQueries starkModel sys T + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout j, IsUnitary (advU dout j))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : (Q + Nv + 2 * fixedRootQueries starkModel sys T + NT_aux) ^ 2 ≤ 2 ^ 123)
    (hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
    (output : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      ByteArray × ByteArray)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        verifyCompactSingleSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
          (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
          (output dout a).1 (output dout a).2 = true ∧
        ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
            (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
              (output dout a).1 (output dout a).2).preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyCompactSingleSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
            (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
              (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  obtain ⟨k', sys', hdec', hks', hw, hck, hT, hroot, hsys⟩ := keyChecksOneShardImported_spec hchk
  rw [hdec] at hdec'; cases hdec'
  rw [hks] at hks'; cases hks'
  obtain ⟨hfriP, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  intro NT
  by_cases hfriEq : sys.fri = P.fri
  · have hlb4 : sys.fri.logBlowup = 4 := by
      rcases hpre with rfl | rfl | rfl
      · exact congrArg FriParams.logBlowup (hfriEq.trans (Preset.friOk_balanced hfriP))
      · exact congrArg FriParams.logBlowup (hfriEq.trans (Preset.friOk_fast hfriP))
      · exact congrArg FriParams.logBlowup (hfriEq.trans (Preset.friOk_ultraZk hfriP))
    have hdeg31 : sys.maxLogDegree + sys.fri.logBlowup ≤ 31 := by
      rw [Key.toSystem_maxLogDegree hks, hlb4]; decide
    have hmain :
        (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dout := keygenComp.run H
              let d := projD dout
              verifyCompactSingleSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
                (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
                (output dout a).1 (output dout a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                  (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                    (output dout a).1 (output dout a).2).preamble)
              (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
          32 * ((Q + Nv + NT + (NT + NT_aux) : ℕ) : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 128) +
            96 * ((Q + Nv + NT + (NT + NT_aux) : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
            2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
      rcases hpre with rfl | rfl | rfl
      · have hfri : sys.fri = FriParams.compact400KBBalanced :=
          hfriEq.trans (Preset.friOk_balanced hfriP)
        have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
        have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
        exact outerCompact_fixedKeygenFieldBase_core P s₀ k sys T (77 / 256)
          hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
          hw hck hks hroot hcap hplain (hpl rfl) hfixed hheightOk (by omega) hs1 hN hNp (by omega)
          (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced (sys.withFixedCommit d)
            hfri hcap v hs)
          (roundErrJ1_le_128 sys P.bounds.toBounds 8 hB hG hC hZ) hT hAdvU hψ0 Q Nv hNv output
      · have hfri : sys.fri = FriParams.compact400KBFast :=
          hfriEq.trans (Preset.friOk_fast hfriP)
        have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
        have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
        exact outerCompact_fixedKeygenFieldBase_core P s₀ k sys T (79 / 256)
          hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
          hw hck hks hroot hcap hplain (hpl rfl) hfixed hheightOk (by omega) hs1 hN hNp (by omega)
          (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFast (sys.withFixedCommit d)
            hfri hcap v hs)
          (roundErrJ1_le_128 sys P.bounds.toBounds 8 hB hG hC hZ) hT hAdvU hψ0 Q Nv hNv output
      · have hfri : sys.fri = FriParams.ultraCompact400KBZk :=
          hfriEq.trans (Preset.friOk_ultraZk hfriP)
        have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
        have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
        exact outerCompact_fixedKeygenFieldBase_core P s₀ k sys T (37 / 128)
          hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
          hw hck hks hroot hcap hplain (hpl rfl) hfixed hheightOk (by omega) hs1 hN hNp (by omega)
          (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk (sys.withFixedCommit d)
            hfri hcap (by rw [← hlb]; exact hdeg31) v hs)
          (roundErrJ1_le_128 sys P.bounds.toBounds 10 hB hG hC hZ) hT hAdvU hψ0 Q Nv hNv output
    have hnat : Q + Nv + NT + (NT + NT_aux) = Q + Nv + 2 * NT + NT_aux := by omega
    refine hmain.trans ?_
    rw [hnat]
    calc 32 * ((Q + Nv + 2 * NT + NT_aux : ℕ) : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 128) +
          96 * ((Q + Nv + 2 * NT + NT_aux : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
          2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ)
        = 24 * ((Q + Nv + 2 * NT + NT_aux : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
          96 * ((Q + Nv + 2 * NT + NT_aux : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
          2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
          ring
      _ ≤ (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) ^ 2) / (2 : ℝ) ^ 123) :=
          fullCap_qrom_bound_61_5_shared_aux hQ (card_pinnedSpongeAns_ge fslots slots width)
  · have hck_def : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).check = true := by
      rw [Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.keyWith_check k default (FixedKeygen.fixedRoot sys T),
        Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.keyWith_eq_self hroot]
      exact hck
    have h0 :
        (∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dout := keygenComp.run H
            let d := projD dout
            verifyCompactSingleSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
              (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
              (output dout a).1 (output dout a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                  (output dout a).1 (output dout a).2).preamble)
            (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q)) = 0 := by
      refine Finset.sum_eq_zero fun H _ => ?_
      unfold measProb sqNorm
      refine Finset.sum_eq_zero fun a _ => ?_
      have hne : ¬ (let dout := keygenComp.run H
          let d := projD dout
          verifyCompactSingleSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
            (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
              (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble) := fun ⟨haccC, _⟩ => by
        have hdec_d := Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.decodeKey_keyWith
          (Key.wireOk_spec hw) hck_def (projD (keygenComp.run H))
        have hks_d := Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.toSystem_keyWith hks hroot
          (projD (keygenComp.run H))
        exact hfriEq (verifyCompactSingleSpongeAccepts_spec hdec_d hks_d haccC).2.2.1
      simp [proj, hne]
    rw [h0, mul_zero]; positivity

/-- **Runtime-capped dominating-domain multi-keygen Standard-QRO soundness for transparent 1-shard
proofs (`sysCap := systemWithMaxLogDegree sys cap`)**: works on ANY decoded wire system `sys`
(e.g. `sys.maxLogDegree = 27` from `Key.toSystem`), discharging the 133-bit Johnson PCS RBR bounds
from the runtime active-trace cap `∀ ld ∈ att.proof.logDegrees, ld ≤ cap` rather than a static
contradictory `sys.maxLogDegree ≤ cap` hypothesis. -/
theorem stdQro_verifySingleMulti_fixedKeygenFieldBase_dom_aux_withCap
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (cap : ℕ) (hcapLe : cap ≤ sys.maxLogDegree)
    (T : FixedTrace Goldilocks)
    (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ) (B : BatchBounds)
    (hstepMax : starkSpongeMaxSteps B.toBounds 32 ≤ stepMax)
    (hchunkMax : singleSpongeChunkMax sys B.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_all : ℕ) (hNT_all : keygenComp.QueryBound NT_all)
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (hfixed : sys.FixedOk) (hheightOk : (systemWithMaxLogDegree sys cap).HeightOk)
    (htwo : cap + sys.fri.logBlowup ≤ 32)
    (hshards : 1 ≤ B.shards) {N : ℕ}
    (hN : BoundsLE (systemWithMaxLogDegree sys cap) B.toBounds N) (hNp : N < Goldilocks.order)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : fslotsBound sys 3 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (hpcs : ∀ (d : Digest) (v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model)
      (hs : SupportedJ starkModel ((systemWithMaxLogDegree sys cap).withFixedCommit d) v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri
              (v.shape starkModel ((systemWithMaxLogDegree sys cap).withFixedCommit d))))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti starkModel
              ((systemWithMaxLogDegree sys cap).withFixedCommit d) hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 starkModel (systemWithMaxLogDegree sys cap) B.toBounds L εpcs i ≤ εmax)
    (hT : fixedTraceOk sys T = true)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout k, IsUnitary (advU dout k))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : shardQueriesPrunedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      SAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d)
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
        (∀ ld ∈ (attempt dout a).proof.logDegrees, ld ≤ cap) ∧
        CoveredPruned B.toBounds (attempt dout a) ∧
        ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt dout a).preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d)
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
          (∀ ld ∈ (attempt dout a).proof.logDegrees, ld ≤ cap) ∧
          CoveredPruned B.toBounds (attempt dout a) ∧
          ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt dout a).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      32 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  intro NT
  set sysCap := systemWithMaxLogDegree sys cap
  set stepOwn := starkSpongeMaxSteps B.toBounds 32
  let bridge := concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
    stepMax chunkMax rowMax
  let encQuery := concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
    stepMax chunkMax rowMax
  let rootCompSponge : OracleComp
      (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Digest :=
    merkleRootComp spongeIface (fixedMats starkModel sys T)
  let verCompSponge : D_out →
      (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Bool :=
    fun dout a =>
      rootCompSponge.bind fun _ =>
        shardCompTensorMultiPrunedSponge s₀ starkModel (sys.withFixedCommit (projD dout)) hcap
          B.toBounds (attempt dout a).proof
          (firstMessage (sys.withFixedCommit (projD dout))
            (attempt dout a).proof (attempt dout a).claims) []
  let verComp : D_out →
      (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
        PinnedSpongeAns fslots slots width) Bool :=
    fun dout a => bridge.compileComp encQuery (verCompSponge dout a)
  have hVerQb : ∀ dout a, (verComp dout a).QueryBound (Nv + NT) := fun dout a => by
    have h1 : rootCompSponge.QueryBound NT := queryBound_merkleRootComp spongeIface _
    have h2 : (shardCompTensorMultiPrunedSponge (fslots := fslots) (slots := slots) (width := width)
        s₀ starkModel (sys.withFixedCommit (projD dout)) hcap B.toBounds (attempt dout a).proof
        (firstMessage (sys.withFixedCommit (projD dout))
          (attempt dout a).proof (attempt dout a).claims) []).QueryBound Nv :=
      (queryBound_shardCompTensorMultiPrunedSponge s₀ starkModel
        (sys.withFixedCommit (projD dout)) hcap B.toBounds _ _ _).mono hNv
    exact queryBound_compileComp bridge encQuery ((h1.bind fun _ => h2).mono (by omega))
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  have hNonemptyX : Nonempty (SharedSpongeQuery stepMax chunkMax rowMax) := by
    by_contra h
    have hemp : (Finset.univ : Finset (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))) = ∅ := by
      ext ⟨x, _⟩; exact False.elim (h ⟨x⟩)
    unfold IsUnitState sqNorm at hψ0
    rw [hemp, Finset.sum_empty] at hψ0; norm_num at hψ0
  let x0 : SharedSpongeQuery stepMax chunkMax rowMax := Classical.arbitrary _
  have hkeyed := keyedFamily_sdoomedTensorMultiJ1FamSWith (qlog := fun _ => 0)
    (fslots := fslots) (slots := slots) (width := width) (EF := GoldilocksExt3)
    starkModel sysCap hcap θ B.toBounds
  let doomedFam := sdoomedTensorMultiJ1FamSWith (qlog := fun _ => 0)
    (fslots := fslots) (slots := slots) (width := width)
    starkModel sysCap hcap θ B.toBounds
  let BadDB : (SharedSpongeQuery stepMax chunkMax rowMax →
      Option (PinnedSpongeAns fslots slots width)) → Prop :=
    DbHasSpongeBad bridge s₀ stepOwn (collapseDoomed (doomedAll doomedFam))
  have hrbr : RbrSound stepOwn (collapseDoomed (doomedAll doomedFam)) (fun _ => εmax) :=
    rbr_sdoomedTensorMultiJ1FamSWith_poly (qlog := fun _ => 0) starkModel sysCap hcap θ B.toBounds
      hheightOk htwo hθ0 hθ1 hgap hL hεpcs h0 hfslots hslots hcommit hquery hwidth hpcs hε
  have hcardD : (Fintype.card Digest : ℝ) = (2 : ℝ) ^ 256 := by
    rw [Cryptix.CertiFRI.P3.card_digest]; norm_num
  have hBad : ∀ (W_co : Type) [Fintype W_co]
      (alg : QQueryAlgorithm
        (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_co))
        (SharedSpongeQuery stepMax chunkMax rowMax) (PinnedSpongeAns fslots slots width)),
      (∀ k, alg.oracleU k = compressedOracle (permOracleV pinnedOpY)) →
      measProb (fun s => BadDB s.2) (runAlg alg (NT_all + Q + (Nv + NT))) ≤
        32 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 2 * εmax +
          96 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 := by
    intro W_co _ alg halg
    have hco := compressed_oracle_sponge_bad_bound bridge
      (concreteSpongeBridge_hObs Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
        stepMax chunkMax rowMax)
      (concreteSpongeBridge_hExtract Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
        stepMax chunkMax rowMax)
      (s₀ := s₀) hrbr (fun _ _ => le_rfl) h0 (isUnitary_permOracleV pinnedOpY) alg halg
      (NT_all + Q + (Nv + NT))
    rw [hcardD] at hco
    have hq_eq : NT_all + Q + (Nv + NT) = Q + Nv + NT + NT_all := by omega
    rw [← hq_eq]; exact hco
  have hImp : ∀ (dout : D_out)
      (a : SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux))
      (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width)
      (D : SharedSpongeQuery stepMax chunkMax rowMax → Option (PinnedSpongeAns fslots slots width))
      (trX : Fin (Nv + NT) → Option (SharedSpongeQuery stepMax chunkMax rowMax))
      (trY : Fin (Nv + NT) → PinnedSpongeAns fslots slots width),
      dout = keygenComp.run H →
      (verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit (projD dout))
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
        (∀ ld ∈ (attempt dout a).proof.logDegrees, ld ≤ cap) ∧
        CoveredPruned B.toBounds (attempt dout a) ∧
        ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt dout a).preamble) →
      (∀ k : Fin (Nv + NT), trX k = nextQueryAt (trYFun pinnedY0 trY) k.val (verComp dout a)) →
      (∀ (k : Fin (Nv + NT)) (x : SharedSpongeQuery stepMax chunkMax rowMax),
        trX k = some x → H x = trY k) →
      (∀ (k : Fin (Nv + NT)) (x : SharedSpongeQuery stepMax chunkMax rowMax),
        trX k = some x → D x = some (trY k)) →
      BadDB D := by
    intro dout a H D trX trY hd_eq ⟨haccH, hdegCap, hcov, hnot⟩ hTrNext hTrH hRec
    by_contra hnotBad
    set d := projD dout
    set sys' := sys.withFixedCommit d
    set sysCap' := sysCap.withFixedCommit d
    set sa := attempt dout a
    have hStep : ∀ k < Nv + NT, ∀ x,
        nextQueryAt (trYFun pinnedY0 trY) k (verComp dout a) = some x →
        trYFun pinnedY0 trY k = H x := by
      intro k hk x hq
      simp only [trYFun, hk, ↓reduceDIte]
      exact (hTrH ⟨k, hk⟩ x (by rw [hTrNext ⟨k, hk⟩]; exact hq)).symm
    obtain ⟨lX, houtX, hlX_H, hXTr⟩ :=
      exists_outcome_of_verTrace (hVerQb dout a) H (trYFun pinnedY0 trY) hStep
    have hlX_D : ∀ x y, lX.dlookup x = some y → D x = some y := by
      intro x y hxy
      obtain ⟨k, hk, hqk, hyk⟩ := hXTr x y hxy
      have htx : trX ⟨k, hk⟩ = some x := by rw [hTrNext ⟨k, hk⟩]; exact hqk
      have hy : trY ⟨k, hk⟩ = y := by simpa [trYFun, hk] using hyk
      rw [← hy]
      exact hRec ⟨k, hk⟩ x htx
    have hdom_root : CompInDomain encQuery rootCompSponge
        (sharedSpongeOracle stepMax chunkMax rowMax H) :=
      compInDomain_merkleRootComp_fixedMats starkModel sys T 3
        ((Nat.le_max_left _ _).trans hrowMax) _
    have hdom_sh : CompInDomain encQuery
        (shardCompTensorMultiPrunedSponge s₀ starkModel sys' hcap B.toBounds sa.proof
          (firstMessage sys' sa.proof sa.claims) [])
        (sharedSpongeOracle stepMax chunkMax rowMax H) :=
      compInDomain_concreteEncQuery_mono_shipped hstepMax hchunkMax hrowMax
        (compInDomain_shardCompMultiSingle_of_accepts s₀ starkModel sys' hcap B.toBounds
          (sharedSpongeOracle stepMax chunkMax rowMax H) sa haccH hcov)
    have hdom : CompInDomain encQuery (verCompSponge dout a)
        (sharedSpongeOracle stepMax chunkMax rowMax H) := by
      dsimp only [verCompSponge]
      rw [compInDomain_bind]
      exact ⟨hdom_root, hdom_sh⟩
    obtain ⟨l_ver, hout_ver, hlH_all, hlD_all⟩ :=
      outcome_of_compileComp_recorded bridge encQuery
        (concreteSpongeBridge_hEnc Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
          stepMax chunkMax rowMax)
        (concreteSpongeBridge_hObsSome Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
          stepMax chunkMax rowMax)
        houtX hlX_H hlX_D hdom
    obtain ⟨r_out, l_root, hroot_ver, hsh_ver⟩ := outcome_bind.mp hout_ver
    have hr_eq_d : r_out = d := by
      have hr1 := hroot_ver.run_eq fun q v hqv =>
        hlH_all q v (dlookup_of_prefix hqv hsh_ver.prefix)
      rw [run_merkleRootComp_eq] at hr1
      have hdg : d = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H := by
        dsimp only [d]; rw [hd_eq]; exact hkg_proj H
      rw [hdg, sharedFixedRootH, root_inputHasher_fixedMatsF]
      exact hr1.symm
    obtain ⟨l', _, hlu, _, hgood⟩ :=
      goodLogSponge_of_not_dbBad bridge (doomedAll doomedFam) s₀ stepOwn D hnotBad
    have hlD : ∀ q v, l_ver.dlookup q = some v → l'.dlookup q = some v := fun q v hqv => by
      rw [hlu q]; exact hlD_all q v hqv
    let f_D : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q :=
      fun q => ((bridge.dbLog D).dlookup q).getD
        (sharedSpongeOracle stepMax chunkMax rowMax H q)
    have hfD : ∀ q v, l'.dlookup q = some v → f_D q = v := fun q v h => by
      simp [f_D, ← hlu q, h]
    have hrootD : Outcome rootCompSponge l' r_out l' :=
      outcome_of_dlookup_subset hroot_ver fun q v hqv =>
        hlD q v (dlookup_of_prefix hqv hsh_ver.prefix)
    have hknown : TreeKnown l' d (fixedMats starkModel sysCap' T) :=
      hr_eq_d ▸ outcome_spongeMerkleRoot hrootD
    have hl_nocol : ¬ LogCollision spongeHashObs l' :=
      not_logCollision_sponge_of_not_jointHit hgood.2
    have hgood_d : GoodLogSponge (doomedFam d) s₀ stepOwn l' :=
      goodLogSponge_of_doomedAll hkeyed hgood d
    have hN' : BoundsLE sysCap' B.toBounds N :=
      ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
    obtain ⟨hpre', hshape_weak, β, γ, acc0, accs, V, hVball, hVok, hVbal⟩ :=
      single_witness_of_goodLog_and_outcome_withCap s₀ starkModel sys' cap hcap θ B.toBounds hplain
        Fp3Model.two_ne_zero hfixed hheightOk htwo hshards hN' (Fp3Model.natCast_inj_le hNp)
        hlb hθρ hgood_d hfD sa hsh_ver hlH_all hlD haccH hdegCap hcov
    have hhdr1 : sa.preamble.headers =
        #[⟨sa.proof.active, sa.proof.stage1Commit, sa.proof.logDegrees, sa.claims⟩] := rfl
    have hok' : HeaderOk sysCap' B.toBounds
        ⟨sa.proof.active, sa.proof.stage1Commit, sa.proof.logDegrees, sa.claims⟩ :=
      hpre'.header _ (by rw [hhdr1]; simp)
    have hpre : PreOk sysCap B.toBounds sa.preamble :=
      ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
        (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
        (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
    have htwoH : logMaxHeight sysCap'.fri.logBlowup
        (starkShape sysCap' starkModel.extData.d sa.proof.active sa.proof.logDegrees) ≤ 32 :=
      (logMaxHeight_le_of_headerOk (M := starkModel) (sys := sysCap') hheightOk hok').trans htwo
    have hstmtCap : OneShardStatementHoldsFieldBase starkModel sysCap T B sa.preamble :=
      oneShardStatementHoldsFieldBase_of_witness hpre hhdr1
        (fun i j => hVball.1 i j)
        (fun i hfix j hj => inShardBall_fixed_eq_fixedInterp (sys := sysCap') rfl hT hknown
          hl_nocol (heights_of_shapeOkWith (qlog := fun _ => 0) hshape_weak rfl rfl) htwoH hθ
          hVball i hfix j hj)
        hVok hVbal (inShardBall_coeff_mem_base (sys := sysCap') starkModel hVball htwoH hθ)
    exact hnot (oneShardStatementHoldsFieldBase_of_withMaxLogDegree_le hcapLe hstmtCap)
  exact stdQro_preKeygen_compressedOracle_bound keygenComp d0 NT_all hNT_all verComp
    pinnedOpY x0 pinnedY0 concreteOpY_y0 hAdvU hψ0 Q (Nv + NT)
    (fun dout a H =>
      verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit (projD dout))
        (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
      (∀ ld ∈ (attempt dout a).proof.logDegrees, ld ≤ cap) ∧
      CoveredPruned B.toBounds (attempt dout a) ∧
      ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt dout a).preamble)
    BadDB hImp hBad

private theorem outerCompact_fixedKeygenFieldBase_core_withCap
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (P : Profile) (s₀ : Digest) (k : Key) (sys : System Goldilocks Digest)
    (cap : ℕ) (hcapLe : cap ≤ sys.maxLogDegree) (htwoFull : sys.maxLogDegree ≤ 32)
    (T : FixedTrace Goldilocks) (θ : ℝ) {d₀ : Digest}
    (hstepMax : starkSpongeMaxSteps P.bounds.toBounds 32 ≤ stepMax)
    (hchunkMax : singleSpongeChunkMax sys P.bounds.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_all : ℕ) (hNT_all : keygenComp.QueryBound NT_all)
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hroot : k.preprocessedCommit = some #[d₀])
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hplainC : Admissible.constraintsPlainOk sys = true)
    (hfixed : sys.FixedOk) (hheightOk : (systemWithMaxLogDegree sys cap).HeightOk)
    (htwo : cap + sys.fri.logBlowup ≤ 32)
    (hshards1 : P.bounds.shards = 1) {N : ℕ}
    (hN : BoundsLE (systemWithMaxLogDegree sys cap) P.bounds.toBounds N)
    (hNp : N < Goldilocks.order)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (hpcs : ∀ (d : Digest) (v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model)
      (hs : SupportedJ starkModel ((systemWithMaxLogDegree sys cap).withFixedCommit d) v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri
              (v.shape starkModel ((systemWithMaxLogDegree sys cap).withFixedCommit d))))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti starkModel
              ((systemWithMaxLogDegree sys cap).withFixedCommit d) hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 starkModel (systemWithMaxLogDegree sys cap) P.bounds.toBounds L εpcs i ≤ εmax)
    (hT : fixedTraceOk sys T = true)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout j, IsUnitary (advU dout j))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
    (output : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      ByteArray × ByteArray)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        verifyCompactSingleSpongeAcceptsWithCap cap P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
          (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
          (output dout a).1 (output dout a).2 = true ∧
        ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
            (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
              (output dout a).1 (output dout a).2).preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyCompactSingleSpongeAcceptsWithCap cap P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
            (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
              (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      32 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  let attempt : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      SAttemptPruned Goldilocks GoldilocksExt3 Digest :=
    fun dout a => compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
      (output dout a).1 (output dout a).2
  have hmain := stdQro_verifySingleMulti_fixedKeygenFieldBase_dom_aux_withCap s₀ sys cap hcapLe T
    hcap θ P.bounds hstepMax hchunkMax hrowMax keygenComp d0 projD NT_all hNT_all hkg_proj
    hplain hfixed hheightOk htwo hshards1.ge hN hNp hlb hθ0 hθ1 hgap hL hεpcs h0
    hfslots hslots hcommit hquery hwidth hpcs hε hT hAdvU hψ0 Q Nv hNv attempt
  have hck_def : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).check = true := by
    rw [Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.keyWith_check k default d₀,
      Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.keyWith_eq_self hroot]
    exact hck
  have hmono :
      (∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyCompactSingleSpongeAcceptsWithCap cap P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
            (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
              (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q)) ≤
      (∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d)
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
          (∀ ld ∈ (attempt dout a).proof.logDegrees, ld ≤ cap) ∧
          CoveredPruned P.bounds.toBounds (attempt dout a) ∧
          ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds (attempt dout a).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q)) := by
    refine Finset.sum_le_sum fun H _ => measProb_mono (fun a ha => ?_) _
    set dout := keygenComp.run H
    set d := projD dout
    have hdec_d : decodeKey (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d)) =
        some (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d) :=
      Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw) hck_def d
    obtain ⟨hacc_uncap, hdeg⟩ := verifyCompactSingleSpongeAcceptsWithCap_spec hdec_d ha.1
    have hshape_eq : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d).compactShape =
        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape :=
      compactShape_keyWith k d
    rw [hshape_eq] at hdeg
    obtain ⟨hver, hcov, hnotF⟩ := compactSingle_fieldPlainBase_event_imp hw hck_def hks hroot
      hplainC hT htwoFull hacc_uncap ha.2
    exact ⟨hver, hdeg, hcov, hnotF⟩
  exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans hmain

/-- **Non-vacuous tightened `64.0b` shape witness for transparent 1-shard `OuterCompact`**
(`balanced` cap `22`, `fast` cap `24`, or `ultraZk` cap `19`) compatible with real decoded wire
keys (`Key.toSystem` sets `sys.maxLogDegree = 27` at `logBlowup = 4`): checks admissibility
(including fixed-table heights `≤ 2 ^ cap`) and the exact 133-bit numeric inequalities on
`systemWithMaxLogDegree sys cap`, while active proof trace degrees are enforced fail-closed at
runtime by `verifyCompactSingleSpongeAcceptsWithCap (outerCompact64Cap false sys.fri)`. -/
inductive OuterCompact64Shape (sys : System Goldilocks Digest) (P : Profile) : Prop where
  | balanced
      (hfri : sys.fri = FriParams.compact400KBBalanced)
      (hcapLe : 22 ≤ sys.maxLogDegree)
      (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ 32)
      (hadm : (systemWithMaxLogDegree sys 22).admissible = true)
      (hplainC : Admissible.constraintsPlainOk sys = true)
      (hshards1 : P.bounds.shards = 1)
      {N : ℕ} (hN : BoundsLE (systemWithMaxLogDegree sys 22) P.bounds.toBounds N)
      (hNp : N < Goldilocks.order)
      (hB : 4 * 2 ^ 133 * (12 * (2 * itemBound (systemWithMaxLogDegree sys 22) P.bounds.toBounds)) ≤
        3 * Goldilocks.order ^ 3)
      (hG : 4 * 2 ^ 133 * (12 * (2 * itemBound (systemWithMaxLogDegree sys 22) P.bounds.toBounds *
        lenBound (systemWithMaxLogDegree sys 22) P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
      (hC : 4 * 2 ^ 133 * (12 * (constraintBound (systemWithMaxLogDegree sys 22) 3 - 1)) ≤
        3 * Goldilocks.order ^ 3)
      (hZ : 4 * 2 ^ 133 * (12 * zetaBound (systemWithMaxLogDegree sys 22) +
        cosetBound (systemWithMaxLogDegree sys 22)) ≤ 3 * Goldilocks.order ^ 3)
  | fast
      (hfri : sys.fri = FriParams.compact400KBFast)
      (hcapLe : 24 ≤ sys.maxLogDegree)
      (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ 32)
      (hadm : (systemWithMaxLogDegree sys 24).admissible = true)
      (hplainC : Admissible.constraintsPlainOk sys = true)
      (hshards1 : P.bounds.shards = 1)
      {N : ℕ} (hN : BoundsLE (systemWithMaxLogDegree sys 24) P.bounds.toBounds N)
      (hNp : N < Goldilocks.order)
      (hB : 4 * 2 ^ 133 * (9 * (2 * itemBound (systemWithMaxLogDegree sys 24) P.bounds.toBounds)) ≤
        3 * Goldilocks.order ^ 3)
      (hG : 4 * 2 ^ 133 * (9 * (2 * itemBound (systemWithMaxLogDegree sys 24) P.bounds.toBounds *
        lenBound (systemWithMaxLogDegree sys 24) P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
      (hC : 4 * 2 ^ 133 * (9 * (constraintBound (systemWithMaxLogDegree sys 24) 3 - 1)) ≤
        3 * Goldilocks.order ^ 3)
      (hZ : 4 * 2 ^ 133 * (9 * zetaBound (systemWithMaxLogDegree sys 24) +
        cosetBound (systemWithMaxLogDegree sys 24)) ≤ 3 * Goldilocks.order ^ 3)
  | ultraZk
      (hfri : sys.fri = FriParams.ultraCompact400KBZk)
      (hcapLe : 19 ≤ sys.maxLogDegree)
      (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ 32)
      (hadm : (systemWithMaxLogDegree sys 19).admissible = true)
      (hplainC : Admissible.constraintsPlainOk sys = true)
      (hshards1 : P.bounds.shards = 1)
      {N : ℕ} (hN : BoundsLE (systemWithMaxLogDegree sys 19) P.bounds.toBounds N)
      (hNp : N < Goldilocks.order)
      (hB : 4 * 2 ^ 133 * (18 * (2 * itemBound (systemWithMaxLogDegree sys 19) P.bounds.toBounds)) ≤
        3 * Goldilocks.order ^ 3)
      (hG : 4 * 2 ^ 133 * (18 * (2 * itemBound (systemWithMaxLogDegree sys 19) P.bounds.toBounds *
        lenBound (systemWithMaxLogDegree sys 19) P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
      (hC : 4 * 2 ^ 133 * (18 * (constraintBound (systemWithMaxLogDegree sys 19) 3 - 1)) ≤
        3 * Goldilocks.order ^ 3)
      (hZ : 4 * 2 ^ 133 * (18 * zetaBound (systemWithMaxLogDegree sys 19) +
        cosetBound (systemWithMaxLogDegree sys 19)) ≤ 3 * Goldilocks.order ^ 3)

/-- **Non-vacuous tightened `64.0b` dominating-domain multi-keygen Standard-QRO soundness for shipped
transparent 1-shard `OuterCompact` (`verifyCompactSingleSpongeAcceptsWithCap`)** under any
`OuterCompact64Shape sys P` and real decoded wire key `k.toSystem = some sys`, yielding
**`OneShardStatementHoldsFieldPlainBase`**! -/
theorem outerCompact_shape64_fixedKeygenFieldBase_stdQro64_shared
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (P : Profile) (s₀ : Digest) {k : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {d₀ : Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hroot : k.preprocessedCommit = some #[d₀]) (hT : fixedTraceOk sys T = true)
    (hshape : OuterCompact64Shape sys P)
    (hstepMax : starkSpongeMaxSteps P.bounds.toBounds 32 ≤ stepMax)
    (hchunkMax : singleSpongeChunkMax sys P.bounds.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (fixedRootQueries starkModel sys T + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout j, IsUnitary (advU dout j))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T + NT_aux ≤ 2 ^ 64)
    (hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
    (output : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      ByteArray × ByteArray)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        verifyCompactSingleSpongeAcceptsWithCap (outerCompact64Cap false sys.fri) P s₀
          (sharedSpongeOracle stepMax chunkMax rowMax H)
          (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
          (output dout a).1 (output dout a).2 = true ∧
        ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
            (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
              (output dout a).1 (output dout a).2).preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyCompactSingleSpongeAcceptsWithCap (outerCompact64Cap false sys.fri) P s₀
            (sharedSpongeOracle stepMax chunkMax rowMax H)
            (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
              (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  intro NT
  have hnat : Q + Nv + NT + (NT + NT_aux) = Q + Nv + 2 * NT + NT_aux := by omega
  cases hshape with
  | balanced hfri hcapLe htwo hadm hplainC hs1 hN hNp hB hG hC hZ =>
    obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
    have hcapEq : outerCompact64Cap false sys.fri = 22 := by
      rw [hfri]; exact outerCompact64Cap_balanced false
    have hmain := outerCompact_fixedKeygenFieldBase_core_withCap P s₀ k sys 22 hcapLe
      (by omega) T (289 / 1024)
      hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
      hw hck hks hroot hcap hplain hplainC hfixed hheightOk (by rw [hlb]; omega) hs1 hN hNp
      (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 12)
      (by rw [hlb]; norm_num) (by positivity) (by positivity) hfslots hslots
      (by rw [hfri]; exact Nat.zero_le _)
      (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
      (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced_289_133
        ((systemWithMaxLogDegree sys 22).withFixedCommit d) hfri hcap le_rfl v hs)
      (roundErrJ1_le_133 (systemWithMaxLogDegree sys 22) P.bounds.toBounds 12 hB hG hC hZ)
      hT hAdvU hψ0 Q Nv hNv output
    dsimp only at hmain
    rw [hnat] at hmain
    have hbound := hmain.trans
      (qrom64_bound_7_8_shared_aux le_rfl hQ (card_pinnedSpongeAns_ge fslots slots width))
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
      measProb_mono (fun a ha => by rw [hcapEq] at ha; exact ha) _) (by positivity)).trans hbound
  | fast hfri hcapLe htwo hadm hplainC hs1 hN hNp hB hG hC hZ =>
    obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
    have hcapEq : outerCompact64Cap false sys.fri = 24 := by
      rw [hfri]; exact outerCompact64Cap_fast false
    have hmain := outerCompact_fixedKeygenFieldBase_core_withCap P s₀ k sys 24 hcapLe
      (by omega) T (75 / 256)
      hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
      hw hck hks hroot hcap hplain hplainC hfixed hheightOk (by rw [hlb]; omega) hs1 hN hNp
      (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 9)
      (by rw [hlb]; norm_num) (by positivity) (by positivity) hfslots hslots
      (by rw [hfri]; exact Nat.zero_le _)
      (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
      (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFast_75_133
        ((systemWithMaxLogDegree sys 24).withFixedCommit d) hfri hcap le_rfl v hs)
      (roundErrJ1_le_133 (systemWithMaxLogDegree sys 24) P.bounds.toBounds 9 hB hG hC hZ)
      hT hAdvU hψ0 Q Nv hNv output
    dsimp only at hmain
    rw [hnat] at hmain
    have hbound := hmain.trans
      (qrom64_bound_7_8_shared_aux le_rfl hQ (card_pinnedSpongeAns_ge fslots slots width))
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
      measProb_mono (fun a ha => by rw [hcapEq] at ha; exact ha) _) (by positivity)).trans hbound
  | ultraZk hfri hcapLe htwo hadm hplainC hs1 hN hNp hB hG hC hZ =>
    obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
    have hcapEq : outerCompact64Cap false sys.fri = 19 := by
      rw [hfri]; exact outerCompact64Cap_ultraZk false
    have hmain := outerCompact_fixedKeygenFieldBase_core_withCap P s₀ k sys 19 hcapLe
      (by omega) T (139 / 512)
      hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
      hw hck hks hroot hcap hplain hplainC hfixed hheightOk (by rw [hlb]; omega) hs1 hN hNp
      (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 18)
      (by rw [hlb]; norm_num) (by positivity) (by positivity) hfslots hslots
      (by rw [hfri]; exact Nat.zero_le _)
      (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
      (fun d v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk_139_133
        ((systemWithMaxLogDegree sys 19).withFixedCommit d) hfri hcap le_rfl v hs)
      (roundErrJ1_le_133 (systemWithMaxLogDegree sys 19) P.bounds.toBounds 18 hB hG hC hZ)
      hT hAdvU hψ0 Q Nv hNv output
    dsimp only at hmain
    rw [hnat] at hmain
    have hbound := hmain.trans
      (qrom64_bound_7_8_shared_aux le_rfl hQ (card_pinnedSpongeAns_ge fslots slots width))
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
      measProb_mono (fun a ha => by rw [hcapEq] at ha; exact ha) _) (by positivity)).trans hbound

end TransparentOuterDomEngine


/-! ### Mechanical `#guard_msgs (whitespace := lax) in #print axioms` Audit Fences -/

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompact_imported_fixedKeygenFieldBase_stdQro61_5_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerCompact_imported_fixedKeygenFieldBase_stdQro61_5_shared

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompact_shape64_fixedKeygenFieldBase_stdQro64_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerCompact_shape64_fixedKeygenFieldBase_stdQro64_shared

end Refine.EndToEnd.CompiledIxVMShippedOuterQrom
