import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMShippedOuterQrom.CompositionInfra

/-!
# Hiding `--stark-zk` 1-Shard `OuterZkCompact` Dominating-Domain `FieldPlainFixedBaseZk` QRO Engine
(`Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ZkEngine`)

Submodule 3 of `Refine.EndToEnd.CompiledIxVMShippedOuterQrom` (independent of `TransEngine`):
- Concrete-bridge hiding single-shard witness extraction and round-by-round soundness
  (`SingleZkWitnessAndRbr`);
- Dominating-domain multi-keygen Standard-QRO theorems for shipped hiding `--stark-zk` 1-shard
  `OuterZkCompact` (`HidingOuterDomEngine`, `OuterZkCompact64Shape`,
  `outerCompactZk_imported_fixedKeygenFieldBase_stdQro61_5_shared`, and
  `outerCompactZk_shape64_fixedKeygenFieldBase_stdQro64_shared`).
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

/-! ### 1B. Hiding `--stark-zk` 1-Shard `OuterZkCompact` Dominating-Domain `FieldPlainFixedBaseZk` QRO Engine -/

section SingleZkWitnessAndRbr

attribute [local irreducible] levelClaims

variable {F EF D_dig K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D_dig]
  [DecidableEq F] [DecidableEq EF] in
/-- Abstract `modelChecksTensorMultiZk` transfer across equal `verifyWithTensorZk` runs without
unfolding `P` or `tensorCoordMulti`. -/
private theorem modelChecksZk_transfer
    {P : Compiled.MultiParams K} {sw W M_open : ℕ}
    {coord : ∀ j, Fin (P.numClaims j) → Fin M_open × Fin W}
    (s₀ : D_dig) {fH fD : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    {pf₁ pfH pfD : MultiProofZk K D_dig P.batches P.queries}
    {msg₁ msgH msgD : ℕ → Compiled.Msg K D_dig P.batches}
    {r₁ rH rD : TensorChal K W M_open} {β₁ βH βD : ℕ → K} {idx₁ idxH idxD : Fin P.queries → ℕ}
    (hverEq : (verifyWithTensorZk (M' := Empty) (C := fun _ => PUnit) P sw W M_open coord
      pf₁ msg₁ r₁ β₁ idx₁).run (Cryptix.CertiFRI.Sponge.projHashFun fH) =
      (verifyWithTensorZk (M' := Empty) (C := fun _ => PUnit) P sw W M_open coord
      pf₁ msg₁ r₁ β₁ idx₁).run (Cryptix.CertiFRI.Sponge.projHashFun fD))
    (hpfH : pf₁ = pfH) (hpfD : pf₁ = pfD)
    (hmsgH : msg₁ = msgH) (hmsgD : msg₁ = msgD)
    (hrH : r₁ = rH) (hrD : r₁ = rD)
    (hβH : β₁ = βH) (hβD : β₁ = βD)
    (hidxH : idx₁ = idxH) (hidxD : idx₁ = idxD)
    (hmodH : modelChecksTensorMultiZk P sw W M_open coord (hasherOf (spongeToFS s₀ fH))
      pfH msgH rH βH idxH = true) :
    modelChecksTensorMultiZk P sw W M_open coord (hasherOf (spongeToFS s₀ fD))
      pfD msgD rD βD idxD = true := by
  subst hpfH hpfD hmsgH hmsgD hrH hrD hβH hβD hidxH hidxD
  rw [run_verifyWithTensorZk, run_verifyWithTensorZk,
    ← hasherOf_spongeToFS s₀ fH, ← hasherOf_spongeToFS s₀ fD] at hverEq
  exact hverEq.symm.trans hmodH

omit [DecidableEq F] [DecidableEq EF] in
/-- Lightweight `RunFactsZk` transfer across two sponge oracles `fH`/`fD` with identical
derived transcript `t` and identical `verifyWithTensorZk` run outcome. -/
private theorem runFactsZk_transfer
    {sw : ℕ} {S : Type}
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (prm : HidingParams)
    (ι : S → Vector K sw) (hcap : 0 < sys.fri.maxLogArity)
    {fH fD : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (HidingMultiProof S (PrunedPaths D_dig))
      (HidingMultiProof S (PrunedPaths D_dig)))
    (inPaths comPaths : Array (Array (List D_dig)))
    (msH msD : ℕ → RawMsg F EF D_dig) (βH γH accH βD γD accD : EF)
    (htwo : logMaxHeight sys.fri.logBlowup
      (hidingShape sys M.extData.d prm pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F)) :
    let fFSH := spongeToFS s₀ fH
    let fFSD := spongeToFS s₀ fD
    let proof := pproof.withPathsZk inPaths comPaths
    let shape := hidingShape sys M.extData.d prm pproof.active pproof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
      (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
    ∀ (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) (4 + (P.rounds + 2))),
      (∀ j < 4 + (P.rounds + 2), tAnsAt (chalsOf t) j = answer fFSH msH j) →
      (∀ j < 4 + (P.rounds + 2), tAnsAt (chalsOf t) j = answer fFSD msD j) →
      βH = βD → γH = γD → accH = accD →
      (let ζ := rep M (tFieldAt (chalsOf t) 3)
       let idxM : Fin P.queries → ℕ := fun k => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
         (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
       let c := verifyWithTensorZk (M' := Empty) (C := fun _ => PUnit) P sw
         (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
         (tensorCoordMulti sys.fri shape arities)
         (modelProofMultiZk M.toFieldModel ι sys.fri shape arities id id proof.openingProof idxM)
         (fun j => viewMulti M.toFieldModel sys.fri shape arities
           (messagesMulti sys.fri arities
             ((openingClaimsZk sys proof ζ).map (·.commitment))
             (claimPoints (openingClaimsZk sys proof ζ))
             (claimValues (openingClaimsZk sys proof ζ))
             proof.openingProof j))
         (tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
           (tAnsAt (chalsOf t) 4))
         (fun i => if i < P.rounds then tFieldAt (chalsOf t) (5 + i) else 0) idxM
       c.run (Cryptix.CertiFRI.Sponge.projHashFun fH) = c.run (Cryptix.CertiFRI.Sponge.projHashFun fD)) →
      RunFactsZk M sys prm hcap sw fFSH proof msH βH γH accH htwo
        (modelProofMultiZk M.toFieldModel ι sys.fri shape arities id id proof.openingProof
          (fun k => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
            (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n)) →
      RunFactsZk M sys prm hcap sw fFSD proof msD βD γD accD htwo
        (modelProofMultiZk M.toFieldModel ι sys.fri shape arities id id proof.openingProof
          (fun k => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
            (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n)) := by
  intro fFSH fFSD proof shape arities P t hansH hansD hβ hγ hacc hverEq hrfH
  subst hβ hγ hacc
  have hans_eq : ∀ j < 4 + (P.rounds + 2), answer fFSH msH j = answer fFSD msD j := fun j hj =>
    (hansH j hj).symm.trans (hansD j hj)
  have hζH : rep M (tFieldAt (chalsOf t) 3) = Function.surjInv M.surj (answer fFSH msH 3).field := by
    show rep M (tAnsAt (chalsOf t) 3).field = _; rw [hansH 3 (by omega)]; rfl
  have hζD : rep M (tFieldAt (chalsOf t) 3) = Function.surjInv M.surj (answer fFSD msD 3).field := by
    show rep M (tAnsAt (chalsOf t) 3).field = _; rw [hansD 3 (by omega)]; rfl
  have hidxH : (fun k : Fin P.queries => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n) =
      (fun k : Fin P.queries => (answer fFSH msH (5 + arities.length)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1)
        (logMaxHeight sys.fri.logBlowup shape)) := by
    funext k; rw [hansH (5 + P.rounds) (by omega)]; rfl
  have hidxD : (fun k : Fin P.queries => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n) =
      (fun k : Fin P.queries => (answer fFSD msD (5 + arities.length)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1)
        (logMaxHeight sys.fri.logBlowup shape)) := by
    funext k; rw [hansD (5 + P.rounds) (by omega)]; rfl
  have hβH : (fun i => if i < P.rounds then tFieldAt (chalsOf t) (5 + i) else 0) =
      (fun i => if i < arities.length then (answer fFSH msH (5 + i)).field else 0) := by
    funext i; by_cases hi : i < arities.length
    · rw [ite_eq_left (show i < P.rounds from hi), ite_eq_left hi]
      show (tAnsAt (chalsOf t) (5 + i)).field = _
      rw [hansH (5 + i) (by have : i < P.rounds := hi; omega)]
    · rw [ite_eq_right (show ¬ i < P.rounds from hi), ite_eq_right hi]
  have hβD : (fun i => if i < P.rounds then tFieldAt (chalsOf t) (5 + i) else 0) =
      (fun i => if i < arities.length then (answer fFSD msD (5 + i)).field else 0) := by
    funext i; by_cases hi : i < arities.length
    · rw [ite_eq_left (show i < P.rounds from hi), ite_eq_left hi]
      show (tAnsAt (chalsOf t) (5 + i)).field = _
      rw [hansD (5 + i) (by have : i < P.rounds := hi; omega)]
    · rw [ite_eq_right (show ¬ i < P.rounds from hi), ite_eq_right hi]
  have hrH : tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
        (tAnsAt (chalsOf t) 4) =
      tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
        (answer fFSH msH 4) := by rw [hansH 4 (by omega)]
  have hrD : tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
        (tAnsAt (chalsOf t) 4) =
      tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
        (answer fFSD msD 4) := by rw [hansD 4 (by omega)]
  have hmsgH : (fun j => viewMulti M.toFieldModel sys.fri shape arities
        (messagesMulti sys.fri arities
          ((openingClaimsZk sys proof (rep M (tFieldAt (chalsOf t) 3))).map (·.commitment))
          (claimPoints (openingClaimsZk sys proof (rep M (tFieldAt (chalsOf t) 3))))
          (claimValues (openingClaimsZk sys proof (rep M (tFieldAt (chalsOf t) 3))))
          proof.openingProof j)) =
      (fun j => viewMulti M.toFieldModel sys.fri shape arities
        (messagesMulti sys.fri arities
          ((openingClaimsZk sys proof
            (Function.surjInv M.surj (answer fFSH msH 3).field)).map (·.commitment))
          (claimPoints (openingClaimsZk sys proof
            (Function.surjInv M.surj (answer fFSH msH 3).field)))
          (claimValues (openingClaimsZk sys proof
            (Function.surjInv M.surj (answer fFSH msH 3).field)))
          proof.openingProof j)) := by funext j; rw [hζH]
  have hmsgD : (fun j => viewMulti M.toFieldModel sys.fri shape arities
        (messagesMulti sys.fri arities
          ((openingClaimsZk sys proof (rep M (tFieldAt (chalsOf t) 3))).map (·.commitment))
          (claimPoints (openingClaimsZk sys proof (rep M (tFieldAt (chalsOf t) 3))))
          (claimValues (openingClaimsZk sys proof (rep M (tFieldAt (chalsOf t) 3))))
          proof.openingProof j)) =
      (fun j => viewMulti M.toFieldModel sys.fri shape arities
        (messagesMulti sys.fri arities
          ((openingClaimsZk sys proof
            (Function.surjInv M.surj (answer fFSD msD 3).field)).map (·.commitment))
          (claimPoints (openingClaimsZk sys proof
            (Function.surjInv M.surj (answer fFSD msD 3).field)))
          (claimValues (openingClaimsZk sys proof
            (Function.surjInv M.surj (answer fFSD msD 3).field)))
          proof.openingProof j)) := by funext j; rw [hζD]
  have hmodelD := modelChecksZk_transfer s₀ hverEq rfl rfl hmsgH hmsgD hrH hrD
    hβH hβD hidxH hidxD hrfH.model
  exact
    { final := hrfH.final
      cap := hrfH.cap
      zeta := by rw [← hans_eq 3 (by omega)]; exact hrfH.zeta
      cons := by rw [← hans_eq 2 (by omega), ← hans_eq 3 (by omega)]; exact hrfH.cons
      powC := fun hne i hi => by
        rw [← hans_eq (5 + i) (by have : i < P.rounds := hi; omega)]
        exact hrfH.powC hne i hi
      powQ := fun hne => by
        change (answer fFSD msD (5 + arities.length)).bits 0 sys.fri.queryPowBits = 0
        rw [← hans_eq (5 + arities.length) (by show 5 + P.rounds < 4 + (P.rounds + 2); omega)]
        exact hrfH.powQ hne
      rows := fun b t' => ⟨_, rfl⟩
      model := hmodelD }

/-- Helper: extract `SingleShardSoundJZk` from `unpruneFactsZk_of_check` + `RunFactsZk` transfer
+ `shard_goodTensorMultiSpongeJ_of_derive_verifyZk` inside a good log `l'`. -/
private theorem singleZk_witness_of_goodLog_and_outcome [Fintype K]
    {sw : ℕ} {S : Type}
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (prm : HidingParams)
    (ι : S → Vector K sw) (hcap : 0 < sys.fri.maxLogArity)
    (θ : ℝ) (B : Bounds)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {l' : Log (STAnsSponge F EF D_dig K fslots slots width)}
    (hgood : GoodLogSponge
      (sdoomedTensorMultiJ1LZkU M sys prm hcap sw (singleVariant sys B) θ B
        (JEventsZk.hidingZk M sys prm θ))
      s₀ (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l')
    {fH fD : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (hfD : ∀ x y, l'.dlookup x = some y → fD x = y)
    (a : SAttemptPrunedZk F EF D_dig S)
    {l₀ l_ver : Log (STAnsSponge F EF D_dig K fslots slots width)}
    {b : Bool}
    (hout_ver : Outcome (shardCompTensorMultiPrunedSpongeZk s₀ M sys prm ι hcap B a.proof
      (firstMessage sys a.proof a.claims) []) l₀ b l_ver)
    (hlH : ∀ q v, l_ver.dlookup q = some v → fH q = v)
    (hlD : ∀ q v, l_ver.dlookup q = some v → l'.dlookup q = some v)
    (haccH : verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ M sys prm ι fH a = true)
    (hcov : SingleCoveredZk B a) :
    shapeOkZk prm sys a.proof = true ∧
      SingleShardSoundJZk M sys prm θ (tupleOkZk M sys prm θ)
        (M.baseRows (unsaltCom sw (spongeCommittedRow l')))
        a.preamble (singleHeaderZk a) a.proof
        (singleLookupZk M sys (spongeToFS s₀ fD) a).1
        (singleLookupZk M sys (spongeToFS s₀ fD) a).2 := by
  have hlD_fD : ∀ q v, l_ver.dlookup q = some v → fD q = v := fun q v hqv =>
    hfD q v (hlD q v hqv)
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  set fFSH := spongeToFS s₀ fH
  set fFSD := spongeToFS s₀ fD
  set m0 := firstMessage sys a.proof a.claims
  obtain ⟨hshape, hzero, hclaimsH, hcheckH⟩ :=
    single_checks_of_acceptsZk M sys prm ι (f := fFSH) haccH
  set next := nextMsgTensorMultiZk (fslots := fslots) (slots := slots) (width := width)
    M sys prm a.proof m0 []
  set msH := fun j => next j (fsTranscriptA fFSH next j)
  set msD := fun j => next j (fsTranscriptA fFSD next j)
  have a0H : UAtTensor msH ((uChallengerTensor fFSH M.toFieldModel).observeAll
      UStateTensor.init m0) 0 m0 false 0 0 := UAtTensor.init.observeAll fFSH M.toFieldModel m0
  have hβ0H := (UAtTensor.sampleExt_zero fFSH M.toFieldModel a0H).1
  obtain ⟨hβH, hγH, hsH⟩ := lookupChallenges_ufreeTensor M fFSH m0 (ms := msH) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0H.symm)
  obtain ⟨htwo_p, inPaths, comPaths, hrestRunH, hrfH⟩ :=
    unpruneFactsZk_of_check s₀ M sys prm ι hcap fH a.proof m0 [] _ _ _ _
      hshape hγH hsH hcheckH
  set shape := hidingShape sys M.extData.d prm a.proof.active a.proof.logDegrees
  set arities := scheduleOfShape sys.fri shape
  set P := modelParamsMulti M.toFieldModel sys.fri shape arities
    (M.wellFormed sys.fri shape htwo_p) (scheduleOfShape_pos hcap)
    (scheduleOfShape_sum_le hcap)
  unfold shardCompTensorMultiPrunedSpongeZk at hout_ver
  rw [dite_eq_left htwo_p, outcome_bind] at hout_ver
  obtain ⟨optD, l_d, hder_v, hrest1⟩ := hout_ver
  have hm0_dig : (digestsIn m0).length ≤ B.shards + 1 :=
    digestsIn_firstMessage_le (EF := EF) sys B hcov.shards a.proof a.claims
  have hmid : ∀ o ∈ ([] : RawMsg F EF D_dig), ∃ x : F, o = .base x :=
    fun _ ho => absurd ho List.not_mem_nil
  cases optD with
  | none =>
    obtain ⟨_, rfl⟩ := outcome_pure.mp hrest1
    exact absurd (outcome_deriveSpongeA_ne_none fH hder_v hlH
      (fun j _ => digestsIn_nextMsgTensorMultiZk_le M sys prm B _ m0 [] hm0_dig hmid j _))
      False.elim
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
    have hrounds_le : P.rounds ≤ TwoAdicOps.twoAdicity (F := F) := P.rounds_le.trans htwo_p
    have hr_le : deriveSpongeQueries (starkSpongeDigCap B) (4 + (P.rounds + 2)) ≤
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
      rw [htl₁] at h1
      exact h1.symm.trans hrestRunH
    subst hoptEq
    have hlen_ch : ∀ {n : ℕ}
        (tr : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) n),
        (chalsOf tr).length = n := by
      intro n tr; induction tr with
      | nil => rfl
      | snoc _ _ _ ih => show (chalsOf _ ++ [_]).length = _; rw [List.length_append, ih, List.length_singleton]
    have hch_at : ∀ (fFS : ∀ x, STAns F EF D_dig K fslots slots width x)
        (n k : ℕ), k < n →
        tAnsAt (chalsOf (fsTranscript fFS (fun j => next j (fsTranscriptA fFS next j)) n)) k =
          answer fFS (fun j => next j (fsTranscriptA fFS next j)) k := by
      intro fFS n
      let ms := fun j => next j (fsTranscriptA fFS next j)
      change ∀ k < n, tAnsAt (chalsOf (fsTranscript fFS ms n)) k = answer fFS ms k
      induction n with
      | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
      | succ n ih =>
        intro k hk
        show ((chalsOf (fsTranscript fFS ms n) ++ [answer fFS ms n])[k]?).getD _ = answer fFS ms k
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hEq
        · rw [List.getElem?_append_left (by rw [hlen_ch]; exact hlt)]; exact ih k hlt
        · subst hEq
          have heq := List.getElem?_concat_length (l := chalsOf (fsTranscript fFS ms k))
            (a := answer fFS ms k)
          rw [hlen_ch] at heq; rw [heq]; rfl
    have hansH : ∀ j < 4 + (P.rounds + 2), tAnsAt (chalsOf t) j = answer fFSH msH j := fun j hj => by
      rw [htl₁, fsTranscriptA_eq_fsTranscript fFSH next _]; exact hch_at fFSH _ j hj
    have hansD : ∀ j < 4 + (P.rounds + 2), tAnsAt (chalsOf t) j = answer fFSD msD j := fun j hj => by
      rw [htl₂, fsTranscriptA_eq_fsTranscript fFSD next _]; exact hch_at fFSD _ j hj
    have hans_eq : ∀ j < 4 + (P.rounds + 2), answer fFSH msH j = answer fFSD msD j := fun j hj =>
      (hansH j hj).symm.trans (hansD j hj)
    have a0D : UAtTensor msD ((uChallengerTensor fFSD M.toFieldModel).observeAll
        UStateTensor.init m0) 0 m0 false 0 0 := UAtTensor.init.observeAll fFSD M.toFieldModel m0
    have hβ0D := (UAtTensor.sampleExt_zero fFSD M.toFieldModel a0D).1
    obtain ⟨hβD, hγD, _⟩ := lookupChallenges_ufreeTensor M fFSD m0 (ms := msD) rfl
      (congrArg (fun x => [Observation.ext x]) hβ0D.symm)
    have hβ_eq : (singleLookupZk M sys fFSH a).1 =
        (singleLookupZk M sys fFSD a).1 := by
      show (lookupChallenges _ _).1 = (lookupChallenges _ _).1
      rw [hβH, hβD, hans_eq 0 (by omega)]
    have hγ_eq : (singleLookupZk M sys fFSH a).2 =
        (singleLookupZk M sys fFSD a).2 := by
      show (lookupChallenges _ _).2.1 = (lookupChallenges _ _).2.1
      rw [hγH, hγD, hans_eq 1 (by omega)]
    have hclaimsD : (claimsAccumulator (singleLookupZk M sys fFSD a).1
        (singleLookupZk M sys fFSD a).2 a.claims).1 = true := by
      rw [← hβ_eq, ← hγ_eq]; exact hclaimsH
    set proof := a.proof.withPathsZk inPaths comPaths
    have hverEq := (hver_v.run_eq hlH).trans (hver_v.run_eq hlD_fD).symm
    rw [Cryptix.CertiFRI.Sponge.run_mapHashToSponge, Cryptix.CertiFRI.Sponge.run_mapHashToSponge] at hverEq
    have hnextEq : nextMsgTensorMultiZk (fslots := fslots) (slots := slots) (width := width)
        M sys prm proof m0 [] = next := by
      funext j tr; rcases j with _ | _ | _ | _ | _ | _ <;> rfl
    have hacc_eq : (claimsAccumulator (singleLookupZk M sys fFSH a).1
        (singleLookupZk M sys fFSH a).2 a.claims).2 =
      (claimsAccumulator (singleLookupZk M sys fFSD a).1
        (singleLookupZk M sys fFSD a).2 a.claims).2 := by
      rw [hβ_eq, hγ_eq]
    have hrfD_pf : RunFactsZk M sys prm hcap sw fFSD proof
        (fun j => nextMsgTensorMultiZk M sys prm proof m0 [] j
          (fsTranscriptA fFSD (nextMsgTensorMultiZk M sys prm proof m0 []) j))
        (singleLookupZk M sys fFSD a).1 (singleLookupZk M sys fFSD a).2
        (claimsAccumulator (singleLookupZk M sys fFSD a).1
          (singleLookupZk M sys fFSD a).2 a.claims).2 htwo_p
        (modelProofMultiZk M.toFieldModel ι sys.fri shape arities id id proof.openingProof
          (fun k => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
            (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n)) := by
      rw [← htl₁] at hrfH
      rw [hnextEq]
      exact runFactsZk_transfer s₀ M sys prm ι hcap a.proof inPaths comPaths msH msD
        (singleLookupZk M sys fFSH a).1 (singleLookupZk M sys fFSH a).2
        (claimsAccumulator (singleLookupZk M sys fFSH a).1
          (singleLookupZk M sys fFSH a).2 a.claims).2
        (singleLookupZk M sys fFSD a).1 (singleLookupZk M sys fFSD a).2
        (claimsAccumulator (singleLookupZk M sys fFSD a).1
          (singleLookupZk M sys fFSD a).2 a.claims).2
        htwo_p t hansH hansD hβ_eq hγ_eq hacc_eq hverEq hrfH
    have hder : Outcome (deriveSpongeA s₀ (nextMsgTensorMultiZk M sys prm proof m0 [])
        (starkSpongeDigCap B) (4 + (arities.length + 2))) l' (some (sc, t)) l' := by
      rw [hnextEq]
      exact outcome_of_dlookup_subset hder_v fun q v hqv =>
        hlD q v (dlookup_of_prefix hqv (hrestOut.prefix.trans hver_v.prefix))
    have hver := outcome_of_dlookup_subset hver_v fun q v hqv => hlD q v hqv
    have hhdr : HeaderOk sys B (singleHeaderZk a) :=
      headerOk_of_shapeOkZk sys prm B hshape (hdr := singleHeaderZk a) rfl rfl hcov.claims
        hcov.claim_len
    have hpre : PreOk sys B a.preamble :=
      ⟨hcov.shards, fun h hh => by
          rw [List.mem_singleton.mp (Array.mem_toList_iff.mpr hh)]; exact hhdr,
        Nat.zero_le _, fun m hm => absurd hm (Array.not_mem_empty m)⟩
    have hdec : (singleVariant (EF := EF) sys B).dec0 m0 = some a.preamble := by
      dsimp only [m0]
      rw [firstMessage_eq]
      exact singleVariant_dec0 M.base hN hcast hhdr
    have hdigs := digestsIn_firstMessage_eq (EF := EF) sys a.proof a.claims
    have hE := JEventsZk.goodOn_hidingZk (M := M) (sys := sys) (prm := prm)
      hfixed hθ0 hθ1 hgap hL hθρ
    have hR := residualOn_hidingZk (M := M) (sys := sys) (prm := prm) hplain
      h2 (by omega) θ
    have hshapeP : shapeOkZk prm sys proof = true := hshape
    obtain ⟨hno, hT⟩ := shard_goodTensorMultiSpongeJ_of_derive_verifyZk s₀ M sys prm
      hcap sw (singleVariant sys B) B
      (goodOfDoomedZk_sdoomedTensorMultiJ1LZk hE) (failCongrZk_of_goodOn hE) hheightOk
      (fun _ _ h => h) sdoomedTensorMultiJ1LZk_nil hgood hfD proof m0 [] hmid htwo_p
      hder (List.prefix_refl l') _ hver (List.prefix_refl l') hdec hpre
      (hdr := singleHeaderZk a) rfl rfl rfl rfl
      (by rw [hdigs]; exact List.mem_append_right _ List.mem_cons_self)
      (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
      hshapeP _ _ _ (by rw [hnextEq]; exact hβD) (by rw [hnextEq]; exact hγD) rfl hrfD_pf
    set β := (singleLookupZk M sys fFSD a).1
    set γ := (singleLookupZk M sys fFSD a).2
    set com := M.baseRows (unsaltCom sw (spongeCommittedRow l'))
    obtain ⟨msgs, chals, hP, hlen2, hraw0, hcom0, hβc, hγc⟩ := hT
    have hdecU : (singleVariant (EF := EF) sys B).dec0 (rawAt (unsaltMsgs sw msgs) 0) =
        some a.preamble := by rw [rawAt_unsaltMsgs, hraw0]; exact hdec
    have hbal := ((hP a.preamble hdecU hpre).1 (singleHeaderZk a) rfl).2
      (by rw [length_unsaltMsgs]; exact hlen2)
    rw [hβc, hγc] at hbal
    have hc1 : com (singleHeaderZk a).stage1Commit =
        M.baseRows (comAt (unsaltMsgs sw msgs) 0) (singleHeaderZk a).stage1Commit := by
      refine baseRows_congrZk M ?_
      rw [comAt_unsaltMsgs, hcom0]
      refine unsaltCom_congr (ite_eq_left ?_).symm
      rw [hdigs]; exact List.mem_append_right _ List.mem_cons_self
    have hc3 : ∀ root, sys.preprocessedCommit = some root →
        com root = M.baseRows (comAt (unsaltMsgs sw msgs) 0) root := by
      intro root hroot
      refine baseRows_congrZk M ?_
      rw [comAt_unsaltMsgs, hcom0]
      refine unsaltCom_congr (ite_eq_left ?_).symm
      rw [hdigs, hroot]; exact List.mem_append_left _ List.mem_cons_self
    have hCF : ¬ (JEventsZk.hidingZk M sys prm θ).CF
        (viewOfProofZk M (singleHeaderZk a) a.proof β γ) com := fun h =>
      hno ((hE.congrC (viewOfProofZk M (singleHeaderZk a) a.proof β γ)
        ⟨singleHeaderZk a, proof.stage2Commit, proof.quotientCommit, _, _, _, _, _, _⟩
        com com trivial rfl rfl rfl rfl rfl rfl rfl rfl fun _ _ => rfl).mp h)
    obtain ⟨V, hV, hok, hres_fn⟩ := hR (singleHeaderZk a) a.proof β γ com trivial hshape
      rfl rfl rfl hclaimsD hCF
    refine ⟨hshape, V, hV, hok, ?_⟩
    by_contra hnb
    have hU : InShardBallZk M sys prm
        (M.baseRows (comAt (unsaltMsgs sw msgs) 0))
        (singleHeaderZk a).active (singleHeaderZk a).logDegrees (singleHeaderZk a).stage1Commit
        default default θ w01 (projShard01 sys V) :=
      (inShardBallZk01_congr hc1 hc3).mp
        (inShardBallZk_projShardLE (W₁ := w01) (W₂ := w12) (fun c => by unfold w01 w12; omega) hV)
    obtain ⟨hne, hsum⟩ := of_eval_balPoly_ne_zero (hbal (projShard01 sys V) hU hnb)
    have hres' := hres_fn fun it hit => hne it (by rw [allTupleItems]; exact List.mem_append_left _ hit)
    have hmsgs : (messagesAccumulator β γ
        (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true := rfl
    have hm : M.ext.toModel (messagesAccumulator β γ
        (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 =
        lookupSum (M.ext.toModel β) (M.ext.toModel γ)
          (a.preamble.messages.toList.map fun m =>
            (M.base.toModel m.multiplicity, m.args.toList.map M.base.toModel)) :=
      (messagesAccumulator_model M _ _ _ hmsgs).2.trans (congrArg _ List.map_map)
    have hsumZero : M.ext.toModel (messagesAccumulator β γ
        (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 +
        M.ext.toModel (Stark.residual a.proof) = 0 := by
      have hmsg0 : (messagesAccumulator β γ
          (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 = 0 := rfl
      rw [hmsg0, M.ext.map_zero, zero_add]
      exact ((M.ext.beq_iff _ _).mp hzero).trans M.ext.map_zero
    refine hsum ?_
    rw [allTupleItems, lookupSum_append, ← hres', ← hm, add_comm]
    exact hsumZero

omit [DecidableEq F] [DecidableEq EF] in
private theorem rbr_sdoomedZkFamS_poly [Fintype K]
    (M : StarkModel F EF K) (sys : System F D_dig) (prm : HidingParams)
    (hcap : 0 < sys.fri.maxLogArity)
    (sw : ℕ) (θ : ℝ) (B : Bounds)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D_dig) (v : ShardView F EF D_dig K)
      (hs : SupportedZk M (sys.withFixedCommit d) prm v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri (v.shapeZk M (sys.withFixedCommit d) prm)))
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M (sys.withFixedCommit d) prm hs hcap) θ
            (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1Zk M sys B L (zetaBoundZkMasked sys) εpcs i ≤ εmax) :
    RbrSound (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      (collapseDoomed (doomedAll (sdoomedZkFamS (fslots := fslots) (slots := slots)
        (width := width) M sys prm hcap sw θ B)))
      (fun _ => εmax) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  exact rbrSound_collapseDoomed h0
    (hstep_doomedAll (keyedFamily_sdoomedZkFamS (fslots := fslots) (slots := slots)
      (width := width) (EF := EF) M sys prm hcap sw θ B) h0
      fun d msgs _ hlen hd m => by
        have h := (fractionLE_sdoomedTensorMultiJ1LZk (M := M)
          (sys := sys.withFixedCommit d) (prm := prm) (hcap := hcap)
          (V := singleVariant (sys.withFixedCommit d) B) (θ := θ) (B := B) hheightOk htwo
          (JEventsZk.goodOn_hidingZk (M := M) (sys := sys.withFixedCommit d) (prm := prm)
            hfixed hθ0 hθ1 hgap hL hθρ)
          hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit hquery hwidth (hpcs d)
          (msgs := unsaltMsgs sw msgs) (by rw [length_unsaltMsgs]; exact hlen)
          (m.1, unsaltCom sw m.2) hd).mono_right (hε (unsaltMsgs sw msgs).length)
        unfold sdoomedZkFamS sdoomedTensorMultiJ1LZkU
        simpa only [unsaltMsgs_append] using h)
    (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))

end SingleZkWitnessAndRbr

section HidingOuterDomEngine

/-- **Dominating-domain multi-keygen Standard-QRO soundness for hiding (`--stark-zk`) 1-shard proofs
yielding `OneShardStatementHoldsFieldFixedBaseZk`** (with base-field coefficients, over ANY
dominating `(stepMax, chunkMax, rowMax)` and ANY multi-circuit `keygenComp` computing
`sharedFixedRootZkH`). -/
theorem stdQro_verifySingleMultiZk_fixedKeygenFieldBase_dom_aux
    {fslots slots width sw stepMax chunkMax rowMax : ℕ}
    {S D_out W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (prm : HidingParams) (ι : S → Vector Fp3Model sw) (σ : ℕ → ℕ → Vector Fp3Model sw)
    (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ) (B : BatchBounds)
    (hstepMax : starkSpongeMaxSteps B.toBounds 32 ≤ stepMax)
    (hchunkMax : singleZkSpongeChunkMax sys prm B.toBounds 3 32 ≤ chunkMax)
    (hrowMax : singleZkSpongeRowMax sys prm 3 3 sw ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_all : ℕ) (hNT_all : keygenComp.QueryBound NT_all)
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootZkH sys T σ stepMax chunkMax rowMax H)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ 32)
    {N : ℕ} (hN : BoundsLE sys B.toBounds N) (hNp : N < Goldilocks.order)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (hpcs : ∀ (d : Digest) (v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model)
      (hs : SupportedZk starkModel (sys.withFixedCommit d) prm v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri (v.shapeZk starkModel (sys.withFixedCommit d) prm)))
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk starkModel (sys.withFixedCommit d) prm hs hcap) θ
            (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1Zk starkModel sys B.toBounds L (zetaBoundZkMasked sys) εpcs i ≤ εmax)
    (hT : fixedTraceOkZk sys T = true)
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
      SAttemptPrunedZk Goldilocks GoldilocksExt3 Digest S)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sys.withFixedCommit d) prm ι
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
        SingleCoveredZk B.toBounds (attempt dout a) ∧
        ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T (attempt dout a).preamble)] :
    let NT := fixedRootQueriesZk starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sys.withFixedCommit d) prm ι
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
          SingleCoveredZk B.toBounds (attempt dout a) ∧
          ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T (attempt dout a).preamble)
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
    merkleRootComp spongeIface (fixedTreeZk starkModel sys T σ)
  let verCompSponge : D_out →
      (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Bool :=
    fun dout a =>
      rootCompSponge.bind fun _ =>
        shardCompTensorMultiPrunedSpongeZk s₀ starkModel (sys.withFixedCommit (projD dout)) prm ι
          hcap B.toBounds (attempt dout a).proof
          (firstMessage (sys.withFixedCommit (projD dout))
            (attempt dout a).proof (attempt dout a).claims) []
  let verComp : D_out →
      (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
        PinnedSpongeAns fslots slots width) Bool :=
    fun dout a => bridge.compileComp encQuery (verCompSponge dout a)
  have hVerQb : ∀ dout a, (verComp dout a).QueryBound (Nv + NT) := fun dout a => by
    have h1 : rootCompSponge.QueryBound NT :=
      queryBound_merkleRootComp_fixedZk starkModel sys T spongeIface
        (fixedTreeZk starkModel sys T σ) (maxLogHeight_fixedTreeZk starkModel sys T σ)
    have h2 : (shardCompTensorMultiPrunedSpongeZk (fslots := fslots) (slots := slots) (width := width)
        s₀ starkModel (sys.withFixedCommit (projD dout)) prm ι hcap B.toBounds
        (attempt dout a).proof
        (firstMessage (sys.withFixedCommit (projD dout))
          (attempt dout a).proof (attempt dout a).claims) []).QueryBound Nv :=
      (queryBound_shardCompTensorMultiPrunedSpongeZk s₀ starkModel
        (sys.withFixedCommit (projD dout)) prm ι hcap B.toBounds _ _ _).mono hNv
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
  have hkeyed := keyedFamily_sdoomedZkFamS (fslots := fslots) (slots := slots)
    (width := width) (EF := GoldilocksExt3) starkModel sys prm hcap sw θ B.toBounds
  let doomedFam := sdoomedZkFamS (fslots := fslots) (slots := slots) (width := width)
    starkModel sys prm hcap sw θ B.toBounds
  let BadDB : (SharedSpongeQuery stepMax chunkMax rowMax →
      Option (PinnedSpongeAns fslots slots width)) → Prop :=
    DbHasSpongeBad bridge s₀ stepOwn (collapseDoomed (doomedAll doomedFam))
  have hrbr : RbrSound stepOwn (collapseDoomed (doomedAll doomedFam)) (fun _ => εmax) :=
    rbr_sdoomedZkFamS_poly starkModel sys prm hcap sw θ B.toBounds hfixed hheightOk htwo hθ0 hθ1
      hgap hL hεpcs h0 hfslots hslots hcommit hquery hwidth hpcs hε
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
      (verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sys.withFixedCommit (projD dout))
          prm ι (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
        SingleCoveredZk B.toBounds (attempt dout a) ∧
        ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T (attempt dout a).preamble) →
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
    have hrow_tree : sys.circuits.size * maxWidthBoundZk sys starkModel.extData.d +
        sys.circuits.size * sw ≤ rowMax := by
      have hle : sys.circuits.size * maxWidthBoundZk sys 3 + sys.circuits.size * sw ≤
          sys.circuits.size * (maxWidthBoundZk sys 3 + 3) + prm.randomizerWidth +
            (sys.circuits.size + 1) * sw := by
        have h1 : sys.circuits.size * maxWidthBoundZk sys 3 ≤
            sys.circuits.size * (maxWidthBoundZk sys 3 + 3) :=
          Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
        have h2 : sys.circuits.size * sw ≤ (sys.circuits.size + 1) * sw :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
        omega
      exact (hle.trans (Nat.le_max_left _ _)).trans hrowMax
    have hdom_root : CompInDomain encQuery rootCompSponge
        (sharedSpongeOracle stepMax chunkMax rowMax H) :=
      compInDomain_merkleRootComp_fixedTreeZk starkModel sys T σ hrow_tree _
    have hdom_sh : CompInDomain encQuery
        (shardCompTensorMultiPrunedSpongeZk s₀ starkModel sys' prm ι hcap B.toBounds sa.proof
          (firstMessage sys' sa.proof sa.claims) [])
        (sharedSpongeOracle stepMax chunkMax rowMax H) :=
      compInDomain_concreteEncQuery_mono_shipped hstepMax hchunkMax hrowMax
        (compInDomain_shardCompMultiSingleZk_of_accepts s₀ starkModel sys' prm ι hcap B.toBounds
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
      have hdg : d = sharedFixedRootZkH sys T σ stepMax chunkMax rowMax H := by
        dsimp only [d]; rw [hd_eq]; exact hkg_proj H
      rw [hdg, sharedFixedRootZkH]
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
    have hknown : TreeKnown l' d (fixedTreeZk starkModel sys' T σ) :=
      hr_eq_d ▸ outcome_spongeMerkleRoot hrootD
    have hl_nocol : ¬ LogCollision spongeHashObs l' :=
      not_logCollision_sponge_of_not_jointHit hgood.2
    have hgood_d : GoodLogSponge (doomedFam d) s₀ stepOwn l' :=
      goodLogSponge_of_doomedAll hkeyed hgood d
    have hN' : BoundsLE sys' B.toBounds N :=
      ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
    obtain ⟨hshape, V, hball, hok, hbal⟩ :=
      singleZk_witness_of_goodLog_and_outcome s₀ starkModel sys' prm ι hcap θ B.toBounds hplain
        Fp3Model.two_ne_zero hfixed hheightOk htwo hN' (Fp3Model.natCast_inj_le hNp) hθ0 hθ1 hgap
        hL hgood_d hfD sa hsh_ver hlH_all hlD haccH hcov
    have hok' : HeaderOk sys' B.toBounds (singleHeaderZk sa) :=
      headerOk_of_shapeOkZk sys' prm B.toBounds hshape (hdr := singleHeaderZk sa) rfl rfl
        hcov.claims hcov.claim_len
    have htwoH : logMaxHeight sys'.fri.logBlowup
        (hidingShape sys' starkModel.extData.d prm (singleHeaderZk sa).active
          (singleHeaderZk sa).logDegrees) ≤ 32 :=
      (logMaxHeight_hidingShape_le_of_headerOk (sys := sys') hheightOk hok'
        starkModel.extData.d prm).trans htwo
    have hheights := heights_of_shapeOkZk hshape (hdr := singleHeaderZk sa) rfl rfl
    refine hnot ⟨singleHeaderZk sa, rfl, V,
      (viewOfProofZk starkModel (singleHeaderZk sa) sa.proof
        (singleLookupZk starkModel sys' (spongeToFS s₀ f_D) sa).1
        (singleLookupZk starkModel sys' (spongeToFS s₀ f_D) sa).2).β,
      (viewOfProofZk starkModel (singleHeaderZk sa) sa.proof
        (singleLookupZk starkModel sys' (spongeToFS s₀ f_D) sa).1
        (singleLookupZk starkModel sys' (spongeToFS s₀ f_D) sa).2).γ,
      starkModel.ext.toModel (viewOfProofZk starkModel (singleHeaderZk sa) sa.proof
        (singleLookupZk starkModel sys' (spongeToFS s₀ f_D) sa).1
        (singleLookupZk starkModel sys' (spongeToFS s₀ f_D) sa).2).acc0,
      (viewOfProofZk starkModel (singleHeaderZk sa) sa.proof
        (singleLookupZk starkModel sys' (spongeToFS s₀ f_D) sa).1
        (singleLookupZk starkModel sys' (spongeToFS s₀ f_D) sa).2).accs.map starkModel.ext.toModel,
      hball.1, fun i hfix j hj => inShardBallZk_fixed_eq_fixedInterp (sys := sys') rfl hT hknown
        hl_nocol hheights htwoH hθ hball i hfix j hj,
      fun i r hr z hz => zeros_of_tupleOkZk hok i hr hz, hbal,
      fun i j n => inShardBallZk_coeff_mem_base hball htwoH hθ i j n⟩
  exact stdQro_preKeygen_compressedOracle_bound keygenComp d0 NT_all hNT_all verComp
    pinnedOpY x0 pinnedY0 concreteOpY_y0 hAdvU hψ0 Q (Nv + NT)
    (fun dout a H =>
      verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sys.withFixedCommit (projD dout))
        prm ι (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
      SingleCoveredZk B.toBounds (attempt dout a) ∧
      ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T (attempt dout a).preamble)
    BadDB hImp hBad

private theorem compactZk_fieldPlainFixedBase_event_imp {fslots slots width : ℕ}
    {P : Profile} {s₀ : Digest} {k : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {d₀ d : Digest}
    {f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q}
    {pubBytes pfBytes : ByteArray}
    (hw : k.key.wireOk = true) (hrw : k.randomizerWidth < 65536) (hml : k.minLogDegree < 65536)
    (hck_def : (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).check = true)
    (hks : k.toSystem = some sys) (hroot : k.key.preprocessedCommit = some #[d₀])
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOkZk sys T = true)
    (htwo : sys.maxLogDegree ≤ 32)
    (haccC : verifyCompactZkSpongeAccepts P s₀ f
      (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d)) pubBytes pfBytes = true)
    (hnotP : ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod
      P.bounds
      (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape pubBytes pfBytes).preamble) :
    let att := Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
      (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape pubBytes pfBytes
    verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sys.withFixedCommit d)
        k.hidingParams Cryptix.CertiFRI.P3.TranscriptSimZk.saltEmbed f att = true ∧
      SingleCoveredZk P.bounds.toBounds att ∧
      ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T att.preamble := by
  have hdec_d : decodeZkKey (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d)) =
      some (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d) :=
    Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.decodeZkKey_zkKeyWith hw hrw hml hck_def d
  have hks_d : (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d).toSystem = some (sys.withFixedCommit d) :=
    Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.toSystem_zkKeyWith hks hroot d
  obtain ⟨_, _, _, hver, hcov, _⟩ := verifyCompactZkSpongeAccepts_spec hdec_d hks_d haccC
  have hshape_eq : (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d).compactShape =
      (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape :=
    compactShape_zkKeyWith k d
  have hhp_eq : (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d).hidingParams = k.hidingParams := rfl
  rw [hshape_eq] at hver hcov
  rw [hhp_eq] at hver
  refine ⟨hver, hcov, fun hfield => hnotP ?_⟩
  set att := Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
    (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape pubBytes pfBytes
  have hshape : shapeOkZk k.hidingParams (sys.withFixedCommit d) att.proof = true := by
    simp only [verifyTensorMultiArityPrunedSpongeAcceptsZk,
      verifyTensorMultiArityPrunedAcceptsZk, Stark.verifyTensorMultiArityZk,
      Bool.and_eq_true] at hver
    exact hver.1.1
  have hhdr : HeaderOk (sys.withFixedCommit d) P.bounds.toBounds (singleHeaderZk att) :=
    headerOk_of_shapeOkZk (sys.withFixedCommit d) k.hidingParams P.bounds.toBounds hshape
      (hdr := singleHeaderZk att) rfl rfl hcov.claims hcov.claim_len
  have hpre : PreOk sys P.bounds.toBounds att.preamble := by
    refine ⟨hcov.shards, fun h hh => ?_, Nat.zero_le _, fun m hm => absurd hm (Array.not_mem_empty m)⟩
    have hEq : h = singleHeaderZk att := by
      simpa [SAttemptPrunedZk.preamble, singleHeaderZk] using hh
    subst hEq
    exact ⟨hhdr.active, hhdr.logDegrees, hhdr.logDegree_le, hhdr.claims, hhdr.claim_len⟩
  have hheights : ∀ hdr ∈ att.preamble.headers, ∀ q ∈ (activeIndices hdr.active).zipIdx,
      (sys.circuits.getD q.1 default).preprocessedHeight = 0 ∨
        2 ^ hdr.logDegrees.getD q.2 0 = (sys.circuits.getD q.1 default).preprocessedHeight := by
    intro hdr hmem
    have hEq : hdr = singleHeaderZk att := by
      simpa [SAttemptPrunedZk.preamble, singleHeaderZk] using hmem
    subst hEq
    exact heights_of_shapeOkZk hshape (hdr := singleHeaderZk att) rfl rfl
  exact (hfield.lift hpre).plainBase (φ := Fp3Model.embedHom)
    Fp3Model.embedHom_injective (fun _ => rfl) hplainC hT hpre hheights htwo

private theorem outerCompactZk_fixedKeygenFieldBase_core
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (P : Profile) (s₀ : Digest) (k : ZkKey) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (θ : ℝ) {d₀ : Digest}
    (hstepMax : starkSpongeMaxSteps P.bounds.toBounds 32 ≤ stepMax)
    (hchunkMax : singleZkSpongeChunkMax sys k.hidingParams P.bounds.toBounds 3 32 ≤ chunkMax)
    (hrowMax : singleZkSpongeRowMax sys k.hidingParams 3 3 Cryptix.CertiFRI.P3.DomainSep.saltLen ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_all : ℕ) (hNT_all : keygenComp.QueryBound NT_all)
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) =
        sharedFixedRootZkH sys T Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
          stepMax chunkMax rowMax H)
    (hw : k.key.wireOk = true) (hrw : k.randomizerWidth < 65536) (hml : k.minLogDegree < 65536)
    (hck : k.check = true) (hks : k.toSystem = some sys)
    (hroot : k.key.preprocessedCommit = some #[d₀])
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hplainC : Admissible.constraintsPlainOk sys = true)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ 32)
    {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N) (hNp : N < Goldilocks.order)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : defaultTensorChallengeCap ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (hpcs : ∀ (d : Digest) (v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model)
      (hs : SupportedZk starkModel (sys.withFixedCommit d) k.hidingParams v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri (v.shapeZk starkModel (sys.withFixedCommit d) k.hidingParams)))
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk starkModel (sys.withFixedCommit d) k.hidingParams hs hcap) θ
            (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1Zk starkModel sys P.bounds.toBounds L (zetaBoundZkMasked sys) εpcs i ≤ εmax)
    (hT : fixedTraceOkZk sys T = true)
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
        verifyCompactZkSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
          (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
          (output dout a).1 (output dout a).2 = true ∧
        ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod P.bounds
            (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
              (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
              (output dout a).1 (output dout a).2).preamble)] :
    let NT := fixedRootQueriesZk starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyCompactZkSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
            (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod P.bounds
              (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      32 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  let attempt : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      SAttemptPrunedZk Goldilocks GoldilocksExt3 Digest Cryptix.CertiFRI.P3.DomainSep.Salt :=
    fun dout a => Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
      (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
      (output dout a).1 (output dout a).2
  have hmain := stdQro_verifySingleMultiZk_fixedKeygenFieldBase_dom_aux s₀ sys T k.hidingParams
    Cryptix.CertiFRI.P3.TranscriptSimZk.saltEmbed Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk hcap θ
    P.bounds hstepMax hchunkMax hrowMax keygenComp d0 projD NT_all hNT_all hkg_proj
    hplain hfixed hheightOk htwo hN hNp hθ0 hθ1 hgap hL hεpcs h0
    hfslots hslots hcommit hquery hwidth hpcs hε hT hAdvU hψ0 Q Nv hNv attempt
  have hck_def : (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).check = true := by
    rw [Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.zkKeyWith_check k default d₀,
      Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.zkKeyWith_eq_self hroot]
    exact hck
  have hmono :
      (∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyCompactZkSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
            (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod P.bounds
              (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q)) ≤
      (∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sys.withFixedCommit d)
            k.hidingParams Cryptix.CertiFRI.P3.TranscriptSimZk.saltEmbed
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
          SingleCoveredZk P.bounds.toBounds (attempt dout a) ∧
          ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T (attempt dout a).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q)) := by
    refine Finset.sum_le_sum fun H _ => measProb_mono (fun a ha => ?_) _
    exact compactZk_fieldPlainFixedBase_event_imp hw hrw hml hck_def hks hroot hplainC hT
      (by omega) ha.1 ha.2
  exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans hmain

/-- **Full-cap (`~61.5b`) dominating-domain multi-keygen Standard-QRO soundness for shipped
hiding (`--stark-zk`) 1-shard `OuterZkCompact` (`verifyCompactZkSpongeAccepts`)** driven directly
by `P.zkKeyChecksSingleImported pre vkBytes T false true = true`, yielding
**`OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod P.bounds`**! -/
theorem outerCompactZk_imported_fixedKeygenFieldBase_stdQro61_5_shared
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    {P : Profile} (pre : HidingPreset)
    {vkBytes : ByteArray} {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeZkKey vkBytes = some k) (hks : k.toSystem = some sys)
    (hchk : P.zkKeyChecksSingleImported pre vkBytes T false true = true)
    (s₀ : Digest)
    (hstepMax : starkSpongeMaxSteps P.bounds.toBounds 32 ≤ stepMax)
    (hchunkMax : singleZkSpongeChunkMax sys k.hidingParams P.bounds.toBounds 3 32 ≤ chunkMax)
    (hrowMax : singleZkSpongeRowMax sys k.hidingParams 3 3 Cryptix.CertiFRI.P3.DomainSep.saltLen ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (fixedRootQueriesZk starkModel sys T + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) =
        sharedFixedRootZkH sys T Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
          stepMax chunkMax rowMax H)
    (hfslots : defaultTensorChallengeCap ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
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
    (hQ : (Q + Nv + 2 * fixedRootQueriesZk starkModel sys T + NT_aux) ^ 2 ≤ 2 ^ 123)
    (hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
    (output : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      ByteArray × ByteArray)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        verifyCompactZkSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
          (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
          (output dout a).1 (output dout a).2 = true ∧
        ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod P.bounds
            (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
              (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
              (output dout a).1 (output dout a).2).preamble)] :
    let NT := fixedRootQueriesZk starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyCompactZkSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
            (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod P.bounds
              (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  obtain ⟨k', sys', H⟩ := Cryptix.CertiFRI.P3.ZkKeyChecksSound.zkKeyChecksSingleImported_sound hchk
  have hdec' := H.hdec
  have hks' := H.hks
  rw [hdec] at hdec'; cases hdec'
  rw [hks] at hks'; cases hks'
  have hN : BoundsLE sys P.bounds.toBounds (Admissible.boundsMax sys P.bounds) := by
    obtain ⟨hc, hl, hs, hcl, hm, hlen⟩ := Admissible.le_boundsMax sys P.bounds
    exact ⟨hc, hl, hs, hcl, hm, hlen⟩
  have hlb30 : pre.fri.logBlowup ≤ 30 := by cases pre <;> decide
  have hmaxLb : sys.maxLogDegree + 1 + pre.fri.logBlowup ≤ 31 :=
    ZkKey.maxLogDegree_add_succ_lb_le_of_toSystem H.hks H.hlb hlb30
  intro NT
  by_cases hfriEq : sys.fri = P.fri
  · have hmain :
        (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H_or : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dout := keygenComp.run H_or
              let d := projD dout
              verifyCompactZkSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H_or)
                (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
                (output dout a).1 (output dout a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod
                  P.bounds
                  (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                    (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
                    (output dout a).1 (output dout a).2).preamble)
              (runWithOracle H_or (advU (keygenComp.run H_or)) (permOracleV pinnedOpY) ψ0 Q) ≤
          32 * ((Q + Nv + NT + (NT + NT_aux) : ℕ) : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 128) +
            96 * ((Q + Nv + NT + (NT + NT_aux) : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
            2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
      cases pre with
      | ultra =>
        have hfri : sys.fri = FriParams.ultraCompact400KBZk :=
          hfriEq.trans (H.hfriP.trans Cryptix.CertiFRI.P3.ZkKeyChecksSound.fri_ultra)
        have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
        have hmaxLb' : sys.maxLogDegree + 5 ≤ 31 := hmaxLb
        exact outerCompactZk_fixedKeygenFieldBase_core P s₀ k sys T (37 / 128)
          hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
          H.hw H.hrw H.hml H.hck H.hks H.hroot H.hcap H.hplain (H.hplainC rfl)
          H.hfixed H.hheightOk (by rw [hlb]; omega) hN H.hNp (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJZk_ultraCompact400KBZk
            (sys.withFixedCommit d) hfri H.hcap hmaxLb' k.hidingParams v hs)
          (roundErrJ1Zk_le_128 sys P.bounds.toBounds 10 H.hB H.hG H.hC H.hZ) H.hT
          hAdvU hψ0 Q Nv hNv output
      | balanced =>
        have hfri : sys.fri = FriParams.compact400KBBalanced :=
          hfriEq.trans (H.hfriP.trans Cryptix.CertiFRI.P3.ZkKeyChecksSound.fri_balanced)
        have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
        have hmaxLb' : sys.maxLogDegree + 5 ≤ 31 := hmaxLb
        exact outerCompactZk_fixedKeygenFieldBase_core P s₀ k sys T (77 / 256)
          hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
          H.hw H.hrw H.hml H.hck H.hks H.hroot H.hcap H.hplain (H.hplainC rfl)
          H.hfixed H.hheightOk (by rw [hlb]; omega) hN H.hNp (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJZk_compact400KBBalanced
            (sys.withFixedCommit d) hfri H.hcap (Nat.le_succ_of_le hmaxLb') k.hidingParams v hs)
          (roundErrJ1Zk_le_128 sys P.bounds.toBounds 8 H.hB H.hG H.hC H.hZ) H.hT
          hAdvU hψ0 Q Nv hNv output
      | fast =>
        have hfri : sys.fri = FriParams.compact400KBFast :=
          hfriEq.trans (H.hfriP.trans Cryptix.CertiFRI.P3.ZkKeyChecksSound.fri_fast)
        have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
        have hmaxLb' : sys.maxLogDegree + 5 ≤ 31 := hmaxLb
        exact outerCompactZk_fixedKeygenFieldBase_core P s₀ k sys T (79 / 256)
          hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
          H.hw H.hrw H.hml H.hck H.hks H.hroot H.hcap H.hplain (H.hplainC rfl)
          H.hfixed H.hheightOk (by rw [hlb]; omega) hN H.hNp (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJZk_compact400KBFast
            (sys.withFixedCommit d) hfri H.hcap (Nat.le_succ_of_le hmaxLb') k.hidingParams v hs)
          (roundErrJ1Zk_le_128 sys P.bounds.toBounds 8 H.hB H.hG H.hC H.hZ) H.hT
          hAdvU hψ0 Q Nv hNv output
      | ultraLb5 =>
        have hfri : sys.fri = FriParams.ultraCompact400KBZkLb5 :=
          hfriEq.trans (H.hfriP.trans Cryptix.CertiFRI.P3.ZkKeyChecksSound.fri_ultraLb5)
        have hlb : sys.fri.logBlowup = 5 := by rw [hfri]; rfl
        have hmaxLb' : sys.maxLogDegree + 1 + 5 ≤ 31 := hmaxLb
        exact outerCompactZk_fixedKeygenFieldBase_core P s₀ k sys T (27 / 128)
          hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
          H.hw H.hrw H.hml H.hck H.hks H.hroot H.hcap H.hplain (H.hplainC rfl)
          H.hfixed H.hheightOk (by rw [hlb]; omega) hN H.hNp (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 13) (by rw [hlb]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZkLb5]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJZk_ultraCompact400KBZkLb5
            (sys.withFixedCommit d) hfri H.hcap hmaxLb' k.hidingParams v hs)
          (roundErrJ1Zk_le_128 sys P.bounds.toBounds 13 H.hB H.hG H.hC H.hZ) H.hT
          hAdvU hψ0 Q Nv hNv output
      | balancedLb5 =>
        have hfri : sys.fri = FriParams.compact400KBBalancedLb5 :=
          hfriEq.trans (H.hfriP.trans Cryptix.CertiFRI.P3.ZkKeyChecksSound.fri_balancedLb5)
        have hlb : sys.fri.logBlowup = 5 := by rw [hfri]; rfl
        have hmaxLb' : sys.maxLogDegree + 1 + 5 ≤ 31 := hmaxLb
        exact outerCompactZk_fixedKeygenFieldBase_core P s₀ k sys T (109 / 512)
          hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
          H.hw H.hrw H.hml H.hck H.hks H.hroot H.hcap H.hplain (H.hplainC rfl)
          H.hfixed H.hheightOk (by rw [hlb]; omega) hN H.hNp (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 12) (by rw [hlb]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.compact400KBBalancedLb5]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJZk_compact400KBBalancedLb5
            (sys.withFixedCommit d) hfri H.hcap hmaxLb' k.hidingParams v hs)
          (roundErrJ1Zk_le_128 sys P.bounds.toBounds 12 H.hB H.hG H.hC H.hZ) H.hT
          hAdvU hψ0 Q Nv hNv output
      | fastLb5 =>
        have hfri : sys.fri = FriParams.compact400KBFastLb5 :=
          hfriEq.trans (H.hfriP.trans Cryptix.CertiFRI.P3.ZkKeyChecksSound.fri_fastLb5)
        have hlb : sys.fri.logBlowup = 5 := by rw [hfri]; rfl
        have hmaxLb' : sys.maxLogDegree + 1 + 5 ≤ 31 := hmaxLb
        exact outerCompactZk_fixedKeygenFieldBase_core P s₀ k sys T (109 / 512)
          hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
          H.hw H.hrw H.hml H.hck H.hks H.hroot H.hcap H.hplain (H.hplainC rfl)
          H.hfixed H.hheightOk (by rw [hlb]; omega) hN H.hNp (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 12) (by rw [hlb]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.compact400KBFastLb5]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJZk_compact400KBFastLb5
            (sys.withFixedCommit d) hfri H.hcap hmaxLb' k.hidingParams v hs)
          (roundErrJ1Zk_le_128 sys P.bounds.toBounds 12 H.hB H.hG H.hC H.hZ) H.hT
          hAdvU hψ0 Q Nv hNv output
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
  · have hck_def : (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).check = true := by
      rw [Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.zkKeyWith_check k default
          (Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sys T),
        Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.zkKeyWith_eq_self H.hroot]
      exact H.hck
    have h0 :
        (∑ H_or : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dout := keygenComp.run H_or
            let d := projD dout
            verifyCompactZkSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H_or)
              (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
              (output dout a).1 (output dout a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod
                P.bounds
                (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                  (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
                  (output dout a).1 (output dout a).2).preamble)
            (runWithOracle H_or (advU (keygenComp.run H_or)) (permOracleV pinnedOpY) ψ0 Q)) = 0 := by
      refine Finset.sum_eq_zero fun H_or _ => ?_
      unfold measProb sqNorm
      refine Finset.sum_eq_zero fun a _ => ?_
      have hne : ¬ (let dout := keygenComp.run H_or
          let d := projD dout
          verifyCompactZkSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H_or)
            (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod
              P.bounds
              (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble) := fun ⟨haccC, _⟩ => by
        have hdec_d := Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.decodeZkKey_zkKeyWith H.hw H.hrw H.hml
          hck_def (projD (keygenComp.run H_or))
        have hks_d := Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.toSystem_zkKeyWith H.hks H.hroot
          (projD (keygenComp.run H_or))
        exact hfriEq (verifyCompactZkSpongeAccepts_spec hdec_d hks_d haccC).2.2.1
      simp [proj, hne]
    rw [h0, mul_zero]; positivity

private theorem outerCompactZk_fixedKeygenFieldBase_core_withCap
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (P : Profile) (s₀ : Digest) (k : ZkKey) (sys : System Goldilocks Digest)
    (cap : ℕ) (htwoFull : sys.maxLogDegree ≤ 32)
    (T : FixedTrace Goldilocks) (θ : ℝ) {d₀ : Digest}
    (hstepMax : starkSpongeMaxSteps P.bounds.toBounds 32 ≤ stepMax)
    (hchunkMax : singleZkSpongeChunkMax sys k.hidingParams P.bounds.toBounds 3 32 ≤ chunkMax)
    (hrowMax : singleZkSpongeRowMax sys k.hidingParams 3 3 Cryptix.CertiFRI.P3.DomainSep.saltLen ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_all : ℕ) (hNT_all : keygenComp.QueryBound NT_all)
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) =
        sharedFixedRootZkH sys T Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
          stepMax chunkMax rowMax H)
    (hw : k.key.wireOk = true) (hrw : k.randomizerWidth < 65536) (hml : k.minLogDegree < 65536)
    (hck : k.check = true) (hks : k.toSystem = some sys)
    (hroot : k.key.preprocessedCommit = some #[d₀])
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hplainC : Admissible.constraintsPlainOk sys = true)
    (hfixed : sys.FixedOk) (hheightOk : (systemWithMaxLogDegree sys cap).HeightOk)
    (htwo : cap + 1 + sys.fri.logBlowup ≤ 32)
    {N : ℕ} (hN : BoundsLE (systemWithMaxLogDegree sys cap) P.bounds.toBounds N)
    (hNp : N < Goldilocks.order)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : defaultTensorChallengeCap ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (hpcs : ∀ (d : Digest) (v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model)
      (hs : SupportedZk starkModel ((systemWithMaxLogDegree sys cap).withFixedCommit d)
        k.hidingParams v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri
              (v.shapeZk starkModel ((systemWithMaxLogDegree sys cap).withFixedCommit d)
                k.hidingParams)))
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk starkModel
              ((systemWithMaxLogDegree sys cap).withFixedCommit d) k.hidingParams hs hcap) θ
            (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1Zk starkModel (systemWithMaxLogDegree sys cap) P.bounds.toBounds L
      (zetaBoundZkMasked (systemWithMaxLogDegree sys cap)) εpcs i ≤ εmax)
    (hT : fixedTraceOkZk sys T = true)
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
        verifyCompactZkSpongeAcceptsWithCap cap P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
          (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
          (output dout a).1 (output dout a).2 = true ∧
        ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod P.bounds
            (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
              (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
              (output dout a).1 (output dout a).2).preamble)] :
    let NT := fixedRootQueriesZk starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyCompactZkSpongeAcceptsWithCap cap P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
            (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod P.bounds
              (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      32 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  set sysCap := systemWithMaxLogDegree sys cap
  let attempt : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      SAttemptPrunedZk Goldilocks GoldilocksExt3 Digest Cryptix.CertiFRI.P3.DomainSep.Salt :=
    fun dout a => Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
      (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
      (output dout a).1 (output dout a).2
  have hmain := stdQro_verifySingleMultiZk_fixedKeygenFieldBase_dom_aux s₀ sysCap T k.hidingParams
    Cryptix.CertiFRI.P3.TranscriptSimZk.saltEmbed Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk hcap θ
    P.bounds hstepMax hchunkMax hrowMax keygenComp d0 projD NT_all hNT_all hkg_proj
    hplain hfixed hheightOk htwo hN hNp hθ0 hθ1 hgap hL hεpcs h0
    hfslots hslots hcommit hquery hwidth hpcs hε hT hAdvU hψ0 Q Nv hNv attempt
  have hck_def : (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).check = true := by
    rw [Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.zkKeyWith_check k default d₀,
      Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.zkKeyWith_eq_self hroot]
    exact hck
  have hmono :
      (∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyCompactZkSpongeAcceptsWithCap cap P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
            (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod P.bounds
              (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q)) ≤
      (∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sysCap.withFixedCommit d)
            k.hidingParams Cryptix.CertiFRI.P3.TranscriptSimZk.saltEmbed
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
          SingleCoveredZk P.bounds.toBounds (attempt dout a) ∧
          ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sysCap T (attempt dout a).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q)) := by
    refine Finset.sum_le_sum fun H _ => measProb_mono (fun a ha => ?_) _
    set dout := keygenComp.run H
    set d := projD dout
    have hdec_d : decodeZkKey (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d)) =
        some (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d) :=
      Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.decodeZkKey_zkKeyWith hw hrw hml hck_def d
    obtain ⟨hacc_uncap, hdeg⟩ := verifyCompactZkSpongeAcceptsWithCap_spec hdec_d ha.1
    have hshape_eq : (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d).compactShape =
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape :=
      compactShape_zkKeyWith k d
    rw [hshape_eq] at hdeg
    obtain ⟨hver, hcov, hnotF⟩ := compactZk_fieldPlainFixedBase_event_imp hw hrw hml hck_def hks
      hroot hplainC hT htwoFull hacc_uncap ha.2
    have hverCap : verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel
        (sysCap.withFixedCommit d) k.hidingParams Cryptix.CertiFRI.P3.TranscriptSimZk.saltEmbed
        (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true := by
      rw [withFixedCommit_systemWithMaxLogDegree]
      exact verifyTensorMultiArityPrunedSpongeAcceptsZk_withMaxLogDegree hver hdeg
    have hnotFCap : ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sysCap T
        (attempt dout a).preamble :=
      fun h => hnotF (oneShardStatementHoldsFieldFixedBaseZk_systemWithMaxLogDegree.mp h)
    exact ⟨hverCap, hcov, hnotFCap⟩
  exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans hmain

/-- **Non-vacuous tightened `64.0b` shape witness for hiding (`--stark-zk`) 1-shard `OuterZkCompact`**
(`balanced` cap `21`, `fast` cap `23`, or `ultra` cap `18`) compatible with real decoded hiding
wire keys (`ZkKey.toSystem` sets `sys.maxLogDegree = 26` at `logBlowup = 4`): checks admissibility
(including fixed-table heights `≤ 2 ^ cap`) and the exact 133-bit numeric inequalities on
`systemWithMaxLogDegree sys cap`, while active proof trace degrees are enforced fail-closed at
runtime by `verifyCompactZkSpongeAcceptsWithCap (outerCompact64Cap true sys.fri)`. -/
inductive OuterZkCompact64Shape (sys : System Goldilocks Digest) (P : Profile) : Prop where
  | balanced
      (hfri : sys.fri = FriParams.compact400KBBalanced)
      (hcapLe : 21 ≤ sys.maxLogDegree)
      (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ 32)
      (hadm : (systemWithMaxLogDegree sys 21).admissible = true)
      (hplainC : Admissible.constraintsPlainOk sys = true)
      {N : ℕ} (hN : BoundsLE (systemWithMaxLogDegree sys 21) P.bounds.toBounds N)
      (hNp : N < Goldilocks.order)
      (hB : 4 * 2 ^ 133 * (12 * (2 * itemBound (systemWithMaxLogDegree sys 21) P.bounds.toBounds)) ≤
        3 * Goldilocks.order ^ 3)
      (hG : 4 * 2 ^ 133 * (12 * (2 * itemBound (systemWithMaxLogDegree sys 21) P.bounds.toBounds *
        lenBound (systemWithMaxLogDegree sys 21) P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
      (hC : 4 * 2 ^ 133 * (12 * (constraintBound (systemWithMaxLogDegree sys 21) 3 - 1)) ≤
        3 * Goldilocks.order ^ 3)
      (hZ : 4 * 2 ^ 133 * (12 * zetaBoundZkMasked (systemWithMaxLogDegree sys 21) +
        cosetBoundZk (systemWithMaxLogDegree sys 21)) ≤ 3 * Goldilocks.order ^ 3)
  | fast
      (hfri : sys.fri = FriParams.compact400KBFast)
      (hcapLe : 23 ≤ sys.maxLogDegree)
      (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ 32)
      (hadm : (systemWithMaxLogDegree sys 23).admissible = true)
      (hplainC : Admissible.constraintsPlainOk sys = true)
      {N : ℕ} (hN : BoundsLE (systemWithMaxLogDegree sys 23) P.bounds.toBounds N)
      (hNp : N < Goldilocks.order)
      (hB : 4 * 2 ^ 133 * (9 * (2 * itemBound (systemWithMaxLogDegree sys 23) P.bounds.toBounds)) ≤
        3 * Goldilocks.order ^ 3)
      (hG : 4 * 2 ^ 133 * (9 * (2 * itemBound (systemWithMaxLogDegree sys 23) P.bounds.toBounds *
        lenBound (systemWithMaxLogDegree sys 23) P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
      (hC : 4 * 2 ^ 133 * (9 * (constraintBound (systemWithMaxLogDegree sys 23) 3 - 1)) ≤
        3 * Goldilocks.order ^ 3)
      (hZ : 4 * 2 ^ 133 * (9 * zetaBoundZkMasked (systemWithMaxLogDegree sys 23) +
        cosetBoundZk (systemWithMaxLogDegree sys 23)) ≤ 3 * Goldilocks.order ^ 3)
  | ultra
      (hfri : sys.fri = FriParams.ultraCompact400KBZk)
      (hcapLe : 18 ≤ sys.maxLogDegree)
      (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ 32)
      (hadm : (systemWithMaxLogDegree sys 18).admissible = true)
      (hplainC : Admissible.constraintsPlainOk sys = true)
      {N : ℕ} (hN : BoundsLE (systemWithMaxLogDegree sys 18) P.bounds.toBounds N)
      (hNp : N < Goldilocks.order)
      (hB : 4 * 2 ^ 133 * (18 * (2 * itemBound (systemWithMaxLogDegree sys 18) P.bounds.toBounds)) ≤
        3 * Goldilocks.order ^ 3)
      (hG : 4 * 2 ^ 133 * (18 * (2 * itemBound (systemWithMaxLogDegree sys 18) P.bounds.toBounds *
        lenBound (systemWithMaxLogDegree sys 18) P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
      (hC : 4 * 2 ^ 133 * (18 * (constraintBound (systemWithMaxLogDegree sys 18) 3 - 1)) ≤
        3 * Goldilocks.order ^ 3)
      (hZ : 4 * 2 ^ 133 * (18 * zetaBoundZkMasked (systemWithMaxLogDegree sys 18) +
        cosetBoundZk (systemWithMaxLogDegree sys 18)) ≤ 3 * Goldilocks.order ^ 3)

/-- **Non-vacuous tightened `64.0b` dominating-domain multi-keygen Standard-QRO soundness for shipped
hiding (`--stark-zk`) 1-shard `OuterZkCompact` (`verifyCompactZkSpongeAcceptsWithCap`)** under any
`OuterZkCompact64Shape sys P` and real decoded wire key `k.toSystem = some sys`, yielding
**`OneShardStatementHoldsFieldPlainFixedBaseZk`**! -/
theorem outerCompactZk_shape64_fixedKeygenFieldBase_stdQro64_shared
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (P : Profile) (s₀ : Digest) {k : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {d₀ : Digest}
    (hw : k.key.wireOk = true) (hrw : k.randomizerWidth < 65536) (hml : k.minLogDegree < 65536)
    (hck : k.check = true) (hks : k.toSystem = some sys)
    (hroot : k.key.preprocessedCommit = some #[d₀]) (hT : fixedTraceOkZk sys T = true)
    (hshape : OuterZkCompact64Shape sys P)
    (hstepMax : starkSpongeMaxSteps P.bounds.toBounds 32 ≤ stepMax)
    (hchunkMax : singleZkSpongeChunkMax sys k.hidingParams P.bounds.toBounds 3 32 ≤ chunkMax)
    (hrowMax : singleZkSpongeRowMax sys k.hidingParams 3 3 Cryptix.CertiFRI.P3.DomainSep.saltLen ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (fixedRootQueriesZk starkModel sys T + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) =
        sharedFixedRootZkH sys T Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
          stepMax chunkMax rowMax H)
    (hfslots : defaultTensorChallengeCap ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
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
    (hQ : Q + Nv + 2 * fixedRootQueriesZk starkModel sys T + NT_aux ≤ 2 ^ 64)
    (hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
    (output : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      ByteArray × ByteArray)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        verifyCompactZkSpongeAcceptsWithCap (outerCompact64Cap true sys.fri) P s₀
          (sharedSpongeOracle stepMax chunkMax rowMax H)
          (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
          (output dout a).1 (output dout a).2 = true ∧
        ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod P.bounds
            (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
              (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
              (output dout a).1 (output dout a).2).preamble)] :
    let NT := fixedRootQueriesZk starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyCompactZkSpongeAcceptsWithCap (outerCompact64Cap true sys.fri) P s₀
            (sharedSpongeOracle stepMax chunkMax rowMax H)
            (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod P.bounds
              (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  intro NT
  have hnat : Q + Nv + NT + (NT + NT_aux) = Q + Nv + 2 * NT + NT_aux := by omega
  cases hshape with
  | balanced hfri _ htwo hadm hplainC hN hNp hB hG hC hZ =>
    obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
    have hcapEq : outerCompact64Cap true sys.fri = 21 := by
      rw [hfri]; exact outerCompact64Cap_balanced true
    have hmain := outerCompactZk_fixedKeygenFieldBase_core_withCap P s₀ k sys 21
      (by omega) T (289 / 1024)
      hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
      hw hrw hml hck hks hroot hcap hplain hplainC hfixed hheightOk (by rw [hlb]; omega) hN hNp
      (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 12) (by rw [hlb]; norm_num)
      (by positivity) (by positivity) hfslots hslots
      (by rw [hfri]; exact Nat.zero_le _)
      (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
      (fun d v hs => rbrSound_pcsTensorMultiJointJZk_compact400KBBalanced_289_133
        ((systemWithMaxLogDegree sys 21).withFixedCommit d) hfri hcap le_rfl k.hidingParams v hs)
      (roundErrJ1Zk_le_133 (systemWithMaxLogDegree sys 21) P.bounds.toBounds 12 hB hG hC hZ)
      hT hAdvU hψ0 Q Nv hNv output
    dsimp only at hmain
    rw [hnat] at hmain
    have hbound := hmain.trans
      (qrom64_bound_7_8_shared_aux le_rfl hQ (card_pinnedSpongeAns_ge fslots slots width))
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
      measProb_mono (fun a ha => by rw [hcapEq] at ha; exact ha) _) (by positivity)).trans hbound
  | fast hfri _ htwo hadm hplainC hN hNp hB hG hC hZ =>
    obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
    have hcapEq : outerCompact64Cap true sys.fri = 23 := by
      rw [hfri]; exact outerCompact64Cap_fast true
    have hmain := outerCompactZk_fixedKeygenFieldBase_core_withCap P s₀ k sys 23
      (by omega) T (75 / 256)
      hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
      hw hrw hml hck hks hroot hcap hplain hplainC hfixed hheightOk (by rw [hlb]; omega) hN hNp
      (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 9) (by rw [hlb]; norm_num)
      (by positivity) (by positivity) hfslots hslots
      (by rw [hfri]; exact Nat.zero_le _)
      (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
      (fun d v hs => rbrSound_pcsTensorMultiJointJZk_compact400KBFast_75_133
        ((systemWithMaxLogDegree sys 23).withFixedCommit d) hfri hcap le_rfl k.hidingParams v hs)
      (roundErrJ1Zk_le_133 (systemWithMaxLogDegree sys 23) P.bounds.toBounds 9 hB hG hC hZ)
      hT hAdvU hψ0 Q Nv hNv output
    dsimp only at hmain
    rw [hnat] at hmain
    have hbound := hmain.trans
      (qrom64_bound_7_8_shared_aux le_rfl hQ (card_pinnedSpongeAns_ge fslots slots width))
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
      measProb_mono (fun a ha => by rw [hcapEq] at ha; exact ha) _) (by positivity)).trans hbound
  | ultra hfri _ htwo hadm hplainC hN hNp hB hG hC hZ =>
    obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
    have hcapEq : outerCompact64Cap true sys.fri = 18 := by
      rw [hfri]; exact outerCompact64Cap_ultraZk true
    have hmain := outerCompactZk_fixedKeygenFieldBase_core_withCap P s₀ k sys 18
      (by omega) T (139 / 512)
      hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
      hw hrw hml hck hks hroot hcap hplain hplainC hfixed hheightOk (by rw [hlb]; omega) hN hNp
      (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 18) (by rw [hlb]; norm_num)
      (by positivity) (by positivity) hfslots hslots
      (by rw [hfri]; exact Nat.zero_le _)
      (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
      (fun d v hs => rbrSound_pcsTensorMultiJointJZk_ultraCompact400KBZk_139_133
        ((systemWithMaxLogDegree sys 18).withFixedCommit d) hfri hcap le_rfl k.hidingParams v hs)
      (roundErrJ1Zk_le_133 (systemWithMaxLogDegree sys 18) P.bounds.toBounds 18 hB hG hC hZ)
      hT hAdvU hψ0 Q Nv hNv output
    dsimp only at hmain
    rw [hnat] at hmain
    have hbound := hmain.trans
      (qrom64_bound_7_8_shared_aux le_rfl hQ (card_pinnedSpongeAns_ge fslots slots width))
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
      measProb_mono (fun a ha => by rw [hcapEq] at ha; exact ha) _) (by positivity)).trans hbound

end HidingOuterDomEngine


/-! ### Mechanical `#guard_msgs (whitespace := lax) in #print axioms` Audit Fences -/

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactZk_imported_fixedKeygenFieldBase_stdQro61_5_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerCompactZk_imported_fixedKeygenFieldBase_stdQro61_5_shared

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactZk_shape64_fixedKeygenFieldBase_stdQro64_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerCompactZk_shape64_fixedKeygenFieldBase_stdQro64_shared

end Refine.EndToEnd.CompiledIxVMShippedOuterQrom
