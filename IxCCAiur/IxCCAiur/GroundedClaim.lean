import IxCCAiur.GroundCompose
import IxCCAiur.CompiledCert
import IxCCAiur.BigNatChainBridge
import IxCCAiur.BigNatClaim
import IxCCAiur.Sq5BoundHookBelow
import IxCCAiur.Sq7Bridge
import IxCCAiur.CertifiedBuild

/-! # End-to-End Grounded General Claims (`IxCCAiur.GroundedClaim`, `S8-05`)

Closes `S8-05` parts 1 & 2 by lifting every certified artifact (`CompiledCert.Cert`,
`CompiledCert.TypedCert`), Stage-2 Multi-STARK verifier (`Sq7Bridge` / `Aiur.MultiStarkBridge`),
`FirPassCompose.FirChain` + `BigNatLower` + `BigNatChainBridge` + `Sq5BoundHookBelow` theorem
(beyond `natCoreProgram`!), and general `CertifiedBuild.GeneralCertifiedHyps` gate directly into
kernel denotation agreement (`IxCC.Correct.SameDenotation`, `Ix.Kernel.Cached.StrongModel` +
`Ix.Kernel.Denotes`, and concrete `Ix.Kernel.VSet.{u}` under `Ix.Kernel.VSet.OmegaUniverses.{u}`):

1. **Section 1 — Grounded `CompiledCert.Cert` Headlines**:
   - `grounded_cert_accepted_nat_sameDenotation`
   - `grounded_cert_accepted_nat`, `grounded_cert_accepted_nat_VSet`
   - `grounded_cert_accepted_nat_defEq_eq_VSet`
2. **Section 2 — Grounded `CompiledCert.TypedCert` Headlines (Nat, Enum, Extended First-Order ABIs)**:
   - `grounded_typedCert_accepted_nat_sameDenotation`, `grounded_typedCert_accepted_nat`,
     `grounded_typedCert_accepted_nat_VSet`
   - `grounded_typedCert_accepted_enum`, `grounded_typedCert_accepted_enum_VSet`
   - `grounded_typedCert_accepted_word_VSet`, `grounded_typedCert_accepted_natTuple_VSet`,
     `grounded_typedCert_accepted_optionNat_VSet`, `grounded_typedCert_accepted_byteList_VSet`,
     `grounded_typedCert_accepted_byteArray_VSet`
3. **Section 3 — Grounded Stage-2 Multi-STARK General Ix Theorems (`Sq7Bridge` → `Ix.Kernel.Denotes`)**:
   - `accepted_of_stage2_segmented_goldilocks`
   - `grounded_cert_accepted_stage2_goldilocks`, `grounded_cert_accepted_stage2_goldilocks_VSet`
   - `grounded_typed_accepted_stage2_goldilocks`, `grounded_typed_accepted_stage2_goldilocks_VSet`
4. **Section 4 — General `FirPassCompose` + `BigNatLower` + `BigNatChainBridge` Grounded Headlines
   (BEYOND `natCoreProgram`!)**:
   - `grounded_fir_eval_nat_sameDenotation`, `grounded_bigNat_firChain_entry_bounded_sameDenotation`
   - `grounded_bigNat_firChain_accepted_nat_sameDenotation`
   - `grounded_bigNat_firChain_accepted_nat`, `grounded_bigNat_firChain_accepted_nat_VSet`
   - `grounded_bigNat_firChain_stage2_goldilocks_VSet`
   - `grounded_generalCertified_nat_VSet`, `grounded_generalCertified_nat_VSet_of_checks`
5. **Section 5 — Mechanical Axiom Hygiene Fences**:
   - `#guard_msgs in #print axioms` pinning every flagship theorem strictly to
     `[propext, Classical.choice, Quot.sound]`.

Strictly pure Lean 4: zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`,
zero `bv_decide`, zero `partial`, zero `unsafe`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.GroundedClaim

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library Aiur.Optimized
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.AiurBackend.Lower (natLimit objQName qualified entryName)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.TypedRep (Rep scanFeatures enumQName dataQName)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.TypedWorld (checkTypedWorld)
open IxCC.AiurBackend.TypedBackward (natCoreProgram exportParamsOk)
open IxCC.AiurBackend.Claim (Accepted val_natCast_lt vals_of_fields)
open IxCC.AiurBackend.Progress
  (checkShapeCanonNat checkShapeCanonEnum
   natRootOk_of_checkShapeCanonNat canonNat_of_checkShapeCanonNat)
open IxCC.AiurBackend.TypedClaimExt (DataByteListDecl DataByteArrayDecl)
open IxCC.AiurBackend.BigNatLower (BigNatPlan FastRepEnv BigRep lowerProgramWithBigNat)
open IxCC.AiurBackend.BigNatWholeProof
  (BTVR BigLoweredWorld BigPtrEqClockBudgetRelative bigCoreProgram)
open IxCC.AiurBackend.BigNatChainBridge
  (BigBoundSoundBounded decodedTraceROM groupedCircuitDepth romValDepthBound
   typed_entry_backward_sound_big_bound_firChain_bounded)
open IxCC.AiurBackend.CodecBytesBoundSound (BigBoundHookBelow)
open IxCC.AiurBackend.FirPassCompose (FirChain firChain_exports_getElem?)
open IxCC.AiurBackend.Sq5BoundHookBelow
  (groupedCallDepth typed_circuit_sound_big_firChain_bound_relative_below_goldilocks)
open IxCC.AiurBackend.Sq7Bridge
  (compiledCert_accepted_of_stage2_segmented_goldilocks
   typed_circuit_sound_big_of_stage2_segmented_bounded_goldilocks)
open IxCC.AiurBackend.GroundCompose
  (GroundedFrontWitness StrongModelDenotesEqVSet
   acceptedEnv_strongModel groundedFrontWitness_of_checks
   groundCheck_spec exactDeclared_of_arity resTy_nat_of_resultTy
   resTy_enum_of_enumRootCanonOk enumNoAliasB
   ctorNoUnboxB checkShapeCanonWord checkShapeCanonPairNat checkShapeCanonOptionNat
   checkShapeCanonByteList checkShapeCanonByteArray optionNatKExpr
   grounded_accepted_nat_sameDenotation grounded_accepted_nat grounded_accepted_nat_defEq_eq
   grounded_typed_accepted_nat_sameDenotation grounded_typed_accepted_nat
   grounded_typed_accepted_enum
   grounded_typed_accepted_word_VSet grounded_typed_accepted_natTuple_VSet
   grounded_typed_accepted_optionNat_VSet grounded_typed_accepted_byteList_VSet
   grounded_typed_accepted_byteArray_VSet)

/-- Goldilocks base field (`Aiur.Library.U32.Goldilocks.F`, definitionally `Claim.G`). -/
abbrev GF : Type := Claim.G

/-- Transparent alias for the segmented Stage-2 Multi-STARK circuit list over `plan`. -/
abbrev stage2Circuits {F : Type} [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup extDegree : Nat) (romLayout : RomLayout) :
    List (CompiledCircuit F) :=
  lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout

/-- Transparent alias for the trimmed segmented Stage-2 Multi-STARK ledger. -/
noncomputable abbrev stage2Ledger {F : Type} [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (root : Circuit.Message F) (ivlsOf : Nat → List (Nat × Nat))
    (traces : List (CircuitTrace F)) : List F →₀ F :=
  Finsupp.mapDomain Tiling.trimZeros
    ((List.zipWith circuitLedger
        (stage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree romLayout) traces).sum +
      Finsupp.single (Tiling.Bridge.encode callableId root) 1 +
      memsegPreambleLedger romWidths ivlsOf)

universe u w

/-! ## 0. Shared Grounding & Stage-2 Extraction Helpers -/

section CoreHelpers

/-- Any `BTVR` relation landing on a bare `.field y` forces `v = .lit (.nat n)` with
`n < natLimit` and `(n : F) = y` regardless of `br : BigRep` (eliminating `.bigNat`,
`.irr`, `.w32`, `.w64`, `.enum`, `.data`, and `.obj` constructors automatically). -/
theorem btvr_field_inv {F : Type} [Field F] [DecidableEq F]
    {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {h : Heap F}
    {br : BigRep} {v : Fir.Val} {y : F}
    (hbtvr : BTVR P cert plan fast h br v (.field y)) :
    ∃ n : Nat, n < natLimit ∧ v = .lit (.nat n) ∧ (n : F) = y := by
  generalize hw : (Value.field y : SourceValue F) = w at hbtvr
  cases hbtvr with
  | bigNat hp =>
    obtain ⟨ls, hls, -⟩ := hp
    cases hls with
    | nil _ => cases hw
    | cons _ _ _ => cases hw
  | irr => cases hw
  | @nat b n hsmall =>
    cases hw
    exact ⟨n, lt_of_lt_of_le hsmall (Nat.min_le_right b natLimit), rfl, rfl⟩
  | @w8 n hsmall =>
    cases hw
    have h256 : 256 ≤ natLimit := by decide
    exact ⟨n, lt_of_lt_of_le hsmall h256, rfl, rfl⟩
  | @w16 n hsmall =>
    cases hw
    have h65536 : 65536 ≤ natLimit := by decide
    exact ⟨n, lt_of_lt_of_le hsmall h65536, rfl, rfl⟩
  | w32 hw32 =>
    obtain ⟨_, _, _, _, _, _, _, _, _, heq⟩ := hw32
    rw [← hw] at heq
    cases heq
  | w64 hw64 =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heq⟩ := hw64
    rw [← hw] at heq
    cases heq
  | enumVal _ _ _ _ _ => cases hw
  | dataVal _ _ _ _ _ _ _ _ => cases hw
  | dataPtrVal _ _ _ _ _ _ _ _ _ => cases hw
  | obj hbvr =>
    cases hbvr <;> cases hw

/-- **Core Fir-to-Kernel Grounding Lemma (`grounded_fir_eval_nat_sameDenotation`)**:
bridges ANY `Fir.evalCall front.fir kFir g (ns.map (.lit ∘ .nat)) = .ok (.lit (.nat n))`
through `Recheck.runFir`, `Progress.checkShapeCanonNat`, `Compose.source_of_fir_run_of_neverStuck`,
and `IxCC.Correct.groundCheck` (`IxCCGrounding.rootSound`) directly to
`IxCC.Correct.SameDenotation` in every `Ix.Kernel.Model V k.acc.env`. -/
theorem grounded_fir_eval_nat_sameDenotation {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {g : Fir.FunId} (hexp0 : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root))
    {ns : List Nat} (hlen : ns.length = abi.arity)
    {kFir n : Nat}
    (hrun : Fir.evalCall f.fir kFir g (ns.map fun m => .lit (.nat m)) = .ok (.lit (.nat n)))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 ns.length = true) :
    Correct.SameDenotation.{w} k.acc.env
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n) := by
  obtain ⟨root', res, hroot', hres, -, hparams, hG, -⟩ := groundCheck_spec hg
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  have hroot0 : f.src.roots[0]? = some (target, root') := by
    rw [← List.head?_eq_getElem?]; exact hroot
  have hnat := natRootOk_of_checkShapeCanonNat hshape
  unfold SrcShape.natRootOk at hnat
  rw [hroot0] at hnat
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnat
  have hresNat : Correct.resTy f.src root' = some .nat := resTy_nat_of_resultTy hnat.2
  rw [hresNat] at hres
  cases hres
  have harity : ns.length = Correct.arityOf f.src root' := by
    rw [hlen]
    simp [Correct.Abi.arity, hparams]
  have hcov : f.Covered c (0, ns) := .inl (exactDeclared_of_arity hroot harity)
  have hrunFir : Fir.run f.fir kFir g (ns.map fun m => .lit (.nat m)) = .ok (.lit (.nat n)) := by
    rw [Fir.run_eq]; exact hrun
  have hns : Compose.NeverStuck ⟨f.src, f.checked⟩ (0, ns) :=
    Progress.neverStuck_of_checkShapeCanonNat hshape
  obtain ⟨kSrc, val, hSrcRun, hObs⟩ :=
    Compose.source_of_fir_run_of_neverStuck hf hexp0 hrunFir hcov hns
  obtain ⟨v, hsrc, rfl⟩ := Correct.srcRun_ok hroot hSrcRun
  obtain ⟨n', rfl⟩ := canonNat_of_checkShapeCanonNat hroot0 hshape hsrc
  have hObsNat : (some (.nat n') : Option Sem.Obs) = some (.nat n) := hObs
  have hnEq : n' = n := by cases hObsNat; rfl
  subst hnEq
  rw [← harity] at hG
  intro V _ M φ ρ
  exact hG.same M hsrc ⟨_, rfl⟩ φ ρ

/-- **Stage-2 Segmented Multi-STARK → `Claim.Accepted` Bridge (Goldilocks)**:
discharges both `rom.Valid` and `Claim.Accepted prepared i args result` directly from Stage-1 AIR
and Stage-2 rational LogUp satisfaction with `memsegPreambleLedger`. -/
theorem accepted_of_stage2_segmented_goldilocks
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {moduleProg : Aiur.Modules.Program GF} {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} (hname : entry.resolved.name = qualified (entryName i))
    {args : List (SourceValue GF)} {result : Value GF}
    {wires : List (WireValue GF)} {output : WireValue GF}
    (signed : Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Circuit.Message GF}
    (rooted : Depth.erase cfg root =
      Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (Tiling.Grouped.circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP Library.U32.Goldilocks.modulus (ivlsOf w))
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (stage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree romLayout) traces)
    (fixedValid : FixedTablesValid (Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ Tiling.Grouped.allChips plan, Tiling.Bridge.checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (j : Nat)
      (hj : j < (stage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree
        romLayout).length),
      CircuitStage2Satisfied embed β γ
        (stage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree romLayout)[j]
        (traces[j]'(airOk.length_eq.symm ▸ hj)) (acc j) (accInitial j) (accFinal j))
    (hclose :
      ((List.range (stage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree
        romLayout).length).map fun j => accFinal j - accInitial j).sum +
        (fingerprint β γ ((Tiling.Bridge.encode callableId root).map embed))⁻¹ +
        ledgerLogUpSum embed β γ (memsegPreambleLedger romWidths ivlsOf) = 0)
    (hden : ∀ k ∈ (stage2Ledger callableId plan fixedMaps romWidths logBlowup extDegree romLayout
        root ivlsOf traces).support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep : ∀ k ∈ (stage2Ledger callableId plan fixedMaps romWidths logBlowup extDegree romLayout
        root ivlsOf traces).support,
      ∀ k' ∈ (stage2Ledger callableId plan fixedMaps romWidths logBlowup extDegree romLayout
        root ivlsOf traces).support, k' ≠ k → rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := stage2Ledger callableId plan fixedMaps romWidths logBlowup extDegree romLayout
        root ivlsOf traces
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (stage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree romLayout)
      traces < Library.U32.Goldilocks.modulus)
    (hromCnt : List.Forall₂ (fun w tr =>
        (extractRomEntries w romLayout tr).length + 1 < Library.U32.Goldilocks.modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < Library.U32.Goldilocks.modulus)
    (hmemWidth : ∀ c ∈ Tiling.Grouped.allChips plan,
      ∀ m ∈ c.memory, m.value.words.length < Library.U32.Goldilocks.modulus)
    (hshaped : Tiling.Bridge.Shaped.check (Depth.system cfg physical.system)
      (Tiling.Grouped.allChips plan) callableId root Library.U32.Goldilocks.modulus = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧ Accepted prepared i args result := by
  have hsum0 := batch_stage2_logup_eq_trimmed_sum embed β γ
    (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
    traces acc accInitial accFinal (Tiling.Bridge.encode callableId root)
    (memsegPreambleLedger romWidths ivlsOf) airOk.length_eq.symm hstage2 hclose
  have hbal : stage2Ledger callableId plan fixedMaps romWidths logBlowup extDegree romLayout
      root ivlsOf traces = 0 :=
    trimmed_ledger_zero_of_logup_sum embed β γ _ hden hsep hnonroot hsum0
  have hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup true
      extDegree romLayout root (memsegPreambleLedger romWidths ivlsOf) traces :=
    ⟨airOk, fixedValid, enablesOk, memsegPreambleLedger_head romWidths ivlsOf, hbal⟩
  obtain ⟨⟨certified, bits, activated⟩, hromValid, wrows, _, hbound, hchecked⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_segmented_goldilocks compiled.circuit
      physical plan certOK callableId idOk names fixedMaps romWidths hndRom
      logBlowup extDegree romLayout root ivlsOf hdisj traces hsat hrowsBound hbudget hromCnt
      hromWidths hmemWidth hshaped hctxEmpty
  exact ⟨hromValid, ⟨id, compiled, physical, cfg, plan, external, entry,
    extractWidthROM romWidths romLayout (romTracesOf callableId plan fixedMaps logBlowup traces),
    wires, output, root, wrows, certified, bits, activated, selected, hname,
    hromValid, signed, rooted, outside, hbound, hchecked, arguments, decoded⟩⟩

/-- Discharges `Progress.checkShapeCanonNat` automatically from `GeneralCertifiedHyps.shapeCanonSpec`
when `Correct.groundCheck` reports `abi.result = .nat` (refuting the enumeration disjunct). -/
private theorem checkShapeCanonNat_of_generalCertifiedHyps
    {l : Driver.TypedLinked} {fr : Driver.Front} {arity fuelEraseMin : Nat}
    {inlineFuseEnabled : Bool}
    (hyps : CertifiedBuild.GeneralCertifiedHyps l fr arity fuelEraseMin inlineFuseEnabled)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck fr.input.kernel fr.levels.src fr.levels.checked fr.cert.relevance
      view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : fr.levels.src.roots.head? = some (target, root)) :
    checkShapeCanonNat fr.levels.src (IxCC.SrcShape.Produce.produce fr.levels.src root) 0 arity = true := by
  obtain ⟨root', res, hroot', hres, -, -, -, hRes⟩ := groundCheck_spec hg
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  cases res with
  | «enum» D =>
    obtain ⟨addrs, hresA, -⟩ := hRes
    rw [hresA] at hnat
    cases hnat
  | nat =>
    obtain ⟨addr0, c0, hroot0, hdisj⟩ := hyps.shapeCanonSpec
    have hhead0 : fr.levels.src.roots[0]? = some (target, root') := by
      rw [← List.head?_eq_getElem?]; exact hroot
    have hc0 : c0 = root' := (Prod.mk.inj (Option.some.inj (hroot0.symm.trans hhead0))).2
    subst hc0
    rcases hdisj with hNatShape | ⟨D, hEnumShape⟩
    · exact hNatShape
    · have hresEnum : Correct.resTy fr.levels.src c0 = some (.enum D) :=
        resTy_enum_of_enumRootCanonOk hhead0 (Progress.enumRootCanonOk_of_checkShapeCanonEnum hEnumShape)
      rw [hresEnum] at hres
      cases hres

end CoreHelpers

/-! ## 1. Grounded `CompiledCert.Cert` Headlines (`SameDenotation`, `Denotes`, `VSet.{u}`) -/

section GroundedCert

/-- **Grounded `CompiledCert.Cert` → `IxCC.Correct.SameDenotation`**:
composes a compiled artifact certificate (`cert.lowered`, `cert.worldOk`, `cert.depthPlanOk`) and
`cert.plan.checkMemo = .ok ()` directly with `GroundCompose.grounded_accepted_nat_sameDenotation`. -/
theorem grounded_cert_accepted_nat_sameDenotation {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {prog : Aiur.Generic.Program Nat} {moduleProg : Aiur.Modules.Program GF}
    {prepared : Aiur.Modules.Prepared moduleProg} {g : Fir.FunId}
    (cert : CompiledCert.Cert (P := f.fir) (prog := prog) prepared 0)
    (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {rootC : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, rootC))
    {as : List GF} {y : GF} (hlen : as.length = abi.arity)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums =
      some (.construct objQName "N" [.field y]))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true) :
    Correct.SameDenotation.{w} k.acc.env
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd rootC) [])
        ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
      (Grounding.litE y.val) :=
  grounded_accepted_nat_sameDenotation hf cert.lowered prepared cert.worldOk hexp hg hroot hlen
    (cert.accepted_of_checkMemo valid signed rooted outside bound checked arguments decoded) hshape

/-- **Grounded `CompiledCert.Cert` → `Ix.Kernel.Denotes` (arbitrary `(V : Type w) [SetTheory V]`)**:
constructs an actual `Ix.Kernel.Cached.StrongModel V inp.kernel.acc.env` and proves denotation
agreement directly from `CompiledCert.Cert` + `cert.plan.checkMemo = .ok ()`. -/
theorem grounded_cert_accepted_nat (V : Type w) [Ix.Kernel.SetTheory V]
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {prog : Aiur.Generic.Program Nat} {moduleProg : Aiur.Modules.Program GF}
    {prepared : Aiur.Modules.Prepared moduleProg} {g : Fir.FunId}
    (cert : CompiledCert.Cert (P := f.fir) (prog := prog) prepared 0)
    (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {rootC : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, rootC))
    {as : List GF} {y : GF} (hlen : as.length = abi.arity)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums =
      some (.construct objQName "N" [.field y]))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true) :
    GroundedFrontWitness.{w} env limits cfg inp c f ∧
      Correct.keyOf inp.kernel.acc target = some (Correct.keyMap inp.kernel.rd rootC) ∧
      ∃ sm : Ix.Kernel.Cached.StrongModel V inp.kernel.acc.env,
        ∀ (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → V),
          ∃ X,
            Ix.Kernel.Denotes sm.model.cval inp.kernel.acc.env φ ρ
              (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd rootC) [])
                ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr))) X ∧
            Ix.Kernel.Denotes sm.model.cval inp.kernel.acc.env φ ρ
              (Grounding.litE y.val) X := by
  obtain ⟨hwit, hkey, hsame⟩ :=
    grounded_accepted_nat.{w} hacc hrd hcanonRel hf cert.lowered prepared cert.worldOk hexp
      hg hroot hlen
      (cert.accepted_of_checkMemo valid signed rooted outside bound checked arguments decoded) hshape
  obtain ⟨sm⟩ := acceptedEnv_strongModel V inp.kernel.acc
  exact ⟨hwit, hkey, sm, fun φ ρ => hsame V sm.model φ ρ⟩

/-- **Concrete `Ix.Kernel.VSet.{u}` Grounded `CompiledCert.Cert` Headline (`S8-05`)**:
eliminates the abstract `Ix.Kernel.SetTheory V` typeclass parameter completely under
`hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}`. -/
theorem grounded_cert_accepted_nat_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {prog : Aiur.Generic.Program Nat} {moduleProg : Aiur.Modules.Program GF}
    {prepared : Aiur.Modules.Prepared moduleProg} {g : Fir.FunId}
    (cert : CompiledCert.Cert (P := f.fir) (prog := prog) prepared 0)
    (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {rootC : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, rootC))
    {as : List GF} {y : GF} (hlen : as.length = abi.arity)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums =
      some (.construct objQName "N" [.field y]))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true) :
    GroundedFrontWitness.{u + 1} env limits cfg inp c f ∧
      Correct.keyOf inp.kernel.acc target = some (Correct.keyMap inp.kernel.rd rootC) ∧
      StrongModelDenotesEqVSet hΩ inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd rootC) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact grounded_cert_accepted_nat Ix.Kernel.VSet.{u} hacc hrd hcanonRel hf cert hexp hg hroot
    hlen valid signed rooted outside bound checked arguments decoded hshape

/-- **Concrete `VSet.{u}` Numerical Equality Against Kernel `DefEq` for `CompiledCert.Cert`**:
proves literally `y.val = n` with zero abstract `SetTheory` typeclass parameter. -/
theorem grounded_cert_accepted_nat_defEq_eq_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {prog : Aiur.Generic.Program Nat} {moduleProg : Aiur.Modules.Program GF}
    {prepared : Aiur.Modules.Prepared moduleProg} {g : Fir.FunId}
    (cert : CompiledCert.Cert (P := f.fir) (prog := prog) prepared 0)
    (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {rootC : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, rootC))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {as : List GF} {y : GF} (hlen : as.length = abi.arity)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums =
      some (.construct objQName "N" [.field y]))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true)
    {n : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd rootC) [])
        ((as.map ZMod.val).map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd rootC) [])
        ((as.map ZMod.val).map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n)) :
    y.val = n := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact grounded_accepted_nat_defEq_eq Ix.Kernel.VSet.{u} hf cert.lowered prepared cert.worldOk
    hexp hg hroot hrec hlen
    (cert.accepted_of_checkMemo valid signed rooted outside bound checked arguments decoded)
    hshape hi₁ hi₂ hde

end GroundedCert

/-! ## 2. Grounded `CompiledCert.TypedCert` Headlines (Nat, Enum, Extended First-Order ABIs) -/

section GroundedTypedCert

/-- **Grounded `CompiledCert.TypedCert` (unboxed `Nat`) → `IxCC.Correct.SameDenotation`**. -/
theorem grounded_typedCert_accepted_nat_sameDenotation {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program GF} {prepared : Aiur.Modules.Prepared moduleProg}
    {g : Fir.FunId}
    (cert : CompiledCert.TypedCert (P := f.fir) (shapeCert := shapeCert)
      (sched := sched) (lp := lp) prepared 0)
    (hexp : f.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {rootC : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, rootC))
    {as : List GF} {y : GF} (hlen : as.length = abi.arity)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.field y))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true) :
    Correct.SameDenotation.{w} k.acc.env
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd rootC) [])
        ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
      (Grounding.litE y.val) :=
  grounded_typed_accepted_nat_sameDenotation hf cert.natCoreOk cert.lowered prepared cert.worldOk
    hexp hret hfn hg hroot hlen
    (cert.accepted_of_checkMemo valid signed rooted outside bound checked arguments decoded) hshape

/-- **Grounded `CompiledCert.TypedCert` (unboxed `Nat`) → `Ix.Kernel.Denotes`**
(arbitrary `(V : Type w) [Ix.Kernel.SetTheory V]`). -/
theorem grounded_typedCert_accepted_nat (V : Type w) [Ix.Kernel.SetTheory V]
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program GF} {prepared : Aiur.Modules.Prepared moduleProg}
    {g : Fir.FunId}
    (cert : CompiledCert.TypedCert (P := f.fir) (shapeCert := shapeCert)
      (sched := sched) (lp := lp) prepared 0)
    (hexp : f.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {rootC : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, rootC))
    {as : List GF} {y : GF} (hlen : as.length = abi.arity)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.field y))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true) :
    GroundedFrontWitness.{w} env limits cfg inp c f ∧
      Correct.keyOf inp.kernel.acc target = some (Correct.keyMap inp.kernel.rd rootC) ∧
      ∃ sm : Ix.Kernel.Cached.StrongModel V inp.kernel.acc.env,
        ∀ (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → V),
          ∃ X,
            Ix.Kernel.Denotes sm.model.cval inp.kernel.acc.env φ ρ
              (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd rootC) [])
                ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr))) X ∧
            Ix.Kernel.Denotes sm.model.cval inp.kernel.acc.env φ ρ
              (Grounding.litE y.val) X := by
  obtain ⟨hwit, hkey, hsame⟩ :=
    grounded_typed_accepted_nat.{w} hacc hrd hcanonRel hf cert.natCoreOk cert.lowered prepared
      cert.worldOk hexp hret hfn hg hroot hlen
      (cert.accepted_of_checkMemo valid signed rooted outside bound checked arguments decoded) hshape
  obtain ⟨sm⟩ := acceptedEnv_strongModel V inp.kernel.acc
  exact ⟨hwit, hkey, sm, fun φ ρ => hsame V sm.model φ ρ⟩

/-- **Concrete `VSet.{u}` Grounded `CompiledCert.TypedCert` (unboxed `Nat`) Headline**. -/
theorem grounded_typedCert_accepted_nat_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program GF} {prepared : Aiur.Modules.Prepared moduleProg}
    {g : Fir.FunId}
    (cert : CompiledCert.TypedCert (P := f.fir) (shapeCert := shapeCert)
      (sched := sched) (lp := lp) prepared 0)
    (hexp : f.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {rootC : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, rootC))
    {as : List GF} {y : GF} (hlen : as.length = abi.arity)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.field y))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true) :
    GroundedFrontWitness.{u + 1} env limits cfg inp c f ∧
      Correct.keyOf inp.kernel.acc target = some (Correct.keyMap inp.kernel.rd rootC) ∧
      StrongModelDenotesEqVSet hΩ inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd rootC) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact grounded_typedCert_accepted_nat Ix.Kernel.VSet.{u} hacc hrd hcanonRel hf cert hexp hret
    hfn hg hroot hlen valid signed rooted outside bound checked arguments decoded hshape

/-- **Grounded `CompiledCert.TypedCert` (enumeration) → `Ix.Kernel.Denotes`**
(arbitrary `(V : Type w) [Ix.Kernel.SetTheory V]`). -/
theorem grounded_typedCert_accepted_enum (V : Type w) [Ix.Kernel.SetTheory V]
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program GF} {prepared : Aiur.Modules.Prepared moduleProg}
    {g : Fir.FunId}
    (cert : CompiledCert.TypedCert (P := f.fir) (shapeCert := shapeCert)
      (sched := sched) (lp := lp) prepared 0)
    (hexp : f.fir.exports[0]? = some g)
    {ind : Src.CId} (hret : lp.exportReps[0]? = some (.enum ind))
    {idx : Nat} {entry : Lam.CtorInfo} {cid : Src.CId}
    (hget : f.fir.ctors[idx]? = some entry) (hkey : entry.key = .src cid)
    {view : Correct.View} {target : Ixon.Address} {rootC D : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, rootC))
    {as : List GF} (hlen : as.length = abi.arity)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums =
      some (.construct (enumQName ind) (Lower.ctorNameOf idx entry.key) []))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonEnum f.src shapes 0 as.length D = true)
    (hnoa : enumNoAliasB f.src f.checked D = true) :
    GroundedFrontWitness.{w} env limits cfg inp c f ∧
      Correct.keyOf inp.kernel.acc target = some (Correct.keyMap inp.kernel.rd rootC) ∧
      Correct.keyOf inp.kernel.acc (f.src.addr cid) = some (Correct.keyMap inp.kernel.rd cid) ∧
      ∃ sm : Ix.Kernel.Cached.StrongModel V inp.kernel.acc.env,
        ∀ (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → V),
          ∃ X,
            Ix.Kernel.Denotes sm.model.cval inp.kernel.acc.env φ ρ
              (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd rootC) [])
                ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr))) X ∧
            Ix.Kernel.Denotes sm.model.cval inp.kernel.acc.env φ ρ
              (.const (Correct.keyMap inp.kernel.rd cid) []) X := by
  obtain ⟨hwit, hkeyR, hkeyC, hsame⟩ :=
    grounded_typed_accepted_enum.{w} hacc hrd hcanonRel hf cert.natCoreOk cert.lowered prepared
      cert.worldOk hexp hret hget hkey hg hroot hlen
      (cert.accepted_of_checkMemo valid signed rooted outside bound checked arguments decoded)
      hshape hnoa
  obtain ⟨sm⟩ := acceptedEnv_strongModel V inp.kernel.acc
  exact ⟨hwit, hkeyR, hkeyC, sm, fun φ ρ => hsame V sm.model φ ρ⟩

/-- **Concrete `VSet.{u}` Grounded `CompiledCert.TypedCert` (enumeration) Headline**. -/
theorem grounded_typedCert_accepted_enum_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program GF} {prepared : Aiur.Modules.Prepared moduleProg}
    {g : Fir.FunId}
    (cert : CompiledCert.TypedCert (P := f.fir) (shapeCert := shapeCert)
      (sched := sched) (lp := lp) prepared 0)
    (hexp : f.fir.exports[0]? = some g)
    {ind : Src.CId} (hret : lp.exportReps[0]? = some (.enum ind))
    {idx : Nat} {entry : Lam.CtorInfo} {cid : Src.CId}
    (hget : f.fir.ctors[idx]? = some entry) (hkey : entry.key = .src cid)
    {view : Correct.View} {target : Ixon.Address} {rootC D : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, rootC))
    {as : List GF} (hlen : as.length = abi.arity)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums =
      some (.construct (enumQName ind) (Lower.ctorNameOf idx entry.key) []))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonEnum f.src shapes 0 as.length D = true)
    (hnoa : enumNoAliasB f.src f.checked D = true) :
    GroundedFrontWitness.{u + 1} env limits cfg inp c f ∧
      Correct.keyOf inp.kernel.acc target = some (Correct.keyMap inp.kernel.rd rootC) ∧
      Correct.keyOf inp.kernel.acc (f.src.addr cid) = some (Correct.keyMap inp.kernel.rd cid) ∧
      StrongModelDenotesEqVSet hΩ inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd rootC) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (.const (Correct.keyMap inp.kernel.rd cid) []) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact grounded_typedCert_accepted_enum Ix.Kernel.VSet.{u} hacc hrd hcanonRel hf cert hexp hret
    hget hkey hg hroot hlen valid signed rooted outside bound checked arguments decoded hshape hnoa

/-- **Concrete `VSet.{u}` Grounded `CompiledCert.TypedCert` (fixed-width `Word`) Headline**. -/
theorem grounded_typedCert_accepted_word_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program GF} {prepared : Aiur.Modules.Prepared moduleProg}
    {g : Fir.FunId}
    (cert : CompiledCert.TypedCert (P := f.fir) (shapeCert := shapeCert)
      (sched := sched) (lp := lp) prepared 0)
    (hexp : f.fir.exports[0]? = some g)
    {retR : Rep} {width : Src.Width}
    (hret : lp.exportReps[0]? = some retR)
    (hfn : retR.isFieldNat = true) (hbd : retR.fieldBound ≤ width.size)
    {sch : Correct.ExtSchemaP} {target : Ixon.Address} {rootC : Src.CId}
    {extraSeeds : List Src.CId} {sig : List Correct.FoTyExtP × Correct.FoTyExtP}
    {as : List GF} {y : GF}
    (hg : Correct.groundCheckExt inp.kernel f.src c.relevance sch
      (List.replicate as.length .nat) (.word width) target extraSeeds = .ok sig)
    (hroot : f.src.roots.head? = some (target, rootC))
    (hlen : as.length = Correct.arityOf f.src rootC)
    (hResC : Grounding.WordCanonFacts f.src
      (Grounding.selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
        (Correct.closureOfExt f.src rootC extraSeeds))
      sch.toGrounding (Correct.keyMap inp.kernel.rd)
      (Correct.lpsMap inp.kernel.acc.env (Correct.keyMap inp.kernel.rd))
      (· ∈ Correct.closureOfExt f.src rootC extraSeeds) width)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.field y))
    {shapes : SrcShape.Cert}
    (hshape : checkShapeCanonWord f.src shapes 0 as.length width = true) :
    GroundedFrontWitness.{u + 1} env limits cfg inp c f ∧
      y.val < width.size ∧
      StrongModelDenotesEqVSet hΩ inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd rootC) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (.app (.const (Correct.keyMap inp.kernel.rd (sch.word width).ofNat) [])
          (Grounding.litE y.val)) :=
  grounded_typed_accepted_word_VSet hΩ hacc hrd hcanonRel hf cert.natCoreOk cert.lowered prepared
    cert.worldOk hexp hret hfn hbd hg hroot hlen hResC
    (cert.accepted_of_checkMemo valid signed rooted outside bound checked arguments decoded) hshape

/-- **Concrete `VSet.{u}` Grounded `CompiledCert.TypedCert` (`Prod Nat Nat`) Headline**. -/
theorem grounded_typedCert_accepted_natTuple_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program GF} {prepared : Aiur.Modules.Prepared moduleProg}
    {g : Fir.FunId}
    (cert : CompiledCert.TypedCert (P := f.fir) (shapeCert := shapeCert)
      (sched := sched) (lp := lp) prepared 0)
    (hexp : f.fir.exports[0]? = some g)
    {d : Nat} (hret : lp.exportReps[0]? = some (.data d))
    {idx : Nat} {entry : Lam.CtorInfo} {cid : Src.CId}
    (hget : f.fir.ctors[idx]? = some entry) (hkeyC : entry.key = .src cid)
    {sch : Correct.ExtSchemaP} {target : Ixon.Address} {rootC : Src.CId}
    {extraSeeds : List Src.CId} {sig : List Correct.FoTyExtP × Correct.FoTyExtP}
    {as : List GF} {y₁ y₂ : GF}
    (hg : Correct.groundCheckExt inp.kernel f.src c.relevance sch
      (List.replicate as.length .nat) (.pair .nat .nat) target extraSeeds = .ok sig)
    (hroot : f.src.roots.head? = some (target, rootC))
    (hlen : as.length = Correct.arityOf f.src rootC)
    (hResC : Grounding.PairResFacts
      (Grounding.selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
        (Correct.closureOfExt f.src rootC extraSeeds))
      sch.toGrounding.pair (Correct.keyMap inp.kernel.rd)
      (Correct.lpsMap inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)))
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums =
      some (.construct (dataQName d) (Lower.ctorNameOf idx entry.key)
        ([y₁, y₂].map Aiur.Value.field)))
    {shapes : SrcShape.Cert} {dPair : Nat}
    (hshape : checkShapeCanonPairNat f.src shapes 0 as.length dPair sch.pair.mkCtor = true) :
    GroundedFrontWitness.{u + 1} env limits cfg inp c f ∧
      StrongModelDenotesEqVSet hΩ inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd rootC) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (.app (.app (.app (.app (.const (Correct.keyMap inp.kernel.rd sch.pair.mkCtor) [.zero, .zero])
          (.const Ix.Kernel.natName [])) (.const Ix.Kernel.natName []))
          (Grounding.litE y₁.val)) (Grounding.litE y₂.val)) :=
  grounded_typed_accepted_natTuple_VSet hΩ hacc hrd hcanonRel hf cert.natCoreOk cert.lowered
    prepared cert.worldOk hexp hret hget hkeyC hg hroot hlen hResC
    (cert.accepted_of_checkMemo valid signed rooted outside bound checked arguments decoded) hshape

/-- **Concrete `VSet.{u}` Grounded `CompiledCert.TypedCert` (`Option Nat`) Headline**. -/
theorem grounded_typedCert_accepted_optionNat_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program GF} {prepared : Aiur.Modules.Prepared moduleProg}
    {g : Fir.FunId}
    (cert : CompiledCert.TypedCert (P := f.fir) (shapeCert := shapeCert)
      (sched := sched) (lp := lp) prepared 0)
    (hexp : f.fir.exports[0]? = some g)
    {dOpt : Nat} (hret : lp.exportReps[0]? = some (.data dOpt))
    {idxNone idxSome : Nat} {noneEntry someEntry : Lam.CtorInfo} {noneCid someCid : Src.CId}
    (hgetNone : f.fir.ctors[idxNone]? = some noneEntry) (hkeyNone : noneEntry.key = .src noneCid)
    (hgetSome : f.fir.ctors[idxSome]? = some someEntry) (hkeySome : someEntry.key = .src someCid)
    {sch : Correct.ExtSchemaP} {target : Ixon.Address} {rootC : Src.CId}
    {extraSeeds : List Src.CId} {sig : List Correct.FoTyExtP × Correct.FoTyExtP}
    {as : List GF} {res : Option GF}
    (hg : Correct.groundCheckExt inp.kernel f.src c.relevance sch
      (List.replicate as.length .nat) (.option .nat) target extraSeeds = .ok sig)
    (hroot : f.src.roots.head? = some (target, rootC))
    (hlen : as.length = Correct.arityOf f.src rootC)
    (hResC : Grounding.OptionResFacts
      (Grounding.selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
        (Correct.closureOfExt f.src rootC extraSeeds))
      sch.toGrounding.opt (Correct.keyMap inp.kernel.rd)
      (Correct.lpsMap inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)))
    (hneAlias : (Lam.Erase.Input.ofProgram f.src f.checked).alias sch.opt.someCtor ≠ noneCid)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums =
      some (match res with
       | none => .construct (dataQName dOpt) (Lower.ctorNameOf idxNone noneEntry.key) []
       | some y => .construct (dataQName dOpt) (Lower.ctorNameOf idxSome someEntry.key) [.field y]))
    {shapes : SrcShape.Cert} {dOptShape : Nat}
    (hshape : checkShapeCanonOptionNat f.src shapes 0 as.length dOptShape
      sch.opt.noneCtor sch.opt.someCtor = true) :
    GroundedFrontWitness.{u + 1} env limits cfg inp c f ∧
      StrongModelDenotesEqVSet hΩ inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd rootC) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (optionNatKExpr sch (Correct.keyMap inp.kernel.rd) res) :=
  grounded_typed_accepted_optionNat_VSet hΩ hacc hrd hcanonRel hf cert.natCoreOk cert.lowered
    prepared cert.worldOk hexp hret hgetNone hkeyNone hgetSome hkeySome hg hroot hlen hResC hneAlias
    (cert.accepted_of_checkMemo valid signed rooted outside bound checked arguments decoded) hshape

/-- **Concrete `VSet.{u}` Grounded `CompiledCert.TypedCert` (`List UInt8`) Headline**. -/
theorem grounded_typedCert_accepted_byteList_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program GF} {prepared : Aiur.Modules.Prepared moduleProg}
    {g : Fir.FunId}
    (cert : CompiledCert.TypedCert (P := f.fir) (shapeCert := shapeCert)
      (sched := sched) (lp := lp) prepared 0)
    (hexp : f.fir.exports[0]? = some g)
    {dList idxNil idxCons : Nat} {nilEntry consEntry : Lam.CtorInfo} {nilCid consCid : Src.CId}
    (hret : lp.exportReps[0]? = some (.data dList))
    (hdecl : DataByteListDecl f.fir shapeCert (scanFeatures f.fir) dList idxNil idxCons
      nilEntry consEntry nilCid consCid)
    {sch : Correct.ExtSchemaP} {target : Ixon.Address} {rootC : Src.CId}
    {extraSeeds : List Src.CId} {sig : List Correct.FoTyExtP × Correct.FoTyExtP}
    {as : List GF} {result : Aiur.Value GF}
    (hg : Correct.groundCheckExt inp.kernel f.src c.relevance sch
      (List.replicate as.length .nat) (.list (.word .w8)) target extraSeeds = .ok sig)
    (hroot : f.src.roots.head? = some (target, rootC))
    (hlen : as.length = Correct.arityOf f.src rootC)
    (hResC : Grounding.ExtResCanon f.src
      (Grounding.selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
        (Correct.closureOfExt f.src rootC extraSeeds))
      sch.toGrounding (Correct.keyMap inp.kernel.rd)
      (Correct.lpsMap inp.kernel.acc.env (Correct.keyMap inp.kernel.rd))
      (· ∈ Correct.closureOfExt f.src rootC extraSeeds) (.list (.word .w8)))
    (hnuCons : ctorNoUnboxB f.src f.checked sch.list.consCtor [0] = true)
    (hneAlias : (Lam.Erase.Input.ofProgram f.src f.checked).alias sch.list.consCtor ≠ nilCid)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some result)
    {shapes : SrcShape.Cert} {dListShape : Nat}
    (hshape : checkShapeCanonByteList f.src shapes 0 as.length dListShape
      sch.list.nilCtor sch.list.consCtor = true) :
    GroundedFrontWitness.{u + 1} env limits cfg inp c f ∧
      ∃ (bs : List UInt8),
        WitnessIO.isValidByteList (bs.map UInt8.toNat) ∧
        StrongModelDenotesEqVSet hΩ inp.kernel.acc.env
          (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd rootC) [])
            ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
          (Grounding.byteListE sch.toGrounding (Correct.keyMap inp.kernel.rd) bs) :=
  grounded_typed_accepted_byteList_VSet hΩ hacc hrd hcanonRel hf cert.natCoreOk cert.lowered
    prepared cert.worldOk hexp hret hdecl hg hroot hlen hResC hnuCons hneAlias
    (cert.accepted_of_checkMemo valid signed rooted outside bound checked arguments decoded) hshape

/-- **Concrete `VSet.{u}` Grounded `CompiledCert.TypedCert` (`ByteArray`) Headline**. -/
theorem grounded_typedCert_accepted_byteArray_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program GF} {prepared : Aiur.Modules.Prepared moduleProg}
    {g : Fir.FunId}
    (cert : CompiledCert.TypedCert (P := f.fir) (shapeCert := shapeCert)
      (sched := sched) (lp := lp) prepared 0)
    (hexp : f.fir.exports[0]? = some g)
    {dBA dArr dList idxBaMk idxArrMk idxNil idxCons : Nat}
    {baMkEntry arrMkEntry nilEntry consEntry : Lam.CtorInfo}
    {baMkCid arrMkCid nilCid consCid : Src.CId}
    (hret : lp.exportReps[0]? = some (.data dBA))
    (hdecl : DataByteArrayDecl f.fir shapeCert (scanFeatures f.fir) dBA dArr dList
      idxBaMk idxArrMk idxNil idxCons baMkEntry arrMkEntry nilEntry consEntry
      baMkCid arrMkCid nilCid consCid)
    {sch : Correct.ExtSchemaP} {target : Ixon.Address} {rootC : Src.CId}
    {extraSeeds : List Src.CId} {sig : List Correct.FoTyExtP × Correct.FoTyExtP}
    {as : List GF} {result : Aiur.Value GF}
    (hg : Correct.groundCheckExt inp.kernel f.src c.relevance sch
      (List.replicate as.length .nat) .byteArray target extraSeeds = .ok sig)
    (hroot : f.src.roots.head? = some (target, rootC))
    (hlen : as.length = Correct.arityOf f.src rootC)
    (hResC : Grounding.ByteArrayResFacts f.src
      (Grounding.selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
        (Correct.closureOfExt f.src rootC extraSeeds))
      sch.toGrounding (Correct.keyMap inp.kernel.rd)
      (Correct.lpsMap inp.kernel.acc.env (Correct.keyMap inp.kernel.rd))
      (· ∈ Correct.closureOfExt f.src rootC extraSeeds))
    (hnuBA : ctorNoUnboxB f.src f.checked sch.byteArray.mkCtor [] = true)
    (hnuArr : ctorNoUnboxB f.src f.checked sch.byteArray.arrayMkCtor [0] = true)
    (hnuCons : ctorNoUnboxB f.src f.checked sch.list.consCtor [0] = true)
    (hneAlias : (Lam.Erase.Input.ofProgram f.src f.checked).alias sch.list.consCtor ≠ nilCid)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some result)
    {shapes : SrcShape.Cert} {dBAShape dArrShape dListShape : Nat}
    (hshape : checkShapeCanonByteArray f.src shapes 0 as.length dBAShape dArrShape dListShape
      sch.byteArray.mkCtor sch.byteArray.arrayMkCtor sch.list.nilCtor sch.list.consCtor = true) :
    GroundedFrontWitness.{u + 1} env limits cfg inp c f ∧
      ∃ ba : ByteArray,
        WitnessIO.isValidByteList (ba.data.toList.map UInt8.toNat) ∧
        StrongModelDenotesEqVSet hΩ inp.kernel.acc.env
          (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd rootC) [])
            ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
          (Grounding.byteArrayE sch.toGrounding (Correct.keyMap inp.kernel.rd) ba.data.toList) :=
  grounded_typed_accepted_byteArray_VSet hΩ hacc hrd hcanonRel hf cert.natCoreOk cert.lowered
    prepared cert.worldOk hexp hret hdecl hg hroot hlen hResC hnuBA hnuArr hnuCons hneAlias
    (cert.accepted_of_checkMemo valid signed rooted outside bound checked arguments decoded) hshape

end GroundedTypedCert

/-! ## 3. Grounded Stage-2 Multi-STARK General Ix Theorems (`Sq7Bridge` → `Ix.Kernel.Denotes`) -/

section GroundedStage2

/-- **Grounded `CompiledCert.Cert` + Stage-2 Segmented Multi-STARK → `Ix.Kernel.Denotes`**
(arbitrary `(V : Type w) [Ix.Kernel.SetTheory V]`):
composes `Sq7Bridge.compiledCert_accepted_of_stage2_segmented_goldilocks` directly with
`GroundCompose.grounded_accepted_nat` and `acceptedEnv_strongModel`. -/
theorem grounded_cert_accepted_stage2_goldilocks (V : Type w) [Ix.Kernel.SetTheory V]
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {prog : Aiur.Generic.Program Nat} {moduleProg : Aiur.Modules.Program GF}
    {prepared : Aiur.Modules.Prepared moduleProg} {g : Fir.FunId}
    (cert : CompiledCert.Cert (P := f.fir) (prog := prog) prepared 0)
    (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {rootC : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, rootC))
    {as : List GF} {y : GF} (hlen : as.length = abi.arity)
    {wires : List (WireValue GF)} {output : WireValue GF}
    (signed : Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Circuit.Message GF}
    (rooted : Depth.erase cert.dcfg root =
      Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    (arguments : DecodesValues cert.compiled.specialized.program.enums wires
      (entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums =
      some (.construct objQName "N" [.field y]))
    (callableId : String → Nat) (idOk : ∀ x n, cert.id x = .ok n → n = callableId x)
    (names : (Tiling.Grouped.circuitNames cert.plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP Library.U32.Goldilocks.modulus (ivlsOf w))
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (stage2Circuits callableId cert.plan fixedMaps romWidths logBlowup extDegree romLayout) traces)
    (fixedValid : FixedTablesValid (Depth.system cert.dcfg cert.physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (tblTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ Tiling.Grouped.allChips cert.plan, Tiling.Bridge.checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (j : Nat)
      (hj : j < (stage2Circuits callableId cert.plan fixedMaps romWidths logBlowup extDegree
        romLayout).length),
      CircuitStage2Satisfied embed β γ
        (stage2Circuits callableId cert.plan fixedMaps romWidths logBlowup extDegree romLayout)[j]
        (traces[j]'(airOk.length_eq.symm ▸ hj)) (acc j) (accInitial j) (accFinal j))
    (hclose :
      ((List.range (stage2Circuits callableId cert.plan fixedMaps romWidths logBlowup extDegree
        romLayout).length).map fun j => accFinal j - accInitial j).sum +
        (fingerprint β γ ((Tiling.Bridge.encode callableId root).map embed))⁻¹ +
        ledgerLogUpSum embed β γ (memsegPreambleLedger romWidths ivlsOf) = 0)
    (hden : ∀ k ∈ (stage2Ledger callableId cert.plan fixedMaps romWidths logBlowup extDegree
        romLayout root ivlsOf traces).support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep : ∀ k ∈ (stage2Ledger callableId cert.plan fixedMaps romWidths logBlowup extDegree
        romLayout root ivlsOf traces).support,
      ∀ k' ∈ (stage2Ledger callableId cert.plan fixedMaps romWidths logBlowup extDegree
        romLayout root ivlsOf traces).support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := stage2Ledger callableId cert.plan fixedMaps romWidths logBlowup extDegree
        romLayout root ivlsOf traces
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (stage2Circuits callableId cert.plan fixedMaps romWidths logBlowup extDegree romLayout)
      traces < Library.U32.Goldilocks.modulus)
    (hromCnt : List.Forall₂ (fun w tr =>
        (extractRomEntries w romLayout tr).length + 1 < Library.U32.Goldilocks.modulus)
      romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < Library.U32.Goldilocks.modulus)
    (hmemWidth : ∀ c ∈ Tiling.Grouped.allChips cert.plan,
      ∀ m ∈ c.memory, m.value.words.length < Library.U32.Goldilocks.modulus)
    (hshaped : Tiling.Bridge.Shaped.check (Depth.system cert.dcfg cert.physical.system)
      (Tiling.Grouped.allChips cert.plan) callableId root Library.U32.Goldilocks.modulus = true)
    (hctxEmpty : (Depth.system cert.dcfg cert.physical.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ())
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true) :
    GroundedFrontWitness.{w} env limits cfg inp c f ∧
      Correct.keyOf inp.kernel.acc target = some (Correct.keyMap inp.kernel.rd rootC) ∧
      ∃ sm : Ix.Kernel.Cached.StrongModel V inp.kernel.acc.env,
        ∀ (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → V),
          ∃ X,
            Ix.Kernel.Denotes sm.model.cval inp.kernel.acc.env φ ρ
              (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd rootC) [])
                ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr))) X ∧
            Ix.Kernel.Denotes sm.model.cval inp.kernel.acc.env φ ρ
              (Grounding.litE y.val) X := by
  have haccClaim := compiledCert_accepted_of_stage2_segmented_goldilocks embed β γ cert signed
    rooted outside arguments decoded callableId idOk names fixedMaps romWidths hndRom logBlowup
    extDegree romLayout ivlsOf hdisj traces airOk fixedValid enablesOk acc accInitial accFinal
    hstage2 hclose hden hsep hnonroot hrowsBound hbudget hromCnt hromWidths hmemWidth hshaped
    hctxEmpty
  obtain ⟨hwit, hkey, hsame⟩ :=
    grounded_accepted_nat.{w} hacc hrd hcanonRel hf cert.lowered prepared cert.worldOk hexp
      hg hroot hlen haccClaim hshape
  obtain ⟨sm⟩ := acceptedEnv_strongModel V inp.kernel.acc
  exact ⟨hwit, hkey, sm, fun φ ρ => hsame V sm.model φ ρ⟩

/-- **Concrete `VSet.{u}` Grounded `CompiledCert.Cert` + Stage-2 Segmented Multi-STARK Headline**. -/
theorem grounded_cert_accepted_stage2_goldilocks_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {prog : Aiur.Generic.Program Nat} {moduleProg : Aiur.Modules.Program GF}
    {prepared : Aiur.Modules.Prepared moduleProg} {g : Fir.FunId}
    (cert : CompiledCert.Cert (P := f.fir) (prog := prog) prepared 0)
    (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {rootC : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, rootC))
    {as : List GF} {y : GF} (hlen : as.length = abi.arity)
    {wires : List (WireValue GF)} {output : WireValue GF}
    (signed : Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Circuit.Message GF}
    (rooted : Depth.erase cert.dcfg root =
      Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    (arguments : DecodesValues cert.compiled.specialized.program.enums wires
      (entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums =
      some (.construct objQName "N" [.field y]))
    (callableId : String → Nat) (idOk : ∀ x n, cert.id x = .ok n → n = callableId x)
    (names : (Tiling.Grouped.circuitNames cert.plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP Library.U32.Goldilocks.modulus (ivlsOf w))
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (stage2Circuits callableId cert.plan fixedMaps romWidths logBlowup extDegree romLayout) traces)
    (fixedValid : FixedTablesValid (Depth.system cert.dcfg cert.physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (tblTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ Tiling.Grouped.allChips cert.plan, Tiling.Bridge.checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (j : Nat)
      (hj : j < (stage2Circuits callableId cert.plan fixedMaps romWidths logBlowup extDegree
        romLayout).length),
      CircuitStage2Satisfied embed β γ
        (stage2Circuits callableId cert.plan fixedMaps romWidths logBlowup extDegree romLayout)[j]
        (traces[j]'(airOk.length_eq.symm ▸ hj)) (acc j) (accInitial j) (accFinal j))
    (hclose :
      ((List.range (stage2Circuits callableId cert.plan fixedMaps romWidths logBlowup extDegree
        romLayout).length).map fun j => accFinal j - accInitial j).sum +
        (fingerprint β γ ((Tiling.Bridge.encode callableId root).map embed))⁻¹ +
        ledgerLogUpSum embed β γ (memsegPreambleLedger romWidths ivlsOf) = 0)
    (hden : ∀ k ∈ (stage2Ledger callableId cert.plan fixedMaps romWidths logBlowup extDegree
        romLayout root ivlsOf traces).support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep : ∀ k ∈ (stage2Ledger callableId cert.plan fixedMaps romWidths logBlowup extDegree
        romLayout root ivlsOf traces).support,
      ∀ k' ∈ (stage2Ledger callableId cert.plan fixedMaps romWidths logBlowup extDegree
        romLayout root ivlsOf traces).support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := stage2Ledger callableId cert.plan fixedMaps romWidths logBlowup extDegree
        romLayout root ivlsOf traces
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (stage2Circuits callableId cert.plan fixedMaps romWidths logBlowup extDegree romLayout)
      traces < Library.U32.Goldilocks.modulus)
    (hromCnt : List.Forall₂ (fun w tr =>
        (extractRomEntries w romLayout tr).length + 1 < Library.U32.Goldilocks.modulus)
      romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < Library.U32.Goldilocks.modulus)
    (hmemWidth : ∀ c ∈ Tiling.Grouped.allChips cert.plan,
      ∀ m ∈ c.memory, m.value.words.length < Library.U32.Goldilocks.modulus)
    (hshaped : Tiling.Bridge.Shaped.check (Depth.system cert.dcfg cert.physical.system)
      (Tiling.Grouped.allChips cert.plan) callableId root Library.U32.Goldilocks.modulus = true)
    (hctxEmpty : (Depth.system cert.dcfg cert.physical.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ())
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true) :
    GroundedFrontWitness.{u + 1} env limits cfg inp c f ∧
      Correct.keyOf inp.kernel.acc target = some (Correct.keyMap inp.kernel.rd rootC) ∧
      StrongModelDenotesEqVSet hΩ inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd rootC) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact grounded_cert_accepted_stage2_goldilocks Ix.Kernel.VSet.{u} embed β γ hacc hrd hcanonRel
    hf cert hexp hg hroot hlen signed rooted outside arguments decoded callableId idOk names
    fixedMaps romWidths hndRom logBlowup extDegree romLayout ivlsOf hdisj traces airOk fixedValid
    enablesOk acc accInitial accFinal hstage2 hclose hden hsep hnonroot hrowsBound hbudget hromCnt
    hromWidths hmemWidth hshaped hctxEmpty hshape

/-- **Grounded Typed Unboxed `Nat` + Stage-2 Segmented Multi-STARK → `Ix.Kernel.Denotes`**
(arbitrary `(V : Type w) [Ix.Kernel.SetTheory V]`):
composes Stage-2 Multi-STARK satisfaction (matching
`Aiur.MultiStarkBridge.lowerFullSystem_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks`)
directly with `GroundCompose.grounded_typed_accepted_nat` and `acceptedEnv_strongModel`. -/
theorem grounded_typed_accepted_stage2_goldilocks (V : Type w) [Ix.Kernel.SetTheory V]
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program GF} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {rootC : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, rootC))
    {as : List GF} {y : GF} (hlen : as.length = abi.arity)
    (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {dcfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program dcfg measures plan = true)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified (entryName 0))
    {wires : List (WireValue GF)} {output : WireValue GF}
    (signed : Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Circuit.Message GF}
    (rooted : Depth.erase dcfg root =
      Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    (arguments : DecodesValues compiled.specialized.program.enums wires
      (entryValues (as.map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.field y))
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (Tiling.Grouped.circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP Library.U32.Goldilocks.modulus (ivlsOf w))
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (stage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree romLayout) traces)
    (fixedValid : FixedTablesValid (Depth.system dcfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ Tiling.Grouped.allChips plan, Tiling.Bridge.checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (j : Nat)
      (hj : j < (stage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree
        romLayout).length),
      CircuitStage2Satisfied embed β γ
        (stage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree romLayout)[j]
        (traces[j]'(airOk.length_eq.symm ▸ hj)) (acc j) (accInitial j) (accFinal j))
    (hclose :
      ((List.range (stage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree
        romLayout).length).map fun j => accFinal j - accInitial j).sum +
        (fingerprint β γ ((Tiling.Bridge.encode callableId root).map embed))⁻¹ +
        ledgerLogUpSum embed β γ (memsegPreambleLedger romWidths ivlsOf) = 0)
    (hden : ∀ k ∈ (stage2Ledger callableId plan fixedMaps romWidths logBlowup extDegree romLayout
        root ivlsOf traces).support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep : ∀ k ∈ (stage2Ledger callableId plan fixedMaps romWidths logBlowup extDegree romLayout
        root ivlsOf traces).support,
      ∀ k' ∈ (stage2Ledger callableId plan fixedMaps romWidths logBlowup extDegree romLayout
        root ivlsOf traces).support, k' ≠ k → rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := stage2Ledger callableId plan fixedMaps romWidths logBlowup extDegree romLayout
        root ivlsOf traces
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (stage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree romLayout)
      traces < Library.U32.Goldilocks.modulus)
    (hromCnt : List.Forall₂ (fun w tr =>
        (extractRomEntries w romLayout tr).length + 1 < Library.U32.Goldilocks.modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < Library.U32.Goldilocks.modulus)
    (hmemWidth : ∀ c ∈ Tiling.Grouped.allChips plan,
      ∀ m ∈ c.memory, m.value.words.length < Library.U32.Goldilocks.modulus)
    (hshaped : Tiling.Bridge.Shaped.check (Depth.system dcfg physical.system)
      (Tiling.Grouped.allChips plan) callableId root Library.U32.Goldilocks.modulus = true)
    (hctxEmpty : (Depth.system dcfg physical.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ())
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
      GroundedFrontWitness.{w} env limits cfg inp c f ∧
      Correct.keyOf inp.kernel.acc target = some (Correct.keyMap inp.kernel.rd rootC) ∧
      ∃ sm : Ix.Kernel.Cached.StrongModel V inp.kernel.acc.env,
        ∀ (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → V),
          ∃ X,
            Ix.Kernel.Denotes sm.model.cval inp.kernel.acc.env φ ρ
              (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd rootC) [])
                ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr))) X ∧
            Ix.Kernel.Denotes sm.model.cval inp.kernel.acc.env φ ρ
              (Grounding.litE y.val) X := by
  obtain ⟨hromValid, haccClaim⟩ :=
    accepted_of_stage2_segmented_goldilocks embed β γ compiled physical plan certOK selected hname
      signed rooted outside arguments decoded callableId idOk names fixedMaps romWidths hndRom
      logBlowup extDegree romLayout ivlsOf hdisj traces airOk fixedValid enablesOk acc accInitial
      accFinal hstage2 hclose hden hsep hnonroot hrowsBound hbudget hromCnt hromWidths hmemWidth
      hshaped hctxEmpty
  obtain ⟨hwit, hkey, hsame⟩ :=
    grounded_typed_accepted_nat.{w} hacc hrd hcanonRel hf hnc hlow prepared hw hexp hret hfn
      hg hroot hlen haccClaim hshape
  obtain ⟨sm⟩ := acceptedEnv_strongModel V inp.kernel.acc
  exact ⟨hromValid, hwit, hkey, sm, fun φ ρ => hsame V sm.model φ ρ⟩

/-- **Concrete `VSet.{u}` Grounded Typed Unboxed `Nat` + Stage-2 Segmented Multi-STARK Headline**. -/
theorem grounded_typed_accepted_stage2_goldilocks_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program GF} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {rootC : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, rootC))
    {as : List GF} {y : GF} (hlen : as.length = abi.arity)
    (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {dcfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program dcfg measures plan = true)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified (entryName 0))
    {wires : List (WireValue GF)} {output : WireValue GF}
    (signed : Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Circuit.Message GF}
    (rooted : Depth.erase dcfg root =
      Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    (arguments : DecodesValues compiled.specialized.program.enums wires
      (entryValues (as.map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.field y))
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (Tiling.Grouped.circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP Library.U32.Goldilocks.modulus (ivlsOf w))
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (stage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree romLayout) traces)
    (fixedValid : FixedTablesValid (Depth.system dcfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ Tiling.Grouped.allChips plan, Tiling.Bridge.checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (j : Nat)
      (hj : j < (stage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree
        romLayout).length),
      CircuitStage2Satisfied embed β γ
        (stage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree romLayout)[j]
        (traces[j]'(airOk.length_eq.symm ▸ hj)) (acc j) (accInitial j) (accFinal j))
    (hclose :
      ((List.range (stage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree
        romLayout).length).map fun j => accFinal j - accInitial j).sum +
        (fingerprint β γ ((Tiling.Bridge.encode callableId root).map embed))⁻¹ +
        ledgerLogUpSum embed β γ (memsegPreambleLedger romWidths ivlsOf) = 0)
    (hden : ∀ k ∈ (stage2Ledger callableId plan fixedMaps romWidths logBlowup extDegree romLayout
        root ivlsOf traces).support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep : ∀ k ∈ (stage2Ledger callableId plan fixedMaps romWidths logBlowup extDegree romLayout
        root ivlsOf traces).support,
      ∀ k' ∈ (stage2Ledger callableId plan fixedMaps romWidths logBlowup extDegree romLayout
        root ivlsOf traces).support, k' ≠ k → rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := stage2Ledger callableId plan fixedMaps romWidths logBlowup extDegree romLayout
        root ivlsOf traces
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (stage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree romLayout)
      traces < Library.U32.Goldilocks.modulus)
    (hromCnt : List.Forall₂ (fun w tr =>
        (extractRomEntries w romLayout tr).length + 1 < Library.U32.Goldilocks.modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < Library.U32.Goldilocks.modulus)
    (hmemWidth : ∀ c ∈ Tiling.Grouped.allChips plan,
      ∀ m ∈ c.memory, m.value.words.length < Library.U32.Goldilocks.modulus)
    (hshaped : Tiling.Bridge.Shaped.check (Depth.system dcfg physical.system)
      (Tiling.Grouped.allChips plan) callableId root Library.U32.Goldilocks.modulus = true)
    (hctxEmpty : (Depth.system dcfg physical.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ())
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
      GroundedFrontWitness.{u + 1} env limits cfg inp c f ∧
      Correct.keyOf inp.kernel.acc target = some (Correct.keyMap inp.kernel.rd rootC) ∧
      StrongModelDenotesEqVSet hΩ inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd rootC) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact grounded_typed_accepted_stage2_goldilocks Ix.Kernel.VSet.{u} embed β γ hacc hrd hcanonRel
    hf hnc hlow prepared hw hexp hret hfn hg hroot hlen compiled physical plan certOK selected
    hname signed rooted outside arguments decoded callableId idOk names fixedMaps romWidths hndRom
    logBlowup extDegree romLayout ivlsOf hdisj traces airOk fixedValid enablesOk acc accInitial
    accFinal hstage2 hclose hden hsep hnonroot hrowsBound hbudget hromCnt hromWidths hmemWidth
    hshaped hctxEmpty hshape

end GroundedStage2

/-! ## 4. General `FirPassCompose` + `BigNatLower` + `BigNatChainBridge` Grounded Headlines
    (BEYOND `natCoreProgram`!) -/

section GroundedBigNatFirChain

/-- **Direct Entrypoint `BigNatChainBridge` + `FirChain` Grounding (`SameDenotation`)**:
composes `Recheck.runFir` + `FirChain` + `BigNatChainBridge.typed_entry_backward_sound_big_bound_firChain_bounded`
+ `IxCC.Correct.groundCheck` directly to `IxCC.Correct.SameDenotation` with ZERO `natCoreProgram`
restriction. -/
theorem grounded_bigNat_firChain_entry_bounded_sameDenotation
    {k : Src.KernelFront.Kernel}
    {rcfg : Recheck.Config} {P : Src.Program} {rc : Recheck.Cert}
    {front : Recheck.FrontFir} (hf : Recheck.runFir rcfg P rc = .ok front)
    {P1 P2 P3 P4 : Fir.Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : Key.CtorKey → Nat → Bool}
    {origOf : Array Fir.FunId}
    (hc : FirChain front.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (Fir.FunId × String)} {world : World GF}
    (lw : BigLoweredWorld P4 cert sched lp bigPlan world (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    {d B : Nat}
    (hbud : BigNatWholeProof.BigPtrEqClockBudget P4 cert sched bigPlan (some B))
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundBounded P4 cert bigPlan world g chip B)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    {f : Fir.FunId} (hexp0 : front.fir.exports[0]? = some f)
    (hplan : fuelPlan.get? f = none)
    {view : Correct.View} {target : Ixon.Address} {rootC : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k front.src front.checked rc.relevance view target = .ok abi)
    (hroot : front.src.roots.head? = some (target, rootC))
    {as : List GF} {y : GF} (hlen : as.length = abi.arity)
    {h' : Heap GF}
    (evN : Backward.EvalFnN world d (qualified (entryName 0)) (as.map Value.field) [] (.field y) h')
    (hfuel : d + B ≤ minFuel)
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat front.src shapes 0 as.length = true) :
    Correct.SameDenotation.{w} k.acc.env
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd rootC) [])
        ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
      (Grounding.litE y.val) := by
  have hexp4 : P4.exports[0]? = some f := by rw [firChain_exports_getElem? hc]; exact hexp0
  obtain ⟨ns, kFir, v, v0, hns, hargs, _, _, _, hbtvr, h0, hrel, _, _⟩ :=
    typed_entry_backward_sound_big_bound_firChain_bounded hc TypedGadgets.fieldCompatible64_goldilocks
      lw hbc hexpOk hbud hBound hEmpty hexp4 hplan (List.mem_of_getElem? hexp0) evN hfuel
  obtain ⟨n, hnLt, rfl, hy⟩ := btvr_field_inv hbtvr
  have hv0 : v0 = .lit (.nat n) := hrel.eq_of_lit
  subst hv0
  have hval : y.val = n := by rw [← hy]; exact val_natCast_lt hnLt
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  rw [hval, hvals]
  exact grounded_fir_eval_nat_sameDenotation hf hexp0 hg hroot
    (by rw [← hvals, List.length_map]; exact hlen) h0
    (by rw [← hvals, List.length_map]; exact hshape)

/-- **Grounded `FirChain` + `BigNatLower` + `Sq5BoundHookBelow` → `IxCC.Correct.SameDenotation`**
(BEYOND `natCoreProgram`!):
composes `Recheck.runFir` + `FirChain` + `Sq5BoundHookBelow.typed_circuit_sound_big_firChain_bound_relative_below_goldilocks`
+ `IxCC.Correct.groundCheck` (`IxCCGrounding.rootSound`) for ANY general Ix `Nat`-returning
function (empty OR non-empty `BigNatPlan`, arbitrary `BigBoundHookBelow ... maxDepth`, arbitrary
`BigPtrEqClockBudgetRelative`, and zero `natCoreProgram` requirement!). -/
theorem grounded_bigNat_firChain_accepted_nat_sameDenotation
    {k : Src.KernelFront.Kernel}
    {rcfg : Recheck.Config} {P : Src.Program} {rc : Recheck.Cert}
    {front : Recheck.FrontFir} (hf : Recheck.runFir rcfg P rc = .ok front)
    {P1 P2 P3 P4 : Fir.Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : Key.CtorKey → Nat → Bool}
    {origOf : Array Fir.FunId}
    (hc : FirChain front.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan} {boundFids : List Fir.FunId}
    {moduleProg : Aiur.Modules.Program GF} {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world boundFids)
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {dcfg : Depth.Config}
    (groupPlan : Grouping.Plan (Depth.system dcfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program dcfg measures groupPlan = true)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {f : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName 0))
    (hexp0 : front.fir.exports[0]? = some f)
    (hplan : fuelPlan.get? f = none)
    {view : Correct.View} {target : Ixon.Address} {rootC : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k front.src front.checked rc.relevance view target = .ok abi)
    (hroot : front.src.roots.head? = some (target, rootC))
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {as : List GF} {y : GF} (hlen : as.length = abi.arity)
    {wires : List (WireValue GF)} {output : WireValue GF}
    (signed : Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Circuit.Message GF}
    (rooted : Depth.erase dcfg root =
      Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Circuit.WeightedRow GF)}
    {rowCap bindSlope bindSlack ptrSlope ptrSlack maxDepth : Nat}
    (hrows : rows.length ≤ rowCap)
    (hRowCapLe39 : rowCap ≤ 2 ^ 39)
    (hDepthCap :
      groupedCallDepth rowCap
        compiled.circuit.inlined.program.functions.length
        compiled.circuit.inlined.maxExpandDepth + 1 ≤ maxDepth)
    (checked : groupPlan.checkMemo (Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues compiled.specialized.program.enums wires
      (entryValues (as.map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.field y))
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false →
      BigBoundHookBelow P4 cert bigPlan prepared.environment.source.world boundFids
        (some (bindSlope, bindSlack)) maxDepth)
    (hEmpty : bigPlan.isEmpty = true → boundFids = [])
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
        minFuel)
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat front.src shapes 0 as.length = true) :
    Correct.SameDenotation.{w} k.acc.env
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd rootC) [])
        ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
      (Grounding.litE y.val) := by
  obtain ⟨certified, bits, activated⟩ := Physical.Prepared.checkDepthPlan_sound certOK
  have hexp4 : P4.exports[0]? = some f := by rw [firChain_exports_getElem? hc]; exact hexp0
  obtain ⟨value, heap, ns, kFir, v, v0, hns, hargs, _, _, _, hbtvr, hrep, h0, hrel, _, _⟩ :=
    typed_circuit_sound_big_firChain_bound_relative_below_goldilocks hc prepared lw hbc hexpOk
      compiled physical certified bits groupPlan activated selected hname hexp4 hplan
      (List.mem_of_getElem? hexp0) valid signed rooted outside hrows hRowCapLe39 hDepthCap
      checked arguments decoded hbud hBound hEmpty hfuel
  cases hrep
  obtain ⟨n, hnLt, rfl, hy⟩ := btvr_field_inv hbtvr
  have hv0 : v0 = .lit (.nat n) := hrel.eq_of_lit
  subst hv0
  have hval : y.val = n := by rw [← hy]; exact val_natCast_lt hnLt
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  rw [hval, hvals]
  exact grounded_fir_eval_nat_sameDenotation hf hexp0 hg hroot
    (by rw [← hvals, List.length_map]; exact hlen) h0
    (by rw [← hvals, List.length_map]; exact hshape)

/-- **Grounded `FirChain` + `BigNatLower` + `Sq5BoundHookBelow` → `Ix.Kernel.Denotes`**
(arbitrary `(V : Type w) [Ix.Kernel.SetTheory V]`, BEYOND `natCoreProgram`!). -/
theorem grounded_bigNat_firChain_accepted_nat (V : Type w) [Ix.Kernel.SetTheory V]
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {rcfg : Recheck.Config} {inp : Recheck.Input} {rc : Recheck.Cert}
    {front : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance rcfg inp rc.table rc.relevance = true)
    (hf : Recheck.runFir rcfg inp.program rc = .ok front)
    {P1 P2 P3 P4 : Fir.Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : Key.CtorKey → Nat → Bool}
    {origOf : Array Fir.FunId}
    (hc : FirChain front.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan} {boundFids : List Fir.FunId}
    {moduleProg : Aiur.Modules.Program GF} {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world boundFids)
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {dcfg : Depth.Config}
    (groupPlan : Grouping.Plan (Depth.system dcfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program dcfg measures groupPlan = true)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {f : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName 0))
    (hexp0 : front.fir.exports[0]? = some f)
    (hplan : fuelPlan.get? f = none)
    {view : Correct.View} {target : Ixon.Address} {rootC : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel front.src front.checked rc.relevance view target = .ok abi)
    (hroot : front.src.roots.head? = some (target, rootC))
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {as : List GF} {y : GF} (hlen : as.length = abi.arity)
    {wires : List (WireValue GF)} {output : WireValue GF}
    (signed : Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Circuit.Message GF}
    (rooted : Depth.erase dcfg root =
      Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Circuit.WeightedRow GF)}
    {rowCap bindSlope bindSlack ptrSlope ptrSlack maxDepth : Nat}
    (hrows : rows.length ≤ rowCap)
    (hRowCapLe39 : rowCap ≤ 2 ^ 39)
    (hDepthCap :
      groupedCallDepth rowCap
        compiled.circuit.inlined.program.functions.length
        compiled.circuit.inlined.maxExpandDepth + 1 ≤ maxDepth)
    (checked : groupPlan.checkMemo (Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues compiled.specialized.program.enums wires
      (entryValues (as.map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.field y))
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false →
      BigBoundHookBelow P4 cert bigPlan prepared.environment.source.world boundFids
        (some (bindSlope, bindSlack)) maxDepth)
    (hEmpty : bigPlan.isEmpty = true → boundFids = [])
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
        minFuel)
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat front.src shapes 0 as.length = true) :
    GroundedFrontWitness.{w} env limits rcfg inp rc front ∧
      Correct.keyOf inp.kernel.acc target = some (Correct.keyMap inp.kernel.rd rootC) ∧
      ∃ sm : Ix.Kernel.Cached.StrongModel V inp.kernel.acc.env,
        ∀ (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → V),
          ∃ X,
            Ix.Kernel.Denotes sm.model.cval inp.kernel.acc.env φ ρ
              (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd rootC) [])
                ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr))) X ∧
            Ix.Kernel.Denotes sm.model.cval inp.kernel.acc.env φ ρ
              (Grounding.litE y.val) X := by
  obtain ⟨root', -, hroot', -, hkey, -, -, -⟩ := groundCheck_spec hg
  have hrr : root' = rootC := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  have hsame :=
    grounded_bigNat_firChain_accepted_nat_sameDenotation.{w} hf hc prepared lw hbc hexpOk
      compiled physical groupPlan certOK selected hname hexp0 hplan hg hroot valid hlen
      signed rooted outside hrows hRowCapLe39 hDepthCap checked arguments decoded hbud hBound
      hEmpty hfuel hshape
  obtain ⟨sm⟩ := acceptedEnv_strongModel V inp.kernel.acc
  exact ⟨groundedFrontWitness_of_checks hacc hrd hcanonRel hf, hkey,
    sm, fun φ ρ => hsame V sm.model φ ρ⟩

/-- **Concrete `VSet.{u}` Grounded `FirChain` + `BigNatLower` + `Sq5BoundHookBelow` Headline**
(BEYOND `natCoreProgram`!): zero abstract `SetTheory` parameter. -/
theorem grounded_bigNat_firChain_accepted_nat_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {rcfg : Recheck.Config} {inp : Recheck.Input} {rc : Recheck.Cert}
    {front : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance rcfg inp rc.table rc.relevance = true)
    (hf : Recheck.runFir rcfg inp.program rc = .ok front)
    {P1 P2 P3 P4 : Fir.Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : Key.CtorKey → Nat → Bool}
    {origOf : Array Fir.FunId}
    (hc : FirChain front.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan} {boundFids : List Fir.FunId}
    {moduleProg : Aiur.Modules.Program GF} {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world boundFids)
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {dcfg : Depth.Config}
    (groupPlan : Grouping.Plan (Depth.system dcfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program dcfg measures groupPlan = true)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {f : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName 0))
    (hexp0 : front.fir.exports[0]? = some f)
    (hplan : fuelPlan.get? f = none)
    {view : Correct.View} {target : Ixon.Address} {rootC : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel front.src front.checked rc.relevance view target = .ok abi)
    (hroot : front.src.roots.head? = some (target, rootC))
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {as : List GF} {y : GF} (hlen : as.length = abi.arity)
    {wires : List (WireValue GF)} {output : WireValue GF}
    (signed : Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Circuit.Message GF}
    (rooted : Depth.erase dcfg root =
      Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Circuit.WeightedRow GF)}
    {rowCap bindSlope bindSlack ptrSlope ptrSlack maxDepth : Nat}
    (hrows : rows.length ≤ rowCap)
    (hRowCapLe39 : rowCap ≤ 2 ^ 39)
    (hDepthCap :
      groupedCallDepth rowCap
        compiled.circuit.inlined.program.functions.length
        compiled.circuit.inlined.maxExpandDepth + 1 ≤ maxDepth)
    (checked : groupPlan.checkMemo (Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues compiled.specialized.program.enums wires
      (entryValues (as.map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.field y))
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false →
      BigBoundHookBelow P4 cert bigPlan prepared.environment.source.world boundFids
        (some (bindSlope, bindSlack)) maxDepth)
    (hEmpty : bigPlan.isEmpty = true → boundFids = [])
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
        minFuel)
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat front.src shapes 0 as.length = true) :
    GroundedFrontWitness.{u + 1} env limits rcfg inp rc front ∧
      Correct.keyOf inp.kernel.acc target = some (Correct.keyMap inp.kernel.rd rootC) ∧
      StrongModelDenotesEqVSet hΩ inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd rootC) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact grounded_bigNat_firChain_accepted_nat Ix.Kernel.VSet.{u} hacc hrd hcanonRel hf hc prepared
    lw hbc hexpOk compiled physical groupPlan certOK selected hname hexp0 hplan hg hroot valid hlen
    signed rooted outside hrows hRowCapLe39 hDepthCap checked arguments decoded hbud hBound hEmpty
    hfuel hshape

/-- **Concrete `VSet.{u}` Grounded `FirChain` + `BigNatLower` + Stage-2 Multi-STARK Headline**
(BEYOND `natCoreProgram`!):
composes `Sq7Bridge.typed_circuit_sound_big_of_stage2_segmented_bounded_goldilocks` directly to
`Ix.Kernel.Denotes` in `VSet.{u}`! -/
theorem grounded_bigNat_firChain_stage2_goldilocks_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {rcfg : Recheck.Config} {inp : Recheck.Input} {rc : Recheck.Cert}
    {front : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance rcfg inp rc.table rc.relevance = true)
    (hf : Recheck.runFir rcfg inp.program rc = .ok front)
    {P1 P2 P3 P4 : Fir.Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : Key.CtorKey → Nat → Bool}
    {origOf : Array Fir.FunId}
    (hc : FirChain front.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (Fir.FunId × String)}
    {moduleProg : Aiur.Modules.Program GF} {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {dcfg : Depth.Config}
    (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program dcfg measures plan = true)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {f : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName 0))
    (hexp0 : front.fir.exports[0]? = some f)
    (hplan : fuelPlan.get? f = none)
    {view : Correct.View} {target : Ixon.Address} {rootC : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel front.src front.checked rc.relevance view target = .ok abi)
    (hroot : front.src.roots.head? = some (target, rootC))
    {as : List GF} {y : GF} (hlen : as.length = abi.arity)
    {wires : List (WireValue GF)} {output : WireValue GF}
    (signed : Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Circuit.Message GF}
    (rooted : Depth.erase dcfg root =
      Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    (arguments : DecodesValues compiled.specialized.program.enums wires
      (entryValues (as.map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.field y))
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (Tiling.Grouped.circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP Library.U32.Goldilocks.modulus (ivlsOf w))
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (stage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree romLayout) traces)
    (fixedValid : FixedTablesValid (Depth.system dcfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ Tiling.Grouped.allChips plan, Tiling.Bridge.checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (j : Nat)
      (hj : j < (stage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree
        romLayout).length),
      CircuitStage2Satisfied embed β γ
        (stage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree romLayout)[j]
        (traces[j]'(airOk.length_eq.symm ▸ hj)) (acc j) (accInitial j) (accFinal j))
    (hclose :
      ((List.range (stage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree
        romLayout).length).map fun j => accFinal j - accInitial j).sum +
        (fingerprint β γ ((Tiling.Bridge.encode callableId root).map embed))⁻¹ +
        ledgerLogUpSum embed β γ (memsegPreambleLedger romWidths ivlsOf) = 0)
    (hden : ∀ k ∈ (stage2Ledger callableId plan fixedMaps romWidths logBlowup extDegree romLayout
        root ivlsOf traces).support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep : ∀ k ∈ (stage2Ledger callableId plan fixedMaps romWidths logBlowup extDegree romLayout
        root ivlsOf traces).support,
      ∀ k' ∈ (stage2Ledger callableId plan fixedMaps romWidths logBlowup extDegree romLayout
        root ivlsOf traces).support, k' ≠ k → rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := stage2Ledger callableId plan fixedMaps romWidths logBlowup extDegree romLayout
        root ivlsOf traces
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (stage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree romLayout)
      traces < Library.U32.Goldilocks.modulus)
    (hromCnt : List.Forall₂ (fun w tr =>
        (extractRomEntries w romLayout tr).length + 1 < Library.U32.Goldilocks.modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < Library.U32.Goldilocks.modulus)
    (hmemWidth : ∀ c ∈ Tiling.Grouped.allChips plan,
      ∀ m ∈ c.memory, m.value.words.length < Library.U32.Goldilocks.modulus)
    (hshaped : Tiling.Bridge.Shaped.check (Depth.system dcfg physical.system)
      (Tiling.Grouped.allChips plan) callableId root Library.U32.Goldilocks.modulus = true)
    (hctxEmpty : (Depth.system dcfg physical.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ())
    {B : Nat}
    (hbud : BigNatWholeProof.BigPtrEqClockBudget P4 cert sched bigPlan (some B))
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundBounded P4 cert bigPlan prepared.environment.source.world g chip B)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel : groupedCircuitDepth compiled (totalRows (fnTracesOf callableId plan traces)) + B ≤
      minFuel)
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat front.src shapes 0 as.length = true) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
      GroundedFrontWitness.{u + 1} env limits rcfg inp rc front ∧
      Correct.keyOf inp.kernel.acc target = some (Correct.keyMap inp.kernel.rd rootC) ∧
      StrongModelDenotesEqVSet hΩ inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd rootC) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨root', -, hroot', -, hkey, -, -, -⟩ := groundCheck_spec hg
  have hrr : root' = rootC := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  have hexp4 : P4.exports[0]? = some f := by rw [firChain_exports_getElem? hc]; exact hexp0
  obtain ⟨hromValid, value, heap, ns, kFir, v, v0, hns, hargs, _, _, _, hbtvr, hrep, h0, hrel, _, _⟩ :=
    typed_circuit_sound_big_of_stage2_segmented_bounded_goldilocks embed β γ hc prepared lw hbc
      hexpOk compiled physical plan certOK selected hname hexp4 hplan (List.mem_of_getElem? hexp0)
      signed rooted outside arguments decoded callableId idOk names fixedMaps romWidths hndRom
      logBlowup extDegree romLayout ivlsOf hdisj traces airOk fixedValid enablesOk acc accInitial
      accFinal hstage2 hclose hden hsep hnonroot hrowsBound hbudget hromCnt hromWidths hmemWidth
      hshaped hctxEmpty hbud hBound hEmpty hfuel
  cases hrep
  obtain ⟨n, hnLt, rfl, hy⟩ := btvr_field_inv hbtvr
  have hv0 : v0 = .lit (.nat n) := hrel.eq_of_lit
  subst hv0
  have hval : y.val = n := by rw [← hy]; exact val_natCast_lt hnLt
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  have hsame : Correct.SameDenotation.{u + 1} inp.kernel.acc.env
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd root') [])
        ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
      (Grounding.litE y.val) := by
    rw [hval, hvals]
    exact grounded_fir_eval_nat_sameDenotation hf hexp0 hg hroot
      (by rw [← hvals, List.length_map]; exact hlen) h0
      (by rw [← hvals, List.length_map]; exact hshape)
  obtain ⟨sm⟩ := acceptedEnv_strongModel Ix.Kernel.VSet.{u} inp.kernel.acc
  exact ⟨hromValid, groundedFrontWitness_of_checks hacc hrd hcanonRel hf, hkey,
    sm, fun φ ρ => hsame Ix.Kernel.VSet.{u} sm.model φ ρ⟩

/-! ### General `--certified-general` / `--certified-build --no-params-entry` Composition -/

/-- **General Certified Build → `Ix.Kernel.Denotes` in `VSet.{u}` (`grounded_generalCertified_nat_VSet`, `S8-05`)**:
composes `CertifiedBuild.GeneralCertifiedHyps` (matching `--certified-general` /
`--certified-build --no-params-entry`) directly with `CertifiedBuild.bigLoweredWorld_of_checkUnfused`,
`FirPassCompose.FirChain`, `Sq5BoundHookBelow.typed_circuit_sound_big_firChain_bound_relative_below_goldilocks`,
and `IxCC.Correct.groundCheck` (`IxCCGrounding.rootSound`) to reach `Ix.Kernel.Denotes` in
`VSet.{u}` for ANY general Ix `Nat`-returning function — without hardcoding `"IxCCAiur.IxVM.verify"`
or `Fib`, without requiring `natCoreProgram`, and discharging `FirChain`, `BigLoweredWorld`,
and `checkShapeCanonNat` automatically from `GeneralCertifiedHyps`! -/
theorem grounded_generalCertified_nat_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {limits : Ix.Kernel.Admission.Limits}
    {l : Driver.TypedLinked} {fr : Driver.Front}
    {arity fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    (hyps : CertifiedBuild.GeneralCertifiedHyps l fr arity fuelEraseMin inlineFuseEnabled)
    (hacc : Src.KernelFront.accept fr.input.env limits = .ok fr.input.kernel.acc)
    (hrd : Src.KernelFront.Reading.build fr.input.kernel.acc fr.input.program = .ok fr.input.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance fr.cfg fr.input fr.cert.table fr.cert.relevance = true)
    (hf : Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    (hlow : ∀ lpRaw, l.loweredRaw? = some lpRaw →
      lowerProgramWithBigNat l.firWork l.lowered.cert l.resolvedSched = .ok (lpRaw, l.bigNatPlan))
    (hbc : bigCoreProgram l.firWork l.lowered.cert l.bigNatPlan = true)
    (hexpOk : exportParamsOk l.firWork l.lowered.cert = true)
    (hplan : ∀ g0, fr.levels.fir.exports[0]? = some g0 → l.fuelErase.plan.get? g0 = none)
    (hEmpty : l.bigNatPlan.isEmpty = true → l.boundFunIds = [])
    {view : Correct.View} {target : Ixon.Address} {rootC : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck fr.input.kernel fr.levels.src fr.levels.checked fr.cert.relevance
      view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : fr.levels.src.roots.head? = some (target, rootC))
    (harity : arity = abi.arity)
    (compiled : ModulesArtifact l.prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {dcfg : Depth.Config} {id : String → Except String Nat}
    (groupPlan : Grouping.Plan (Depth.system dcfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program dcfg measures groupPlan = true)
    {external : String}
    {entry : Aiur.Modules.Selection l.program l.prepared.environment.assembly.instances}
    (selected : l.prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified (entryName 0))
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {as : List GF} {y : GF} (hlen : as.length = arity)
    {wires : List (WireValue GF)} {output : WireValue GF}
    (signed : Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Circuit.Message GF}
    (rooted : Depth.erase dcfg root =
      Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Circuit.WeightedRow GF)}
    {rowCap bindSlope bindSlack ptrSlope ptrSlack maxDepth : Nat}
    (hrows : rows.length ≤ rowCap)
    (hRowCapLe39 : rowCap ≤ 2 ^ 39)
    (hDepthCap :
      groupedCallDepth rowCap
        compiled.circuit.inlined.program.functions.length
        compiled.circuit.inlined.maxExpandDepth + 1 ≤ maxDepth)
    (checked : groupPlan.checkMemo (Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues compiled.specialized.program.enums wires
      (entryValues (as.map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.field y))
    (hbud : BigPtrEqClockBudgetRelative l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan
      ptrSlope ptrSlack)
    (hBound : l.bigNatPlan.isEmpty = false →
      BigBoundHookBelow l.firWork l.lowered.cert l.bigNatPlan l.prepared.environment.source.world
        l.boundFunIds (some (bindSlope, bindSlack)) maxDepth)
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
        fuelEraseMin) :
    GroundedFrontWitness.{u + 1} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
      Correct.keyOf fr.input.kernel.acc target = some (Correct.keyMap fr.input.kernel.rd rootC) ∧
      StrongModelDenotesEqVSet hΩ fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd rootC) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  obtain ⟨lpRaw, hRawEq, hUnfChk⟩ := hyps.unfusedBigLoweredWorld
  have lw : BigLoweredWorld l.firWork l.lowered.cert l.resolvedSched lpRaw l.bigNatPlan
      l.prepared.environment.source.world l.boundFunIds :=
    CertifiedBuild.bigLoweredWorld_of_checkUnfused TypedGadgets.fieldCompatible64_goldilocks
      (hlow lpRaw hRawEq) l.prepared.environment.source hUnfChk
  have hcWork : FirChain fr.levels.fir l.fuelErase.program l.firDead l.firPoly l.firWork
      l.fuelErase.plan fuelEraseMin l.deadIsDead l.polyOrigOf := by
    rw [hyps.frontFirEq, hyps.constFoldEq]
    exact hyps.firChain
  obtain ⟨g0, _, hexp0, _⟩ := hyps.rootExport
  have hshape : checkShapeCanonNat fr.levels.src
      (IxCC.SrcShape.Produce.produce fr.levels.src rootC) 0 as.length = true := by
    rw [hlen]
    exact checkShapeCanonNat_of_generalCertifiedHyps hyps hg hnat hroot
  exact grounded_bigNat_firChain_accepted_nat_VSet hΩ hacc hrd hcanonRel hf hcWork l.prepared lw
    hbc hexpOk compiled physical groupPlan certOK selected hname hexp0 (hplan g0 hexp0) hg hroot
    valid (hlen.trans harity) signed rooted outside hrows hRowCapLe39 hDepthCap checked arguments
    decoded hbud hBound hEmpty hfuel hshape

/-- **Executable-Gate Corollary of `grounded_generalCertified_nat_VSet`**:
discharges `CertifiedBuild.GeneralCertifiedHyps` directly from
`(CertifiedBuild.evaluateGeneralCertifiedChecks l fr arity fuelEraseMin inlineFuseEnabled).mandatoryOk = true`! -/
theorem grounded_generalCertified_nat_VSet_of_checks (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {limits : Ix.Kernel.Admission.Limits}
    {l : Driver.TypedLinked} {fr : Driver.Front}
    {arity fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    (hGate : (CertifiedBuild.evaluateGeneralCertifiedChecks l fr arity
      fuelEraseMin inlineFuseEnabled).mandatoryOk = true)
    (hacc : Src.KernelFront.accept fr.input.env limits = .ok fr.input.kernel.acc)
    (hrd : Src.KernelFront.Reading.build fr.input.kernel.acc fr.input.program = .ok fr.input.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance fr.cfg fr.input fr.cert.table fr.cert.relevance = true)
    (hf : Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    (hlow : ∀ lpRaw, l.loweredRaw? = some lpRaw →
      lowerProgramWithBigNat l.firWork l.lowered.cert l.resolvedSched = .ok (lpRaw, l.bigNatPlan))
    (hbc : bigCoreProgram l.firWork l.lowered.cert l.bigNatPlan = true)
    (hexpOk : exportParamsOk l.firWork l.lowered.cert = true)
    (hplan : ∀ g0, fr.levels.fir.exports[0]? = some g0 → l.fuelErase.plan.get? g0 = none)
    (hEmpty : l.bigNatPlan.isEmpty = true → l.boundFunIds = [])
    {view : Correct.View} {target : Ixon.Address} {rootC : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck fr.input.kernel fr.levels.src fr.levels.checked fr.cert.relevance
      view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : fr.levels.src.roots.head? = some (target, rootC))
    (harity : arity = abi.arity)
    (compiled : ModulesArtifact l.prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {dcfg : Depth.Config} {id : String → Except String Nat}
    (groupPlan : Grouping.Plan (Depth.system dcfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program dcfg measures groupPlan = true)
    {external : String}
    {entry : Aiur.Modules.Selection l.program l.prepared.environment.assembly.instances}
    (selected : l.prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified (entryName 0))
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    {as : List GF} {y : GF} (hlen : as.length = arity)
    {wires : List (WireValue GF)} {output : WireValue GF}
    (signed : Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Circuit.Message GF}
    (rooted : Depth.erase dcfg root =
      Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Circuit.WeightedRow GF)}
    {rowCap bindSlope bindSlack ptrSlope ptrSlack maxDepth : Nat}
    (hrows : rows.length ≤ rowCap)
    (hRowCapLe39 : rowCap ≤ 2 ^ 39)
    (hDepthCap :
      groupedCallDepth rowCap
        compiled.circuit.inlined.program.functions.length
        compiled.circuit.inlined.maxExpandDepth + 1 ≤ maxDepth)
    (checked : groupPlan.checkMemo (Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : DecodesValues compiled.specialized.program.enums wires
      (entryValues (as.map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.field y))
    (hbud : BigPtrEqClockBudgetRelative l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan
      ptrSlope ptrSlack)
    (hBound : l.bigNatPlan.isEmpty = false →
      BigBoundHookBelow l.firWork l.lowered.cert l.bigNatPlan l.prepared.environment.source.world
        l.boundFunIds (some (bindSlope, bindSlack)) maxDepth)
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
        fuelEraseMin) :
    GroundedFrontWitness.{u + 1} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
      Correct.keyOf fr.input.kernel.acc target = some (Correct.keyMap fr.input.kernel.rd rootC) ∧
      StrongModelDenotesEqVSet hΩ fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd rootC) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) :=
  grounded_generalCertified_nat_VSet hΩ
    (CertifiedBuild.generalCertifiedChecks_implies_hyps l fr arity fuelEraseMin inlineFuseEnabled hGate)
    hacc hrd hcanonRel hf hlow hbc hexpOk hplan hEmpty hg hnat hroot harity compiled physical
    groupPlan certOK selected hname valid hlen signed rooted outside hrows hRowCapLe39 hDepthCap
    checked arguments decoded hbud hBound hfuel

end GroundedBigNatFirChain

end IxCC.AiurBackend.GroundedClaim

/-! ## 5. Mechanical Axiom Hygiene Fences -/

section GroundedClaimAxiomAudit

/-- info: 'IxCC.AiurBackend.GroundedClaim.grounded_cert_accepted_nat_sameDenotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.GroundedClaim.grounded_cert_accepted_nat_sameDenotation

/-- info: 'IxCC.AiurBackend.GroundedClaim.grounded_cert_accepted_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.GroundedClaim.grounded_cert_accepted_nat

/-- info: 'IxCC.AiurBackend.GroundedClaim.grounded_cert_accepted_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.GroundedClaim.grounded_cert_accepted_nat_VSet

/-- info: 'IxCC.AiurBackend.GroundedClaim.grounded_cert_accepted_nat_defEq_eq_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.GroundedClaim.grounded_cert_accepted_nat_defEq_eq_VSet

/-- info: 'IxCC.AiurBackend.GroundedClaim.grounded_typedCert_accepted_nat_sameDenotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.GroundedClaim.grounded_typedCert_accepted_nat_sameDenotation

/-- info: 'IxCC.AiurBackend.GroundedClaim.grounded_typedCert_accepted_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.GroundedClaim.grounded_typedCert_accepted_nat

/-- info: 'IxCC.AiurBackend.GroundedClaim.grounded_typedCert_accepted_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.GroundedClaim.grounded_typedCert_accepted_nat_VSet

/-- info: 'IxCC.AiurBackend.GroundedClaim.grounded_typedCert_accepted_enum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.GroundedClaim.grounded_typedCert_accepted_enum

/-- info: 'IxCC.AiurBackend.GroundedClaim.grounded_typedCert_accepted_enum_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.GroundedClaim.grounded_typedCert_accepted_enum_VSet

/-- info: 'IxCC.AiurBackend.GroundedClaim.grounded_typedCert_accepted_word_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.GroundedClaim.grounded_typedCert_accepted_word_VSet

/-- info: 'IxCC.AiurBackend.GroundedClaim.grounded_typedCert_accepted_natTuple_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.GroundedClaim.grounded_typedCert_accepted_natTuple_VSet

/-- info: 'IxCC.AiurBackend.GroundedClaim.grounded_typedCert_accepted_optionNat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.GroundedClaim.grounded_typedCert_accepted_optionNat_VSet

/-- info: 'IxCC.AiurBackend.GroundedClaim.grounded_typedCert_accepted_byteList_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.GroundedClaim.grounded_typedCert_accepted_byteList_VSet

/-- info: 'IxCC.AiurBackend.GroundedClaim.grounded_typedCert_accepted_byteArray_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.GroundedClaim.grounded_typedCert_accepted_byteArray_VSet

/-- info: 'IxCC.AiurBackend.GroundedClaim.grounded_cert_accepted_stage2_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.GroundedClaim.grounded_cert_accepted_stage2_goldilocks

/-- info: 'IxCC.AiurBackend.GroundedClaim.grounded_cert_accepted_stage2_goldilocks_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.GroundedClaim.grounded_cert_accepted_stage2_goldilocks_VSet

/-- info: 'IxCC.AiurBackend.GroundedClaim.grounded_typed_accepted_stage2_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.GroundedClaim.grounded_typed_accepted_stage2_goldilocks

/-- info: 'IxCC.AiurBackend.GroundedClaim.grounded_typed_accepted_stage2_goldilocks_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.GroundedClaim.grounded_typed_accepted_stage2_goldilocks_VSet

/-- info: 'IxCC.AiurBackend.GroundedClaim.grounded_bigNat_firChain_entry_bounded_sameDenotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.GroundedClaim.grounded_bigNat_firChain_entry_bounded_sameDenotation

/-- info: 'IxCC.AiurBackend.GroundedClaim.grounded_bigNat_firChain_accepted_nat_sameDenotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.GroundedClaim.grounded_bigNat_firChain_accepted_nat_sameDenotation

/-- info: 'IxCC.AiurBackend.GroundedClaim.grounded_bigNat_firChain_accepted_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.GroundedClaim.grounded_bigNat_firChain_accepted_nat

/-- info: 'IxCC.AiurBackend.GroundedClaim.grounded_bigNat_firChain_accepted_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.GroundedClaim.grounded_bigNat_firChain_accepted_nat_VSet

/-- info: 'IxCC.AiurBackend.GroundedClaim.grounded_bigNat_firChain_stage2_goldilocks_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.GroundedClaim.grounded_bigNat_firChain_stage2_goldilocks_VSet

/-- info: 'IxCC.AiurBackend.GroundedClaim.grounded_generalCertified_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.GroundedClaim.grounded_generalCertified_nat_VSet

/-- info: 'IxCC.AiurBackend.GroundedClaim.grounded_generalCertified_nat_VSet_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.GroundedClaim.grounded_generalCertified_nat_VSet_of_checks

end GroundedClaimAxiomAudit
