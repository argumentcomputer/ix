import IxCCAiur.MultiStarkForwardCore
import IxCCAiur.IxVMCertChain

/-! # IxVM-C Stage-2 Multi-STARK Soundness Bridge (`IxCCAiur.MultiStarkForwardBridge`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.MultiStarkForwardBridge

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library Aiur.Optimized
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open IxCC.Fir (Program Fun FunId evalCall)
open IxCC.Key (CtorKey)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.AiurBackend.Lower (natLimit qualified funName entryName)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 fieldCompatible64_goldilocks)
open IxCC.AiurBackend.Gadgets (WorldHasFn)
open IxCC.AiurBackend.BigNatLower (BigNatPlan lowerProgramWithBigNat)
open IxCC.AiurBackend.BigNatWholeProof
  (BTVR bigFast retBigRep bigCoreProgram BigLoweredWorld BigPtrEqClockBudgetRelative)
open IxCC.AiurBackend.BigNatForward
  (BigNatForwardWorld BigNatForwardDom ix_to_aiur_forward_sq1_to_sq4)
open IxCC.AiurBackend.FirPassCompose (FirChain FirChainExact)
open IxCC.AiurBackend.LinkPasses (certifiedLinkFns)
open IxCC.AiurBackend.SourceForward
  (HeapValRel LinkedSourceCompat boundQualifiedNames)
open IxCC.AiurBackend.OptimizedForwardBridge
  (checkSourcePtrEqFree BoundFnFwdSpecExact evalFn_certifiedLinkFns_forward_exact)
open IxCC.AiurBackend.BigNatChainBridge
  (BigBoundSoundBounded BigBoundSoundRelative decodedTraceROM groupedCircuitDepth
   typed_entry_backward_sound_big_bound_firChain_bounded)
open IxCC.AiurBackend.IxVMCertChain
  (IxVMKernelConclusion CD3RootAgreement goldilocksDigestWords paramsBigRepClean
   ixvmGroupedClockBound ixvmC_sound)

private abbrev GF : Type := Aiur.Library.U32.Goldilocks.F

universe u w

section Stage2BackwardComposition

private theorem ixvmGroupedClockBound_mono_rows
    {moduleProg : Modules.Program GF} {prepared : Modules.Prepared moduleProg}
    (compiled : ModulesArtifact prepared) (rom : WidthROM GF)
    {n₁ n₂ bindSlope bindSlack ptrSlope ptrSlack : Nat} (hle : n₁ ≤ n₂) :
    ixvmGroupedClockBound compiled rom n₁ bindSlope bindSlack ptrSlope ptrSlack ≤
      ixvmGroupedClockBound compiled rom n₂ bindSlope bindSlack ptrSlope ptrSlack := by
  unfold ixvmGroupedClockBound groupedCircuitDepth
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_left _
      (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)) _)) _

/-- **`S7-05` Segmented Stage-2 Multi-STARK → `IxVMCertChain.ixvmC_sound` (Goldilocks):**
Lifts Stage-1 AIR + Stage-2 rational LogUp satisfaction (segmented mode with `MEMSEG` preamble)
directly into `IxVMCertChain.ixvmC_sound`, discharging `DepthCertified`, `cfg.bits ≤ 24`,
`WellFormedActivation`, `rom.Valid`, and `checkMemo` to conclude `IxVMKernelConclusion V p ...`! -/
theorem ixvmC_sound_of_stage2_segmented_goldilocks (V : Type w) [Ix.Kernel.SetTheory V]
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Modules.Program GF}
    {id : String → Except String Nat}
    (prepared : Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hix : WitnessIO.IxVMIOWorld prepared.environment.source.world)
    (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
    {external entryNm : String}
    {entry : Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryNm)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsEntry.ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryNm)
      ParamsEntry.paramsEntryParamNames
      (Lower.qualifyExprF GF (ParamsEntry.paramsEntryBody desc (funName root))))
    (hreaders : ParamsEntry.ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : GF}
    {wires : List (WireValue GF)} {output : WireValue GF}
    (signed : Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Circuit.Message GF}
    (rooted : Depth.erase cfg rootMsg =
      Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    (arguments : DecodesValues compiled.specialized.program.enums wires
      (entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (Tiling.Grouped.circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP Library.U32.Goldilocks.modulus (ivlsOf w))
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ Tiling.Grouped.allChips plan, Tiling.Bridge.checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (j : Nat)
      (hj : j < (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout).length),
      CircuitStage2Satisfied embed β γ
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
          extDegree romLayout)[j]
        (traces[j]'(airOk.length_eq.symm ▸ hj))
        (acc j) (accInitial j) (accFinal j))
    (hclose :
      ((List.range (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout).length).map fun j => accFinal j - accInitial j).sum +
        (fingerprint β γ ((Tiling.Bridge.encode callableId rootMsg).map embed))⁻¹ +
        ledgerLogUpSum embed β γ (memsegPreambleLedger romWidths ivlsOf) = 0)
    (hden :
      let L := Finsupp.mapDomain Tiling.trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (Tiling.Bridge.encode callableId rootMsg) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain Tiling.trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (Tiling.Bridge.encode callableId rootMsg) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain Tiling.trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (Tiling.Bridge.encode callableId rootMsg) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces < Library.U32.Goldilocks.modulus)
    (hromCnt : List.Forall₂ (fun w tr =>
        (extractRomEntries w romLayout tr).length + 1 < Library.U32.Goldilocks.modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < Library.U32.Goldilocks.modulus)
    (hmemWidth : ∀ c ∈ Tiling.Grouped.allChips plan,
      ∀ m ∈ c.memory, m.value.words.length < Library.U32.Goldilocks.modulus)
    (hshaped : Tiling.Bridge.Shaped.check (Depth.system cfg physical.system)
      (Tiling.Grouped.allChips plan) callableId rootMsg Library.U32.Goldilocks.modulus = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) rootMsg = .ok ())
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      let rom := extractWidthROM romWidths romLayout
        (romTracesOf callableId plan fixedMaps logBlowup traces)
      ixvmGroupedClockBound compiled rom (totalRows (fnTracesOf callableId plan traces))
        bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ p : ParamsEntry.VerifyParams,
      IxVMKernelConclusion V p (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  have hsum0 := batch_stage2_logup_eq_trimmed_sum embed β γ
    (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
    traces acc accInitial accFinal (Tiling.Bridge.encode callableId rootMsg)
    (memsegPreambleLedger romWidths ivlsOf) airOk.length_eq.symm hstage2 hclose
  have hbal : Finsupp.mapDomain Tiling.trimZeros
      ((List.zipWith circuitLedger
          (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
            extDegree romLayout) traces).sum +
        Finsupp.single (Tiling.Bridge.encode callableId rootMsg) 1 +
        memsegPreambleLedger romWidths ivlsOf) = 0 :=
    trimmed_ledger_zero_of_logup_sum embed β γ _ hden hsep hnonroot hsum0
  have hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup true
      extDegree romLayout rootMsg (memsegPreambleLedger romWidths ivlsOf) traces :=
    ⟨airOk, fixedValid, enablesOk, memsegPreambleLedger_head romWidths ivlsOf, hbal⟩
  obtain ⟨⟨certified, bits, activated⟩, hromValid, wrows, hlen, hbound, hchecked⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_segmented_goldilocks compiled.circuit physical plan
      certOK callableId idOk names fixedMaps romWidths hndRom logBlowup extDegree romLayout rootMsg
      ivlsOf hdisj traces hsat hrowsBound hbudget hromCnt hromWidths hmemWidth hshaped hctxEmpty
  have hfuel' := (ixvmGroupedClockBound_mono_rows compiled _ hlen).trans hfuel
  exact ⟨hromValid,
    ixvmC_sound V hc prepared lw hbc hix compiled physical certified bits plan activated selected
      hname hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders hFront hP0 hsrc hexpFront hCD3
      hromValid signed rooted outside hbound hchecked arguments decoded hbud hBound hEmpty hfuel'⟩

/-- **`CompiledCert` + Stage-2 Segmented Multi-STARK Bridge:**
Discharges `Claim.Accepted` for any `CompiledCert.Cert` directly from Stage-2 segmented
Multi-STARK satisfaction (`CircuitStage2Satisfied` + `hclose` with `memsegPreambleLedger`). -/
theorem compiledCert_accepted_of_stage2_segmented_goldilocks
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {P : Program} {prog : Generic.Program Nat}
    {moduleProg : Modules.Program GF} {prepared : Modules.Prepared moduleProg}
    {i : Nat} (cert : CompiledCert.Cert (P := P) (prog := prog) prepared i)
    {args : List (SourceValue GF)} {result : Value GF}
    {wires : List (WireValue GF)} {output : WireValue GF}
    (signed : Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Circuit.Message GF}
    (rooted : Depth.erase cert.dcfg root =
      Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    (arguments : DecodesValues cert.compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode cert.compiled.specialized.program.enums = some result)
    (callableId : String → Nat) (idOk : ∀ x n, cert.id x = .ok n → n = callableId x)
    (names : (Tiling.Grouped.circuitNames cert.plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP Library.U32.Goldilocks.modulus (ivlsOf w))
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cert.dcfg cert.physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (tblTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ Tiling.Grouped.allChips cert.plan, Tiling.Bridge.checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (j : Nat)
      (hj : j < (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup true
        extDegree romLayout).length),
      CircuitStage2Satisfied embed β γ
        (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup true
          extDegree romLayout)[j]
        (traces[j]'(airOk.length_eq.symm ▸ hj))
        (acc j) (accInitial j) (accFinal j))
    (hclose :
      ((List.range (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup true
        extDegree romLayout).length).map fun j => accFinal j - accInitial j).sum +
        (fingerprint β γ ((Tiling.Bridge.encode callableId root).map embed))⁻¹ +
        ledgerLogUpSum embed β γ (memsegPreambleLedger romWidths ivlsOf) = 0)
    (hden :
      let L := Finsupp.mapDomain Tiling.trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (Tiling.Bridge.encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain Tiling.trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (Tiling.Bridge.encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain Tiling.trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (Tiling.Bridge.encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup true extDegree romLayout)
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
      (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    Claim.Accepted prepared i args result := by
  have hsum0 := batch_stage2_logup_eq_trimmed_sum embed β γ
    (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup true extDegree romLayout)
    traces acc accInitial accFinal (Tiling.Bridge.encode callableId root)
    (memsegPreambleLedger romWidths ivlsOf) airOk.length_eq.symm hstage2 hclose
  have hbal : Finsupp.mapDomain Tiling.trimZeros
      ((List.zipWith circuitLedger
          (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup true
            extDegree romLayout) traces).sum +
        Finsupp.single (Tiling.Bridge.encode callableId root) 1 +
        memsegPreambleLedger romWidths ivlsOf) = 0 :=
    trimmed_ledger_zero_of_logup_sum embed β γ _ hden hsep hnonroot hsum0
  have hsat : LoweredSystemSatisfied callableId cert.plan fixedMaps romWidths logBlowup true
      extDegree romLayout root (memsegPreambleLedger romWidths ivlsOf) traces :=
    ⟨airOk, fixedValid, enablesOk, memsegPreambleLedger_head romWidths ivlsOf, hbal⟩
  obtain ⟨_, hromValid, wrows, _, hbound, hchecked⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_segmented_goldilocks cert.compiled.circuit
      cert.physical cert.plan cert.depthPlanOk callableId idOk names fixedMaps romWidths hndRom
      logBlowup extDegree romLayout root ivlsOf hdisj traces hsat hrowsBound hbudget hromCnt
      hromWidths hmemWidth hshaped hctxEmpty
  exact cert.accepted_of_checkMemo hromValid signed rooted outside hbound hchecked arguments decoded

/-- **`S7-06` Vectorized Stage-2 Multi-STARK → `BigNatChainBridge` Soundness (Goldilocks):**
Composes `Aiur.MultiStarkBridge.lowerVectorizedFullSystem_stage2_checkDepthPlan_eval_bounded_goldilocks`
under the K-lane weighted row sum `totalWeightedRows callableId vplan traces ≤ maxBatchRows`
directly into `BigNatChainBridge.typed_entry_backward_sound_big_bound_firChain_bounded`
with zero `hclock` hypothesis! -/
theorem typed_circuit_sound_big_of_vectorized_stage2_bounded_goldilocks
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Modules.Program GF}
    {id : String → Except String Nat}
    (prepared : Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : TypedBackward.exportParamsOk P4 cert = true)
    (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config}
    (vplan : Vectorize.VectorizedPlan (Depth.system cfg physical.system) id)
    (hvvalid : vplan.checkValid = true)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures vplan.base = true)
    {external : String}
    {entry : Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {f : FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none) (hexp0 : f ∈ P0.exports)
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
    (names : (Tiling.Grouped.circuitNames vplan.base).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup false
        extDegree romLayout)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (vecTblTracesOf callableId vplan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ Tiling.Grouped.allChips vplan.base, Tiling.Bridge.checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (j : Nat)
      (hj : j < (Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup false
        extDegree romLayout).length),
      CircuitStage2Satisfied embed β γ
        (Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup false
          extDegree romLayout)[j]
        (traces[j]'(airOk.length_eq.symm ▸ hj))
        (acc j) (accInitial j) (accFinal j))
    (hclose :
      ((List.range (Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup false
        extDegree romLayout).length).map fun j => accFinal j - accInitial j).sum +
        (fingerprint β γ ((Tiling.Bridge.encode callableId root).map embed))⁻¹ = 0)
    (hden :
      let L := Finsupp.mapDomain Tiling.trimZeros
        ((List.zipWith circuitLedger
            (Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (Tiling.Bridge.encode callableId root) 1)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain Tiling.trimZeros
        ((List.zipWith circuitLedger
            (Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (Tiling.Bridge.encode callableId root) 1)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain Tiling.trimZeros
        ((List.zipWith circuitLedger
            (Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (Tiling.Bridge.encode callableId root) 1)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalWeightedRows callableId vplan traces ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup false
        extDegree romLayout)
      traces < Library.U32.Goldilocks.modulus)
    (hromCap : List.Forall₂
      (fun w tr => romLayoutLanes romLayout w * tr.height ≤ Library.U32.Goldilocks.modulus)
      romWidths (vecRomTracesOf callableId vplan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < Library.U32.Goldilocks.modulus)
    (hmemWidth : ∀ c ∈ Tiling.Grouped.allChips vplan.base,
      ∀ m ∈ c.memory, m.value.words.length < Library.U32.Goldilocks.modulus)
    (hshaped : Tiling.Bridge.Shaped.check (Depth.system cfg physical.system)
      (Tiling.Grouped.allChips vplan.base) callableId root Library.U32.Goldilocks.modulus = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ())
    {B : Nat}
    (hbud : BigNatWholeProof.BigPtrEqClockBudget P4 cert sched bigPlan (some B))
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundBounded P4 cert bigPlan prepared.environment.source.world g chip B)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel : groupedCircuitDepth compiled (totalWeightedRows callableId vplan traces) + B ≤
      minFuel) :
    let rom := extractWidthROM romWidths romLayout
      (vecRomTracesOf callableId vplan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ (value : SourceValue GF) (heap : Heap GF) (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : GF)) ∧
      k ≤ groupedCircuitDepth compiled (totalWeightedRows callableId vplan traces) + B ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f)
        v value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 := by
  obtain ⟨hromValid, value, heap, hevalBnd, hrep⟩ :=
    lowerVectorizedFullSystem_stage2_checkDepthPlan_eval_bounded_goldilocks embed β γ
      prepared compiled physical vplan hvvalid certOK selected signed rooted outside arguments
      decoded callableId idOk names fixedMaps romWidths hndRom logBlowup extDegree romLayout
      traces airOk fixedValid enablesOk acc accInitial accFinal hstage2 hclose hden hsep hnonroot
      hrowsBound hbudget hromCap hromWidths hmemWidth hshaped hctxEmpty
  rw [hname] at hevalBnd
  obtain ⟨ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, hbtvr, h0, hrel, hmin4, hmin0⟩ :=
    typed_entry_backward_sound_big_bound_firChain_bounded hc fieldCompatible64_goldilocks lw hbc
      hexpOk hbud hBound hEmpty hexp4 hplan hexp0 (Backward.EvalFnN.ofEvalFnBounded hevalBnd) hfuel
  exact ⟨hromValid, value, heap, ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, hbtvr, hrep, h0,
    hrel, hmin4, hmin0⟩

end Stage2BackwardComposition

section Sq7BridgeAxiomAudit

/-- info: 'IxCC.AiurBackend.MultiStarkForwardBridge.ixvmC_sound_of_stage2_segmented_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.MultiStarkForwardBridge.ixvmC_sound_of_stage2_segmented_goldilocks

/-- info: 'IxCC.AiurBackend.MultiStarkForwardBridge.compiledCert_accepted_of_stage2_segmented_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.MultiStarkForwardBridge.compiledCert_accepted_of_stage2_segmented_goldilocks

/-- info: 'IxCC.AiurBackend.MultiStarkForwardBridge.typed_circuit_sound_big_of_vectorized_stage2_bounded_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.MultiStarkForwardBridge.typed_circuit_sound_big_of_vectorized_stage2_bounded_goldilocks

end Sq7BridgeAxiomAudit

end IxCC.AiurBackend.MultiStarkForwardBridge
