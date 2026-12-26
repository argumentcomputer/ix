import Aiur.MultiStarkBridgeExt.FixedTables

set_option autoImplicit false

namespace Aiur.MultiStarkBridge

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec
open Aiur.Tiling (Ledger SmallCast smallCast_zmod trimZeros trimZeros_inj_of_length trimZeros_head)
open Aiur.Tiling.Bridge (Boolean checkChipEnables boolean_of_checkChipEnables encode encodeRom Shaped)
open Aiur.Tiling.Grouped (allChips circuitNames group_row group_inspect group_virtual
  instLedger lowerGroup memberInst project trimZeros_eq_iff static_of_checkDepthPlan)

section S705

/-! ### Segmented `checkMemo`, Stage-2 & `EvalFnBounded` Headlines (Goldilocks) -/

section GoldilocksS705

open Aiur.Library.U32.Goldilocks (modulus)

local notation "GF" => Library.U32.Goldilocks.F

/-- **End-to-End CheckDepthPlan + Memo Bridge (Segmented Goldilocks, Full Modulus):**
Delivers `(DepthCertified ∧ cfg.bits ≤ 24 ∧ WellFormedActivation) ∧ rom.Valid ∧
∃ wrows, wrows.length ≤ totalRows fnTraces ∧ wrows.length ≤ maxBatchRows ∧
plan.checkMemo (Erasure.rawROM rom) root wrows = .ok ()` for `segmented = true` with
`memsegPreambleLedger`. -/
theorem lowerFullSystem_checkDepthPlan_checkMemo_segmented_goldilocks
    {source : Generic.Source GF} {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized)
    (physical : Physical.Prepared compiled.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.inlined.program cfg measures plan = true)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (root : Circuit.Message GF)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP modulus (ivlsOf w))
    (traces : List (CircuitTrace GF))
    (hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup true
      extDegree romLayout root (memsegPreambleLedger romWidths ivlsOf) traces)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces < modulus)
    (hromCnt : List.Forall₂ (fun w tr => (extractRomEntries w romLayout tr).length + 1 < modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < modulus)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < modulus)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root modulus = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    (Physical.Prepared.DepthCertified compiled physical cfg ∧ cfg.bits ≤ 24 ∧ plan.WellFormedActivation) ∧
    rom.Valid ∧
    ∃ wrows : List (WeightedRow GF),
      wrows.length ≤ totalRows (fnTracesOf callableId plan traces) ∧
      wrows.length ≤ maxBatchRows ∧
      plan.checkMemo (Erasure.rawROM rom) root wrows = .ok () := by
  have hplan := Physical.Prepared.checkDepthPlan_sound certOK
  set rom := extractWidthROM romWidths romLayout
    (romTracesOf callableId plan fixedMaps logBlowup traces)
  have hromValid : rom.Valid :=
    extractWidthROM_valid_segmented_zmod goldilocks_sixteen_lt_modulus callableId idOk plan
      fixedMaps romWidths hndRom hromWidths logBlowup extDegree romLayout root ivlsOf
      hdisj traces hsat hromCnt
  have hctx : (Depth.system cfg physical.system).checkContext (Erasure.rawROM rom) root = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := System.checkContext_iff.mp hctxEmpty
    exact System.checkContext_iff.mpr ⟨hformed, hpub, Erasure.rawROM_valid hromValid, hwf⟩
  obtain ⟨wrows, hlen, hchecked⟩ :=
    lowerFullSystem_satisfied_implies_checkMemo callableId idOk plan hplan.2.2 names fixedMaps
      romWidths logBlowup true extDegree romLayout root (memsegPreambleLedger romWidths ivlsOf)
      traces hsat goldilocks_smallCast_modulus goldilocks_sixteen_lt_modulus hbudget
      hromWidths hmemWidth hshaped hctx
  exact ⟨hplan, hromValid, wrows, hlen, hlen.trans hrowsBound, hchecked⟩

/-- **Full Stage-2 Grouped Rational LogUp → Call-Depth-Bounded Source Evaluation (Standalone Goldilocks):**
Concludes `Generic.OpenSource.EvalFnBounded` (with explicit call-depth bound derived from
`totalRows (fnTracesOf ...) ≤ maxBatchRows`) + `Represents` + `rom.Valid`, directly
composable into `IxVMCertChain` and `BigNatChainBridge`! -/
theorem lowerFullSystem_stage2_checkDepthPlan_eval_bounded_goldilocks
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {program : Aiur.Modules.Program GF}
    (prepared : Aiur.Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
    {external : String}
    {entry : Aiur.Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {args : List (SourceValue GF)} {result : Value GF}
    {wires : List (WireValue GF)} {output : WireValue GF}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Circuit.Message GF}
    (rooted : Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (i : Nat)
      (hi : i < (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
        extDegree romLayout).length),
      CircuitStage2Satisfied embed β γ
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
          extDegree romLayout)[i]
        (traces[i]'(airOk.length_eq.symm ▸ hi))
        (acc i) (accInitial i) (accFinal i))
    (hclose :
      ((List.range (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
        extDegree romLayout).length).map fun i => accFinal i - accInitial i).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ = 0)
    (hden :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < modulus)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < modulus)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < modulus)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root modulus = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap,
      Generic.OpenSource.EvalFnBounded prepared.environment.source.world
        ((totalRows (fnTracesOf callableId plan traces) *
            compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        entry.resolved.name args [] value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  have hsum0 := batch_stage2_logup_eq_trimmed_sum embed β γ
    (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false extDegree romLayout)
    traces acc accInitial accFinal (encode callableId root) 0
    airOk.length_eq.symm hstage2 (by simpa [ledgerLogUpSum_zero] using hclose)
  simp only [add_zero] at hsum0
  have hbal : Finsupp.mapDomain trimZeros
      ((List.zipWith circuitLedger
          (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
            extDegree romLayout) traces).sum +
        Finsupp.single (encode callableId root) 1 + 0) = 0 := by
    rw [add_zero]
    exact trimmed_ledger_zero_of_logup_sum embed β γ _ hden hsep hnonroot hsum0
  have hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup false
      extDegree romLayout root 0 traces :=
    ⟨airOk, fixedValid, enablesOk, fun _ h => absurd rfl h, hbal⟩
  obtain ⟨certified, bits, activated⟩ := Physical.Prepared.checkDepthPlan_sound certOK
  obtain ⟨_, _, hRomAir, _, _⟩ := hsat.split
  set rom := extractWidthROM romWidths romLayout
    (romTracesOf callableId plan fixedMaps logBlowup traces)
  have hromValid : rom.Valid :=
    extractWidthROM_valid_unsegmented goldilocks_smallCast_modulus romWidths hndRom romLayout
      logBlowup extDegree _ hRomAir hromCap
  have hctx : (Depth.system cfg physical.system).checkContext (Erasure.rawROM rom) root = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := System.checkContext_iff.mp hctxEmpty
    exact System.checkContext_iff.mpr ⟨hformed, hpub, Erasure.rawROM_valid hromValid, hwf⟩
  obtain ⟨wrows, hlen, hchecked⟩ :=
    lowerFullSystem_satisfied_implies_checkMemo callableId idOk plan activated names fixedMaps
      romWidths logBlowup false extDegree romLayout root 0 traces hsat
      goldilocks_smallCast_modulus goldilocks_sixteen_lt_modulus hbudget hromWidths hmemWidth
      hshaped hctx
  obtain ⟨value, heap, ⟨entry', hfind', heval⟩, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_bounded_goldilocks compiled physical certified bits
      plan activated selected hromValid signed rooted outside (hlen.trans hrowsBound)
      hchecked arguments decoded
  have hentryEq : entry' = entry := Option.some.inj (hfind'.symm.trans selected)
  subst hentryEq
  have hdepthLe :
      ((wrows.length * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth) ≤
      ((totalRows (fnTracesOf callableId plan traces) *
          compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth) :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlen)) _
  exact ⟨hromValid, value, heap, heval.mono hdepthLe, hrep⟩

/-- **Full Stage-2 Grouped Rational LogUp → Call-Depth-Bounded Source Evaluation (Segmented Goldilocks with `MEMSEG` Preamble):**
Starts directly from retuned Stage-2 rational LogUp constraints (`CircuitStage2Satisfied`)
in segmented mode (`segmented = true`, `memsegPreambleLedger`), concludes
`Generic.OpenSource.EvalFnBounded` + `Represents` + `rom.Valid`! -/
theorem lowerFullSystem_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {program : Aiur.Modules.Program GF}
    (prepared : Aiur.Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
    {external : String}
    {entry : Aiur.Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {args : List (SourceValue GF)} {result : Value GF}
    {wires : List (WireValue GF)} {output : WireValue GF}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Circuit.Message GF}
    (rooted : Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP modulus (ivlsOf w))
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (i : Nat)
      (hi : i < (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout).length),
      CircuitStage2Satisfied embed β γ
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
          extDegree romLayout)[i]
        (traces[i]'(airOk.length_eq.symm ▸ hi))
        (acc i) (accInitial i) (accFinal i))
    (hclose :
      ((List.range (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout).length).map fun i => accFinal i - accInitial i).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ +
        ledgerLogUpSum embed β γ (memsegPreambleLedger romWidths ivlsOf) = 0)
    (hden :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces < modulus)
    (hromCnt : List.Forall₂ (fun w tr => (extractRomEntries w romLayout tr).length + 1 < modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < modulus)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < modulus)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root modulus = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap,
      Generic.OpenSource.EvalFnBounded prepared.environment.source.world
        ((totalRows (fnTracesOf callableId plan traces) *
            compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        entry.resolved.name args [] value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  have hsum0 := batch_stage2_logup_eq_trimmed_sum embed β γ
    (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
    traces acc accInitial accFinal (encode callableId root) (memsegPreambleLedger romWidths ivlsOf)
    airOk.length_eq.symm hstage2 hclose
  have hbal : Finsupp.mapDomain trimZeros
      ((List.zipWith circuitLedger
          (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
            extDegree romLayout) traces).sum +
        Finsupp.single (encode callableId root) 1 +
        memsegPreambleLedger romWidths ivlsOf) = 0 :=
    trimmed_ledger_zero_of_logup_sum embed β γ _ hden hsep hnonroot hsum0
  have hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup true
      extDegree romLayout root (memsegPreambleLedger romWidths ivlsOf) traces :=
    ⟨airOk, fixedValid, enablesOk, memsegPreambleLedger_head romWidths ivlsOf, hbal⟩
  obtain ⟨⟨certified, bits, activated⟩, hromValid, wrows, hlen, hbound, hchecked⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_segmented_goldilocks compiled.circuit physical plan
      certOK callableId idOk names fixedMaps romWidths hndRom logBlowup extDegree romLayout root
      ivlsOf hdisj traces hsat hrowsBound hbudget hromCnt hromWidths hmemWidth hshaped hctxEmpty
  obtain ⟨value, heap, ⟨entry', hfind', heval⟩, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_bounded_goldilocks compiled physical certified bits
      plan activated selected hromValid signed rooted outside hbound hchecked arguments decoded
  have hentryEq : entry' = entry := Option.some.inj (hfind'.symm.trans selected)
  subst hentryEq
  have hdepthLe :
      ((wrows.length * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth) ≤
      ((totalRows (fnTracesOf callableId plan traces) *
          compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth) :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlen)) _
  exact ⟨hromValid, value, heap, heval.mono hdepthLe, hrep⟩

/-- **Full Stage-2 Grouped Rational LogUp → Source Evaluation (Segmented Goldilocks):**
Unbounded `prepared.EvalFn` corollary of
`lowerFullSystem_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks`. -/
theorem lowerFullSystem_stage2_checkDepthPlan_eval_segmented_goldilocks
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {program : Aiur.Modules.Program GF}
    (prepared : Aiur.Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
    {external : String}
    {entry : Aiur.Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {args : List (SourceValue GF)} {result : Value GF}
    {wires : List (WireValue GF)} {output : WireValue GF}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Circuit.Message GF}
    (rooted : Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP modulus (ivlsOf w))
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (i : Nat)
      (hi : i < (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout).length),
      CircuitStage2Satisfied embed β γ
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
          extDegree romLayout)[i]
        (traces[i]'(airOk.length_eq.symm ▸ hi))
        (acc i) (accInitial i) (accFinal i))
    (hclose :
      ((List.range (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout).length).map fun i => accFinal i - accInitial i).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ +
        ledgerLogUpSum embed β γ (memsegPreambleLedger romWidths ivlsOf) = 0)
    (hden :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces < modulus)
    (hromCnt : List.Forall₂ (fun w tr => (extractRomEntries w romLayout tr).length + 1 < modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < modulus)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < modulus)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root modulus = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap, prepared.EvalFn external args value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  obtain ⟨hromValid, value, heap, heval, hrep⟩ :=
    lowerFullSystem_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks embed β γ
      prepared compiled physical plan certOK selected signed rooted outside arguments decoded
      callableId idOk names fixedMaps romWidths hndRom logBlowup extDegree romLayout ivlsOf
      hdisj traces airOk fixedValid enablesOk acc accInitial accFinal hstage2 hclose hden
      hsep hnonroot hrowsBound hbudget hromCnt hromWidths hmemWidth hshaped hctxEmpty
  exact ⟨hromValid, value, heap, ⟨entry, selected, heval.toEvalFn⟩, hrep⟩

/-! ### Policy-Parametric Goldilocks End-to-End Headlines (`S7-08`: `isZk = true` & `LookupGroupPolicy.friAware`) -/

/-- **Policy- & ZK-Aware Stage-2 Grouped Rational LogUp → Source Evaluation (Standalone Goldilocks):**
Covers both `v6-zk` (`isZk = true`) and `LookupGroupPolicy.friAware` / `friAwareWeighted`
over `MultiStarkSpec.lowerFullSystemWithPolicy`. -/
theorem lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_goldilocks
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {program : Aiur.Modules.Program GF}
    (prepared : Aiur.Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
    {external : String}
    {entry : Aiur.Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {args : List (SourceValue GF)} {result : Value GF}
    {wires : List (WireValue GF)} {output : WireValue GF}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Circuit.Message GF}
    (rooted : Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup false
        extDegree romLayout isZk numQueries policy)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (i : Nat)
      (hi : i < (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup false
        extDegree romLayout isZk numQueries policy).length),
      CircuitStage2Satisfied embed β γ
        (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup false
          extDegree romLayout isZk numQueries policy)[i]
        (traces[i]'(airOk.length_eq.symm ▸ hi))
        (acc i) (accInitial i) (accFinal i))
    (hclose :
      ((List.range (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup false
        extDegree romLayout isZk numQueries policy).length).map fun i => accFinal i - accInitial i).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ = 0)
    (hden :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup false
              extDegree romLayout isZk numQueries policy) traces).sum +
          Finsupp.single (encode callableId root) 1)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup false
              extDegree romLayout isZk numQueries policy) traces).sum +
          Finsupp.single (encode callableId root) 1)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup false
              extDegree romLayout isZk numQueries policy) traces).sum +
          Finsupp.single (encode callableId root) 1)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup false
        extDegree romLayout isZk numQueries policy)
      traces < modulus)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < modulus)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < modulus)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root modulus = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap, prepared.EvalFn external args value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  have hsum0 := batch_stage2_logup_eq_trimmed_sum embed β γ
    (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup false
      extDegree romLayout isZk numQueries policy)
    traces acc accInitial accFinal (encode callableId root) 0
    airOk.length_eq.symm hstage2 (by simpa [ledgerLogUpSum_zero] using hclose)
  simp only [add_zero] at hsum0
  have hbalP : Finsupp.mapDomain trimZeros
      ((List.zipWith circuitLedger
          (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup false
            extDegree romLayout isZk numQueries policy) traces).sum +
        Finsupp.single (encode callableId root) 1 + 0) = 0 := by
    rw [add_zero]
    exact trimmed_ledger_zero_of_logup_sum embed β γ _ hden hsep hnonroot hsum0
  have hsatP : LoweredSystemSatisfiedWithPolicy callableId plan fixedMaps romWidths logBlowup false
      extDegree romLayout isZk numQueries policy root 0 traces :=
    ⟨airOk, fixedValid, enablesOk, fun _ h => absurd rfl h, hbalP⟩
  have hsat := (loweredSystemSatisfiedWithPolicy_iff callableId plan fixedMaps romWidths logBlowup
    false extDegree romLayout isZk numQueries policy root 0 traces).mp hsatP
  have hbud : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < modulus := by
    rwa [← lowerFullSystemWithPolicy_budget_eq callableId plan fixedMaps romWidths logBlowup false
      extDegree romLayout isZk numQueries policy traces]
  obtain ⟨certified, bits, activated⟩ := Physical.Prepared.checkDepthPlan_sound certOK
  obtain ⟨_, _, hRomAir, _, _⟩ := hsat.split
  set rom := extractWidthROM romWidths romLayout
    (romTracesOf callableId plan fixedMaps logBlowup traces)
  have hromValid : rom.Valid :=
    extractWidthROM_valid_unsegmented goldilocks_smallCast_modulus romWidths hndRom romLayout
      logBlowup extDegree _ hRomAir hromCap
  have hctx : (Depth.system cfg physical.system).checkContext (Erasure.rawROM rom) root = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := System.checkContext_iff.mp hctxEmpty
    exact System.checkContext_iff.mpr ⟨hformed, hpub, Erasure.rawROM_valid hromValid, hwf⟩
  obtain ⟨wrows, hlen, hchecked⟩ :=
    lowerFullSystem_satisfied_implies_checkMemo callableId idOk plan activated names fixedMaps
      romWidths logBlowup false extDegree romLayout root 0 traces hsat
      goldilocks_smallCast_modulus goldilocks_sixteen_lt_modulus hbud hromWidths hmemWidth
      hshaped hctx
  exact ⟨hromValid,
    prepared.depth_grouped_activated_heap_sound_goldilocks compiled physical certified bits plan
      activated selected hromValid signed rooted outside (hlen.trans hrowsBound) hchecked
      arguments decoded⟩

/-- **Policy- & ZK-Aware Stage-2 Segmented Call-Depth-Bounded Soundness (Goldilocks):**
Covers `v6-zk` (`isZk = true`) AND `LookupGroupPolicy.friAware` in segmented mode
(`segmented = true`, `memsegPreambleLedger`), concluding `Generic.OpenSource.EvalFnBounded`. -/
theorem lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {program : Aiur.Modules.Program GF}
    (prepared : Aiur.Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
    {external : String}
    {entry : Aiur.Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {args : List (SourceValue GF)} {result : Value GF}
    {wires : List (WireValue GF)} {output : WireValue GF}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Circuit.Message GF}
    (rooted : Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP modulus (ivlsOf w))
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout isZk numQueries policy)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (i : Nat)
      (hi : i < (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout isZk numQueries policy).length),
      CircuitStage2Satisfied embed β γ
        (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup true
          extDegree romLayout isZk numQueries policy)[i]
        (traces[i]'(airOk.length_eq.symm ▸ hi))
        (acc i) (accInitial i) (accFinal i))
    (hclose :
      ((List.range (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout isZk numQueries policy).length).map fun i => accFinal i - accInitial i).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ +
        ledgerLogUpSum embed β γ (memsegPreambleLedger romWidths ivlsOf) = 0)
    (hden :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout isZk numQueries policy) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout isZk numQueries policy) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout isZk numQueries policy) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout isZk numQueries policy)
      traces < modulus)
    (hromCnt : List.Forall₂ (fun w tr => (extractRomEntries w romLayout tr).length + 1 < modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < modulus)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < modulus)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root modulus = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap,
      Generic.OpenSource.EvalFnBounded prepared.environment.source.world
        ((totalRows (fnTracesOf callableId plan traces) *
            compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        entry.resolved.name args [] value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  have hsum0 := batch_stage2_logup_eq_trimmed_sum embed β γ
    (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup true
      extDegree romLayout isZk numQueries policy)
    traces acc accInitial accFinal (encode callableId root) (memsegPreambleLedger romWidths ivlsOf)
    airOk.length_eq.symm hstage2 hclose
  have hbalP : Finsupp.mapDomain trimZeros
      ((List.zipWith circuitLedger
          (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup true
            extDegree romLayout isZk numQueries policy) traces).sum +
        Finsupp.single (encode callableId root) 1 +
        memsegPreambleLedger romWidths ivlsOf) = 0 :=
    trimmed_ledger_zero_of_logup_sum embed β γ _ hden hsep hnonroot hsum0
  have hsatP : LoweredSystemSatisfiedWithPolicy callableId plan fixedMaps romWidths logBlowup true
      extDegree romLayout isZk numQueries policy root (memsegPreambleLedger romWidths ivlsOf) traces :=
    ⟨airOk, fixedValid, enablesOk, memsegPreambleLedger_head romWidths ivlsOf, hbalP⟩
  have hsat := (loweredSystemSatisfiedWithPolicy_iff callableId plan fixedMaps romWidths logBlowup
    true extDegree romLayout isZk numQueries policy root (memsegPreambleLedger romWidths ivlsOf)
    traces).mp hsatP
  have hbud : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces < modulus := by
    rwa [← lowerFullSystemWithPolicy_budget_eq callableId plan fixedMaps romWidths logBlowup true
      extDegree romLayout isZk numQueries policy traces]
  obtain ⟨⟨certified, bits, activated⟩, hromValid, wrows, hlen, hbound, hchecked⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_segmented_goldilocks compiled.circuit physical plan
      certOK callableId idOk names fixedMaps romWidths hndRom logBlowup extDegree romLayout root
      ivlsOf hdisj traces hsat hrowsBound hbud hromCnt hromWidths hmemWidth hshaped hctxEmpty
  obtain ⟨value, heap, ⟨entry', hfind', heval⟩, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_bounded_goldilocks compiled physical certified bits
      plan activated selected hromValid signed rooted outside hbound hchecked arguments decoded
  have hentryEq : entry' = entry := Option.some.inj (hfind'.symm.trans selected)
  subst hentryEq
  have hdepthLe :
      ((wrows.length * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth) ≤
      ((totalRows (fnTracesOf callableId plan traces) *
          compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth) :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlen)) _
  exact ⟨hromValid, value, heap, heval.mono hdepthLe, hrep⟩

end GoldilocksS705

/-! ### Multi-Shard `MEMSEG` Closure (`ShardWitness`, `ShardBatch`) -/

section MultiShard

open Aiur.Library.U32.Goldilocks (modulus)

local notation "GF" => Library.U32.Goldilocks.F

/-- Per-shard AIR traces and Stage-2 rational LogUp accumulators for a segmented Multi-STARK batch. -/
structure ShardWitness (F K : Type) where
  traces : List (CircuitTrace F)
  acc : Nat → Nat → Nat → K
  accInitial : Nat → K
  accFinal : Nat → K

/-- Total Stage-2 rational LogUp accumulator delta across all circuits of one shard. -/
def ShardWitness.logUpSum {F K : Type} [AddCommMonoid K] [Sub K] (numCircuits : Nat)
    (s : ShardWitness F K) : K :=
  ((List.range numCircuits).map fun i => s.accFinal i - s.accInitial i).sum

/-- Total circuit LogUp ledger of one shard. -/
noncomputable def ShardWitness.ledger {F K : Type} [Field F]
    (circuits : List (CompiledCircuit F)) (s : ShardWitness F K) : Ledger F :=
  (List.zipWith circuitLedger circuits s.traces).sum

/-- Merged `WidthROM F` obtained by concatenating per-shard extracted ROM entries across all shards. -/
def mergeShardWidthROM {F K : Type} [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (romLayout : RomLayout)
    (shards : List (ShardWitness F K)) : WidthROM F :=
  ⟨shards.flatMap fun s =>
    (extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup s.traces)).entries⟩

/-- Per-width ROM entries concatenated across all shards at ROM-width index `i`. -/
def mergeShardWidthEntries {F K : Type} [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (romLayout : RomLayout)
    (shards : List (ShardWitness F K)) (i : Nat) (hi : i < romWidths.length) :
    List (F × List F) :=
  shards.flatMap fun s =>
    let romTrs := romTracesOf callableId plan fixedMaps logBlowup s.traces
    match romTrs[i]? with
    | some tr => extractRomEntries romWidths[i] romLayout tr
    | none => []

/-- Total physical function rows summed across all shards. -/
def totalShardsRows {F K : Type} [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (shards : List (ShardWitness F K)) : Nat :=
  (shards.map fun s => totalRows (fnTracesOf callableId plan s.traces)).sum

/-- Total lookup budget across all shards (`1 + ∑_s ∑_i H_{s,i} * L_i`). -/
def multiShardLookupBudget {F K : Type}
    (circuits : List (CompiledCircuit F)) (shards : List (ShardWitness F K)) : Nat :=
  1 + (shards.map fun s =>
    (List.zipWith (fun c tr => tr.height * c.lookups.length) circuits s.traces).sum).sum

/-- **Multi-Shard Segmented Proof Bundle (`ShardBatch`):**
Each shard satisfies AIR constraints, `FixedTablesValid`, and `CircuitStage2Satisfied` on the
shared segmented compiled circuits, while the cross-shard Stage-2 rational sums close against
the public root claim and global sorted disjoint `MEMSEG` preamble intervals (allowing arbitrary
cross-shard `MEMSEG` boundary handoffs to cancel automatically across shards). -/
structure ShardBatch {F K : Type} [Field F] [DecidableEq F] [Field K]
    {source : Circuit.System F} {id : String → Except String Nat}
    (embed : F →+* K) (β γ : K)
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (root : Circuit.Message F) (ivlsOf : Nat → List (Nat × Nat))
    (shards : List (ShardWitness F K)) : Prop where
  airOk : ∀ s ∈ shards,
    List.Forall₂ CircuitAirSatisfied
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      s.traces
  fixedValid : ∀ s ∈ shards,
    FixedTablesValid source callableId
      (lowerFixedTables (F := F) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup s.traces)
  enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true
  stage2Ok : ∀ s ∈ shards,
    ∀ (i : Nat)
      (hi : i < (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout).length),
      ∀ (hsi : i < s.traces.length),
        CircuitStage2Satisfied embed β γ
          (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
            extDegree romLayout)[i]
          s.traces[i] (s.acc i) (s.accInitial i) (s.accFinal i)
  hclose :
    (shards.map (ShardWitness.logUpSum
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
          extDegree romLayout).length)).sum +
      (fingerprint β γ ((encode callableId root).map embed))⁻¹ +
      ledgerLogUpSum embed β γ (memsegPreambleLedger romWidths ivlsOf) = 0

/-- Per-shard AIR slice split helper (does not require per-shard LogUp balance). -/
private theorem shard_air_split {F : Type} [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    {callableId : String → Nat} {plan : Grouping.Plan source id}
    {fixedMaps : List FixedMapMeta} {romWidths : List Nat}
    {logBlowup : Nat} {segmented : Bool} {extDegree : Nat} {romLayout : RomLayout}
    {traces : List (CircuitTrace F)}
    (hair : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented extDegree romLayout)
      traces) :
    let fnCs := (lowerPlanFunctionsOrdered callableId plan).map (compileRetune logBlowup extDegree)
    let tblCs := (lowerFixedTables (F := F) fixedMaps logBlowup).map (compileRetune logBlowup extDegree)
    let romCs := (lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout).map
      (compileRetune logBlowup extDegree)
    let fnTrs := fnTracesOf callableId plan traces
    let tblTrs := tblTracesOf callableId plan fixedMaps logBlowup traces
    let romTrs := romTracesOf callableId plan fixedMaps logBlowup traces
    List.Forall₂ CircuitAirSatisfied fnCs fnTrs ∧
    List.Forall₂ CircuitAirSatisfied tblCs tblTrs ∧
    List.Forall₂ CircuitAirSatisfied romCs romTrs ∧
    (List.zipWith circuitLedger
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented extDegree romLayout)
        traces).sum =
      (List.zipWith circuitLedger fnCs fnTrs).sum +
      (List.zipWith circuitLedger tblCs tblTrs).sum +
      (List.zipWith circuitLedger romCs romTrs).sum ∧
    (List.zipWith (fun c tr => tr.height * c.lookups.length) fnCs fnTrs).sum ≤
      (List.zipWith (fun c tr => tr.height * c.lookups.length)
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented extDegree romLayout)
        traces).sum := by
  dsimp only
  set fnIn := lowerPlanFunctionsOrdered callableId plan
  set tblIn := lowerFixedTables (F := F) fixedMaps logBlowup
  set romIn := lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout
  set cr := compileRetune (F := F) logBlowup extDegree
  have hfull :
      lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented extDegree romLayout =
      (fnIn.map cr ++ tblIn.map cr) ++ romIn.map cr := by
    rw [lowerFullSystem_eq_map callableId plan fixedMaps romWidths logBlowup segmented extDegree romLayout,
      List.map_append, List.map_append]
  rw [hfull] at hair
  obtain ⟨hFT, hRom⟩ := forall₂_append_left_split hair
  obtain ⟨hFn, hTbl⟩ := forall₂_append_left_split hFT
  have hlenFn : (fnIn.map cr).length = fnIn.length := List.length_map _
  have hlenTbl : (tblIn.map cr).length = tblIn.length := List.length_map _
  have hlenFT : (fnIn.map cr ++ tblIn.map cr).length = fnIn.length + tblIn.length := by
    simp [hlenFn, hlenTbl]
  have hfnEq : (traces.take (fnIn.map cr ++ tblIn.map cr).length).take (fnIn.map cr).length =
      fnTracesOf callableId plan traces := by
    unfold fnTracesOf
    rw [List.take_take, hlenFT, hlenFn, Nat.min_eq_left (Nat.le_add_right _ _)]
  have htblEq : (traces.take (fnIn.map cr ++ tblIn.map cr).length).drop (fnIn.map cr).length =
      tblTracesOf callableId plan fixedMaps logBlowup traces := by
    unfold tblTracesOf
    rw [List.drop_take, hlenFT, hlenFn, Nat.add_sub_cancel_left]
  have hromEq : traces.drop (fnIn.map cr ++ tblIn.map cr).length =
      romTracesOf callableId plan fixedMaps logBlowup traces := by
    unfold romTracesOf
    rw [hlenFT]
  rw [hfnEq] at hFn
  rw [htblEq] at hTbl
  rw [hromEq] at hRom
  have hlenAll : traces.length = ((fnIn.map cr ++ tblIn.map cr) ++ romIn.map cr).length :=
    hair.length_eq.symm
  have hlenFT' : (traces.take (fnIn.map cr ++ tblIn.map cr).length).length =
      (fnIn.map cr ++ tblIn.map cr).length := by
    rw [List.length_take]
    rw [List.length_append] at hlenAll
    omega
  refine ⟨hFn, hTbl, hRom, ?_, ?_⟩
  · rw [hfull, zipWith_append_left_split circuitLedger hlenAll,
      zipWith_append_left_split circuitLedger hlenFT', hfnEq, htblEq, hromEq,
      List.sum_append, List.sum_append]
  · rw [hfull, zipWith_append_left_split _ hlenAll, zipWith_append_left_split _ hlenFT',
      hfnEq, htblEq, hromEq, List.sum_append, List.sum_append]
    omega

/-- Cross-shard Stage-2 rational sum telescopes to `ledgerLogUpSum` of the summed trimmed ledger. -/
theorem multiShard_stage2_logup_eq_trimmed_sum {F K : Type} [Field F] [DecidableEq F] [Field K]
    (embed : F →+* K) (β γ : K)
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (root : Circuit.Message F) (ivlsOf : Nat → List (Nat × Nat))
    (shards : List (ShardWitness F K))
    (hbatch : ShardBatch embed β γ callableId plan fixedMaps romWidths logBlowup extDegree
      romLayout root ivlsOf shards) :
    let circuits := lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
      extDegree romLayout
    ledgerLogUpSum embed β γ
      (Finsupp.mapDomain trimZeros
        ((shards.map (ShardWitness.ledger circuits)).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)) = 0 := by
  dsimp only
  set circuits := lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
    extDegree romLayout
  rw [ledgerLogUpSum_mapDomain_trimZeros, ledgerLogUpSum_add, ledgerLogUpSum_add,
    ledgerLogUpSum_single, map_one, one_mul, ledgerLogUpSum_list_sum, List.map_map]
  have hcongr : (shards.map (ledgerLogUpSum embed β γ ∘ ShardWitness.ledger circuits)) =
      shards.map (ShardWitness.logUpSum circuits.length) := by
    apply List.map_congr_left
    intro s hs
    simp only [Function.comp_apply, ShardWitness.ledger, ShardWitness.logUpSum,
      ledgerLogUpSum_list_sum]
    have hlen : s.traces.length = circuits.length := (hbatch.airOk s hs).length_eq.symm
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      have hi : i < circuits.length := by simpa using hi2
      simp only [List.getElem_map, List.getElem_zipWith, List.getElem_range]
      exact (circuitStage2_delta_eq_ledger embed β γ circuits[i] (s.traces[i]'(hlen ▸ hi))
        (s.acc i) (s.accInitial i) (s.accFinal i) (hbatch.stage2Ok s hs i hi (hlen ▸ hi))).symm
  rw [hcongr]
  exact hbatch.hclose

/-- **Multi-Shard `MEMSEG` Closure → Merged `WidthROM.Valid` + `Plan.checkMemo` + `EvalFnBounded` (Goldilocks):**
Given a `ShardBatch` of segmented Goldilocks shards with non-degenerate challenges `(β, γ)`,
global sorted disjoint `MEMSEG` intervals `ivlsOf`, total physical rows `≤ maxBatchRows`,
and per-width merged ROM entry count `+ 1 < modulus`:
1. The cross-shard merged `WidthROM GF` is `Valid` (via multi-shard `MEMSEG` cancellation);
2. Concatenating extracted active `WeightedRow`s across all shards yields a single accepted
   `plan.checkMemo (Erasure.rawROM mergedRom) root allRows = .ok ()` with
   `allRows.length ≤ totalShardsRows callableId plan shards ≤ maxBatchRows`;
3. Composing with `depth_grouped_activated_heap_sound_bounded_goldilocks` yields
   `Generic.OpenSource.EvalFnBounded` + `Represents`! -/
theorem multiShard_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {program : Aiur.Modules.Program GF}
    (prepared : Aiur.Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
    {external : String}
    {entry : Aiur.Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {args : List (SourceValue GF)} {result : Value GF}
    {wires : List (WireValue GF)} {output : WireValue GF}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Circuit.Message GF}
    (rooted : Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP modulus (ivlsOf w))
    (shards : List (ShardWitness GF K))
    (hbatch : ShardBatch embed β γ callableId plan fixedMaps romWidths logBlowup extDegree
      romLayout root ivlsOf shards)
    (hden :
      let circuits := lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout
      let L := Finsupp.mapDomain trimZeros
        ((shards.map (ShardWitness.ledger circuits)).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let circuits := lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout
      let L := Finsupp.mapDomain trimZeros
        ((shards.map (ShardWitness.ledger circuits)).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let circuits := lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout
      let L := Finsupp.mapDomain trimZeros
        ((shards.map (ShardWitness.ledger circuits)).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalShardsRows callableId plan shards ≤ maxBatchRows)
    (hbudget : multiShardLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      shards < modulus)
    (hromCnt : ∀ (i : Nat) (hi : i < romWidths.length),
      (mergeShardWidthEntries callableId plan fixedMaps romWidths logBlowup romLayout shards i hi).length + 1 < modulus)
    (hromWidths : ∀ w ∈ romWidths, w < modulus)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < modulus)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root modulus = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let mergedRom := mergeShardWidthROM callableId plan fixedMaps romWidths logBlowup romLayout shards
    mergedRom.Valid ∧
    (∃ allRows : List (WeightedRow GF),
      allRows.length ≤ totalShardsRows callableId plan shards ∧
      allRows.length ≤ maxBatchRows ∧
      plan.checkMemo (Erasure.rawROM mergedRom) root allRows = .ok ()) ∧
    ∃ value heap,
      Generic.OpenSource.EvalFnBounded prepared.environment.source.world
        ((totalShardsRows callableId plan shards *
            compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        entry.resolved.name args [] value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system mergedRom).decode
        compiled.specialized.program.enums) heap value result := by
  dsimp only
  set circuits := lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
    extDegree romLayout
  set fnCs := (lowerPlanFunctionsOrdered callableId plan).map (compileRetune logBlowup extDegree)
  set tblCs := (lowerFixedTables (F := GF) fixedMaps logBlowup).map (compileRetune logBlowup extDegree)
  set romCs := (lowerRomCircuitsWithLayout (F := GF) romWidths true romLayout).map
    (compileRetune logBlowup extDegree)
  set mergedRom := mergeShardWidthROM callableId plan fixedMaps romWidths logBlowup romLayout shards
  have hsum0 := multiShard_stage2_logup_eq_trimmed_sum embed β γ callableId plan fixedMaps
    romWidths logBlowup extDegree romLayout root ivlsOf shards hbatch
  have hbalTotal : Finsupp.mapDomain trimZeros
      ((shards.map (ShardWitness.ledger circuits)).sum +
        Finsupp.single (encode callableId root) 1 +
        memsegPreambleLedger romWidths ivlsOf) = 0 :=
    trimmed_ledger_zero_of_logup_sum embed β γ _ hden hsep hnonroot hsum0
  -- Aggregate per-shard fnRows, tblLed, and romLed across all shards
  have hextractAll : ∀ (ss : List (ShardWitness GF K)),
      (∀ s ∈ ss, List.Forall₂ CircuitAirSatisfied circuits s.traces) →
      (∀ s ∈ ss, FixedTablesValid (Depth.system cfg physical.system) callableId
        (lowerFixedTables (F := GF) fixedMaps logBlowup)
        (tblTracesOf callableId plan fixedMaps logBlowup s.traces)) →
      ∃ (allFnRows : List (FnRow GF plan)) (allTblLed allRomLed : Ledger GF),
        allFnRows.length = totalShardsRows callableId plan ss ∧
        (∀ r ∈ allFnRows, r.Holds callableId) ∧
        (ss.map (ShardWitness.ledger circuits)).sum =
          (allFnRows.map (FnRow.ledger callableId)).sum + allTblLed + allRomLed ∧
        (allFnRows.map FnRow.pushCount).sum ≤
          (ss.map fun s => (List.zipWith (fun c tr => tr.height * c.lookups.length) circuits s.traces).sum).sum ∧
        (∀ t, allTblLed t ≠ 0 →
          t ∈ (Depth.system cfg physical.system).mapClaims.map (encode callableId)) ∧
        (∀ t, allRomLed t ≠ 0 →
          (∃ e ∈ (Erasure.rawROM (mergeShardWidthROM callableId plan fixedMaps romWidths logBlowup romLayout ss)).entries,
            t = encodeRom e) ∨
          t.head? = some (memsegTag : GF)) ∧
        (∀ (i : Nat) (hi : i < romWidths.length) (x : GF),
          Finsupp.mapDomain trimZeros allRomLed (trimZeros [(memsegTag : GF), (romWidths[i] : GF), x]) =
          (((mergeShardWidthEntries callableId plan fixedMaps romWidths logBlowup romLayout ss i hi).filter
              fun e => decide (e.1 = x)).length : GF) -
          (((mergeShardWidthEntries callableId plan fixedMaps romWidths logBlowup romLayout ss i hi).filter
              fun e => decide (e.1 = x - 1)).length : GF)) := by
    intro ss
    induction ss with
    | nil =>
        intro _ _
        refine ⟨[], 0, 0, rfl, (fun _ h => by cases h), by simp, Nat.zero_le _,
          (fun _ h => by simp at h), (fun _ h => by simp at h), fun i hi x => ?_⟩
        simp [mergeShardWidthEntries]
    | cons s rest ih =>
        intro hairS hfixS
        obtain ⟨fnRest, tblRest, romRest, hlenR, hholdsR, hledR, hpushR, htblR, hromR, hmemsegR⟩ :=
          ih (fun s' hs' => hairS s' (List.mem_cons_of_mem _ hs'))
            (fun s' hs' => hfixS s' (List.mem_cons_of_mem _ hs'))
        obtain ⟨hFnAir, hTblAir, hRomAir, hledS, hbudS⟩ :=
          shard_air_split (hairS s List.mem_cons_self)
        obtain ⟨fnS, hlenS, hholdsS, hfnLedS, hpushS⟩ :=
          FnRow.extract_fnRows callableId plan logBlowup extDegree
            (lowerPlanFunctionsOrdered callableId plan)
            (fnTracesOf callableId plan s.traces) (fun _ h => h) hFnAir
        set tblS := (List.zipWith circuitLedger tblCs
          (tblTracesOf callableId plan fixedMaps logBlowup s.traces)).sum
        set romS := (List.zipWith circuitLedger romCs
          (romTracesOf callableId plan fixedMaps logBlowup s.traces)).sum
        have htblSuppS : ∀ t, tblS t ≠ 0 →
            t ∈ (Depth.system cfg physical.system).mapClaims.map (encode callableId) :=
          fixedTables_ledger_support callableId fixedMaps logBlowup extDegree _ hTblAir
            (hfixS s List.mem_cons_self)
        have hromSuppS : ∀ t, romS t ≠ 0 →
            (∃ e ∈ (Erasure.rawROM (extractWidthROM romWidths romLayout
              (romTracesOf callableId plan fixedMaps logBlowup s.traces))).entries,
              t = encodeRom e) ∨ t.head? = some (memsegTag : GF) := by
          have hstep : ∀ (ws : List Nat) (trs : List (CircuitTrace GF)),
              List.Forall₂ CircuitAirSatisfied
                ((lowerRomCircuitsWithLayout (F := GF) ws true romLayout).map
                  (compileRetune logBlowup extDegree)) trs →
              ∀ t, (List.zipWith circuitLedger
                ((lowerRomCircuitsWithLayout (F := GF) ws true romLayout).map
                  (compileRetune logBlowup extDegree)) trs).sum t ≠ 0 →
              (∃ e ∈ (Erasure.rawROM (extractWidthROM ws romLayout trs)).entries, t = encodeRom e) ∨
              t.head? = some (memsegTag : GF) := by
            intro ws trs hR
            induction ws generalizing trs with
            | nil =>
                cases trs with
                | nil => intro t ht; simp [lowerRomCircuitsWithLayout_eq] at ht
                | cons _ _ => rw [lowerRomCircuitsWithLayout_eq] at hR; cases hR
            | cons w ws' ihW =>
                cases trs with
                | nil => rw [lowerRomCircuitsWithLayout_eq] at hR; cases hR
                | cons tr trs' =>
                    rw [lowerRomCircuitsWithLayout_eq] at hR ⊢
                    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons,
                      Finsupp.add_apply] at hR ⊢
                    obtain ⟨hRH, hRT⟩ := List.forall₂_cons.mp hR
                    intro t ht
                    by_cases hh : circuitLedger (compileRetune logBlowup extDegree
                        (lowerKLaneRomCircuit w (romLayoutLanes romLayout w) true)) tr t = 0
                    · rw [hh, zero_add] at ht
                      rcases ihW trs' (by rw [lowerRomCircuitsWithLayout_eq]; exact hRT) t
                          (by rw [lowerRomCircuitsWithLayout_eq]; exact ht) with ⟨e, he, rfl⟩ | hmem
                      · left
                        refine ⟨e, ?_, rfl⟩
                        simp only [Erasure.rawROM, extractWidthROM, List.zipWith_cons_cons,
                          List.flatten_cons, List.map_append, List.mem_append] at he ⊢
                        exact Or.inr he
                      · exact Or.inr hmem
                    · rcases klaneRom_circuitLedger_support w (romLayoutLanes romLayout w) true
                          logBlowup extDegree tr hRH t hh with ⟨e, he, rfl⟩ | ⟨_, hhead, _, _⟩
                      · left
                        refine ⟨(e.1, Erasure.pack e.2), ?_, rfl⟩
                        simp only [Erasure.rawROM, extractWidthROM, List.zipWith_cons_cons,
                          List.flatten_cons, List.map_append, List.mem_append, List.mem_map]
                        exact Or.inl ⟨e, he, rfl⟩
                      · exact Or.inr hhead
          exact hstep romWidths (romTracesOf callableId plan fixedMaps logBlowup s.traces) hRomAir
        have hlenRomS : (romTracesOf callableId plan fixedMaps logBlowup s.traces).length = romWidths.length := by
          have := hRomAir.length_eq
          rw [lowerRomCircuitsWithLayout_eq] at this
          simp at this
          exact this.symm
        have hmemsegS : ∀ (i : Nat) (hi : i < romWidths.length) (x : GF),
            Finsupp.mapDomain trimZeros romS (trimZeros [(memsegTag : GF), (romWidths[i] : GF), x]) =
            (((extractRomEntries romWidths[i] romLayout
                ((romTracesOf callableId plan fixedMaps logBlowup s.traces)[i]'(hlenRomS ▸ hi))).filter
                fun e => decide (e.1 = x)).length : GF) -
            (((extractRomEntries romWidths[i] romLayout
                ((romTracesOf callableId plan fixedMaps logBlowup s.traces)[i]'(hlenRomS ▸ hi))).filter
                fun e => decide (e.1 = x - 1)).length : GF) := by
          intro i hi x
          set romTrsS := romTracesOf callableId plan fixedMaps logBlowup s.traces
          set k := trimZeros [(memsegTag : GF), (romWidths[i] : GF), x]
          have hmapSum : ∀ (ls : List (Ledger GF)),
              Finsupp.mapDomain trimZeros ls.sum = (ls.map (Finsupp.mapDomain trimZeros)).sum := by
            intro ls
            induction ls with
            | nil => simp
            | cons a as ihL => simp [Finsupp.mapDomain_add, ihL]
          unfold romS
          rw [hmapSum]
          simp only [Tiling.System.ledger_list_sum, List.map_map, Function.comp_def]
          have hsumIdx :
              ((List.zipWith circuitLedger romCs romTrsS).map
                (fun L => Finsupp.mapDomain trimZeros L k)).sum =
              ((List.range romWidths.length).map fun j =>
                if hj : j < romWidths.length then
                  Finsupp.mapDomain trimZeros
                    (circuitLedger (compileRetune logBlowup extDegree
                      (lowerKLaneRomCircuit romWidths[j] (romLayoutLanes romLayout romWidths[j]) true))
                      (romTrsS[j]'(hlenRomS ▸ hj))) k
                else 0).sum := by
            refine congrArg List.sum ?_
            apply List.ext_getElem
            · simp [romCs, lowerRomCircuitsWithLayout_eq, hlenRomS]
            · intro j hj1 hj2
              have hj : j < romWidths.length := by simpa using hj2
              simp only [List.getElem_map, List.getElem_zipWith, List.getElem_range, hj, ↓reduceDIte]
              refine congrArg (fun L => Finsupp.mapDomain trimZeros L k) ?_
              refine congrArg (fun c => circuitLedger c (romTrsS[j]'(hlenRomS ▸ hj))) ?_
              simp [romCs, lowerRomCircuitsWithLayout_eq]
          rw [hsumIdx]
          have hpick : ∀ (xs : List Nat) (f : Nat → GF), xs.Nodup → i ∈ xs →
              (∀ j ∈ xs, j ≠ i → f j = 0) → (xs.map f).sum = f i := by
            intro xs f hndX hiX hzeroX
            induction xs with
            | nil => cases hiX
            | cons a as ihP =>
                obtain ⟨haNot, hndAs⟩ := List.nodup_cons.mp hndX
                simp only [List.map_cons, List.sum_cons]
                rcases List.mem_cons.mp hiX with rfl | hmemAs
                · have hrest0 : (as.map f).sum = 0 :=
                    List.sum_eq_zero fun v hv => by
                      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
                      exact hzeroX b (List.mem_cons_of_mem _ hb) (fun h => haNot (h ▸ hb))
                  rw [hrest0, add_zero]
                · rw [hzeroX a List.mem_cons_self (fun h => haNot (h ▸ hmemAs)), zero_add]
                  exact ihP hndAs hmemAs (fun b hb => hzeroX b (List.mem_cons_of_mem _ hb))
          rw [hpick (List.range romWidths.length) _ List.nodup_range (List.mem_range.mpr hi) (by
            intro j hj hne
            have hjLt : j < romWidths.length := List.mem_range.mp hj
            simp only [hjLt, ↓reduceDIte]
            have hwNe : romWidths[j] ≠ romWidths[i] := fun heq =>
              hne (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hndRom)
                (a₁ := ⟨j, hjLt⟩) (a₂ := ⟨i, hi⟩) heq))
            have hsatJ : CircuitAirSatisfied
                (compileRetune logBlowup extDegree
                  (lowerKLaneRomCircuit romWidths[j] (romLayoutLanes romLayout romWidths[j]) true))
                (romTrsS[j]'(hlenRomS ▸ hjLt)) := by
              have := (List.forall₂_iff_get.mp hRomAir).2 j
                (by simp [lowerRomCircuitsWithLayout_eq, hjLt]) (by simp [hlenRomS, hjLt])
              simpa [romCs, lowerRomCircuitsWithLayout_eq] using this
            exact klaneRom_memseg_trim_other_width goldilocks_smallCast_modulus
              goldilocks_sixteen_lt_modulus (hromWidths _ (List.getElem_mem hi))
              (hromWidths _ (List.getElem_mem hjLt)) hwNe logBlowup extDegree
              (romTrsS[j]'(hlenRomS ▸ hjLt)) hsatJ x)]
          simp only [hi, ↓reduceDIte]
          have hsatI : CircuitAirSatisfied
              (compileRetune logBlowup extDegree
                (lowerKLaneRomCircuit romWidths[i] (romLayoutLanes romLayout romWidths[i]) true))
              (romTrsS[i]'(hlenRomS ▸ hi)) := by
            have := (List.forall₂_iff_get.mp hRomAir).2 i
              (by simp [lowerRomCircuitsWithLayout_eq, hi]) (by simp [hlenRomS, hi])
            simpa [romCs, lowerRomCircuitsWithLayout_eq] using this
          exact klaneRom_memseg_trim_apply goldilocks_smallCast_modulus goldilocks_sixteen_lt_modulus
            romWidths[i] (romLayoutLanes romLayout romWidths[i]) logBlowup extDegree
            (romTrsS[i]'(hlenRomS ▸ hi)) hsatI x
        refine ⟨fnS ++ fnRest, tblS + tblRest, romS + romRest, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [totalShardsRows, hlenS, hlenR]
        · intro r hr
          rcases List.mem_append.mp hr with hr | hr
          · exact hholdsS r hr
          · exact hholdsR r hr
        · simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
          rw [hledR]
          change (List.zipWith circuitLedger circuits s.traces).sum + _ = _
          rw [hledS, ← hfnLedS]
          abel
        · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hpushS.trans hbudS) hpushR
        · intro t ht
          simp only [Finsupp.add_apply] at ht
          by_cases h1 : tblS t = 0
          · rw [h1, zero_add] at ht; exact htblR t ht
          · exact htblSuppS t h1
        · intro t ht
          simp only [Finsupp.add_apply] at ht
          by_cases h1 : romS t = 0
          · rw [h1, zero_add] at ht
            rcases hromR t ht with ⟨e, he, rfl⟩ | hm
            · left
              refine ⟨e, ?_, rfl⟩
              simp only [Erasure.rawROM, mergeShardWidthROM, List.flatMap_cons, List.map_append,
                List.mem_append] at he ⊢
              exact Or.inr he
            · exact Or.inr hm
          · rcases hromSuppS t h1 with ⟨e, he, rfl⟩ | hm
            · left
              refine ⟨e, ?_, rfl⟩
              simp only [Erasure.rawROM, mergeShardWidthROM, List.flatMap_cons, List.map_append,
                List.mem_append] at he ⊢
              exact Or.inl he
            · exact Or.inr hm
        · intro i hi x
          rw [Finsupp.mapDomain_add, Finsupp.add_apply, hmemsegS i hi x, hmemsegR i hi x]
          have hgetS : (romTracesOf callableId plan fixedMaps logBlowup s.traces)[i]? =
              some ((romTracesOf callableId plan fixedMaps logBlowup s.traces)[i]'(hlenRomS ▸ hi)) :=
            List.getElem?_eq_getElem (hlenRomS ▸ hi)
          simp only [mergeShardWidthEntries, List.flatMap_cons, hgetS, List.filter_append,
            List.length_append, Nat.cast_add]
          ring
  obtain ⟨allFnRows, allTblLed, allRomLed, hallLen, hallHolds, hallLed, hallPush, hallTblSupp,
    hallRomSupp, hallMemseg⟩ := hextractAll shards hbatch.airOk hbatch.fixedValid
  have hbalSplit : Finsupp.mapDomain trimZeros
      ((allFnRows.map (FnRow.ledger callableId)).sum + allTblLed + allRomLed +
        Finsupp.single (encode callableId root) 1 + memsegPreambleLedger romWidths ivlsOf) = 0 := by
    rwa [hallLed] at hbalTotal
  -- Prove mergedRom.Valid via multi-shard `MEMSEG` uniqueness (`memseg_balance_implies_unique_zmod`)!
  have hmemNe0 : (memsegTag : GF) ≠ 0 := by
    intro h; have := goldilocks_smallCast_modulus memsegTag goldilocks_sixteen_lt_modulus h
    simp [memsegTag] at this
  have hcallNeMem : (Aiur.Tiling.Bridge.CALL : GF) ≠ (memsegTag : GF) := by
    intro h
    have := goldilocks_smallCast_modulus.inj (a := Aiur.Tiling.Bridge.CALL) (b := memsegTag)
      (by simp [Aiur.Tiling.Bridge.CALL, modulus])
      goldilocks_sixteen_lt_modulus h
    simp [Aiur.Tiling.Bridge.CALL, memsegTag] at this
  have hsingleCount : ∀ (i : Nat) (hi : i < romWidths.length) (x : GF),
      ((mergeShardWidthEntries callableId plan fixedMaps romWidths logBlowup romLayout shards i hi).filter
        fun e => decide (e.1 = x)).length ≤ 1 := by
    intro i hi
    set w := romWidths[i]
    set es := mergeShardWidthEntries callableId plan fixedMaps romWidths logBlowup romLayout shards i hi
    have hbalW : ∀ x : GF,
        (((es.filter fun e => decide (e.1 = x)).length : GF) -
         ((es.filter fun e => decide (e.1 = x - 1)).length : GF)) +
        memsegBoundaryZ modulus (ivlsOf w) x = 0 := by
      intro x
      set k := trimZeros [(memsegTag : GF), (w : GF), x]
      have hkHead : k.head? = some (memsegTag : GF) := by simp [k, trimZeros, hmemNe0]
      have hbalK := congrArg (fun L : Ledger GF => L k) hbalSplit
      simp only [Finsupp.mapDomain_add, Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at hbalK
      have hfn0 : Finsupp.mapDomain trimZeros (allFnRows.map (FnRow.ledger callableId)).sum k = 0 := by
        rw [Aiur.Tiling.Grouped.mapDomain_list_sum]
        simp only [Tiling.System.ledger_list_sum, List.map_map]
        apply List.sum_eq_zero
        intro v hv
        obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hv
        exact FnRow.trim_ledger_memseg_zero goldilocks_smallCast_modulus goldilocks_sixteen_lt_modulus
          callableId idOk (hallHolds row hrow) hkHead
      have htbl0 : Finsupp.mapDomain trimZeros allTblLed k = 0 := by
        by_contra hne
        obtain ⟨u, hu, eu⟩ := Aiur.Tiling.Grouped.exists_of_mapDomain hne
        obtain ⟨mc, _, rfl⟩ := List.mem_map.mp (hallTblSupp u hu)
        have hh := trimZeros_head (t := [(memsegTag : GF), (w : GF), x]) eu.symm (by simp) hmemNe0
        simp [encode] at hh
        exact hcallNeMem hh
      have hrootNe : trimZeros (encode callableId root) ≠ k := by
        intro heq
        have hh := trimZeros_head (t := [(memsegTag : GF), (w : GF), x]) heq.symm (by simp) hmemNe0
        simp [encode] at hh
        exact hcallNeMem hh
      have hpreEq : Finsupp.mapDomain trimZeros (memsegPreambleLedger romWidths ivlsOf) k =
          memsegBoundaryZ modulus (ivlsOf w) x := by
        unfold memsegPreambleLedger
        rw [Aiur.Tiling.Grouped.mapDomain_list_sum]
        simp only [Tiling.System.ledger_list_sum, List.map_map]
        have hpair3 : ∀ (w' : Nat) (a : GF),
            trimZeros [(memsegTag : GF), (w' : GF), a] = k ↔ (w' : GF) = (w : GF) ∧ a = x := by
          intro w' a
          constructor
          · intro heq
            have h3 := trimZeros_inj_of_length (by simp) heq
            simp only [List.cons.injEq] at h3
            exact ⟨h3.2.1, h3.2.2.1⟩
          · rintro ⟨hw', ha⟩; simp [k, hw', ha]
        have hwidthEval : ∀ w' ∈ romWidths,
            Finsupp.mapDomain trimZeros
              (((ivlsOf w').map fun iv =>
                Finsupp.single [(memsegTag : GF), (w' : GF), (iv.2 : GF)] 1 +
                Finsupp.single [(memsegTag : GF), (w' : GF), (iv.1 : GF)] (-1)).sum) k =
            if w' = w then memsegBoundaryZ modulus (ivlsOf w) x else 0 := by
          intro w' hw'
          rw [Aiur.Tiling.Grouped.mapDomain_list_sum]
          simp only [Tiling.System.ledger_list_sum, List.map_map, Function.comp_def,
            Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply, Finsupp.single_apply,
            eq_comm (a := k), hpair3]
          by_cases heqW : w' = w
          · subst heqW
            simp only [↓reduceIte, true_and]
            unfold memsegBoundaryZ
            congr 1
            apply List.map_congr_left
            intro iv _
            by_cases hP : (iv.2 : GF) = x <;> by_cases hQ : (iv.1 : GF) = x <;>
              simp [hP, hQ, show (x = (iv.2 : GF)) ↔ (iv.2 : GF) = x from eq_comm,
                show (x = (iv.1 : GF)) ↔ (iv.1 : GF) = x from eq_comm] <;> ring
          · have hcastNe : (w' : GF) ≠ (w : GF) := fun h =>
              heqW (goldilocks_smallCast_modulus.inj (hromWidths w' hw') (hromWidths w (List.getElem_mem hi)) h)
            simp only [heqW, ↓reduceIte, hcastNe, hcastNe.symm, false_and]
            apply List.sum_eq_zero
            intro v hv
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
            simp [hcastNe, hcastNe.symm]
        have hpickW : ∀ (ws : List Nat) (f : Nat → GF), ws.Nodup → w ∈ ws →
            (∀ w' ∈ ws, w' ≠ w → f w' = 0) → (ws.map f).sum = f w := by
          intro ws f hndW hwIn hzeroW
          induction ws with
          | nil => cases hwIn
          | cons a as ihP =>
              obtain ⟨haNot, hndAs⟩ := List.nodup_cons.mp hndW
              simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hwIn with rfl | hmemAs
              · have hrest0 : (as.map f).sum = 0 :=
                  List.sum_eq_zero fun v hv => by
                    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
                    exact hzeroW b (List.mem_cons_of_mem _ hb) (fun h => haNot (h ▸ hb))
                rw [hrest0, add_zero]
              · rw [hzeroW a List.mem_cons_self (fun h => haNot (h ▸ hmemAs)), zero_add]
                exact ihP hndAs hmemAs (fun b hb => hzeroW b (List.mem_cons_of_mem _ hb))
        rw [hpickW romWidths _ hndRom (List.getElem_mem hi) (fun w' hw' hne => by
          have := hwidthEval w' hw'; simpa [hne] using this)]
        simpa using hwidthEval w (List.getElem_mem hi)
      rw [hfn0, htbl0, hallMemseg i hi x, hpreEq] at hbalK
      simp only [Finsupp.mapDomain_single, Finsupp.single_apply, hrootNe.symm, ↓reduceIte] at hbalK
      linear_combination hbalK
    have hsumCard : (∑ x : GF, (es.filter fun e => decide (e.1 = x)).length) = es.length := by
      have hcard : ∀ (xs : List (GF × List GF)),
          (∑ x : GF, (xs.filter fun e => decide (e.1 = x)).length) = xs.length := by
        intro xs
        induction xs with
        | nil => simp
        | cons e rest ihC =>
            simp only [List.filter_cons, apply_ite List.length, List.length_cons]
            have hstep : (∑ x : GF,
                (if decide (e.1 = x) = true then
                  (rest.filter fun e' => decide (e'.1 = x)).length + 1
                else (rest.filter fun e' => decide (e'.1 = x)).length)) =
                (∑ x : GF, (rest.filter fun e' => decide (e'.1 = x)).length) +
                (∑ x : GF, if e.1 = x then 1 else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hx : e.1 = x <;> simp [hx]
            rw [hstep, ihC]; simp
      exact hcard es
    intro x
    exact (memseg_balance_implies_unique_zmod (hdisj w (List.getElem_mem hi))
      (hsumCard ▸ hromCnt i hi) hbalW x).2
  have hmemMergedToIdx : ∀ e ∈ mergedRom.entries,
      ∃ (i : Nat) (hi : i < romWidths.length),
        e.2.length = romWidths[i] ∧
        e ∈ mergeShardWidthEntries callableId plan fixedMaps romWidths logBlowup romLayout shards i hi := by
    intro e he
    simp only [mergedRom, mergeShardWidthROM, List.mem_flatMap] at he
    obtain ⟨s, hs, heS⟩ := he
    unfold extractWidthROM at heS
    obtain ⟨xs, hxs, heIn⟩ := List.mem_flatten.mp heS
    obtain ⟨i, hi, hxsEq⟩ := List.mem_iff_getElem.mp hxs
    have hRomAirS := (shard_air_split (hbatch.airOk s hs)).2.2.1
    have hlenRS : (romTracesOf callableId plan fixedMaps logBlowup s.traces).length = romWidths.length := by
      have := hRomAirS.length_eq
      rw [lowerRomCircuitsWithLayout_eq] at this
      simp at this
      exact this.symm
    have hiLt : i < romWidths.length := by simp [List.length_zipWith, hlenRS] at hi; exact hi
    rw [List.getElem_zipWith] at hxsEq
    subst hxsEq
    refine ⟨i, hiLt, klaneRomEntries_payload_length _ _ _ heIn, ?_⟩
    unfold mergeShardWidthEntries
    refine List.mem_flatMap.mpr ⟨s, hs, ?_⟩
    dsimp only
    rw [List.getElem?_eq_getElem (hlenRS ▸ hiLt)]
    exact heIn
  have hmergedValid : mergedRom.Valid := by
    intro a ha b hb haddrEq hlenEq
    obtain ⟨iA, hiA, hlenA, haIn⟩ := hmemMergedToIdx a ha
    obtain ⟨iB, hiB, hlenB, hbIn⟩ := hmemMergedToIdx b hb
    have hwEq : romWidths[iA] = romWidths[iB] := hlenA.symm.trans (hlenEq.trans hlenB)
    have hiEq : iA = iB := congrArg Fin.val
      ((List.nodup_iff_injective_getElem.mp hndRom) (a₁ := ⟨iA, hiA⟩) (a₂ := ⟨iB, hiB⟩) hwEq)
    subst hiEq
    have hle1 := hsingleCount iA hiA a.1
    set es := mergeShardWidthEntries callableId plan fixedMaps romWidths logBlowup romLayout shards iA hiA
    have haF : a ∈ es.filter fun e => decide (e.1 = a.1) :=
      List.mem_filter.mpr ⟨haIn, decide_eq_true rfl⟩
    have hbF : b ∈ es.filter fun e => decide (e.1 = a.1) :=
      List.mem_filter.mpr ⟨hbIn, decide_eq_true haddrEq.symm⟩
    cases hfilt : es.filter fun e => decide (e.1 = a.1) with
    | nil => rw [hfilt] at haF; cases haF
    | cons x rest =>
        rw [hfilt, List.length_cons] at hle1
        have hrestNil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hrestNil
        rw [hfilt, List.mem_singleton] at haF hbF
        rw [haF, hbF]
  have hromEntryWidth : ∀ e ∈ (Erasure.rawROM mergedRom).entries, e.2.words.length < modulus := by
    intro e he
    simp only [Erasure.rawROM, List.mem_map] at he
    obtain ⟨⟨addr, ws⟩, hmem, rfl⟩ := he
    obtain ⟨i, hi, hlenWs, _⟩ := hmemMergedToIdx (addr, ws) hmem
    simpa [Erasure.pack_words, hlenWs] using hromWidths romWidths[i] (List.getElem_mem hi)
  have hpushBound : (allFnRows.map FnRow.pushCount).sum + 1 < modulus := by
    unfold multiShardLookupBudget at hbudget
    omega
  obtain ⟨certified, bits, activated⟩ := Physical.Prepared.checkDepthPlan_sound certOK
  have hctx : (Depth.system cfg physical.system).checkContext (Erasure.rawROM mergedRom) root = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := System.checkContext_iff.mp hctxEmpty
    exact System.checkContext_iff.mpr ⟨hformed, hpub, Erasure.rawROM_valid hmergedValid, hwf⟩
  obtain ⟨allRows, hlenAll, hchecked⟩ :=
    fnRows_balanced_implies_checkMemo callableId idOk plan activated names hbatch.enablesOk root
      allFnRows hallHolds allTblLed hallTblSupp mergedRom allRomLed hallRomSupp
      (memsegPreambleLedger romWidths ivlsOf) (memsegPreambleLedger_head romWidths ivlsOf)
      hbalSplit goldilocks_smallCast_modulus goldilocks_sixteen_lt_modulus hpushBound
      hromEntryWidth hmemWidth hshaped hctx
  have hlenShards : allRows.length ≤ totalShardsRows callableId plan shards := by omega
  obtain ⟨value, heap, ⟨entry', hfind', heval⟩, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_bounded_goldilocks compiled physical certified bits
      plan activated selected hmergedValid signed rooted outside (hlenShards.trans hrowsBound)
      hchecked arguments decoded
  have hentryEq : entry' = entry := Option.some.inj (hfind'.symm.trans selected)
  subst hentryEq
  have hdepthLe :
      ((allRows.length * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth) ≤
      ((totalShardsRows callableId plan shards *
          compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth) :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlenShards)) _
  exact ⟨hmergedValid, ⟨allRows, hlenShards, hlenShards.trans hrowsBound, hchecked⟩,
    value, heap, heval.mono hdepthLe, hrep⟩

end MultiShard

end S705


end Aiur.MultiStarkBridge
