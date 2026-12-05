import Aiur.MultiStarkBridge

/-! # Square 7 Policy-Aware (`friAware`/`isZk`), Segmented Stage-2 & `EvalFnBounded` Bridge (`Aiur.MultiStarkBridgePolicy`)

Extracted into `namespace Aiur.MultiStarkBridgeForward` so it coexists cleanly with
`Aiur.MultiStarkBridgeExt` while backing `Aiur.MultiStarkBridgeForward` and its concrete
Goldilocks forward-to-backward round-trip witness.
-/

namespace Aiur.MultiStarkBridgeForward

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling (Ledger SmallCast smallCast_zmod trimZeros trimZeros_inj_of_length trimZeros_head)
open Aiur.Tiling.Bridge (Boolean checkChipEnables boolean_of_checkChipEnables encode encodeRom Shaped)
open Aiur.Tiling.Grouped (allChips circuitNames group_row group_inspect group_virtual
  instLedger lowerGroup memberInst project trimZeros_eq_iff)
open Aiur.Library.U32.Goldilocks (modulus)

local notation "GF" => Library.U32.Goldilocks.F

/-! ### Square 7 Extensions: Policy-Aware (`friAware`/`isZk`), Segmented Stage-2 & `EvalFnBounded` (`S7-05`, `S7-08`, `S7-11`) -/

/-- Compile and policy-retune a single `CircuitInput F`, matching `lowerFullSystemWithPolicy`. -/
def compileRetuneWithPolicy {G : Type} [Ring G] [DecidableEq G] (logBlowup extDegree : Nat)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (inp : CircuitInput G) : CompiledCircuit G :=
  retuneWithPolicy (compileCircuit inp extDegree) (2 ^ logBlowup) extDegree isZk numQueries policy

theorem lowerFullSystemWithPolicy_eq_map {G : Type} [Field G] [DecidableEq G]
    {source : Circuit.System G} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat := goldilocksExtDegree)
    (romLayout : RomLayout := .vectorized)
    (isZk : Bool := false) (numQueries : Nat := 128)
    (policy : LookupGroupPolicy := .friAware) :
    lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup segmented
        extDegree romLayout isZk numQueries policy =
      (lowerPlanFunctionsOrdered callableId plan ++
        lowerFixedTables (F := G) fixedMaps logBlowup ++
        lowerRomCircuitsWithLayout (F := G) romWidths segmented romLayout).map
          (compileRetuneWithPolicy logBlowup extDegree isZk numQueries policy) := rfl

theorem compileRetuneWithPolicy_constraints_eq {G : Type} [Ring G] [DecidableEq G]
    (logBlowup extDegree : Nat) (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (inp : CircuitInput G) :
    (compileRetuneWithPolicy logBlowup extDegree isZk numQueries policy inp).constraints =
      (compileRetune logBlowup extDegree inp).constraints := by
  unfold compileRetuneWithPolicy compileRetune
  rw [(retuneWithPolicy_lookups_perm (compileCircuit inp extDegree) (2 ^ logBlowup) extDegree
        isZk numQueries policy).2.2.2,
      (retune_lookups_perm (compileCircuit inp extDegree) (2 ^ logBlowup) extDegree).2.2.2]

theorem compileRetuneWithPolicy_lookups_perm {G : Type} [Ring G] [DecidableEq G]
    (logBlowup extDegree : Nat) (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (inp : CircuitInput G) :
    (compileRetuneWithPolicy logBlowup extDegree isZk numQueries policy inp).lookups.Perm
      (compileRetune logBlowup extDegree inp).lookups := by
  unfold compileRetuneWithPolicy compileRetune
  exact (retuneWithPolicy_lookups_perm (compileCircuit inp extDegree) (2 ^ logBlowup) extDegree
      isZk numQueries policy).1.trans
    (retune_lookups_perm (compileCircuit inp extDegree) (2 ^ logBlowup) extDegree).1.symm

theorem circuitRowSatisfied_retuneWithPolicy_iff {G : Type} [Ring G] [DecidableEq G]
    (logBlowup extDegree : Nat) (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (inp : CircuitInput G) (tr : CircuitTrace G) (r : Nat) :
    CircuitRowSatisfied (compileRetuneWithPolicy logBlowup extDegree isZk numQueries policy inp) tr r ↔
      CircuitRowSatisfied (compileRetune logBlowup extDegree inp) tr r := by
  unfold CircuitRowSatisfied
  rw [compileRetuneWithPolicy_constraints_eq]

theorem circuitAirSatisfied_retuneWithPolicy_iff {G : Type} [Ring G] [DecidableEq G]
    (logBlowup extDegree : Nat) (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (inp : CircuitInput G) (tr : CircuitTrace G) :
    CircuitAirSatisfied (compileRetuneWithPolicy logBlowup extDegree isZk numQueries policy inp) tr ↔
      CircuitAirSatisfied (compileRetune logBlowup extDegree inp) tr := by
  unfold CircuitAirSatisfied
  exact forall_congr' fun r => forall_congr' fun _ =>
    circuitRowSatisfied_retuneWithPolicy_iff logBlowup extDegree isZk numQueries policy inp tr r

theorem circuitRowLedger_retuneWithPolicy_eq {G : Type} [Field G] [DecidableEq G]
    (logBlowup extDegree : Nat) (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (inp : CircuitInput G) (tr : CircuitTrace G) (r : Nat) :
    circuitRowLedger (compileRetuneWithPolicy logBlowup extDegree isZk numQueries policy inp) tr r =
      circuitRowLedger (compileRetune logBlowup extDegree inp) tr r := by
  unfold circuitRowLedger
  exact ((compileRetuneWithPolicy_lookups_perm logBlowup extDegree isZk numQueries policy inp).map
    (airLookupLedger tr r)).sum_eq

theorem circuitLedger_retuneWithPolicy_eq {G : Type} [Field G] [DecidableEq G]
    (logBlowup extDegree : Nat) (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (inp : CircuitInput G) (tr : CircuitTrace G) :
    circuitLedger (compileRetuneWithPolicy logBlowup extDegree isZk numQueries policy inp) tr =
      circuitLedger (compileRetune logBlowup extDegree inp) tr := by
  unfold circuitLedger
  congr 1
  apply List.map_congr_left
  intro r _
  exact circuitRowLedger_retuneWithPolicy_eq logBlowup extDegree isZk numQueries policy inp tr r

private theorem forall₂_map_iff_of_iff {α β γ : Type*} {f g : α → β} {R : β → γ → Prop}
    (hiff : ∀ a c, R (f a) c ↔ R (g a) c) :
    ∀ (xs : List α) (ys : List γ),
      List.Forall₂ R (xs.map f) ys ↔ List.Forall₂ R (xs.map g) ys
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, y :: ys => by
      simp only [List.map_cons, List.forall₂_cons, hiff, forall₂_map_iff_of_iff hiff xs ys]

private theorem zipWith_map_eq_of_eq {α β γ δ : Type*} {f g : α → β} {h : β → γ → δ}
    (heq : ∀ a c, h (f a) c = h (g a) c) :
    ∀ (xs : List α) (ys : List γ),
      List.zipWith h (xs.map f) ys = List.zipWith h (xs.map g) ys
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
      simp only [List.map_cons, List.zipWith_cons_cons, heq, zipWith_map_eq_of_eq heq xs ys]

theorem lowerFullSystemWithPolicy_airOk_iff {G : Type} [Field G] [DecidableEq G]
    {source : Circuit.System G} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (traces : List (CircuitTrace G)) :
    List.Forall₂ CircuitAirSatisfied
        (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup segmented
          extDegree romLayout isZk numQueries policy)
        traces ↔
      List.Forall₂ CircuitAirSatisfied
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented
          extDegree romLayout)
        traces := by
  rw [lowerFullSystemWithPolicy_eq_map callableId plan fixedMaps romWidths logBlowup segmented
      extDegree romLayout isZk numQueries policy,
    lowerFullSystem_eq_map callableId plan fixedMaps romWidths logBlowup segmented extDegree romLayout]
  exact forall₂_map_iff_of_iff
    (fun inp tr => circuitAirSatisfied_retuneWithPolicy_iff logBlowup extDegree isZk numQueries policy inp tr)
    _ traces

theorem lowerFullSystemWithPolicy_zipWith_circuitLedger_eq {G : Type} [Field G] [DecidableEq G]
    {source : Circuit.System G} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (traces : List (CircuitTrace G)) :
    List.zipWith circuitLedger
        (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup segmented
          extDegree romLayout isZk numQueries policy)
        traces =
      List.zipWith circuitLedger
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented
          extDegree romLayout)
        traces := by
  rw [lowerFullSystemWithPolicy_eq_map callableId plan fixedMaps romWidths logBlowup segmented
      extDegree romLayout isZk numQueries policy,
    lowerFullSystem_eq_map callableId plan fixedMaps romWidths logBlowup segmented extDegree romLayout]
  exact zipWith_map_eq_of_eq
    (fun inp tr => circuitLedger_retuneWithPolicy_eq logBlowup extDegree isZk numQueries policy inp tr)
    _ traces

theorem lowerFullSystemWithPolicy_systemLookupBudget_eq {G : Type} [Field G] [DecidableEq G]
    {source : Circuit.System G} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (traces : List (CircuitTrace G)) :
    systemLookupBudget
        (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup segmented
          extDegree romLayout isZk numQueries policy)
        traces =
      systemLookupBudget
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented
          extDegree romLayout)
        traces := by
  unfold systemLookupBudget
  rw [lowerFullSystemWithPolicy_eq_map callableId plan fixedMaps romWidths logBlowup segmented
      extDegree romLayout isZk numQueries policy,
    lowerFullSystem_eq_map callableId plan fixedMaps romWidths logBlowup segmented extDegree romLayout]
  congr 1
  congr 1
  exact zipWith_map_eq_of_eq
    (fun inp tr => by
      rw [(compileRetuneWithPolicy_lookups_perm logBlowup extDegree isZk numQueries policy inp).length_eq])
    _ traces

/-- Policy-aware AIR + LogUp trace satisfaction predicate (`S7-11`), generalizing
`LoweredSystemSatisfied` to arbitrary `LookupGroupPolicy` (`.fftDominance`, `.friAware`,
`.friAwareWeighted`), `isZk`, and `numQueries`. -/
structure LoweredSystemSatisfiedWithPolicy {G : Type} [Field G] [DecidableEq G]
    {source : Circuit.System G} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (root : Circuit.Message G) (boundaryLedger : Ledger G)
    (traces : List (CircuitTrace G)) : Prop where
  airOk : List.Forall₂ CircuitAirSatisfied
    (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup segmented
      extDegree romLayout isZk numQueries policy)
    traces
  fixedValid : FixedTablesValid source callableId
    (lowerFixedTables (F := G) fixedMaps logBlowup)
    (tblTracesOf callableId plan fixedMaps logBlowup traces)
  enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true
  boundaryOk : ∀ t, boundaryLedger t ≠ 0 → t.head? = some (memsegTag : G)
  logupBalanced :
    Finsupp.mapDomain trimZeros
      ((List.zipWith circuitLedger
          (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup segmented
            extDegree romLayout isZk numQueries policy)
          traces).sum +
        Finsupp.single (encode callableId root) 1 +
        boundaryLedger) = 0

/-- Exact equivalence between `LoweredSystemSatisfiedWithPolicy` (for any `LookupGroupPolicy`,
`isZk`, and `numQueries`) and `LoweredSystemSatisfied`. -/
theorem loweredSystemSatisfiedWithPolicy_iff {G : Type} [Field G] [DecidableEq G]
    {source : Circuit.System G} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (root : Circuit.Message G) (boundaryLedger : Ledger G)
    (traces : List (CircuitTrace G)) :
    LoweredSystemSatisfiedWithPolicy callableId plan fixedMaps romWidths logBlowup segmented
        extDegree romLayout isZk numQueries policy root boundaryLedger traces ↔
      LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup segmented
        extDegree romLayout root boundaryLedger traces := by
  constructor
  · intro h
    refine ⟨?_, h.fixedValid, h.enablesOk, h.boundaryOk, ?_⟩
    · exact (lowerFullSystemWithPolicy_airOk_iff callableId plan fixedMaps romWidths logBlowup
        segmented extDegree romLayout isZk numQueries policy traces).mp h.airOk
    · rw [← lowerFullSystemWithPolicy_zipWith_circuitLedger_eq callableId plan fixedMaps romWidths
        logBlowup segmented extDegree romLayout isZk numQueries policy traces]
      exact h.logupBalanced
  · intro h
    refine ⟨?_, h.fixedValid, h.enablesOk, h.boundaryOk, ?_⟩
    · exact (lowerFullSystemWithPolicy_airOk_iff callableId plan fixedMaps romWidths logBlowup
        segmented extDegree romLayout isZk numQueries policy traces).mpr h.airOk
    · rw [lowerFullSystemWithPolicy_zipWith_circuitLedger_eq callableId plan fixedMaps romWidths
        logBlowup segmented extDegree romLayout isZk numQueries policy traces]
      exact h.logupBalanced

/-- **Policy-Aware Row-to-Memo Bridge (`S7-11`):**
Any trace satisfying `LoweredSystemSatisfiedWithPolicy` (under `.friAware`, `.friAwareWeighted`,
or `.fftDominance`, with arbitrary `isZk` and `numQueries`) reconstructs weighted rows accepted
by `plan.checkMemo (Erasure.rawROM rom) root wrows = .ok ()`. -/
theorem lowerFullSystemWithPolicy_satisfied_implies_checkMemo {G : Type} [Field G] [DecidableEq G]
    {source : Circuit.System G} {id : String → Except String Nat}
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (plan : Grouping.Plan source id)
    (activated : plan.WellFormedActivation) (names : (circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (root : Circuit.Message G) (boundaryLedger : Ledger G)
    (traces : List (CircuitTrace G))
    (hsat : LoweredSystemSatisfiedWithPolicy callableId plan fixedMaps romWidths logBlowup segmented
      extDegree romLayout isZk numQueries policy root boundaryLedger traces)
    {bound : Nat} (small : SmallCast G bound) (htags : 16 < bound)
    (hbudget : systemLookupBudget
      (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup segmented
        extDegree romLayout isZk numQueries policy)
      traces < bound)
    (hromWidths : ∀ w ∈ romWidths, w < bound)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < bound)
    (hshaped : Shaped.check source (allChips plan) callableId root bound = true)
    (hctx : source.checkContext
      (Erasure.rawROM (extractWidthROM romWidths romLayout
        (romTracesOf callableId plan fixedMaps logBlowup traces))) root = .ok ()) :
    ∃ wrows : List (WeightedRow G),
      wrows.length ≤ totalRows (fnTracesOf callableId plan traces) ∧
      plan.checkMemo
        (Erasure.rawROM (extractWidthROM romWidths romLayout
          (romTracesOf callableId plan fixedMaps logBlowup traces)))
        root wrows = .ok () := by
  have hlegacy := (loweredSystemSatisfiedWithPolicy_iff callableId plan fixedMaps romWidths
    logBlowup segmented extDegree romLayout isZk numQueries policy root boundaryLedger traces).mp hsat
  rw [lowerFullSystemWithPolicy_systemLookupBudget_eq] at hbudget
  exact lowerFullSystem_satisfied_implies_checkMemo callableId idOk plan activated names fixedMaps
    romWidths logBlowup segmented extDegree romLayout root boundaryLedger traces hlegacy
    small htags hbudget hromWidths hmemWidth hshaped hctx

/-- Monotonicity of `Modules.Prepared.EvalFnBounded` in the call-depth bound. -/
theorem evalFnBounded_mono {G : Type} [Field G] [DecidableEq G]
    {program : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared program}
    {d₁ d₂ : Nat} (hle : d₁ ≤ d₂)
    {external : String} {args : List (SourceValue G)} {value : SourceValue G} {heap : Heap G}
    (heval : prepared.EvalFnBounded d₁ external args value heap) :
    prepared.EvalFnBounded d₂ external args value heap := by
  obtain ⟨entry, hfind, hbd⟩ := heval
  exact ⟨entry, hfind, Generic.OpenSource.EvalFnBounded.mono hle hbd⟩

/-- **End-to-End CheckDepthPlan + Memo Bridge (Segmented Goldilocks with `MEMSEG` Preamble, `S7-05`):**
Explicitly delivers `(DepthCertified ∧ cfg.bits ≤ 24 ∧ WellFormedActivation)`, `rom.Valid`,
and `∃ wrows, wrows.length ≤ rowCap ∧ plan.checkMemo (Erasure.rawROM rom) root wrows = .ok ()`
for any `rowCap ≤ maxBatchRows`. -/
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
    {rowCap : Nat} (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ rowCap)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces < 2 ^ 63)
    (hromCnt : List.Forall₂ (fun w tr => (extractRomEntries w romLayout tr).length + 1 < modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    (Physical.Prepared.DepthCertified compiled physical cfg ∧ cfg.bits ≤ 24 ∧ plan.WellFormedActivation) ∧
    rom.Valid ∧
    ∃ wrows : List (WeightedRow GF),
      wrows.length ≤ rowCap ∧
      plan.checkMemo (Erasure.rawROM rom) root wrows = .ok () := by
  have hplan := Physical.Prepared.checkDepthPlan_sound certOK
  set rom := extractWidthROM romWidths romLayout
    (romTracesOf callableId plan fixedMaps logBlowup traces)
  have hp16 : 16 < modulus := by norm_num [modulus]
  have h63lt : 2 ^ 63 < modulus := by norm_num [modulus]
  have hromValid : rom.Valid :=
    extractWidthROM_valid_segmented_zmod hp16 callableId idOk plan fixedMaps romWidths hndRom
      (fun w hw => lt_trans (hromWidths w hw) h63lt) logBlowup extDegree romLayout root ivlsOf
      hdisj traces hsat hromCnt
  have hctx : (Depth.system cfg physical.system).checkContext (Erasure.rawROM rom) root = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := System.checkContext_iff.mp hctxEmpty
    exact System.checkContext_iff.mpr ⟨hformed, hpub, Erasure.rawROM_valid hromValid, hwf⟩
  obtain ⟨wrows, hlen, hchecked⟩ :=
    lowerFullSystem_satisfied_implies_checkMemo callableId idOk plan hplan.2.2 names fixedMaps
      romWidths logBlowup true extDegree romLayout root (memsegPreambleLedger romWidths ivlsOf)
      traces hsat goldilocks_smallCast_63 goldilocks_sixteen_lt_63 hbudget hromWidths hmemWidth
      hshaped hctx
  exact ⟨hplan, hromValid, wrows, hlen.trans hrowsBound, hchecked⟩

/-- **Call-Depth-Bounded Lowered Multi-STARK → `EvalFnBounded` (Unsegmented Goldilocks, `S7-08`):**
Delivers `prepared.EvalFnBounded` with an explicit call-depth bound parameterized by any
`rowCap ≤ maxBatchRows` (so `CompiledCert` / `IxVMCertChain` can instantiate `rowCap` directly
with the pinned `.ixa.pin.json` `row_cap` or `totalRows`). -/
theorem lowerFullSystem_checkDepthPlan_eval_bounded_goldilocks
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
    (hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup false
      extDegree romLayout root 0 traces)
    {rowCap : Nat} (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ rowCap)
    (hrowCap : rowCap ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap,
      prepared.EvalFnBounded
        ((rowCap * compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        external args value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  obtain ⟨certified, bits, activated⟩ := Physical.Prepared.checkDepthPlan_sound certOK
  obtain ⟨_, _, hRomAir, _, _⟩ := hsat.split
  set rom := extractWidthROM romWidths romLayout
    (romTracesOf callableId plan fixedMaps logBlowup traces)
  have hromValid : rom.Valid :=
    extractWidthROM_valid_unsegmented goldilocks_smallCast_63 romWidths hndRom romLayout
      logBlowup extDegree _ hRomAir hromCap
  have hctx : (Depth.system cfg physical.system).checkContext (Erasure.rawROM rom) root = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := System.checkContext_iff.mp hctxEmpty
    exact System.checkContext_iff.mpr ⟨hformed, hpub, Erasure.rawROM_valid hromValid, hwf⟩
  obtain ⟨wrows, hlen, hchecked⟩ :=
    lowerFullSystem_satisfied_implies_checkMemo callableId idOk plan activated names fixedMaps
      romWidths logBlowup false extDegree romLayout root 0 traces hsat
      goldilocks_smallCast_63 goldilocks_sixteen_lt_63 hbudget hromWidths hmemWidth hshaped hctx
  have hwCap : wrows.length ≤ rowCap := hlen.trans hrowsBound
  obtain ⟨value, heap, heval, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_bounded_goldilocks compiled physical certified bits
      plan activated selected hromValid signed rooted outside (hwCap.trans hrowCap) hchecked
      arguments decoded
  have hdLe :
      (wrows.length * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth ≤
      (rowCap * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth :=
    Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hwCap)) _
  exact ⟨hromValid, value, heap, evalFnBounded_mono hdLe heval, hrep⟩

/-- **Call-Depth-Bounded Lowered Multi-STARK → `EvalFnBounded` (Segmented Goldilocks, `S7-05` + `S7-08`):**
Delivers `prepared.EvalFnBounded` parameterized by any `rowCap ≤ maxBatchRows` for segmented
batches with `MEMSEG` closure intervals. -/
theorem lowerFullSystem_checkDepthPlan_eval_segmented_bounded_goldilocks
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
    (hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup true
      extDegree romLayout root (memsegPreambleLedger romWidths ivlsOf) traces)
    {rowCap : Nat} (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ rowCap)
    (hrowCap : rowCap ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces < 2 ^ 63)
    (hromCnt : List.Forall₂ (fun w tr => (extractRomEntries w romLayout tr).length + 1 < modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap,
      prepared.EvalFnBounded
        ((rowCap * compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        external args value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  obtain ⟨⟨certified, bits, activated⟩, hromValid, wrows, hwCap, hchecked⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_segmented_goldilocks compiled.circuit physical plan
      certOK callableId idOk names fixedMaps romWidths hndRom logBlowup extDegree romLayout root
      ivlsOf hdisj traces hsat hrowsBound hbudget hromCnt hromWidths hmemWidth hshaped hctxEmpty
  obtain ⟨value, heap, heval, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_bounded_goldilocks compiled physical certified bits
      plan activated selected hromValid signed rooted outside (hwCap.trans hrowCap) hchecked
      arguments decoded
  have hdLe :
      (wrows.length * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth ≤
      (rowCap * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth :=
    Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hwCap)) _
  exact ⟨hromValid, value, heap, evalFnBounded_mono hdLe heval, hrep⟩

/-- **Full Stage-2 Grouped Rational LogUp → `EvalFnBounded` (Unsegmented Goldilocks, `S7-08`):**
Starts from Stage-2 accumulator constraints and delivers call-depth-bounded `prepared.EvalFnBounded`. -/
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
    {rowCap : Nat} (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ rowCap)
    (hrowCap : rowCap ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap,
      prepared.EvalFnBounded
        ((rowCap * compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        external args value heap ∧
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
  exact lowerFullSystem_checkDepthPlan_eval_bounded_goldilocks prepared compiled physical plan
    certOK selected signed rooted outside arguments decoded callableId idOk names fixedMaps
    romWidths hndRom logBlowup extDegree romLayout traces hsat hrowsBound hrowCap hbudget hromCap
    hromWidths hmemWidth hshaped hctxEmpty

/-- **Full Segmented Stage-2 Grouped Rational LogUp → `EvalFnBounded` (Goldilocks, `S7-05` + `S7-08`):**
Starts directly from the segmented (`segmented = true`) Stage-2 chained accumulator constraints
with `MEMSEG` closure preamble `memsegPreambleLedger romWidths ivlsOf` and reaches call-depth-bounded
`prepared.EvalFnBounded`. -/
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
    {rowCap : Nat} (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ rowCap)
    (hrowCap : rowCap ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces < 2 ^ 63)
    (hromCnt : List.Forall₂ (fun w tr => (extractRomEntries w romLayout tr).length + 1 < modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap,
      prepared.EvalFnBounded
        ((rowCap * compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        external args value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  have hsum0 := batch_stage2_logup_eq_trimmed_sum embed β γ
    (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
    traces acc accInitial accFinal (encode callableId root)
    (memsegPreambleLedger romWidths ivlsOf)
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
  exact lowerFullSystem_checkDepthPlan_eval_segmented_bounded_goldilocks prepared compiled physical
    plan certOK selected signed rooted outside arguments decoded callableId idOk names fixedMaps
    romWidths hndRom logBlowup extDegree romLayout ivlsOf hdisj traces hsat hrowsBound hrowCap
    hbudget hromCnt hromWidths hmemWidth hshaped hctxEmpty

/-- **Full Segmented Stage-2 Grouped Rational LogUp → `EvalFn` (Goldilocks, `S7-05`):**
Unbounded-depth corollary of `lowerFullSystem_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks`. -/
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
      traces < 2 ^ 63)
    (hromCnt : List.Forall₂ (fun w tr => (extractRomEntries w romLayout tr).length + 1 < modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap, prepared.EvalFn external args value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  obtain ⟨hromValid, value, heap, ⟨entry', hfind', hevalBnd⟩, hrep⟩ :=
    lowerFullSystem_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks embed β γ
      prepared compiled physical plan certOK selected signed rooted outside arguments decoded
      callableId idOk names fixedMaps romWidths hndRom logBlowup extDegree romLayout ivlsOf hdisj
      traces airOk fixedValid enablesOk acc accInitial accFinal hstage2 hclose hden hsep hnonroot
      hrowsBound le_rfl hbudget hromCnt hromWidths hmemWidth hshaped hctxEmpty
  exact ⟨hromValid, value, heap, ⟨entry', hfind', hevalBnd.toEvalFn⟩, hrep⟩

/-- **Policy-Aware (`friAware`/`isZk`) Unsegmented Multi-STARK → `EvalFnBounded` (Goldilocks, `S7-08` + `S7-11`):**
Full production policy-retuned (`LookupGroupPolicy`, `isZk`, `numQueries`) unsegmented soundness
delivering call-depth-bounded `prepared.EvalFnBounded`. -/
theorem lowerFullSystemWithPolicy_checkDepthPlan_eval_bounded_goldilocks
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
    (hsat : LoweredSystemSatisfiedWithPolicy callableId plan fixedMaps romWidths logBlowup false
      extDegree romLayout isZk numQueries policy root 0 traces)
    {rowCap : Nat} (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ rowCap)
    (hrowCap : rowCap ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup false
        extDegree romLayout isZk numQueries policy)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap,
      prepared.EvalFnBounded
        ((rowCap * compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        external args value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  have hlegacy := (loweredSystemSatisfiedWithPolicy_iff callableId plan fixedMaps romWidths
    logBlowup false extDegree romLayout isZk numQueries policy root 0 traces).mp hsat
  rw [lowerFullSystemWithPolicy_systemLookupBudget_eq] at hbudget
  exact lowerFullSystem_checkDepthPlan_eval_bounded_goldilocks prepared compiled physical plan
    certOK selected signed rooted outside arguments decoded callableId idOk names fixedMaps
    romWidths hndRom logBlowup extDegree romLayout traces hlegacy hrowsBound hrowCap hbudget
    hromCap hromWidths hmemWidth hshaped hctxEmpty

/-- **Policy-Aware (`friAware`/`isZk`) Segmented Multi-STARK → `EvalFnBounded` (Goldilocks, `S7-05` + `S7-08` + `S7-11`):**
Full production policy-retuned segmented soundness with `MEMSEG` preamble and explicit call-depth bound. -/
theorem lowerFullSystemWithPolicy_checkDepthPlan_eval_segmented_bounded_goldilocks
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
    (hsat : LoweredSystemSatisfiedWithPolicy callableId plan fixedMaps romWidths logBlowup true
      extDegree romLayout isZk numQueries policy root (memsegPreambleLedger romWidths ivlsOf) traces)
    {rowCap : Nat} (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ rowCap)
    (hrowCap : rowCap ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout isZk numQueries policy)
      traces < 2 ^ 63)
    (hromCnt : List.Forall₂ (fun w tr => (extractRomEntries w romLayout tr).length + 1 < modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap,
      prepared.EvalFnBounded
        ((rowCap * compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        external args value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  have hlegacy := (loweredSystemSatisfiedWithPolicy_iff callableId plan fixedMaps romWidths
    logBlowup true extDegree romLayout isZk numQueries policy root
    (memsegPreambleLedger romWidths ivlsOf) traces).mp hsat
  rw [lowerFullSystemWithPolicy_systemLookupBudget_eq] at hbudget
  exact lowerFullSystem_checkDepthPlan_eval_segmented_bounded_goldilocks prepared compiled physical
    plan certOK selected signed rooted outside arguments decoded callableId idOk names fixedMaps
    romWidths hndRom logBlowup extDegree romLayout ivlsOf hdisj traces hlegacy hrowsBound hrowCap
    hbudget hromCnt hromWidths hmemWidth hshaped hctxEmpty

/-- **Full Policy-Aware (`friAware`/`isZk`) Stage-2 Grouped LogUp → `EvalFnBounded` (Unsegmented Goldilocks, `S7-08` + `S7-11`):**
Starts directly from the `retuneWithPolicy`-chunked Stage-2 accumulator constraints for any
`LookupGroupPolicy`, `isZk`, and `numQueries`, and reaches call-depth-bounded `prepared.EvalFnBounded`. -/
theorem lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_bounded_goldilocks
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
        extDegree romLayout isZk numQueries policy).length).map fun i =>
          accFinal i - accInitial i).sum +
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
    {rowCap : Nat} (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ rowCap)
    (hrowCap : rowCap ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup false
        extDegree romLayout isZk numQueries policy)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap,
      prepared.EvalFnBounded
        ((rowCap * compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        external args value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  have hsum0 := batch_stage2_logup_eq_trimmed_sum embed β γ
    (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup false
      extDegree romLayout isZk numQueries policy)
    traces acc accInitial accFinal (encode callableId root) 0
    airOk.length_eq.symm hstage2 (by simpa [ledgerLogUpSum_zero] using hclose)
  simp only [add_zero] at hsum0
  have hbal : Finsupp.mapDomain trimZeros
      ((List.zipWith circuitLedger
          (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup false
            extDegree romLayout isZk numQueries policy) traces).sum +
        Finsupp.single (encode callableId root) 1 + 0) = 0 := by
    rw [add_zero]
    exact trimmed_ledger_zero_of_logup_sum embed β γ _ hden hsep hnonroot hsum0
  have hsat : LoweredSystemSatisfiedWithPolicy callableId plan fixedMaps romWidths logBlowup false
      extDegree romLayout isZk numQueries policy root 0 traces :=
    ⟨airOk, fixedValid, enablesOk, fun _ h => absurd rfl h, hbal⟩
  exact lowerFullSystemWithPolicy_checkDepthPlan_eval_bounded_goldilocks prepared compiled physical
    plan certOK selected signed rooted outside arguments decoded callableId idOk names fixedMaps
    romWidths hndRom logBlowup extDegree romLayout isZk numQueries policy traces hsat hrowsBound
    hrowCap hbudget hromCap hromWidths hmemWidth hshaped hctxEmpty

/-- **Full Policy-Aware (`friAware`/`isZk`) Segmented Stage-2 Grouped LogUp → `EvalFnBounded`
(Goldilocks, `S7-05` + `S7-08` + `S7-11`):**
The unified production headline covering segmented batches (`MEMSEG` preamble), `LookupGroupPolicy`
(`.friAware` / `.friAwareWeighted` / `.fftDominance`), `isZk`, `numQueries`, Stage-2 grouped
LogUp accumulators, and call-depth-bounded `prepared.EvalFnBounded` for any `rowCap ≤ maxBatchRows`. -/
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
        extDegree romLayout isZk numQueries policy).length).map fun i =>
          accFinal i - accInitial i).sum +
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
    {rowCap : Nat} (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ rowCap)
    (hrowCap : rowCap ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout isZk numQueries policy)
      traces < 2 ^ 63)
    (hromCnt : List.Forall₂ (fun w tr => (extractRomEntries w romLayout tr).length + 1 < modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap,
      prepared.EvalFnBounded
        ((rowCap * compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        external args value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  have hsum0 := batch_stage2_logup_eq_trimmed_sum embed β γ
    (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup true
      extDegree romLayout isZk numQueries policy)
    traces acc accInitial accFinal (encode callableId root)
    (memsegPreambleLedger romWidths ivlsOf)
    airOk.length_eq.symm hstage2 hclose
  have hbal : Finsupp.mapDomain trimZeros
      ((List.zipWith circuitLedger
          (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup true
            extDegree romLayout isZk numQueries policy) traces).sum +
        Finsupp.single (encode callableId root) 1 +
        memsegPreambleLedger romWidths ivlsOf) = 0 :=
    trimmed_ledger_zero_of_logup_sum embed β γ _ hden hsep hnonroot hsum0
  have hsat : LoweredSystemSatisfiedWithPolicy callableId plan fixedMaps romWidths logBlowup true
      extDegree romLayout isZk numQueries policy root
      (memsegPreambleLedger romWidths ivlsOf) traces :=
    ⟨airOk, fixedValid, enablesOk, memsegPreambleLedger_head romWidths ivlsOf, hbal⟩
  exact lowerFullSystemWithPolicy_checkDepthPlan_eval_segmented_bounded_goldilocks prepared
    compiled physical plan certOK selected signed rooted outside arguments decoded callableId idOk
    names fixedMaps romWidths hndRom logBlowup extDegree romLayout isZk numQueries policy ivlsOf
    hdisj traces hsat hrowsBound hrowCap hbudget hromCnt hromWidths hmemWidth hshaped hctxEmpty

/-- Unbounded-depth policy-aware segmented Stage-2 corollary (`S7-05` + `S7-11`). -/
theorem lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_segmented_goldilocks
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
        extDegree romLayout isZk numQueries policy).length).map fun i =>
          accFinal i - accInitial i).sum +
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
      traces < 2 ^ 63)
    (hromCnt : List.Forall₂ (fun w tr => (extractRomEntries w romLayout tr).length + 1 < modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap, prepared.EvalFn external args value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  obtain ⟨hromValid, value, heap, ⟨entry', hfind', hevalBnd⟩, hrep⟩ :=
    lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks embed β γ
      prepared compiled physical plan certOK selected signed rooted outside arguments decoded
      callableId idOk names fixedMaps romWidths hndRom logBlowup extDegree romLayout isZk
      numQueries policy ivlsOf hdisj traces airOk fixedValid enablesOk acc accInitial accFinal
      hstage2 hclose hden hsep hnonroot hrowsBound le_rfl hbudget hromCnt hromWidths hmemWidth
      hshaped hctxEmpty
  exact ⟨hromValid, value, heap, ⟨entry', hfind', hevalBnd.toEvalFn⟩, hrep⟩

/-- Unbounded-depth policy-aware unsegmented Stage-2 corollary (`S7-11`). -/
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
        extDegree romLayout isZk numQueries policy).length).map fun i =>
          accFinal i - accInitial i).sum +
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
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap, prepared.EvalFn external args value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  obtain ⟨hromValid, value, heap, ⟨entry', hfind', hevalBnd⟩, hrep⟩ :=
    lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_bounded_goldilocks embed β γ
      prepared compiled physical plan certOK selected signed rooted outside arguments decoded
      callableId idOk names fixedMaps romWidths hndRom logBlowup extDegree romLayout isZk
      numQueries policy traces airOk fixedValid enablesOk acc accInitial accFinal
      hstage2 hclose hden hsep hnonroot hrowsBound le_rfl hbudget hromCap hromWidths hmemWidth
      hshaped hctxEmpty
  exact ⟨hromValid, value, heap, ⟨entry', hfind', hevalBnd.toEvalFn⟩, hrep⟩

/-- **Policy-Aware (`friAware`/`isZk`) `Depth.Certified` (No Exempt SCCs) Tight Call-Depth Bound
(Unsegmented Goldilocks, `S7-08` + `S7-11`):**
Delivers `prepared.EvalFnBounded (rowCap * (maxExpandDepth + 1) + maxExpandDepth)` without the
`functions.length` multiplier whenever `Depth.checkGoldilocksPlan` holds. -/
theorem lowerFullSystemWithPolicy_certified_eval_bounded_goldilocks
    {program : Aiur.Modules.Program GF}
    (prepared : Aiur.Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    (certOK : Depth.checkGoldilocksPlan cfg physical.system plan = true)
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
    (hsat : LoweredSystemSatisfiedWithPolicy callableId plan fixedMaps romWidths logBlowup false
      extDegree romLayout isZk numQueries policy root 0 traces)
    {rowCap : Nat} (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ rowCap)
    (hrowCap : rowCap ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup false
        extDegree romLayout isZk numQueries policy)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap,
      prepared.EvalFnBounded
        (rowCap * (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        external args value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  obtain ⟨certified, bits, activated⟩ := Depth.checkGoldilocksPlan_sound certOK
  have hlegacy := (loweredSystemSatisfiedWithPolicy_iff callableId plan fixedMaps romWidths
    logBlowup false extDegree romLayout isZk numQueries policy root 0 traces).mp hsat
  obtain ⟨_, _, hRomAir, _, _⟩ := hlegacy.split
  set rom := extractWidthROM romWidths romLayout
    (romTracesOf callableId plan fixedMaps logBlowup traces)
  have hromValid : rom.Valid :=
    extractWidthROM_valid_unsegmented goldilocks_smallCast_63 romWidths hndRom romLayout
      logBlowup extDegree _ hRomAir hromCap
  have hctx : (Depth.system cfg physical.system).checkContext (Erasure.rawROM rom) root = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := System.checkContext_iff.mp hctxEmpty
    exact System.checkContext_iff.mpr ⟨hformed, hpub, Erasure.rawROM_valid hromValid, hwf⟩
  obtain ⟨wrows, hlen, hchecked⟩ :=
    lowerFullSystemWithPolicy_satisfied_implies_checkMemo callableId idOk plan activated names
      fixedMaps romWidths logBlowup false extDegree romLayout isZk numQueries policy root 0 traces
      hsat goldilocks_smallCast_63 goldilocks_sixteen_lt_63 hbudget hromWidths hmemWidth hshaped hctx
  have hwCap : wrows.length ≤ rowCap := hlen.trans hrowsBound
  obtain ⟨value, heap, heval, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_certified_bounded_goldilocks compiled physical
      certified bits plan activated selected hromValid signed rooted outside (hwCap.trans hrowCap)
      hchecked arguments decoded
  have hdLe :
      wrows.length * (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth ≤
      rowCap * (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ hwCap) _
  exact ⟨hromValid, value, heap, evalFnBounded_mono hdLe heval, hrep⟩

end GoldilocksEndToEnd

end PlanBridge

/-! ## 7. Axiom Audit Guards -/

/-- info: 'Aiur.MultiStarkBridgeForward.circuitRowSatisfied_retune_compile_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circuitRowSatisfied_retune_compile_iff

/-- info: 'Aiur.MultiStarkBridgeForward.circuitRowLedger_retune_compile_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circuitRowLedger_retune_compile_eq

/-- info: 'Aiur.MultiStarkBridgeForward.batch_stage2_logup_eq_trimmed_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms batch_stage2_logup_eq_trimmed_sum

/-- info: 'Aiur.MultiStarkBridgeForward.trimmed_ledger_zero_of_logup_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trimmed_ledger_zero_of_logup_sum

/-- info: 'Aiur.MultiStarkBridgeForward.card_stage2_logup_bad_beta_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_stage2_logup_bad_beta_le

/-- info: 'Aiur.MultiStarkBridgeForward.checkEnables_implies_unit_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkEnables_implies_unit_weight

/-- info: 'Aiur.MultiStarkBridgeForward.extractWidthROM_valid_unsegmented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extractWidthROM_valid_unsegmented

/-- info: 'Aiur.MultiStarkBridgeForward.extractWidthROM_valid_segmented_zmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extractWidthROM_valid_segmented_zmod

/-- info: 'Aiur.MultiStarkBridgeForward.lowerFullSystem_row_implies_inspectRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystem_row_implies_inspectRow

/-- info: 'Aiur.MultiStarkBridgeForward.lowerFullSystem_satisfied_implies_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystem_satisfied_implies_checkMemo

/-- info: 'Aiur.MultiStarkBridgeForward.lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_goldilocks

/-- info: 'Aiur.MultiStarkBridgeForward.lowerFullSystem_checkDepthPlan_eval_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystem_checkDepthPlan_eval_goldilocks

/-- info: 'Aiur.MultiStarkBridgeForward.lowerFullSystem_checkDepthPlan_eval_segmented_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystem_checkDepthPlan_eval_segmented_goldilocks

/-- info: 'Aiur.MultiStarkBridgeForward.lowerFullSystem_stage2_checkDepthPlan_eval_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystem_stage2_checkDepthPlan_eval_goldilocks

/-- info: 'Aiur.MultiStarkBridgeForward.loweredSystemSatisfiedWithPolicy_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loweredSystemSatisfiedWithPolicy_iff

/-- info: 'Aiur.MultiStarkBridgeForward.lowerFullSystemWithPolicy_satisfied_implies_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystemWithPolicy_satisfied_implies_checkMemo

/-- info: 'Aiur.MultiStarkBridgeForward.lowerFullSystem_checkDepthPlan_checkMemo_segmented_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystem_checkDepthPlan_checkMemo_segmented_goldilocks

/-- info: 'Aiur.MultiStarkBridgeForward.lowerFullSystem_checkDepthPlan_eval_bounded_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystem_checkDepthPlan_eval_bounded_goldilocks

/-- info: 'Aiur.MultiStarkBridgeForward.lowerFullSystem_checkDepthPlan_eval_segmented_bounded_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystem_checkDepthPlan_eval_segmented_bounded_goldilocks

/-- info: 'Aiur.MultiStarkBridgeForward.lowerFullSystem_stage2_checkDepthPlan_eval_bounded_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystem_stage2_checkDepthPlan_eval_bounded_goldilocks

/-- info: 'Aiur.MultiStarkBridgeForward.lowerFullSystem_stage2_checkDepthPlan_eval_segmented_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystem_stage2_checkDepthPlan_eval_segmented_goldilocks

/-- info: 'Aiur.MultiStarkBridgeForward.lowerFullSystem_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystem_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks

/-- info: 'Aiur.MultiStarkBridgeForward.lowerFullSystemWithPolicy_checkDepthPlan_eval_bounded_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystemWithPolicy_checkDepthPlan_eval_bounded_goldilocks

/-- info: 'Aiur.MultiStarkBridgeForward.lowerFullSystemWithPolicy_checkDepthPlan_eval_segmented_bounded_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystemWithPolicy_checkDepthPlan_eval_segmented_bounded_goldilocks

/-- info: 'Aiur.MultiStarkBridgeForward.lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_goldilocks

/-- info: 'Aiur.MultiStarkBridgeForward.lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_bounded_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_bounded_goldilocks

/-- info: 'Aiur.MultiStarkBridgeForward.lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_segmented_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_segmented_goldilocks

/-- info: 'Aiur.MultiStarkBridgeForward.lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks

/-- info: 'Aiur.MultiStarkBridgeForward.lowerFullSystemWithPolicy_certified_eval_bounded_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystemWithPolicy_certified_eval_bounded_goldilocks

end Aiur.MultiStarkBridgeForward
