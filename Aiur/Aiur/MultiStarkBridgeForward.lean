import Aiur.MultiStarkBridge
import Aiur.MultiStarkBridgePolicy
import Aiur.Optimized.Grouping.MemoCompleteness
import Aiur.Optimized.ExactCompleteness
import Aiur.Library.U32.Goldilocks

/-!
# Forward Completeness Through `MultiStarkBridge` & Stage-2 LogUp (`S7-03`, Link 3)

Constructs explicit lowered Multi-STARK traces `traces : List (CircuitTrace F)` and
Stage-2 grouped LogUp accumulators `(acc, accInitial, accFinal)` from any accepted
`Grouping.Plan.checkMemo (Erasure.rawROM rom) root wrows = .ok ()`, proving:

1. **Stage-2 Accumulator Witness Existence (`circuitStage2_of_trace`,
   `batch_stage2_of_loweredSystemSatisfied`, `batch_stage2_of_loweredSystemSatisfiedWithPolicy`):**
   For any `LookupGroupPolicy` (`.fftDominance`, `.friAware`, `.friAwareWeighted`), `isZk`,
   `numQueries`, and `segmented : Bool`, any trace family satisfying `LoweredSystemSatisfied` /
   `LoweredSystemSatisfiedWithPolicy` admits explicit Stage-2 accumulators satisfying
   `CircuitStage2Satisfied` on every circuit and closing globally against the public root
   and boundary ledger whenever `(β, γ)` avoid lookup denominators.

2. **Full Lowered Trace Witness Existence (`lowerFullSystem_forward_of_checkMemo`,
   `lowerFullSystemWithPolicy_forward_of_checkMemo`,
   `lowerFullSystemWithPolicy_stage2_forward_of_checkMemo`):**
   From `plan.checkMemo (Erasure.rawROM rom) root wrows = .ok ()` (plus disjoint grouping
   partition, `checkChipEnables`, `FixedTablesCover`, and indexed `WidthROM` capacity `H`),
   constructs function traces (singles + groups), fixed-table traces, and scalar or `K`-lane
   vectorized ROM traces (both `segmented = false` and `segmented = true` with `MEMSEG`
   preamble `[0, H)`) satisfying `LoweredSystemSatisfiedWithPolicy` with
   `totalRows (fnTracesOf callableId plan traces) = wrows.length`.

3. **End-to-End Square 6 → Square 7 Forward Completeness (`generic_exactEvalFn_to_multiStark_forward`,
   `modules_exactEvalFn_to_multiStark_forward`):**
   Composes `Generic.SourceSemantics.ExactEvalFn` / `Modules.Prepared.ExactEvalFn` →
   `Physical.Prepared` → `Optimized.Depth` → `Grouping.Plan.checkMemo` →
   `LoweredSystemSatisfiedWithPolicy` + `CircuitStage2Satisfied`.

4. **Concrete Goldilocks Anti-Vacuity Witnesses:**
   - `sq7_ptrEq_depth_grouped_multistark_nonvacuous`: real Goldilocks `ptr_eq` program
     (`ptrEqFree = false`, heap `[.field 42]`, returns `.ptr .field 0`), certified through
     `Depth`, `Grouping.Plan.checkMemo`, and `LoweredSystemSatisfiedWithPolicy` under
     `LookupGroupPolicy.friAware`, `isZk = true`, `RomLayout.vectorized`, both `segmented = false`
     and `segmented = true`, plus `CircuitStage2Satisfied`.
   - `sq7_recursive_gap_depth_nonvacuous`: real recursive Goldilocks chip with a `.gap`
     slot (`cfg.limbs = [4]`) exercising mixed-radix limb decomposition and `Depth::range4`
     `MapClaim` discharge in `Depth.derivation_complete_structural` +
     `Depth.plan_checkMemo_complete_structural`.
-/

namespace Aiur.MultiStarkBridgeForward

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling (Ledger trimZeros)
open Aiur.Tiling.Bridge (Boolean checkChipEnables boolean_of_checkChipEnables encode encodeRom
  receiveLookup sendLookup memoryLookup receive_tuple send_tuple memory_tuple)
open Aiur.Tiling.Grouped (allChips circuitNames group_row instLedger lowerGroup memberInst
  project mapDomain_list_sum lower_instLedger member_sat project_selector
  packet_active messages_ok lowerGroup_rowLedger instLedger_pairs groupPairs instPairs
  trim_of_words origin_mem)

/-! ## 1. Forward Existence of Stage-2 Grouped LogUp Accumulators -/

section Stage2Forward

variable {F K : Type} [Field F] [DecidableEq F] [Field K]

/-- Evaluated lookup list for row `r` of circuit `c` over extension field `K`. -/
def evalCircuitRowLookups (embed : F →+* K) (β γ : K)
    (c : CompiledCircuit F) (tr : CircuitTrace F) (r : Nat) : List (K × K) :=
  c.lookups.map fun l =>
    evalLookup embed β γ (tr.mainRow r) (tr.nextRow r) (tr.prepRow r)
      (if r = 0 then 1 else 0) (if r + 1 = tr.height then 1 else 0)
      (if r + 1 < tr.height then 1 else 0) l

/-- Chunked lookup list for row `r` of circuit `c`. -/
def evalCircuitRowChunks (embed : F →+* K) (β γ : K)
    (c : CompiledCircuit F) (tr : CircuitTrace F) (r : Nat) : List (List (K × K)) :=
  chunkList c.lookupGroupSize (evalCircuitRowLookups embed β γ c tr r)

/-- Canonical Stage-2 running prefix-sum accumulator matrix for circuit `c` and trace `tr`. -/
def buildStage2Acc (embed : F →+* K) (β γ : K)
    (c : CompiledCircuit F) (tr : CircuitTrace F) (r g : Nat) : K :=
  ((List.range r).map fun r' =>
      ungroupedLogUpSum (evalCircuitRowChunks embed β γ c tr r').flatten).sum +
    ungroupedLogUpSum ((evalCircuitRowChunks embed β γ c tr r).take g).flatten

/-- Every circuit trace whose lookup denominators are nonzero admits explicit Stage-2
accumulators (`buildStage2Acc`, `accInitial = 0`, `accFinal = ledgerLogUpSum ... (circuitLedger c tr)`)
satisfying `CircuitStage2Satisfied`. -/
theorem circuitStage2_of_trace (embed : F →+* K) (β γ : K)
    (c : CompiledCircuit F) (tr : CircuitTrace F)
    (hne : ∀ r < tr.height, ∀ l ∈ c.lookups,
      (evalLookup embed β γ (tr.mainRow r) (tr.nextRow r) (tr.prepRow r)
        (if r = 0 then 1 else 0) (if r + 1 = tr.height then 1 else 0)
        (if r + 1 < tr.height then 1 else 0) l).2 ≠ 0) :
    CircuitStage2Satisfied embed β γ c tr
      (buildStage2Acc embed β γ c tr) 0 (ledgerLogUpSum embed β γ (circuitLedger c tr)) := by
  by_cases hH : tr.height = 0
  · left
    exact ⟨hH, by simp [hH, circuitLedger, ledgerLogUpSum_zero]⟩
  · right
    have hpos : 0 < tr.height := Nat.pos_of_ne_zero hH
    have hrowSum : ∀ r, ungroupedLogUpSum (evalCircuitRowChunks embed β γ c tr r).flatten =
        ledgerLogUpSum embed β γ (circuitRowLedger c tr r) := by
      intro r
      unfold evalCircuitRowChunks evalCircuitRowLookups
      rw [chunkList_flatten]
      exact row_ungroupedLogUpSum_eq_ledger embed β γ c tr r
    have htotal : ledgerLogUpSum embed β γ (circuitLedger c tr) =
        ((List.range tr.height).map fun r' =>
          ungroupedLogUpSum (evalCircuitRowChunks embed β γ c tr r').flatten).sum := by
      unfold circuitLedger
      rw [ledgerLogUpSum_list_sum, List.map_map]
      congr 1
      apply List.map_congr_left
      intro r _
      exact (hrowSum r).symm
    refine ⟨⟨hpos, ?_⟩, hne⟩
    intro r hr
    set chunks := evalCircuitRowChunks embed β γ c tr r
    have hacc0 : ∀ m, buildStage2Acc embed β γ c tr m 0 =
        ((List.range m).map fun r' =>
          ungroupedLogUpSum (evalCircuitRowChunks embed β γ c tr r').flatten).sum := by
      intro m
      simp [buildStage2Acc, ungroupedLogUpSum]
    have hnextPlusInj :
        buildStage2Acc embed β γ c tr ((r + 1) % tr.height) 0 +
          (if r + 1 = tr.height then ledgerLogUpSum embed β γ (circuitLedger c tr) - 0 else 0) =
        ((List.range r).map fun r' =>
          ungroupedLogUpSum (evalCircuitRowChunks embed β γ c tr r').flatten).sum +
          ungroupedLogUpSum chunks.flatten := by
      by_cases hlast : r + 1 = tr.height
      · rw [hlast, Nat.mod_self, hacc0 0]
        simp only [List.range_zero, List.map_nil, List.sum_nil, zero_add, ↓reduceIte, sub_zero,
          htotal]
        rw [← hlast, List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton]
      · have hlt : r + 1 < tr.height := by omega
        rw [Nat.mod_eq_of_lt hlt, hacc0 (r + 1), if_neg hlast, add_zero,
          List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    unfold RowLogUpSatisfied
    change if chunks.isEmpty then _ else _
    by_cases hemp : chunks.isEmpty = true
    · simp only [hemp, ↓reduceIte]
      have hnil : chunks = [] := by
        cases h : chunks with
        | nil => rfl
        | cons _ _ => simp [h] at hemp
      have hflat0 : ungroupedLogUpSum chunks.flatten = 0 := by
        simp [hnil, ungroupedLogUpSum]
      rw [hacc0 r]
      have hsub := hnextPlusInj
      rw [hflat0, add_zero] at hsub
      linear_combination hsub
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      intro g hg
      change g < chunks.length at hg
      have hneChunk : ∀ t ∈ chunks[g]'hg, t.2 ≠ 0 := by
        intro t ht
        have hflat : t ∈ chunks.flatten := List.mem_flatten.mpr ⟨chunks[g]'hg, List.getElem_mem hg, ht⟩
        unfold chunks evalCircuitRowChunks evalCircuitRowLookups at hflat
        rw [chunkList_flatten] at hflat
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hflat
        exact hne r hr l hl
      change chunkDenom (chunks[g]'hg) *
          ((if g + 1 < chunks.length then
              buildStage2Acc embed β γ c tr r (g + 1)
            else
              buildStage2Acc embed β γ c tr ((r + 1) % tr.height) 0 +
                if r + 1 = tr.height then ledgerLogUpSum embed β γ (circuitLedger c tr) - 0 else 0) -
            buildStage2Acc embed β γ c tr r g) -
          chunkNumeratorPrefixSuffix (chunks[g]'hg) = 0
      rw [chunk_constraint_iff_sum_inv hneChunk]
      by_cases hglt : g + 1 < chunks.length
      · simp only [hglt, ↓reduceIte]
        have htake : (chunks.take (g + 1)).flatten = (chunks.take g).flatten ++ chunks[g]'hg := by
          rw [List.take_succ_eq_append_getElem hg, List.flatten_append, List.flatten_singleton]
        unfold buildStage2Acc
        change (_ + ungroupedLogUpSum (chunks.take (g + 1)).flatten) -
            (_ + ungroupedLogUpSum (chunks.take g).flatten) = _
        rw [htake, ungroupedLogUpSum_append]
        ring
      · simp only [hglt, ↓reduceIte]
        have hgEnd : g + 1 = chunks.length := by omega
        have htake : chunks.flatten = (chunks.take g).flatten ++ chunks[g]'hg := by
          have h1 := List.take_succ_eq_append_getElem hg
          rw [hgEnd, List.take_length] at h1
          exact (congrArg List.flatten h1).trans (by rw [List.flatten_append, List.flatten_singleton])
        rw [hnextPlusInj]
        unfold buildStage2Acc
        change (_ + ungroupedLogUpSum chunks.flatten) -
            (_ + ungroupedLogUpSum (chunks.take g).flatten) = _
        rw [htake, ungroupedLogUpSum_append]
        ring

/-- **Batch Stage-2 Forward Existence (`LoweredSystemSatisfied` → `CircuitStage2Satisfied` + `hclose`):**
Given any `LoweredSystemSatisfied` trace family and challenges `(β, γ)` avoiding all
lookup denominators, constructs `(acc, accInitial, accFinal)` satisfying `CircuitStage2Satisfied`
on every circuit and closing globally against the root and boundary ledger. -/
theorem batch_stage2_of_loweredSystemSatisfied (embed : F →+* K) (β γ : K)
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (root : Circuit.Message F) (boundaryLedger : Ledger F)
    (traces : List (CircuitTrace F))
    (hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup segmented
      extDegree romLayout root boundaryLedger traces)
    (hne : ∀ (i : Nat)
      (hi : i < (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented
        extDegree romLayout).length),
      let c := (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented
        extDegree romLayout)[i]'hi
      let tr := traces[i]'(hsat.airOk.length_eq.symm ▸ hi)
      ∀ r < tr.height, ∀ l ∈ c.lookups,
        (evalLookup embed β γ (tr.mainRow r) (tr.nextRow r) (tr.prepRow r)
          (if r = 0 then 1 else 0) (if r + 1 = tr.height then 1 else 0)
          (if r + 1 < tr.height then 1 else 0) l).2 ≠ 0) :
    let circuits := lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented
      extDegree romLayout
    ∃ (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K),
      (∀ (i : Nat) (hi : i < circuits.length),
        CircuitStage2Satisfied embed β γ (circuits[i]'hi) (traces[i]'(hsat.airOk.length_eq.symm ▸ hi))
          (acc i) (accInitial i) (accFinal i)) ∧
      ((List.range circuits.length).map fun i => accFinal i - accInitial i).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ +
        ledgerLogUpSum embed β γ boundaryLedger = 0 := by
  dsimp only
  set circuits := lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented
    extDegree romLayout
  have hlen : traces.length = circuits.length := hsat.airOk.length_eq.symm
  let acc : Nat → Nat → Nat → K := fun i =>
    if hi : i < circuits.length then
      buildStage2Acc embed β γ (circuits[i]'hi) (traces[i]'(hlen ▸ hi))
    else fun _ _ => 0
  let accInitial : Nat → K := fun _ => 0
  let accFinal : Nat → K := fun i =>
    if hi : i < circuits.length then
      ledgerLogUpSum embed β γ (circuitLedger (circuits[i]'hi) (traces[i]'(hlen ▸ hi)))
    else 0
  refine ⟨acc, accInitial, accFinal, ?_, ?_⟩
  · intro i hi
    have hi' : i < circuits.length := hi
    dsimp only [acc, accInitial, accFinal]
    rw [dif_pos hi', dif_pos hi']
    exact circuitStage2_of_trace embed β γ (circuits[i]'hi') (traces[i]'(hlen ▸ hi')) (hne i hi')
  · have hzero : ledgerLogUpSum embed β γ
        (Finsupp.mapDomain trimZeros
          ((List.zipWith circuitLedger circuits traces).sum +
            Finsupp.single (encode callableId root) 1 + boundaryLedger)) = 0 := by
      rw [hsat.logupBalanced, ledgerLogUpSum_zero]
    rw [ledgerLogUpSum_mapDomain_trimZeros, ledgerLogUpSum_add, ledgerLogUpSum_add,
      ledgerLogUpSum_single, map_one, one_mul, ledgerLogUpSum_list_sum] at hzero
    have hzip :
        ((List.range circuits.length).map fun i => accFinal i - accInitial i) =
        (List.zipWith circuitLedger circuits traces).map (ledgerLogUpSum embed β γ) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        have hi : i < circuits.length := by simpa using hi1
        simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith,
          accFinal, accInitial, hi, ↓reduceDIte, sub_zero]
    rw [hzip]
    exact hzero

/-- **Policy-Aware Batch Stage-2 Forward Existence (`LoweredSystemSatisfiedWithPolicy` →
`CircuitStage2Satisfied` + `hclose`):**
Works for ANY `LookupGroupPolicy` (`.fftDominance`, `.friAware`, `.friAwareWeighted`),
`isZk`, `numQueries`, and `segmented : Bool`. -/
theorem batch_stage2_of_loweredSystemSatisfiedWithPolicy (embed : F →+* K) (β γ : K)
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (root : Circuit.Message F) (boundaryLedger : Ledger F)
    (traces : List (CircuitTrace F))
    (hsat : LoweredSystemSatisfiedWithPolicy callableId plan fixedMaps romWidths logBlowup segmented
      extDegree romLayout isZk numQueries policy root boundaryLedger traces)
    (hne : ∀ (i : Nat)
      (hi : i < (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup segmented
        extDegree romLayout isZk numQueries policy).length),
      let c := (lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup segmented
        extDegree romLayout isZk numQueries policy)[i]'hi
      let tr := traces[i]'(hsat.airOk.length_eq.symm ▸ hi)
      ∀ r < tr.height, ∀ l ∈ c.lookups,
        (evalLookup embed β γ (tr.mainRow r) (tr.nextRow r) (tr.prepRow r)
          (if r = 0 then 1 else 0) (if r + 1 = tr.height then 1 else 0)
          (if r + 1 < tr.height then 1 else 0) l).2 ≠ 0) :
    let circuits := lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup
      segmented extDegree romLayout isZk numQueries policy
    ∃ (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K),
      (∀ (i : Nat) (hi : i < circuits.length),
        CircuitStage2Satisfied embed β γ (circuits[i]'hi) (traces[i]'(hsat.airOk.length_eq.symm ▸ hi))
          (acc i) (accInitial i) (accFinal i)) ∧
      ((List.range circuits.length).map fun i => accFinal i - accInitial i).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ +
        ledgerLogUpSum embed β γ boundaryLedger = 0 := by
  dsimp only
  set circuits := lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup
    segmented extDegree romLayout isZk numQueries policy
  have hlen : traces.length = circuits.length := hsat.airOk.length_eq.symm
  let acc : Nat → Nat → Nat → K := fun i =>
    if hi : i < circuits.length then
      buildStage2Acc embed β γ (circuits[i]'hi) (traces[i]'(hlen ▸ hi))
    else fun _ _ => 0
  let accInitial : Nat → K := fun _ => 0
  let accFinal : Nat → K := fun i =>
    if hi : i < circuits.length then
      ledgerLogUpSum embed β γ (circuitLedger (circuits[i]'hi) (traces[i]'(hlen ▸ hi)))
    else 0
  refine ⟨acc, accInitial, accFinal, ?_, ?_⟩
  · intro i hi
    have hi' : i < circuits.length := hi
    dsimp only [acc, accInitial, accFinal]
    rw [dif_pos hi', dif_pos hi']
    exact circuitStage2_of_trace embed β γ (circuits[i]'hi') (traces[i]'(hlen ▸ hi')) (hne i hi')
  · have hzero : ledgerLogUpSum embed β γ
        (Finsupp.mapDomain trimZeros
          ((List.zipWith circuitLedger circuits traces).sum +
            Finsupp.single (encode callableId root) 1 + boundaryLedger)) = 0 := by
      rw [hsat.logupBalanced, ledgerLogUpSum_zero]
    rw [ledgerLogUpSum_mapDomain_trimZeros, ledgerLogUpSum_add, ledgerLogUpSum_add,
      ledgerLogUpSum_single, map_one, one_mul, ledgerLogUpSum_list_sum] at hzero
    have hzip :
        ((List.range circuits.length).map fun i => accFinal i - accInitial i) =
        (List.zipWith circuitLedger circuits traces).map (ledgerLogUpSum embed β γ) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        have hi : i < circuits.length := by simpa using hi1
        simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith,
          accFinal, accInitial, hi, ↓reduceDIte, sub_zero]
    rw [hzip]
    exact hzero

end Stage2Forward

/-! ## 2. Forward Lowered Trace Construction (`checkMemo` → `LoweredSystemSatisfiedWithPolicy`) -/

section TraceConstruction

variable {F : Type} [Field F] [DecidableEq F]

/-- Clean disjointness invariant for a `Grouping.Plan` partition (automatically satisfied by
`Grouping.preparePlan` when groups cover disjoint non-empty subsets of `source.chips`). -/
def PlanDisjoint {source : Circuit.System F} {id : String → Except String Nat}
    (plan : Grouping.Plan source id) : Prop :=
  (∀ c ∈ plan.singles, ∀ p ∈ plan.groups, c.name ∉ p.sources.map Chip.name) ∧
  (∀ p₁ ∈ plan.groups, ∀ p₂ ∈ plan.groups, p₁ ≠ p₂ →
    ∀ c ∈ p₁.sources, c.name ∉ p₂.sources.map Chip.name) ∧
  (∀ p ∈ plan.groups, p.sources ≠ [])

/-- Trivial `PlanDisjoint` for any ungrouped plan (`plan.groups = []`). -/
theorem planDisjoint_of_groups_nil {source : Circuit.System F} {id : String → Except String Nat}
    (plan : Grouping.Plan source id) (h : plan.groups = []) : PlanDisjoint plan := by
  refine ⟨fun _ _ p hp => by simp [h] at hp,
    fun p₁ hp₁ => by simp [h] at hp₁,
    fun p hp => by simp [h] at hp⟩

/-- Preprocessed fixed-table coverage (exact forward dual of `FixedTablesValid`):
every non-empty lowered fixed-table circuit has valid preprocessed rows, and every static
`source.MapClaim` appears at some `(ti, r, li)` in `lowerFixedTables`. -/
structure FixedTablesCover (source : Circuit.System F) (callableId : String → Nat)
    (fixedMaps : List FixedMapMeta) (logBlowup : Nat) where
  prepHeight : Nat → Nat
  prepRow : Nat → Nat → Nat → F
  valid : FixedTablesValid source callableId (lowerFixedTables (F := F) fixedMaps logBlowup)
    ((lowerFixedTables (F := F) fixedMaps logBlowup).zipIdx.map fun (_, i) =>
      ⟨prepHeight i, fun _ _ => 0, prepRow i⟩)
  covers : ∀ q : Message F, source.MapClaim q →
    ∃ (ti : Nat) (hti : ti < (lowerFixedTables (F := F) fixedMaps logBlowup).length)
      (r : Nat) (_ : r < prepHeight ti)
      (li : Nat) (hli : li < ((lowerFixedTables (F := F) fixedMaps logBlowup)[ti]'hti).lookups.length),
      0 < ((lowerFixedTables (F := F) fixedMaps logBlowup)[ti]'hti).preprocessed.height ∧
      (((lowerFixedTables (F := F) fixedMaps logBlowup)[ti]'hti).lookups[li]'hli).args.map
        (CircuitTrace.evalExpr ⟨prepHeight ti, fun _ _ => 0, prepRow ti⟩ r) =
        encode callableId q

/-- Trivial `FixedTablesCover` when a system has no fixed maps (`source.maps = []`, `fixedMaps = []`). -/
def FixedTablesCover.empty {source : Circuit.System F} (callableId : String → Nat)
    (logBlowup : Nat) (hnoMaps : source.maps = []) :
    FixedTablesCover source callableId [] logBlowup where
  prepHeight := fun _ => 0
  prepRow := fun _ _ _ => 0
  valid := by simp [FixedTablesValid, lowerFixedTables, groupFixedMaps]
  covers := fun q hq => by
    simp [System.MapClaim, System.mapClaims, hnoMaps] at hq

/-- Indexed address-space contract for a `WidthROM F` over width buckets `romWidths` and
contiguous address range `[0, H)`. Automatically satisfied by
`WidthROM.ofHeapEncode heap (fun i => (i : F)) enums` with `H = heap.length` whenever
`heap.length < p`. -/
structure RomIndexedAt (rom : WidthROM F) (romWidths : List Nat) (H : Nat) : Prop where
  widthsNodup : romWidths.Nodup
  widthsCover : ∀ p ∈ rom.entries, p.2.length ∈ romWidths
  addrInRange : ∀ p ∈ rom.entries, ∃ idx < H, p.1 = (idx : F)
  addrInj : ∀ i j, i < H → j < H → (i : F) = (j : F) → i = j

/-- Canonical `MEMSEG` boundary ledger for `segmented : Bool` and indexed ROM address range `[0, H)`. -/
noncomputable def romBoundaryLedger (romWidths : List Nat) (H : Nat) (segmented : Bool) : Ledger F :=
  if segmented then memsegPreambleLedger romWidths (fun _ => if H = 0 then [] else [(0, H)]) else 0

theorem romBoundaryLedger_ok (romWidths : List Nat) (H : Nat) (segmented : Bool) :
    ∀ t, romBoundaryLedger (F := F) romWidths H segmented t ≠ 0 → t.head? = some (memsegTag : F) := by
  intro t ht
  unfold romBoundaryLedger at ht
  cases segmented
  · simp at ht
  · simp only [↓reduceIte] at ht
    exact memsegPreambleLedger_head romWidths _ t ht

/-! ### 2a. Partition-Sum Reindexing & List Helpers -/

private theorem forall₂_iff_getElem {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} :
    List.Forall₂ R xs ys ↔
      xs.length = ys.length ∧ ∀ (i : Nat) (hi1 : i < xs.length) (hi2 : i < ys.length),
        R (xs[i]'hi1) (ys[i]'hi2) := by
  constructor
  · intro h
    refine ⟨h.length_eq, fun i hi1 hi2 => ?_⟩
    induction h generalizing i with
    | nil => cases hi1
    | cons hab _ ih =>
        cases i with
        | zero => exact hab
        | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)
  · rintro ⟨hlen, hget⟩
    induction xs generalizing ys with
    | nil =>
        cases ys with
        | nil => exact List.Forall₂.nil
        | cons _ _ => simp at hlen
    | cons x xs' ih =>
        cases ys with
        | nil => simp at hlen
        | cons y ys' =>
            exact List.Forall₂.cons (hget 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
              (ih (by simpa using hlen) (fun j hj1 hj2 =>
                hget (j + 1) (Nat.succ_lt_succ hj1) (Nat.succ_lt_succ hj2)))

private theorem sum_filter_length {α β : Type} [DecidableEq β]
    (f : α → β) (xs : List α) (ys : List β)
    (hnd : ys.Nodup) (hcov : ∀ x ∈ xs, f x ∈ ys) :
    (ys.map fun y => (xs.filter fun x => decide (f x = y)).length).sum = xs.length := by
  induction xs with
  | nil =>
      simp only [List.filter_nil, List.length_nil]
      induction ys with
      | nil => rfl
      | cons _ rest ih => simp [ih]
  | cons x rest ih =>
      have hxIn : f x ∈ ys := hcov x List.mem_cons_self
      have hrest := ih (fun a ha => hcov a (List.mem_cons_of_mem _ ha))
      have hstep : ∀ (zs : List β), zs.Nodup → f x ∈ zs →
          (zs.map fun y => ((x :: rest).filter fun a => decide (f a = y)).length).sum =
            (zs.map fun y => (rest.filter fun a => decide (f a = y)).length).sum + 1 := by
        intro zs
        induction zs with
        | nil => intro _ h; cases h
        | cons z zs' ihZ =>
            intro hndZ hmemZ
            obtain ⟨hnotIn, hndZ'⟩ := List.nodup_cons.mp hndZ
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hmemZ with hEq | hInTail
            · subst hEq
              simp only [List.filter_cons, decide_true, ↓reduceIte, List.length_cons]
              have htailEq :
                  (zs'.map fun y => ((if decide (f x = y) = true then
                      x :: rest.filter (fun a => decide (f a = y))
                    else rest.filter (fun a => decide (f a = y))).length)) =
                  (zs'.map fun y => (rest.filter fun a => decide (f a = y)).length) := by
                apply List.map_congr_left
                intro y hy
                have hne : f x ≠ y := fun h => hnotIn (h ▸ hy)
                simp [hne]
              rw [htailEq]; omega
            · have hne : f x ≠ z := fun h => hnotIn (h ▸ hInTail)
              have hdec : decide (f x = z) = false := decide_eq_false hne
              have hhead : ((x :: rest).filter fun a => decide (f a = z)) =
                  (rest.filter fun a => decide (f a = z)) := by
                simp [List.filter_cons, hdec]
              rw [hhead, ihZ hndZ' hInTail]; omega
      rw [hstep ys hnd hxIn, hrest]
      rfl

private theorem sum_filter_ledger {α β : Type} [DecidableEq β]
    (f : α → β) (g : α → Ledger F) (xs : List α) (ys : List β)
    (hnd : ys.Nodup) (hcov : ∀ x ∈ xs, f x ∈ ys) :
    (ys.map fun y => ((xs.filter fun x => decide (f x = y)).map g).sum).sum =
      (xs.map g).sum := by
  induction xs with
  | nil =>
      simp only [List.filter_nil, List.map_nil, List.sum_nil]
      induction ys with
      | nil => rfl
      | cons _ rest ih => simp [ih]
  | cons x rest ih =>
      have hxIn : f x ∈ ys := hcov x List.mem_cons_self
      have hrest := ih (fun a ha => hcov a (List.mem_cons_of_mem _ ha))
      have hstep : ∀ (zs : List β), zs.Nodup → f x ∈ zs →
          (zs.map fun y => (((x :: rest).filter fun a => decide (f a = y)).map g).sum).sum =
            g x + (zs.map fun y => ((rest.filter fun a => decide (f a = y)).map g).sum).sum := by
        intro zs
        induction zs with
        | nil => intro _ h; cases h
        | cons z zs' ihZ =>
            intro hndZ hmemZ
            obtain ⟨hnotIn, hndZ'⟩ := List.nodup_cons.mp hndZ
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hmemZ with hEq | hInTail
            · subst hEq
              simp only [List.filter_cons, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
              have htailEq :
                  (zs'.map fun y => (((if decide (f x = y) = true then
                      x :: rest.filter (fun a => decide (f a = y))
                    else rest.filter (fun a => decide (f a = y))).map g).sum)) =
                  (zs'.map fun y => ((rest.filter fun a => decide (f a = y)).map g).sum) := by
                apply List.map_congr_left
                intro y hy
                have hne : f x ≠ y := fun h => hnotIn (h ▸ hy)
                simp [hne]
              rw [htailEq, add_assoc]
            · have hne : f x ≠ z := fun h => hnotIn (h ▸ hInTail)
              have hdec : decide (f x = z) = false := decide_eq_false hne
              have hhead : ((x :: rest).filter fun a => decide (f a = z)) =
                  (rest.filter fun a => decide (f a = z)) := by
                simp [List.filter_cons, hdec]
              rw [hhead, ihZ hndZ' hInTail]
              abel
      rw [hstep ys hnd hxIn, hrest]
      simp

private theorem sum_range_map_eq_map {α : Type} (xs : List α) (g : α → Ledger F) :
    ((List.range xs.length).map fun i =>
      if h : i < xs.length then g (xs[i]'h) else 0).sum = (xs.map g).sum := by
  have hEq : ((List.range xs.length).map fun i => if h : i < xs.length then g (xs[i]'h) else 0) =
      xs.map g := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      have hi : i < xs.length := by simpa using hi2
      simp [hi]
  rw [hEq]

private theorem zipWith_append_eq {α β γ : Type} (f : α → β → γ)
    {as₁ as₂ : List α} {bs₁ bs₂ : List β} (hlen : as₁.length = bs₁.length) :
    List.zipWith f (as₁ ++ as₂) (bs₁ ++ bs₂) =
      List.zipWith f as₁ bs₁ ++ List.zipWith f as₂ bs₂ := by
  induction as₁ generalizing bs₁ with
  | nil =>
      cases bs₁ with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons a as₁' ih =>
      cases bs₁ with
      | nil => simp at hlen
      | cons b bs₁' =>
          simp only [List.cons_append, List.zipWith_cons_cons]
          congr 1
          exact ih (by simpa using hlen)

private theorem forall₂_append_of {α β : Type} {R : α → β → Prop}
    {as₁ as₂ : List α} {bs₁ bs₂ : List β}
    (h1 : List.Forall₂ R as₁ bs₁) (h2 : List.Forall₂ R as₂ bs₂) :
    List.Forall₂ R (as₁ ++ as₂) (bs₁ ++ bs₂) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact List.Forall₂.cons hab ih

private theorem ledger_list_sum_neg {α : Type} (xs : List α) (g : α → Ledger F) :
    (xs.map fun x => -(g x)).sum = -(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      abel

private theorem single_neg_one_const_sum {α : Type} (k : List F) (xs : List α) :
    (xs.map fun _ => Finsupp.single k (-1 : F)).sum = Finsupp.single k (-(xs.length : F)) := by
  induction xs with
  | nil => simp
  | cons _ rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        ih, ← Finsupp.single_add]
      congr 1; ring

private theorem mapDomain_pairsLedger_aux (xs : List (List F × F)) :
    Finsupp.mapDomain trimZeros (Aiur.Tiling.Grouped.pairsLedger xs) =
      (xs.map fun p => Finsupp.single (trimZeros p.1) p.2).sum := by
  unfold Aiur.Tiling.Grouped.pairsLedger
  rw [mapDomain_list_sum]
  congr 1
  apply List.map_congr_left
  intro p _
  exact Finsupp.mapDomain_single

private theorem list_map_sum_range_aux {α M : Type} [AddCommMonoid M]
    (xs : List α) (d : α) (f : α → M) :
    ((List.range xs.length).map fun k => f (xs.getD k d)).sum = (xs.map f).sum := by
  have h : (List.range xs.length).map (fun k => f (xs.getD k d)) = xs.map f := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      have hi : i < xs.length := by simpa using hi2
      simp [hi]
  rw [h]

private theorem list_sum_eq_single_aux {α M : Type} [AddCommMonoid M]
    {xs : List α} {k : α} {f : α → M}
    (hnd : xs.Nodup) (hk : k ∈ xs) (hzero : ∀ z ∈ xs, z ≠ k → f z = 0) :
    (xs.map f).sum = f k := by
  induction xs with
  | nil => cases hk
  | cons x rest ih =>
      obtain ⟨hxNot, hndR⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hk with rfl | hkR
      · have hrest : (rest.map f).sum = 0 := by
          apply List.sum_eq_zero
          intro v hv
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
          exact hzero z (List.mem_cons_of_mem _ hz) (fun heq => hxNot (heq ▸ hz))
        rw [hrest, add_zero]
      · have hne : x ≠ k := fun heq => hxNot (heq ▸ hkR)
        rw [hzero x List.mem_cons_self hne, zero_add]
        exact ih hndR hkR (fun z hz => hzero z (List.mem_cons_of_mem _ hz))

private theorem sum_buckets_aux {M : Type} [AddCommMonoid M] (slotMap : Array Nat)
    (n m : Nat) (hbound : ∀ k < n, Grouping.slotOf slotMap k < m) (f : Nat → M) :
    ((List.range m).map fun s => ((Grouping.bucketOf slotMap n s).map f).sum).sum =
      ((List.range n).map f).sum := by
  induction n with
  | zero =>
      simp only [Grouping.bucketOf, List.range_zero, List.filter_nil, List.map_nil, List.sum_nil]
      apply List.sum_eq_zero
      intro v hv
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
      rfl
  | succ k ih =>
      have hkLt : Grouping.slotOf slotMap k < m := hbound k (Nat.lt_succ_self k)
      have ih' := ih (fun j hj => hbound j (Nat.lt_succ_of_lt hj))
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        ← ih']
      have hsplit : ∀ (xs : List Nat), xs.Nodup → Grouping.slotOf slotMap k ∈ xs →
          (xs.map fun s => ((Grouping.bucketOf slotMap (k + 1) s).map f).sum).sum =
            (xs.map fun s => ((Grouping.bucketOf slotMap k s).map f).sum).sum + f k := by
        intro xs
        induction xs with
        | nil => intro _ h; cases h
        | cons s rest ihX =>
            intro hnd hmem
            obtain ⟨hsNot, hndR⟩ := List.nodup_cons.mp hnd
            simp only [List.map_cons, List.sum_cons]
            have hstepOne : ∀ t, Grouping.bucketOf slotMap (k + 1) t =
                Grouping.bucketOf slotMap k t ++
                  if Grouping.slotOf slotMap k = t then [k] else [] := by
              intro t
              simp only [Grouping.bucketOf, List.range_succ, List.filter_append, List.filter_cons,
                List.filter_nil, beq_iff_eq]
            rcases List.mem_cons.mp hmem with hEq | hInR
            · rw [hstepOne s, if_pos hEq, List.map_append, List.map_singleton,
                List.sum_append, List.sum_singleton]
              have hrest : (rest.map fun t => ((Grouping.bucketOf slotMap (k + 1) t).map f).sum) =
                  (rest.map fun t => ((Grouping.bucketOf slotMap k t).map f).sum) := by
                apply List.map_congr_left
                intro t ht
                have hne : Grouping.slotOf slotMap k ≠ t := fun h => hsNot (hEq ▸ h ▸ ht)
                rw [hstepOne t, if_neg hne, List.append_nil]
              rw [hrest]
              ac_rfl
            · have hne : Grouping.slotOf slotMap k ≠ s := fun h => hsNot (h ▸ hInR)
              rw [hstepOne s, if_neg hne, List.append_nil, ihX hndR hInR]
              ac_rfl
      exact hsplit (List.range m) List.nodup_range (List.mem_range.mpr hkLt)

/-- Active-row specialization of `Aiur.Tiling.Grouped.group_row`: when `g.activation.denote a = 1`
and `a m.selector = 1`, the trimmed group row ledger equals the trimmed virtual `instLedger`
of `memberInst g m a` directly (without a vacuous zero disjunct). -/
private theorem group_row_active {sources : List (Chip F)} {id : String → Except String Nat}
    (idOf : String → Nat) (idOk : ∀ x n, id x = .ok n → n = idOf x)
    (checked : Grouping.Checked sources id) {m : Grouping.Member F}
    (hm : m ∈ checked.layout.members) {a : Var → F}
    (valid : Scalar.Circuit.Satisfies checked.layout.constraints a)
    (on : checked.layout.activation.denote a = 1) (active : a m.selector = 1) :
    Finsupp.mapDomain trimZeros ((lowerGroup checked.layout).rowLedger a) =
      Finsupp.mapDomain trimZeros (instLedger idOf (memberInst checked.layout m a)) := by
  set g := checked.layout
  obtain ⟨_, provided, required, msgs, same⟩ := packet_active checked m hm a valid on active
  obtain ⟨recv, reqs⟩ := messages_ok idOf idOk msgs
  have sel : project m a m.origin.numVars = 1 := by rw [project_selector checked hm]; exact active
  rw [lowerGroup_rowLedger, instLedger_pairs, mapDomain_pairsLedger_aux, mapDomain_pairsLedger_aux]
  simp only [groupPairs, instPairs, memberInst, List.map_cons, List.sum_cons]
  congr 1
  · rw [trim_of_words same.1, recv, ← receive_tuple idOf m.origin 0]
    rfl
  · have target : (Activation.compile m.origin).sends.map
          (fun s => (encode idOf (s.message (project m a)), s.enable.denote (project m a))) ++
        (Activation.compile m.origin).memory.map (fun mem =>
          (encodeRom (mem.address.denote (project m a),
            mem.value.map (Circuit.ArithExpr.denote (project m a))), mem.enable.denote (project m a))) =
        required.map fun l => (l.args.map (·.denote (project m a)), l.enable.denote (project m a)) := by
      have := congrArg (List.map fun x : Scalar.Circuit.ArithExpr F × List (Scalar.Circuit.ArithExpr F) =>
        (x.2.map (·.denote (project m a)), x.1.denote (project m a))) reqs
      simp only [List.map_map, Function.comp_def, List.map_append] at this
      rw [this]
      simp only [Activation.compile, List.map_map, Function.comp_def]
      congr 1
      · apply List.map_congr_left; intro s _
        refine Prod.ext ?_ ?_
        · show encode idOf ((Activation.send m.origin.numVars s).message (project m a)) =
            (sendLookup idOf s).tuple (project m a)
          rw [send_tuple]; rfl
        · exact Activation.polynomial_active _ _ _ sel
      · apply List.map_congr_left; intro mem _
        refine Prod.ext ?_ ?_
        · show encodeRom ((mem.address.denote (project m a)),
              mem.value.map (Circuit.ArithExpr.denote (project m a))) =
            (memoryLookup mem).tuple (project m a)
          rw [memory_tuple]
        · exact Activation.polynomial_active _ _ _ sel
    rw [target, List.map_map, List.map_map]
    simp only [Function.comp_def]
    rw [← list_map_sum_range_aux g.sends ⟨.const 0, []⟩
          (fun s => Finsupp.single (trimZeros (s.args.map (·.denote a))) (s.enable.denote a))]
    rw [← list_map_sum_range_aux required ⟨.const 0, []⟩
          (fun l => Finsupp.single (trimZeros (l.args.map (·.denote (project m a))))
            (l.enable.denote (project m a)))]
    rw [← sum_buckets_aux m.slotMap required.length g.sends.length same.2.1]
    congr 1
    apply List.map_congr_left
    intro s _
    have hs := same.2.2 s
    have hnd : (Grouping.bucketOf m.slotMap required.length s).Nodup :=
      List.Nodup.filter _ List.nodup_range
    dsimp only at hs
    generalize hB : Grouping.bucketOf m.slotMap required.length s = B at hs hnd ⊢
    change Finsupp.single (trimZeros ((g.slot s).args.map (·.denote a))) ((g.slot s).enable.denote a) =
      (B.map fun k => Finsupp.single
        (trimZeros ((Grouping.lookupAt required k).args.map (·.denote (project m a))))
        ((Grouping.lookupAt required k).enable.denote (project m a))).sum
    cases B with
    | nil =>
        dsimp only at hs
        simp [g, hs.1]
    | cons k1 rest =>
        cases rest with
        | nil =>
            dsimp only at hs
            simp only [List.map_singleton, List.sum_singleton]
            rw [show (g.slot s).enable.denote a = (Grouping.lookupAt required k1).enable.denote (project m a) from hs.1,
              trim_of_words hs.2]
            rfl
        | cons k2 tail =>
            dsimp only at hs
            rcases hs with ⟨hen0, _, hall0⟩ | ⟨k, hk, hk1, hrest0, hen1, hargs⟩
            · rw [show (g.slot s).enable.denote a = 0 from hen0, Finsupp.single_zero]
              symm
              apply List.sum_eq_zero
              intro x hx
              obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hx
              rw [show (Grouping.lookupAt required k').enable.denote (project m a) = 0 from hall0 k' hk']
              exact Finsupp.single_zero _
            · rw [list_sum_eq_single_aux hnd hk (fun k' hk' hne => by
                rw [show (Grouping.lookupAt required k').enable.denote (project m a) = 0 from
                  hrest0 k' hk' hne]
                exact Finsupp.single_zero _)]
              rw [show (g.slot s).enable.denote a = 1 from hen1,
                show (Grouping.lookupAt required k).enable.denote (project m a) = 1 from hk1,
                trim_of_words hargs]
              rfl

/-! ### 2b. Function-Circuit Partition & Trace Construction -/

private theorem member_names_eq_sources {sources : List (Chip F)} {id : String → Except String Nat}
    (checked : Grouping.Checked sources id) :
    checked.layout.members.map Member.name = sources.map Chip.name := by
  have h := congrArg (List.map Chip.name) checked.certificate.sources_eq
  rw [← h, List.map_map]
  exact List.map_congr_left (fun m hm => checked.certificate.names m hm)

private theorem lowerPlanFunctionsOrdered_names_nodup_and_mem
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (hwf : source.WellFormed) (names : (circuitNames plan).Nodup)
    (hdisj : PlanDisjoint plan) :
    ((lowerPlanFunctionsOrdered callableId plan).map CircuitInput.name).Nodup ∧
    (∀ c ∈ plan.singles,
      lowerSingleChip callableId (Activation.compile c) c.numVars ∈
        lowerPlanFunctionsOrdered callableId plan) ∧
    (∀ p ∈ plan.groups,
      lowerGroupLayout p.checked.layout ∈ lowerPlanFunctionsOrdered callableId plan) := by
  let step : (List String × List (CircuitInput F)) → Chip F → (List String × List (CircuitInput F)) :=
    fun (emittedGroups, out) chip =>
      match plan.groups.find? fun p => p.checked.layout.members.any (·.name == chip.name) with
      | some p =>
          let gname := p.checked.layout.name
          if emittedGroups.contains gname then (emittedGroups, out)
          else (gname :: emittedGroups, out ++ [lowerGroupLayout p.checked.layout])
      | none =>
          (emittedGroups, out ++ [lowerSingleChip callableId (Activation.compile chip) chip.numVars])
  obtain ⟨_, hndGroups, hdisjSG⟩ := List.nodup_append.mp names
  have hfindSingle : ∀ c ∈ plan.singles,
      plan.groups.find? (fun p => p.checked.layout.members.any (·.name == c.name)) = none := by
    intro c hc
    apply List.find?_eq_none.mpr
    intro p hp hany
    obtain ⟨m, hm, hmn⟩ := List.any_eq_true.mp hany
    have hnameEq : m.name = c.name := beq_iff_eq.mp hmn
    have hmem : c.name ∈ p.sources.map Chip.name := by
      rw [← member_names_eq_sources p.checked, ← hnameEq]
      exact List.mem_map.mpr ⟨m, hm, rfl⟩
    exact hdisj.1 c hc p hp hmem
  have hfindGroup : ∀ p ∈ plan.groups, ∀ c ∈ p.sources,
      plan.groups.find? (fun q => q.checked.layout.members.any (·.name == c.name)) = some p := by
    intro p hp c hc
    have hmemP : c.name ∈ p.checked.layout.members.map Member.name := by
      rw [member_names_eq_sources p.checked]
      exact List.mem_map.mpr ⟨c, hc, rfl⟩
    obtain ⟨m, hm, hmn⟩ := List.mem_map.mp hmemP
    have hanyP : p.checked.layout.members.any (·.name == c.name) = true :=
      List.any_eq_true.mpr ⟨m, hm, beq_iff_eq.mpr hmn⟩
    cases hf : plan.groups.find? (fun q => q.checked.layout.members.any (·.name == c.name)) with
    | none => exact absurd (List.find?_eq_none.mp hf p hp) (by simp [hanyP])
    | some q =>
        have hq := List.mem_of_find?_eq_some hf
        have hanyQ := List.find?_some hf
        obtain ⟨m', hm', hm'n⟩ := List.any_eq_true.mp hanyQ
        have hmemQ : c.name ∈ q.sources.map Chip.name := by
          rw [← member_names_eq_sources q.checked, ← beq_iff_eq.mp hm'n]
          exact List.mem_map.mpr ⟨m', hm', rfl⟩
        by_cases hpq : q = p
        · rw [hpq]
        · exact absurd hmemQ (hdisj.2.1 p hp q hq (Ne.symm hpq) c hc)
  have hfold : ∀ (chips : List (Chip F)) (acc : List String × List (CircuitInput F)),
      (chips.map Chip.name).Nodup →
      (∀ c ∈ chips, c ∈ source.chips) →
      (acc.2.map CircuitInput.name).Nodup →
      (∀ gname ∈ acc.1, gname ∈ acc.2.map CircuitInput.name) →
      (∀ inp ∈ acc.2,
        (∃ c ∈ plan.singles, inp = lowerSingleChip callableId (Activation.compile c) c.numVars ∧
          c.name ∉ chips.map Chip.name) ∨
        (∃ p ∈ plan.groups, inp = lowerGroupLayout p.checked.layout ∧
          p.checked.layout.name ∈ acc.1)) →
      let res := chips.foldl step acc
      (res.2.map CircuitInput.name).Nodup ∧
      (∀ inp ∈ acc.2, inp ∈ res.2) ∧
      (∀ c ∈ chips,
        (c ∈ plan.singles → lowerSingleChip callableId (Activation.compile c) c.numVars ∈ res.2) ∧
        (∀ p ∈ plan.groups, c ∈ p.sources → lowerGroupLayout p.checked.layout ∈ res.2)) := by
    intro chips
    induction chips with
    | nil =>
        intro acc _ _ hnd _ _
        exact ⟨hnd, fun _ h => h, fun _ h => (by cases h)⟩
    | cons chip rest ih =>
        intro acc hndC hsubC hndA hemitA hinvA
        rcases acc with ⟨emitted, out⟩
        simp only [List.map_cons, List.nodup_cons] at hndC
        obtain ⟨hnotInRest, hndRest⟩ := hndC
        have hchipSrc : chip ∈ source.chips := hsubC chip List.mem_cons_self
        have hrestSrc : ∀ c ∈ rest, c ∈ source.chips := fun c hc => hsubC c (List.mem_cons_of_mem _ hc)
        simp only [List.foldl_cons]
        cases hfind : plan.groups.find? (fun p => p.checked.layout.members.any (·.name == chip.name)) with
        | none =>
            have hnotGrp : ∀ p ∈ plan.groups, chip ∉ p.sources := by
              intro p hp hmem
              have := hfindGroup p hp chip hmem
              rw [hfind] at this; cases this
            have hsingle : chip ∈ plan.singles :=
              (plan.certificate.2.2 chip hchipSrc).resolve_right
                (by rintro ⟨p, hp, hm⟩; exact hnotGrp p hp hm)
            let newInp := lowerSingleChip callableId (Activation.compile chip) chip.numVars
            have hnewName : newInp.name = chip.name := rfl
            have hnotInAcc : chip.name ∉ out.map CircuitInput.name := by
              intro hmem
              obtain ⟨inp, hinp, hnm⟩ := List.mem_map.mp hmem
              rcases hinvA inp hinp with ⟨c, _, rfl, hcNot⟩ | ⟨p, hp, rfl, _⟩
              · change c.name = chip.name at hnm
                exact hcNot (hnm ▸ List.mem_cons_self)
              · change p.checked.layout.name = chip.name at hnm
                exact hdisjSG chip.name (List.mem_map.mpr ⟨chip, hsingle, rfl⟩)
                  p.checked.layout.name (List.mem_map.mpr ⟨p, hp, rfl⟩) hnm.symm
            have hstepEq : step (emitted, out) chip = (emitted, out ++ [newInp]) := by
              simp [step, hfind, newInp]
            rw [hstepEq]
            have hndNext : ((out ++ [newInp]).map CircuitInput.name).Nodup := by
              rw [List.map_append, List.map_singleton, hnewName, List.nodup_append]
              exact ⟨hndA, List.nodup_singleton _, fun x hx y hy heq =>
                hnotInAcc (by simp only [List.mem_singleton] at hy; subst hy; rw [← heq]; exact hx)⟩
            obtain ⟨hresNd, hresSub, hresEach⟩ := ih (emitted, out ++ [newInp]) hndRest hrestSrc hndNext
              (fun g hg => by simp [hemitA g hg])
              (fun inp hinp => by
                rcases List.mem_append.mp hinp with h1 | h2
                · rcases hinvA inp h1 with ⟨c, hcS, rfl, hcNot⟩ | ⟨p, hp, rfl, hpE⟩
                  · exact Or.inl ⟨c, hcS, rfl, fun h => hcNot (List.mem_cons_of_mem _ h)⟩
                  · exact Or.inr ⟨p, hp, rfl, hpE⟩
                · simp only [List.mem_singleton] at h2; subst h2
                  exact Or.inl ⟨chip, hsingle, rfl, hnotInRest⟩)
            refine ⟨hresNd, fun inp hinp => hresSub inp (List.mem_append_left _ hinp), ?_⟩
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hcR
            · exact ⟨fun _ => hresSub newInp (List.mem_append_right _ (List.mem_singleton_self _)),
                fun p hp hm => absurd hm (hnotGrp p hp)⟩
            · exact hresEach c hcR
        | some p =>
            have hp : p ∈ plan.groups := List.mem_of_find?_eq_some hfind
            have hnotSingle : chip ∉ plan.singles := by
              intro hs
              have := hfindSingle chip hs
              rw [hfind] at this; cases this
            by_cases hem : emitted.contains p.checked.layout.name = true
            · have hstepEq : step (emitted, out) chip = (emitted, out) := by
                simp only [step, hfind, hem, ↓reduceIte]
              rw [hstepEq]
              have hpInAcc : lowerGroupLayout p.checked.layout ∈ out := by
                have hgn : p.checked.layout.name ∈ out.map CircuitInput.name :=
                  hemitA _ (List.contains_iff_mem.mp hem)
                obtain ⟨inp, hinp, hnm⟩ := List.mem_map.mp hgn
                rcases hinvA inp hinp with ⟨c, hcS, rfl, _⟩ | ⟨q, hq, rfl, _⟩
                · exfalso
                  change c.name = p.checked.layout.name at hnm
                  exact hdisjSG c.name (List.mem_map.mpr ⟨c, hcS, rfl⟩)
                    p.checked.layout.name (List.mem_map.mpr ⟨p, hp, rfl⟩) hnm
                · change q.checked.layout.name = p.checked.layout.name at hnm
                  have hqp : q = p := List.inj_on_of_nodup_map hndGroups hq hp hnm
                  subst hqp
                  exact hinp
              obtain ⟨hresNd, hresSub, hresEach⟩ := ih (emitted, out) hndRest hrestSrc hndA hemitA
                (fun inp hinp => by
                  rcases hinvA inp hinp with ⟨c, hcS, rfl, hcNot⟩ | ⟨q, hq, rfl, hqE⟩
                  · exact Or.inl ⟨c, hcS, rfl, fun h => hcNot (List.mem_cons_of_mem _ h)⟩
                  · exact Or.inr ⟨q, hq, rfl, hqE⟩)
              refine ⟨hresNd, hresSub, ?_⟩
              intro c hc
              rcases List.mem_cons.mp hc with rfl | hcR
              · refine ⟨fun hs => absurd hs hnotSingle, fun q hq hcInQ => ?_⟩
                have hfq := hfindGroup q hq c hcInQ
                rw [hfind] at hfq
                have hpq : p = q := Option.some.inj hfq
                subst hpq
                exact hresSub _ hpInAcc
              · exact hresEach c hcR
            · have hnotMemE : p.checked.layout.name ∉ emitted := fun h =>
                hem (List.contains_iff_mem.mpr h)
              have hnotInAcc : p.checked.layout.name ∉ out.map CircuitInput.name := by
                intro hmem
                obtain ⟨inp, hinp, hnm⟩ := List.mem_map.mp hmem
                rcases hinvA inp hinp with ⟨c, hcS, rfl, _⟩ | ⟨q, hq, rfl, hqE⟩
                · change c.name = p.checked.layout.name at hnm
                  exact hdisjSG c.name (List.mem_map.mpr ⟨c, hcS, rfl⟩)
                    p.checked.layout.name (List.mem_map.mpr ⟨p, hp, rfl⟩) hnm
                · change q.checked.layout.name = p.checked.layout.name at hnm
                  exact hnotMemE (hnm ▸ hqE)
              let newInp := lowerGroupLayout p.checked.layout
              have hnewName : newInp.name = p.checked.layout.name := rfl
              have hstepEq : step (emitted, out) chip = (p.checked.layout.name :: emitted, out ++ [newInp]) := by
                simp only [step, hfind, hem, Bool.false_eq_true, ↓reduceIte, newInp]
              rw [hstepEq]
              have hndNext : ((out ++ [newInp]).map CircuitInput.name).Nodup := by
                rw [List.map_append, List.map_singleton, hnewName, List.nodup_append]
                exact ⟨hndA, List.nodup_singleton _, fun x hx y hy heq =>
                  hnotInAcc (by simp only [List.mem_singleton] at hy; subst hy; rw [← heq]; exact hx)⟩
              obtain ⟨hresNd, hresSub, hresEach⟩ := ih (p.checked.layout.name :: emitted, out ++ [newInp])
                hndRest hrestSrc hndNext
                (fun g hg => by
                  rcases List.mem_cons.mp hg with rfl | hgT
                  · simp [hnewName]
                  · simp [hemitA g hgT])
                (fun inp hinp => by
                  rcases List.mem_append.mp hinp with h1 | h2
                  · rcases hinvA inp h1 with ⟨c, hcS, rfl, hcNot⟩ | ⟨q, hq, rfl, hqE⟩
                    · exact Or.inl ⟨c, hcS, rfl, fun h => hcNot (List.mem_cons_of_mem _ h)⟩
                    · exact Or.inr ⟨q, hq, rfl, List.mem_cons_of_mem _ hqE⟩
                  · simp only [List.mem_singleton] at h2; subst h2
                    exact Or.inr ⟨p, hp, rfl, List.mem_cons_self⟩)
              refine ⟨hresNd, fun inp hinp => hresSub inp (List.mem_append_left _ hinp), ?_⟩
              intro c hc
              rcases List.mem_cons.mp hc with rfl | hcR
              · refine ⟨fun hs => absurd hs hnotSingle, fun q hq hcInQ => ?_⟩
                have hfq := hfindGroup q hq c hcInQ
                rw [hfind] at hfq
                have hpq : p = q := Option.some.inj hfq
                subst hpq
                exact hresSub newInp (List.mem_append_right _ (List.mem_singleton_self _))
              · exact hresEach c hcR
  have hchipsNd : (source.chips.map Chip.name).Nodup := hwf.1
  obtain ⟨hndRes, _, hcovRes⟩ := hfold source.chips ([], []) hchipsNd (fun _ h => h)
    List.nodup_nil (fun _ h => (by cases h)) (fun _ h => (by cases h))
  refine ⟨hndRes, ?_, ?_⟩
  · intro c hc
    have hcSrc : c ∈ source.chips := List.mem_of_find?_eq_some (plan.certificate.1 c hc)
    exact (hcovRes c hcSrc).1 hc
  · intro p hp
    have hne : p.sources ≠ [] := hdisj.2.2 p hp
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil p.sources hne
    have hcSrc : c ∈ source.chips := List.mem_of_find?_eq_some (plan.certificate.2.1 p hp c hc)
    exact (hcovRes c hcSrc).2 p hp hc

/-- Exact decomposition of an active chip's `instLedger` into its receive pull, active send pushes,
and enabled ROM memory pushes, when `Boolean c a` holds. -/
private theorem instLedger_decompose_active (callableId : String → Nat)
    (c : Chip F) (a : Var → F) (mult : F)
    (hsel : a c.numVars = 1) (hbool : Boolean c a) :
    instLedger callableId (c, a, mult) =
      Finsupp.single (encode callableId (c.conclusion a)) (-mult) +
      ((c.requirements a).map fun q => Finsupp.single (encode callableId q) 1).sum +
      ((c.memory.filter fun m => decide (m.enable.denote a = 1)).map fun m =>
        Finsupp.single (encodeRom (m.address.denote a, m.value.map (ArithExpr.denote a))) 1).sum := by
  unfold instLedger
  congr 1
  · congr 1
    have hsends : ∀ (ss : List (Send F)),
        (∀ s ∈ ss, (Activation.send c.numVars s).enable.denote a = 0 ∨
          (Activation.send c.numVars s).enable.denote a = 1) →
        ((ss.map (Activation.send c.numVars)).map fun s =>
          Finsupp.single (encode callableId (s.message a)) (s.enable.denote a)).sum =
        ((ss.filterMap fun s => if s.enable.denote a = 1 then some (s.message a) else none).map fun q =>
          Finsupp.single (encode callableId q) 1).sum := by
      intro ss
      induction ss with
      | nil => intro _; rfl
      | cons s rest ih =>
          intro hb
          have hact : (Activation.send c.numVars s).enable.denote a = s.enable.denote a :=
            Activation.polynomial_active c.numVars s.enable a hsel
          have hmsg : (Activation.send c.numVars s).message a = s.message a := rfl
          have hrest := ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, List.sum_cons, List.filterMap_cons, hact, hmsg]
          rcases hb s List.mem_cons_self with h0 | h1
          · rw [hact] at h0
            simp only [h0, zero_ne_one, ↓reduceIte, Finsupp.single_zero, zero_add, hrest]
          · rw [hact] at h1
            simp only [h1, ↓reduceIte, List.map_cons, List.sum_cons, hrest]
    exact hsends c.sends (fun s hs => hbool.1 _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
  · have hmems : ∀ (ms : List (MemoryLookup F)),
        (∀ m ∈ ms, (Activation.memory c.numVars m).enable.denote a = 0 ∨
          (Activation.memory c.numVars m).enable.denote a = 1) →
        ((ms.map (Activation.memory c.numVars)).map fun m =>
          Finsupp.single (encodeRom (m.address.denote a, m.value.map (ArithExpr.denote a)))
            (m.enable.denote a)).sum =
        ((ms.filter fun m => decide (m.enable.denote a = 1)).map fun m =>
          Finsupp.single (encodeRom (m.address.denote a, m.value.map (ArithExpr.denote a))) 1).sum := by
      intro ms
      induction ms with
      | nil => intro _; rfl
      | cons m rest ih =>
          intro hb
          have hact : (Activation.memory c.numVars m).enable.denote a = m.enable.denote a :=
            Activation.polynomial_active c.numVars m.enable a hsel
          have hrest := ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, List.sum_cons, List.filter_cons, hact]
          change Finsupp.single (encodeRom (m.address.denote a, m.value.map (ArithExpr.denote a)))
              (m.enable.denote a) + _ = _
          rcases hb m List.mem_cons_self with h0 | h1
          · rw [hact] at h0
            simp only [h0, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte,
              Finsupp.single_zero, zero_add, hrest]
          · rw [hact] at h1
            simp only [h1, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, hrest]
    exact hmems c.memory (fun m hm => hbool.2 _ (List.mem_map.mpr ⟨m, hm, rfl⟩))

/-- An inactive single row (`a c.numVars = 0`, `mult = 0`) has zero `instLedger`. -/
private theorem instLedger_inactive_zero (callableId : String → Nat)
    (c : Chip F) (rom : WireROM F) (a : Var → F)
    (hvalid : (Activation.compile c).ValidAssignment rom a) (hoff : a c.numVars = 0) :
    instLedger callableId (c, a, 0) = 0 := by
  unfold instLedger
  simp only [neg_zero, Finsupp.single_zero, zero_add]
  have hs0 : ((Activation.compile c).sends.map fun s =>
      Finsupp.single (encode callableId (s.message a)) (s.enable.denote a)).sum = 0 := by
    apply List.sum_eq_zero
    intro L hL
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hL
    obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
    have hen0 : (Activation.send c.numVars s0).enable.denote a = 0 :=
      Activation.guard_inactive c a hvalid hoff _ (List.mem_dedup.mpr
        (List.mem_append_left _ (List.mem_map.mpr ⟨s0, hs0, rfl⟩)))
    simp [hen0]
  have hm0 : ((Activation.compile c).memory.map fun m =>
      Finsupp.single (encodeRom (m.address.denote a, m.value.map (ArithExpr.denote a)))
        (m.enable.denote a)).sum = 0 := by
    apply List.sum_eq_zero
    intro L hL
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hL
    have hen0 : m.enable.denote a = 0 :=
      Activation.memory_inactive c a hvalid hoff m hm
    simp [hen0]
  rw [hs0, hm0, add_zero]

/-- Extract the active `(RuleClaims × Int)` call contribution of an optional weighed row. -/
private noncomputable def optRuleCallLedger (callableId : String → Nat) :
    Option (RuleClaims (Message F) × Int) → Ledger F
  | none => 0
  | some ((recv, prems), mult) =>
      Finsupp.single (encode callableId recv) (-(mult : F)) +
      (prems.map fun q => Finsupp.single (encode callableId q) 1).sum

/-- For a single-chip row passing `plan.weigh rom w = .ok opt`, build its Multi-STARK main row,
proving AIR satisfaction and exact decomposition into `optRuleCallLedger + romDemands`. -/
private theorem single_row_lift {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (c : Chip F) (henOk : checkChipEnables c = true) (rom : WireROM F)
    (w : WeightedRow F) (opt : Option (RuleClaims (Message F) × Int))
    (hfind : plan.singles.find? (·.name == w.row.chip) = some c)
    (hweigh : plan.weigh rom w = .ok opt) :
    ∃ (mainRow : Nat → F) (romReqs : List (F × WireValue F)),
      (∀ e ∈ romReqs, e ∈ rom.entries) ∧
      (Aiur.Tiling.Bridge.lower callableId c).Holds mainRow ∧
      Finsupp.mapDomain trimZeros
        ((Aiur.Tiling.Bridge.lower callableId c).rowLedger mainRow) =
        Finsupp.mapDomain trimZeros
          (optRuleCallLedger callableId opt +
            (romReqs.map fun e => Finsupp.single (encodeRom e) 1).sum) := by
  unfold Plan.weigh Plan.inspectRow at hweigh
  simp only [hfind] at hweigh
  cases hchk : (Activation.compile c).checkRow rom w.row with
  | error err => simp [hchk, bind, Except.bind] at hweigh
  | ok claims =>
      simp only [hchk, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hweigh
      obtain ⟨hvalid, hclEq⟩ := Chip.checkRow_iff.mp hchk
      let mainRow : Nat → F := fun j =>
        if j = c.numVars + 1 then
          if w.row.assignment c.numVars = 1 then (w.multiplicity : F) else 0
        else w.row.assignment j
      have hagree : ∀ v < (Activation.compile c).numVars, mainRow v = w.row.assignment v := by
        intro v hv
        have hne : v ≠ c.numVars + 1 := by
          change v < c.numVars + 1 at hv; omega
        simp [mainRow, hne]
      have hsame := (Activation.compile c).agree (a := w.row.assignment) (b := mainRow)
        (fun id hmem => (hagree id ((Activation.compile c).wellFormed_variables hvalid.1 id hmem)).symm) rom
      have hvalidMain : (Activation.compile c).ValidAssignment rom mainRow :=
        hsame.1.mp ⟨hvalid.2.2.1, hvalid.2.2.2⟩
      have hselEq : mainRow c.numVars = w.row.assignment c.numVars := by
        simp [mainRow]
      have hholds : (Aiur.Tiling.Bridge.lower callableId c).Holds mainRow := by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hvalidMain.1 p hp
        · simp only [List.mem_singleton] at hp; subst hp
          change (1 - mainRow c.numVars) * mainRow (c.numVars + 1) = 0
          rw [hselEq]
          by_cases hon : w.row.assignment c.numVars = 1
          · simp [hon]
          · simp [mainRow, hon]
      have hselBool : mainRow c.numVars = 0 ∨ mainRow c.numVars = 1 := by
        have h := hvalidMain.1 (Activation.boolean c.numVars) (by simp [Activation.compile])
        simpa [Activation.boolean, Scalar.Circuit.ArithExpr.denote, mul_eq_zero, sub_eq_zero] using h
      by_cases hon : w.row.assignment c.numVars = 1
      · have honM : mainRow c.numVars = 1 := hselEq.trans hon
        have hopt : opt = some (claims, w.multiplicity) := by
          simpa [hon] using hweigh.symm
        have hbool : Boolean c mainRow := boolean_of_checkChipEnables henOk hvalidMain.1
        have hconc : c.conclusion mainRow = claims.1 := by
          have h1 : (Activation.compile c).conclusion mainRow = (Activation.compile c).conclusion w.row.assignment :=
            hsame.2.1.symm
          have h2 : (Activation.compile c).conclusion w.row.assignment = claims.1 :=
            congrArg Prod.fst hclEq.symm
          exact h1.trans h2
        have hreq : c.requirements mainRow = claims.2 := by
          have h1 : (Activation.compile c).requirements mainRow =
              (Activation.compile c).requirements w.row.assignment := hsame.2.2.symm
          have h2 : (Activation.compile c).requirements w.row.assignment = claims.2 :=
            congrArg Prod.snd hclEq.symm
          have hactReq : (Activation.compile c).requirements mainRow = c.requirements mainRow := by
            unfold Chip.requirements Activation.compile
            dsimp only
            rw [List.filterMap_map]
            congr 1
            funext s
            simp only [Function.comp_apply, Activation.send,
              Activation.polynomial_active c.numVars s.enable mainRow honM]
            rfl
          exact hactReq.symm.trans (h1.trans h2)
        let romReqs : List (F × WireValue F) :=
          (c.memory.filter fun m => decide (m.enable.denote mainRow = 1)).map fun m =>
            (m.address.denote mainRow, m.value.map (ArithExpr.denote mainRow))
        refine ⟨mainRow, romReqs, ?_, hholds, ?_⟩
        · intro e he
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
          obtain ⟨hmMem, hmEn⟩ := List.mem_filter.mp hm
          have hmActMem : Activation.memory c.numVars m ∈ (Activation.compile c).memory :=
            List.mem_map.mpr ⟨m, hmMem, rfl⟩
          have hmActEn : (Activation.memory c.numVars m).enable.denote mainRow = 1 := by
            simpa [Activation.memory, Activation.polynomial_active c.numVars m.enable mainRow honM]
              using of_decide_eq_true hmEn
          exact hvalidMain.2 (Activation.memory c.numVars m) hmActMem hmActEn
        · rw [lower_instLedger]
          have hmultEq : mainRow (c.numVars + 1) = (w.multiplicity : F) := by simp [mainRow, hon]
          rw [hmultEq, instLedger_decompose_active callableId c mainRow (w.multiplicity : F) honM hbool]
          rw [hopt, optRuleCallLedger, hconc, hreq]
          congr 1
          simp [romReqs, List.map_map, Function.comp_def]
      · have hoffM : mainRow c.numVars = 0 := hselBool.resolve_right (by rw [hselEq]; exact hon)
        have hopt : opt = none := by
          simp only [hon, ↓reduceIte] at hweigh
          by_cases hm0 : w.multiplicity = 0
          · simp only [hm0, ↓reduceIte] at hweigh
            exact (Except.ok.inj hweigh).symm
          · simp only [hm0, ↓reduceIte] at hweigh
            cases hweigh
        refine ⟨mainRow, [], fun _ h => (by cases h), hholds, ?_⟩
        rw [lower_instLedger]
        have hmultEq : mainRow (c.numVars + 1) = 0 := by simp [mainRow, hon]
        rw [hmultEq, instLedger_inactive_zero callableId c rom mainRow hvalidMain hoffM, hopt]
        simp [optRuleCallLedger]

/-- For a grouped row passing `plan.weigh rom w = .ok opt`, build its Multi-STARK main row,
proving AIR satisfaction and exact decomposition into `optRuleCallLedger + romDemands`. -/
private theorem group_row_lift {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (plan : Grouping.Plan source id)
    (p : Packed F id) (hp : p ∈ plan.groups)
    (enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (rom : WireROM F)
    (w : WeightedRow F) (opt : Option (RuleClaims (Message F) × Int))
    (hnoSingle : plan.singles.find? (·.name == w.row.chip) = none)
    (hfind : plan.groups.find? (·.checked.layout.name == w.row.chip) = some p)
    (hweigh : plan.weigh rom w = .ok opt) :
    ∃ (mainRow : Nat → F) (romReqs : List (F × WireValue F)),
      (∀ e ∈ romReqs, e ∈ rom.entries) ∧
      (lowerGroup p.checked.layout).Holds mainRow ∧
      Finsupp.mapDomain trimZeros ((lowerGroup p.checked.layout).rowLedger mainRow) =
        Finsupp.mapDomain trimZeros
          (optRuleCallLedger callableId opt +
            (romReqs.map fun e => Finsupp.single (encodeRom e) 1).sum) := by
  set g := p.checked.layout
  unfold Plan.weigh Plan.inspectRow at hweigh
  simp only [hnoSingle, hfind] at hweigh
  cases hinsp : p.checked.layout.inspectRow rom w.row with
  | error err =>
      simp only [hinsp] at hweigh
      cases hweigh
  | ok optCl =>
      simp only [hinsp] at hweigh
      change g.inspectRow rom w.row = .ok optCl at hinsp
      unfold Layout.inspectRow at hinsp
      split_ifs at hinsp with hshape hact0 hvalidRow
      · have hnone : optCl = none := (Except.ok.inj hinsp).symm
        subst hnone
        have hopt : opt = none := by
          by_cases hm0 : w.multiplicity = 0
          · simp only [hm0, ↓reduceIte] at hweigh
            exact (Except.ok.inj hweigh).symm
          · simp only [hm0, ↓reduceIte] at hweigh
            cases hweigh
        let mainRow : Nat → F := fun j => if j = g.width then 0 else w.row.assignment j
        have hofEq : (Row.ofAssignment g.name g.width mainRow).assignment = w.row.assignment := by
          funext v
          by_cases hv : v < g.width
          · rw [Row.ofAssignment_agree _ _ _ _ hv]
            simp [mainRow, Nat.ne_of_lt hv]
          · simp only [Row.ofAssignment, Scalar.Circuit.Row.assignment, List.getElem?_ofFn,
              hv, ↓reduceDIte, Option.getD_none]
            have hv' : w.row.values.length ≤ v := hshape.1 ▸ Nat.le_of_not_lt hv
            simp [Scalar.Circuit.Row.assignment, List.getElem?_eq_none hv']
        have hresEq : (fun id => ArithExpr.denote mainRow (Grouping.restrict p.checked.layout.width id)) =
            w.row.assignment := by
          funext id
          rw [Grouping.restrict_denote g.width id mainRow g.name, hofEq]
        have hconMain : Satisfies g.constraints mainRow := by
          intro q hq
          have h1 := (p.checked.finite.1 q hq).denote mainRow
          rw [Polynomial.denote_subst, hresEq] at h1
          exact h1.symm.trans (hshape.2 q hq)
        have hactMain : g.activation.denote mainRow = 0 := by
          have h1 := p.checked.finite.2.1.denote mainRow
          rw [Polynomial.denote_subst, hresEq] at h1
          exact h1.symm.trans hact0
        have hholds : (lowerGroup g).Holds mainRow := by
          intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · exact hconMain q hq
          · simp only [List.mem_singleton] at hq; subst hq
            change (1 - g.activation.denote mainRow) * mainRow g.width = 0
            simp [mainRow]
        refine ⟨mainRow, [], fun _ h => (by cases h), hholds, ?_⟩
        rcases group_row callableId idOk p.checked hholds with hzero | ⟨_, _, _, hact1, _, _⟩
        · rw [hzero, hopt]; simp [optRuleCallLedger]
        · exact absurd (hactMain.symm.trans hact1) zero_ne_one
      · cases hfM : g.members.find? (fun m => decide (w.row.assignment m.selector = 1)) with
        | none => simp [hfM] at hinsp
        | some m =>
            simp only [hfM, Except.ok.injEq] at hinsp
            have hm : m ∈ g.members := List.mem_of_find?_eq_some hfM
            have hselW : w.row.assignment m.selector = 1 := by simpa using List.find?_some hfM
            have hopt : opt = some ((((g.view m).denote w.row.assignment).root,
                ((g.view m).denote w.row.assignment).requirements), w.multiplicity) := by
              rw [← hinsp] at hweigh
              exact (Except.ok.inj hweigh).symm
            let mainRow : Nat → F := fun j =>
              if j = g.width then (w.multiplicity : F) else w.row.assignment j
            have hofEq : (Row.ofAssignment g.name g.width mainRow).assignment = w.row.assignment := by
              funext v
              by_cases hv : v < g.width
              · rw [Row.ofAssignment_agree _ _ _ _ hv]
                simp [mainRow, Nat.ne_of_lt hv]
              · simp only [Row.ofAssignment, Scalar.Circuit.Row.assignment, List.getElem?_ofFn,
                  hv, ↓reduceDIte, Option.getD_none]
                have hv' : w.row.values.length ≤ v := hshape.1 ▸ Nat.le_of_not_lt hv
                simp [Scalar.Circuit.Row.assignment, List.getElem?_eq_none hv']
            have hresEq : (fun id => ArithExpr.denote mainRow (Grouping.restrict p.checked.layout.width id)) =
                w.row.assignment := by
              funext id
              rw [Grouping.restrict_denote g.width id mainRow g.name, hofEq]
            have hconMain : Satisfies g.constraints mainRow := by
              intro q hq
              have h1 := (p.checked.finite.1 q hq).denote mainRow
              rw [Polynomial.denote_subst, hresEq] at h1
              exact h1.symm.trans (hshape.2 q hq)
            have hactMain : g.activation.denote mainRow = 1 := by
              have h1 := p.checked.finite.2.1.denote mainRow
              rw [Polynomial.denote_subst, hresEq] at h1
              exact h1.symm.trans hvalidRow.2.1
            have hviewEq : ∀ n ∈ g.members, (g.view n).denote mainRow = (g.view n).denote w.row.assignment := by
              intro n hn
              have h1 := (p.checked.finite.2.2 n hn).2.denote mainRow
              rw [Payload.denote_subst, hresEq] at h1
              exact h1.symm
            have hselEq : ∀ n ∈ g.members, mainRow n.selector = w.row.assignment n.selector := by
              intro n hn
              have hlt : n.selector < g.width := (p.checked.finite.2.2 n hn).1
              simp [mainRow, Nat.ne_of_lt hlt]
            have hselMain : mainRow m.selector = 1 := (hselEq m hm).trans hselW
            have hvalidMain : g.ValidRow rom mainRow := by
              refine ⟨hconMain, hactMain, fun n hn honN => ?_⟩
              rw [hviewEq n hn]
              exact hvalidRow.2.2 n hn (by rwa [← hselEq n hn])
            have hholds : (lowerGroup g).Holds mainRow := by
              intro q hq
              rcases List.mem_append.mp hq with hq | hq
              · exact hconMain q hq
              · simp only [List.mem_singleton] at hq; subst hq
                change (1 - g.activation.denote mainRow) * mainRow g.width = 0
                simp [hactMain]
            have hprojValid := p.checked.certificate.project_valid m hm mainRow hvalidMain hselMain
            have hmSat : Scalar.Circuit.Satisfies (Activation.compile m.origin).constraints
                (project m mainRow) := member_sat p.checked hm hconMain hselMain
            have hmOriginIn : m.origin ∈ allChips plan :=
              List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, origin_mem p.checked hm⟩)
            have hbool : Boolean m.origin (project m mainRow) :=
              boolean_of_checkChipEnables (enablesOk m.origin hmOriginIn) hmSat
            have hprojSel : project m mainRow m.origin.numVars = 1 := by
              rw [project_selector p.checked hm]; exact hselMain
            have hconc : m.origin.conclusion (project m mainRow) =
                ((g.view m).denote w.row.assignment).root := by
              rw [← hviewEq m hm, hprojValid.2.root_eq]
              exact (Grouping.ofChip_root m.origin (project m mainRow)).symm
            have hreq : m.origin.requirements (project m mainRow) =
                ((g.view m).denote w.row.assignment).requirements := by
              rw [← hviewEq m hm, hprojValid.2.requirements_eq]
              exact (Grouping.ofChip_requirements m.origin (project m mainRow)).symm
            let romReqs : List (F × WireValue F) :=
              (m.origin.memory.filter fun mem => decide (mem.enable.denote (project m mainRow) = 1)).map fun mem =>
                (mem.address.denote (project m mainRow), mem.value.map (ArithExpr.denote (project m mainRow)))
            refine ⟨mainRow, romReqs, ?_, hholds, ?_⟩
            · intro e he
              obtain ⟨mem, hmemF, rfl⟩ := List.mem_map.mp he
              obtain ⟨hmemIn, hmemEn⟩ := List.mem_filter.mp hmemF
              exact hprojValid.1.2 mem hmemIn (of_decide_eq_true hmemEn)
            · rw [group_row_active callableId idOk p.checked hm hconMain hactMain hselMain]
              unfold memberInst
              have hmultEq : mainRow g.width = (w.multiplicity : F) := by simp [mainRow]
              rw [hmultEq, instLedger_decompose_active callableId m.origin (project m mainRow)
                (w.multiplicity : F) hprojSel hbool]
              rw [hopt, optRuleCallLedger, hconc, hreq]
              congr 1
              simp [romReqs, List.map_map, Function.comp_def]
      · cases hfM : g.members.find? (fun m => decide (w.row.assignment m.selector = 1)) <;>
          simp [hfM] at hinsp

/-- Exact cancellation identity from `Balance.accumulator`: for any balanced `rules`, the sum
of all call contributions plus the root demand equals the sum of all static `MapClaim` demands. -/
private theorem balanced_call_ledger_eq_static
    (callableId : String → Nat) (static : Message F → Bool) (root : Message F)
    (rules : List (RuleClaims (Message F) × Int))
    (hbal : (Balance.accumulator static root rules).isZero = true) :
    (rules.map fun r =>
        Finsupp.single (encode callableId r.1.1) (-(r.2 : F)) +
        (r.1.2.map fun q => Finsupp.single (encode callableId q) 1).sum).sum +
      Finsupp.single (encode callableId root) 1 =
    (((root :: (rules.map Prod.fst).flatMap Prod.snd).filter static).map fun q =>
        Finsupp.single (encode callableId q) 1).sum := by
  let L_lhs : Message F →₀ F :=
    (rules.map fun r =>
      Finsupp.single r.1.1 (-(r.2 : F)) +
      (r.1.2.map fun q => Finsupp.single q (1 : F)).sum).sum +
    Finsupp.single root (1 : F)
  let L_rhs : Message F →₀ F :=
    (((root :: (rules.map Prod.fst).flatMap Prod.snd).filter static).map fun q =>
      Finsupp.single q (1 : F)).sum
  have hmapSum : ∀ {α : Type} (xs : List α) (g : α → Message F →₀ F),
      Finsupp.mapDomain (encode callableId) (xs.map g).sum =
        (xs.map fun x => Finsupp.mapDomain (encode callableId) (g x)).sum := by
    intro α xs g
    induction xs with
    | nil => simp
    | cons x rest ih => simp [Finsupp.mapDomain_add, ih]
  have hL : Finsupp.mapDomain (encode callableId) L_lhs =
      (rules.map fun r =>
        Finsupp.single (encode callableId r.1.1) (-(r.2 : F)) +
        (r.1.2.map fun q => Finsupp.single (encode callableId q) 1).sum).sum +
      Finsupp.single (encode callableId root) 1 := by
    simp only [L_lhs, Finsupp.mapDomain_add, Finsupp.mapDomain_single, hmapSum]
  have hR : Finsupp.mapDomain (encode callableId) L_rhs =
      (((root :: (rules.map Prod.fst).flatMap Prod.snd).filter static).map fun q =>
        Finsupp.single (encode callableId q) 1).sum := by
    simp [L_rhs, hmapSum, Finsupp.mapDomain_single]
  rw [← hL, ← hR]
  congr 1
  -- Pointwise equality `L_lhs q = L_rhs q` for every `q : Message F`
  -- Note: use `instBEqOfDecidableEq` explicitly so `List.count` matches `Accumulator.value_requires`.
  letI : BEq (Message F) := instBEqOfDecidableEq
  have hlistCount : ∀ (ms : List (Message F)) (q : Message F),
      ((ms.map fun m => Finsupp.single m (1 : F)).sum) q =
        ((@List.count (Message F) instBEqOfDecidableEq q ms : Nat) : F) := by
    intro ms q
    induction ms with
    | nil => simp
    | cons m rest ih =>
        simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.single_apply, ih,
          List.count_cons, beq_iff_eq]
        by_cases hmq : m = q
        · subst hmq; simp [add_comm]
        · simp [hmq, Ne.symm hmq]
  have hprovSum : ∀ (rs : List (RuleClaims (Message F) × Int)) (q : Message F),
      (rs.map fun r => Finsupp.single r.1.1 (-(r.2 : F))).sum q =
        -((Accumulator.value (rs.map fun r => (r.1.1, r.2)) q : Int) : F) := by
    intro rs q
    induction rs with
    | nil => simp [Accumulator.value]
    | cons r rest ih =>
        simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.single_apply, eq_comm (a := q), ih]
        change (if r.1.1 = q then -(r.2 : F) else 0) + _ =
          -((Accumulator.value ((r.1.1, r.2) :: rest.map fun x => (x.1.1, x.2)) q : Int) : F)
        rw [Accumulator.value_cons]
        by_cases hrq : r.1.1 = q
        · simp only [hrq, ↓reduceIte, Int.cast_add]; ring
        · simp [hrq]
  have hreqSum : ∀ (rs : List (RuleClaims (Message F) × Int)) (q : Message F),
      (rs.map fun r => (r.1.2.map fun m => Finsupp.single m (1 : F)).sum).sum q =
        ((@List.count (Message F) instBEqOfDecidableEq q ((rs.map Prod.fst).flatMap Prod.snd) : Nat) : F) := by
    intro rs q
    induction rs with
    | nil => simp
    | cons r rest ih =>
        simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, List.flatMap_cons,
          List.count_append, Nat.cast_add, hlistCount, ih]
  have hsplitRule : ∀ (rs : List (RuleClaims (Message F) × Int)) (q : Message F),
      (rs.map fun r =>
        Finsupp.single r.1.1 (-(r.2 : F)) +
        (r.1.2.map fun m => Finsupp.single m (1 : F)).sum).sum q =
      (rs.map fun r => Finsupp.single r.1.1 (-(r.2 : F))).sum q +
      (rs.map fun r => (r.1.2.map fun m => Finsupp.single m (1 : F)).sum).sum q := by
    intro rs q
    induction rs with
    | nil => simp
    | cons r rest ih =>
        simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, ih]
        ring
  have hcountPart : ∀ (ms : List (Message F)) (q : Message F),
      @List.count (Message F) instBEqOfDecidableEq q ms =
        @List.count (Message F) instBEqOfDecidableEq q (ms.filter fun c => !static c) +
        @List.count (Message F) instBEqOfDecidableEq q (ms.filter static) := by
    intro ms q
    induction ms with
    | nil => simp
    | cons m rest ih =>
        simp only [List.filter_cons]
        cases hst : static m
        · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.count_cons, beq_iff_eq]
          by_cases hmq : m = q
          · subst hmq; simp [ih]; omega
          · simp [hmq, Ne.symm hmq, ih]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.count_cons, beq_iff_eq]
          by_cases hmq : m = q
          · subst hmq; simp [ih]; omega
          · simp [hmq, Ne.symm hmq, ih]
  ext q
  simp only [L_lhs, L_rhs, Finsupp.add_apply, hsplitRule, hprovSum, hreqSum, hlistCount]
  have hrootAdd : ((@List.count (Message F) instBEqOfDecidableEq q ((rules.map Prod.fst).flatMap Prod.snd) : Nat) : F) +
      Finsupp.single root (1 : F) q =
      ((@List.count (Message F) instBEqOfDecidableEq q (root :: (rules.map Prod.fst).flatMap Prod.snd) : Nat) : F) := by
    simp only [Finsupp.single_apply, List.count_cons, beq_iff_eq]
    by_cases hrq : root = q
    · subst hrq; simp
    · simp [hrq, Ne.symm hrq]
  have hbalQ := (Accumulator.isZero_iff _).mp hbal q
  simp only [Balance.accumulator, Balance.required, Accumulator.value_append,
    Accumulator.value_requires, Accumulator.value_provides] at hbalQ
  have hcastBal : (((@List.count (Message F) instBEqOfDecidableEq q
      ((root :: (rules.map Prod.fst).flatMap Prod.snd).filter fun c => !static c) : Nat) : F) -
      ((Accumulator.value (rules.map fun r => (r.1.1, r.2)) q : Int) : F)) = 0 := by
    have h1 : ((((@List.count (Message F) instBEqOfDecidableEq q
        ((root :: (rules.map Prod.fst).flatMap Prod.snd).filter fun c => !static c) : Int) +
        -Accumulator.value (rules.map fun r => (r.1.1, r.2)) q : Int) : F)) = 0 := by
      rw [hbalQ]; simp
    simpa [Int.cast_add, Int.cast_neg, Int.cast_natCast, sub_eq_add_neg] using h1
  have hpart := hcountPart (root :: (rules.map Prod.fst).flatMap Prod.snd) q
  have hpartF : ((@List.count (Message F) instBEqOfDecidableEq q (root :: (rules.map Prod.fst).flatMap Prod.snd) : Nat) : F) =
      ((@List.count (Message F) instBEqOfDecidableEq q ((root :: (rules.map Prod.fst).flatMap Prod.snd).filter fun c => !static c) : Nat) : F) +
      ((@List.count (Message F) instBEqOfDecidableEq q ((root :: (rules.map Prod.fst).flatMap Prod.snd).filter static) : Nat) : F) := by
    rw [hpart]; push_cast; rfl
  linear_combination hrootAdd + hpartF + hcastBal

private theorem optRuleCallLedger_sum_eq_active (callableId : String → Nat)
    (weighed : List (Option (RuleClaims (Message F) × Int))) :
    (weighed.map (optRuleCallLedger callableId)).sum =
      ((activeRules weighed).map fun r =>
        Finsupp.single (encode callableId r.1.1) (-(r.2 : F)) +
        (r.1.2.map fun q => Finsupp.single (encode callableId q) 1).sum).sum := by
  induction weighed with
  | nil => rfl
  | cons opt rest ih =>
      cases opt with
      | none =>
          simp [optRuleCallLedger, activeRules, ih]
      | some r =>
          simp [optRuleCallLedger, activeRules, ih]

/-! ### 2c. Fixed-Table Circuit Trace Construction -/

private theorem lowerFixedTables_nonempty_spec (maps : List FixedMapMeta) (logBlowup : Nat)
    {inp : CircuitInput F} (hinp : inp ∈ lowerFixedTables (F := F) maps logBlowup)
    (hpos : 0 < inp.preprocessed.height) :
    inp.constraints = [] ∧
    (∀ (li : Nat) (hli : li < inp.lookups.length),
      (inp.lookups[li]'hli).multiplicity = .neg (.main li)) ∧
    (∀ l ∈ inp.lookups, ∀ e ∈ l.args, ∀ (tr₁ tr₂ : CircuitTrace F) (r : Nat),
      tr₁.prepRow r = tr₂.prepRow r → tr₁.evalExpr r e = tr₂.evalExpr r e) := by
  unfold lowerFixedTables at hinp
  obtain ⟨⟨inputName, realHeight, groupMaps⟩, _, rfl⟩ := List.mem_map.mp hinp
  dsimp only at hpos ⊢
  have hne0 : nextPow2 realHeight ≠ 0 := by
    intro hz
    have hbeq : (nextPow2 realHeight == 0) = true := beq_iff_eq.mpr hz
    simp [hbeq] at hpos
  have hbeq : (nextPow2 realHeight == 0) = false := beq_false_of_ne hne0
  let step : (Nat × List (Nat × Nat × Nat) × List (AirLookup F) × List (AirExpr F)) →
      (FixedMapMeta × Nat) →
      (Nat × List (Nat × Nat × Nat) × List (AirLookup F) × List (AirExpr F)) :=
    fun (width, cols, lookups, constraints) (m, colIdx) =>
      let (width1, cols1, inOff) :=
        match cols.find? (fun (tid, _, _) => tid == m.inputTableId) with
        | some (_, start, _) => (width, cols, start)
        | none => (width + m.inputWidth, cols ++ [(m.inputTableId, width, m.inputWidth)], width)
      let (width2, cols2, outOff) :=
        match cols1.find? (fun (tid, _, _) => tid == m.outputTableId) with
        | some (_, start, _) => (width1, cols1, start)
        | none => (width1 + m.outputWidth, cols1 ++ [(m.outputTableId, width1, m.outputWidth)], width1)
      let prefixArgs : List (AirExpr F) :=
        [.const (callTag : F), .const (m.callableId : F)]
      let (args, constraints') :=
        if (nextPow2 realHeight == 0) = true then
          (prefixArgs ++ List.replicate (m.inputWidth + m.outputWidth) (.const (0 : F)),
            constraints ++ [.main colIdx])
        else
          let inArgs := (List.range m.inputWidth).map fun k => AirExpr.preprocessed (inOff + k)
          let outArgs := (List.range m.outputWidth).map fun k => AirExpr.preprocessed (outOff + k)
          (prefixArgs ++ inArgs ++ outArgs, constraints)
      (width2, cols2, lookups ++ [AirLookup.pull (.main colIdx) args], constraints')
  have hinv : ∀ (xs : List (FixedMapMeta × Nat))
      (acc : Nat × List (Nat × Nat × Nat) × List (AirLookup F) × List (AirExpr F)),
      (∀ (j : Nat) (hj : j < xs.length), (xs[j]'hj).2 = acc.2.2.1.length + j) →
      acc.2.2.2 = [] →
      (∀ (li : Nat) (hli : li < acc.2.2.1.length), (acc.2.2.1[li]'hli).multiplicity = .neg (.main li)) →
      (∀ l ∈ acc.2.2.1, ∀ e ∈ l.args, ∀ (tr₁ tr₂ : CircuitTrace F) (r : Nat),
        tr₁.prepRow r = tr₂.prepRow r → tr₁.evalExpr r e = tr₂.evalExpr r e) →
      let res := xs.foldl step acc
      res.2.2.2 = [] ∧
      (∀ (li : Nat) (hli : li < res.2.2.1.length), (res.2.2.1[li]'hli).multiplicity = .neg (.main li)) ∧
      (∀ l ∈ res.2.2.1, ∀ e ∈ l.args, ∀ (tr₁ tr₂ : CircuitTrace F) (r : Nat),
        tr₁.prepRow r = tr₂.prepRow r → tr₁.evalExpr r e = tr₂.evalExpr r e) := by
    intro xs
    induction xs with
    | nil => intro acc _ hc hm ha; exact ⟨hc, hm, ha⟩
    | cons x rest ih =>
        intro acc hidx hc hm ha
        rcases x with ⟨m, colIdx⟩
        rcases acc with ⟨w, cols, ls, cs⟩
        simp only [List.foldl_cons]
        have hcolEq : colIdx = ls.length := by simpa using hidx 0 (Nat.zero_lt_succ _)
        have hstepEq :
            (step (w, cols, ls, cs) (m, colIdx)).2.2.2 = cs ∧
            ∃ args, (step (w, cols, ls, cs) (m, colIdx)).2.2.1 =
                ls ++ [AirLookup.pull (.main colIdx) args] ∧
              ∀ e ∈ args, ∀ (tr₁ tr₂ : CircuitTrace F) (r : Nat),
                tr₁.prepRow r = tr₂.prepRow r → tr₁.evalExpr r e = tr₂.evalExpr r e := by
          simp only [step, hbeq, Bool.false_eq_true, ↓reduceIte]
          refine ⟨trivial, _, rfl, fun e he tr₁ tr₂ r hprep => ?_⟩
          rcases List.mem_append.mp he with he1 | he2
          · rcases List.mem_append.mp he1 with heP | heI
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at heP
              rcases heP with rfl | rfl <;> rfl
            · obtain ⟨k, _, rfl⟩ := List.mem_map.mp heI
              simp [CircuitTrace.evalExpr, AirExpr.eval, hprep]
          · obtain ⟨k, _, rfl⟩ := List.mem_map.mp he2
            simp [CircuitTrace.evalExpr, AirExpr.eval, hprep]
        obtain ⟨hcsNext, args, hlsNext, hargsNext⟩ := hstepEq
        apply ih
        · intro j hj
          have h1 := hidx (j + 1) (Nat.succ_lt_succ hj)
          simp only [List.getElem_cons_succ] at h1
          rw [hlsNext, List.length_append, List.length_singleton]
          omega
        · rw [hcsNext]; exact hc
        · intro li hli
          have hli' : li < (ls ++ [AirLookup.pull (.main colIdx) args]).length := hlsNext ▸ hli
          have hgetEq : (step (w, cols, ls, cs) (m, colIdx)).2.2.1[li]'hli =
              (ls ++ [AirLookup.pull (.main colIdx) args])[li]'hli' := by
            have hAux : ∀ {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂) (i : Nat) (hi : i < l₁.length),
                l₁[i]'hi = l₂[i]'(h ▸ hi) := by rintro _ l _ rfl _ _; rfl
            exact hAux hlsNext li hli
          rw [hgetEq]
          by_cases hlt : li < ls.length
          · rw [List.getElem_append_left hlt]
            exact hm li hlt
          · have hliEq : li = ls.length := by
              rw [List.length_append, List.length_singleton] at hli'; omega
            subst hliEq
            rw [List.getElem_append_right le_rfl]
            simp [AirLookup.pull, hcolEq]
        · intro l hl e he tr₁ tr₂ r hprep
          rw [hlsNext] at hl
          rcases List.mem_append.mp hl with hl1 | hl2
          · exact ha l hl1 e he tr₁ tr₂ r hprep
          · simp only [List.mem_singleton] at hl2; subst hl2
            exact hargsNext e he tr₁ tr₂ r hprep
  have hzipIdx : ∀ (j : Nat) (hj : j < groupMaps.zipIdx.length),
      (groupMaps.zipIdx[j]'hj).2 = 0 + j := by
    intro j hj
    simp
  exact hinv groupMaps.zipIdx (1, [], [], []) hzipIdx rfl
    (fun _ h => by cases h) (fun _ h => by cases h)

/-- Construct fixed-table traces discharging any list of static `source.MapClaim` demands. -/
private theorem build_fixed_traces {source : Circuit.System F}
    (callableId : String → Nat) (fixedMaps : List FixedMapMeta)
    (logBlowup extDegree : Nat)
    (hfixed : FixedTablesCover source callableId fixedMaps logBlowup)
    (staticDemands : List (Message F))
    (hstatic : ∀ q ∈ staticDemands, source.MapClaim q) :
    let tblInps := lowerFixedTables (F := F) fixedMaps logBlowup
    ∃ tblTraces : List (CircuitTrace F),
      tblTraces.length = tblInps.length ∧
      List.Forall₂ CircuitAirSatisfied (tblInps.map (compileRetune logBlowup extDegree)) tblTraces ∧
      FixedTablesValid source callableId tblInps tblTraces ∧
      (List.zipWith circuitLedger (tblInps.map (compileRetune logBlowup extDegree)) tblTraces).sum =
        -(staticDemands.map fun q => Finsupp.single (encode callableId q) 1).sum := by
  dsimp only
  set tblInps := lowerFixedTables (F := F) fixedMaps logBlowup
  -- Pick a canonical witness `(ti, r, li)` for every static claim
  let wit : Message F → Nat × Nat × Nat := fun q =>
    if hq : source.MapClaim q then
      let ti := Classical.choose (hfixed.covers q hq)
      let h1 := Classical.choose_spec (hfixed.covers q hq)
      let r := Classical.choose h1.2
      let h2 := Classical.choose_spec h1.2
      let li := Classical.choose h2.2
      (ti, r, li)
    else (0, 0, 0)
  have hwitSpec : ∀ q, (hq : source.MapClaim q) →
      ∃ (hti : (wit q).1 < tblInps.length) (_ : (wit q).2.1 < hfixed.prepHeight (wit q).1)
        (hli : (wit q).2.2 < (tblInps[(wit q).1]'hti).lookups.length),
        0 < (tblInps[(wit q).1]'hti).preprocessed.height ∧
        ((tblInps[(wit q).1]'hti).lookups[(wit q).2.2]'hli).args.map
          (CircuitTrace.evalExpr ⟨hfixed.prepHeight (wit q).1, fun _ _ => 0, hfixed.prepRow (wit q).1⟩
            (wit q).2.1) =
          encode callableId q := by
    intro q hq
    simp only [wit, hq, ↓reduceDIte]
    have h1 := Classical.choose_spec (hfixed.covers q hq)
    have h2 := Classical.choose_spec h1.2
    have h3 := Classical.choose_spec h2.2
    exact ⟨h1.1, h2.1, h3.1, h3.2.1, h3.2.2⟩
  -- Build one trace per fixed-table circuit
  let mkTrace : CircuitInput F × Nat → CircuitTrace F := fun (inp, ti) =>
    if inp.preprocessed.height = 0 then
      ⟨0, fun _ _ => 0, fun _ _ => 0⟩
    else
      ⟨hfixed.prepHeight ti,
        fun r li => ((staticDemands.filter fun q => decide (wit q = (ti, r, li))).length : F),
        hfixed.prepRow ti⟩
  let tblTraces : List (CircuitTrace F) := tblInps.zipIdx.map mkTrace
  have hlen : tblTraces.length = tblInps.length := by simp [tblTraces]
  -- Enumerate all valid `(ti, r, li)` slots across all non-empty fixed tables
  let allSlots : List (Nat × Nat × Nat) :=
    (List.range tblInps.length).flatMap fun ti =>
      if hti : ti < tblInps.length then
        if (tblInps[ti]'hti).preprocessed.height = 0 then []
        else
          (List.range (hfixed.prepHeight ti)).flatMap fun r =>
            (List.range (tblInps[ti]'hti).lookups.length).map fun li => (ti, r, li)
      else []
  have hslotsNodup : allSlots.Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨?_, ?_⟩
    · intro ti _
      split_ifs with hti h0
      · exact List.nodup_nil
      · apply List.nodup_flatMap.mpr
        refine ⟨?_, ?_⟩
        · intro r _
          exact List.Nodup.map (fun _ _ h => by injection h with _ h2; injection h2) List.nodup_range
        · apply List.Pairwise.imp (fun {r₁ r₂} hne => ?_) List.nodup_range
          intro x hx1 hx2
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1
          obtain ⟨_, _, hEq⟩ := List.mem_map.mp hx2
          injection hEq with _ h2
          injection h2 with hr _
          exact hne hr.symm
      · exact List.nodup_nil
    · apply List.Pairwise.imp (fun {ti₁ ti₂} hne => ?_) List.nodup_range
      intro x hx1 hx2
      dsimp only at hx1 hx2
      split_ifs at hx1 with h1 h10
      · simp at hx1
      · split_ifs at hx2 with h2 h20
        · simp at hx2
        · obtain ⟨_, _, hx1'⟩ := List.mem_flatMap.mp hx1
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1'
          obtain ⟨_, _, hx2'⟩ := List.mem_flatMap.mp hx2
          obtain ⟨_, _, hEq⟩ := List.mem_map.mp hx2'
          injection hEq with hti _
          exact hne hti.symm
        · simp at hx2
      · simp at hx1
  have hslotsCov : ∀ q ∈ staticDemands, wit q ∈ allSlots := by
    intro q hq
    obtain ⟨hti, hr, hli, hpos, _⟩ := hwitSpec q (hstatic q hq)
    apply List.mem_flatMap.mpr
    refine ⟨(wit q).1, List.mem_range.mpr hti, ?_⟩
    have hne0 : (tblInps[(wit q).1]'hti).preprocessed.height ≠ 0 := Nat.ne_of_gt hpos
    rw [dif_pos hti, if_neg hne0]
    apply List.mem_flatMap.mpr
    refine ⟨(wit q).2.1, List.mem_range.mpr hr, ?_⟩
    exact List.mem_map.mpr ⟨(wit q).2.2, List.mem_range.mpr hli, rfl⟩
  refine ⟨tblTraces, hlen, ?_, ?_, ?_⟩
  · -- `CircuitAirSatisfied`
    rw [forall₂_iff_getElem]
    refine ⟨by simp [tblTraces], fun ti hi1 hi2 => ?_⟩
    have hti : ti < tblInps.length := by simpa using hi1
    simp only [List.getElem_map, tblTraces, List.getElem_zipIdx, zero_add]
    intro r hr
    rw [circuitRowSatisfied_retune_compile_iff]
    dsimp only [mkTrace] at hr ⊢
    split_ifs at hr ⊢ with h0
    · simp only at hr; omega
    · have hspec := lowerFixedTables_nonempty_spec fixedMaps logBlowup
        (List.getElem_mem hti) (Nat.pos_of_ne_zero h0)
      intro e he
      rw [hspec.1] at he; cases he
  · -- `FixedTablesValid`
    unfold FixedTablesValid
    rw [forall₂_iff_getElem]
    refine ⟨by simp [tblTraces], fun ti hi1 hi2 => ?_⟩
    have hti : ti < tblInps.length := by simpa using hi1
    simp only [tblTraces, List.getElem_map, List.getElem_zipIdx, zero_add]
    intro hpos r hr l hl
    have hne0 : (tblInps[ti]'hti).preprocessed.height ≠ 0 := Nat.ne_of_gt hpos
    dsimp only [mkTrace] at hr ⊢
    simp only [hne0, ↓reduceIte] at hr ⊢
    have hspec := lowerFixedTables_nonempty_spec fixedMaps logBlowup (List.getElem_mem hti) hpos
    have hvalTi := (forall₂_iff_getElem.mp hfixed.valid).2 ti hti (by simpa using hti)
    simp only [List.getElem_map, List.getElem_zipIdx, zero_add] at hvalTi
    have hargsEq : l.args.map (CircuitTrace.evalExpr
        ⟨hfixed.prepHeight ti,
          fun r li => ((staticDemands.filter fun q => decide (wit q = (ti, r, li))).length : F),
          hfixed.prepRow ti⟩ r) =
        l.args.map (CircuitTrace.evalExpr ⟨hfixed.prepHeight ti, fun _ _ => 0, hfixed.prepRow ti⟩ r) := by
      apply List.map_congr_left
      intro e he
      exact hspec.2.2 l hl e he _ _ r rfl
    rw [hargsEq]
    exact hvalTi hpos r hr l hl
  · -- Exact ledger cancellation `= -(staticDemands.map ...).sum`
    have hzip :
        (List.zipWith circuitLedger (tblInps.map (compileRetune logBlowup extDegree)) tblTraces).sum =
        ((List.range tblInps.length).map fun ti =>
          if hti : ti < tblInps.length then
            circuitLedger (compileRetune logBlowup extDegree (tblInps[ti]'hti))
              (mkTrace (tblInps[ti]'hti, ti))
          else 0).sum := by
      congr 1
      apply List.ext_getElem
      · simp [tblTraces]
      · intro ti hi1 hi2
        have hti : ti < tblInps.length := by simpa using hi2
        simp [tblTraces, hti]
    rw [hzip]
    have hflatSum : ∀ {α : Type} (xs : List α) (g : α → List (Ledger F)),
        ((xs.flatMap g).sum) = (xs.map fun x => (g x).sum).sum := by
      intro α xs g
      induction xs with
      | nil => simp
      | cons x rest ih => simp [List.flatMap_cons, List.sum_append, ih]
    have hperTi : ∀ (ti : Nat),
        (if hti : ti < tblInps.length then
          circuitLedger (compileRetune logBlowup extDegree (tblInps[ti]'hti))
            (mkTrace (tblInps[ti]'hti, ti))
        else 0) =
        ((if hti : ti < tblInps.length then
            if (tblInps[ti]'hti).preprocessed.height = 0 then []
            else
              (List.range (hfixed.prepHeight ti)).flatMap fun r =>
                (List.range (tblInps[ti]'hti).lookups.length).map fun li => (ti, r, li)
          else []).map fun slot =>
            ((staticDemands.filter fun q => decide (wit q = slot)).map fun q =>
              -(Finsupp.single (encode callableId q) (1 : F))).sum).sum := by
      intro ti
      by_cases hti : ti < tblInps.length
      · simp only [hti, ↓reduceDIte]
        by_cases h0 : (tblInps[ti]'hti).preprocessed.height = 0
        · simp [mkTrace, h0, circuitLedger]
        · have hpos : 0 < (tblInps[ti]'hti).preprocessed.height := Nat.pos_of_ne_zero h0
          have hspec := lowerFixedTables_nonempty_spec fixedMaps logBlowup (List.getElem_mem hti) hpos
          simp only [mkTrace, h0, ↓reduceIte]
          rw [circuitLedger_retune_compile_eq, List.map_flatMap, hflatSum]
          congr 1
          apply List.map_congr_left
          intro r hr
          rw [List.map_map]
          have hlenL : (tblInps[ti]'hti).lookups.length = (List.range (tblInps[ti]'hti).lookups.length).length :=
            List.length_range.symm
          rw [← sum_range_map_eq_map (tblInps[ti]'hti).lookups]
          congr 1
          apply List.map_congr_left
          intro li hliR
          have hli : li < (tblInps[ti]'hti).lookups.length := List.mem_range.mp hliR
          simp only [hli, ↓reduceDIte, Function.comp_apply]
          unfold airLookupLedger
          have hmult : ((tblInps[ti]'hti).lookups[li]'hli).multiplicity = .neg (.main li) :=
            hspec.2.1 li hli
          rw [hmult]
          simp only [CircuitTrace.evalExpr, AirExpr.eval]
          set bucket := staticDemands.filter fun q => decide (wit q = (ti, r, li))
          by_cases hemp : bucket = []
          · simp [hemp]
          · obtain ⟨q0, hq0⟩ := List.exists_mem_of_ne_nil bucket hemp
            obtain ⟨hq0In, hq0Wit⟩ := List.mem_filter.mp hq0
            have hq0Eq : wit q0 = (ti, r, li) := of_decide_eq_true hq0Wit
            have hargsEq : ∀ q ∈ bucket,
                ((tblInps[ti]'hti).lookups[li]'hli).args.map
                  (CircuitTrace.evalExpr
                    ⟨hfixed.prepHeight ti,
                      fun r li => ((staticDemands.filter fun q => decide (wit q = (ti, r, li))).length : F),
                      hfixed.prepRow ti⟩ r) =
                encode callableId q := by
              intro q hq
              obtain ⟨hqIn, hqWit⟩ := List.mem_filter.mp hq
              have hqEq : wit q = (ti, r, li) := of_decide_eq_true hqWit
              have hargPrep := hspec.2.2 _ (List.getElem_mem hli)
              have h1 : ((tblInps[ti]'hti).lookups[li]'hli).args.map
                  (CircuitTrace.evalExpr
                    ⟨hfixed.prepHeight ti,
                      fun r li => ((staticDemands.filter fun q => decide (wit q = (ti, r, li))).length : F),
                      hfixed.prepRow ti⟩ r) =
                  ((tblInps[ti]'hti).lookups[li]'hli).args.map
                    (CircuitTrace.evalExpr ⟨hfixed.prepHeight ti, fun _ _ => 0, hfixed.prepRow ti⟩ r) := by
                apply List.map_congr_left
                intro e he
                exact hargPrep e he _ _ r rfl
              rw [h1]
              obtain ⟨hti', _, hli', _, hEnc⟩ := hwitSpec q (hstatic q hqIn)
              generalize hwq : wit q = slot at hqEq hti' hli' hEnc
              subst hqEq
              exact hEnc
            have hsumConst : (bucket.map fun q => -(Finsupp.single (encode callableId q) (1 : F))).sum =
                Finsupp.single (encode callableId q0) (-(bucket.length : F)) := by
              have hallEq : ∀ q ∈ bucket, encode callableId q = encode callableId q0 := by
                intro q hq
                exact (hargsEq q hq).symm.trans (hargsEq q0 hq0)
              have hmapEq : (bucket.map fun q => -(Finsupp.single (encode callableId q) (1 : F))) =
                  bucket.map fun _ => Finsupp.single (encode callableId q0) (-1 : F) := by
                apply List.map_congr_left
                intro q hq
                rw [hallEq q hq, ← Finsupp.single_neg]
              rw [hmapEq]
              exact single_neg_one_const_sum (encode callableId q0) bucket
            rw [hargsEq q0 hq0, hsumConst]
      · simp [hti]
    have hrewrite :
        ((List.range tblInps.length).map fun ti =>
          if hti : ti < tblInps.length then
            circuitLedger (compileRetune logBlowup extDegree (tblInps[ti]'hti))
              (mkTrace (tblInps[ti]'hti, ti))
          else 0).sum =
        (allSlots.map fun slot =>
          ((staticDemands.filter fun q => decide (wit q = slot)).map fun q =>
            -(Finsupp.single (encode callableId q) (1 : F))).sum).sum := by
      unfold allSlots
      rw [List.map_flatMap, hflatSum]
      congr 1
      apply List.map_congr_left
      intro ti _
      exact hperTi ti
    rw [hrewrite, sum_filter_ledger wit (fun q => -(Finsupp.single (encode callableId q) (1 : F)))
      staticDemands allSlots hslotsNodup hslotsCov, ledger_list_sum_neg]

/-! ### 2d. Scalar & `K`-Lane Vectorized ROM Circuit Trace Construction -/

/-- Number of lanes per row for width `w` under `romLayout`. -/
private def romLayoutLanes (romLayout : RomLayout) (w : Nat) : Nat :=
  match romLayout with
  | .scalar => 1
  | .vectorized => romLanes w

private theorem romLayoutLanes_pos (romLayout : RomLayout) (w : Nat) :
    0 < romLayoutLanes romLayout w := by
  cases romLayout with
  | scalar => exact Nat.zero_lt_one
  | vectorized => exact romLanes_pos w

private theorem lowerRomCircuitsWithLayout_eq (widths : List Nat) (segmented : Bool)
    (romLayout : RomLayout) :
    lowerRomCircuitsWithLayout (F := F) widths segmented romLayout =
      widths.map fun w => lowerKLaneRomCircuit w (romLayoutLanes romLayout w) segmented := by
  cases romLayout with
  | scalar =>
      simp [lowerRomCircuitsWithLayout, lowerRomCircuits, romLayoutLanes, lowerKLaneRomCircuit]
  | vectorized =>
      simp [lowerRomCircuitsWithLayout, lowerVectorizedRomCircuits, lowerVectorizedRomCircuit,
        romLayoutLanes]

/-- Canonical payload of length `w` at address index `idx` in `rom` (zeros if absent). -/
private def romSlotPayload (rom : WidthROM F) (w idx : Nat) : List F :=
  match rom.entries.find? (fun p => decide (p.1 = (idx : F) ∧ p.2.length = w)) with
  | some (_, ws) => ws
  | none => List.replicate w 0

private theorem romSlotPayload_length (rom : WidthROM F) (w idx : Nat) :
    (romSlotPayload rom w idx).length = w := by
  unfold romSlotPayload
  cases hf : rom.entries.find? (fun p => decide (p.1 = (idx : F) ∧ p.2.length = w)) with
  | none => simp
  | some p =>
      have hp : p.1 = (idx : F) ∧ p.2.length = w := by simpa using List.find?_some hf
      exact hp.2

private theorem romSlotPayload_eq_of_mem (rom : WidthROM F) (hvalid : rom.Valid)
    {w idx : Nat} {ws : List F} (hmem : ((idx : F), ws) ∈ rom.entries) (hlen : ws.length = w) :
    romSlotPayload rom w idx = ws := by
  unfold romSlotPayload
  cases hf : rom.entries.find? (fun p => decide (p.1 = (idx : F) ∧ p.2.length = w)) with
  | none =>
      have hnone := List.find?_eq_none.mp hf ((idx : F), ws) hmem
      simp [hlen] at hnone
  | some p =>
      have hpMem := List.mem_of_find?_eq_some hf
      have hpSat : p.1 = (idx : F) ∧ p.2.length = w := by simpa using List.find?_some hf
      exact hvalid p hpMem ((idx : F), ws) hmem hpSat.1 (hpSat.2.trans hlen.symm)

/-- Total column matrix for a scalar (`K = 1`) `<ROM:w>` circuit over `[0, H)`. -/
private def scalarRomMainRow (countOf : Nat → F) (payloadOf : Nat → List F) (r col : Nat) : F :=
  if col = 0 then countOf r
  else if col = 1 then 1
  else if col = 2 then (r : F)
  else (payloadOf r).getD (col - 3) 0

/-- Total column matrix for a `K`-lane vectorized (`K > 1`) `<ROM:w>` circuit over `[0, H)`. -/
private def vecRomMainRow (w K H : Nat) (countOf : Nat → F) (payloadOf : Nat → List F)
    (r col : Nat) : F :=
  if col = 0 then ((K * r : Nat) : F)
  else
    let stride := w + 2
    let lane := (col - 1) / stride
    let off := (col - 1) % stride
    let idx := K * r + lane
    if idx < H then
      if off = 0 then countOf idx
      else if off = 1 then 1
      else (payloadOf idx).getD (off - 2) 0
    else 0

private theorem vecRomMainRow_base (w K H : Nat) (countOf : Nat → F) (payloadOf : Nat → List F)
    (r : Nat) :
    vecRomMainRow w K H countOf payloadOf r 0 = ((K * r : Nat) : F) := rfl

private theorem vecRomMainRow_count (w K H : Nat) (countOf : Nat → F) (payloadOf : Nat → List F)
    (r lane : Nat) :
    vecRomMainRow w K H countOf payloadOf r (vecCountCol w lane) =
      if K * r + lane < H then countOf (K * r + lane) else 0 := by
  have hpos : 0 < w + 2 := by omega
  unfold vecRomMainRow vecCountCol
  have hne0 : 1 + lane * (w + 2) ≠ 0 := by omega
  have hsub : 1 + lane * (w + 2) - 1 = lane * (w + 2) := by omega
  have hdiv : (lane * (w + 2)) / (w + 2) = lane := Nat.mul_div_cancel lane hpos
  have hmod : (lane * (w + 2)) % (w + 2) = 0 := Nat.mul_mod_left lane (w + 2)
  simp only [hne0, ↓reduceIte, hsub, hdiv, hmod]

private theorem vecRomMainRow_active (w K H : Nat) (countOf : Nat → F) (payloadOf : Nat → List F)
    (r lane : Nat) :
    vecRomMainRow w K H countOf payloadOf r (vecActiveCol w lane) =
      if K * r + lane < H then (1 : F) else 0 := by
  have hpos : 0 < w + 2 := by omega
  unfold vecRomMainRow vecActiveCol
  have hne0 : 1 + lane * (w + 2) + 1 ≠ 0 := by omega
  have hsub : 1 + lane * (w + 2) + 1 - 1 = 1 + lane * (w + 2) := by omega
  have hdiv : (1 + lane * (w + 2)) / (w + 2) = lane := by
    rw [Nat.add_mul_div_right 1 lane hpos]
    have hlt : 1 < w + 2 := by omega
    simp [Nat.div_eq_of_lt hlt]
  have hmod : (1 + lane * (w + 2)) % (w + 2) = 1 := by
    rw [Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [hne0, ↓reduceIte, hsub, hdiv, hmod, one_ne_zero]

private theorem vecRomMainRow_payload (w K H : Nat) (countOf : Nat → F) (payloadOf : Nat → List F)
    (r lane k : Nat) (hk : k < w) :
    vecRomMainRow w K H countOf payloadOf r (vecPayloadCol w lane k) =
      if K * r + lane < H then (payloadOf (K * r + lane)).getD k 0 else 0 := by
  have hpos : 0 < w + 2 := by omega
  unfold vecRomMainRow vecPayloadCol
  have hne0 : 1 + lane * (w + 2) + 2 + k ≠ 0 := by omega
  have hsub : 1 + lane * (w + 2) + 2 + k - 1 = (2 + k) + lane * (w + 2) := by omega
  have hlt : 2 + k < w + 2 := by omega
  have hdiv : ((2 + k) + lane * (w + 2)) / (w + 2) = lane := by
    rw [Nat.add_mul_div_right (2 + k) lane hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hmod : ((2 + k) + lane * (w + 2)) % (w + 2) = 2 + k := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  simp only [hne0, ↓reduceIte, hsub, hdiv, hmod]
  have hne1 : 2 + k ≠ 0 := by omega
  have hne2 : 2 + k ≠ 1 := by omega
  have hsub2 : 2 + k - 2 = k := by omega
  simp only [hne1, hne2, hsub2, ↓reduceIte]

private theorem telescope_memseg_sum (f : Nat → List F) :
    ∀ h : Nat,
      ((List.range h).map fun r =>
        Finsupp.single (f r) (1 : F) + Finsupp.single (f (r + 1)) (-1 : F)).sum =
      if h = 0 then 0 else Finsupp.single (f 0) (1 : F) + Finsupp.single (f h) (-1 : F)
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
      have ih := telescope_memseg_sum f (n + 1)
      have hne1 : n + 1 ≠ 0 := by omega
      have hne2 : n + 2 ≠ 0 := by omega
      simp only [hne1, hne2, ↓reduceIte] at ih ⊢
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, ih]
      have hcancel : Finsupp.single (f (n + 1)) (-1 : F) + Finsupp.single (f (n + 1)) (1 : F) = 0 := by
        rw [← Finsupp.single_add]; simp
      have hre :
          (Finsupp.single (f 0) (1 : F) + Finsupp.single (f (n + 1)) (-1 : F)) +
            (Finsupp.single (f (n + 1)) (1 : F) + Finsupp.single (f (n + 2)) (-1 : F)) =
          Finsupp.single (f 0) (1 : F) +
            (Finsupp.single (f (n + 1)) (-1 : F) + Finsupp.single (f (n + 1)) (1 : F)) +
            Finsupp.single (f (n + 2)) (-1 : F) := by abel
      rw [hre, hcancel, add_zero]

private theorem foldl_add_evalExpr (tr : CircuitTrace F) (r : Nat)
    (e0 : AirExpr F) (g : Nat → AirExpr F) :
    ∀ n : Nat,
      tr.evalExpr r ((List.range n).foldl (fun acc i => AirExpr.add acc (g i)) e0) =
        tr.evalExpr r e0 + ((List.range n).map fun i => tr.evalExpr r (g i)).sum
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      change tr.evalExpr r _ + tr.evalExpr r (g n) = _
      rw [foldl_add_evalExpr tr r e0 g n]
      ring

private theorem sum_range_lt_indicator (a H : Nat) :
    ∀ K : Nat,
      ((List.range K).map fun l => if a + l < H then (1 : F) else 0).sum =
        ((min (a + K) H - a : Nat) : F)
  | 0 => by simp
  | K + 1 => by
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, sum_range_lt_indicator a H K]
      by_cases hlt : a + K < H
      · simp only [hlt, ↓reduceIte]
        have hnat : min (a + K) H - a + 1 = min (a + (K + 1)) H - a := by omega
        rw [← hnat]; push_cast; ring
      · simp only [hlt, ↓reduceIte, add_zero]
        have hnat : min (a + K) H - a = min (a + (K + 1)) H - a := by omega
        rw [hnat]

private theorem range_getD_eq_self (xs : List F) :
    (List.range xs.length).map (fun k => xs.getD k 0) = xs := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have hi : i < xs.length := by simpa using hi2
    simp [hi]

/-- Single `<ROM:w>` circuit forward trace construction (uniformly handling both scalar `K = 1`
and vectorized `K > 1`, and both `segmented = false` and `segmented = true`). -/
private theorem build_single_rom_trace (w K H : Nat) (hK : 0 < K) (segmented : Bool)
    (logBlowup extDegree : Nat) (countOf : Nat → F) (payloadOf : Nat → List F)
    (hpayLen : ∀ idx, (payloadOf idx).length = w) :
    let inp := lowerKLaneRomCircuit (F := F) w K segmented
    ∃ tr : CircuitTrace F,
      tr.height ≤ H ∧
      CircuitAirSatisfied (compileRetune logBlowup extDegree inp) tr ∧
      circuitLedger (compileRetune logBlowup extDegree inp) tr +
        (if segmented then
          if H = 0 then 0
          else Finsupp.single [(memsegTag : F), (w : F), (H : F)] 1 +
            Finsupp.single [(memsegTag : F), (w : F), (0 : F)] (-1)
        else 0) =
      ((List.range H).map fun (idx : Nat) =>
        Finsupp.single ([(romTag : F), (w : F), (idx : F)] ++ payloadOf idx) (-countOf idx)).sum := by
  dsimp only
  by_cases hK1 : K ≤ 1
  · -- Scalar ROM circuit (`K = 1`)
    have hinp : lowerKLaneRomCircuit (F := F) w K segmented = lowerScalarRomCircuit w segmented := by
      simp [lowerKLaneRomCircuit, hK1]
    rw [hinp]
    let tr : CircuitTrace F := ⟨H, scalarRomMainRow countOf payloadOf, fun _ _ => 0⟩
    refine ⟨tr, le_rfl, ?_, ?_⟩
    · intro r hr
      rw [circuitRowSatisfied_retune_compile_iff]
      intro e he
      unfold lowerScalarRomCircuit at he
      dsimp only at he
      have hbase : ∀ e' ∈ [
          AirExpr.mul (.main 1) (.sub (.main 1) (.const (1 : F))),
          AirExpr.mul (.main 0) (.sub (.const (1 : F)) (.main 1)),
          AirExpr.mul (.mul .isTransition (.mainNext 1)) (.sub (.main 1) (.const (1 : F))),
          AirExpr.mul (.mul .isTransition (.mainNext 1)) (.sub (.sub (.mainNext 2) (.main 2)) (.const (1 : F)))
        ], tr.evalExpr r e' = 0 := by
        intro e' he'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
        rcases he' with rfl | rfl | rfl | rfl
        · simp [tr, CircuitTrace.evalExpr, AirExpr.eval, scalarRomMainRow]
        · simp [tr, CircuitTrace.evalExpr, AirExpr.eval, scalarRomMainRow]
        · simp [tr, CircuitTrace.evalExpr, AirExpr.eval, scalarRomMainRow]
        · by_cases hlt : r + 1 < H
          · simp only [tr, CircuitTrace.evalExpr, CircuitTrace.nextRow, AirExpr.eval,
              hlt, ↓reduceIte, scalarRomMainRow, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              OfNat.ofNat_ne_zero]
            push_cast; ring
          · simp [tr, CircuitTrace.evalExpr, AirExpr.eval, hlt]
      cases segmented
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hbase e he
        · by_cases hr0 : r = 0
          · subst hr0; simp [tr, CircuitTrace.evalExpr, AirExpr.eval, scalarRomMainRow]
          · simp [tr, CircuitTrace.evalExpr, AirExpr.eval, hr0]
      · simp only [↓reduceIte] at he
        exact hbase e he
    · rw [circuitLedger_retune_compile_eq]
      have hromRow : ∀ r,
          airLookupLedger tr r
            (AirLookup.pull (.main 0)
              ([.const (romTag : F), .const (w : F), .main 2] ++
                (List.range w).map fun k => AirExpr.main (3 + k))) =
          Finsupp.single ([(romTag : F), (w : F), (r : F)] ++ payloadOf r) (-countOf r) := by
        intro r
        unfold airLookupLedger AirLookup.pull
        simp only [CircuitTrace.evalExpr, AirExpr.eval, tr, scalarRomMainRow, ↓reduceIte,
          OfNat.ofNat_ne_zero, Nat.one_ne_zero, OfNat.ofNat_ne_one, List.map_append,
          List.map_cons, List.map_nil, List.map_map]
        congr 1; congr 1
        have hpay : ((List.range w).map (fun k => (payloadOf r).getD (3 + k - 3) 0)) = payloadOf r := by
          have h1 : (List.range w).map (fun k => (payloadOf r).getD (3 + k - 3) 0) =
              (List.range (payloadOf r).length).map (fun k => (payloadOf r).getD k 0) := by
            rw [hpayLen r]
            apply List.map_congr_left
            intro k _; simp
          rw [h1, range_getD_eq_self]
        have hne0 : ∀ k : Nat, 3 + k ≠ 0 := by omega
        have hne1 : ∀ k : Nat, 3 + k ≠ 1 := by omega
        have hne2 : ∀ k : Nat, 3 + k ≠ 2 := by omega
        simpa [Function.comp_def, CircuitTrace.evalExpr, AirExpr.eval, tr, scalarRomMainRow,
          hne0, hne1, hne2] using hpay
      cases segmented
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, lowerScalarRomCircuit,
          List.map_singleton, List.sum_singleton]
        congr 1
        apply List.map_congr_left
        intro r _
        exact hromRow r
      · simp only [↓reduceIte, lowerScalarRomCircuit, List.cons_append, List.nil_append,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have hsplit : ∀ (rs : List Nat) (f g : Nat → Ledger F),
            (rs.map fun r => f r + g r).sum = (rs.map f).sum + (rs.map g).sum := by
          intro rs f g
          induction rs with
          | nil => simp
          | cons x rest ih => simp only [List.map_cons, List.sum_cons, ih]; abel
        rw [hsplit]
        have hmemseg :
            ((List.range H).map fun r =>
              airLookupLedger tr r (AirLookup.push (.main 1) [.const (memsegTag : F), .const (w : F), .main 2]) +
              airLookupLedger tr r (AirLookup.pull (.main 1) [.const (memsegTag : F), .const (w : F), .add (.main 2) (.const (1 : F))])).sum =
            if H = 0 then 0 else
              Finsupp.single [(memsegTag : F), (w : F), (0 : F)] (1 : F) +
              Finsupp.single [(memsegTag : F), (w : F), (H : F)] (-1 : F) := by
          have h := telescope_memseg_sum (fun (r : Nat) => [(memsegTag : F), (w : F), (r : F)]) H
          simp only [Nat.cast_zero] at h
          rw [← h]
          congr 1
          apply List.map_congr_left
          intro r _
          simp [airLookupLedger, AirLookup.push, AirLookup.pull, CircuitTrace.evalExpr, AirExpr.eval,
            tr, scalarRomMainRow, Nat.cast_add]
        have hromPart : ((List.range H).map fun r =>
            airLookupLedger tr r (AirLookup.pull (.main 0)
              ([.const (romTag : F), .const (w : F), .main 2] ++
                (List.range w).map fun k => AirExpr.main (3 + k)))).sum =
            ((List.range H).map fun (idx : Nat) =>
              Finsupp.single ([(romTag : F), (w : F), (idx : F)] ++ payloadOf idx) (-countOf idx)).sum := by
          congr 1; apply List.map_congr_left; intro r _; exact hromRow r
        simp only [List.cons_append, List.nil_append] at hromPart
        have htrH : tr.height = H := rfl
        rw [htrH, hromPart, hmemseg]
        by_cases hH0 : H = 0
        · simp [hH0]
        · simp only [hH0, ↓reduceIte]
          have hc1 : Finsupp.single [(memsegTag : F), (w : F), (0 : F)] (1 : F) +
              Finsupp.single [(memsegTag : F), (w : F), (0 : F)] (-1 : F) = 0 := by
            rw [← Finsupp.single_add]; simp
          have hc2 : Finsupp.single [(memsegTag : F), (w : F), (H : F)] (-1 : F) +
              Finsupp.single [(memsegTag : F), (w : F), (H : F)] (1 : F) = 0 := by
            rw [← Finsupp.single_add]; simp
          calc
            _ = ((List.range H).map fun (idx : Nat) =>
                  Finsupp.single ((romTag : F) :: (w : F) :: (idx : F) :: payloadOf idx) (-countOf idx)).sum +
                (Finsupp.single [(memsegTag : F), (w : F), (0 : F)] (1 : F) +
                  Finsupp.single [(memsegTag : F), (w : F), (0 : F)] (-1 : F)) +
                (Finsupp.single [(memsegTag : F), (w : F), (H : F)] (-1 : F) +
                  Finsupp.single [(memsegTag : F), (w : F), (H : F)] (1 : F)) := by abel
            _ = _ := by rw [hc1, hc2, add_zero, add_zero]
  · -- `K`-lane vectorized ROM circuit (`K ≥ 2`)
    have hKge2 : 2 ≤ K := by omega
    have hnotLe1 : ¬ K ≤ 1 := hK1
    let height := if H = 0 then 0 else (H + K - 1) / K
    have hHleKH : H ≤ K * height := by
      dsimp only [height]
      by_cases hH0 : H = 0
      · simp [hH0]
      · simp only [hH0, ↓reduceIte]
        have h1 := Nat.div_add_mod (H + K - 1) K
        have h2 := Nat.mod_lt (H + K - 1) hK
        omega
    have hKrLtH : ∀ r < height, K * r < H := by
      intro r hr
      dsimp only [height] at hr
      by_cases hH0 : H = 0
      · simp [hH0] at hr
      · simp only [hH0, ↓reduceIte] at hr
        have h1 : K * (r + 1) ≤ H + K - 1 := by
          have := Nat.mul_le_mul_left K (Nat.succ_le_of_lt hr)
          exact this.trans (Nat.mul_div_le (H + K - 1) K)
        have h2 : K * (r + 1) = K * r + K := by rw [Nat.mul_add, Nat.mul_one]
        omega
    have hheightLe : height ≤ H := by
      dsimp only [height]
      by_cases hH0 : H = 0
      · simp [hH0]
      · simp only [hH0, ↓reduceIte]
        have hH1 : 1 ≤ H := Nat.pos_of_ne_zero hH0
        have hmul : H + K - 1 ≤ K * H := by
          have hKH : K * H = K * (H - 1) + K := by
            conv_lhs => rw [← Nat.sub_add_cancel hH1]
            rw [Nat.mul_add, Nat.mul_one]
          have hle : H - 1 ≤ K * (H - 1) := Nat.le_mul_of_pos_left _ hK
          omega
        exact Nat.div_le_of_le_mul hmul
    let tr : CircuitTrace F := ⟨height, vecRomMainRow w K H countOf payloadOf, fun _ _ => 0⟩
    refine ⟨tr, hheightLe, ?_, ?_⟩
    · -- AIR constraints for `K`-lane vectorized ROM
      intro r hr
      rw [circuitRowSatisfied_retune_compile_iff]
      intro e he
      unfold lowerKLaneRomCircuit at he
      simp only [hnotLe1, ↓reduceIte] at he
      have hbase : ∀ e' ∈
          ((List.range K).flatMap fun lane =>
            [AirExpr.mul (.main (vecActiveCol w lane)) (.sub (.main (vecActiveCol w lane)) (.const (1 : F))),
             AirExpr.mul (.main (vecCountCol w lane)) (.sub (.const (1 : F)) (.main (vecActiveCol w lane)))]) ++
          ((List.range (K - 1)).map fun lane =>
            AirExpr.mul (.main (vecActiveCol w (lane + 1))) (.sub (.const (1 : F)) (.main (vecActiveCol w lane)))) ++
          [AirExpr.mul (.mul .isTransition (.mainNext (vecActiveCol w 0)))
              (.sub (.main (vecActiveCol w (K - 1))) (.const (1 : F))),
           AirExpr.mul (.mul .isTransition (.mainNext (vecActiveCol w 0)))
              (.sub (.sub (.mainNext 0) (.main 0)) (.const (K : F)))],
          tr.evalExpr r e' = 0 := by
        intro e' he'
        rcases List.mem_append.mp he' with he12 | he3
        · rcases List.mem_append.mp he12 with he1 | he2
          · obtain ⟨lane, _, hpair⟩ := List.mem_flatMap.mp he1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
            rcases hpair with rfl | rfl
            · simp only [tr, CircuitTrace.evalExpr, AirExpr.eval, vecRomMainRow_active]
              split_ifs <;> ring
            · simp only [tr, CircuitTrace.evalExpr, AirExpr.eval, vecRomMainRow_count,
                vecRomMainRow_active]
              split_ifs <;> ring
          · obtain ⟨lane, _, rfl⟩ := List.mem_map.mp he2
            simp only [tr, CircuitTrace.evalExpr, AirExpr.eval, vecRomMainRow_active]
            by_cases hlt1 : K * r + (lane + 1) < H
            · have hlt0 : K * r + lane < H := by omega
              simp [hlt1, hlt0]
            · simp [hlt1]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he3
          rcases he3 with rfl | rfl
          · by_cases htr : r + 1 < height
            · have hnextLt : K * (r + 1) < H := hKrLtH (r + 1) htr
              have hlastLt : K * r + (K - 1) < H := by
                have : K * (r + 1) = K * r + K := by rw [Nat.mul_add, Nat.mul_one]
                omega
              simp [tr, CircuitTrace.evalExpr, AirExpr.eval, htr, vecRomMainRow_active, hlastLt]
            · simp [tr, CircuitTrace.evalExpr, AirExpr.eval, htr]
          · by_cases htr : r + 1 < height
            · simp only [tr, CircuitTrace.evalExpr, CircuitTrace.nextRow, AirExpr.eval, htr,
                ↓reduceIte, vecRomMainRow_base]
              have hmul : K * (r + 1) = K * r + K := by rw [Nat.mul_add, Nat.mul_one]
              rw [hmul]; push_cast; ring
            · simp [tr, CircuitTrace.evalExpr, AirExpr.eval, htr]
      cases segmented
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hbase e (by simpa [List.mem_append, or_assoc] using he)
        · by_cases hr0 : r = 0
          · subst hr0; simp [tr, CircuitTrace.evalExpr, AirExpr.eval, vecRomMainRow_base]
          · simp [tr, CircuitTrace.evalExpr, AirExpr.eval, hr0]
      · simp only [↓reduceIte] at he
        exact hbase e he
    · -- Ledger equality for `K`-lane vectorized ROM
      rw [circuitLedger_retune_compile_eq]
      unfold lowerKLaneRomCircuit
      simp only [hnotLe1, ↓reduceIte]
      have hromLane : ∀ (r lane : Nat),
          airLookupLedger tr r
            (AirLookup.pull (.main (vecCountCol w lane))
              ([.const (romTag : F), .const (w : F),
                if lane == 0 then .main 0 else .add (.main 0) (.const (lane : F))] ++
                (List.range w).map fun k => AirExpr.main (vecPayloadCol w lane k))) =
          if K * r + lane < H then
            Finsupp.single ([(romTag : F), (w : F), ((K * r + lane : Nat) : F)] ++
              payloadOf (K * r + lane)) (-countOf (K * r + lane))
          else 0 := by
        intro r lane
        unfold airLookupLedger AirLookup.pull
        simp only [CircuitTrace.evalExpr, AirExpr.eval, tr, vecRomMainRow_count]
        by_cases hlt : K * r + lane < H
        · simp only [hlt, ↓reduceIte]
          congr 1
          simp only [List.map_append, List.map_cons, List.map_nil, List.map_map]
          have haddr : (if (lane == 0) = true then AirExpr.main 0
              else AirExpr.add (.main 0) (.const (lane : F))).eval
                (vecRomMainRow w K H countOf payloadOf r) (tr.nextRow r) (tr.prepRow r)
                (if r = 0 then 1 else 0) (if r + 1 = height then 1 else 0)
                (if r + 1 < height then 1 else 0) = ((K * r + lane : Nat) : F) := by
            by_cases hl0 : lane = 0
            · subst hl0; simp [AirExpr.eval, vecRomMainRow_base]
            · have hbeq : (lane == 0) = false := beq_false_of_ne hl0
              simp [hbeq, AirExpr.eval, vecRomMainRow_base, Nat.cast_add]
          have hpay : (List.range w).map (fun k =>
              vecRomMainRow w K H countOf payloadOf r (vecPayloadCol w lane k)) =
              payloadOf (K * r + lane) := by
            have h1 : (List.range w).map (fun k =>
                vecRomMainRow w K H countOf payloadOf r (vecPayloadCol w lane k)) =
                (List.range (payloadOf (K * r + lane)).length).map
                  (fun k => (payloadOf (K * r + lane)).getD k 0) := by
              rw [hpayLen (K * r + lane)]
              apply List.map_congr_left
              intro k hk
              rw [vecRomMainRow_payload w K H countOf payloadOf r lane k (List.mem_range.mp hk),
                if_pos hlt]
            rw [h1, range_getD_eq_self]
          simp only [CircuitTrace.evalExpr, AirExpr.eval, Function.comp_def] at haddr ⊢
          rw [haddr, hpay]
        · simp [hlt]
      have hromGrid :
          ((List.range height).map fun r =>
            ((List.range K).map fun lane =>
              if K * r + lane < H then
                Finsupp.single ([(romTag : F), (w : F), ((K * r + lane : Nat) : F)] ++
                  payloadOf (K * r + lane)) (-countOf (K * r + lane))
              else 0).sum).sum =
          ((List.range H).map fun (idx : Nat) =>
            Finsupp.single ([(romTag : F), (w : F), (idx : F)] ++ payloadOf idx) (-countOf idx)).sum := by
        let g : Nat → Ledger F := fun idx =>
          Finsupp.single ([(romTag : F), (w : F), (idx : F)] ++ payloadOf idx) (-countOf idx)
        have hblock : ∀ (m : Nat),
            ((List.range m).map fun r =>
              ((List.range K).map fun lane => if K * r + lane < H then g (K * r + lane) else 0).sum).sum =
            ((List.range (K * m)).map fun idx => if idx < H then g idx else 0).sum := by
          intro m
          induction m with
          | zero => simp
          | succ n ih =>
              rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
                List.sum_singleton, ih]
              have hmul : K * (n + 1) = K * n + K := by rw [Nat.mul_add, Nat.mul_one]
              rw [hmul, List.range_add, List.map_append, List.sum_append, List.map_map]
              rfl
        rw [hblock height]
        have htrunc : ∀ (M : Nat), H ≤ M →
            ((List.range M).map fun idx => if idx < H then g idx else 0).sum =
            ((List.range H).map g).sum := by
          intro M hle
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
          rw [List.range_add, List.map_append, List.sum_append]
          have h1 : ((List.range H).map fun idx => if idx < H then g idx else 0) = (List.range H).map g := by
            apply List.map_congr_left
            intro idx hidx
            rw [if_pos (List.mem_range.mp hidx)]
          have h2 : (((List.range d).map (H + ·)).map fun idx => if idx < H then g idx else 0).sum = 0 := by
            apply List.sum_eq_zero
            intro v hv
            obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hv
            obtain ⟨k, _, rfl⟩ := List.mem_map.mp hidx
            have hnot : ¬ H + k < H := by omega
            simp [hnot]
          rw [h1, h2, add_zero]
        exact htrunc (K * height) hHleKH
      have hromRowSum : ∀ r,
          (((List.range K).map fun lane =>
            AirLookup.pull (.main (vecCountCol w lane))
              ([.const (romTag : F), .const (w : F),
                if lane == 0 then .main 0 else .add (.main 0) (.const (lane : F))] ++
                (List.range w).map fun k => AirExpr.main (vecPayloadCol w lane k))).map
            (airLookupLedger tr r)).sum =
          ((List.range K).map fun lane =>
            if K * r + lane < H then
              Finsupp.single ([(romTag : F), (w : F), ((K * r + lane : Nat) : F)] ++
                payloadOf (K * r + lane)) (-countOf (K * r + lane))
            else 0).sum := by
        intro r
        rw [List.map_map]
        congr 1
        apply List.map_congr_left
        intro lane _
        exact hromLane r lane
      cases segmented
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have hmapEq :
            ((List.range height).map fun r =>
              (((List.range K).map fun lane =>
                AirLookup.pull (.main (vecCountCol w lane))
                  ([.const (romTag : F), .const (w : F),
                    if lane == 0 then .main 0 else .add (.main 0) (.const (lane : F))] ++
                    (List.range w).map fun k => AirExpr.main (vecPayloadCol w lane k))).map
                (airLookupLedger tr r)).sum) =
            ((List.range height).map fun r =>
              ((List.range K).map fun lane =>
                if K * r + lane < H then
                  Finsupp.single ([(romTag : F), (w : F), ((K * r + lane : Nat) : F)] ++
                    payloadOf (K * r + lane)) (-countOf (K * r + lane))
                else 0).sum) := by
          apply List.map_congr_left
          intro r _
          exact hromRowSum r
        rw [hmapEq]
        exact hromGrid
      · simp only [↓reduceIte, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero]
        have hsplit : ∀ (rs : List Nat) (f g : Nat → Ledger F),
            (rs.map fun r => f r + g r).sum = (rs.map f).sum + (rs.map g).sum := by
          intro rs f g
          induction rs with
          | nil => simp
          | cons x rest ih => simp only [List.map_cons, List.sum_cons, ih]; abel
        rw [hsplit]
        have hromPart :
            ((List.range height).map fun r =>
              (((List.range K).map fun lane =>
                AirLookup.pull (.main (vecCountCol w lane))
                  ([.const (romTag : F), .const (w : F),
                    if lane == 0 then .main 0 else .add (.main 0) (.const (lane : F))] ++
                    (List.range w).map fun k => AirExpr.main (vecPayloadCol w lane k))).map
                (airLookupLedger tr r)).sum).sum =
            ((List.range H).map fun (idx : Nat) =>
              Finsupp.single ([(romTag : F), (w : F), (idx : F)] ++ payloadOf idx) (-countOf idx)).sum := by
          rw [← hromGrid]
          congr 1
          apply List.map_congr_left
          intro r _
          exact hromRowSum r
        have hmemsegPart :
            ((List.range height).map fun r =>
              airLookupLedger tr r
                (AirLookup.push (.main (vecActiveCol w 0))
                  [.const (memsegTag : F), .const (w : F), .main 0]) +
              airLookupLedger tr r
                (AirLookup.pull (.main (vecActiveCol w 0))
                  [.const (memsegTag : F), .const (w : F),
                   .add (.main 0)
                     ((List.range (K - 1)).foldl
                       (fun acc i => .add acc (.main (vecActiveCol w (i + 1))))
                       (.main (vecActiveCol w 0)))])).sum =
            if H = 0 then 0 else
              Finsupp.single [(memsegTag : F), (w : F), (0 : F)] (1 : F) +
              Finsupp.single [(memsegTag : F), (w : F), (H : F)] (-1 : F) := by
          let fSeg : Nat → List F := fun r => [(memsegTag : F), (w : F), ((min (K * r) H : Nat) : F)]
          have htele := telescope_memseg_sum fSeg height
          have hrowSeg : ∀ r ∈ List.range height,
              airLookupLedger tr r
                (AirLookup.push (.main (vecActiveCol w 0))
                  [.const (memsegTag : F), .const (w : F), .main 0]) +
              airLookupLedger tr r
                (AirLookup.pull (.main (vecActiveCol w 0))
                  [.const (memsegTag : F), .const (w : F),
                   .add (.main 0)
                     ((List.range (K - 1)).foldl
                       (fun acc i => .add acc (.main (vecActiveCol w (i + 1))))
                       (.main (vecActiveCol w 0)))]) =
              Finsupp.single (fSeg r) (1 : F) + Finsupp.single (fSeg (r + 1)) (-1 : F) := by
            intro r hr
            have hrLt : r < height := List.mem_range.mp hr
            have hKr : K * r < H := hKrLtH r hrLt
            have hact0 : tr.evalExpr r (.main (vecActiveCol w 0)) = 1 := by
              simp [tr, CircuitTrace.evalExpr, AirExpr.eval, vecRomMainRow_active, hKr]
            have hsumAct :
                tr.evalExpr r ((List.range (K - 1)).foldl
                  (fun acc i => .add acc (.main (vecActiveCol w (i + 1))))
                  (.main (vecActiveCol w 0))) =
                ((min (K * (r + 1)) H - K * r : Nat) : F) := by
              rw [foldl_add_evalExpr]
              have h1 : tr.evalExpr r (.main (vecActiveCol w 0)) +
                  ((List.range (K - 1)).map fun i => tr.evalExpr r (.main (vecActiveCol w (i + 1)))).sum =
                  ((List.range K).map fun l => if K * r + l < H then (1 : F) else 0).sum := by
                have hKeq : K = (K - 1) + 1 := by omega
                have hrangeK : List.range K = 0 :: (List.range (K - 1)).map (· + 1) := by
                  conv_lhs => rw [hKeq]
                  exact List.range_succ_eq_map
                rw [hrangeK, List.map_cons, List.sum_cons, List.map_map]
                simp only [Nat.add_zero, hKr, ↓reduceIte, hact0]
                congr 1; congr 1
                apply List.map_congr_left
                intro i _
                simp [tr, CircuitTrace.evalExpr, AirExpr.eval, vecRomMainRow_active]
              rw [h1, sum_range_lt_indicator (K * r) H K]
              have hmul : K * r + K = K * (r + 1) := by rw [Nat.mul_add, Nat.mul_one]
              rw [hmul]
            have hminR : min (K * r) H = K * r := Nat.min_eq_left (Nat.le_of_lt hKr)
            have hleNext : K * r ≤ min (K * (r + 1)) H := by
              have h1 : K * r ≤ K * (r + 1) := Nat.mul_le_mul_left K (Nat.le_succ r)
              exact le_min h1 (Nat.le_of_lt hKr)
            have hbasePlus : tr.evalExpr r (.add (.main 0)
                ((List.range (K - 1)).foldl
                  (fun acc i => .add acc (.main (vecActiveCol w (i + 1))))
                  (.main (vecActiveCol w 0)))) = ((min (K * (r + 1)) H : Nat) : F) := by
              change tr.evalExpr r (.main 0) + tr.evalExpr r _ = _
              rw [hsumAct]
              simp only [tr, CircuitTrace.evalExpr, AirExpr.eval, vecRomMainRow_base]
              rw [← Nat.cast_add, Nat.add_sub_cancel' hleNext]
            unfold airLookupLedger AirLookup.push AirLookup.pull fSeg
            simp only [List.map_cons, List.map_nil]
            change Finsupp.single [(memsegTag : F), (w : F), tr.evalExpr r (.main 0)]
                (tr.evalExpr r (.main (vecActiveCol w 0))) +
              Finsupp.single [(memsegTag : F), (w : F),
                tr.evalExpr r (.add (.main 0)
                  ((List.range (K - 1)).foldl
                    (fun acc i => .add acc (.main (vecActiveCol w (i + 1))))
                    (.main (vecActiveCol w 0))))]
                (-(tr.evalExpr r (.main (vecActiveCol w 0)))) = _
            have hbase0 : tr.evalExpr r (.main 0) = ((K * r : Nat) : F) := by
              simp [tr, CircuitTrace.evalExpr, AirExpr.eval, vecRomMainRow_base]
            rw [hbase0, hact0, hbasePlus, hminR]
          have heqSum : ((List.range height).map fun r =>
              airLookupLedger tr r
                (AirLookup.push (.main (vecActiveCol w 0))
                  [.const (memsegTag : F), .const (w : F), .main 0]) +
              airLookupLedger tr r
                (AirLookup.pull (.main (vecActiveCol w 0))
                  [.const (memsegTag : F), .const (w : F),
                   .add (.main 0)
                     ((List.range (K - 1)).foldl
                       (fun acc i => .add acc (.main (vecActiveCol w (i + 1))))
                       (.main (vecActiveCol w 0)))])).sum =
              ((List.range height).map fun r =>
                Finsupp.single (fSeg r) (1 : F) + Finsupp.single (fSeg (r + 1)) (-1 : F)).sum := by
            congr 1
            exact List.map_congr_left hrowSeg
          rw [heqSum, htele]
          by_cases hH0 : H = 0
          · have hh0 : height = 0 := by simp [height, hH0]
            simp [hH0, hh0]
          · have hhNe0 : height ≠ 0 := by
              dsimp only [height]
              simp only [hH0, ↓reduceIte]
              have hge : K ≤ H + K - 1 := by omega
              exact Nat.ne_of_gt (Nat.div_pos hge hK)
            have hf0 : fSeg 0 = [(memsegTag : F), (w : F), (0 : F)] := by simp [fSeg]
            have hfH : fSeg height = [(memsegTag : F), (w : F), (H : F)] := by
              simp [fSeg, Nat.min_eq_right hHleKH]
            simp [hH0, hhNe0, hf0, hfH]
        rw [hromPart, hmemsegPart]
        by_cases hH0 : H = 0
        · simp [hH0]
        · simp only [hH0, ↓reduceIte]
          have hc1 : Finsupp.single [(memsegTag : F), (w : F), (0 : F)] (1 : F) +
              Finsupp.single [(memsegTag : F), (w : F), (0 : F)] (-1 : F) = 0 := by
            rw [← Finsupp.single_add]; simp
          have hc2 : Finsupp.single [(memsegTag : F), (w : F), (H : F)] (-1 : F) +
              Finsupp.single [(memsegTag : F), (w : F), (H : F)] (1 : F) = 0 := by
            rw [← Finsupp.single_add]; simp
          calc
            _ = ((List.range H).map fun (idx : Nat) =>
                  Finsupp.single ([(romTag : F), (w : F), (idx : F)] ++ payloadOf idx) (-countOf idx)).sum +
                (Finsupp.single [(memsegTag : F), (w : F), (0 : F)] (1 : F) +
                  Finsupp.single [(memsegTag : F), (w : F), (0 : F)] (-1 : F)) +
                (Finsupp.single [(memsegTag : F), (w : F), (H : F)] (-1 : F) +
                  Finsupp.single [(memsegTag : F), (w : F), (H : F)] (1 : F)) := by abel
            _ = _ := by rw [hc1, hc2, add_zero, add_zero]

/-- Construct all width-partitioned ROM traces (scalar or `K`-lane vectorized, standalone or
segmented) discharging `romDemands`. -/
private theorem build_rom_traces (rom : WidthROM F) (hromValid : rom.Valid)
    (romWidths : List Nat) (H : Nat) (hidx : RomIndexedAt rom romWidths H)
    (logBlowup extDegree : Nat) (segmented : Bool) (romLayout : RomLayout)
    (romDemands : List (F × WireValue F))
    (hdemIn : ∀ e ∈ romDemands, e ∈ (Erasure.rawROM rom).entries) :
    let romInps := lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout
    ∃ romTraces : List (CircuitTrace F),
      romTraces.length = romInps.length ∧
      (∀ tr ∈ romTraces, tr.height ≤ H) ∧
      List.Forall₂ CircuitAirSatisfied (romInps.map (compileRetune logBlowup extDegree)) romTraces ∧
      (List.zipWith circuitLedger (romInps.map (compileRetune logBlowup extDegree)) romTraces).sum +
        romBoundaryLedger romWidths H segmented =
        -(romDemands.map fun e => Finsupp.single (encodeRom e) 1).sum := by
  dsimp only
  set romInps := lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout
  -- Assign each demand `e` its unique `(w, idx)` pair
  let countAt : Nat → Nat → F := fun w idx =>
    ((romDemands.filter fun e => decide (e.2.words.length = w ∧ e.1 = (idx : F))).length : F)
  have hone : ∀ w ∈ romWidths,
      ∃ tr : CircuitTrace F,
        tr.height ≤ H ∧
        CircuitAirSatisfied
          (compileRetune logBlowup extDegree (lowerKLaneRomCircuit w (romLayoutLanes romLayout w) segmented))
          tr ∧
        circuitLedger
          (compileRetune logBlowup extDegree (lowerKLaneRomCircuit w (romLayoutLanes romLayout w) segmented))
          tr +
          (if segmented then
            if H = 0 then 0
            else Finsupp.single [(memsegTag : F), (w : F), (H : F)] 1 +
              Finsupp.single [(memsegTag : F), (w : F), (0 : F)] (-1)
          else 0) =
        ((List.range H).map fun (idx : Nat) =>
          Finsupp.single ([(romTag : F), (w : F), (idx : F)] ++ romSlotPayload rom w idx)
            (-countAt w idx)).sum := fun w _ =>
    build_single_rom_trace w (romLayoutLanes romLayout w) H (romLayoutLanes_pos romLayout w)
      segmented logBlowup extDegree (countAt w) (romSlotPayload rom w) (romSlotPayload_length rom w)
  let trOf : Nat → CircuitTrace F := fun w =>
    if hw : w ∈ romWidths then Classical.choose (hone w hw)
    else ⟨0, fun _ _ => 0, fun _ _ => 0⟩
  let romTraces : List (CircuitTrace F) := romWidths.map trOf
  have hinpEq : romInps = romWidths.map fun w =>
      lowerKLaneRomCircuit w (romLayoutLanes romLayout w) segmented :=
    lowerRomCircuitsWithLayout_eq romWidths segmented romLayout
  refine ⟨romTraces, by simp [romTraces, hinpEq], ?_, ?_, ?_⟩
  · intro tr htr
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp htr
    simp only [trOf, hw, ↓reduceDIte]
    exact (Classical.choose_spec (hone w hw)).1
  · rw [hinpEq, List.map_map, forall₂_iff_getElem]
    refine ⟨by simp [romTraces], fun i hi1 hi2 => ?_⟩
    have hi : i < romWidths.length := by simpa using hi1
    simp only [List.getElem_map, romTraces, Function.comp_apply, trOf,
      List.getElem_mem hi, ↓reduceDIte]
    exact (Classical.choose_spec (hone (romWidths[i]'hi) (List.getElem_mem hi))).2.1
  · -- Sum over all `w ∈ romWidths` and `idx < H` matches `-(romDemands.map ...).sum`
    have hzip :
        (List.zipWith circuitLedger (romInps.map (compileRetune logBlowup extDegree)) romTraces).sum +
          romBoundaryLedger romWidths H segmented =
        (romWidths.map fun (w : Nat) =>
          ((List.range H).map fun (idx : Nat) =>
            Finsupp.single ([(romTag : F), (w : F), (idx : F)] ++ romSlotPayload rom w idx)
              (-countAt w idx)).sum).sum := by
      rw [hinpEq, List.map_map]
      have hzipList :
          (List.zipWith circuitLedger
            (romWidths.map (compileRetune logBlowup extDegree ∘
              fun w => lowerKLaneRomCircuit w (romLayoutLanes romLayout w) segmented))
            romTraces) =
          romWidths.map fun w =>
            circuitLedger
              (compileRetune logBlowup extDegree (lowerKLaneRomCircuit w (romLayoutLanes romLayout w) segmented))
              (trOf w) := by
        apply List.ext_getElem
        · simp [romTraces]
        · intro i hi1 hi2
          have hi : i < romWidths.length := by simpa using hi2
          simp [romTraces, hi]
      rw [hzipList]
      have hbndEq : romBoundaryLedger (F := F) romWidths H segmented =
          (romWidths.map fun (w : Nat) =>
            if segmented then
              if H = 0 then 0
              else Finsupp.single [(memsegTag : F), (w : F), (H : F)] 1 +
                Finsupp.single [(memsegTag : F), (w : F), (0 : F)] (-1)
            else 0).sum := by
        unfold romBoundaryLedger memsegPreambleLedger
        cases segmented
        · simp only [Bool.false_eq_true, ↓reduceIte]
          symm; apply List.sum_eq_zero; intro v hv
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; rfl
        · simp only [↓reduceIte]
          congr 1
          apply List.map_congr_left
          intro (w : Nat) _
          by_cases hH0 : H = 0 <;> simp [hH0]
      rw [hbndEq]
      have haddMap : ∀ (ws : List Nat) (f g : Nat → Ledger F),
          (ws.map f).sum + (ws.map g).sum = (ws.map fun w => f w + g w).sum := by
        intro ws f g
        induction ws with
        | nil => simp
        | cons w rest ih => simp only [List.map_cons, List.sum_cons, ← ih]; abel
      rw [haddMap]
      congr 1
      apply List.map_congr_left
      intro w hw
      simp only [trOf, hw, ↓reduceDIte]
      exact (Classical.choose_spec (hone w hw)).2.2
    rw [hzip]
    -- Every `(w, idx)` bucket in `romWidths × range H` matches its filtered `romDemands`
    let allKeys : List (Nat × Nat) :=
      romWidths.flatMap fun w => (List.range H).map fun idx => (w, idx)
    have hkeysNodup : allKeys.Nodup := by
      apply List.nodup_flatMap.mpr
      refine ⟨?_, ?_⟩
      · intro w _
        exact List.Nodup.map (fun _ _ h => by injection h) List.nodup_range
      · apply List.Pairwise.imp (fun {w₁ w₂} hne => ?_) hidx.widthsNodup
        intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1
        obtain ⟨_, _, hEq⟩ := List.mem_map.mp hx2
        injection hEq with hw _
        exact hne hw.symm
    let keyOf : F × WireValue F → Nat × Nat := fun e =>
      if h : ∃ idx < H, e.1 = (idx : F) then (e.2.words.length, Classical.choose h)
      else (e.2.words.length, 0)
    have hkeySpec : ∀ e ∈ romDemands,
        (keyOf e).1 = e.2.words.length ∧ (keyOf e).2 < H ∧ e.1 = ((keyOf e).2 : F) := by
      intro e he
      have hraw := hdemIn e he
      simp only [Erasure.rawROM, List.mem_map] at hraw
      obtain ⟨⟨addr, ws⟩, hmemR, hEq⟩ := hraw
      have haddrEq : e.1 = addr := by rw [← hEq]
      have hwordsEq : e.2.words = ws := by rw [← hEq]; rfl
      have hex : ∃ idx < H, e.1 = (idx : F) := by
        obtain ⟨idx, hlt, ha⟩ := hidx.addrInRange (addr, ws) hmemR
        exact ⟨idx, hlt, haddrEq.trans ha⟩
      simp only [keyOf, hex, ↓reduceDIte]
      exact ⟨trivial, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2⟩
    have hkeysCov : ∀ e ∈ romDemands, keyOf e ∈ allKeys := by
      intro e he
      have hraw := hdemIn e he
      simp only [Erasure.rawROM, List.mem_map] at hraw
      obtain ⟨⟨addr, ws⟩, hmemR, hEq⟩ := hraw
      have hwordsEq : e.2.words = ws := by rw [← hEq]; rfl
      have hwIn : e.2.words.length ∈ romWidths := by
        rw [hwordsEq]; exact hidx.widthsCover (addr, ws) hmemR
      have hk := hkeySpec e he
      apply List.mem_flatMap.mpr
      refine ⟨(keyOf e).1, hk.1.symm ▸ hwIn, List.mem_map.mpr ⟨(keyOf e).2, List.mem_range.mpr hk.2.1, rfl⟩⟩
    have hbucketEq : ∀ w ∈ romWidths, ∀ idx ∈ List.range H,
        Finsupp.single ([(romTag : F), (w : F), (idx : F)] ++ romSlotPayload rom w idx) (-countAt w idx) =
        ((romDemands.filter fun e => decide (keyOf e = (w, idx))).map fun e =>
          -(Finsupp.single (encodeRom e) (1 : F))).sum := by
      intro w _ idx hidxR
      have hidxLt : idx < H := List.mem_range.mp hidxR
      have hfilterEq :
          (romDemands.filter fun e => decide (e.2.words.length = w ∧ e.1 = (idx : F))) =
          (romDemands.filter fun e => decide (keyOf e = (w, idx))) := by
        apply List.filter_congr
        intro e he
        have hk := hkeySpec e he
        simp only [decide_eq_decide]
        constructor
        · rintro ⟨hw, ha⟩
          have hidxEq : (keyOf e).2 = idx := hidx.addrInj (keyOf e).2 idx hk.2.1 hidxLt (hk.2.2.symm.trans ha)
          exact Prod.ext (hk.1.trans hw) hidxEq
        · intro hEq
          have h1 : (keyOf e).1 = w := congrArg Prod.fst hEq
          have h2 : (keyOf e).2 = idx := congrArg Prod.snd hEq
          exact ⟨hk.1.symm.trans h1, hk.2.2.trans (by rw [h2])⟩
      set bucket := romDemands.filter fun e => decide (keyOf e = (w, idx))
      have hcnt : countAt w idx = (bucket.length : F) := by
        simp only [countAt, hfilterEq, bucket]
      rw [hcnt]
      have hmemBucket : ∀ e ∈ bucket,
          encodeRom e = [(romTag : F), (w : F), (idx : F)] ++ romSlotPayload rom w idx := by
        intro e he
        obtain ⟨heIn, hke⟩ := List.mem_filter.mp he
        have hk := hkeySpec e heIn
        have hke' := of_decide_eq_true hke
        have h1 : e.2.words.length = w := hk.1.symm.trans (congrArg Prod.fst hke')
        have h2 : (keyOf e).2 = idx := congrArg Prod.snd hke'
        have haddr : e.1 = (idx : F) := hk.2.2.trans (by rw [h2])
        have hraw := hdemIn e heIn
        simp only [Erasure.rawROM, List.mem_map] at hraw
        obtain ⟨⟨addr, ws⟩, hmemR, hEq⟩ := hraw
        have haddrEq : e.1 = addr := by rw [← hEq]
        have hwordsEq : e.2.words = ws := by rw [← hEq]; rfl
        have hmemIdx : ((idx : F), e.2.words) ∈ rom.entries := by
          rw [← haddr, haddrEq, hwordsEq]; exact hmemR
        have hpay := romSlotPayload_eq_of_mem rom hromValid hmemIdx h1
        unfold encodeRom
        simp only [Aiur.Tiling.Bridge.ROM, romTag, h1, haddr, hpay]
        rfl
      have hmapEq : (bucket.map fun e => -(Finsupp.single (encodeRom e) (1 : F))) =
          bucket.map fun _ =>
            Finsupp.single ([(romTag : F), (w : F), (idx : F)] ++ romSlotPayload rom w idx) (-1 : F) := by
        apply List.map_congr_left
        intro e he
        rw [hmemBucket e he, ← Finsupp.single_neg]
      rw [hmapEq]
      exact (single_neg_one_const_sum
        ([(romTag : F), (w : F), (idx : F)] ++ romSlotPayload rom w idx) bucket).symm
    have hflatSum : ∀ {α : Type} (xs : List α) (g : α → List (Ledger F)),
        (xs.flatMap g).sum = (xs.map fun x => (g x).sum).sum := by
      intro α xs g
      induction xs with
      | nil => simp
      | cons x rest ih => simp [List.flatMap_cons, List.sum_append, ih]
    have hrewrite :
        (romWidths.map fun (w : Nat) =>
          ((List.range H).map fun (idx : Nat) =>
            Finsupp.single ([(romTag : F), (w : F), (idx : F)] ++ romSlotPayload rom w idx)
              (-countAt w idx)).sum).sum =
        (allKeys.map fun k =>
          ((romDemands.filter fun e => decide (keyOf e = k)).map fun e =>
            -(Finsupp.single (encodeRom e) (1 : F))).sum).sum := by
      unfold allKeys
      rw [List.map_flatMap, hflatSum]
      congr 1
      apply List.map_congr_left
      intro w hw
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro idx hidxR
      exact hbucketEq w hw idx hidxR
    rw [hrewrite, sum_filter_ledger keyOf (fun e => -(Finsupp.single (encodeRom e) (1 : F)))
      romDemands allKeys hkeysNodup hkeysCov, ledger_list_sum_neg]

/-! ## 3. Headline Forward Completeness Theorems (`MultiStarkBridge` & End-to-End Sq6 → Sq7) -/

/-- **Headline Forward Completeness (`Grouping.Plan.checkMemo` → `LoweredSystemSatisfied`, `S7-03`):**
From any accepted `plan.checkMemo (Erasure.rawROM rom) root wrows = .ok ()` (plus `PlanDisjoint`,
`checkChipEnables`, `FixedTablesCover`, and `RomIndexedAt rom romWidths H`), constructs lowered
Multi-STARK traces `traces` satisfying `LoweredSystemSatisfied` (for BOTH `RomLayout.scalar` and
`RomLayout.vectorized`, and BOTH `segmented = false` and `segmented = true`) with exact function
row count `totalRows (fnTracesOf callableId plan traces) = wrows.length`. -/
theorem lowerFullSystem_forward_of_checkMemo
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (plan : Grouping.Plan source id) (names : (circuitNames plan).Nodup)
    (hdisj : PlanDisjoint plan)
    (enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (hfixed : FixedTablesCover source callableId fixedMaps logBlowup)
    (rom : WidthROM F) (hromValid : rom.Valid) (H : Nat) (hidx : RomIndexedAt rom romWidths H)
    (root : Circuit.Message F) (wrows : List (WeightedRow F))
    (hchk : plan.checkMemo (Erasure.rawROM rom) root wrows = .ok ()) :
    ∃ traces : List (CircuitTrace F),
      totalRows (fnTracesOf callableId plan traces) = wrows.length ∧
      (∀ tr ∈ romTracesOf callableId plan fixedMaps logBlowup traces, tr.height ≤ H) ∧
      LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup segmented
        extDegree romLayout root (romBoundaryLedger romWidths H segmented) traces := by
  -- 1. Invert `plan.checkMemo`
  unfold Plan.checkMemo at hchk
  cases hctx : source.checkContext (Erasure.rawROM rom) root with
  | error e => simp [hctx, bind, Except.bind] at hchk
  | ok u =>
      cases u
      simp only [hctx, bind, Except.bind] at hchk
      cases hmap : wrows.mapM (plan.weigh (Erasure.rawROM rom)) with
      | error e => simp [hmap] at hchk
      | ok weighed =>
          simp only [hmap] at hchk
          split_ifs at hchk with hbal
          have hwf : source.WellFormed := (System.checkContext_iff.mp hctx).2.2.2
          have hrel := mapM_ok_iff.mp hmap
          have hlenW : wrows.length = weighed.length := hrel.length_eq
          let pairs := wrows.zip weighed
          have hpFst : pairs.map Prod.fst = wrows := List.map_fst_zip hlenW.le
          have hpSnd : pairs.map Prod.snd = weighed := List.map_snd_zip hlenW.symm.le
          have hpairWeigh : ∀ pr ∈ pairs, plan.weigh (Erasure.rawROM rom) pr.1 = .ok pr.2 := by
            intro pr hpr
            obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hpr
            have hi1 : i < wrows.length := by simp [pairs, ← hlenW] at hi; exact hi
            have hi2 : i < weighed.length := hlenW ▸ hi1
            have h1 := (forall₂_iff_getElem.mp hrel).2 i hi1 hi2
            have hEq : pairs[i]'hi = (wrows[i]'hi1, weighed[i]'hi2) := List.getElem_zip
            rw [← hget, hEq]
            exact h1
          -- 2. Partition function circuits
          set fnInps := lowerPlanFunctionsOrdered callableId plan
          obtain ⟨hfnNd, hfnSingles, hfnGroups⟩ :=
            lowerPlanFunctionsOrdered_names_nodup_and_mem callableId plan hwf names hdisj
          obtain ⟨hndSingles, hndGroups, hdisjSG⟩ := List.nodup_append.mp names
          -- For every `pr ∈ pairs`, lift its row to a Multi-STARK mainRow + ROM demands
          have hliftPair : ∀ pr ∈ pairs,
              pr.1.row.chip ∈ fnInps.map CircuitInput.name ∧
              ∃ (mainRow : Nat → F) (romReqs : List (F × WireValue F)),
                (∀ e ∈ romReqs, e ∈ (Erasure.rawROM rom).entries) ∧
                (∀ inp ∈ fnInps, inp.name = pr.1.row.chip →
                  CircuitRowSatisfied (compileRetune logBlowup extDegree inp)
                    ⟨1, fun _ => mainRow, fun _ _ => 0⟩ 0 ∧
                  Finsupp.mapDomain trimZeros
                    (circuitRowLedger (compileRetune logBlowup extDegree inp)
                      ⟨1, fun _ => mainRow, fun _ _ => 0⟩ 0) =
                    Finsupp.mapDomain trimZeros
                      (optRuleCallLedger callableId pr.2 +
                        (romReqs.map fun e => Finsupp.single (encodeRom e) 1).sum)) := by
            intro pr hpr
            have hw := hpairWeigh pr hpr
            cases hfS : plan.singles.find? (·.name == pr.1.row.chip) with
            | some c =>
                have hc : c ∈ plan.singles := List.mem_of_find?_eq_some hfS
                have hcnm : c.name = pr.1.row.chip := by simpa using List.find?_some hfS
                have hcAll : c ∈ allChips plan := List.mem_append_left _ hc
                obtain ⟨mainRow, romReqs, hromSub, hholds, hled⟩ :=
                  single_row_lift callableId plan c (enablesOk c hcAll) (Erasure.rawROM rom)
                    pr.1 pr.2 hfS hw
                refine ⟨?_, mainRow, romReqs, hromSub, ?_⟩
                · exact List.mem_map.mpr ⟨_, hfnSingles c hc, hcnm⟩
                · intro inp hinp hinpNm
                  rcases mem_lowerPlanFunctionsOrdered callableId plan hinp with
                    ⟨c', hc', rfl⟩ | ⟨p', hp', rfl⟩
                  · have hcEq : c' = c :=
                      List.inj_on_of_nodup_map hndSingles hc' hc (hinpNm.trans hcnm.symm)
                    rw [hcEq]
                    exact ⟨(lowerSingleChip_rowSatisfied_iff callableId c logBlowup extDegree _ 0).mpr hholds,
                      by rw [lowerSingleChip_rowLedger_eq]; exact hled⟩
                  · exfalso
                    exact hdisjSG c.name (List.mem_map.mpr ⟨c, hc, rfl⟩)
                      p'.checked.layout.name (List.mem_map.mpr ⟨p', hp', rfl⟩) (hcnm.trans hinpNm.symm)
            | none =>
                cases hfG : plan.groups.find? (·.checked.layout.name == pr.1.row.chip) with
                | none =>
                    unfold Plan.weigh Plan.inspectRow at hw
                    simp [hfS, hfG, bind, Except.bind] at hw
                | some p =>
                    have hp : p ∈ plan.groups := List.mem_of_find?_eq_some hfG
                    have hpnm : p.checked.layout.name = pr.1.row.chip := by
                      simpa using List.find?_some hfG
                    obtain ⟨mainRow, romReqs, hromSub, hholds, hled⟩ :=
                      group_row_lift callableId idOk plan p hp enablesOk (Erasure.rawROM rom)
                        pr.1 pr.2 hfS hfG hw
                    refine ⟨?_, mainRow, romReqs, hromSub, ?_⟩
                    · exact List.mem_map.mpr ⟨_, hfnGroups p hp, hpnm⟩
                    · intro inp hinp hinpNm
                      rcases mem_lowerPlanFunctionsOrdered callableId plan hinp with
                        ⟨c', hc', rfl⟩ | ⟨p', hp', rfl⟩
                      · exfalso
                        exact hdisjSG c'.name (List.mem_map.mpr ⟨c', hc', rfl⟩)
                          p.checked.layout.name (List.mem_map.mpr ⟨p, hp, rfl⟩) (hinpNm.trans hpnm.symm)
                      · have hpEq : p' = p :=
                          List.inj_on_of_nodup_map hndGroups hp' hp (hinpNm.trans hpnm.symm)
                        rw [hpEq]
                        exact ⟨(lowerGroupLayout_rowSatisfied_iff p.checked.layout logBlowup extDegree _ 0).mpr hholds,
                          by rw [lowerGroupLayout_rowLedger_eq]; exact hled⟩
          letI : ∀ pr, Decidable (pr ∈ pairs) := fun _ => Classical.propDecidable _
          let rowMain : WeightedRow F × Option (RuleClaims (Message F) × Int) → Nat → F := fun pr =>
            if h : pr ∈ pairs then Classical.choose (hliftPair pr h).2 else fun _ => 0
          let rowRom : WeightedRow F × Option (RuleClaims (Message F) × Int) → List (F × WireValue F) := fun pr =>
            if h : pr ∈ pairs then Classical.choose (Classical.choose_spec (hliftPair pr h).2) else []
          have hrowSpec : ∀ pr, (hpr : pr ∈ pairs) →
              (∀ e ∈ rowRom pr, e ∈ (Erasure.rawROM rom).entries) ∧
              (∀ inp ∈ fnInps, inp.name = pr.1.row.chip →
                CircuitRowSatisfied (compileRetune logBlowup extDegree inp)
                  ⟨1, fun _ => rowMain pr, fun _ _ => 0⟩ 0 ∧
                Finsupp.mapDomain trimZeros
                  (circuitRowLedger (compileRetune logBlowup extDegree inp)
                    ⟨1, fun _ => rowMain pr, fun _ _ => 0⟩ 0) =
                  Finsupp.mapDomain trimZeros
                    (optRuleCallLedger callableId pr.2 +
                      ((rowRom pr).map fun e => Finsupp.single (encodeRom e) 1).sum)) := by
            intro pr hpr
            simp only [rowMain, rowRom, hpr, ↓reduceDIte]
            exact Classical.choose_spec (Classical.choose_spec (hliftPair pr hpr).2)
          -- Note: `lowerSingleChip` and `lowerGroupLayout` depend ONLY on `tr.mainRow r`!
          have hfnRowOnlyMain : ∀ inp ∈ fnInps, ∀ (tr₁ tr₂ : CircuitTrace F) (r₁ r₂ : Nat),
              tr₁.mainRow r₁ = tr₂.mainRow r₂ →
              (CircuitRowSatisfied (compileRetune logBlowup extDegree inp) tr₁ r₁ ↔
                CircuitRowSatisfied (compileRetune logBlowup extDegree inp) tr₂ r₂) ∧
              circuitRowLedger (compileRetune logBlowup extDegree inp) tr₁ r₁ =
                circuitRowLedger (compileRetune logBlowup extDegree inp) tr₂ r₂ := by
            intro inp hinp tr₁ tr₂ r₁ r₂ hmain
            rcases mem_lowerPlanFunctionsOrdered callableId plan hinp with
              ⟨c, _, rfl⟩ | ⟨p, _, rfl⟩
            · constructor
              · rw [lowerSingleChip_rowSatisfied_iff, lowerSingleChip_rowSatisfied_iff, hmain]
              · rw [lowerSingleChip_rowLedger_eq, lowerSingleChip_rowLedger_eq, hmain]
            · constructor
              · rw [lowerGroupLayout_rowSatisfied_iff, lowerGroupLayout_rowSatisfied_iff, hmain]
              · rw [lowerGroupLayout_rowLedger_eq, lowerGroupLayout_rowLedger_eq, hmain]
          let mkFnTrace : CircuitInput F → CircuitTrace F := fun inp =>
            let sub := pairs.filter fun pr => decide (pr.1.row.chip = inp.name)
            ⟨sub.length,
              fun r => if h : r < sub.length then rowMain (sub[r]'h) else fun _ => 0,
              fun _ _ => 0⟩
          let fnTraces : List (CircuitTrace F) := fnInps.map mkFnTrace
          have hfnAir : List.Forall₂ CircuitAirSatisfied
              (fnInps.map (compileRetune logBlowup extDegree)) fnTraces := by
            rw [forall₂_iff_getElem]
            refine ⟨by simp [fnTraces], fun i hi1 hi2 => ?_⟩
            have hi : i < fnInps.length := by simpa using hi1
            simp only [List.getElem_map, fnTraces]
            intro r hr
            set inp := fnInps[i]'hi
            set sub := pairs.filter fun pr => decide (pr.1.row.chip = inp.name)
            have hrSub : r < sub.length := hr
            have hmemSub := List.getElem_mem hrSub
            obtain ⟨hmemP, hnmEq⟩ := List.mem_filter.mp hmemSub
            have hspec := (hrowSpec (sub[r]'hrSub) hmemP).2 inp (List.getElem_mem hi)
              (of_decide_eq_true hnmEq).symm
            have hmainEq : (mkFnTrace inp).mainRow r =
                (⟨1, fun _ => rowMain (sub[r]'hrSub), fun _ _ => 0⟩ : CircuitTrace F).mainRow 0 := by
              simp [mkFnTrace, sub, hrSub]
            exact (hfnRowOnlyMain inp (List.getElem_mem hi) _ _ r 0 hmainEq).1.mpr hspec.1
          have hfnTotal : totalRows fnTraces = wrows.length := by
            unfold totalRows
            simp only [fnTraces, List.map_map, Function.comp_def, mkFnTrace]
            have h1 := sum_filter_length (fun pr : WeightedRow F × Option (RuleClaims (Message F) × Int) => pr.1.row.chip)
              pairs (fnInps.map CircuitInput.name) hfnNd (fun pr hpr => (hliftPair pr hpr).1)
            rw [List.map_map] at h1
            have hlenP : pairs.length = wrows.length := by simp [pairs, hlenW]
            simpa [Function.comp_def, hlenP] using h1
          -- 3. Collect all static demands and all ROM demands
          let static : Message F → Bool := fun c => decide (source.MapClaim c)
          let staticDemands : List (Message F) :=
            (root :: ((activeRules weighed).map Prod.fst).flatMap Prod.snd).filter static
          have hstaticMem : ∀ q ∈ staticDemands, source.MapClaim q := fun q hq =>
            of_decide_eq_true (List.mem_filter.mp hq).2
          let romDemands : List (F × WireValue F) := pairs.flatMap rowRom
          have hromMem : ∀ e ∈ romDemands, e ∈ (Erasure.rawROM rom).entries := by
            intro e he
            obtain ⟨pr, hpr, heIn⟩ := List.mem_flatMap.mp he
            exact (hrowSpec pr hpr).1 e heIn
          -- Function-circuit trimmed ledger equals trimmed `(staticDemands - root + romDemands)`
          have hfnLedger :
              Finsupp.mapDomain trimZeros
                ((List.zipWith circuitLedger (fnInps.map (compileRetune logBlowup extDegree)) fnTraces).sum +
                  Finsupp.single (encode callableId root) 1) =
              Finsupp.mapDomain trimZeros
                ((staticDemands.map fun q => Finsupp.single (encode callableId q) 1).sum +
                  (romDemands.map fun e => Finsupp.single (encodeRom e) 1).sum) := by
            have hzipFn :
                List.zipWith circuitLedger (fnInps.map (compileRetune logBlowup extDegree)) fnTraces =
                fnInps.map fun inp => circuitLedger (compileRetune logBlowup extDegree inp) (mkFnTrace inp) := by
              apply List.ext_getElem
              · simp [fnTraces]
              · intro i hi1 hi2
                have hi : i < fnInps.length := by simpa using hi2
                simp [fnTraces, hi]
            rw [hzipFn, Finsupp.mapDomain_add, mapDomain_list_sum]
            have hperInp : ∀ inp ∈ fnInps,
                Finsupp.mapDomain trimZeros (circuitLedger (compileRetune logBlowup extDegree inp) (mkFnTrace inp)) =
                ((pairs.filter fun pr => decide (pr.1.row.chip = inp.name)).map fun pr =>
                  Finsupp.mapDomain trimZeros
                    (optRuleCallLedger callableId pr.2 +
                      ((rowRom pr).map fun e => Finsupp.single (encodeRom e) 1).sum)).sum := by
              intro inp hinp
              unfold circuitLedger
              rw [mapDomain_list_sum]
              set sub := pairs.filter fun pr => decide (pr.1.row.chip = inp.name)
              rw [← sum_range_map_eq_map sub]
              congr 1
              apply List.map_congr_left
              intro r hr
              have hrSub : r < sub.length := List.mem_range.mp hr
              simp only [hrSub, ↓reduceDIte]
              obtain ⟨hmemP, hnmEq⟩ := List.mem_filter.mp (List.getElem_mem hrSub)
              have hspec := (hrowSpec (sub[r]'hrSub) hmemP).2 inp hinp (of_decide_eq_true hnmEq).symm
              have hmainEq : (mkFnTrace inp).mainRow r =
                  (⟨1, fun _ => rowMain (sub[r]'hrSub), fun _ _ => 0⟩ : CircuitTrace F).mainRow 0 := by
                simp [mkFnTrace, sub, hrSub]
              rw [(hfnRowOnlyMain inp hinp _ _ r 0 hmainEq).2]
              exact hspec.2
            have hmap1 :
                (fnInps.map fun inp =>
                  Finsupp.mapDomain trimZeros
                    (circuitLedger (compileRetune logBlowup extDegree inp) (mkFnTrace inp))).sum =
                (pairs.map fun pr =>
                  Finsupp.mapDomain trimZeros
                    (optRuleCallLedger callableId pr.2 +
                      ((rowRom pr).map fun e => Finsupp.single (encodeRom e) 1).sum)).sum := by
              have h1 := sum_filter_ledger
                (fun pr : WeightedRow F × Option (RuleClaims (Message F) × Int) => pr.1.row.chip)
                (fun pr => Finsupp.mapDomain trimZeros
                  (optRuleCallLedger callableId pr.2 +
                    ((rowRom pr).map fun e => Finsupp.single (encodeRom e) 1).sum))
                pairs (fnInps.map CircuitInput.name) hfnNd (fun pr hpr => (hliftPair pr hpr).1)
              rw [← h1, List.map_map]
              congr 1
              apply List.map_congr_left
              intro inp hinp
              exact hperInp inp hinp
            rw [hmap1, ← mapDomain_list_sum, ← Finsupp.mapDomain_add]
            congr 1
            have hsplitP :
                (pairs.map fun pr =>
                  optRuleCallLedger callableId pr.2 +
                  ((rowRom pr).map fun e => Finsupp.single (encodeRom e) 1).sum).sum =
                (pairs.map fun pr => optRuleCallLedger callableId pr.2).sum +
                (pairs.map fun pr => ((rowRom pr).map fun e => Finsupp.single (encodeRom e) 1).sum).sum := by
              induction pairs with
              | nil => simp
              | cons pr rest ih => simp only [List.map_cons, List.sum_cons, ih]; abel
            have hcalls : (pairs.map fun pr => optRuleCallLedger callableId pr.2).sum =
                (weighed.map (optRuleCallLedger callableId)).sum := by
              rw [← hpSnd, List.map_map]; rfl
            have hroms : (pairs.map fun pr => ((rowRom pr).map fun e => Finsupp.single (encodeRom e) (1 : F)).sum).sum =
                (romDemands.map fun e => Finsupp.single (encodeRom e) (1 : F)).sum := by
              unfold romDemands
              induction pairs with
              | nil => simp
              | cons pr rest ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
            rw [hsplitP, hcalls, hroms, optRuleCallLedger_sum_eq_active]
            have hbalEq := balanced_call_ledger_eq_static callableId static root (activeRules weighed) hbal
            calc
              ((activeRules weighed).map fun r =>
                  Finsupp.single (encode callableId r.1.1) (-(r.2 : F)) +
                  (r.1.2.map fun q => Finsupp.single (encode callableId q) 1).sum).sum +
                (romDemands.map fun e => Finsupp.single (encodeRom e) 1).sum +
                Finsupp.single (encode callableId root) 1
                  = (((activeRules weighed).map fun r =>
                      Finsupp.single (encode callableId r.1.1) (-(r.2 : F)) +
                      (r.1.2.map fun q => Finsupp.single (encode callableId q) 1).sum).sum +
                    Finsupp.single (encode callableId root) 1) +
                    (romDemands.map fun e => Finsupp.single (encodeRom e) 1).sum := by abel
              _ = (staticDemands.map fun q => Finsupp.single (encode callableId q) 1).sum +
                    (romDemands.map fun e => Finsupp.single (encodeRom e) 1).sum := by
                    rw [hbalEq]
          -- 4. Build fixed-table traces & ROM traces
          obtain ⟨tblTraces, htblLen, htblAir, htblValid, htblLedger⟩ :=
            build_fixed_traces callableId fixedMaps logBlowup extDegree hfixed staticDemands hstaticMem
          obtain ⟨romTraces, hromLen, hromH, hromAir, hromLedger⟩ :=
            build_rom_traces rom hromValid romWidths H hidx logBlowup extDegree segmented romLayout
              romDemands hromMem
          let traces := fnTraces ++ tblTraces ++ romTraces
          have hfnSlice : fnTracesOf callableId plan traces = fnTraces := by
            unfold fnTracesOf
            have h1 : fnTraces.length = (lowerPlanFunctionsOrdered callableId plan).length := by
              simp [fnTraces, fnInps]
            rw [show traces = fnTraces ++ (tblTraces ++ romTraces) from List.append_assoc _ _ _,
              ← h1, List.take_left]
          have htblSlice : tblTracesOf callableId plan fixedMaps logBlowup traces = tblTraces := by
            unfold tblTracesOf
            have h1 : fnTraces.length = (lowerPlanFunctionsOrdered callableId plan).length := by
              simp [fnTraces, fnInps]
            rw [show traces = fnTraces ++ (tblTraces ++ romTraces) from List.append_assoc _ _ _,
              ← h1, List.drop_left, ← htblLen, List.take_left]
          have hromSlice : romTracesOf callableId plan fixedMaps logBlowup traces = romTraces := by
            unfold romTracesOf
            have h1 : (fnTraces ++ tblTraces).length =
                (lowerPlanFunctionsOrdered callableId plan).length +
                (lowerFixedTables (F := F) fixedMaps logBlowup).length := by
              simp [fnTraces, fnInps, htblLen]
            rw [← h1]
            exact List.drop_left
          refine ⟨traces, by rw [hfnSlice]; exact hfnTotal, by rw [hromSlice]; exact hromH, ?_⟩
          refine ⟨?_, ?_, enablesOk, romBoundaryLedger_ok romWidths H segmented, ?_⟩
          · -- `airOk`
            rw [lowerFullSystem_eq_map (extDegree := extDegree) (romLayout := romLayout),
              List.map_append, List.map_append]
            exact forall₂_append_of (forall₂_append_of hfnAir htblAir) hromAir
          · -- `fixedValid`
            rw [htblSlice]
            exact htblValid
          · -- `logupBalanced`
            rw [lowerFullSystem_eq_map (extDegree := extDegree) (romLayout := romLayout),
              List.map_append, List.map_append]
            have hlen1 : (fnInps.map (compileRetune logBlowup extDegree)).length = fnTraces.length := by
              simp [fnTraces]
            have hlen2 : ((lowerFixedTables (F := F) fixedMaps logBlowup).map
                (compileRetune logBlowup extDegree)).length = tblTraces.length := by
              simp [htblLen]
            have hlen12 : ((fnInps.map (compileRetune logBlowup extDegree)) ++
                ((lowerFixedTables (F := F) fixedMaps logBlowup).map
                  (compileRetune logBlowup extDegree))).length = (fnTraces ++ tblTraces).length := by
              simp [hlen1, hlen2]
            simp only [traces]
            rw [zipWith_append_eq circuitLedger hlen12, zipWith_append_eq circuitLedger hlen1,
              List.sum_append, List.sum_append]
            have hrearr :
                (List.zipWith circuitLedger (fnInps.map (compileRetune logBlowup extDegree)) fnTraces).sum +
                (List.zipWith circuitLedger ((lowerFixedTables (F := F) fixedMaps logBlowup).map
                  (compileRetune logBlowup extDegree)) tblTraces).sum +
                (List.zipWith circuitLedger ((lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout).map
                  (compileRetune logBlowup extDegree)) romTraces).sum +
                Finsupp.single (encode callableId root) 1 +
                romBoundaryLedger romWidths H segmented =
                ((List.zipWith circuitLedger (fnInps.map (compileRetune logBlowup extDegree)) fnTraces).sum +
                  Finsupp.single (encode callableId root) 1) +
                (List.zipWith circuitLedger ((lowerFixedTables (F := F) fixedMaps logBlowup).map
                  (compileRetune logBlowup extDegree)) tblTraces).sum +
                ((List.zipWith circuitLedger ((lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout).map
                  (compileRetune logBlowup extDegree)) romTraces).sum +
                  romBoundaryLedger romWidths H segmented) := by abel
            rw [hrearr, Finsupp.mapDomain_add, Finsupp.mapDomain_add, hfnLedger, htblLedger, hromLedger,
              ← Finsupp.mapDomain_add, ← Finsupp.mapDomain_add]
            have hzero :
                (staticDemands.map fun q => Finsupp.single (encode callableId q) (1 : F)).sum +
                (romDemands.map fun e => Finsupp.single (encodeRom e) (1 : F)).sum +
                -(staticDemands.map fun q => Finsupp.single (encode callableId q) (1 : F)).sum +
                -(romDemands.map fun e => Finsupp.single (encodeRom e) (1 : F)).sum = 0 := by abel
            rw [hzero, Finsupp.mapDomain_zero]

/-- **Policy-Aware Forward Completeness (`S7-03` + `S7-11`):**
Works for ANY `LookupGroupPolicy` (`.fftDominance`, `.friAware`, `.friAwareWeighted`), `isZk`,
`numQueries`, `RomLayout`, and `segmented : Bool`. -/
theorem lowerFullSystemWithPolicy_forward_of_checkMemo
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (plan : Grouping.Plan source id) (names : (circuitNames plan).Nodup)
    (hdisj : PlanDisjoint plan)
    (enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (hfixed : FixedTablesCover source callableId fixedMaps logBlowup)
    (rom : WidthROM F) (hromValid : rom.Valid) (H : Nat) (hidx : RomIndexedAt rom romWidths H)
    (root : Circuit.Message F) (wrows : List (WeightedRow F))
    (hchk : plan.checkMemo (Erasure.rawROM rom) root wrows = .ok ()) :
    ∃ traces : List (CircuitTrace F),
      totalRows (fnTracesOf callableId plan traces) = wrows.length ∧
      (∀ tr ∈ romTracesOf callableId plan fixedMaps logBlowup traces, tr.height ≤ H) ∧
      LoweredSystemSatisfiedWithPolicy callableId plan fixedMaps romWidths logBlowup segmented
        extDegree romLayout isZk numQueries policy root
        (romBoundaryLedger romWidths H segmented) traces := by
  obtain ⟨traces, hrows, hromH, hsat⟩ :=
    lowerFullSystem_forward_of_checkMemo callableId idOk plan names hdisj enablesOk fixedMaps
      romWidths logBlowup segmented extDegree romLayout hfixed rom hromValid H hidx root wrows hchk
  exact ⟨traces, hrows, hromH,
    (loweredSystemSatisfiedWithPolicy_iff callableId plan fixedMaps romWidths logBlowup segmented
      extDegree romLayout isZk numQueries policy root
      (romBoundaryLedger romWidths H segmented) traces).mpr hsat⟩

/-- **Policy-Aware + Stage-2 Forward Completeness (`S7-03` + `S7-05` + `S7-11`):**
Constructs lowered traces `traces` AND, for any extension-field challenges `(β, γ)` avoiding
lookup denominators, explicit Stage-2 accumulators `(acc, accInitial, accFinal)` satisfying
`CircuitStage2Satisfied` on every circuit and closing globally against `root` and
`romBoundaryLedger romWidths H segmented`. -/
theorem lowerFullSystemWithPolicy_stage2_forward_of_checkMemo
    {K : Type} [Field K] (embed : F →+* K)
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (plan : Grouping.Plan source id) (names : (circuitNames plan).Nodup)
    (hdisj : PlanDisjoint plan)
    (enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (hfixed : FixedTablesCover source callableId fixedMaps logBlowup)
    (rom : WidthROM F) (hromValid : rom.Valid) (H : Nat) (hidx : RomIndexedAt rom romWidths H)
    (root : Circuit.Message F) (wrows : List (WeightedRow F))
    (hchk : plan.checkMemo (Erasure.rawROM rom) root wrows = .ok ()) :
    let circuits := lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup
      segmented extDegree romLayout isZk numQueries policy
    let boundary := romBoundaryLedger (F := F) romWidths H segmented
    ∃ traces : List (CircuitTrace F),
      totalRows (fnTracesOf callableId plan traces) = wrows.length ∧
      (∀ tr ∈ romTracesOf callableId plan fixedMaps logBlowup traces, tr.height ≤ H) ∧
      ∃ hsat : LoweredSystemSatisfiedWithPolicy callableId plan fixedMaps romWidths logBlowup
        segmented extDegree romLayout isZk numQueries policy root boundary traces,
      ∀ (β γ : K),
        (∀ (i : Nat) (hi : i < circuits.length),
          let c := circuits[i]'hi
          let tr := traces[i]'(hsat.airOk.length_eq.symm ▸ hi)
          ∀ r < tr.height, ∀ l ∈ c.lookups,
            (evalLookup embed β γ (tr.mainRow r) (tr.nextRow r) (tr.prepRow r)
              (if r = 0 then 1 else 0) (if r + 1 = tr.height then 1 else 0)
              (if r + 1 < tr.height then 1 else 0) l).2 ≠ 0) →
        ∃ (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K),
          (∀ (i : Nat) (hi : i < circuits.length),
            CircuitStage2Satisfied embed β γ (circuits[i]'hi)
              (traces[i]'(hsat.airOk.length_eq.symm ▸ hi))
              (acc i) (accInitial i) (accFinal i)) ∧
          ((List.range circuits.length).map fun i => accFinal i - accInitial i).sum +
            (fingerprint β γ ((encode callableId root).map embed))⁻¹ +
            ledgerLogUpSum embed β γ boundary = 0 := by
  dsimp only
  obtain ⟨traces, hrows, hromH, hsat⟩ :=
    lowerFullSystemWithPolicy_forward_of_checkMemo callableId idOk plan names hdisj enablesOk
      fixedMaps romWidths logBlowup segmented extDegree romLayout isZk numQueries policy
      hfixed rom hromValid H hidx root wrows hchk
  exact ⟨traces, hrows, hromH, hsat, fun β γ hne =>
    batch_stage2_of_loweredSystemSatisfiedWithPolicy embed β γ callableId plan fixedMaps romWidths
      logBlowup segmented extDegree romLayout isZk numQueries policy root
      (romBoundaryLedger romWidths H segmented) traces hsat hne⟩

/-- **End-to-End Square 6 → Square 7 Forward Completeness (`GenericArtifact`, `S7-03`):**
Composes `Generic.SourceSemantics.ExactEvalFn` → `Physical.Prepared` → `Optimized.Depth` →
`Grouping.Plan.checkMemo` → `LoweredSystemSatisfiedWithPolicy` + `CircuitStage2Satisfied`,
for arbitrary `LookupGroupPolicy`, `isZk`, `numQueries`, `RomLayout`, and `segmented : Bool`. -/
theorem generic_exactEvalFn_to_multiStark_forward
    {K : Type} [Field K] (embed : F →+* K)
    {source : Generic.Source F} {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized) (physical : Physical.Prepared compiled.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (facts : Depth.Structural.Facts cfg physical.system)
    (honest : Depth.ExactHonest cfg physical.system)
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    (activated : plan.WellFormedActivation)
    (names : (circuitNames plan).Nodup)
    (hdisj : PlanDisjoint plan)
    (enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (hfixed : FixedTablesCover (Depth.system cfg physical.system) callableId fixedMaps logBlowup)
    {name : String} (selected : name ∈ entries)
    {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : Generic.SourceSemantics.ExactEvalFn source.world name args [] value heap)
    (haddrInj : ∀ i j, i < heap.length → j < heap.length → (i : F) = (j : F) → i = j)
    (hwidthsNd : romWidths.Nodup)
    (hwidthsCov : ∀ p ∈ (WidthROM.ofHeapEncode heap (fun (i : Nat) => (i : F)) specialized.program.enums).entries,
      p.2.length ∈ romWidths)
    {N : Nat}
    (hbudget :
      let wrom := WidthROM.ofHeapEncode heap (fun (i : Nat) => (i : F)) specialized.program.enums
      ∀ {wires : List (WireValue F)} {output : WireValue F},
        DecodesValues compiled.system.enums wires (entryValues args) →
        output.decode compiled.system.enums = some (value.mapAddress (fun (i : Nat) => (i : F))) →
        Erasure.Signed compiled.system ⟨name, wires, output⟩ →
        Derives physical.system (Erasure.rawROM wrom)
          (Erasure.message compiled.system ⟨name, wires, output⟩) →
        ∃ tree : Derivation physical.system (Erasure.rawROM wrom)
            (Erasure.message compiled.system ⟨name, wires, output⟩),
          tree.height ≤ 2 ^ cfg.bits ∧ tree.rows.length ≤ N) :
    let wrom := WidthROM.ofHeapEncode heap (fun (i : Nat) => (i : F)) specialized.program.enums
    let decodedRom := ((ROM.ofHeap heap (fun (i : Nat) => (i : F))).encode specialized.program.enums).decode
      specialized.program.enums
    let circuits := lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup
      segmented extDegree romLayout isZk numQueries policy
    let boundary := romBoundaryLedger (F := F) romWidths heap.length segmented
    ∃ wires output root' traces,
      DecodesValues compiled.system.enums wires (entryValues args) ∧
      output.decode compiled.system.enums = some (value.mapAddress (fun (i : Nat) => (i : F))) ∧
      wrom.Valid ∧
      Erasure.Signed compiled.system ⟨name, wires, output⟩ ∧
      Depth.erase cfg root' = Erasure.message compiled.system ⟨name, wires, output⟩ ∧
      root'.channel ∉ cfg.names ∧
      totalRows (fnTracesOf callableId plan traces) ≤ N ∧
      (∀ tr ∈ romTracesOf callableId plan fixedMaps logBlowup traces, tr.height ≤ heap.length) ∧
      HeapCells decodedRom (fun (i : Nat) => (i : F)) heap ∧
      Represents decodedRom heap value (value.mapAddress (fun (i : Nat) => (i : F))) ∧
      ∃ hsat : LoweredSystemSatisfiedWithPolicy callableId plan fixedMaps romWidths logBlowup
        segmented extDegree romLayout isZk numQueries policy root' boundary traces,
      ∀ (β γ : K),
        (∀ (i : Nat) (hi : i < circuits.length),
          let c := circuits[i]'hi
          let tr := traces[i]'(hsat.airOk.length_eq.symm ▸ hi)
          ∀ r < tr.height, ∀ l ∈ c.lookups,
            (evalLookup embed β γ (tr.mainRow r) (tr.nextRow r) (tr.prepRow r)
              (if r = 0 then 1 else 0) (if r + 1 = tr.height then 1 else 0)
              (if r + 1 < tr.height then 1 else 0) l).2 ≠ 0) →
        ∃ (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K),
          (∀ (i : Nat) (hi : i < circuits.length),
            CircuitStage2Satisfied embed β γ (circuits[i]'hi)
              (traces[i]'(hsat.airOk.length_eq.symm ▸ hi))
              (acc i) (accInitial i) (accFinal i)) ∧
          ((List.range circuits.length).map fun i => accFinal i - accInitial i).sum +
            (fingerprint β γ ((encode callableId root').map embed))⁻¹ +
            ledgerLogUpSum embed β γ boundary = 0 := by
  dsimp only
  obtain ⟨wires, output, root', wrows, hargs, hdec, hwromValid, hsigned, herase, houtside,
    hwLen, _, hchk, hcells, hrep⟩ :=
    compiled.depth_grouped_checkMemo_complete_exact physical facts honest plan activated names
      selected evaluated (fun (i : Nat) => (i : F)) haddrInj hbudget
  have hromIdx : RomIndexedAt
      (WidthROM.ofHeapEncode heap (fun (i : Nat) => (i : F)) specialized.program.enums)
      romWidths heap.length := by
    refine ⟨hwidthsNd, hwidthsCov, ?_, haddrInj⟩
    intro p hp
    unfold WidthROM.ofHeapEncode WidthROM.ofWireROM at hp
    simp only [List.mem_map] at hp
    obtain ⟨e, he, rfl⟩ := hp
    simp only [ROM.encode, ROM.ofHeap, List.mem_filterMap] at he
    obtain ⟨entry, hentry, hsome⟩ := he
    obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hentry
    obtain ⟨wv, _, hEq⟩ := Option.map_eq_some_iff.mp hsome
    subst hEq
    exact ⟨idx.1, idx.2, rfl⟩
  obtain ⟨traces, htrRows, hromH, hsat, hstage2⟩ :=
    lowerFullSystemWithPolicy_stage2_forward_of_checkMemo embed callableId idOk plan names hdisj
      enablesOk fixedMaps romWidths logBlowup segmented extDegree romLayout isZk numQueries policy
      hfixed _ hwromValid heap.length hromIdx root' wrows hchk
  exact ⟨wires, output, root', traces, hargs, hdec, hwromValid, hsigned, herase, houtside,
    htrRows ▸ hwLen, hromH, hcells, hrep, hsat, hstage2⟩

/-- **End-to-End Square 6 → Square 7 Forward Completeness (`ModulesArtifact`, `S7-03`):**
Module-level counterpart of `generic_exactEvalFn_to_multiStark_forward`. -/
theorem modules_exactEvalFn_to_multiStark_forward
    {K : Type} [Field K] (embed : F →+* K)
    {program : Modules.Program F} {prepared : Modules.Prepared program}
    (compiled : ModulesArtifact prepared) (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (facts : Depth.Structural.Facts cfg physical.system)
    (honest : Depth.ExactHonest cfg physical.system)
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    (activated : plan.WellFormedActivation)
    (names : (circuitNames plan).Nodup)
    (hdisj : PlanDisjoint plan)
    (enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (hfixed : FixedTablesCover (Depth.system cfg physical.system) callableId fixedMaps logBlowup)
    {external : String} {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : prepared.ExactEvalFn external args value heap)
    (haddrInj : ∀ i j, i < heap.length → j < heap.length → (i : F) = (j : F) → i = j)
    (hwidthsNd : romWidths.Nodup)
    (hwidthsCov : ∀ p ∈ (WidthROM.ofHeapEncode heap (fun (i : Nat) => (i : F)) compiled.specialized.program.enums).entries,
      p.2.length ∈ romWidths)
    {N : Nat}
    (hbudget :
      let wrom := WidthROM.ofHeapEncode heap (fun (i : Nat) => (i : F)) compiled.specialized.program.enums
      ∀ {entry} (_ : prepared.find? external = some entry)
        {wires : List (WireValue F)} {output : WireValue F},
        DecodesValues compiled.circuit.system.enums wires (entryValues args) →
        output.decode compiled.circuit.system.enums = some (value.mapAddress (fun (i : Nat) => (i : F))) →
        Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ →
        Derives physical.system (Erasure.rawROM wrom)
          (Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩) →
        ∃ tree : Derivation physical.system (Erasure.rawROM wrom)
            (Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩),
          tree.height ≤ 2 ^ cfg.bits ∧ tree.rows.length ≤ N) :
    let wrom := WidthROM.ofHeapEncode heap (fun (i : Nat) => (i : F)) compiled.specialized.program.enums
    let decodedRom := ((ROM.ofHeap heap (fun (i : Nat) => (i : F))).encode compiled.specialized.program.enums).decode
      compiled.specialized.program.enums
    let circuits := lowerFullSystemWithPolicy callableId plan fixedMaps romWidths logBlowup
      segmented extDegree romLayout isZk numQueries policy
    let boundary := romBoundaryLedger (F := F) romWidths heap.length segmented
    ∃ entry, prepared.find? external = some entry ∧
      ∃ wires output root' traces,
        DecodesValues compiled.circuit.system.enums wires (entryValues args) ∧
        output.decode compiled.circuit.system.enums = some (value.mapAddress (fun (i : Nat) => (i : F))) ∧
        wrom.Valid ∧
        Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
        Depth.erase cfg root' =
          Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
        root'.channel ∉ cfg.names ∧
        totalRows (fnTracesOf callableId plan traces) ≤ N ∧
        (∀ tr ∈ romTracesOf callableId plan fixedMaps logBlowup traces, tr.height ≤ heap.length) ∧
        HeapCells decodedRom (fun (i : Nat) => (i : F)) heap ∧
        Represents decodedRom heap value (value.mapAddress (fun (i : Nat) => (i : F))) ∧
        ∃ hsat : LoweredSystemSatisfiedWithPolicy callableId plan fixedMaps romWidths logBlowup
          segmented extDegree romLayout isZk numQueries policy root' boundary traces,
        ∀ (β γ : K),
          (∀ (i : Nat) (hi : i < circuits.length),
            let c := circuits[i]'hi
            let tr := traces[i]'(hsat.airOk.length_eq.symm ▸ hi)
            ∀ r < tr.height, ∀ l ∈ c.lookups,
              (evalLookup embed β γ (tr.mainRow r) (tr.nextRow r) (tr.prepRow r)
                (if r = 0 then 1 else 0) (if r + 1 = tr.height then 1 else 0)
                (if r + 1 < tr.height then 1 else 0) l).2 ≠ 0) →
          ∃ (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K),
            (∀ (i : Nat) (hi : i < circuits.length),
              CircuitStage2Satisfied embed β γ (circuits[i]'hi)
                (traces[i]'(hsat.airOk.length_eq.symm ▸ hi))
                (acc i) (accInitial i) (accFinal i)) ∧
            ((List.range circuits.length).map fun i => accFinal i - accInitial i).sum +
              (fingerprint β γ ((encode callableId root').map embed))⁻¹ +
              ledgerLogUpSum embed β γ boundary = 0 := by
  obtain ⟨entry, hfind, heval⟩ := evaluated
  exact ⟨entry, hfind,
    generic_exactEvalFn_to_multiStark_forward embed compiled.circuit physical callableId idOk
      facts honest plan activated names hdisj enablesOk fixedMaps romWidths logBlowup segmented
      extDegree romLayout isZk numQueries policy hfixed (Modules.Prepared.entry_mem hfind) heval
      haddrInj hwidthsNd hwidthsCov (hbudget hfind)⟩

end TraceConstruction

/-! ## 4. Concrete Goldilocks Anti-Vacuity Witnesses -/

section NonVacuityWitnesses

abbrev WitnessGF := Library.U32.Goldilocks.F

private def castDeriv {F : Type} [Field F] [DecidableEq F]
    {sys : Circuit.System F} {rom : WireROM F} {m₁ m₂ : Circuit.Message F}
    (h : m₁ = m₂) (d : Derivation sys rom m₁) : Derivation sys rom m₂ :=
  h ▸ d

private theorem castDeriv_rows {F : Type} [Field F] [DecidableEq F]
    {sys : Circuit.System F} {rom : WireROM F} {m₁ m₂ : Circuit.Message F}
    (h : m₁ = m₂) (d : Derivation sys rom m₁) :
    (castDeriv h d).rows = d.rows := by
  subst h; rfl

private theorem castDeriv_height {F : Type} [Field F] [DecidableEq F]
    {sys : Circuit.System F} {rom : WireROM F} {m₁ m₂ : Circuit.Message F}
    (h : m₁ = m₂) (d : Derivation sys rom m₁) :
    (castDeriv h d).height = d.height := by
  subst h; rfl

private def castDerivs {F : Type} [Field F] [DecidableEq F]
    {sys : Circuit.System F} {rom : WireROM F} {ms₁ ms₂ : List (Circuit.Message F)}
    (h : ms₁ = ms₂) (ds : Derivations sys rom ms₁) : Derivations sys rom ms₂ :=
  h ▸ ds

private theorem castDerivs_rows {F : Type} [Field F] [DecidableEq F]
    {sys : Circuit.System F} {rom : WireROM F} {ms₁ ms₂ : List (Circuit.Message F)}
    (h : ms₁ = ms₂) (ds : Derivations sys rom ms₁) :
    (castDerivs h ds).rows = ds.rows := by
  subst h; rfl

private theorem castDerivs_height {F : Type} [Field F] [DecidableEq F]
    {sys : Circuit.System F} {rom : WireROM F} {ms₁ ms₂ : List (Circuit.Message F)}
    (h : ms₁ = ms₂) (ds : Derivations sys rom ms₁) :
    (castDerivs h ds).height = ds.height := by
  subst h; rfl

/-- Non-recursive `Depth.Config` for `sq6PtrEqPhysical` (`limbs = []`, `2 ^ bits = 1`, no extra range maps). -/
def sq7PtrEqDepthConfig : Depth.Config where
  limbs := []
  plans := [("A::f", { recursive := false, slots := [] })]
  ranks := [("A::f", 0)]
  structural := []

private theorem sq7_ptrEq_depth_cert :
    Depth.Structural.certify sq7PtrEqDepthConfig sq6PtrEqPhysical.system = true := by
  decide

private theorem sq7_ptrEq_depth_facts :
    Depth.Structural.Facts sq7PtrEqDepthConfig sq6PtrEqPhysical.system :=
  Depth.Structural.certify_facts sq7_ptrEq_depth_cert

private theorem sq7_ptrEq_depth_honest :
    Depth.ExactHonest sq7PtrEqDepthConfig sq6PtrEqPhysical.system := by
  apply Depth.exactHonest_of_nonrecursive sq7_ptrEq_depth_facts
  intro chip hchip
  have : ∀ c ∈ sq6PtrEqPhysical.system.chips, sq7PtrEqDepthConfig.recursive c.name = false := by
    decide
  exact this chip hchip

private theorem findChip?_eq_some_of_mem {F : Type} {chips : List (Circuit.Chip F)}
    (hnd : (chips.map Circuit.Chip.name).Nodup) :
    ∀ c ∈ chips, chips.find? (·.name == c.name) = some c := by
  induction chips with
  | nil => intro _ h; cases h
  | cons hd tl ih =>
      intro c hc
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hc with rfl | htl
      · simp
      · have hne : hd.name ≠ c.name := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨c, htl, rfl⟩)
        simp [beq_eq_false_iff_ne.mpr hne, ih hnd.2 c htl]

private theorem planCertificate_all_singles {F : Type} [Field F] [DecidableEq F]
    {sys : Circuit.System F} {id : String → Except String Nat}
    (hnd : (sys.chips.map Circuit.Chip.name).Nodup) :
    Grouping.PlanCertificate (id := id) sys sys.chips [] :=
  ⟨fun c hc => findChip?_eq_some_of_mem hnd c hc,
   fun _ h => (by cases h),
   fun _ hc => Or.inl hc⟩

/-- Ungrouped certified `Grouping.Plan` over `Depth.system sq7PtrEqDepthConfig sq6PtrEqPhysical.system`. -/
def sq7PtrEqPlan :
    Grouping.Plan (Depth.system sq7PtrEqDepthConfig sq6PtrEqPhysical.system) (fun _ => .ok 0) where
  singles := (Depth.system sq7PtrEqDepthConfig sq6PtrEqPhysical.system).chips
  groups := []
  certificate := planCertificate_all_singles (by decide)

private theorem sq7_ptrEq_plan_activated : sq7PtrEqPlan.WellFormedActivation := by
  decide

private theorem sq7_ptrEq_plan_names : (circuitNames sq7PtrEqPlan).Nodup := by
  decide

private theorem sq7_ptrEq_plan_enables :
    ∀ c ∈ allChips sq7PtrEqPlan, checkChipEnables c = true := by
  intro c hc
  apply Aiur.Tiling.Bridge.checkChipEnables_of_const_enables
  · intro s hs
    have hno : ∀ c ∈ allChips sq7PtrEqPlan, c.sends = [] := by decide
    rw [hno c hc] at hs; cases hs
  · intro m hm
    have hmemEn : ∀ c ∈ allChips sq7PtrEqPlan, c.memory.map (·.enable) = [.const 1] := by
      intro c' hc'
      have hlen : (allChips sq7PtrEqPlan).length = 1 := rfl
      cases hcs : allChips sq7PtrEqPlan with
      | nil => simp [hcs] at hlen
      | cons hd tl =>
          have htl : tl = [] := by
            simp only [hcs, List.length_cons, Nat.succ.injEq, List.length_eq_zero_iff] at hlen
            exact hlen
          subst htl
          rw [hcs] at hc'
          simp only [List.mem_singleton] at hc'
          subst hc'
          have : (allChips sq7PtrEqPlan).map (fun c => c.memory.map (·.enable)) = [[.const 1]] := rfl
          rw [hcs] at this
          simpa using this
    have hm' : m.enable ∈ c.memory.map (·.enable) := List.mem_map.mpr ⟨m, hm, rfl⟩
    rw [hmemEn c hc, List.mem_singleton] at hm'
    exact Or.inr hm'

private theorem sq7_ptrEq_budget :
    ∀ {wrom : WidthROM WitnessGF} {m : Circuit.Message WitnessGF},
      Derives sq6PtrEqPhysical.system (Erasure.rawROM wrom) m →
      ∃ tree : Derivation sq6PtrEqPhysical.system (Erasure.rawROM wrom) m,
        tree.height ≤ 2 ^ sq7PtrEqDepthConfig.bits ∧ tree.rows.length ≤ 1 := by
  intro wrom m hder
  obtain ⟨t⟩ := hder
  cases t with
  | table hmem =>
      have hmaps : sq6PtrEqPhysical.system.maps = [] := rfl
      simp [System.MapClaim, System.mapClaims, hmaps] at hmem
  | node chip row lookup valid children =>
      have hmem := List.mem_of_find?_eq_some lookup
      have hnoSends : ∀ c ∈ sq6PtrEqPhysical.system.chips, c.sends = [] := by decide
      have hpremNil : chip.premises row = [] := by
        simp [Chip.premises, hnoSends chip hmem]
      have hchR : children.rows = [] := by
        rw [← castDerivs_rows hpremNil children]
        cases castDerivs hpremNil children; rfl
      have hchH : children.height = 0 := by
        rw [← castDerivs_height hpremNil children]
        cases castDerivs hpremNil children; rfl
      refine ⟨Derivation.node chip row lookup valid children, ?_, ?_⟩
      · simp [Derivation.height, hchH, sq7PtrEqDepthConfig, Depth.Config.bits]
      · simp [Derivation.rows, hchR]

/-- **End-to-End Square 6 → Square 7 Goldilocks Anti-Vacuity Witness (`sq7_ptrEq_depth_grouped_multistark_nonvacuous`):**
Demonstrates on the real `ptr_eq` Goldilocks program (`ptrEqFree = false`, heap `[.field 42]`,
return value `.ptr .field 0`) that `generic_exactEvalFn_to_multiStark_forward` is unconditionally
non-vacuous under `LookupGroupPolicy.friAware`, `isZk = true`, `numQueries = 100`,
`RomLayout.vectorized`, and BOTH `segmented = false` and `segmented = true`, delivering
`LoweredSystemSatisfiedWithPolicy` AND Stage-2 grouped LogUp accumulators (`CircuitStage2Satisfied`). -/
theorem sq7_ptrEq_depth_grouped_multistark_nonvacuous (segmented : Bool) :
    sq6PtrEqSpecialized.program.ptrEqFree = false ∧
    Physical.prepare sq6PtrEqGenericArtifact.artifact = .ok sq6PtrEqPhysical ∧
    sq6PtrEqSource.run "A::f" [] 6 = .ok (.ptr .field 0, [.field 42]) ∧
    let wrom := WidthROM.ofHeapEncode [(.field 42 : SourceValue WitnessGF)]
      (fun (i : Nat) => (i : WitnessGF)) sq6PtrEqSpecialized.program.enums
    let decodedRom :=
      ((ROM.ofHeap [(.field 42 : SourceValue WitnessGF)] (fun (i : Nat) => (i : WitnessGF))).encode
        sq6PtrEqSpecialized.program.enums).decode sq6PtrEqSpecialized.program.enums
    let circuits := lowerFullSystemWithPolicy (fun _ => 0) sq7PtrEqPlan [] [1] 1 segmented 2
      .vectorized true 100 .friAware
    let boundary := romBoundaryLedger (F := WitnessGF) [1] 1 segmented
    ∃ wires output root' traces,
      DecodesValues sq6PtrEqGenericArtifact.system.enums wires [] ∧
      output.decode sq6PtrEqGenericArtifact.system.enums = some (.ptr .field 0) ∧
      wrom.Valid ∧
      Circuit.Erasure.Signed sq6PtrEqGenericArtifact.system ⟨"A::f", wires, output⟩ ∧
      Depth.erase sq7PtrEqDepthConfig root' =
        Circuit.Erasure.message sq6PtrEqGenericArtifact.system ⟨"A::f", wires, output⟩ ∧
      root'.channel ∉ sq7PtrEqDepthConfig.names ∧
      totalRows (fnTracesOf (fun _ => 0) sq7PtrEqPlan traces) ≤ 1 ∧
      (∀ tr ∈ romTracesOf (fun _ => 0) sq7PtrEqPlan [] 1 traces, tr.height ≤ 1) ∧
      HeapCells decodedRom (fun (i : Nat) => (i : WitnessGF)) [.field 42] ∧
      Represents decodedRom [.field 42] (.ptr .field 0) (.ptr .field 0) ∧
      ∃ hsat : LoweredSystemSatisfiedWithPolicy (fun _ => 0) sq7PtrEqPlan [] [1] 1 segmented 2
        .vectorized true 100 .friAware root' boundary traces,
      ∀ (β γ : WitnessGF),
        (∀ (i : Nat) (hi : i < circuits.length),
          let c := circuits[i]'hi
          let tr := traces[i]'(hsat.airOk.length_eq.symm ▸ hi)
          ∀ r < tr.height, ∀ l ∈ c.lookups,
            (evalLookup (RingHom.id WitnessGF) β γ (tr.mainRow r) (tr.nextRow r) (tr.prepRow r)
              (if r = 0 then 1 else 0) (if r + 1 = tr.height then 1 else 0)
              (if r + 1 < tr.height then 1 else 0) l).2 ≠ 0) →
        ∃ (acc : Nat → Nat → Nat → WitnessGF) (accInitial accFinal : Nat → WitnessGF),
          (∀ (i : Nat) (hi : i < circuits.length),
            CircuitStage2Satisfied (RingHom.id WitnessGF) β γ (circuits[i]'hi)
              (traces[i]'(hsat.airOk.length_eq.symm ▸ hi))
              (acc i) (accInitial i) (accFinal i)) ∧
          ((List.range circuits.length).map fun i => accFinal i - accInitial i).sum +
            (fingerprint β γ ((encode (fun _ => 0) root').map (RingHom.id WitnessGF)))⁻¹ +
            ledgerLogUpSum (RingHom.id WitnessGF) β γ boundary = 0 := by
  have hEval : Generic.SourceSemantics.ExactEvalFn sq6PtrEqSource.world "A::f" [] []
      (.ptr .field 0) [.field 42] :=
    (Generic.Source.run_spec_exact sq6_ptrEq_source_run_ok).2
  have hfixed : FixedTablesCover (Depth.system sq7PtrEqDepthConfig sq6PtrEqPhysical.system)
      (fun _ => 0) [] 1 :=
    FixedTablesCover.empty (fun _ => 0) 1 rfl
  have haddrInj : ∀ i j, i < ([(.field 42 : SourceValue WitnessGF)]).length →
      j < ([(.field 42 : SourceValue WitnessGF)]).length →
      (i : WitnessGF) = (j : WitnessGF) → i = j := by
    intro i j hi hj _; simp at hi hj; omega
  have hwidthsNd : ([1] : List Nat).Nodup := List.nodup_singleton 1
  have hwidthsCov : ∀ p ∈ (WidthROM.ofHeapEncode [(.field 42 : SourceValue WitnessGF)]
      (fun (i : Nat) => (i : WitnessGF)) sq6PtrEqSpecialized.program.enums).entries,
      p.2.length ∈ ([1] : List Nat) := by
    intro p hp
    unfold WidthROM.ofHeapEncode WidthROM.ofWireROM ROM.encode ROM.ofHeap at hp
    simp only [List.mem_map, List.mem_filterMap] at hp
    obtain ⟨⟨a, wv⟩, ⟨entry, hvMem, hEnc⟩, rfl⟩ := hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hvMem
    have hval : ([(.field 42 : SourceValue WitnessGF)])[i] = .field 42 := by
      cases i with
      | mk v hv =>
          simp only [List.length_singleton] at hv
          have hv0 : v = 0 := by omega
          subst hv0; rfl
    obtain ⟨wv0, hwv0, hEq⟩ := Option.map_eq_some_iff.mp hEnc
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨_, hwvEq⟩ := hEq
    subst hwvEq
    simp only [hval, Value.mapAddress, Value.encode, Value.wellFormed, Value.type,
      Declarations.layout_field, Except.toOption, Layout.encode, bind, Option.bind, pure,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hwv0
    subst hwv0
    simp
  obtain ⟨wires, output, root', traces, hargs, hdec, hvalid, hsigned, herase, houtside, hrows,
    hromH, hcells, hrep, hsat, hstage2⟩ :=
    generic_exactEvalFn_to_multiStark_forward (RingHom.id WitnessGF)
      sq6PtrEqGenericArtifact sq6PtrEqPhysical (fun _ => 0) (fun _ _ h => (Except.ok.inj h).symm)
      sq7_ptrEq_depth_facts sq7_ptrEq_depth_honest sq7PtrEqPlan sq7_ptrEq_plan_activated
      sq7_ptrEq_plan_names (planDisjoint_of_groups_nil sq7PtrEqPlan rfl)
      sq7_ptrEq_plan_enables [] [1] 1 segmented 2 .vectorized true 100 .friAware hfixed
      (by simp) hEval haddrInj hwidthsNd hwidthsCov (fun _ _ _ hder => sq7_ptrEq_budget hder)
  simp only [Value.mapAddress, Nat.cast_zero] at hdec hrep
  exact ⟨sq6_ptrEq_ptrEqFree_false, sq6_ptrEq_physical_prepare_ok, sq6_ptrEq_source_run_ok,
    wires, output, root', traces, hargs, hdec, hvalid, hsigned, herase, houtside, hrows,
    hromH, hcells, hrep, hsat, hstage2⟩

private theorem exists_beta_avoiding_lookups
    {F K : Type} [Ring F] [Field K] [Fintype K] [DecidableEq K]
    (embed : F →+* K) (γ : K)
    (circuits : List (CompiledCircuit F)) (traces : List (CircuitTrace F))
    (hlen : traces.length = circuits.length)
    (hcard : systemLookupBudget circuits traces ≤ Fintype.card K) :
    ∃ β : K,
      ∀ (i : Nat) (hi : i < circuits.length),
        let c := circuits[i]'hi
        let tr := traces[i]'(hlen.symm ▸ hi)
        ∀ r < tr.height, ∀ l ∈ c.lookups,
          (evalLookup embed β γ (tr.mainRow r) (tr.nextRow r) (tr.prepRow r)
            (if r = 0 then 1 else 0) (if r + 1 = tr.height then 1 else 0)
            (if r + 1 < tr.height then 1 else 0) l).2 ≠ 0 := by
  let perCircuit : CompiledCircuit F → CircuitTrace F → List K := fun c tr =>
    (List.range tr.height).flatMap fun r =>
      c.lookups.map fun l =>
        -((l.args.map fun a => embed (a.eval (tr.mainRow r) (tr.nextRow r) (tr.prepRow r)
          (if r = 0 then 1 else 0) (if r + 1 = tr.height then 1 else 0)
          (if r + 1 < tr.height then 1 else 0))).foldr (fun a acc => acc * γ + a) 0)
  let bads : List K := (List.zipWith perCircuit circuits traces).flatten
  have hperLen : ∀ c tr, (perCircuit c tr).length = tr.height * c.lookups.length := by
    intro c tr
    dsimp only [perCircuit]
    rw [List.length_flatMap]
    have hconst : ((List.range tr.height).map fun r =>
        (c.lookups.map fun l =>
          -((l.args.map fun a => embed (a.eval (tr.mainRow r) (tr.nextRow r) (tr.prepRow r)
            (if r = 0 then 1 else 0) (if r + 1 = tr.height then 1 else 0)
            (if r + 1 < tr.height then 1 else 0))).foldr (fun a acc => acc * γ + a) 0)).length) =
        List.replicate tr.height c.lookups.length := by
      apply List.ext_getElem
      · simp
      · intro r hr1 _
        simp
    rw [hconst, List.sum_replicate, smul_eq_mul]
  have hbadsLen : bads.length =
      (List.zipWith (fun c tr => tr.height * c.lookups.length) circuits traces).sum := by
    dsimp only [bads]
    rw [List.length_flatten]
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      have hi : i < circuits.length := by simpa [hlen] using hi1
      simp [hi, hlen, hperLen]
  have hlt : bads.toFinset.card < (Finset.univ : Finset K).card := by
    calc
      bads.toFinset.card ≤ bads.length := List.toFinset_card_le bads
      _ = (List.zipWith (fun c tr => tr.height * c.lookups.length) circuits traces).sum := hbadsLen
      _ < systemLookupBudget circuits traces := by unfold systemLookupBudget; omega
      _ ≤ Fintype.card K := hcard
      _ = (Finset.univ : Finset K).card := Finset.card_univ.symm
  obtain ⟨β, _, hnotMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨β, fun i hi r hr l hl hzero => hnotMem (List.mem_toFinset.mpr ?_)⟩
  apply List.mem_flatten.mpr
  refine ⟨perCircuit (circuits[i]'hi) (traces[i]'(hlen.symm ▸ hi)), ?_, ?_⟩
  · apply List.mem_iff_getElem.mpr
    refine ⟨i, by simp [hlen, hi], by simp⟩
  · apply List.mem_flatMap.mpr
    refine ⟨r, List.mem_range.mpr hr, List.mem_map.mpr ⟨l, hl, ?_⟩⟩
    unfold evalLookup fingerprint at hzero
    dsimp only at hzero
    linear_combination -hzero

private theorem klaneRomEntries_length_le {F : Type} [Field F] [DecidableEq F]
    (w K : Nat) (tr : CircuitTrace F) :
    (klaneRomEntries w K tr).length ≤ max K 1 * tr.height := by
  unfold klaneRomEntries
  split_ifs with hK
  · unfold scalarRomTraceEntries
    rw [List.length_flatMap]
    have hle : ∀ r ∈ (List.range tr.height).map tr.mainRow, (scalarRomRowEntries w r).length ≤ 1 := by
      intro r _; unfold scalarRomRowEntries; split_ifs <;> simp
    have hsum : ∀ (rows : List (Nat → F)),
        (∀ r ∈ rows, (scalarRomRowEntries w r).length ≤ 1) →
        (rows.map fun r => (scalarRomRowEntries w r).length).sum ≤ rows.length := by
      intro rows
      induction rows with
      | nil => intro _; simp
      | cons x xs ih =>
          intro h
          have hx := h x List.mem_cons_self
          have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          omega
    have h1 := hsum ((List.range tr.height).map tr.mainRow) hle
    have h2 : ((List.range tr.height).map tr.mainRow).length = tr.height := by simp
    rw [h2] at h1
    have h3 : tr.height ≤ max K 1 * tr.height := by
      have : 1 ≤ max K 1 := le_max_right K 1
      simpa [Nat.one_mul] using Nat.mul_le_mul_right tr.height this
    omega
  · unfold vecTraceEntries
    rw [List.length_flatMap]
    have hle : ∀ r ∈ (List.range tr.height).map tr.mainRow, (vecRowEntries w K r).length ≤ K := by
      intro r _
      unfold vecRowEntries
      rw [List.length_map, List.length_range]
      unfold vecRowActiveCount
      exact (List.length_filter_le _ _).trans (by rw [List.length_range])
    have hsum : ∀ (rows : List (Nat → F)),
        (∀ r ∈ rows, (vecRowEntries w K r).length ≤ K) →
        (rows.map fun r => (vecRowEntries w K r).length).sum ≤ K * rows.length := by
      intro rows
      induction rows with
      | nil => intro _; simp
      | cons x xs ih =>
          intro h
          have hx := h x List.mem_cons_self
          have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
          omega
    have h1 := hsum ((List.range tr.height).map tr.mainRow) hle
    have h2 : ((List.range tr.height).map tr.mainRow).length = tr.height := by simp
    rw [h2] at h1
    have h3 : K ≤ max K 1 := le_max_left K 1
    exact h1.trans (Nat.mul_le_mul_right tr.height h3)

/-- **Forward-to-Backward Goldilocks Round-Trip Anti-Vacuity Witness
(`sq7_ptrEq_forward_backward_roundtrip_nonvacuous`):**
Takes the concrete lowered traces and Stage-2 grouped LogUp accumulators produced by
`sq7_ptrEq_depth_grouped_multistark_nonvacuous true` (`S7-03`, under `LookupGroupPolicy.friAware`,
`isZk = true`, `numQueries = 100`, `RomLayout.vectorized`, `segmented = true`), selects a
concrete Goldilocks challenge `(β, 0)` avoiding all lookup denominators, and feeds the resulting
Stage-2 proof back into the production backward headline
`lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks`
(`S7-05` + `S7-08` + `S7-11`, `rowCap = 1`), recovering `rom.Valid`, a call-depth-bounded
evaluation `prepared.EvalFnBounded`, and `Represents ... heap value (.ptr .field 0)`. -/
theorem sq7_ptrEq_forward_backward_roundtrip_nonvacuous
    (hprep : Generic.prepare sq6PtrEqAssembly.program = .ok sq6PtrEqSource)
    (hclosed : sq6PtrEqAssembly.instances.contains (.mk "A" []) = true) :
    let prepared : Modules.Prepared sq6PtrEqProgram :=
      ⟨⟨sq6PtrEqAssembly, sq6PtrEqSource, hprep⟩, [sq6PtrEqSelection hclosed]⟩
    let compiled : ModulesArtifact prepared :=
      ⟨sq6PtrEqSpecialized, sq6PtrEqGenericArtifact⟩
    let physical : Physical.Prepared compiled.circuit.artifact := sq6PtrEqPhysical
    ∃ traces : List (CircuitTrace WitnessGF),
      let rom := extractWidthROM [1] .vectorized
        (romTracesOf (fun _ => 0) sq7PtrEqPlan [] 1 traces)
      rom.Valid ∧
      ∃ value heap,
        prepared.EvalFnBounded
          ((1 * compiled.circuit.inlined.program.functions.length) *
              (compiled.circuit.inlined.maxExpandDepth + 1) +
            compiled.circuit.inlined.maxExpandDepth)
          "A::f" [] value heap ∧
        Represents ((Erasure.typedROM compiled.circuit.system rom).decode
          compiled.specialized.program.enums) heap value (.ptr .field 0) := by
  intro prepared compiled physical
  obtain ⟨_, _, _, wires, output, root', traces, hargs, hdec, _, hsigned, herase, houtside,
    hrows, hromH, _, _, hsat, hstage2⟩ :=
    sq7_ptrEq_depth_grouped_multistark_nonvacuous true
  -- Pin concrete `wires`, `output`, and `root'`
  have hwiresNil : wires = [] := by
    cases wires with
    | nil => rfl
    | cons _ _ => simp [DecodesValues] at hargs
  have houtEq : output = ⟨.ptr .field, [0]⟩ := by
    rcases output with ⟨ty, ws⟩
    have hdec' := hdec
    unfold WireValue.decode at hdec'
    simp only [bind, Option.bind, pure] at hdec'
    cases hlay : sq6PtrEqGenericArtifact.system.enums.layout ty with
    | error _ => simp [hlay, Except.toOption] at hdec'
    | ok lay =>
        simp only [hlay, Except.toOption] at hdec'
        cases hld : lay.decode ws with
        | none => simp [hld] at hdec'
        | some v =>
            simp only [hld] at hdec'
            split_ifs at hdec' with hty
            have hvEq : v = .ptr .field 0 := Option.some.inj hdec'
            subst hvEq
            have htyEq : ty = .ptr .field := by
              simp only [Value.hasType, Value.type, Bool.and_eq_true, decide_eq_true_eq] at hty
              exact hty.1.symm
            subst htyEq
            have hlayEq : lay = .ptr .field := by
              have : sq6PtrEqGenericArtifact.system.enums.layout (.ptr .field) = .ok (.ptr .field) := by
                simp [Declarations.layout, Declarations.expand, Ty.checkNames, Ty.layoutWith,
                  bind, Except.bind, pure, Except.pure]
              rw [this] at hlay
              exact (Except.ok.inj hlay).symm
            subst hlayEq
            cases ws with
            | nil => simp [Layout.decode] at hld
            | cons x xs =>
                cases xs with
                | nil =>
                    simp only [Layout.decode, Option.some.injEq] at hld
                    injection hld with _ hx
                    subst hx
                    rfl
                | cons _ _ => simp [Layout.decode] at hld
  have hrootEq : root' = Erasure.flatten ⟨"A::f", [], ⟨.ptr .field, [0]⟩⟩ := by
    have herase' := herase
    rw [hwiresNil, houtEq] at herase'
    have hdyn : Erasure.dynamic sq6PtrEqGenericArtifact.system "A::f" = true := by decide
    have hmsgEq : Erasure.message sq6PtrEqGenericArtifact.system ⟨"A::f", [], ⟨.ptr .field, [0]⟩⟩ =
        Erasure.flatten ⟨"A::f", [], ⟨.ptr .field, [0]⟩⟩ := by
      simp [Erasure.message, hdyn]
    rw [hmsgEq] at herase'
    have hch : root'.channel = "A::f" := by
      have h1 := congrArg Circuit.Message.channel herase'
      have h2 : (Depth.erase sq7PtrEqDepthConfig root').channel = root'.channel := by
        unfold Depth.erase; split_ifs <;> rfl
      exact h2.symm.trans h1
    have hnr : sq7PtrEqDepthConfig.recursive root'.channel = false := by
      rw [hch]; rfl
    unfold Depth.erase at herase'
    simpa [hnr] using herase'
  -- Verify `checkDepthPlan`, `DisjointIntervalsP`, `Shaped.check`, `checkContext`
  have hcertOK : physical.checkDepthPlan compiled.circuit.inlined.program sq7PtrEqDepthConfig [] sq7PtrEqPlan = true := by
    rw [Physical.Prepared.checkDepthPlan_iff]
    refine ⟨⟨sq7_ptrEq_depth_cert, ?_⟩, by decide, sq7_ptrEq_plan_activated⟩
    have hchk : Depth.Structural.check sq7PtrEqDepthConfig sq6PtrEqGenericArtifact.inlined.program
        sq6PtrEqPhysical.representative [] = true := by
      unfold Depth.Structural.check
      have hlen : sq6PtrEqGenericArtifact.inlined.program.functions.length ≤ 65536 := by decide
      simpa [sq7PtrEqDepthConfig] using hlen
    exact hchk
  have hselected : prepared.find? "A::f" = some (sq6PtrEqSelection hclosed) := rfl
  have hdisjIvls : ∀ w ∈ ([1] : List Nat), DisjointIntervalsP Library.U32.Goldilocks.modulus [(0, 1)] := by
    intro w _
    refine ⟨fun iv hiv => ?_, fun i hi => by simp at hi⟩
    simp only [List.mem_singleton] at hiv; subst hiv
    exact ⟨by omega, by decide⟩
  have hshaped : Aiur.Tiling.Bridge.Shaped.check (Depth.system sq7PtrEqDepthConfig sq6PtrEqPhysical.system)
      (allChips sq7PtrEqPlan) (fun _ => 0) root' (2 ^ 63) = true := by
    rw [hrootEq]
    unfold Aiur.Tiling.Bridge.Shaped.check
    have hmaps : (Depth.system sq7PtrEqDepthConfig sq6PtrEqPhysical.system).mapClaims = [] := by
      have h1 : (Depth.system sq7PtrEqDepthConfig sq6PtrEqPhysical.system).maps = [] := rfl
      simp [System.mapClaims, h1]
    have hchAll : ∀ x ∈ Aiur.Tiling.Bridge.channels
        (Depth.system sq7PtrEqDepthConfig sq6PtrEqPhysical.system) (allChips sq7PtrEqPlan)
        (Erasure.flatten ⟨"A::f", [], ⟨.ptr .field, [0]⟩⟩), x = "A::f" := by
      intro x hx
      unfold Aiur.Tiling.Bridge.channels at hx
      rw [hmaps] at hx
      have hchEq : (allChips sq7PtrEqPlan).map Chip.name = ["A::f"] := by decide
      have hsendsNil : (allChips sq7PtrEqPlan).flatMap (fun c => c.sends.map (·.channel)) = [] := by decide
      simp [hchEq, hsendsNil, Erasure.flatten] at hx
      exact hx
    have hsends : ∀ c ∈ allChips sq7PtrEqPlan, c.sends = [] := by decide
    have hrootSh : ∀ c ∈ allChips sq7PtrEqPlan,
        Erasure.messageShape (Erasure.flatten (⟨"A::f", [], ⟨.ptr .field, [0]⟩⟩ : Circuit.Message WitnessGF)) =
          Erasure.signature c := by
      intro c hc
      have h1 : (allChips sq7PtrEqPlan).map Erasure.signature =
          [([(.tuple [], 0)], (.tuple [.field], 1))] := rfl
      have hmem : Erasure.signature c ∈ (allChips sq7PtrEqPlan).map Erasure.signature :=
        List.mem_map.mpr ⟨c, hc, rfl⟩
      rw [h1, List.mem_singleton] at hmem
      rw [hmem]
      rfl
    have hmemSh : ∀ c ∈ allChips sq7PtrEqPlan, ∀ m ∈ c.memory,
        m.value.type = .tuple (List.replicate m.value.words.length .field) := by
      intro c hc m hm
      have hc' : c ∈ (Depth.system sq7PtrEqDepthConfig sq6PtrEqPhysical.system).chips := by
        simpa [allChips, sq7PtrEqPlan] using hc
      obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc'
      have hc1' : c1 ∈ (Erasure.system sq6PtrEqGenericArtifact.system).chips := hc1
      obtain ⟨c0, _, rfl⟩ := List.mem_map.mp hc1'
      obtain ⟨m0, _, rfl⟩ := List.mem_map.mp hm
      rfl
    simp only [hmaps, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro c hc s hs; rw [hsends c hc] at hs; cases hs
    · intro c hc s hs; rw [hsends c hc] at hs; cases hs
    · intro c hc; exact Or.inr (hrootSh c hc)
    · intro c hc m hm; exact hmemSh c hc m hm
    · intro x hx y hy; exact Or.inr ((hchAll x hx).trans (hchAll y hy).symm)
    · intro _ _; decide
  have hctxEmpty : (Depth.system sq7PtrEqDepthConfig sq6PtrEqPhysical.system).checkContext
      (Erasure.rawROM ⟨[]⟩) root' = .ok () := by
    have hfindChip : (sq6PtrEqGenericArtifact.system.findChip? "A::f").isSome = true := by decide
    obtain ⟨orig, horig⟩ := Option.isSome_iff_exists.mp hfindChip
    have hrootAsMsg : root' = Erasure.message sq6PtrEqGenericArtifact.system ⟨"A::f", wires, output⟩ := by
      have hch : root'.channel = "A::f" := by rw [hrootEq]; rfl
      have hnr : sq7PtrEqDepthConfig.recursive root'.channel = false := by rw [hch]; rfl
      unfold Depth.erase at herase
      simpa [hnr] using herase
    rw [hrootAsMsg]
    apply System.checkContext_iff.mpr
    refine ⟨Erasure.message_wellFormed_of_findChip sq6PtrEqGenericArtifact.system _ horig,
      Erasure.message_publicArguments_of_findChip sq6PtrEqGenericArtifact.system _ horig,
      fun _ ha => (by cases ha),
      Depth.system_wellFormed sq6PtrEqPhysical.system_wellFormed sq7_ptrEq_depth_facts⟩
  -- Compute exact `systemLookupBudget < 2 ^ 63` and `hromCnt`
  set circuits := lowerFullSystemWithPolicy (fun _ => 0) sq7PtrEqPlan [] [1] 1 true 2
    .vectorized true 100 .friAware
  have hcircMap : circuits =
      (lowerPlanFunctionsOrdered (fun _ => 0) sq7PtrEqPlan ++
        lowerFixedTables (F := WitnessGF) [] 1 ++
        lowerRomCircuitsWithLayout (F := WitnessGF) [1] true .vectorized).map
        (compileRetuneWithPolicy 1 2 true 100 .friAware) :=
    lowerFullSystemWithPolicy_eq_map (fun _ => 0) sq7PtrEqPlan [] [1] 1 true 2 .vectorized true 100 .friAware
  have hfnInpLen : (lowerPlanFunctionsOrdered (fun _ => 0) sq7PtrEqPlan).length = 1 := rfl
  have htblInpLen : (lowerFixedTables (F := WitnessGF) [] 1).length = 0 := rfl
  have hromInpLen : (lowerRomCircuitsWithLayout (F := WitnessGF) [1] true .vectorized).length = 1 := rfl
  have hcircLen : circuits.length = 2 := by
    rw [hcircMap, List.length_map, List.length_append, List.length_append,
      hfnInpLen, htblInpLen, hromInpLen]
  have htrLen : traces.length = 2 := hsat.airOk.length_eq.symm.trans hcircLen
  have hlookLen : ∀ (inp : CircuitInput WitnessGF),
      (compileRetuneWithPolicy 1 2 true 100 .friAware inp).lookups.length = inp.lookups.length := by
    intro inp
    have h1 := (compileRetuneWithPolicy_lookups_perm 1 2 true 100 .friAware inp).length_eq
    have h2 := (retune_lookups_perm (compileCircuit inp 2) (2 ^ 1) 2).1.length_eq
    exact h1.trans h2
  have hbudget : systemLookupBudget circuits traces < 2 ^ 63 := by
    cases htrEq : traces with
    | nil => simp [htrEq] at htrLen
    | cons tr0 rest =>
        cases rest with
        | nil => simp [htrEq] at htrLen
        | cons tr1 rest2 =>
            cases rest2 with
            | cons _ _ => simp [htrEq] at htrLen
            | nil =>
                have htr0H : tr0.height ≤ 1 := by
                  have hfn : fnTracesOf (fun _ => 0) sq7PtrEqPlan [tr0, tr1] = [tr0] := by
                    simp [fnTracesOf, hfnInpLen]
                  rw [htrEq, hfn] at hrows
                  simpa [totalRows] using hrows
                have htr1H : tr1.height ≤ 1 := by
                  have hrom : romTracesOf (fun _ => 0) sq7PtrEqPlan [] 1 [tr0, tr1] = [tr1] := by
                    simp [romTracesOf, hfnInpLen, htblInpLen]
                  rw [htrEq, hrom] at hromH
                  exact hromH tr1 List.mem_cons_self
                cases hfn1 : lowerPlanFunctionsOrdered (fun _ => 0) sq7PtrEqPlan with
                | nil => simp [hfn1] at hfnInpLen
                | cons fnInp fnTl =>
                    cases fnTl with
                    | cons _ _ => simp [hfn1] at hfnInpLen
                    | nil =>
                        cases hrom1 : lowerRomCircuitsWithLayout (F := WitnessGF) [1] true .vectorized with
                        | nil => simp [hrom1] at hromInpLen
                        | cons romInp romTl =>
                            cases romTl with
                            | cons _ _ => simp [hrom1] at hromInpLen
                            | nil =>
                                have htbl0 : lowerFixedTables (F := WitnessGF) [] 1 = [] :=
                                  List.eq_nil_of_length_eq_zero htblInpLen
                                have hcircPair : circuits =
                                    [compileRetuneWithPolicy 1 2 true 100 .friAware fnInp,
                                     compileRetuneWithPolicy 1 2 true 100 .friAware romInp] := by
                                  rw [hcircMap, hfn1, htbl0, hrom1]; rfl
                                have hc0Len : fnInp.lookups.length ≤ 100 := by
                                  have hAll : ∀ inp ∈ lowerPlanFunctionsOrdered (fun _ => 0) sq7PtrEqPlan,
                                      inp.lookups.length ≤ 100 := by decide
                                  exact hAll fnInp (hfn1 ▸ List.mem_cons_self)
                                have hc1Len : romInp.lookups.length ≤ 100 := by
                                  have hAll : ∀ inp ∈ lowerRomCircuitsWithLayout (F := WitnessGF) [1] true .vectorized,
                                      inp.lookups.length ≤ 100 := by decide
                                  exact hAll romInp (hrom1 ▸ List.mem_cons_self)
                                unfold systemLookupBudget
                                rw [hcircPair]
                                simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil,
                                  add_zero, hlookLen]
                                have hmul0 : tr0.height * fnInp.lookups.length ≤ 100 := by nlinarith
                                have hmul1 : tr1.height * romInp.lookups.length ≤ 100 := by nlinarith
                                omega
  have hromCnt : List.Forall₂ (fun w tr => (extractRomEntries w .vectorized tr).length + 1 <
      Library.U32.Goldilocks.modulus) [1]
      (romTracesOf (fun _ => 0) sq7PtrEqPlan [] 1 traces) := by
    have hromLen : (romTracesOf (fun _ => 0) sq7PtrEqPlan [] 1 traces).length = 1 := by
      simp [romTracesOf, htrLen, hfnInpLen, htblInpLen]
    cases hrt : romTracesOf (fun _ => 0) sq7PtrEqPlan [] 1 traces with
    | nil => simp [hrt] at hromLen
    | cons trR tail =>
        cases tail with
        | cons _ _ => simp [hrt] at hromLen
        | nil =>
            refine List.Forall₂.cons ?_ List.Forall₂.nil
            have htrH : trR.height ≤ 1 := hromH trR (hrt ▸ List.mem_cons_self)
            have hle := klaneRomEntries_length_le 1 (MultiStarkBridge.romLayoutLanes .vectorized 1) trR
            have hlanes : max (MultiStarkBridge.romLayoutLanes .vectorized 1) 1 ≤ 16 := by decide
            have hmod : 17 < Library.U32.Goldilocks.modulus := by decide
            unfold extractRomEntries
            have : max (MultiStarkBridge.romLayoutLanes .vectorized 1) 1 * trR.height ≤ 16 := by nlinarith
            omega
  -- Choose Goldilocks challenge `β` avoiding all lookup denominators, with `γ = 0`
  have hcard : systemLookupBudget circuits traces ≤ Fintype.card WitnessGF := by
    have hmod : 2 ^ 63 ≤ Fintype.card WitnessGF := by
      simp [WitnessGF, Library.U32.Goldilocks.F, ZMod.card, Library.U32.Goldilocks.modulus]
    omega
  obtain ⟨β, hne⟩ := exists_beta_avoiding_lookups (RingHom.id WitnessGF) 0 circuits traces
    hsat.airOk.length_eq.symm hcard
  obtain ⟨acc, accInitial, accFinal, hst2, hclose⟩ := hstage2 β 0 hne
  have hbndEq : romBoundaryLedger (F := WitnessGF) [1] 1 true =
      memsegPreambleLedger [1] (fun _ => [(0, 1)]) := rfl
  have hbal0 : Finsupp.mapDomain trimZeros
      ((List.zipWith circuitLedger circuits traces).sum +
        Finsupp.single (encode (fun _ => 0) root') 1 +
        memsegPreambleLedger [1] (fun _ => [(0, 1)])) = 0 := by
    simpa [hbndEq] using hsat.logupBalanced
  have hden : ∀ k ∈ (Finsupp.mapDomain trimZeros
      ((List.zipWith circuitLedger circuits traces).sum +
        Finsupp.single (encode (fun _ => 0) root') 1 +
        memsegPreambleLedger [1] (fun _ => [(0, 1)]))).support,
      fingerprint β 0 (k.map (RingHom.id WitnessGF)) ≠ 0 := by
    rw [hbal0]; simp
  have hsep : ∀ k ∈ (Finsupp.mapDomain trimZeros
      ((List.zipWith circuitLedger circuits traces).sum +
        Finsupp.single (encode (fun _ => 0) root') 1 +
        memsegPreambleLedger [1] (fun _ => [(0, 1)]))).support,
      ∀ k' ∈ (Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger circuits traces).sum +
          Finsupp.single (encode (fun _ => 0) root') 1 +
          memsegPreambleLedger [1] (fun _ => [(0, 1)]))).support,
      k' ≠ k → rlcEval (0 : WitnessGF) (k'.map (RingHom.id WitnessGF)) ≠
        rlcEval (0 : WitnessGF) (k.map (RingHom.id WitnessGF)) := by
    rw [hbal0]; simp
  have hnonroot :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger circuits traces).sum +
          Finsupp.single (encode (fun _ => 0) root') 1 +
          memsegPreambleLedger [1] (fun _ => [(0, 1)]))
      let Q := logupClearedPoly L.support (fun k => rlcEval (0 : WitnessGF) (k.map (RingHom.id WitnessGF)))
        (fun k => (RingHom.id WitnessGF) (L k))
      Q ≠ 0 → Q.eval β ≠ 0 := by
    intro L Q hQ
    have hL : L = 0 := hbal0
    have hQ0 : Q = 0 := by simp [Q, hL, logupClearedPoly]
    exact absurd hQ0 hQ
  have hmemW : ∀ c ∈ allChips sq7PtrEqPlan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63 := by
    intro c hc m hm
    have h1 : ∀ c ∈ allChips sq7PtrEqPlan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63 := by
      decide
    exact h1 c hc m hm
  have henums : sq6PtrEqGenericArtifact.system.enums = sq6PtrEqSpecialized.program.enums := rfl
  have hargsM : DecodesValues compiled.specialized.program.enums wires (entryValues ([] : List (SourceValue WitnessGF))) := by
    simpa only [compiled, henums, entryValues, List.map_nil] using hargs
  have hdecM : output.decode compiled.specialized.program.enums = some (.ptr .field 0) := by
    simpa only [compiled, henums] using hdec
  exact ⟨traces,
    lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks
      (RingHom.id WitnessGF) β 0 prepared compiled physical sq7PtrEqPlan hcertOK hselected
      hsigned herase houtside hargsM hdecM (fun _ => 0) (fun _ _ h => (Except.ok.inj h).symm)
      sq7_ptrEq_plan_names [] [1] (List.nodup_singleton 1) 1 2 .vectorized true 100 .friAware
      (fun _ => [(0, 1)]) hdisjIvls traces hsat.airOk hsat.fixedValid sq7_ptrEq_plan_enables
      acc accInitial accFinal hst2 (by simpa [hbndEq] using hclose) hden hsep hnonroot
      hrows (by decide) hbudget hromCnt (by intro w hw; simp at hw; subst hw; decide)
      hmemW hshaped hctxEmpty⟩

/-- Minimal recursive Goldilocks chip (`"rec"`) with a `.gap` self-call slot exercising
mixed-radix gap decomposition (`limbs = [4]`) and `Depth::range4` `MapClaim` discharge. -/
def sq7RecChip : Circuit.Chip WitnessGF where
  name := "rec"
  inputs := [⟨.field, [0]⟩]
  output := ⟨.tuple [], []⟩
  numVars := 2
  constraints := [.mul (.var 1) (.sub (.var 1) (.const 1))]
  sends := [{
    channel := "rec"
    args := [⟨.field, [.sub (.var 0) (.const 1)]⟩]
    result := ⟨.tuple [], []⟩
    enable := .var 1
  }]
  memory := []

def sq7RecSystem : Circuit.System WitnessGF where
  enums := []
  tables := []
  maps := []
  chips := [sq7RecChip]

def sq7RecConfig : Depth.Config where
  limbs := [4]
  plans := [("rec", { recursive := true, slots := [.gap] })]
  ranks := [("rec", 0)]
  structural := []

def sq7RecPlan :
    Grouping.Plan (Depth.system sq7RecConfig sq7RecSystem) (fun _ => .ok 0) where
  singles := (Depth.system sq7RecConfig sq7RecSystem).chips
  groups := []
  certificate := planCertificate_all_singles (by decide)

/-- **Recursive `.gap`-Slot Anti-Vacuity Witness (`sq7_recursive_gap_depth_nonvacuous`):**
Constructs a concrete height-2 recursive Goldilocks derivation (`rec(1) → rec(0)`) with a
`.gap` slot (`limbs = [4]`), proving:
1. `Depth.Structural.certify sq7RecConfig sq7RecSystem = true`,
2. `(Depth.system sq7RecConfig sq7RecSystem).MapClaim (Depth.rangeMessage 4 (0 : WitnessGF))`,
3. `Depth.derivation_complete_structural` produces a height-2, 2-row derivation in `Depth.system`,
4. `sq7RecPlan.checkMemo_complete_of_derivation_exact` produces 2 non-negative weighted rows accepted by
   `sq7RecPlan.checkMemo`. -/
theorem sq7_recursive_gap_depth_nonvacuous :
    let root1 : Circuit.Message WitnessGF := ⟨"rec", [⟨.field, [1]⟩], ⟨.tuple [], []⟩⟩
    Depth.Structural.certify sq7RecConfig sq7RecSystem = true ∧
    (Depth.system sq7RecConfig sq7RecSystem).MapClaim (Depth.rangeMessage 4 (0 : WitnessGF)) ∧
    ∃ d : Nat, d ≤ 2 ∧
      (∃ tree' : Derivation (Depth.system sq7RecConfig sq7RecSystem) ⟨[]⟩
          (Depth.liftMsg sq7RecConfig root1 d),
        tree'.rows.length = 2 ∧ tree'.height = 2) ∧
      ∃ wrows : List (WeightedRow WitnessGF),
        wrows.length = 2 ∧
        (∀ w ∈ wrows, 0 ≤ w.multiplicity) ∧
        sq7RecPlan.checkMemo ⟨[]⟩ (Depth.liftMsg sq7RecConfig root1 d) wrows = .ok () := by
  dsimp only
  have hcert : Depth.Structural.certify sq7RecConfig sq7RecSystem = true := by decide
  have hfacts : Depth.Structural.Facts sq7RecConfig sq7RecSystem :=
    Depth.Structural.certify_facts hcert
  have hhonest : Depth.ExactHonest sq7RecConfig sq7RecSystem := by
    apply Depth.exactHonest_of_no_exact
    intro chip hchip k hk
    simp only [sq7RecSystem, List.mem_singleton] at hchip; subst hchip
    simp only [sq7RecConfig, sq7RecChip, Depth.Config.plan, List.lookup, beq_self_eq_true,
      Option.getD_some, List.mem_singleton] at hk
    subst hk
    decide
  have hwfSys : sq7RecSystem.WellFormed := by
    refine ⟨by simp [sq7RecSystem], fun c hc => ?_⟩
    simp only [sq7RecSystem, List.mem_singleton] at hc; subst hc
    decide
  have hact : sq7RecPlan.WellFormedActivation := by decide
  have hnames : (circuitNames sq7RecPlan).Nodup := by decide
  have hrange0 : (Depth.system sq7RecConfig sq7RecSystem).MapClaim (Depth.rangeMessage 4 (0 : WitnessGF)) :=
    Depth.rangeMessage_mapClaim hfacts (by simp [sq7RecConfig]) (by decide)
  -- Build concrete height-2 recursive derivation `rec(1) → rec(0)`
  let row0 : Row WitnessGF := ⟨"rec", [0, 0]⟩
  let row1 : Row WitnessGF := ⟨"rec", [1, 1]⟩
  have hfind : sq7RecSystem.findChip? "rec" = some sq7RecChip := rfl
  have hvalid0 : sq7RecChip.ValidRow ⟨[]⟩ row0 := by
    refine ⟨by decide, rfl, ?_, fun _ h => (by cases h)⟩
    intro p hp
    simp only [sq7RecChip, List.mem_singleton] at hp; subst hp
    simp [row0, Scalar.Circuit.Row.assignment, Scalar.Circuit.ArithExpr.denote]
  have hvalid1 : sq7RecChip.ValidRow ⟨[]⟩ row1 := by
    refine ⟨by decide, rfl, ?_, fun _ h => (by cases h)⟩
    intro p hp
    simp only [sq7RecChip, List.mem_singleton] at hp; subst hp
    simp [row1, Scalar.Circuit.Row.assignment, Scalar.Circuit.ArithExpr.denote]
  have hprem0 : sq7RecChip.premises row0 = [] := by
    simp [Chip.premises, sq7RecChip, row0,
      Scalar.Circuit.Row.assignment, Scalar.Circuit.ArithExpr.denote]
  have hrecv0 : sq7RecChip.receive row0 = ⟨"rec", [⟨.field, [0]⟩], ⟨.tuple [], []⟩⟩ := by
    simp [Chip.receive, sq7RecChip, row0, WireValue.map, Scalar.Circuit.Row.assignment]
  have hprem1 : sq7RecChip.premises row1 = [sq7RecChip.receive row0] := by
    rw [hrecv0]
    simp [Chip.premises, sq7RecChip, row1,
      Send.message, WireValue.map, Scalar.Circuit.Row.assignment, Scalar.Circuit.ArithExpr.denote]
  have hrecv1 : sq7RecChip.receive row1 = ⟨"rec", [⟨.field, [1]⟩], ⟨.tuple [], []⟩⟩ := by
    simp [Chip.receive, sq7RecChip, row1, WireValue.map, Scalar.Circuit.Row.assignment]
  let t0 : Derivation sq7RecSystem ⟨[]⟩ (sq7RecChip.receive row0) :=
    Derivation.node sq7RecChip row0 hfind hvalid0 (castDerivs hprem0.symm Derivations.nil)
  let t1 : Derivation sq7RecSystem ⟨[]⟩ (sq7RecChip.receive row1) :=
    Derivation.node sq7RecChip row1 hfind hvalid1
      (castDerivs hprem1.symm (Derivations.cons t0 .nil))
  let t1Root : Derivation sq7RecSystem ⟨[]⟩ ⟨"rec", [⟨.field, [1]⟩], ⟨.tuple [], []⟩⟩ :=
    castDeriv hrecv1 t1
  have ht1H : t1Root.height = 2 := by
    have h0H : t0.height = 1 := by
      simp [t0, Derivation.height, castDerivs_height, Derivations.height]
    have h1H : t1.height = 2 := by
      simp [t1, Derivation.height, castDerivs_height, Derivations.height, h0H]
    rw [castDeriv_height, h1H]
  have ht1R : t1Root.rows.length = 2 := by
    have h0R : t0.rows.length = 1 := by
      simp [t0, Derivation.rows, castDerivs_rows, Derivations.rows]
    have h1R : t1.rows.length = 2 := by
      simp [t1, Derivation.rows, castDerivs_rows, Derivations.rows, h0R]
    rw [castDeriv_rows, h1R]
  have hheightLe : t1Root.height ≤ 2 ^ sq7RecConfig.bits := by
    rw [ht1H]; decide
  have hrootWf : (⟨"rec", [⟨.field, [1]⟩], ⟨.tuple [], []⟩⟩ : Circuit.Message WitnessGF).WellFormed
      sq7RecSystem.enums := by
    refine ⟨?_, ?_⟩
    · intro arg harg
      simp only [List.mem_singleton] at harg; subst harg
      exact ⟨.field 1, by simp [WireValue.decode, Declarations.layout_field, Except.toOption,
        Layout.decode, Value.hasType, Value.type, Value.wellFormed]⟩
    · exact ⟨.tuple [], by simp [WireValue.decode, Declarations.layout, Declarations.expand,
        Ty.checkNames, Ty.layoutWith, Except.toOption, Layout.decode, Layout.decodeList,
        Value.hasType, Value.type, Value.wellFormed, bind, Except.bind, pure, Except.pure,
        Option.bind]⟩
  have hrootPub : (⟨"rec", [⟨.field, [1]⟩], ⟨.tuple [], []⟩⟩ : Circuit.Message WitnessGF).PublicArguments
      sq7RecSystem.enums := by
    intro arg harg
    simp only [List.mem_singleton] at harg; subst harg
    simp [Ty.pointerFree, Declarations.layout_field, Layout.pointerFree]
  have hromV : ({ entries := [] } : WireROM WitnessGF).Valid := by
    intro a ha; cases ha
  obtain ⟨d, hdLe, tree', ht'R, ht'H⟩ :=
    Depth.derivation_complete_structural hfacts hhonest t1Root hheightLe
  have hctx : (Depth.system sq7RecConfig sq7RecSystem).checkContext ⟨[]⟩
      (Depth.liftMsg sq7RecConfig ⟨"rec", [⟨.field, [1]⟩], ⟨.tuple [], []⟩⟩ d) = .ok () :=
    System.checkContext_iff.mpr
      ⟨Depth.liftMsg_wellFormed sq7RecConfig sq7RecSystem.enums d hrootWf,
       Depth.liftMsg_publicArguments sq7RecConfig sq7RecSystem.enums d hrootPub,
       hromV,
       Depth.system_wellFormed hwfSys hfacts⟩
  obtain ⟨wrows, hwLen, hnn, hchk⟩ :=
    sq7RecPlan.checkMemo_complete_of_derivation_exact hact hnames hctx tree'
  exact ⟨hcert, hrange0, d, ht1H ▸ hdLe, ⟨tree', ht'R.trans ht1R, ht'H.trans ht1H⟩,
    wrows, hwLen.trans (ht'R.trans ht1R), hnn, hchk⟩

end NonVacuityWitnesses

end Aiur.MultiStarkBridgeForward

/-! ## 5. Axiom Pins -/

section MultiStarkBridgeForwardAxioms

/-- info: 'Aiur.MultiStarkBridgeForward.circuitStage2_of_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridgeForward.circuitStage2_of_trace

/-- info: 'Aiur.MultiStarkBridgeForward.batch_stage2_of_loweredSystemSatisfied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridgeForward.batch_stage2_of_loweredSystemSatisfied

/-- info: 'Aiur.MultiStarkBridgeForward.batch_stage2_of_loweredSystemSatisfiedWithPolicy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridgeForward.batch_stage2_of_loweredSystemSatisfiedWithPolicy

/-- info: 'Aiur.MultiStarkBridgeForward.lowerFullSystem_forward_of_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridgeForward.lowerFullSystem_forward_of_checkMemo

/-- info: 'Aiur.MultiStarkBridgeForward.lowerFullSystemWithPolicy_forward_of_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridgeForward.lowerFullSystemWithPolicy_forward_of_checkMemo

/-- info: 'Aiur.MultiStarkBridgeForward.lowerFullSystemWithPolicy_stage2_forward_of_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridgeForward.lowerFullSystemWithPolicy_stage2_forward_of_checkMemo

/-- info: 'Aiur.MultiStarkBridgeForward.generic_exactEvalFn_to_multiStark_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridgeForward.generic_exactEvalFn_to_multiStark_forward

/-- info: 'Aiur.MultiStarkBridgeForward.modules_exactEvalFn_to_multiStark_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridgeForward.modules_exactEvalFn_to_multiStark_forward

/-- info: 'Aiur.MultiStarkBridgeForward.sq7_ptrEq_depth_grouped_multistark_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridgeForward.sq7_ptrEq_depth_grouped_multistark_nonvacuous

/-- info: 'Aiur.MultiStarkBridgeForward.sq7_ptrEq_forward_backward_roundtrip_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridgeForward.sq7_ptrEq_forward_backward_roundtrip_nonvacuous

/-- info: 'Aiur.MultiStarkBridgeForward.sq7_recursive_gap_depth_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.MultiStarkBridgeForward.sq7_recursive_gap_depth_nonvacuous

end MultiStarkBridgeForwardAxioms

