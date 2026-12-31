import Aiur.MultiStarkBridge
import Aiur.MultiStarkBridgePolicy
import Aiur.MultiStarkBridgeExt.Vectorized
import Aiur.MultiStarkBridgeExt.Segmented

set_option autoImplicit false

/-!
# Protocol v7, ZK/Policy-Aware, and Horizontally Vectorized Multi-STARK Bridge (`Aiur.MultiStarkBridgeV7`)

Bridges three previously separate Multi-STARK lowering axes into one unified soundness layer:

1. **Per-chip & batch horizontal chip vectorization with policy/ZK/v7 retuning:**
   - `lowerVectorizedChips` and `compileVectorizedChipsWithPolicy` lower and retune arbitrary lists
     of `(Chip F × Nat)` pairs via `Vectorize.lowerVectorizedChip` + `compileRetuneWithPolicy`.
   - `lowerVectorizedChip_retuneWithPolicy_rowSatisfied_lanes` proves every lane `j < K` satisfies
     the single-chip AIR `Aiur.Tiling.Bridge.lower callableId c`.
   - `lowerVectorizedChip_retuneWithPolicy_rowLedger_eq_sum` and
     `lowerVectorizedChip_retuneWithPolicy_circuitLedger_eq_sum` prove exact LogUp ledger
     decomposition across all `K` horizontal lanes under arbitrary `(logBlowup, extDegree, isZk,
     numQueries, policy)` (including Protocol v7 `extDegree = 5, isZk = true`).
   - `lowerVectorizedChip_retuneWithPolicy_stage2_logup_eq` proves Stage-2 grouped rational LogUp
     accumulator soundness for a single horizontally vectorized chip directly against its `K`-lane
     unpacked row ledgers.

2. **Full-system policy/ZK/v7 horizontal vectorization (`lowerVectorizedFullSystemWithPolicy` &
   `lowerVectorizedFullSystemV7`) + segmented `MEMSEG` ROM validity:**
   - `LoweredVectorizedSystemSatisfiedWithPolicy` + `loweredVectorizedSystemSatisfiedWithPolicy_iff`
     + `lowerVectorizedFullSystemWithPolicy_satisfied_implies_checkMemo`.
   - `lowerVectorizedFullSystem_extractWidthROM_valid_segmented_zmod` and
     `lowerVectorizedFullSystemWithPolicy_extractWidthROM_valid_segmented_zmod` prove segmented
     `MEMSEG` `WidthROM.Valid` for horizontally vectorized systems (previously available only for
     unvectorized `lowerFullSystem`).

3. **End-to-end Goldilocks Stage-2 → `EvalFnBounded` capstones (unsegmented & segmented `MEMSEG`)**
   for:
   - `lowerFullSystemV7` (unvectorized Protocol v7: `goldilocksV7ExtDegree = 5`, `isZk = true`,
     `policy = .friAware`),
   - `lowerVectorizedFullSystemWithPolicy` (arbitrary `extDegree`, `isZk`, `numQueries`, `policy`),
   - `lowerVectorizedFullSystemV7` (horizontally vectorized Protocol v7).
-/

namespace Aiur.MultiStarkBridgeV7

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping Aiur.Optimized.Vectorize
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.MultiStarkBridgeForward
  (lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_bounded_goldilocks
   lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks)
open Aiur.Tiling (Ledger SmallCast smallCast_zmod trimZeros trimZeros_inj_of_length trimZeros_head)
open Aiur.Tiling.Bridge (Boolean checkChipEnables boolean_of_checkChipEnables encode encodeRom Shaped)
open Aiur.Tiling.Grouped (allChips circuitNames group_row group_inspect group_virtual
  instLedger lowerGroup memberInst project trimZeros_eq_iff)

section VectorizedPolicy

variable {F : Type} [Field F] [DecidableEq F]

/-- Lower a list of `(chip, lanes)` pairs into unretuned Multi-STARK `CircuitInput`s using
`Vectorize.lowerVectorizedChip`. -/
def lowerVectorizedChips (callableId : String → Nat) (chips : List (Chip F × Nat)) :
    List (CircuitInput F) :=
  chips.map fun (c, k) => lowerVectorizedChip callableId (Activation.compile c) c.numVars k

/-- Compile and policy-retune a list of `(chip, lanes)` pairs under arbitrary
`(logBlowup, extDegree, isZk, numQueries, policy)`. -/
def compileVectorizedChipsWithPolicy (callableId : String → Nat) (chips : List (Chip F × Nat))
    (logBlowup extDegree : Nat) (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy) :
    List (CompiledCircuit F) :=
  (lowerVectorizedChips callableId chips).map
    (compileRetuneWithPolicy logBlowup extDegree isZk numQueries policy)

/-- Policy- and ZK-aware counterpart of `Vectorize.lowerVectorizedFullSystem`: lowers
horizontally vectorized + grouped functions, fixed tables, and ROM circuits, compiling each
circuit and running `retuneWithPolicy` with arbitrary `(logBlowup, extDegree, isZk, numQueries,
policy)`. -/
def lowerVectorizedFullSystemWithPolicy {source : Circuit.System F}
    {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : VectorizedPlan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat := goldilocksV7ExtDegree)
    (romLayout : RomLayout := .vectorized)
    (isZk : Bool := false) (numQueries : Nat := goldilocksV7NumQueries)
    (policy : LookupGroupPolicy := .friAware) :
    List (CompiledCircuit F) :=
  (lowerVectorizedPlanFunctionsOrdered callableId vplan ++
    lowerFixedTables (F := F) fixedMaps logBlowup ++
    lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout).map
      (compileRetuneWithPolicy logBlowup extDegree isZk numQueries policy)

/-- Protocol v7 specialization of `lowerVectorizedFullSystemWithPolicy`: quintic extension
`goldilocksV7ExtDegree = 5`, zero-knowledge quotient degree (`isZk = true`), CDHZ25 `lb=3`
query floor `goldilocksV7NumQueries = 187`, and FRI-aware lookup grouping (`.friAware`). -/
def lowerVectorizedFullSystemV7 {source : Circuit.System F}
    {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : VectorizedPlan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat := 3) (segmented : Bool := true)
    (romLayout : RomLayout := .vectorized) (numQueries : Nat := goldilocksV7NumQueries) :
    List (CompiledCircuit F) :=
  lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths logBlowup segmented
    goldilocksV7ExtDegree romLayout true numQueries .friAware

/-- Fail-closed Protocol v7 horizontally vectorized full-system lowering: lowers via
`lowerVectorizedFullSystemV7` (`goldilocksV7ExtDegree = 5`, `isZk = true`,
`goldilocksV7NumQueries = 187`, `.friAware`) and rejects unless every lowered circuit satisfies
`CompiledCircuit.v7Admitted logBlowup true`. -/
def lowerVectorizedFullSystemV7Checked {source : Circuit.System F}
    {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : VectorizedPlan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat := 3) (segmented : Bool := true)
    (romLayout : RomLayout := .vectorized) (numQueries : Nat := goldilocksV7NumQueries) :
    Except String (List (CompiledCircuit F)) :=
  let cs := lowerVectorizedFullSystemV7 callableId vplan fixedMaps romWidths logBlowup segmented
    romLayout numQueries
  if v7SystemAdmitted cs logBlowup true then
    .ok cs
  else
    .error s!"Protocol v7 admission rejected vectorized lowered circuit(s) at logBlowup={logBlowup}"

theorem lowerVectorizedFullSystemV7Checked_ok_iff {source : Circuit.System F}
    {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : VectorizedPlan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (romLayout : RomLayout) (numQueries : Nat)
    (cs : List (CompiledCircuit F)) :
    lowerVectorizedFullSystemV7Checked callableId vplan fixedMaps romWidths logBlowup segmented
        romLayout numQueries = .ok cs ↔
      cs = lowerVectorizedFullSystemV7 callableId vplan fixedMaps romWidths logBlowup segmented
        romLayout numQueries ∧
      ∀ c ∈ cs, c.v7Admitted logBlowup true = true := by
  unfold lowerVectorizedFullSystemV7Checked v7SystemAdmitted
  dsimp only
  split_ifs with h
  · rw [List.all_eq_true] at h
    constructor
    · intro hok; cases hok; exact ⟨rfl, h⟩
    · rintro ⟨rfl, _⟩; rfl
  · constructor
    · intro hok; cases hok
    · rintro ⟨rfl, hall⟩
      exact absurd (List.all_eq_true.mpr hall) h

/-- Every circuit emitted by `lowerVectorizedFullSystemV7` satisfies `v7Admitted logBlowup true`
whenever every pre-retune compiled circuit input satisfies `v7Admitted logBlowup true`. -/
theorem lowerVectorizedFullSystemV7_v7Admitted_of_inputs {source : Circuit.System F}
    {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : VectorizedPlan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (romLayout : RomLayout) (numQueries : Nat)
    (hinps : ∀ inp ∈ (lowerVectorizedPlanFunctionsOrdered callableId vplan ++
        lowerFixedTables (F := F) fixedMaps logBlowup ++
        lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout),
      (compileCircuit inp goldilocksV7ExtDegree).v7Admitted logBlowup true = true) :
    v7SystemAdmitted
      (lowerVectorizedFullSystemV7 callableId vplan fixedMaps romWidths logBlowup segmented
        romLayout numQueries)
      logBlowup true = true := by
  unfold v7SystemAdmitted lowerVectorizedFullSystemV7 lowerVectorizedFullSystemWithPolicy
  rw [List.all_eq_true]
  intro c hc
  obtain ⟨inp, hinp, rfl⟩ := List.mem_map.mp hc
  exact retuneWithPolicy_preserves_v7Admitted (compileCircuit inp goldilocksV7ExtDegree)
    logBlowup goldilocksV7ExtDegree true numQueries .friAware (hinps inp hinp)

theorem lowerVectorizedFullSystemWithPolicy_eq_map {source : Circuit.System F}
    {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : VectorizedPlan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy) :
    lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths logBlowup segmented
        extDegree romLayout isZk numQueries policy =
      (lowerVectorizedPlanFunctionsOrdered callableId vplan ++
        lowerFixedTables (F := F) fixedMaps logBlowup ++
        lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout).map
          (compileRetuneWithPolicy logBlowup extDegree isZk numQueries policy) := rfl

theorem lowerVectorizedFullSystem_eq_map {source : Circuit.System F}
    {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : VectorizedPlan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout) :
    lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup segmented
        extDegree romLayout =
      (lowerVectorizedPlanFunctionsOrdered callableId vplan ++
        lowerFixedTables (F := F) fixedMaps logBlowup ++
        lowerRomCircuitsWithLayout (F := F) romWidths segmented romLayout).map
          (compileRetune logBlowup extDegree) := rfl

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

/-! ### 1. Per-Chip Horizontal Vectorization AIR, LogUp, and Stage-2 Soundness (`isZk` / `policy` / v7) -/

private theorem circuitAirSatisfied_retuneWithPolicy_iff' (logBlowup extDegree : Nat)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (inp : CircuitInput F) (tr : CircuitTrace F) :
    CircuitAirSatisfied (compileRetuneWithPolicy logBlowup extDegree isZk numQueries policy inp) tr ↔
      CircuitAirSatisfied (compileRetune logBlowup extDegree inp) tr := by
  unfold CircuitAirSatisfied
  exact forall_congr' fun r => forall_congr' fun _ =>
    (circuitRowSatisfied_retuneWithPolicy_compile_iff inp logBlowup extDegree isZk numQueries
      policy tr r).trans (circuitRowSatisfied_retune_compile_iff inp logBlowup extDegree tr r).symm

/-- Every lane `j < K` of a row satisfying a policy/ZK-retuned `lowerVectorizedChip` satisfies
`Aiur.Tiling.Bridge.lower callableId c` at `vecLaneAssign c K (tr.mainRow r) j`. -/
theorem lowerVectorizedChip_retuneWithPolicy_rowSatisfied_lanes (callableId : String → Nat)
    (c : Chip F) (hformed : (Activation.compile c).wellFormed = true)
    {K : Nat} (hK : 2 ≤ K) (logBlowup extDegree : Nat)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (tr : CircuitTrace F) (r : Nat)
    (hsat : CircuitRowSatisfied
      (compileRetuneWithPolicy logBlowup extDegree isZk numQueries policy
        (lowerVectorizedChip callableId (Activation.compile c) c.numVars K)) tr r) :
    ∀ j < K, (Aiur.Tiling.Bridge.lower callableId c).Holds (vecLaneAssign c K (tr.mainRow r) j) := by
  have hcons := (circuitRowSatisfied_retuneWithPolicy_compile_iff
    (lowerVectorizedChip callableId (Activation.compile c) c.numVars K)
    logBlowup extDegree isZk numQueries policy tr r).mp hsat
  have hlegacy := (circuitRowSatisfied_retune_compile_iff
    (lowerVectorizedChip callableId (Activation.compile c) c.numVars K)
    logBlowup extDegree tr r).mpr hcons
  exact lowerVectorizedChip_rowSatisfied_lanes callableId c hformed hK logBlowup extDegree tr r hlegacy

/-- The row LogUp ledger of a policy/ZK-retuned `lowerVectorizedChip` equals the exact sum
over all `K` lanes `j < K` of `(Aiur.Tiling.Bridge.lower callableId c).rowLedger`. -/
theorem lowerVectorizedChip_retuneWithPolicy_rowLedger_eq_sum (callableId : String → Nat)
    (c : Chip F) (hformed : (Activation.compile c).wellFormed = true)
    {K : Nat} (hK : 2 ≤ K) (logBlowup extDegree : Nat)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (tr : CircuitTrace F) (r : Nat) :
    circuitRowLedger
        (compileRetuneWithPolicy logBlowup extDegree isZk numQueries policy
          (lowerVectorizedChip callableId (Activation.compile c) c.numVars K)) tr r =
      ((List.range K).map fun j =>
        (Aiur.Tiling.Bridge.lower callableId c).rowLedger (vecLaneAssign c K (tr.mainRow r) j)).sum := by
  rw [circuitRowLedger_retuneWithPolicy_compile_eq, ← circuitRowLedger_retune_compile_eq _ logBlowup extDegree]
  exact lowerVectorizedChip_rowLedger_eq_sum callableId c hformed hK logBlowup extDegree tr r

/-- The full circuit LogUp ledger of a policy/ZK-retuned `lowerVectorizedChip` equals the exact
sum over all trace rows `r < tr.height` and all `K` horizontal lanes `j < K`. -/
theorem lowerVectorizedChip_retuneWithPolicy_circuitLedger_eq_sum (callableId : String → Nat)
    (c : Chip F) (hformed : (Activation.compile c).wellFormed = true)
    {K : Nat} (hK : 2 ≤ K) (logBlowup extDegree : Nat)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (tr : CircuitTrace F) :
    circuitLedger
        (compileRetuneWithPolicy logBlowup extDegree isZk numQueries policy
          (lowerVectorizedChip callableId (Activation.compile c) c.numVars K)) tr =
      ((List.range tr.height).map fun r =>
        ((List.range K).map fun j =>
          (Aiur.Tiling.Bridge.lower callableId c).rowLedger (vecLaneAssign c K (tr.mainRow r) j)).sum).sum := by
  unfold circuitLedger
  congr 1
  apply List.map_congr_left
  intro r _
  exact lowerVectorizedChip_retuneWithPolicy_rowLedger_eq_sum callableId c hformed hK logBlowup
    extDegree isZk numQueries policy tr r

/-- **Per-Chip Stage-2 LogUp Soundness for Horizontally Vectorized Chips (Policy/ZK/v7):**
If a policy/ZK-retuned `K`-lane horizontally vectorized chip satisfies `CircuitStage2Satisfied`
over extension field `K` (e.g. `ExtVal5` for v7 `extDegree = 5`), its Stage-2 accumulator delta
`accFinal - accInitial` equals the exact rational LogUp sum over all `tr.height` rows and all
`K` unpacked single-chip lanes. -/
theorem lowerVectorizedChip_retuneWithPolicy_stage2_logup_eq
    {E : Type} [Field E] (embed : F →+* E) (β γ : E)
    (callableId : String → Nat) (c : Chip F) (hformed : (Activation.compile c).wellFormed = true)
    {K : Nat} (hK : 2 ≤ K) (logBlowup extDegree : Nat)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (tr : CircuitTrace F) (acc : Nat → Nat → E) (accInitial accFinal : E)
    (hsat : CircuitStage2Satisfied embed β γ
      (compileRetuneWithPolicy logBlowup extDegree isZk numQueries policy
        (lowerVectorizedChip callableId (Activation.compile c) c.numVars K))
      tr acc accInitial accFinal) :
    accFinal - accInitial =
      ledgerLogUpSum embed β γ
        ((List.range tr.height).map fun r =>
          ((List.range K).map fun j =>
            (Aiur.Tiling.Bridge.lower callableId c).rowLedger
              (vecLaneAssign c K (tr.mainRow r) j)).sum).sum := by
  rw [circuitStage2_delta_eq_ledger embed β γ _ tr acc accInitial accFinal hsat]
  rw [lowerVectorizedChip_retuneWithPolicy_circuitLedger_eq_sum callableId c hformed hK logBlowup
    extDegree isZk numQueries policy tr]

/-- Batch AIR satisfaction of `compileVectorizedChipsWithPolicy` is invariant across
`isZk`, `numQueries`, and `LookupGroupPolicy`. -/
theorem lowerVectorizedChips_retuneWithPolicy_airOk_iff (callableId : String → Nat)
    (chips : List (Chip F × Nat)) (logBlowup extDegree : Nat)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (traces : List (CircuitTrace F)) :
    List.Forall₂ CircuitAirSatisfied
        (compileVectorizedChipsWithPolicy callableId chips logBlowup extDegree isZk numQueries policy)
        traces ↔
      List.Forall₂ CircuitAirSatisfied
        ((lowerVectorizedChips callableId chips).map (compileRetune logBlowup extDegree))
        traces := by
  unfold compileVectorizedChipsWithPolicy
  exact forall₂_map_iff_of_iff
    (fun inp tr => circuitAirSatisfied_retuneWithPolicy_iff' logBlowup extDegree isZk numQueries policy inp tr)
    _ traces

/-- Batch LogUp ledgers of `compileVectorizedChipsWithPolicy` are invariant across
`isZk`, `numQueries`, and `LookupGroupPolicy`. -/
theorem lowerVectorizedChips_retuneWithPolicy_zipWith_circuitLedger_eq (callableId : String → Nat)
    (chips : List (Chip F × Nat)) (logBlowup extDegree : Nat)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (traces : List (CircuitTrace F)) :
    List.zipWith circuitLedger
        (compileVectorizedChipsWithPolicy callableId chips logBlowup extDegree isZk numQueries policy)
        traces =
      List.zipWith circuitLedger
        ((lowerVectorizedChips callableId chips).map (compileRetune logBlowup extDegree))
        traces := by
  unfold compileVectorizedChipsWithPolicy
  exact zipWith_map_eq_of_eq
    (fun inp tr => circuitLedger_retuneWithPolicy_compile_eq inp logBlowup extDegree isZk numQueries policy tr)
    _ traces

/-! ### 2. Full-System Policy/ZK/v7 Vectorized Satisfaction & Memo Bridge -/

theorem lowerVectorizedFullSystemWithPolicy_airOk_iff {source : Circuit.System F}
    {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : VectorizedPlan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (traces : List (CircuitTrace F)) :
    List.Forall₂ CircuitAirSatisfied
        (lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths logBlowup
          segmented extDegree romLayout isZk numQueries policy)
        traces ↔
      List.Forall₂ CircuitAirSatisfied
        (lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup segmented
          extDegree romLayout)
        traces := by
  rw [lowerVectorizedFullSystemWithPolicy_eq_map, lowerVectorizedFullSystem_eq_map]
  exact forall₂_map_iff_of_iff
    (fun inp tr => circuitAirSatisfied_retuneWithPolicy_iff' logBlowup extDegree isZk numQueries policy inp tr)
    _ traces

theorem lowerVectorizedFullSystemWithPolicy_zipWith_circuitLedger_eq {source : Circuit.System F}
    {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : VectorizedPlan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (traces : List (CircuitTrace F)) :
    List.zipWith circuitLedger
        (lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths logBlowup
          segmented extDegree romLayout isZk numQueries policy)
        traces =
      List.zipWith circuitLedger
        (lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup segmented
          extDegree romLayout)
        traces := by
  rw [lowerVectorizedFullSystemWithPolicy_eq_map, lowerVectorizedFullSystem_eq_map]
  exact zipWith_map_eq_of_eq
    (fun inp tr => circuitLedger_retuneWithPolicy_compile_eq inp logBlowup extDegree isZk numQueries policy tr)
    _ traces

theorem lowerVectorizedFullSystemWithPolicy_systemLookupBudget_eq {source : Circuit.System F}
    {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : VectorizedPlan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (traces : List (CircuitTrace F)) :
    systemLookupBudget
        (lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths logBlowup
          segmented extDegree romLayout isZk numQueries policy)
        traces =
      systemLookupBudget
        (lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup segmented
          extDegree romLayout)
        traces := by
  unfold systemLookupBudget
  rw [lowerVectorizedFullSystemWithPolicy_eq_map, lowerVectorizedFullSystem_eq_map]
  congr 1
  congr 1
  exact zipWith_map_eq_of_eq
    (fun inp tr => by
      have hperm := (retuneWithPolicy_vs_retune_metadata (compileCircuit inp extDegree)
        (2 ^ logBlowup) extDegree isZk numQueries policy).2.2.2.2.2
      exact congrArg (tr.height * ·) hperm.length_eq)
    _ traces

/-- Policy- and ZK-aware AIR + LogUp trace satisfaction predicate for a complete horizontally
vectorized Multi-STARK system emitted by `lowerVectorizedFullSystemWithPolicy`. -/
structure LoweredVectorizedSystemSatisfiedWithPolicy {source : Circuit.System F}
    {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : VectorizedPlan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (root : Circuit.Message F) (boundaryLedger : Ledger F)
    (traces : List (CircuitTrace F)) : Prop where
  airOk : List.Forall₂ CircuitAirSatisfied
    (lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths logBlowup
      segmented extDegree romLayout isZk numQueries policy)
    traces
  fixedValid : FixedTablesValid source callableId
    (lowerFixedTables (F := F) fixedMaps logBlowup)
    (vecTblTracesOf callableId vplan fixedMaps logBlowup traces)
  enablesOk : ∀ c ∈ allChips vplan.base, checkChipEnables c = true
  boundaryOk : ∀ t, boundaryLedger t ≠ 0 → t.head? = some (memsegTag : F)
  logupBalanced :
    Finsupp.mapDomain trimZeros
      ((List.zipWith circuitLedger
          (lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths logBlowup
            segmented extDegree romLayout isZk numQueries policy)
          traces).sum +
        Finsupp.single (encode callableId root) 1 +
        boundaryLedger) = 0

/-- Exact equivalence between `LoweredVectorizedSystemSatisfiedWithPolicy` (for any `extDegree`,
`isZk`, `numQueries`, and `LookupGroupPolicy`) and `LoweredVectorizedSystemSatisfied`. -/
theorem loweredVectorizedSystemSatisfiedWithPolicy_iff {source : Circuit.System F}
    {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : VectorizedPlan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (root : Circuit.Message F) (boundaryLedger : Ledger F)
    (traces : List (CircuitTrace F)) :
    LoweredVectorizedSystemSatisfiedWithPolicy callableId vplan fixedMaps romWidths logBlowup
        segmented extDegree romLayout isZk numQueries policy root boundaryLedger traces ↔
      LoweredVectorizedSystemSatisfied callableId vplan fixedMaps romWidths logBlowup segmented
        extDegree romLayout root boundaryLedger traces := by
  constructor
  · intro h
    refine ⟨?_, h.fixedValid, h.enablesOk, h.boundaryOk, ?_⟩
    · exact (lowerVectorizedFullSystemWithPolicy_airOk_iff callableId vplan fixedMaps romWidths
        logBlowup segmented extDegree romLayout isZk numQueries policy traces).mp h.airOk
    · rw [← lowerVectorizedFullSystemWithPolicy_zipWith_circuitLedger_eq callableId vplan
        fixedMaps romWidths logBlowup segmented extDegree romLayout isZk numQueries policy traces]
      exact h.logupBalanced
  · intro h
    refine ⟨?_, h.fixedValid, h.enablesOk, h.boundaryOk, ?_⟩
    · exact (lowerVectorizedFullSystemWithPolicy_airOk_iff callableId vplan fixedMaps romWidths
        logBlowup segmented extDegree romLayout isZk numQueries policy traces).mpr h.airOk
    · rw [lowerVectorizedFullSystemWithPolicy_zipWith_circuitLedger_eq callableId vplan
        fixedMaps romWidths logBlowup segmented extDegree romLayout isZk numQueries policy traces]
      exact h.logupBalanced

/-- **Policy/ZK/v7 Vectorized Row-to-Memo Bridge:**
Any trace satisfying `LoweredVectorizedSystemSatisfiedWithPolicy` reconstructs vectorized
plan rows `vrows` with `vplan.weightedRowCount vrows ≤ totalWeightedRows callableId vplan traces`
and `vplan.checkMemo (Erasure.rawROM rom) root vrows = .ok ()`. -/
theorem lowerVectorizedFullSystemWithPolicy_satisfied_implies_checkMemo
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (vplan : VectorizedPlan source id) (hvalid : vplan.checkValid = true)
    (activated : vplan.base.WellFormedActivation) (names : (circuitNames vplan.base).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (root : Circuit.Message F) (boundaryLedger : Ledger F)
    (traces : List (CircuitTrace F))
    (hsat : LoweredVectorizedSystemSatisfiedWithPolicy callableId vplan fixedMaps romWidths
      logBlowup segmented extDegree romLayout isZk numQueries policy root boundaryLedger traces)
    {bound : Nat} (small : SmallCast F bound) (htags : 16 < bound)
    (hbudget : systemLookupBudget
      (lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths logBlowup
        segmented extDegree romLayout isZk numQueries policy)
      traces < bound)
    (hromWidths : ∀ w ∈ romWidths, w < bound)
    (hmemWidth : ∀ c ∈ allChips vplan.base, ∀ m ∈ c.memory, m.value.words.length < bound)
    (hshaped : Shaped.check source (allChips vplan.base) callableId root bound = true)
    (hctx : source.checkContext
      (Erasure.rawROM (extractWidthROM romWidths romLayout
        (vecRomTracesOf callableId vplan fixedMaps logBlowup traces))) root = .ok ()) :
    ∃ vrows : List (VecPlanRow F),
      vplan.weightedRowCount vrows ≤ totalWeightedRows callableId vplan traces ∧
      vplan.checkMemo
        (Erasure.rawROM (extractWidthROM romWidths romLayout
          (vecRomTracesOf callableId vplan fixedMaps logBlowup traces)))
        root vrows = .ok () := by
  have hlegacy := (loweredVectorizedSystemSatisfiedWithPolicy_iff callableId vplan fixedMaps
    romWidths logBlowup segmented extDegree romLayout isZk numQueries policy root boundaryLedger
    traces).mp hsat
  rw [lowerVectorizedFullSystemWithPolicy_systemLookupBudget_eq] at hbudget
  exact lowerVectorizedFullSystem_satisfied_implies_checkMemo callableId idOk vplan hvalid
    activated names fixedMaps romWidths logBlowup segmented extDegree romLayout root boundaryLedger
    traces hlegacy small htags hbudget hromWidths hmemWidth hshaped hctx

/-! ### 3. Segmented (`MEMSEG`) `WidthROM.Valid` for Horizontally Vectorized Systems -/

private theorem extract_vecFnRows {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : VectorizedPlan source id)
    (hvalid : vplan.checkValid = true) (activated : vplan.base.WellFormedActivation)
    (names : (circuitNames vplan.base).Nodup) (logBlowup extDegree : Nat) :
    ∀ (inps : List (CircuitInput F)) (trs : List (CircuitTrace F)),
      (∀ inp ∈ inps, inp ∈ lowerVectorizedPlanFunctionsOrdered callableId vplan) →
      List.Forall₂ CircuitAirSatisfied (inps.map (compileRetune logBlowup extDegree)) trs →
      ∃ fnRows : List (FnRow F vplan.base),
        (∀ r ∈ fnRows, r.Holds callableId) ∧
        (fnRows.map (FnRow.ledger callableId)).sum =
          (List.zipWith circuitLedger (inps.map (compileRetune logBlowup extDegree)) trs).sum
  | [], [], _, _ => ⟨[], (fun _ h => by cases h), rfl⟩
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | inp :: inps, tr :: trs, hinps, hsat => by
      obtain ⟨hsatH, hsatT⟩ := List.forall₂_cons.mp hsat
      obtain ⟨rest, hholdsR, hledR⟩ :=
        extract_vecFnRows callableId vplan hvalid activated names logBlowup extDegree inps trs
          (fun x hx => hinps x (List.mem_cons_of_mem _ hx)) hsatT
      rcases mem_lowerVectorizedPlanFunctionsOrdered callableId vplan hvalid names
          (hinps inp List.mem_cons_self) with
        ⟨c, hc, _, rfl⟩ | ⟨p, hp, _, rfl⟩ | ⟨e, _, hc, hge2, _, rfl⟩
      · let here : List (FnRow F vplan.base) :=
          (List.range tr.height).map fun r => FnRow.single c hc (tr.mainRow r)
        refine ⟨here ++ rest, ?_, ?_⟩
        · intro r hr
          rcases List.mem_append.mp hr with h1 | h2
          · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp h1
            exact (lowerSingleChip_rowSatisfied_iff callableId c logBlowup extDegree tr idx).mp
              (hsatH idx (List.mem_range.mp hidx))
          · exact hholdsR r h2
        · rw [List.map_append, List.sum_append, List.map_map,
            List.map_cons, List.zipWith_cons_cons, List.sum_cons, hledR]
          refine congrArg (· + _) ?_
          unfold circuitLedger
          refine congrArg List.sum ?_
          apply List.map_congr_left
          intro idx _
          exact (lowerSingleChip_rowLedger_eq callableId c logBlowup extDegree tr idx).symm
      · let here : List (FnRow F vplan.base) :=
          (List.range tr.height).map fun r => FnRow.group p hp (tr.mainRow r)
        refine ⟨here ++ rest, ?_, ?_⟩
        · intro r hr
          rcases List.mem_append.mp hr with h1 | h2
          · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp h1
            exact (lowerGroupLayout_rowSatisfied_iff p.checked.layout logBlowup extDegree tr idx).mp
              (hsatH idx (List.mem_range.mp hidx))
          · exact hholdsR r h2
        · rw [List.map_append, List.sum_append, List.map_map,
            List.map_cons, List.zipWith_cons_cons, List.sum_cons, hledR]
          refine congrArg (· + _) ?_
          unfold circuitLedger
          refine congrArg List.sum ?_
          apply List.map_congr_left
          intro idx _
          exact (lowerGroupLayout_rowLedger_eq p.checked.layout logBlowup extDegree tr idx).symm
      · have hformedA : (Activation.compile e.orig).wellFormed = true := (activated e.orig hc).2
        let here : List (FnRow F vplan.base) :=
          (List.range tr.height).flatMap fun r =>
            (List.range e.lanes).map fun j =>
              FnRow.single e.orig hc (vecLaneAssign e.orig e.lanes (tr.mainRow r) j)
        have hsumFlatLed : ∀ (xs : List Nat) (g : Nat → List (FnRow F vplan.base)),
            ((xs.flatMap g).map (FnRow.ledger callableId)).sum =
              (xs.map fun r => ((g r).map (FnRow.ledger callableId)).sum).sum := by
          intro xs g
          induction xs with
          | nil => simp
          | cons a as ihS => simp [List.flatMap_cons, List.map_append, List.sum_append, ihS]
        refine ⟨here ++ rest, ?_, ?_⟩
        · intro r hr
          rcases List.mem_append.mp hr with h1 | h2
          · obtain ⟨idx, hidx, hlane⟩ := List.mem_flatMap.mp h1
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hlane
            exact lowerVectorizedChip_rowSatisfied_lanes callableId e.orig hformedA hge2
              logBlowup extDegree tr idx (hsatH idx (List.mem_range.mp hidx)) j (List.mem_range.mp hj)
          · exact hholdsR r h2
        · rw [List.map_append, List.sum_append, hsumFlatLed,
            List.map_cons, List.zipWith_cons_cons, List.sum_cons, hledR]
          refine congrArg (· + _) ?_
          unfold circuitLedger
          refine congrArg List.sum ?_
          apply List.map_congr_left
          intro idx _
          rw [List.map_map]
          exact (lowerVectorizedChip_rowLedger_eq_sum callableId e.orig hformedA hge2
            logBlowup extDegree tr idx).symm

end VectorizedPolicy

section SegmentedVectorizedROM

/-- **Segmented (`MEMSEG`) `WidthROM.Valid` for Horizontally Vectorized Multi-STARK Systems:**
Under `LoweredVectorizedSystemSatisfied` in segmented mode (`segmented = true`) with disjoint
`MEMSEG` closure intervals `ivlsOf` over `ZMod p`, the extracted `WidthROM` across all widths
is valid (`WidthROM.Valid`). -/
theorem lowerVectorizedFullSystem_extractWidthROM_valid_segmented_zmod
    {p : Nat} [Fact p.Prime] (hp16 : 16 < p)
    {source : Circuit.System (ZMod p)} {id : String → Except String Nat}
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (vplan : VectorizedPlan source id) (hvalid : vplan.checkValid = true)
    (activated : vplan.base.WellFormedActivation) (names : (circuitNames vplan.base).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hnd : romWidths.Nodup)
    (hwLt : ∀ w ∈ romWidths, w < p)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (root : Circuit.Message (ZMod p))
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP p (ivlsOf w))
    (traces : List (CircuitTrace (ZMod p)))
    (hsat : LoweredVectorizedSystemSatisfied callableId vplan fixedMaps romWidths logBlowup true
      extDegree romLayout root (memsegPreambleLedger romWidths ivlsOf) traces)
    (hromCnt : List.Forall₂ (fun w tr => (extractRomEntries w romLayout tr).length + 1 < p)
      romWidths (vecRomTracesOf callableId vplan fixedMaps logBlowup traces)) :
    (extractWidthROM romWidths romLayout
      (vecRomTracesOf callableId vplan fixedMaps logBlowup traces)).Valid := by
  have small : SmallCast (ZMod p) p := smallCast_zmod p le_rfl
  obtain ⟨hFnAir, hTblAir, hRomAir, hledSplit, _⟩ := hsat.split
  set fnTrs := vecFnTracesOf callableId vplan traces
  set tblTrs := vecTblTracesOf callableId vplan fixedMaps logBlowup traces
  set romTrs := vecRomTracesOf callableId vplan fixedMaps logBlowup traces
  obtain ⟨fnRows, hfnHolds, hfnLed⟩ :=
    extract_vecFnRows callableId vplan hvalid activated names logBlowup extDegree
      (lowerVectorizedPlanFunctionsOrdered callableId vplan) fnTrs (fun _ h => h) hFnAir
  have hmemNe0 : (memsegTag : ZMod p) ≠ 0 := by
    intro h; have := small memsegTag hp16 h; simp [memsegTag] at this
  have hcallNeMem : (Aiur.Tiling.Bridge.CALL : ZMod p) ≠ (memsegTag : ZMod p) := by
    intro h
    have := small.inj (a := Aiur.Tiling.Bridge.CALL) (b := memsegTag)
      (by simp [Aiur.Tiling.Bridge.CALL]; omega) hp16 h
    simp [Aiur.Tiling.Bridge.CALL, memsegTag] at this
  have htblSupp := fixedTables_ledger_support callableId fixedMaps logBlowup extDegree tblTrs
    hTblAir hsat.fixedValid
  have hlenR : romTrs.length = romWidths.length := hromCnt.length_eq.symm
  have hsingleCount : ∀ (i : Nat) (hi : i < romWidths.length),
      let w := romWidths[i]
      let tr := romTrs[i]'(hlenR ▸ hi)
      ∀ x : ZMod p, ((extractRomEntries w romLayout tr).filter fun e => decide (e.1 = x)).length ≤ 1 := by
    intro i hi
    dsimp only
    set w := romWidths[i]
    set tr := romTrs[i]'(hlenR ▸ hi)
    have hwP : w < p := hwLt w (List.getElem_mem hi)
    have hbalW : ∀ x : ZMod p,
        ((((extractRomEntries w romLayout tr).filter fun e => decide (e.1 = x)).length : ZMod p) -
         (((extractRomEntries w romLayout tr).filter fun e => decide (e.1 = x - 1)).length : ZMod p)) +
        memsegBoundaryZ p (ivlsOf w) x = 0 := by
      intro x
      set k := trimZeros [(memsegTag : ZMod p), (w : ZMod p), x]
      have hkHead : k.head? = some (memsegTag : ZMod p) := by
        simp [k, trimZeros, hmemNe0]
      have hbal := congrArg (fun L : Ledger (ZMod p) => L k) hsat.logupBalanced
      rw [hledSplit, ← hfnLed] at hbal
      simp only [Finsupp.mapDomain_add, add_apply, FunLike.coe_zero, Pi.zero_apply] at hbal
      have hfn0 : Finsupp.mapDomain trimZeros (fnRows.map (FnRow.ledger callableId)).sum k = 0 := by
        rw [Aiur.Tiling.Grouped.mapDomain_list_sum]
        simp only [Tiling.System.ledger_list_sum, List.map_map]
        apply List.sum_eq_zero
        intro v hv
        obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hv
        exact FnRow.trim_ledger_memseg_zero small hp16 callableId idOk (hfnHolds row hrow) hkHead
      have htbl0 : Finsupp.mapDomain trimZeros
          (List.zipWith circuitLedger
            ((lowerFixedTables (F := ZMod p) fixedMaps logBlowup).map (compileRetune logBlowup extDegree))
            tblTrs).sum k = 0 := by
        by_contra hne
        obtain ⟨u, hu, eu⟩ := Aiur.Tiling.Grouped.exists_of_mapDomain hne
        obtain ⟨mc, _, rfl⟩ := List.mem_map.mp (htblSupp u hu)
        have hh := trimZeros_head (t := [(memsegTag : ZMod p), (w : ZMod p), x]) eu.symm (by simp) hmemNe0
        simp [encode] at hh
        exact hcallNeMem hh
      have hrootNe : trimZeros (encode callableId root) ≠ k := by
        intro heq
        have hh := trimZeros_head (t := [(memsegTag : ZMod p), (w : ZMod p), x]) heq.symm (by simp) hmemNe0
        simp [encode] at hh
        exact hcallNeMem hh
      have hmapSum : ∀ (ls : List (Ledger (ZMod p))),
          Finsupp.mapDomain trimZeros ls.sum = (ls.map (Finsupp.mapDomain trimZeros)).sum := by
        intro ls
        induction ls with
        | nil => simp
        | cons a as ih => simp [Finsupp.mapDomain_add, ih]
      have hromEq : Finsupp.mapDomain trimZeros
          (List.zipWith circuitLedger
            ((lowerRomCircuitsWithLayout (F := ZMod p) romWidths true romLayout).map
              (compileRetune logBlowup extDegree)) romTrs).sum k =
          (((extractRomEntries w romLayout tr).filter fun e => decide (e.1 = x)).length : ZMod p) -
          (((extractRomEntries w romLayout tr).filter fun e => decide (e.1 = x - 1)).length : ZMod p) := by
        rw [hmapSum]
        simp only [Tiling.System.ledger_list_sum, List.map_map, Function.comp_def]
        have hsumIdx :
            ((List.zipWith circuitLedger
                ((lowerRomCircuitsWithLayout (F := ZMod p) romWidths true romLayout).map
                  (compileRetune logBlowup extDegree)) romTrs).map
              (fun L => Finsupp.mapDomain trimZeros L k)).sum =
            ((List.range romWidths.length).map fun j =>
              if hj : j < romWidths.length then
                Finsupp.mapDomain trimZeros
                  (circuitLedger (compileRetune logBlowup extDegree
                    (lowerKLaneRomCircuit romWidths[j] (romLayoutLanes romLayout romWidths[j]) true))
                    (romTrs[j]'(hlenR ▸ hj))) k
              else 0).sum := by
          refine congrArg List.sum ?_
          apply List.ext_getElem
          · simp [lowerRomCircuitsWithLayout_eq, hlenR]
          · intro j hj1 hj2
            have hj : j < romWidths.length := by simpa using hj2
            simp only [List.getElem_map, List.getElem_zipWith, List.getElem_range, hj, ↓reduceDIte]
            refine congrArg (fun L => Finsupp.mapDomain trimZeros L k) ?_
            refine congrArg (fun c => circuitLedger c (romTrs[j]'(hlenR ▸ hj))) ?_
            simp [lowerRomCircuitsWithLayout_eq]
        rw [hsumIdx]
        have hsingle : ∀ j ∈ List.range romWidths.length, j ≠ i →
            (if hj : j < romWidths.length then
              Finsupp.mapDomain trimZeros
                (circuitLedger (compileRetune logBlowup extDegree
                  (lowerKLaneRomCircuit romWidths[j] (romLayoutLanes romLayout romWidths[j]) true))
                  (romTrs[j]'(hlenR ▸ hj))) k
            else 0) = 0 := by
          intro j hj hne
          have hjLt : j < romWidths.length := List.mem_range.mp hj
          simp only [hjLt, ↓reduceDIte]
          have hwNe : romWidths[j] ≠ w := fun heq =>
            hne (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
              (a₁ := ⟨j, hjLt⟩) (a₂ := ⟨i, hi⟩) heq))
          have hsatJ : CircuitAirSatisfied
              (compileRetune logBlowup extDegree
                (lowerKLaneRomCircuit romWidths[j] (romLayoutLanes romLayout romWidths[j]) true))
              (romTrs[j]'(hlenR ▸ hjLt)) := by
            have := (List.forall₂_iff_get.mp hRomAir).2 j
              (by simp [lowerRomCircuitsWithLayout_eq, hjLt]) (by simp [hlenR, hjLt])
            simpa [lowerRomCircuitsWithLayout_eq] using this
          exact klaneRom_memseg_trim_other_width small hp16 hwP (hwLt _ (List.getElem_mem hjLt))
            hwNe logBlowup extDegree (romTrs[j]'(hlenR ▸ hjLt)) hsatJ x
        have hpick : ∀ (xs : List Nat) (f : Nat → ZMod p), xs.Nodup → i ∈ xs →
            (∀ j ∈ xs, j ≠ i → f j = 0) → (xs.map f).sum = f i := by
          intro xs f hndX hiX hzeroX
          induction xs with
          | nil => cases hiX
          | cons a as ih =>
              obtain ⟨haNot, hndAs⟩ := List.nodup_cons.mp hndX
              simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hiX with rfl | hmemAs
              · have hrest0 : (as.map f).sum = 0 :=
                  List.sum_eq_zero fun v hv => by
                    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
                    exact hzeroX b (List.mem_cons_of_mem _ hb) (fun h => haNot (h ▸ hb))
                rw [hrest0, add_zero]
              · rw [hzeroX a List.mem_cons_self (fun h => haNot (h ▸ hmemAs)), zero_add]
                exact ih hndAs hmemAs (fun b hb => hzeroX b (List.mem_cons_of_mem _ hb))
        rw [hpick (List.range romWidths.length) _ List.nodup_range (List.mem_range.mpr hi) hsingle]
        simp only [hi, ↓reduceDIte]
        have hsatI : CircuitAirSatisfied
            (compileRetune logBlowup extDegree
              (lowerKLaneRomCircuit w (romLayoutLanes romLayout w) true)) tr := by
          have := (List.forall₂_iff_get.mp hRomAir).2 i
            (by simp [lowerRomCircuitsWithLayout_eq, hi]) (by simp [hlenR, hi])
          simpa [lowerRomCircuitsWithLayout_eq, w, tr] using this
        exact klaneRom_memseg_trim_apply small hp16 w (romLayoutLanes romLayout w)
          logBlowup extDegree tr hsatI x
      have hpreEq : Finsupp.mapDomain trimZeros (memsegPreambleLedger romWidths ivlsOf) k =
          memsegBoundaryZ p (ivlsOf w) x := by
        unfold memsegPreambleLedger
        rw [Aiur.Tiling.Grouped.mapDomain_list_sum]
        simp only [Tiling.System.ledger_list_sum, List.map_map]
        have hpair3 : ∀ (w' : Nat) (a : ZMod p),
            trimZeros [(memsegTag : ZMod p), (w' : ZMod p), a] = k ↔
              (w' : ZMod p) = (w : ZMod p) ∧ a = x := by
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
                Finsupp.single [(memsegTag : ZMod p), (w' : ZMod p), (iv.2 : ZMod p)] 1 +
                Finsupp.single [(memsegTag : ZMod p), (w' : ZMod p), (iv.1 : ZMod p)] (-1)).sum) k =
            if w' = w then memsegBoundaryZ p (ivlsOf w) x else 0 := by
          intro w' hw'
          rw [Aiur.Tiling.Grouped.mapDomain_list_sum]
          simp only [Tiling.System.ledger_list_sum, List.map_map, Function.comp_def,
            Finsupp.mapDomain_add, Finsupp.mapDomain_single, add_apply, Finsupp.single_apply,
            eq_comm (a := k), hpair3]
          by_cases heqW : w' = w
          · subst heqW
            simp only [↓reduceIte, true_and]
            unfold memsegBoundaryZ
            congr 1
            apply List.map_congr_left
            intro iv _
            by_cases hP : (iv.2 : ZMod p) = x <;> by_cases hQ : (iv.1 : ZMod p) = x <;>
              simp [hP, hQ, show (x = (iv.2 : ZMod p)) ↔ (iv.2 : ZMod p) = x from eq_comm,
                show (x = (iv.1 : ZMod p)) ↔ (iv.1 : ZMod p) = x from eq_comm]
          · have hcastNe : (w' : ZMod p) ≠ (w : ZMod p) := fun h =>
              heqW (small.inj (hwLt w' hw') hwP h)
            simp only [heqW, ↓reduceIte, hcastNe, false_and]
            apply List.sum_eq_zero
            intro v hv
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
            simp
        have hpickW : ∀ (ws : List Nat) (f : Nat → ZMod p), ws.Nodup → w ∈ ws →
            (∀ w' ∈ ws, w' ≠ w → f w' = 0) → (ws.map f).sum = f w := by
          intro ws f hndW hwIn hzeroW
          induction ws with
          | nil => cases hwIn
          | cons a as ih =>
              obtain ⟨haNot, hndAs⟩ := List.nodup_cons.mp hndW
              simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hwIn with rfl | hmemAs
              · have hrest0 : (as.map f).sum = 0 :=
                  List.sum_eq_zero fun v hv => by
                    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
                    exact hzeroW b (List.mem_cons_of_mem _ hb) (fun h => haNot (h ▸ hb))
                rw [hrest0, add_zero]
              · rw [hzeroW a List.mem_cons_self (fun h => haNot (h ▸ hmemAs)), zero_add]
                exact ih hndAs hmemAs (fun b hb => hzeroW b (List.mem_cons_of_mem _ hb))
        rw [hpickW romWidths _ hnd (List.getElem_mem hi) (fun w' hw' hne => by
          have := hwidthEval w' hw'; simpa [hne] using this)]
        simpa using hwidthEval w (List.getElem_mem hi)
      rw [hfn0, htbl0, hromEq, hpreEq] at hbal
      simp only [Finsupp.mapDomain_single, Finsupp.single_apply, hrootNe.symm, ↓reduceIte] at hbal
      linear_combination hbal
    have hsumLe : (∑ x : ZMod p,
        ((extractRomEntries w romLayout tr).filter fun e => decide (e.1 = x)).length) =
        (extractRomEntries w romLayout tr).length := by
      have hcard : ∀ (es : List (ZMod p × List (ZMod p))),
          (∑ x : ZMod p, (es.filter fun e => decide (e.1 = x)).length) = es.length := by
        intro es
        induction es with
        | nil => simp
        | cons e rest ih =>
            simp only [List.filter_cons, apply_ite List.length, List.length_cons]
            have hstep : (∑ x : ZMod p,
                (if decide (e.1 = x) = true then
                  (rest.filter fun e' => decide (e'.1 = x)).length + 1
                else (rest.filter fun e' => decide (e'.1 = x)).length)) =
                (∑ x : ZMod p, (rest.filter fun e' => decide (e'.1 = x)).length) +
                (∑ x : ZMod p, if e.1 = x then 1 else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hx : e.1 = x <;> simp [hx]
            rw [hstep, ih]
            simp
      exact hcard (extractRomEntries w romLayout tr)
    have hcntI : (extractRomEntries w romLayout tr).length + 1 < p :=
      (List.forall₂_iff_get.mp hromCnt).2 i hi (by simp [hlenR, hi])
    intro x
    exact (memseg_balance_implies_unique_zmod (hdisj w (List.getElem_mem hi))
      (hsumLe ▸ hcntI) hbalW x).2
  intro a ha b hb haddrEq hlenEq
  unfold extractWidthROM at ha hb
  obtain ⟨xsA, hxsA, haIn⟩ := List.mem_flatten.mp ha
  obtain ⟨xsB, hxsB, hbIn⟩ := List.mem_flatten.mp hb
  obtain ⟨iA, hiA, hxsAEq⟩ := List.mem_iff_getElem.mp hxsA
  obtain ⟨iB, hiB, hxsBEq⟩ := List.mem_iff_getElem.mp hxsB
  have hiALt : iA < romWidths.length := by simp [List.length_zipWith, hlenR] at hiA; exact hiA
  have hiBLt : iB < romWidths.length := by simp [List.length_zipWith, hlenR] at hiB; exact hiB
  rw [List.getElem_zipWith] at hxsAEq hxsBEq
  subst hxsAEq; subst hxsBEq
  have hlenA : a.2.length = romWidths[iA] := klaneRomEntries_payload_length _ _ _ haIn
  have hlenB : b.2.length = romWidths[iB] := klaneRomEntries_payload_length _ _ _ hbIn
  have hwEq : romWidths[iA] = romWidths[iB] := hlenA.symm.trans (hlenEq.trans hlenB)
  have hiEq : iA = iB := congrArg Fin.val
    ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨iA, hiALt⟩) (a₂ := ⟨iB, hiBLt⟩) hwEq)
  subst hiEq
  have hle1 := hsingleCount iA hiALt a.1
  set es := extractRomEntries romWidths[iA] romLayout (romTrs[iA]'(hlenR ▸ hiALt))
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

/-- Policy/ZK/v7 corollary of `lowerVectorizedFullSystem_extractWidthROM_valid_segmented_zmod`. -/
theorem lowerVectorizedFullSystemWithPolicy_extractWidthROM_valid_segmented_zmod
    {p : Nat} [Fact p.Prime] (hp16 : 16 < p)
    {source : Circuit.System (ZMod p)} {id : String → Except String Nat}
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (vplan : VectorizedPlan source id) (hvalid : vplan.checkValid = true)
    (activated : vplan.base.WellFormedActivation) (names : (circuitNames vplan.base).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hnd : romWidths.Nodup)
    (hwLt : ∀ w ∈ romWidths, w < p)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (root : Circuit.Message (ZMod p))
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP p (ivlsOf w))
    (traces : List (CircuitTrace (ZMod p)))
    (hsat : LoweredVectorizedSystemSatisfiedWithPolicy callableId vplan fixedMaps romWidths
      logBlowup true extDegree romLayout isZk numQueries policy root
      (memsegPreambleLedger romWidths ivlsOf) traces)
    (hromCnt : List.Forall₂ (fun w tr => (extractRomEntries w romLayout tr).length + 1 < p)
      romWidths (vecRomTracesOf callableId vplan fixedMaps logBlowup traces)) :
    (extractWidthROM romWidths romLayout
      (vecRomTracesOf callableId vplan fixedMaps logBlowup traces)).Valid :=
  lowerVectorizedFullSystem_extractWidthROM_valid_segmented_zmod hp16 callableId idOk vplan
    hvalid activated names fixedMaps romWidths hnd hwLt logBlowup extDegree romLayout root ivlsOf
    hdisj traces
    ((loweredVectorizedSystemSatisfiedWithPolicy_iff callableId vplan fixedMaps romWidths logBlowup
      true extDegree romLayout isZk numQueries policy root
      (memsegPreambleLedger romWidths ivlsOf) traces).mp hsat)
    hromCnt

end SegmentedVectorizedROM

/-! ### 4. End-to-End Goldilocks Stage-2 → `EvalFnBounded` Capstones (Policy/ZK/v7 + Vectorized) -/

section GoldilocksV7

open Aiur.Library.U32.Goldilocks (modulus)

local notation "GF" => Library.U32.Goldilocks.F

/-- **Protocol v7 Unvectorized Stage-2 → `EvalFnBounded` (Unsegmented Goldilocks):**
Specializes `lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_bounded_goldilocks` to
`MultiStarkSpec.lowerFullSystemV7` (`goldilocksV7ExtDegree = 5`, `isZk = true`, `.friAware`). -/
theorem lowerFullSystemV7_stage2_checkDepthPlan_eval_bounded_goldilocks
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
    (logBlowup : Nat) (romLayout : RomLayout) (numQueries : Nat)
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystemV7 callableId plan fixedMaps romWidths logBlowup false romLayout numQueries)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (i : Nat)
      (hi : i < (lowerFullSystemV7 callableId plan fixedMaps romWidths logBlowup false
        romLayout numQueries).length),
      CircuitStage2Satisfied embed β γ
        (lowerFullSystemV7 callableId plan fixedMaps romWidths logBlowup false
          romLayout numQueries)[i]
        (traces[i]'(airOk.length_eq.symm ▸ hi))
        (acc i) (accInitial i) (accFinal i))
    (hclose :
      ((List.range (lowerFullSystemV7 callableId plan fixedMaps romWidths logBlowup false
        romLayout numQueries).length).map fun i => accFinal i - accInitial i).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ = 0)
    (hden :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystemV7 callableId plan fixedMaps romWidths logBlowup false
              romLayout numQueries) traces).sum +
          Finsupp.single (encode callableId root) 1)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystemV7 callableId plan fixedMaps romWidths logBlowup false
              romLayout numQueries) traces).sum +
          Finsupp.single (encode callableId root) 1)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystemV7 callableId plan fixedMaps romWidths logBlowup false
              romLayout numQueries) traces).sum +
          Finsupp.single (encode callableId root) 1)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    {rowCap : Nat} (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ rowCap)
    (hrowCap : rowCap ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystemV7 callableId plan fixedMaps romWidths logBlowup false romLayout numQueries)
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
        compiled.specialized.program.enums) heap value result :=
  lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_bounded_goldilocks embed β γ prepared
    compiled physical plan certOK selected signed rooted outside arguments decoded callableId idOk
    names fixedMaps romWidths hndRom logBlowup goldilocksV7ExtDegree romLayout true numQueries
    .friAware traces airOk fixedValid enablesOk acc accInitial accFinal hstage2 hclose hden hsep
    hnonroot hrowsBound hrowCap hbudget hromCap hromWidths hmemWidth hshaped hctxEmpty

/-- **Protocol v7 Unvectorized Stage-2 → `EvalFnBounded` (Segmented Goldilocks with `MEMSEG`):**
Specializes `lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks`
to `MultiStarkSpec.lowerFullSystemV7` (`goldilocksV7ExtDegree = 5`, `isZk = true`, `.friAware`). -/
theorem lowerFullSystemV7_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks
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
    (logBlowup : Nat) (romLayout : RomLayout) (numQueries : Nat)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP modulus (ivlsOf w))
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystemV7 callableId plan fixedMaps romWidths logBlowup true romLayout numQueries)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (i : Nat)
      (hi : i < (lowerFullSystemV7 callableId plan fixedMaps romWidths logBlowup true
        romLayout numQueries).length),
      CircuitStage2Satisfied embed β γ
        (lowerFullSystemV7 callableId plan fixedMaps romWidths logBlowup true
          romLayout numQueries)[i]
        (traces[i]'(airOk.length_eq.symm ▸ hi))
        (acc i) (accInitial i) (accFinal i))
    (hclose :
      ((List.range (lowerFullSystemV7 callableId plan fixedMaps romWidths logBlowup true
        romLayout numQueries).length).map fun i => accFinal i - accInitial i).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ +
        ledgerLogUpSum embed β γ (memsegPreambleLedger romWidths ivlsOf) = 0)
    (hden :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystemV7 callableId plan fixedMaps romWidths logBlowup true
              romLayout numQueries) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystemV7 callableId plan fixedMaps romWidths logBlowup true
              romLayout numQueries) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystemV7 callableId plan fixedMaps romWidths logBlowup true
              romLayout numQueries) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    {rowCap : Nat} (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ rowCap)
    (hrowCap : rowCap ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystemV7 callableId plan fixedMaps romWidths logBlowup true romLayout numQueries)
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
        compiled.specialized.program.enums) heap value result :=
  lowerFullSystemWithPolicy_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks embed β γ
    prepared compiled physical plan certOK selected signed rooted outside arguments decoded
    callableId idOk names fixedMaps romWidths hndRom logBlowup goldilocksV7ExtDegree romLayout
    true numQueries .friAware ivlsOf hdisj traces airOk fixedValid enablesOk acc accInitial
    accFinal hstage2 hclose hden hsep hnonroot hrowsBound hrowCap hbudget hromCnt hromWidths
    hmemWidth hshaped hctxEmpty

/-- **Full Policy/ZK/v7 Horizontally Vectorized Stage-2 → `EvalFnBounded` (Unsegmented Goldilocks):**
Covers arbitrary `(logBlowup, extDegree, isZk, numQueries, policy)` and horizontally vectorized
plans under the K-lane weighted row cap `totalWeightedRows callableId vplan traces ≤ rowCap ≤ maxBatchRows`. -/
theorem lowerVectorizedFullSystemWithPolicy_stage2_checkDepthPlan_eval_bounded_goldilocks
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {program : Aiur.Modules.Program GF}
    (prepared : Aiur.Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (vplan : VectorizedPlan (Depth.system cfg physical.system) id)
    (hvvalid : vplan.checkValid = true)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures vplan.base = true)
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
    (names : (circuitNames vplan.base).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths logBlowup false
        extDegree romLayout isZk numQueries policy)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (vecTblTracesOf callableId vplan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ allChips vplan.base, checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (i : Nat)
      (hi : i < (lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths
        logBlowup false extDegree romLayout isZk numQueries policy).length),
      CircuitStage2Satisfied embed β γ
        (lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths logBlowup false
          extDegree romLayout isZk numQueries policy)[i]
        (traces[i]'(airOk.length_eq.symm ▸ hi))
        (acc i) (accInitial i) (accFinal i))
    (hclose :
      ((List.range (lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths
        logBlowup false extDegree romLayout isZk numQueries policy).length).map fun i =>
          accFinal i - accInitial i).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ = 0)
    (hden :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths logBlowup
              false extDegree romLayout isZk numQueries policy) traces).sum +
          Finsupp.single (encode callableId root) 1)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths logBlowup
              false extDegree romLayout isZk numQueries policy) traces).sum +
          Finsupp.single (encode callableId root) 1)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths logBlowup
              false extDegree romLayout isZk numQueries policy) traces).sum +
          Finsupp.single (encode callableId root) 1)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    {rowCap : Nat} (hrowsBound : totalWeightedRows callableId vplan traces ≤ rowCap)
    (hrowCap : rowCap ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths logBlowup false
        extDegree romLayout isZk numQueries policy)
      traces < modulus)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ modulus)
      romWidths (vecRomTracesOf callableId vplan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < modulus)
    (hmemWidth : ∀ c ∈ allChips vplan.base, ∀ m ∈ c.memory, m.value.words.length < modulus)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips vplan.base) callableId root modulus = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (vecRomTracesOf callableId vplan fixedMaps logBlowup traces)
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
    (lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths logBlowup false
      extDegree romLayout isZk numQueries policy)
    traces acc accInitial accFinal (encode callableId root) 0
    airOk.length_eq.symm hstage2 (by simpa [ledgerLogUpSum_zero] using hclose)
  simp only [add_zero] at hsum0
  have hbal : Finsupp.mapDomain trimZeros
      ((List.zipWith circuitLedger
          (lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths logBlowup
            false extDegree romLayout isZk numQueries policy) traces).sum +
        Finsupp.single (encode callableId root) 1 + 0) = 0 := by
    rw [add_zero]
    exact trimmed_ledger_zero_of_logup_sum embed β γ _ hden hsep hnonroot hsum0
  have hsatP : LoweredVectorizedSystemSatisfiedWithPolicy callableId vplan fixedMaps romWidths
      logBlowup false extDegree romLayout isZk numQueries policy root 0 traces :=
    ⟨airOk, fixedValid, enablesOk, fun _ h => absurd rfl h, hbal⟩
  have hsatL := (loweredVectorizedSystemSatisfiedWithPolicy_iff callableId vplan fixedMaps
    romWidths logBlowup false extDegree romLayout isZk numQueries policy root 0 traces).mp hsatP
  obtain ⟨certified, bits, activated⟩ := Physical.Prepared.checkDepthPlan_sound certOK
  obtain ⟨_, _, hRomAir, _, _⟩ := hsatL.split
  set rom := extractWidthROM romWidths romLayout
    (vecRomTracesOf callableId vplan fixedMaps logBlowup traces)
  have hromValid : rom.Valid :=
    extractWidthROM_valid_unsegmented goldilocks_smallCast_modulus romWidths hndRom romLayout
      logBlowup extDegree _ hRomAir hromCap
  have hctx : (Depth.system cfg physical.system).checkContext (Erasure.rawROM rom) root = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := System.checkContext_iff.mp hctxEmpty
    exact System.checkContext_iff.mpr ⟨hformed, hpub, Erasure.rawROM_valid hromValid, hwf⟩
  obtain ⟨vrows, hwtLe, hchecked⟩ :=
    lowerVectorizedFullSystemWithPolicy_satisfied_implies_checkMemo callableId idOk vplan hvvalid
      activated names fixedMaps romWidths logBlowup false extDegree romLayout isZk numQueries
      policy root 0 traces hsatP goldilocks_smallCast_modulus goldilocks_sixteen_lt_modulus
      hbudget hromWidths hmemWidth hshaped hctx
  have hwCap : vplan.weightedRowCount vrows ≤ rowCap := hwtLe.trans hrowsBound
  obtain ⟨value, heap, heval, hrep⟩ :=
    depth_vectorized_grouped_activated_heap_sound_bounded_goldilocks prepared compiled physical
      certified bits vplan hvvalid activated selected hromValid signed rooted outside
      (hwCap.trans hrowCap) hchecked arguments decoded
  have hdepthLe :
      ((vplan.weightedRowCount vrows * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth) ≤
      ((rowCap * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth) :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hwCap)) _
  exact ⟨hromValid, value, heap, ⟨entry, selected, heval.mono hdepthLe⟩, hrep⟩

/-- **Full Policy/ZK/v7 Horizontally Vectorized Stage-2 → `EvalFnBounded` (Segmented Goldilocks with `MEMSEG`):**
Composes Stage-2 grouped rational LogUp + policy/ZK/v7 horizontal vectorization + segmented
`MEMSEG` ROM validity (`lowerVectorizedFullSystemWithPolicy_extractWidthROM_valid_segmented_zmod`)
+ `lowerVectorizedFullSystemWithPolicy_satisfied_implies_checkMemo` +
`depth_vectorized_grouped_activated_heap_sound_bounded_goldilocks`! -/
theorem lowerVectorizedFullSystemWithPolicy_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {program : Aiur.Modules.Program GF}
    (prepared : Aiur.Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (vplan : VectorizedPlan (Depth.system cfg physical.system) id)
    (hvvalid : vplan.checkValid = true)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures vplan.base = true)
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
    (names : (circuitNames vplan.base).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (isZk : Bool) (numQueries : Nat) (policy : LookupGroupPolicy)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP modulus (ivlsOf w))
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths logBlowup true
        extDegree romLayout isZk numQueries policy)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (vecTblTracesOf callableId vplan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ allChips vplan.base, checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (i : Nat)
      (hi : i < (lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths
        logBlowup true extDegree romLayout isZk numQueries policy).length),
      CircuitStage2Satisfied embed β γ
        (lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths logBlowup true
          extDegree romLayout isZk numQueries policy)[i]
        (traces[i]'(airOk.length_eq.symm ▸ hi))
        (acc i) (accInitial i) (accFinal i))
    (hclose :
      ((List.range (lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths
        logBlowup true extDegree romLayout isZk numQueries policy).length).map fun i =>
          accFinal i - accInitial i).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ +
        ledgerLogUpSum embed β γ (memsegPreambleLedger romWidths ivlsOf) = 0)
    (hden :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths logBlowup
              true extDegree romLayout isZk numQueries policy) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths logBlowup
              true extDegree romLayout isZk numQueries policy) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths logBlowup
              true extDegree romLayout isZk numQueries policy) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    {rowCap : Nat} (hrowsBound : totalWeightedRows callableId vplan traces ≤ rowCap)
    (hrowCap : rowCap ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths logBlowup true
        extDegree romLayout isZk numQueries policy)
      traces < modulus)
    (hromCnt : List.Forall₂ (fun w tr => (extractRomEntries w romLayout tr).length + 1 < modulus)
      romWidths (vecRomTracesOf callableId vplan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < modulus)
    (hmemWidth : ∀ c ∈ allChips vplan.base, ∀ m ∈ c.memory, m.value.words.length < modulus)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips vplan.base) callableId root modulus = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (vecRomTracesOf callableId vplan fixedMaps logBlowup traces)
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
    (lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths logBlowup true
      extDegree romLayout isZk numQueries policy)
    traces acc accInitial accFinal (encode callableId root)
    (memsegPreambleLedger romWidths ivlsOf)
    airOk.length_eq.symm hstage2 hclose
  have hbal : Finsupp.mapDomain trimZeros
      ((List.zipWith circuitLedger
          (lowerVectorizedFullSystemWithPolicy callableId vplan fixedMaps romWidths logBlowup
            true extDegree romLayout isZk numQueries policy) traces).sum +
        Finsupp.single (encode callableId root) 1 +
        memsegPreambleLedger romWidths ivlsOf) = 0 :=
    trimmed_ledger_zero_of_logup_sum embed β γ _ hden hsep hnonroot hsum0
  have hsatP : LoweredVectorizedSystemSatisfiedWithPolicy callableId vplan fixedMaps romWidths
      logBlowup true extDegree romLayout isZk numQueries policy root
      (memsegPreambleLedger romWidths ivlsOf) traces :=
    ⟨airOk, fixedValid, enablesOk, memsegPreambleLedger_head romWidths ivlsOf, hbal⟩
  obtain ⟨certified, bits, activated⟩ := Physical.Prepared.checkDepthPlan_sound certOK
  set rom := extractWidthROM romWidths romLayout
    (vecRomTracesOf callableId vplan fixedMaps logBlowup traces)
  have hromValid : rom.Valid :=
    lowerVectorizedFullSystemWithPolicy_extractWidthROM_valid_segmented_zmod
      goldilocks_sixteen_lt_modulus callableId idOk vplan hvvalid activated names fixedMaps
      romWidths hndRom hromWidths logBlowup extDegree romLayout isZk numQueries policy root
      ivlsOf hdisj traces hsatP hromCnt
  have hctx : (Depth.system cfg physical.system).checkContext (Erasure.rawROM rom) root = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := System.checkContext_iff.mp hctxEmpty
    exact System.checkContext_iff.mpr ⟨hformed, hpub, Erasure.rawROM_valid hromValid, hwf⟩
  obtain ⟨vrows, hwtLe, hchecked⟩ :=
    lowerVectorizedFullSystemWithPolicy_satisfied_implies_checkMemo callableId idOk vplan hvvalid
      activated names fixedMaps romWidths logBlowup true extDegree romLayout isZk numQueries
      policy root (memsegPreambleLedger romWidths ivlsOf) traces hsatP
      goldilocks_smallCast_modulus goldilocks_sixteen_lt_modulus hbudget hromWidths hmemWidth
      hshaped hctx
  have hwCap : vplan.weightedRowCount vrows ≤ rowCap := hwtLe.trans hrowsBound
  obtain ⟨value, heap, heval, hrep⟩ :=
    depth_vectorized_grouped_activated_heap_sound_bounded_goldilocks prepared compiled physical
      certified bits vplan hvvalid activated selected hromValid signed rooted outside
      (hwCap.trans hrowCap) hchecked arguments decoded
  have hdepthLe :
      ((vplan.weightedRowCount vrows * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth) ≤
      ((rowCap * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth) :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hwCap)) _
  exact ⟨hromValid, value, heap, ⟨entry, selected, heval.mono hdepthLe⟩, hrep⟩

/-- **Protocol v7 Horizontally Vectorized Stage-2 → `EvalFnBounded` (Unsegmented Goldilocks):**
Specializes `lowerVectorizedFullSystemWithPolicy_stage2_checkDepthPlan_eval_bounded_goldilocks`
to `lowerVectorizedFullSystemV7` (`goldilocksV7ExtDegree = 5`, `isZk = true`, `.friAware`). -/
theorem lowerVectorizedFullSystemV7_stage2_checkDepthPlan_eval_bounded_goldilocks
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {program : Aiur.Modules.Program GF}
    (prepared : Aiur.Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (vplan : VectorizedPlan (Depth.system cfg physical.system) id)
    (hvvalid : vplan.checkValid = true)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures vplan.base = true)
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
    (names : (circuitNames vplan.base).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup : Nat) (romLayout : RomLayout) (numQueries : Nat)
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerVectorizedFullSystemV7 callableId vplan fixedMaps romWidths logBlowup false
        romLayout numQueries)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (vecTblTracesOf callableId vplan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ allChips vplan.base, checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (i : Nat)
      (hi : i < (lowerVectorizedFullSystemV7 callableId vplan fixedMaps romWidths logBlowup false
        romLayout numQueries).length),
      CircuitStage2Satisfied embed β γ
        (lowerVectorizedFullSystemV7 callableId vplan fixedMaps romWidths logBlowup false
          romLayout numQueries)[i]
        (traces[i]'(airOk.length_eq.symm ▸ hi))
        (acc i) (accInitial i) (accFinal i))
    (hclose :
      ((List.range (lowerVectorizedFullSystemV7 callableId vplan fixedMaps romWidths logBlowup
        false romLayout numQueries).length).map fun i => accFinal i - accInitial i).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ = 0)
    (hden :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerVectorizedFullSystemV7 callableId vplan fixedMaps romWidths logBlowup false
              romLayout numQueries) traces).sum +
          Finsupp.single (encode callableId root) 1)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerVectorizedFullSystemV7 callableId vplan fixedMaps romWidths logBlowup false
              romLayout numQueries) traces).sum +
          Finsupp.single (encode callableId root) 1)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerVectorizedFullSystemV7 callableId vplan fixedMaps romWidths logBlowup false
              romLayout numQueries) traces).sum +
          Finsupp.single (encode callableId root) 1)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    {rowCap : Nat} (hrowsBound : totalWeightedRows callableId vplan traces ≤ rowCap)
    (hrowCap : rowCap ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerVectorizedFullSystemV7 callableId vplan fixedMaps romWidths logBlowup false
        romLayout numQueries)
      traces < modulus)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ modulus)
      romWidths (vecRomTracesOf callableId vplan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < modulus)
    (hmemWidth : ∀ c ∈ allChips vplan.base, ∀ m ∈ c.memory, m.value.words.length < modulus)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips vplan.base) callableId root modulus = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (vecRomTracesOf callableId vplan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap,
      prepared.EvalFnBounded
        ((rowCap * compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        external args value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result :=
  lowerVectorizedFullSystemWithPolicy_stage2_checkDepthPlan_eval_bounded_goldilocks embed β γ
    prepared compiled physical vplan hvvalid certOK selected signed rooted outside arguments
    decoded callableId idOk names fixedMaps romWidths hndRom logBlowup goldilocksV7ExtDegree
    romLayout true numQueries .friAware traces airOk fixedValid enablesOk acc accInitial accFinal
    hstage2 hclose hden hsep hnonroot hrowsBound hrowCap hbudget hromCap hromWidths hmemWidth
    hshaped hctxEmpty

/-- **Protocol v7 Horizontally Vectorized Stage-2 → `EvalFnBounded` (Segmented Goldilocks with `MEMSEG`):**
Specializes `lowerVectorizedFullSystemWithPolicy_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks`
to `lowerVectorizedFullSystemV7` (`goldilocksV7ExtDegree = 5`, `isZk = true`, `.friAware`). -/
theorem lowerVectorizedFullSystemV7_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {program : Aiur.Modules.Program GF}
    (prepared : Aiur.Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (vplan : VectorizedPlan (Depth.system cfg physical.system) id)
    (hvvalid : vplan.checkValid = true)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures vplan.base = true)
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
    (names : (circuitNames vplan.base).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup : Nat) (romLayout : RomLayout) (numQueries : Nat)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP modulus (ivlsOf w))
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerVectorizedFullSystemV7 callableId vplan fixedMaps romWidths logBlowup true
        romLayout numQueries)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (vecTblTracesOf callableId vplan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ allChips vplan.base, checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (i : Nat)
      (hi : i < (lowerVectorizedFullSystemV7 callableId vplan fixedMaps romWidths logBlowup true
        romLayout numQueries).length),
      CircuitStage2Satisfied embed β γ
        (lowerVectorizedFullSystemV7 callableId vplan fixedMaps romWidths logBlowup true
          romLayout numQueries)[i]
        (traces[i]'(airOk.length_eq.symm ▸ hi))
        (acc i) (accInitial i) (accFinal i))
    (hclose :
      ((List.range (lowerVectorizedFullSystemV7 callableId vplan fixedMaps romWidths logBlowup
        true romLayout numQueries).length).map fun i => accFinal i - accInitial i).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ +
        ledgerLogUpSum embed β γ (memsegPreambleLedger romWidths ivlsOf) = 0)
    (hden :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerVectorizedFullSystemV7 callableId vplan fixedMaps romWidths logBlowup true
              romLayout numQueries) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerVectorizedFullSystemV7 callableId vplan fixedMaps romWidths logBlowup true
              romLayout numQueries) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerVectorizedFullSystemV7 callableId vplan fixedMaps romWidths logBlowup true
              romLayout numQueries) traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    {rowCap : Nat} (hrowsBound : totalWeightedRows callableId vplan traces ≤ rowCap)
    (hrowCap : rowCap ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerVectorizedFullSystemV7 callableId vplan fixedMaps romWidths logBlowup true
        romLayout numQueries)
      traces < modulus)
    (hromCnt : List.Forall₂ (fun w tr => (extractRomEntries w romLayout tr).length + 1 < modulus)
      romWidths (vecRomTracesOf callableId vplan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < modulus)
    (hmemWidth : ∀ c ∈ allChips vplan.base, ∀ m ∈ c.memory, m.value.words.length < modulus)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips vplan.base) callableId root modulus = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (vecRomTracesOf callableId vplan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap,
      prepared.EvalFnBounded
        ((rowCap * compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        external args value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result :=
  lowerVectorizedFullSystemWithPolicy_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks
    embed β γ prepared compiled physical vplan hvvalid certOK selected signed rooted outside
    arguments decoded callableId idOk names fixedMaps romWidths hndRom logBlowup
    goldilocksV7ExtDegree romLayout true numQueries .friAware ivlsOf hdisj traces airOk fixedValid
    enablesOk acc accInitial accFinal hstage2 hclose hden hsep hnonroot hrowsBound hrowCap
    hbudget hromCnt hromWidths hmemWidth hshaped hctxEmpty

/-- **Checked Protocol v7 Horizontally Vectorized Stage-2 → `EvalFnBounded` (Segmented Goldilocks):**
Composes fail-closed `lowerVectorizedFullSystemV7Checked` (which enforces `v7Admitted logBlowup true`
on every lowered circuit) directly with
`lowerVectorizedFullSystemV7_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks`. -/
theorem lowerVectorizedFullSystemV7Checked_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {program : Aiur.Modules.Program GF}
    (prepared : Aiur.Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (vplan : VectorizedPlan (Depth.system cfg physical.system) id)
    (hvvalid : vplan.checkValid = true)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures vplan.base = true)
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
    (names : (circuitNames vplan.base).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup : Nat) (romLayout : RomLayout) (numQueries : Nat)
    (cs : List (CompiledCircuit GF))
    (hchecked : lowerVectorizedFullSystemV7Checked callableId vplan fixedMaps romWidths logBlowup
      true romLayout numQueries = .ok cs)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP modulus (ivlsOf w))
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied cs traces)
    (fixedValid : FixedTablesValid (Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (vecTblTracesOf callableId vplan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ allChips vplan.base, checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (i : Nat) (hi : i < cs.length),
      CircuitStage2Satisfied embed β γ cs[i] (traces[i]'(airOk.length_eq.symm ▸ hi))
        (acc i) (accInitial i) (accFinal i))
    (hclose :
      ((List.range cs.length).map fun i => accFinal i - accInitial i).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ +
        ledgerLogUpSum embed β γ (memsegPreambleLedger romWidths ivlsOf) = 0)
    (hden :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger cs traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger cs traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger cs traces).sum +
          Finsupp.single (encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    {rowCap : Nat} (hrowsBound : totalWeightedRows callableId vplan traces ≤ rowCap)
    (hrowCap : rowCap ≤ maxBatchRows)
    (hbudget : systemLookupBudget cs traces < modulus)
    (hromCnt : List.Forall₂ (fun w tr => (extractRomEntries w romLayout tr).length + 1 < modulus)
      romWidths (vecRomTracesOf callableId vplan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < modulus)
    (hmemWidth : ∀ c ∈ allChips vplan.base, ∀ m ∈ c.memory, m.value.words.length < modulus)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips vplan.base) callableId root modulus = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    (∀ c ∈ cs, c.v7Admitted logBlowup true = true) ∧
    (let rom := extractWidthROM romWidths romLayout
      (vecRomTracesOf callableId vplan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap,
      prepared.EvalFnBounded
        ((rowCap * compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth)
        external args value heap ∧
      Represents ((Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result) := by
  obtain ⟨rfl, hadm⟩ :=
    (lowerVectorizedFullSystemV7Checked_ok_iff callableId vplan fixedMaps romWidths logBlowup true
      romLayout numQueries cs).mp hchecked
  exact ⟨hadm,
    lowerVectorizedFullSystemV7_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks embed β γ
      prepared compiled physical vplan hvvalid certOK selected signed rooted outside arguments
      decoded callableId idOk names fixedMaps romWidths hndRom logBlowup romLayout numQueries
      ivlsOf hdisj traces airOk fixedValid enablesOk acc accInitial accFinal hstage2 hclose hden
      hsep hnonroot hrowsBound hrowCap hbudget hromCnt hromWidths hmemWidth hshaped hctxEmpty⟩

end GoldilocksV7

/-! ## Axiom Audit Guards -/

section AxiomGuards

/-- info: 'Aiur.MultiStarkBridgeV7.lowerVectorizedChip_retuneWithPolicy_rowSatisfied_lanes' depends on axioms: [propext,
  Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerVectorizedChip_retuneWithPolicy_rowSatisfied_lanes

/-- info: 'Aiur.MultiStarkBridgeV7.lowerVectorizedChip_retuneWithPolicy_rowLedger_eq_sum' depends on axioms: [propext,
  Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerVectorizedChip_retuneWithPolicy_rowLedger_eq_sum

/-- info: 'Aiur.MultiStarkBridgeV7.lowerVectorizedChip_retuneWithPolicy_stage2_logup_eq' depends on axioms: [propext,
  Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerVectorizedChip_retuneWithPolicy_stage2_logup_eq

/-- info: 'Aiur.MultiStarkBridgeV7.loweredVectorizedSystemSatisfiedWithPolicy_iff' depends on axioms: [propext,
  Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loweredVectorizedSystemSatisfiedWithPolicy_iff

/-- info: 'Aiur.MultiStarkBridgeV7.lowerVectorizedFullSystemWithPolicy_satisfied_implies_checkMemo' depends on axioms: [propext,
  Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerVectorizedFullSystemWithPolicy_satisfied_implies_checkMemo

/-- info: 'Aiur.MultiStarkBridgeV7.lowerVectorizedFullSystemWithPolicy_extractWidthROM_valid_segmented_zmod' depends on axioms: [propext,
  Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerVectorizedFullSystemWithPolicy_extractWidthROM_valid_segmented_zmod

/-- info: 'Aiur.MultiStarkBridgeV7.lowerFullSystemV7_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks' depends on axioms: [propext,
  Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystemV7_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks

/-- info: 'Aiur.MultiStarkBridgeV7.lowerVectorizedFullSystemV7_stage2_checkDepthPlan_eval_bounded_goldilocks' depends on axioms: [propext,
  Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerVectorizedFullSystemV7_stage2_checkDepthPlan_eval_bounded_goldilocks

/-- info: 'Aiur.MultiStarkBridgeV7.lowerVectorizedFullSystemV7_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks' depends on axioms: [propext,
  Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerVectorizedFullSystemV7_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks

/-- info: 'Aiur.MultiStarkBridgeV7.lowerVectorizedFullSystemV7Checked_ok_iff' depends on axioms: [propext,
  Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerVectorizedFullSystemV7Checked_ok_iff

/-- info: 'Aiur.MultiStarkBridgeV7.lowerVectorizedFullSystemV7_v7Admitted_of_inputs' depends on axioms: [propext,
  Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerVectorizedFullSystemV7_v7Admitted_of_inputs

/-- info: 'Aiur.MultiStarkBridgeV7.lowerVectorizedFullSystemV7Checked_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks' depends on axioms: [propext,
  Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerVectorizedFullSystemV7Checked_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks

end AxiomGuards

end Aiur.MultiStarkBridgeV7
