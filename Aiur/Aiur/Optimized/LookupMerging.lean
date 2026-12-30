import Aiur.Optimized.LookupCalls
import Aiur.Optimized.LookupMemory
import Aiur.Optimized.BranchOutputs
import Aiur.Optimized.MaterializeLookupArgs

namespace Aiur.Optimized.LookupMerging

variable {F : Type} [Field F] [DecidableEq F]

def Context.CallsBounded (ctx : Context F) : Prop :=
  ∀ call ∈ ctx.logical.calls.toList, call.scope < ctx.logical.scopes.size

def Context.CellsBounded (ctx : Context F) : Prop :=
  ∀ cell ∈ ctx.logical.cells.toList, cell.scope < ctx.logical.scopes.size

instance (ctx : Context F) : Decidable ctx.CallsBounded := by unfold Context.CallsBounded; infer_instance
instance (ctx : Context F) : Decidable ctx.CellsBounded := by unfold Context.CellsBounded; infer_instance

def Context.calls (ctx : Context F) (bounded : ctx.CallsBounded) : List (CallSlot ctx) :=
  ctx.logical.calls.toList.attach.map fun call =>
    ⟨call.val.channel, call.val.result.map ctx.layout.column,
      .single (.ofScope ctx call.val.scope (bounded call.val call.property))
        (call.val.args.map (WireValue.map ctx.layout.expression))⟩

def Context.cells (ctx : Context F) (bounded : ctx.CellsBounded) : List (Payload ctx) :=
  ctx.logical.cells.toList.attach.map fun cell =>
    .single (.ofScope ctx cell.val.scope (bounded cell.val cell.property))
      (memoryWords (ctx.layout.expression cell.val.address) (cell.val.value.map ctx.layout.expression))

theorem Context.calls_emit (ctx : Context F) (bounded : ctx.CallsBounded) :
    (ctx.calls bounded).map CallSlot.emit = (emitChip ctx.logical ctx.layout).sends := by
  simp [Context.calls, CallSlot.emit, Payload.single, Guard.ofScope, Context.guard,
    emitChip, List.map_map, Function.comp_def]

theorem Context.cells_emit (ctx : Context F) (bounded : ctx.CellsBounded) :
    (ctx.cells bounded).map Payload.emitMemory = (emitChip ctx.logical ctx.layout).memory := by
  simp [Context.cells, Payload.emitMemory, Payload.single, Guard.ofScope, Context.guard,
    memoryWords, unpackMemory, WireValue.field, WireValue.map,
    emitChip, List.map_map, Function.comp_def]

def mergedChip (ctx : Context F) (calls : ctx.CallsBounded) (cells : ctx.CellsBounded) : Circuit.Chip F :=
  { emitChip ctx.logical ctx.layout with
    sends := (mergeCalls (ctx.calls calls)).map CallSlot.emit
    memory := (mergeMemory (ctx.cells cells)).map Payload.emitMemory }

theorem mergedChip_valid (ctx : Context F) (calls : ctx.CallsBounded) (cells : ctx.CellsBounded)
    (rom : WireROM F) (a : Witness → F) :
    (mergedChip ctx calls cells).ValidAssignment rom a ↔
      (emitChip ctx.logical ctx.layout).ValidAssignment rom a := by
  unfold Circuit.Chip.ValidAssignment
  apply and_congr_right
  intro valid
  change ctx.Valid a at valid
  simp only [mergedChip, List.forall_mem_map]
  change memoryValid rom a (mergeMemory (ctx.cells cells)) ↔ _
  rw [mergeMemory_valid _ valid]
  rw [← ctx.cells_emit cells]
  simp only [memoryValid, List.forall_mem_map]

theorem mergedChip_claims (ctx : Context F) (calls : ctx.CallsBounded) (cells : ctx.CellsBounded)
    {a : Witness → F} (valid : ctx.Valid a) :
    ((mergedChip ctx calls cells).requirements a).Perm ((emitChip ctx.logical ctx.layout).requirements a) := by
  unfold Circuit.Chip.requirements
  change ((List.map CallSlot.emit (mergeCalls (ctx.calls calls))).filterMap _).Perm _
  rw [emitCalls_claims, ← ctx.calls_emit calls, emitCalls_claims]
  exact mergeCalls_claims _ valid

def merge (ctx : Context F) (calls : ctx.CallsBounded) (cells : ctx.CellsBounded) :
    Propagation.Checked (emitChip ctx.logical ctx.layout) where
  chip := mergedChip ctx calls cells
  equivalent := by
    constructor
    · intro rom a valid
      exact ⟨a, (mergedChip_valid ctx calls cells rom a).mpr valid, rfl,
        mergedChip_claims ctx calls cells valid.1⟩
    · intro rom a valid
      have original := (mergedChip_valid ctx calls cells rom a).mp valid
      exact ⟨a, original, rfl, (mergedChip_claims ctx calls cells original.1).symm⟩
  name_eq := rfl
  inputTypes := rfl
  outputType := rfl

def mergedChipMin (minSize : Nat) (ctx : Context F) (calls : ctx.CallsBounded)
    (cells : ctx.CellsBounded) : Circuit.Chip F :=
  { emitChip ctx.logical ctx.layout with
    sends := (mergeCallsMin minSize (ctx.calls calls)).map CallSlot.emit
    memory := (mergeMemoryMin minSize (ctx.cells cells)).map Payload.emitMemory }

theorem mergedChipMin_valid (minSize : Nat) (ctx : Context F) (calls : ctx.CallsBounded)
    (cells : ctx.CellsBounded) (rom : WireROM F) (a : Witness → F) :
    (mergedChipMin minSize ctx calls cells).ValidAssignment rom a ↔
      (emitChip ctx.logical ctx.layout).ValidAssignment rom a := by
  unfold Circuit.Chip.ValidAssignment
  apply and_congr_right
  intro valid
  change ctx.Valid a at valid
  simp only [mergedChipMin, List.forall_mem_map]
  change memoryValid rom a (mergeMemoryMin minSize (ctx.cells cells)) ↔ _
  rw [mergeMemoryMin_valid minSize _ valid]
  rw [← ctx.cells_emit cells]
  simp only [memoryValid, List.forall_mem_map]

theorem mergedChipMin_claims (minSize : Nat) (ctx : Context F) (calls : ctx.CallsBounded)
    (cells : ctx.CellsBounded) {a : Witness → F} (valid : ctx.Valid a) :
    ((mergedChipMin minSize ctx calls cells).requirements a).Perm
      ((emitChip ctx.logical ctx.layout).requirements a) := by
  unfold Circuit.Chip.requirements
  change ((List.map CallSlot.emit (mergeCallsMin minSize (ctx.calls calls))).filterMap _).Perm _
  rw [emitCalls_claims, ← ctx.calls_emit calls, emitCalls_claims]
  exact mergeCallsMin_claims minSize _ valid

def mergeMin (minSize : Nat) (ctx : Context F) (calls : ctx.CallsBounded)
    (cells : ctx.CellsBounded) : Propagation.Checked (emitChip ctx.logical ctx.layout) where
  chip := mergedChipMin minSize ctx calls cells
  equivalent := by
    constructor
    · intro rom a valid
      exact ⟨a, (mergedChipMin_valid minSize ctx calls cells rom a).mpr valid, rfl,
        mergedChipMin_claims minSize ctx calls cells valid.1⟩
    · intro rom a valid
      have original := (mergedChipMin_valid minSize ctx calls cells rom a).mp valid
      exact ⟨a, original, rfl, (mergedChipMin_claims minSize ctx calls cells original.1).symm⟩
  name_eq := rfl
  inputTypes := rfl
  outputType := rfl

def mergedChipDeg1 (ctx : Context F) (calls : ctx.CallsBounded)
    (cells : ctx.CellsBounded) : Circuit.Chip F :=
  { emitChip ctx.logical ctx.layout with
    sends := (mergeCallsDeg1 (ctx.calls calls)).map CallSlot.emit
    memory := (mergeMemoryDeg1 (ctx.cells cells)).map Payload.emitMemory }

theorem mergedChipDeg1_valid (ctx : Context F) (calls : ctx.CallsBounded)
    (cells : ctx.CellsBounded) (rom : WireROM F) (a : Witness → F) :
    (mergedChipDeg1 ctx calls cells).ValidAssignment rom a ↔
      (emitChip ctx.logical ctx.layout).ValidAssignment rom a := by
  unfold Circuit.Chip.ValidAssignment
  apply and_congr_right
  intro valid
  change ctx.Valid a at valid
  simp only [mergedChipDeg1, List.forall_mem_map]
  change memoryValid rom a (mergeMemoryDeg1 (ctx.cells cells)) ↔ _
  rw [mergeMemoryDeg1_valid _ valid]
  rw [← ctx.cells_emit cells]
  simp only [memoryValid, List.forall_mem_map]

theorem mergedChipDeg1_claims (ctx : Context F) (calls : ctx.CallsBounded)
    (cells : ctx.CellsBounded) {a : Witness → F} (valid : ctx.Valid a) :
    ((mergedChipDeg1 ctx calls cells).requirements a).Perm
      ((emitChip ctx.logical ctx.layout).requirements a) := by
  unfold Circuit.Chip.requirements
  change ((List.map CallSlot.emit (mergeCallsDeg1 (ctx.calls calls))).filterMap _).Perm _
  rw [emitCalls_claims, ← ctx.calls_emit calls, emitCalls_claims]
  exact mergeCallsDeg1_claims _ valid

def mergeDeg1 (ctx : Context F) (calls : ctx.CallsBounded)
    (cells : ctx.CellsBounded) : Propagation.Checked (emitChip ctx.logical ctx.layout) where
  chip := mergedChipDeg1 ctx calls cells
  equivalent := by
    constructor
    · intro rom a valid
      exact ⟨a, (mergedChipDeg1_valid ctx calls cells rom a).mpr valid, rfl,
        mergedChipDeg1_claims ctx calls cells valid.1⟩
    · intro rom a valid
      have original := (mergedChipDeg1_valid ctx calls cells rom a).mp valid
      exact ⟨a, original, rfl, (mergedChipDeg1_claims ctx calls cells original.1).symm⟩
  name_eq := rfl
  inputTypes := rfl
  outputType := rfl

set_option synthInstance.maxSize 4096 in
private def decidableAllBoolean (logical : ScopedChip F) :
    Decidable (∀ scope ∈ List.range logical.scopes.size,
      Control.ZeroEquation logical
        (.mul (logical.activation scope) (.sub (logical.activation scope) (.const 1)))) := by
  letI : BEq (Polynomial F) := instBEqOfDecidableEq
  let index := Index.build EquationIndex.expressionKey (Control.globalNormalForms logical)
  letI (polynomial : Polynomial F) : Decidable (Control.ZeroEquation logical polynomial) :=
    decidable_of_iff
      (polynomial.normalForm = (.const 0 : Polynomial F) ∨
        polynomial.normalForm ∈ index.getD (EquationIndex.expressionKey polynomial.normalForm) [])
      (Control.zeroEquation_iff_indexed logical polynomial).symm
  infer_instance

/-- Lookup merging reusing an already-certified `Control.Certificate logical`
and hash-indexed `ZeroEquation` checks (`O(E + S)` instead of `O(S · E)`).
Gates accepting merged / branch-output candidates against `.identity original`
using `MaterializeLookupArgs.effectiveCostKey` (MultiSTARK v7 `K=1` + `K=12`
with lookahead through post-propagation degree-2 lookup-arg materialization). -/
def runWithControl (config : Config) (logical : ScopedChip F) (layout : ColumnLayout)
    (control : Control.Certificate logical) :
    Propagation.Checked (emitChip logical layout) :=
  let original := emitChip logical layout
  if !config.mergeLookups || logical.choices.isEmpty then .identity original else
  match decidableAllBoolean logical with
  | isFalse _ => .identity original
  | isTrue boolean =>
      let ctx : Context F := ⟨logical, layout, control, boolean⟩
      if calls : ctx.CallsBounded then
        if cells : ctx.CellsBounded then
          let best0 : Propagation.Checked original × MaterializeLookupArgs.CostKey :=
            (.identity original, MaterializeLookupArgs.effectiveCostKey original 0)
          let pick (best : Propagation.Checked original × MaterializeLookupArgs.CostKey)
              (cand : Propagation.Checked original) (w1Saved : Nat) :
              Propagation.Checked original × MaterializeLookupArgs.CostKey :=
            let key := MaterializeLookupArgs.effectiveCostKey cand.chip w1Saved
            if MaterializeLookupArgs.costKeyLt key best.2 then (cand, key) else best
          let origFacts := outputFacts ctx original rfl
          let best1 :=
            if origFacts.isEmpty then best0
            else
              let origOut := replaceOutputs original origFacts
              if origOut.chip.stats.maxConstraintDegree ≤ config.maxDegree &&
                  origOut.chip.stats.maxLookupDegree ≤ 2 &&
                  origOut.chip.maxLookupGuardDegree ≤ 1 then
                pick best0 origOut (if config.propagateValues then origFacts.length else 0)
              else best0
          let mergedDeg1 := mergeDeg1 ctx calls cells
          let best1a :=
            if mergedDeg1.chip.stats.maxLookupDegree ≤ 2 &&
                mergedDeg1.chip.maxLookupGuardDegree ≤ 1 then
              pick best1 mergedDeg1 0
            else best1
          let mergedDeg1Facts := outputFacts ctx mergedDeg1.chip rfl
          let best1b :=
            if mergedDeg1Facts.isEmpty then best1a
            else
              let outputs := replaceOutputs mergedDeg1.chip mergedDeg1Facts
              if outputs.chip.stats.maxConstraintDegree ≤ config.maxDegree &&
                  outputs.chip.stats.maxLookupDegree ≤ 2 &&
                  outputs.chip.maxLookupGuardDegree ≤ 1 then
                let combined : Propagation.Checked original := {
                  chip := outputs.chip
                  equivalent := mergedDeg1.equivalent.trans outputs.equivalent
                  name_eq := outputs.name_eq.trans mergedDeg1.name_eq
                  inputTypes := outputs.inputTypes.trans mergedDeg1.inputTypes
                  outputType := outputs.outputType.trans mergedDeg1.outputType }
                pick best1a combined (if config.propagateValues then mergedDeg1Facts.length else 0)
              else best1a
          let mergedGe3 := mergeMin 3 ctx calls cells
          let best2a :=
            if mergedGe3.chip.stats.maxLookupDegree ≤ 2 &&
                mergedGe3.chip.maxLookupGuardDegree ≤ 1 then
              pick best1b mergedGe3 0
            else best1b
          let mergedGe3Facts := outputFacts ctx mergedGe3.chip rfl
          let best2b :=
            if mergedGe3Facts.isEmpty then best2a
            else
              let outputs := replaceOutputs mergedGe3.chip mergedGe3Facts
              if outputs.chip.stats.maxConstraintDegree ≤ config.maxDegree &&
                  outputs.chip.stats.maxLookupDegree ≤ 2 &&
                  outputs.chip.maxLookupGuardDegree ≤ 1 then
                let combined : Propagation.Checked original := {
                  chip := outputs.chip
                  equivalent := mergedGe3.equivalent.trans outputs.equivalent
                  name_eq := outputs.name_eq.trans mergedGe3.name_eq
                  inputTypes := outputs.inputTypes.trans mergedGe3.inputTypes
                  outputType := outputs.outputType.trans mergedGe3.outputType }
                pick best2a combined (if config.propagateValues then mergedGe3Facts.length else 0)
              else best2a
          let merged := merge ctx calls cells
          let best2 :=
            if merged.chip.stats.maxLookupDegree ≤ 2 && merged.chip.maxLookupGuardDegree ≤ 1 then
              pick best2b merged 0
            else best2b
          let mergedFacts := outputFacts ctx merged.chip rfl
          let best3 :=
            if mergedFacts.isEmpty then best2
            else
              let outputs := replaceOutputs merged.chip mergedFacts
              if outputs.chip.stats.maxConstraintDegree ≤ config.maxDegree &&
                  outputs.chip.stats.maxLookupDegree ≤ 2 &&
                  outputs.chip.maxLookupGuardDegree ≤ 1 then
                let combined : Propagation.Checked original := {
                  chip := outputs.chip
                  equivalent := merged.equivalent.trans outputs.equivalent
                  name_eq := outputs.name_eq.trans merged.name_eq
                  inputTypes := outputs.inputTypes.trans merged.inputTypes
                  outputType := outputs.outputType.trans merged.outputType }
                pick best2 combined (if config.propagateValues then mergedFacts.length else 0)
              else best2
          best3.1
        else .identity original
      else .identity original

/-- Rejecting an optimization certificate leaves the already certified emitted
chip alone. In particular branchless chips retain affine lookup payloads. -/
def run (config : Config) (logical : ScopedChip F) (layout : ColumnLayout) :
    Propagation.Checked (emitChip logical layout) :=
  let original := emitChip logical layout
  if !config.mergeLookups || logical.choices.isEmpty then .identity original else
  if control : Control.Certificate logical then
    runWithControl config logical layout control
  else .identity original

end Aiur.Optimized.LookupMerging
