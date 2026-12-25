import Ix.Cert.MultiStark.KeyInputs
import Ix.Cert.MultiStark.PinnedVerifier
import Aiur.MultiStarkBridge

/-! # The verifying key of a grouping plan

`keyOfPlan bc callableId plan` is the verifying key of the batch backend (`batchKeyParams`,
segmented vectorized ROM) for the grouping plan `plan` of a program with execution bytecode `bc`:
`formalKeyOf` of `lowerFullInputs callableId plan (fixedMapsOf bc) (romWidthsOfPlan bc plan)`,
with the fixed tables of `bc`. It fails closed unless the fixed tables pass `fixedTablesCheck`
against the plan's system and the key and the plan pass `planKeyCheck`, a decision procedure for
the static facts a consumer of the key needs about the plan: distinct circuit names, booleanity
of the enables, distinct ROM widths and memory widths below `2 ^ 63`, every `MEMSEG` width of the
key among the ROM widths, and the ROM circuits of the key carrying at least the vectorized lane
count of their width (`KeyOfPlanSpec`).

`exportSelection` and `singletonC2Profitable` are the exporter's choice of function groups
(`Trace.exportTraceSection`): the chips each group names, and whether a one-chip group pays off.
-/

namespace Ix.Cert.MultiStark.FormalKey

open Aiur Aiur.Execution Aiur.Optimized Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling.Bridge (checkChipEnables)
open Aiur.Tiling.Grouped (allChips circuitNames)
open Cryptix.CertiFRI.P3.Wire (Key)
open Ix.Cert.MultiStark.Pinned (keyRomWidths keyCircuitRowWeight)

/-- The chips the exporter groups (`Trace.exportTraceSection`): for each named group, the
not-yet-grouped, non-entry chips of `system` among its members' representatives; a group of one
chip only if it differs from the chip's name and the chip has at least two lookups. -/
def exportSelection {F : Type} [Field F] [DecidableEq F] (system : Circuit.System F)
    (representative : String → String) (entries : List String)
    (groups : List (String × List String)) : List (String × List (Circuit.Chip F)) :=
  (groups.foldl (init := (([] : List String), ([] : List (String × List (Circuit.Chip F)))))
    fun (used, selected) (name, names) =>
      let names := (names.map representative).dedup
      let chips := system.chips.filter fun c =>
        names.contains c.name && !used.contains c.name && !entries.contains c.name
      match chips with
      | [] => (used, selected)
      | [c] =>
        if name == c.name || c.sends.length + c.memory.length < 2 then (used, selected)
        else (used ++ [c.name], selected ++ [(name, [c])])
      | _ => (used ++ chips.map (·.name), selected ++ [(name, chips)])).2

/-- Whether single-chip lookup compaction pays off (`Trace.singletonC2Profitable`). -/
def singletonC2Profitable {F : Type} [Field F] [DecidableEq F]
    (c : Circuit.Chip F) (layout : Grouping.Layout F) : Bool :=
  let origLookups := c.sends.length + c.memory.length
  if !(layout.sends.length < origLookups) then false
  else
    let (s2Orig, qOrig) := Grouping.chipRetuneShape c
    let (s2New, qNew) := Grouping.layoutRetuneShape layout
    qNew ≤ qOrig &&
      (layout.width + s2New + 3 * qNew) < (c.numVars + s2Orig + 3 * qOrig)

variable {source : Circuit.System Fp} {id : String → Except String Nat}

/-- The ROM widths of a plan's program: those of its bytecode if some chip of the plan's system
reads memory. -/
def romWidthsOfPlan (bc : Bytecode Fp) (_plan : Grouping.Plan source id) : List Nat :=
  romWidthsOf bc (source.chips.any fun c => !c.memory.isEmpty)

/-- The circuit inputs of a plan at the batch backend's parameters (`lowerFullInputs`). -/
def planInputs (bc : Bytecode Fp) (callableId : String → Nat) (plan : Grouping.Plan source id) :
    Except String (List (CircuitInput Fp)) := do
  let fixedMaps ← fixedMapsOf bc
  pure (lowerFullInputs callableId plan fixedMaps (romWidthsOfPlan bc plan)
    batchKeyParams.logBlowup true .vectorized)

/-- The decision procedure for the static facts of a key and a plan, with the ROM circuits of the
key starting at circuit `romBase`. -/
def planKeyCheck (key : Key) (plan : Grouping.Plan source id) (romWidths : List Nat)
    (romBase : Nat) : Bool :=
  decide (circuitNames plan).Nodup && decide romWidths.Nodup &&
    romWidths.all (fun w => decide (w < 2 ^ 63)) &&
    (allChips plan).all (fun c => c.memory.all fun m => decide (m.value.words.length < 2 ^ 63)) &&
    (allChips plan).all checkChipEnables &&
    (keyRomWidths key).toList.all (fun w => decide (w ∈ romWidths)) &&
    (List.range romWidths.length).all fun j =>
      decide (romLayoutLanes .vectorized (romWidths.getD j 0) ≤
        keyCircuitRowWeight (key.circuits.getD (romBase + j) default))

/-- **The check of the fixed tables of a program against a system**: every table a map names has
rows of its width (`Source.shapeOk`), and every call tuple of every map is an encoded map claim of
`system` under `callableId` (`Source.claimsCoveredB`). -/
def fixedTablesCheck (bc : Bytecode Fp) (system : Circuit.System Fp) (callableId : String → Nat) :
    Bool :=
  let s := fixedSourceOf ZMod.val bc
  s.shapeOk && s.claimsCoveredB bc.functions.length system callableId

/-- **The verifying key of a plan** at the batch backend's parameters, failing closed unless
`planKeyCheck` and the check of the fixed tables against the plan's system (`fixedTablesCheck`)
pass. -/
def keyOfPlan (bc : Bytecode Fp) (callableId : String → Nat) (plan : Grouping.Plan source id) :
    Except String Key := do
  let fixedMaps ← fixedMapsOf bc
  let romWidths := romWidthsOfPlan bc plan
  let functions := lowerPlanFunctionsOrdered callableId plan
  let fixed := lowerFixedTables (F := Fp) fixedMaps batchKeyParams.logBlowup
  let key ← formalKeyOf batchKeyParams
    (functions ++ fixed ++ lowerRomCircuitsWithLayout (F := Fp) romWidths true .vectorized)
    (fixedSourceOf ZMod.val bc).fixedTables
  if planKeyCheck key plan romWidths (functions.length + fixed.length) &&
      fixedTablesCheck bc source callableId then pure key
  else throw "the key and the plan fail planKeyCheck or fixedTablesCheck"

/-- Per-function-circuit lane weights of a vectorized plan in `lowerVectorizedPlanFunctionsOrdered`
order (`vplan.lanesOf inp.name` for each lowered function circuit `inp`: `K` for vectorized single
chips, `1` for scalar chips and function groups). -/
def fnCircuitLanesOf (callableId : String → Nat)
    (vplan : Optimized.Vectorize.VectorizedPlan source id) : List Nat :=
  (Optimized.Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan).map
    fun inp => vplan.lanesOf inp.name

/-- The circuit inputs of a vectorized plan at the batch backend's parameters
(`lowerVectorizedFullInputs`). -/
def vectorizedPlanInputs (bc : Bytecode Fp) (callableId : String → Nat)
    (vplan : Optimized.Vectorize.VectorizedPlan source id) :
    Except String (List (CircuitInput Fp)) := do
  let fixedMaps ← fixedMapsOf bc
  pure (lowerVectorizedFullInputs callableId vplan fixedMaps (romWidthsOfPlan bc vplan.base)
    batchKeyParams.logBlowup true .vectorized)

/-- The decision procedure for the static facts of a key and a vectorized plan, with the ROM
circuits of the key starting at circuit `romBase`: enforces `vplan.checkValidLanesCapped`,
`planKeyCheck` on `vplan.base`, and `vplan.lanesOf fnIn[i].name ≤ keyCircuitRowWeight` for every
function circuit `i` of `key`. -/
def vectorizedPlanKeyCheck (key : Key) (callableId : String → Nat)
    (vplan : Optimized.Vectorize.VectorizedPlan source id) (romWidths : List Nat)
    (romBase : Nat) : Bool :=
  let fnLanes := fnCircuitLanesOf callableId vplan
  vplan.checkValidLanesCapped &&
    planKeyCheck key vplan.base romWidths romBase &&
    (List.range fnLanes.length).all fun i =>
      decide (fnLanes.getD i 1 ≤ keyCircuitRowWeight (key.circuits.getD i default))

/-- **The verifying key of a vectorized plan** at the batch backend's parameters, failing closed
unless `vectorizedPlanKeyCheck` and `fixedTablesCheck` pass. -/
def keyOfVectorizedPlan (bc : Bytecode Fp) (callableId : String → Nat)
    (vplan : Optimized.Vectorize.VectorizedPlan source id) : Except String Key := do
  let fixedMaps ← fixedMapsOf bc
  let romWidths := romWidthsOfPlan bc vplan.base
  let functions := Optimized.Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan
  let fixed := lowerFixedTables (F := Fp) fixedMaps batchKeyParams.logBlowup
  let key ← formalKeyOf batchKeyParams
    (functions ++ fixed ++ lowerRomCircuitsWithLayout (F := Fp) romWidths true .vectorized)
    (fixedSourceOf ZMod.val bc).fixedTables
  if vectorizedPlanKeyCheck key callableId vplan romWidths (functions.length + fixed.length) &&
      fixedTablesCheck bc source callableId then pure key
  else throw "the key and the vectorized plan fail vectorizedPlanKeyCheck or fixedTablesCheck"

end Ix.Cert.MultiStark.FormalKey
