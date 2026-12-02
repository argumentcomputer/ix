import IxVM.Package
import MultiStark.Package
import Aiur.Tiling.Ixa
import Ix.Cert.MultiStark.FormalKey

/-! # The verifying keys of the certified Aiur programs, computed in Lean

For each certified program (the IxVM claim program, the recursive verifier and the aggregation
program) this module computes its verifying key from the program source, with no Rust:

1. `exportPlanOf` is the plan computation of the exporter (`Trace.exportTraceSection`): the
   compiled program, its depth configuration and package bytecode (`Trace.exportBytecode`), the
   activated depth system `Depth.system cfg physical.system`, and the checked function groups
   selected from the program's function-group list, as a `Grouping.Plan` over that system;
2. `ExportPlan.keyInputs` lowers it as `aiur::trace::stark` does for a batch backend
   (`Backend::for_batch_verification`): function circuits in chip order
   (`lowerPlanFunctionsOrdered`), fixed tables, and segmented, vectorized ROM circuits
   (`FormalKey.lowerFullInputs`), with Rust's callable numbering (functions, then maps), fixed-map
   metadata (`tables.rs`) and ROM widths (`rom.rs`, `Rom::new`);
3. `FormalKey.formalKeyOf keyParams` compiles the key, the fixed tables committing to the
   preprocessed root.

`ixaInputs` computes the same circuit inputs from a compiled package file instead, reading the
chips and groups of its trace section and its bytecode as the Rust backend reads them
(`grouping.rs`, `tables.rs`, `rom.rs`). It lets a key be recomputed for a package whose source is
not at hand.
-/

namespace Ix.FormalKeyLean

open Aiur Aiur.Trace Aiur.Optimized Aiur.Execution Aiur.MultiStarkSpec
open Ix.Cert.MultiStark Ix.Cert.MultiStark.FormalKey
open CertiFri.P3.Wire

/-- The key parameters of the certified programs' batch backends: blowup `4`, `128` queries,
`20` query proof-of-work bits, binary folding to a constant final polynomial, root Merkle caps
(`aiur::trace::stark::Parameters::DEFAULT`), and stage-1 pinning, which a batch backend with
segmented memory turns on (`build_system_with_policy`, `pinned = segmented_memory`). -/
def keyParams : KeyParams where
  logBlowup := 2
  capHeight := 0
  logFinalPolyLen := 0
  maxLogArity := 1
  numQueries := 128
  commitPowBits := 0
  queryPowBits := 20
  stage1Pinning := true

/-! ## The exporter's plan -/

/-- The plan of a compiled program as the exporter computes it: the package bytecode, the
activated depth system, the callable numbering of the bytecode, and the grouping plan. -/
structure ExportPlan (F : Type) [Field F] [DecidableEq F] where
  bytecode : Bytecode F
  system : Circuit.System F
  id : String → Except String Nat
  plan : Grouping.Plan system id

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

/-- **The exporter's plan** of the compiled program `program` (`Trace.exportTraceSection`): the
same depth configuration, bytecode, system, callable numbering, group selection and
`Grouping.preparePlan`. -/
def exportPlanOf {F : Type} [Field F] [DecidableEq F] (modulus : Nat)
    (program : Program F) (artifact : Optimized.Artifact F) (physical : Physical.Prepared artifact)
    (exported : Execution.Export F) (groups : List (String × List String)) :
    Except String (ExportPlan F) := do
  let (cfg, _, bytecode) ← exportBytecode modulus program artifact physical exported
  let system := Depth.system cfg physical.system
  let callableNames := bytecode.functions.map (·.name) ++ bytecode.maps.map (·.name)
  let callableMap : Std.HashMap String Nat :=
    callableNames.zipIdx.foldl (init := {}) fun m (nm, idx) =>
      if m.contains nm then m else m.insert nm idx
  let id : String → Except String Nat := fun name => match callableMap[name]? with
    | some idx => pure idx
    | none => throw s!"unknown grouped callable {name}"
  let mut used : List String := []
  let mut selected : List (String × List (Circuit.Chip F)) := []
  for (name, names) in groups do
    let names := (names.map physical.representative).dedup
    let chips := system.chips.filter fun c =>
      names.contains c.name && !used.contains c.name && !artifact.entries.contains c.name
    match chips with
    | [] => continue
    | [c] =>
      if name == c.name || c.sends.length + c.memory.length < 2 then continue
      used := used ++ [c.name]
      selected := selected ++ [(name, [c])]
    | _ =>
      used := used ++ chips.map (·.name)
      selected := selected ++ [(name, chips)]
  let packedOpt ← selected.parMapM fun (name, chips) => do
    match chips with
    | [c] =>
      let res ← Grouping.compile name id [c] (maxDegree := artifact.config.maxDegree)
      if singletonC2Profitable c res.layout then
        return some (⟨[c], res⟩ : Grouping.Packed F id)
      else
        return none
    | cs =>
      let res ← Grouping.compile name id cs (maxDegree := artifact.config.maxDegree)
      return some (⟨cs, res⟩ : Grouping.Packed F id)
  let plan ← Grouping.preparePlan system id (packedOpt.filterMap _root_.id)
  return { bytecode, system, id, plan }

/-- The exporter's plan of the generic program `source` with entries `entries`, compiled as
`Trace.exportPlanParallelWithEncoding` compiles it (`compileParallel`, proven equal to
`Optimized.compile`). -/
def exportPlanOfSource {F : Type} [Field F] [DecidableEq F] (modulus : Nat)
    (source : Generic.Source F) (entries : List String) (exported : Execution.Export F)
    (groups : List (String × List String)) (config : Config := {}) :
    Except String (ExportPlan F) := do
  let specialized ← Generic.specialize source entries
  let inlined ← Inlining.prepare specialized.program specialized.inlineNames entries
  let program := inlined.program
  let artifact ← compileParallel program entries config
  let physical ← Physical.prepare artifact
  exportPlanOf modulus program artifact physical exported groups

/-! ## Lowering inputs -/

/-- The callable numbering of a bytecode program: functions, then maps (`TracePlan::callables`).
An unknown name gets the number of callables, which no circuit uses. -/
def callableIdOf {F : Type} (bc : Bytecode F) : String → Nat :=
  let names := bc.functions.map (·.name) ++ bc.maps.map (·.name)
  let m : Std.HashMap String Nat := names.zipIdx.foldl (init := {}) fun m (nm, idx) =>
    if m.contains nm then m else m.insert nm idx
  fun name => m.getD name names.length

/-- The fixed-map metadata of a bytecode program (`tables.rs`): callable `functions + k` for the
`k`-th map, and the input and output widths of its tables. -/
def fixedMapsOf {F : Type} (bc : Bytecode F) : Except String (List FixedMapMeta) :=
  let fnCount := bc.functions.length
  bc.maps.zipIdx.mapM fun (m, mi) => do
    let some inTable := bc.tables[m.input]? | throw s!"map {m.name}: no input table"
    let some outTable := bc.tables[m.output]? | throw s!"map {m.name}: no output table"
    let some inRow := inTable.rows.head? | throw s!"map {m.name}: empty fixed table"
    let some outRow := outTable.rows.head? | throw s!"map {m.name}: empty fixed table"
    pure { name := m.name
           callableId := fnCount + mi
           inputTableId := m.input
           outputTableId := m.output
           inputTableName := inTable.name
           rowCount := inTable.rows.length
           inputWidth := inRow.length
           outputWidth := outRow.length }

/-- The ROM widths of a bytecode program (`Rom::new`): the distinct widths of its stored and
loaded types, ascending, or none if no circuit reads memory. -/
def romWidthsOf {F : Type} (bc : Bytecode F) (usesMemory : Bool) : List Nat :=
  if !usesMemory then []
  else
    let widths := bc.functions.flatMap fun f => f.code.toList.filterMap fun
      | .store _ value _ => some value.length
      | .load _ _ dest => some dest.length
      | _ => none
    (widths.mergeSort (· ≤ ·)).eraseDups

/-- The fixed data of a bytecode program, its field elements as naturals by `encode`. -/
def fixedSourceOf {F : Type} (encode : F → Nat) (bc : Bytecode F) : FixedTables.Source where
  tables := bc.tables.toArray.map fun t => t.rows.toArray.map fun r => (r.map encode).toArray
  maps := bc.maps.toArray.map fun m => (m.input, m.output)

/-- What `formalKeyOf` takes: the circuit inputs and the fixed tables. -/
structure KeyInputs where
  inputs : List (CircuitInput Fp)
  tables : Array FixedTables.Table

/-- **The circuit inputs of an exporter plan**, as a segmented batch backend with the vectorized
ROM layout lowers them (`FormalKey.lowerFullInputs`), and its fixed tables. -/
def ExportPlan.keyInputs (p : ExportPlan Fp) : Except String KeyInputs := do
  let fixedMaps ← fixedMapsOf p.bytecode
  let romWidths := romWidthsOf p.bytecode (p.system.chips.any fun c => !c.memory.isEmpty)
  let inputs := lowerFullInputs (callableIdOf p.bytecode) p.plan fixedMaps romWidths
    keyParams.logBlowup true .vectorized
  pure { inputs, tables := (fixedSourceOf ZMod.val p.bytecode).fixedTables }

/-- The verifying key of the key inputs. -/
def KeyInputs.key (k : KeyInputs) : Except String Key :=
  formalKeyOf keyParams k.inputs k.tables

/-! ## The certified programs -/

/-- The IxVM claim program's plan, as `IxVM.compilePackage` exports it. -/
def ixvmPlan : Except String (ExportPlan Fp) := do
  let entries := [IxVM.entry]
  let exported ← IxVM.source.exportExecution entries
  exportPlanOfSource IxVM.modulus IxVM.source entries exported IxVM.functionGroups

/-- The recursive verifier's (`aggregate = false`) or the aggregation program's plan, as
`MultiStark.compilePackage aggregate` exports it. -/
def multiStarkPlan (aggregate : Bool) : Except String (ExportPlan Fp) := do
  let (source, entry, _) := MultiStark.selected aggregate
  let prepared ← Modules.prepare source [entry]
  let exported ← prepared.exportExecution
  exportPlanOfSource MultiStark.modulus prepared.environment.source prepared.entries exported
    MultiStark.functionGroups

/-- The certified programs whose keys are computed here. -/
inductive Program where
  | ixvm
  | verifier
  | aggregation
  deriving BEq, Repr, Inhabited

/-- The name of a program in the pin file. -/
def Program.name : Program → String
  | .ixvm => "ixvm"
  | .verifier => "verifier"
  | .aggregation => "aggregation"

/-- The exporter's plan of a program from its source. -/
def Program.plan : Program → Except String (ExportPlan Fp)
  | .ixvm => ixvmPlan
  | .verifier => multiStarkPlan false
  | .aggregation => multiStarkPlan true

/-- **The key inputs of a program from its source.** -/
def Program.keyInputs (p : Program) : Except String KeyInputs := do
  (← p.plan).keyInputs

/-- **The verifying key of a program, computed in Lean from its source.** -/
def formalKey (p : Program) : Except String Key := do
  (← p.keyInputs).key

/-! ## From a compiled package -/

open Aiur.Tiling.Ixa in
/-- An activated chip of a package's trace section as a circuit input (`grouping.rs`,
`FunctionCircuit::Chip`, one lane): its constraints, the padding constraint on the
multiplicity column, the receive, its sends and its memory accesses. -/
def ichipInput (callableId : String → Nat) (c : IChip Fp) : CircuitInput Fp :=
  let multCol := c.width
  let receive := AirLookup.pull (.main multCol)
    ([.const (callTag : Fp), .const (callableId c.name : Fp)] ++ c.inputs.map AirExpr.main ++
      c.output.map lowerPoly)
  let sends := c.sends.map fun s =>
    AirLookup.push (lowerPoly s.enable)
      ([.const (callTag : Fp), .const (callableId s.channel : Fp)] ++ s.args.map lowerPoly ++
        s.result.map AirExpr.main)
  let memory := c.memory.map fun m =>
    AirLookup.push (lowerPoly m.enable)
      ([.const (romTag : Fp), .const (m.values.length : Fp), lowerPoly m.address] ++
        m.values.map lowerPoly)
  { name := c.name
    mainWidth := c.width + 1
    constraints := c.constraints.map lowerPoly ++
      [.mul (.sub (.const 1) (.main c.activation)) (.main multCol)]
    lookups := receive :: sends ++ memory }

open Aiur.Tiling.Ixa in
/-- A function group of a package's trace section as a circuit input (`grouping.rs`,
`FunctionCircuit::Group`). -/
def igroupInput (g : IGroup Fp) : CircuitInput Fp :=
  let multCol := g.width
  { name := g.name
    mainWidth := g.width + 1
    constraints := g.constraints.map lowerPoly ++
      [.mul (.sub (.const 1) (lowerPoly g.activation)) (.main multCol)]
    lookups := AirLookup.pull (.main multCol) (g.receive.map lowerPoly) ::
      g.sends.map fun (enable, args) => AirLookup.push (lowerPoly enable) (args.map lowerPoly) }

open Aiur.Tiling.Ixa in
/-- **The key inputs of a compiled package**, as the Rust batch backend lowers it: the function
circuits in chip order, each group at its first member (`TracePlan::layout`), then the fixed
tables and the segmented, vectorized ROM circuits. -/
def ixaKeyInputs (bytes : ByteArray) : Except String KeyInputs := do
  let pkg ← decodePackage (F := Fp) Aiur.Library.U32.Goldilocks.modulus bytes
  let bc := pkg.program.bytecode
  let callableId := callableIdOf bc
  let groups := pkg.trace.groups
  let chips := pkg.trace.chips.map (·.1)
  let (_, functions) := chips.foldl (init := (([] : List String), ([] : List (CircuitInput Fp))))
    fun (emitted, out) c =>
      match groups.find? fun g => g.members.any (·.name == c.name) with
      | some g =>
        if emitted.contains g.name then (emitted, out)
        else (g.name :: emitted, out ++ [igroupInput g])
      | none => (emitted, out ++ [ichipInput callableId c])
  let fixedMaps ← fixedMapsOf bc
  let romWidths := romWidthsOf bc (chips.any fun c => !c.memory.isEmpty)
  let inputs := functions ++ lowerFixedTables (F := Fp) fixedMaps keyParams.logBlowup ++
    lowerRomCircuitsWithLayout (F := Fp) romWidths true .vectorized
  pure { inputs, tables := (fixedSourceOf ZMod.val bc).fixedTables }

end Ix.FormalKeyLean
