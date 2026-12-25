import IxVM_A.Package
import MultiStark.Package
import Aiur.Tiling.Ixa
import Aiur.Optimized.Vectorize
import Ix.Cert.MultiStark.IxVMKey
import Ix.Cert.ProgramBridge.MultiStarkKeys
import Std.Data.HashSet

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

`formalKey` computes every key from a compiled certificate instead, with the same grouping: the
IxVM key from `FormalKey.buildExported` (`FormalKey.formalKeyOfCert`), the recursive verifier's
and the aggregation program's keys from `Ix.Cert.ProgramBridge.buildExportedOf`
(`Ix.Cert.ProgramBridge.ProgramSpec.build`, `formalKeyOfCertOf`), so that the keys the consumer
and link theorems are stated for are the keys computed here.

`ixaInputs` computes the same circuit inputs from a compiled package file instead, reading the
chips and groups of its trace section and its bytecode as the Rust backend reads them
(`grouping.rs`, `tables.rs`, `rom.rs`). It lets a key be recomputed for a package whose source is
not at hand.
-/

namespace Ix.FormalKeyLean

open Aiur Aiur.Trace Aiur.Optimized Aiur.Execution Aiur.MultiStarkSpec
open Ix.Cert.MultiStark Ix.Cert.MultiStark.FormalKey
open Cryptix.CertiFRI.P3.Wire

/-- The key parameters of the certified programs' batch backends (`batchKeyParams`). -/
def keyParams : KeyParams := batchKeyParams

/-! ## The exporter's plan -/

/-- The plan of a compiled program as the exporter computes it: the package bytecode, the
activated depth system, the callable numbering of the bytecode, and the grouping plan. -/
structure ExportPlan (F : Type) [Field F] [DecidableEq F] where
  bytecode : Bytecode F
  system : Circuit.System F
  id : String → Except String Nat
  plan : Grouping.Plan system id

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

/-- The IxVM claim program's plan, as `IxVM_A.compilePackage` exports it. -/
def ixvmPlan : Except String (ExportPlan Fp) := do
  let entries := [IxVM_A.entry]
  let exported ← IxVM_A.source.exportExecution entries
  exportPlanOfSource IxVM_A.modulus IxVM_A.source entries exported IxVM_A.functionGroups

/-- The recursive verifier's (`aggregate = false`) or the aggregation program's plan, as
`MultiStark.compilePackage aggregate` exports it. -/
def multiStarkPlan (aggregate : Bool) : Except String (ExportPlan Fp) := do
  let (source, entry, _) := MultiStark.selected aggregate
  let prepared ← Modules.prepareWithKey ZMod.val source [entry]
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
  | .ixvm => "ixvm-a"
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

/-- The names of the circuits of a program's key and the key, computed in Lean from its source.
Every key is the key of a certified compilation: the IxVM key that of the certificate
`buildExported` builds (`formalKeyOfCert`, facts `formalKeyOfCert_spec`); the recursive
verifier's and the aggregation program's keys those of the certificates `buildExportedOf` builds
at the pinned entry index (`Ix.Cert.ProgramBridge.ProgramSpec.build`, `formalKeyOfCertOf`, facts
`formalKeyOfCertOf_spec`), the keys the link theorems of `Ix.Cert.ProgramBridge` are about. -/
def Program.sourceKey : Program → Except String (Array String × Key)
  | .ixvm => do
    let ex ← IxVM_A.source.exportExecution [IxVM_A.entry]
    let ⟨_, cert⟩ ← buildExported
    let inputs ← certInputs cert ex
    let key ← formalKeyOfCert cert ex
    pure ((inputs.map (·.name)).toArray, key)
  | .verifier => do
    let (_, _, names, key) ← Ix.Cert.ProgramBridge.recursionSpec.build
    pure (names, key)
  | .aggregation => do
    let (_, _, names, key) ← Ix.Cert.ProgramBridge.aggrSpec.build
    pure (names, key)

/-- **The verifying key of a program, computed in Lean from its source.** -/
def formalKey (p : Program) : Except String Key := do
  return (← p.sourceKey).2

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
/-- A `K`-lane horizontally vectorized activated chip of a package's trace section as a circuit
input (`grouping.rs`, `FunctionCircuit::Chip`, `lanes` lanes; exact 1-for-1 mirror of
`Aiur.Optimized.Vectorize.lowerVectorizedChip`): falls back to `ichipInput` when `lanes ≤ 1`,
and otherwise places lane `j` at columns `[j * c.width, (j + 1) * c.width)` with per-lane
multiplicity column `lanes * c.width + j`, matching `lowerVectorizedChip` and `grouping.rs`
constraint and lookup ordering. -/
def ichipVectorizedInput (callableId : String → Nat) (c : IChip Fp) (lanes : Nat) :
    CircuitInput Fp :=
  if lanes ≤ 1 then
    ichipInput callableId c
  else
    let w := c.width
    let multBase := lanes * w
    let laneConstraints : List (AirExpr Fp) :=
      (List.range lanes).flatMap fun j =>
        let off := j * w
        c.constraints.map fun p => lowerPoly (Vectorize.shiftExpr off p)
    let paddingConstraints : List (AirExpr Fp) :=
      (List.range lanes).map fun j =>
        .mul (.sub (.const 1) (.main (j * w + c.activation))) (.main (multBase + j))
    let receiveLookups : List (AirLookup Fp) :=
      (List.range lanes).map fun j =>
        let off := j * w
        AirLookup.pull (.main (multBase + j))
          ([.const (callTag : Fp), .const (callableId c.name : Fp)] ++
            c.inputs.map (fun v => AirExpr.main (off + v)) ++
            c.output.map fun p => lowerPoly (Vectorize.shiftExpr off p))
    let sendLookups : List (AirLookup Fp) :=
      (List.range lanes).flatMap fun j =>
        let off := j * w
        c.sends.map fun s =>
          AirLookup.push (lowerPoly (Vectorize.shiftExpr off s.enable))
            ([.const (callTag : Fp), .const (callableId s.channel : Fp)] ++
              s.args.map (fun p => lowerPoly (Vectorize.shiftExpr off p)) ++
              s.result.map fun v => AirExpr.main (off + v))
    let romLookups : List (AirLookup Fp) :=
      (List.range lanes).flatMap fun j =>
        let off := j * w
        c.memory.map fun m =>
          AirLookup.push (lowerPoly (Vectorize.shiftExpr off m.enable))
            ([.const (romTag : Fp), .const (m.values.length : Fp),
                lowerPoly (Vectorize.shiftExpr off m.address)] ++
              m.values.map fun p => lowerPoly (Vectorize.shiftExpr off p))
    { name := c.name
      mainWidth := lanes * (w + 1)
      constraints := laneConstraints ++ paddingConstraints
      lookups := receiveLookups ++ sendLookups ++ romLookups }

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
circuits in chip order, each group at its first member (`TracePlan::layout`), each vectorized
ungrouped chip via `ichipVectorizedInput` after fail-closed validation matching
`crates/aiur/src/trace.rs:928-1017`, then the fixed tables and the segmented, vectorized ROM
circuits. -/
def ixaKeyInputs (bytes : ByteArray) : Except String KeyInputs := do
  let pkg ← decodePackage (F := Fp) Aiur.Library.U32.Goldilocks.modulus bytes
  let bc := pkg.program.bytecode
  let callableId := callableIdOf bc
  let groups := pkg.trace.groups
  let chips := pkg.trace.chips.map (·.1)
  let groupedNames : Std.HashSet String :=
    groups.foldl (init := {}) fun s g =>
      g.members.foldl (init := s) fun s m => s.insert m.name
  let mut vecMap : Std.HashMap String Nat := {}
  for (chipName, lanes) in pkg.trace.vectorized do
    unless 2 ≤ lanes && lanes ≤ 16 do
      throw s!"vectorized chip {chipName} has invalid lane count {lanes} (expected 2..=16)"
    if vecMap.contains chipName then
      throw s!"duplicate vectorized chip {chipName}"
    if groupedNames.contains chipName then
      throw s!"vectorized chip {chipName} also appears in a function group"
    vecMap := vecMap.insert chipName lanes
  let mut emitted : List String := []
  let mut functions : List (CircuitInput Fp) := []
  let mut matchedVec : Std.HashSet String := {}
  for c in chips do
    match groups.find? fun g => g.members.any (·.name == c.name) with
    | some g =>
      if !emitted.contains g.name then
        emitted := g.name :: emitted
        functions := functions ++ [igroupInput g]
    | none =>
      match vecMap[c.name]? with
      | some lanes =>
        unless lanes * (c.width + 1) < 65536 do
          throw s!"vectorized chip {c.name} ({lanes} lanes, width {c.width}) exceeds Protocol v6 u16 main_width limit"
        matchedVec := matchedVec.insert c.name
        functions := functions ++ [ichipVectorizedInput callableId c lanes]
      | none =>
        functions := functions ++ [ichipInput callableId c]
  unless matchedVec.size == vecMap.size do
    throw "unknown vectorized chip"
  let fixedMaps ← fixedMapsOf bc
  let romWidths := romWidthsOf bc (chips.any fun c => !c.memory.isEmpty)
  let inputs := functions ++ lowerFixedTables (F := Fp) fixedMaps keyParams.logBlowup ++
    lowerRomCircuitsWithLayout (F := Fp) romWidths true .vectorized
  pure { inputs, tables := (fixedSourceOf ZMod.val bc).fixedTables }

end Ix.FormalKeyLean
