import IxVM_A.Package
import MultiStark.Package
import MultiStark.Modules.V7.AggregateV7Package
import Aiur.Tiling.Ixa
import Aiur.Optimized.Vectorize
import Ix.Cert.V7.Params
import Ix.Cert.MultiStark.IxVMKey
import Ix.Cert.MultiStark.StarkKey
import Ix.Cert.MultiStark.V7PureVerifier
import Ix.Cert.ProgramBridge.MultiStarkKeys
import Cryptix.Merkle.Blake2b8Way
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

/-- The Pure Protocol `v7` (`Fp^5` + `BLAKE2b-512` 128-bit PQ QROM, `mla=4, lfp=8`)
key parameters pinned in `tools/formal-aiur.keys`. -/
def v7KeyParams : Ix.Cert.V7.V7Params := Ix.Cert.V7.innerLb3Arity16Params

/-- Pure Protocol `v7` extension degree (`Fp^5`). -/
def v7ExtDegree : Nat := Ix.Cert.V7.ExtDegree.fp5.degree

/-- Minimum preprocessed trace height under `v7KeyParams` (`2^(lfp + 1) = 512`). -/
def v7MinHeight : Nat :=
  if v7KeyParams.logFinalPolyLen > 0 then 1 <<< (v7KeyParams.logFinalPolyLen + 1) else 1

private def v7NumPublics : Nat := 20

private def v7Stage2Width (c : KeyCircuit) : Nat :=
  c.lookupGroups * v7ExtDegree

private def v7ConstraintCount (c : KeyCircuit) : Nat :=
  c.graph.zeros.size + c.lookupGroups * v7ExtDegree

private def v7NodeBoundsOk (c : KeyCircuit) : Bool :=
  let s2w := v7Stage2Width c
  c.graph.nodes.all fun nd =>
    match nd with
    | .pub i => decide (i < v7NumPublics)
    | .var col =>
      let w := match col.source with
        | .preprocessed => c.preprocessedWidth
        | .main => c.mainWidth
        | .stage2 => s2w
      decide (col.index < w)
    | _ => true

private def v7ValidateKeyCircuit (logBlowup : Nat) (c : KeyCircuit) : Option Nat := do
  if c.mainWidth == 0 then none
  let h := c.preprocessedHeight
  if h == 0 then
    if c.preprocessedWidth != 0 then none
  else if h &&& (h - 1) != 0 then none
  if !(1 ≤ c.lookupGroupSize && c.lookupGroupSize ≤ Cryptix.CertiFRI.P3.Wire.maxLookupGroup) then none
  if !(c.lookupPrefixLen ≤ c.graph.nodes.size) then none
  let degrees ← recomputeDegrees? c.graph.nodes
  if !v7NodeBoundsOk c then none
  if !c.graph.zeros.all (· < c.graph.nodes.size) then none
  if !c.graph.lookups.all (fun l => (lookupRoots l).all (· < c.lookupPrefixLen)) then none
  if !c.contextsOk then none
  let userMax := c.graph.zeros.foldl (fun acc z => max acc (degrees.getD z 0)) 0
  if max userMax (c.lookupDegree degrees) != c.maxConstraintDegree then none
  if !decide (c.quotientDegree ≤ 2 ^ logBlowup) then none
  some userMax

private def v7VkDigestPreimage (circuits : Array KeyCircuit) (userMax : Array Nat) : ByteArray :=
  let bytes : List UInt8 :=
    encU64 v7ExtDegree ++ encU8 1 ++ encU64 3 ++ encU64 circuits.size
      ++ (circuits.toList.zipIdx.flatMap fun (c, i) =>
        encU64 c.mainWidth ++ encU64 c.preprocessedWidth ++ encU64 c.preprocessedHeight
          ++ encU64 c.graph.lookups.size ++ encU64 (v7Stage2Width c) ++ encU64 v7NumPublics
          ++ encU64 c.lookupGroupSize ++ encU64 (v7ConstraintCount c) ++ encU64 c.maxConstraintDegree
          ++ encU64 c.lookupPrefixLen ++ encU32 (userMax.getD i 0)
          ++ encU64 c.graph.nodes.size
          ++ (c.graph.nodes.toList.flatMap fun
            | .const a => encU8 0 ++ encFelt a
            | .var col =>
              encU8 1 ++ encU8 (sourceCode col.source) ++ encU8 (if col.next then 1 else 0)
                ++ encU32 col.index
            | .pub idx => encU8 2 ++ encU32 idx
            | .isFirstRow => encU8 3
            | .isLastRow => encU8 4
            | .isTransition => encU8 5
            | .add a b => encU8 6 ++ encU32 a ++ encU32 b
            | .sub a b => encU8 7 ++ encU32 a ++ encU32 b
            | .mul a b => encU8 8 ++ encU32 a ++ encU32 b
            | .neg a => encU8 9 ++ encU32 a)
          ++ encU64 c.graph.zeros.size
          ++ encMany encU32 c.graph.zeros
          ++ encU64 c.graph.lookups.size
          ++ (c.graph.lookups.toList.flatMap fun l =>
            encU32 l.multiplicity ++ encU64 l.args.size ++ encMany encU32 l.args))
  ⟨bytes.toArray⟩

private def v7KeyCircuitToCircuit (c : KeyCircuit) :
    Cryptix.CertiFRI.Stark.Circuit Cryptix.CertiFRI.P3.Goldilocks where
  graph := c.graph
  mainWidth := c.mainWidth
  preprocessedWidth := c.preprocessedWidth
  preprocessedHeight := c.preprocessedHeight
  stage2Width := v7Stage2Width c
  lookupGroupSize := c.lookupGroupSize
  constraintCount := v7ConstraintCount c
  maxConstraintDegree := c.maxConstraintDegree

/-- Encode a Pure Protocol `v7` layout-8 dense verifying key (`Fp^5`, `BLAKE2b-512`). -/
def encodeV7KeyBytes (p : Ix.Cert.V7.V7Params)
    (vkDigest64 : Cryptix.CertiFRI.P3.Digest64)
    (circuits : Array KeyCircuit)
    (prepCommit : Option Cryptix.CertiFRI.P3.Digest64)
    (prepIndices : Array (Option Nat)) : ByteArray :=
  let commitBytes : List UInt8 :=
    match prepCommit with
    | none => encU8 0
    | some root => encU8 1 ++ encU16 1 ++ root.toBytes.data.toList
  let bytes : List UInt8 :=
    encU16 8 ++ encU16 v7ExtDegree ++ encU16 1
      ++ vkDigest64.toBytes.data.toList
      ++ encU16 p.logBlowup ++ encU16 p.capHeight ++ encU16 p.logFinalPolyLen
      ++ encU16 p.maxLogArity ++ encU16 p.numQueries ++ encU16 p.commitPowBits
      ++ encU16 p.queryPowBits ++ encU16 1
      ++ encU16 circuits.size
      ++ encMany encKeyCircuit circuits
      ++ commitBytes
      ++ encMany encPrepIndex prepIndices
  ⟨bytes.toArray⟩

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
  let mut used : Std.HashSet String := {}
  let mut selected : Array (String × List (Circuit.Chip F)) := #[]
  for (name, names) in groups do
    let names := (names.map physical.representative).dedup
    let chips := system.chips.filter fun c =>
      names.contains c.name && !used.contains c.name && !artifact.entries.contains c.name
    match chips with
    | [] => continue
    | [c] =>
      if name == c.name || c.sends.length + c.memory.length < 2 then continue
      used := used.insert c.name
      selected := selected.push (name, [c])
    | _ =>
      used := chips.foldl (init := used) fun s c => s.insert c.name
      selected := selected.push (name, chips)
  let packedOpt ← selected.toList.parMapM fun (name, chips) => do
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

/-- **The Pure Protocol `v7` key inputs of an exporter plan**, lowered with
`v7KeyParams.logBlowup = 3`, preprocessed tables padded to `v7MinHeight = 512`,
and segmented vectorized ROM circuits. -/
def ExportPlan.keyInputsV7 (p : ExportPlan Fp) : Except String KeyInputs := do
  let fixedMaps ← fixedMapsOf p.bytecode
  let romWidths := romWidthsOf p.bytecode (p.system.chips.any fun c => !c.memory.isEmpty)
  let functions := lowerPlanFunctionsOrdered (callableIdOf p.bytecode) p.plan
  let fixedRaw := lowerFixedTables (F := Fp) fixedMaps v7KeyParams.logBlowup
  let fixed := fixedRaw.map fun c =>
    if c.preprocessed.height == 0 then c
    else
      let h := max c.preprocessed.height v7MinHeight
      { c with
        preprocessed := { c.preprocessed with height := h }
        lookupGroupSize :=
          if Aiur.MultiStarkSpec.pairLookups c.mainWidth h v7KeyParams.logBlowup then 2 else 1 }
  let roms := lowerRomCircuitsWithLayout (F := Fp) romWidths true .vectorized
  pure {
    inputs := functions ++ fixed ++ roms
    tables := (fixedSourceOf ZMod.val p.bytecode).fixedTables v7MinHeight
  }

private inductive PrepMatSpec where
  | lde (h width : Nat) (colTasks : Array (Task (Array Cryptix.CertiFRI.P3.Goldilocks)))
  | bary (task : Task (Cryptix.CertiFRI.P3.FixedKeygen.RowsMatrix Cryptix.CertiFRI.P3.Goldilocks))

/-- Parallel variant of `FixedKeygen.fixedMats` spawning all column `cosetLde` computations
across all preprocessed tables via `Task.spawn` (bit-exact with `FixedKeygen.fixedMats`). -/
private def fixedMatsPar {D : Type}
    (sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks D)
    (T : Cryptix.CertiFRI.P3.FixedKeygen.FixedTrace Cryptix.CertiFRI.P3.Goldilocks) :
    List (Cryptix.CertiFRI.P3.FixedKeygen.RowsMatrix Cryptix.CertiFRI.P3.Goldilocks) :=
  let lb := sys.fri.logBlowup
  let specs : List PrepMatSpec :=
    (List.range sys.circuits.size).filterMap fun ci =>
      if (sys.preprocessedIndices.getD ci none).isNone then none
      else
        let width := (sys.circuits.getD ci default).preprocessedWidth
        let k := Cryptix.CertiFRI.P3.FixedKeygen.fixedLog T ci
        let h := k + lb
        if h ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity (F := Cryptix.CertiFRI.P3.Goldilocks) then
          let twInv := Cryptix.CertiFRI.P3.FixedKeygen.powers
            (Cryptix.CertiFRI.TwoAdicOps.twoAdicGenerator (F := Cryptix.CertiFRI.P3.Goldilocks) k)⁻¹
            (2 ^ k)
          let twFwd := Cryptix.CertiFRI.P3.FixedKeygen.powers
            (Cryptix.CertiFRI.TwoAdicOps.twoAdicGenerator (F := Cryptix.CertiFRI.P3.Goldilocks) h)
            (2 ^ h)
          let shiftPows := Cryptix.CertiFRI.P3.FixedKeygen.powers
            (Cryptix.CertiFRI.TwoAdicOps.cosetShift (F := Cryptix.CertiFRI.P3.Goldilocks))
            (2 ^ k)
          let nInv :=
            (Cryptix.CertiFRI.fieldOfNat (F := Cryptix.CertiFRI.P3.Goldilocks) (2 ^ k))⁻¹
          let rows := Cryptix.CertiFRI.P3.FixedKeygen.fixedRows T ci
          let colTasks := Array.ofFn (n := width) fun c =>
            Task.spawn (prio := .default) fun _ =>
              Cryptix.CertiFRI.P3.FixedKeygen.cosetLde k lb twInv twFwd shiftPows nInv
                (Array.ofFn (n := 2 ^ k) fun r => (rows.getD r.val #[]).getD c.val 0)
          some (.lde h width colTasks)
        else
          some (.bary (Task.spawn (prio := .default) fun _ =>
            Cryptix.CertiFRI.P3.FixedKeygen.baryMatrix lb T ci width))
  specs.map fun
    | .lde h width colTasks =>
      let cols := colTasks.map (·.get)
      { logHeight := h
        width := width
        row := fun j =>
          let rev := Cryptix.CertiFRI.reverseBitsLen j h
          Array.ofFn fun c : Fin width => (cols.getD c.val #[]).getD rev 0 }
    | .bary t => t.get

/-- Parallel variant of `FixedKeygen.root` spawning up to 64 top-level `Tree.nodeFrom`
subtrees via `Task.spawn` and reducing the upper levels with `Tree.injectAt` (bit-exact
with `FixedKeygen.root`). -/
private def rootPar {T D : Type} [Inhabited D]
    (H : Cryptix.CertiFRI.MerkleHasher T D)
    (ms : List (Cryptix.CertiFRI.P3.FixedKeygen.RowsMatrix T)) : D :=
  let top := Cryptix.CertiFRI.Merkle.maxLogHeight (Cryptix.CertiFRI.P3.FixedKeygen.dims ms)
  let parDepth := min 6 top
  if parDepth == 0 then
    Cryptix.CertiFRI.P3.FixedKeygen.Tree.nodeFrom H ms top 0 0
  else
    let dist := top - parDepth
    let numSubtrees := 1 <<< parDepth
    let tasks := Array.ofFn (n := numSubtrees) fun j =>
      Task.spawn (prio := .default) fun _ =>
        Cryptix.CertiFRI.P3.FixedKeygen.Tree.nodeFrom H ms dist parDepth j.val
    let layer0 := tasks.map (·.get)
    reduceUp parDepth layer0
where
  reduceUp : Nat → Array D → D
    | 0, layer => layer.getD 0 default
    | h + 1, layer =>
      let n := 1 <<< h
      let next := Array.ofFn (n := n) fun j =>
        let l := layer.getD (2 * j.val) default
        let r := layer.getD (2 * j.val + 1) default
        Cryptix.CertiFRI.P3.FixedKeygen.Tree.injectAt H ms h j.val (H.compress l r)
      reduceUp h next

/-- Parallel variant of `FixedKeygen.fixedRootWith` (bit-exact with `FixedKeygen.fixedRootWith`). -/
private def fixedRootWithPar {D D' : Type} [Inhabited D']
    (H : Cryptix.CertiFRI.MerkleHasher Cryptix.CertiFRI.P3.Goldilocks D')
    (sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks D)
    (T : Cryptix.CertiFRI.P3.FixedKeygen.FixedTrace Cryptix.CertiFRI.P3.Goldilocks) : D' :=
  rootPar H (fixedMatsPar sys T)

/-- Encode Pure Protocol `v7` layout-8 verifying key bytes from `KeyInputs`
(zero Rust FFI; commits fixed tables with `Blake2b8Way.v7BaseHasher`). -/
def KeyInputs.v7KeyBytes (k : KeyInputs) : Except String ByteArray := do
  let csList ← Ix.Cert.MultiStark.KeyGraph.keyCircuitsOfPar Ix.Cert.MultiStark.FormalKey.toFelt
    v7KeyParams.logBlowup v7ExtDegree k.inputs
  let circuits := csList.toArray
  unless circuits.size > 0 && circuits.size < 65536 && circuits.all (·.wireOk) do
    throw "v7 key circuits fail wire limits"
  let some userMax := circuits.mapM (v7ValidateKeyCircuit v7KeyParams.logBlowup)
    | throw "v7 key circuit fails v7ValidateKeyCircuit"
  let prepIndices := Ix.Cert.MultiStark.FormalKey.prepIndices circuits
  let vkDigest64 :=
    Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7VerifyingKey.hashBytes
      (v7VkDigestPreimage circuits userMax)
  let fri : Cryptix.CertiFRI.FriParams := {
    logBlowup := v7KeyParams.logBlowup
    logFinalPolyLen := v7KeyParams.logFinalPolyLen
    maxLogArity := v7KeyParams.maxLogArity
    numQueries := v7KeyParams.numQueries
    commitPowBits := v7KeyParams.commitPowBits
    queryPowBits := v7KeyParams.queryPowBits
  }
  let prepCommit : Option Cryptix.CertiFRI.P3.Digest64 ←
    if prepIndices.any Option.isSome then
      let sys0 : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks
          Cryptix.CertiFRI.P3.Digest64 := {
        circuits := circuits.map v7KeyCircuitToCircuit
        preprocessedCommit := some default
        preprocessedIndices := prepIndices
        fri
        maxLogDegree := twoAdicity - v7KeyParams.logBlowup
      }
      let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys0 k.tables
      unless Ix.Cert.MultiStark.FixedTables.fixedTraceOkExec sys0 T do
        throw "v7 fixed trace shape check failed"
      pure (some (fixedRootWithPar Cryptix.Merkle.Blake2b8Way.v7BaseHasher sys0 T))
    else
      pure none
  let vkBytes := encodeV7KeyBytes v7KeyParams vkDigest64 circuits prepCommit prepIndices
  unless (Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vkBytes).isSome do
    throw "encoded v7 key failed V7PureVerifier.decodeV7Key roundtrip"
  pure vkBytes

/-! ## The certified programs -/

/-- The IxVM claim program's plan, as `IxVM_A.compilePackage` exports it. -/
def ixvmPlan : Except String (ExportPlan Fp) := do
  let entries := [IxVM_A.entry]
  let exported ← IxVM_A.source.exportExecution entries
  exportPlanOfSource IxVM_A.modulus IxVM_A.source entries exported IxVM_A.functionGroups

/-- The compact Pure Protocol `v7` recursive aggregation program's plan, as
`MultiStark.V7.compileAggregateV7Package` exports it. -/
def aggregationV7Plan : Except String (ExportPlan Fp) := do
  let prepared ← Modules.prepare MultiStark.V7.aggregateV7CompactProgram [MultiStark.aggregateV7Entry]
  let exported ← prepared.exportExecution
  exportPlanOfSource MultiStark.modulus prepared.environment.source prepared.entries exported
    MultiStark.aggregateV7FunctionGroups

/-- The recursive verifier's (`aggregate = false`) or the legacy aggregation program's plan, as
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
  | aggregationV7
  | verifier
  | aggregation
  deriving BEq, Repr, Inhabited

/-- The name of a program in the pin file. -/
def Program.name : Program → String
  | .ixvm => "ixvm-a"
  | .aggregationV7 => "aggregation-v7"
  | .verifier => "verifier"
  | .aggregation => "aggregation"

/-- The exporter's plan of a program from its source. -/
def Program.plan : Program → Except String (ExportPlan Fp)
  | .ixvm => ixvmPlan
  | .aggregationV7 => aggregationV7Plan
  | .verifier => multiStarkPlan false
  | .aggregation => multiStarkPlan true

/-- **The key inputs of a program from its source.** -/
def Program.keyInputs (p : Program) : Except String KeyInputs := do
  (← p.plan).keyInputs

/-- **The Pure Protocol `v7` verifying key bytes of a program**, computed in Lean from its source. -/
def Program.v7KeyBytes : Program → Except String (Array String × ByteArray)
  | .ixvm => do
    let k ← (← ixvmPlan).keyInputsV7
    pure ((k.inputs.map (·.name)).toArray, ← k.v7KeyBytes)
  | .aggregationV7 => do
    let k ← (← aggregationV7Plan).keyInputsV7
    pure ((k.inputs.map (·.name)).toArray, ← k.v7KeyBytes)
  | .verifier | .aggregation =>
    throw "Protocol v6 program retired in Ix 0.6.0; use Pure v7 (`ixvm-a` or `aggregation-v7`)"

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
  | .aggregationV7 =>
    throw "aggregation-v7 is a Pure Protocol v7 program; use Program.v7KeyBytes"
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
  let memberToGroup : Std.HashMap String (IGroup Fp) :=
    groups.foldl (init := {}) fun m g =>
      g.members.foldl (init := m) fun m mem =>
        if m.contains mem.name then m else m.insert mem.name g
  let mut emitted : Std.HashSet String := {}
  let mut functions : Array (CircuitInput Fp) := Array.mkEmpty chips.length
  let mut matchedVec : Std.HashSet String := {}
  for c in chips do
    match memberToGroup[c.name]? with
    | some g =>
      if !emitted.contains g.name then
        emitted := emitted.insert g.name
        functions := functions.push (igroupInput g)
    | none =>
      match vecMap[c.name]? with
      | some lanes =>
        unless lanes * (c.width + 1) < 65536 do
          throw s!"vectorized chip {c.name} ({lanes} lanes, width {c.width}) exceeds Protocol v6 u16 main_width limit"
        matchedVec := matchedVec.insert c.name
        functions := functions.push (ichipVectorizedInput callableId c lanes)
      | none =>
        functions := functions.push (ichipInput callableId c)
  unless matchedVec.size == vecMap.size do
    throw "unknown vectorized chip"
  let fixedMaps ← fixedMapsOf bc
  let romWidths := romWidthsOf bc (chips.any fun c => !c.memory.isEmpty)
  let inputs := functions.toList ++ lowerFixedTables (F := Fp) fixedMaps keyParams.logBlowup ++
    lowerRomCircuitsWithLayout (F := Fp) romWidths true .vectorized
  pure { inputs, tables := (fixedSourceOf ZMod.val bc).fixedTables }

open Aiur.Tiling.Ixa in
/-- **The Pure Protocol `v7` key inputs of a compiled package** (`.ixa`), lowered with
`v7KeyParams.logBlowup = 3`, preprocessed tables padded to `v7MinHeight = 512`, and
segmented vectorized ROM circuits (matching `crates/aiur/src/trace/stark/v7.rs`). -/
def ixaKeyInputsV7 (bytes : ByteArray) : Except String KeyInputs := do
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
  let memberToGroup : Std.HashMap String (IGroup Fp) :=
    groups.foldl (init := {}) fun m g =>
      g.members.foldl (init := m) fun m mem =>
        if m.contains mem.name then m else m.insert mem.name g
  let mut emitted : Std.HashSet String := {}
  let mut functions : Array (CircuitInput Fp) := Array.mkEmpty chips.length
  let mut matchedVec : Std.HashSet String := {}
  for c in chips do
    match memberToGroup[c.name]? with
    | some g =>
      if !emitted.contains g.name then
        emitted := emitted.insert g.name
        functions := functions.push (igroupInput g)
    | none =>
      match vecMap[c.name]? with
      | some lanes =>
        unless lanes * (c.width + 1) < 65536 do
          throw s!"vectorized chip {c.name} ({lanes} lanes, width {c.width}) exceeds u16 main_width limit"
        matchedVec := matchedVec.insert c.name
        functions := functions.push (ichipVectorizedInput callableId c lanes)
      | none =>
        functions := functions.push (ichipInput callableId c)
  unless matchedVec.size == vecMap.size do
    throw "unknown vectorized chip"
  let fixedMaps ← fixedMapsOf bc
  let romWidths := romWidthsOf bc (chips.any fun c => !c.memory.isEmpty)
  let fixedRaw := lowerFixedTables (F := Fp) fixedMaps v7KeyParams.logBlowup
  let fixed := fixedRaw.map fun c =>
    if c.preprocessed.height == 0 then c
    else
      let h := max c.preprocessed.height v7MinHeight
      { c with
        preprocessed := { c.preprocessed with height := h }
        lookupGroupSize :=
          if Aiur.MultiStarkSpec.pairLookups c.mainWidth h v7KeyParams.logBlowup then 2 else 1 }
  let inputs := functions.toList ++ fixed ++
    lowerRomCircuitsWithLayout (F := Fp) romWidths true .vectorized
  pure { inputs, tables := (fixedSourceOf ZMod.val bc).fixedTables v7MinHeight }

end Ix.FormalKeyLean
