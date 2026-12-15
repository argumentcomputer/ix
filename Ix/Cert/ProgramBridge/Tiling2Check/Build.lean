import Ix.Cert.ProgramBridge.OuterTiling2Link
import MultiStark.Export.TilingExport2
import MultiStark.Export.Tiling2Offsets

set_option autoImplicit false

/-! # A pure builder of the `LeanTiling2V1` export data

`tiling_export2` (`MultiStark/Export/TilingExport2.lean`, `run`) evaluates in `IO` the Booleans
that the tiling soundness theorems take as hypotheses, and discards them. This file computes the
same layout as a pure function of the program source and the exporter's configuration
(`ix-tiling-v2-input-2`), and keeps every Boolean as a field:

* `compileTiling2 source entries exported` compiles `source` at `entries` as the exporter's
  artifact is compiled (`Generic.specialize`, `compileOptimized {}`, `Physical.prepare`,
  `Trace.depthConfig`), certifies the plan of single chips (`checkPlanCertificate`,
  `Physical.Prepared.checkDepthPlan`), and writes and re-reads the package
  (`Trace.exportPreparedPlanWithEncoding`, `Artifact.putPackageWithEncoding`,
  `Ixa.decodeChecked`). The result `Tiling2Compiled source entries` keeps the equations, so
  `Claims.chips_of_export` and `Claims.ExportedIds` apply to it.
* `buildTiling2Core source entries input exported` lays the chips out as `run` does on an
  `ix-tiling-v2-input-2` file in compact mode with or without wide units: the narrow units by
  `Periodic.lowerCircuit` of `Bridge.lower`, the wide units numbered after the narrow instances,
  the carriers the exporter's own `chooseCarriers` selects, the compact tables of the called map
  claims and of the ROM capacities, and the exporter's closed-form `bound`. The result
  `Tiling2Core source entries` has one field per accepted check.
* The theorems of `namespace Tiling2Core` turn the fields into the hypotheses of the link
  structures `OuterTiling2MixedLink` / `OuterTiling2SingleLink` that do not mention the verifying
  key, in the shapes of `Tiling2ExportBase`.

Two hypotheses are kept in the form that holds for the shipped fixed-hop programs, not in the form
of `Tiling2ExportBase` at `720d9c535d`:

* the depth certificate is `Physical.Prepared.DepthCertified` (`Tiling2Core.depthCertified`), which
  is what `Trace.depthConfig` and `checkDepthPlan` establish; the strict `Depth.Certified` is false
  for those programs;
* the enable check is `checkEnables bound c = true ∨ checkChipEnables c = true` for every chip of
  the plan (`Tiling2Core.enablesFast`); `checkEnables bound` alone rejects eight of their chips.

The layout is computed on the source chips (`Circuit.Chip`), the form the theorems speak about.
The exporter computes it on the written chips of the package (`Ixa.IChip`); the two agree by
`Claims.chips_of_export`, `IChip.lower_ofChip`, `IChip.checkEnables_ofChip` and
`checkMixedI_ofUnit`.

Sorry-free; axioms within `[propext, Classical.choice, Quot.sound]`.
-/

namespace Ix.Cert.ProgramBridge

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Ix.Cert.MultiStark (Fp)
open Aiur.Tiling hiding Circuit Lookup System
open Aiur.Tiling.Bridge (encode unitCircuit unitOk checkEnables checkChipEnables)
open Aiur.Tiling.Ixa (IChip)

/-- The Goldilocks modulus of the exported programs. -/
abbrev t2Modulus : Nat := Aiur.Library.U32.Goldilocks.modulus

/-- The exporter's scalar encoding (`TilingExport2.toNat`). -/
abbrev t2ν : Fp → Nat := fun x => x.val

/-- The plan has no groups, so its callable numbering for groups is never read. -/
abbrev t2Id : String → Except String Nat := fun _ => .ok 0

local instance : Hashable Fp := ⟨fun x => hash x.val⟩

/-! ## The configuration -/

/-- One entry of `circuits` or `wide` of an `ix-tiling-v2-input-2` file: a chip of the artifact,
by name or by index, and its capacity; for `circuits`, whether it is unrolled and in how many
stages. Field names are the JSON keys. -/
structure Tiling2ChipInput where
  chip : Option String := none
  chip_index : Option Nat := none
  cap : Nat
  unroll : Bool := false
  stages : Nat := 0
  /-- For a `wide` entry only: the unit's row count, i.e. the height of its circuit in the key
  (the keygen pads a wide circuit to a power of two, `tiling2_backend.rs:4028`, and writes the
  row id `key_base + r` on every row, `:3866`); `none` means `cap`. Receive keys still advance by
  `cap`. Not a key of the exporter's input file; `Tiling2Input.withKeyRows` sets it. -/
  rows : Option Nat := none
  deriving Repr, Inhabited

/-- The configuration of `tiling_export2` (`ix-tiling-v2-input-2`). Field names are the JSON
keys. The artifact path and digest are not read: the builder compiles the source. -/
structure Tiling2Input where
  width : Nat
  shards : Nat
  entry : Option String := none
  circuits : List Tiling2ChipInput
  rom : List (Nat × Nat)
  wide : List Tiling2ChipInput := []
  deriving Repr, Inhabited

def Tiling2ChipInput.ofJson (j : Lean.Json) : Except String Tiling2ChipInput := do
  let chip := (j.getObjValAs? String "chip").toOption
  let chip_index := (j.getObjValAs? Nat "chip_index").toOption
  let cap ← (← j.getObjVal? "cap").getNat?
  let unroll := (j.getObjValAs? Bool "unroll").toOption.getD false
  let stages ← if unroll then do (← j.getObjVal? "stages").getNat? else pure 0
  return { chip, chip_index, cap, unroll, stages }

/-- Reads the keys `readInput2` reads, except `artifact` and `artifact_blake3`. -/
def Tiling2Input.ofJson (j : Lean.Json) : Except String Tiling2Input := do
  let fmt ← (← j.getObjVal? "format").getStr?
  unless fmt == "ix-tiling-v2-input-2" do throw s!"unexpected input format {fmt}"
  let width ← (← j.getObjVal? "width").getNat?
  let shards ← (← j.getObjVal? "shards").getNat?
  let circuits ← (← (← j.getObjVal? "circuits").getArr?).toList.mapM Tiling2ChipInput.ofJson
  let rom ← (← (← j.getObjVal? "rom").getArr?).toList.mapM fun e => do
    let a ← e.getArr?
    match a[0]?, a[1]? with
    | some w, some c => return (← w.getNat?, ← c.getNat?)
    | _, _ => throw "a rom entry is not a pair"
  let wide ← match j.getObjVal? "wide" with
    | .ok wj => do (← wj.getArr?).toList.mapM Tiling2ChipInput.ofJson
    | .error _ => pure []
  let entry := (j.getObjValAs? String "entry").toOption
  return { width, shards, entry, circuits, rom, wide }

/-- The input with every wide unit's row count read off a key: unit `t` is circuit
`shards + t` of the key (shards, then wide units, then tables), so its rows are `H (shards + t)`,
`H` the key's fixed heights (`tiling2KeyHeight sys`). -/
def Tiling2Input.withKeyRows (input : Tiling2Input) (H : Nat → Nat) : Tiling2Input :=
  { input with wide := input.wide.zipIdx.map fun (x, t) => { x with rows := some (H (input.shards + t)) } }

/-! ## Compiling and exporting -/

/-- **The compilation of `source` at `entries` with its package**: the artifacts, the depth
configuration of `Trace.depthConfig`, the two accepted plan checks for the plan of single chips,
and the package written and read back. -/
structure Tiling2Compiled (source : Generic.Source Fp) (entries : List String) where
  specialized : Generic.Specialized source entries
  compiled : GenericArtifact specialized
  prepared : Physical.Prepared compiled.artifact
  cfg : Depth.Config
  measures : Depth.Structural.Plan
  hcfg : Trace.depthConfig t2Modulus compiled.inlined.program prepared = .ok (cfg, measures)
  planChecked : checkPlanCertificate (Depth.system cfg prepared.system)
    (Depth.system cfg prepared.system).chips ([] : List (Grouping.Packed Fp t2Id)) = true
  depthChecked : prepared.checkDepthPlan compiled.inlined.program cfg measures
    (⟨(Depth.system cfg prepared.system).chips, [], checkPlanCertificate_sound planChecked⟩ :
      Grouping.Plan (Depth.system cfg prepared.system) t2Id) = true
  /-- The execution export the package is written from. -/
  exported : Execution.Export Fp
  exported' : Execution.Export Fp
  trace : ByteArray
  /-- The package bytes (the `.ixa` file). -/
  ixa : ByteArray
  pkg : Ixa.Package Fp
  hexport : Trace.exportPreparedPlanWithEncoding .narrow t2Modulus ZMod.val
    compiled.inlined.program compiled.artifact prepared exported [] none = .ok (exported', trace)
  hwritten : Ixon.run (Artifact.putPackageWithEncoding .narrow exported' t2Modulus ZMod.val
    (some trace)) = .ok ixa
  hdecoded : Ixa.decodeChecked t2Modulus ZMod.val ixa = .ok pkg

namespace Tiling2Compiled

variable {source : Generic.Source Fp} {entries : List String}

/-- The depth system the chips are laid out from. -/
def system (C : Tiling2Compiled source entries) : Circuit.System Fp :=
  Depth.system C.cfg C.prepared.system

/-- The plan: every chip of the depth system single, no groups. -/
def plan (C : Tiling2Compiled source entries) : Grouping.Plan C.system t2Id :=
  ⟨C.system.chips, [], checkPlanCertificate_sound C.planChecked⟩

theorem safety (C : Tiling2Compiled source entries) :
    Physical.Prepared.DepthCertified C.compiled C.prepared C.cfg ∧ C.cfg.bits ≤ 24 ∧
      C.plan.WellFormedActivation :=
  Physical.Prepared.checkDepthPlan_sound C.depthChecked

/-- The callable numbering of the package. -/
def callables (C : Tiling2Compiled source entries) : List String := C.pkg.callables.toList

def idOf (C : Tiling2Compiled source entries) : String → Nat := C.callables.idxOf

/-- The package's chips are the written forms of the depth system's chips, in order
(`Claims.chips_of_export`): chip `i` of the configuration is chip `i` of the plan. -/
theorem chips (C : Tiling2Compiled source entries) :
    C.pkg.chips.toList = C.system.chips.map IChip.ofChip :=
  Aiur.Tiling.Claims.chips_of_export (Aiur.Tiling.Claims.zmod_val_encodes t2Modulus).1
    (Aiur.Tiling.Claims.zmod_val_encodes t2Modulus).2 C.hcfg C.hexport C.hwritten C.hdecoded

/-- `eids` of `Tiling2RootSpec`, from the package check on the root's channel. -/
theorem exportedIds (C : Tiling2Compiled source entries) {bound : Nat} {root : Message Fp}
    (h : C.pkg.checkIds bound root.channel = true) :
    Aiur.Tiling.Claims.ExportedIds C.compiled C.prepared C.cfg C.callables bound root :=
  ⟨.narrow, t2Modulus, ZMod.val, C.measures, C.exported, C.exported', [], none, C.trace, C.ixa,
    C.pkg, (Aiur.Tiling.Claims.zmod_val_encodes t2Modulus).1,
    (Aiur.Tiling.Claims.zmod_val_encodes t2Modulus).2, C.hcfg, C.hexport, C.hwritten, C.hdecoded,
    rfl, h⟩

end Tiling2Compiled

/-- Compile `source` at `entries` and write its package from the execution export `exported`.
Fails closed unless both plan checks accept and the package reads back. -/
def compileTiling2 (source : Generic.Source Fp) (entries : List String)
    (exported : Execution.Export Fp) : Except String (Tiling2Compiled source entries) := do
  let specialized ← Generic.specialize source entries
  let compiled ← specialized.compileOptimized {}
  let prepared ← Physical.prepare compiled.artifact
  match hcfg : Trace.depthConfig t2Modulus compiled.inlined.program prepared with
  | .error e => throw e
  | .ok (cfg, measures) =>
    if hPlan : checkPlanCertificate (Depth.system cfg prepared.system)
        (Depth.system cfg prepared.system).chips ([] : List (Grouping.Packed Fp t2Id)) = true then
      if hDepth : prepared.checkDepthPlan compiled.inlined.program cfg measures
          (⟨(Depth.system cfg prepared.system).chips, [], checkPlanCertificate_sound hPlan⟩ :
            Grouping.Plan (Depth.system cfg prepared.system) t2Id) = true then
        match hexport : Trace.exportPreparedPlanWithEncoding .narrow t2Modulus ZMod.val
            compiled.inlined.program compiled.artifact prepared exported [] none with
        | .error e => throw e
        | .ok (exported', trace) =>
          match hwritten : Ixon.run (Artifact.putPackageWithEncoding .narrow exported' t2Modulus
              ZMod.val (some trace)) with
          | .error e => throw e
          | .ok ixa =>
            match hdecoded : Ixa.decodeChecked t2Modulus ZMod.val ixa with
            | .error e => throw e
            | .ok pkg =>
              return { specialized, compiled, prepared, cfg, measures, hcfg, planChecked := hPlan,
                       depthChecked := hDepth, exported, exported', trace, ixa, pkg, hexport,
                       hwritten, hdecoded }
      else throw "compileTiling2: Physical.Prepared.checkDepthPlan failed"
    else throw "compileTiling2: checkPlanCertificate failed"

/-! ## Laying out the chips -/

/-- A chip of the plan laid out narrow, with its accepted unit checks. -/
structure LaidUnit (singles : List (Chip Fp)) (idOf : String → Nat) where
  /-- The chip's index among the plan's chips (and the package's). -/
  index : Nat
  chip : Chip Fp
  mem : chip ∈ singles
  unroll : Option (Aiur.Tiling.Unroll Fp)
  unitOk : unitOk idOf (chip, unroll) = true
  template : Periodic.Template2 Fp
  /-- The merge groups `lower2` returns. -/
  groups : List (List Nat)
  merged : (unitCircuit idOf (chip, unroll)).checkMerge groups = true
  cap : Nat

namespace LaidUnit

variable {singles : List (Chip Fp)} {idOf : String → Nat}

def unit (x : LaidUnit singles idOf) : Chip Fp × Option (Aiur.Tiling.Unroll Fp) := (x.chip, x.unroll)

/-- The circuit the template is checked against: the unit's circuit with merged lookups. -/
def circuit (x : LaidUnit singles idOf) : Aiur.Tiling.Circuit Fp :=
  (unitCircuit idOf x.unit).mergeBy x.groups

end LaidUnit

/-- Lay out chip `i` of `singles` with capacity `cap`, as `run` does: `Bridge.lower`, the checked
`compressUnroll` if asked, `lowerCircuit`. Additionally evaluates `Circuit.checkMerge` on the
groups, which `run` does not. -/
def layUnit (W : Nat) (singles : List (Chip Fp)) (idOf : String → Nat) (i cap : Nat)
    (unroll : Bool) (stages : Nat) : Except String (LaidUnit singles idOf) :=
  if h : i < singles.length then
    let c := singles[i]
    let C := Bridge.lower idOf c
    match (if unroll then (Periodic.compressUnroll C (idOf c.name) stages).map some else .ok none) with
    | .error e => .error s!"circuit {c.name}: {e}"
    | .ok U =>
      if hU : unitOk idOf (c, U) = true then
        match Periodic.lowerCircuit W C U with
        | .error e => .error s!"circuit {c.name}: {e}"
        | .ok (T, _, g) =>
          if hM : (unitCircuit idOf (c, U)).checkMerge g = true then
            .ok ⟨i, c, List.getElem_mem h, U, hU, T, g, hM, cap⟩
          else .error s!"circuit {c.name}: checkMerge rejects the lookup groups"
      else .error s!"circuit {c.name}: unrolling is not a checked self-call chain"
  else .error s!"no chip {i} in the plan"

/-- A chip of the plan laid out wide. -/
structure LaidWide (singles : List (Chip Fp)) where
  index : Nat
  unit : Periodic.WideUnit Fp
  mem : unit.chip ∈ singles

/-- The wide units of `(index, cap, rows)`: unit `t` has `rows` rows and key base `kb` plus the
caps of the units before it (the exporter's `key_base`). Rows past `cap` are the key's padding;
they are rows of the same chip on the same channel, and `checkMixed` asks only that receive keys
be distinct per channel. -/
def layWide (singles : List (Chip Fp)) : Nat → List (Nat × Nat × Nat) →
    Except String (List (LaidWide singles))
  | _, [] => .ok []
  | kb, (i, cap, rows) :: rest =>
    if h : i < singles.length then
      match layWide singles (kb + cap) rest with
      | .ok tail => .ok (⟨i, ⟨singles[i], kb, rows⟩, List.getElem_mem h⟩ :: tail)
      | .error e => .error e
    else .error s!"no chip {i} in the plan"

/-- The index of a configured chip among `names` (the package's chips): by name (the last chip of
that name, as the exporter's name table), else by index. -/
def resolveChip (names : List String) (x : Tiling2ChipInput) : Except String Nat :=
  match x.chip, x.chip_index with
  | some name, _ =>
      match (names.zipIdx.filter (·.1 == name)).getLast? with
      | some (_, i) => .ok i
      | none => .error s!"no chip {name} in the artifact"
  | none, some i => if i < names.length then .ok i else .error s!"no chip {i} in the artifact"
  | none, none => .error "a circuit names no chip"

section Raw

variable {singles : List (Chip Fp)} {idOf : String → Nat}

/-- The laid-out units of all shards, shard by shard. -/
def t2Flat (shards : Nat) (laid : List (LaidUnit singles idOf)) : List (LaidUnit singles idOf) :=
  (List.replicate shards laid).flatten

def t2Units (shards : Nat) (laid : List (LaidUnit singles idOf)) :
    List (Chip Fp × Option (Aiur.Tiling.Unroll Fp)) :=
  (t2Flat shards laid).map (·.unit)

def t2Groups (shards : Nat) (laid : List (LaidUnit singles idOf)) : List (List (List Nat)) :=
  (t2Flat shards laid).map (·.groups)

/-- One shard's layout. -/
def t2Layout (laid : List (LaidUnit singles idOf)) : Periodic.Layout Fp :=
  ⟨laid.map (·.circuit), laid.map (·.template), laid.map (·.cap)⟩

/-- The sharded system: `shards` copies of the layout, buses derived from the templates. -/
def t2S (W shards : Nat) (laid : List (LaidUnit singles idOf)) : Periodic.Sharded Fp where
  width := W
  shards := List.replicate shards (t2Layout laid)
  buses := Periodic.busesOf t2ν (laid.map (·.template))

/-- The compact tables: the map claims keyed after the shards' instances, and the ROMs. -/
def t2Tables (W shards : Nat) (laid : List (LaidUnit singles idOf)) (tuples : List (List Fp))
    (rom : List (Nat × Nat)) : List (Periodic.Compact Fp) :=
  [Periodic.Compact.ofMaps W tuples (shards * (laid.map (·.cap)).sum), Periodic.Compact.ofRoms W rom]

/-- The exporter's `bound`: one more than the largest of its closed-form size bounds
(`codes`, `labels`, `shadow`, `instances`, `parts`, `lookups`; `keys` is `0` in compact mode). -/
def t2Bound (W shards : Nat) (laid : List (LaidUnit singles idOf))
    (wideUnits : List (Periodic.WideUnit Fp)) (tables : List (Periodic.Compact Fp)) : Nat :=
  let S := t2S W shards laid
  let ts := laid.map (·.template)
  let caps := laid.map (·.cap)
  let keysPer := ((ts.zip caps).map fun (T, c) => c * T.slots.length).sum
  let places := ((ts.zip caps).map fun (T, c) => c * T.rows.length).sum
  let idsPer := caps.sum
  let lookupParts := shards * (laid.map fun x => x.cap * x.circuit.lookups.length).sum
  let wideLookups := shards * (laid.map fun x =>
    x.cap * (x.unroll.map (·.bodies.length)).getD 1 * (Bridge.lower idOf x.chip).lookups.length).sum
  let tableRows := (tables.map (·.parts.length)).sum
  let wideI := wideUnits.map Periodic.IWideUnit.ofUnit
  let bounds : List Nat := [
    (S.buses.map (·.2.1)).foldl max 0 + 1,
    Periodic.copyKey (shards * (keysPer + 1)) + 1,
    keysPer + 1 + places * W,
    shards * idsPer,
    0,
    lookupParts + 1 + tableRows + 1 + TilingExport2.mixedPartCountI wideI,
    max (lookupParts + 16 * shards * idsPer) wideLookups + 1 + TilingExport2.mixedLookupsI wideI]
  bounds.foldl max 0 + 1

/-- The Booleans `run` evaluates that no link field needs: the package-side forms of facts the
core holds on the source chips, and layout sanity. `chips` are the package indices of the narrow
units and carriers, `wide` those of the wide units. -/
def t2ExporterChecks (pkg : Ixa.Package Fp) (W bound : Nat) (entry : String) (chips wide : List Nat)
    (rom : List (Nat × Nat)) (S : Periodic.Sharded Fp) : Bool :=
  decide (pkg.limbs.sum ≤ 24) &&
    (wide.all fun i => !chips.contains i) && decide wide.Nodup &&
    (((chips ++ wide).flatMap fun i => (pkg.chips[i]!).memory.map (·.values.length)).all fun w =>
      rom.any (·.1 == w)) &&
    ((chips ++ wide).all fun i =>
      (pkg.chips[i]!).checkEnables bound || TilingExport2.checkIChipFast (pkg.chips[i]!)) &&
    decide pkg.callables.toList.Nodup && pkg.checkRanges && pkg.checkEntryPlain entry &&
    (match pkg.chips.findRev? (·.name == entry) with
      | some x =>
        let request : List Fp := (Bridge.CALL : Fp) :: (pkg.idOf entry : Fp) ::
          List.replicate (x.inputs.length + x.output.length) 0
        (Part.request W request).checkRequest S.system request &&
          S.checkRequest2 (Part.request W request)
      | none => false)

end Raw

/-! ## The core -/

/-- **The export data of a `LeanTiling2V1` hop, with every accepted check.** Data: the
compilation with its package, the configuration, the laid-out narrow units (carriers last), the
wide units and the map-claim tuples. Every other field is a check the builder evaluated. -/
structure Tiling2Core (source : Generic.Source Fp) (entries : List String) where
  input : Tiling2Input
  compiled : Tiling2Compiled source entries
  /-- The entry chip's name: the root's channel. -/
  entry : String
  laid : List (LaidUnit compiled.system.chips compiled.idOf)
  wideLaid : List (LaidWide compiled.system.chips)
  tuples : List (List Fp)
  tuplesIn : ∀ t ∈ tuples, t ∈ compiled.system.mapClaims.map (encode compiled.idOf)
  ok : (t2S input.width input.shards laid).check = true
  tablesOk : Periodic.checkTables (t2S input.width input.shards laid) t2ν
    (t2Tables input.width input.shards laid tuples input.rom) = true
  wideOk : Periodic.checkMixed (t2S input.width input.shards laid) compiled.idOf t2ν
    (t2Tables input.width input.shards laid tuples input.rom) (wideLaid.map (·.unit)) = true
  bound : Nat
  /-- `bound` is the exporter's. -/
  hboundEq : bound = t2Bound input.width input.shards laid (wideLaid.map (·.unit))
    (t2Tables input.width input.shards laid tuples input.rom)
  hbound : bound ≤ 2 ^ 63
  tags : 3 < bound
  codesOk : ((t2S input.width input.shards laid).buses.all fun e => decide (e.2.1 < bound)) = true
  labelsOk : Periodic.copyKey (t2S input.width input.shards laid).labelCount < bound
  shadowOk : (t2S input.width input.shards laid).shadowBoundOk bound = true
  ids : (t2S input.width input.shards laid).system.instances ≤ bound
  capacity : Aiur.Tiling.Bridge.capacityRowsU (t2Units input.shards laid)
    (t2S input.width input.shards laid).system + Periodic.mixedRows (wideLaid.map (·.unit)) ≤ 2 ^ 39
  lookups : Aiur.Tiling.Bridge.capacityLookupsU (t2Units input.shards laid)
    (t2S input.width input.shards laid).system + Periodic.mixedLookups (wideLaid.map (·.unit)) < bound
  partsOk : (t2S input.width input.shards laid).system.lookupPartCount + 1 +
    ((t2Tables input.width input.shards laid tuples input.rom).map (·.parts.length)).sum +
    Periodic.mixedPartCount (wideLaid.map (·.unit)) < bound
  /-- Every chip of the plan passes one of the two enable checks. -/
  enablesOk : (compiled.system.chips.all fun c => checkEnables bound c || checkChipEnables c) = true
  /-- `Package.checkIds` at the entry. -/
  idsOk : compiled.pkg.checkIds bound entry = true
  entryIn : entry ∈ entries
  outside : entry ∉ compiled.cfg.names
  entryPlain : compiled.cfg.recursive entry = false
  /-- The remaining Booleans of `run`. -/
  exporterOk : t2ExporterChecks compiled.pkg input.width bound entry (laid.map (·.index))
    (wideLaid.map (·.index)) input.rom (t2S input.width input.shards laid) = true

/-- The channels the chips `idx` of the package send on. -/
def t2Called (pkg : Ixa.Package Fp) (idx : List Nat) : Std.HashSet String :=
  idx.foldl (fun s i => (pkg.chips[i]!).sends.foldl (fun s y => s.insert y.channel) s) {}

/-- The claims of the maps the chips `idx` of the package call, encoded, in the depth system's
order. -/
def t2Tuples {source : Generic.Source Fp} {entries : List String}
    (C : Tiling2Compiled source entries) (idx : List Nat) : List (List Fp) :=
  let called := t2Called C.pkg idx
  (C.system.mapClaims.filter fun m => called.contains m.channel).map (encode C.idOf)

theorem t2Tuples_mem {source : Generic.Source Fp} {entries : List String}
    (C : Tiling2Compiled source entries) (idx : List Nat) :
    ∀ t ∈ t2Tuples C idx, t ∈ C.system.mapClaims.map (encode C.idOf) := by
  intro t ht
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
  exact List.mem_map_of_mem (List.mem_of_mem_filter hm)

/-- The checks on a layout: the core of `laid`, `wideLaid` and the map-claim `tuples` over the
compilation `C` at `bound`, if every check accepts. -/
def tiling2CoreOfLayout {source : Generic.Source Fp} {entries : List String} (input : Tiling2Input)
    (C : Tiling2Compiled source entries) (entry : String)
    (laid : List (LaidUnit C.system.chips C.idOf)) (wideLaid : List (LaidWide C.system.chips))
    (tuples : List (List Fp))
    (tuplesIn : ∀ t ∈ tuples, t ∈ C.system.mapClaims.map (encode C.idOf)) (bound : Nat)
    (hboundEq : bound = t2Bound input.width input.shards laid (wideLaid.map (·.unit))
      (t2Tables input.width input.shards laid tuples input.rom)) :
    Except String (Tiling2Core source entries) :=
  if ok : (t2S input.width input.shards laid).check = true then
  if tablesOk : Periodic.checkTables (t2S input.width input.shards laid) t2ν
      (t2Tables input.width input.shards laid tuples input.rom) = true then
  if wideOk : Periodic.checkMixed (t2S input.width input.shards laid) C.idOf t2ν
      (t2Tables input.width input.shards laid tuples input.rom) (wideLaid.map (·.unit)) = true then
  if hbound : bound ≤ 2 ^ 63 then
  if tags : 3 < bound then
  if codesOk : ((t2S input.width input.shards laid).buses.all fun e => decide (e.2.1 < bound)) = true then
  if labelsOk : Periodic.copyKey (t2S input.width input.shards laid).labelCount < bound then
  if shadowOk : (t2S input.width input.shards laid).shadowBoundOk bound = true then
  if ids : (t2S input.width input.shards laid).system.instances ≤ bound then
  if capacity : Aiur.Tiling.Bridge.capacityRowsU (t2Units input.shards laid)
      (t2S input.width input.shards laid).system + Periodic.mixedRows (wideLaid.map (·.unit)) ≤ 2 ^ 39 then
  if lookups : Aiur.Tiling.Bridge.capacityLookupsU (t2Units input.shards laid)
      (t2S input.width input.shards laid).system + Periodic.mixedLookups (wideLaid.map (·.unit)) < bound then
  if partsOk : (t2S input.width input.shards laid).system.lookupPartCount + 1 +
      ((t2Tables input.width input.shards laid tuples input.rom).map (·.parts.length)).sum +
      Periodic.mixedPartCount (wideLaid.map (·.unit)) < bound then
  if enablesOk : (C.system.chips.all fun c => checkEnables bound c || checkChipEnables c) = true then
  if idsOk : C.pkg.checkIds bound entry = true then
  if entryIn : entry ∈ entries then
  if outside : entry ∉ C.cfg.names then
  if entryPlain : C.cfg.recursive entry = false then
  if exporterOk : t2ExporterChecks C.pkg input.width bound entry (laid.map (·.index))
      (wideLaid.map (·.index)) input.rom (t2S input.width input.shards laid) = true then
    .ok { input, compiled := C, entry, laid, wideLaid, tuples, tuplesIn, ok, tablesOk, wideOk,
          bound, hboundEq, hbound, tags, codesOk, labelsOk, shadowOk, ids, capacity,
          lookups, partsOk, enablesOk, idsOk, entryIn, outside, entryPlain, exporterOk }
  else .error "buildTiling2Core: a package-side check of the exporter fails"
  else .error s!"buildTiling2Core: the entry {entry} is recursive"
  else .error s!"buildTiling2Core: the entry {entry} is a depth range map"
  else .error s!"buildTiling2Core: {entry} is not an entry of the compilation"
  else .error "buildTiling2Core: a channel is not a callable, or there are more callables than the bound"
  else .error "buildTiling2Core: a chip passes neither checkEnables nor checkChipEnables"
  else .error "buildTiling2Core: the parts exceed the bound"
  else .error "buildTiling2Core: the lookups exceed the bound"
  else .error "buildTiling2Core: the chip rows exceed 2^39"
  else .error "buildTiling2Core: the instances exceed the bound"
  else .error "buildTiling2Core: a shard's shadow bound exceeds the bound"
  else .error "buildTiling2Core: the copy labels exceed the bound"
  else .error "buildTiling2Core: a bus code exceeds the bound"
  else .error "buildTiling2Core: the bound does not exceed 3"
  else .error "buildTiling2Core: the bound exceeds 2^63"
  else .error "buildTiling2Core: checkMixed rejects the wide units"
  else .error "buildTiling2Core: checkTables rejects the compact tables"
  else .error "buildTiling2Core: Sharded.check rejects the layout"

/-- **The pure builder.** Lays out `input` over the compilation of `source` at `entries`, with the
package written from `exported`, and returns the core if every check accepts. The map-claim tuples
are the claims of the maps the laid-out chips call (`t2Tuples`); the bound is the exporter's
(`t2Bound`). -/
def buildTiling2CoreFrom (source : Generic.Source Fp) (entries : List String) (input : Tiling2Input)
    (exported : Execution.Export Fp) : Except String (Tiling2Core source entries) := do
  let C ← compileTiling2 source entries exported
  let names := C.pkg.chips.toList.map (·.name)
  -- Narrow units, in configuration order.
  let narrow ← input.circuits.mapM fun x => do
    let i ← resolveChip names x
    layUnit input.width C.system.chips C.idOf i x.cap x.unroll x.stages
  -- Wide units: ids after the narrow ones.
  let wideIx ← input.wide.mapM fun x => do return (← resolveChip names x, x.cap, x.rows.getD x.cap)
  let wideLaid ← layWide C.system.chips (input.shards * (narrow.map (·.cap)).sum) wideIx
  -- Carriers for the wide units' channels, as the exporter chooses them.
  let carriers ← if wideIx.isEmpty then pure [] else do
    let wideIdx : Std.HashSet Nat := wideIx.foldl (fun s x => s.insert x.1) {}
    let laidIdx : Std.HashSet Nat := narrow.foldl (fun s x => s.insert x.index) {}
    let cs ← TilingExport2.chooseCarriers t2Modulus input.width C.pkg
      ((wideLaid.map (·.unit)).map Periodic.IWideUnit.ofUnit) wideIdx laidIdx (narrow.map (·.template))
    cs.toList.mapM fun c => layUnit input.width C.system.chips C.idOf c.1 0 false 0
  let laid := narrow ++ carriers
  let entry ← match input.entry with
    | some e => pure e
    | none => match narrow.head? with
      | some x => pure (names.getD x.index "")
      | none => throw "no circuits"
  tiling2CoreOfLayout input C entry laid wideLaid
    (t2Tuples C (laid.map (·.index) ++ wideLaid.map (·.index))) (t2Tuples_mem C _) _ rfl

/-- The builder with the execution export of the source itself (`Source.exportExecution`). -/
def buildTiling2Core (source : Generic.Source Fp) (entries : List String) (input : Tiling2Input) :
    Except String (Tiling2Core source entries) := do
  buildTiling2CoreFrom source entries input (← source.exportExecution entries)

/-! ## What the fields give -/

private theorem zipWith_map_map {α β γ δ : Type} (f : β → γ → δ) (g : α → β) (h : α → γ)
    (l : List α) : List.zipWith f (l.map g) (l.map h) = l.map fun x => f (g x) (h x) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem flatten_replicate_map {α β : Type} (f : α → β) (l : List α) (n : Nat) :
    (List.replicate n (l.map f)).flatten = ((List.replicate n l).flatten).map f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.replicate_succ, List.flatten_cons, List.map_append, ih]

namespace Tiling2Core

variable {source : Generic.Source Fp} {entries : List String} (K : Tiling2Core source entries)

abbrev system : Circuit.System Fp := K.compiled.system
abbrev plan : Grouping.Plan K.compiled.system t2Id := K.compiled.plan
abbrev callables : List String := K.compiled.callables
abbrev idOf : String → Nat := K.compiled.idOf
abbrev S : Periodic.Sharded Fp := t2S K.input.width K.input.shards K.laid
abbrev units : List (Chip Fp × Option (Aiur.Tiling.Unroll Fp)) := t2Units K.input.shards K.laid
abbrev wide : List (Aiur.Tiling.Circuit Fp) := K.units.map (unitCircuit K.idOf)
abbrev groups : List (List (List Nat)) := t2Groups K.input.shards K.laid
abbrev tables : List (Periodic.Compact Fp) :=
  t2Tables K.input.width K.input.shards K.laid K.tuples K.input.rom
abbrev wideUnits : List (Periodic.WideUnit Fp) := K.wideLaid.map (·.unit)

theorem depthCertified :
    Physical.Prepared.DepthCertified K.compiled.compiled K.compiled.prepared K.compiled.cfg :=
  K.compiled.safety.1

theorem hbits : K.compiled.cfg.bits ≤ 24 := K.compiled.safety.2.1

theorem activated : K.plan.WellFormedActivation := K.compiled.safety.2.2

theorem hid : K.idOf = K.callables.idxOf := rfl

theorem chipsIn : ∀ u ∈ K.units, u.1 ∈ K.plan.singles := by
  intro u hu
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu
  exact x.mem

theorem unrolled : ∀ u ∈ K.units, unitOk K.idOf u = true := by
  intro u hu
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu
  exact x.unitOk

theorem circuits :
    K.S.system.circuits = List.zipWith Aiur.Tiling.Circuit.mergeBy K.wide K.groups := by
  have h1 : K.S.system.circuits =
      (t2Flat K.input.shards K.laid).map (·.circuit) := by
    simp only [S, t2S, Periodic.Sharded.system, t2Layout, t2Flat, List.flatMap_def,
      List.map_replicate, flatten_replicate_map]
  rw [h1, wide, units, t2Units, groups, t2Groups, List.map_map, zipWith_map_map]
  rfl

theorem wideEq : K.wide = K.units.map (unitCircuit K.idOf) := rfl

theorem lenG : K.groups.length = K.wide.length := by
  simp [groups, t2Groups, wide, units, t2Units]

theorem merged : ∀ j (hw : j < K.wide.length) (hg : j < K.groups.length),
    K.wide[j].checkMerge K.groups[j] = true := by
  intro j hw hg
  have hj : j < (t2Flat K.input.shards K.laid).length := by
    simpa [groups, t2Groups] using hg
  have e1 : K.wide[j] = unitCircuit K.idOf ((t2Flat K.input.shards K.laid)[j]).unit := by
    simp [wide, units, t2Units]
  have e2 : K.groups[j] = ((t2Flat K.input.shards K.laid)[j]).groups := by
    simp [groups, t2Groups]
  rw [e1, e2]
  exact ((t2Flat K.input.shards K.laid)[j]).merged

theorem mapsIn : ∀ T ∈ K.tables, T.checkMap K.S = true → ∀ q ∈ T.parts,
    q.tag :: q.sub :: q.payload ∈ K.system.mapClaims.map (encode K.idOf) := by
  intro T hT hmap q hq
  simp only [tables, t2Tables, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  · refine K.tuplesIn _ (Periodic.Compact.ofMaps_mem (fun t ht => ?_) q hq)
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp (K.tuplesIn t ht)
    simp [encode]
  · exfalso
    simp only [Periodic.Compact.checkMap, Bool.and_eq_true, List.all_eq_true] at hmap
    have hno := (hmap.2 q hq).1
    simp only [Periodic.Compact.ofRoms, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨⟨w, cap⟩, _, a, _, rfl⟩ := hq
    have hr : (Periodic.CPart.ofRom (F := Fp) K.input.width w a).rom = true := by
      unfold Periodic.CPart.ofRom Periodic.CPart.rom
      split <;> simp
    simp [hr] at hno

theorem codesBound : ∀ e ∈ K.S.buses, e.2.1 < K.bound := fun e he =>
  of_decide_eq_true (List.all_eq_true.mp K.codesOk e he)

theorem labels : Periodic.copyKey K.S.labelTotal < K.bound := by
  rw [Periodic.Sharded.labelTotal_eq]
  exact K.labelsOk

theorem shadowBound : ∀ k < K.S.shards.length, ((K.S.layout k).shadow K.S.width).bound ≤ K.bound :=
  Periodic.Sharded.shadowBound_of_ok K.S K.shadowOk

theorem parts : (K.S.system.enumerate K.S.system.lookupCount).length + 1 +
    (K.tables.map (·.parts.length)).sum + Periodic.mixedPartCount K.wideUnits < K.bound := by
  rw [Aiur.Tiling.System.enumerate_lookupCount_length]
  exact K.partsOk

theorem wideIn : ∀ u ∈ K.wideUnits, u.chip ∈ K.plan.singles := by
  intro u hu
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu
  exact x.mem

/-- The enable hypothesis in the form that holds for the shipped programs. -/
theorem enablesFast :
    ∀ c ∈ K.plan.singles, checkEnables K.bound c = true ∨ checkChipEnables c = true := by
  intro c hc
  have h := List.all_eq_true.mp K.enablesOk c hc
  simpa [Bool.or_eq_true] using h

/-- `eids` of `Tiling2RootSpec` for every root on the entry's channel. -/
theorem exportedIds {root : Message Fp} (h : root.channel = K.entry) :
    Aiur.Tiling.Claims.ExportedIds K.compiled.compiled K.compiled.prepared K.compiled.cfg
      K.callables K.bound root :=
  K.compiled.exportedIds (h ▸ K.idsOk)

/-- The narrow shard circuits are the ones `tiling_export2` writes (J-4): `S.circuit k` is
`narrowCircuit` at the closed-form offsets of the layout. -/
theorem circuit_eq {k : Nat} (hk : k < K.input.shards) :
    K.S.circuit k = Periodic.narrowCircuit K.input.width
      (k * ((((t2Layout K.laid).templates.zip (t2Layout K.laid).caps).map
        fun (T, c) => c * T.slots.length).sum + 1))
      (k * (t2Layout K.laid).caps.sum) :=
  Periodic.Sharded.circuit_of_check_replicate K.S K.ok rfl hk

end Tiling2Core

/-! ## Axiom audit -/

/-- info: 'Ix.Cert.ProgramBridge.Tiling2Compiled.exportedIds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.ProgramBridge.Tiling2Compiled.exportedIds

/-- info: 'Ix.Cert.ProgramBridge.buildTiling2CoreFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.ProgramBridge.buildTiling2CoreFrom

/-- info: 'Ix.Cert.ProgramBridge.buildTiling2Core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.ProgramBridge.buildTiling2Core

/-- info: 'Ix.Cert.ProgramBridge.Tiling2Core.circuits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.ProgramBridge.Tiling2Core.circuits

/-- info: 'Ix.Cert.ProgramBridge.Tiling2Core.merged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.ProgramBridge.Tiling2Core.merged

/-- info: 'Ix.Cert.ProgramBridge.Tiling2Core.mapsIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.ProgramBridge.Tiling2Core.mapsIn

/-- info: 'Ix.Cert.ProgramBridge.Tiling2Core.shadowBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.ProgramBridge.Tiling2Core.shadowBound

/-- info: 'Ix.Cert.ProgramBridge.Tiling2Core.parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.ProgramBridge.Tiling2Core.parts

/-- info: 'Ix.Cert.ProgramBridge.Tiling2Core.enablesFast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.ProgramBridge.Tiling2Core.enablesFast

/-- info: 'Ix.Cert.ProgramBridge.Tiling2Core.exportedIds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.ProgramBridge.Tiling2Core.exportedIds

/-- info: 'Ix.Cert.ProgramBridge.Tiling2Core.circuit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.ProgramBridge.Tiling2Core.circuit_eq

end Ix.Cert.ProgramBridge
