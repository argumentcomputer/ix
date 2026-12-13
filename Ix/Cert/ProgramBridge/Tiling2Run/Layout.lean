import Aiur.Tiling
import Aiur.Tiling.Tile2
import MultiStark.Export.TilingExport2

set_option autoImplicit false

/-! Reconstruct the mixed tiling layout from the compiler's single chips, export parameters
and committed row heights. The caller supplies the parameters and checks the built layout. -/

namespace Ix.Cert.ProgramBridge.Tiling2Layout

open Aiur Aiur.Circuit Aiur.Optimized
open Aiur.Tiling.Periodic
open Aiur.Tiling.TilingExport2 (RomSlice ofRomSlices checkRomGroups)
open Aiur.Tiling.Bridge (unitCircuit unitOk checkEnables encode unitBodies capacityRowsU
  capacityLookupsU)

/-! ## Untrusted parameters and the built layout -/

/-- One laid-out narrow circuit: a chip of the plan by name, its capacity per shard, and the
number of `compressUnroll` stages if the chip is unrolled. Carriers are listed with
capacity `0`. -/
structure NarrowSpec where
  chip : String
  cap : Nat
  stages : Option Nat := none
  deriving Repr

/-- One wide unit: a chip of the plan by name and its row count. -/
structure WideSpec where
  chip : String
  cap : Nat
  deriving Repr

/-- The layout parameters the exporter reads from its input. -/
structure Params where
  width : Nat
  shards : Nat
  circuits : List NarrowSpec
  wide : List WideSpec := []
  roms : List (Nat × Nat)
  romGroups : Option (List (List RomSlice)) := none
  compactCarries : Bool := false
  fixedHeights : Array Nat := #[]

/-- The data of a layout. Chips are indices into the plan's `singles`. -/
structure Built (F : Type) where
  width : Nat
  shards : Nat
  /-- Per laid-out circuit of one shard: its chip's index in `singles` and its unrolling. -/
  unitIdx : List (Nat × Option (Aiur.Tiling.Unroll F))
  templates : List (Template2 F)
  /-- Per laid-out circuit of one shard: the lookup groups `lowerCircuit` merged. -/
  groupsOne : List (List (List Nat))
  caps : List Nat
  /-- Per wide unit: its chip's index in `singles`, its key base and its rows. -/
  wideIdx : List (Nat × Nat × Nat)
  roms : List (Nat × Nat)
  romGroups : Option (List (List RomSlice))
  bound : Nat
  fixedHeights : Array Nat := #[]

/-- The number of entries of `sys.enumerate count`, in closed form. -/
def enumLen {F : Type} (sys : Aiur.Tiling.System F) (count : Nat → Nat) : Nat :=
  ((List.range sys.templates.length).map fun f => sys.cap f * count f).sum

variable {F : Type} [Field F] [DecidableEq F]

namespace Built

variable (B : Built F) (singles : List (Chip F)) (mapClaims : List (Aiur.Circuit.Message F))
  (idOf : String → Nat) (ν : F → Nat)

/-- The units of one shard. -/
def unitsOne : List (Chip F × Option (Aiur.Tiling.Unroll F)) :=
  B.unitIdx.filterMap fun x => singles[x.1]?.map fun c => (c, x.2)

/-- The circuits of one shard: the unit circuits with their lookup groups merged. -/
def circuitsOne : List (Aiur.Tiling.Circuit F) :=
  List.zipWith Aiur.Tiling.Circuit.mergeBy ((B.unitsOne singles).map (unitCircuit idOf))
    B.groupsOne

def layoutOne : Layout F := ⟨B.circuitsOne singles idOf, B.templates, B.caps⟩

/-- `shards` copies of the one-shard layout, with the bus table of its templates. -/
def S : Sharded F where
  width := B.width
  shards := List.replicate B.shards (B.layoutOne singles idOf)
  buses := busesOf ν B.templates

def units : List (Chip F × Option (Aiur.Tiling.Unroll F)) :=
  (List.replicate B.shards (B.unitsOne singles)).flatten

def wide : List (Aiur.Tiling.Circuit F) := (B.units singles).map (unitCircuit idOf)

def groups : List (List (List Nat)) := (List.replicate B.shards B.groupsOne).flatten

def wideUnits : List (WideUnit F) :=
  B.wideIdx.filterMap fun x => singles[x.1]?.map fun c => ⟨c, x.2.1, x.2.2⟩

/-- The channels the laid-out chips and the wide units send on. -/
def called : List String :=
  ((B.unitsOne singles).map (·.1) ++ (B.wideUnits singles).map (·.chip)).flatMap fun c =>
    (Activation.compile c).sends.map (·.channel)

/-- The map claims on a called channel, encoded as the exporter's map-table tuples. -/
def tuples : List (List F) :=
  let called : Std.HashSet String := Std.HashSet.ofList (B.called singles)
  (mapClaims.filter fun m => called.contains m.channel).map (encode idOf)

def romTables : List (Compact F) :=
  match B.romGroups with
  | none => [Compact.ofRoms B.width B.roms]
  | some gs => gs.map (ofRomSlices B.width)

/-- The compact tables: the map table keyed after the narrow instances, then the ROM tables. -/
def tables : List (Compact F) :=
  Compact.ofMaps B.width (B.tuples singles mapClaims idOf) (B.shards * B.caps.sum) ::
    B.romTables

/-- The height includes the committed padding after the active places. -/
def H : Nat → Nat := fun k =>
  max (enumLen ((B.layoutOne singles idOf).shadow B.width)
    ((B.layoutOne singles idOf).shadow B.width).rowCount) (B.fixedHeights[k]?.getD 0)

end Built

/-- The fixed height of compact table `t`: its rows. -/
def Built.tableHeights (B : Built F) (tables : List (Compact F)) : Nat → Nat := fun t =>
  max ((tables[t]?.map (·.rows)).getD 0) (B.fixedHeights[B.shards + B.wideIdx.length + t]?.getD 0)

/-- `List.all` with one task per element. -/
def allPar {α : Type} (l : List α) (p : α → Bool) : Bool :=
  (l.map fun x => Task.spawn fun _ => p x).all Task.get

theorem allPar_eq {α : Type} (l : List α) (p : α → Bool) : allPar l p = l.all p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      simp only [allPar, List.map_cons, List.all_cons] at ih ⊢
      rw [ih]
      rfl

/-! ## The checks -/

/-- The checks of a layout, with the system, the tables, the wide units and the units passed
in once so that each is computed once. -/
def checksWith (B : Built F) (singles : List (Chip F)) (idOf : String → Nat) (ν : F → Nat)
    (S : Sharded F) (sys : Aiur.Tiling.System F) (tables : List (Compact F))
    (wus : List (WideUnit F)) (units : List (Chip F × Option (Aiur.Tiling.Unroll F))) : Bool :=
  let one := B.unitsOne singles
  let sh := (B.layoutOne singles idOf).shadow B.width
  S.check &&
    one.all (unitOk idOf) &&
    B.groupsOne.length == one.length &&
    ((one.map (unitCircuit idOf)).zip B.groupsOne).all (fun x => x.1.checkMerge x.2) &&
    checkTables S ν tables &&
    checkMixedI S idOf ν tables (wus.map IWideUnit.ofUnit) &&
    decide (B.bound ≤ 2 ^ 63) && decide (3 < B.bound) &&
    S.buses.all (fun e => decide (e.2.1 < B.bound)) &&
    decide (copyKey (B.shards * (enumLen sh sh.slotCount + 1)) < B.bound) &&
    decide (enumLen sh sh.slotCount + 1 + enumLen sh sh.rowCount * B.width ≤ B.bound) &&
    decide (sys.instances ≤ B.bound) &&
    decide (capacityRowsU units sys + mixedRows wus ≤ 2 ^ 39) &&
    decide (capacityLookupsU units sys + mixedLookups wus < B.bound) &&
    decide (enumLen sys sys.lookupCount + 1 + (tables.map (·.parts.length)).sum +
      mixedPartCount wus < B.bound) &&
    allPar singles (checkEnables B.bound)

/-- **The layout checks.** Run once per layout. -/
def layoutChecksB (B : Built F) (singles : List (Chip F)) (mapClaims : List (Aiur.Circuit.Message F))
    (idOf : String → Nat) (ν : F → Nat) : Bool :=
  let S := B.S singles idOf ν
  checksWith B singles idOf ν S S.system (B.tables singles mapClaims idOf) (B.wideUnits singles)
    (B.units singles)

/-! ## The builder: a pure mirror of `TilingExport2.run` -/

section Build

variable [Hashable F]

/-- Resolve a chip of `singles` by name through `index`. -/
def resolveChip (singles : List (Chip F)) (index : Std.HashMap String Nat) (name : String) :
    Except String (Nat × Chip F) :=
  match index[name]? with
  | some i => match singles[i]? with
    | some c => pure (i, c)
    | none => throw s!"no chip {name} in the plan"
  | none => throw s!"no chip {name} in the plan"

/-- The layout of `P` over the chips `singles`, as `TilingExport2.run` builds it from an
`ix-tiling-v2-input-2` input in compact mode: each laid-out chip is lowered (`Bridge.lower`,
the exporter's `IChip.lower` by `IChip.lower_ofChip`), unrolled by `compressUnroll` if it has
stages, and tiled by `lowerCircuit`; wide units get key bases after the narrow instances; the
map table holds the claims of the called maps; `bound` is the exporter's. Fails as the
exporter does on ROM groups `checkRomGroups` refuses, an unknown chip, a rejected unrolling or lowering, a chip laid out twice or
a memory width without a ROM capacity. The result is not trusted: `layoutChecksB` decides
what the soundness theorems need. -/
def build (singles : List (Chip F)) (mapClaims : List (Aiur.Circuit.Message F))
    (idOf : String → Nat) (ν : F → Nat) (P : Params) : Except String (Built F) := do
  if let some gs := P.romGroups then checkRomGroups P.roms gs
  let index : Std.HashMap String Nat :=
    singles.zipIdx.foldl (fun m x => m.insert x.1.name x.2) {}
  let mut unitIdx : Array (Nat × Option (Aiur.Tiling.Unroll F)) := #[]
  let mut templates : Array (Template2 F) := #[]
  let mut groupsOne : Array (List (List Nat)) := #[]
  let mut caps : Array Nat := #[]
  let mut lookupParts := 0
  let mut wideLookups := 0
  let mut laid : Std.HashSet Nat := {}
  let mut used : Array (Chip F) := #[]
  for s in P.circuits do
    let (i, c) ← resolveChip singles index s.chip
    let C := Aiur.Tiling.Bridge.lower idOf c
    let U ← match s.stages with
      | some k => some <$> compressUnroll C (idOf c.name) k
      | none => pure none
    let (T, C', g) ← lowerCircuit P.width C U (Aiur.Tiling.Graph.ofCircuit C) P.compactCarries
    unitIdx := unitIdx.push (i, U)
    templates := templates.push T
    groupsOne := groupsOne.push g
    caps := caps.push s.cap
    lookupParts := lookupParts + s.cap * C'.lookups.length
    wideLookups := wideLookups + s.cap * (U.map (·.bodies.length)).getD 1 * C.lookups.length
    laid := laid.insert i
    used := used.push c
  let mut kb := P.shards * caps.toList.sum
  let mut wideIdx : Array (Nat × Nat × Nat) := #[]
  let mut wideSeen : Std.HashSet Nat := {}
  let mut mixedLookupsN := 0
  let mut mixedPartsN := 0
  for w in P.wide do
    let (i, c) ← resolveChip singles index w.chip
    if laid.contains i then throw s!"chip {w.chip} is laid out both narrow and wide"
    if wideSeen.contains i then throw "a chip is laid out twice as a wide unit"
    wideSeen := wideSeen.insert i
    let rows := max w.cap (P.fixedHeights[P.shards + wideIdx.size]?.getD 0)
    wideIdx := wideIdx.push (i, kb, rows)
    -- Key bases are assigned before the prover pads the fixed columns.
    kb := kb + w.cap
    mixedLookupsN := mixedLookupsN + rows * (c.sends.length + c.memory.length)
    mixedPartsN := mixedPartsN + rows * (1 + c.sends.length + c.memory.length)
    used := used.push c
  for width in (used.toList.flatMap fun c =>
      (Activation.compile c).memory.map (·.value.words.length)).dedup do
    unless P.roms.any (·.1 == width) do throw s!"no ROM capacity for width {width}"
  let B0 : Built F := {
    width := P.width, shards := P.shards, unitIdx := unitIdx.toList, templates := templates.toList,
    groupsOne := groupsOne.toList, caps := caps.toList, wideIdx := wideIdx.toList, roms := P.roms,
    romGroups := P.romGroups, bound := 0, fixedHeights := P.fixedHeights }
  let ts := templates.toList
  let cs := caps.toList
  let shards := P.shards
  let keysPer := ((ts.zip cs).map fun (T, c) => c * T.slots.length).sum
  let places := ((ts.zip cs).map fun (T, c) => c * T.rows.length).sum
  let idsPer := cs.sum
  let romRows := match P.romGroups with
    | none => (P.roms.map (·.2)).sum
    | some gs => (gs.flatten.map (·.n)).sum
  let tableRows := (B0.tuples singles mapClaims idOf).length + romRows
  let bounds : List Nat := [
    ((busesOf ν ts).map (·.2.1)).foldl max 0 + 1,
    copyKey (shards * (keysPer + 1)) + 1,
    keysPer + 1 + places * P.width,
    shards * idsPer,
    0,
    shards * lookupParts + 1 + tableRows + 1 + mixedPartsN,
    max (shards * lookupParts + 16 * shards * idsPer) (shards * wideLookups) + 1 + mixedLookupsN]
  return { B0 with bound := bounds.foldl max 0 + 1 }

/-! ## Reading the exporter's input (untrusted) -/

/-- `Params` from an `ix-tiling-v2-input-2` input: `width`, `shards`, `circuits` (`chip`, `cap`,
and `stages` when `unroll` is set), `wide` (`chip`, `cap`), `rom`, `rom_groups`,
`compact_carries`. The carriers the exporter adds are not in the input (`withCarriers`). -/
def parseParams (j : Lean.Json) : Except String Params := do
  let fmt ← j.getObjValAs? String "format"
  unless fmt == "ix-tiling-v2-input-2" do throw s!"unexpected input format {fmt}"
  let nat (o : Lean.Json) (k : String) : Except String Nat := o.getObjValAs? Nat k
  let width ← nat j "width"
  let shards ← nat j "shards"
  let circuits ← (← (← j.getObjVal? "circuits").getArr?).toList.mapM fun cj => do
    let chip ← cj.getObjValAs? String "chip"
    let cap ← nat cj "cap"
    let unroll := (cj.getObjValAs? Bool "unroll").toOption.getD false
    let stages ← if unroll then some <$> nat cj "stages" else pure none
    return ({ chip, cap, stages } : NarrowSpec)
  let wide ← match j.getObjVal? "wide" with
    | .ok wj => do
      (← wj.getArr?).toList.mapM fun w => do
        return ({ chip := ← w.getObjValAs? String "chip", cap := ← nat w "cap" } : WideSpec)
    | .error _ => pure []
  let roms ← (← (← j.getObjVal? "rom").getArr?).toList.mapM fun e => do
    let a ← e.getArr?
    let some w := a[0]? | throw "a rom entry has no width"
    let some n := a[1]? | throw "a rom entry has no count"
    return (← w.getNat?, ← n.getNat?)
  let romGroups ← Aiur.Tiling.TilingExport2.parseRomGroups j
  let compactCarries := (j.getObjValAs? Bool "compact_carries").toOption.getD false
  return { width, shards, circuits, wide, roms, romGroups, compactCarries }

/-- The channels of the units' lookups with a row key outside `present`
(`TilingExport2.missingChannels`). -/
def missingChannels (idOf : String → Nat) (W : Nat) (present : Std.HashSet (F × F))
    (units : List (IWideUnit F)) : List (F × F) :=
  (units.flatMap fun u => (u.looks idOf).filterMap fun l =>
    if (l.rowKeysS W).all (present.contains ·.1) then none else some (l.tag, l.sub)).dedup

/-- `P` with the carriers `TilingExport2.run` adds for the wide units appended to its circuits at
capacity `0`, chosen as `TilingExport2.chooseCarriers` chooses them over the chips `singles` (in
the artifact's chip order): per channel of a wide unit that no template carries, the first chip
(not laid out, not already a carrier; chips that are not wide first) with a lookup on it whose
lowering succeeds. Returns the carriers' names too. -/
def withCarriers (singles : List (Chip F)) (idOf : String → Nat) (ν : F → Nat) (P : Params) :
    Except String (Params × List String) := do
  if P.wide.isEmpty then return (P, [])
  let B0 ← build singles [] idOf ν P
  let chips := singles.toArray
  let wideUnits : List (IWideUnit F) := B0.wideIdx.filterMap fun (i, kb, rows) =>
    chips[i]?.map fun c => ⟨Aiur.Tiling.Ixa.IChip.ofChip c, kb, rows⟩
  let wideIdx : Std.HashSet Nat := B0.wideIdx.foldl (fun s x => s.insert x.1) {}
  let laidIdx : Std.HashSet Nat := B0.unitIdx.foldl (fun s x => s.insert x.1) {}
  let mut present : Std.HashSet (F × F) :=
    B0.templates.foldl (fun s T => (Aiur.Tiling.TilingExport2.messageKeys T).foldl (·.insert ·) s) {}
  let n := chips.size
  let order := (List.range n).filter (!wideIdx.contains ·) ++ (List.range n).filter (wideIdx.contains ·)
  let mut out : Array Nat := #[]
  for _ in [0:n + 1] do
    match missingChannels idOf P.width present wideUnits with
    | [] =>
      let names := out.toList.map fun i => (chips[i]?.map (·.name)).getD ""
      return ({ P with circuits := P.circuits ++ names.map fun c => { chip := c, cap := 0 } }, names)
    | ch :: _ =>
      let mut found := none
      for i in order do
        if laidIdx.contains i || out.contains i then continue
        let some c := chips[i]? | continue
        let C := Aiur.Tiling.Bridge.lower idOf c
        unless (Aiur.Tiling.TilingExport2.lookupChannels C).contains ch do continue
        if let .ok (T, _, _) := lowerCircuit P.width C none (compactCarries := P.compactCarries) then
          found := some (i, T)
          break
      let some (i, T) := found
        | throw s!"no chip can carry channel ({ν ch.1}, {ν ch.2}) of a wide unit"
      present := (Aiur.Tiling.TilingExport2.messageKeys T).foldl (·.insert ·) present
      if (missingChannels idOf P.width present wideUnits).contains ch then
        throw s!"carrier {(chips[i]?.map (·.name)).getD ""} does not carry the row keys of channel ({ν ch.1}, {ν ch.2})"
      out := out.push i
  throw "carrier selection did not terminate"

def buildInputLayout (singles : List (Chip F)) (mapClaims : List (Aiur.Circuit.Message F))
    (idOf : String → Nat) (ν : F → Nat) (P : Params) : Except String (Built F) := do
  let (params, _) ← withCarriers singles idOf ν P
  build singles mapClaims idOf ν params

end Build

end Ix.Cert.ProgramBridge.Tiling2Layout
