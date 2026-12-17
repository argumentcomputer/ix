import Aiur.Tiling
import Aiur.Tiling.SingleCircuit
import Aiur.Tiling.BLS12381
import Aiur.Tiling.EnablesFast
import Aiur.Library.Field.BN254.Prime
import Aiur.Library.Field.BLS12381.Prime
import Aiur.Library.U32.Goldilocks
import Aiur.Tiling.Ixa
import Blake3.Rust

/-!
# Narrow v2 layout export

Runs the verified v2 tiling pass and writes the layout
`narrow_heap_sound_compact` (or `_stacked`) is about (format
`ix-tiling-v2-layout-1`). The input is either

* `ix-tiling-v2-input-2`: the configuration only (width, shards, the chips to
  lay out with their capacities, ROM capacities, entry) and the path of the
  compiled artifact. The circuits are `Ixa.IChip.lower` of the artifact's
  chips (`Bridge.lower`, by `IChip.lower_ofChip`), the map claims are the
  artifact's, the request is the entry's, `checkEnables` runs on every
  laid-out chip, and `Package.checkIds` on the artifact's channels (`ids` and
  `idBound` of `Shaped`, by `Ixa.ids_ofChip`); or
* `ix-tiling-v2-input-1` (legacy): graphs, map claims and request supplied by
  the Rust v2 backend (`template/v2/lean.rs`).

The layout lists, per laid-out circuit, its wide lookup circuit as a graph
(`circuits`), the narrow shard circuits (`narrow_circuits`, `S.circuit k`) and
the compact table circuits (`compact_circuits`, `Compact.circuit`), so that a
consumer interprets these instead of building the expressions itself.

* the chip layout: every graph lowered by `lowerCircuit` (with the checked
  `compressUnroll` on the graph marked `"unroll"`), repeated over `shards`
  shards, accepted by `Sharded.check`;
* the stacked tables: one map table per called map, in input order, keyed by
  global ids after the chip shards' instances (map by map), and one ROM table
  per memory width with `capacity` rows keyed by the addresses `0..capacity`,
  each accepted by `Stacked.check` and `checkMap` or `checkRom`, on distinct
  channels;
* the entry request, accepted by `Part.checkRequest` and `checkRequest2`
  (the input's request has the entry's shape; those checks read only it);
* the fixed matrix of the chip layout, rows `0..places`: the bytes of
  `Sharded.emit`, which `Sharded.emit_eq` proves equal to `Sharded.fixedAt`.
  The instance-independent segments of a row are serialized once; the writer
  is compared with `emit` on instance 0 of every template row.

The export fails unless every check passes. It reports the closed-form size
bounds of the theorem (`bound` is the largest of them plus one).

`Sharded.check` and the table checks run as tasks beside the fixed-matrix
writer, whose blocks of instances are serialized in parallel and written in
order; the exit status is nonzero, and the layout file is not written, unless
every check accepts. The fixed path may be `/dev/stdout`, so that a consumer
reads the matrix from a pipe instead of a file.

Usage: `tiling_export2 [--goldilocks | --bls12-381 | --bn254 | --field <name>] [--single-circuit [--pow2-rows] [--min-rows N] [--packed-rows N]] input.json output.json (fixed.bin | /dev/stdout | -) [tables.bin]`.
The fixed file is in the `IXTLFX01` format of `TilingExport.lean`.

With `--single-circuit` (non-mixed compact mode only, requiring `tables.bin`),
all shards and compact tables are horizontally packed via
`Aiur.Tiling.SingleCircuit.pack (SingleCircuit.compactSystemAirs S H compact HT) packedRows`
into one single circuit (`num_circuits == 1`, backed by
`SingleCircuit.narrow_compact_single_circuit_sound_goldilocks` over Goldilocks
and `Aiur.Tiling.BLS12381.narrow_compact_single_circuit_sound_bls12381` over
BLS12-381). `output.json` gains a `"single_circuit"` object with geometry,
per-constituent offsets / optional `active_col`, and serialized `packCircuit`
graph, and `fixed.bin` receives ONE `IXTLFX01` block for the packed fixed
matrix (`packedRows × fixed_width`).

Field selection defaults to BN254 (`Aiur.Library.Field.BN254.modulus`) for
backwards compatibility:
* Pass `--goldilocks` (or `--field goldilocks`, or `"field": "goldilocks"`) to
  run over Goldilocks (`2^64 − 2^32 + 1`, `Aiur.Library.U32.Goldilocks.modulus`),
  enforcing `Aiur.Tiling.Goldilocks.{narrow_heap_sound_compact_goldilocks,
  mixed_heap_sound_goldilocks}` (`bound ≤ 2^63`, `3 < bound`, `capacityRows ≤ 2^39`,
  and for artifact inputs `pkg.limbs.sum ≤ 24`).
* Pass `--bls12-381` (or `--field bls12-381`, alias `bls12381`, or
  `"field": "bls12-381"` — normalized to `"bls12-381"` in output JSON) to run
  over the BLS12-381 scalar field (`Aiur.Library.Field.BLS12381.modulus`),
  enforcing `Aiur.Tiling.BLS12381.{narrow_heap_sound_compact_bls12381,
  mixed_heap_sound_bls12381, narrow_compact_single_circuit_sound_bls12381}`
  (`bound ≤ 2^254`, `3 < bound`, `capacityRows ≤ 2^39`, and for artifact inputs
  `pkg.limbs.sum ≤ 214`).

With `tables.bin`, the tables are the compact tables of
`narrow_heap_sound_compact` instead of the stacked ones: one map table
(`Compact.ofMaps`, keys `shards · Σ caps + row`) and one ROM table holding the
addresses of every word count (`Compact.ofRoms`), accepted by `checkTables`.
Their fixed matrices (`Compact.fixedRows`, equal to `Compact.fixedAt` by
`fixedAt_offset`) are written to `tables.bin`, map table first, each as an
`IXTLFX01` block; the layout lists them under `"compact"`.

Input 1 or 2 may add `"rom_groups": [[{"width", "lo", "n"}…]…]` (compact mode
only): the ROM rows are then split into one table per group (`ofRomSlices`),
after the map table, a slice being addresses `lo … lo + n − 1` of the ROM of
word count `width`. The groups must cover every address of every `"rom"` entry
exactly once (`checkRomGroups`), else the export fails. `checkTables` accepts
the split as it does one table: every table is checked, and ROM addresses are
distinct per word count across all tables. Without `"rom_groups"` the tables
are the ones above.

Input 2 may add `"wide": [{"chip" | "chip_index", "cap"}…]`: chips laid out
as wide units beside the shards (`Periodic.mixed_heap_sound`, compact mode
only). Unit `t` is `IWideUnit ⟨chip, keyBase, cap⟩` with `keyBase` = the
narrow instance count plus the caps of units `< t`. A chip may not be both a
laid-out narrow circuit and a wide unit, nor two wide units; a wide unit's
chip may still be a capacity-0 carrier. A channel of a unit that
no laid-out template carries gets a carrier (`chooseCarriers`): a chip lowered
with capacity 0 and appended to `circuits`. The map claims, ROM widths and
`checkEnables` then cover the carriers and the units, `checkMixedI` must
accept, and the size bounds include `mixedLookups` and `mixedPartCount`. The
layout gains `wide_units` (per unit: `chip`, `chip_index`, `key_base`, `cap`,
`circuit` = `IWideUnit.circuit` as a graph whose fixed column 0 is the row id
`key_base + r`) and `mixed` (`rows`, `lookups`, `parts`, and `carriers`: the
carriers' positions in `circuits`). Without wide units neither field is
written.

Either input may set `"compact_carries": true`: every template, carriers
included, is lowered with `lower2`'s `compactCarries`, so the chained pieces
of a long relation span as many lanes as their cells need instead of a full
row. The layout then records `"compact_carries": true`, which a consumer that
re-lowers the graphs must follow. The templates are checked as always.

`tiling_export2 [field flag] --check-enables PACKAGE.ixa` decodes a package
alone and runs `IChip.checkEnables` on every chip (`checkPackageEnables`), so a
chip the export would reject is found without an input or a layout.
-/

namespace Aiur.Tiling.TilingExport2

open Lean (Json)
open Aiur.Tiling.Periodic

/-- The prime field the exporter runs over. -/
inductive FieldChoice where
  | bn254
  | goldilocks
  | bls12381
  deriving BEq, DecidableEq

def FieldChoice.name : FieldChoice → String
  | .bn254 => "bn254"
  | .goldilocks => "goldilocks"
  | .bls12381 => "bls12-381"

def FieldChoice.parse (s : String) : Except String FieldChoice :=
  match s with
  | "bn254" => pure .bn254
  | "goldilocks" => pure .goldilocks
  | "bls12-381" | "bls12381" => pure .bls12381
  | _ => throw s!"unknown field {s} (expected bn254, goldilocks, or bls12-381)"

/-- Maximum `bound` allowed by the field's tiling soundness theorem
(`2^63` for `Aiur.Tiling.Goldilocks`, `2^254` for `Aiur.Tiling.BLS12381`,
`BN254.modulus` for BN254). -/
def FieldChoice.maxBound : FieldChoice → Nat
  | .bn254 => Aiur.Library.Field.BN254.modulus
  | .goldilocks => 2 ^ 63
  | .bls12381 => 2 ^ 254

/-- Maximum depth-limb bit width (`cfg.bits`) allowed by the field's tiling
soundness theorem (`24` for Goldilocks, `214` for BLS12-381). -/
def FieldChoice.maxDepthBits : FieldChoice → Option Nat
  | .bn254 => none
  | .goldilocks => some 24
  | .bls12381 => some 214

/-- Parsed CLI options for `tiling_export2`. -/
structure CliOptions where
  field : Option FieldChoice := none
  singleCircuit : Bool := false
  pow2Rows : Bool := false
  minRows : Option Nat := none
  packedRows : Option Nat := none

def parseNatOpt (flag s : String) : Except String Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw s!"{flag} expects a natural number, got {s}"

def setFieldOpt (opts : CliOptions) (fc : FieldChoice) : Except String CliOptions := do
  if opts.field.isSome && opts.field != some fc then throw "conflicting field flags"
  pure { opts with field := some fc }

def parseArgsAux (opts : CliOptions) (pos : Array String) : List String →
    Except String (CliOptions × Array String)
  | [] => pure (opts, pos)
  | "--goldilocks" :: rest => do
      parseArgsAux (← setFieldOpt opts .goldilocks) pos rest
  | "--bn254" :: rest => do
      parseArgsAux (← setFieldOpt opts .bn254) pos rest
  | "--bls12-381" :: rest | "--bls12381" :: rest => do
      parseArgsAux (← setFieldOpt opts .bls12381) pos rest
  | "--field" :: f :: rest => do
      let fc ← FieldChoice.parse f
      parseArgsAux (← setFieldOpt opts fc) pos rest
  | ["--field"] => throw "--field expects bn254, goldilocks, or bls12-381"
  | "--single-circuit" :: rest =>
      parseArgsAux { opts with singleCircuit := true } pos rest
  | "--pow2-rows" :: rest =>
      parseArgsAux { opts with pow2Rows := true } pos rest
  | "--min-rows" :: n :: rest => do
      if opts.minRows.isSome then throw "duplicate --min-rows"
      let v ← parseNatOpt "--min-rows" n
      parseArgsAux { opts with minRows := some v } pos rest
  | ["--min-rows"] => throw "--min-rows expects a natural number"
  | "--packed-rows" :: n :: rest => do
      if opts.packedRows.isSome then throw "duplicate --packed-rows"
      let v ← parseNatOpt "--packed-rows" n
      parseArgsAux { opts with packedRows := some v } pos rest
  | ["--packed-rows"] => throw "--packed-rows expects a natural number"
  | a :: rest => do
      if a.startsWith "--" then throw s!"unknown option {a}"
      parseArgsAux opts (pos.push a) rest

def parseArgs (args : List String) :
    Except String (CliOptions × String × String × String × Option String) := do
  let (opts, pos) ← parseArgsAux {} #[] args
  if !opts.singleCircuit && (opts.pow2Rows || opts.minRows.isSome || opts.packedRows.isSome) then
    throw "--pow2-rows, --min-rows, and --packed-rows require --single-circuit"
  match pos.toList with
  | [a, b, c] => pure (opts, a, b, c, none)
  | [a, b, c, d] => pure (opts, a, b, c, some d)
  | _ => throw "usage: tiling_export2 [--goldilocks | --bls12-381 | --bn254 | --field <name>] [--single-circuit [--pow2-rows] [--min-rows N] [--packed-rows N]] input.json output.json (fixed.bin | -) [tables.bin]\n       tiling_export2 [--goldilocks | --bls12-381 | --bn254] --check-enables package.ixa"

/-- Row indices checked directly against `SingleCircuit.packFixed`: row 0,
each constituent's last active row and first inactive row, and the final packed row. -/
def boundaryRows {F : Type} (airs : List (WideStage.Air F)) (packedRows : Nat) : List Nat :=
  let raw : List Nat :=
    [0] ++
    (airs.flatMap fun a =>
      (if a.rows > 0 then [a.rows - 1] else []) ++
      (if a.rows < packedRows then [a.rows] else [])) ++
    (if packedRows > 0 then [packedRows - 1] else [])
  (raw.filter (· < packedRows)).dedup

/-- Resolve and validate the uniform packed height `packedRows` from constituent
heights and CLI sizing options. Fails closed on zero height, height > `2^39`,
any constituent exceeding `packedRows`, or incompatible `--packed-rows` options. -/
def resolvePackedRows {F : Type} (opts : CliOptions) (airs : List (WideStage.Air F)) :
    Except String Nat := do
  let maxH := (airs.map (·.rows)).foldl max 0
  let packedRows ← match opts.packedRows with
    | some r =>
        if r == 0 then throw "single-circuit packedRows must be positive"
        if let some m := opts.minRows then
          if r < m then throw s!"--packed-rows {r} is smaller than --min-rows {m}"
        if opts.pow2Rows && r.nextPowerOfTwo != r then
          throw s!"--packed-rows {r} is not a power of two (required by --pow2-rows)"
        pure r
    | none =>
        let base := max maxH (opts.minRows.getD 0)
        if base == 0 && !opts.pow2Rows then
          throw "single-circuit packedRows must be positive"
        pure (if opts.pow2Rows then (max 1 base).nextPowerOfTwo else base)
  if packedRows == 0 then
    throw "single-circuit packedRows must be positive"
  if packedRows > 2 ^ 39 then
    throw s!"single-circuit packedRows {packedRows} exceeds bound 2^39"
  for (a, idx) in airs.zipIdx do
    if a.rows > packedRows then
      throw s!"single-circuit constituent {idx} height {a.rows} exceeds packedRows {packedRows}"
  pure packedRows

def pushNat (out : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut len := 0
  let mut m := n
  while m != 0 do
    len := len + 1
    m := m / 256
  let mut out := out.push len.toUInt8
  let mut k := n
  while k != 0 do
    out := out.push (k % 256).toUInt8
    k := k / 256
  return out

def pushU64 (out : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut out := out
  let mut n := n
  for _ in [0:8] do
    out := out.push (n % 256).toUInt8
    n := n / 256
  return out

def progress (msg : String) : IO Unit := do
  IO.eprintln s!"tiling_export2: {msg}"
  (← IO.getStderr).flush

/-- Chunks of `W − 2` of `n` columns. -/
def chunksOf (W n : Nat) (col : Nat → Nat) : List (List Nat) :=
  let per := W - 2
  (List.range ((n + per - 1) / per)).map fun c => (List.range' (c * per) (min per (n - c * per))).map col

/-- Slices of `n` payload columns `col 0, …, col (n-1)`: one slice if the
payload fits a row (with `head` before it), else chunks of `W − 2`. -/
def slicesOf (W n : Nat) (col : Nat → Nat) (head : List Nat) : List (List Nat) :=
  if head.length + n + 1 ≤ W then [head ++ (List.range n).map col] else chunksOf W n col

def natField (j : Json) (k : String) : Except String Nat := do (← j.getObjVal? k).getNat?

/-- Addresses `lo … lo + n − 1` of the ROM of word count `width`. -/
structure RomSlice where
  width : Nat
  lo : Nat
  n : Nat
  deriving BEq, Repr

/-- The optional `"rom_groups"`: a list of groups, each a list of slices
`{"width", "lo", "n"}`. -/
def parseRomGroups (j : Json) : Except String (Option (List (List RomSlice))) :=
  match j.getObjVal? "rom_groups" with
  | .error _ => pure none
  | .ok gj => do
    let gs ← gj.getArr?
    some <$> gs.toList.mapM fun g => do
      (← g.getArr?).toList.mapM fun s => do
        return ⟨← natField s "width", ← natField s "lo", ← natField s "n"⟩

/-- The groups cover every address `0 … cap − 1` of every `(width, cap)` of
`roms` exactly once, with no slice of another width, no empty slice and no
empty group. `checkTables` rejects an address in two tables but not a missing
one, so this is what makes a split table set complete. -/
def checkRomGroups (roms : List (Nat × Nat)) (groups : List (List RomSlice)) : Except String Unit := do
  let widths := roms.map (·.1)
  unless widths.Nodup do throw "the ROM widths are not distinct"
  for (g, i) in groups.zipIdx do
    if g.isEmpty then throw s!"group {i} is empty"
    for s in g do
      if s.n == 0 then throw s!"group {i} has an empty slice of width {s.width} at {s.lo}"
      unless widths.contains s.width do throw s!"group {i} has a slice of width {s.width}, which has no ROM"
  let slices := groups.flatten
  for (w, cap) in roms do
    let sorted := (slices.filter (·.width == w)).mergeSort fun a b => a.lo ≤ b.lo
    let mut upto := 0
    for s in sorted do
      if s.lo < upto then throw s!"width {w} addresses [{s.lo}, {min upto (s.lo + s.n)}) are covered twice"
      if upto < s.lo then throw s!"width {w} addresses [{upto}, {s.lo}) are not covered"
      upto := s.lo + s.n
    if upto < cap then throw s!"width {w} addresses [{upto}, {cap}) are not covered"
    if cap < upto then throw s!"width {w} addresses [{cap}, {upto}) are beyond its capacity {cap}"

/-- One ROM table of the given slices, in order: `Compact.ofRoms` restricted to
their addresses. -/
def ofRomSlices {F : Type} [Field F] [DecidableEq F] (W : Nat) (slices : List RomSlice) : Compact F :=
  ⟨1, slices.flatMap fun s => (List.range' s.lo s.n).map (CPart.ofRom W s.width)⟩

/-- The per-row segments of one template row in the fixed file: the static
columns, the row-message columns, the key flag, the cells' slots and the
multiplicities. -/
abbrev RowParts (F : Type) := ByteArray × List F × Bool × Array (Option Nat) × ByteArray

/-- What the layout is built from, after reading either input format. -/
structure Source (F : Type) where
  W : Nat
  shards : Nat
  /-- Per laid-out circuit: the wide lookup circuit, its unrolling, the graph
  the lowering reads, and (for an artifact input) the chip's name and index. -/
  units : Array (Circuit F × Option (Unroll F) × Graph F × Option (String × Nat))
  caps : Array Nat
  tuples : Array (List F)
  roms : Array (Nat × Nat)
  /-- `"rom_groups"`, if given: the ROM rows split into one compact table per group. -/
  romGroups : Option (List (List RomSlice)) := none
  request : List F
  /-- For an artifact input: the laid-out chips and the callable names. -/
  chips : Array (Ixa.IChip F) := #[]
  callables : Array String := #[]
  /-- For an artifact input: the decoded package and the chips laid out as
  wide units, with their row counts. -/
  pkg : Option (Ixa.Package F) := none
  wide : Array (Nat × Nat) := #[]
  /-- For an artifact input: the entry chip's name. -/
  entry : String := ""
  /-- For an artifact input: the verified BLAKE3 digest of the artifact bytes. -/
  artifactBlake3 : Option String := none

/-- The row keys `(tag, sub_row)` of the logical messages of `T`: those the
system's `arities` lists for it. -/
def messageKeys {F : Type} [Zero F] [One F] [Neg F] [DecidableEq F] (T : Template2 F) : List (F × F) :=
  T.logical.messages.map fun (_, tag, sub, _) => (tag, sub)

/-- The channels `(tag, sub)` of a circuit's lookups, in order. -/
def lookupChannels {F : Type} (C : Circuit F) : List (F × F) :=
  C.lookups.filterMap fun L => match L.args with
    | .const t :: .const s :: _ => some (t, s)
    | _ => none

/-- Lookups (sends and memory) of the units' rows: `mixedLookups`. -/
def mixedLookupsI {F : Type} (units : List (IWideUnit F)) : Nat :=
  (units.map fun u => u.rows * (u.chip.sends.length + u.chip.memory.length)).sum

/-- Parts of the units' rows: `mixedPartCount`. -/
def mixedPartCountI {F : Type} (units : List (IWideUnit F)) : Nat :=
  (units.map fun u => u.rows * (1 + u.chip.sends.length + u.chip.memory.length)).sum

section

variable (p : Nat) [Fact (Nat.Prime p)]

local notation "Fp" => ZMod p

local instance : Hashable Fp := ⟨fun x => hash x.val⟩

def toNat (x : Fp) : Nat := x.val

def parseTuple (j : Json) : Except String (List Fp) := do
  return (← (← j.getArr?).mapM (Export.parseField (F := Fp))).toList

def pushField (out : ByteArray) (x : Fp) : ByteArray := pushNat out (toNat p x)

def bytesOf (xs : List Fp) : ByteArray := xs.foldl (pushField p) ByteArray.empty

def mapTable (W : Nat) (tag sub : Fp) (rows : List (List Fp)) (keyBase : Nat) : Stacked Fp :=
  let n := (rows.headD []).length
  let T : Stacked Fp := {
    tag := tag
    sub := sub
    rows := rows.length
    keyBase := keyBase
    mainWidth := 1
    slices := []
    data := rows }
  { T with slices := slicesOf W n T.dataCol [] }

def romTable (W width cap : Nat) : Stacked Fp :=
  let T : Stacked Fp := {
    tag := 2
    sub := (width : Fp)
    rows := cap
    keyBase := 0
    mainWidth := 1 + width
    slices := [] }
  { T with slices := if width + 2 ≤ W then [T.keyCol :: (List.range width).map (1 + ·)]
      else chunksOf W width (1 + ·) }

def tableJson (T : Stacked Fp) : Json :=
  Json.mkObj [("tag", Export.field (toNat p) T.tag), ("sub", Export.field (toNat p) T.sub), ("rows", Json.num T.rows),
    ("key_base", Json.num T.keyBase), ("main_width", Json.num T.mainWidth),
    ("slices", Json.arr (T.slices.map fun sl => Json.arr (sl.map (Json.num ·)).toArray).toArray)]

/-- The fixed rows of instances `i0 … i1 − 1` of a template whose instance 0
has label base `kb` and id `idb`: the bytes of `Sharded.emit`. -/
def emitBlock (parts : Array (RowParts Fp)) (slots kb idb i0 i1 size : Nat) : ByteArray := Id.run do
  let mut buf := ByteArray.emptyWithCapacity size
  for i in [i0:i1] do
    let lb := kb + i * slots
    let id : Fp := ((idb + i : Nat) : Fp)
    for (pre, rm, kf, cells, mults) in parts do
      buf := buf ++ pre
      for k in [0:5] do
        buf := pushField p buf (if k = 3 then (if kf then id else 0) else rm.getD k 0)
      for c in cells do
        buf := match c with
          | some s => pushNat buf (lb + s + 1)
          | none => pushNat buf 0
      buf := buf ++ mults
  return buf

def templateJson (T : Template2 Fp) : Json :=
  (Export2.template (toNat p) T).setObjVal! "slots" (Json.arr (T.slots.map (Export.slot (toNat p))).toArray)
    |>.setObjVal! "virtual" (Json.arr (T.virtual.map (Json.num ·)).toArray)

/-- A graph as JSON in the format of `Export.parseGraph`, with `fixed_width`:
variables `width … width + fixed_width − 1` are preprocessed columns. -/
def graphJson (fixedWidth : Nat) (g : Graph Fp) : Json :=
  let node : Node Fp → Json
    | .const v => Json.arr #["const", Export.field (toNat p) v]
    | .var c => Json.arr #["var", Json.num c]
    | .add x y => Json.arr #["add", Json.num x, Json.num y]
    | .sub x y => Json.arr #["sub", Json.num x, Json.num y]
    | .neg x => Json.arr #["neg", Json.num x]
    | .mul x y => Json.arr #["mul", Json.num x, Json.num y]
  Json.mkObj [("width", Json.num g.width), ("fixed_width", Json.num fixedWidth),
    ("nodes", Json.arr (g.nodes.map node)),
    ("zeros", Json.arr (g.zeros.map (Json.num ·)).toArray),
    ("lookups", Json.arr (g.lookups.map fun (m, args) =>
      Json.arr #[Json.num m, Json.arr (args.map (Json.num ·)).toArray]).toArray)]

def circuitJson (C : Circuit Fp) : Json := graphJson p C.fixedWidth (Graph.ofCircuit C)

/-- `ix-tiling-v2-input-1`: graphs and map claims supplied by the caller. -/
def readInput1 (j : Json) : IO (Source Fp) := do
  let W ← IO.ofExcept (natField j "width")
  let shards ← IO.ofExcept (natField j "shards")
  let graphsJ ← IO.ofExcept do (← j.getObjVal? "graphs").getArr?
  let caps ← IO.ofExcept do (← (← j.getObjVal? "caps").getArr?).mapM (·.getNat?)
  let tuples ← IO.ofExcept do (← (← j.getObjVal? "tables").getArr?).mapM (parseTuple p)
  let roms ← IO.ofExcept do (← (← j.getObjVal? "rom").getArr?).mapM fun e => do
    let a ← e.getArr?
    return (← a[0]!.getNat?, ← a[1]!.getNat?)
  let romGroups ← IO.ofExcept (parseRomGroups j)
  let request ← IO.ofExcept (parseTuple p (← IO.ofExcept (j.getObjVal? "request")))
  if caps.size != graphsJ.size then throw (IO.userError "one capacity per graph")
  let units ← graphsJ.mapM fun gj => do
    let g ← IO.ofExcept (Export.parseGraph (F := Fp) gj)
    let C := g.circuit
    let U ← match gj.getObjVal? "unroll" with
      | .ok fj => do
        let stages ← IO.ofExcept (natField gj "stages")
        pure (some (← IO.ofExcept (compressUnroll C (← IO.ofExcept fj.getNat?) stages)))
      | .error _ => pure none
    return (C, U, g, none)
  return { W, shards, units, caps, tuples, roms, romGroups, request }

private def blake3Hex (bytes : ByteArray) : String :=
  String.join ((Blake3.Rust.hash bytes).val.toList.map fun b =>
    let digits := Nat.toDigits 16 b.toNat
    if digits.length == 1 then s!"0{String.ofList digits}" else String.ofList digits)

private def isHexDigest (s : String) : Bool :=
  s.length == 64 && s.all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- `ix-tiling-v2-input-2`: the configuration only. The circuits are
`Bridge.lower` of the chips of the compiled artifact (`Ixa.IChip.lower`,
equal to `Bridge.lower` by `IChip.lower_ofChip`), the map claims are the
artifact's maps called by those chips, and the request is the entry's. -/
def readInput2 (j : Json) (base : System.FilePath) : IO (Source Fp) := do
  let W ← IO.ofExcept (natField j "width")
  let shards ← IO.ofExcept (natField j "shards")
  let path : System.FilePath := ← IO.ofExcept do (← j.getObjVal? "artifact").getStr?
  let path := if path.isAbsolute then path else base / path
  let expected := (← IO.ofExcept do
    match j.getObjVal? "artifact_blake3" with
    | .ok v => v.getStr?
    | .error _ => .error "tiling_export2: missing required artifact_blake3 pin").toLower
  unless isHexDigest expected do
    throw (IO.userError s!"tiling_export2: invalid artifact_blake3 pin {expected}")
  let artifactBytes ← IO.FS.readBinFile path
  let actual := blake3Hex artifactBytes
  unless actual == expected do
    throw (IO.userError s!"tiling_export2: artifact {path} BLAKE3 {actual} differs from pinned {expected}")
  let pkg ← IO.ofExcept (Ixa.decodeChecked (F := Fp) p ZMod.val artifactBytes)
  progress s!"decoded {path}: {pkg.chips.size} chips, {pkg.callables.size} callables"
  let index : Std.HashMap String Nat := pkg.chips.zipIdx.foldl (fun m (x, i) => m.insert x.name i) {}
  let circuitsJ ← IO.ofExcept do (← j.getObjVal? "circuits").getArr?
  let resolve (cj : Json) : IO Nat :=
    match cj.getObjValAs? String "chip", cj.getObjValAs? Nat "chip_index" with
      | .ok name, _ => match index[name]? with
          | some i => pure i
          | none => throw (IO.userError s!"no chip {name} in the artifact")
      | .error _, .ok i =>
          if i < pkg.chips.size then pure i else throw (IO.userError s!"no chip {i} in the artifact")
      | .error _, .error _ => throw (IO.userError "a circuit names no chip")
  let mut units := #[]
  let mut caps := #[]
  for cj in circuitsJ do
    let i ← resolve cj
    let name := pkg.chips[i]!.name
    let cap ← IO.ofExcept (natField cj "cap")
    let unroll := (cj.getObjValAs? Bool "unroll").toOption.getD false
    let C := pkg.chips[i]!.lower pkg.idOf
    let U ← if unroll then do
        let stages ← IO.ofExcept (natField cj "stages")
        pure (some (← IO.ofExcept (compressUnroll C (pkg.idOf name) stages)))
      else pure none
    units := units.push (C, U, Graph.ofCircuit C, some (name, i))
    caps := caps.push cap
  let laid := units.filterMap (·.2.2.2)
  let called : Std.HashSet String := laid.foldl (fun s (_, i) =>
    pkg.chips[i]!.sends.foldl (fun s x => s.insert x.channel) s) {}
  let tuples := (pkg.claims called.contains).toArray
  let roms ← IO.ofExcept do (← (← j.getObjVal? "rom").getArr?).mapM fun e => do
    let a ← e.getArr?
    return (← a[0]!.getNat?, ← a[1]!.getNat?)
  let romGroups ← IO.ofExcept (parseRomGroups j)
  let widths : List Nat := (laid.toList.flatMap fun (_, i) => pkg.chips[i]!.memory.map (·.values.length)).dedup
  for w in widths do
    unless roms.any (·.1 == w) do throw (IO.userError s!"no ROM capacity for width {w}")
  let entry ← match j.getObjValAs? String "entry" with
    | .ok name => pure name
    | .error _ => match laid[0]? with
      | some (name, _) => pure name
      | none => throw (IO.userError "no circuits")
  let some e := index[entry]? | throw (IO.userError s!"no entry chip {entry}")
  let x := pkg.chips[e]!
  let request : List Fp := (Bridge.CALL : Fp) :: (pkg.idOf entry : Fp) ::
    List.replicate (x.inputs.length + x.output.length) 0
  let chips := laid.map fun (_, i) => pkg.chips[i]!
  let callables := pkg.callables
  let wideJ ← match j.getObjVal? "wide" with
    | .ok wj => IO.ofExcept wj.getArr?
    | .error _ => pure #[]
  let wide ← wideJ.mapM fun wj => do return (← resolve wj, ← IO.ofExcept (natField wj "cap"))
  let artifactBlake3 := some expected
  return { W, shards, units, caps, tuples, roms, romGroups, request, chips, callables, pkg := some pkg, wide, entry, artifactBlake3 }

/-- The channels of the units' lookups with a row key outside `present`. -/
def missingChannels (idOf : String → Nat) (W : Nat) (present : Std.HashSet (Fp × Fp))
    (units : List (IWideUnit Fp)) : List (Fp × Fp) :=
  (units.flatMap fun u => (u.looks idOf).filterMap fun l =>
    if (l.rowKeysS W).all (present.contains ·.1) then none else some (l.tag, l.sub)).dedup

/-- Carriers for the channels the wide units use but no laid-out template
carries. `WLook.check` needs every row key of a wide lookup to have the
system's arity (and chunk role), which only a template's messages give, and
`mixed_heap_sound` needs every template to be `unitCircuit` of a chip of the
plan. So a carrier is a chip of the artifact, lowered like the laid-out ones
with capacity 0, that has a lookup on the channel. Chips that are neither laid
out nor wide are tried first. When none carries the channel, a wide unit's own
chip is the carrier (a "self-carrier"): at capacity 0 its template adds no
instance and no ledger entry, only the arities and roles of its messages,
which `Layout.arities` reads from templates; `mixed_heap_sound` asks only that
the template be `unitCircuit` of a chip of the plan, which the wide chip is.
This holds for wide units with a chunked receive too: `System.receivers` lists
only templates of positive capacity, so a capacity-0 carrier's receive does
not count as an in-system receiver of the unit's channel. Returns per carrier
its chip index, wide circuit, lowered template and merged circuit. -/
def chooseCarriers (W : Nat) (pkg : Ixa.Package Fp) (wideUnits : List (IWideUnit Fp))
    (wideIdx laidIdx : Std.HashSet Nat) (templates : List (Template2 Fp)) (compactCarries : Bool := false) :
    Except String (Array (Nat × Circuit Fp × Template2 Fp × Circuit Fp)) := do
  let idOf := pkg.idOf
  let mut present : Std.HashSet (Fp × Fp) := templates.foldl (fun s T => (messageKeys T).foldl (·.insert ·) s) {}
  let n := pkg.chips.size
  let order := (List.range n).filter (!wideIdx.contains ·) ++ (List.range n).filter (wideIdx.contains ·)
  let mut out := #[]
  for _ in [0:n + 1] do
    match missingChannels p idOf W present wideUnits with
    | [] => return out
    | ch :: _ =>
      let mut found := none
      for i in order do
        if laidIdx.contains i || out.any (·.1 == i) then continue
        let C := pkg.chips[i]!.lower idOf
        let chs := lookupChannels C
        unless chs.contains ch do continue
        if let .ok (T, C', _) := lowerCircuit W C none (compactCarries := compactCarries) then
          found := some (i, C, T, C')
          break
      let some (i, C, T, C') := found
        | throw s!"no chip can carry channel ({toNat p ch.1}, {toNat p ch.2}) of a wide unit"
      present := (messageKeys T).foldl (·.insert ·) present
      if (missingChannels p idOf W present wideUnits).contains ch then
        throw s!"carrier {pkg.chips[i]!.name} does not carry the row keys of channel ({toNat p ch.1}, {toNat p ch.2})"
      out := out.push (i, C, T, C')
  throw "carrier selection did not terminate"

/-- Fast activated-chip enable checker delegating active rows (`sel = 1`) to
`Aiur.Tiling.Bridge.checkChipEnables` while verifying selector booleanity and
`sel = 0` enable silence directly on `x.constraints`. -/
def checkIChipFast {F : Type} [Field F] [DecidableEq F] (x : Ixa.IChip F) : Bool :=
  let sel := x.activation
  let ns := Bridge.norms x.constraints
  let selBool := Bridge.boolDirectN ns (.var sel)
  let silentOk (e : Scalar.Circuit.ArithExpr F) : Bool :=
    Poly.Identical (Poly.ofExpr (Bridge.substVar sel 0 e)) ([] : Poly F) ||
    let split := Poly.norm (Poly.ofExpr (.mul (.sub (.const 1) (.var sel)) e))
    ns.any fun n => n == split
  let dummy : Circuit.Chip F := {
    name := x.name
    numVars := sel
    inputs := []
    output := ⟨.tuple [], []⟩
    constraints := x.constraints.map (Bridge.substVar sel 1)
    sends := x.sends.map fun s => ⟨s.channel, [], ⟨.tuple [], []⟩, Bridge.substVar sel 1 s.enable⟩
    memory := x.memory.map fun m => ⟨.const 0, ⟨.tuple [], []⟩, Bridge.substVar sel 1 m.enable⟩
  }
  selBool &&
    x.sends.all (fun s => silentOk s.enable) &&
    x.memory.all (fun m => silentOk m.enable) &&
    Bridge.checkChipEnables dummy

/-- Soundness of `checkIChipFast`: on any assignment satisfying `x.constraints`,
every send and memory enable of `x` evaluates to `0` or `1`. -/
theorem checkIChipFast_sound {F : Type} [Field F] [DecidableEq F] {x : Ixa.IChip F}
    (ok : checkIChipFast x = true) {w : Scalar.Circuit.Var → F}
    (sat : Scalar.Circuit.Satisfies x.constraints w) :
    (∀ s ∈ x.sends, s.enable.denote w = 0 ∨ s.enable.denote w = 1) ∧
      (∀ m ∈ x.memory, m.enable.denote w = 0 ∨ m.enable.denote w = 1) := by
  unfold checkIChipFast at ok
  simp only [Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨⟨hsel, hsends⟩, hmems⟩, hchip⟩ := ok
  rw [Bridge.boolDirectN_eq] at hsel
  have hselVal : w x.activation = 0 ∨ w x.activation = 1 := by
    simpa [Scalar.Circuit.ArithExpr.denote] using Bridge.boolDirect_sound hsel sat
  rcases hselVal with h0 | h1
  · have silentZero : ∀ e : Scalar.Circuit.ArithExpr F,
        (Poly.Identical (Poly.ofExpr (Bridge.substVar x.activation 0 e)) ([] : Poly F) ||
          (Bridge.norms x.constraints).any
            (fun n => n == Poly.norm (Poly.ofExpr (.mul (.sub (.const 1) (.var x.activation)) e)))) = true →
        e.denote w = 0 := by
      intro e he
      simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at he
      rcases he with hid | ⟨n, hn, heq⟩
      · have hden := Poly.Identical.denote w hid
        rw [Poly.denote_ofExpr] at hden
        have hsub : Scalar.Circuit.ArithExpr.denote w (Bridge.substVar x.activation 0 e) =
            Scalar.Circuit.ArithExpr.denote w e := Bridge.substVar_denote x.activation 0 w h0 e
        rw [hsub] at hden
        simpa [Poly.denote] using hden
      · unfold Bridge.norms at hn
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
        have hid : Poly.Identical (Poly.ofExpr c)
            (Poly.ofExpr (.mul (.sub (.const 1) (.var x.activation)) e)) := by
          simpa [Poly.Identical] using heq
        have hden := Poly.Identical.denote w hid
        rw [Poly.denote_ofExpr, Poly.denote_ofExpr, sat c hc] at hden
        simp only [Scalar.Circuit.ArithExpr.denote, h0, sub_zero, one_mul] at hden
        exact hden.symm
    exact ⟨fun s hs => Or.inl (silentZero s.enable (hsends s hs)),
      fun m hm => Or.inl (silentZero m.enable (hmems m hm))⟩
  · have hsat1 : Scalar.Circuit.Satisfies (x.constraints.map (Bridge.substVar x.activation 1)) w := by
      intro q hq
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
      have hsub : Scalar.Circuit.ArithExpr.denote w (Bridge.substVar x.activation 1 c) =
          Scalar.Circuit.ArithExpr.denote w c := Bridge.substVar_denote x.activation 1 w h1 c
      rw [hsub]
      exact sat c hc
    obtain ⟨hS, hM⟩ := Bridge.checkChipEnables_unactivated_sound hchip hsat1
    constructor
    · intro s hs
      have h := hS ⟨s.channel, [], ⟨.tuple [], []⟩, Bridge.substVar x.activation 1 s.enable⟩
        (List.mem_map.mpr ⟨s, hs, rfl⟩)
      simpa [Bridge.substVar_denote x.activation 1 w h1 s.enable] using h
    · intro m hm
      have h := hM ⟨.const 0, ⟨.tuple [], []⟩, Bridge.substVar x.activation 1 m.enable⟩
        (List.mem_map.mpr ⟨m, hm, rfl⟩)
      simpa [Bridge.substVar_denote x.activation 1 w h1 m.enable] using h

def run (field : FieldChoice) (opts : CliOptions) (t0 : Nat) (j : Json) (base : System.FilePath)
    (output fixedPath : String) (tablesPath : Option String) : IO UInt32 := do
  if opts.singleCircuit then
    if tablesPath.isNone then
      IO.eprintln "--single-circuit requires compact mode (pass tables.bin)"; return 1
    if fixedPath != "-" && tablesPath == some fixedPath then
      IO.eprintln "fixed.bin and tables.bin must be distinct paths"; return 1
  let fmt ← IO.ofExcept ((← IO.ofExcept (j.getObjVal? "format")).getStr?)
  let src ← match fmt with
    | "ix-tiling-v2-input-1" => readInput1 p j
    | "ix-tiling-v2-input-2" => readInput2 p j base
    | _ => do IO.eprintln s!"unexpected input format {fmt}"; return 1
  let { W, shards, units, caps, tuples, roms, romGroups, request, chips, callables, pkg, wide, entry, artifactBlake3 } :=
    src
  if let some groups := romGroups then
    if tablesPath.isNone then
      IO.eprintln "\"rom_groups\" needs the compact tables (tables.bin)"; return 1
    if let .error e := checkRomGroups roms.toList groups then
      IO.eprintln s!"rom_groups refused: {e}"; return 1
  if opts.singleCircuit && !wide.isEmpty then
    IO.eprintln "--single-circuit does not support mixed \"wide\" units"; return 1
  if let some maxBits := field.maxDepthBits then
    if let some pkg := pkg then
      unless pkg.limbs.sum ≤ maxBits do
        IO.eprintln s!"depth limbs sum to {pkg.limbs.sum} bits, exceeding {field.name} limit {maxBits}"; return 1
  let compactCarries := (j.getObjValAs? Bool "compact_carries").toOption.getD false
  let mut units := units
  let mut caps := caps
  let mut tuples := tuples
  let mut chips := chips
  let t1 ← IO.monoMsNow
  progress s!"read {units.size} circuits and {tuples.size} map rows ({field.name}) in {t1 - t0} ms"
  let mut circuits : Array (Circuit Fp) := #[]
  let mut templates : Array (Template2 Fp) := #[]
  for ((C, U, g, _), k) in units.toList.zipIdx do
    match lowerCircuit W C U g compactCarries with
    | .ok (T, C', _) =>
        templates := templates.push T
        circuits := circuits.push C'
    | .error e => IO.eprintln s!"circuit {k}: {e}"; return 1
  -- Wide units: ids after the narrow ones, carriers for their channels.
  let mut wideUnits : List (IWideUnit Fp) := []
  let mut carrierAt : Array Nat := #[]
  if !wide.isEmpty then
    let some pkg := pkg | IO.eprintln "\"wide\" needs an artifact input"; return 1
    if tablesPath.isNone then IO.eprintln "\"wide\" needs the compact tables (tables.bin)"; return 1
    let narrowIds := shards * caps.toList.sum
    let mut kb := narrowIds
    for (i, cap) in wide do
      wideUnits := wideUnits ++ [⟨pkg.chips[i]!, kb, cap⟩]
      kb := kb + cap
    let wideIdx : Std.HashSet Nat := wide.foldl (fun s (i, _) => s.insert i) {}
    let laidIdx : Std.HashSet Nat := units.foldl (fun s u => match u.2.2.2 with
      | some (_, i) => s.insert i
      | none => s) {}
    -- A chip is laid out once: narrow (in `circuits`) or wide, not both, and
    -- not twice as a wide unit.
    if let some (i, _) := wide.find? (laidIdx.contains ·.1) then
      IO.eprintln s!"chip {pkg.chips[i]!.name} is laid out both narrow and wide"; return 1
    unless wideIdx.size == wide.size do IO.eprintln "a chip is laid out twice as a wide unit"; return 1
    match chooseCarriers p W pkg wideUnits wideIdx laidIdx templates.toList compactCarries with
    | .error e => IO.eprintln e; return 1
    | .ok cs =>
      for (i, C, T, C') in cs do
        carrierAt := carrierAt.push units.size
        units := units.push (C, none, Graph.ofCircuit C, some (pkg.chips[i]!.name, i))
        caps := caps.push 0
        templates := templates.push T
        circuits := circuits.push C'
        chips := chips.push pkg.chips[i]!
      progress s!"{wideUnits.length} wide units ({(wideUnits.map (·.rows)).sum} rows), carriers {cs.toList.map fun c => pkg.chips[c.1]!.name}"
    -- Map claims and ROM widths of every laid-out chip and wide unit.
    let used := chips.toList ++ wideUnits.map (·.chip)
    let called : Std.HashSet String := used.foldl (fun s x => x.sends.foldl (fun s y => s.insert y.channel) s) {}
    tuples := (pkg.claims called.contains).toArray
    for w in (used.flatMap fun x => x.memory.map (·.values.length)).dedup do
      unless roms.any (·.1 == w) do IO.eprintln s!"no ROM capacity for width {w}"; return 1
    chips := chips ++ (wideUnits.map (·.chip)).toArray
  let t2 ← IO.monoMsNow
  progress s!"lowered in {t2 - t1} ms"
  let L : Periodic.Layout Fp := ⟨circuits.toList, templates.toList, caps.toList⟩
  let S : Sharded Fp := {
    width := W
    shards := List.replicate shards L
    buses := busesOf (toNat p) templates.toList }
  let checked := Task.spawn (prio := .dedicated) fun _ => S.check
  let t3 ← IO.monoMsNow
  let part := Part.request W request
  unless part.checkRequest S.system request && S.checkRequest2 part do
    IO.eprintln "the entry request is rejected"; return 1
  -- Map tables: consecutive rows of one channel.
  let mut tables : Array (Stacked Fp) := #[]
  let mut group : Array (List Fp) := #[]
  let mut key : Option (Fp × Fp) := none
  let mut mapBase := shards * caps.toList.sum
  for t in tuples.toList ++ [[]] do
    let k := match t with
      | tag :: sub :: _ => some (tag, sub)
      | _ => none
    if k != key || t.isEmpty then
      if let some (tag, sub) := key then
        tables := tables.push (mapTable p W tag sub group.toList mapBase)
        mapBase := mapBase + group.size
      group := #[]
      key := k
    unless t.isEmpty do group := group.push (t.drop 2)
  for (width, cap) in roms do
    tables := tables.push (romTable p W width cap)
  -- The compact tables and their check exist only in compact mode: a spawned
  -- task keeps the process alive until it finishes, even if nothing reads it.
  let compact : List (Compact Fp) := if tablesPath.isNone then [] else
    match romGroups with
    | none => [Compact.ofMaps W tuples.toList (shards * caps.toList.sum), Compact.ofRoms W roms.toList]
    | some groups => Compact.ofMaps W tuples.toList (shards * caps.toList.sum) :: groups.map (ofRomSlices W)
  let compactChecked : Task Bool := if tablesPath.isNone then .pure true else
    Task.spawn (prio := .dedicated) fun _ => Periodic.checkTables S (toNat p) compact
  if tablesPath.isSome then tables := #[]
  -- `wideOk` of `mixed_heap_sound` (`checkMixedI_ofUnit`).
  let wideFinal := wideUnits
  let mixedChecked : Task Bool := if wideUnits.isEmpty then .pure true else
    Task.spawn (prio := .dedicated) fun _ =>
      checkMixedI S ((pkg.map (·.idOf)).getD fun _ => 0) (toNat p) compact wideFinal
  let tablesFinal := tables
  let tablesChecked := Task.spawn (prio := .dedicated) fun _ =>
    ((tablesFinal.toList.filter fun T => !(T.check S && (T.checkMap || T.checkRom))).map
      (fun T => (toNat p T.tag, toNat p T.sub)),
    decide (tablesFinal.toList.map fun T => (T.tag, T.sub)).Nodup)
  let t4 ← IO.monoMsNow
  -- Closed-form sizes of one chip layout.
  let ts := templates.toList
  let keysPer := ((ts.zip caps.toList).map fun (T, c) => c * T.slots.length).sum
  let places := ((ts.zip caps.toList).map fun (T, c) => c * T.rows.length).sum
  let idsPer := caps.toList.sum
  let lookupParts := shards * ((circuits.toList.zip caps.toList).map fun (C, c) => c * C.lookups.length).sum
  let wideLookups := shards * ((units.toList.zip caps.toList).map fun ((C, U, _), c) =>
    c * (U.map (·.bodies.length)).getD 1 * C.lookups.length).sum
  let tableRows := if tablesPath.isSome then (compact.map (·.parts.length)).sum
    else (tables.toList.map (·.rows)).sum
  let fw := (fixedRow W (fun _ _ => (0 : Fp)) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0)).length
  let bounds : List (String × Nat) := [
    ("codes", (S.buses.map (·.2.1)).foldl max 0 + 1),
    ("labels", copyKey (shards * (keysPer + 1)) + 1),
    ("shadow", keysPer + 1 + places * W),
    ("instances", shards * idsPer),
    ("keys", (tables.toList.map fun T => T.keyBase + T.rows).foldl max 0),
    ("parts", lookupParts + 1 + tableRows + 1 + mixedPartCountI wideUnits),
    ("lookups", max (lookupParts + 16 * shards * idsPer) wideLookups + 1 + mixedLookupsI wideUnits)]
  let bound := (bounds.map (·.2)).foldl max 0 + 1
  let capacityRows := shards * ((units.toList.zip caps.toList).map fun ((_, U, _), c) =>
    c * (U.map (·.bodies.length)).getD 1).sum + (wideUnits.map (·.rows)).sum
  unless capacityRows ≤ 2 ^ 39 do IO.eprintln s!"{capacityRows} chip rows exceed 2^39"; return 1
  unless 3 < bound do IO.eprintln s!"bound {bound} does not exceed 3"; return 1
  unless bound ≤ field.maxBound do
    IO.eprintln s!"bound {bound} exceeds {field.name} limit {field.maxBound}"; return 1
  -- From an artifact: `enablesOk` (`IChip.checkEnables_ofChip` / `checkIChipFast_sound`)
  -- for every laid-out chip, and distinct callable names, so `idOf` is injective.
  if let some x := chips.find? (fun x => !x.checkEnables bound && !checkIChipFast x) then
    IO.eprintln s!"checkEnables rejects {x.name}"; return 1
  unless decide callables.toList.Nodup do IO.eprintln "two callables share a name"; return 1
  -- `ids`/`idBound` of `Shaped` (`Ixa.ids_ofChip`): every channel of every
  -- chip of the artifact, its maps and the entry is a callable, and there are
  -- at most `bound` callables.
  if let some pkg := pkg then
    unless pkg.checkIds bound entry do
      IO.eprintln "a channel is not a callable, or there are more callables than the bound"; return 1
    -- `claimsIn` (`Compiled.claimsIn_of_maps`): the range maps of the depth
    -- limbs are package maps; `entryPlain` (`Ixa.recursive_of_column`).
    unless pkg.checkRanges do IO.eprintln "a depth range map is not a package map"; return 1
    unless pkg.checkEntryPlain entry do IO.eprintln s!"the entry {entry} is recursive or has no chip"; return 1
  -- Pre-index `S.buses` once (`O(1)` lookup vs `O(#buses)` per cell in `Compact.rowFixed`).
  let busMap : Std.HashMap (Fp × Fp) (Nat × Bool) :=
    S.buses.foldl (fun m ((tag, sub), code, lane) => m.insert (tag, sub) (code, lane)) {}
  let emitCompactRow (out : ByteArray) (nFixed : Nat) (q : CPart Fp) (c : Nat) : ByteArray := Id.run do
    let (code, lane) := busMap.getD (q.rowKey c) (0, false)
    let mut buf := pushNat out (if lane then 1 else 0)
    buf := pushNat buf (if lane then 0 else 1)
    buf := pushNat buf (code % p)
    let cells := q.rowCells c
    for j in [0:nFixed] do
      buf := pushField p buf (cells.getD j 0)
    return buf
  -- Cross-check `emitCompactRow` against `Compact.rowFixed` on the first row of each compact table.
  for T in compact do
    if let some q0 := T.parts.head? then
      if q0.nrows > 0 then
        let cfw := 3 + T.nFixed
        let fast0 := emitCompactRow ByteArray.empty T.nFixed q0 0
        let spec0 := bytesOf p ((List.range cfw).map (Compact.rowFixed S.buses q0 0))
        unless fast0.data == spec0.data do
          IO.eprintln "compact row writer differs from Compact.rowFixed"; return 1
  -- The fixed matrix (default multi-circuit or packed `--single-circuit`).
  let mut t5 := t4
  let mut t6 := t3
  let mut singleCircuitFields : List (String × Json) := []
  if opts.singleCircuit then
    let HT : Nat → Nat := fun t => (compact[t]?.map (·.rows)).getD 0
    -- Resolve `packedRows` from the raw constituent heights (`places` for shards,
    -- `T.rows` for compact tables), then construct every shard at full height
    -- `H k := packedRows`. Because `S.fixedAt (S.layout k) p c = 0` for `p ≥ places`,
    -- giving shards `rows = packedRows` is sound (`places ≤ packedRows`) and avoids
    -- allocating a spurious per-shard `active_col` (keeping constraint degree ≤ 3
    -- instead of bumping 3 → 4!).
    let rawAirs : List (WideStage.Air Fp) :=
      SingleCircuit.compactSystemAirs S (fun _ => places) compact HT
    let packedRows ← match resolvePackedRows opts rawAirs with
      | .ok r => pure r
      | .error e => IO.eprintln e; return 1
    let H : Nat → Nat := fun _ => packedRows
    let airs : List (WideStage.Air Fp) := SingleCircuit.compactSystemAirs S H compact HT
    unless SingleCircuit.allInBounds airs do
      IO.eprintln "SingleCircuit.allInBounds rejected a constituent circuit"; return 1
    let packed : WideStage.Air Fp := SingleCircuit.pack airs packedRows
    unless SingleCircuit.Circuit.inBounds packed.circuit do
      IO.eprintln "packed single circuit failed Circuit.inBounds"; return 1
    -- Build per-row fixed bytes for each compact table in parallel (`Compact.rowFixed`
    -- equals `Compact.fixedAt` by `fixedAt_offset`).
    let mut compactRowTables : Array (Array ByteArray × ByteArray × Nat × Nat) := #[]
    for T in compact do
      let cfw := 3 + T.nFixed
      let partsArr := T.parts.toArray
      let chunkSize := max 1 ((partsArr.size + 31) / 32)
      let mut tasks : Array (Task (Array ByteArray)) := #[]
      let mut off := 0
      while off < partsArr.size do
        let stop := min partsArr.size (off + chunkSize)
        let slice := partsArr.extract off stop
        tasks := tasks.push (Task.spawn fun _ => Id.run do
          let mut out : Array ByteArray := #[]
          for q in slice do
            for c in List.range q.nrows do
              out := out.push (emitCompactRow ByteArray.empty T.nFixed q c)
          return out)
        off := stop
      let mut cRows : Array ByteArray := Array.mkEmpty T.rows
      for tk in tasks do
        cRows := cRows ++ tk.get
      if cRows.size != T.rows then
        IO.eprintln s!"built {cRows.size} compact rows for {T.rows}"; return 1
      compactRowTables := compactRowTables.push (cRows, bytesOf p (List.replicate cfw 0), T.rows, cfw)
    -- Precompute per-template static byte parts and verify `fast` == `Sharded.emit`
    -- (`Sharded.emit_eq` proves `Sharded.emit` == `Sharded.fixedAt`), then stream
    -- packed single-circuit rows in parallel blocks without materializing `places`
    -- individual `ByteArray`s or calling `L.shadow` (`O(places)` linked list per lookup).
    let mut templateRuns : Array (Array (RowParts Fp) × Nat × Nat × Nat × Nat × Nat) := #[]
    let mut kb := 0
    let mut idb := 0
    let mut placeCursor := 0
    for (T, cap) in ts.zip caps.toList do
      let table := Sharded.multTable T
      let mut parts : Array (RowParts Fp) := #[]
      for (row, r) in T.rows.zipIdx do
        let cells := T.rowCells row
        unless cells.all (fun c => c.all (· < T.slots.length)) do
          IO.eprintln "a physical cell is outside the slots"; return 1
        let pre := S.staticCols T row
        let rm := (List.range 5).map (row.rowMsg T S.buses 0)
        let mults := (List.range W).map (Sharded.multOf T table r)
        let full := bytesOf p (S.emit pre rm (row.keyFlag T) cells mults kb ((idb : Nat) : Fp))
        let cellsA := ((List.range W).map fun j => cells.getD j none).toArray
        let fast := Id.run do
          let mut out := bytesOf p pre
          for k in [0:5] do
            out := pushField p out (if k = 3 then (if row.keyFlag T then ((idb : Nat) : Fp) else 0) else rm.getD k 0)
          for c in cellsA do
            out := match c with
              | some s => pushNat out (kb + s + 1)
              | none => pushNat out 0
          return out ++ bytesOf p mults
        unless fast.data == full.data do
          IO.eprintln "the byte writer differs from Sharded.emit"; return 1
        parts := parts.push (bytesOf p pre, rm, row.keyFlag T, cellsA, bytesOf p mults)
      let span := cap * parts.size
      if span > 0 then
        templateRuns := templateRuns.push (parts, T.slots.length, kb, idb, placeCursor, placeCursor + span)
      placeCursor := placeCursor + span
      kb := kb + cap * T.slots.length
      idb := idb + cap
    if placeCursor != places then
      IO.eprintln s!"template runs cover {placeCursor} rows for {places} places"; return 1
    let zeroShardRow := bytesOf p (List.replicate fw 0)
    let oneBytes := pushField p ByteArray.empty 1
    let zeroBytes := pushField p ByteArray.empty 0
    -- Append one shard row's fixed bytes at row index `idx` into `out` in O(log(#templates)).
    let appendShardRow (out : ByteArray) (idx : Nat) : ByteArray :=
      if idx >= places then out ++ zeroShardRow
      else Id.run do
        let mut lo := 0
        let mut hi := templateRuns.size
        while lo + 1 < hi do
          let mid := (lo + hi) / 2
          if templateRuns[mid]!.2.2.2.2.1 <= idx then lo := mid else hi := mid
        let (parts, slots, kb0, idb0, pStart, _) := templateRuns[lo]!
        let rel := idx - pStart
        let tlen := parts.size
        let inst := rel / tlen
        let rIdx := rel % tlen
        let (pre, rm, kf, cells, mults) := parts[rIdx]!
        let lb := kb0 + inst * slots
        let id : Fp := ((idb0 + inst : Nat) : Fp)
        let mut rowBuf := out ++ pre
        for k in [0:5] do
          rowBuf := pushField p rowBuf (if k = 3 then (if kf then id else 0) else rm.getD k 0)
        for c in cells do
          rowBuf := match c with
            | some s => pushNat rowBuf (lb + s + 1)
            | none => pushNat rowBuf 0
        return rowBuf ++ mults
    let appendFastRow (out : ByteArray) (i : Nat) : ByteArray := Id.run do
      let mut row := out
      for _ in [0:shards] do
        row := appendShardRow row i
      for (cRows, zeroCRow, tRows, _) in compactRowTables do
        row := row ++ cRows.getD i zeroCRow
        if tRows < packedRows then
          row := row ++ (if i < tRows then oneBytes else zeroBytes)
      return row
    let countEncodedFields (b : ByteArray) : Option Nat := Id.run do
      let mut pos := 0
      let mut cnt := 0
      while pos < b.size do
        let len := (b.get! pos).toNat
        pos := pos + 1 + len
        if pos > b.size then return none
        cnt := cnt + 1
      return some cnt
    -- Validate `packed.fixed` directly against `SingleCircuit.packFixed` on small
    -- layouts (where `L.shadow` is cheap), and always validate exact encoded column
    -- counts on every boundary row.
    let packedFw := packed.circuit.fixedWidth
    let checkRows :=
      (boundaryRows airs packedRows ++
        (if 0 < places && places < packedRows then [places - 1, places] else [])).eraseDups
    for i in checkRows do
      let fastBytes := appendFastRow ByteArray.empty i
      unless countEncodedFields fastBytes == some packedFw do
        IO.eprintln s!"single-circuit fixed row {i} encoded {countEncodedFields fastBytes} fields, expected {packedFw}"; return 1
      if places ≤ 16384 then
        let mut specVals : Array Fp := Array.mkEmpty packedFw
        for c in [0:packedFw] do
          let v1 := packed.fixed i c
          let v2 := SingleCircuit.packFixed packedRows airs i c
          unless v1 == v2 do
            IO.eprintln s!"packed.fixed differs from SingleCircuit.packFixed at ({i}, {c})"; return 1
          specVals := specVals.push v1
        let specBytes := bytesOf p specVals.toList
        unless fastBytes.data == specBytes.data do
          IO.eprintln s!"single-circuit fixed writer differs from SingleCircuit.packFixed at row {i}"; return 1
    if fixedPath != "-" then
      let h ← IO.FS.Handle.mk fixedPath .write
      h.write (pushU64 (pushU64 "IXTLFX01".toUTF8 packedRows) packedFw)
      let blockRows := 1 <<< 15
      let mut pending : Array (Task ByteArray) := #[]
      let mut rowCursor := 0
      while rowCursor < packedRows do
        let blockEnd := min packedRows (rowCursor + blockRows)
        let (a, b) := (rowCursor, blockEnd)
        pending := pending.push (Task.spawn fun _ => Id.run do
          let mut out := ByteArray.emptyWithCapacity ((b - a) * (packedFw * 3))
          for i in [a:b] do
            out := appendFastRow out i
          return out)
        if pending.size ≥ 32 then
          h.write pending[0]!.get
          pending := pending.extract 1 pending.size
        rowCursor := blockEnd
      for t in pending do
        h.write t.get
      h.flush
    if let some path := tablesPath then
      if path != "-" then
        let h ← IO.FS.Handle.mk path .write
        for (cRows, _, tRows, cfw) in compactRowTables do
          h.write (pushU64 (pushU64 "IXTLFX01".toUTF8 tRows) cfw)
          let mut chunk := ByteArray.empty
          for row in cRows do
            chunk := chunk ++ row
            if chunk.size ≥ 1 <<< 20 then
              h.write chunk
              chunk := ByteArray.empty
          if chunk.size > 0 then
            h.write chunk
        h.flush
    t5 := ← IO.monoMsNow
    progress s!"single-circuit fixed matrix of {packedRows} rows × {packedFw} columns in {t5 - t4} ms"
    unless checked.get do IO.eprintln "Sharded.check rejected the layout"; return 1
    t6 := ← IO.monoMsNow
    progress s!"Sharded.check accepted {t6 - t3} ms after it started"
    unless compactChecked.get do IO.eprintln "checkTables rejected the compact tables"; return 1
    progress s!"compact tables accepted: {compact.map (·.rows)} rows"
    let constituentJson (kind : String) (index idx : Nat) (a : WideStage.Air Fp)
        (extra : List (String × Json) := []) : Json :=
      let mOff := SingleCircuit.mainOffset airs idx
      let fOff := SingleCircuit.fixedOffset airs packedRows idx
      let baseFields : List (String × Json) := [
        ("kind", Json.str kind),
        ("index", Json.num index),
        ("rows", Json.num a.rows),
        ("main_offset", Json.num mOff),
        ("main_width", Json.num a.circuit.width),
        ("fixed_offset", Json.num fOff),
        ("fixed_width", Json.num a.circuit.fixedWidth)]
      let actFields : List (String × Json) :=
        if SingleCircuit.needsAct packedRows a then
          [("active_col", Json.num (fOff + a.circuit.fixedWidth))]
        else []
      Json.mkObj (baseFields ++ actFields ++ extra)
    let shardConstituents : Array Json := ((List.range shards).map fun k =>
      constituentJson "shard" k k (SingleCircuit.shardAir S k packedRows)).toArray
    let compactConstituents : Array Json := (compact.zipIdx.map fun (T, t) =>
      let ckind := if t == 0 then "maps" else "roms"
      constituentJson "compact" t (shards + t) (SingleCircuit.compactAir S T T.rows)
        [("compact_kind", Json.str ckind)]).toArray
    let packedCircuit := SingleCircuit.packCircuit airs packedRows
    singleCircuitFields := [("single_circuit", Json.mkObj [
      ("num_circuits", Json.num 1),
      ("rows", Json.num packedRows),
      ("main_width", Json.num packedCircuit.width),
      ("fixed_width", Json.num packedCircuit.fixedWidth),
      ("num_constraints", Json.num packedCircuit.constraints.length),
      ("num_lookups", Json.num packedCircuit.lookups.length),
      ("constituents", Json.arr (shardConstituents ++ compactConstituents)),
      ("circuit", circuitJson p packedCircuit)])]
    progress s!"single-circuit packed {airs.length} constituents -> 1 circuit ({packedRows} rows × {packedCircuit.width} main, {packedCircuit.fixedWidth} fixed, {packedCircuit.constraints.length} constraints, {packedCircuit.lookups.length} lookups)"
  else
    let mut written := 0
    if fixedPath != "-" then
      let h ← IO.FS.Handle.mk fixedPath .write
      h.write (pushU64 (pushU64 "IXTLFX01".toUTF8 places) fw)
      let mut buf : ByteArray := ByteArray.empty
      let mut kb := 0
      let mut idb := 0
      let mut pending : Array (Task ByteArray) := #[]
      for (T, cap) in ts.zip caps.toList do
        let table := Sharded.multTable T
        -- Per row: the bytes of the instance-independent segments of `emit`.
        let mut parts : Array (RowParts Fp) := #[]
        for (row, r) in T.rows.zipIdx do
          let cells := T.rowCells row
          unless cells.all (fun c => c.all (· < T.slots.length)) do
            IO.eprintln "a physical cell is outside the slots"; return 1
          let pre := S.staticCols T row
          let rm := (List.range 5).map (row.rowMsg T S.buses 0)
          let mults := (List.range W).map (Sharded.multOf T table r)
          let full := bytesOf p (S.emit pre rm (row.keyFlag T) cells mults kb ((idb : Nat) : Fp))
          let cellsA := ((List.range W).map fun j => cells.getD j none).toArray
          let fast := Id.run do
            let mut out := bytesOf p pre
            for k in [0:5] do
              out := pushField p out (if k = 3 then (if row.keyFlag T then ((idb : Nat) : Fp) else 0) else rm.getD k 0)
            for c in cellsA do
              out := match c with
                | some s => pushNat out (kb + s + 1)
                | none => pushNat out 0
            return out ++ bytesOf p mults
          unless fast.data == full.data do
            IO.eprintln "the byte writer differs from Sharded.emit"; return 1
          parts := parts.push (bytesOf p pre, rm, row.keyFlag T, cellsA, bytesOf p mults)
        -- Blocks of about 2^16 rows; at most 64 blocks are in flight.
        let rows := max 1 T.rows.length
        let per := max 1 ((1 <<< 16) / rows)
        let rowBytes := (parts.toList.map fun (pre, _, _, _, mults) => pre.size + mults.size + 6 * 5 + 6 * W).sum
        let mut i := 0
        while i < cap do
          let j := min cap (i + per)
          let (ps, sl, k0, d0, a, b) := (parts, T.slots.length, kb, idb, i, j)
          pending := pending.push (Task.spawn fun _ => emitBlock p ps sl k0 d0 a b ((b - a) * rowBytes))
          written := written + (j - i) * T.rows.length
          if pending.size ≥ 64 then
            h.write pending[0]!.get
            pending := pending.extract 1 pending.size
          i := j
        kb := kb + cap * T.slots.length
        idb := idb + cap
      for t in pending do
        h.write t.get
      h.write buf
      h.flush
      if written != places then IO.eprintln s!"wrote {written} rows for {places} places"; return 1
    t5 := ← IO.monoMsNow
    progress s!"fixed matrix of {written} rows × {fw} columns in {t5 - t4} ms"
    unless checked.get do IO.eprintln "Sharded.check rejected the layout"; return 1
    t6 := ← IO.monoMsNow
    progress s!"Sharded.check accepted {t6 - t3} ms after it started"
    if let some path := tablesPath then
      let h ← IO.FS.Handle.mk path .write
      for T in compact do
        let cfw := 3 + T.nFixed
        h.write (pushU64 (pushU64 "IXTLFX01".toUTF8 T.rows) cfw)
        let partsArr := T.parts.toArray
        let chunkSize := max 1 ((partsArr.size + 31) / 32)
        let mut tasks : Array (Task ByteArray) := #[]
        let mut off := 0
        while off < partsArr.size do
          let stop := min partsArr.size (off + chunkSize)
          let slice := partsArr.extract off stop
          tasks := tasks.push (Task.spawn fun _ => Id.run do
            let mut out := ByteArray.emptyWithCapacity (slice.size * cfw * 3)
            for q in slice do
              for c in List.range q.nrows do
                out := emitCompactRow out T.nFixed q c
            return out)
          off := stop
        for tk in tasks do
          h.write tk.get
      h.flush
      unless compactChecked.get do IO.eprintln "checkTables rejected the compact tables"; return 1
      progress s!"compact tables accepted: {compact.map (·.rows)} rows"
  let (rejected, distinct) := tablesChecked.get
  if let some (tag, sub) := rejected.head? then
    IO.eprintln s!"stacked table ({tag}, {sub}) rejected"; return 1
  unless distinct do IO.eprintln "two stacked tables share a channel"; return 1
  unless mixedChecked.get do IO.eprintln "checkMixedI rejected the wide units"; return 1
  unless wideUnits.isEmpty do progress s!"checkMixedI accepted {wideUnits.length} wide units"
  let t7 ← IO.monoMsNow
  progress s!"request and {tables.size} stacked tables accepted {t7 - t3} ms after the checks started"
  let requestRows : List (List Fp) :=
    if part.chunks.isEmpty then [S.encode2 part.tuple]
    else (List.range part.chunks.length).map fun c => S.encode2 (part.chunkTuple c)
  let out := Json.mkObj ([
    ("format", Json.str "ix-tiling-v2-layout-1"),
    ("field", Json.str field.name), ("modulus", Json.str (toString p)),
    ("width", Json.num W), ("shards", Json.num shards), ("caps", Lean.toJson caps)] ++
    (if compactCarries then [("compact_carries", Json.bool true)] else []) ++ [
    ("fixed_width", Json.num fw), ("places", Json.num places),
    ("labels_per_shard", Json.num (keysPer + 1 : Nat)), ("ids_per_shard", Json.num idsPer),
    ("templates", Json.arr (templates.map (templateJson p))),
    ("buses", Json.arr (S.buses.map fun ((tag, sub), code, lane) =>
      Json.arr #[Export.field (toNat p) tag, Export.field (toNat p) sub, Json.str (toString code), Json.bool lane]).toArray),
    ("request", Json.arr (requestRows.map fun t => Json.arr (t.map (Export.field (toNat p))).toArray).toArray),
    ("tables", Json.arr (tables.map (tableJson p))),
    ("compact", if tablesPath.isNone then Json.arr #[] else Json.arr (compact.toArray.map fun T =>
      Json.mkObj [("n_fixed", Json.num T.nFixed), ("main_width", Json.num (T.mainWidth W)),
        ("fixed_width", Json.num (T.nFixed + 3 : Nat)), ("rows", Json.num T.rows),
        ("parts", Json.num T.parts.length)])),
    ("circuits", Json.arr (units.map fun (C, U, g, info) => Json.mkObj ([
        ("wide", graphJson p C.fixedWidth g), ("unroll", Json.bool U.isSome)] ++
        (match U with
         | some U => [("stages", Json.num U.bodies.length)]
         | none => []) ++
        match info with
        | some (name, i) => [("chip", Json.str name), ("chip_index", Json.num i)]
        | none => []))),
    -- Closed-form shard offsets (`S.labelOffset k = k * (keysPer + 1)`, `S.idOffset k = k * idsPer`)
    -- avoid materializing `S.shadow k'` (all `places` rows) quadratically in `shards`.
    ("narrow_circuits", Json.arr ((List.range shards).map fun k =>
      circuitJson p (Periodic.narrowCircuit W (k * (keysPer + 1)) (k * idsPer))).toArray),
    ("compact_circuits", Json.arr (compact.toArray.map fun T => circuitJson p (T.circuit W))),
    ("map_claims", Json.num tuples.size),
    ("bound", Json.num bound),
    ("bounds", Json.mkObj (bounds.map fun (k, v) => (k, Json.num v))),
    ("ms", Json.mkObj [("parse", Json.num (t1 - t0)), ("lower", Json.num (t2 - t1)),
      ("check", Json.num (t6 - t3)), ("tables", Json.num (t7 - t3)), ("fixed", Json.num (t5 - t4)),
      ("total", Json.num (t7 - t0))])] ++
    (match artifactBlake3 with
     | some d => [("artifact_blake3", Json.str d)]
     | none => []) ++
    (if wideUnits.isEmpty then [] else
      let idOf := (pkg.map (·.idOf)).getD fun _ => 0
      [("wide_units", Json.arr (wideUnits.toArray.zip wide |>.map fun (u, (i, _)) => Json.mkObj [
          ("chip", Json.str u.chip.name), ("chip_index", Json.num i), ("key_base", Json.num u.keyBase),
          ("cap", Json.num u.rows), ("circuit", circuitJson p (u.circuit idOf S.buses W))])),
        ("mixed", Json.mkObj [("rows", Json.num ((wideUnits.map (·.rows)).sum : Nat)),
          ("lookups", Json.num (mixedLookupsI wideUnits)), ("parts", Json.num (mixedPartCountI wideUnits)),
          ("carriers", Json.arr (carrierAt.map fun (c : Nat) => Json.num c))])]) ++
    singleCircuitFields)
  IO.FS.writeFile output out.compress
  progress s!"total {t7 - t0} ms"
  return 0

/-- `IChip.checkEnables` (with `checkIChipFast` fallback) on every chip of a
package, without a layout. The exporter's `bound` depends on the layout, but
`checkEnables` is monotone in it (it is only compared as `n < bound`), and every
accepted layout has `callables ≤ bound ≤ field.maxBound` (`checkIds`, the field
limit). A reject at `field.maxBound` is a reject for every layout; a chip
accepted there but rejected at `max 4 callables` depends on the layout's bound.
Returns 0 when every chip is accepted at the lower bound. -/
def checkPackageEnables (field : FieldChoice) (path : String) : IO UInt32 := do
  let pkg ← IO.ofExcept (Ixa.decodeChecked (F := Fp) p ZMod.val (← IO.FS.readBinFile path))
  let hi := field.maxBound
  let lo := max 4 pkg.callables.size
  let verdicts := (pkg.chips.map fun x => Task.spawn (prio := .dedicated) fun _ =>
    let fast := checkIChipFast x
    let atHi := fast || x.checkEnables hi
    (x, atHi, atHi && !(fast || x.checkEnables lo))).map Task.get
  let definite := verdicts.filterMap fun (x, atHi, _) => if atHi then none else some x
  let layoutDependent := verdicts.filterMap fun (x, _, dep) => if dep then some x else none
  for x in definite do IO.eprintln s!"checkEnables rejects {x.name}"
  for x in layoutDependent do
    IO.eprintln s!"checkEnables rejects {x.name} at bound {lo}, accepts at {hi}: depends on the layout's bound"
  IO.eprintln s!"tiling_export2: checkEnables on {pkg.chips.size} chips of {path}: {definite.size} rejected, {layoutDependent.size} layout-dependent"
  return if definite.isEmpty && layoutDependent.isEmpty then 0 else 1

end

/-- `--check-enables PACKAGE.ixa` with an optional field flag (default bn254). -/
def checkEnablesArgs : List String → Option (FieldChoice × String)
  | args =>
    let field := if args.contains "--goldilocks" then FieldChoice.goldilocks
      else if args.contains "--bls12-381" || args.contains "--bls12381" then .bls12381 else .bn254
    match args.dropWhile (· != "--check-enables") with
    | _ :: path :: _ => some (field, path)
    | _ => none

def main (args : List String) : IO UInt32 := do
  if let some (field, path) := checkEnablesArgs args then
    match field with
    | .bn254 =>
        have : Fact (Nat.Prime Aiur.Library.Field.BN254.modulus) :=
          ⟨Aiur.Library.Field.BN254.modulus_prime⟩
        return ← checkPackageEnables Aiur.Library.Field.BN254.modulus .bn254 path
    | .goldilocks =>
        have : Fact (Nat.Prime Aiur.Library.U32.Goldilocks.modulus) :=
          ⟨Aiur.Library.U32.Goldilocks.modulus_prime⟩
        return ← checkPackageEnables Aiur.Library.U32.Goldilocks.modulus .goldilocks path
    | .bls12381 =>
        return ← checkPackageEnables Aiur.Library.Field.BLS12381.modulus .bls12381 path
  let (opts, input, output, fixedPath, tablesPath) ← match parseArgs args with
    | .ok parsed => pure parsed
    | .error e => do IO.eprintln e; return 2
  let t0 ← IO.monoMsNow
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile input))
  let jsonField : Option FieldChoice ← match j.getObjVal? "field" with
    | .error _ => pure none
    | .ok fj => match fj.getStr? with
        | .ok s => match FieldChoice.parse s with
            | .ok fc => pure (some fc)
            | .error _ => do IO.eprintln "field must be bn254, goldilocks, or bls12-381"; return 1
        | .error _ => do IO.eprintln "field must be bn254, goldilocks, or bls12-381"; return 1
  let field : FieldChoice ← match opts.field, jsonField with
    | some c, some f =>
        if c == f then pure c
        else do IO.eprintln s!"CLI field {c.name} conflicts with input field {f.name}"; return 1
    | some c, none => pure c
    | none, some f => pure f
    | none, none => pure .bn254
  let base := (System.FilePath.mk input).parent.getD "."
  match field with
  | .bn254 =>
      have : Fact (Nat.Prime Aiur.Library.Field.BN254.modulus) :=
        ⟨Aiur.Library.Field.BN254.modulus_prime⟩
      run Aiur.Library.Field.BN254.modulus .bn254 opts t0 j base output fixedPath tablesPath
  | .goldilocks =>
      have : Fact (Nat.Prime Aiur.Library.U32.Goldilocks.modulus) :=
        ⟨Aiur.Library.U32.Goldilocks.modulus_prime⟩
      run Aiur.Library.U32.Goldilocks.modulus .goldilocks opts t0 j base output fixedPath tablesPath
  | .bls12381 =>
      run Aiur.Library.Field.BLS12381.modulus .bls12381 opts t0 j base output fixedPath tablesPath

end Aiur.Tiling.TilingExport2
