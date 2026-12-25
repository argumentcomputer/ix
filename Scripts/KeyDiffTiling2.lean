import Ix.Cert.ProgramBridge.OuterKey
import Aiur.Tiling.Export
import Aiur.Tiling.Periodic
import Aiur.Tiling.PeriodicCompact
import Aiur.Tiling.MixedIxa
import MultiStark.StarkShrinkNarrow
import MultiStark.Export.TilingExport2
import Cryptix.CertiFRI.P3.WireZk
import Lean.Data.Json

/-!
# A tiling2 verifying key derived in Lean (`Scripts/KeyDiffTiling2.lean`)

A diagnosis experiment, no proofs: can Lean reproduce the bytes of a `lean-tiling2-v1` verifying
key from the tiling circuits (hops 2 to 4 of the shipped ladder)?

The Rust builder (`Tiling2OuterBackend::new`, `crates/stark-shrinker/src/tiling2_backend.rs`)
reads each circuit of the layout as a hash-consed graph that the Lean exporter wrote
(`Graph.ofCircuit` of a tiling `Circuit`), unfolds it into `multi_stark::expr::Expr` trees
(`parse_circuit_graph`), chooses a lookup group size (`choose_lookup_group_size`) and compiles
the circuits with `System::new_shared`, without the retune of the Aiur lowering.

Here:

* `circuitInputOf` is **the converter** from a tiling `Circuit` to a `CircuitInput`: a variable
  below the main width is a main column, the others are preprocessed columns, and every lookup
  is a push with its multiplicity;
* `chooseGroup` is `choose_lookup_group_size`;
* `recordOf` is the key record: `KeyGraph.keyCircuitOf` of the input against
  `compileCircuit` of it (its lookups in input order, its group size), so not `formalKeyOf`,
  which retunes;
* `layoutInputs` gives the circuits of a layout the order, names and heights of
  `Tiling2OuterBackend::new`.

The commitment to the fixed traces is not derived: it is copied from the key compared with.

Three modes.

* `key-diff-tiling2 direct <key> [--width W] [--lookup-group-size N] [--out FILE]` needs no
  bundle file. For every circuit record of `<key>` that has the shape of a narrow shard
  (`Periodic.narrowCircuit W 0 0`) or of a compact table (`Compact.circuit W`, which depends on
  the table only through its number of fixed cells), it derives the record from the Lean
  definition at the height of the record and compares the encodings. A wide unit has no closed
  form and is skipped. `--out` writes the key with the derived records in place.
* `key-diff-tiling2 layout <layout.json> <key> --profile balanced|fast|compact [--zk] [--pinned]
  [--lookup-group-size N] [--out FILE]` derives every circuit from the layout file of a bundle
  (`hop4-layout.json`), with the parameters of the profile, and compares the key bytes.
* `key-diff-tiling2 program <key>... [--profile P1,P2,...] [--pinned] [--chips A,B]
  [--pred-key FILE] [--width W] [--lookup-group-size N] [--out-dir DIR]` needs no bundle file
  either. It compiles `FixedHop::verify_root` as the trace export does, takes the chips named
  (default `Blake3::g_function`, the one wide unit of hop 4), builds each wide-unit circuit
  (`IWideUnit.circuit`) and compares its record with the record of each `<key>` after the
  narrow shards; the other records are derived as in the direct mode. With `--profile` (one
  name per key file) it also assembles the whole key with the parameters of the profile, the
  hiding mode of the key file and the commitment copied from it, and compares the key bytes. The bus codes are the exporter's closed form
  (`busesOf`: tag + 4 * sub); whether a bus is a short one is read from the number of arguments
  of the committed record's lookups, and the height from the committed record. Without
  `--pred-key` the predecessor key is 64 dummy bytes: it enters fixed tables only.

* `key-diff-tiling2 caps <outer-optb.input.json> <pred-key> <key> --profile P [--zk] [--pinned]
  [--lookup-group-size N] [--layout FILE] [--ixa FILE] [--out FILE]` starts one step earlier, from what the
  bundle build feeds the Lean exporter: the predecessor key and the capacities file
  (`build_hop_input`'s `outer-optb.input.json`). It compiles the hop package as
  `stark-export export-trace … --fixed-hop <pred-key>` does (`FixedHopKey.compilePackage`) and
  compares its BLAKE3 with the file's `artifact_blake3`; decodes it (`Ixa.decodeChecked`); then
  computes what `tiling_export2` writes into the layout and the key reads (`TilingExport2.run`
  without its checks and without the fixed matrix): the lowering, the wide units and their
  carriers, the buses, the compact tables, `places`, and the narrow, wide and compact circuits.
  With `--layout` it compares those fields with a layout file; then it derives the key as the
  layout mode does and compares the bytes.

Exit code `0` if and only if every compared record (direct, program) and the key bytes (layout,
program with `--profile`, caps) agree, and in the caps mode the artifact digest and the layout
fields compared agree too.

It runs interpreted (`lean --run`) against a built tree: the circuits are small. The program
mode compiles the hop program first, a few minutes interpreted.
-/

open Aiur Aiur.MultiStarkSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.FormalKey
open Ix.Cert.MultiStark.KeyGraph
open Ix.Cert.ProgramBridge
open Lean (Json)

namespace KeyDiffTiling2

def hexList (l : List UInt8) : String :=
  String.join (l.map fun x =>
    let s := String.ofList (Nat.toDigits 16 x.toNat)
    if s.length == 1 then "0" ++ s else s)

def hexBytes (b : ByteArray) : String := hexList b.toList

/-! ## The converter -/

/-- A polynomial of a tiling circuit of main width `width` as an AIR expression: a variable
below `width` is a main column, the others are preprocessed columns (`parse_circuit_graph`). -/
def lowerExpr {F : Type} (width : Nat) : Aiur.Scalar.Circuit.ArithExpr F → AirExpr F
  | .const v => .const v
  | .var x => if x < width then .main x else .preprocessed (x - width)
  | .add a b => .add (lowerExpr width a) (lowerExpr width b)
  | .sub a b => .sub (lowerExpr width a) (lowerExpr width b)
  | .mul a b => .mul (lowerExpr width a) (lowerExpr width b)

/-- **The converter** from a tiling circuit to a circuit input, with a fixed trace of `height`
rows and the lookup group size `group`. -/
def circuitInputOf {F : Type} (name : String) (C : Aiur.Tiling.Circuit F) (height group : Nat) :
    CircuitInput F where
  name := name
  mainWidth := C.width
  preprocessed := ⟨C.fixedWidth, height⟩
  constraints := C.constraints.map (lowerExpr C.width)
  lookups := C.lookups.map fun l =>
    AirLookup.push (lowerExpr C.width l.multiplicity) (l.args.map (lowerExpr C.width))
  lookupGroupSize := group

/-! ## The lookup group size -/

/-- `expr_degree` of `tiling2_backend.rs`. -/
def exprDegree {F : Type} : AirExpr F → Nat
  | .const _ => 0
  | .main _ | .mainNext _ | .preprocessed _ | .isFirstRow | .isLastRow | .isTransition => 1
  | .neg a => exprDegree a
  | .add a b | .sub a b => max (exprDegree a) (exprDegree b)
  | .mul a b => exprDegree a + exprDegree b

/-- `slice::chunks`. -/
def chunks {α : Type} (k : Nat) (xs : List α) : List (List α) :=
  let k := max k 1
  (List.range ((xs.length + k - 1) / k)).map fun i => (xs.drop (i * k)).take k

/-- The LogUp degree of the lookups in groups of `k`, in their order. -/
def groupedDegree {F : Type} (lookups : List (AirLookup F)) (k : Nat) : Nat :=
  (chunks k lookups).foldl (init := 1) fun acc group =>
    let mds := group.map fun l => l.args.foldl (fun m a => max m (exprDegree a)) 0
    let sum := mds.foldl (· + ·) 0
    (group.zip mds).foldl (init := max acc (sum + 1)) fun acc (l, md) =>
      max acc (exprDegree l.multiplicity + (sum - md))

/-- `choose_lookup_group_size`: the largest group size up to `desired` (between 1 and 8) whose
LogUp degree is at most `2 ^ logBlowup + 1` (transparent) or `2 ^ logBlowup` (hiding). The
lookups are those the `Expr` operators built. -/
def chooseGroup {F : Type} (lookups : List (AirLookup F)) (desired logBlowup : Nat)
    (isZk : Bool) : Nat :=
  let maxDeg := if isZk then 2 ^ logBlowup else 2 ^ logBlowup + 1
  let start := min (max desired 1) 8
  match ((List.range start).reverse.map (· + 1)).find? fun k =>
      decide (groupedDegree lookups k ≤ maxDeg) with
  | some k => k
  | none => 1

/-- The circuit input of a tiling circuit as `Tiling2OuterBackend::new` makes it. -/
def inputOf (name : String) (C : Aiur.Tiling.Circuit Fp) (height desired logBlowup : Nat)
    (isZk : Bool) : CircuitInput Fp :=
  let pre := circuitInputOf name C height 1
  { pre with
    lookupGroupSize := chooseGroup (pre.lookups.map AirLookup.ofOps) desired logBlowup isZk }

/-- **The key record of a tiling circuit**: the graph compiled from its input, the lookups in
input order, the chosen group size; no retune. -/
def recordOf (inp : CircuitInput Fp) : Except String KeyCircuit :=
  keyCircuitOf toFelt inp (compileCircuit inp goldilocksExtDegree)

/-! ## The key compared with -/

/-- A decoded key file. -/
structure Decoded where
  /-- The layout version: `7` (transparent) or `6` (hiding). -/
  layout : Nat
  key : Key
  /-- `randomizer_width` and `min_log_degree` of a hiding key. -/
  zk : Option (Nat × Nat)

def decode (bytes : ByteArray) : Option Decoded :=
  match Decoder.run Wire.key bytes with
  | some k => some ⟨7, k, none⟩
  | none =>
    match Decoder.run Wire.zkKey bytes with
    | some z => some ⟨6, z.key, some (z.randomizerWidth, z.minLogDegree)⟩
    | none => none

def Decoded.encode (d : Decoded) : ByteArray :=
  match d.zk with
  | none => encodeKey d.key
  | some (w, m) => encodeZkKey ⟨d.key, w, m⟩

def recordTag (c : KeyCircuit) : String :=
  hexList ((blake3 ⟨(encKeyCircuit c).toArray⟩).toList.take 8)

def circuitLine (c : KeyCircuit) : String :=
  s!"main_width={c.mainWidth} prep={c.preprocessedWidth}x{c.preprocessedHeight} \
    max_constraint_degree={c.maxConstraintDegree} lookup_group_size={c.lookupGroupSize} \
    nodes={c.graph.nodes.size} lookup_prefix_len={c.lookupPrefixLen} \
    zeros={c.graph.zeros.size} lookups={c.graph.lookups.size} record={recordTag c}"

/-! ## Direct mode -/

/-- The closed-form Lean circuit a record has the shape of, if any. -/
def closedForm (W : Nat) (c : KeyCircuit) : Option (String × Aiur.Tiling.Circuit Fp) :=
  if c.mainWidth == W && c.preprocessedWidth == Aiur.Tiling.Periodic.fixedWidth W then
    some (s!"Periodic.narrowCircuit {W} 0 0", Aiur.Tiling.Periodic.narrowCircuit W 0 0)
  else
    let nFixed := c.preprocessedWidth - 3
    let T : Aiur.Tiling.Periodic.Compact Fp := ⟨nFixed, []⟩
    if c.graph.zeros.isEmpty && decide (3 ≤ c.preprocessedWidth) && c.mainWidth == T.mainWidth W
    then some (s!"Compact.circuit {W} with nFixed={nFixed}", T.circuit W)
    else none

def runDirect (vkFile : String) (W desired : Nat) (out : Option String) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile vkFile
  let some d := decode bytes
    | IO.eprintln s!"{vkFile}: not a layout-7 nor a hiding layout-6 key"; return 2
  let isZk := d.layout == 6
  let lb := d.key.params.logBlowup
  IO.println s!"{vkFile}: bytes={bytes.size} blake3={hexBytes (blake3 bytes)} layout={d.layout} \
    log_blowup={lb} circuits={d.key.circuits.size}; shard width {W}, desired group {desired}"
  let mut ok := true
  let mut compared := 0
  let mut circuits := d.key.circuits
  for (c, i) in d.key.circuits.toList.zipIdx do
    match closedForm W c with
    | none =>
      IO.println s!"circuit[{i}]: no closed form (a wide unit: needs the layout). \
        committed: {circuitLine c}"
    | some (what, C) =>
      let inp := inputOf s!"circuit_{i}" C c.preprocessedHeight desired lb isZk
      match recordOf inp with
      | .error e =>
        ok := false
        IO.println s!"circuit[{i}] {what}: error: {e}"
      | .ok r =>
        let same := encKeyCircuit r == encKeyCircuit c
        ok := ok && same
        compared := compared + 1
        circuits := circuits.setIfInBounds i r
        IO.println s!"circuit[{i}] {what}: record_equal={same}"
        IO.println s!"  derived:   {circuitLine r}"
        IO.println s!"  committed: {circuitLine c}"
  if let some f := out then
    IO.FS.writeBinFile f ({ d with key := { d.key with circuits := circuits } } : Decoded).encode
    IO.println s!"wrote the key with the derived records to {f}"
  IO.println s!"key-diff-tiling2 direct: {compared} records compared, all equal: {ok}"
  return if ok && compared != 0 then 0 else 1

/-! ## Layout mode -/

structure WideUnit where
  chip : String
  cap : Nat
  circuit : Aiur.Tiling.Circuit Fp

/-- What `Tiling2OuterBackend::new` reads of a `MixedCompact` layout. -/
structure Layout where
  places : Nat
  narrow : List (Aiur.Tiling.Circuit Fp)
  wide : List WideUnit
  /-- The rows and the circuit of each compact table. -/
  compact : List (Nat × Aiur.Tiling.Circuit Fp)

/-- A circuit of the layout: the graph the exporter wrote, unfolded (`Graph.circuit`). -/
def parseCircuit (j : Json) : Except String (Aiur.Tiling.Circuit Fp) := do
  let g ← Aiur.Tiling.Export.parseGraph (F := Fp) j
  let fixedWidth ← (← j.getObjVal? "fixed_width").getNat?
  pure { g.circuit with fixedWidth := fixedWidth }

def parseLayout (j : Json) : Except String Layout := do
  let places ← (← j.getObjVal? "places").getNat?
  let narrow ← (← (← j.getObjVal? "narrow_circuits").getArr?).mapM parseCircuit
  let wide ← match j.getObjVal? "wide_units" with
    | .ok w => (← w.getArr?).mapM fun u => do
      let chip ← (← u.getObjVal? "chip").getStr?
      let cap ← (← u.getObjVal? "cap").getNat?
      let circuit ← parseCircuit (← u.getObjVal? "circuit")
      pure ({ chip, cap, circuit } : WideUnit)
    | .error _ => pure #[]
  let rows ← (← (← j.getObjVal? "compact").getArr?).mapM fun m => do
    (← m.getObjVal? "rows").getNat?
  let ccs ← (← (← j.getObjVal? "compact_circuits").getArr?).mapM parseCircuit
  if rows.size != ccs.size then
    throw s!"{rows.size} compact tables but {ccs.size} compact circuits"
  pure { places, narrow := narrow.toList, wide := wide.toList, compact := (rows.zip ccs).toList }

/-- `min_outer_log_height`. -/
def minLogHeight (p : KeyParams) (isZk : Bool) : Nat :=
  if isZk then
    max (max (Cryptix.CertiFRI.Stark.minZkLogDegree p.numQueries 3 p.maxLogArity) p.logFinalPolyLen) 1
  else if 0 < p.logFinalPolyLen then p.logFinalPolyLen + 1
  else 1

/-- The log of the least power of two at least `max n minHeight`. -/
def rawLog (n minHeight : Nat) : Nat := Nat.log2 (max n minHeight).nextPowerOfTwo

/-- **The circuit inputs of a layout**, in the order and at the heights of
`Tiling2OuterBackend::new` (`MixedCompact`): the narrow shards, the wide units, the compact
tables; each height aligned to the tallest by a multiple of the largest log arity, except a
large wide unit under pinning. -/
def layoutInputs (L : Layout) (p : KeyParams) (isZk : Bool) (desired : Nat) :
    List (CircuitInput Fp) :=
  let minHeight := 2 ^ minLogHeight p isZk
  let shardRaw := rawLog L.places minHeight
  let wideRaw := L.wide.map fun u => rawLog u.cap minHeight
  let compactRaw := L.compact.map fun t => rawLog t.1 minHeight
  let maxLog := (wideRaw ++ compactRaw).foldl max shardRaw
  let mla := max p.maxLogArity 1
  let alignLog (raw : Nat) : Nat :=
    if mla ≤ 1 || raw ≥ maxLog then raw
    else
      let rem := (maxLog - raw) % mla
      if rem == 0 then raw else raw + rem
  let mk (name : String) (C : Aiur.Tiling.Circuit Fp) (logH : Nat) : CircuitInput Fp :=
    inputOf name C (2 ^ logH) desired p.logBlowup isZk
  (L.narrow.zipIdx.map fun (C, k) => mk s!"tiling2_shard_{k}" C (alignLog shardRaw))
    ++ ((L.wide.zip wideRaw).map fun (u, raw) =>
      let big := decide (u.circuit.width > 512) ||
        (decide (u.circuit.width > 64) && decide (raw ≥ 18))
      mk s!"tiling2_wide_{u.chip}" u.circuit (if p.stage1Pinning && big then raw else alignLog raw))
    ++ ((L.compact.zip compactRaw).zipIdx.map fun ((t, raw), i) =>
      mk s!"tiling2_compact_{i}" t.2 (alignLog raw))

structure Tiling2Profile where
  name : String
  fri : FriParams

def profileOf : String → Option Tiling2Profile
  | "balanced" => some ⟨"balanced", FriParams.compact400KBBalanced⟩
  | "fast" => some ⟨"fast", FriParams.compact400KBFast⟩
  | "compact" => some ⟨"compact", FriParams.ultraCompact400KBZk⟩
  | "balanced-lb5" => some ⟨"balanced-lb5", FriParams.compact400KBBalancedLb5⟩
  | "fast-lb5" => some ⟨"fast-lb5", FriParams.compact400KBFastLb5⟩
  | "compact-lb5" => some ⟨"compact-lb5", FriParams.ultraCompact400KBZkLb5⟩
  | _ => none

/-- The key of the derived `records` with the parameters `params`, the commitment of the key
file `d` and, for a hiding key, the least randomizer width and the least log trace height,
compared with the bytes of the key file. -/
def assembleCompare (d : Decoded) (bytes : ByteArray) (params : KeyParams) (isZk : Bool)
    (names : List String) (records : Array KeyCircuit) (out : Option String) : IO Bool := do
  let some userMax := records.mapM (KeyCircuit.validate params.logBlowup)
    | IO.eprintln "a derived circuit record fails KeyCircuit.validate"; return false
  let key : Key :=
    { vkDigest := if isZk then vkDigestOfZk records userMax else vkDigestOf records userMax
      params
      circuits := records
      preprocessedCommit := d.key.preprocessedCommit
      preprocessedIndices := prepIndices records }
  -- The two hiding parameters: the least randomizer width and the least log trace height.
  let derived : Decoded :=
    { layout := if isZk then 6 else 7
      key
      zk := if isZk then
          some (Cryptix.CertiFRI.Stark.zkRandomizerWidthMin,
            Cryptix.CertiFRI.Stark.minZkLogDegree params.numQueries 3 params.maxLogArity)
        else none }
  let derivedBytes := derived.encode
  let same := derivedBytes.data == bytes.data
  IO.println s!"derived: bytes={derivedBytes.size} blake3={hexBytes (blake3 derivedBytes)} \
    vk_digest={hexList (encDigest key.vkDigest)} (the commitment is copied from the key file)"
  IO.println s!"bytes_equal={same} params_equal={key.params == d.key.params} \
    vk_digest_equal={key.vkDigest == d.key.vkDigest} \
    circuits={records.size}/{d.key.circuits.size}"
  for (name, i) in names.zipIdx do
    match records[i]?, d.key.circuits[i]? with
    | some r, some c =>
      IO.println s!"circuit[{i}] {name}: record_equal={encKeyCircuit r == encKeyCircuit c}"
      IO.println s!"  derived:   {circuitLine r}"
      IO.println s!"  committed: {circuitLine c}"
    | some r, none => IO.println s!"circuit[{i}] {name}: derived only: {circuitLine r}"
    | _, _ => pure ()
  if let some f := out then
    IO.FS.writeBinFile f derivedBytes
    IO.println s!"wrote the derived key to {f}"
  return same

def runLayout (layoutFile vkFile : String) (profile : Tiling2Profile) (isZk pinned : Bool)
    (desired : Nat) (out : Option String) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile vkFile
  let some d := decode bytes
    | IO.eprintln s!"{vkFile}: not a layout-7 nor a hiding layout-6 key"; return 2
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile layoutFile))
  let L ← IO.ofExcept (parseLayout j)
  let params : KeyParams := { outerKeyParams profile.fri with stage1Pinning := pinned }
  IO.println s!"{vkFile}: bytes={bytes.size} blake3={hexBytes (blake3 bytes)} layout={d.layout}"
  IO.println s!"{layoutFile}: places={L.places} narrow={L.narrow.length} \
    wide={L.wide.map fun u => (u.chip, u.cap)} compact_rows={L.compact.map (·.1)}; \
    profile {profile.name}, zk={isZk}, pinned={pinned}, desired group {desired}"
  let inputs := layoutInputs L params isZk desired
  let mut records : Array KeyCircuit := #[]
  for inp in inputs do
    match recordOf inp with
    | .error e => IO.eprintln s!"{inp.name}: {e}"; return 1
    | .ok r => records := records.push r
  let same ← assembleCompare d bytes params isZk (inputs.map (·.name)) records out
  IO.println s!"key-diff-tiling2 layout: key bytes equal: {same}"
  return if same then 0 else 1

/-! ## Program mode -/

/-- The circuit of the wide unit of `chip` at shard width `W`, with its buses: the code of a bus
is the exporter's closed form (`busesOf`: tag + 4 * sub), and whether it is a short bus is read
from the number of arguments of the lookups of the committed record `c`. Also the number of
narrow lookups of the unit. -/
def wideCircuit (idOf : String → Nat) (W : Nat) (chip : Aiur.Circuit.Chip Fp) (c : KeyCircuit) :
    Aiur.Tiling.Circuit Fp × Aiur.Tiling.Periodic.Buses Fp × Nat :=
  let u : Aiur.Tiling.Periodic.IWideUnit Fp := ⟨Aiur.Tiling.Ixa.IChip.ofChip chip, 0, 0⟩
  let keys := (u.looks idOf).flatMap fun l => (l.rowKeysS W).map (·.1)
  let short := c.graph.lookups.toList.map fun lk => lk.args.size == 4
  let buses : Aiur.Tiling.Periodic.Buses Fp :=
    (keys.zip short).foldl (init := []) fun acc (k, lane) =>
      if (acc.lookup k).isSome then acc else acc ++ [(k, ZMod.val k.1 + 4 * ZMod.val k.2, lane)]
  (u.circuit idOf buses W, buses, keys.length)

def runProgram (vkFiles : List String) (profiles : List Tiling2Profile) (pinned : Bool)
    (W desired : Nat) (chipNames : List String) (predKey outDir : Option String) :
    IO UInt32 := do
  let pred ← match predKey with
    | some f => IO.FS.readBinFile f
    | none => pure (ByteArray.mk (Array.replicate 64 7))
  IO.println s!"shard width {W}, desired group {desired}, wide units {chipNames}; \
    predecessor key: {match predKey with | some f => f | none => "64 dummy bytes"}"
  (← IO.getStdout).flush
  -- The chips and the callable numbering the trace export writes
  -- (`StarkShrinkNarrow.compileSource` without groups; `Trace.exportBytecode`,
  -- `Trace.exportTraceSection`).
  let t0 ← IO.monoMsNow
  let program := MultiStark.StarkShrinkNarrow.FixedHopKey.program pred
  let entry := MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
  let prepared ← IO.ofExcept (Aiur.Modules.prepare program [entry])
  let exported ← IO.ofExcept prepared.exportExecution
  let compiled ← IO.ofExcept (prepared.compileOptimized {})
  let physical ← IO.ofExcept (Aiur.Optimized.Physical.prepare compiled.circuit.artifact)
  let (cfg, _, bytecode) ← IO.ofExcept (Aiur.Trace.exportBytecode MultiStark.modulus
    compiled.circuit.inlined.program compiled.circuit.artifact physical exported)
  let chips := (Aiur.Optimized.Depth.system cfg physical.system).chips
  let callables := bytecode.functions.map (·.name) ++ bytecode.maps.map (·.name)
  let idOf : String → Nat := fun n => callables.idxOf n
  let t1 ← IO.monoMsNow
  IO.println s!"{entry} compiled in {t1 - t0} ms: {chips.length} chips, \
    {bytecode.functions.length} functions, {bytecode.maps.length} maps"
  (← IO.getStdout).flush
  let mut allOk := true
  let mut compared := 0
  let mut assembled := 0
  for (vkFile, k) in vkFiles.zipIdx do
    let bytes ← IO.FS.readBinFile vkFile
    let some d := decode bytes
      | IO.eprintln s!"{vkFile}: not a layout-7 nor a hiding layout-6 key"; return 2
    let isZk := d.layout == 6
    let lb := d.key.params.logBlowup
    IO.println s!"{vkFile}: bytes={bytes.size} blake3={hexBytes (blake3 bytes)} \
      layout={d.layout} log_blowup={lb} circuits={d.key.circuits.size}"
    let nShards := (d.key.circuits.toList.takeWhile fun c =>
      c.mainWidth == W && c.preprocessedWidth == Aiur.Tiling.Periodic.fixedWidth W).length
    let mut records : Array KeyCircuit := #[]
    let mut names : List String := []
    for (c, i) in d.key.circuits.toList.zipIdx do
      let mut derived : Except String (String × CircuitInput Fp) := .error "no closed form"
      if nShards ≤ i && i < nShards + chipNames.length then
        let name := chipNames.getD (i - nShards) ""
        match chips.find? (·.name == name) with
        | none => derived := .error s!"no chip {name} in the depth system"
        | some chip =>
          let (C, buses, n) := wideCircuit idOf W chip c
          IO.println s!"circuit[{i}] wide unit {name}: callable number {idOf name}, \
            {n} narrow lookups (committed: {c.graph.lookups.size}), \
            buses (tag, sub, code, short): \
            {buses.map fun (key, code, lane) => (ZMod.val key.1, ZMod.val key.2, code, lane)}"
          derived := .ok (s!"wide unit {name}",
            inputOf s!"tiling2_wide_{name}" C c.preprocessedHeight desired lb isZk)
      else if let some (what, C) := closedForm W c then
        derived := .ok (what, inputOf s!"circuit_{i}" C c.preprocessedHeight desired lb isZk)
      match derived.bind fun (what, inp) => (recordOf inp).map (what, ·) with
      | .error e =>
        allOk := false
        IO.println s!"circuit[{i}]: error: {e}. committed: {circuitLine c}"
      | .ok (what, r) =>
        let same := encKeyCircuit r == encKeyCircuit c
        allOk := allOk && same
        compared := compared + 1
        records := records.push r
        names := names ++ [what]
        IO.println s!"circuit[{i}] {what}: record_equal={same}"
    -- The whole key, when a profile is given for this key file.
    match profiles[k]? with
    | none => pure ()
    | some profile =>
      if records.size != d.key.circuits.size then
        IO.println "the key is not assembled: a record is missing"
      else
        let params : KeyParams := { outerKeyParams profile.fri with stage1Pinning := pinned }
        IO.println s!"profile {profile.name}, zk={isZk}, pinned={pinned}"
        let out := outDir.map fun dir =>
          s!"{dir}/derived-{(System.FilePath.mk vkFile).fileName.getD "key"}"
        let same ← assembleCompare d bytes params isZk names records out
        allOk := allOk && same
        assembled := assembled + 1
        IO.println s!"{vkFile}: key bytes equal: {same}"
    (← IO.getStdout).flush
  IO.println s!"key-diff-tiling2 program: {compared} records compared, {assembled} keys \
    assembled, all equal: {allOk}"
  return if allOk && compared != 0 then 0 else 1

/-! ## Caps mode -/

/-- The field's hash in `TilingExport2.run` (its section-local instance); `lowerCircuit` takes
it. -/
local instance (priority := high) exporterHashable : Hashable Fp := ⟨fun x => hash x.val⟩

/-- The Goldilocks modulus the exporter runs over with `--goldilocks`. -/
abbrev gl : Nat := Aiur.Library.U32.Goldilocks.modulus

/-- What `TilingExport2.run` computes from an `ix-tiling-v2-input-2` file and the decoded
package, up to the layout fields a key reads, without its checks and without the fixed matrix:
the fields as the exporter writes them. Steps and names follow `readInput2` and `run`. -/
def capsLayoutFields (j : Json) (pkg : Aiur.Tiling.Ixa.Package Fp) :
    Except String (List (String × Json)) := do
  let W ← Aiur.Tiling.TilingExport2.natField j "width"
  let shards ← Aiur.Tiling.TilingExport2.natField j "shards"
  let index : Std.HashMap String Nat :=
    pkg.chips.zipIdx.foldl (fun m (x, i) => m.insert x.name i) {}
  let resolve (cj : Json) : Except String Nat :=
    match cj.getObjValAs? String "chip", cj.getObjValAs? Nat "chip_index" with
    | .ok name, _ => match index[name]? with
      | some i => pure i
      | none => throw s!"no chip {name} in the artifact"
    | .error _, .ok i => if i < pkg.chips.size then pure i else throw s!"no chip {i} in the artifact"
    | .error _, .error _ => throw "a circuit names no chip"
  -- `readInput2`
  let circuitsJ ← (← j.getObjVal? "circuits").getArr?
  let mut units : Array (Aiur.Tiling.Circuit Fp × Option (Aiur.Tiling.Unroll Fp) ×
      Aiur.Tiling.Graph Fp × Option (String × Nat)) := #[]
  let mut caps : Array Nat := #[]
  for cj in circuitsJ do
    let i ← resolve cj
    let name := pkg.chips[i]!.name
    let cap ← Aiur.Tiling.TilingExport2.natField cj "cap"
    let unroll := (cj.getObjValAs? Bool "unroll").toOption.getD false
    let C := pkg.chips[i]!.lower pkg.idOf
    let U ← if unroll then do
        let stages ← Aiur.Tiling.TilingExport2.natField cj "stages"
        pure (some (← Aiur.Tiling.Periodic.compressUnroll C (pkg.idOf name) stages))
      else pure none
    units := units.push (C, U, Aiur.Tiling.Graph.ofCircuit C, some (name, i))
    caps := caps.push cap
  let laid := units.filterMap (·.2.2.2)
  let roms ← (← (← j.getObjVal? "rom").getArr?).mapM fun e => do
    let a ← e.getArr?
    return (← a[0]!.getNat?, ← a[1]!.getNat?)
  let mut chips : Array (Aiur.Tiling.Ixa.IChip Fp) := laid.map fun (_, i) => pkg.chips[i]!
  let wideJ ← match j.getObjVal? "wide" with
    | .ok wj => wj.getArr?
    | .error _ => pure #[]
  let wide ← wideJ.mapM fun wj => do
    return (← resolve wj, ← Aiur.Tiling.TilingExport2.natField wj "cap")
  -- `run`: lowering
  let mut circuits : Array (Aiur.Tiling.Circuit Fp) := #[]
  let mut templates : Array (Aiur.Tiling.Periodic.Template2 Fp) := #[]
  for ((C, U, g, _), k) in units.toList.zipIdx do
    match Aiur.Tiling.Periodic.lowerCircuit W C U g with
    | .ok (T, C', _) =>
      templates := templates.push T
      circuits := circuits.push C'
    | .error e => throw s!"circuit {k}: {e}"
  -- wide units, carriers, map claims
  let mut wideUnits : List (Aiur.Tiling.Periodic.IWideUnit Fp) := []
  let mut tuples : List (List Fp) := pkg.claims fun n =>
    laid.any fun (_, i) => pkg.chips[i]!.sends.any (·.channel == n)
  if !wide.isEmpty then
    let mut kb := shards * caps.toList.sum
    for (i, cap) in wide do
      wideUnits := wideUnits ++ [⟨pkg.chips[i]!, kb, cap⟩]
      kb := kb + cap
    let wideIdx : Std.HashSet Nat := wide.foldl (fun s (i, _) => s.insert i) {}
    let laidIdx : Std.HashSet Nat := units.foldl (fun s u => match u.2.2.2 with
      | some (_, i) => s.insert i
      | none => s) {}
    let cs ← Aiur.Tiling.TilingExport2.chooseCarriers gl W pkg wideUnits wideIdx laidIdx
      templates.toList
    for (i, C, T, C') in cs do
      units := units.push (C, none, Aiur.Tiling.Graph.ofCircuit C, some (pkg.chips[i]!.name, i))
      caps := caps.push 0
      templates := templates.push T
      circuits := circuits.push C'
      chips := chips.push pkg.chips[i]!
    let used := chips.toList ++ wideUnits.map (·.chip)
    let called : Std.HashSet String :=
      used.foldl (fun s x => x.sends.foldl (fun s y => s.insert y.channel) s) {}
    tuples := pkg.claims called.contains
  let toN := Aiur.Tiling.TilingExport2.toNat gl
  let buses := Aiur.Tiling.Periodic.busesOf toN templates.toList
  let compact : List (Aiur.Tiling.Periodic.Compact Fp) :=
    [Aiur.Tiling.Periodic.Compact.ofMaps W tuples (shards * caps.toList.sum),
      Aiur.Tiling.Periodic.Compact.ofRoms W roms.toList]
  let ts := templates.toList
  let keysPer : Nat := ((ts.zip caps.toList).map fun (T, c) => c * T.slots.length).sum
  let places : Nat := ((ts.zip caps.toList).map fun (T, c) => c * T.rows.length).sum
  let idsPer : Nat := caps.toList.sum
  let cj := Aiur.Tiling.TilingExport2.circuitJson gl
  let fld := Aiur.Tiling.Export.field toN
  pure [
    ("width", Json.num W), ("shards", Json.num shards), ("caps", Lean.toJson caps),
    ("places", Json.num places), ("labels_per_shard", Json.num (keysPer + 1 : Nat)),
    ("ids_per_shard", Json.num idsPer),
    ("templates", Json.arr (templates.map (Aiur.Tiling.TilingExport2.templateJson gl))),
    ("buses", Json.arr (buses.map fun ((tag, sub), code, lane) =>
      Json.arr #[fld tag, fld sub, Json.str (toString code), Json.bool lane]).toArray),
    ("compact", Json.arr (compact.toArray.map fun T =>
      Json.mkObj [("n_fixed", Json.num T.nFixed), ("main_width", Json.num (T.mainWidth W)),
        -- `T.rows` (`T.counts.sum`) as a left fold: the interpreter overflows its stack on
        -- `List.sum` (a right fold) over the million parts of a ROM table.
        ("fixed_width", Json.num (T.nFixed + 3 : Nat)),
        ("rows", Json.num (T.parts.foldl (fun (n : Nat) q => n + q.nrows) 0 : Nat)),
        ("parts", Json.num T.parts.length)])),
    ("narrow_circuits", Json.arr ((List.range shards).map fun k =>
      cj (Aiur.Tiling.Periodic.narrowCircuit W (k * (keysPer + 1)) (k * idsPer))).toArray),
    ("compact_circuits", Json.arr (compact.toArray.map fun T => cj (T.circuit W))),
    ("map_claims", Json.num tuples.length),
    ("wide_units", Json.arr (wideUnits.toArray.zip wide |>.map fun (u, (i, _)) => Json.mkObj [
      ("chip", Json.str u.chip.name), ("chip_index", Json.num i), ("key_base", Json.num u.keyBase),
      ("cap", Json.num u.rows), ("circuit", cj (u.circuit pkg.idOf buses W))]))]

def runCaps (capsFile predFile vkFile : String) (profile : Tiling2Profile) (isZk pinned : Bool)
    (desired : Nat) (layoutFile out ixaFile : Option String) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile vkFile
  let some d := decode bytes
    | IO.eprintln s!"{vkFile}: not a layout-7 nor a hiding layout-6 key"; return 2
  let pred ← IO.FS.readBinFile predFile
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile capsFile))
  let expected := ((j.getObjValAs? String "artifact_blake3").toOption.getD "").toLower
  IO.println s!"{vkFile}: bytes={bytes.size} blake3={hexBytes (blake3 bytes)} layout={d.layout}"
  IO.println s!"{predFile}: predecessor key, bytes={pred.size} blake3={hexBytes (blake3 pred)}"
  IO.println s!"{capsFile}: profile {profile.name}, zk={isZk}, pinned={pinned}, desired group {desired}"
  (← IO.getStdout).flush
  -- The artifact, as `stark-export export-trace hopN-fixed.ixa --fixed-hop <pred>` writes it
  -- (`MultiStark/MultiStark/Main.lean`: no `--groups`, so no groups). With `--ixa`, the bytes
  -- of an artifact file instead (for a predecessor key whose interpreted compile is too slow:
  -- the digest check below then ties the file to the capacities file, not to `pred`).
  let t0 ← IO.monoMsNow
  let pkgBytes ← match ixaFile with
    | some f => IO.FS.readBinFile f
    | none => MultiStark.StarkShrinkNarrow.FixedHopKey.compilePackage pred true []
  let t1 ← IO.monoMsNow
  let actual := hexBytes (blake3 pkgBytes)
  let artifactOk := actual == expected
  IO.println s!"artifact {match ixaFile with | some f => s!"read from {f}" | none => "compiled"} \
    in {t1 - t0} ms: bytes={pkgBytes.size} blake3={actual}; \
    artifact_blake3 of the capacities file {expected}: equal={artifactOk}"
  (← IO.getStdout).flush
  let pkg ← IO.ofExcept (Aiur.Tiling.Ixa.decodeChecked (F := Fp) gl ZMod.val pkgBytes)
  let t2 ← IO.monoMsNow
  IO.println s!"decoded (decodeChecked) in {t2 - t1} ms: {pkg.chips.size} chips, \
    {pkg.callables.size} callables"
  (← IO.getStdout).flush
  let fields ← IO.ofExcept (capsLayoutFields j pkg)
  let t3 ← IO.monoMsNow
  IO.println s!"layout fields computed in {t3 - t2} ms"
  let fieldsJ := Json.mkObj fields
  let mut fieldsOk := true
  if let some lf := layoutFile then
    let lj ← IO.ofExcept (Json.parse (← IO.FS.readFile lf))
    for (k, v) in fields do
      match lj.getObjVal? k with
      | .ok w =>
        let same := v.compress == w.compress
        fieldsOk := fieldsOk && same
        IO.println s!"layout field {k}: equal={same}"
      | .error _ =>
        fieldsOk := false
        IO.println s!"layout field {k}: missing in {lf}"
  (← IO.getStdout).flush
  let L ← IO.ofExcept (parseLayout fieldsJ)
  let params : KeyParams := { outerKeyParams profile.fri with stage1Pinning := pinned }
  IO.println s!"derived layout: places={L.places} narrow={L.narrow.length} \
    wide={L.wide.map fun u => (u.chip, u.cap)} compact_rows={L.compact.map (·.1)}"
  let inputs := layoutInputs L params isZk desired
  let mut records : Array KeyCircuit := #[]
  for inp in inputs do
    match recordOf inp with
    | .error e => IO.eprintln s!"{inp.name}: {e}"; return 1
    | .ok r => records := records.push r
  let same ← assembleCompare d bytes params isZk (inputs.map (·.name)) records out
  let t4 ← IO.monoMsNow
  IO.println s!"key-diff-tiling2 caps: artifact digest equal: {artifactOk}, layout fields equal: \
    {fieldsOk}{if layoutFile.isNone then " (not compared)" else ""}, key bytes equal: {same} \
    ({t4 - t0} ms)"
  return if same && artifactOk && fieldsOk then 0 else 1

structure Args where
  positional : List String := []
  width : Nat := 20
  group : Nat := 3
  profile : Option String := none
  zk : Bool := false
  pinned : Bool := false
  out : Option String := none
  chips : List String := ["Blake3::g_function"]
  predKey : Option String := none
  outDir : Option String := none
  layout : Option String := none
  ixa : Option String := none

def parseArgs : List String → Args → Option Args
  | [], acc => some { acc with positional := acc.positional.reverse }
  | "--width" :: w :: rest, acc => w.toNat?.bind fun n => parseArgs rest { acc with width := n }
  | "--lookup-group-size" :: g :: rest, acc =>
    g.toNat?.bind fun n => parseArgs rest { acc with group := n }
  | "--profile" :: p :: rest, acc => parseArgs rest { acc with profile := some p }
  | "--zk" :: rest, acc => parseArgs rest { acc with zk := true }
  | "--pinned" :: rest, acc => parseArgs rest { acc with pinned := true }
  | "--out" :: f :: rest, acc => parseArgs rest { acc with out := some f }
  | "--chips" :: c :: rest, acc => parseArgs rest { acc with chips := c.splitOn "," }
  | "--pred-key" :: f :: rest, acc => parseArgs rest { acc with predKey := some f }
  | "--out-dir" :: f :: rest, acc => parseArgs rest { acc with outDir := some f }
  | "--layout" :: f :: rest, acc => parseArgs rest { acc with layout := some f }
  | "--ixa" :: f :: rest, acc => parseArgs rest { acc with ixa := some f }
  | f :: rest, acc =>
    if f.startsWith "--" then none else parseArgs rest { acc with positional := f :: acc.positional }

end KeyDiffTiling2

def main (args : List String) : IO UInt32 := do
  let usage : IO UInt32 := do
    IO.eprintln "usage: key-diff-tiling2 direct <key> [--width W] [--lookup-group-size N] \
      [--out FILE]\n       key-diff-tiling2 layout <layout.json> <key> \
      --profile balanced|fast|compact [--zk] [--pinned] [--lookup-group-size N] [--out FILE]\n       \
      key-diff-tiling2 program <key>... [--profile P1,P2,...] [--pinned] [--chips A,B] \
      [--pred-key FILE] [--width W] [--lookup-group-size N] [--out-dir DIR]\n       \
      key-diff-tiling2 caps <outer-optb.input.json> <pred-key> <key> \
      --profile balanced|fast|compact [--zk] [--pinned] [--lookup-group-size N] [--layout FILE] [--ixa FILE] \
      [--out FILE]"
    return 2
  match KeyDiffTiling2.parseArgs args {} with
  | none => usage
  | some a =>
    match a.positional with
    | ["direct", vk] => KeyDiffTiling2.runDirect vk a.width a.group a.out
    | "program" :: vks =>
      match ((a.profile.map (·.splitOn ",")).getD []).mapM KeyDiffTiling2.profileOf with
      | some ps =>
        if vks.isEmpty then usage
        else KeyDiffTiling2.runProgram vks ps a.pinned a.width a.group a.chips a.predKey a.outDir
      | none => usage
    | ["layout", layout, vk] =>
      match a.profile.bind KeyDiffTiling2.profileOf with
      | some p => KeyDiffTiling2.runLayout layout vk p a.zk a.pinned a.group a.out
      | none => usage
    | ["caps", caps, pred, vk] =>
      match a.profile.bind KeyDiffTiling2.profileOf with
      | some p => KeyDiffTiling2.runCaps caps pred vk p a.zk a.pinned a.group a.layout a.out a.ixa
      | none => usage
    | _ => usage
