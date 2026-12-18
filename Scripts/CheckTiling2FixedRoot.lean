import MultiStark.StarkShrinkNarrow
import Ix.Cert.ProgramBridge.Tiling2Check.BuildBase
import Ix.Cert.ProgramBridge.Tiling2FastColumns

/-!
# The root Boolean of a tiling2 hop, on its committed key (`Scripts/CheckTiling2FixedRoot.lean`)

Evaluates, on the bytes of a committed tiling2 key, the two Booleans of which
`Ix.Cert.ProgramBridge.tiling2FixedRootB_root_fast` concludes the key's fixed-trace commitment
`k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys (tiling2MixedFixedTrace S H HT wideUnits tables)]`:

* `Tiling2FastColumns.tiling2FastOkB S` (templates only), and
* `tiling2FixedRootB p sys k.preprocessedCommit specs (Tiling2FastColumns.col (Tiling2FastColumns.mk …))`,
  with `specs := tiling2MixedFixedSpecs S H HT wideUnits tables`.

The terms are the ones the Mixed-link assembly names (`t2-interface.md` section 16):
`E` the result of `buildTiling2Mixed` on the hop's own source (`FixedHopKey.program` of the
predecessor key, at `FixedHopKey.rootEntry`) and the hop's tiling input file with the wide units'
rows read off the key (`Tiling2Input.withKeyRows`),
`S := E.base.S`, `wideUnits := E.wideUnits`, `tables := E.base.tables`, the heights read off the
key (`H := keyHeight sys`, which is `tiling2KeyHeight sys`; `HT t := keyHeight sys (shards + wide units + t)`),
`sys` from `decodeKey` and `Key.toSystem` (hop 4; `ShippedMixedStrictTransparentHop` and the EP1
pinned verifiers name `toSystem`), or `Key.toPinnedSystem` with `--pinned` (hops 2 and 3, where
`stage1Pinning = true`; `tiling2KeyChecksPinned_of_run` and `keyChecksPinnedImported_of_parts`
name `toPinnedSystem`).

`tiling2FixedRootB` computes the streamed root inside its last conjunct. The runner computes that
root once and prints each conjunct; `tiling2FixedRootB_split` below says that the conjunction it
prints is `tiling2FixedRootB` by definition.

```
tiling2-fixed-root-check <predecessor-key> <hop-key.vk> <hop-input.json>
    [--pinned] [--cols P] [--rows R] [--ntt N] [--expect HEX] [--shape-only] [--also KEY]...
```

`--pinned` reads `Key.toPinnedSystem` instead of `Key.toSystem` (required for `stage1Pinning = true`
keys and rejected for `stage1Pinning = false` keys, including `--also KEY`); `--cols`, `--rows`,
`--ntt` are the parallelism of `StreamPar` (no digest depends on them);
`--expect` compares the streamed root with a digest given in hexadecimal; `--shape-only` stops
before the root. `--also KEY` (repeatable) evaluates, for another key of the same hop, `congrB`
(what `FixedRootStream.fixedRootStreamed_congr` assumes, and equal fixed heights, so that `H`, `HT`,
`specs` and the columns are the first key's) and that key's own shape, power-of-two and commitment
conjuncts against the root computed once. Exit status 0 only if every printed Boolean is true. Transparent keys only (the
hiding root `KeygenZk.fixedRootZk` has no streamed function). The number of task threads is
`LEAN_NUM_THREADS`.
-/

open Aiur
open CertiFri CertiFri.P3 CertiFri.P3.Wire
open CertiFri.Stark (System)
open Ix.Cert.ProgramBridge
open Ix.Cert.ProgramBridge.FixedRootStream (StreamPar fixedRootStreamed)

namespace CheckTiling2FixedRoot

/-- The fixed height of circuit `i` of the key's system (`tiling2KeyHeight` of the assembly). -/
def keyHeight (sys : System Goldilocks Digest) (i : Nat) : Nat :=
  (sys.circuits.getD i default).preprocessedHeight

/-- The conjunction the runner prints is `tiling2FixedRootB`. -/
theorem tiling2FixedRootB_split (p : StreamPar) (sys : System Goldilocks Digest)
    (commit : Option (Array Digest)) (specs : List TilingFixedSpec) (col : Nat → Nat → Array Goldilocks) :
    tiling2FixedRootB p sys commit specs col =
      (tiling2FixedShapeB sys specs && tiling2FixedPow2B sys sys.fri.logBlowup &&
        decide (commit = some #[fixedRootStreamed p sys (fun ci => Nat.log2 (specs.getD ci default).rows) col])) :=
  rfl

/-- The hypotheses of `FixedRootStream.fixedRootStreamed_congr` for `sys` and `sys'`, and equal fixed
heights below the number of circuits (past it both heights are the default's, so `keyHeight sys`
and `keyHeight sys'` are then the same function). -/
def congrB (sys sys' : System Goldilocks Digest) : Bool :=
  sys.fri.logBlowup == sys'.fri.logBlowup && sys.circuits.size == sys'.circuits.size &&
  (List.range sys.circuits.size).all fun ci =>
    (sys.preprocessedIndices.getD ci none).isNone == (sys'.preprocessedIndices.getD ci none).isNone &&
    (sys.circuits.getD ci default).preprocessedWidth == (sys'.circuits.getD ci default).preprocessedWidth &&
    keyHeight sys ci == keyHeight sys' ci

def statusLine (key : String) : IO String := do
  let s ← IO.FS.readFile "/proc/self/status"
  match (s.splitOn "\n").find? (·.startsWith key) with
  | some l => return (l.replace "\t" " ")
  | none => return s!"{key} ?"

def mem : IO String := do
  return s!"{← statusLine "VmHWM"} {← statusLine "VmRSS"}"

structure Opts where
  cols : Nat := 7
  rows : Nat := 2
  ntt : Nat := 0
  expect : Option String := none
  shapeOnly : Bool := false
  pinned : Bool := false
  also : List String := []

def parseOpts : Opts → List String → Except String Opts
  | o, [] => .ok o
  | o, "--shape-only" :: rest => parseOpts { o with shapeOnly := true } rest
  | o, "--pinned" :: rest => parseOpts { o with pinned := true } rest
  | o, "--expect" :: h :: rest => parseOpts { o with expect := some h } rest
  | o, "--also" :: k :: rest => parseOpts { o with also := o.also ++ [k] } rest
  | o, flag :: v :: rest =>
    match v.toNat? with
    | none => .error s!"{flag} {v}"
    | some n =>
      match flag with
      | "--cols" => parseOpts { o with cols := n } rest
      | "--rows" => parseOpts { o with rows := n } rest
      | "--ntt" => parseOpts { o with ntt := n } rest
      | _ => .error s!"unknown option {flag}"
  | _, [a] => .error s!"unknown argument {a}"

/-- Name of the key-to-system conversion selected by `--pinned`. -/
def systemFnName (pinned : Bool) : String :=
  if pinned then "Key.toPinnedSystem" else "Key.toSystem"

/-- Convert a decoded key using `Key.toPinnedSystem` when `pinned` is set, or `Key.toSystem`
otherwise; both fail closed (`none`) when `k.params.stage1Pinning` disagrees with `pinned`. -/
def keyToSystem (pinned : Bool) (k : CertiFri.P3.Wire.Key) : Option (System Goldilocks Digest) :=
  if pinned then k.toPinnedSystem else k.toSystem

/-- Diagnostic for `keyToSystem pinned k = none`, distinguishing a `stage1Pinning` flag mismatch
from an unsupported cap height or commitment shape. -/
def systemError (pinned : Bool) (k : CertiFri.P3.Wire.Key) : String :=
  let fnName := systemFnName pinned
  if k.params.stage1Pinning != pinned then
    let hint := if k.params.stage1Pinning then "pass --pinned" else "omit --pinned"
    s!"{fnName}: none (key has stage1Pinning={k.params.stage1Pinning}; {hint})"
  else
    s!"{fnName}: none"

def run (predPath keyPath inputPath : String) (o : Opts) : IO UInt32 := do
  let out ← IO.getStdout
  let t0 ← IO.monoMsNow
  let pred ← IO.FS.readBinFile predPath
  let keyBytes ← IO.FS.readBinFile keyPath
  IO.println s!"predecessor key {predPath}: {pred.size} bytes, blake3 {(Blake3.hash pred).toHex}"
  IO.println s!"hop key {keyPath}: {keyBytes.size} bytes, blake3 {(Blake3.hash keyBytes).toHex}"
  let some k := decodeKey keyBytes
    | do IO.eprintln "decodeKey rejects the hop key (a hiding key is not supported)"; return 2
  let some sys := keyToSystem o.pinned k
    | do IO.eprintln (systemError o.pinned k); return 2
  let commitHex := (k.preprocessedCommit.map fun a => a.toList.map (·.toHex)).getD []
  IO.println s!"key: {sys.circuits.size} circuits, log blowup {sys.fri.logBlowup}, \
    stage1Pinning {k.params.stage1Pinning} ({systemFnName o.pinned}), committed root {commitHex}"
  out.flush
  let inputJson ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile inputPath))
  -- The wide units' row counts are the key's heights of their circuits (the key generator pads a
  -- wide circuit to a power of two): the input of lane `ladder`'s `hE`, `input.withKeyRows
  -- (tiling2KeyHeight sys)`; `keyHeight` is `tiling2KeyHeight` (the same body).
  let input := (← IO.ofExcept (Tiling2Input.ofJson inputJson)).withKeyRows (keyHeight sys)
  IO.println s!"wide units: caps {input.wide.map (·.cap)}, rows from the key {input.wide.map (·.rows)}"
  let program := MultiStark.StarkShrinkNarrow.FixedHopKey.program pred
  let entry := MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
  -- `prepareWithKey` returns the `Prepared` that `prepare` returns, with the keyed (linear) uniqueness
  -- check of table rows; `prepare` itself did not finish in 38 minutes interpreted on hop 4.
  let prep ← match ← IO.lazyPure fun _ => Modules.prepareWithKey ZMod.val program [entry] with
    | .ok p => pure p
    | .error e => do IO.eprintln s!"prepare: {e}"; return 2
  let source := prep.environment.source
  let t1 ← IO.monoMsNow
  IO.println s!"prepare ok in {t1 - t0} ms; entry resolved: \
    {match prep.find? entry with | some sel => sel.resolved.name == entry | none => false} {← mem}"
  out.flush
  -- `[entry]`, as lane `ladder`'s `hE : buildTiling2Mixed source [rootEntry] input = .ok E`.
  let E ← match ← IO.lazyPure fun _ => buildTiling2Mixed source [entry] input with
    | .ok E => pure E
    | .error e => do IO.eprintln s!"buildTiling2Mixed: {e}"; return 2
  let t2 ← IO.monoMsNow
  IO.println s!"buildTiling2Mixed ok in {t2 - t1} ms: shards {E.base.S.shards.length}, wide units \
    {E.wideUnits.length}, tables {E.base.tables.length} {← mem}"
  out.flush
  let H : Nat → Nat := keyHeight sys
  let nSW := E.base.S.shards.length + E.wideUnits.length
  let HT : Nat → Nat := fun t => keyHeight sys (nSW + t)
  let specs := tiling2MixedFixedSpecs E.base.S H HT E.wideUnits E.base.tables
  for ci in [0:specs.length] do
    let s := specs.getD ci default
    IO.println s!"  matrix {ci}: rows {s.rows} width {s.width}; key height {keyHeight sys ci} width \
      {(sys.circuits.getD ci default).preprocessedWidth}"
  let okB := Tiling2FastColumns.tiling2FastOkB E.base.S
  let shapeB := tiling2FixedShapeB sys specs
  let pow2B := tiling2FixedPow2B sys sys.fri.logBlowup
  IO.println s!"tiling2FastOkB={okB} tiling2FixedShapeB={shapeB} tiling2FixedPow2B={pow2B}"
  -- The other keys of the hop: with `congrB`, their `H`, `HT`, `specs` and columns are this key's.
  let mut others : Array (String × Option (Array Digest)) := #[]
  let mut othersOk := true
  for path in o.also do
    let bytes ← IO.FS.readBinFile path
    match decodeKey bytes with
    | none => IO.println s!"also {path}: decodeKey none"; othersOk := false
    | some k' =>
      match keyToSystem o.pinned k' with
      | none => IO.println s!"also {path}: {systemError o.pinned k'}"; othersOk := false
      | some sys' =>
        let c := congrB sys sys'
        let s' := tiling2FixedShapeB sys' specs
        let p' := tiling2FixedPow2B sys' sys'.fri.logBlowup
        IO.println s!"also {path}: blake3 {(Blake3.hash bytes).toHex}, congrB={c} \
          tiling2FixedShapeB={s'} tiling2FixedPow2B={p'}"
        othersOk := othersOk && c && s' && p'
        others := others.push (path, k'.preprocessedCommit)
  out.flush
  if !(okB && shapeB && pow2B && othersOk) then return 1
  if o.shapeOnly then return 0
  let t2 ← IO.monoMsNow
  let tb ← IO.lazyPure fun _ => Tiling2FastColumns.mk E.base.S H HT E.wideUnits E.base.tables
  let t3 ← IO.monoMsNow
  IO.println s!"fast column tables: {t3 - t2} ms, places {tb.shards.toList.map (·.places.size)} {← mem}"
  out.flush
  let p : StreamPar := { cols := o.cols, rows := o.rows, ntt := o.ntt }
  let root ← IO.lazyPure fun _ =>
    fixedRootStreamed p sys (fun ci => Nat.log2 (specs.getD ci default).rows) (Tiling2FastColumns.col tb)
  let t4 ← IO.monoMsNow
  IO.println s!"streamed root {root.toHex} in {t4 - t3} ms (cols {p.cols} rows {p.rows} ntt {p.ntt}) {← mem}"
  let rootEq := decide (k.preprocessedCommit = some #[root])
  IO.println s!"commit = some #[root]: {rootEq}"
  IO.println s!"tiling2FixedRootB={shapeB && pow2B && rootEq} tiling2FastOkB={okB}"
  let mut othersEq := true
  for (path, commit') in others do
    let eq' := decide (commit' = some #[root])
    IO.println s!"also {path}: commit = some #[root]: {eq'}"
    othersEq := othersEq && eq'
  let mut expectEq := true
  match o.expect with
  | some h =>
    expectEq := root.toHex == h
    IO.println s!"expected {h}: {if expectEq then "match" else "MISMATCH"}"
  | none => pure ()
  return if okB && shapeB && pow2B && rootEq && othersEq && expectEq then 0 else 1

end CheckTiling2FixedRoot

def main (args : List String) : IO UInt32 :=
  match args with
  | pred :: key :: input :: rest =>
    match CheckTiling2FixedRoot.parseOpts {} rest with
    | .ok o => CheckTiling2FixedRoot.run pred key input o
    | .error e => do IO.eprintln s!"bad option: {e}"; return 2
  | _ => do
    IO.eprintln "usage: tiling2-fixed-root-check <predecessor-key> <hop-key.vk> <hop-input.json> \
      [--pinned] [--cols P] [--rows R] [--ntt N] [--expect HEX] [--shape-only] [--also KEY]..."
    return 2
