import Cryptix.CertiFRI.P3.Wire
import Cryptix.CertiFRI.P3.WireZk
import Cryptix.CertiFRI.P3.FixedKeygen
import Cryptix.CertiFRI.P3.DomainSep

/-!
# Cost of the fixed-trace root of a `lean-tiling2-v1` key (`Scripts/MeasureTiling2FixedRoot.lean`)

The multi-hop theorems take, per tiling2 hop, the hypothesis that the key's fixed-trace commitment
is `Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T` (or `KeygenZk.fixedRootZk sys T` for a hiding key):
the Merkle root of the low-degree extensions of every fixed column. This runner measures what that
computation costs on the shape of a committed key, **one circuit of one key per process**, so that
the peak memory it reports (`VmHWM` of `/proc/self/status`) is that circuit's.

It measures the functions CertiFRI's `fixedRoot` is made of, on synthetic entries (the cost does
not depend on the values):

* `tables`: the three power tables `fixedMatrix` builds once per circuit (`powers`);
* `lde`: `FixedKeygen.cosetLde` on one column of `2 ^ k` entries, at the key's blowup (one more
  doubling for a hiding key), `--cols` times;
* `tree`: `FixedKeygen.root (baseHasherSep .v6Batch)` over a matrix of the circuit's fixed width
  and `2 ^ L` rows (`--tree-log L`, default 18) whose rows are read as `fixedMatrix` reads them
  (`reverseBitsLen` per entry): the cost per leaf, which does not depend on the height;
* with `--as-written`, `FixedKeygen.fixedRoot` itself on a one-circuit system of the circuit's
  width at `2 ^ (k - shift)` rows (`--shift`), to check the extrapolation of time and memory.

and prints the extrapolation to the whole circuit: `width × lde` for the extensions (sequential),
`2 ^ (k + lb) × tree` for the leaves.

Usage:

```
tiling2-fixed-root-measure shape <key.vk>
tiling2-fixed-root-measure circuit <key.vk> <circuit index> [--shift S] [--cols N]
    [--tree-log L] [--as-written] [--no-lde]
```

`--shift S` measures at `2 ^ (k - S)` rows in place of `2 ^ k` (default 0: the key's height).
The key file is one of `tools/ep1-tiling2/outer-*.vk` (hop 4) or a bundle's `hop{2,3}-prove/root-vk.bin`.
It must run compiled (`lean_exe «tiling2-fixed-root-measure»`); nothing here is a proof.
-/

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.FixedKeygen
open Cryptix.CertiFRI.Stark (System)

namespace MeasureTiling2FixedRoot

/-- A key file read as a transparent or as a hiding key: the key, and whether it is hiding. -/
def readKey (path : String) : IO (Key × Bool) := do
  let bytes ← IO.FS.readBinFile path
  match decodeKey bytes with
  | some k => return (k, false)
  | none =>
    match decodeZkKey bytes with
    | some k => return (k.key, true)
    | none => throw (IO.userError s!"{path}: neither decodeKey nor decodeZkKey accepts the file")

/-- A line of `/proc/self/status` (`VmHWM`: peak resident set, `VmRSS`: current). -/
def statusLine (key : String) : IO String := do
  let s ← IO.FS.readFile "/proc/self/status"
  match (s.splitOn "\n").find? (·.startsWith key) with
  | some l => return (l.replace "\t" " ")
  | none => return s!"{key} ?"

def mem : IO String := do
  return s!"{← statusLine "VmHWM"} {← statusLine "VmRSS"}"

/-- A synthetic entry: any word, reduced once. -/
@[inline] def entry (r c : Nat) : Goldilocks :=
  Goldilocks.ofUInt64 (r.toUInt64 * 0x9E3779B97F4A7C15 + c.toUInt64 * 0xD1B54A32D192ED03 + 0x1234567)

/-- The xor of a few entries of a column, so that the column is computed. -/
def checksum (a : Array Goldilocks) : UInt64 :=
  let n := a.size
  (a.getD 0 0).val ^^^ (a.getD (n / 3) 0).val ^^^ (a.getD (n / 2) 0).val ^^^ (a.getD (n - 1) 0).val

def digestWord (d : Digest) : UInt32 := d.w0 ^^^ d.w7

def shape (path : String) : IO UInt32 := do
  let (k, zk) ← readKey path
  let lb := k.params.logBlowup + (if zk then 1 else 0)
  IO.println s!"{path}: hiding={zk} stage1Pinning={k.params.stage1Pinning} \
    logBlowup={k.params.logBlowup} (committed blowup log {lb}) circuits={k.circuits.size}"
  let mut cells := 0
  let mut i := 0
  for c in k.circuits do
    let h := Nat.log2 c.preprocessedHeight
    let has := (k.preprocessedIndices.getD i none).isSome
    IO.println s!"  circuit {i}: fixed={has} mainWidth={c.mainWidth} \
      fixedWidth={c.preprocessedWidth} fixedHeight={c.preprocessedHeight} (2^{h}) \
      committed rows 2^{h + lb} committed cells {c.preprocessedWidth * 2 ^ (h + lb)}"
    if has then cells := cells + c.preprocessedWidth * 2 ^ (h + lb)
    i := i + 1
  IO.println s!"  committed cells in all: {cells}; as `Array Goldilocks` (24 bytes a cell): \
    {cells * 24 / 2 ^ 30} GiB; at 8 bytes a cell: {cells * 8 / 2 ^ 30} GiB"
  return 0

structure Opts where
  shift : Nat := 0
  cols : Nat := 1
  treeLog : Nat := 18
  asWritten : Bool := false
  lde : Bool := true

def parseOpts : Opts → List String → Except String Opts
  | o, [] => .ok o
  | o, "--shift" :: v :: rest =>
    match v.toNat? with
    | some n => parseOpts { o with shift := n } rest
    | none => .error s!"--shift {v}"
  | o, "--cols" :: v :: rest =>
    match v.toNat? with
    | some n => parseOpts { o with cols := n } rest
    | none => .error s!"--cols {v}"
  | o, "--tree-log" :: v :: rest =>
    match v.toNat? with
    | some n => parseOpts { o with treeLog := n } rest
    | none => .error s!"--tree-log {v}"
  | o, "--as-written" :: rest => parseOpts { o with asWritten := true } rest
  | o, "--no-lde" :: rest => parseOpts { o with lde := false } rest
  | _, a :: _ => .error s!"unknown argument {a}"

/-- A matrix of `2 ^ L` rows and `width` columns read as `FixedKeygen.fixedMatrix` reads its
extended columns: entry `c` of row `j` is entry `reverseBitsLen j L` of column `c`. -/
def treeMatrix (L width : Nat) (cols : Array (Array Goldilocks)) : RowsMatrix Goldilocks where
  logHeight := L
  width := width
  row := fun j => Array.ofFn fun c : Fin width => (cols.getD c.val #[]).getD (reverseBitsLen j L) 0

def circuit (path : String) (ci : Nat) (o : Opts) : IO UInt32 := do
  let out ← IO.getStdout
  let (key, zk) ← readKey path
  let some c := key.circuits[ci]?
    | IO.eprintln s!"{path}: no circuit {ci}"; return 2
  let lb := key.params.logBlowup + (if zk then 1 else 0)
  let k0 := Nat.log2 c.preprocessedHeight
  let k := k0 - o.shift
  let h := k + lb
  let width := c.preprocessedWidth
  IO.println s!"{path} circuit {ci}: hiding={zk} fixedWidth={width} fixedHeight=2^{k0} \
    measured at 2^{k} rows (shift {o.shift}), committed rows 2^{h} (blowup log {lb})"
  if c.preprocessedHeight == 0 || width == 0 then
    IO.println "no fixed trace: nothing to measure"; return 0
  if h > TwoAdicOps.twoAdicity (F := Goldilocks) then
    IO.eprintln "the committed height exceeds the two-adicity"; return 2
  IO.println s!"start: {← mem}"
  out.flush
  let mut ldeMs := 0
  if o.lde then
    -- The tables of `fixedMatrix`, once per circuit.
    let t0 ← IO.monoMsNow
    let twInv ← IO.lazyPure fun _ =>
      powers (TwoAdicOps.twoAdicGenerator (F := Goldilocks) k)⁻¹ (2 ^ k)
    let twFwd ← IO.lazyPure fun _ => powers (TwoAdicOps.twoAdicGenerator (F := Goldilocks) h) (2 ^ h)
    let shiftPows ← IO.lazyPure fun _ => powers (TwoAdicOps.cosetShift (F := Goldilocks)) (2 ^ k)
    let nInv : Goldilocks := (fieldOfNat (2 ^ k) : Goldilocks)⁻¹
    IO.println s!"tables: {(← IO.monoMsNow) - t0} ms sizes={twInv.size},{twFwd.size},{shiftPows.size} \
      {← mem}"
    out.flush
    for j in [0:o.cols] do
      let t1 ← IO.monoMsNow
      let v ← IO.lazyPure fun _ => Array.ofFn (n := 2 ^ k) fun r : Fin (2 ^ k) => entry r.val j
      let t2 ← IO.monoMsNow
      let e ← IO.lazyPure fun _ => cosetLde k lb twInv twFwd shiftPows nInv v
      let s := checksum e
      let t3 ← IO.monoMsNow
      ldeMs := t3 - t2
      IO.println s!"lde column {j}: input {t2 - t1} ms, cosetLde {t3 - t2} ms, \
        size={e.size} checksum={s} {← mem}"
      out.flush
  -- The tree: cost per leaf at the circuit's width.
  let L := min o.treeLog h
  let t4 ← IO.monoMsNow
  let cols ← IO.lazyPure fun _ =>
    Array.ofFn (n := width) fun cc : Fin width =>
      Array.ofFn (n := 2 ^ L) fun r : Fin (2 ^ L) => entry r.val cc.val
  let t5 ← IO.monoMsNow
  let d ← IO.lazyPure fun _ =>
    FixedKeygen.root (baseHasherSep .v6Batch) [treeMatrix L width cols]
  let dw := digestWord d
  let t6 ← IO.monoMsNow
  let treeMs := t6 - t5
  IO.println s!"tree of 2^{L} rows of width {width}: columns {t5 - t4} ms, root {treeMs} ms \
    ({treeMs * 1000000 / 2 ^ L} ns a leaf) word={dw} {← mem}"
  out.flush
  if o.asWritten then
    let sys : System Goldilocks Digest :=
      { circuits := #[{ (default : Cryptix.CertiFRI.Stark.Circuit Goldilocks) with
          preprocessedWidth := width, preprocessedHeight := 2 ^ k }]
        preprocessedCommit := none
        preprocessedIndices := #[some 0]
        fri := key.params.toFriParams
        maxLogDegree := 32 }
    let sys := if zk then { sys with fri := { sys.fri with logBlowup := lb } } else sys
    let t7 ← IO.monoMsNow
    let T ← IO.lazyPure fun _ => (#[Array.ofFn (n := 2 ^ k) fun r : Fin (2 ^ k) =>
      Array.ofFn (n := width) fun cc : Fin width => entry r.val cc.val] : FixedTrace Goldilocks)
    let t8 ← IO.monoMsNow
    IO.println s!"as written: trace {t8 - t7} ms {← mem}"
    out.flush
    let r ← IO.lazyPure fun _ => FixedKeygen.fixedRoot sys T
    let rw := digestWord r
    let t9 ← IO.monoMsNow
    IO.println s!"as written: fixedRoot at 2^{k} rows, width {width}: {t9 - t8} ms word={rw} \
      {← mem}"
    out.flush
  -- Extrapolation to the circuit at the measured height.
  let leaves := 2 ^ h
  IO.println s!"extrapolation for circuit {ci} at 2^{k} rows: extensions {width} x {ldeMs} ms = \
    {width * ldeMs / 1000} s sequential; leaves 2^{h} x {treeMs * 1000000 / 2 ^ L} ns = \
    {leaves / 2 ^ L * treeMs / 1000} s; cells {width * leaves} \
    ({width * leaves * 24 / 2 ^ 30} GiB boxed, {width * leaves * 8 / 2 ^ 30} GiB packed)"
  IO.println s!"end: {← mem}"
  return 0

end MeasureTiling2FixedRoot

def main (args : List String) : IO UInt32 :=
  match args with
  | ["shape", path] => MeasureTiling2FixedRoot.shape path
  | "circuit" :: path :: ci :: rest =>
    match ci.toNat?, MeasureTiling2FixedRoot.parseOpts {} rest with
    | some ci, .ok o => MeasureTiling2FixedRoot.circuit path ci o
    | _, .error e => do IO.eprintln s!"bad option: {e}"; return 2
    | none, _ => do IO.eprintln s!"bad circuit index {ci}"; return 2
  | _ => do
    IO.eprintln "usage: tiling2-fixed-root-measure shape <key.vk>\n       \
      tiling2-fixed-root-measure circuit <key.vk> <circuit index> [--shift S] [--cols N] \
      [--tree-log L] [--as-written] [--no-lde]"
    return 2
