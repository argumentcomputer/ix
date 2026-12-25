import Ix.Cert.ProgramBridge.FixedRootStream
import Cryptix.CertiFRI.P3.Wire
import Cryptix.CertiFRI.P3.WireZk

/-!
# The streamed fixed-trace root, compiled (`Scripts/MeasureFixedRootStream.lean`)

`Ix.Cert.ProgramBridge.FixedRootStream.fixedRootStreamed` is proved equal to
`Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot` (`Ix.Cert.ProgramBridge.fixedRootStreamed_eq`). This runner
executes it compiled, on synthetic columns of the shape of a committed key (the cost does not
depend on the values), and reports wall time and peak memory (`VmHWM`). It decides the settings of
the parallelism and whether a full-size root fits the machine. Nothing here is a proof.

Modes:

```
tiling2-fixed-root-stream ntt <k> <lb> <depth>
    one column of 2 ^ k entries extended to 2 ^ (k + lb), the transform split into tasks
    down to <depth> levels (0: `cosetLde` as written). The checksum must not depend on <depth>.
tiling2-fixed-root-stream cols <k> <lb> <n> <par> <depth>
    <n> columns extended and packed, <par> + 1 at a time.
tiling2-fixed-root-stream hash <h> <width> <rows> <cols>
    the digests of 2 ^ <h> rows of <width> packed columns (`groupDigests`, no extension): the
    cost of the hashing alone, the rows in 2 ^ <rows> ranges.
tiling2-fixed-root-stream stream <key.vk> [--shift S] [--cols P] [--rows R] [--ntt N]
    [--cosets C] [--only CI] [--extra-blowup E] [--compare]
    the streamed root of a system with the fixed widths and heights of the key, heights divided
    by 2 ^ S. `--only CI` keeps the fixed trace of circuit CI alone. `--extra-blowup 1` commits at
    twice the rows (the height of a hiding key; the transparent tree, as a proxy for cost).
    `--compare` also evaluates `FixedKeygen.fixedRoot` as written on the same entries and prints
    whether the two digests agree (small sizes only: it holds every extended column).
```

The number of task threads is `LEAN_NUM_THREADS` (default: every core).
-/

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.FixedKeygen
open Cryptix.CertiFRI.Stark (System)
open Ix.Cert.ProgramBridge.FixedRootStream

namespace MeasureFixedRootStream

/-- A key file read as a transparent or as a hiding key: the key, and whether it is hiding. -/
def readKey (path : String) : IO (Key × Bool) := do
  let bytes ← IO.FS.readBinFile path
  match decodeKey bytes with
  | some k => return (k, false)
  | none =>
    match decodeZkKey bytes with
    | some k => return (k.key, true)
    | none => throw (IO.userError s!"{path}: neither decodeKey nor decodeZkKey accepts the file")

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

def checksum (a : Array Goldilocks) : UInt64 :=
  let n := a.size
  (a.getD 0 0).val ^^^ (a.getD (n / 3) 0).val ^^^ (a.getD (n / 2) 0).val ^^^ (a.getD (n - 1) 0).val

def digestWords (d : Digest) : String :=
  s!"{d.w0}.{d.w1}.{d.w2}.{d.w3}.{d.w4}.{d.w5}.{d.w6}.{d.w7}"

def nttBench (k lb depth : Nat) : IO UInt32 := do
  let out ← IO.getStdout
  IO.println s!"ntt: k={k} lb={lb} depth={depth} start: {← mem}"
  let t0 ← IO.monoMsNow
  let tb ← IO.lazyPure fun _ => ldeTables k lb
  let v ← IO.lazyPure fun _ => Array.ofFn (n := 2 ^ k) fun r : Fin (2 ^ k) => entry r.val 7
  let t1 ← IO.monoMsNow
  IO.println s!"tables and input: {t1 - t0} ms sizes={tb.twFwd.size},{v.size} {← mem}"
  out.flush
  let e ← IO.lazyPure fun _ => extend depth k lb tb v
  let s := checksum e
  let t2 ← IO.monoMsNow
  IO.println s!"extend depth={depth}: {t2 - t1} ms size={e.size} checksum={s} {← mem}"
  return 0

def colsBench (k lb n par depth : Nat) : IO UInt32 := do
  let out ← IO.getStdout
  IO.println s!"cols: k={k} lb={lb} n={n} par={par} depth={depth} start: {← mem}"
  let t0 ← IO.monoMsNow
  let tb ← IO.lazyPure fun _ => ldeTables k lb
  let t1 ← IO.monoMsNow
  IO.println s!"tables: {t1 - t0} ms {← mem}"
  out.flush
  let cs ← IO.lazyPure fun _ =>
    parMap par (fun c => Hashers.rowBytes (extend depth k lb tb
      (Array.ofFn (n := 2 ^ k) fun r : Fin (2 ^ k) => entry r.val c))) (List.range n)
  let sz := cs.foldl (fun acc b => acc + b.size) 0
  let t2 ← IO.monoMsNow
  IO.println s!"{n} columns extended and packed, {par + 1} at a time: {t2 - t1} ms \
    ({(t2 - t1) / (max 1 n)} ms a column of wall time) bytes={sz} {← mem}"
  return 0

def hashBench (h width rows cols : Nat) : IO UInt32 := do
  let out ← IO.getStdout
  IO.println s!"hash: rows=2^{h} width={width} ranges=2^{rows} start: {← mem}"
  let t0 ← IO.monoMsNow
  let packed ← IO.lazyPure fun _ => Array.ofFn (n := width) fun c : Fin width =>
    Hashers.rowBytes (Array.ofFn (n := 2 ^ h) fun r : Fin (2 ^ h) => entry r.val c.val)
  let sz := packed.foldl (fun acc b => acc + b.size) 0
  let t1 ← IO.monoMsNow
  IO.println s!"{width} packed columns: {t1 - t0} ms bytes={sz} {← mem}"
  out.flush
  let g : List (Nat × Nat) := (List.range width).map fun c => (0, c)
  let p : StreamPar := { cols := cols, rows := rows, ntt := 0 }
  let ds ← IO.lazyPure fun _ =>
    groupDigests p DomainSep.v6Batch.leafKey Blake3.flagDeriveKeyMaterial h
      (fun q => packed.getD q.2 ByteArray.empty) g
  let w := digestWords (ds.getD (2 ^ h - 1) default)
  let t2 ← IO.monoMsNow
  IO.println s!"group digests: {t2 - t1} ms ({(t2 - t1) * 1000000 / 2 ^ h} ns a row) \
    size={ds.size} last={w} {← mem}"
  return 0

structure Opts where
  shift : Nat := 0
  cols : Nat := 0
  rows : Nat := 0
  ntt : Nat := 0
  cosets : Nat := 0
  only : Option Nat := none
  extraBlowup : Nat := 0
  compare : Bool := false

def parseOpts : Opts → List String → Except String Opts
  | o, [] => .ok o
  | o, "--compare" :: rest => parseOpts { o with compare := true } rest
  | o, flag :: v :: rest =>
    match v.toNat? with
    | none => .error s!"{flag} {v}"
    | some n =>
      match flag with
      | "--shift" => parseOpts { o with shift := n } rest
      | "--cols" => parseOpts { o with cols := n } rest
      | "--rows" => parseOpts { o with rows := n } rest
      | "--ntt" => parseOpts { o with ntt := n } rest
      | "--cosets" => parseOpts { o with cosets := n } rest
      | "--only" => parseOpts { o with only := some n } rest
      | "--extra-blowup" => parseOpts { o with extraBlowup := n } rest
      | _ => .error s!"unknown option {flag}"
  | _, [a] => .error s!"unknown argument {a}"

def stream (path : String) (o : Opts) : IO UInt32 := do
  let out ← IO.getStdout
  let (key, zk) ← readKey path
  let circuits : Array (Cryptix.CertiFRI.Stark.Circuit Goldilocks) := key.circuits.map fun c =>
    { (default : Cryptix.CertiFRI.Stark.Circuit Goldilocks) with
      preprocessedWidth := c.preprocessedWidth
      preprocessedHeight := c.preprocessedHeight >>> o.shift }
  let idx : Array (Option Nat) := Array.ofFn (n := key.circuits.size) fun i =>
    match o.only with
    | some ci => if i.val = ci then key.preprocessedIndices.getD i.val none else none
    | none => key.preprocessedIndices.getD i.val none
  let fri := key.params.toFriParams
  let sys : System Goldilocks Digest :=
    { circuits := circuits
      preprocessedCommit := none
      preprocessedIndices := idx
      fri := { fri with logBlowup := fri.logBlowup + o.extraBlowup }
      maxLogDegree := 32 }
  let logRows : Nat → Nat := fun ci => Nat.log2 (sys.circuits.getD ci default).preprocessedHeight
  let col : Nat → Nat → Array Goldilocks := fun ci c =>
    Array.ofFn (n := 2 ^ logRows ci) fun r : Fin (2 ^ logRows ci) => entry r.val (1000 * ci + c)
  let p : StreamPar := { cols := o.cols, rows := o.rows, ntt := o.ntt, cosets := o.cosets }
  IO.println s!"{path}: hiding={zk} shift={o.shift} blowup log {sys.fri.logBlowup} \
    cols={p.cols} rows={p.rows} ntt={p.ntt} cosets={p.cosets} only={o.only}"
  let mut cells := 0
  for ci in [0:sys.circuits.size] do
    let c := sys.circuits.getD ci default
    let has := (sys.preprocessedIndices.getD ci none).isSome
    IO.println s!"  circuit {ci}: fixed={has} width={c.preprocessedWidth} rows=2^{logRows ci} \
      committed rows 2^{logRows ci + sys.fri.logBlowup}"
    if has then cells := cells + c.preprocessedWidth * 2 ^ (logRows ci + sys.fri.logBlowup)
  IO.println s!"  committed cells {cells}; start: {← mem}"
  out.flush
  let t0 ← IO.monoMsNow
  let d ← IO.lazyPure fun _ => fixedRootStreamed p sys logRows col
  let w := digestWords d
  let t1 ← IO.monoMsNow
  IO.println s!"fixedRootStreamed: {t1 - t0} ms digest={w} {← mem}"
  out.flush
  if o.compare then
    let T ← IO.lazyPure fun _ => (Array.ofFn (n := sys.circuits.size) fun ci : Fin sys.circuits.size =>
      if (sys.preprocessedIndices.getD ci.val none).isSome then
        Array.ofFn (n := 2 ^ logRows ci.val) fun r : Fin (2 ^ logRows ci.val) =>
          Array.ofFn (n := (sys.circuits.getD ci.val default).preprocessedWidth)
            fun c : Fin (sys.circuits.getD ci.val default).preprocessedWidth =>
              entry r.val (1000 * ci.val + c.val)
      else #[] : FixedTrace Goldilocks)
    let t2 ← IO.monoMsNow
    let d' ← IO.lazyPure fun _ => FixedKeygen.fixedRoot sys T
    let w' := digestWords d'
    let t3 ← IO.monoMsNow
    IO.println s!"fixedRoot as written: {t3 - t2} ms digest={w'} {← mem}"
    IO.println s!"match={decide (d = d')}"
    if d ≠ d' then return 1
  return 0

end MeasureFixedRootStream

def main (args : List String) : IO UInt32 :=
  match args with
  | ["ntt", k, lb, depth] =>
    match k.toNat?, lb.toNat?, depth.toNat? with
    | some k, some lb, some depth => MeasureFixedRootStream.nttBench k lb depth
    | _, _, _ => do IO.eprintln "ntt <k> <lb> <depth>"; return 2
  | ["cols", k, lb, n, par, depth] =>
    match k.toNat?, lb.toNat?, n.toNat?, par.toNat?, depth.toNat? with
    | some k, some lb, some n, some par, some depth =>
      MeasureFixedRootStream.colsBench k lb n par depth
    | _, _, _, _, _ => do IO.eprintln "cols <k> <lb> <n> <par> <depth>"; return 2
  | ["hash", h, width, rows, cols] =>
    match h.toNat?, width.toNat?, rows.toNat?, cols.toNat? with
    | some h, some width, some rows, some cols =>
      MeasureFixedRootStream.hashBench h width rows cols
    | _, _, _, _ => do IO.eprintln "hash <h> <width> <rows> <cols>"; return 2
  | "stream" :: path :: rest =>
    match MeasureFixedRootStream.parseOpts {} rest with
    | .ok o => MeasureFixedRootStream.stream path o
    | .error e => do IO.eprintln s!"bad option: {e}"; return 2
  | _ => do
    IO.eprintln "usage: tiling2-fixed-root-stream ntt <k> <lb> <depth>\n       \
      tiling2-fixed-root-stream cols <k> <lb> <n> <par> <depth>\n       \
      tiling2-fixed-root-stream stream <key.vk> [--shift S] [--cols P] [--rows R] [--ntt N] \
      [--cosets C] [--only CI] [--extra-blowup E] [--compare]"
    return 2
