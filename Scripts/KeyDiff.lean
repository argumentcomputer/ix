import Cryptix.CertiFRI.P3.WireZk
import Cryptix.CertiFRI.P3.Blake3

/-!
# Field-by-field comparison of encoded verifying keys (`Scripts/KeyDiff.lean`)

A diagnosis tool, no proofs. It decodes verifying keys with the decoders of the Lean verifier
(`Cryptix.CertiFRI.P3.Wire.key` for the transparent layout `7`, `Cryptix.CertiFRI.P3.Wire.zkKey` for the hiding
layout `6`), without their checks, so that a key that fails `Key.check` can still be read.

* `key-diff A` describes one key: the header, every circuit record with the sizes that enter the
  digest of the circuits (`vkDigestPreimage`), the commitment and the preprocessed indices, the
  BLAKE3 digest of the file, and whether the key passes its checks.
* `key-diff A B` compares two keys component by component, in wire order: it prints the first
  differing component by name, then every differing component, then the circuits that differ.

Options: `--names FILE` (one circuit name per line, in key order; `Scripts/KeyDiffHop1.lean`
writes such a file) names the circuits in the output; `--no-check` skips `Key.check`.

Exit code: `0` if the files are byte-equal (or one key was described), `1` if they differ, `2` on
a usage or decoding error.

It imports only the wire modules of CertiFRI, so it runs interpreted against a built tree:
`lean --run Scripts/KeyDiff.lean A B` under that tree's `LEAN_PATH`.
-/

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

namespace KeyDiff

def hexList (l : List UInt8) : String :=
  String.join (l.map fun x =>
    let s := String.ofList (Nat.toDigits 16 x.toNat)
    if s.length == 1 then "0" ++ s else s)

def hexBytes (b : ByteArray) : String := hexList b.toList

def digestHex (d : Digest) : String := hexList (encDigest d)

/-- A decoded key file. -/
structure Decoded where
  /-- The layout version: `7` (transparent) or `6` (hiding). -/
  layout : Nat
  key : Key
  /-- `randomizer_width` and `min_log_degree` of a hiding key. -/
  zk : Option (Nat × Nat)

/-- Decode a key file without its checks: layout `7`, else the hiding layout `6`. -/
def decode (bytes : ByteArray) : Option Decoded :=
  match Decoder.run Wire.key bytes with
  | some k => some ⟨7, k, none⟩
  | none =>
    match Decoder.run Wire.zkKey bytes with
    | some z => some ⟨6, z.key, some (z.randomizerWidth, z.minLogDegree)⟩
    | none => none

/-- The largest root degree of each circuit, if every record passes `KeyCircuit.validate`. -/
def Decoded.userMax (d : Decoded) : Option (Array Nat) :=
  d.key.circuits.mapM (KeyCircuit.validate d.key.params.logBlowup)

/-- The largest root degree of each circuit from the node degrees alone (no checks). -/
def rootDegree (c : KeyCircuit) : Option Nat :=
  (recomputeDegrees? c.graph.nodes).map fun degrees =>
    c.graph.zeros.foldl (fun acc z => max acc (degrees.getD z 0)) 0

/-- The digest of the circuits recomputed from the records, in the domain of the layout. -/
def Decoded.digestOfCircuits (d : Decoded) : Option Digest :=
  d.userMax.map fun um =>
    if d.layout == 6 then vkDigestOfZk d.key.circuits um else vkDigestOf d.key.circuits um

/-- The checks of the key's own decoder. -/
def Decoded.checked (d : Decoded) : Bool :=
  match d.zk with
  | none => d.key.check
  | some (w, m) => ZkKey.check ⟨d.key, w, m⟩

def showSource : Source → String
  | .preprocessed => "prep"
  | .main => "main"
  | .stage2 => "stage2"

def showNode : Node Goldilocks → String
  | .const c => s!"const {repr c}"
  | .var col => s!"var {showSource col.source}[{col.index}]{if col.next then "'" else ""}"
  | .pub i => s!"pub {i}"
  | .isFirstRow => "is_first_row"
  | .isLastRow => "is_last_row"
  | .isTransition => "is_transition"
  | .add a b => s!"add {a} {b}"
  | .sub a b => s!"sub {a} {b}"
  | .mul a b => s!"mul {a} {b}"
  | .neg a => s!"neg {a}"

def showLookup (l : Lookup) : String := s!"mult={l.multiplicity} args={l.args.toList}"

/-- The counts of node kinds of a graph. -/
def nodeKinds (nodes : Array (Node Goldilocks)) : String :=
  let count (p : Node Goldilocks → Bool) : Nat := nodes.foldl (fun n nd => if p nd then n + 1 else n) 0
  let consts := count fun | .const _ => true | _ => false
  let mainV := count fun | .var ⟨.main, _, _⟩ => true | _ => false
  let prepV := count fun | .var ⟨.preprocessed, _, _⟩ => true | _ => false
  let st2V := count fun | .var ⟨.stage2, _, _⟩ => true | _ => false
  let nextV := count fun | .var ⟨_, true, _⟩ => true | _ => false
  let pubs := count fun | .pub _ => true | _ => false
  let sels := count fun | .isFirstRow | .isLastRow | .isTransition => true | _ => false
  let adds := count fun | .add _ _ => true | _ => false
  let subs := count fun | .sub _ _ => true | _ => false
  let muls := count fun | .mul _ _ => true | _ => false
  let negs := count fun | .neg _ => true | _ => false
  s!"const={consts} main={mainV} prep={prepV} stage2={st2V} next={nextV} pub={pubs} \
    sel={sels} add={adds} sub={subs} mul={muls} neg={negs}"

/-- The name of circuit `i`, if a names file was given. -/
def circuitName (names : Array String) (i : Nat) : String :=
  match names[i]? with
  | some n => s!" ({n})"
  | none => ""

/-- The first eight bytes of the BLAKE3 digest of a circuit record's encoding. -/
def recordTag (c : KeyCircuit) : String :=
  hexList ((blake3 ⟨(encKeyCircuit c).toArray⟩).toList.take 8)

def describeParams (d : Decoded) : String :=
  let p := d.key.params
  let zk := match d.zk with
    | none => ""
    | some (w, m) => s!" randomizer_width={w} min_log_degree={m}"
  s!"layout={d.layout} log_blowup={p.logBlowup} cap_height={p.capHeight} \
    log_final_poly_len={p.logFinalPolyLen} max_log_arity={p.maxLogArity} \
    num_queries={p.numQueries} commit_pow={p.commitPowBits} query_pow={p.queryPowBits} \
    stage_1_pinning={p.stage1Pinning}{zk}"

def describeCircuit (names : Array String) (i : Nat) (c : KeyCircuit) : String :=
  let um := match rootDegree c with
    | some d => toString d
    | none => "?"
  s!"circuit[{i}]{circuitName names i}: main_width={c.mainWidth} \
    prep={c.preprocessedWidth}x{c.preprocessedHeight} \
    max_constraint_degree={c.maxConstraintDegree} lookup_group_size={c.lookupGroupSize} \
    nodes={c.graph.nodes.size} lookup_prefix_len={c.lookupPrefixLen} \
    zeros={c.graph.zeros.size} lookups={c.graph.lookups.size} stage2_width={c.stage2Width} \
    constraint_count={c.constraintCount} user_max={um} quotient_degree={c.quotientDegree} \
    [{nodeKinds c.graph.nodes}] record={recordTag c}"

def describeTrailer (k : Key) : List String :=
  let commit := match k.preprocessedCommit with
    | none => "preprocessed_commit: none"
    | some cap => s!"preprocessed_commit: {cap.size} root(s) {cap.toList.map digestHex}"
  let idx := k.preprocessedIndices.toList.map fun
    | none => "-"
    | some i => toString i
  [commit, s!"preprocessed_indices: {idx}"]

def describe (path : String) (bytes : ByteArray) (d : Decoded) (check : Bool) : IO Unit := do
  IO.println s!"{path}: bytes={bytes.size} blake3={hexBytes (blake3 bytes)}"
  IO.println s!"  {describeParams d}"
  IO.println s!"  vk_digest={digestHex d.key.vkDigest} circuits={d.key.circuits.size}"
  if check then
    let recomputed := match d.digestOfCircuits with
      | some x => digestHex x
      | none => "(a circuit record fails KeyCircuit.validate)"
    IO.println s!"  digest of the circuits recomputed: {recomputed}; key checks pass: {d.checked}"

/-! ## Comparison -/

def diffScalar (name a b : String) : List String :=
  if a == b then [] else [s!"{name}: a={a} b={b}"]

/-- The first position at which two arrays differ on their common prefix, by encoding. -/
def firstDiff {α : Type} (enc : α → List UInt8) (xs ys : Array α) : Option Nat :=
  (List.range (min xs.size ys.size)).find? fun i =>
    match xs[i]?, ys[i]? with
    | some x, some y => enc x != enc y
    | _, _ => true

/-- The number of positions at which two arrays differ on their common prefix. -/
def countDiff {α : Type} (enc : α → List UInt8) (xs ys : Array α) : Nat :=
  (List.range (min xs.size ys.size)).foldl (init := 0) fun n i =>
    match xs[i]?, ys[i]? with
    | some x, some y => if enc x != enc y then n + 1 else n
    | _, _ => n + 1

/-- Whether two lists are equal as multisets. -/
def sameMultiset {α : Type} [BEq α] (xs ys : List α) : Bool :=
  xs.length == ys.length && xs.all fun x => xs.count x == ys.count x

def diffArray {α : Type} (name : String) (enc : α → List UInt8) (show' : α → String)
    (xs ys : Array α) : List String :=
  match firstDiff enc xs ys with
  | none => []
  | some j =>
    let a := match xs[j]? with | some x => show' x | none => "-"
    let b := match ys[j]? with | some y => show' y | none => "-"
    [s!"{name}: first difference at index {j}: a=[{a}] b=[{b}]; \
      {countDiff enc xs ys} of the first {min xs.size ys.size} differ"]

/-- The differing components of two circuit records, in wire order, then the derived sizes that
enter the digest of the circuits. -/
def diffCircuit (names : Array String) (i : Nat) (a b : KeyCircuit) : List String :=
  let p := s!"circuit[{i}]{circuitName names i}."
  let lookupsNote :=
    if a.graph.lookups.size == b.graph.lookups.size &&
        (firstDiff encLookup a.graph.lookups b.graph.lookups).isSome then
      let ea := a.graph.lookups.toList.map encLookup
      let eb := b.graph.lookups.toList.map encLookup
      [s!"{p}lookups are a permutation of each other: {sameMultiset ea eb}"]
    else []
  let showOpt : Option Nat → String
    | some d => toString d
    | none => "?"
  diffScalar (p ++ "main_width") (toString a.mainWidth) (toString b.mainWidth)
    ++ diffScalar (p ++ "prep_width") (toString a.preprocessedWidth) (toString b.preprocessedWidth)
    ++ diffScalar (p ++ "prep_height") (toString a.preprocessedHeight)
      (toString b.preprocessedHeight)
    ++ diffScalar (p ++ "max_constraint_degree") (toString a.maxConstraintDegree)
      (toString b.maxConstraintDegree)
    ++ diffScalar (p ++ "lookup_group_size") (toString a.lookupGroupSize)
      (toString b.lookupGroupSize)
    ++ diffScalar (p ++ "node_count") (toString a.graph.nodes.size) (toString b.graph.nodes.size)
    ++ diffScalar (p ++ "lookup_prefix_len") (toString a.lookupPrefixLen)
      (toString b.lookupPrefixLen)
    ++ diffArray (p ++ "nodes") encNode showNode a.graph.nodes b.graph.nodes
    ++ diffScalar (p ++ "zero_count") (toString a.graph.zeros.size) (toString b.graph.zeros.size)
    ++ diffArray (p ++ "zeros") encU16 toString a.graph.zeros b.graph.zeros
    ++ diffScalar (p ++ "lookup_count") (toString a.graph.lookups.size)
      (toString b.graph.lookups.size)
    ++ diffArray (p ++ "lookups") encLookup showLookup a.graph.lookups b.graph.lookups
    ++ lookupsNote
    ++ diffScalar (p ++ "stage2_width (derived)") (toString a.stage2Width) (toString b.stage2Width)
    ++ diffScalar (p ++ "constraint_count (derived)") (toString a.constraintCount)
      (toString b.constraintCount)
    ++ diffScalar (p ++ "user_max (derived)") (showOpt (rootDegree a)) (showOpt (rootDegree b))

def diffParams (a b : Decoded) : List String :=
  let pa := a.key.params
  let pb := b.key.params
  let zkField (d : Decoded) (f : Nat × Nat → Nat) : String :=
    match d.zk with
    | some z => toString (f z)
    | none => "-"
  diffScalar "params.log_blowup" (toString pa.logBlowup) (toString pb.logBlowup)
    ++ diffScalar "params.cap_height" (toString pa.capHeight) (toString pb.capHeight)
    ++ diffScalar "params.log_final_poly_len" (toString pa.logFinalPolyLen)
      (toString pb.logFinalPolyLen)
    ++ diffScalar "params.max_log_arity" (toString pa.maxLogArity) (toString pb.maxLogArity)
    ++ diffScalar "params.num_queries" (toString pa.numQueries) (toString pb.numQueries)
    ++ diffScalar "params.commit_pow" (toString pa.commitPowBits) (toString pb.commitPowBits)
    ++ diffScalar "params.query_pow" (toString pa.queryPowBits) (toString pb.queryPowBits)
    ++ diffScalar "params.stage_1_pinning" (toString pa.stage1Pinning) (toString pb.stage1Pinning)
    ++ diffScalar "params.randomizer_width" (zkField a (·.1)) (zkField b (·.1))
    ++ diffScalar "params.min_log_degree" (zkField a (·.2)) (zkField b (·.2))

def diffTrailer (a b : Key) : List String :=
  let showCommit : Option (Array Digest) → String
    | none => "none"
    | some cap => s!"{cap.toList.map digestHex}"
  let showIdx (k : Key) : String :=
    toString (k.preprocessedIndices.toList.map fun
      | none => "-"
      | some i => toString i)
  diffScalar "preprocessed_commit" (showCommit a.preprocessedCommit)
      (showCommit b.preprocessedCommit)
    ++ diffScalar "preprocessed_indices" (showIdx a) (showIdx b)

/-- The circuits of the common prefix that differ. -/
def differingCircuits (a b : Key) : List Nat :=
  (List.range (min a.circuits.size b.circuits.size)).filter fun i =>
    match a.circuits[i]?, b.circuits[i]? with
    | some x, some y => encKeyCircuit x != encKeyCircuit y
    | _, _ => true

/-- Every differing component of two keys, in wire order. -/
def diffKeys (names : Array String) (a b : Decoded) : List String :=
  diffScalar "layout_version" (toString a.layout) (toString b.layout)
    ++ diffScalar "vk_digest" (digestHex a.key.vkDigest) (digestHex b.key.vkDigest)
    ++ diffParams a b
    ++ diffScalar "circuit_count" (toString a.key.circuits.size) (toString b.key.circuits.size)
    ++ (differingCircuits a.key b.key).flatMap (fun i =>
      match a.key.circuits[i]?, b.key.circuits[i]? with
      | some x, some y => diffCircuit names i x y
      | _, _ => [])
    ++ diffTrailer a.key b.key

/-- The first byte offset at which two files differ. -/
def firstByteDiff (a b : ByteArray) : Option Nat :=
  (List.range (min a.size b.size)).find? fun i => a.get! i != b.get! i

structure Args where
  files : List String := []
  names : Option String := none
  check : Bool := true

def parseArgs : List String → Args → Option Args
  | [], acc => some { acc with files := acc.files.reverse }
  | "--names" :: f :: rest, acc => parseArgs rest { acc with names := some f }
  | "--no-check" :: rest, acc => parseArgs rest { acc with check := false }
  | f :: rest, acc => if f.startsWith "--" then none else parseArgs rest { acc with files := f :: acc.files }

def readKey (path : String) : IO (ByteArray × Option Decoded) := do
  let bytes ← IO.FS.readBinFile path
  return (bytes, decode bytes)

def readNames : Option String → IO (Array String)
  | none => pure #[]
  | some f => do
    let text ← IO.FS.readFile f
    pure ((text.splitOn "\n").filter (· != "")).toArray

def runDescribe (path : String) (names : Array String) (check : Bool) : IO UInt32 := do
  let (bytes, d?) ← readKey path
  let some d := d?
    | IO.eprintln s!"{path}: not a layout-7 nor a hiding layout-6 key ({bytes.size} bytes)"; return 2
  describe path bytes d check
  for (c, i) in d.key.circuits.toList.zipIdx do
    IO.println s!"  {describeCircuit names i c}"
  for line in describeTrailer d.key do
    IO.println s!"  {line}"
  return 0

def runDiff (pa pb : String) (names : Array String) (check : Bool) : IO UInt32 := do
  let (ba, da?) ← readKey pa
  let (bb, db?) ← readKey pb
  let some da := da?
    | IO.eprintln s!"{pa}: not a layout-7 nor a hiding layout-6 key ({ba.size} bytes)"; return 2
  let some db := db?
    | IO.eprintln s!"{pb}: not a layout-7 nor a hiding layout-6 key ({bb.size} bytes)"; return 2
  IO.println "a:"
  describe pa ba da check
  IO.println "b:"
  describe pb bb db check
  if ba.data == bb.data then
    IO.println "key-diff: the two files are byte-equal"
    return 0
  IO.println s!"first differing byte offset: {firstByteDiff ba bb}"
  let diffs := diffKeys names da db
  match diffs with
  | [] =>
    IO.println "key-diff: the decoded keys agree in every component, but the files differ \
      (trailing or non-canonical bytes)"
  | first :: _ =>
    IO.println s!"first differing component: {first}"
    IO.println s!"all differing components ({diffs.length}):"
    for line in diffs do
      IO.println s!"  {line}"
  let dc := differingCircuits da.key db.key
  IO.println s!"circuits that differ: {dc.length} of {min da.key.circuits.size db.key.circuits.size}"
  for i in dc do
    match da.key.circuits[i]?, db.key.circuits[i]? with
    | some x, some y =>
      IO.println s!"  a {describeCircuit names i x}"
      IO.println s!"  b {describeCircuit names i y}"
    | _, _ => pure ()
  return 1

end KeyDiff

def main (args : List String) : IO UInt32 := do
  let usage : IO UInt32 := do
    IO.eprintln "usage: key-diff [--names FILE] [--no-check] <key A> [<key B>]"
    return 2
  match KeyDiff.parseArgs args {} with
  | none => usage
  | some a =>
    let names ← KeyDiff.readNames a.names
    match a.files with
    | [f] => KeyDiff.runDescribe f names a.check
    | [f, g] => KeyDiff.runDiff f g names a.check
    | _ => usage
