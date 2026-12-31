import Ix.Prover.KeyLean
import Ix.Address.Pure
import Ix.Cert.MultiStark.ConsumerKeyCheck
import Ix.Cert.ProgramBridge.MultiStarkKeys

/-! # Byte parity of the Lean verifying keys with Rust's (`key-parity`)

`Ix.FormalKeyLean` computes the verifying keys of the certified programs in Lean. This entry
encodes such a key (`encodeKey`) and compares the bytes with a key Rust wrote; on a mismatch it
decodes both and reports, per differing circuit, the widths, the preprocessed shape, the lookup
group size, the constraint degree, the lookup prefix, the node count and the first differing node,
the constraint roots and the lookups.

```
key-parity source <ixvm-a|verifier|aggregation> [<rust.key>]
key-parity ixa <package.ixa> <rust.key>
key-parity bounds [<ixvm-a|verifier|aggregation>…]
key-parity digest <key.bin>…
key-parity export-lean <dir> [<program>…]
key-parity keycheck <program> <key.bin> <source.bin>
key-parity cert <verifier|aggregation> [<rust.key>]
key-parity cert-pins <pin file> [<verifier|aggregation>…]
```

`cert` and `cert-pins` compute the key of the aggregation program or of the recursive verifier
through the certified compilation the link theorems are stated for
(`Ix.Cert.ProgramBridge.ProgramSpec.build`: `buildExportedOf`, `formalKeyOfCertOf` at the pinned
entry index) and compare it with a key Rust wrote or with the pinned digest.

`source` computes the key from the program source (`FormalKeyLean.formalKey`); `ixa` from a
compiled package (`FormalKeyLean.ixaKeyInputs`). Without a key file, `source` prints the BLAKE3
digest of the key, which `tools/formal-aiur.keys` pins. `bounds` runs the per-key bounds
(`FixedTables.programKeyBoundsOk`, `KeyBounds.claimLenOk` at the length of the claim the
aggregator accepts from a child of the key, `KeyBounds.quotientDomainOk` at log trace height 26)
on the keys computed from the sources, and fails when one does not hold. `export-lean` writes the
Lean key and the program's fixed source (`fixedSourceOf` of the exporter's bytecode) of each
program; `keycheck` runs `ix verify`'s key check (`programKeyCheckCore`, `programKeyBoundsOk`,
`claimLenOk` at the consumer's claim length) on a key and source, compiled, and times it.
-/

namespace Tests.Ix.KeyParity

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.FormalKeyLean

/-- A node, readably. -/
def nodeStr : Node Goldilocks → String
  | .const c => s!"const {c.val}"
  | .var col =>
    let src := match col.source with
      | .preprocessed => "prep" | .main => "main" | .stage2 => "stage2"
    s!"var {src}{if col.next then "'" else ""} {col.index}"
  | .pub i => s!"pub {i}"
  | .isFirstRow => "isFirstRow"
  | .isLastRow => "isLastRow"
  | .isTransition => "isTransition"
  | .add a b => s!"add {a} {b}"
  | .sub a b => s!"sub {a} {b}"
  | .mul a b => s!"mul {a} {b}"
  | .neg a => s!"neg {a}"

/-- The lookups of a graph as node-id lists, multiplicity first. -/
def lookupIds (g : Graph Goldilocks) : Array (List Nat) :=
  g.lookups.map fun l => l.multiplicity :: l.args.toList

/-- The shape of a circuit record. -/
def shape (c : KeyCircuit) : String :=
  s!"main {c.mainWidth} prep {c.preprocessedWidth}x{c.preprocessedHeight} \
    group {c.lookupGroupSize} degree {c.maxConstraintDegree} prefix {c.lookupPrefixLen} \
    nodes {c.graph.nodes.size} zeros {c.graph.zeros.size} lookups {c.graph.lookups.size}"

/-- The differences between two circuit records, empty if they are equal. -/
def circuitDiff (lean rust : KeyCircuit) : List String := Id.run do
  let mut out := []
  if shape lean != shape rust then
    out := out ++ [s!"  lean: {shape lean}", s!"  rust: {shape rust}"]
  let ln := lean.graph.nodes
  let rn := rust.graph.nodes
  match (List.range (min ln.size rn.size)).find? fun i => ln[i]! != rn[i]! with
  | some i =>
    out := out ++ [s!"  first differing node {i}: lean {nodeStr ln[i]!}, rust {nodeStr rn[i]!}"]
    for j in [i - min i 6:min (i + 6) (min ln.size rn.size)] do
      out := out ++ [s!"    {j}: lean {nodeStr ln[j]!} | rust {nodeStr rn[j]!}"]
  | none =>
    if ln.size != rn.size then
      out := out ++ [s!"  nodes agree on the common prefix of {min ln.size rn.size}"]
  if lean.graph.zeros != rust.graph.zeros then
    let lz := lean.graph.zeros
    let rz := rust.graph.zeros
    match (List.range (min lz.size rz.size)).find? fun i => lz[i]! != rz[i]! with
    | some i => out := out ++ [s!"  zeros differ at {i}: lean {lz[i]!}, rust {rz[i]!}"]
    | none => out := out ++ [s!"  zeros: lean {lz.size}, rust {rz.size}"]
  let ll := lookupIds lean.graph
  let rl := lookupIds rust.graph
  if ll != rl then
    match (List.range (min ll.size rl.size)).find? fun i => ll[i]! != rl[i]! with
    | some i => out := out ++ [s!"  lookup {i}: lean {ll[i]!}, rust {rl[i]!}"]
    | none => out := out ++ [s!"  lookups: lean {ll.size}, rust {rl.size}"]
  return out

/-- A report of the differences between two keys, the Lean circuits named by `names`. -/
def keyDiff (names : Array String) (lean rust : Key) (limit : Nat := 12) : List String := Id.run do
  let mut out := []
  if lean.params != rust.params then
    out := out ++ [s!"params: lean {repr lean.params}, rust {repr rust.params}"]
  if lean.circuits.size != rust.circuits.size then
    out := out ++ [s!"circuit count: lean {lean.circuits.size}, rust {rust.circuits.size}"]
  let mut shown := 0
  let mut differing := 0
  for i in [0:min lean.circuits.size rust.circuits.size] do
    let d := circuitDiff lean.circuits[i]! rust.circuits[i]!
    unless d.isEmpty do
      differing := differing + 1
      if shown < limit then
        shown := shown + 1
        out := out ++ [s!"circuit {i} {names.getD i "?"}:"] ++ d
  if differing > 0 then out := out ++ [s!"{differing} circuits differ"]
  if lean.preprocessedIndices != rust.preprocessedIndices then
    out := out ++ ["preprocessed indices differ"]
  if decide (lean.preprocessedCommit ≠ rust.preprocessedCommit) then
    out := out ++ ["preprocessed commitments differ"]
  if decide (lean.vkDigest ≠ rust.vkDigest) then
    out := out ++ ["vk digests differ"]
  return out

def hex (b : ByteArray) : String :=
  String.join (b.toList.map fun x =>
    let s := String.ofList (Nat.toDigits 16 x.toNat)
    if s.length == 1 then "0" ++ s else s)

/-- The 32-byte BLAKE3 digest of key bytes, in hex, as `tools/formal-aiur.keys` states it. -/
def keyDigest (bytes : ByteArray) : String := hex (AddressV05.blake3Pure bytes).hash

/-- The 64-byte `B2M16` digest of key bytes, in 128-char hex (`vk-b2m16` lines). -/
def keyDigestB2m16 (bytes : ByteArray) : String := hex (Address.b2m16Pure bytes).hash

def timed (label : String) (x : IO α) : IO α := do
  let t0 ← IO.monoMsNow
  let r ← x
  IO.eprintln s!"[key-parity] {label}: {(← IO.monoMsNow) - t0} ms"
  return r

/-- Force an `Except` computed lazily. -/
def force (x : Unit → Except String α) : IO α := do
  IO.ofExcept (← IO.lazyPure x)

/-- Compare a Lean key with Rust's key bytes; true iff the bytes are equal. -/
def compare (names : Array String) (lean : Key) (rustBytes : ByteArray) : IO Bool := do
  let leanBytes := encodeKey lean
  IO.println s!"lean key: {leanBytes.size} bytes, blake3 {keyDigest leanBytes}"
  IO.println s!"rust key: {rustBytes.size} bytes, blake3 {keyDigest rustBytes}"
  if leanBytes == rustBytes then
    IO.println "BYTE-EQUAL"
    return true
  IO.println "KEYS DIFFER"
  let some rust := decodeKey rustBytes
    | IO.println "the Rust key does not decode"; return false
  for line in keyDiff names lean rust do IO.println line
  return false

private def isLowerHex64 (s : String) : Bool :=
  s.length == 64 && s.all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

private def isLowerHex128 (s : String) : Bool :=
  s.length == 128 && s.all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- Parse and validate all `shrinker <mode> <profile> <hops> <lowering> <64-hex>` lines from a
pin file (`tools/formal-aiur.keys`), rejecting malformed or duplicate entries (`IX-3`). -/
def pinnedShrinkerKeys (text : String) : Except String (List ((String × String × Nat × String) × String)) := do
  let mut out : List ((String × String × Nat × String) × String) := []
  for raw in text.splitOn "\n" do
    let line := raw.trimAscii.toString
    if !line.startsWith "shrinker " then continue
    match line.splitOn " " with
    | ["shrinker", mode, profile, hopsStr, lowering, digest] =>
      unless mode == "stark" || mode == "stark-zk" do
        throw s!"malformed shrinker pin mode in `{line}`"
      unless profile == "balanced" || profile == "fast" || profile == "compact" ||
          profile == "balanced-lb5" || profile == "fast-lb5" || profile == "compact-lb5" do
        throw s!"malformed shrinker pin profile in `{line}`"
      let some hops := hopsStr.toNat?
        | throw s!"malformed shrinker pin hop count in `{line}`"
      unless isLowerHex64 digest do
        throw s!"malformed shrinker pin digest in `{line}`"
      let k := (mode, profile, hops, lowering)
      if out.any fun (k', _) => k' == k then
        throw s!"duplicate shrinker pin for {mode} {profile} {hops} {lowering}"
      out := out ++ [(k, digest)]
    | _ => throw s!"malformed shrinker pin line `{line}`"
  return out

/-- The pinned key digest of each program of a pin file (`tools/formal-aiur.keys`): the third
word of its `<program> <identity> <key> [<entry>]` line. Validates `ixvm-c` and `shrinker` lines
strictly. -/
def pinnedKeys (text : String) : Except String (List (String × String)) := do
  let _ ← pinnedShrinkerKeys text
  let mut out : List (String × String) := []
  let mut seen : List String := []
  for raw in text.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.isEmpty || line.startsWith "#" || line.startsWith "shrinker " ||
        line.startsWith "binding " then continue
    if line.startsWith "vk-b2m16 " || line == "vk-b2m16" then
      match line.splitOn " " with
      | ["vk-b2m16", prog, digest] =>
        unless isLowerHex128 digest do
          throw s!"malformed vk-b2m16 pin line `{line}`"
        let key := "vk-b2m16:" ++ prog
        if seen.contains key then
          throw s!"vk-b2m16 for {prog} is pinned twice"
        seen := key :: seen
        continue
      | _ => throw s!"malformed vk-b2m16 pin line `{line}`"
    if line.startsWith "binding-c " || line == "binding-c" then
      match line.splitOn " " with
      | ["binding-c", digest] =>
        unless isLowerHex64 digest do
          throw s!"malformed binding-c pin line `{line}`"
        if seen.contains "binding-c" then
          throw "binding-c is pinned twice"
        seen := "binding-c" :: seen
        continue
      | _ => throw s!"malformed binding-c pin line `{line}`"
    if line.startsWith "ixvm-c-pin " || line == "ixvm-c-pin" then
      match line.splitOn " " with
      | ["ixvm-c-pin", digest] =>
        unless isLowerHex64 digest do
          throw s!"malformed ixvm-c-pin line `{line}`"
        if seen.contains "ixvm-c-pin" then
          throw "ixvm-c-pin is pinned twice"
        seen := "ixvm-c-pin" :: seen
        continue
      | _ => throw s!"malformed ixvm-c-pin line `{line}`"
    let frontendPinKeys : List String := [
      "frontend-parse-pin", "frontend-elab-stx-pin", "frontend-elab-pin", "frontend-ixon-lite-pin"
    ]
    if let some pkey := frontendPinKeys.find? (fun k => line.startsWith (k ++ " ") || line == k) then
      match line.splitOn " " with
      | [_, digest] =>
        unless isLowerHex64 digest do
          throw s!"malformed {pkey} line `{line}`"
        if seen.contains pkey then
          throw s!"{pkey} is pinned twice"
        seen := pkey :: seen
        continue
      | _ => throw s!"malformed {pkey} line `{line}`"
    if line.startsWith "parameters " then
      let expectedV7 :=
        "parameters protocol v7 log_blowup 3 max_log_arity 4 log_final_poly_len 8 num_queries 187 query_pow_bits 28"
      let expectedLegacy :=
        s!"parameters log_blowup {keyParams.logBlowup} num_queries {keyParams.numQueries}"
      unless line == expectedV7 || line == expectedLegacy do
        throw s!"the pins state `{line}`, not `{expectedV7}`"
      continue
    match line.splitOn " " with
    | ["ixvm-c", identity, key, entry] =>
      unless isLowerHex64 identity && isLowerHex64 key && entry.toNat?.isSome do
        throw s!"malformed ixvm-c pin line `{line}`"
      if seen.contains "ixvm-c" then
        throw "ixvm-c is pinned twice"
      seen := "ixvm-c" :: seen
      out := out ++ [("ixvm-c", key)]
    | "ixvm-c" :: _ =>
      throw s!"malformed ixvm-c pin line `{line}` (expected `ixvm-c <64-hex-id> <64-hex-vk> <entry-nat>`)"
    | [program, identity, key] =>
      if program == "aggregation-c" || program == "aggregation-a" ||
          program == "aggregation-v7" || program == "aggregation-v7-a" ||
          program == "aggregation-v7-c" || program.startsWith "frontend-" then
        throw s!"malformed pin line `{line}` (expected `{program} <64-hex-id> <64-hex-vk> <entry-nat>`)"
      unless isLowerHex64 identity && isLowerHex64 key do
        throw s!"malformed pin line `{line}`"
      if seen.contains program then
        throw s!"{program} is pinned twice"
      seen := program :: seen
      out := out ++ [(program, key)]
    | [program, identity, key, entry] =>
      unless isLowerHex64 identity && isLowerHex64 key && entry.toNat?.isSome do
        throw s!"malformed pin line `{line}`"
      if seen.contains program then
        throw s!"{program} is pinned twice"
      seen := program :: seen
      out := out ++ [(program, key)]
    | _ => throw s!"malformed pin line `{line}`"
  return out

/-- Compare Pure Protocol `v7` layout-8 Lean key bytes with Rust's key bytes; true iff byte-equal. -/
def compareV7Bytes (names : Array String) (leanBytes rustBytes : ByteArray) : IO Bool := do
  IO.println s!"lean v7 key: {leanBytes.size} bytes, blake3 {keyDigest leanBytes}, b2m16 {keyDigestB2m16 leanBytes}"
  IO.println s!"rust v7 key: {rustBytes.size} bytes, blake3 {keyDigest rustBytes}, b2m16 {keyDigestB2m16 rustBytes}"
  if leanBytes == rustBytes then
    IO.println "BYTE-EQUAL"
    return true
  IO.println "KEYS DIFFER"
  let some lean := Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key leanBytes
    | IO.println "the Lean v7 key does not decode"; return false
  let some rust := Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key rustBytes
    | IO.println "the Rust v7 key does not decode"; return false
  if lean.sys.fri != rust.sys.fri then
    IO.println s!"fri params differ: lean {repr lean.sys.fri}, rust {repr rust.sys.fri}"
  if lean.sys.circuits.size != rust.sys.circuits.size then
    IO.println s!"circuit count: lean {lean.sys.circuits.size}, rust {rust.sys.circuits.size}"
  if lean.vkDigest64 != rust.vkDigest64 then
    IO.println "vkDigest64 differs"
  if lean.sys.preprocessedCommit != rust.sys.preprocessedCommit then
    IO.println "preprocessedCommit differs"
  if lean.sys.preprocessedIndices != rust.sys.preprocessedIndices then
    IO.println "preprocessedIndices differ"
  for i in [0:min lean.sys.circuits.size rust.sys.circuits.size] do
    let lc := lean.sys.circuits[i]!
    let rc := rust.sys.circuits[i]!
    if lc.mainWidth != rc.mainWidth || lc.preprocessedWidth != rc.preprocessedWidth ||
        lc.preprocessedHeight != rc.preprocessedHeight || lc.lookupGroupSize != rc.lookupGroupSize ||
        lc.maxConstraintDegree != rc.maxConstraintDegree || lc.graph.nodes.size != rc.graph.nodes.size then
      IO.println s!"circuit {i} {names.getD i "?"} differs: \
        lean(mw={lc.mainWidth}, prep={lc.preprocessedWidth}x{lc.preprocessedHeight}, grp={lc.lookupGroupSize}, deg={lc.maxConstraintDegree}, nodes={lc.graph.nodes.size}) vs \
        rust(mw={rc.mainWidth}, prep={rc.preprocessedWidth}x{rc.preprocessedHeight}, grp={rc.lookupGroupSize}, deg={rc.maxConstraintDegree}, nodes={rc.graph.nodes.size})"
  return false

/-- Extract `vk-b2m16 <program> <128-hex>` digests from a pin file (`tools/formal-aiur.keys`). -/
def pinnedVkB2m16 (text : String) : Except String (List (String × String)) := do
  let mut out : List (String × String) := []
  for raw in text.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.startsWith "vk-b2m16 " || line == "vk-b2m16" then
      match line.splitOn " " with
      | ["vk-b2m16", prog, digest] =>
        unless isLowerHex128 digest do
          throw s!"malformed vk-b2m16 pin line `{line}`"
        if out.any (·.1 == prog) then
          throw s!"vk-b2m16 for {prog} is pinned twice"
        out := out ++ [(prog, digest)]
      | _ => throw s!"malformed vk-b2m16 pin line `{line}`"
  return out

private def isV7LayoutKey (bytes : ByteArray) : Bool :=
  bytes.size ≥ 2 && bytes.get! 0 == 8 && bytes.get! 1 == 0

def programOf : String → Option Program
  | "ixvm-a" => some .ixvm
  | "aggregation-v7" => some .aggregationV7
  | "verifier" => some .verifier
  | "aggregation" => some .aggregation
  | _ => none

/-- The aggregation program and the recursive verifier, as the link theorems of
`Ix.Cert.ProgramBridge.MultiStarkPrograms` instantiate them. -/
def certSpecOf : String → Option Ix.Cert.ProgramBridge.ProgramSpec
  | "verifier" => some Ix.Cert.ProgramBridge.recursionSpec
  | "aggregation" => some Ix.Cert.ProgramBridge.aggrSpec
  | _ => none

/-- The bytes of a program's fixed tables and maps as `FixedTables.Source.ofBytes` reads them. -/
def sourceBytes (s : Ix.Cert.MultiStark.FixedTables.Source) : ByteArray := Id.run do
  let u64 (n : Nat) : ByteArray :=
    ⟨(List.range 8).toArray.map fun i => UInt8.ofNat (n >>> (8 * i))⟩
  let mut out := u64 s.tables.size
  for t in s.tables do
    let width := (t.getD 0 #[]).size
    out := out ++ u64 t.size ++ u64 width
    for row in t do
      for v in row do out := out ++ u64 v
  out := out ++ u64 s.maps.size
  for (i, o) in s.maps do out := out ++ u64 i ++ u64 o
  return out

def run : List String → IO UInt32
  | "source" :: prog :: rest => do
    let some p := programOf prog | IO.eprintln s!"unknown program {prog}"; return 2
    let t0 ← IO.monoMsNow
    if p == .ixvm || p == .aggregationV7 then
      let (names, leanBytes) ← timed "v7-key" (force fun _ => p.v7KeyBytes)
      IO.eprintln s!"[key-parity] total: {(← IO.monoMsNow) - t0} ms"
      match rest with
      | [rustKey] =>
        let rustBytes ← IO.FS.readBinFile rustKey
        if isV7LayoutKey rustBytes then
          let ok ← compareV7Bytes names leanBytes rustBytes
          return if ok then 0 else 1
        else
          let (v6Names, key) ← timed "key" (force fun _ => p.sourceKey)
          let ok ← compare v6Names key rustBytes
          return if ok then 0 else 1
      | _ =>
        IO.println s!"{p.name} v7 key: {leanBytes.size} bytes, blake3 {keyDigest leanBytes}, b2m16 {keyDigestB2m16 leanBytes}"
        return 0
    let (names, key) ← timed "key" (force fun _ => p.sourceKey)
    IO.eprintln s!"[key-parity] total: {(← IO.monoMsNow) - t0} ms"
    match rest with
    | [rustKey] =>
      let ok ← compare names key (← IO.FS.readBinFile rustKey)
      return if ok then 0 else 1
    | _ =>
      let bytes := encodeKey key
      IO.println s!"{p.name} key: {bytes.size} bytes, blake3 {keyDigest bytes}"
      return 0
  | "pins" :: pinFile :: progs => do
    let pinText ← IO.FS.readFile pinFile
    let pins ← IO.ofExcept (pinnedKeys pinText)
    let b2mPins ← IO.ofExcept (pinnedVkB2m16 pinText)
    let progs := if progs.isEmpty then ["ixvm-a", "aggregation-v7"] else progs
    let mut failed := false
    for prog in progs do
      let some p := programOf prog | IO.eprintln s!"unknown program {prog}"; return 2
      let some pinned := pins.lookup prog
        | IO.eprintln s!"{pinFile} pins no {prog} key"; return 1
      let t0 ← IO.monoMsNow
      let bytes ←
        if p == .ixvm || p == .aggregationV7 then
          pure (← force fun _ => p.v7KeyBytes).2
        else
          pure (encodeKey (← force fun _ => formalKey p))
      let derived := keyDigest bytes
      let derivedB2m := keyDigestB2m16 bytes
      IO.eprintln s!"[key-parity] {prog}: {(← IO.monoMsNow) - t0} ms"
      let b2mOk := match b2mPins.lookup prog with
        | some want => derivedB2m == want
        | none => true
      if derived == pinned && b2mOk then
        IO.println s!"{prog}: the Lean key is the pinned key {pinned}"
      else
        if derived != pinned then
          IO.eprintln s!"{prog}: the Lean key {derived} is not the pinned key {pinned}"
        if !b2mOk then
          IO.eprintln s!"{prog}: the Lean key B2M16 {derivedB2m} is not the pinned {b2mPins.lookup prog}"
        failed := true
    return if failed then 1 else 0
  | "export-lean" :: dir :: progs => do
    let progs := if progs.isEmpty then ["ixvm-a", "verifier", "aggregation"] else progs
    IO.FS.createDirAll dir
    for prog in progs do
      let some p := programOf prog | IO.eprintln s!"unknown program {prog}"; return 2
      let key ← force fun _ => formalKey p
      let plan ← force fun _ => p.plan
      let src := Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val plan.bytecode
      IO.FS.writeBinFile (System.FilePath.mk dir / s!"{prog}.lean.key.bin") (encodeKey key)
      IO.FS.writeBinFile (System.FilePath.mk dir / s!"{prog}.lean.source.bin") (sourceBytes src)
      IO.println s!"{prog}: wrote the Lean key (blake3 {keyDigest (encodeKey key)}) and source"
    return 0
  | ["keycheck", prog, keyFile, sourceFile] => do
    let some p := programOf prog | IO.eprintln s!"unknown program {prog}"; return 2
    let key ← IO.FS.readBinFile keyFile
    let src ← IO.FS.readBinFile sourceFile
    let claimLength := match p with
      | .ixvm => Ix.Cert.MultiStark.ConsumerKeyCheck.ixvmClaimLengthV7
      | .aggregationV7 => Ix.Cert.MultiStark.ConsumerKeyCheck.aggregationClaimLengthV7
      | _ => Ix.Cert.MultiStark.ConsumerKeyCheck.aggregationClaimLength
    let t0 ← IO.monoMsNow
    let pkc ← IO.lazyPure fun _ => Ix.Cert.MultiStark.FixedTables.programKeyCheckCore key src
    let t1 ← IO.monoMsNow
    let bounds ← IO.lazyPure fun _ => Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk key
    let t2 ← IO.monoMsNow
    let claimOk := match decodeKey key with
      | some k => Ix.Cert.MultiStark.KeyBounds.claimLenOk k claimLength
      | none => false
    IO.println s!"{prog} {keyFile}: blake3 {keyDigest key}; programKeyCheckCore {pkc} in \
      {t1 - t0} ms; programKeyBoundsOk {bounds} in {t2 - t1} ms; claimLenOk {claimLength} \
      {claimOk}"
    return if pkc && bounds && claimOk then 0 else 1
  | "digest" :: files => do
    for file in files do
      let bytes ← IO.FS.readBinFile file
      let decoded := (decodeKey bytes).isSome ||
        (Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key bytes).isSome
      IO.println s!"{file}: {bytes.size} bytes, blake3 {keyDigest bytes}, decodes {decoded}"
    return 0
  | "bounds" :: progs => do
    let progs := if progs.isEmpty then ["ixvm-a", "verifier", "aggregation"] else progs
    let mut failed := false
    for prog in progs do
      let some p := programOf prog | IO.eprintln s!"unknown program {prog}"; return 2
      let key ← force fun _ => formalKey p
      let bytes := encodeKey key
      let bounds := Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk bytes
      -- The claim the in-circuit aggregator accepts from a child of this key
      -- (`Aggregation.lean`, `aggr_child_check_env_digest`).
      let claimLen? : Option Nat := match p with
        | .ixvm => some 18
        | .aggregationV7 => some 34
        | .aggregation => some 18
        | .verifier => none
      let claimOk := claimLen?.all (Ix.Cert.MultiStark.KeyBounds.claimLenOk key)
      let some sys := key.toPinnedSystem
        | IO.eprintln s!"{prog}: the key has no pinned system"; return 1
      let quotientH := (List.range 33).foldl (fun acc h =>
        if Ix.Cert.MultiStark.KeyBounds.quotientDomainOk sys h then h else acc) 0
      IO.println s!"{prog}: blake3 {keyDigest bytes}, programKeyBoundsOk {bounds}, \
        maxLookupLen {Ix.Cert.MultiStark.Pinned.maxLookupLen key}, claim length {claimLen?} ok \
        {claimOk}, maxLogDegree {sys.maxLogDegree}, quotientDomainOk up to log height \
        {quotientH}, at 26: {Ix.Cert.MultiStark.KeyBounds.quotientDomainOk sys 26}"
      unless bounds && claimOk && Ix.Cert.MultiStark.KeyBounds.quotientDomainOk sys 26 do
        failed := true
    return if failed then 1 else 0
  | "cert" :: prog :: rest => do
    let some s := certSpecOf prog | IO.eprintln s!"unknown program {prog}"; return 2
    let t0 ← IO.monoMsNow
    let (_, _, names, key) ← force fun _ => s.build
    IO.eprintln s!"[key-parity] {prog} certificate key: {(← IO.monoMsNow) - t0} ms"
    match rest with
    | [rustKey] =>
      let ok ← compare names key (← IO.FS.readBinFile rustKey)
      return if ok then 0 else 1
    | _ =>
      let bytes := encodeKey key
      IO.println s!"{prog} certificate key: {bytes.size} bytes, blake3 {keyDigest bytes}"
      return 0
  | "cert-pins" :: pinFile :: progs => do
    let pins ← IO.ofExcept (pinnedKeys (← IO.FS.readFile pinFile))
    let progs := if progs.isEmpty then ["verifier", "aggregation"] else progs
    let mut failed := false
    for prog in progs do
      let some s := certSpecOf prog | IO.eprintln s!"unknown program {prog}"; return 2
      let some pinned := pins.lookup prog
        | IO.eprintln s!"{pinFile} pins no {prog} key"; return 1
      let t0 ← IO.monoMsNow
      let (_, _, _, key) ← force fun _ => s.build
      let derived := keyDigest (encodeKey key)
      IO.eprintln s!"[key-parity] {prog}: {(← IO.monoMsNow) - t0} ms"
      if derived == pinned then
        IO.println s!"{prog}: the certificate key is the pinned key {pinned}"
      else
        IO.eprintln s!"{prog}: the certificate key {derived} is not the pinned key {pinned}"
        failed := true
    return if failed then 1 else 0
  | ["ixa-circuits", pkg, rustKey] => do
    let bytes ← IO.FS.readBinFile pkg
    let inputs ← timed "decode+lower" (force fun _ => ixaKeyInputs bytes)
    let circuits ← timed "circuits" (force fun _ =>
      Ix.Cert.MultiStark.KeyGraph.keyCircuitsOf Ix.Cert.MultiStark.FormalKey.toFelt keyParams.logBlowup
        Aiur.MultiStarkSpec.goldilocksExtDegree inputs.inputs)
    let some rust := decodeKey (← IO.FS.readBinFile rustKey)
      | IO.println "the Rust key does not decode"; return 1
    IO.println s!"rust params: {repr rust.params}"
    let lean : Key := { rust with circuits := circuits.toArray }
    let diff := keyDiff (inputs.inputs.map (·.name)).toArray lean rust
    if diff.isEmpty then IO.println "CIRCUITS EQUAL"
    for line in diff do IO.println line
    return if diff.isEmpty then 0 else 1
  | ["ixa", pkg, rustKey] => do
    let t0 ← IO.monoMsNow
    let bytes ← IO.FS.readBinFile pkg
    let rustBytes ← IO.FS.readBinFile rustKey
    if isV7LayoutKey rustBytes then
      let inputs ← timed "decode+lower-v7" (force fun _ => ixaKeyInputsV7 bytes)
      let leanBytes ← timed "v7-key" (force fun _ => inputs.v7KeyBytes)
      IO.eprintln s!"[key-parity] total: {(← IO.monoMsNow) - t0} ms"
      let ok ← compareV7Bytes (inputs.inputs.map (·.name)).toArray leanBytes rustBytes
      return if ok then 0 else 1
    let inputs ← timed "decode+lower" (force fun _ => ixaKeyInputs bytes)
    let key ← timed "key" (force fun _ => inputs.key)
    IO.eprintln s!"[key-parity] total: {(← IO.monoMsNow) - t0} ms"
    let ok ← compare (inputs.inputs.map (·.name)).toArray key rustBytes
    return if ok then 0 else 1
  | _ => do
    IO.eprintln "usage: key-parity source <ixvm-a|aggregation-v7> [<rust.key>] | \
      key-parity ixa <package.ixa> <rust.key> | key-parity pins <pin file> [<program>…]"
    return 2

end Tests.Ix.KeyParity

def main (args : List String) : IO UInt32 := Tests.Ix.KeyParity.run args
