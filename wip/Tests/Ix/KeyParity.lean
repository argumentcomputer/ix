import Ix.Cert.MultiStark.OuterZkCompact
import Ix.Address.Pure
import Ix.FormalKeyLean
import Ix.Cert.MultiStark.ConsumerKeyCheck
import Ix.Cert.ProgramBridge.MultiStarkKeys
import Ix.Cert.ProgramBridge.OuterLinkCheck
import Ix.Cert.ProgramBridge.OuterZkKey
import Ix.Cert.ProgramBridge.OuterZkLink

/-! # Byte parity of the Lean verifying keys with Rust's (`key-parity`)

`Ix.FormalKeyLean` computes the verifying keys of the certified programs in Lean. This entry
encodes such a key (`encodeKey`) and compares the bytes with a key Rust wrote; on a mismatch it
decodes both and reports, per differing circuit, the widths, the preprocessed shape, the lookup
group size, the constraint degree, the lookup prefix, the node count and the first differing node,
the constraint roots and the lookups.

```
key-parity source <ixvm|verifier|aggregation> [<rust.key>]
key-parity ixa <package.ixa> <rust.key>
key-parity bounds [<ixvm|verifier|aggregation>…]
key-parity digest <key.bin>…
key-parity export-lean <dir> [<program>…]
key-parity keycheck <program> <key.bin> <source.bin>
key-parity cert <verifier|aggregation> [<rust.key>]
key-parity cert-pins <pin file> [<verifier|aggregation>…]
key-parity outer <pin file> [<dir>]
key-parity outer-zk <pin file> [<dir>]
```

`outer` computes the transparent outer (shrinker) key of the recursive verifier at each outer FRI
profile (`Ix.Cert.ProgramBridge.outerKeyOfCertOf`) and its `shrinker_vk_digest`, and compares the
digest with the `shrinker stark-128 <profile> 1 compiled-trace-v1` pin; it evaluates the outer link
checks (`outerLinkChecksB`) and CertiFRI's key checker `keyChecksOneShardImported` on the key and
its Lean-computed fixed traces; with `<dir>`, also the key
bytes with `<dir>/stark-128-<profile>.key.bin` and the fixed traces with
`<dir>/stark-128-<profile>.fixed.bin`, as the shrinker's `export_outer_keys_to_dir` writes them.

`outer-zk` does the same for the hiding outer key (`outerZkKeyOfCertOf`, pin
`shrinker stark-128-zk <profile> …`, checker `zkKeyChecksSingleImported`, files
`stark-128-zk-<profile>.*`), and evaluates the hiding link checks `outerZkLinkChecksB` (among them
`zkSysAgreeB`) against the transparent outer key of the same profile, the runnable hypothesis of
`Ix.Cert.ProgramBridge.outerZkLink_formalKey_of_checks`.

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

open CertiFri.Stark CertiFri.P3 CertiFri.P3.Wire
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

/-- The BLAKE3 digest of key bytes, in hex, as `tools/formal-aiur.keys` states it. -/
def keyDigest (bytes : ByteArray) : String := hex (Address.blake3Pure bytes).hash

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

/-- The pinned key digest of each program of a pin file (`tools/formal-aiur.keys`): the third
word of its `<program> <identity> <key> [<entry>]` line. -/
def pinnedKeys (text : String) : Except String (List (String × String)) := do
  let mut out := []
  for raw in text.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.isEmpty || line.startsWith "#" || line.startsWith "shrinker " then continue
    if line.startsWith "parameters " then
      let expected :=
        s!"parameters log_blowup {keyParams.logBlowup} num_queries {keyParams.numQueries}"
      unless line == expected do throw s!"the pins state `{line}`, not `{expected}`"
      continue
    match line.splitOn " " with
    | program :: _ :: key :: _ => out := out ++ [(program, key)]
    | _ => throw s!"malformed pin line `{line}`"
  return out

def programOf : String → Option Program
  | "ixvm" => some .ixvm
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
    let (names, key) ← timed "key" (force fun _ => p.sourceKey)
    IO.eprintln s!"[key-parity] total: {(← IO.monoMsNow) - t0} ms"
    -- `formalKeyOfCert_fixedTableSem_of_isSome` takes this check as its runnable hypothesis.
    if prog == "ixvm" then
      let committed := key.preprocessedCommit.isSome
      IO.println s!"ixvm key preprocessedCommit.isSome: {committed}"
      unless committed do
        IO.eprintln "the IxVM key commits to no fixed trace"
        return 1
    match rest with
    | [rustKey] =>
      let ok ← compare names key (← IO.FS.readBinFile rustKey)
      return if ok then 0 else 1
    | _ =>
      let bytes := encodeKey key
      IO.println s!"{p.name} key: {bytes.size} bytes, blake3 {keyDigest bytes}"
      return 0
  | "pins" :: pinFile :: progs => do
    let pins ← IO.ofExcept (pinnedKeys (← IO.FS.readFile pinFile))
    let progs := if progs.isEmpty then ["ixvm", "verifier", "aggregation"] else progs
    let mut failed := false
    for prog in progs do
      let some p := programOf prog | IO.eprintln s!"unknown program {prog}"; return 2
      let some pinned := pins.lookup prog
        | IO.eprintln s!"{pinFile} pins no {prog} key"; return 1
      let t0 ← IO.monoMsNow
      let key ← force fun _ => formalKey p
      let derived := keyDigest (encodeKey key)
      IO.eprintln s!"[key-parity] {prog}: {(← IO.monoMsNow) - t0} ms"
      if derived == pinned then
        IO.println s!"{prog}: the Lean key is the pinned key {pinned}"
      else
        IO.eprintln s!"{prog}: the Lean key {derived} is not the pinned key {pinned}"
        failed := true
    return if failed then 1 else 0
  | "export-lean" :: dir :: progs => do
    let progs := if progs.isEmpty then ["ixvm", "verifier", "aggregation"] else progs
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
      | .ixvm => Ix.Cert.MultiStark.ConsumerKeyCheck.ixvmClaimLength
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
      let decoded := (decodeKey bytes).isSome
      IO.println s!"{file}: {bytes.size} bytes, blake3 {keyDigest bytes}, decodes {decoded}"
    return 0
  | "bounds" :: progs => do
    let progs := if progs.isEmpty then ["ixvm", "verifier", "aggregation"] else progs
    let mut failed := false
    for prog in progs do
      let some p := programOf prog | IO.eprintln s!"unknown program {prog}"; return 2
      let key ← force fun _ => formalKey p
      let bytes := encodeKey key
      let bounds := Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk bytes
      -- The claim the in-circuit aggregator accepts from a child of this key
      -- (`Aggregation.lean`, `aggr_child_check_env_digest`).
      let claimLen? : Option Nat := match p with
        | .ixvm => some 10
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
  | "outer" :: pinFile :: rest => do
    let pinText ← IO.FS.readFile pinFile
    let s := Ix.Cert.ProgramBridge.recursionSpec
    let mut failed := false
    for p in Ix.Cert.ProgramBridge.OuterProfile.all do
      let t0 ← IO.monoMsNow
      let (built, ex, key) ← force fun _ => s.buildOuter p.fri
      IO.eprintln s!"[key-parity] outer {p.name}: {(← IO.monoMsNow) - t0} ms"
      let bytes := encodeKey key
      let vk := hex ⟨(encDigest (Ix.Cert.ProgramBridge.outerShrinkerVkDigest key
        s.entryIndex)).toArray⟩
      IO.println s!"outer {p.name}: key {bytes.size} bytes, blake3 {keyDigest bytes}, \
        shrinker_vk_digest {vk}"
      let bc := Ix.Cert.ProgramBridge.certBytecodeOf built.2 ex
      let t1 ← IO.monoMsNow
      let linkOk := Ix.Cert.ProgramBridge.outerLinkChecksB p.fri bc
        (Ix.Cert.MultiStark.FormalKey.callableIndexOf bc) built.2.plan key
      IO.println s!"outer {p.name}: outerLinkChecksB {linkOk} ({(← IO.monoMsNow) - t1} ms)"
      unless linkOk do failed := true
      match key.toSystem, Ix.Cert.MultiStark.OuterCompact.outerProfile false p.name,
          Ix.Cert.MultiStark.OuterCompact.outerPreset p.name with
      | some sys, some P, some pre =>
        let t2 ← IO.monoMsNow
        let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
          (Ix.Cert.ProgramBridge.outerTables p.fri bc)
        let kc := P.keyChecksOneShardImported pre bytes T false true
        IO.println s!"outer {p.name}: keyChecksOneShardImported on the Lean fixed traces {kc} \
          ({(← IO.monoMsNow) - t2} ms)"
        unless kc do failed := true
      | _, _, _ =>
        IO.println s!"outer {p.name}: no system or profile"
        failed := true
      let pinLine := s!"shrinker stark-128 {p.name} 1 compiled-trace-v1 {vk}"
      if (pinText.splitOn "\n").any (·.trimAscii.toString == pinLine) then
        IO.println s!"outer {p.name}: shrinker_vk_digest = pin"
      else
        IO.println s!"outer {p.name}: shrinker_vk_digest differs from the pin"
        failed := true
      match rest with
      | [dir] =>
        let ok ← compare #[] key (← IO.FS.readBinFile s!"{dir}/stark-128-{p.name}.key.bin")
        unless ok do failed := true
        let fixed ← IO.FS.readBinFile s!"{dir}/stark-128-{p.name}.fixed.bin"
        match Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed, key.toSystem with
        | some T, some sys =>
          let leanT := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
            (Ix.Cert.ProgramBridge.outerTables p.fri bc)
          if T == leanT then IO.println s!"outer {p.name}: fixed traces EQUAL"
          else
            IO.println s!"outer {p.name}: fixed traces DIFFER"
            failed := true
        | _, _ =>
          IO.println s!"outer {p.name}: the fixed bytes or the key's system do not decode"
          failed := true
      | _ => pure ()
    return if failed then 1 else 0
  | "outer-zk" :: pinFile :: rest => do
    let pinText ← IO.FS.readFile pinFile
    let s := Ix.Cert.ProgramBridge.recursionSpec
    let mut failed := false
    for p in Ix.Cert.ProgramBridge.OuterProfile.all do
      let t0 ← IO.monoMsNow
      let (built, ex, key) ← force fun _ => s.buildOuterZk p.fri
      IO.eprintln s!"[key-parity] outer-zk {p.name}: {(← IO.monoMsNow) - t0} ms"
      let bytes := encodeZkKey key
      let vk := hex ⟨(encDigest (Ix.Cert.ProgramBridge.outerZkShrinkerVkDigest key
        s.entryIndex)).toArray⟩
      IO.println s!"outer-zk {p.name}: key {bytes.size} bytes, blake3 {keyDigest bytes}, \
        shrinker_vk_digest {vk}"
      let pinLine := s!"shrinker stark-128-zk {p.name} 1 compiled-trace-v1 {vk}"
      if (pinText.splitOn "\n").any (·.trimAscii.toString == pinLine) then
        IO.println s!"outer-zk {p.name}: shrinker_vk_digest = pin"
      else
        IO.println s!"outer-zk {p.name}: shrinker_vk_digest differs from the pin"
        failed := true
      let bc := Ix.Cert.ProgramBridge.certBytecodeOf built.2 ex
      match key.toSystem, Ix.Cert.MultiStark.OuterCompact.outerProfile true p.name,
          Ix.Cert.MultiStark.OuterCompact.outerHidingPreset p.name with
      | some sys, some P, some pre =>
        let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
          ((Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val bc).fixedTables
            (2 ^ Ix.Cert.ProgramBridge.outerMinLogHeightZk p.fri))
        let kc := P.zkKeyChecksSingleImported pre bytes T false true
        IO.println s!"outer-zk {p.name}: zkKeyChecksSingleImported on the Lean fixed traces {kc}"
        unless kc do failed := true
        let small := decide (key.randomizerWidth < 65536) && decide (key.minLogDegree < 65536)
        IO.println s!"outer-zk {p.name}: randomizer width {key.randomizerWidth}, least log \
          degree {key.minLogDegree}, both below 2^16 {small}"
        unless small do failed := true
        let (_, _, keyT) ← force fun _ => s.buildOuter p.fri
        match keyT.toSystem with
        | some sT =>
          let agree := Ix.Cert.ProgramBridge.zkSysAgreeB sT sys
          let zkLink := Ix.Cert.ProgramBridge.outerZkLinkChecksB p.fri keyT key
          IO.println s!"outer-zk {p.name}: zkSysAgreeB {agree}, outerZkLinkChecksB {zkLink} \
            (maxLogDegree zk {sys.maxLogDegree} transparent {sT.maxLogDegree}; least log height \
            zk {Ix.Cert.ProgramBridge.outerMinLogHeightZk p.fri} transparent \
            {Ix.Cert.ProgramBridge.outerMinLogHeight p.fri})"
          unless zkLink do failed := true
        | none =>
          IO.println s!"outer-zk {p.name}: the transparent key has no system"
          failed := true
        match rest with
        | [dir] =>
          let fixed ← IO.FS.readBinFile s!"{dir}/stark-128-zk-{p.name}.fixed.bin"
          match Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed with
          | some RT =>
            if RT == T then IO.println s!"outer-zk {p.name}: fixed traces EQUAL"
            else
              IO.println s!"outer-zk {p.name}: fixed traces DIFFER"
              failed := true
          | none =>
            IO.println s!"outer-zk {p.name}: the fixed bytes do not decode"
            failed := true
        | _ => pure ()
      | _, _, _ =>
        IO.println s!"outer-zk {p.name}: no system or profile"
        failed := true
      match rest with
      | [dir] =>
        let rust ← IO.FS.readBinFile s!"{dir}/stark-128-zk-{p.name}.key.bin"
        if bytes == rust then IO.println s!"outer-zk {p.name}: BYTE-EQUAL"
        else
          IO.println s!"outer-zk {p.name}: KEYS DIFFER (lean {bytes.size}, rust {rust.size} bytes)"
          failed := true
          match decodeZkKey rust with
          | some rk =>
            for line in keyDiff #[] key.key rk.key do IO.println line
            IO.println s!"rust randomizer {rk.randomizerWidth} minLog {rk.minLogDegree}, \
              lean {key.randomizerWidth} {key.minLogDegree}"
          | none => IO.println "the Rust hiding key does not decode"
      | _ => pure ()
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
    let inputs ← timed "decode+lower" (force fun _ => ixaKeyInputs bytes)
    let key ← timed "key" (force fun _ => inputs.key)
    IO.eprintln s!"[key-parity] total: {(← IO.monoMsNow) - t0} ms"
    let ok ← compare (inputs.inputs.map (·.name)).toArray key (← IO.FS.readBinFile rustKey)
    return if ok then 0 else 1
  | _ => do
    IO.eprintln "usage: key-parity source <ixvm|verifier|aggregation> [<rust.key>] | \
      key-parity ixa <package.ixa> <rust.key> | key-parity bounds [<program>…]"
    return 2

end Tests.Ix.KeyParity

def main (args : List String) : IO UInt32 := Tests.Ix.KeyParity.run args
