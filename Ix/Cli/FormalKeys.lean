module
public import FormalAiurKeys
public import Ix.FormalProver
public import Ix.Aggr.Protocol

/-! The pinned identities and verifying keys of the certified formal Aiur
programs (`tools/formal-aiur.keys`, embedded as `Ix.FormalAiurKeys.text`).

Each pin names a program (`ixvm`, `verifier` or `aggregation`), its identity
(the content digest of its compiled artifact) and the BLAKE3 digest of its
verifying key under the default STARK parameters, which the file states; the
IxVM and aggregation pins also name the entry function index their claims
carry. Acceptance compares the keys and entry indices it derives from the
programs it loaded with the pins (`check`, `checkEntry`, `pinnedAllowed`), so
a proof is accepted only against the pinned circuits and the pinned entry
functions, whichever artifact was selected.

`shrinker` lines pin the Endpoint 1 STARK shrinker's `IXSTARK6\0` v3 verifying
keys, one per admitted `(mode, profile)`; the Rust shrinker reads and checks
them (`StarkShrinker.pinText`), and this module only checks their shape.
`formal-keys` derives the file from the checkout's programs, and
`Scripts/CheckFormalKeys.lean` fails when it differs from the committed one. -/

public section
namespace Ix.Cli.FormalKeys

/-- One pinned program, its digests as lowercase hex, and the entry function
index its claims carry (pinned for the IxVM and aggregation programs). -/
structure Pin where
  program : String
  identity : String
  key : String
  entry : Option Nat := none
  deriving BEq, Inhabited

/-- The `parameters` line: the STARK parameters the keys were derived under. -/
def parametersLine (params : FormalProver.ProtocolParameters := {}) : String :=
  s!"parameters log_blowup {params.logBlowup} num_queries {params.numQueries}"

/-- The pins of a pin file. Comments start with `#`; the `parameters` line
must state the default STARK parameters, under which systems are prepared.
`shrinker` lines (`shrinker <mode> <profile> <hops> <lowering> <key>`) and an
optional `binding` line (`binding <64-hex-digest>`) are checked for shape only
and not returned; use `parseBinding` to read the pinned default-table binding
proof digest. -/
def parse (text : String) : Except String (Array Pin) := do
  let mut pins : Array Pin := #[]
  let mut parameters := false
  let mut seenBinding := false
  for raw in text.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then continue
    if line.startsWith "parameters " then
      unless line == parametersLine do
        throw s!"the pins were derived under `{line}`, not `{parametersLine}`"
      parameters := true
      continue
    if line.startsWith "shrinker " then
      let words := line.splitOn " "
      unless words.length == 6 && (words.getD 5 "").length == 64 do
        throw s!"malformed shrinker pin line `{line}`"
      continue
    if line.startsWith "binding " then
      if seenBinding then
        throw "binding proof is pinned twice"
      match line.splitOn " " with
      | ["binding", digest] =>
        unless digest.length == 64 && (Address.fromString digest).isSome do
          throw s!"malformed binding pin line `{line}`"
        seenBinding := true
        continue
      | _ => throw s!"malformed binding pin line `{line}`"
    let (program, identity, key, entry) ← match line.splitOn " " with
      | [program, identity, key] => pure (program, identity, key, (none : Option Nat))
      | [program, identity, key, entry] =>
        match entry.toNat? with
        | some n => pure (program, identity, key, some n)
        | none => throw s!"malformed entry index for {program}"
      | _ => throw s!"malformed pin line `{line}`"
    unless identity.length == 64 && key.length == 64 do
      throw s!"malformed pin for {program}"
    if pins.any (·.program == program) then throw s!"{program} is pinned twice"
    pins := pins.push { program, identity, key, entry }
  unless parameters do throw "the pins do not state their STARK parameters"
  return pins

/-- Extract the optional pinned default-table binding proof digest from a pin
file (`binding <64-hex-digest>`), after validating the whole file via `parse`. -/
def parseBinding (text : String) : Except String (Option Address) := do
  let _ ← parse text
  let mut found : Option Address := none
  for raw in text.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.startsWith "binding " then
      match line.splitOn " " with
      | ["binding", digest] =>
        let some addr := Address.fromString digest
          | throw s!"malformed binding pin line `{line}`"
        found := some addr
      | _ => throw s!"malformed binding pin line `{line}`"
  return found

/-- The optional pinned default-table binding proof digest from
`tools/formal-aiur.keys`, if that file carries a `binding <digest>` line. -/
def pinnedBinding? : IO (Option Address) :=
  IO.ofExcept ((parseBinding Ix.FormalAiurKeys.text).mapError
    fun e => s!"tools/formal-aiur.keys: {e}")

/-- The committed pin of `program`. -/
def pinned (program : String) : IO Pin := do
  let pins ← IO.ofExcept ((parse Ix.FormalAiurKeys.text).mapError
    fun e => s!"tools/formal-aiur.keys: {e}")
  let some pin := pins.find? (·.program == program)
    | throw (IO.userError s!"tools/formal-aiur.keys pins no {program} program")
  return pin

/-- The BLAKE3 digest of verifying-key bytes, as the pins state it. -/
def keyDigest (key : ByteArray) : String :=
  hexOfBytes (Address.blake3 key).hash

/-- Require that `key`, derived from the loaded `program`, is the pinned
verifying key. -/
def check (program : String) (key : ByteArray) : IO Unit := do
  let pin ← pinned program
  let derived := keyDigest key
  unless derived == pin.key do
    throw (IO.userError s!"the {program} verifying key is not the pinned one: \
      tools/formal-aiur.keys pins {pin.key}, the loaded program derives {derived}. \
      Proofs are accepted only against the pinned circuits.")

/-- `check` for the key of `system`. -/
def checkSystem (program : String) (system : FormalProver.System) : IO Unit := do
  check program (← system.key)

/-- Require that `index`, the entry function index derived from the loaded
`program`, is the pinned one. A claim names its entry by this index into the
artifact's function table, which the verifying key does not fix. -/
def checkEntry (program : String) (index : Nat) : IO Unit := do
  let pin ← pinned program
  let some entry := pin.entry
    | throw (IO.userError s!"tools/formal-aiur.keys pins no entry index for {program}")
  unless index == entry do
    throw (IO.userError s!"the {program} entry function index is not the pinned one: \
      tools/formal-aiur.keys pins {entry}, the loaded program derives {index}. \
      Proofs are accepted only for the pinned entry function.")

/-- The identity blob aggregate proofs commit to, built from the pinned
IxVM and aggregation key digests and entry indices. The derived keys and
entry indices must be the pinned ones, and the blob they give must equal it. -/
def pinnedAllowed (ixvmKey : ByteArray) (ixvmIndex : Nat) (aggrKey : ByteArray)
    (aggrIndex : Nat) : IO ByteArray := do
  check "ixvm" ixvmKey
  check "aggregation" aggrKey
  checkEntry "ixvm" ixvmIndex
  checkEntry "aggregation" aggrIndex
  let digest (program : String) : IO ByteArray := do
    let some address := Address.fromString (← pinned program).key
      | throw (IO.userError s!"malformed {program} key pin")
    return address.hash
  let allowed := Aggr.allowedOfDigests (← digest "ixvm") ixvmIndex (← digest "aggregation") aggrIndex
  unless allowed == Aggr.allowedBlob ixvmKey ixvmIndex aggrKey aggrIndex do
    throw (IO.userError "the aggregate identity blob differs from the pinned keys'")
  return allowed

/-- The identity blob aggregate proofs commit to, built from the pinned IxVM
verifying-key digest and entry index in `tools/formal-aiur.keys` and the loaded
aggregation key and entry index (which are checked against their pins). Produces
the exact same digest-bound identity blob as `pinnedAllowed` without loading or
compiling the full IxVM STARK system. -/
def pinnedAllowedForAggr (aggrKey : ByteArray) (aggrIndex : Nat) : IO ByteArray := do
  check "aggregation" aggrKey
  checkEntry "aggregation" aggrIndex
  let ixvmPin ← pinned "ixvm"
  let some ixvmIndex := ixvmPin.entry
    | throw (IO.userError "tools/formal-aiur.keys pins no entry index for ixvm")
  let some ixvmDigest := Address.fromString ixvmPin.key
    | throw (IO.userError "malformed ixvm key pin")
  let some aggrDigest := Address.fromString (← pinned "aggregation").key
    | throw (IO.userError "malformed aggregation key pin")
  let aggrActual := (Address.blake3 aggrKey).hash
  unless aggrDigest.hash == aggrActual do
    throw (IO.userError "the aggregation key digest differs from the pinned key's")
  return Aggr.allowedOfDigests ixvmDigest.hash ixvmIndex aggrActual aggrIndex

/-- The identity blob aggregate proofs commit to when using a fixed-`kind = 0`
IxVM verifying-key aggregation artifact (`MultiStark.FixedIxvmKey`). Checks
`ixvmKey` and `ixvmIndex` against `tools/formal-aiur.keys` and requires the
loaded aggregation program's baked-in `FixedIxvmKey` digest (`bakedIxvmDigest`)
to equal the pinned IxVM verifying-key digest (fail-closed). -/
def pinnedAllowedFixedIxvm (ixvmKey : ByteArray) (ixvmIndex : Nat)
    (aggrKey : ByteArray) (aggrIndex : Nat) (bakedIxvmDigest : Option ByteArray) :
    IO ByteArray := do
  check "ixvm" ixvmKey
  checkEntry "ixvm" ixvmIndex
  let some baked := bakedIxvmDigest
    | throw (IO.userError "fixed-IxVM-VK mode requested, but the loaded aggregation artifact does not carry FixedIxvmKey")
  let ixvmActual := (Address.blake3 ixvmKey).hash
  unless baked == ixvmActual do
    throw (IO.userError s!"fixed-IxVM-VK aggregation artifact pins IxVM VK digest {hexOfBytes baked}, \
      but the pinned IxVM verifying key derives {hexOfBytes ixvmActual}")
  let some ixvmPinned := Address.fromString (← pinned "ixvm").key
    | throw (IO.userError "malformed ixvm key pin")
  unless ixvmPinned.hash == ixvmActual do
    throw (IO.userError "the IxVM key digest differs from the pinned key's")
  let allowed := Aggr.allowedOfDigests ixvmPinned.hash ixvmIndex (Address.blake3 aggrKey).hash aggrIndex
  unless allowed == Aggr.allowedBlob ixvmKey ixvmIndex aggrKey aggrIndex do
    throw (IO.userError "the fixed-IxVM-VK aggregate identity blob differs from the derived keys'")
  return allowed

/-- Verification-only counterpart of `pinnedAllowedFixedIxvm`: reads the pinned
IxVM key digest and entry index from `tools/formal-aiur.keys` without loading
the full IxVM STARK system, and requires `bakedIxvmDigest` to equal the pinned
IxVM key digest (fail-closed). -/
def pinnedAllowedForFixedIxvmAggr (aggrKey : ByteArray) (aggrIndex : Nat)
    (bakedIxvmDigest : Option ByteArray) : IO ByteArray := do
  let ixvmPin ← pinned "ixvm"
  let some ixvmIndex := ixvmPin.entry
    | throw (IO.userError "tools/formal-aiur.keys pins no entry index for ixvm")
  let some ixvmDigest := Address.fromString ixvmPin.key
    | throw (IO.userError "malformed ixvm key pin")
  let some baked := bakedIxvmDigest
    | throw (IO.userError "fixed-IxVM-VK mode requested, but the loaded aggregation artifact does not carry FixedIxvmKey")
  unless baked == ixvmDigest.hash do
    throw (IO.userError s!"fixed-IxVM-VK aggregation artifact pins IxVM VK digest {hexOfBytes baked}, \
      but tools/formal-aiur.keys pins {ixvmPin.key}")
  return Aggr.allowedOfDigests ixvmDigest.hash ixvmIndex (Address.blake3 aggrKey).hash aggrIndex

/-- A pin file stating `pins`, the shrinker pin lines `shrinker` (each
ending in a newline), and an optional `binding <digest>` line when `binding`
is `some digest`. When `binding` is `none`, the rendered bytes are identical to
a pin file without a default-table binding pin. -/
def render (pins : Array Pin) (shrinker : String := "") (binding : Option String := none) :
    String :=
  let header := [
    "# Pinned identities and verifying keys of the certified formal Aiur programs.",
    "#",
    "# Each line: program, program identity (the content digest of its compiled",
    "# artifact), BLAKE3 digest of its verifying key under the parameters below,",
    "# and, for the IxVM and aggregation programs, the entry function index.",
    "# `ix verify` and the aggregate acceptance check require the keys and entry",
    "# indices they derive to equal these, and aggregate proofs commit to the",
    "# IxVM and aggregation keys and entry indices.",
    "#",
    "# Each `shrinker` line: mode, outer FRI profile, hop count, lowering and the",
    "# IXSTARK6 v3 shrinker_vk_digest the Endpoint 1 STARK shrinker derives from",
    "# the verifier program in that configuration. `ix compress --stark[-zk]`",
    "# (with `--aiur-shrinker`) and `ix verify` require the derived key to equal it",
    "# unless --dev-keys is given; a configuration without a line is refused.",
    "#",
    "# A change means the compiled circuits changed: review it, then regenerate",
    "# with `lake run check-formal-keys --update` in a commit of its own.",
    parametersLine]
  let line (p : Pin) : String :=
    match p.entry with
    | some entry => s!"{p.program} {p.identity} {p.key} {entry}"
    | none => s!"{p.program} {p.identity} {p.key}"
  let bindingLine := match binding with
    | some digest => s!"binding {digest}\n"
    | none => ""
  "\n".intercalate (header ++ (pins.map line).toList) ++ "\n" ++ shrinker ++ bindingLine

end Ix.Cli.FormalKeys
