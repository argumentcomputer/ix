module
public import FormalAiurKeys
public import Ix.FormalProver
public import Ix.Aggr.Protocol

/-! The pinned identities and verifying keys of the certified formal Aiur
programs (`tools/formal-aiur.keys`, embedded as `Ix.FormalAiurKeys.text`).

Each pin names a program (`ixvm`, `ixvm-c`, `verifier`, or `aggregation`), its identity
(the content digest of its compiled artifact), and the BLAKE3 digest of its verifying key
under the default STARK parameters, which the file states; the IxVM (`ixvm` / `ixvm-c`) and
aggregation pins also name the entry function index their claims carry. An optional `binding`
line pins the default role-table binding proof digest. Acceptance compares the keys and entry
indices it derives from the programs it loaded with the pins (`check`, `checkEntry`,
`checkCompiledIxvm`, `pinnedAllowed`), so a proof is accepted only against the pinned circuits
and the pinned entry functions, whichever artifact was selected.

`shrinker` lines pin the Endpoint 1 STARK shrinker's `IXSTARK6\0` v3 verifying keys,
one per admitted `(mode, profile, hops, lowering)` (covering `1..=8` hops and wide or
`lean-tiling2-v1` lowerings); the Rust shrinker reads and checks them
(`StarkShrinker.pinText`), and this module checks their shape. `formal-keys` derives the file
from the checkout's programs, and `Scripts/CheckFormalKeys.lean` fails when it differs from
the committed one. -/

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
    let isLowerHexChar (c : Char) : Bool :=
      ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')
    let isLowerHex64 (s : String) : Bool :=
      s.length == 64 && s.all isLowerHexChar
    let (program, identity, key, entry) ← match line.splitOn " " with
      | [program, identity, key] =>
        if program == "ixvm-c" then
          throw s!"malformed pin for {program}: missing entry index"
        pure (program, identity, key, (none : Option Nat))
      | [program, identity, key, entry] =>
        match entry.toNat? with
        | some n => pure (program, identity, key, some n)
        | none => throw s!"malformed entry index for {program}"
      | _ => throw s!"malformed pin line `{line}`"
    unless isLowerHex64 identity && isLowerHex64 key do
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

/-- The dedicated program name used for optional certified compiled-IxVM pins
(`ixvm-c <package_blake3> <vk_blake3> <entry_index>`) in `tools/formal-aiur.keys`. -/
def compiledIxvmProgram : String := "ixvm-c"

/-- Look up an optional pin for `program` in parsed pin-file text `text`. -/
def pinnedFrom? (text : String) (program : String) : Except String (Option Pin) := do
  let pins ← parse text
  return pins.find? (·.program == program)

/-- The optional committed pin of `program` in `tools/formal-aiur.keys` (`none` when absent). -/
def pinned? (program : String) : IO (Option Pin) := do
  IO.ofExcept ((pinnedFrom? Ix.FormalAiurKeys.text program).mapError
    fun e => s!"tools/formal-aiur.keys: {e}")

/-- The BLAKE3 digest of verifying-key bytes, as the pins state it. -/
def keyDigest (key : ByteArray) : String :=
  hexOfBytes (Address.blake3 key).hash

/-- Validate a 64-character lowercase hex digest string. -/
def normalizeHex64 (label hex : String) : IO String := do
  let norm := hex.trimAscii.toString.toLower
  unless norm.length == 64 && norm.all Char.isHexDigit do
    throw (IO.userError s!"invalid {label} '{hex}': expected 64 hex characters")
  return norm

/-- Require that `(artifactDigest, key, index)` matches an `ixvm-c` `Pin` record (fail-closed on
missing entry index or any package-digest / VK-digest / entry-index mismatch). -/
def checkCompiledIxvmPin (pin : Pin) (artifactDigest : Address) (key : ByteArray) (index : Nat) :
    IO Unit := do
  unless pin.program == compiledIxvmProgram do
    throw (IO.userError s!"expected {compiledIxvmProgram} pin, got {pin.program}")
  let actualIdentity := toString artifactDigest
  unless actualIdentity == pin.identity do
    throw (IO.userError s!"the {compiledIxvmProgram} artifact digest is not the pinned one: \
      tools/formal-aiur.keys pins {pin.identity}, loaded artifact hashes to {actualIdentity}")
  let derived := keyDigest key
  unless derived == pin.key do
    throw (IO.userError s!"the {compiledIxvmProgram} verifying key is not the pinned one: \
      tools/formal-aiur.keys pins {pin.key}, loaded artifact derives {derived}")
  let some entry := pin.entry
    | throw (IO.userError s!"tools/formal-aiur.keys pins no entry index for {compiledIxvmProgram}")
  unless index == entry do
    throw (IO.userError s!"the {compiledIxvmProgram} entry function index is not the pinned one: \
      tools/formal-aiur.keys pins {entry}, loaded artifact derives {index}")

/-- Check a loaded compiled IxVM artifact's `(artifactDigest, key, index)` against:
1. the committed `ixvm-c` pin in `tools/formal-aiur.keys`, when present;
2. any explicit CLI/env `explicitPkgDigest?` (`--ixvm-compiled-digest` / `IX_IXVM_COMPILED_DIGEST`);
3. any explicit CLI/env `explicitVkDigest?` (`--ixvm-compiled-vk-digest` / `IX_IXVM_COMPILED_VK_DIGEST`);
4. any unsigned `.ixa.pin.json` `pinVkDigest?` (`vk_blake3`) for consistency ONLY (never treated as
   an authoritative trust anchor);
5. any explicit `expectedEntry?` (`--ixvm-compiled-entry` or `.ixa.pin.json` `entry_index`).

Fails closed unless at least one authoritative trust anchor (1, 2, or 3) is active OR
`allowDevKeys = true` (`--dev-keys`). Returns `true` iff an authoritative trust anchor pinned the
artifact or verifying key. -/
def checkCompiledIxvm (artifactDigest : Address) (key : ByteArray) (index : Nat)
    (explicitPkgDigest? : Option String := none)
    (explicitVkDigest? : Option String := none)
    (pinVkDigest? : Option String := none)
    (expectedEntry? : Option Nat := none)
    (allowDevKeys : Bool := false)
    (pinEntry? : Option Nat := none) : IO Bool := do
  let mut authoritativePin := false
  if let some pin ← pinned? compiledIxvmProgram then
    checkCompiledIxvmPin pin artifactDigest key index
    authoritativePin := true
  if let some rawPkg := explicitPkgDigest? then
    let wantPkg ← normalizeHex64 "--ixvm-compiled-digest" rawPkg
    let actualPkg := toString artifactDigest
    unless actualPkg == wantPkg do
      throw (IO.userError s!"compiled IxVM artifact digest {actualPkg} does not match pinned {wantPkg}")
    authoritativePin := true
  if let some rawVk := explicitVkDigest? then
    let wantVk ← normalizeHex64 "--ixvm-compiled-vk-digest" rawVk
    let derived := keyDigest key
    unless derived == wantVk do
      throw (IO.userError s!"compiled IxVM verifying key digest {derived} does not match pinned {wantVk}")
    if expectedEntry?.isSome then
      authoritativePin := true
  if let some rawPinVk := pinVkDigest? then
    let wantPinVk ← normalizeHex64 "pin vk_blake3" rawPinVk
    let derived := keyDigest key
    unless derived == wantPinVk do
      throw (IO.userError s!"compiled IxVM verifying key digest {derived} does not match pin vk_blake3 {wantPinVk}")
  if let some wantEntry := expectedEntry? then
    unless index == wantEntry do
      throw (IO.userError s!"compiled IxVM entry function index {index} does not match pinned {wantEntry}")
  if let some wantPinEntry := pinEntry? then
    unless index == wantPinEntry do
      throw (IO.userError s!"compiled IxVM entry function index {index} does not match pin entry_index {wantPinEntry}")
  unless authoritativePin || allowDevKeys do
    if explicitVkDigest?.isSome && expectedEntry?.isNone then
      throw (IO.userError "compiled IxVM verification refused: --ixvm-compiled-vk-digest was \
        supplied without a committed `ixvm-c` pin, --ixvm-compiled-digest, or explicit \
        --ixvm-compiled-entry (the verifying key does not bind the function-table entry index; \
        pass --ixvm-compiled-entry <N> or --ixvm-compiled-digest <64-hex>, or --dev-keys for \
        unpinned development verification)")
    throw (IO.userError "compiled IxVM verification refused: tools/formal-aiur.keys has no \
      committed `ixvm-c` pin and no explicit --ixvm-compiled-digest or --ixvm-compiled-vk-digest \
      was supplied (unsigned .ixa.pin.json metadata alone is not a trust anchor; pass an explicit \
      digest pin or --dev-keys for unpinned development verification)")
  return authoritativePin

/-- Check a raw compiled IxVM verifying key on the pure-Lean zero-FFI path (`--ixvm-vk`):
fails closed unless an authoritative pin is active — either a committed `ixvm-c` pin in
`tools/formal-aiur.keys` OR BOTH an explicit CLI/env `explicitVkDigest?` AND an explicit CLI
`expectedEntry?` (`--ixvm-compiled-entry`, NEVER derived from unsigned `.ixa.pin.json`) —
or `allowDevKeys = true` (`--dev-keys`), or `allowUnpinnedEntry = true` (when `explicitVkDigest?`
is verified and `--allow-uncertified-ixvm` opted into an unpinned entry index, in which case
`authoritativePin` is STILL `false`). Requires exact agreement with every supplied VK digest
(including unsigned `pinVkDigest?` from `.ixa.pin.json`, which NEVER counts as an authoritative
trust anchor) and entry-index pin. Returns `true` iff an authoritative trust anchor pinned BOTH
the verifying key AND the entry function index. -/
def checkCompiledIxvmVk (vkBytes : ByteArray) (entryIndex : Nat)
    (explicitVkDigest? : Option String := none)
    (pinVkDigest? : Option String := none)
    (expectedEntry? : Option Nat := none)
    (allowDevKeys : Bool := false)
    (allowUnpinnedEntry : Bool := false) : IO Bool := do
  let derived := keyDigest vkBytes
  let mut hasCommittedPin := false
  let mut hasExplicitVk := false
  if let some pin ← pinned? compiledIxvmProgram then
    unless derived == pin.key do
      throw (IO.userError s!"the {compiledIxvmProgram} verifying key is not the pinned one: \
        tools/formal-aiur.keys pins {pin.key}, supplied key hashes to {derived}")
    let some entry := pin.entry
      | throw (IO.userError s!"tools/formal-aiur.keys pins no entry index for {compiledIxvmProgram}")
    unless entryIndex == entry do
      throw (IO.userError s!"the {compiledIxvmProgram} entry function index is not the pinned one: \
        tools/formal-aiur.keys pins {entry}, got {entryIndex}")
    hasCommittedPin := true
  if let some rawVk := explicitVkDigest? then
    let wantVk ← normalizeHex64 "--ixvm-compiled-vk-digest" rawVk
    unless derived == wantVk do
      throw (IO.userError s!"compiled IxVM verifying key digest {derived} does not match pinned {wantVk}")
    hasExplicitVk := true
  if let some rawPinVk := pinVkDigest? then
    let wantPinVk ← normalizeHex64 "pin vk_blake3" rawPinVk
    unless derived == wantPinVk do
      throw (IO.userError s!"compiled IxVM verifying key digest {derived} does not match pin vk_blake3 {wantPinVk}")
  if let some wantEntry := expectedEntry? then
    unless entryIndex == wantEntry do
      throw (IO.userError s!"compiled IxVM entry function index {entryIndex} does not match pinned {wantEntry}")
  unless hasCommittedPin || hasExplicitVk || allowDevKeys do
    throw (IO.userError "pure-Lean compiled IxVM verification (--ixvm-vk) refused: \
      tools/formal-aiur.keys has no committed `ixvm-c` pin and no explicit --ixvm-compiled-vk-digest \
      was supplied (unsigned vk_blake3 inside .ixa.pin.json alone is not a trust anchor; pass \
      --ixvm-compiled-vk-digest <64-hex> --ixvm-compiled-entry <N> or --dev-keys)")
  let authoritativePin := hasCommittedPin || (hasExplicitVk && expectedEntry?.isSome)
  unless authoritativePin || allowDevKeys || allowUnpinnedEntry do
    throw (IO.userError "pure-Lean compiled IxVM verification (--ixvm-vk) refused: \
      tools/formal-aiur.keys has no committed `ixvm-c` pin and no explicit --ixvm-compiled-entry \
      was supplied alongside --ixvm-compiled-vk-digest (unsigned entry_index inside .ixa.pin.json \
      alone is not a trust anchor; pass --ixvm-compiled-entry <N>, or --allow-uncertified-ixvm / \
      --dev-keys for uncertified verification)")
  return authoritativePin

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

/-- The identity blob compiled-IxVM aggregate proofs commit to, built from a
pin-checked compiled IxVM verifying key and entry index (`checkCompiledIxvm`)
and the pinned `aggregation` verifying key and entry index in
`tools/formal-aiur.keys` (`check "aggregation"`, `checkEntry "aggregation"`).
Fails closed unless an authoritative trust anchor (`ixvm-c` in
`tools/formal-aiur.keys`, `explicitPkgDigest?`, or `explicitVkDigest?`) is
active or `allowDevKeys = true`, and every supplied pin agrees. -/
def pinnedAllowedCompiledIxvm (artifactDigest : Address) (ixvmKey : ByteArray)
    (ixvmIndex : Nat) (aggrKey : ByteArray) (aggrIndex : Nat)
    (explicitVkDigest? : Option String := none)
    (explicitEntry? : Option Nat := none)
    (explicitPkgDigest? : Option String := none)
    (pinVkDigest? : Option String := none)
    (allowDevKeys : Bool := false) : IO ByteArray := do
  let _ ← checkCompiledIxvm artifactDigest ixvmKey ixvmIndex
    explicitPkgDigest? explicitVkDigest? pinVkDigest? explicitEntry? allowDevKeys
  check "aggregation" aggrKey
  checkEntry "aggregation" aggrIndex
  let some aggrDigest := Address.fromString (← pinned "aggregation").key
    | throw (IO.userError "malformed aggregation key pin")
  let aggrActual := (Address.blake3 aggrKey).hash
  unless aggrDigest.hash == aggrActual do
    throw (IO.userError "the aggregation key digest differs from the pinned key's")
  let ixvmActual := (Address.blake3 ixvmKey).hash
  let allowed := Aggr.allowedOfDigests ixvmActual ixvmIndex aggrDigest.hash aggrIndex
  unless allowed == Aggr.allowedBlob ixvmKey ixvmIndex aggrKey aggrIndex do
    throw (IO.userError "the compiled-IxVM aggregate identity blob differs from the derived keys'")
  return allowed

/-- Pure-Lean / verification-only compiled-IxVM aggregate identity blob: checks
raw compiled IxVM verifying-key bytes `(ixvmKey, ixvmIndex)` via
`checkCompiledIxvmVk` (requiring a committed `ixvm-c` pin or explicit
`--ixvm-compiled-vk-digest`, or `allowDevKeys = true`) and checks
`(aggrKey, aggrIndex)` against the pinned `aggregation` entry in
`tools/formal-aiur.keys`. Used on the zero-FFI `--aggr-vk` + `--ixvm-vk` +
`--ixvm-compiled-pin` verification path. -/
def pinnedAllowedForCompiledIxvmAggr (ixvmKey : ByteArray) (ixvmIndex : Nat)
    (aggrKey : ByteArray) (aggrIndex : Nat)
    (explicitVkDigest? : Option String := none)
    (explicitEntry? : Option Nat := none)
    (pinVkDigest? : Option String := none)
    (allowDevKeys : Bool := false)
    (allowUnpinnedEntry : Bool := false) : IO ByteArray := do
  let _ ← checkCompiledIxvmVk ixvmKey ixvmIndex
    explicitVkDigest? pinVkDigest? explicitEntry? allowDevKeys allowUnpinnedEntry
  check "aggregation" aggrKey
  checkEntry "aggregation" aggrIndex
  let some aggrDigest := Address.fromString (← pinned "aggregation").key
    | throw (IO.userError "malformed aggregation key pin")
  let aggrActual := (Address.blake3 aggrKey).hash
  unless aggrDigest.hash == aggrActual do
    throw (IO.userError "the aggregation key digest differs from the pinned key's")
  let ixvmActual := (Address.blake3 ixvmKey).hash
  let allowed := Aggr.allowedOfDigests ixvmActual ixvmIndex aggrDigest.hash aggrIndex
  unless allowed == Aggr.allowedBlob ixvmKey ixvmIndex aggrKey aggrIndex do
    throw (IO.userError "the compiled-IxVM aggregate identity blob differs from the derived keys'")
  return allowed

/-- The identity blob aggregate proofs commit to when using a fixed-`kind = 0`
compiled-IxVM verifying-key aggregation artifact (`MultiStark.FixedIxvmKey`).
Checks the compiled IxVM verifying key and entry index via `checkCompiledIxvm`
(when `artifactDigest? = some d`) or `checkCompiledIxvmVk` (when
`artifactDigest? = none`), requires `bakedIxvmDigest` to be present and equal
`(Address.blake3 ixvmKey).hash` (`hexOfBytes baked == keyDigest ixvmKey`,
fail-closed), and builds `Aggr.allowedBlob`. -/
def pinnedAllowedForCompiledFixedIxvmAggr (ixvmKey : ByteArray) (ixvmIndex : Nat)
    (aggrKey : ByteArray) (aggrIndex : Nat) (bakedIxvmDigest : Option ByteArray)
    (artifactDigest? : Option Address := none)
    (explicitVkDigest? : Option String := none)
    (explicitEntry? : Option Nat := none)
    (explicitPkgDigest? : Option String := none)
    (pinVkDigest? : Option String := none)
    (allowDevKeys : Bool := false)
    (allowUnpinnedEntry : Bool := false) : IO ByteArray := do
  match artifactDigest? with
  | some artifactDigest =>
    let _ ← checkCompiledIxvm artifactDigest ixvmKey ixvmIndex
      explicitPkgDigest? explicitVkDigest? pinVkDigest? explicitEntry? allowDevKeys
  | none =>
    let _ ← checkCompiledIxvmVk ixvmKey ixvmIndex
      explicitVkDigest? pinVkDigest? explicitEntry? allowDevKeys allowUnpinnedEntry
  let some baked := bakedIxvmDigest
    | throw (IO.userError "fixed-IxVM-VK mode requested, but the loaded aggregation artifact does not carry FixedIxvmKey")
  let ixvmActual := (Address.blake3 ixvmKey).hash
  unless baked == ixvmActual && hexOfBytes baked == keyDigest ixvmKey do
    throw (IO.userError s!"fixed-IxVM-VK aggregation artifact pins IxVM VK digest {hexOfBytes baked}, \
      but the compiled IxVM verifying key derives {keyDigest ixvmKey}")
  let allowed := Aggr.allowedOfDigests ixvmActual ixvmIndex (Address.blake3 aggrKey).hash aggrIndex
  unless allowed == Aggr.allowedBlob ixvmKey ixvmIndex aggrKey aggrIndex do
    throw (IO.userError "the fixed-IxVM-VK compiled-IxVM aggregate identity blob differs from the derived keys'")
  return allowed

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
