module
public import FormalAiurKeys
public import Ix.Prover.FormalProver
public import Ix.Aggr.Protocol

/-! The pinned identities and verifying keys of the certified formal Aiur
programs (`tools/formal-aiur.keys`, embedded as `Ix.FormalAiurKeys.text`) and
the committed certified-build provenance pin of the default compiled IxVM
(`tools/ixvm-c.pin.json`, embedded as `Ix.FormalAiurKeys.ixvmCPinText`).

Each pin names a program (`ixvm`, `ixvm-c`, `verifier`, or `aggregation`), its identity
(the content digest of its compiled artifact), and the BLAKE3 digest of its verifying key
under the default STARK parameters, which the file states; the IxVM (`ixvm` / `ixvm-c`) and
aggregation pins also name the entry function index their claims carry. Optional `binding`
(for `IxVM-A`), `binding-c` (for compiled `IxVM-C`), and `ixvm-c-pin` lines pin the default
role-table binding proof digests and the BLAKE3 digest of `tools/ixvm-c.pin.json`. Acceptance
compares the keys and entry indices it derives from the programs it loaded with the pins
(`check`, `checkEntry`, `checkCompiledIxvm`, `pinnedAllowedCompiledIxvm`, `pinnedAllowedIxvmA`),
so a proof is accepted only against the pinned circuits and the pinned entry functions,
whichever artifact was selected.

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

private def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

private def isLowerHex64 (s : String) : Bool :=
  s.length == 64 && s.all isLowerHexChar

/-- The pins of a pin file. Comments start with `#`; the `parameters` line
must state the default STARK parameters, under which systems are prepared.
`shrinker` lines (`shrinker <mode> <profile> <hops> <lowering> <key>`), an
optional `binding` line (`binding <64-hex-digest>` for `IxVM-A`), an optional
`binding-c` line (`binding-c <64-hex-digest>` for compiled `IxVM-C`), and an
optional `ixvm-c-pin` line (`ixvm-c-pin <64-hex-digest>`) are checked for shape
only and not returned; use `parseBinding`, `parseCompiledBinding`, and
`parseCompiledPinDigest` to read those optional digests. -/
def parse (text : String) : Except String (Array Pin) := do
  let mut pins : Array Pin := #[]
  let mut parameters := false
  let mut seenBinding := false
  let mut seenCompiledBinding := false
  let mut seenCompiledPin := false
  let mut seenFrontendPins : Array String := #[]
  let frontendPinKeys : Array String := #[
    "frontend-parse-pin", "frontend-elab-stx-pin", "frontend-elab-pin", "frontend-ixon-lite-pin"
  ]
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
    if line.startsWith "binding-c " then
      if seenCompiledBinding then
        throw "compiled IxVM binding proof is pinned twice"
      match line.splitOn " " with
      | ["binding-c", digest] =>
        unless isLowerHex64 digest && (Address.fromString digest).isSome do
          throw s!"malformed binding-c pin line `{line}`"
        seenCompiledBinding := true
        continue
      | _ => throw s!"malformed binding-c pin line `{line}`"
    if line.startsWith "ixvm-c-pin " then
      if seenCompiledPin then
        throw "compiled IxVM provenance pin is pinned twice"
      match line.splitOn " " with
      | ["ixvm-c-pin", digest] =>
        unless isLowerHex64 digest do
          throw s!"malformed ixvm-c-pin line `{line}`"
        seenCompiledPin := true
        continue
      | _ => throw s!"malformed ixvm-c-pin line `{line}`"
    if let some pkey := frontendPinKeys.find? (fun k => line.startsWith (k ++ " ")) then
      if seenFrontendPins.contains pkey then
        throw s!"{pkey} is pinned twice"
      match line.splitOn " " with
      | [_, digest] =>
        unless isLowerHex64 digest do
          throw s!"malformed {pkey} line `{line}`"
        seenFrontendPins := seenFrontendPins.push pkey
        continue
      | _ => throw s!"malformed {pkey} line `{line}`"
    let (program, identity, key, entry) ← match line.splitOn " " with
      | [program, identity, key] =>
        if program == "ixvm-c" || program == "aggregation-c" || program == "aggregation-a" ||
            program.startsWith "frontend-" then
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

/-- Extract the optional pinned default-table binding proof digest for `IxVM-A`
from a pin file (`binding <64-hex-digest>`), after validating the whole file via `parse`. -/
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

/-- Extract the optional pinned default-table binding proof digest for compiled
`IxVM-C` from a pin file (`binding-c <64-hex-digest>`), after validating the
whole file via `parse`. -/
def parseCompiledBinding (text : String) : Except String (Option Address) := do
  let _ ← parse text
  let mut found : Option Address := none
  for raw in text.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.startsWith "binding-c " then
      match line.splitOn " " with
      | ["binding-c", digest] =>
        unless isLowerHex64 digest do
          throw s!"malformed binding-c pin line `{line}`"
        let some addr := Address.fromString digest
          | throw s!"malformed binding-c pin line `{line}`"
        found := some addr
      | _ => throw s!"malformed binding-c pin line `{line}`"
  return found

/-- Extract the optional pinned compiled-IxVM provenance pin digest from a pin
file (`ixvm-c-pin <64-hex-digest>`), after validating the whole file via `parse`. -/
def parseCompiledPinDigest (text : String) : Except String (Option String) := do
  let _ ← parse text
  let mut found : Option String := none
  for raw in text.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.startsWith "ixvm-c-pin " then
      match line.splitOn " " with
      | ["ixvm-c-pin", digest] =>
        unless isLowerHex64 digest do
          throw s!"malformed ixvm-c-pin line `{line}`"
        found := some digest
      | _ => throw s!"malformed ixvm-c-pin line `{line}`"
  return found

/-- The optional pinned default-table binding proof digest for `IxVM-A` from
`tools/formal-aiur.keys`, if that file carries a `binding <digest>` line. -/
def pinnedBinding? : IO (Option Address) :=
  IO.ofExcept ((parseBinding Ix.FormalAiurKeys.text).mapError
    fun e => s!"tools/formal-aiur.keys: {e}")

/-- The optional pinned default-table binding proof digest for compiled `IxVM-C`
from `tools/formal-aiur.keys`, if that file carries a `binding-c <digest>` line. -/
def pinnedCompiledBinding? : IO (Option Address) :=
  IO.ofExcept ((parseCompiledBinding Ix.FormalAiurKeys.text).mapError
    fun e => s!"tools/formal-aiur.keys: {e}")

/-- The optional pinned BLAKE3 digest of `tools/ixvm-c.pin.json` from
`tools/formal-aiur.keys`, if that file carries an `ixvm-c-pin <digest>` line. -/
def pinnedCompiledPinDigest? : IO (Option String) :=
  IO.ofExcept ((parseCompiledPinDigest Ix.FormalAiurKeys.text).mapError
    fun e => s!"tools/formal-aiur.keys: {e}")

/-- The committed pin of `program`. -/
def pinned (program : String) : IO Pin := do
  let pins ← IO.ofExcept ((parse Ix.FormalAiurKeys.text).mapError
    fun e => s!"tools/formal-aiur.keys: {e}")
  let some pin := pins.find? (·.program == program)
    | throw (IO.userError s!"tools/formal-aiur.keys pins no {program} program")
  return pin

/-- The program name of the isolated independent-TCB Aiur-authored IxVM-A backend
(`ixvm <package_blake3> <vk_blake3> <entry_index>`) in `tools/formal-aiur.keys`. -/
def ixvmAProgram : String := "ixvm-a"

/-- The dedicated first-class program name of the default compiled IxVM (`IxVM-C`)
backend (`ixvm-c <package_blake3> <vk_blake3> <entry_index>`) in `tools/formal-aiur.keys`. -/
def compiledIxvmProgram : String := "ixvm-c"

/-- The dedicated first-class program name of the pinned fixed-`kind = 0` `IxVM-C`
aggregation circuit (`MultiStark.FixedIxvmKey`,
`aggregation-c <package_blake3> <vk_blake3> <entry_index>`) in `tools/formal-aiur.keys`. -/
def compiledAggrProgram : String := "aggregation-c"

/-- The dedicated first-class program name of the pinned fixed-`kind = 0` `IxVM-A`
aggregation circuit (`MultiStark.FixedIxvmKey`,
`aggregation-a <package_blake3> <vk_blake3> <entry_index>`) in `tools/formal-aiur.keys`. -/
def ixvmAFixedAggrProgram : String := "aggregation-a"

/-- Program names of the four certified `VerifyParams`-ABI frontend circuits in `tools/formal-aiur.keys`. -/
def frontendParseProgram : String := "frontend-parse"
def frontendElabStxProgram : String := "frontend-elab-stx"
def frontendElabProgram : String := "frontend-elab"
def frontendIxonLiteProgram : String := "frontend-ixon-lite"

def frontendPrograms : Array String := #[
  frontendParseProgram, frontendElabStxProgram, frontendElabProgram, frontendIxonLiteProgram
]

/-- Extract the optional `<program>-pin <64-hex>` provenance-pin digest from a pin file. -/
def parseFrontendPinDigest (text : String) (program : String) : Except String (Option String) := do
  let _ ← parse text
  let key := program ++ "-pin"
  let mut found : Option String := none
  for raw in text.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.startsWith (key ++ " ") then
      match line.splitOn " " with
      | [_, digest] =>
        unless isLowerHex64 digest do
          throw s!"malformed {key} line `{line}`"
        found := some digest
      | _ => throw s!"malformed {key} line `{line}`"
  return found

/-- The optional pinned provenance-pin digest `<program>-pin <64-hex>` from `tools/formal-aiur.keys`. -/
def pinnedFrontendPinDigest? (program : String) : IO (Option String) :=
  IO.ofExcept ((parseFrontendPinDigest Ix.FormalAiurKeys.text program).mapError
    fun e => s!"tools/formal-aiur.keys: {e}")

/-- Look up an optional pin for `program` in parsed pin-file text `text`. -/
def pinnedFrom? (text : String) (program : String) : Except String (Option Pin) := do
  let pins ← parse text
  return pins.find? (·.program == program)

/-- The optional committed pin of `program` in `tools/formal-aiur.keys` (`none` when absent). -/
def pinned? (program : String) : IO (Option Pin) := do
  IO.ofExcept ((pinnedFrom? Ix.FormalAiurKeys.text program).mapError
    fun e => s!"tools/formal-aiur.keys: {e}")

/-- The committed compiled-IxVM (`ixvm-c`) artifact BLAKE3 digest (`pin.identity`)
from `tools/formal-aiur.keys`, or `none` when no `ixvm-c` pin is committed. -/
def pinnedCompiledIxvmArtifactDigest? : IO (Option String) := do
  return (← pinned? compiledIxvmProgram).map (·.identity)

/-- The BLAKE3 digest of verifying-key bytes, as the pins state it. -/
def keyDigest (key : ByteArray) : String :=
  hexOfBytes (Address.blake3 key).hash

/-- The embedded certified-build provenance pin text (`tools/ixvm-c.pin.json`). -/
def compiledIxvmPinText : String := Ix.FormalAiurKeys.ixvmCPinText

/-- The lowercase hex BLAKE3 digest of the embedded `tools/ixvm-c.pin.json` bytes. -/
def compiledIxvmPinDigest : String := keyDigest compiledIxvmPinText.toUTF8

/-- The lowercase hex BLAKE3 digest of the embedded canonical 2-entry
`tools/frontend.certified-bindings.json` allowlist bytes. -/
def frontendAllowlistDigest : String := keyDigest Ix.FormalAiurKeys.frontendAllowlistText.toUTF8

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
    (pinEntry? : Option Nat := none)
    (committedPinOverride? : Option (Option Pin) := none) : IO Bool := do
  let committedPin? ← match committedPinOverride? with
    | some ov => pure ov
    | none => pinned? compiledIxvmProgram
  let mut authoritativePin := false
  if let some pin := committedPin? then
    if allowDevKeys then
      if toString artifactDigest == pin.identity && keyDigest key == pin.key &&
          pin.entry == some index then
        authoritativePin := true
    else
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
trust anchor), every supplied entry-index pin (`expectedEntry?` and `pinEntry?`), and (when a
committed `ixvm-c` pin is active and `pinPackageDigest?` is supplied) `pinPackageDigest?` against
the committed `ixvm-c` `identity`. Returns `true` iff an authoritative trust anchor pinned BOTH
the verifying key AND the entry function index. -/
def checkCompiledIxvmVk (vkBytes : ByteArray) (entryIndex : Nat)
    (explicitVkDigest? : Option String := none)
    (pinVkDigest? : Option String := none)
    (expectedEntry? : Option Nat := none)
    (allowDevKeys : Bool := false)
    (allowUnpinnedEntry : Bool := false)
    (committedPinOverride? : Option (Option Pin) := none)
    (pinEntry? : Option Nat := none)
    (pinPackageDigest? : Option String := none) : IO Bool := do
  let committedPin? ← match committedPinOverride? with
    | some ov => pure ov
    | none => pinned? compiledIxvmProgram
  let derived := keyDigest vkBytes
  let mut hasCommittedPin := false
  let mut hasExplicitVk := false
  if let some pin := committedPin? then
    if allowDevKeys then
      if derived == pin.key && pin.entry == some entryIndex then
        if let some rawPinPkg := pinPackageDigest? then
          let wantPinPkg ← normalizeHex64 "pin package_blake3" rawPinPkg
          if wantPinPkg == pin.identity then
            hasCommittedPin := true
        else
          hasCommittedPin := true
    else
      unless derived == pin.key do
        throw (IO.userError s!"the {compiledIxvmProgram} verifying key is not the pinned one: \
          tools/formal-aiur.keys pins {pin.key}, supplied key hashes to {derived}")
      let some entry := pin.entry
        | throw (IO.userError s!"tools/formal-aiur.keys pins no entry index for {compiledIxvmProgram}")
      unless entryIndex == entry do
        throw (IO.userError s!"the {compiledIxvmProgram} entry function index is not the pinned one: \
          tools/formal-aiur.keys pins {entry}, got {entryIndex}")
      if let some rawPinPkg := pinPackageDigest? then
        let wantPinPkg ← normalizeHex64 "pin package_blake3" rawPinPkg
        unless wantPinPkg == pin.identity do
          throw (IO.userError s!"compiled IxVM pin package_blake3 {wantPinPkg} does not match \
            committed {compiledIxvmProgram} pin identity {pin.identity}")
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
  if let some wantPinEntry := pinEntry? then
    unless entryIndex == wantPinEntry do
      throw (IO.userError s!"compiled IxVM entry function index {entryIndex} does not match pin entry_index {wantPinEntry}")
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

/-- Require that `(artifactDigest, key, index)` matches a committed frontend `Pin` record. -/
def checkCompiledFrontendPin (program : String) (pin : Pin)
    (artifactDigest : Address) (key : ByteArray) (index : Nat) : IO Unit := do
  unless pin.program == program do
    throw (IO.userError s!"expected {program} pin, got {pin.program}")
  let actualIdentity := toString artifactDigest
  unless actualIdentity == pin.identity do
    throw (IO.userError s!"the {program} artifact digest is not the pinned one: \
      tools/formal-aiur.keys pins {pin.identity}, loaded artifact hashes to {actualIdentity}")
  let derived := keyDigest key
  unless derived == pin.key do
    throw (IO.userError s!"the {program} verifying key is not the pinned one: \
      tools/formal-aiur.keys pins {pin.key}, loaded artifact derives {derived}")
  let some entry := pin.entry
    | throw (IO.userError s!"tools/formal-aiur.keys pins no entry index for {program}")
  unless index == entry do
    throw (IO.userError s!"the {program} entry function index is not the pinned one: \
      tools/formal-aiur.keys pins {entry}, loaded artifact derives {index}")

/-- Check a loaded compiled frontend `.ixa` artifact's `(artifactDigest, key, index)` against
the committed `<program>` pin in `tools/formal-aiur.keys`, explicit `--frontend-digest` /
`--frontend-vk-digest` / `--frontend-entry`, and unsigned `.pin.json` consistency fields. -/
def checkCompiledFrontend (program : String) (artifactDigest : Address) (key : ByteArray)
    (index : Nat)
    (explicitPkgDigest? : Option String := none)
    (explicitVkDigest? : Option String := none)
    (pinVkDigest? : Option String := none)
    (expectedEntry? : Option Nat := none)
    (allowDevKeys : Bool := false)
    (pinEntry? : Option Nat := none)
    (committedPinOverride? : Option (Option Pin) := none) : IO Bool := do
  let committedPin? ← match committedPinOverride? with
    | some ov => pure ov
    | none => pinned? program
  let mut authoritativePin := false
  if let some pin := committedPin? then
    if allowDevKeys then
      if toString artifactDigest == pin.identity && keyDigest key == pin.key &&
          pin.entry == some index then
        authoritativePin := true
    else
      checkCompiledFrontendPin program pin artifactDigest key index
      authoritativePin := true
  if let some rawPkg := explicitPkgDigest? then
    let wantPkg ← normalizeHex64 "--frontend-digest" rawPkg
    let actualPkg := toString artifactDigest
    unless actualPkg == wantPkg do
      throw (IO.userError s!"{program} artifact digest {actualPkg} does not match pinned {wantPkg}")
    authoritativePin := true
  if let some rawVk := explicitVkDigest? then
    let wantVk ← normalizeHex64 "--frontend-vk-digest" rawVk
    let derived := keyDigest key
    unless derived == wantVk do
      throw (IO.userError s!"{program} verifying key digest {derived} does not match pinned {wantVk}")
    if expectedEntry?.isSome then
      authoritativePin := true
  if let some rawPinVk := pinVkDigest? then
    let wantPinVk ← normalizeHex64 "pin vk_blake3" rawPinVk
    let derived := keyDigest key
    unless derived == wantPinVk do
      throw (IO.userError s!"{program} verifying key digest {derived} does not match pin vk_blake3 {wantPinVk}")
  if let some wantEntry := expectedEntry? then
    unless index == wantEntry do
      throw (IO.userError s!"{program} entry function index {index} does not match pinned {wantEntry}")
  if let some wantPinEntry := pinEntry? then
    unless index == wantPinEntry do
      throw (IO.userError s!"{program} entry function index {index} does not match pin entry_index {wantPinEntry}")
  unless authoritativePin || allowDevKeys do
    throw (IO.userError s!"{program} verification refused: tools/formal-aiur.keys has no \
      committed `{program}` pin and no explicit --frontend-digest or --frontend-vk-digest + \
      --frontend-entry was supplied (pass an explicit digest pin or --dev-keys)")
  return authoritativePin

/-- Pure-Lean zero-FFI verifying-key pin check for a certified frontend circuit (`--frontend-vk`). -/
def checkCompiledFrontendVk (program : String) (vkBytes : ByteArray) (entryIndex : Nat)
    (explicitVkDigest? : Option String := none)
    (pinVkDigest? : Option String := none)
    (expectedEntry? : Option Nat := none)
    (allowDevKeys : Bool := false)
    (allowUnpinnedEntry : Bool := false)
    (committedPinOverride? : Option (Option Pin) := none)
    (pinEntry? : Option Nat := none)
    (pinPackageDigest? : Option String := none) : IO Bool := do
  let committedPin? ← match committedPinOverride? with
    | some ov => pure ov
    | none => pinned? program
  let derived := keyDigest vkBytes
  let mut hasCommittedPin := false
  let mut hasExplicitVk := false
  if let some pin := committedPin? then
    if allowDevKeys then
      if derived == pin.key && pin.entry == some entryIndex then
        if let some rawPinPkg := pinPackageDigest? then
          let wantPinPkg ← normalizeHex64 "pin package_blake3" rawPinPkg
          if wantPinPkg == pin.identity then hasCommittedPin := true
        else hasCommittedPin := true
    else
      unless derived == pin.key do
        throw (IO.userError s!"the {program} verifying key is not the pinned one: \
          tools/formal-aiur.keys pins {pin.key}, supplied key hashes to {derived}")
      let some entry := pin.entry
        | throw (IO.userError s!"tools/formal-aiur.keys pins no entry index for {program}")
      unless entryIndex == entry do
        throw (IO.userError s!"the {program} entry function index is not the pinned one: \
          tools/formal-aiur.keys pins {entry}, got {entryIndex}")
      if let some rawPinPkg := pinPackageDigest? then
        let wantPinPkg ← normalizeHex64 "pin package_blake3" rawPinPkg
        unless wantPinPkg == pin.identity do
          throw (IO.userError s!"{program} pin package_blake3 {wantPinPkg} does not match \
            committed {program} pin identity {pin.identity}")
      hasCommittedPin := true
  if let some rawVk := explicitVkDigest? then
    let wantVk ← normalizeHex64 "--frontend-vk-digest" rawVk
    unless derived == wantVk do
      throw (IO.userError s!"{program} verifying key digest {derived} does not match pinned {wantVk}")
    hasExplicitVk := true
  if let some rawPinVk := pinVkDigest? then
    let wantPinVk ← normalizeHex64 "pin vk_blake3" rawPinVk
    unless derived == wantPinVk do
      throw (IO.userError s!"{program} verifying key digest {derived} does not match pin vk_blake3 {wantPinVk}")
  if let some wantEntry := expectedEntry? then
    unless entryIndex == wantEntry do
      throw (IO.userError s!"{program} entry function index {entryIndex} does not match pinned {wantEntry}")
  if let some wantPinEntry := pinEntry? then
    unless entryIndex == wantPinEntry do
      throw (IO.userError s!"{program} entry function index {entryIndex} does not match pin entry_index {wantPinEntry}")
  unless hasCommittedPin || hasExplicitVk || allowDevKeys do
    throw (IO.userError s!"pure-Lean {program} verification (--frontend-vk) refused: \
      tools/formal-aiur.keys has no committed `{program}` pin and no explicit --frontend-vk-digest \
      was supplied (pass --frontend-vk-digest <64-hex> --frontend-entry <N> or --dev-keys)")
  let authoritativePin := hasCommittedPin || (hasExplicitVk && expectedEntry?.isSome)
  unless authoritativePin || allowDevKeys || allowUnpinnedEntry do
    throw (IO.userError s!"pure-Lean {program} verification (--frontend-vk) refused: \
      pass --frontend-entry <N> alongside --frontend-vk-digest, or --allow-uncertified-ixvm / --dev-keys")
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
  check ixvmAProgram ixvmKey
  check "aggregation" aggrKey
  checkEntry ixvmAProgram ixvmIndex
  checkEntry "aggregation" aggrIndex
  let digest (program : String) : IO ByteArray := do
    let some address := Address.fromString (← pinned program).key
      | throw (IO.userError s!"malformed {program} key pin")
    return address.hash
  let allowed := Aggr.allowedOfDigests (← digest ixvmAProgram) ixvmIndex (← digest "aggregation") aggrIndex
  unless allowed == Aggr.allowedBlob ixvmKey ixvmIndex aggrKey aggrIndex do
    throw (IO.userError "the aggregate identity blob differs from the pinned keys'")
  return allowed

/-- The identity blob aggregate proofs commit to, built from the pinned IxVM-A
verifying-key digest and entry index in `tools/formal-aiur.keys` and the loaded
aggregation key and entry index (which are checked against their pins). Produces
the exact same digest-bound identity blob as `pinnedAllowed` without loading or
compiling the full IxVM-A STARK system. -/
def pinnedAllowedForAggr (aggrKey : ByteArray) (aggrIndex : Nat) : IO ByteArray := do
  check "aggregation" aggrKey
  checkEntry "aggregation" aggrIndex
  let ixvmPin ← pinned ixvmAProgram
  let some ixvmIndex := ixvmPin.entry
    | throw (IO.userError s!"tools/formal-aiur.keys pins no entry index for {ixvmAProgram}")
  let some ixvmDigest := Address.fromString ixvmPin.key
    | throw (IO.userError s!"malformed {ixvmAProgram} key pin")
  let some aggrDigest := Address.fromString (← pinned "aggregation").key
    | throw (IO.userError "malformed aggregation key pin")
  let aggrActual := (Address.blake3 aggrKey).hash
  unless aggrDigest.hash == aggrActual do
    throw (IO.userError "the aggregation key digest differs from the pinned key's")
  return Aggr.allowedOfDigests ixvmDigest.hash ixvmIndex aggrActual aggrIndex

/-- Explicit alias for the IxVM-A aggregate identity blob (`pinnedAllowed`). -/
def pinnedAllowedIxvmA (ixvmKey : ByteArray) (ixvmIndex : Nat) (aggrKey : ByteArray)
    (aggrIndex : Nat) : IO ByteArray :=
  pinnedAllowed ixvmKey ixvmIndex aggrKey aggrIndex

/-- Explicit alias for the verification-only IxVM-A aggregate identity blob
(`pinnedAllowedForAggr`). -/
def pinnedAllowedForIxvmAAggr (aggrKey : ByteArray) (aggrIndex : Nat) : IO ByteArray :=
  pinnedAllowedForAggr aggrKey aggrIndex

/-- The committed IxVM-A aggregate identity blob computed purely from
`tools/formal-aiur.keys` (`ixvm` + `aggregation`), or `none` if either pin is absent. -/
def pinnedIxvmAAllowedBlob? : IO (Option ByteArray) := do
  let some ixvmPin ← pinned? ixvmAProgram | return none
  let some aggrPin ← pinned? "aggregation" | return none
  let some ixvmIndex := ixvmPin.entry | return none
  let some aggrIndex := aggrPin.entry | return none
  let some ixvmDigest := Address.fromString ixvmPin.key | return none
  let some aggrDigest := Address.fromString aggrPin.key | return none
  return some (Aggr.allowedOfDigests ixvmDigest.hash ixvmIndex aggrDigest.hash aggrIndex)

/-- Load and validate the optional `self_vk_adm` trailer from `IX_AGGR_SELF_ADM`, or from the
`<artifact>.self-adm.bin` sidecar next to `IX_AGGR_COMPILED_ARTIFACT` when present. Returns
`none` when neither is provided, leaving the 80-byte allowed-identity blob unchanged. -/
def loadOptionalSelfAdm? : IO (Option ByteArray) := do
  let readValidated (path : String) : IO ByteArray := do
    let bs ← IO.FS.readBinFile path
    match Aggr.validateSelfAdmTrailer bs with
    | .ok () => return bs
    | .error msg => throw (IO.userError s!"{path}: {msg}")
  if let some explicit := (← IO.getEnv "IX_AGGR_SELF_ADM").filter (!·.isEmpty) then
    return some (← readValidated explicit)
  if let some aggrPath := (← IO.getEnv "IX_AGGR_COMPILED_ARTIFACT").filter (!·.isEmpty) then
    let sidecar : System.FilePath := s!"{aggrPath}.self-adm.bin"
    if ← sidecar.pathExists then
      return some (← readValidated sidecar.toString)
  return none

/-- Append the optional `self_vk_adm` trailer from `loadOptionalSelfAdm?` to an 80-byte
allowed-identity blob, leaving it unchanged when no trailer is configured. -/
def appendOptionalSelfAdm (base : ByteArray) : IO ByteArray := do
  return Aggr.allowedBlobWithSelfAdm base (← loadOptionalSelfAdm?)

/-- The committed compiled-IxVM (`IxVM-C`) aggregate identity blob computed purely from
`tools/formal-aiur.keys` (`ixvm-c` + `aggregation`), or `none` if either pin is absent. -/
def pinnedCompiledAllowedBlob? : IO (Option ByteArray) := do
  let some ixvmPin ← pinned? compiledIxvmProgram | return none
  let some aggrPin ← pinned? "aggregation" | return none
  let some ixvmIndex := ixvmPin.entry | return none
  let some aggrIndex := aggrPin.entry | return none
  let some ixvmDigest := Address.fromString ixvmPin.key | return none
  let some aggrDigest := Address.fromString aggrPin.key | return none
  return some (Aggr.allowedOfDigests ixvmDigest.hash ixvmIndex aggrDigest.hash aggrIndex)

/-- The committed compiled-IxVM (`IxVM-C`) fixed-`kind = 0` (`MultiStark.FixedIxvmKey`)
aggregate identity blob computed purely from `tools/formal-aiur.keys` (`ixvm-c` +
`aggregation-c`), or `none` if either pin is absent. -/
def pinnedCompiledFixedAllowedBlob? : IO (Option ByteArray) := do
  let some ixvmPin ← pinned? compiledIxvmProgram | return none
  let some aggrPin ← pinned? compiledAggrProgram | return none
  let some ixvmIndex := ixvmPin.entry | return none
  let some aggrIndex := aggrPin.entry | return none
  let some ixvmDigest := Address.fromString ixvmPin.key | return none
  let some aggrDigest := Address.fromString aggrPin.key | return none
  return some (← appendOptionalSelfAdm
    (Aggr.allowedOfDigests ixvmDigest.hash ixvmIndex aggrDigest.hash aggrIndex))

/-- The committed `IxVM-A` fixed-`kind = 0` (`MultiStark.FixedIxvmKey`) aggregate
identity blob computed purely from `tools/formal-aiur.keys` (`ixvm-a` +
`aggregation-a`), or `none` if either pin is absent. -/
def pinnedIxvmAFixedAllowedBlob? : IO (Option ByteArray) := do
  let some ixvmPin ← pinned? ixvmAProgram | return none
  let some aggrPin ← pinned? ixvmAFixedAggrProgram | return none
  let some ixvmIndex := ixvmPin.entry | return none
  let some aggrIndex := aggrPin.entry | return none
  let some ixvmDigest := Address.fromString ixvmPin.key | return none
  let some aggrDigest := Address.fromString aggrPin.key | return none
  return some (Aggr.allowedOfDigests ixvmDigest.hash ixvmIndex aggrDigest.hash aggrIndex)

/-- Require that `(aggrKey, aggrIndex)` matches a pinned `aggregation-c` `Pin` record
(fail-closed on missing entry index or any VK-digest / entry-index mismatch). -/
def checkCompiledAggrPin (pin : Pin) (aggrKey : ByteArray) (aggrIndex : Nat) : IO Unit := do
  unless pin.program == compiledAggrProgram do
    throw (IO.userError s!"expected {compiledAggrProgram} pin, got {pin.program}")
  let derived := keyDigest aggrKey
  unless derived == pin.key do
    throw (IO.userError s!"the {compiledAggrProgram} verifying key is not the pinned one: \
      tools/formal-aiur.keys pins {pin.key}, loaded artifact derives {derived}. \
      Proofs are accepted only against the pinned circuits.")
  let some entry := pin.entry
    | throw (IO.userError s!"tools/formal-aiur.keys pins no entry index for {compiledAggrProgram}")
  unless aggrIndex == entry do
    throw (IO.userError s!"the {compiledAggrProgram} entry function index is not the pinned one: \
      tools/formal-aiur.keys pins {entry}, loaded artifact derives {aggrIndex}. \
      Proofs are accepted only for the pinned entry function.")

/-- Require that `(aggrKey, aggrIndex)` matches a pinned `aggregation-a` `Pin` record
(fail-closed on missing entry index or any VK-digest / entry-index mismatch). -/
def checkIxvmAFixedAggrPin (pin : Pin) (aggrKey : ByteArray) (aggrIndex : Nat) : IO Unit := do
  unless pin.program == ixvmAFixedAggrProgram do
    throw (IO.userError s!"expected {ixvmAFixedAggrProgram} pin, got {pin.program}")
  let derived := keyDigest aggrKey
  unless derived == pin.key do
    throw (IO.userError s!"the {ixvmAFixedAggrProgram} verifying key is not the pinned one: \
      tools/formal-aiur.keys pins {pin.key}, loaded artifact derives {derived}. \
      Proofs are accepted only against the pinned circuits.")
  let some entry := pin.entry
    | throw (IO.userError s!"tools/formal-aiur.keys pins no entry index for {ixvmAFixedAggrProgram}")
  unless aggrIndex == entry do
    throw (IO.userError s!"the {ixvmAFixedAggrProgram} entry function index is not the pinned one: \
      tools/formal-aiur.keys pins {entry}, loaded artifact derives {aggrIndex}. \
      Proofs are accepted only for the pinned entry function.")

/-- Verification-only identity blob for the committed default compiled IxVM (`ixvm-c`):
reads the committed `ixvm-c` verifying-key digest and entry index from `tools/formal-aiur.keys`
without loading or compiling the full compiled IxVM STARK system, and checks `(aggrKey, aggrIndex)`
against the pinned `aggregation` entry. -/
def pinnedAllowedForCommittedCompiledIxvmAggr (aggrKey : ByteArray) (aggrIndex : Nat)
    (committedPinOverride? : Option (Option Pin) := none)
    (allowDevKeys : Bool := false) : IO ByteArray := do
  let ixvmPin ← match committedPinOverride? with
    | some (some pin) => pure pin
    | some none =>
      throw (IO.userError s!"tools/formal-aiur.keys pins no {compiledIxvmProgram} program")
    | none => pinned compiledIxvmProgram
  let some ixvmIndex := ixvmPin.entry
    | throw (IO.userError s!"tools/formal-aiur.keys pins no entry index for {compiledIxvmProgram}")
  let some ixvmDigest := Address.fromString ixvmPin.key
    | throw (IO.userError s!"malformed {compiledIxvmProgram} key pin")
  let aggrActual := (Address.blake3 aggrKey).hash
  if allowDevKeys then
    IO.eprintln "[aiur] WARNING: using unpinned aggregation verifying key (--dev-keys); not production-secure"
  else
    check "aggregation" aggrKey
    checkEntry "aggregation" aggrIndex
    let some aggrDigest := Address.fromString (← pinned "aggregation").key
      | throw (IO.userError "malformed aggregation key pin")
    unless aggrDigest.hash == aggrActual do
      throw (IO.userError "the aggregation key digest differs from the pinned key's")
  return Aggr.allowedOfDigests ixvmDigest.hash ixvmIndex aggrActual aggrIndex

/-- Pure-Lean zero-FFI verification identity blob for the committed default compiled IxVM
(`ixvm-c`) paired with a pinned `aggregation-c` (`MultiStark.FixedIxvmKey`) verifying key
(`--aggr-vk` without `.ixa`): enforces both `ixvm-c` and `aggregation-c` pins in
`tools/formal-aiur.keys` fail-closed. -/
def pinnedAllowedForCommittedCompiledFixedIxvmAggrVk (aggrKey : ByteArray) (aggrIndex : Nat)
    (committedPinOverride? : Option (Option Pin) := none)
    (committedAggrPinOverride? : Option (Option Pin) := none) : IO ByteArray := do
  let ixvmPin ← match committedPinOverride? with
    | some (some pin) => pure pin
    | some none =>
      throw (IO.userError s!"tools/formal-aiur.keys pins no {compiledIxvmProgram} program")
    | none => pinned compiledIxvmProgram
  let aggrPin ← match committedAggrPinOverride? with
    | some (some pin) => pure pin
    | some none =>
      throw (IO.userError s!"tools/formal-aiur.keys pins no {compiledAggrProgram} program")
    | none => pinned compiledAggrProgram
  checkCompiledAggrPin aggrPin aggrKey aggrIndex
  let some ixvmIndex := ixvmPin.entry
    | throw (IO.userError s!"tools/formal-aiur.keys pins no entry index for {compiledIxvmProgram}")
  let some ixvmDigest := Address.fromString ixvmPin.key
    | throw (IO.userError s!"malformed {compiledIxvmProgram} key pin")
  let some aggrDigest := Address.fromString aggrPin.key
    | throw (IO.userError s!"malformed {compiledAggrProgram} key pin")
  let aggrActual := (Address.blake3 aggrKey).hash
  unless aggrDigest.hash == aggrActual do
    throw (IO.userError s!"the {compiledAggrProgram} key digest differs from the pinned key's")
  appendOptionalSelfAdm (Aggr.allowedOfDigests ixvmDigest.hash ixvmIndex aggrActual aggrIndex)

/-- Verification-only fixed-`kind = 0` identity blob for the committed default compiled IxVM
(`ixvm-c`): reads the committed `ixvm-c` key digest and entry index from `tools/formal-aiur.keys`
without loading the full compiled IxVM STARK system, requires `bakedIxvmDigest` to equal it, and
(when `aggregation-c` is pinned in `tools/formal-aiur.keys`) enforces that `(aggrKey, aggrIndex)`
matches the pinned `aggregation-c` key and entry index fail-closed. -/
def pinnedAllowedForCommittedCompiledFixedIxvmAggr (aggrKey : ByteArray) (aggrIndex : Nat)
    (bakedIxvmDigest : Option ByteArray)
    (committedPinOverride? : Option (Option Pin) := none)
    (committedAggrPinOverride? : Option (Option Pin) := none)
    (allowDevKeys : Bool := false) : IO ByteArray := do
  let ixvmPin ← match committedPinOverride? with
    | some (some pin) => pure pin
    | some none =>
      throw (IO.userError s!"tools/formal-aiur.keys pins no {compiledIxvmProgram} program")
    | none => pinned compiledIxvmProgram
  let some ixvmIndex := ixvmPin.entry
    | throw (IO.userError s!"tools/formal-aiur.keys pins no entry index for {compiledIxvmProgram}")
  let some ixvmDigest := Address.fromString ixvmPin.key
    | throw (IO.userError s!"malformed {compiledIxvmProgram} key pin")
  let some baked := bakedIxvmDigest
    | throw (IO.userError "fixed-IxVM-VK mode requested, but the loaded aggregation artifact does not carry FixedIxvmKey")
  unless baked == ixvmDigest.hash do
    throw (IO.userError s!"fixed-IxVM-VK aggregation artifact pins IxVM VK digest {hexOfBytes baked}, \
      but tools/formal-aiur.keys pins {compiledIxvmProgram} {ixvmPin.key}")
  if allowDevKeys then
    IO.eprintln "[aiur] WARNING: using unpinned fixed-IxVM-VK aggregation verifying key (--dev-keys); not production-secure"
  else
    let aggrPin? ← match committedAggrPinOverride? with
      | some ov => pure ov
      | none => pinned? compiledAggrProgram
    if let some aggrPin := aggrPin? then
      checkCompiledAggrPin aggrPin aggrKey aggrIndex
  appendOptionalSelfAdm (Aggr.allowedOfDigests ixvmDigest.hash ixvmIndex (Address.blake3 aggrKey).hash aggrIndex)

/-- Pure-Lean zero-FFI verification identity blob for `IxVM-A` (`ixvm-a`) paired with a
pinned `aggregation-a` (`MultiStark.FixedIxvmKey`) verifying key (`--aggr-vk` without `.ixa`):
enforces both `ixvm-a` and `aggregation-a` pins in `tools/formal-aiur.keys` fail-closed. -/
def pinnedAllowedForCommittedFixedIxvmAAggrVk (aggrKey : ByteArray) (aggrIndex : Nat)
    (committedPinOverride? : Option (Option Pin) := none)
    (committedAggrPinOverride? : Option (Option Pin) := none) : IO ByteArray := do
  let ixvmPin ← match committedPinOverride? with
    | some (some pin) => pure pin
    | some none =>
      throw (IO.userError s!"tools/formal-aiur.keys pins no {ixvmAProgram} program")
    | none => pinned ixvmAProgram
  let aggrPin ← match committedAggrPinOverride? with
    | some (some pin) => pure pin
    | some none =>
      throw (IO.userError s!"tools/formal-aiur.keys pins no {ixvmAFixedAggrProgram} program")
    | none => pinned ixvmAFixedAggrProgram
  checkIxvmAFixedAggrPin aggrPin aggrKey aggrIndex
  let some ixvmIndex := ixvmPin.entry
    | throw (IO.userError s!"tools/formal-aiur.keys pins no entry index for {ixvmAProgram}")
  let some ixvmDigest := Address.fromString ixvmPin.key
    | throw (IO.userError s!"malformed {ixvmAProgram} key pin")
  let some aggrDigest := Address.fromString aggrPin.key
    | throw (IO.userError s!"malformed {ixvmAFixedAggrProgram} key pin")
  let aggrActual := (Address.blake3 aggrKey).hash
  unless aggrDigest.hash == aggrActual do
    throw (IO.userError s!"the {ixvmAFixedAggrProgram} key digest differs from the pinned key's")
  return Aggr.allowedOfDigests ixvmDigest.hash ixvmIndex aggrActual aggrIndex

/-- The identity blob aggregate proofs commit to when using a fixed-`kind = 0`
IxVM verifying-key aggregation artifact (`MultiStark.FixedIxvmKey`). Checks
`ixvmKey` and `ixvmIndex` against `tools/formal-aiur.keys`, requires the
loaded aggregation program's baked-in `FixedIxvmKey` digest (`bakedIxvmDigest`)
to equal the pinned IxVM verifying-key digest, and (when `aggregation-a` is
pinned in `tools/formal-aiur.keys`) enforces that `(aggrKey, aggrIndex)` matches
the pinned `aggregation-a` key and entry index (fail-closed). -/
def pinnedAllowedFixedIxvm (ixvmKey : ByteArray) (ixvmIndex : Nat)
    (aggrKey : ByteArray) (aggrIndex : Nat) (bakedIxvmDigest : Option ByteArray)
    (committedAggrPinOverride? : Option (Option Pin) := none) :
    IO ByteArray := do
  check ixvmAProgram ixvmKey
  checkEntry ixvmAProgram ixvmIndex
  let some baked := bakedIxvmDigest
    | throw (IO.userError "fixed-IxVM-VK mode requested, but the loaded aggregation artifact does not carry FixedIxvmKey")
  let ixvmActual := (Address.blake3 ixvmKey).hash
  unless baked == ixvmActual do
    throw (IO.userError s!"fixed-IxVM-VK aggregation artifact pins IxVM VK digest {hexOfBytes baked}, \
      but the pinned IxVM verifying key derives {hexOfBytes ixvmActual}")
  let some ixvmPinned := Address.fromString (← pinned ixvmAProgram).key
    | throw (IO.userError s!"malformed {ixvmAProgram} key pin")
  unless ixvmPinned.hash == ixvmActual do
    throw (IO.userError "the IxVM key digest differs from the pinned key's")
  let aggrPin? ← match committedAggrPinOverride? with
    | some ov => pure ov
    | none => pinned? ixvmAFixedAggrProgram
  if let some aggrPin := aggrPin? then
    checkIxvmAFixedAggrPin aggrPin aggrKey aggrIndex
  let allowed := Aggr.allowedOfDigests ixvmPinned.hash ixvmIndex (Address.blake3 aggrKey).hash aggrIndex
  unless allowed == Aggr.allowedBlob ixvmKey ixvmIndex aggrKey aggrIndex do
    throw (IO.userError "the fixed-IxVM-VK aggregate identity blob differs from the derived keys'")
  return allowed

/-- Verification-only counterpart of `pinnedAllowedFixedIxvm`: reads the pinned
IxVM-A key digest and entry index from `tools/formal-aiur.keys` without loading
the full IxVM-A STARK system, requires `bakedIxvmDigest` to equal the pinned
IxVM-A key digest, and (when `aggregation-a` is pinned in `tools/formal-aiur.keys`)
enforces that `(aggrKey, aggrIndex)` matches the pinned `aggregation-a` key and
entry index (fail-closed). -/
def pinnedAllowedForFixedIxvmAggr (aggrKey : ByteArray) (aggrIndex : Nat)
    (bakedIxvmDigest : Option ByteArray)
    (committedPinOverride? : Option (Option Pin) := none)
    (committedAggrPinOverride? : Option (Option Pin) := none) : IO ByteArray := do
  let ixvmPin ← match committedPinOverride? with
    | some (some pin) => pure pin
    | some none =>
      throw (IO.userError s!"tools/formal-aiur.keys pins no {ixvmAProgram} program")
    | none => pinned ixvmAProgram
  let some ixvmIndex := ixvmPin.entry
    | throw (IO.userError s!"tools/formal-aiur.keys pins no entry index for {ixvmAProgram}")
  let some ixvmDigest := Address.fromString ixvmPin.key
    | throw (IO.userError s!"malformed {ixvmAProgram} key pin")
  let some baked := bakedIxvmDigest
    | throw (IO.userError "fixed-IxVM-VK mode requested, but the loaded aggregation artifact does not carry FixedIxvmKey")
  unless baked == ixvmDigest.hash do
    throw (IO.userError s!"fixed-IxVM-VK aggregation artifact pins IxVM VK digest {hexOfBytes baked}, \
      but tools/formal-aiur.keys pins {ixvmPin.key}")
  let aggrPin? ← match committedAggrPinOverride? with
    | some ov => pure ov
    | none => pinned? ixvmAFixedAggrProgram
  if let some aggrPin := aggrPin? then
    checkIxvmAFixedAggrPin aggrPin aggrKey aggrIndex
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
    (allowDevKeys : Bool := false)
    (committedPinOverride? : Option (Option Pin) := none)
    (pinEntry? : Option Nat := none) : IO ByteArray := do
  let _ ← checkCompiledIxvm artifactDigest ixvmKey ixvmIndex
    explicitPkgDigest? explicitVkDigest? pinVkDigest? explicitEntry? allowDevKeys pinEntry?
    committedPinOverride?
  let aggrActual := (Address.blake3 aggrKey).hash
  let aggrDigestHash ←
    if allowDevKeys then
      IO.eprintln "[aiur] WARNING: using unpinned aggregation verifying key (--dev-keys); not production-secure"
      pure aggrActual
    else
      check "aggregation" aggrKey
      checkEntry "aggregation" aggrIndex
      let some aggrDigest := Address.fromString (← pinned "aggregation").key
        | throw (IO.userError "malformed aggregation key pin")
      unless aggrDigest.hash == aggrActual do
        throw (IO.userError "the aggregation key digest differs from the pinned key's")
      pure aggrDigest.hash
  let ixvmActual := (Address.blake3 ixvmKey).hash
  let allowed := Aggr.allowedOfDigests ixvmActual ixvmIndex aggrDigestHash aggrIndex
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
    (allowUnpinnedEntry : Bool := false)
    (committedPinOverride? : Option (Option Pin) := none)
    (pinEntry? : Option Nat := none)
    (pinPackageDigest? : Option String := none) : IO ByteArray := do
  let _ ← checkCompiledIxvmVk ixvmKey ixvmIndex
    explicitVkDigest? pinVkDigest? explicitEntry? allowDevKeys allowUnpinnedEntry
    committedPinOverride? pinEntry? pinPackageDigest?
  let aggrActual := (Address.blake3 aggrKey).hash
  let aggrDigestHash ←
    if allowDevKeys then
      IO.eprintln "[aiur] WARNING: using unpinned aggregation verifying key (--dev-keys); not production-secure"
      pure aggrActual
    else
      check "aggregation" aggrKey
      checkEntry "aggregation" aggrIndex
      let some aggrDigest := Address.fromString (← pinned "aggregation").key
        | throw (IO.userError "malformed aggregation key pin")
      unless aggrDigest.hash == aggrActual do
        throw (IO.userError "the aggregation key digest differs from the pinned key's")
      pure aggrDigest.hash
  let ixvmActual := (Address.blake3 ixvmKey).hash
  let allowed := Aggr.allowedOfDigests ixvmActual ixvmIndex aggrDigestHash aggrIndex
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
    (allowUnpinnedEntry : Bool := false)
    (committedPinOverride? : Option (Option Pin) := none)
    (pinEntry? : Option Nat := none)
    (pinPackageDigest? : Option String := none)
    (committedAggrPinOverride? : Option (Option Pin) := none) : IO ByteArray := do
  match artifactDigest? with
  | some artifactDigest =>
    let _ ← checkCompiledIxvm artifactDigest ixvmKey ixvmIndex
      explicitPkgDigest? explicitVkDigest? pinVkDigest? explicitEntry? allowDevKeys pinEntry?
      committedPinOverride?
  | none =>
    let _ ← checkCompiledIxvmVk ixvmKey ixvmIndex
      explicitVkDigest? pinVkDigest? explicitEntry? allowDevKeys allowUnpinnedEntry
      committedPinOverride? pinEntry? pinPackageDigest?
  let some baked := bakedIxvmDigest
    | throw (IO.userError "fixed-IxVM-VK mode requested, but the loaded aggregation artifact does not carry FixedIxvmKey")
  let ixvmActual := (Address.blake3 ixvmKey).hash
  unless baked == ixvmActual && hexOfBytes baked == keyDigest ixvmKey do
    throw (IO.userError s!"fixed-IxVM-VK aggregation artifact pins IxVM VK digest {hexOfBytes baked}, \
      but the compiled IxVM verifying key derives {keyDigest ixvmKey}")
  if allowDevKeys then
    IO.eprintln "[aiur] WARNING: using unpinned fixed-IxVM-VK aggregation verifying key (--dev-keys); not production-secure"
  else
    let committedPin? ← match committedPinOverride? with
      | some ov => pure ov
      | none => pinned? compiledIxvmProgram
    if let some cp := committedPin? then
      if keyDigest ixvmKey == cp.key && cp.entry == some ixvmIndex then
        let aggrPin? ← match committedAggrPinOverride? with
          | some ov => pure ov
          | none => pinned? compiledAggrProgram
        if let some aggrPin := aggrPin? then
          checkCompiledAggrPin aggrPin aggrKey aggrIndex
  let allowed := Aggr.allowedOfDigests ixvmActual ixvmIndex (Address.blake3 aggrKey).hash aggrIndex
  unless allowed == Aggr.allowedBlob ixvmKey ixvmIndex aggrKey aggrIndex do
    throw (IO.userError "the fixed-IxVM-VK compiled-IxVM aggregate identity blob differs from the derived keys'")
  appendOptionalSelfAdm allowed

/-- A pin file stating `pins`, the shrinker pin lines `shrinker` (each
ending in a newline), an optional `binding <digest>` line when `binding`
is `some digest`, an optional `binding-c <digest>` line when `compiledBinding`
is `some digest`, and an optional `ixvm-c-pin <digest>` line when
`compiledPinDigest` is `some digest`. When all optional digests are `none`,
the rendered bytes are identical to a pin file without those lines. -/
def render (pins : Array Pin) (shrinker : String := "") (binding : Option String := none)
    (compiledPinDigest : Option String := none) (compiledBinding : Option String := none) : String :=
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
  let compiledBindingLine := match compiledBinding with
    | some digest => s!"binding-c {digest}\n"
    | none => ""
  let compiledPinLine := match compiledPinDigest with
    | some digest => s!"ixvm-c-pin {digest}\n"
    | none => ""
  "\n".intercalate (header ++ (pins.map line).toList) ++ "\n" ++ shrinker ++
    bindingLine ++ compiledBindingLine ++ compiledPinLine

end Ix.Cli.FormalKeys
