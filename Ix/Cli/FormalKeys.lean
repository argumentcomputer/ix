module
public import FormalAiurKeys
public import Ix.Prover.FormalProver
public import Ix.Aggr.Protocol
public import Ix.Address.LegacyBlake3
public import Ix.Cert.V7.KeyValidate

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

/-- One pinned program, its digests as lowercase hex, the entry function
index its claims carry (pinned for the IxVM and aggregation programs), and
its 64-byte `B2M16` verifying-key digest (`vk-b2m16 <program> <128-hex>`). -/
structure Pin where
  program : String
  identity : String
  key : String
  entry : Option Nat := none
  keyB2m16 : Option String := none
  deriving BEq, Inhabited

/-- The `parameters` line: the Pure Protocol `v7` (`Fp^5` + `BLAKE2b-512` 128-bit PQ QROM,
`mla=4, lfp=8` contractive `CDHZ25`) STARK parameters the keys were derived under. -/
def parametersLine (_params : FormalProver.ProtocolParameters := {}) : String :=
  "parameters protocol v7 log_blowup 3 max_log_arity 4 log_final_poly_len 8 num_queries 187 query_pow_bits 28"

/-- Legacy Protocol `v6` (`Fp^3` + BLAKE3) program names retired in Ix 0.6.0. -/
def retiredV6Programs : Array String :=
  #["verifier", "aggregation", "aggregation-a", "aggregation-c"]

/-- Program name of the isolated independent-TCB Aiur-authored IxVM-A backend
(`ixvm-a <package_blake3> <vk_blake3> <entry_index>`) in `tools/formal-aiur.keys`. -/
def ixvmAProgram : String := "ixvm-a"

/-- Program name of the default compiled IxVM (`IxVM-C`) backend
(`ixvm-c <package_blake3> <vk_blake3> <entry_index>`) in `tools/formal-aiur.keys`. -/
def compiledIxvmProgram : String := "ixvm-c"

/-- Program name of the Pure Protocol `v7` (`Fp^5` + `BLAKE2b-512`, `mla=4, lfp=8`)
in-circuit dynamic recursive aggregator `MultiStark::ix_aggr_v7`. -/
def aggrV7Program : String := "aggregation-v7"

/-- Program name of the pinned fixed-`kind = 0` Pure Protocol `v7` `IxVM-C`
aggregation circuit (`MultiStark.FixedIxvmKey`, `aggregation-v7-c`). -/
def compiledAggrProgram : String := "aggregation-v7-c"

/-- Program name of the pinned fixed-`kind = 0` Pure Protocol `v7` `IxVM-A`
aggregation circuit (`MultiStark.FixedIxvmKey`, `aggregation-v7-a`). -/
def ixvmAFixedAggrProgram : String := "aggregation-v7-a"

/-- Standalone `vk-b2m16` key name pinning the canonical Option 1A (`DOM_V7_VK_AUTH`)
`Hop 2.5` narrow-tiling Protocol `v7` verifying-key digest (`vk_auth_64`) for `aggregation-v7-a`. -/
def hop25Tiling2V7AKey : String := "hop25-tiling2-v7-a-vk64"

/-- Standalone `vk-b2m16` key name pinning the canonical Option 1A (`DOM_V7_VK_AUTH`)
`Hop 2.5` narrow-tiling Protocol `v7` verifying-key digest (`vk_auth_64`) for `aggregation-v7-c`. -/
def hop25Tiling2V7CKey : String := "hop25-tiling2-v7-c-vk64"

private def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

private def isLowerHex64 (s : String) : Bool :=
  s.length == 64 && s.all isLowerHexChar

private def isLowerHex128 (s : String) : Bool :=
  s.length == 128 && s.all isLowerHexChar

/-- The pins of a Pure Protocol `v7` pin file. Comments start with `#`; the `parameters` line
must state the Pure Protocol `v7` (`mla=4, lfp=8`) STARK parameters. Retired Protocol `v6`
`parameters log_blowup 2 num_queries 128`, `shrinker ...`, and `verifier`/`aggregation`/
`aggregation-a`/`aggregation-c` lines are rejected fail-closed. -/
def parse (text : String) : Except String (Array Pin) := do
  let mut pins : Array Pin := #[]
  let mut vkB2m16s : Array (String × String) := #[]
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
      if line == "parameters log_blowup 2 num_queries 128" then
        throw s!"Protocol v6 parameters line (`{line}`) was retired in Ix 0.6.0; expected `{parametersLine}`"
      unless line == parametersLine do
        throw s!"the pins were derived under `{line}`, not `{parametersLine}`"
      parameters := true
      continue
    if line.startsWith "vk-b2m16 " || line == "vk-b2m16" then
      match line.splitOn " " with
      | ["vk-b2m16", program, digest] =>
        if retiredV6Programs.contains program then
          throw s!"Protocol v6 vk-b2m16 pin for `{program}` was retired in Ix 0.6.0; use Pure v7 (`aggregation-v7*`)"
        unless isLowerHex128 digest && (Address.fromString digest).isSome do
          throw s!"malformed vk-b2m16 pin line `{line}`"
        if vkB2m16s.any (·.1 == program) then
          throw s!"vk-b2m16 for {program} is pinned twice"
        vkB2m16s := vkB2m16s.push (program, digest)
        continue
      | _ => throw s!"malformed vk-b2m16 pin line `{line}`"
    if line.startsWith "shrinker " || line == "shrinker" then
      throw "Protocol v6 Endpoint 1 `shrinker` pins (IXSTARK6 / Fp^3 BLAKE3) were retired in Ix 0.6.0; Pure v7 uses CertiWHIR / F9 00 / F9 02"
    if line.startsWith "binding " then
      if seenBinding then
        throw "binding proof is pinned twice"
      match line.splitOn " " with
      | ["binding", digest] =>
        unless isLowerHex128 digest && (Address.fromString digest).isSome do
          throw s!"malformed binding pin line `{line}`"
        seenBinding := true
        continue
      | _ => throw s!"malformed binding pin line `{line}`"
    if line.startsWith "binding-c " then
      if seenCompiledBinding then
        throw "compiled IxVM binding proof is pinned twice"
      match line.splitOn " " with
      | ["binding-c", digest] =>
        unless isLowerHex128 digest && (Address.fromString digest).isSome do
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
        if retiredV6Programs.contains program then
          throw s!"Protocol v6 program `{program}` was retired in Ix 0.6.0; use Pure v7 (`aggregation-v7`, `aggregation-v7-a`, `aggregation-v7-c`)"
        if program == compiledIxvmProgram || program == aggrV7Program ||
            program == compiledAggrProgram || program == ixvmAFixedAggrProgram ||
            program.startsWith "frontend-" then
          throw s!"malformed pin for {program}: missing entry index"
        pure (program, identity, key, (none : Option Nat))
      | [program, identity, key, entry] =>
        if retiredV6Programs.contains program then
          throw s!"Protocol v6 program `{program}` was retired in Ix 0.6.0; use Pure v7 (`aggregation-v7`, `aggregation-v7-a`, `aggregation-v7-c`)"
        match entry.toNat? with
        | some n => pure (program, identity, key, some n)
        | none => throw s!"malformed entry index for {program}"
      | _ => throw s!"malformed pin line `{line}`"
    unless isLowerHex64 identity && isLowerHex64 key do
      throw s!"malformed pin for {program}"
    if pins.any (·.program == program) then throw s!"{program} is pinned twice"
    pins := pins.push { program, identity, key, entry }
  unless parameters do throw "the pins do not state their STARK parameters"
  let v7StandaloneVkB2m16 : Array String := #[
    "ixvm-a-vk64", "ixvm-a-zk-vk64", "ixvm-a-zk",
    "ixvm-c-vk64", "ixvm-c-zk-vk64", "ixvm-c-zk",
    "aggregation-v7", "aggregation-v7-vk64", "aggregation-v7-vk-auth64", "aggregation-v7-zk-vk64", "aggregation-v7-zk",
    "aggregation-v7-a", "aggregation-v7-a-vk64", "aggregation-v7-a-vk-auth64", "aggregation-v7-a-zk-vk64", "aggregation-v7-a-zk",
    "aggregation-v7-c", "aggregation-v7-c-vk64", "aggregation-v7-c-vk-auth64", "aggregation-v7-c-zk-vk64", "aggregation-v7-c-zk",
    "hop25-tiling2-v7-a-vk64", "hop25-tiling2-v7-c-vk64",
    "frontend-parse-vk64", "frontend-parse-zk-vk64", "frontend-parse-zk",
    "frontend-elab-stx-vk64", "frontend-elab-stx-zk-vk64", "frontend-elab-stx-zk",
    "frontend-elab-vk64", "frontend-elab-zk-vk64", "frontend-elab-zk",
    "frontend-ixon-lite-vk64", "frontend-ixon-lite-zk-vk64", "frontend-ixon-lite-zk"
  ]
  for (prog, b2m16Hex) in vkB2m16s do
    if pins.any (·.program == prog) then
      pins := pins.map fun p =>
        if p.program == prog then { p with keyB2m16 := some b2m16Hex } else p
    else if v7StandaloneVkB2m16.contains prog then
      continue
    else
      throw s!"vk-b2m16 pins unknown program {prog}"
  -- Fail closed on stale Protocol v6 frontend pins lacking Pure v7 vk-b2m16 digests.
  for p in pins do
    if p.program.startsWith "frontend-" then
      unless p.keyB2m16.isSome &&
          vkB2m16s.any (·.1 == p.program ++ "-vk64") &&
          vkB2m16s.any (·.1 == p.program ++ "-zk-vk64") do
        throw s!"frontend pin `{p.program}` is missing Pure Protocol v7 vk-b2m16 triple ({p.program}, {p.program}-vk64, {p.program}-zk-vk64)"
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
        unless isLowerHex128 digest do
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

/-- Pinned Protocol `v7` & `v7-zk` verifying-key digests of a Pure `v7` program
(`vk-b2m16 <program>`, `vk-b2m16 <program>-vk64`, `vk-b2m16 <program>-zk-vk64`, and
optional full layout-9 `vk-b2m16 <program>-zk` in `tools/formal-aiur.keys`). -/
structure V7AggrPin where
  entry : Nat := 0
  vkB2m16 : String
  vkDigest64 : String
  zkVkDigest64 : String
  zkVkB2m16? : Option String := none
  deriving BEq, Inhabited

/-- Extract the optional pinned Protocol `v7` digests for `program` (`aggregation-v7`,
`aggregation-v7-a`, `aggregation-v7-c`, `ixvm-a`, or `ixvm-c`) from `tools/formal-aiur.keys`
text, after validating the whole file via `parse`. -/
def parseV7AggrPinFor (text program : String) : Except String (Option V7AggrPin) := do
  let pins ← parse text
  let entry := (pins.find? (·.program == program)).bind (·.entry) |>.getD 0
  let mut vkB2m16? : Option String := none
  let mut vkDigest64? : Option String := none
  let mut zkVkDigest64? : Option String := none
  let mut zkVkB2m16? : Option String := none
  let vk64Key := program ++ "-vk64"
  let zkVk64Key := program ++ "-zk-vk64"
  let zkVkKey := program ++ "-zk"
  for raw in text.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.startsWith "vk-b2m16 " then
      match line.splitOn " " with
      | ["vk-b2m16", k, digest] =>
        if k == program then vkB2m16? := some digest
        else if k == vk64Key then vkDigest64? := some digest
        else if k == zkVk64Key then zkVkDigest64? := some digest
        else if k == zkVkKey then zkVkB2m16? := some digest
      | _ => pure ()
  match vkB2m16?, vkDigest64?, zkVkDigest64? with
  | some b2m, some vk64, some zk64 =>
    return some { entry, vkB2m16 := b2m, vkDigest64 := vk64, zkVkDigest64 := zk64, zkVkB2m16? }
  | none, none, none => return none
  | _, _, _ =>
    throw s!"incomplete Protocol v7 {program} pin set in tools/formal-aiur.keys"

/-- Extract the optional pinned Protocol `v7` dynamic aggregator digests from `tools/formal-aiur.keys`
text, after validating the whole file via `parse`. -/
def parseV7AggrPin (text : String) : Except String (Option V7AggrPin) :=
  parseV7AggrPinFor text aggrV7Program

/-- The committed Protocol `v7` digests for `program` from `tools/formal-aiur.keys`. -/
def pinnedV7AggrFor (program : String) : IO V7AggrPin := do
  let some pin ← IO.ofExcept ((parseV7AggrPinFor Ix.FormalAiurKeys.text program).mapError
      fun e => s!"tools/formal-aiur.keys: {e}")
    | throw (IO.userError s!"tools/formal-aiur.keys pins no Protocol v7 {program} digests")
  return pin

/-- Extract an optional standalone `vk-b2m16 <key> <128-hex>` digest (such as
`hop25-tiling2-v7-a-vk64` or `hop25-tiling2-v7-c-vk64`) from `tools/formal-aiur.keys`
text, after validating the whole file via `parse`. -/
def parseStandaloneVkB2m16 (text key : String) : Except String (Option String) := do
  let _ ← parse text
  for raw in text.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.startsWith "vk-b2m16 " then
      match line.splitOn " " with
      | ["vk-b2m16", k, digest] =>
        if k == key then return some digest
      | _ => pure ()
  return none

/-- Look up an optional committed `Hop 2.5` narrow-tiling Option 1A `vk_auth_64` hex digest
(`hop25-tiling2-v7-a-vk64` / `hop25-tiling2-v7-c-vk64`) from `tools/formal-aiur.keys`. -/
def pinnedHop25Tiling2Vk64? (key : String) : IO (Option String) :=
  IO.ofExcept ((parseStandaloneVkB2m16 Ix.FormalAiurKeys.text key).mapError
    fun e => s!"tools/formal-aiur.keys: {e}")

/-- The committed Protocol `v7` dynamic recursive aggregator pin from `tools/formal-aiur.keys`. -/
def pinnedAggregationV7 : IO V7AggrPin :=
  pinnedV7AggrFor aggrV7Program

/-- Check that dense Protocol `v7` verifying-key bytes (`layout 8`) match the committed
`program` (`aggregation-v7` by default) `B2M16` digest in `tools/formal-aiur.keys`. -/
def checkAggregationV7Vk (vkBytes : ByteArray) (program : String := aggrV7Program) : IO V7AggrPin := do
  IO.ofExcept (Ix.Cert.V7.KeyValidate.validateV7KeyHeader vkBytes (allowZk := false))
  let pin ← pinnedV7AggrFor program
  let got := toString (Address.b2m16 vkBytes)
  unless got == pin.vkB2m16 do
    throw (IO.userError s!"the {program} verifying key B2M16 digest is not the pinned one: \
      tools/formal-aiur.keys pins {pin.vkB2m16}, derived {got}")
  let hdrVk64 := toString (Address.mk (vkBytes.extract 6 70))
  unless hdrVk64 == pin.vkDigest64 do
    throw (IO.userError s!"the {program} verifying key header vk_digest_64 {hdrVk64} does not match pinned {pin.vkDigest64}")
  return pin

/-- Minimum admissible trace log-height blinding lower bound for Protocol `v7-zk` (`extDegree = 5`),
matching `Cryptix.CertiFRI.Stark.minZkLogDegree numQueries 5 maxLogArity` and Rust
`multi_stark::p3_adapter::zk::min_zk_log_degree(numQueries, 5, maxLogArity)`:
enforces `numQueries * 2 ^ max maxLogArity 1 + 2 * 5 ≤ 2 ^ minLogDegree` (rejecting
`minLogDegree = 0..11` fail-closed at the pinned `q = 187, mla = 4` parameters). -/
def v7ZkMinLogDegreeOk (numQueries maxLogArity minLogDegree : Nat) : Bool :=
  let effLogArity := max maxLogArity 1
  let reqRows := numQueries * (1 <<< effLogArity) + 2 * 5
  decide (minLogDegree ≤ 31) && decide (reqRows ≤ (1 <<< minLogDegree))

theorem v7ZkMinLogDegreeOk_rejects_zero : v7ZkMinLogDegreeOk 187 4 0 = false := by decide
theorem v7ZkMinLogDegreeOk_rejects_eleven : v7ZkMinLogDegreeOk 187 4 11 = false := by decide
theorem v7ZkMinLogDegreeOk_accepts_twelve : v7ZkMinLogDegreeOk 187 4 12 = true := by decide

/-- Pin-validate dense Protocol `v7-zk` (`layout 9`) verifying-key bytes against
`tools/formal-aiur.keys` (`#1068` P0-1):
1. Validates full layout-9 header invariants (`extDeg=5`, `batching=1`, `CDHZ25` floor,
   `fixed_outer_shape=1`, `randomizer_width>=8`, `minLogDegree` upper bound).
2. Checks exact pinned Pure `v7` FRI parameters (`lb=3, cap=0, lfp=8, mla=4, q=187, cpow=0,
   qpow=28, pinning=1`), `randomizer_width == 8`, and the `minLogDegree` blinding lower bound
   (`v7ZkMinLogDegreeOk q mla minLogDegree`, rejecting `minLogDegree = 0..11` fail-closed)
   plus `minLogDegree ≤ 24` (`v7MaxLogDegree 3 true`).
3. Checks `zkVkBytes[6..70)` matches pinned `vk-b2m16 <program>-zk-vk64` (verified against
   circuits inside `V7PureVerifier.decodeV7ZkKey`).
4. When `vk-b2m16 <program>-zk` is pinned in `tools/formal-aiur.keys`, enforces exact
   full-key `B2M16(zkVkBytes)` equality (binding `prepCommit` and every header byte); when
   absent, refuses untrusted externally supplied `zkVkBytes` (`trustedFromSystem = false`)
   fail-closed so an attacker can never swap `prepCommit`. -/
def checkAggregationV7ZkVk (zkVkBytes : ByteArray) (program : String := aggrV7Program)
    (trustedFromSystem : Bool := false) : IO V7AggrPin := do
  IO.ofExcept (Ix.Cert.V7.KeyValidate.validateV7KeyHeader zkVkBytes (allowZk := true))
  let version := Ix.Cert.V7.KeyValidate.readU16LE zkVkBytes 0
  unless version == 9 do
    throw (IO.userError s!"expected Protocol v7-zk verifying key (layout 9) for {program}, got layout {version}")
  let lb := Ix.Cert.V7.KeyValidate.readU16LE zkVkBytes 70
  let cap := Ix.Cert.V7.KeyValidate.readU16LE zkVkBytes 72
  let lfp := Ix.Cert.V7.KeyValidate.readU16LE zkVkBytes 74
  let mla := Ix.Cert.V7.KeyValidate.readU16LE zkVkBytes 76
  let q := Ix.Cert.V7.KeyValidate.readU16LE zkVkBytes 78
  let cpow := Ix.Cert.V7.KeyValidate.readU16LE zkVkBytes 80
  let qpow := Ix.Cert.V7.KeyValidate.readU16LE zkVkBytes 82
  let pinning := Ix.Cert.V7.KeyValidate.readU16LE zkVkBytes 84
  let randW := Ix.Cert.V7.KeyValidate.readU16LE zkVkBytes 88
  let minLogDegree := Ix.Cert.V7.KeyValidate.readU16LE zkVkBytes 90
  unless lb == 3 && cap == 0 && lfp == 8 && mla == 4 && q == 187 && cpow == 0 &&
      qpow == 28 && pinning == 1 && randW == 8 do
    throw (IO.userError s!"Protocol v7-zk verifying key for {program} has off-pin parameters \
      (lb={lb}, cap={cap}, lfp={lfp}, mla={mla}, q={q}, cpow={cpow}, qpow={qpow}, \
      pinning={pinning}, randomizerW={randW})")
  unless v7ZkMinLogDegreeOk q mla minLogDegree && minLogDegree ≤ 24 do
    let reqRows := q * (1 <<< max mla 1) + 2 * 5
    throw (IO.userError s!"Protocol v7-zk verifying key for {program} has invalid \
      minLogDegree={minLogDegree} (need {reqRows} <= 2^minLogDegree and minLogDegree <= 24)")
  let pin ← pinnedV7AggrFor program
  let hdrVk64 := toString (Address.mk (zkVkBytes.extract 6 70))
  unless hdrVk64 == pin.zkVkDigest64 do
    throw (IO.userError s!"the {program} v7-zk verifying key digest {hdrVk64} is not the pinned one: \
      tools/formal-aiur.keys pins {pin.zkVkDigest64}")
  match pin.zkVkB2m16? with
  | some wantB2m =>
    let gotB2m := toString (Address.b2m16 zkVkBytes)
    unless gotB2m == wantB2m do
      throw (IO.userError s!"the {program} v7-zk verifying key B2M16 digest is not the pinned one: \
        tools/formal-aiur.keys pins {wantB2m}, derived {gotB2m}")
  | none =>
    unless trustedFromSystem do
      throw (IO.userError s!"tools/formal-aiur.keys pins no full `vk-b2m16 {program}-zk` digest; \
        refusing untrusted externally supplied layout-9 verifying key (derive from pinned artifact \
        or commit `vk-b2m16 {program}-zk`)")
  return pin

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

/-- The 32-byte BLAKE3 digest of verifying-key / `.ixa` / `.pin.json` bytes,
as `tools/formal-aiur.keys` and `crates/ixvm/src/pin.rs` (`aiur::artifact::Digest`) state it. -/
def keyDigest (key : ByteArray) : String :=
  hexOfBytes (AddressV05.blake3 key).hash

/-- The 64-byte `B2M16` digest of verifying-key bytes (128 lowercase hex),
matching `MultiStark::ix_aggr`, `Aggr.allowedBlob`, and `vk-b2m16` lines in
`tools/formal-aiur.keys`. -/
def keyDigestB2m16 (key : ByteArray) : String :=
  toString (Address.b2m16 key)

/-- Extract the required 64-byte `B2M16` verifying-key digest from a `Pin`. -/
def requirePinB2m16 (pin : Pin) : IO Address := do
  let some hex := pin.keyB2m16
    | throw (IO.userError s!"tools/formal-aiur.keys pins no vk-b2m16 digest for {pin.program}")
  let some addr := Address.fromString hex
    | throw (IO.userError s!"malformed {pin.program} vk-b2m16 pin")
  return addr

/-- Check the optional (mandatory when pinned) 64-byte `B2M16` digest of `key` against `pin`. -/
private def checkPinB2m16 (pin : Pin) (key : ByteArray) : IO Unit := do
  if let some want := pin.keyB2m16 then
    let got := keyDigestB2m16 key
    unless got == want do
      throw (IO.userError s!"the {pin.program} verifying key B2M16 digest is not the pinned one: \
        tools/formal-aiur.keys pins {want}, derived {got}")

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
def checkCompiledIxvmPin (pin : Pin) (artifactDigest : AddressV05) (key : ByteArray) (index : Nat) :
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
  checkPinB2m16 pin key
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
def checkCompiledIxvm (artifactDigest : AddressV05) (key : ByteArray) (index : Nat)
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
    (artifactDigest : AddressV05) (key : ByteArray) (index : Nat) : IO Unit := do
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
def checkCompiledFrontend (program : String) (artifactDigest : AddressV05) (key : ByteArray)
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
verifying key (checking both 32-byte BLAKE3 and, when pinned, 64-byte `B2M16`). -/
def check (program : String) (key : ByteArray) : IO Unit := do
  let pin ← pinned program
  let derived := keyDigest key
  unless derived == pin.key do
    throw (IO.userError s!"the {program} verifying key is not the pinned one: \
      tools/formal-aiur.keys pins {pin.key}, the loaded program derives {derived}. \
      Proofs are accepted only against the pinned circuits.")
  checkPinB2m16 pin key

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

/-- The 144-byte `B2M16` identity blob aggregate proofs commit to, built from the pinned
IxVM and aggregation `vk-b2m16` digests and entry indices. The derived keys and
entry indices must be the pinned ones, and the blob they give must equal `Aggr.allowedBlob`. -/
def pinnedAllowed (ixvmKey : ByteArray) (ixvmIndex : Nat) (aggrKey : ByteArray)
    (aggrIndex : Nat) : IO ByteArray := do
  check ixvmAProgram ixvmKey
  check aggrV7Program aggrKey
  checkEntry ixvmAProgram ixvmIndex
  checkEntry aggrV7Program aggrIndex
  let ixvmAddr ← requirePinB2m16 (← pinned ixvmAProgram)
  let aggrAddr ← requirePinB2m16 (← pinned aggrV7Program)
  let allowed := Aggr.allowedOfDigests ixvmAddr.hash ixvmIndex aggrAddr.hash aggrIndex
  unless allowed == Aggr.allowedBlob ixvmKey ixvmIndex aggrKey aggrIndex do
    throw (IO.userError "the aggregate identity blob differs from the pinned keys'")
  return allowed

/-- The 144-byte `B2M16` identity blob aggregate proofs commit to, built from the pinned IxVM-A
`vk-b2m16` digest and entry index in `tools/formal-aiur.keys` and the loaded
aggregation key and entry index (which are checked against their pins). Produces
the exact same digest-bound identity blob as `pinnedAllowed` without loading or
compiling the full IxVM-A STARK system. -/
def pinnedAllowedForAggr (aggrKey : ByteArray) (aggrIndex : Nat) : IO ByteArray := do
  check aggrV7Program aggrKey
  checkEntry aggrV7Program aggrIndex
  let ixvmPin ← pinned ixvmAProgram
  let some ixvmIndex := ixvmPin.entry
    | throw (IO.userError s!"tools/formal-aiur.keys pins no entry index for {ixvmAProgram}")
  let ixvmDigest ← requirePinB2m16 ixvmPin
  let aggrDigest ← requirePinB2m16 (← pinned aggrV7Program)
  let aggrActual := (Address.b2m16 aggrKey).hash
  unless aggrDigest.hash == aggrActual do
    throw (IO.userError "the aggregation key B2M16 digest differs from the pinned key's")
  return Aggr.allowedOfDigests ixvmDigest.hash ixvmIndex aggrActual aggrIndex

/-- Explicit alias for the IxVM-A aggregate identity blob (`pinnedAllowed`). -/
def pinnedAllowedIxvmA (ixvmKey : ByteArray) (ixvmIndex : Nat) (aggrKey : ByteArray)
    (aggrIndex : Nat) : IO ByteArray :=
  pinnedAllowed ixvmKey ixvmIndex aggrKey aggrIndex

/-- Explicit alias for the verification-only IxVM-A aggregate identity blob
(`pinnedAllowedForAggr`). -/
def pinnedAllowedForIxvmAAggr (aggrKey : ByteArray) (aggrIndex : Nat) : IO ByteArray :=
  pinnedAllowedForAggr aggrKey aggrIndex

/-- The committed 144-byte `B2M16` IxVM-A aggregate identity blob computed purely from
`tools/formal-aiur.keys` (`ixvm-a` + `aggregation-v7`), or `none` if either pin is absent. -/
def pinnedIxvmAAllowedBlob? : IO (Option ByteArray) := do
  let some ixvmPin ← pinned? ixvmAProgram | return none
  let some aggrPin ← pinned? aggrV7Program | return none
  let some ixvmIndex := ixvmPin.entry | return none
  let some aggrIndex := aggrPin.entry | return none
  let some ixvmDigest := ixvmPin.keyB2m16 >>= Address.fromString | return none
  let some aggrDigest := aggrPin.keyB2m16 >>= Address.fromString | return none
  return some (Aggr.allowedOfDigests ixvmDigest.hash ixvmIndex aggrDigest.hash aggrIndex)

/-- The committed 144-byte `B2M16` compiled-IxVM (`IxVM-C`) aggregate identity blob computed purely
from `tools/formal-aiur.keys` (`ixvm-c` + `aggregation-v7`), or `none` if either pin is absent. -/
def pinnedCompiledAllowedBlob? : IO (Option ByteArray) := do
  let some ixvmPin ← pinned? compiledIxvmProgram | return none
  let some aggrPin ← pinned? aggrV7Program | return none
  let some ixvmIndex := ixvmPin.entry | return none
  let some aggrIndex := aggrPin.entry | return none
  let some ixvmDigest := ixvmPin.keyB2m16 >>= Address.fromString | return none
  let some aggrDigest := aggrPin.keyB2m16 >>= Address.fromString | return none
  return some (Aggr.allowedOfDigests ixvmDigest.hash ixvmIndex aggrDigest.hash aggrIndex)

/-- The committed 144-byte `B2M16` compiled-IxVM (`IxVM-C`) fixed-`kind = 0` (`MultiStark.FixedIxvmKey`)
aggregate identity blob computed purely from `tools/formal-aiur.keys` (`ixvm-c` +
`aggregation-c`), or `none` if either pin is absent. -/
def pinnedCompiledFixedAllowedBlob? : IO (Option ByteArray) := do
  let some ixvmPin ← pinned? compiledIxvmProgram | return none
  let some aggrPin ← pinned? compiledAggrProgram | return none
  let some ixvmIndex := ixvmPin.entry | return none
  let some aggrIndex := aggrPin.entry | return none
  let some ixvmDigest := ixvmPin.keyB2m16 >>= Address.fromString | return none
  let some aggrDigest := aggrPin.keyB2m16 >>= Address.fromString | return none
  return some (Aggr.allowedOfDigests ixvmDigest.hash ixvmIndex aggrDigest.hash aggrIndex)

/-- The committed 144-byte `B2M16` `IxVM-A` fixed-`kind = 0` (`MultiStark.FixedIxvmKey`) aggregate
identity blob computed purely from `tools/formal-aiur.keys` (`ixvm-a` +
`aggregation-a`), or `none` if either pin is absent. -/
def pinnedIxvmAFixedAllowedBlob? : IO (Option ByteArray) := do
  let some ixvmPin ← pinned? ixvmAProgram | return none
  let some aggrPin ← pinned? ixvmAFixedAggrProgram | return none
  let some ixvmIndex := ixvmPin.entry | return none
  let some aggrIndex := aggrPin.entry | return none
  let some ixvmDigest := ixvmPin.keyB2m16 >>= Address.fromString | return none
  let some aggrDigest := aggrPin.keyB2m16 >>= Address.fromString | return none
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
  checkPinB2m16 pin aggrKey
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
  checkPinB2m16 pin aggrKey
  let some entry := pin.entry
    | throw (IO.userError s!"tools/formal-aiur.keys pins no entry index for {ixvmAFixedAggrProgram}")
  unless aggrIndex == entry do
    throw (IO.userError s!"the {ixvmAFixedAggrProgram} entry function index is not the pinned one: \
      tools/formal-aiur.keys pins {entry}, loaded artifact derives {aggrIndex}. \
      Proofs are accepted only for the pinned entry function.")

/-- Verification-only 144-byte `B2M16` identity blob for the committed default compiled IxVM
(`ixvm-c`): reads the committed `ixvm-c` `vk-b2m16` digest and entry index from
`tools/formal-aiur.keys` without loading or compiling the full compiled IxVM STARK system,
and checks `(aggrKey, aggrIndex)` against the pinned `aggregation` entry. -/
def pinnedAllowedForCommittedCompiledIxvmAggr (aggrKey : ByteArray) (aggrIndex : Nat)
    (committedPinOverride? : Option (Option Pin) := none) : IO ByteArray := do
  check aggrV7Program aggrKey
  checkEntry aggrV7Program aggrIndex
  let ixvmPin ← match committedPinOverride? with
    | some (some pin) => pure pin
    | some none =>
      throw (IO.userError s!"tools/formal-aiur.keys pins no {compiledIxvmProgram} program")
    | none => pinned compiledIxvmProgram
  let some ixvmIndex := ixvmPin.entry
    | throw (IO.userError s!"tools/formal-aiur.keys pins no entry index for {compiledIxvmProgram}")
  let ixvmDigest ← requirePinB2m16 ixvmPin
  let aggrDigest ← requirePinB2m16 (← pinned aggrV7Program)
  let aggrActual := (Address.b2m16 aggrKey).hash
  unless aggrDigest.hash == aggrActual do
    throw (IO.userError "the aggregation key B2M16 digest differs from the pinned key's")
  return Aggr.allowedOfDigests ixvmDigest.hash ixvmIndex aggrActual aggrIndex

/-- Pure-Lean zero-FFI verification 144-byte `B2M16` identity blob for the committed default
compiled IxVM (`ixvm-c`) paired with a pinned `aggregation-c` (`MultiStark.FixedIxvmKey`)
verifying key (`--aggr-vk` without `.ixa`): enforces both `ixvm-c` and `aggregation-c` pins in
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
  let ixvmDigest ← requirePinB2m16 ixvmPin
  let aggrDigest ← requirePinB2m16 aggrPin
  let aggrActual := (Address.b2m16 aggrKey).hash
  unless aggrDigest.hash == aggrActual do
    throw (IO.userError s!"the {compiledAggrProgram} key B2M16 digest differs from the pinned key's")
  return Aggr.allowedOfDigests ixvmDigest.hash ixvmIndex aggrActual aggrIndex

/-- Verification-only fixed-`kind = 0` 144-byte `B2M16` identity blob for the committed default
compiled IxVM (`ixvm-c`): reads the committed `ixvm-c` `vk-b2m16` digest and entry index from
`tools/formal-aiur.keys` without loading the full compiled IxVM STARK system, requires
`bakedIxvmDigest` to equal it, and (when `aggregation-c` is pinned in `tools/formal-aiur.keys`)
enforces that `(aggrKey, aggrIndex)` matches the pinned `aggregation-c` key and entry index
fail-closed. -/
def pinnedAllowedForCommittedCompiledFixedIxvmAggr (aggrKey : ByteArray) (aggrIndex : Nat)
    (bakedIxvmDigest : Option ByteArray)
    (committedPinOverride? : Option (Option Pin) := none)
    (committedAggrPinOverride? : Option (Option Pin) := none) : IO ByteArray := do
  let ixvmPin ← match committedPinOverride? with
    | some (some pin) => pure pin
    | some none =>
      throw (IO.userError s!"tools/formal-aiur.keys pins no {compiledIxvmProgram} program")
    | none => pinned compiledIxvmProgram
  let some ixvmIndex := ixvmPin.entry
    | throw (IO.userError s!"tools/formal-aiur.keys pins no entry index for {compiledIxvmProgram}")
  let ixvmDigest ← requirePinB2m16 ixvmPin
  let some baked := bakedIxvmDigest
    | throw (IO.userError "fixed-IxVM-VK mode requested, but the loaded aggregation artifact does not carry FixedIxvmKey")
  unless baked == ixvmDigest.hash do
    throw (IO.userError s!"fixed-IxVM-VK aggregation artifact pins IxVM VK B2M16 digest {hexOfBytes baked}, \
      but tools/formal-aiur.keys pins {compiledIxvmProgram} {ixvmDigest}")
  let aggrPin? ← match committedAggrPinOverride? with
    | some ov => pure ov
    | none => pinned? compiledAggrProgram
  if let some aggrPin := aggrPin? then
    checkCompiledAggrPin aggrPin aggrKey aggrIndex
  return Aggr.allowedOfDigests ixvmDigest.hash ixvmIndex (Address.b2m16 aggrKey).hash aggrIndex

/-- Pure-Lean zero-FFI verification 144-byte `B2M16` identity blob for `IxVM-A` (`ixvm-a`) paired
with a pinned `aggregation-a` (`MultiStark.FixedIxvmKey`) verifying key (`--aggr-vk` without
`.ixa`): enforces both `ixvm-a` and `aggregation-a` pins in `tools/formal-aiur.keys` fail-closed. -/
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
  let ixvmDigest ← requirePinB2m16 ixvmPin
  let aggrDigest ← requirePinB2m16 aggrPin
  let aggrActual := (Address.b2m16 aggrKey).hash
  unless aggrDigest.hash == aggrActual do
    throw (IO.userError s!"the {ixvmAFixedAggrProgram} key B2M16 digest differs from the pinned key's")
  return Aggr.allowedOfDigests ixvmDigest.hash ixvmIndex aggrActual aggrIndex

/-- The 144-byte `B2M16` identity blob aggregate proofs commit to when using a fixed-`kind = 0`
IxVM verifying-key aggregation artifact (`MultiStark.FixedIxvmKey`). Checks
`ixvmKey` and `ixvmIndex` against `tools/formal-aiur.keys`, requires the
loaded aggregation program's baked-in `FixedIxvmKey` B2M16 digest (`bakedIxvmDigest`)
to equal the pinned IxVM verifying-key B2M16 digest, and (when `aggregation-a` is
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
  let ixvmActual := (Address.b2m16 ixvmKey).hash
  unless baked == ixvmActual do
    throw (IO.userError s!"fixed-IxVM-VK aggregation artifact pins IxVM VK B2M16 digest {hexOfBytes baked}, \
      but the pinned IxVM verifying key derives {hexOfBytes ixvmActual}")
  let ixvmPinned ← requirePinB2m16 (← pinned ixvmAProgram)
  unless ixvmPinned.hash == ixvmActual do
    throw (IO.userError "the IxVM key B2M16 digest differs from the pinned key's")
  let aggrPin? ← match committedAggrPinOverride? with
    | some ov => pure ov
    | none => pinned? ixvmAFixedAggrProgram
  if let some aggrPin := aggrPin? then
    checkIxvmAFixedAggrPin aggrPin aggrKey aggrIndex
  let allowed := Aggr.allowedOfDigests ixvmPinned.hash ixvmIndex (Address.b2m16 aggrKey).hash aggrIndex
  unless allowed == Aggr.allowedBlob ixvmKey ixvmIndex aggrKey aggrIndex do
    throw (IO.userError "the fixed-IxVM-VK aggregate identity blob differs from the derived keys'")
  return allowed

/-- Verification-only counterpart of `pinnedAllowedFixedIxvm`: reads the pinned
IxVM-A `vk-b2m16` digest and entry index from `tools/formal-aiur.keys` without loading
the full IxVM-A STARK system, requires `bakedIxvmDigest` to equal the pinned
IxVM-A `vk-b2m16` digest, and (when `aggregation-a` is pinned in `tools/formal-aiur.keys`)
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
  let ixvmDigest ← requirePinB2m16 ixvmPin
  let some baked := bakedIxvmDigest
    | throw (IO.userError "fixed-IxVM-VK mode requested, but the loaded aggregation artifact does not carry FixedIxvmKey")
  unless baked == ixvmDigest.hash do
    throw (IO.userError s!"fixed-IxVM-VK aggregation artifact pins IxVM VK B2M16 digest {hexOfBytes baked}, \
      but tools/formal-aiur.keys pins {ixvmDigest}")
  let aggrPin? ← match committedAggrPinOverride? with
    | some ov => pure ov
    | none => pinned? ixvmAFixedAggrProgram
  if let some aggrPin := aggrPin? then
    checkIxvmAFixedAggrPin aggrPin aggrKey aggrIndex
  return Aggr.allowedOfDigests ixvmDigest.hash ixvmIndex (Address.b2m16 aggrKey).hash aggrIndex

/-- The 144-byte `B2M16` identity blob compiled-IxVM aggregate proofs commit to, built from a
pin-checked compiled IxVM verifying key and entry index (`checkCompiledIxvm`)
and the pinned `aggregation` verifying key and entry index in
`tools/formal-aiur.keys` (`check "aggregation"`, `checkEntry "aggregation"`).
Fails closed unless an authoritative trust anchor (`ixvm-c` in
`tools/formal-aiur.keys`, `explicitPkgDigest?`, or `explicitVkDigest?`) is
active or `allowDevKeys = true`, and every supplied pin agrees. -/
def pinnedAllowedCompiledIxvm (artifactDigest : AddressV05) (ixvmKey : ByteArray)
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
  check aggrV7Program aggrKey
  checkEntry aggrV7Program aggrIndex
  let aggrDigest ← requirePinB2m16 (← pinned aggrV7Program)
  let aggrActual := (Address.b2m16 aggrKey).hash
  unless aggrDigest.hash == aggrActual do
    throw (IO.userError "the aggregation key B2M16 digest differs from the pinned key's")
  let ixvmActual := (Address.b2m16 ixvmKey).hash
  let allowed := Aggr.allowedOfDigests ixvmActual ixvmIndex aggrDigest.hash aggrIndex
  unless allowed == Aggr.allowedBlob ixvmKey ixvmIndex aggrKey aggrIndex do
    throw (IO.userError "the compiled-IxVM aggregate identity blob differs from the derived keys'")
  return allowed

/-- Pure-Lean / verification-only 144-byte `B2M16` compiled-IxVM aggregate identity blob: checks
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
  check aggrV7Program aggrKey
  checkEntry aggrV7Program aggrIndex
  let aggrDigest ← requirePinB2m16 (← pinned aggrV7Program)
  let aggrActual := (Address.b2m16 aggrKey).hash
  unless aggrDigest.hash == aggrActual do
    throw (IO.userError "the aggregation key B2M16 digest differs from the pinned key's")
  let ixvmActual := (Address.b2m16 ixvmKey).hash
  let allowed := Aggr.allowedOfDigests ixvmActual ixvmIndex aggrDigest.hash aggrIndex
  unless allowed == Aggr.allowedBlob ixvmKey ixvmIndex aggrKey aggrIndex do
    throw (IO.userError "the compiled-IxVM aggregate identity blob differs from the derived keys'")
  return allowed

/-- The 144-byte `B2M16` identity blob aggregate proofs commit to when using a fixed-`kind = 0`
compiled-IxVM verifying-key aggregation artifact (`MultiStark.FixedIxvmKey`).
Checks the compiled IxVM verifying key and entry index via `checkCompiledIxvm`
(when `artifactDigest? = some d`) or `checkCompiledIxvmVk` (when
`artifactDigest? = none`), requires `bakedIxvmDigest` to be present and equal
`(Address.b2m16 ixvmKey).hash` (`hexOfBytes baked == keyDigestB2m16 ixvmKey`,
fail-closed), and builds the 144-byte `Aggr.allowedBlob`. -/
def pinnedAllowedForCompiledFixedIxvmAggr (ixvmKey : ByteArray) (ixvmIndex : Nat)
    (aggrKey : ByteArray) (aggrIndex : Nat) (bakedIxvmDigest : Option ByteArray)
    (artifactDigest? : Option AddressV05 := none)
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
  let ixvmActual := (Address.b2m16 ixvmKey).hash
  unless baked == ixvmActual && hexOfBytes baked == keyDigestB2m16 ixvmKey do
    throw (IO.userError s!"fixed-IxVM-VK aggregation artifact pins IxVM VK B2M16 digest {hexOfBytes baked}, \
      but the compiled IxVM verifying key derives {keyDigestB2m16 ixvmKey}")
  if !allowDevKeys then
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
  let allowed := Aggr.allowedOfDigests ixvmActual ixvmIndex (Address.b2m16 aggrKey).hash aggrIndex
  unless allowed == Aggr.allowedBlob ixvmKey ixvmIndex aggrKey aggrIndex do
    throw (IO.userError "the fixed-IxVM-VK compiled-IxVM aggregate identity blob differs from the derived keys'")
  return allowed

/-- A pin file stating `pins`, the shrinker pin lines `shrinker` (each
ending in a newline), an optional `binding <digest>` line when `binding`
is `some digest`, an optional `binding-c <digest>` line when `compiledBinding`
is `some digest`, and an optional `ixvm-c-pin <digest>` line when
`compiledPinDigest` is `some digest`. When all optional digests are `none`,
the rendered bytes are identical to a pin file without those lines. -/
def render (pins : Array Pin) (shrinker : String := "") (binding : Option String := none)
    (compiledPinDigest : Option String := none) (compiledBinding : Option String := none) : String :=
  let header := [
    "# Pinned identities and verifying keys of the certified Pure Protocol v7 formal Aiur programs.",
    "#",
    "# Protocol v6 (Fp^3 + 32 B BLAKE3 STARKs, `verifier`, `aggregation`, `aggregation-a`,",
    "# `aggregation-c`, and `shrinker` lines) was retired in Ix 0.6.0. Pure Protocol v7",
    "# (Fp^5 + BLAKE2b-512 128-bit PQ QROM, `mla=4, lfp=8` contractive CDHZ25 recursion +",
    "# FixedIxvmKeyV7 + < 500 KiB CertiWHIR ZK) is the sole active STARK protocol.",
    "#",
    "# Each program line: program, program identity (BLAKE3 digest of its compiled .ixa",
    "# artifact), BLAKE3 digest of its Pure v7 verifying key under the parameters below,",
    "# and entry function index. Each `vk-b2m16` line carries the 64-byte BLAKE2b-512",
    "# (`B2M16`) digest of the verifying key bytes (plus `*-vk64`, `*-zk-vk64`, and `*-zk`",
    "# domain-separated header/full digests for transparent `v7` and hiding `v7-zk`).",
    parametersLine]
  let line (p : Pin) : String :=
    match p.entry with
    | some entry => s!"{p.program} {p.identity} {p.key} {entry}"
    | none => s!"{p.program} {p.identity} {p.key}"
  let b2m16Lines : List String := pins.toList.filterMap fun p =>
    p.keyB2m16.map fun h => s!"vk-b2m16 {p.program} {h}"
  let bindingLine := match binding with
    | some digest => s!"binding {digest}\n"
    | none => ""
  let compiledBindingLine := match compiledBinding with
    | some digest => s!"binding-c {digest}\n"
    | none => ""
  let compiledPinLine := match compiledPinDigest with
    | some digest => s!"ixvm-c-pin {digest}\n"
    | none => ""
  "\n".intercalate (header ++ (pins.map line).toList ++ b2m16Lines) ++ "\n" ++ shrinker ++
    bindingLine ++ compiledBindingLine ++ compiledPinLine

end Ix.Cli.FormalKeys
