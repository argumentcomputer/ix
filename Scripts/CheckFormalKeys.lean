import Lean

/-! # Verifying-key gate (`Scripts/CheckFormalKeys.lean`)

Fails when the certified formal Aiur programs' keys differ from the committed pins
in `tools/formal-aiur.keys`. Replaces `tools/check-formal-keys.sh`.

## What it protects

`tools/formal-aiur.keys` pins, for the IxVM (`ixvm-c` compiled default and `ixvm` Aiur-authored IxVM-A),
recursive verifier (`verifier`), and aggregation (`aggregation`) programs, the program
identity (the content digest of the compiled artifact) and the BLAKE3 digest of the
verifying key under the default STARK parameters (plus an optional `ixvm-c-pin` line pinning
the BLAKE3 digest of `tools/ixvm-c.pin.json` and an optional `binding` line pinning
the default role-table binding proof digest). `ix verify` and the aggregate acceptance
check (`Ix.Cli.FormalAggregate.context`, `accept`) embed the pins and reject keys that
differ, and aggregate proofs commit to the pinned IxVM and aggregation keys. The file also
pins the Endpoint 1 STARK shrinker's `IXSTARK6\0` v3 verifying keys (`shrinker` lines, one
per admitted mode, outer FRI profile, hop count `1..=8`, and lowering), which
`ix compress --stark[-zk]` and `ix verify` require unless `--dev-keys` is given. `lake exe formal-keys`
(`Tests/FormalKeys.lean`) derives the pin file from the checkout's programs,
compiling any missing from the compiled-program cache, and this script compares
it with the committed file, requires a valid `ixvm-c` pin matching `tools/ixvm-c.pin.json`
(and any committed `ixvm-c-pin` digest), and enforces Lean↔Rust verifying-key parity via
`Tests/Ix/KeyParity.lean` (`key-parity pins` and, when `IX_IXVM_COMPILED_ARTIFACT` or a cached
`ixvm-c.ixa` is present, `key-parity ixa`). Deriving the shrinker keys builds the outer STARK
system of each profile (including the preprocessed commitments of its fixed
tables) on the CPU, without proving.

## Updating the pins

A mismatch means the compiled circuits or programs changed. Do not update the
pins merely to make this script pass: review the change, then commit the new
pins on their own, stating why the circuits changed. Regenerate them with:

```sh
lake env lean --run Scripts/CheckFormalKeys.lean --update
```

`--update` writes the pin file only after the keys Lean computes match the new pins
(`key-parity pins` on a temporary copy); otherwise the committed file is left unchanged.

Usage:
  `lake env lean --run Scripts/CheckFormalKeys.lean [--check | --update | --self-test | --help] [--binding-proof <64-hex>]`
-/

namespace CheckFormalKeys

open System

def pinRelPath : FilePath := "tools" / "formal-aiur.keys"
def compiledPinRelPath : FilePath := "tools" / "ixvm-c.pin.json"
def minCompiledFuelErase : Nat := 2 ^ 55
def maxCompiledRowCap : Nat := 2 ^ 39

def usage : String :=
  "usage: lake env lean --run Scripts/CheckFormalKeys.lean [--check | --update | --self-test | --help] [--binding-proof <64-hex>]\n\n" ++
  "Verifying-key gate comparing `lake exe formal-keys` output against `tools/formal-aiur.keys`.\n" ++
  "Supports an optional pinned `binding <64-hex>` line for the default-table binding proof."

inductive Mode where
  | check
  | update
  | selfTest
  | help
  deriving BEq, Repr

structure Options where
  mode : Mode := .check
  bindingDigest? : Option String := none
  deriving BEq, Repr

private def isHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

def isHex64 (s : String) : Bool :=
  s.length == 64 && s.toList.all isHexChar

def parseOptions (args : List String) : Except String Options := go args none none
where
  go : List String → Option Mode → Option String → Except String Options
    | [], mode?, binding? => .ok { mode := mode?.getD .check, bindingDigest? := binding? }
    | "--check" :: rest, none, binding? => go rest (some .check) binding?
    | "--update" :: rest, none, binding? => go rest (some .update) binding?
    | "--self-test" :: rest, none, binding? => go rest (some .selfTest) binding?
    | "--help" :: rest, none, binding? | "-h" :: rest, none, binding? =>
      go rest (some .help) binding?
    | "--binding-proof" :: digest :: rest, mode?, none =>
      if isHex64 digest then
        go rest mode? (some digest.toLower)
      else
        .error s!"--binding-proof expects a 64-character hex digest, got '{digest}'"
    | "--binding-proof" :: [], _, _ =>
      .error "--binding-proof requires a 64-character hex digest"
    | "--binding-proof" :: _ :: _, _, some _ =>
      .error "--binding-proof specified more than once"
    | other, _, _ => .error s!"unexpected arguments: {" ".intercalate other}"

def parseArgs (args : List String) : Except String Mode :=
  (parseOptions args).map (·.mode)

/-- Extract and validate the optional `binding <64-hex>` line from a pin file,
returning `(bodyWithoutBinding, bindingDigest?)`. Refuses malformed or duplicate
`binding` lines. -/
def splitBindingLine (text : String) : Except String (String × Option String) := do
  let mut kept : Array String := #[]
  let mut found : Option String := none
  for raw in text.splitOn "\n" do
    let trimmed := raw.trimAscii.toString
    if trimmed.startsWith "binding " || trimmed == "binding" then
      if found.isSome then
        throw "binding proof is pinned twice"
      match trimmed.splitOn " " with
      | ["binding", digest] =>
        unless isHex64 digest do
          throw s!"malformed binding pin line `{trimmed}`"
        found := some digest.toLower
      | _ => throw s!"malformed binding pin line `{trimmed}`"
    else
      kept := kept.push raw
  return ("\n".intercalate kept.toList, found)

/-- Attach an optional `binding <64-hex>` line to rendered pin-file text. -/
def withBindingLine (text : String) (binding? : Option String) : String :=
  match binding? with
  | none => text
  | some digest =>
    let base := if text.endsWith "\n" then text else text ++ "\n"
    base ++ s!"binding {digest}\n"

/-- Find the repository root from `dir` by walking up to `lakefile.lean`. -/
partial def findRepoRoot (dir : FilePath) : IO FilePath := do
  if ← (dir / "lakefile.lean").pathExists then
    return dir
  match dir.parent with
  | some parent =>
    if parent == dir then
      throw <| IO.userError "could not locate repository root (lakefile.lean)"
    findRepoRoot parent
  | none =>
    throw <| IO.userError "could not locate repository root (lakefile.lean)"

/-- Render a concise line-by-line diff between committed and derived pin texts. -/
def formatLineDiff (committed actual : String) : String := Id.run do
  let oldLines := (committed.splitOn "\n").toArray
  let newLines := (actual.splitOn "\n").toArray
  let n := max oldLines.size newLines.size
  let mut out : Array String := #[]
  for i in [:n] do
    let a := oldLines[i]?
    let b := newLines[i]?
    if a != b then
      if let some l := a then
        out := out.push s!"- (line {i + 1}) {l}"
      if let some l := b then
        out := out.push s!"+ (line {i + 1}) {l}"
  return "\n".intercalate out.toList

def ensure (cond : Bool) (msg : String) : IO Unit :=
  unless cond do throw <| IO.userError msg

/-- Environment overrides that must never leak into `formal-keys` derivation
(a developer shell with custom `IX_*_ARTIFACT` or `IX_FORMAL_KEYS` overrides
would otherwise poison `tools/formal-aiur.keys`). -/
def scrubbedEnvVars : Array String := #[
  "IX_AIUR_ARTIFACT",
  "IX_AIUR_ARTIFACT_DIGEST",
  "IX_VERIFIER_ARTIFACT",
  "IX_VERIFIER_ARTIFACT_DIGEST",
  "IX_AGGR_ARTIFACT",
  "IX_AGGR_ARTIFACT_DIGEST",
  "IX_AGGR_FIXED_IXVM_VK",
  "IX_FORMAL_KEYS",
  "IX_IXVM_COMPILED",
  "IX_IXVM_COMPILED_ARTIFACT",
  "IX_IXVM_COMPILED_PIN",
  "IX_IXVM_COMPILED_PIN_DIGEST",
  "IX_IXVM_COMPILED_DIGEST",
  "IX_IXVM_COMPILED_VK_DIGEST",
  "IX_AIUR_PIN",
  "IX_AIUR_ADVICE"
]

private def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

private def isLowerHex64 (s : String) : Bool :=
  s.length == 64 && s.all isLowerHexChar

/-- Parsed required `ixvm-c` pin entry from `tools/formal-aiur.keys`:
`ixvm-c <64-lower-hex-package-blake3> <64-lower-hex-vk-blake3> <entry-nat>`. -/
structure CompiledIxvmKeyPin where
  identity : String
  key : String
  entry : Nat
  rawLine : String
  deriving BEq, Repr

/-- Parse and validate a compiled-IxVM pin line:
`ixvm-c <64-lower-hex-package-blake3> <64-lower-hex-vk-blake3> <entry-nat>`. -/
def parseCompiledIxvmPinLine (line : String) : Except String CompiledIxvmKeyPin := do
  let trimmed := line.trimAscii.toString
  match trimmed.splitOn " " with
  | ["ixvm-c", identity, key, entryStr] =>
    unless isLowerHex64 identity && isLowerHex64 key do
      throw s!"malformed `ixvm-c` pin line `{trimmed}` (expected 64-char lowercase hex digests)"
    match entryStr.toNat? with
    | some entry => return { identity, key, entry, rawLine := trimmed }
    | none => throw s!"malformed `ixvm-c` pin line `{trimmed}` (invalid entry index `{entryStr}`)"
  | _ =>
    throw s!"malformed `ixvm-c` pin line `{trimmed}` (expected `ixvm-c <64-hex-id> <64-hex-vk> <entry-nat>`)"

/-- Validate the shape of a compiled-IxVM pin line. -/
def isValidCompiledIxvmPinLine (line : String) : Bool :=
  (parseCompiledIxvmPinLine line).toOption.isSome

/-- Partition `text` into non-`ixvm-c` lines (preserving trailing newline semantics) and any
`ixvm-c` pin line, validating that at most one `ixvm-c` line appears and that it parses cleanly. -/
def splitOptionalCompiledPin (text : String) :
    Except String (String × Option CompiledIxvmKeyPin) := do
  let mut kept : Array String := #[]
  let mut compiled? : Option CompiledIxvmKeyPin := none
  for raw in text.splitOn "\n" do
    let trimmed := raw.trimAscii.toString
    if trimmed.startsWith "ixvm-c " || trimmed == "ixvm-c" then
      if compiled?.isSome then
        throw "duplicate `ixvm-c` pin line in tools/formal-aiur.keys"
      let pin ← parseCompiledIxvmPinLine trimmed
      compiled? := some pin
    else
      kept := kept.push raw
  return ("\n".intercalate kept.toList, compiled?)

/-- Extract the **required** `ixvm-c` pin line from `tools/formal-aiur.keys`, failing closed if
absent, duplicated, or malformed. -/
def splitRequiredCompiledPin (text : String) :
    Except String (String × CompiledIxvmKeyPin) := do
  let (stripped, compiled?) ← splitOptionalCompiledPin text
  match compiled? with
  | some pin => return (stripped, pin)
  | none => throw "missing required `ixvm-c` pin line in tools/formal-aiur.keys"

/-- Extract and validate an optional `ixvm-c-pin <64-lower-hex>` line pinning the exact BLAKE3
digest of `tools/ixvm-c.pin.json` bytes. Refuses malformed or duplicate `ixvm-c-pin` lines. -/
def splitOptionalCompiledPinDigest (text : String) :
    Except String (String × Option String) := do
  let mut kept : Array String := #[]
  let mut found : Option String := none
  for raw in text.splitOn "\n" do
    let trimmed := raw.trimAscii.toString
    if trimmed.startsWith "ixvm-c-pin " || trimmed == "ixvm-c-pin" then
      if found.isSome then
        throw "duplicate `ixvm-c-pin` line in tools/formal-aiur.keys"
      match trimmed.splitOn " " with
      | ["ixvm-c-pin", digest] =>
        unless isLowerHex64 digest do
          throw s!"malformed `ixvm-c-pin` line `{trimmed}` (expected 64-char lowercase hex)"
        found := some digest
      | _ =>
        throw s!"malformed `ixvm-c-pin` line `{trimmed}` (expected `ixvm-c-pin <64-hex>`)"
    else
      kept := kept.push raw
  return ("\n".intercalate kept.toList, found)

/-- Insert a validated `ixvm-c` pin line directly after the `ixvm ...` line (or at the end if
none is found), preserving trailing newline. -/
def withCompiledPin (base : String) (line : String) : String :=
  let parts := base.splitOn "\n"
  let rec insertAfterIxvm : List String → List String
    | [] => [line, ""]
    | [last] => if last.isEmpty then [line, ""] else [last, line]
    | h :: t =>
      if h.trimAscii.toString.startsWith "ixvm " then
        h :: line :: t
      else
        h :: insertAfterIxvm t
  "\n".intercalate (insertAfterIxvm parts)

/-- Re-insert an optional validated `ixvm-c-pin <64-hex>` line directly after `ixvm-c ...`
(or after `ixvm ...` / at the end if absent), preserving trailing newline. -/
def withOptionalCompiledPinDigest (base : String) (digest? : Option String) : String :=
  match digest? with
  | none => base
  | some digest =>
    let line := s!"ixvm-c-pin {digest}"
    let parts := base.splitOn "\n"
    let rec insertAfterCompiled : List String → List String
      | [] => [line, ""]
      | [last] => if last.isEmpty then [line, ""] else [last, line]
      | h :: t =>
        if h.trimAscii.toString.startsWith "ixvm-c " then
          h :: line :: t
        else
          h :: insertAfterCompiled t
    "\n".intercalate (insertAfterCompiled parts)

/-- Parsed `tools/ixvm-c.pin.json` (`ixcc-aiur-pin/1`) certified provenance summary.
`vkBlake3?` is optional because raw `ixcc-aiur` output emits `package_blake3` and `entry_index`
without running STARK keygen; when present (non-null), it must match `ixvm-c`'s VK digest. -/
structure ParsedCompiledIxvmPinJson where
  packageBlake3 : String
  vkBlake3? : Option String
  entryIndex : Nat
  deriving BEq, Repr

/-- Parse `tools/ixvm-c.pin.json` (`ixcc-aiur-pin/1`), enforcing all certified compiled-IxVM
provenance invariants and returning its `(package_blake3, vk_blake3?, entry_index)` summary. -/
def parseCompiledIxvmPinJson (pinPath pinText : String) :
    Except String ParsedCompiledIxvmPinJson := do
  let j ← (Lean.Json.parse pinText).mapError fun e =>
    s!"invalid JSON in {pinPath}: {e}"
  let fmt ← (j.getObjValAs? String "format").mapError fun _ =>
    s!"{pinPath}: missing or invalid 'format'"
  unless fmt == "ixcc-aiur-pin/1" do
    throw s!"{pinPath}: unsupported format '{fmt}' (expected 'ixcc-aiur-pin/1')"
  let entryName ← (j.getObjValAs? String "entry").mapError fun _ =>
    s!"{pinPath}: missing or invalid 'entry'"
  unless entryName == "IxVM::verify_claim" do
    throw s!"{pinPath}: unsupported entry '{entryName}' (expected 'IxVM::verify_claim')"
  let pkg ← (j.getObjValAs? String "package_blake3").mapError fun _ =>
    s!"{pinPath}: missing or invalid 'package_blake3'"
  unless isLowerHex64 pkg do
    throw s!"{pinPath}: malformed package_blake3 '{pkg}'"
  let vk? : Option String ← match j.getObjVal? "vk_blake3" with
    | .error _ | .ok .null => pure none
    | .ok (.str vk) =>
      unless isLowerHex64 vk do
        throw s!"{pinPath}: malformed vk_blake3 '{vk}'"
      pure (some vk)
    | .ok _ => throw s!"{pinPath}: invalid 'vk_blake3' field"
  let entryIdx ← (j.getObjValAs? Nat "entry_index").mapError fun _ =>
    s!"{pinPath}: missing or invalid 'entry_index'"
  let reqBool (field : String) (want : Bool) : Except String Unit := do
    let v ← (j.getObjValAs? Bool field).mapError fun _ =>
      s!"{pinPath}: missing or invalid boolean '{field}'"
    unless v == want do
      throw s!"{pinPath}: {field}={v} (required {want})"
  reqBool "certified_build" true
  reqBool "certified_artifact" true
  reqBool "params_entry" true
  reqBool "const_fold" false
  reqBool "inline_fuse" false
  reqBool "vectorized" false
  let vecCount ← (j.getObjValAs? Nat "vectorized_count").mapError fun _ =>
    s!"{pinPath}: missing or invalid 'vectorized_count'"
  unless vecCount == 0 do
    throw s!"{pinPath}: vectorized_count={vecCount} (required 0)"
  reqBool "static_hfuel_ok" true
  let fuelErase ← (j.getObjValAs? Nat "fuel_erase_min").mapError fun _ =>
    s!"{pinPath}: missing or invalid 'fuel_erase_min'"
  unless fuelErase ≥ minCompiledFuelErase do
    throw s!"{pinPath}: fuel_erase_min={fuelErase} (required >= {minCompiledFuelErase})"
  let rowCap ← (j.getObjValAs? Nat "row_cap").mapError fun _ =>
    s!"{pinPath}: missing or invalid 'row_cap'"
  unless rowCap ≥ 1 && rowCap ≤ maxCompiledRowCap do
    throw s!"{pinPath}: row_cap={rowCap} out of certified range 1..={maxCompiledRowCap}"
  return {
    packageBlake3 := pkg
    vkBlake3? := vk?
    entryIndex := entryIdx
  }

/-- Verify that `tools/ixvm-c.pin.json` satisfies certified compiled-IxVM policy and matches
the required `ixvm-c` pin in `tools/formal-aiur.keys` on `package_blake3`, `entry_index`, and
(when present) `vk_blake3`. -/
def validateCompiledIxvmPinJson (pinPath pinText : String) (expected : CompiledIxvmKeyPin) :
    Except String Unit := do
  let parsed ← parseCompiledIxvmPinJson pinPath pinText
  unless parsed.packageBlake3 == expected.identity do
    throw s!"{pinPath}: package_blake3 ({parsed.packageBlake3}) != ixvm-c pin ({expected.identity})"
  if let some vk := parsed.vkBlake3? then
    unless vk == expected.key do
      throw s!"{pinPath}: vk_blake3 ({vk}) != ixvm-c pin ({expected.key})"
  unless parsed.entryIndex == expected.entry do
    throw s!"{pinPath}: entry_index ({parsed.entryIndex}) != ixvm-c pin ({expected.entry})"
  return ()

/-- Extract the 64-lower-hex BLAKE3 digest printed by `key-parity digest <file>`
(`<file>: <size> bytes, blake3 <64-hex>, decodes <bool>`). -/
def parseKeyParityDigestOutput (stdout : String) : Except String String := do
  for rawLine in stdout.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if line.isEmpty then continue
    let parts := line.splitOn "blake3 "
    if parts.length ≥ 2 then
      let rest := parts.getLastD ""
      let hex := ((rest.splitOn ",").headD "").trimAscii.toString
      if isLowerHex64 hex then
        return hex
      else
        throw s!"malformed blake3 digest in key-parity output: `{line}`"
  throw s!"missing blake3 digest in key-parity output: `{stdout.trimAscii.toString}`"

/-- Parse `<dir>/identity.json` written by `ixvm-proof key <pkg.ixa> <dir>` and verify it matches
the pinned `ixvm-c` `(identity, key, entry)`. -/
def checkIxvmProofIdentityJson (jsonText : String) (expected : CompiledIxvmKeyPin) :
    Except String Unit := do
  let j ← (Lean.Json.parse jsonText).mapError fun e => s!"invalid identity.json: {e}"
  let art ← (j.getObjValAs? String "artifact_digest").mapError fun _ =>
    "identity.json: missing 'artifact_digest'"
  let key ← (j.getObjValAs? String "key_digest").mapError fun _ =>
    "identity.json: missing 'key_digest'"
  let idx ← (j.getObjValAs? Nat "function_index").mapError fun _ =>
    "identity.json: missing 'function_index'"
  unless art == expected.identity do
    throw s!"ixvm-c artifact digest {art} != pinned {expected.identity}"
  unless key == expected.key do
    throw s!"ixvm-c Rust VK digest {key} != pinned {expected.key}"
  unless idx == expected.entry do
    throw s!"ixvm-c entry function index {idx} != pinned {expected.entry}"
  return ()

/-- When invoked via `lake env lean --run`, `lake env` injects `LEAN_SYSROOT`
equal to the toolchain sysroot, which differs from an outer shell where
`LEAN_SYSROOT` is unset and would invalidate `rustInputDeps` / `lean-ffi`.
Clear it for child `lake` calls when `lake env` injected it, and always scrub
artifact/key override env vars so dev shells never poison `tools/formal-aiur.keys`. -/
def lakeChildEnv : IO (Array (String × Option String)) := do
  let mut env : Array (String × Option String) := scrubbedEnvVars.map (·, none)
  if (← IO.getEnv "LEAN_RECURSION_COUNT").isSome then
    let sysroot := (← Lean.findSysroot).toString
    if (← IO.getEnv "LEAN_SYSROOT") == some sysroot then
      env := env.push ("LEAN_SYSROOT", none)
  return env

def selfTest : IO Unit := do
  ensure ((parseArgs []).toOption == some .check) "default mode is check"
  ensure ((parseArgs ["--check"]).toOption == some .check) "explicit --check mode"
  ensure ((parseArgs ["--update"]).toOption == some .update) "--update mode"
  ensure ((parseArgs ["--self-test"]).toOption == some .selfTest) "--self-test mode"
  ensure ((parseArgs ["--help"]).toOption == some .help) "--help mode"
  ensure ((parseArgs ["-h"]).toOption == some .help) "-h mode"
  ensure ((parseArgs ["--bogus"]).toOption.isNone) "reject unknown flag"
  ensure ((parseArgs ["--check", "--update"]).toOption.isNone) "reject conflicting flags"
  let hex64 := String.ofList (List.replicate 64 'a')
  ensure ((parseOptions ["--update", "--binding-proof", hex64]).toOption ==
    some { mode := .update, bindingDigest? := some hex64 }) "--update --binding-proof"
  ensure ((parseOptions ["--check", "--binding-proof", "deadbeef"]).toOption.isNone)
    "reject short --binding-proof digest"
  let sample := "parameters log_blowup 2 num_queries 128\n"
  ensure ((splitBindingLine sample).toOption == some (sample, none))
    "splitBindingLine without binding line"
  let withPin := withBindingLine sample (some hex64)
  ensure ((splitBindingLine withPin).toOption == some (sample, some hex64))
    "splitBindingLine round-trips valid binding line"
  ensure ((splitBindingLine (sample ++ "binding short\n")).toOption.isNone)
    "splitBindingLine rejects malformed binding line"
  ensure ((splitBindingLine (withPin ++ s!"binding {hex64}\n")).toOption.isNone)
    "splitBindingLine rejects duplicate binding lines"
  let diff := formatLineDiff "a\nb\nc\n" "a\nB\nc\n"
  ensure (diff == "- (line 2) b\n+ (line 2) B") s!"unexpected diff output: {diff}"
  ensure (formatLineDiff "same\n" "same\n" == "") "identical inputs yield empty diff"
  let childEnv ← lakeChildEnv
  for k in #["IX_AIUR_ARTIFACT", "IX_VERIFIER_ARTIFACT", "IX_AGGR_ARTIFACT", "IX_FORMAL_KEYS",
      "IX_IXVM_COMPILED", "IX_IXVM_COMPILED_ARTIFACT", "IX_IXVM_COMPILED_PIN",
      "IX_IXVM_COMPILED_PIN_DIGEST", "IX_IXVM_COMPILED_DIGEST",
      "IX_IXVM_COMPILED_VK_DIGEST", "IX_AIUR_PIN", "IX_AIUR_ADVICE"] do
    ensure (childEnv.any fun (name, val) => name == k && val.isNone) s!"lakeChildEnv must scrub {k}"
  let hexA := String.ofList (List.replicate 64 'a')
  let hexB := String.ofList (List.replicate 64 'b')
  let hexC := String.ofList (List.replicate 64 'c')
  let hexUpper := String.ofList (List.replicate 64 'A')
  let hexBad := String.ofList (List.replicate 64 'g')
  let validLine := s!"ixvm-c {hexA} {hexB} 0"
  let expectedPin : CompiledIxvmKeyPin := {
    identity := hexA, key := hexB, entry := 0, rawLine := validLine
  }
  ensure (isValidCompiledIxvmPinLine validLine) "valid ixvm-c pin line accepted"
  ensure ((parseCompiledIxvmPinLine validLine).toOption == some expectedPin)
    "parseCompiledIxvmPinLine parses structured pin"
  ensure (!isValidCompiledIxvmPinLine s!"ixvm-c {hexA} {hexB}") "ixvm-c pin without entry rejected"
  ensure (!isValidCompiledIxvmPinLine s!"ixvm-c short {hexB} 0") "short ixvm-c digest rejected"
  ensure (!isValidCompiledIxvmPinLine s!"ixvm-c {hexUpper} {hexB} 0") "uppercase ixvm-c digest rejected"
  ensure (!isValidCompiledIxvmPinLine s!"ixvm-c {hexA} {hexBad} 0") "non-hex ixvm-c vk digest rejected"
  ensure (!isValidCompiledIxvmPinLine s!"ixvm-c {hexA} {hexB} -1") "negative ixvm-c entry rejected"
  ensure (!isValidCompiledIxvmPinLine s!"ixvm-c {hexA} {hexB} 0 extra") "extra ixvm-c field rejected"
  let sampleBase := s!"parameters log_blowup 2 num_queries 128\nixvm {hexA} {hexB} 0\nverifier {hexA} {hexB}\n"
  -- Required `ixvm-c` pin must reject inputs without `ixvm-c`.
  match splitRequiredCompiledPin sampleBase with
  | .error _ => pure ()
  | .ok _ => throw <| IO.userError "splitRequiredCompiledPin must reject missing ixvm-c line"
  let withPin := withCompiledPin sampleBase validLine
  match splitRequiredCompiledPin withPin with
  | .ok (stripped, extracted) =>
    ensure (stripped == sampleBase) "splitRequiredCompiledPin restores base cleanly"
    ensure (extracted == expectedPin) "splitRequiredCompiledPin preserves ixvm-c pin"
  | .error e => throw <| IO.userError s!"splitRequiredCompiledPin failed on valid input: {e}"
  match splitRequiredCompiledPin (withPin ++ validLine ++ "\n") with
  | .error _ => pure ()
  | .ok _ => throw <| IO.userError "splitRequiredCompiledPin must reject duplicate ixvm-c lines"
  match splitRequiredCompiledPin (sampleBase ++ s!"ixvm-c {hexA} {hexBad} 0\n") with
  | .error _ => pure ()
  | .ok _ => throw <| IO.userError "splitRequiredCompiledPin must reject malformed ixvm-c line"
  let noIxvmBase := s!"parameters log_blowup 2 num_queries 128\nverifier {hexA} {hexB}\n"
  let withFallbackPin := withCompiledPin noIxvmBase validLine
  match splitRequiredCompiledPin withFallbackPin with
  | .ok (stripped, extracted) =>
    ensure (stripped == noIxvmBase) "splitRequiredCompiledPin restores base without ixvm line"
    ensure (extracted == expectedPin) "splitRequiredCompiledPin preserves ixvm-c without ixvm line"
  | .error e => throw <| IO.userError s!"splitRequiredCompiledPin failed without ixvm line: {e}"
  -- Combined `ixvm-c`, `ixvm-c-pin`, and `binding` lines round-trip cleanly.
  let withAll := withBindingLine
    (withOptionalCompiledPinDigest (withCompiledPin sampleBase validLine) (some hexC))
    (some hex64)
  match splitOptionalCompiledPinDigest withAll with
  | .ok (noPinDigest, some pDigest) =>
    ensure (pDigest == hexC) "combined pin preserves ixvm-c-pin digest"
    match splitRequiredCompiledPin noPinDigest with
    | .ok (noCompiled, extracted) =>
      ensure (extracted == expectedPin) "combined pin preserves ixvm-c line"
      match splitBindingLine noCompiled with
      | .ok (body, some bDigest) =>
        ensure (body == sampleBase) "combined pin restores base cleanly"
        ensure (bDigest == hex64) "combined pin preserves binding line"
      | _ => throw <| IO.userError "combined pin failed splitBindingLine"
    | _ => throw <| IO.userError "combined pin failed splitRequiredCompiledPin"
  | _ => throw <| IO.userError "combined pin failed splitOptionalCompiledPinDigest"
  ensure ((splitOptionalCompiledPinDigest (withPin ++ s!"ixvm-c-pin {hexUpper}\n")).toOption.isNone)
    "splitOptionalCompiledPinDigest rejects uppercase digest"
  ensure ((splitOptionalCompiledPinDigest (withPin ++ s!"ixvm-c-pin {hexC}\nixvm-c-pin {hexC}\n")).toOption.isNone)
    "splitOptionalCompiledPinDigest rejects duplicate ixvm-c-pin lines"
  -- `tools/ixvm-c.pin.json` schema and certified policy controls.
  let validPinJson :=
    "{\"format\":\"ixcc-aiur-pin/1\",\"entry\":\"IxVM::verify_claim\"," ++
    s!"\"package_blake3\":\"{hexA}\",\"vk_blake3\":\"{hexB}\",\"entry_index\":0," ++
    "\"certified_build\":true,\"certified_artifact\":true,\"params_entry\":true," ++
    "\"const_fold\":false,\"inline_fuse\":false,\"vectorized\":false,\"vectorized_count\":0," ++
    "\"static_hfuel_ok\":true,\"fuel_erase_min\":36028797018963968,\"row_cap\":549755813888}"
  let validPinJsonNoVk :=
    "{\"format\":\"ixcc-aiur-pin/1\",\"entry\":\"IxVM::verify_claim\"," ++
    s!"\"package_blake3\":\"{hexA}\",\"entry_index\":0," ++
    "\"certified_build\":true,\"certified_artifact\":true,\"params_entry\":true," ++
    "\"const_fold\":false,\"inline_fuse\":false,\"vectorized\":false,\"vectorized_count\":0," ++
    "\"static_hfuel_ok\":true,\"fuel_erase_min\":36028797018963968,\"row_cap\":549755813888}"
  ensure ((validateCompiledIxvmPinJson "test.pin.json" validPinJson expectedPin).toOption.isSome)
    "validateCompiledIxvmPinJson accepts valid certified pin JSON with vk_blake3"
  ensure ((validateCompiledIxvmPinJson "test.pin.json" validPinJsonNoVk expectedPin).toOption.isSome)
    "validateCompiledIxvmPinJson accepts raw ixcc-aiur pin JSON without vk_blake3"
  ensure ((validateCompiledIxvmPinJson "test.pin.json" validPinJson { expectedPin with identity := hexC }).toOption.isNone)
    "validateCompiledIxvmPinJson rejects package_blake3 mismatch"
  ensure ((validateCompiledIxvmPinJson "test.pin.json" validPinJson { expectedPin with key := hexC }).toOption.isNone)
    "validateCompiledIxvmPinJson rejects vk_blake3 mismatch"
  ensure ((validateCompiledIxvmPinJson "test.pin.json" validPinJson { expectedPin with entry := 1 }).toOption.isNone)
    "validateCompiledIxvmPinJson rejects entry_index mismatch"
  ensure ((validateCompiledIxvmPinJson "test.pin.json"
      (validPinJson.replace "\"certified_build\":true" "\"certified_build\":false") expectedPin).toOption.isNone)
    "validateCompiledIxvmPinJson rejects certified_build=false"
  ensure ((validateCompiledIxvmPinJson "test.pin.json"
      (validPinJson.replace "\"inline_fuse\":false" "\"inline_fuse\":true") expectedPin).toOption.isNone)
    "validateCompiledIxvmPinJson rejects inline_fuse=true"
  ensure ((validateCompiledIxvmPinJson "test.pin.json"
      (validPinJson.replace "\"vectorized_count\":0" "\"vectorized_count\":1") expectedPin).toOption.isNone)
    "validateCompiledIxvmPinJson rejects vectorized_count != 0"
  ensure ((validateCompiledIxvmPinJson "test.pin.json"
      (validPinJson.replace "36028797018963968" "100") expectedPin).toOption.isNone)
    "validateCompiledIxvmPinJson rejects fuel_erase_min < 2^55"
  ensure ((validateCompiledIxvmPinJson "test.pin.json"
      (validPinJson.replace "549755813888" "0") expectedPin).toOption.isNone)
    "validateCompiledIxvmPinJson rejects row_cap=0"
  -- `key-parity digest` and `ixvm-proof key identity.json` parsers.
  ensure ((parseKeyParityDigestOutput s!"tools/ixvm-c.pin.json: 512 bytes, blake3 {hexC}, decodes false\n").toOption ==
    some hexC) "parseKeyParityDigestOutput extracts blake3 digest"
  ensure ((parseKeyParityDigestOutput "no digest here\n").toOption.isNone)
    "parseKeyParityDigestOutput rejects missing digest"
  let goodIdentity :=
    s!"\{\"artifact_digest\":\"{hexA}\",\"key_digest\":\"{hexB}\",\"function_index\":0}"
  ensure ((checkIxvmProofIdentityJson goodIdentity expectedPin).toOption.isSome)
    "checkIxvmProofIdentityJson accepts matching identity.json"
  ensure ((checkIxvmProofIdentityJson goodIdentity { expectedPin with key := hexC }).toOption.isNone)
    "checkIxvmProofIdentityJson rejects mismatched key_digest"
  IO.println "[check-formal-keys] self-tests passed."

/-- Build `key-parity` once per invocation, surfacing diagnostics on failure. -/
def buildKeyParity (repoRoot : FilePath) (env : Array (String × Option String)) : IO UInt32 := do
  let buildOut ← IO.Process.output {
    cmd := "lake"
    args := #["build", "key-parity"]
    cwd := some repoRoot
    env
  }
  unless buildOut.exitCode == 0 do
    if !buildOut.stdout.isEmpty then IO.eprint buildOut.stdout
    if !buildOut.stderr.isEmpty then IO.eprint buildOut.stderr
    IO.eprintln s!"[check-formal-keys] `lake build key-parity` failed"
  return buildOut.exitCode

/-- Compute the pure-Lean BLAKE3 digest of `file` via `lake exe key-parity digest`. -/
def computeFileBlake3 (repoRoot : FilePath) (env : Array (String × Option String))
    (file : FilePath) : IO (Except String String) := do
  let out ← IO.Process.output {
    cmd := "lake"
    args := #["exe", "key-parity", "digest", file.toString]
    cwd := some repoRoot
    env
  }
  unless out.exitCode == 0 do
    return .error s!"`lake exe key-parity digest {file}` failed (exit {out.exitCode}): {out.stderr}"
  return parseKeyParityDigestOutput out.stdout

/-- Require that the verifying keys Lean computes from the checkout's program sources
(`Ix.FormalKeyLean.formalKey`) are the pinned ones: BLAKE3 of `encodeKey` of each equals the
key digest of `tools/formal-aiur.keys` (`Tests/Ix/KeyParity.lean`, mode `pins`). The pins then
certify keys Lean computed, not only keys the Rust backend derived. Assumes `key-parity` has
already been built via `buildKeyParity`. Strips any `ixvm-c-pin` line into a temporary copy
before calling `key-parity pins` (since `checkCompiledIxvmPinFile` already validates `ixvm-c-pin`). -/
def checkLeanKeys (repoRoot : FilePath) (env : Array (String × Option String))
    (pinFile : FilePath := pinRelPath) : IO UInt32 := do
  let resolved := if pinFile.isAbsolute then pinFile else repoRoot / pinFile
  let rawText ← IO.FS.readFile resolved
  let (forKeyParity, hasPinDigest) := match splitOptionalCompiledPinDigest rawText with
    | .ok (stripped, some _) => (stripped, true)
    | _ => (rawText, false)
  let runOn (path : FilePath) : IO UInt32 := do
    let child ← IO.Process.spawn {
      cmd := "lake"
      args := #["exe", "key-parity", "pins", path.toString]
      cwd := some repoRoot
      env
    }
    child.wait
  let code ←
    if hasPinDigest then
      IO.FS.withTempDir fun dir => do
        let tmpPin := dir / "formal-aiur.keys"
        IO.FS.writeFile tmpPin forKeyParity
        runOn tmpPin
    else
      runOn pinFile
  if code == 0 then
    IO.println s!"the verifying keys computed in Lean are the pinned ones"
  else
    IO.eprintln s!"LEAN VERIFYING KEYS DIFFER from {pinFile}: the pins are not the keys \
      Lean computes from the program sources"
  return code

/-- Locate a local `ixvm-c.ixa` artifact from `IX_IXVM_COMPILED_ARTIFACT` (explicit, fail-closed
if missing) or standard local cache locations. -/
def locateCompiledIxvmArtifact (repoRoot : FilePath) (pin : CompiledIxvmKeyPin)
    (explicitEnv? : Option String) : IO (Except String (Option FilePath)) := do
  if let some raw := explicitEnv? then
    let p := FilePath.mk raw
    let resolved := if p.isAbsolute then p else repoRoot / p
    if ← resolved.pathExists then
      return .ok (some resolved)
    else
      return .error s!"IX_IXVM_COMPILED_ARTIFACT={raw} does not exist"
  let candidates : Array FilePath := #[
    repoRoot / ".lake" / "aiur" / s!"ixvm-c-{pin.identity}.ixa",
    repoRoot / ".lake" / "aiur" / "ixvm-c.ixa",
    repoRoot / "IxCCAiur" / ".lake" / "aiur" / "ixvm-c.ixa"
  ]
  for cand in candidates do
    if ← cand.pathExists then
      return .ok (some cand)
  return .ok none

/-- Locate or build the `ixvm-proof` host binary used to derive the Rust verifying key of
`ixvm-c.ixa` for `key-parity ixa`. -/
def ensureIxvmProofHost (repoRoot : FilePath) (aiurHostEnv? : Option String) :
    IO (Except String FilePath) := do
  if let some raw := aiurHostEnv? then
    let p := FilePath.mk raw
    let resolved := if p.isAbsolute then p else repoRoot / p
    if ← resolved.pathExists then
      return .ok resolved
    else
      return .error s!"IX_AIUR_HOST={raw} does not exist"
  let defaultBin := repoRoot / "target" / "release" / "ixvm-proof"
  if ← defaultBin.pathExists then
    return .ok defaultBin
  let buildOut ← IO.Process.output {
    cmd := "cargo"
    args := #["build", "--release", "--locked", "-p", "ixvm", "--features", "parallel",
      "--bin", "ixvm-proof"]
    cwd := some repoRoot
  }
  unless buildOut.exitCode == 0 do
    return .error s!"`cargo build --release --locked -p ixvm --bin ixvm-proof` failed: {buildOut.stderr}"
  return .ok defaultBin

/-- Enforce Lean↔Rust verifying-key parity on `ixvm-c` when `IX_IXVM_COMPILED_ARTIFACT` or a
cached `ixvm-c.ixa` is available (and fail closed if `requireParity = true` and no artifact is
found). Verifies the artifact against `tools/ixvm-c.pin.json` via `ixvm-proof key`, checks
`identity.json` against the committed `ixvm-c` pin, and runs `lake exe key-parity ixa`. -/
def checkCompiledIxvmParity (repoRoot : FilePath) (env : Array (String × Option String))
    (pin : CompiledIxvmKeyPin) (pinJsonDigest? : Option String)
    (compiledArtEnv? : Option String) (aiurHostEnv? : Option String)
    (requireParity : Bool) : IO UInt32 := do
  let artPath? ← match ← locateCompiledIxvmArtifact repoRoot pin compiledArtEnv? with
    | .ok p? => pure p?
    | .error e =>
      IO.eprintln s!"[check-formal-keys] {e}"
      return 1
  let some artPath := artPath?
    | if requireParity then
        IO.eprintln "[check-formal-keys] IX_REQUIRE_IXVM_C_PARITY=1 set, but no ixvm-c.ixa found (set IX_IXVM_COMPILED_ARTIFACT)"
        return 1
      else
        IO.println "[check-formal-keys] note: no local ixvm-c.ixa found (set IX_IXVM_COMPILED_ARTIFACT to also run Lean<->Rust key-parity ixa)"
        return 0
  let hostBin ← match ← ensureIxvmProofHost repoRoot aiurHostEnv? with
    | .ok p => pure p
    | .error e =>
      IO.eprintln s!"[check-formal-keys] {e}"
      return 1
  let compiledPinPath := repoRoot / compiledPinRelPath
  IO.FS.withTempDir fun dir => do
    let mut keyArgs : Array String := #[
      "key", artPath.toString, dir.toString, "--pin", compiledPinPath.toString
    ]
    if let some d := pinJsonDigest? then
      keyArgs := keyArgs ++ #["--pin-digest", d]
    let keyOut ← IO.Process.output {
      cmd := hostBin.toString
      args := keyArgs
      cwd := some repoRoot
    }
    unless keyOut.exitCode == 0 do
      if !keyOut.stdout.isEmpty then IO.eprint keyOut.stdout
      if !keyOut.stderr.isEmpty then IO.eprint keyOut.stderr
      IO.eprintln s!"[check-formal-keys] `ixvm-proof key` failed on {artPath}"
      return keyOut.exitCode
    let idText ← IO.FS.readFile (dir / "identity.json")
    match checkIxvmProofIdentityJson idText pin with
    | .ok () => pure ()
    | .error e =>
      IO.eprintln s!"[check-formal-keys] IXVM-C IDENTITY MISMATCH: {e}"
      return 1
    let parityChild ← IO.Process.spawn {
      cmd := "lake"
      args := #["exe", "key-parity", "ixa", artPath.toString, (dir / "key.bin").toString]
      cwd := some repoRoot
      env
    }
    let parityCode ← parityChild.wait
    if parityCode == 0 then
      IO.println s!"ixvm-c: Lean<->Rust verifying key byte-equal and matches pinned {pin.key}"
    else
      IO.eprintln s!"LEAN VERIFYING KEY FOR ixvm-c DIFFERS from Rust key of {artPath}"
    return parityCode

/-- Verify `tools/ixvm-c.pin.json` exists, passes certified policy, matches `pin`, and (when
`pinJsonDigest?` is pinned via `ixvm-c-pin`) matches its exact BLAKE3 file digest. -/
def checkCompiledIxvmPinFile (repoRoot : FilePath) (env : Array (String × Option String))
    (pin : CompiledIxvmKeyPin) (pinJsonDigest? : Option String) : IO UInt32 := do
  let compiledPinPath := repoRoot / compiledPinRelPath
  unless ← compiledPinPath.pathExists do
    IO.eprintln s!"COMPILED IXVM PIN MISSING: {compiledPinRelPath} does not exist"
    return 1
  let pinJsonText ← IO.FS.readFile compiledPinPath
  match validateCompiledIxvmPinJson compiledPinRelPath.toString pinJsonText pin with
  | .ok () => pure ()
  | .error e =>
    IO.eprintln s!"INVALID COMPILED IXVM PIN FILE {compiledPinRelPath}: {e}"
    return 1
  if let some expectedDigest := pinJsonDigest? then
    match ← computeFileBlake3 repoRoot env compiledPinPath with
    | .ok actualDigest =>
      unless actualDigest == expectedDigest do
        IO.eprintln s!"COMPILED IXVM PIN DIGEST MISMATCH: {compiledPinRelPath} hashes to \
          {actualDigest}, but {pinRelPath} `ixvm-c-pin` pins {expectedDigest}"
        return 1
      IO.println s!"compiled IxVM pin {compiledPinRelPath} matches ixvm-c and ixvm-c-pin ({expectedDigest})"
    | .error e =>
      IO.eprintln s!"[check-formal-keys] failed to hash {compiledPinRelPath}: {e}"
      return 1
  else
    IO.println s!"compiled IxVM pin {compiledPinRelPath} matches ixvm-c ({pin.identity}, vk {pin.key}, entry {pin.entry})"
  return 0

def run (opts : Options) : IO UInt32 := do
  let mode := opts.mode
  let repoRoot ← findRepoRoot (← IO.currentDir)
  let compiledArtEnv? := match ← IO.getEnv "IX_IXVM_COMPILED_ARTIFACT" with
    | some v => if v.isEmpty then none else some v
    | none => none
  let aiurHostEnv? := match ← IO.getEnv "IX_AIUR_HOST" with
    | some v => if v.isEmpty then none else some v
    | none => none
  let requireParity := (← IO.getEnv "IX_REQUIRE_IXVM_C_PARITY") == some "1"
  let env ← lakeChildEnv
  let pinPath := repoRoot / pinRelPath
  let compiledPinPath := repoRoot / compiledPinRelPath

  -- Build `formal-keys` quietly on success; surface diagnostics on failure.
  let buildOut ← IO.Process.output {
    cmd := "lake"
    args := #["build", "formal-keys"]
    cwd := some repoRoot
    env
  }
  unless buildOut.exitCode == 0 do
    if !buildOut.stdout.isEmpty then IO.eprint buildOut.stdout
    if !buildOut.stderr.isEmpty then IO.eprint buildOut.stderr
    IO.eprintln s!"[check-formal-keys] `lake build formal-keys` failed with exit code {buildOut.exitCode}"
    return buildOut.exitCode

  -- Derive current pin file contents from the checkout's certified programs.
  let child ← IO.Process.spawn {
    cmd := "lake"
    args := #["exe", "formal-keys"]
    cwd := some repoRoot
    env
    stdout := .piped
    stderr := .inherit
  }
  let actual ← child.stdout.readToEnd
  let exeCode ← child.wait
  unless exeCode == 0 do
    IO.eprintln s!"[check-formal-keys] `lake exe formal-keys` failed with exit code {exeCode}"
    return exeCode

  let (actualNoPinDigest, actualPinDigest?) ← match splitOptionalCompiledPinDigest actual with
    | .ok pair => pure pair
    | .error e =>
      IO.eprintln s!"[check-formal-keys] derived pin file has invalid ixvm-c-pin line: {e}"
      return 1
  let (actualNoCompiled, actualCompiled?) ← match splitOptionalCompiledPin actualNoPinDigest with
    | .ok pair => pure pair
    | .error e =>
      IO.eprintln s!"[check-formal-keys] derived pin file has invalid ixvm-c line: {e}"
      return 1
  let (actualBody, _) ← match splitBindingLine actualNoCompiled with
    | .ok pair => pure pair
    | .error e =>
      IO.eprintln s!"[check-formal-keys] derived pin file has invalid binding line: {e}"
      return 1

  let kpBuildCode ← buildKeyParity repoRoot env
  unless kpBuildCode == 0 do
    return kpBuildCode

  if mode == .update then
    let existingPinDigest? ←
      if ← pinPath.pathExists then
        let existing ← IO.FS.readFile pinPath
        match splitOptionalCompiledPinDigest existing with
        | .ok (_, pd?) => pure pd?
        | .error e =>
          IO.eprintln s!"INVALID COMPILED IXVM PIN DIGEST in {pinRelPath}: {e}"
          return 1
      else pure none
    let existingCompiled? ←
      if ← pinPath.pathExists then
        let existing ← IO.FS.readFile pinPath
        match splitOptionalCompiledPin existing with
        | .ok (_, c?) => pure c?
        | .error e =>
          IO.eprintln s!"INVALID COMPILED IXVM PIN in {pinRelPath}: {e}"
          return 1
      else pure none
    let compiledPin ← match actualCompiled?, existingCompiled? with
      | some c, _ => pure c
      | none, some c => pure c
      | none, none =>
        unless ← compiledPinPath.pathExists do
          IO.eprintln s!"MISSING COMPILED IXVM PIN: neither {pinRelPath} nor {compiledPinRelPath} provides an `ixvm-c` pin"
          return 1
        let pinJsonText ← IO.FS.readFile compiledPinPath
        match parseCompiledIxvmPinJson compiledPinRelPath.toString pinJsonText with
        | .ok parsed =>
          match parsed.vkBlake3? with
          | some vk =>
            pure {
              identity := parsed.packageBlake3
              key := vk
              entry := parsed.entryIndex
              rawLine := s!"ixvm-c {parsed.packageBlake3} {vk} {parsed.entryIndex}"
            }
          | none =>
            IO.eprintln s!"MISSING COMPILED IXVM VK: {compiledPinRelPath} has no 'vk_blake3' and {pinRelPath} has no `ixvm-c` line"
            return 1
        | .error e =>
          IO.eprintln s!"INVALID {compiledPinRelPath}: {e}"
          return 1
    let pinDigest? := actualPinDigest?.orElse (fun _ => existingPinDigest?)
    let pinCheckCode ← checkCompiledIxvmPinFile repoRoot env compiledPin pinDigest?
    unless pinCheckCode == 0 do
      return pinCheckCode
    let preservedBinding? ← match opts.bindingDigest? with
      | some d => pure (some d)
      | none =>
        if ← pinPath.pathExists then
          let existing ← IO.FS.readFile pinPath
          match splitBindingLine existing with
          | .ok (_, b?) => pure b?
          | .error e =>
            IO.eprintln s!"[check-formal-keys] invalid binding line in {pinRelPath}: {e}"
            return 1
        else pure none
    let candidateText :=
      withBindingLine
        (withOptionalCompiledPinDigest (withCompiledPin actualBody compiledPin.rawLine) pinDigest?)
        preservedBinding?
    -- Compare before writing: the keys Lean computes must be the candidate pins (checked on a
    -- temporary copy) before the committed file changes; a mismatch leaves it as it was.
    let leanCode ← IO.FS.withTempDir fun dir => do
      let candidate := dir / "formal-aiur.keys"
      IO.FS.writeFile candidate candidateText
      checkLeanKeys repoRoot env candidate
    unless leanCode == 0 do
      IO.eprintln s!"{pinRelPath} left unchanged: the keys Lean computes differ from the \
        candidate pins"
      return leanCode
    let parityCode ← checkCompiledIxvmParity repoRoot env compiledPin pinDigest?
      compiledArtEnv? aiurHostEnv? requireParity
    unless parityCode == 0 do
      IO.eprintln s!"{pinRelPath} left unchanged: ixvm-c Lean<->Rust key parity failed"
      return parityCode
    IO.FS.writeFile pinPath candidateText
    IO.println s!"updated {pinRelPath}"
    IO.println "commit it on its own, after review, with the reason the circuits changed"
    return 0

  unless ← pinPath.pathExists do
    IO.eprintln s!"VERIFYING KEYS MISSING: committed pin file {pinRelPath} does not exist"
    return 1

  let committed ← IO.FS.readFile pinPath
  let (committedNoPinDigest, committedPinDigest?) ← match splitOptionalCompiledPinDigest committed with
    | .ok pair => pure pair
    | .error e =>
      IO.eprintln s!"INVALID COMPILED IXVM PIN DIGEST in {pinRelPath}: {e}"
      return 1
  let (committedNoCompiled, compiledPin) ← match splitRequiredCompiledPin committedNoPinDigest with
    | .ok pair => pure pair
    | .error e =>
      IO.eprintln s!"INVALID OR MISSING REQUIRED COMPILED IXVM PIN in {pinRelPath}: {e}"
      return 1
  let (committedBody, committedBinding?) ← match splitBindingLine committedNoCompiled with
    | .ok pair => pure pair
    | .error e =>
      IO.eprintln s!"INVALID BINDING PIN in {pinRelPath}: {e}"
      return 1
  if let some expectedBinding := opts.bindingDigest? then
    unless committedBinding? == some expectedBinding do
      IO.eprintln s!"BINDING PIN MISMATCH: {pinRelPath} pins {committedBinding?}, expected {expectedBinding}"
      return 1
  if let some derivedCompiled := actualCompiled? then
    unless compiledPin == derivedCompiled do
      IO.eprintln s!"COMPILED IXVM PIN MISMATCH: {pinRelPath} pins `{compiledPin.rawLine}`, \
        derived `{derivedCompiled.rawLine}`"
      return 1
  if let some derivedPinDigest := actualPinDigest? then
    unless committedPinDigest? == some derivedPinDigest do
      IO.eprintln s!"COMPILED IXVM PIN DIGEST MISMATCH: {pinRelPath} pins {committedPinDigest?}, \
        derived {derivedPinDigest}"
      return 1

  unless committedBody == actualBody do
    IO.eprintln s!"VERIFYING KEYS CHANGED: the certified programs differ from {pinRelPath}"
    let diffText := formatLineDiff committedBody actualBody
    unless diffText.isEmpty do
      IO.eprintln diffText
    IO.eprintln ""
    IO.eprintln "Review the change. If it is intended, update the pins in a separate commit (see Scripts/CheckFormalKeys.lean)."
    return 1

  IO.println s!"verifying keys match {pinRelPath} (including required ixvm-c pin)"
  let pinFileCode ← checkCompiledIxvmPinFile repoRoot env compiledPin committedPinDigest?
  unless pinFileCode == 0 do
    return pinFileCode
  let leanCode ← checkLeanKeys repoRoot env
  unless leanCode == 0 do
    return leanCode
  checkCompiledIxvmParity repoRoot env compiledPin committedPinDigest?
    compiledArtEnv? aiurHostEnv? requireParity

end CheckFormalKeys

def main (args : List String) : IO UInt32 := do
  match CheckFormalKeys.parseOptions args with
  | .error e =>
    IO.eprintln s!"error: {e}\n{CheckFormalKeys.usage}"
    return 2
  | .ok opts =>
    match opts.mode with
    | .help =>
      IO.println CheckFormalKeys.usage
      return 0
    | .selfTest =>
      CheckFormalKeys.selfTest
      return 0
    | _ =>
      CheckFormalKeys.run opts
