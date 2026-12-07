import Lean

/-! # Verifying-key gate (`Scripts/CheckFormalKeys.lean`)

Fails when the certified formal Aiur programs' keys differ from the committed pins
in `tools/formal-aiur.keys`. Replaces `tools/check-formal-keys.sh`.

## What it protects

`tools/formal-aiur.keys` pins, for the IxVM (`ixvm` and optional compiled `ixvm-c`),
recursive verifier (`verifier`), and aggregation (`aggregation`) programs, the program
identity (the content digest of the compiled artifact) and the BLAKE3 digest of the
verifying key under the default STARK parameters (plus an optional `binding` line pinning
the default role-table binding proof digest). `ix verify` and the aggregate acceptance
check (`Ix.Cli.FormalAggregate.context`, `accept`) embed the pins and reject keys that
differ, and aggregate proofs commit to the pinned IxVM and aggregation keys. The file also
pins the Endpoint 1 STARK shrinker's `IXSTARK6\0` v3 verifying keys (`shrinker` lines, one
per admitted mode, outer FRI profile, hop count `1..=8`, and lowering), which
`ix compress --stark[-zk]` and `ix verify` require unless `--dev-keys` is given. `lake exe formal-keys`
(`Tests/FormalKeys.lean`) derives the pin file from the checkout's programs,
compiling any missing from the compiled-program cache, and this script compares
it with the committed file. It then requires the keys Lean computes from the
program sources (`Ix.FormalKeyLean`, through `Tests/Ix/KeyParity.lean pins`) to
have the pinned BLAKE3 digests, so each pin certifies a key computed in Lean,
not only the Rust backend's. Deriving the shrinker keys builds the outer STARK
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

def usage : String :=
  "usage: lake env lean --run Scripts/CheckFormalKeys.lean [--check | --update | --update-tiling2 <BUNDLE_DIR> | --self-test | --help] [--binding-proof <64-hex>]\n\n" ++
  "Verifying-key gate comparing `lake exe formal-keys` output against `tools/formal-aiur.keys`.\n" ++
  "Supports optional pinned `binding <64-hex>`, `ixvm-c`, and `lean-tiling2-v1` shrinker lines."

inductive Mode where
  | check
  | update
  | updateTiling2 (bundleDir : String)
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
    | "--update-tiling2" :: dir :: rest, none, binding? =>
      if dir.isEmpty then .error "--update-tiling2 requires a bundle directory"
      else go rest (some (.updateTiling2 dir)) binding?
    | "--update-tiling2" :: [], _, _ =>
      .error "--update-tiling2 requires a bundle directory"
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
  "IX_IXVM_COMPILED_PIN",
  "IX_IXVM_COMPILED_DIGEST",
  "IX_IXVM_COMPILED_VK_DIGEST",
  "IX_AIUR_PIN",
  "IX_AIUR_ADVICE"
]

private def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

private def isLowerHex64 (s : String) : Bool :=
  s.length == 64 && s.all isLowerHexChar

/-- Validate the shape of an optional compiled-IxVM pin line:
`ixvm-c <64-lower-hex-package-blake3> <64-lower-hex-vk-blake3> <entry-nat>`. -/
def isValidCompiledIxvmPinLine (line : String) : Bool :=
  match line.trimAscii.toString.splitOn " " with
  | ["ixvm-c", identity, key, entry] =>
    isLowerHex64 identity && isLowerHex64 key && entry.toNat?.isSome
  | _ => false

/-- Partition `text` into non-`ixvm-c` lines (preserving trailing newline semantics) and any
optional `ixvm-c` pin lines, validating that at most one `ixvm-c` line appears and that it
satisfies `isValidCompiledIxvmPinLine`. -/
def splitOptionalCompiledPin (text : String) : Except String (String × Option String) := do
  let mut kept : Array String := #[]
  let mut compiled? : Option String := none
  for raw in text.splitOn "\n" do
    let trimmed := raw.trimAscii.toString
    if trimmed.startsWith "ixvm-c " || trimmed == "ixvm-c" then
      if compiled?.isSome then
        throw "duplicate `ixvm-c` pin line in tools/formal-aiur.keys"
      unless isValidCompiledIxvmPinLine trimmed do
        throw s!"malformed `ixvm-c` pin line `{trimmed}` (expected `ixvm-c <64-hex-id> <64-hex-vk> <entry-nat>`)"
      compiled? := some trimmed
    else
      kept := kept.push raw
  return ("\n".intercalate kept.toList, compiled?)

/-- Re-insert an optional validated `ixvm-c` pin line directly after the `ixvm ...` line
(or at the end if none is found), preserving trailing newline. -/
def withOptionalCompiledPin (base : String) (compiled? : Option String) : String :=
  match compiled? with
  | none => base
  | some line =>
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

/-- Validate the shape of a `lean-tiling2-v1` shrinker pin line:
`shrinker <stark|stark-zk> <balanced|fast|compact> <1..8> lean-tiling2-v1 <64-lower-hex>`. -/
def isValidTiling2ShrinkerPinLine (line : String) : Bool :=
  match line.trimAscii.toString.splitOn " " with
  | ["shrinker", mode, prof, hopsStr, "lean-tiling2-v1", digest] =>
    (mode == "stark" || mode == "stark-zk") &&
    (prof == "balanced" || prof == "fast" || prof == "compact") &&
    (match hopsStr.toNat? with | some h => 1 ≤ h && h ≤ 8 | none => false) &&
    isLowerHex64 digest
  | _ => false

/-- Partition `text` into lines without `lean-tiling2-v1` shrinker pins and any
validated `lean-tiling2-v1` shrinker pin lines. Refuses malformed lines. -/
def splitOptionalTiling2Pins (text : String) : Except String (String × Array String) := do
  let mut kept : Array String := #[]
  let mut tiling2 : Array String := #[]
  for raw in text.splitOn "\n" do
    let trimmed := raw.trimAscii.toString
    if trimmed.startsWith "shrinker " && (trimmed.splitOn " ").contains "lean-tiling2-v1" then
      unless isValidTiling2ShrinkerPinLine trimmed do
        throw s!"malformed `lean-tiling2-v1` shrinker pin line `{trimmed}`"
      tiling2 := tiling2.push trimmed
    else
      kept := kept.push raw
  return ("\n".intercalate kept.toList, tiling2)

/-- Append validated `lean-tiling2-v1` shrinker pin lines to rendered pin text,
preserving a single trailing newline. -/
def withOptionalTiling2Pins (base : String) (lines : Array String) : String :=
  if lines.isEmpty then base
  else
    let prefix_ := if base.endsWith "\n" then base else base ++ "\n"
    prefix_ ++ "\n".intercalate lines.toList ++ "\n"

private def isSafeSingleFileName (s : String) : Bool :=
  !s.isEmpty && !s.contains '/' && !s.contains '\\' &&
    s != "." && s != ".." && (s.splitOn "..").length == 1

/-- Check structural consistency between `tools/ep1-tiling2/manifest.json` and
the `lean-tiling2-v1` lines in `tools/formal-aiur.keys`, returning the pinned
hop count (`0` when unpopulated). -/
def checkTiling2ManifestConsistency (manifestJson : String)
    (tiling2Pins : Array String) : Except String Nat := do
  let j ← Lean.Json.parse manifestJson |>.mapError fun e =>
    s!"tools/ep1-tiling2/manifest.json: invalid JSON: {e}"
  let ver ← (j.getObjValAs? Nat "version").mapError fun e =>
    s!"tools/ep1-tiling2/manifest.json: version: {e}"
  unless ver == 1 do
    throw s!"tools/ep1-tiling2/manifest.json: unsupported version {ver} (expected 1)"
  let hops ← (j.getObjValAs? Nat "hops").mapError fun e =>
    s!"tools/ep1-tiling2/manifest.json: hops: {e}"
  if hops == 0 then
    unless tiling2Pins.isEmpty do
      throw s!"tools/formal-aiur.keys has {tiling2Pins.size} lean-tiling2-v1 pin(s), \
        but tools/ep1-tiling2/manifest.json has hops=0"
    return 0
  unless 1 ≤ hops && hops ≤ 8 do
    throw s!"tools/ep1-tiling2/manifest.json: invalid hops {hops} (expected 1..8)"
  if tiling2Pins.isEmpty then
    throw s!"tools/ep1-tiling2/manifest.json pins hops={hops}, but tools/formal-aiur.keys \
      has no lean-tiling2-v1 shrinker lines"
  let metaFile ← (j.getObjValAs? String "meta_file").mapError fun e =>
    s!"tools/ep1-tiling2/manifest.json: meta_file: {e}"
  let metaHex ← (j.getObjValAs? String "meta_blake3").mapError fun e =>
    s!"tools/ep1-tiling2/manifest.json: meta_blake3: {e}"
  unless isSafeSingleFileName metaFile do
    throw s!"tools/ep1-tiling2/manifest.json: invalid meta_file '{metaFile}'"
  unless isLowerHex64 metaHex do
    throw s!"tools/ep1-tiling2/manifest.json: malformed meta_blake3 '{metaHex}'"
  let entries ← (j.getObjVal? "entries").mapError fun e =>
    s!"tools/ep1-tiling2/manifest.json: entries: {e}"
  let mut pinKeys : Array String := #[]
  for line in tiling2Pins do
    match line.trimAscii.toString.splitOn " " with
    | ["shrinker", mode, prof, hopsStr, "lean-tiling2-v1", _] =>
      unless hopsStr.toNat? == some hops do
        throw s!"tools/formal-aiur.keys line `{line}` hops disagrees with \
          tools/ep1-tiling2/manifest.json hops={hops}"
      let key := s!"{mode}-{prof}"
      if pinKeys.contains key then
        throw s!"duplicate lean-tiling2-v1 pin for '{key}' in tools/formal-aiur.keys"
      pinKeys := pinKeys.push key
    | _ => throw s!"malformed lean-tiling2-v1 pin line `{line}`"
  for mode in #["stark", "stark-zk"] do
    for prof in #["balanced", "fast", "compact"] do
      let key := s!"{mode}-{prof}"
      unless pinKeys.contains key do
        throw s!"tools/formal-aiur.keys is missing lean-tiling2-v1 pin for '{key}'"
      let entry ← (entries.getObjVal? key).mapError fun _ =>
        s!"tools/ep1-tiling2/manifest.json is missing entries.{key}"
      let vkFile ← (entry.getObjValAs? String "vk_file").mapError fun e =>
        s!"tools/ep1-tiling2/manifest.json: entries.{key}.vk_file: {e}"
      let vkHex ← (entry.getObjValAs? String "vk_blake3").mapError fun e =>
        s!"tools/ep1-tiling2/manifest.json: entries.{key}.vk_blake3: {e}"
      unless isSafeSingleFileName vkFile do
        throw s!"tools/ep1-tiling2/manifest.json: invalid entries.{key}.vk_file '{vkFile}'"
      unless isLowerHex64 vkHex do
        throw s!"tools/ep1-tiling2/manifest.json: malformed entries.{key}.vk_blake3 '{vkHex}'"
  return hops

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
      "IX_IXVM_COMPILED", "IX_IXVM_COMPILED_PIN", "IX_IXVM_COMPILED_DIGEST",
      "IX_IXVM_COMPILED_VK_DIGEST", "IX_AIUR_PIN", "IX_AIUR_ADVICE"] do
    ensure (childEnv.any fun (name, val) => name == k && val.isNone) s!"lakeChildEnv must scrub {k}"
  let hexA := String.ofList (List.replicate 64 'a')
  let hexB := String.ofList (List.replicate 64 'b')
  let hexUpper := String.ofList (List.replicate 64 'A')
  let hexBad := String.ofList (List.replicate 64 'g')
  let validLine := s!"ixvm-c {hexA} {hexB} 0"
  ensure (isValidCompiledIxvmPinLine validLine) "valid ixvm-c pin line accepted"
  ensure (!isValidCompiledIxvmPinLine s!"ixvm-c {hexA} {hexB}") "ixvm-c pin without entry rejected"
  ensure (!isValidCompiledIxvmPinLine s!"ixvm-c short {hexB} 0") "short ixvm-c digest rejected"
  ensure (!isValidCompiledIxvmPinLine s!"ixvm-c {hexUpper} {hexB} 0") "uppercase ixvm-c digest rejected"
  ensure (!isValidCompiledIxvmPinLine s!"ixvm-c {hexA} {hexBad} 0") "non-hex ixvm-c vk digest rejected"
  ensure (!isValidCompiledIxvmPinLine s!"ixvm-c {hexA} {hexB} -1") "negative ixvm-c entry rejected"
  ensure (!isValidCompiledIxvmPinLine s!"ixvm-c {hexA} {hexB} 0 extra") "extra ixvm-c field rejected"
  let sampleBase := s!"parameters log_blowup 2 num_queries 128\nixvm {hexA} {hexB} 0\nverifier {hexA} {hexB}\n"
  let withPin := withOptionalCompiledPin sampleBase (some validLine)
  match splitOptionalCompiledPin withPin with
  | .ok (stripped, some extracted) =>
    ensure (stripped == sampleBase) "splitOptionalCompiledPin restores base cleanly"
    ensure (extracted == validLine) "splitOptionalCompiledPin preserves ixvm-c line"
  | _ => throw <| IO.userError "splitOptionalCompiledPin failed on valid input"
  match splitOptionalCompiledPin (withPin ++ validLine ++ "\n") with
  | .error _ => pure ()
  | .ok _ => throw <| IO.userError "splitOptionalCompiledPin must reject duplicate ixvm-c lines"
  match splitOptionalCompiledPin (sampleBase ++ s!"ixvm-c {hexA} {hexBad} 0\n") with
  | .error _ => pure ()
  | .ok _ => throw <| IO.userError "splitOptionalCompiledPin must reject malformed ixvm-c line"
  let noIxvmBase := s!"parameters log_blowup 2 num_queries 128\nverifier {hexA} {hexB}\n"
  let withFallbackPin := withOptionalCompiledPin noIxvmBase (some validLine)
  match splitOptionalCompiledPin withFallbackPin with
  | .ok (stripped, some extracted) =>
    ensure (stripped == noIxvmBase) "splitOptionalCompiledPin restores base without ixvm line"
    ensure (extracted == validLine) "splitOptionalCompiledPin preserves ixvm-c without ixvm line"
  | _ => throw <| IO.userError "splitOptionalCompiledPin failed on base without ixvm line"
  let withBoth := withBindingLine (withOptionalCompiledPin sampleBase (some validLine)) (some hex64)
  match splitOptionalCompiledPin withBoth with
  | .ok (noCompiled, some extracted) =>
    ensure (extracted == validLine) "combined pin preserves ixvm-c line"
    match splitBindingLine noCompiled with
    | .ok (body, some bDigest) =>
      ensure (body == sampleBase) "combined pin restores base cleanly"
      ensure (bDigest == hex64) "combined pin preserves binding line"
    | _ => throw <| IO.userError "combined pin failed splitBindingLine"
  | _ => throw <| IO.userError "combined pin failed splitOptionalCompiledPin"
  let t2Line := s!"shrinker stark balanced 4 lean-tiling2-v1 {hexA}"
  ensure (isValidTiling2ShrinkerPinLine t2Line) "valid lean-tiling2-v1 shrinker line accepted"
  ensure (!isValidTiling2ShrinkerPinLine s!"shrinker stark balanced 9 lean-tiling2-v1 {hexA}")
    "hops > 8 lean-tiling2-v1 line rejected"
  ensure (!isValidTiling2ShrinkerPinLine s!"shrinker stark balanced 4 lean-tiling2-v1 {hexBad}")
    "non-hex lean-tiling2-v1 line rejected"
  let withT2 := withOptionalTiling2Pins sampleBase #[t2Line]
  match splitOptionalTiling2Pins withT2 with
  | .ok (stripped, extracted) =>
    ensure (stripped == sampleBase) "splitOptionalTiling2Pins restores base cleanly"
    ensure (extracted == #[t2Line]) "splitOptionalTiling2Pins preserves lean-tiling2-v1 line"
  | _ => throw <| IO.userError "splitOptionalTiling2Pins failed on valid input"
  ensure ((parseOptions ["--update-tiling2", "/tmp/bundle"]).toOption ==
    some { mode := .updateTiling2 "/tmp/bundle", bindingDigest? := none })
    "--update-tiling2 option parsing"
  let emptyManifest := "{\"version\":1,\"hops\":0,\"meta_file\":\"\",\"meta_blake3\":\"\",\"entries\":{}}"
  ensure ((checkTiling2ManifestConsistency emptyManifest #[]).toOption == some 0)
    "unpopulated manifest matches empty tiling2 pins"
  ensure ((checkTiling2ManifestConsistency emptyManifest #[t2Line]).toOption.isNone)
    "unpopulated manifest rejects non-empty tiling2 pins"
  IO.println "[check-formal-keys] self-tests passed."

/-- Require that the verifying keys Lean computes from the checkout's program sources
(`Ix.FormalKeyLean.formalKey`) are the pinned ones: BLAKE3 of `encodeKey` of each equals the
key digest of `tools/formal-aiur.keys` (`Tests/Ix/KeyParity.lean`, mode `pins`). The pins then
certify keys Lean computed, not only keys the Rust backend derived. It runs the compiled
`key-parity` executable. -/
def checkLeanKeys (repoRoot : FilePath) (env : Array (String × Option String))
    (pinFile : FilePath := pinRelPath) : IO UInt32 := do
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
  let child ← IO.Process.spawn {
    cmd := "lake"
    args := #["exe", "key-parity", "pins", pinFile.toString]
    cwd := some repoRoot
    env
  }
  let code ← child.wait
  if code == 0 then
    IO.println s!"the verifying keys computed in Lean are the pinned ones"
  else
    IO.eprintln s!"LEAN VERIFYING KEYS DIFFER from {pinFile}: the pins are not the keys \
      Lean computes from the program sources"
  return code

def run (opts : Options) : IO UInt32 := do
  let mode := opts.mode
  let repoRoot ← findRepoRoot (← IO.currentDir)
  let env ← lakeChildEnv
  let pinPath := repoRoot / pinRelPath

  if let .updateTiling2 bundleDir := mode then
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
    let outDir := repoRoot / "tools" / "ep1-tiling2"
    let child ← IO.Process.spawn {
      cmd := "lake"
      args := #["exe", "formal-keys", "--tiling2", bundleDir, outDir.toString]
      cwd := some repoRoot
      env
      stdout := .piped
      stderr := .inherit
    }
    let derivedT2 ← child.stdout.readToEnd
    let exeCode ← child.wait
    unless exeCode == 0 do
      IO.eprintln s!"[check-formal-keys] `lake exe formal-keys --tiling2` failed with exit code {exeCode}"
      return exeCode
    let newT2Lines := (derivedT2.splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty) |>.toArray
    if newT2Lines.isEmpty then
      IO.eprintln "[check-formal-keys] `formal-keys --tiling2` emitted no pin lines"
      return 1
    for line in newT2Lines do
      unless isValidTiling2ShrinkerPinLine line do
        IO.eprintln s!"[check-formal-keys] malformed derived tiling2 pin line: {line}"
        return 1
    unless ← pinPath.pathExists do
      IO.eprintln s!"VERIFYING KEYS MISSING: committed pin file {pinRelPath} does not exist"
      return 1
    let committed ← IO.FS.readFile pinPath
    let (noT2, _) ← match splitOptionalTiling2Pins committed with
      | .ok pair => pure pair
      | .error e =>
        IO.eprintln s!"INVALID TILING2 PIN in {pinRelPath}: {e}"
        return 1
    let (noBinding, existingBinding?) ← match splitBindingLine noT2 with
      | .ok pair => pure pair
      | .error e =>
        IO.eprintln s!"INVALID BINDING PIN in {pinRelPath}: {e}"
        return 1
    let updated := withBindingLine (withOptionalTiling2Pins noBinding newT2Lines) existingBinding?
    IO.FS.writeFile pinPath updated
    IO.println s!"updated {outDir} and {newT2Lines.size} lean-tiling2-v1 pin line(s) in {pinRelPath}"
    return 0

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

  let (existingCompiled?, existingTiling2) ←
    if ← pinPath.pathExists then
      let committed ← IO.FS.readFile pinPath
      let (noCompiled, compiled?) ← match splitOptionalCompiledPin committed with
        | .ok pair => pure pair
        | .error e =>
          IO.eprintln s!"INVALID COMPILED IXVM PIN in {pinRelPath}: {e}"
          return 1
      match splitOptionalTiling2Pins noCompiled with
      | .ok (_, t2) => pure (compiled?, t2)
      | .error e =>
        IO.eprintln s!"INVALID TILING2 PIN in {pinRelPath}: {e}"
        return 1
    else
      pure (none, #[])

  if mode == .update then
    -- Preserve an existing valid `binding <digest>` line unless overridden via `--binding-proof`,
    -- and preserve any existing validated optional `ixvm-c` and `lean-tiling2-v1` pin lines.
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
    let candidateText := withBindingLine
      (withOptionalTiling2Pins (withOptionalCompiledPin actual existingCompiled?) existingTiling2)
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
    IO.FS.writeFile pinPath candidateText
    IO.println s!"updated {pinRelPath}"
    IO.println "commit it on its own, after review, with the reason the circuits changed"
    return 0

  unless ← pinPath.pathExists do
    IO.eprintln s!"VERIFYING KEYS MISSING: committed pin file {pinRelPath} does not exist"
    return 1

  let committed ← IO.FS.readFile pinPath
  let (committedNoCompiled, compiled?) ← match splitOptionalCompiledPin committed with
    | .ok pair => pure pair
    | .error e =>
      IO.eprintln s!"INVALID COMPILED IXVM PIN in {pinRelPath}: {e}"
      return 1
  let (committedNoT2, tiling2Pins) ← match splitOptionalTiling2Pins committedNoCompiled with
    | .ok pair => pure pair
    | .error e =>
      IO.eprintln s!"INVALID TILING2 PIN in {pinRelPath}: {e}"
      return 1
  let (committedBody, committedBinding?) ← match splitBindingLine committedNoT2 with
    | .ok pair => pure pair
    | .error e =>
      IO.eprintln s!"INVALID BINDING PIN in {pinRelPath}: {e}"
      return 1
  if let some expectedBinding := opts.bindingDigest? then
    unless committedBinding? == some expectedBinding do
      IO.eprintln s!"BINDING PIN MISMATCH: {pinRelPath} pins {committedBinding?}, expected {expectedBinding}"
      return 1
  let (actualBody, _) ← match splitBindingLine actual with
    | .ok pair => pure pair
    | .error e =>
      IO.eprintln s!"[check-formal-keys] derived pin file has invalid binding line: {e}"
      return 1
  if committedBody == actualBody then
    let outerDir := repoRoot / "tools" / "ep1-tiling2"
    let manifestPath := outerDir / "manifest.json"
    unless ← manifestPath.pathExists do
      IO.eprintln s!"TILING2 MANIFEST MISSING: {manifestPath} does not exist"
      return 1
    let manifestText ← IO.FS.readFile manifestPath
    let pinnedHops ← match checkTiling2ManifestConsistency manifestText tiling2Pins with
      | .ok h => pure h
      | .error e =>
        IO.eprintln s!"TILING2 MANIFEST INCONSISTENT: {e}"
        return 1
    if pinnedHops > 0 then
      let checkOut ← IO.Process.output {
        cmd := "lake"
        args := #["exe", "formal-keys", "--check-tiling2", outerDir.toString]
        cwd := some repoRoot
        env
      }
      unless checkOut.exitCode == 0 do
        if !checkOut.stdout.isEmpty then IO.eprint checkOut.stdout
        if !checkOut.stderr.isEmpty then IO.eprint checkOut.stderr
        IO.eprintln s!"TILING2 BUNDLED ASSETS FAILED BLAKE3 CHECK under {outerDir}"
        return checkOut.exitCode
    let mut extras : List String := []
    if compiled?.isSome then extras := extras ++ ["ixvm-c"]
    if !tiling2Pins.isEmpty then extras := extras ++ [s!"{tiling2Pins.size} lean-tiling2-v1"]
    if extras.isEmpty then
      IO.println s!"verifying keys match {pinRelPath}"
    else
      IO.println s!"verifying keys match {pinRelPath} (preserving validated {", ".intercalate extras} pin(s))"
    return ← checkLeanKeys repoRoot env

  IO.eprintln s!"VERIFYING KEYS CHANGED: the certified programs differ from {pinRelPath}"
  let diffText := formatLineDiff committedBody actualBody
  unless diffText.isEmpty do
    IO.eprintln diffText
  IO.eprintln ""
  IO.eprintln "Review the change. If it is intended, update the pins in a separate commit (see Scripts/CheckFormalKeys.lean)."
  return 1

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
