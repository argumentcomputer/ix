import Lean

/-! # Verifying-key gate (`Scripts/CheckFormalKeys.lean`)

Fails when the certified formal Aiur programs' keys differ from the committed pins
in `tools/formal-aiur.keys`. Replaces `tools/check-formal-keys.sh`.

## What it protects

`tools/formal-aiur.keys` pins, for the IxVM, recursive verifier, and aggregation
programs, the program identity (the content digest of the compiled artifact) and
the BLAKE3 digest of the verifying key under the default STARK parameters.
`ix verify` and the aggregate acceptance check (`Ix.Cli.FormalAggregate.context`,
`accept`) embed the pins and reject keys that differ, and aggregate proofs commit
to the pinned IxVM and aggregation keys. The file also pins the Endpoint 1 STARK
shrinker's `IXSTARK6\0` v3 verifying keys (`shrinker` lines, one per admitted
mode and outer FRI profile), which `ix compress --stark[-zk]` and
`ix verify` require unless `--dev-keys` is given. `lake exe formal-keys`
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
  `lake env lean --run Scripts/CheckFormalKeys.lean [--check | --update | --self-test | --help]`
-/

namespace CheckFormalKeys

open System

def pinRelPath : FilePath := "tools" / "formal-aiur.keys"

def usage : String :=
  "usage: lake env lean --run Scripts/CheckFormalKeys.lean [--check | --update | --self-test | --help]\n\n" ++
  "Verifying-key gate comparing `lake exe formal-keys` output against `tools/formal-aiur.keys`."

inductive Mode where
  | check
  | update
  | selfTest
  | help
  deriving BEq, Repr

def parseArgs : List String → Except String Mode
  | [] | ["--check"] => .ok .check
  | ["--update"] => .ok .update
  | ["--self-test"] => .ok .selfTest
  | ["--help"] | ["-h"] => .ok .help
  | other => .error s!"unexpected arguments: {" ".intercalate other}"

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

/-- Validate the shape of an optional compiled-IxVM pin line:
`ixvm-c <64-hex-package-blake3> <64-hex-vk-blake3> <entry-nat>`. -/
def isValidCompiledIxvmPinLine (line : String) : Bool :=
  match line.trimAscii.toString.splitOn " " with
  | ["ixvm-c", identity, key, entry] =>
    identity.length == 64 && identity.all Char.isHexDigit &&
    key.length == 64 && key.all Char.isHexDigit &&
    entry.toNat?.isSome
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
  let validLine := s!"ixvm-c {hexA} {hexB} 0"
  ensure (isValidCompiledIxvmPinLine validLine) "valid ixvm-c pin line accepted"
  ensure (!isValidCompiledIxvmPinLine s!"ixvm-c {hexA} {hexB}") "ixvm-c pin without entry rejected"
  ensure (!isValidCompiledIxvmPinLine s!"ixvm-c short {hexB} 0") "short ixvm-c digest rejected"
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

def run (mode : Mode) : IO UInt32 := do
  let repoRoot ← findRepoRoot (← IO.currentDir)
  let env ← lakeChildEnv
  let pinPath := repoRoot / pinRelPath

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

  let existingCompiled? ←
    if ← pinPath.pathExists then
      let committed ← IO.FS.readFile pinPath
      match splitOptionalCompiledPin committed with
      | .ok (_, compiled?) => pure compiled?
      | .error e =>
        IO.eprintln s!"INVALID COMPILED IXVM PIN in {pinRelPath}: {e}"
        return 1
    else
      pure none

  if mode == .update then
    let updated := withOptionalCompiledPin actual existingCompiled?
    -- Compare before writing: the keys Lean computes must be the candidate pins (checked on a
    -- temporary copy) before the committed file changes; a mismatch leaves it as it was.
    let leanCode ← IO.FS.withTempDir fun dir => do
      let candidate := dir / "formal-aiur.keys"
      IO.FS.writeFile candidate updated
      checkLeanKeys repoRoot env candidate
    unless leanCode == 0 do
      IO.eprintln s!"{pinRelPath} left unchanged: the keys Lean computes differ from the \
        candidate pins"
      return leanCode
    IO.FS.writeFile pinPath updated
    IO.println s!"updated {pinRelPath}"
    IO.println "commit it on its own, after review, with the reason the circuits changed"
    return 0

  unless ← pinPath.pathExists do
    IO.eprintln s!"VERIFYING KEYS MISSING: committed pin file {pinRelPath} does not exist"
    return 1

  let committed ← IO.FS.readFile pinPath
  let (committedBase, compiled?) ← match splitOptionalCompiledPin committed with
    | .ok pair => pure pair
    | .error e =>
      IO.eprintln s!"INVALID COMPILED IXVM PIN in {pinRelPath}: {e}"
      return 1
  if committedBase == actual then
    if compiled?.isSome then
      IO.println s!"verifying keys match {pinRelPath} (preserving validated optional ixvm-c pin)"
    else
      IO.println s!"verifying keys match {pinRelPath}"
    return ← checkLeanKeys repoRoot env

  IO.eprintln s!"VERIFYING KEYS CHANGED: the certified programs differ from {pinRelPath}"
  let diffText := formatLineDiff committedBase actual
  unless diffText.isEmpty do
    IO.eprintln diffText
  IO.eprintln ""
  IO.eprintln "Review the change. If it is intended, update the pins in a separate commit (see Scripts/CheckFormalKeys.lean)."
  return 1

end CheckFormalKeys

def main (args : List String) : IO UInt32 := do
  match CheckFormalKeys.parseArgs args with
  | .error e =>
    IO.eprintln s!"error: {e}\n{CheckFormalKeys.usage}"
    return 2
  | .ok .help =>
    IO.println CheckFormalKeys.usage
    return 0
  | .ok .selfTest =>
    CheckFormalKeys.selfTest
    return 0
  | .ok mode =>
    CheckFormalKeys.run mode
