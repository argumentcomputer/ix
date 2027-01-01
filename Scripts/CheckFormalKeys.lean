import Lean

/-! # Verifying-key gate (`Scripts/CheckFormalKeys.lean`)

Fails when the certified Pure Protocol `v7` formal Aiur programs' keys differ from the
committed pins in `tools/formal-aiur.keys`. Replaces `tools/check-formal-keys.sh`.

## What it protects

`tools/formal-aiur.keys` pins, for the certified Pure Protocol `v7` (`Fp^5` + `BLAKE2b-512`
128-bit PQ QROM, `mla=4, lfp=8` contractive `CDHZ25`) IxVM (`ixvm-c` compiled default and
`ixvm-a` Aiur-authored IxVM-A) and recursive aggregation (`aggregation-v7`, `aggregation-v7-a`,
`aggregation-v7-c`) programs, the program identity (the content digest of the compiled artifact),
the BLAKE3 digest and 64-byte `B2M16` digests (`vk-b2m16 <prog>`, `<prog>-vk64`, `<prog>-zk-vk64`,
`<prog>-zk`) of the verifying key under the Pure `v7` STARK parameters (plus `ixvm-c-pin` pinning
the BLAKE3 digest of `tools/ixvm-c.pin.json`, optional Pure `v7` `frontend-*` / `frontend-*-pin`
pins validated against `"protocol": "v7"` `tools/frontend-*.pin.json` and `vk-b2m16` triples, and
optional `binding` / `binding-c` lines). Retired Protocol `v6` (`parameters log_blowup 2 ...`,
`verifier`, `aggregation`, `aggregation-a`, `aggregation-c`, and `shrinker` lines) are rejected
fail-closed. `lake exe formal-keys` (`Tests/FormalKeys.lean`) derives the pin file from the
checkout's programs, and this script compares it with the committed file, requires a valid `ixvm-c`
pin matching `tools/ixvm-c.pin.json`, enforces Pure `v7` + `vk-b2m16` checks on any committed
`frontend-*` pins, and enforces Pure `v7` Lean↔Rust verifying-key parity via
`Tests/Ix/KeyParity.lean` (`key-parity pins` and `key-parity ixa`).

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
  `lake env lean --run Scripts/CheckFormalKeys.lean [--check | --update | --update-tiling2 <BUNDLE_DIR> | --check-tiling2 | --self-test | --help] [--with-aggr-c] [--with-aggr-a] [--binding-proof <128-hex>] [--binding-c <128-hex>]`

Exit codes:
- `0`: all requested checks/updates succeeded (or `--help` / `--self-test` passed).
- `1`: pin mismatch, missing/inconsistent manifest or key file, or Lean↔Rust parity failure
  (or the exit code returned by a failing `lake exe formal-keys` sub-invocation).
- `2`: invalid CLI arguments or usage error.
-/

namespace CheckFormalKeys

open System

def pinRelPath : FilePath := "tools" / "formal-aiur.keys"
def compiledPinRelPath : FilePath := "tools" / "ixvm-c.pin.json"
def frontendAllowlistRelPath : FilePath := "tools" / "frontend.certified-bindings.json"
def frontendAllowlistCount : Nat := 2
def frontendPrograms : Array String := #[
  "frontend-parse",
  "frontend-elab-stx",
  "frontend-elab",
  "frontend-ixon-lite"
]
def frontendPinRelPath (program : String) : FilePath :=
  "tools" / s!"{program}.pin.json"
def frontendExpectedRootName? : String → Option String
  | "frontend-parse"     => some "IxCCAiur.Frontend.verifyParsePure"
  | "frontend-elab-stx"  => some "IxCCAiur.Frontend.verifyElabStxPure"
  | "frontend-elab"      => some "IxCCAiur.Frontend.verifyElabPure"
  | "frontend-ixon-lite" => some "IxCCAiur.Frontend.verifyElabIxonLitePure"
  | _                    => none
def minCompiledFuelErase : Nat := 2 ^ 55
def maxCompiledRowCap : Nat := 2 ^ 39
def maxCompiledCallDepth : Nat := 2 ^ 56
def constFoldFuelSlack : Nat := 1024
def minInlineFuseU32D : Nat := 16

def usage : String :=
  "usage: lake env lean --run Scripts/CheckFormalKeys.lean [--check | --update | --update-tiling2 <BUNDLE_DIR> | --check-tiling2 | --self-test | --help] [--with-aggr-c] [--with-aggr-a] [--binding-proof <64-hex>] [--binding-c <64-hex>]\n\n" ++
  "Verifying-key gate comparing `lake exe formal-keys` output against `tools/formal-aiur.keys`.\n" ++
  "Supports optional pinned `aggregation-a`, `aggregation-c`, `frontend-{parse,elab-stx,elab,ixon-lite}` (+ `-pin`), `binding <64-hex>` (IxVM-A), `binding-c <64-hex>` (IxVM-C), and `lean-tiling2-v1` shrinker lines.\n" ++
  "`--check-tiling2` only re-derives the `lean-tiling2-v1` lines from `tools/ep1-tiling2/` (no build; `--check` does it too)."

inductive Mode where
  | check
  | update
  | updateTiling2 (bundleDir : String)
  | checkTiling2
  | selfTest
  | help
  deriving BEq, Repr

structure Options where
  mode : Mode := .check
  bindingDigest? : Option String := none
  compiledBindingDigest? : Option String := none
  withAggrC : Bool := false
  withAggrA : Bool := false
  deriving BEq, Repr

private def isHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

def isHex64 (s : String) : Bool :=
  s.length == 64 && s.toList.all isHexChar

def parseOptions (args : List String) : Except String Options := go args none none none false false
where
  go : List String → Option Mode → Option String → Option String → Bool → Bool → Except String Options
    | [], mode?, binding?, bindingC?, withAggrC, withAggrA =>
      .ok {
        mode := mode?.getD .check
        bindingDigest? := binding?
        compiledBindingDigest? := bindingC?
        withAggrC
        withAggrA
      }
    | "--check" :: rest, none, binding?, bindingC?, withAggrC, withAggrA =>
      go rest (some .check) binding? bindingC? withAggrC withAggrA
    | "--update" :: rest, none, binding?, bindingC?, withAggrC, withAggrA =>
      go rest (some .update) binding? bindingC? withAggrC withAggrA
    | "--update-tiling2" :: dir :: rest, none, binding?, bindingC?, withAggrC, withAggrA =>
      if dir.isEmpty then .error "--update-tiling2 requires a bundle directory"
      else go rest (some (.updateTiling2 dir)) binding? bindingC? withAggrC withAggrA
    | "--update-tiling2" :: [], _, _, _, _, _ =>
      .error "--update-tiling2 requires a bundle directory"
    | "--check-tiling2" :: rest, none, binding?, bindingC?, withAggrC, withAggrA =>
      go rest (some .checkTiling2) binding? bindingC? withAggrC withAggrA
    | "--self-test" :: rest, none, binding?, bindingC?, withAggrC, withAggrA =>
      go rest (some .selfTest) binding? bindingC? withAggrC withAggrA
    | "--help" :: rest, none, binding?, bindingC?, withAggrC, withAggrA
    | "-h" :: rest, none, binding?, bindingC?, withAggrC, withAggrA =>
      go rest (some .help) binding? bindingC? withAggrC withAggrA
    | "--with-aggr-c" :: rest, mode?, binding?, bindingC?, _, withAggrA =>
      go rest mode? binding? bindingC? true withAggrA
    | "--with-aggr-a" :: rest, mode?, binding?, bindingC?, withAggrC, _ =>
      go rest mode? binding? bindingC? withAggrC true
    | "--binding-proof" :: digest :: rest, mode?, none, bindingC?, withAggrC, withAggrA =>
      if isHex64 digest then
        go rest mode? (some digest.toLower) bindingC? withAggrC withAggrA
      else
        .error s!"--binding-proof expects a 64-character hex digest, got '{digest}'"
    | "--binding-proof" :: [], _, _, _, _, _ =>
      .error "--binding-proof requires a 64-character hex digest"
    | "--binding-proof" :: _ :: _, _, some _, _, _, _ =>
      .error "--binding-proof specified more than once"
    | "--binding-c" :: digest :: rest, mode?, binding?, none, withAggrC, withAggrA =>
      if isHex64 digest then
        go rest mode? binding? (some digest.toLower) withAggrC withAggrA
      else
        .error s!"--binding-c expects a 64-character hex digest, got '{digest}'"
    | "--binding-c" :: [], _, _, _, _, _ =>
      .error "--binding-c requires a 64-character hex digest"
    | "--binding-c" :: _ :: _, _, _, some _, _, _ =>
      .error "--binding-c specified more than once"
    | other, _, _, _, _, _ => .error s!"unexpected arguments: {" ".intercalate other}"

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

/-- Extract and validate the optional `binding-c <64-hex>` line for compiled
`IxVM-C` from a pin file, returning `(bodyWithoutBindingC, compiledBindingDigest?)`.
Refuses malformed or duplicate `binding-c` lines. -/
def splitCompiledBindingLine (text : String) : Except String (String × Option String) := do
  let mut kept : Array String := #[]
  let mut found : Option String := none
  for raw in text.splitOn "\n" do
    let trimmed := raw.trimAscii.toString
    if trimmed.startsWith "binding-c " || trimmed == "binding-c" then
      if found.isSome then
        throw "compiled IxVM binding proof is pinned twice"
      match trimmed.splitOn " " with
      | ["binding-c", digest] =>
        unless isHex64 digest do
          throw s!"malformed binding-c pin line `{trimmed}`"
        found := some digest.toLower
      | _ => throw s!"malformed binding-c pin line `{trimmed}`"
    else
      kept := kept.push raw
  return ("\n".intercalate kept.toList, found)

/-- Attach an optional `binding-c <64-hex>` line to rendered pin-file text. -/
def withCompiledBindingLine (text : String) (binding? : Option String) : String :=
  match binding? with
  | none => text
  | some digest =>
    let base := if text.endsWith "\n" then text else text ++ "\n"
    base ++ s!"binding-c {digest}\n"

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
  "IX_FRONTEND_PARSE_ARTIFACT",
  "IX_FRONTEND_ELAB_STX_ARTIFACT",
  "IX_FRONTEND_ELAB_ARTIFACT",
  "IX_FRONTEND_IXON_LITE_ARTIFACT",
  "IX_AIUR_PIN",
  "IX_AIUR_PIN_DIGEST",
  "IX_AIUR_ALLOW_UNSIGNED_PIN",
  "IX_AIUR_ADVICE",
  "IX_AIUR_CIRCUIT_VERDICT",
  "IX_PROVER_EXECUTOR",
  "MULTI_STARK_PREPROC_CACHE_DIR"
]

private def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

private def isLowerHex64 (s : String) : Bool :=
  s.length == 64 && s.all isLowerHexChar

private def isLowerHex128 (s : String) : Bool :=
  s.length == 128 && s.all isLowerHexChar

/-- Partition `text` into lines without `vk-b2m16 <program> <128-lower-hex>` pins and the
validated `(program, digest128)` pairs. Refuses malformed or duplicate `vk-b2m16` lines. -/
def splitOptionalVkB2m16Lines (text : String) : Except String (String × Array (String × String)) := do
  let mut kept : Array String := #[]
  let mut found : Array (String × String) := #[]
  for raw in text.splitOn "\n" do
    let trimmed := raw.trimAscii.toString
    if trimmed.startsWith "vk-b2m16 " || trimmed == "vk-b2m16" then
      match trimmed.splitOn " " with
      | ["vk-b2m16", program, digest] =>
        if program.isEmpty then
          throw s!"malformed `vk-b2m16` pin line `{trimmed}`"
        unless isLowerHex128 digest do
          throw s!"malformed `vk-b2m16` pin line `{trimmed}` (expected 128-char lowercase hex digest)"
        if found.any (·.1 == program) then
          throw s!"duplicate `vk-b2m16` pin line for `{program}` in tools/formal-aiur.keys"
        found := found.push (program, digest)
      | _ => throw s!"malformed `vk-b2m16` pin line `{trimmed}` (expected `vk-b2m16 <program> <128-hex>`)"
    else
      kept := kept.push raw
  return ("\n".intercalate kept.toList, found)

/-- Merge freshly derived `vk-b2m16` digests over existing committed ones (fresh wins). -/
def mergeVkB2m16Lines (actual existing : Array (String × String)) : Array (String × String) := Id.run do
  let mut out := actual
  for (prog, dig) in existing do
    unless out.any (·.1 == prog) do
      out := out.push (prog, dig)
  return out

/-- Re-insert `vk-b2m16 <program> <128-hex>` lines directly after each matching `<program> `
line (matching `Ix.Cli.FormalKeys.render`), or at the end if the program line is absent. -/
def withOptionalVkB2m16Lines (base : String) (entries : Array (String × String)) : String := Id.run do
  if entries.isEmpty then return base
  let mut out : Array String := #[]
  let mut placed : Array String := #[]
  for raw in base.splitOn "\n" do
    out := out.push raw
    let trimmed := raw.trimAscii.toString
    let head := (trimmed.splitOn " ").headD ""
    if let some (_, dig) := entries.find? (·.1 == head) then
      unless placed.contains head do
        out := out.push s!"vk-b2m16 {head} {dig}"
        placed := placed.push head
  let remaining := entries.filter fun (prog, _) => !placed.contains prog
  if remaining.isEmpty then
    return "\n".intercalate out.toList
  let mut text := "\n".intercalate out.toList
  unless text.endsWith "\n" do
    text := text ++ "\n"
  for (prog, dig) in remaining do
    text := text ++ s!"vk-b2m16 {prog} {dig}\n"
  return text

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

/-- Insert a validated `ixvm-c` pin line directly after the `ixvm-a ...` line (or at the end if
none is found), preserving trailing newline. -/
def withCompiledPin (base : String) (line : String) : String :=
  let parts := base.splitOn "\n"
  let rec insertAfterIxvm : List String → List String
    | [] => [line, ""]
    | [last] => if last.isEmpty then [line, ""] else [last, line]
    | h :: t =>
      if h.trimAscii.toString.startsWith "ixvm-a " then
        h :: line :: t
      else
        h :: insertAfterIxvm t
  "\n".intercalate (insertAfterIxvm parts)

def v7ParametersLine : String :=
  "parameters protocol v7 log_blowup 3 max_log_arity 4 log_final_poly_len 8 num_queries 187 query_pow_bits 28"

def retiredV6ProgramNames : Array String :=
  #["verifier", "aggregation", "aggregation-a", "aggregation-c"]

/-- Reject retired Protocol `v6` pin-file entries (`parameters log_blowup 2 ...`,
`shrinker ...`, and `v6` `verifier`/`aggregation`/`aggregation-a`/`aggregation-c` lines)
fail-closed so `tools/formal-aiur.keys` remains Pure `v7` (`mla=4, lfp=8`). -/
def rejectRetiredV6KeyLines (text : String) : Except String Unit := do
  for raw in text.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then continue
    if line == "parameters log_blowup 2 num_queries 128" then
      throw "retired Protocol v6 `parameters log_blowup 2 num_queries 128` line is forbidden in Pure v7 tools/formal-aiur.keys"
    let head := (line.splitOn " ").headD ""
    if head == "shrinker" then
      throw s!"retired Protocol v6 `shrinker` pin line is forbidden in Pure v7 tools/formal-aiur.keys: `{line}`"
    if retiredV6ProgramNames.contains head then
      throw s!"retired Protocol v6 program pin `{head}` is forbidden in Pure v7 tools/formal-aiur.keys"
  return ()

/-- Parse and validate an optional fixed-IxVM-C Pure `v7` aggregation pin line:
`aggregation-v7-c <64-lower-hex-package-blake3> <64-lower-hex-vk-blake3> <entry-nat>`. -/
def parseCompiledAggrPinLine (line : String) : Except String CompiledIxvmKeyPin := do
  let trimmed := line.trimAscii.toString
  match trimmed.splitOn " " with
  | ["aggregation-v7-c", identity, key, entryStr] =>
    unless isLowerHex64 identity && isLowerHex64 key do
      throw s!"malformed `aggregation-v7-c` pin line `{trimmed}` (expected 64-char lowercase hex digests)"
    match entryStr.toNat? with
    | some entry => return { identity, key, entry, rawLine := trimmed }
    | none => throw s!"malformed `aggregation-v7-c` pin line `{trimmed}` (invalid entry index `{entryStr}`)"
  | _ =>
    throw s!"malformed `aggregation-v7-c` pin line `{trimmed}` (expected `aggregation-v7-c <64-hex-id> <64-hex-vk> <entry-nat>`)"

/-- Partition `text` into non-`aggregation-v7-c` lines and an optional `aggregation-v7-c` pin line,
failing closed on duplicate or malformed `aggregation-v7-c` lines. -/
def splitOptionalCompiledAggrPin (text : String) :
    Except String (String × Option CompiledIxvmKeyPin) := do
  let mut kept : Array String := #[]
  let mut found? : Option CompiledIxvmKeyPin := none
  for raw in text.splitOn "\n" do
    let trimmed := raw.trimAscii.toString
    if trimmed.startsWith "aggregation-v7-c " || trimmed == "aggregation-v7-c" then
      if found?.isSome then
        throw "duplicate `aggregation-v7-c` pin line in tools/formal-aiur.keys"
      let pin ← parseCompiledAggrPinLine trimmed
      found? := some pin
    else
      kept := kept.push raw
  return ("\n".intercalate kept.toList, found?)

/-- Parse and validate an optional fixed-IxVM-A Pure `v7` aggregation pin line:
`aggregation-v7-a <64-lower-hex-package-blake3> <64-lower-hex-vk-blake3> <entry-nat>`. -/
def parseIxvmAAggrPinLine (line : String) : Except String CompiledIxvmKeyPin := do
  let trimmed := line.trimAscii.toString
  match trimmed.splitOn " " with
  | ["aggregation-v7-a", identity, key, entryStr] =>
    unless isLowerHex64 identity && isLowerHex64 key do
      throw s!"malformed `aggregation-v7-a` pin line `{trimmed}` (expected 64-char lowercase hex digests)"
    match entryStr.toNat? with
    | some entry => return { identity, key, entry, rawLine := trimmed }
    | none => throw s!"malformed `aggregation-v7-a` pin line `{trimmed}` (invalid entry index `{entryStr}`)"
  | _ =>
    throw s!"malformed `aggregation-v7-a` pin line `{trimmed}` (expected `aggregation-v7-a <64-hex-id> <64-hex-vk> <entry-nat>`)"

/-- Partition `text` into non-`aggregation-v7-a` lines and an optional `aggregation-v7-a` pin line,
failing closed on duplicate or malformed `aggregation-v7-a` lines. -/
def splitOptionalIxvmAAggrPin (text : String) :
    Except String (String × Option CompiledIxvmKeyPin) := do
  let mut kept : Array String := #[]
  let mut found? : Option CompiledIxvmKeyPin := none
  for raw in text.splitOn "\n" do
    let trimmed := raw.trimAscii.toString
    if trimmed.startsWith "aggregation-v7-a " || trimmed == "aggregation-v7-a" then
      if found?.isSome then
        throw "duplicate `aggregation-v7-a` pin line in tools/formal-aiur.keys"
      let pin ← parseIxvmAAggrPinLine trimmed
      found? := some pin
    else
      kept := kept.push raw
  return ("\n".intercalate kept.toList, found?)

/-- Insert an optional validated `aggregation-v7-a` pin line directly after `aggregation-v7 ...`
(or at the end if absent), preserving trailing newline. -/
def withOptionalIxvmAAggrPin (base : String) (pin? : Option CompiledIxvmKeyPin) : String :=
  match pin? with
  | none => base
  | some pin =>
    let line := pin.rawLine
    let parts := base.splitOn "\n"
    let rec insertAfterAggr : List String → List String
      | [] => [line, ""]
      | [last] => if last.isEmpty then [line, ""] else [last, line]
      | h :: t =>
        if h.trimAscii.toString.startsWith "aggregation-v7 " then
          h :: line :: t
        else
          h :: insertAfterAggr t
    "\n".intercalate (insertAfterAggr parts)

/-- Insert an optional validated `aggregation-v7-c` pin line directly after `aggregation-v7-a ...`
(or after `aggregation-v7 ...` if `aggregation-v7-a` is absent, or at the end), preserving trailing newline. -/
def withOptionalCompiledAggrPin (base : String) (pin? : Option CompiledIxvmKeyPin) : String :=
  match pin? with
  | none => base
  | some pin =>
    let line := pin.rawLine
    let parts := base.splitOn "\n"
    let hasAggrA := parts.any fun l => l.trimAscii.toString.startsWith "aggregation-v7-a "
    let anchor := if hasAggrA then "aggregation-v7-a " else "aggregation-v7 "
    let rec insertAfterAggr : List String → List String
      | [] => [line, ""]
      | [last] => if last.isEmpty then [line, ""] else [last, line]
      | h :: t =>
        if h.trimAscii.toString.startsWith anchor then
          h :: line :: t
        else
          h :: insertAfterAggr t
    "\n".intercalate (insertAfterAggr parts)

/-- Re-insert an optional validated `ixvm-c-pin <64-hex>` line directly after `ixvm-c ...`
(or after `ixvm-a ...` / at the end if absent), preserving trailing newline. -/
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

/-- Parsed optional certified frontend circuit pin entry from `tools/formal-aiur.keys`:
`<prog> <64-lower-hex-package-blake3> <64-lower-hex-vk-blake3> <entry-nat>`,
where `<prog>` is one of `frontendPrograms`. -/
structure FrontendKeyPin where
  program : String
  identity : String
  key : String
  entry : Nat
  rawLine : String
  deriving BEq, Repr

/-- Extracted optional frontend circuit key pins (`frontend-*`) and provenance-pin file digests
(`frontend-*-pin`) from `tools/formal-aiur.keys`. -/
structure FrontendPins where
  keys : Array FrontendKeyPin := #[]
  pinDigests : Array (String × String) := #[]
  deriving BEq, Repr

def FrontendPins.isEmpty (fp : FrontendPins) : Bool :=
  fp.keys.isEmpty && fp.pinDigests.isEmpty

def FrontendPins.findKey? (fp : FrontendPins) (program : String) : Option FrontendKeyPin :=
  fp.keys.find? (·.program == program)

def FrontendPins.findPinDigest? (fp : FrontendPins) (program : String) : Option String :=
  (fp.pinDigests.find? (·.1 == program)).map (·.2)

/-- Parse and validate a `frontend-*` key pin line:
`<prog> <64-lower-hex-package-blake3> <64-lower-hex-vk-blake3> <entry-nat>`. -/
def parseFrontendKeyPinLine (line : String) : Except String FrontendKeyPin := do
  let trimmed := line.trimAscii.toString
  match trimmed.splitOn " " with
  | [program, identity, key, entryStr] =>
    unless frontendPrograms.contains program do
      throw s!"unknown frontend pin program `{program}` in `{trimmed}`"
    unless isLowerHex64 identity && isLowerHex64 key do
      throw s!"malformed `{program}` pin line `{trimmed}` (expected 64-char lowercase hex digests)"
    match entryStr.toNat? with
    | some entry => return { program, identity, key, entry, rawLine := trimmed }
    | none => throw s!"malformed `{program}` pin line `{trimmed}` (invalid entry index `{entryStr}`)"
  | head :: _ =>
    unless frontendPrograms.contains head do
      throw s!"unknown frontend pin program `{head}` in `{trimmed}`"
    throw s!"malformed `{head}` pin line `{trimmed}` (expected `{head} <64-hex-id> <64-hex-vk> <entry-nat>`)"
  | [] =>
    throw s!"malformed frontend pin line `{trimmed}`"

/-- Parse and validate a `frontend-*-pin` provenance-pin digest line:
`<prog>-pin <64-lower-hex-pin-json-blake3>`. Returns `(prog, digest)`. -/
def parseFrontendPinDigestLine (line : String) : Except String (String × String) := do
  let trimmed := line.trimAscii.toString
  match trimmed.splitOn " " with
  | [pinKey, digest] =>
    let some program := frontendPrograms.find? (fun p => pinKey == p ++ "-pin")
      | throw s!"unknown frontend provenance pin key `{pinKey}` in `{trimmed}`"
    unless isLowerHex64 digest do
      throw s!"malformed `{pinKey}` line `{trimmed}` (expected 64-char lowercase hex)"
    return (program, digest)
  | head :: _ =>
    unless frontendPrograms.any (fun p => head == p ++ "-pin") do
      throw s!"unknown frontend provenance pin key `{head}` in `{trimmed}`"
    throw s!"malformed `{head}` line `{trimmed}` (expected `{head} <64-hex>`)"
  | [] =>
    throw s!"malformed frontend provenance pin line `{trimmed}`"

/-- Partition `text` into lines without `frontend-*` / `frontend-*-pin` pins and the validated
`FrontendPins` collection. Fails closed on unknown `frontend-*` keys, malformed lines, duplicate
pins, or orphan `<prog>-pin` lines without a corresponding `<prog>` key pin. -/
def splitOptionalFrontendPins (text : String) : Except String (String × FrontendPins) := do
  let mut kept : Array String := #[]
  let mut keys : Array FrontendKeyPin := #[]
  let mut pinDigests : Array (String × String) := #[]
  for raw in text.splitOn "\n" do
    let trimmed := raw.trimAscii.toString
    let head := (trimmed.splitOn " ").headD ""
    if head.startsWith "frontend-" then
      if head.endsWith "-pin" then
        let (program, digest) ← parseFrontendPinDigestLine trimmed
        if pinDigests.any (·.1 == program) then
          throw s!"duplicate `{program}-pin` line in tools/formal-aiur.keys"
        pinDigests := pinDigests.push (program, digest)
      else
        let pin ← parseFrontendKeyPinLine trimmed
        if keys.any (·.program == pin.program) then
          throw s!"duplicate `{pin.program}` pin line in tools/formal-aiur.keys"
        keys := keys.push pin
    else
      kept := kept.push raw
  for (program, _) in pinDigests do
    unless keys.any (·.program == program) do
      throw s!"orphan `{program}-pin` line in tools/formal-aiur.keys without matching `{program}` pin"
  return ("\n".intercalate kept.toList, { keys, pinDigests })

/-- Verify that every committed `frontend-*` key pin has a matching `<prog>-pin` provenance digest
line (matching `Ix/Cli/FormalAiur.lean`, which refuses to authenticate `tools/frontend-*.pin.json`
without a committed `<prog>-pin` BLAKE3 digest) and vice versa. -/
def checkFrontendPinPairing (fp : FrontendPins) : Except String Unit := do
  for pin in fp.keys do
    if (fp.findPinDigest? pin.program).isNone then
      throw s!"{pinRelPath} pins `{pin.program}` without required `{pin.program}-pin <64-hex>` provenance digest"
  for (program, _) in fp.pinDigests do
    if (fp.findKey? program).isNone then
      throw s!"orphan `{program}-pin` line in {pinRelPath} without matching `{program}` pin"
  return ()

/-- Render `FrontendPins` lines in canonical `frontendPrograms` order (each `<prog>` followed
immediately by its `<prog>-pin` line when present). -/
def renderFrontendPinLines (fp : FrontendPins) : List String := Id.run do
  let mut lines : List String := []
  for program in frontendPrograms do
    if let some pin := fp.findKey? program then
      lines := lines ++ [pin.rawLine]
      if let some digest := fp.findPinDigest? program then
        lines := lines ++ [s!"{program}-pin {digest}"]
  return lines

/-- Re-insert optional validated `frontend-*` and `frontend-*-pin` lines directly after
`aggregation-v7-c ...` (or after `aggregation-v7-a ...` / `aggregation-v7 ...` if absent, or at the end),
preserving trailing newline. -/
def withOptionalFrontendPins (base : String) (fp : FrontendPins) : String :=
  let extra := renderFrontendPinLines fp
  if extra.isEmpty then base
  else
    let parts := base.splitOn "\n"
    let hasAggrC := parts.any fun l => l.trimAscii.toString.startsWith "aggregation-v7-c "
    let hasAggrA := parts.any fun l => l.trimAscii.toString.startsWith "aggregation-v7-a "
    let anchor := if hasAggrC then "aggregation-v7-c " else if hasAggrA then "aggregation-v7-a " else "aggregation-v7 "
    let rec insertAfterAnchor : List String → List String
      | [] => extra ++ [""]
      | [last] => if last.isEmpty then extra ++ [""] else [last] ++ extra
      | h :: t =>
        if h.trimAscii.toString.startsWith anchor then
          h :: extra ++ t
        else
          h :: insertAfterAnchor t
    "\n".intercalate (insertAfterAnchor parts)

/-- Resolve frontend pins written by `--update`: for each canonical program in `frontendPrograms`,
prefer a freshly derived key pin over an existing committed one; for its provenance-pin digest,
prefer a freshly derived digest, then the current on-disk `tools/<prog>.pin.json` BLAKE3 digest,
then any existing committed `<prog>-pin` digest. -/
def resolveUpdatedFrontendPins (actual existing : FrontendPins)
    (freshPinDigests : Array (String × String)) : FrontendPins := Id.run do
  let mut keys : Array FrontendKeyPin := #[]
  let mut pinDigests : Array (String × String) := #[]
  for program in frontendPrograms do
    if let some pin := (actual.findKey? program).orElse (fun _ => existing.findKey? program) then
      keys := keys.push pin
      let fresh? := (freshPinDigests.find? (·.1 == program)).map (·.2)
      let dig? := (actual.findPinDigest? program).orElse
        (fun _ => fresh?.orElse (fun _ => existing.findPinDigest? program))
      if let some d := dig? then
        pinDigests := pinDigests.push (program, d)
  return { keys, pinDigests }

/-- Parsed `tools/ixvm-c.pin.json` (`ixcc-aiur-pin/1`) certified provenance summary.
`vkBlake3?` is optional because raw `ixcc-aiur` output emits `package_blake3` and `entry_index`
without running STARK keygen; when present (non-null), it must match `ixvm-c`'s VK digest. -/
structure ParsedCompiledIxvmPinJson where
  packageBlake3 : String
  vkBlake3? : Option String
  entryIndex : Nat
  deriving BEq, Repr

/-- Exact grouped call-depth bound `(rowCap * inlinedFnCount) * (maxExpandDepth + 1) + maxExpandDepth`,
matching `CertifiedBuild.groupedCallDepthVal`. -/
def groupedCallDepth (rowCap inlinedFnCount maxExpandDepth : Nat) : Nat :=
  (rowCap * inlinedFnCount) * (maxExpandDepth + 1) + maxExpandDepth

/-- Decidable grouped call-depth cap check (matching `Ix.Cli.FormalAiur.checkGroupedCallDepthCap`
and `crates/ixvm/src/pin.rs::check_grouped_call_depth_cap`):
- when `inlineFuse = false`: `groupedCallDepth rowCap inlinedFnCount maxExpandDepth + 1 ≤ 2^56`;
- when `inlineFuse = true`: `u32D ≥ 16` and
  `8 * groupedCallDepth rowCap inlinedFnCount maxExpandDepth + 15 * u32D + 22 + 1 ≤ 2^56`. -/
def checkGroupedCallDepthCap (inlineFuse : Bool)
    (rowCap inlinedFnCount maxExpandDepth u32D : Nat) : Bool :=
  if inlineFuse && u32D < minInlineFuseU32D then false
  else
    let d := groupedCallDepth rowCap inlinedFnCount maxExpandDepth
    let eff := if inlineFuse then 8 * d + 15 * u32D + 22 else d
    decide (eff + 1 ≤ maxCompiledCallDepth)

/-- Re-evaluate `CertifiedBuild.checkStaticHfuelParametric`:
`rowCap * slope + slack ≤ minFuel` (with `+ 1024` constant-fold fuel slack when `constFold = true`). -/
def checkStaticHfuelParametric (inlineFuse : Bool)
    (rowCap minFuel inlinedFnCount maxExpandDepth
     bindSlope bindSlack ptrSlope ptrSlack romDepth u32D : Nat)
    (constFold : Bool := false) : Bool :=
  let slope :=
    if inlineFuse then 8 * (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)
    else (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)
  let cfSlack := if constFold then constFoldFuelSlack else 0
  let slack :=
    (if inlineFuse then
      (bindSlope + 1) * (8 * maxExpandDepth + 15 * u32D + 22) +
        Nat.max bindSlack (ptrSlope * romDepth + ptrSlack)
    else
      (bindSlope + 1) * maxExpandDepth +
        Nat.max bindSlack (ptrSlope * romDepth + ptrSlack)) + cfSlack
  decide (rowCap * slope + slack ≤ minFuel)

/-- Parse `tools/ixvm-c.pin.json` (`ixcc-aiur-pin/1`), enforcing all certified compiled-IxVM
provenance invariants (including boolean `const_fold` and `inline_fuse`, `u32_d ≥ 16` when
`inline_fuse = true`, `checkGroupedCallDepthCap`, and `checkStaticHfuelParametric`) and
returning its `(package_blake3, vk_blake3?, entry_index)` summary. -/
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
  let reqAnyBool (field : String) : Except String Bool :=
    (j.getObjValAs? Bool field).mapError fun _ =>
      s!"{pinPath}: missing or invalid boolean '{field}'"
  let reqNat (field : String) : Except String Nat :=
    (j.getObjValAs? Nat field).mapError fun _ =>
      s!"{pinPath}: missing or invalid natural number '{field}'"
  reqBool "certified_build" true
  reqBool "certified_artifact" true
  reqBool "params_entry" true
  let constFold ← reqAnyBool "const_fold"
  let inlineFuse ← reqAnyBool "inline_fuse"
  let vectorized ← reqAnyBool "vectorized"
  let vecCount ← reqNat "vectorized_count"
  unless vectorized == (vecCount != 0) do
    throw s!"{pinPath}: vectorized={vectorized} inconsistent with vectorized_count={vecCount}"
  reqBool "static_hfuel_ok" true
  let fuelErase ← reqNat "fuel_erase_min"
  unless fuelErase ≥ minCompiledFuelErase do
    throw s!"{pinPath}: fuel_erase_min={fuelErase} (required >= {minCompiledFuelErase})"
  let rowCap ← reqNat "row_cap"
  unless rowCap ≥ 1 && rowCap ≤ maxCompiledRowCap do
    throw s!"{pinPath}: row_cap={rowCap} out of certified range 1..={maxCompiledRowCap}"
  let inlinedFnCount ← reqNat "inlined_fn_count"
  unless inlinedFnCount ≥ 1 do
    throw s!"{pinPath}: inlined_fn_count={inlinedFnCount} (must be >= 1)"
  let maxExpandDepth ← reqNat "max_expand_depth"
  let bindSlope ← reqNat "bind_slope"
  let bindSlack ← reqNat "bind_slack"
  let ptrSlope ← reqNat "ptr_slope"
  let ptrSlack ← reqNat "ptr_slack"
  let romDepth ← reqNat "rom_depth"
  let u32D ← reqNat "u32_d"
  match j.getObjVal? "rom_depth_per_row" with
  | .error _ | .ok .null => pure ()
  | .ok v =>
    match v.getNat? with
    | .ok rdpr =>
      unless romDepth == rowCap * rdpr do
        throw s!"{pinPath}: rom_depth_per_row={rdpr} inconsistent with rom_depth={romDepth} at row_cap={rowCap}"
    | .error _ => throw s!"{pinPath}: invalid natural number 'rom_depth_per_row'"
  if inlineFuse && u32D < minInlineFuseU32D then
    throw s!"{pinPath}: u32_d={u32D} (required >= {minInlineFuseU32D} when inline_fuse=true)"
  unless checkGroupedCallDepthCap inlineFuse rowCap inlinedFnCount maxExpandDepth u32D do
    throw s!"{pinPath}: grouped call depth exceeds natLimit {maxCompiledCallDepth} (2^56)"
  unless checkStaticHfuelParametric inlineFuse rowCap fuelErase inlinedFnCount maxExpandDepth
      bindSlope bindSlack ptrSlope ptrSlack romDepth u32D constFold do
    throw s!"{pinPath}: static_hfuel_ok parametric clock bound failed"
  let optBool (field : String) : Except String (Option Bool) :=
    match j.getObjVal? field with
    | .ok (.bool b) => pure (some b)
    | .ok .null | .error _ => pure none
    | .ok _ => throw s!"{pinPath}: invalid boolean '{field}'"
  let paramsStreamEntry? ← optBool "params_stream_entry"
  let byteListElim? ← optBool "byte_list_elim"
  if paramsStreamEntry? == some true && byteListElim? != some true then
    throw s!"{pinPath}: params_stream_entry=true requires byte_list_elim=true under certified IxVM"
  if byteListElim? == some true && paramsStreamEntry? != some true then
    throw s!"{pinPath}: byte_list_elim=true requires params_stream_entry=true under certified IxVM"
  if byteListElim? == some true && !inlineFuse then
    throw s!"{pinPath}: byte_list_elim=true requires inline_fuse=true under certified IxVM"
  for forbiddenFlag in #["recursive_entry", "bignat_proof_fragment"] do
    match j.getObjVal? forbiddenFlag with
    | .ok (.bool true) => throw s!"{pinPath}: {forbiddenFlag}=true is forbidden under certified IxVM"
    | .ok (.bool false) | .ok .null | .error _ => pure ()
    | .ok _ => throw s!"{pinPath}: invalid boolean '{forbiddenFlag}'"
  for aggrKey in #["aggregation_envelope_version", "aggregation_range_shape",
      "aggregation_wrap_shape", "aggregation_pair_shape"] do
    match j.getObjVal? aggrKey with
    | .ok .null | .error _ => pure ()
    | .ok _ => throw s!"{pinPath}: {aggrKey} is forbidden under certified IxVM"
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

/-- Parse `tools/frontend-*.pin.json` (`ixcc-aiur-pin/1`), enforcing all unfused certified
frontend provenance invariants: `format = "ixcc-aiur-pin/1"`, `entry = "IxVM::verify_claim"`,
`package_blake3`, `program_blake3`, `root_address`, required single-element `roots` matching
`expectedRootName?` (when provided), `certified_bindings_allowlist_count = 2`,
`certified_bindings_allowlist_blake3 = expectedAllowlistDigest`, `certified_build = true`,
`certified_artifact = true`, `params_entry = true`, `const_fold = false`, `inline_fuse = false`,
`join_point_inline ≠ true`, `static_hfuel_ok = true`, `fuel_erase_min ≥ 2^55`,
`row_cap ∈ 1..=2^39`, `inlined_fn_count ≥ 1`, re-evaluated `checkGroupedCallDepthCap` and
`checkStaticHfuelParametric`, consistent `vectorized` / `vectorized_count`, and zero forbidden
stream/recursive/fragment/aggregation markers. -/
def parseFrontendPinJson (pinPath pinText expectedAllowlistDigest : String)
    (expectedRootName? : Option String := none) :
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
  let prog ← (j.getObjValAs? String "program_blake3").mapError fun _ =>
    s!"{pinPath}: missing or invalid 'program_blake3'"
  unless isLowerHex64 prog do
    throw s!"{pinPath}: malformed program_blake3 '{prog}'"
  let vk? : Option String ← match j.getObjVal? "vk_blake3" with
    | .error _ | .ok .null => pure none
    | .ok (.str vk) =>
      unless isLowerHex64 vk do
        throw s!"{pinPath}: malformed vk_blake3 '{vk}'"
      pure (some vk)
    | .ok _ => throw s!"{pinPath}: invalid 'vk_blake3' field"
  let entryIdx ← (j.getObjValAs? Nat "entry_index").mapError fun _ =>
    s!"{pinPath}: missing or invalid 'entry_index'"
  let rootAddr ← (j.getObjValAs? String "root_address").mapError fun _ =>
    s!"{pinPath}: missing or invalid 'root_address'"
  unless isLowerHex64 rootAddr do
    throw s!"{pinPath}: malformed root_address '{rootAddr}'"
  if let some wantRoot := expectedRootName? then
    let elems ← (j.getObjVal? "roots" >>= (·.getArr?)).mapError fun _ =>
      s!"{pinPath}: missing or invalid 'roots' array (expected ['{wantRoot}'])"
    match elems.toList with
    | [.str r] =>
      unless r == wantRoot do
        throw s!"{pinPath}: roots=['{r}'] (expected ['{wantRoot}'])"
    | _ =>
      throw s!"{pinPath}: invalid 'roots' array (expected single root ['{wantRoot}'])"
  let alCount ← (j.getObjValAs? Nat "certified_bindings_allowlist_count").mapError fun _ =>
    s!"{pinPath}: missing or invalid 'certified_bindings_allowlist_count'"
  unless alCount == frontendAllowlistCount do
    throw s!"{pinPath}: certified_bindings_allowlist_count={alCount} (required {frontendAllowlistCount})"
  let alDigest ← (j.getObjValAs? String "certified_bindings_allowlist_blake3").mapError fun _ =>
    s!"{pinPath}: missing or invalid 'certified_bindings_allowlist_blake3'"
  unless isLowerHex64 alDigest do
    throw s!"{pinPath}: malformed certified_bindings_allowlist_blake3 '{alDigest}'"
  unless alDigest == expectedAllowlistDigest do
    throw s!"{pinPath}: certified_bindings_allowlist_blake3 ({alDigest}) != {frontendAllowlistRelPath} ({expectedAllowlistDigest})"
  let reqBool (field : String) (want : Bool) : Except String Unit := do
    let v ← (j.getObjValAs? Bool field).mapError fun _ =>
      s!"{pinPath}: missing or invalid boolean '{field}'"
    unless v == want do
      throw s!"{pinPath}: {field}={v} (required {want})"
  let reqAnyBool (field : String) : Except String Bool :=
    (j.getObjValAs? Bool field).mapError fun _ =>
      s!"{pinPath}: missing or invalid boolean '{field}'"
  let reqNat (field : String) : Except String Nat :=
    (j.getObjValAs? Nat field).mapError fun _ =>
      s!"{pinPath}: missing or invalid natural number '{field}'"
  reqBool "certified_build" true
  reqBool "certified_artifact" true
  reqBool "params_entry" true
  reqBool "const_fold" false
  reqBool "inline_fuse" false
  match j.getObjVal? "join_point_inline" with
  | .error _ | .ok .null | .ok (.bool false) => pure ()
  | .ok (.bool true) =>
    throw s!"{pinPath}: join_point_inline=true is forbidden under certified frontend policy"
  | .ok _ =>
    throw s!"{pinPath}: invalid boolean 'join_point_inline'"
  let vectorized ← reqAnyBool "vectorized"
  let vecCount ← reqNat "vectorized_count"
  unless vectorized == (vecCount != 0) do
    throw s!"{pinPath}: vectorized={vectorized} inconsistent with vectorized_count={vecCount}"
  reqBool "static_hfuel_ok" true
  let fuelErase ← reqNat "fuel_erase_min"
  unless fuelErase ≥ minCompiledFuelErase do
    throw s!"{pinPath}: fuel_erase_min={fuelErase} (required >= {minCompiledFuelErase})"
  let rowCap ← reqNat "row_cap"
  unless rowCap ≥ 1 && rowCap ≤ maxCompiledRowCap do
    throw s!"{pinPath}: row_cap={rowCap} out of certified range 1..={maxCompiledRowCap}"
  let inlinedFnCount ← reqNat "inlined_fn_count"
  unless inlinedFnCount ≥ 1 do
    throw s!"{pinPath}: inlined_fn_count={inlinedFnCount} (must be >= 1)"
  let maxExpandDepth ← reqNat "max_expand_depth"
  let bindSlope ← reqNat "bind_slope"
  let bindSlack ← reqNat "bind_slack"
  let ptrSlope ← reqNat "ptr_slope"
  let ptrSlack ← reqNat "ptr_slack"
  let romDepth ← reqNat "rom_depth"
  let u32D ← reqNat "u32_d"
  match j.getObjVal? "rom_depth_per_row" with
  | .error _ | .ok .null => pure ()
  | .ok v =>
    match v.getNat? with
    | .ok rdpr =>
      unless romDepth == rowCap * rdpr do
        throw s!"{pinPath}: rom_depth_per_row={rdpr} inconsistent with rom_depth={romDepth} at row_cap={rowCap}"
    | .error _ => throw s!"{pinPath}: invalid natural number 'rom_depth_per_row'"
  unless checkGroupedCallDepthCap false rowCap inlinedFnCount maxExpandDepth u32D do
    throw s!"{pinPath}: grouped call depth exceeds natLimit {maxCompiledCallDepth} (2^56)"
  unless checkStaticHfuelParametric false rowCap fuelErase inlinedFnCount maxExpandDepth
      bindSlope bindSlack ptrSlope ptrSlack romDepth u32D false do
    throw s!"{pinPath}: static_hfuel_ok parametric clock bound failed"
  for forbiddenFlag in #["params_stream_entry", "byte_list_elim", "recursive_entry",
      "bignat_proof_fragment"] do
    match j.getObjVal? forbiddenFlag with
    | .ok (.bool true) =>
      throw s!"{pinPath}: {forbiddenFlag}=true is forbidden under certified frontend policy"
    | .ok (.bool false) | .ok .null | .error _ => pure ()
    | .ok _ => throw s!"{pinPath}: invalid boolean '{forbiddenFlag}'"
  for aggrKey in #["aggregation_envelope_version", "aggregation_range_shape",
      "aggregation_wrap_shape", "aggregation_pair_shape"] do
    match j.getObjVal? aggrKey with
    | .ok .null | .error _ => pure ()
    | .ok _ => throw s!"{pinPath}: {aggrKey} is forbidden under certified frontend policy"
  return {
    packageBlake3 := pkg
    vkBlake3? := vk?
    entryIndex := entryIdx
  }

/-- Whether a `tools/frontend-*.pin.json` file explicitly declares Pure Protocol `v7`
(`"protocol": "v7"`). Legacy Protocol `v6` frontend pin files omit this field and are
quarantined until rotated to Pure `v7`. -/
def isV7FrontendPinJson (pinText : String) : Bool :=
  match Lean.Json.parse pinText with
  | .ok j =>
    match j.getObjValAs? String "protocol" with
    | .ok "v7" => true
    | _ => false
  | .error _ => false

/-- Check that every committed `frontend-*` pin carries its full Pure Protocol `v7`
`vk-b2m16` triple (`<prog>`, `<prog>-vk64`, `<prog>-zk-vk64`) in `tools/formal-aiur.keys`. -/
def checkFrontendV7VkB2m16 (fp : FrontendPins) (vkB2m16s : Array (String × String)) :
    Except String Unit := do
  for pin in fp.keys do
    for suffix in #["", "-vk64", "-zk-vk64"] do
      let key := pin.program ++ suffix
      unless vkB2m16s.any (·.1 == key) do
        throw s!"{pinRelPath} pins `{pin.program}` without required Pure v7 `vk-b2m16 {key} <128-hex>` line"
  return ()

/-- Verify that `tools/frontend-*.pin.json` satisfies certified unfused Pure Protocol `v7`
frontend policy (`"protocol": "v7"`, allowlist digest against `tools/frontend.certified-bindings.json`),
carries a non-null `vk_blake3` (required by `Ix/Cli/FormalAiur.lean` pure-Lean `--frontend-vk`
verification), and matches its pinned `frontend-*` line in `tools/formal-aiur.keys` on
`package_blake3`, `vk_blake3`, and `entry_index`. -/
def validateFrontendPinJson (pinPath pinText expectedAllowlistDigest : String)
    (expected : FrontendKeyPin) : Except String Unit := do
  unless isV7FrontendPinJson pinText do
    throw s!"{pinPath}: retired Protocol v6 frontend pin is forbidden under Pure v7 `tools/formal-aiur.keys` (missing \"protocol\": \"v7\")"
  let parsed ← parseFrontendPinJson pinPath pinText expectedAllowlistDigest
    (frontendExpectedRootName? expected.program)
  unless parsed.packageBlake3 == expected.identity do
    throw s!"{pinPath}: package_blake3 ({parsed.packageBlake3}) != {expected.program} pin ({expected.identity})"
  let some vk := parsed.vkBlake3?
    | throw s!"{pinPath}: missing required non-null 'vk_blake3' (stamp the derived VK digest before committing)"
  unless vk == expected.key do
    throw s!"{pinPath}: vk_blake3 ({vk}) != {expected.program} pin ({expected.key})"
  unless parsed.entryIndex == expected.entry do
    throw s!"{pinPath}: entry_index ({parsed.entryIndex}) != {expected.program} pin ({expected.entry})"
  return ()

/-- Whether `--update` should ask `formal-keys` to freshly derive `aggregation-c`:
always true when `--with-aggr-c` was passed OR when `tools/formal-aiur.keys` already
commits an `aggregation-c` pin (preventing a stale `aggregation-c` from surviving an
`ixvm-c` rotation). -/
def shouldDeriveCompiledAggr (withAggrC : Bool)
    (existingAggrC? : Option CompiledIxvmKeyPin) : Bool :=
  withAggrC || existingAggrC?.isSome

/-- Resolve the `aggregation-c` pin written by `--update`. Accepts any freshly derived
`actualAggrC?`; when `actualAggrC?` is `none` and `existingAggrC?` was previously
committed, refuses fail-closed if `ixvm-c` changed so an `aggregation-c` baked for an
older `ixvm-c` VK can never silently carry over. -/
def resolveUpdatedCompiledAggrPin (actualAggrC? existingAggrC? : Option CompiledIxvmKeyPin)
    (compiledPin : CompiledIxvmKeyPin) (existingCompiled? : Option CompiledIxvmKeyPin) :
    Except String (Option CompiledIxvmKeyPin) :=
  match actualAggrC?, existingAggrC? with
  | some fresh, _ => .ok (some fresh)
  | none, none => .ok none
  | none, some existing =>
    if existingCompiled? == some compiledPin then
      .ok (some existing)
    else
      .error "STALE COMPILED AGGR PIN: ixvm-c changed without a fresh aggregation-c derivation; \
        supply IX_IXVM_COMPILED_ARTIFACT (or cached ixvm-c.ixa) and re-run --update"

/-- Whether `--update` should ask `formal-keys` to freshly derive `aggregation-a`:
always true when `--with-aggr-a` was passed OR when `tools/formal-aiur.keys` already
commits an `aggregation-a` pin (preventing a stale `aggregation-a` from surviving an
`ixvm-a` rotation). -/
def shouldDeriveIxvmAAggr (withAggrA : Bool)
    (existingAggrA? : Option CompiledIxvmKeyPin) : Bool :=
  withAggrA || existingAggrA?.isSome

/-- Extract the trimmed `ixvm-a ...` pin line from pin-file text, if present. -/
def extractIxvmAPinLine (text : String) : Option String :=
  (text.splitOn "\n").findSome? fun raw =>
    let trimmed := raw.trimAscii.toString
    if trimmed.startsWith "ixvm-a " then some trimmed else none

/-- Resolve the `aggregation-a` pin written by `--update`. Accepts any freshly derived
`actualAggrA?`; when `actualAggrA?` is `none` and `existingAggrA?` was previously
committed, refuses fail-closed if `ixvm-a` changed so an `aggregation-a` baked for an
older `ixvm-a` VK can never silently carry over. -/
def resolveUpdatedIxvmAAggrPin (actualAggrA? existingAggrA? : Option CompiledIxvmKeyPin)
    (ixvmALine? existingIxvmALine? : Option String) :
    Except String (Option CompiledIxvmKeyPin) :=
  match actualAggrA?, existingAggrA? with
  | some fresh, _ => .ok (some fresh)
  | none, none => .ok none
  | none, some existing =>
    if ixvmALine?.isSome && existingIxvmALine? == ixvmALine? then
      .ok (some existing)
    else
      .error "STALE IXVM-A AGGR PIN: ixvm-a changed without a fresh aggregation-a derivation; \
        re-run --update --with-aggr-a"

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

/-- Validate the shape of a `lean-tiling2-v1` shrinker pin line:
`shrinker <stark|stark-zk> <balanced|fast|compact|balanced-lb5|fast-lb5|compact-lb5> <1..8> lean-tiling2-v1 <64-lower-hex>`. -/
def isValidTiling2ShrinkerPinLine (line : String) : Bool :=
  match line.trimAscii.toString.splitOn " " with
  | ["shrinker", mode, prof, hopsStr, "lean-tiling2-v1", digest] =>
    (mode == "stark" || mode == "stark-zk") &&
    (prof == "balanced" || prof == "fast" || prof == "compact" ||
      prof == "balanced-lb5" || prof == "fast-lb5" || prof == "compact-lb5") &&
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
  let expectedProfiles : Array String :=
    if pinKeys.any (·.endsWith "-lb5") then
      #["balanced-lb5", "fast-lb5", "compact-lb5"]
    else
      #["balanced", "fast", "compact"]
  let expectedKeys : Array String :=
    #["stark", "stark-zk"].flatMap fun mode =>
      expectedProfiles.map fun prof => s!"{mode}-{prof}"
  for k in pinKeys do
    unless expectedKeys.contains k do
      throw s!"tools/formal-aiur.keys mixes lb4 and lb5 lean-tiling2-v1 pins (unexpected '{k}')"
  for mode in #["stark", "stark-zk"] do
    for prof in expectedProfiles do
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

/-! ## Re-deriving the `lean-tiling2-v1` shrinker pins

The six `shrinker … lean-tiling2-v1` digests are functions of the committed outer verifying keys
and metadata in `tools/ep1-tiling2/`: the verifier recomputes them at verify time
(`AiurTiling2Verifier::from_pinned_vk` → `compute_aiur_shrinker_vk_digest_with_hops`; Lean mirror
`Ix.Cert.ProgramBridge.outerTiling2ShrinkerVkDigest` / `outerZkTiling2ShrinkerVkDigest`) and
rejects a proof whose pin differs. `--check` (and `--check-tiling2`) recompute them here, so a pin
line that disagrees with the committed files fails CI rather than every later verification.
This script imports only `Lean`, so BLAKE3, the key header reader and the preimage are written
out below; `--self-test` checks them against `b3sum` outputs and the Rust parity vectors of
`Tests/Ix/PureVerifyCli.lean`. The key's header digest is read, not recomputed from its circuits
(`decodeKey` does that at verify time). -/

namespace Tiling2Derive

/-! ### BLAKE3 (hash and `derive_key`) -/

def iv : Array UInt32 :=
  #[0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB,
    0x5BE0CD19]

def msgSchedule : Array Nat := #[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]

def flagChunkStart : UInt32 := 1
def flagChunkEnd : UInt32 := 2
def flagParent : UInt32 := 4
def flagRoot : UInt32 := 8
def flagDeriveKeyContext : UInt32 := 32
def flagDeriveKeyMaterial : UInt32 := 64

def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

def g (s : Array UInt32) (a b c d : Nat) (mx my : UInt32) : Array UInt32 := Id.run do
  let mut s := s
  s := s.set! a (s[a]! + s[b]! + mx)
  s := s.set! d (rotr (s[d]! ^^^ s[a]!) 16)
  s := s.set! c (s[c]! + s[d]!)
  s := s.set! b (rotr (s[b]! ^^^ s[c]!) 12)
  s := s.set! a (s[a]! + s[b]! + my)
  s := s.set! d (rotr (s[d]! ^^^ s[a]!) 8)
  s := s.set! c (s[c]! + s[d]!)
  s := s.set! b (rotr (s[b]! ^^^ s[c]!) 7)
  return s

def roundFn (s m : Array UInt32) : Array UInt32 :=
  let s := g s 0 4 8 12 m[0]! m[1]!
  let s := g s 1 5 9 13 m[2]! m[3]!
  let s := g s 2 6 10 14 m[4]! m[5]!
  let s := g s 3 7 11 15 m[6]! m[7]!
  let s := g s 0 5 10 15 m[8]! m[9]!
  let s := g s 1 6 11 12 m[10]! m[11]!
  let s := g s 2 7 8 13 m[12]! m[13]!
  g s 3 4 9 14 m[14]! m[15]!

/-- The first eight words of the compression function's output (a chaining value). -/
def compress (cv block : Array UInt32) (counter blockLen : Nat) (flags : UInt32) :
    Array UInt32 := Id.run do
  let mut s := cv ++ #[iv[0]!, iv[1]!, iv[2]!, iv[3]!, (counter % 2 ^ 32).toUInt32,
    (counter / 2 ^ 32).toUInt32, blockLen.toUInt32, flags]
  let mut m := block
  for r in [0:7] do
    s := roundFn s m
    if r < 6 then
      m := msgSchedule.map (m[·]!)
  return (Array.range 8).map fun i => s[i]! ^^^ s[i + 8]!

/-- Sixteen little-endian words of the `len ≤ 64` bytes at `off`, zero-padded. -/
def blockWords (bytes : ByteArray) (off len : Nat) : Array UInt32 :=
  (Array.range 16).map fun w => Id.run do
    let mut v : UInt32 := 0
    for i in [0:4] do
      let p := w * 4 + i
      if p < len then
        v := v ||| ((bytes.get! (off + p)).toUInt32 <<< (8 * i).toUInt32)
    return v

/-- The chaining value of the chunk of `len ≤ 1024` bytes at `off` with counter `idx`, with
the root flag on its last block when `root`. -/
def chunkCv (key : Array UInt32) (bytes : ByteArray) (off len idx : Nat) (flags : UInt32)
    (root : Bool) : Array UInt32 := Id.run do
  let nBlocks := if len == 0 then 1 else (len + 63) / 64
  let mut cv := key
  for b in [0:nBlocks] do
    let bl := min 64 (len - 64 * b)
    let mut f := flags
    if b == 0 then f := f ||| flagChunkStart
    if b + 1 == nBlocks then
      f := f ||| flagChunkEnd
      if root then f := f ||| flagRoot
    cv := compress cv (blockWords bytes (off + 64 * b) bl) idx bl f
  return cv

/-- The chaining value of the subtree over `len` bytes at `off`, starting at chunk `idx`. The
left subtree takes the largest power of two of whole chunks that leaves the right non-empty. -/
partial def subtreeCv (key : Array UInt32) (bytes : ByteArray) (off len idx : Nat)
    (flags : UInt32) (root : Bool) : Array UInt32 :=
  if len ≤ 1024 then
    chunkCv key bytes off len idx flags root
  else
    let fullChunks := (len - 1) / 1024
    let leftChunks := Id.run do
      let mut p := 1
      while 2 * p ≤ fullChunks do p := 2 * p
      return p
    let leftLen := leftChunks * 1024
    let l := subtreeCv key bytes off leftLen idx flags false
    let r := subtreeCv key bytes (off + leftLen) (len - leftLen) (idx + leftChunks) flags false
    compress key (l ++ r) 0 64 (flags ||| flagParent ||| (if root then flagRoot else 0))

def wordsToBytes (ws : Array UInt32) : ByteArray :=
  ByteArray.mk <| ws.flatMap fun (w : UInt32) =>
    (#[w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8] : Array UInt8)

def blake3 (bytes : ByteArray) : ByteArray :=
  wordsToBytes (subtreeCv iv bytes 0 bytes.size 0 0 true)

def deriveKey (context : String) (material : ByteArray) : ByteArray :=
  let contextKey := subtreeCv iv context.toUTF8 0 context.toUTF8.size 0 flagDeriveKeyContext true
  wordsToBytes (subtreeCv contextKey material 0 material.size 0 flagDeriveKeyMaterial true)

def hexOf (b : ByteArray) : String :=
  let digits := "0123456789abcdef".toList.toArray
  String.ofList (b.toList.flatMap fun x => [digits[(x / 16).toNat]!, digits[(x % 16).toNat]!])

/-! ### Outer verifying key header -/

/-- What the shrinker digest reads from an outer key (CertiFRI layout `7`, or `6` for a hiding
key, `Cryptix.CertiFRI.P3/Wire.lean` `key` / `WireZk.lean` `zkKey`). -/
structure OuterKey where
  zk : Bool
  /-- The seven FRI parameters, then `zk_randomizer_width` and `min_log_degree` (`0, 0` for a
  transparent key). -/
  params : List Nat
  vkDigest : List UInt8
  preprocessedRoots : Option (Array (List UInt8))

abbrev Reader := StateT Nat (Except String)

def readBytes (b : ByteArray) (n : Nat) : Reader (List UInt8) := do
  let pos ← get
  unless pos + n ≤ b.size do
    throw s!"key ends at byte {b.size}, reading {n} byte(s) at {pos}"
  set (pos + n)
  return (b.extract pos (pos + n)).toList

def readLE (b : ByteArray) (n : Nat) : Reader Nat := do
  return (← readBytes b n).foldr (fun x acc => acc * 256 + x.toNat) 0

/-- Read a key exactly (no trailing bytes), keeping what the shrinker digest needs. -/
def readOuterKey (b : ByteArray) : Except String OuterKey := do
  let (k, pos) ← (go b).run 0
  unless pos == b.size do
    throw s!"key has {b.size - pos} trailing byte(s)"
  return k
where
  go (b : ByteArray) : Reader OuterKey := do
    let version ← readLE b 2
    let zk ← match version with
      | 7 => pure false
      | 6 => pure true
      | v => throw s!"unsupported key layout version {v} (expected 7, or 6 for a hiding key)"
    unless (← readLE b 2) == 3 do throw "extension degree is not 3"
    unless (← readLE b 2) == 1 do throw "batching is not 1"
    let vkDigest ← readBytes b 32
    let mut fri : List Nat := []
    for _ in [0:7] do
      fri := fri ++ [← readLE b 2]
    let extra ← if zk then do
        let rw ← readLE b 2
        let mld ← readLE b 2
        pure [rw, mld]
      else do
        let pin ← readLE b 2
        unless pin == 0 || pin == 1 do throw s!"stage-1 pinning flag {pin} is not 0 or 1"
        pure [0, 0]
    let n ← readLE b 2
    for _ in [0:n] do
      -- mainWidth, preprocessedWidth, preprocessedHeight (u32), maxConstraintDegree, lookupGroupSize (u8)
      let _ ← readBytes b 11
      let nodes ← readLE b 2
      let _ ← readLE b 2
      for _ in [0:nodes] do
        let tag ← readLE b 1
        if tag == 0 then let _ ← readBytes b 2
        else if tag == 1 then let _ ← readBytes b 8
        else if tag == 2 then let _ ← readBytes b 1
        else if tag ≤ 5 then pure ()
        else if tag ≤ 8 then let _ ← readBytes b 4
        else if tag ≤ 15 then let _ ← readBytes b 2
        else throw s!"unknown constraint node tag {tag}"
      let zeros ← readLE b 2
      let _ ← readBytes b (2 * zeros)
      let lookups ← readLE b 2
      for _ in [0:lookups] do
        let _ ← readLE b 2
        let args ← readLE b 2
        let _ ← readBytes b (2 * args)
    let tag ← readLE b 1
    let roots ← if tag == 0 then pure none
      else if tag == 1 then do
        let c ← readLE b 2
        let mut rs : Array (List UInt8) := #[]
        for _ in [0:c] do
          rs := rs.push (← readBytes b 32)
        pure (some rs)
      else throw s!"preprocessed commitment tag {tag} is not 0 or 1"
    let _ ← readBytes b (2 * n)
    return { zk, params := fri ++ extra, vkDigest, preprocessedRoots := roots }

/-! ### Outer metadata (`outer-meta.json`, `parse_tiling2_pinned_meta`) -/

structure ClaimSpec where
  shardWidth : Nat
  requestTemplate : Array (Array Nat)

/-- `Tiling2ClaimShape::entry_header_words`. -/
def ClaimSpec.entryWords (s : ClaimSpec) : Nat × Nat :=
  match s.requestTemplate[0]? with
  | some row => (row[0]?.getD 0, row[1]?.getD 0)
  | none => (0, 0)

structure HopPin where
  vkDigest : List UInt8
  entryCallChannel : Nat
  entryFnIndex : Nat
  spec? : Option ClaimSpec := none

structure OuterMeta where
  entrypoint : String
  spec : ClaimSpec
  hopPins : List HopPin

def goldilocksOrder : Nat := 2 ^ 64 - 2 ^ 32 + 1

def statementRootEntrypoints : List String := ["CompressWrap::verify_root", "FixedHop::verify_root"]

def knownEntrypoints : List String :=
  statementRootEntrypoints ++ ["MultiStark::verify_multi_stark_proof", "FixedHop::verify_pinned"]

def parseSpec (label : String) (j : Lean.Json) : Except String ClaimSpec := do
  let shardWidth ← (j.getObjValAs? Nat "shard_width").mapError fun e => s!"{label}.shard_width: {e}"
  let rowsJ ← (j.getObjVal? "request_template" >>= (·.getArr?)).mapError fun e =>
    s!"{label}.request_template: {e}"
  let rows ← rowsJ.mapM fun r => do
    let ws ← r.getArr? |>.mapError fun e => s!"{label}.request_template: {e}"
    ws.mapM fun w => w.getNat? |>.mapError fun e => s!"{label}.request_template: {e}"
  if rows.isEmpty then
    throw s!"{label}.request_template is empty"
  unless rows.all (·.all (· < goldilocksOrder)) do
    throw s!"{label}.request_template has a word that is not a canonical Goldilocks element"
  return { shardWidth, requestTemplate := rows }

def hexToBytes (label s : String) : Except String (List UInt8) := do
  unless isLowerHex64 s do
    throw s!"{label}: expected 64 lowercase hex digits, got '{s}'"
  let digit (c : Char) : Nat := if c ≤ '9' then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  let cs := s.toList.toArray
  return (List.range 32).map fun i => (digit cs[2 * i]! * 16 + digit cs[2 * i + 1]!).toUInt8

def parseMeta (text : String) : Except String OuterMeta := do
  let j ← Lean.Json.parse text |>.mapError fun e => s!"outer metadata is not JSON: {e}"
  let entrypoint ← (j.getObjValAs? String "entrypoint").mapError fun e => s!"entrypoint: {e}"
  unless knownEntrypoints.contains entrypoint do
    throw s!"unknown lean-tiling2-v1 entrypoint `{entrypoint}`"
  let spec ← parseSpec "outer metadata" j
  let pinsJ ← match j.getObjVal? "hop_pins" with
    | .ok Lean.Json.null | .error _ => pure #[]
    | .ok a => a.getArr? |>.mapError fun e => s!"hop_pins: {e}"
  let mut hopPins : List HopPin := []
  for i in [0:pinsJ.size] do
    let p := pinsJ[i]!
    let vkHex ← (p.getObjValAs? String "vk_digest").mapError fun e => s!"hop_pins[{i}].vk_digest: {e}"
    let vkDigest ← hexToBytes s!"hop_pins[{i}].vk_digest" vkHex
    let entryCallChannel ← (p.getObjValAs? Nat "entry_call_channel").mapError fun e =>
      s!"hop_pins[{i}].entry_call_channel: {e}"
    let entryFnIndex ← (p.getObjValAs? Nat "entry_fn_index").mapError fun e =>
      s!"hop_pins[{i}].entry_fn_index: {e}"
    let spec? ← match p.getObjVal? "tiling2_claim_shape" with
      | .ok Lean.Json.null | .error _ => pure none
      | .ok s => some <$> parseSpec s!"hop_pins[{i}].tiling2_claim_shape" s
    if let some s := spec? then
      unless s.entryWords == (entryCallChannel, entryFnIndex) do
        throw s!"hop_pins[{i}] entry words ({entryCallChannel}, {entryFnIndex}) disagree with \
          its tiling2_claim_shape {s.entryWords}"
    let pin : HopPin :=
      { vkDigest := vkDigest, entryCallChannel := entryCallChannel, entryFnIndex := entryFnIndex,
        spec? := spec? }
    hopPins := hopPins ++ [pin]
  let hops := hopPins.length + 1
  unless hops ≤ 8 do
    throw s!"outer metadata has {hops} hops (at most 8)"
  if hops ≥ 2 && !statementRootEntrypoints.contains entrypoint then
    throw s!"{hops}-hop metadata needs a statement-root entrypoint, got `{entrypoint}`"
  return { entrypoint, spec, hopPins }

/-! ### `shrinker_vk_digest` (`compute_aiur_shrinker_vk_digest_with_hops`, `lean-tiling2-v1`) -/

def le (width n : Nat) : List UInt8 := (List.range width).map fun i => ((n / 256 ^ i) % 256).toUInt8

def encSpec (s : ClaimSpec) : List UInt8 :=
  le 8 s.shardWidth ++ le 8 s.requestTemplate.size ++
    s.requestTemplate.toList.flatMap fun row => le 8 row.size ++ row.toList.flatMap (le 8)

def shrinkerVkContext : String := "ix/stark-shrinker/aiur-wide/v3/vk"

/-- The outer FRI parameters of each admitted profile, in key-header order (`logBlowup`,
`capHeight`, `logFinalPolyLen`, `maxLogArity`, `numQueries`, `commitPowBits`, `queryPowBits`):
`AIUR_PROFILE_NAMES` in `crates/stark-shrinker/src/aiur_shrinker.rs`. The verifier builds from
these constants, never from the key, so a key filed under the wrong profile is refused here. -/
def profileParams : List (String × List Nat) := [
  ("balanced", [4, 0, 8, 3, 58, 0, 28]),
  ("fast", [4, 0, 8, 3, 62, 0, 24]),
  ("compact", [4, 0, 8, 3, 55, 0, 30]),
  ("balanced-lb5", [5, 0, 8, 3, 45, 0, 28]),
  ("fast-lb5", [5, 0, 8, 3, 47, 0, 24]),
  ("compact-lb5", [5, 0, 8, 3, 44, 0, 30])]

/-- Byte for byte `Ix.Cert.ProgramBridge.outerTiling2ShrinkerVkPreimage` (transparent) and
`outerZkTiling2ShrinkerVkPreimage` (hiding). -/
def preimage (k : OuterKey) (entryWord0 entryWord1 hops : Nat) (pins : List HopPin)
    (binding? : Option (String × ClaimSpec)) : List UInt8 :=
  let base :=
    le 2 3 ++ le 1 (if k.zk then 2 else 1) ++ le 2 6 ++ le 2 3 ++ le 1 1 ++ le 1 1 ++ le 1 hops ++
      le 1 3 ++ le 1 0 ++ k.params.flatMap (le 2) ++ le 8 entryWord0 ++ le 8 entryWord1 ++
      le 1 pins.length ++
      pins.flatMap (fun p => p.vkDigest ++ le 8 p.entryCallChannel ++ le 8 p.entryFnIndex) ++
      k.vkDigest ++
      (match k.preprocessedRoots with
        | none => le 1 0
        | some rs => le 1 1 ++ le 2 rs.size ++ rs.toList.flatten)
  let withHops :=
    if pins.any (·.spec?.isSome) then
      base ++ "ix.shrinker.hop_tiling2_shapes.v1".toUTF8.toList ++
        pins.flatMap fun p => match p.spec? with
          | none => le 1 0
          | some s => le 1 1 ++ encSpec s
    else base
  match binding? with
  | none => withHops
  | some (ep, s) =>
    withHops ++ "ix.shrinker.outer_tiling2_binding.v1".toUTF8.toList ++ le 4 ep.toUTF8.size ++
      ep.toUTF8.toList ++ encSpec s

def shrinkerVkDigestHex (k : OuterKey) (entryWord0 entryWord1 hops : Nat) (pins : List HopPin)
    (binding? : Option (String × ClaimSpec)) : String :=
  hexOf (deriveKey shrinkerVkContext ⟨(preimage k entryWord0 entryWord1 hops pins binding?).toArray⟩)

/-- Re-derive the `lean-tiling2-v1` pins from `outerDir` (`manifest.json`, its meta file and its
six outer keys, each checked against its BLAKE3 in the manifest) and compare them with
`tiling2Pins`; returns the number of lines that matched. -/
def checkPins (outerDir : System.FilePath) (tiling2Pins : Array String) : IO (Except String Nat) := do
  try
    let manifestPath := outerDir / "manifest.json"
    let j ← IO.ofExcept ((Lean.Json.parse (← IO.FS.readFile manifestPath)).mapError fun e =>
      s!"{manifestPath}: {e}")
    let hops ← IO.ofExcept (j.getObjValAs? Nat "hops")
    let readPinned (label nameKey hashKey : String) (o : Lean.Json) : IO ByteArray := do
      let name ← IO.ofExcept (o.getObjValAs? String nameKey)
      let want ← IO.ofExcept (o.getObjValAs? String hashKey)
      unless isSafeSingleFileName name do
        throw (IO.userError s!"{label}: unsafe file name '{name}'")
      let bytes ← IO.FS.readBinFile (outerDir / name)
      let got := hexOf (blake3 bytes)
      unless got == want do
        throw (IO.userError s!"{outerDir / name}: BLAKE3 {got}, manifest pins {want}")
      return bytes
    let metaBytes ← readPinned "meta_file" "meta_file" "meta_blake3" j
    let some metaText := String.fromUTF8? metaBytes
      | throw (IO.userError "outer metadata is not UTF-8")
    let m ← IO.ofExcept (parseMeta metaText)
    unless m.hopPins.length + 1 == hops do
      throw (IO.userError s!"outer metadata has {m.hopPins.length + 1} hops, manifest {hops}")
    let (e0, e1) := m.spec.entryWords
    let entries ← IO.ofExcept (j.getObjVal? "entries")
    let mut matched := 0
    for line in tiling2Pins do
      let fields := line.trimAscii.toString.splitOn " "
      let (mode, prof, lineHops, pinned) ← match fields with
        | ["shrinker", mode, prof, h, "lean-tiling2-v1", d] => pure (mode, prof, h.toNat?, d)
        | _ => throw (IO.userError s!"malformed pin line `{line}`")
      unless lineHops == some hops do
        throw (IO.userError s!"`{line}`: hop count differs from the manifest's {hops}")
      let entry ← IO.ofExcept ((entries.getObjVal? s!"{mode}-{prof}").mapError fun _ =>
        s!"manifest has no entries.{mode}-{prof}")
      let vk ← readPinned s!"entries.{mode}-{prof}" "vk_file" "vk_blake3" entry
      let k ← IO.ofExcept ((readOuterKey vk).mapError fun e => s!"{mode}-{prof} outer key: {e}")
      unless k.zk == (mode == "stark-zk") do
        throw (IO.userError s!"{mode}-{prof} outer key is {if k.zk then "" else "not "}a hiding key")
      unless profileParams.lookup prof == some (k.params.take 7) do
        throw (IO.userError s!"{mode}-{prof} outer key has FRI parameters {k.params.take 7}, \
          profile {prof} is {profileParams.lookup prof}")
      let derived := shrinkerVkDigestHex k e0 e1 hops m.hopPins (some (m.entrypoint, m.spec))
      IO.println s!"  shrinker {mode} {prof} {hops} lean-tiling2-v1: params {k.params} \
        derived {derived} pinned {pinned}"
      unless derived == pinned do
        throw (IO.userError s!"`{line}`: the committed outer key and metadata give {derived}")
      matched := matched + 1
    return .ok matched
  catch e =>
    return .error (toString e)

/-- `b3sum` outputs (inputs `i % 251`, and `--derive-key` with the shrinker context) and the Rust
`compute_aiur_shrinker_vk_digest_with_hops` vectors of `Tests/Ix/PureVerifyCli.lean`. -/
def selfTest : Except String Unit := do
  let pat (n : Nat) : ByteArray := ⟨(Array.range n).map fun i => (i % 251).toUInt8⟩
  let hashVectors : List (Nat × String × String) := [
    (0, "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262",
      "d9673196763e4bd8ced0b5285e6421aac9e814867bcf3fe9e06625871cf5f012"),
    (1024, "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7",
      "dcccdeabcb126a0951a5a5e9449269cd436f09a718b12fef62bc2fe258a7493e"),
    (2049, "5f4d72f40d7a5f82b15ca2b2e44b1de3c2ef86c426c95c1af0b6879522563030",
      "018aa9441a81b61ef45a085f67250bd07bd5cfdf23fa9532d7651b816d434191"),
    (5121, "628bd2cb2004694adaab7bbd778a25df25c47b9d4155a55f8fbd79f2fe154cff",
      "89fade9fe18277e7e668549a5a85f21817e02bd167c4c3a6ee81f6f6304bb577")]
  for (n, plain, derived) in hashVectors do
    unless hexOf (blake3 (pat n)) == plain do
      throw s!"BLAKE3 of {n} bytes: {hexOf (blake3 (pat n))}, expected {plain}"
    unless hexOf (deriveKey shrinkerVkContext (pat n)) == derived do
      throw s!"BLAKE3 derive_key of {n} bytes: {hexOf (deriveKey shrinkerVkContext (pat n))}, \
        expected {derived}"
  let rep (b : UInt8) : List UInt8 := List.replicate 32 b
  let key : OuterKey :=
    { zk := false, params := [4, 0, 8, 3, 58, 0, 28, 0, 0], vkDigest := rep 0x55,
      preprocessedRoots := some #[rep 0x66] }
  let zkKey : OuterKey := { key with zk := true, params := [4, 0, 8, 3, 58, 0, 28, 1, 9] }
  let row (w : Nat) (a b : Nat) : Array Nat := #[a, b] ++ Array.replicate (w - 2) 0
  let specW12 : ClaimSpec := { shardWidth := 12, requestTemplate := #[row 12 100 1, row 12 101 1] }
  let specW20 : ClaimSpec := { shardWidth := 20, requestTemplate := #[row 20 200 0] }
  let pinsWide : List HopPin := [
    { vkDigest := rep 0x11, entryCallChannel := 1, entryFnIndex := 10 },
    { vkDigest := rep 0x22, entryCallChannel := 1, entryFnIndex := 20 },
    { vkDigest := rep 0x33, entryCallChannel := 1, entryFnIndex := 30 }]
  let pinsT2 : List HopPin := [
    { vkDigest := rep 0x11, entryCallChannel := 100, entryFnIndex := 1, spec? := some specW12 },
    { vkDigest := rep 0x22, entryCallChannel := 200, entryFnIndex := 0, spec? := some specW20 },
    { vkDigest := rep 0x33, entryCallChannel := 1, entryFnIndex := 30 }]
  let cw := some ("CompressWrap::verify_root", specW12)
  let ms := some ("MultiStark::verify_multi_stark_proof", specW12)
  let vectors : List (String × String × String) := [
    ("wide", shrinkerVkDigestHex key 100 1 4 pinsWide none,
      "e2e821b90e7eb7da18a675b2664189e11bb9bf6ab1ef7387e7977be7b035af23"),
    ("tiling2", shrinkerVkDigestHex key 100 1 4 pinsT2 none,
      "eff4e6a4c884ca609416314e9b3d6b12a49be422d25f704794bc02ff2e14d4d7"),
    ("bound-wide", shrinkerVkDigestHex key 100 1 4 pinsWide cw,
      "0177e0a4aaf5b5783600d3a84aa01c1b38c0219a9afc97471261b7acf33ab41f"),
    ("bound-t2", shrinkerVkDigestHex key 100 1 4 pinsT2 cw,
      "389f66db994aa1f83c75d2be39edadbf86c0934b430a37c4cd6460f80031ae27"),
    ("bound-zk", shrinkerVkDigestHex zkKey 100 1 4 pinsT2 cw,
      "4886b5a7e8a930eb2799abe166b677abc8ea523afec39e2d13249c37d1e4804d"),
    ("bound-1hop-ms", shrinkerVkDigestHex key 100 1 1 [] ms,
      "c20b241f69f7c4561426535d33bdbb48132fc471238a7d8037a88a7e3f6f0200")]
  for (label, got, want) in vectors do
    unless got == want do
      throw s!"shrinker digest vector {label}: {got}, Rust gives {want}"

end Tiling2Derive

/-- Required canonical intrinsic names in `tools/frontend.certified-bindings.json`. -/
def frontendAllowlistIntrinsics : Array String := #[
  "blake3.hash_words",
  "ixvm.bytes.digest_words_eq"
]

/-- Validate the canonical 2-entry `tools/frontend.certified-bindings.json` allowlist file
(schema, binding count, per-entry 64-hex `address` + non-empty `lean_name`, and exact intrinsic
set `{"blake3.hash_words", "ixvm.bytes.digest_words_eq"}`) and return its lowercase 64-hex
BLAKE3 digest. -/
def parseFrontendAllowlistJson (allowlistPath : String) (bytes : ByteArray) :
    Except String String := do
  let some text := String.fromUTF8? bytes
    | throw s!"{allowlistPath}: not valid UTF-8"
  let j ← (Lean.Json.parse text).mapError fun e =>
    s!"invalid JSON in {allowlistPath}: {e}"
  let fmt ← (j.getObjValAs? String "format").mapError fun _ =>
    s!"{allowlistPath}: missing or invalid 'format'"
  unless fmt == "ixcc-aiur-certified-bindings/1" do
    throw s!"{allowlistPath}: unsupported format '{fmt}' (expected 'ixcc-aiur-certified-bindings/1')"
  let bindings ← (j.getObjVal? "bindings" >>= (·.getArr?)).mapError fun _ =>
    s!"{allowlistPath}: missing or invalid 'bindings' array"
  unless bindings.size == frontendAllowlistCount do
    throw s!"{allowlistPath}: bindings count {bindings.size} (expected {frontendAllowlistCount})"
  let mut intrinsics : Array String := #[]
  for entry in bindings do
    let addr ← (entry.getObjValAs? String "address").mapError fun _ =>
      s!"{allowlistPath}: binding entry missing or invalid 'address'"
    unless isLowerHex64 addr do
      throw s!"{allowlistPath}: malformed binding address '{addr}'"
    let intr ← (entry.getObjValAs? String "intrinsic").mapError fun _ =>
      s!"{allowlistPath}: binding entry missing or invalid 'intrinsic'"
    let leanName ← (entry.getObjValAs? String "lean_name").mapError fun _ =>
      s!"{allowlistPath}: binding entry missing or invalid 'lean_name'"
    if leanName.isEmpty then
      throw s!"{allowlistPath}: binding entry has empty 'lean_name'"
    intrinsics := intrinsics.push intr
  for required in frontendAllowlistIntrinsics do
    unless intrinsics.contains required do
      throw s!"{allowlistPath}: missing required certified binding intrinsic '{required}'"
  return Tiling2Derive.hexOf (Tiling2Derive.blake3 bytes)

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
  let hex64c := String.ofList (List.replicate 64 'd')
  ensure ((parseOptions ["--update", "--binding-proof", hex64, "--binding-c", hex64c]).toOption ==
    some { mode := .update, bindingDigest? := some hex64, compiledBindingDigest? := some hex64c })
    "--update --binding-proof --binding-c"
  ensure ((parseOptions ["--check", "--binding-proof", "deadbeef"]).toOption.isNone)
    "reject short --binding-proof digest"
  ensure ((parseOptions ["--check", "--binding-c", "deadbeef"]).toOption.isNone)
    "reject short --binding-c digest"
  let sample := v7ParametersLine ++ "\n"
  ensure ((rejectRetiredV6KeyLines sample).toOption.isSome)
    "rejectRetiredV6KeyLines accepts Pure v7 parameters line"
  ensure ((rejectRetiredV6KeyLines "parameters log_blowup 2 num_queries 128\n").toOption.isNone)
    "rejectRetiredV6KeyLines rejects retired v6 parameters line"
  ensure ((rejectRetiredV6KeyLines s!"verifier {hex64} {hex64}\n").toOption.isNone)
    "rejectRetiredV6KeyLines rejects retired v6 verifier line"
  ensure ((rejectRetiredV6KeyLines s!"aggregation {hex64} {hex64} 0\n").toOption.isNone)
    "rejectRetiredV6KeyLines rejects retired v6 aggregation line"
  ensure ((rejectRetiredV6KeyLines s!"aggregation-c {hex64} {hex64} 0\n").toOption.isNone)
    "rejectRetiredV6KeyLines rejects retired v6 aggregation-c line"
  ensure ((rejectRetiredV6KeyLines s!"shrinker stark balanced 1 compiled-trace-v1 {hex64}\n").toOption.isNone)
    "rejectRetiredV6KeyLines rejects retired v6 shrinker line"
  ensure ((splitBindingLine sample).toOption == some (sample, none))
    "splitBindingLine without binding line"
  ensure ((splitCompiledBindingLine sample).toOption == some (sample, none))
    "splitCompiledBindingLine without binding-c line"
  let withPin := withBindingLine sample (some hex64)
  ensure ((splitBindingLine withPin).toOption == some (sample, some hex64))
    "splitBindingLine round-trips valid binding line"
  ensure ((splitCompiledBindingLine withPin).toOption == some (withPin, none))
    "splitCompiledBindingLine does not match binding line"
  let withDualBind := withCompiledBindingLine withPin (some hex64c)
  match splitCompiledBindingLine withDualBind with
  | .ok (noC, some bc) =>
    ensure (bc == hex64c) "splitCompiledBindingLine extracts binding-c digest"
    ensure ((splitBindingLine noC).toOption == some (sample, some hex64))
      "dual binding and binding-c lines round-trip independently"
  | _ => throw <| IO.userError "splitCompiledBindingLine failed on dual binding pin"
  ensure ((splitBindingLine (sample ++ "binding short\n")).toOption.isNone)
    "splitBindingLine rejects malformed binding line"
  ensure ((splitBindingLine (withPin ++ s!"binding {hex64}\n")).toOption.isNone)
    "splitBindingLine rejects duplicate binding lines"
  ensure ((splitCompiledBindingLine (sample ++ "binding-c short\n")).toOption.isNone)
    "splitCompiledBindingLine rejects malformed binding-c line"
  ensure ((splitCompiledBindingLine (withDualBind ++ s!"binding-c {hex64c}\n")).toOption.isNone)
    "splitCompiledBindingLine rejects duplicate binding-c lines"
  let hex128a := String.ofList (List.replicate 128 'a')
  let hex128b := String.ofList (List.replicate 128 'b')
  let withB2m := withOptionalVkB2m16Lines "ixvm-a id vk 0\naggregation id2 vk2 0\n"
    #[("ixvm-a", hex128a), ("aggregation", hex128b)]
  match splitOptionalVkB2m16Lines withB2m with
  | .ok (stripped, entries) =>
    ensure (stripped == "ixvm-a id vk 0\naggregation id2 vk2 0\n")
      "splitOptionalVkB2m16Lines strips vk-b2m16 lines cleanly"
    ensure (entries == #[("ixvm-a", hex128a), ("aggregation", hex128b)])
      "splitOptionalVkB2m16Lines preserves program/digest pairs"
  | .error e => throw <| IO.userError s!"splitOptionalVkB2m16Lines failed: {e}"
  ensure ((splitOptionalVkB2m16Lines "vk-b2m16 ixvm-a short\n").toOption.isNone)
    "splitOptionalVkB2m16Lines rejects short digest"
  ensure ((splitOptionalVkB2m16Lines s!"vk-b2m16 ixvm-a {hex128a}\nvk-b2m16 ixvm-a {hex128b}\n").toOption.isNone)
    "splitOptionalVkB2m16Lines rejects duplicate program"
  let diff := formatLineDiff "a\nb\nc\n" "a\nB\nc\n"
  ensure (diff == "- (line 2) b\n+ (line 2) B") s!"unexpected diff output: {diff}"
  ensure (formatLineDiff "same\n" "same\n" == "") "identical inputs yield empty diff"
  let childEnv ← lakeChildEnv
  for k in #["IX_AIUR_ARTIFACT", "IX_VERIFIER_ARTIFACT", "IX_AGGR_ARTIFACT", "IX_FORMAL_KEYS",
      "IX_IXVM_COMPILED", "IX_IXVM_COMPILED_ARTIFACT", "IX_IXVM_COMPILED_PIN",
      "IX_IXVM_COMPILED_PIN_DIGEST", "IX_IXVM_COMPILED_DIGEST",
      "IX_IXVM_COMPILED_VK_DIGEST",
      "IX_FRONTEND_PARSE_ARTIFACT", "IX_FRONTEND_ELAB_STX_ARTIFACT",
      "IX_FRONTEND_ELAB_ARTIFACT", "IX_FRONTEND_IXON_LITE_ARTIFACT",
      "IX_AIUR_PIN", "IX_AIUR_PIN_DIGEST", "IX_AIUR_ALLOW_UNSIGNED_PIN",
      "IX_AIUR_ADVICE", "IX_AIUR_CIRCUIT_VERDICT", "IX_PROVER_EXECUTOR",
      "MULTI_STARK_PREPROC_CACHE_DIR"] do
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
  let sampleBase := s!"{v7ParametersLine}\nixvm-a {hexA} {hexB} 0\naggregation-v7 {hexA} {hexB} 0\n"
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
  let noIxvmBase := s!"{v7ParametersLine}\naggregation-v7 {hexA} {hexB} 0\n"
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
  -- Optional `aggregation-v7-c` pin line parsing, round-trip, and fail-closed controls.
  let validAggrCLine := s!"aggregation-v7-c {hexB} {hexC} 0"
  let expectedAggrCPin : CompiledIxvmKeyPin := {
    identity := hexB, key := hexC, entry := 0, rawLine := validAggrCLine
  }
  ensure ((parseCompiledAggrPinLine validAggrCLine).toOption == some expectedAggrCPin)
    "parseCompiledAggrPinLine parses valid aggregation-v7-c line"
  ensure ((parseCompiledAggrPinLine s!"aggregation-v7-c {hexB} {hexC}").toOption.isNone)
    "parseCompiledAggrPinLine rejects missing entry"
  ensure ((parseCompiledAggrPinLine s!"aggregation-v7-c {hexUpper} {hexC} 0").toOption.isNone)
    "parseCompiledAggrPinLine rejects uppercase digest"
  ensure ((parseCompiledAggrPinLine s!"aggregation-c {hexB} {hexC} 0").toOption.isNone)
    "parseCompiledAggrPinLine rejects retired v6 aggregation-c line"
  let aggrSampleBase := s!"{v7ParametersLine}\naggregation-v7 {hexA} {hexB} 0\n"
  let withAggrC := withOptionalCompiledAggrPin aggrSampleBase (some expectedAggrCPin)
  match splitOptionalCompiledAggrPin withAggrC with
  | .ok (stripped, some extracted) =>
    ensure (stripped == aggrSampleBase) "splitOptionalCompiledAggrPin restores base cleanly"
    ensure (extracted == expectedAggrCPin) "splitOptionalCompiledAggrPin preserves aggregation-v7-c pin"
  | _ => throw <| IO.userError "splitOptionalCompiledAggrPin failed on valid input"
  ensure ((splitOptionalCompiledAggrPin (withAggrC ++ validAggrCLine ++ "\n")).toOption.isNone)
    "splitOptionalCompiledAggrPin rejects duplicate aggregation-v7-c lines"
  -- Auto-enable `--with-aggr-c` and stale `aggregation-v7-c` fail-closed update controls.
  ensure (shouldDeriveCompiledAggr false (some expectedAggrCPin))
    "shouldDeriveCompiledAggr auto-enables when aggregation-v7-c is already committed"
  ensure (shouldDeriveCompiledAggr true none)
    "shouldDeriveCompiledAggr honors explicit --with-aggr-c"
  ensure (!shouldDeriveCompiledAggr false none)
    "shouldDeriveCompiledAggr stays off when neither requested nor committed"
  let rotatedCompiledPin : CompiledIxvmKeyPin := { expectedPin with key := hexC }
  ensure ((resolveUpdatedCompiledAggrPin none (some expectedAggrCPin) rotatedCompiledPin (some expectedPin)).toOption.isNone)
    "resolveUpdatedCompiledAggrPin rejects stale aggregation-v7-c when ixvm-c rotates"
  ensure ((resolveUpdatedCompiledAggrPin none (some expectedAggrCPin) expectedPin none).toOption.isNone)
    "resolveUpdatedCompiledAggrPin rejects stale aggregation-v7-c when prior ixvm-c is absent"
  ensure ((resolveUpdatedCompiledAggrPin none (some expectedAggrCPin) expectedPin (some expectedPin)).toOption == some (some expectedAggrCPin))
    "resolveUpdatedCompiledAggrPin preserves existing aggregation-v7-c when ixvm-c is unchanged"
  let freshAggrCPin : CompiledIxvmKeyPin := { expectedAggrCPin with key := hexA }
  ensure ((resolveUpdatedCompiledAggrPin (some freshAggrCPin) (some expectedAggrCPin) rotatedCompiledPin (some expectedPin)).toOption == some (some freshAggrCPin))
    "resolveUpdatedCompiledAggrPin prefers freshly derived aggregation-v7-c"
  -- Optional `aggregation-v7-a` pin line parsing, round-trip, ordering with `aggregation-v7-c`, and fail-closed controls.
  let validAggrALine := s!"aggregation-v7-a {hexA} {hexB} 0"
  let expectedAggrAPin : CompiledIxvmKeyPin := {
    identity := hexA, key := hexB, entry := 0, rawLine := validAggrALine
  }
  ensure ((parseIxvmAAggrPinLine validAggrALine).toOption == some expectedAggrAPin)
    "parseIxvmAAggrPinLine parses valid aggregation-v7-a line"
  ensure ((parseIxvmAAggrPinLine s!"aggregation-v7-a {hexA} {hexB}").toOption.isNone)
    "parseIxvmAAggrPinLine rejects missing entry"
  ensure ((parseIxvmAAggrPinLine s!"aggregation-v7-a {hexUpper} {hexB} 0").toOption.isNone)
    "parseIxvmAAggrPinLine rejects uppercase digest"
  ensure ((parseIxvmAAggrPinLine s!"aggregation-a {hexA} {hexB} 0").toOption.isNone)
    "parseIxvmAAggrPinLine rejects retired v6 aggregation-a line"
  let withAggrA := withOptionalIxvmAAggrPin aggrSampleBase (some expectedAggrAPin)
  match splitOptionalIxvmAAggrPin withAggrA with
  | .ok (stripped, some extracted) =>
    ensure (stripped == aggrSampleBase) "splitOptionalIxvmAAggrPin restores base cleanly"
    ensure (extracted == expectedAggrAPin) "splitOptionalIxvmAAggrPin preserves aggregation-v7-a pin"
  | _ => throw <| IO.userError "splitOptionalIxvmAAggrPin failed on valid input"
  ensure ((splitOptionalIxvmAAggrPin (withAggrA ++ validAggrALine ++ "\n")).toOption.isNone)
    "splitOptionalIxvmAAggrPin rejects duplicate aggregation-v7-a lines"
  let withAggrAAndC := withOptionalCompiledAggrPin withAggrA (some expectedAggrCPin)
  let expectedAggrAAndC :=
    s!"{v7ParametersLine}\naggregation-v7 {hexA} {hexB} 0\n{validAggrALine}\n{validAggrCLine}\n"
  ensure (withAggrAAndC == expectedAggrAAndC)
    "withOptionalIxvmAAggrPin + withOptionalCompiledAggrPin orders aggregation-v7 -> aggregation-v7-a -> aggregation-v7-c"
  ensure (shouldDeriveIxvmAAggr false (some expectedAggrAPin))
    "shouldDeriveIxvmAAggr auto-enables when aggregation-a is already committed"
  ensure (shouldDeriveIxvmAAggr true none)
    "shouldDeriveIxvmAAggr honors explicit --with-aggr-a"
  ensure (!shouldDeriveIxvmAAggr false none)
    "shouldDeriveIxvmAAggr stays off when neither requested nor committed"
  let ixvmALine1 := s!"ixvm-a {hexA} {hexB} 0"
  let ixvmALine2 := s!"ixvm-a {hexB} {hexC} 0"
  ensure ((resolveUpdatedIxvmAAggrPin none (some expectedAggrAPin) (some ixvmALine2) (some ixvmALine1)).toOption.isNone)
    "resolveUpdatedIxvmAAggrPin rejects stale aggregation-a when ixvm-a rotates"
  ensure ((resolveUpdatedIxvmAAggrPin none (some expectedAggrAPin) (some ixvmALine1) none).toOption.isNone)
    "resolveUpdatedIxvmAAggrPin rejects stale aggregation-a when prior ixvm-a is absent"
  ensure ((resolveUpdatedIxvmAAggrPin none (some expectedAggrAPin) (some ixvmALine1) (some ixvmALine1)).toOption == some (some expectedAggrAPin))
    "resolveUpdatedIxvmAAggrPin preserves existing aggregation-a when ixvm-a is unchanged"
  let freshAggrAPin : CompiledIxvmKeyPin := { expectedAggrAPin with key := hexC }
  ensure ((resolveUpdatedIxvmAAggrPin (some freshAggrAPin) (some expectedAggrAPin) (some ixvmALine2) (some ixvmALine1)).toOption == some (some freshAggrAPin))
    "resolveUpdatedIxvmAAggrPin prefers freshly derived aggregation-a"
  ensure ((parseOptions ["--update", "--with-aggr-a", "--with-aggr-c"]).toOption ==
    some { mode := .update, withAggrC := true, withAggrA := true })
    "--update --with-aggr-a --with-aggr-c"
  -- `tools/ixvm-c.pin.json` schema and certified policy controls.
  let validPinJson :=
    "{\"format\":\"ixcc-aiur-pin/1\",\"entry\":\"IxVM::verify_claim\"," ++
    s!"\"package_blake3\":\"{hexA}\",\"vk_blake3\":\"{hexB}\",\"entry_index\":0," ++
    "\"certified_build\":true,\"certified_artifact\":true,\"params_entry\":true," ++
    "\"const_fold\":false,\"inline_fuse\":false,\"vectorized\":false,\"vectorized_count\":0," ++
    "\"static_hfuel_ok\":true,\"fuel_erase_min\":36028797018963968,\"row_cap\":1073741824," ++
    "\"inlined_fn_count\":1,\"max_expand_depth\":5,\"bind_slope\":63,\"bind_slack\":256," ++
    "\"ptr_slope\":0,\"ptr_slack\":0,\"rom_depth\":0,\"u32_d\":0}"
  let validPinJsonNoVk :=
    "{\"format\":\"ixcc-aiur-pin/1\",\"entry\":\"IxVM::verify_claim\"," ++
    s!"\"package_blake3\":\"{hexA}\",\"entry_index\":0," ++
    "\"certified_build\":true,\"certified_artifact\":true,\"params_entry\":true," ++
    "\"const_fold\":false,\"inline_fuse\":false,\"vectorized\":false,\"vectorized_count\":0," ++
    "\"static_hfuel_ok\":true,\"fuel_erase_min\":36028797018963968,\"row_cap\":1073741824," ++
    "\"inlined_fn_count\":1,\"max_expand_depth\":5,\"bind_slope\":63,\"bind_slack\":256," ++
    "\"ptr_slope\":0,\"ptr_slack\":0,\"rom_depth\":0,\"u32_d\":0}"
  let validFusedPinJson :=
    "{\"format\":\"ixcc-aiur-pin/1\",\"entry\":\"IxVM::verify_claim\"," ++
    s!"\"package_blake3\":\"{hexA}\",\"vk_blake3\":\"{hexB}\",\"entry_index\":0," ++
    "\"certified_build\":true,\"certified_artifact\":true,\"params_entry\":true," ++
    "\"const_fold\":true,\"inline_fuse\":true,\"vectorized\":false,\"vectorized_count\":0," ++
    "\"static_hfuel_ok\":true,\"fuel_erase_min\":2305843009213693952,\"row_cap\":137438953472," ++
    "\"inlined_fn_count\":1,\"max_expand_depth\":5,\"bind_slope\":63,\"bind_slack\":256," ++
    "\"ptr_slope\":0,\"ptr_slack\":0,\"rom_depth\":0,\"rom_depth_per_row\":0,\"u32_d\":16}"
  ensure ((validateCompiledIxvmPinJson "test.pin.json" validPinJson expectedPin).toOption.isSome)
    "validateCompiledIxvmPinJson accepts valid certified pin JSON with vk_blake3"
  ensure ((validateCompiledIxvmPinJson "test.pin.json" validPinJsonNoVk expectedPin).toOption.isSome)
    "validateCompiledIxvmPinJson accepts raw ixcc-aiur pin JSON without vk_blake3"
  let validFusedStreamPinJson :=
    validFusedPinJson.replace "\"u32_d\":16}"
      "\"u32_d\":16,\"params_stream_entry\":true,\"byte_list_elim\":true}"
  ensure ((validateCompiledIxvmPinJson "test.pin.json" validFusedPinJson expectedPin).toOption.isSome)
    "validateCompiledIxvmPinJson accepts certified const_fold=true inline_fuse=true pin JSON"
  ensure ((validateCompiledIxvmPinJson "test.pin.json" validFusedStreamPinJson expectedPin).toOption.isSome)
    "validateCompiledIxvmPinJson accepts certified Stage-A params_stream_entry+byte_list_elim pin JSON"
  ensure ((validateCompiledIxvmPinJson "test.pin.json"
      (validFusedPinJson.replace "\"u32_d\":16}" "\"u32_d\":16,\"params_stream_entry\":true}")
      expectedPin).toOption.isNone)
    "validateCompiledIxvmPinJson rejects legacy params_stream_entry=true without byte_list_elim"
  ensure ((validateCompiledIxvmPinJson "test.pin.json"
      (validFusedPinJson.replace "\"u32_d\":16}" "\"u32_d\":16,\"byte_list_elim\":true}")
      expectedPin).toOption.isNone)
    "validateCompiledIxvmPinJson rejects byte_list_elim=true without params_stream_entry"
  ensure ((validateCompiledIxvmPinJson "test.pin.json"
      (validPinJson.replace "\"u32_d\":0}" "\"u32_d\":0,\"params_stream_entry\":true,\"byte_list_elim\":true}")
      expectedPin).toOption.isNone)
    "validateCompiledIxvmPinJson rejects byte_list_elim=true without inline_fuse"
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
      (validPinJson.replace "\"const_fold\":false," "") expectedPin).toOption.isNone)
    "validateCompiledIxvmPinJson rejects missing const_fold"
  ensure ((validateCompiledIxvmPinJson "test.pin.json"
      (validPinJson.replace "\"inline_fuse\":false" "\"inline_fuse\":1") expectedPin).toOption.isNone)
    "validateCompiledIxvmPinJson rejects non-boolean inline_fuse"
  ensure ((validateCompiledIxvmPinJson "test.pin.json"
      (validFusedPinJson.replace "\"u32_d\":16" "\"u32_d\":15") expectedPin).toOption.isNone)
    "validateCompiledIxvmPinJson rejects inline_fuse=true with u32_d < 16"
  ensure (checkGroupedCallDepthCap true (2 ^ 10) 1 5 16)
    "checkGroupedCallDepthCap accepts inline_fuse=true with u32_d=16"
  ensure (!checkGroupedCallDepthCap true (2 ^ 10) 1 5 15)
    "checkGroupedCallDepthCap rejects inline_fuse=true with u32_d=15"
  ensure (checkGroupedCallDepthCap false (2 ^ 38) 16384 6 16)
    "checkGroupedCallDepthCap accepts unfused depth control below 2^56"
  ensure (!checkGroupedCallDepthCap true (2 ^ 38) 16384 6 16)
    "checkGroupedCallDepthCap rejects inline_fuse=true 8x call-depth overflow"
  let fusedDepthOverflowPin :=
    (((validFusedPinJson.replace "\"inlined_fn_count\":1" "\"inlined_fn_count\":16384").replace
      "\"max_expand_depth\":5" "\"max_expand_depth\":6").replace
      "\"row_cap\":137438953472" "\"row_cap\":274877906944").replace
      "\"fuel_erase_min\":2305843009213693952" "\"fuel_erase_min\":18446744073709551616"
  ensure ((validateCompiledIxvmPinJson "test.pin.json" fusedDepthOverflowPin expectedPin).toOption.isNone)
    "validateCompiledIxvmPinJson rejects inline_fuse=true 8x call-depth overflow"
  let spoofedHfuelPin :=
    (validPinJson.replace "\"row_cap\":1073741824" "\"row_cap\":549755813888").replace
      "\"inlined_fn_count\":1" "\"inlined_fn_count\":3394"
  ensure ((validateCompiledIxvmPinJson "test.pin.json" spoofedHfuelPin expectedPin).toOption.isNone)
    "validateCompiledIxvmPinJson rejects spoofed static_hfuel_ok=true when clock bound fails"
  ensure ((validateCompiledIxvmPinJson "test.pin.json"
      (validPinJson.replace "\"vectorized_count\":0" "\"vectorized_count\":1") expectedPin).toOption.isNone)
    "validateCompiledIxvmPinJson rejects vectorized=false with vectorized_count=1"
  ensure ((validateCompiledIxvmPinJson "test.pin.json"
      (validPinJson.replace "\"vectorized\":false" "\"vectorized\":true") expectedPin).toOption.isNone)
    "validateCompiledIxvmPinJson rejects vectorized=true with vectorized_count=0"
  ensure ((validateCompiledIxvmPinJson "test.pin.json"
      (validPinJson.replace "\"vectorized\":false," "") expectedPin).toOption.isNone)
    "validateCompiledIxvmPinJson rejects missing vectorized"
  ensure ((validateCompiledIxvmPinJson "test.pin.json"
      (validPinJson.replace "\"vectorized_count\":0," "") expectedPin).toOption.isNone)
    "validateCompiledIxvmPinJson rejects missing vectorized_count"
  let validVectorizedPinJson :=
    (validPinJson.replace "\"vectorized\":false" "\"vectorized\":true").replace
      "\"vectorized_count\":0" "\"vectorized_count\":3"
  ensure ((validateCompiledIxvmPinJson "test.pin.json" validVectorizedPinJson expectedPin).toOption.isSome)
    "validateCompiledIxvmPinJson accepts consistent vectorized=true with vectorized_count=3"
  ensure ((validateCompiledIxvmPinJson "test.pin.json"
      (validPinJson.replace "36028797018963968" "100") expectedPin).toOption.isNone)
    "validateCompiledIxvmPinJson rejects fuel_erase_min < 2^55"
  ensure ((validateCompiledIxvmPinJson "test.pin.json"
      (validPinJson.replace "1073741824" "0") expectedPin).toOption.isNone)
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
  let t2Line := s!"shrinker stark balanced 4 lean-tiling2-v1 {hexA}"
  let t2Lb5Line := s!"shrinker stark-zk compact-lb5 4 lean-tiling2-v1 {hexA}"
  ensure (isValidTiling2ShrinkerPinLine t2Line) "valid lean-tiling2-v1 shrinker line accepted"
  ensure (isValidTiling2ShrinkerPinLine t2Lb5Line) "valid lb5 lean-tiling2-v1 shrinker line accepted"
  ensure (!isValidTiling2ShrinkerPinLine s!"shrinker stark balanced-lb6 4 lean-tiling2-v1 {hexA}")
    "unknown lb6 lean-tiling2-v1 profile rejected"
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
    some { mode := .updateTiling2 "/tmp/bundle", bindingDigest? := none, compiledBindingDigest? := none })
    "--update-tiling2 option parsing"
  let emptyManifest := "{\"version\":1,\"hops\":0,\"meta_file\":\"\",\"meta_blake3\":\"\",\"entries\":{}}"
  ensure ((checkTiling2ManifestConsistency emptyManifest #[]).toOption == some 0)
    "unpopulated manifest matches empty tiling2 pins"
  ensure ((checkTiling2ManifestConsistency emptyManifest #[t2Line]).toOption.isNone)
    "unpopulated manifest rejects non-empty tiling2 pins"
  ensure ((parseArgs ["--check-tiling2"]).toOption == some .checkTiling2) "--check-tiling2 mode"
  ensure ((parseArgs ["--check-tiling2", "--check"]).toOption.isNone)
    "reject --check-tiling2 with --check"
  if let .error e := Tiling2Derive.selfTest then
    throw <| IO.userError s!"lean-tiling2-v1 re-derivation: {e}"
  -- Certified frontend pin (`frontend-*` & `frontend-*-pin`) parsing, round-trip, and tamper controls.
  let feAllowlistText :=
    "{\"format\":\"ixcc-aiur-certified-bindings/1\",\"bindings\":[{\"address\":\"" ++ hexA ++
    "\",\"intrinsic\":\"blake3.hash_words\",\"lean_name\":\"IxCCAiur.IxVM.blake3PureWords\"}," ++
    "{\"address\":\"" ++ hexB ++
    "\",\"intrinsic\":\"ixvm.bytes.digest_words_eq\",\"lean_name\":\"IxCCAiur.IxVM.Wire.digestWordsEq\"}]}"
  let feAllowlistBytes := feAllowlistText.toUTF8
  let feAllowlistDigest ← match parseFrontendAllowlistJson "test.allowlist.json" feAllowlistBytes with
    | .ok d => pure d
    | .error e => throw <| IO.userError s!"parseFrontendAllowlistJson failed on valid allowlist: {e}"
  ensure (isLowerHex64 feAllowlistDigest) "parseFrontendAllowlistJson returns 64-lower-hex digest"
  ensure ((parseFrontendAllowlistJson "test.allowlist.json"
      "{\"format\":\"ixcc-aiur-certified-bindings/1\",\"bindings\":[]}".toUTF8).toOption.isNone)
    "parseFrontendAllowlistJson rejects wrong binding count"
  ensure ((parseFrontendAllowlistJson "test.allowlist.json"
      (feAllowlistText.replace "ixvm.bytes.digest_words_eq" "ixvm.u32.add").toUTF8).toOption.isNone)
    "parseFrontendAllowlistJson rejects unexpected intrinsic name"
  ensure ((parseFrontendAllowlistJson "test.allowlist.json"
      (feAllowlistText.replace "ixvm.bytes.digest_words_eq" "blake3.hash_words").toUTF8).toOption.isNone)
    "parseFrontendAllowlistJson rejects duplicate intrinsic name"
  ensure ((parseFrontendAllowlistJson "test.allowlist.json"
      (feAllowlistText.replace hexA hexUpper).toUTF8).toOption.isNone)
    "parseFrontendAllowlistJson rejects non-lowercase-hex binding address"
  ensure ((parseFrontendAllowlistJson "test.allowlist.json"
      (feAllowlistText.replace "IxCCAiur.IxVM.blake3PureWords" "").toUTF8).toOption.isNone)
    "parseFrontendAllowlistJson rejects empty lean_name"
  let feParsePin : FrontendKeyPin := {
    program := "frontend-parse", identity := hexA, key := hexB, entry := 0,
    rawLine := s!"frontend-parse {hexA} {hexB} 0"
  }
  let feElabStxPin : FrontendKeyPin := {
    program := "frontend-elab-stx", identity := hexB, key := hexC, entry := 0,
    rawLine := s!"frontend-elab-stx {hexB} {hexC} 0"
  }
  let feElabPin : FrontendKeyPin := {
    program := "frontend-elab", identity := hexC, key := hexA, entry := 0,
    rawLine := s!"frontend-elab {hexC} {hexA} 0"
  }
  let feIxonLitePin : FrontendKeyPin := {
    program := "frontend-ixon-lite", identity := hex64c, key := hexB, entry := 0,
    rawLine := s!"frontend-ixon-lite {hex64c} {hexB} 0"
  }
  for pin in #[feParsePin, feElabStxPin, feElabPin, feIxonLitePin] do
    ensure ((parseFrontendKeyPinLine pin.rawLine).toOption == some pin)
      s!"parseFrontendKeyPinLine accepts valid {pin.program} line"
    ensure ((parseFrontendPinDigestLine s!"{pin.program}-pin {hexC}").toOption ==
      some (pin.program, hexC)) s!"parseFrontendPinDigestLine accepts valid {pin.program}-pin line"
  -- Malformed & unknown frontend key / digest lines.
  ensure ((parseFrontendKeyPinLine s!"frontend-parse {hexA} {hexB}").toOption.isNone)
    "parseFrontendKeyPinLine rejects missing entry"
  ensure ((parseFrontendKeyPinLine s!"frontend-parse short {hexB} 0").toOption.isNone)
    "parseFrontendKeyPinLine rejects short identity digest"
  ensure ((parseFrontendKeyPinLine s!"frontend-parse {hexUpper} {hexB} 0").toOption.isNone)
    "parseFrontendKeyPinLine rejects uppercase digest"
  ensure ((parseFrontendKeyPinLine s!"frontend-parse {hexA} {hexBad} 0").toOption.isNone)
    "parseFrontendKeyPinLine rejects non-hex vk digest"
  ensure ((parseFrontendKeyPinLine s!"frontend-parse {hexA} {hexB} -1").toOption.isNone)
    "parseFrontendKeyPinLine rejects negative entry"
  ensure ((parseFrontendKeyPinLine s!"frontend-parse {hexA} {hexB} 0 extra").toOption.isNone)
    "parseFrontendKeyPinLine rejects extra field"
  ensure ((parseFrontendKeyPinLine s!"frontend-bogus {hexA} {hexB} 0").toOption.isNone)
    "parseFrontendKeyPinLine rejects unknown frontend program"
  ensure ((parseFrontendPinDigestLine s!"frontend-parse-pin {hexUpper}").toOption.isNone)
    "parseFrontendPinDigestLine rejects uppercase digest"
  ensure ((parseFrontendPinDigestLine "frontend-parse-pin short").toOption.isNone)
    "parseFrontendPinDigestLine rejects short digest"
  ensure ((parseFrontendPinDigestLine "frontend-parse-pin").toOption.isNone)
    "parseFrontendPinDigestLine rejects missing digest"
  ensure ((parseFrontendPinDigestLine s!"frontend-parse-pin {hexC} extra").toOption.isNone)
    "parseFrontendPinDigestLine rejects extra field"
  ensure ((parseFrontendPinDigestLine s!"frontend-bogus-pin {hexC}").toOption.isNone)
    "parseFrontendPinDigestLine rejects unknown frontend pin key"
  -- Empty, partial, and full 4-circuit round-trips + duplicate/orphan/malformed rejection.
  let feSampleBase :=
    s!"{v7ParametersLine}\naggregation-v7 {hexA} {hexB} 0\naggregation-v7-c {hexB} {hexC} 0\n"
  match splitOptionalFrontendPins feSampleBase with
  | .ok (stripped, extracted) =>
    ensure (stripped == feSampleBase && extracted.isEmpty)
      "splitOptionalFrontendPins preserves base when zero frontend pins are committed"
  | .error e => throw <| IO.userError s!"splitOptionalFrontendPins failed on empty input: {e}"
  let allFourFe : FrontendPins := {
    keys := #[feParsePin, feElabStxPin, feElabPin, feIxonLitePin]
    pinDigests := #[
      ("frontend-parse", hexC),
      ("frontend-elab-stx", hexA),
      ("frontend-elab", hexB),
      ("frontend-ixon-lite", hex64c)
    ]
  }
  let withAllFe := withOptionalFrontendPins feSampleBase allFourFe
  match splitOptionalFrontendPins withAllFe with
  | .ok (stripped, extracted) =>
    ensure (stripped == feSampleBase)
      "splitOptionalFrontendPins restores base cleanly with all 4 frontend pins"
    ensure (extracted == allFourFe)
      "splitOptionalFrontendPins preserves all 4 frontend key + provenance pins"
  | .error e => throw <| IO.userError s!"splitOptionalFrontendPins failed on 4-circuit input: {e}"
  ensure ((splitOptionalFrontendPins (withAllFe ++ feParsePin.rawLine ++ "\n")).toOption.isNone)
    "splitOptionalFrontendPins rejects duplicate frontend-parse line"
  ensure ((splitOptionalFrontendPins (withAllFe ++ s!"frontend-parse-pin {hexC}\n")).toOption.isNone)
    "splitOptionalFrontendPins rejects duplicate frontend-parse-pin line"
  ensure ((splitOptionalFrontendPins (feSampleBase ++ s!"frontend-elab-pin {hexB}\n")).toOption.isNone)
    "splitOptionalFrontendPins rejects orphan frontend-elab-pin without frontend-elab"
  ensure ((splitOptionalFrontendPins (feSampleBase ++ s!"frontend-bogus {hexA} {hexB} 0\n")).toOption.isNone)
    "splitOptionalFrontendPins rejects unknown frontend-* line"
  ensure ((splitOptionalFrontendPins (feSampleBase ++ "frontend-parse\n")).toOption.isNone)
    "splitOptionalFrontendPins rejects bare frontend-parse line"
  ensure ((splitOptionalFrontendPins (feSampleBase ++ "frontend-parse-pin\n")).toOption.isNone)
    "splitOptionalFrontendPins rejects bare frontend-parse-pin line"
  ensure ((checkFrontendPinPairing {}).toOption.isSome)
    "checkFrontendPinPairing accepts empty frontend pins"
  ensure ((checkFrontendPinPairing allFourFe).toOption.isSome)
    "checkFrontendPinPairing accepts paired 4-circuit frontend pins"
  ensure ((checkFrontendPinPairing { keys := #[feParsePin], pinDigests := #[] }).toOption.isNone)
    "checkFrontendPinPairing rejects frontend-* key pin missing matching <prog>-pin"
  ensure ((checkFrontendPinPairing { keys := #[], pinDigests := #[("frontend-parse", hexC)] }).toOption.isNone)
    "checkFrontendPinPairing rejects orphan <prog>-pin without matching frontend-* key pin"
  -- `resolveUpdatedFrontendPins` refreshes on-disk pin digests and preserves existing key pins.
  let updatedFe := resolveUpdatedFrontendPins {} allFourFe #[("frontend-parse", hex64c)]
  ensure (updatedFe.findKey? "frontend-parse" == some feParsePin)
    "resolveUpdatedFrontendPins preserves existing frontend-parse key pin"
  ensure (updatedFe.findPinDigest? "frontend-parse" == some hex64c)
    "resolveUpdatedFrontendPins prefers fresh on-disk frontend-parse-pin digest"
  ensure (updatedFe.findPinDigest? "frontend-elab" == some hexB)
    "resolveUpdatedFrontendPins preserves other frontend-*-pin digests"
  -- Frontend `.pin.json` provenance validation and tamper controls (Pure v7 required).
  let validFePinJson :=
    "{\"format\":\"ixcc-aiur-pin/1\",\"protocol\":\"v7\",\"entry\":\"IxVM::verify_claim\"," ++
    "\"roots\":[\"IxCCAiur.Frontend.verifyParsePure\"]," ++
    s!"\"root_address\":\"{hex64c}\"," ++
    s!"\"package_blake3\":\"{hexA}\",\"program_blake3\":\"{hexC}\",\"vk_blake3\":\"{hexB}\",\"entry_index\":0," ++
    s!"\"certified_bindings_allowlist_count\":2,\"certified_bindings_allowlist_blake3\":\"{feAllowlistDigest}\"," ++
    "\"certified_build\":true,\"certified_artifact\":true,\"params_entry\":true," ++
    "\"const_fold\":false,\"inline_fuse\":false,\"vectorized\":false,\"vectorized_count\":0," ++
    "\"static_hfuel_ok\":true,\"fuel_erase_min\":36028797018963968,\"row_cap\":1073741824," ++
    "\"inlined_fn_count\":1,\"max_expand_depth\":5,\"bind_slope\":63,\"bind_slack\":256," ++
    "\"ptr_slope\":0,\"ptr_slack\":0,\"rom_depth\":0,\"u32_d\":0}"
  ensure ((validateFrontendPinJson "tools/frontend-parse.pin.json" validFePinJson feAllowlistDigest feParsePin).toOption.isSome)
    "validateFrontendPinJson accepts valid certified unfused Pure v7 frontend pin JSON"
  ensure ((validateFrontendPinJson "tools/frontend-parse.pin.json"
      (validFePinJson.replace "\"protocol\":\"v7\"," "") feAllowlistDigest feParsePin).toOption.isNone)
    "validateFrontendPinJson rejects legacy v6 frontend pin JSON missing protocol=v7"
  ensure ((validateFrontendPinJson "tools/frontend-parse.pin.json"
      (validFePinJson.replace "\"protocol\":\"v7\"" "\"protocol\":\"v6\"") feAllowlistDigest feParsePin).toOption.isNone)
    "validateFrontendPinJson rejects protocol=v6 frontend pin JSON"
  ensure ((checkFrontendV7VkB2m16 { keys := #[feParsePin], pinDigests := #[("frontend-parse", hexC)] }
      #[("frontend-parse", hex128a), ("frontend-parse-vk64", hex128a), ("frontend-parse-zk-vk64", hex128b)]).toOption.isSome)
    "checkFrontendV7VkB2m16 accepts complete Pure v7 vk-b2m16 triple"
  ensure ((checkFrontendV7VkB2m16 { keys := #[feParsePin], pinDigests := #[("frontend-parse", hexC)] }
      #[("frontend-parse", hex128a)]).toOption.isNone)
    "checkFrontendV7VkB2m16 rejects frontend pin missing -vk64/-zk-vk64 digests"
  let fePinJsonNullVk :=
    validFePinJson.replace s!"\"vk_blake3\":\"{hexB}\"" "\"vk_blake3\":null"
  match parseFrontendPinJson "tools/frontend-parse.pin.json" fePinJsonNullVk
      feAllowlistDigest (frontendExpectedRootName? "frontend-parse") with
  | .ok parsed =>
    ensure parsed.vkBlake3?.isNone
      "parseFrontendPinJson parses raw frontend pin JSON with null vk_blake3"
  | .error e =>
    throw <| IO.userError s!"parseFrontendPinJson failed on raw null vk_blake3: {e}"
  ensure ((validateFrontendPinJson "tools/frontend-parse.pin.json"
      fePinJsonNullVk feAllowlistDigest feParsePin).toOption.isNone)
    "validateFrontendPinJson rejects committed frontend pin JSON with null vk_blake3"
  ensure ((validateFrontendPinJson "tools/frontend-parse.pin.json"
      (validFePinJson.replace "\"roots\":[\"IxCCAiur.Frontend.verifyParsePure\"]," "")
      feAllowlistDigest feParsePin).toOption.isNone)
    "validateFrontendPinJson rejects missing roots field"
  ensure ((validateFrontendPinJson "tools/frontend-parse.pin.json"
      (validFePinJson.replace "[\"IxCCAiur.Frontend.verifyParsePure\"]" "null")
      feAllowlistDigest feParsePin).toOption.isNone)
    "validateFrontendPinJson rejects null roots field"
  ensure ((validateFrontendPinJson "tools/frontend-parse.pin.json"
      (validFePinJson.replace "[\"IxCCAiur.Frontend.verifyParsePure\"]" "[]")
      feAllowlistDigest feParsePin).toOption.isNone)
    "validateFrontendPinJson rejects empty roots array"
  ensure ((validateFrontendPinJson "tools/frontend-parse.pin.json"
      validFePinJson feAllowlistDigest { feParsePin with identity := hexC }).toOption.isNone)
    "validateFrontendPinJson rejects tampered package_blake3"
  ensure ((validateFrontendPinJson "tools/frontend-parse.pin.json"
      validFePinJson feAllowlistDigest { feParsePin with key := hexC }).toOption.isNone)
    "validateFrontendPinJson rejects tampered vk_blake3"
  ensure ((validateFrontendPinJson "tools/frontend-parse.pin.json"
      validFePinJson feAllowlistDigest { feParsePin with entry := 1 }).toOption.isNone)
    "validateFrontendPinJson rejects tampered entry_index"
  ensure ((validateFrontendPinJson "tools/frontend-parse.pin.json"
      validFePinJson hexC feParsePin).toOption.isNone)
    "validateFrontendPinJson rejects tampered allowlist digest"
  ensure ((validateFrontendPinJson "tools/frontend-parse.pin.json"
      (validFePinJson.replace "\"certified_bindings_allowlist_count\":2" "\"certified_bindings_allowlist_count\":31")
      feAllowlistDigest feParsePin).toOption.isNone)
    "validateFrontendPinJson rejects wrong allowlist count"
  ensure ((validateFrontendPinJson "tools/frontend-parse.pin.json"
      (validFePinJson.replace "IxCCAiur.Frontend.verifyParsePure" "IxCCAiur.Frontend.verifyElabPure")
      feAllowlistDigest feParsePin).toOption.isNone)
    "validateFrontendPinJson rejects mismatched roots entry"
  ensure ((validateFrontendPinJson "tools/frontend-parse.pin.json"
      (validFePinJson.replace "\"certified_build\":true" "\"certified_build\":false")
      feAllowlistDigest feParsePin).toOption.isNone)
    "validateFrontendPinJson rejects certified_build=false"
  ensure ((validateFrontendPinJson "tools/frontend-parse.pin.json"
      (validFePinJson.replace "\"certified_artifact\":true" "\"certified_artifact\":false")
      feAllowlistDigest feParsePin).toOption.isNone)
    "validateFrontendPinJson rejects certified_artifact=false"
  ensure ((validateFrontendPinJson "tools/frontend-parse.pin.json"
      (validFePinJson.replace "\"params_entry\":true" "\"params_entry\":false")
      feAllowlistDigest feParsePin).toOption.isNone)
    "validateFrontendPinJson rejects params_entry=false"
  ensure ((validateFrontendPinJson "tools/frontend-parse.pin.json"
      (validFePinJson.replace "\"static_hfuel_ok\":true" "\"static_hfuel_ok\":false")
      feAllowlistDigest feParsePin).toOption.isNone)
    "validateFrontendPinJson rejects static_hfuel_ok=false"
  ensure ((validateFrontendPinJson "tools/frontend-parse.pin.json"
      (validFePinJson.replace "\"inline_fuse\":false" "\"inline_fuse\":true")
      feAllowlistDigest feParsePin).toOption.isNone)
    "validateFrontendPinJson rejects fused inline_fuse=true on frontend pin"
  ensure ((validateFrontendPinJson "tools/frontend-parse.pin.json"
      (validFePinJson.replace "\"const_fold\":false" "\"const_fold\":true")
      feAllowlistDigest feParsePin).toOption.isNone)
    "validateFrontendPinJson rejects const_fold=true on frontend pin"
  ensure ((validateFrontendPinJson "tools/frontend-parse.pin.json"
      (validFePinJson.replace "\"u32_d\":0}" "\"u32_d\":0,\"params_stream_entry\":true}")
      feAllowlistDigest feParsePin).toOption.isNone)
    "validateFrontendPinJson rejects params_stream_entry=true on frontend pin"
  ensure ((validateFrontendPinJson "tools/frontend-parse.pin.json"
      (validFePinJson.replace "\"u32_d\":0}" "\"u32_d\":0,\"join_point_inline\":true}")
      feAllowlistDigest feParsePin).toOption.isNone)
    "validateFrontendPinJson rejects join_point_inline=true on frontend pin"
  let tamperedFeHfuel :=
    (validFePinJson.replace "\"row_cap\":1073741824" "\"row_cap\":549755813888").replace
      "\"inlined_fn_count\":1" "\"inlined_fn_count\":3394"
  ensure ((validateFrontendPinJson "tools/frontend-parse.pin.json"
      tamperedFeHfuel feAllowlistDigest feParsePin).toOption.isNone)
    "validateFrontendPinJson rejects spoofed static_hfuel_ok=true when clock bound fails"
  let fePinDigest1 := Tiling2Derive.hexOf (Tiling2Derive.blake3 validFePinJson.toUTF8)
  let fePinDigest2 := Tiling2Derive.hexOf (Tiling2Derive.blake3 (validFePinJson ++ " ").toUTF8)
  ensure (isLowerHex64 fePinDigest1 && fePinDigest1 != fePinDigest2)
    "frontend pin JSON BLAKE3 detects 1-byte tamper"
  IO.println "[check-formal-keys] self-tests passed."

def formalKeysBin (repoRoot : FilePath) : FilePath :=
  repoRoot / ".lake" / "build" / "bin" / "formal-keys"

def keyParityBin (repoRoot : FilePath) : FilePath :=
  repoRoot / ".lake" / "build" / "bin" / "key-parity"

def b3sumBin (repoRoot : FilePath) : FilePath :=
  repoRoot / ".lake" / "build" / "bin" / "b3sum"

/-- Build `formal-keys` and `key-parity` together once per invocation, surfacing
diagnostics on failure. -/
def buildFormalKeysAndParity (repoRoot : FilePath) (env : Array (String × Option String)) :
    IO UInt32 := do
  let buildOut ← IO.Process.output {
    cmd := "lake"
    args := #["build", "formal-keys", "key-parity"]
    cwd := some repoRoot
    env
  }
  unless buildOut.exitCode == 0 do
    if !buildOut.stdout.isEmpty then IO.eprint buildOut.stdout
    if !buildOut.stderr.isEmpty then IO.eprint buildOut.stderr
    IO.eprintln s!"[check-formal-keys] `lake build formal-keys key-parity` failed with exit code {buildOut.exitCode}"
  return buildOut.exitCode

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

/-- Compute the pure-Lean BLAKE3 digest of `file` via direct compiled `.lake/build/bin/b3sum`
or `.lake/build/bin/key-parity digest` (avoiding `lake exe` startup overhead), falling back
to `lake exe key-parity digest` if neither binary is built yet. -/
def computeFileBlake3 (repoRoot : FilePath) (env : Array (String × Option String))
    (file : FilePath) : IO (Except String String) := do
  let b3 := b3sumBin repoRoot
  if ← b3.pathExists then
    let out ← IO.Process.output {
      cmd := b3.toString
      args := #[file.toString]
      cwd := some repoRoot
      env
    }
    unless out.exitCode == 0 do
      return .error s!"`b3sum {file}` failed (exit {out.exitCode}): {out.stderr}"
    let tok := ((out.stdout.trimAscii.toString.splitOn " ").headD "").trimAscii.toString
    if isLowerHex64 tok then
      return .ok tok
    return .error s!"malformed b3sum output for {file}: `{out.stdout.trimAscii.toString}`"
  let kp := keyParityBin repoRoot
  if ← kp.pathExists then
    let out ← IO.Process.output {
      cmd := kp.toString
      args := #["digest", file.toString]
      cwd := some repoRoot
      env
    }
    unless out.exitCode == 0 do
      return .error s!"`key-parity digest {file}` failed (exit {out.exitCode}): {out.stderr}"
    return parseKeyParityDigestOutput out.stdout
  let out ← IO.Process.output {
    cmd := "lake"
    args := #["exe", "key-parity", "digest", file.toString]
    cwd := some repoRoot
    env
  }
  unless out.exitCode == 0 do
    return .error s!"`lake exe key-parity digest {file}` failed (exit {out.exitCode}): {out.stderr}"
  return parseKeyParityDigestOutput out.stdout

/-- Strip optional pin lines that `key-parity pins` does not consume (already validated by
`CheckFormalKeys`), returning `(strippedText, wasModified)`. -/
def stripPinTextForKeyParity (rawText : String) : String × Bool :=
  let (s1, stripped1) := match splitOptionalCompiledPinDigest rawText with
    | .ok (stripped, some _) => (stripped, true)
    | _ => (rawText, false)
  let (s2, stripped2) := match splitCompiledBindingLine s1 with
    | .ok (stripped, some _) => (stripped, true)
    | _ => (s1, false)
  let (s3, stripped3) := match splitOptionalCompiledAggrPin s2 with
    | .ok (stripped, some _) => (stripped, true)
    | _ => (s2, false)
  let (s3a, stripped3a) := match splitOptionalIxvmAAggrPin s3 with
    | .ok (stripped, some _) => (stripped, true)
    | _ => (s3, false)
  let (forKeyParity, stripped4) := match splitOptionalFrontendPins s3a with
    | .ok (stripped, fp) => (stripped, !fp.isEmpty)
    | _ => (s3a, false)
  (forKeyParity, stripped1 || stripped2 || stripped3 || stripped3a || stripped4)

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
  let (forKeyParity, needsCopy) := stripPinTextForKeyParity rawText
  let kp := keyParityBin repoRoot
  let runOn (path : FilePath) : IO UInt32 := do
    let useDirect ← kp.pathExists
    let child ← IO.Process.spawn {
      cmd := if useDirect then kp.toString else "lake"
      args := if useDirect then #["pins", path.toString] else #["exe", "key-parity", "pins", path.toString]
      cwd := some repoRoot
      env
    }
    child.wait
  let code ←
    if needsCopy then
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

/-- Candidate cache directories for compiled IxVM (`ixvm-c`) artifacts:
`IX_AIUR_CACHE` (if set), `<repoRoot>/.lake/aiur`, and `<repoRoot>/IxCCAiur/.lake/aiur`. -/
def compiledArtifactCacheDirs (repoRoot : FilePath) : IO (Array FilePath) := do
  let mut dirs : Array FilePath := #[]
  if let some raw ← IO.getEnv "IX_AIUR_CACHE" then
    if !raw.isEmpty then
      let p := FilePath.mk raw
      dirs := dirs.push (if p.isAbsolute then p else repoRoot / p)
  dirs := dirs.push (repoRoot / ".lake" / "aiur")
  dirs := dirs.push (repoRoot / "IxCCAiur" / ".lake" / "aiur")
  return dirs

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
  let dirs ← compiledArtifactCacheDirs repoRoot
  for dir in dirs do
    for name in #[s!"ixvm-c-{pin.identity}.ixa", "ixvm-c.ixa"] do
      let cand := dir / name
      if ← cand.pathExists then
        return .ok (some cand)
  return .ok none

/-- Locate a local `ixvm-c.ixa` artifact for `--update` so `formal-keys --ixvm-c <path>`
can refresh `ixvm-c` and `ixvm-c-pin` directly instead of preserving stale committed lines.
Prefers `IX_IXVM_COMPILED_ARTIFACT`, then `<cacheDir>/ixvm-c-<pkg_blake3>.ixa` matching
`tools/ixvm-c.pin.json` (when present), then `<cacheDir>/ixvm-c.ixa`, then any cached
`<cacheDir>/ixvm-c-*.ixa`. -/
def locateCompiledIxvmForUpdate (repoRoot : FilePath) (explicitEnv? : Option String) :
    IO (Except String (Option FilePath)) := do
  if let some raw := explicitEnv? then
    let p := FilePath.mk raw
    let resolved := if p.isAbsolute then p else repoRoot / p
    if ← resolved.pathExists then
      return .ok (some resolved)
    else
      return .error s!"IX_IXVM_COMPILED_ARTIFACT={raw} does not exist"
  let dirs ← compiledArtifactCacheDirs repoRoot
  let compiledPinPath := repoRoot / compiledPinRelPath
  let pinPkg? : Option String ←
    if ← compiledPinPath.pathExists then
      let txt ← IO.FS.readFile compiledPinPath
      match parseCompiledIxvmPinJson compiledPinRelPath.toString txt with
      | .ok parsed => pure (some parsed.packageBlake3)
      | .error _ => pure none
    else pure none
  if let some pkg := pinPkg? then
    for dir in dirs do
      let cand := dir / s!"ixvm-c-{pkg}.ixa"
      if ← cand.pathExists then
        return .ok (some cand)
  for dir in dirs do
    let plain := dir / "ixvm-c.ixa"
    if ← plain.pathExists then
      return .ok (some plain)
  for dir in dirs do
    if ← dir.isDir then
      let entries ← dir.readDir
      let mut matches_ : Array FilePath := #[]
      for entry in entries do
        let fn := entry.fileName
        if fn.startsWith "ixvm-c-" && fn.endsWith ".ixa" then
          matches_ := matches_.push entry.path
      matches_ := matches_.qsort (·.toString < ·.toString)
      if let some first := matches_[0]? then
        return .ok (some first)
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

/-- Enforce Lean↔Rust Pure Protocol `v7` verifying-key parity on `ixvm-c` when
`IX_IXVM_COMPILED_ARTIFACT` or a cached `ixvm-c.ixa` is available (and fail closed if
`requireParity = true` and no artifact is found). Verifies the artifact BLAKE3 digest against
`pin.identity`, re-derives `ixvm-c` via `formal-keys --ixvm-c <art>`, exports its Pure `v7`
Rust verifying key `ixvm-c.rust.key.bin`, checks its digest against `pin.key`, and runs
`lake exe key-parity ixa`. -/
def checkCompiledIxvmParity (repoRoot : FilePath) (env : Array (String × Option String))
    (pin : CompiledIxvmKeyPin) (_pinJsonDigest? : Option String)
    (compiledArtEnv? : Option String) (_aiurHostEnv? : Option String)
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
  match ← computeFileBlake3 repoRoot env artPath with
  | .ok actualPkg =>
    unless actualPkg == pin.identity do
      IO.eprintln s!"[check-formal-keys] {artPath} hashes to {actualPkg}, expected {pin.identity}"
      return 1
  | .error e =>
    IO.eprintln s!"[check-formal-keys] failed to hash {artPath}: {e}"
    return 1
  IO.FS.withTempDir fun dir => do
    let fk := formalKeysBin repoRoot
    let useFk ← fk.pathExists
    let expOut ← IO.Process.output {
      cmd := if useFk then fk.toString else "lake"
      args := (if useFk then #[] else #["exe", "formal-keys"]) ++
        #["--export", dir.toString, "--only", "--ixvm-c", artPath.toString]
      cwd := some repoRoot
      env
    }
    unless expOut.exitCode == 0 do
      if !expOut.stdout.isEmpty then IO.eprint expOut.stdout
      if !expOut.stderr.isEmpty then IO.eprint expOut.stderr
      IO.eprintln s!"[check-formal-keys] `formal-keys --export --only --ixvm-c` failed on {artPath}"
      return expOut.exitCode
    let rustKeyPath := dir / "ixvm-c.rust.key.bin"
    match ← computeFileBlake3 repoRoot env rustKeyPath with
    | .ok rustVkDigest =>
      unless rustVkDigest == pin.key do
        IO.eprintln s!"[check-formal-keys] exported ixvm-c Pure v7 Rust VK hashes to {rustVkDigest}, expected {pin.key}"
        return 1
    | .error e =>
      IO.eprintln s!"[check-formal-keys] failed to hash {rustKeyPath}: {e}"
      return 1
    let kp := keyParityBin repoRoot
    let useKp ← kp.pathExists
    let parityChild ← IO.Process.spawn {
      cmd := if useKp then kp.toString else "lake"
      args := (if useKp then #[] else #["exe", "key-parity"]) ++
        #["ixa", artPath.toString, rustKeyPath.toString]
      cwd := some repoRoot
      env
    }
    let parityCode ← parityChild.wait
    if parityCode == 0 then
      IO.println s!"ixvm-c: Lean<->Rust verifying key byte-equal and matches pinned {pin.key}"
    else
      IO.eprintln s!"LEAN VERIFYING KEY FOR ixvm-c DIFFERS from Rust key of {artPath}"
    return parityCode

/-- Locate the cached `stark-export-fixed-ixvm-*.ixa` artifact whose BLAKE3 digest equals
`aggrPin.identity` under `IX_AIUR_CACHE` or `.lake/aiur` (handling both 64-hex BLAKE3 and
128-hex B2M16 Pure `v7` cache filenames). -/
def locateCompiledAggrArtifact (repoRoot : FilePath) (env : Array (String × Option String))
    (aggrPin : CompiledIxvmKeyPin) :
    IO (Option FilePath) := do
  let dirs ← compiledArtifactCacheDirs repoRoot
  for dir in dirs do
    let cand := dir / s!"stark-export-fixed-ixvm-{aggrPin.identity}.ixa"
    if ← cand.pathExists then
      return some cand
  for dir in dirs do
    if ← dir.isDir then
      let entries ← dir.readDir
      let mut cands : Array FilePath := #[]
      for entry in entries do
        let fn := entry.fileName
        if fn.startsWith "stark-export-fixed-ixvm-" && fn.endsWith ".ixa" then
          cands := cands.push entry.path
      cands := cands.qsort (·.toString < ·.toString)
      for cand in cands do
        if let .ok actualPkg ← computeFileBlake3 repoRoot env cand then
          if actualPkg == aggrPin.identity then
            return some cand
  return none

/-- Enforce fresh `MultiStark.FixedIxvmKey` derivation and Lean↔Rust verifying-key parity
on a committed or candidate `aggregation-c` pin whenever `IX_IXVM_COMPILED_ARTIFACT` or a
cached `ixvm-c.ixa` is available (and fail closed if `requireParity = true` and no `ixvm-c.ixa`
is found). Re-derives `aggregation-c` from `ixvm-c.ixa` via `formal-keys --ixvm-c <art> --with-aggr-c`,
checks exact pin equality (package digest, VK digest, entry index), verifies the cached
`stark-export-fixed-ixvm-<identity>.ixa` digest, exports `aggregation-c.rust.key.bin`, checks
its digest against `aggrPin.key`, and runs `lake exe key-parity ixa`. -/
def checkCompiledAggrParity (repoRoot : FilePath) (env : Array (String × Option String))
    (compiledPin aggrPin : CompiledIxvmKeyPin)
    (compiledArtEnv? : Option String) (requireParity : Bool) : IO UInt32 := do
  let artPath? ← match ← locateCompiledIxvmArtifact repoRoot compiledPin compiledArtEnv? with
    | .ok p? => pure p?
    | .error e =>
      IO.eprintln s!"[check-formal-keys] {e}"
      return 1
  let some artPath := artPath?
    | if requireParity then
        IO.eprintln "[check-formal-keys] IX_REQUIRE_IXVM_C_PARITY=1 set, but no ixvm-c.ixa found to verify committed aggregation-c pin (set IX_IXVM_COMPILED_ARTIFACT)"
        return 1
      else
        IO.println "[check-formal-keys] note: no local ixvm-c.ixa found (set IX_IXVM_COMPILED_ARTIFACT to also verify aggregation-c pin and Lean<->Rust key-parity ixa)"
        return 0
  IO.FS.withTempDir fun dir => do
    let fk := formalKeysBin repoRoot
    let useFk ← fk.pathExists
    let child ← IO.Process.spawn {
      cmd := if useFk then fk.toString else "lake"
      args := (if useFk then #[] else #["exe", "formal-keys"]) ++
        #["--also-export", dir.toString, "--ixvm-c", artPath.toString, "--with-aggr-c"]
      cwd := some repoRoot
      env
      stdout := .piped
      stderr := .inherit
    }
    let derivedOut ← child.stdout.readToEnd
    let exeCode ← child.wait
    unless exeCode == 0 do
      IO.eprintln s!"[check-formal-keys] `formal-keys --ixvm-c {artPath} --with-aggr-c` failed with exit code {exeCode}"
      return exeCode
    let (_, derivedAggrC?) ← match splitOptionalCompiledAggrPin derivedOut with
      | .ok pair => pure pair
      | .error e =>
        IO.eprintln s!"[check-formal-keys] derived aggregation-c line invalid: {e}"
        return 1
    let some derivedAggrC := derivedAggrC?
      | IO.eprintln "[check-formal-keys] `formal-keys --with-aggr-c` produced no `aggregation-c` line"
        return 1
    unless derivedAggrC == aggrPin do
      IO.eprintln s!"COMPILED AGGR PIN MISMATCH: {pinRelPath} pins `{aggrPin.rawLine}`, \
        derived `{derivedAggrC.rawLine}`"
      return 1
    let some aggrIxa ← locateCompiledAggrArtifact repoRoot env aggrPin
      | IO.eprintln s!"[check-formal-keys] missing cached stark-export-fixed-ixvm-{aggrPin.identity}.ixa after formal-keys --with-aggr-c"
        return 1
    match ← computeFileBlake3 repoRoot env aggrIxa with
    | .ok actualPkg =>
      unless actualPkg == aggrPin.identity do
        IO.eprintln s!"[check-formal-keys] {aggrIxa} hashes to {actualPkg}, expected {aggrPin.identity}"
        return 1
    | .error e =>
      IO.eprintln s!"[check-formal-keys] failed to hash {aggrIxa}: {e}"
      return 1
    let rustKeyPath := dir / "aggregation-v7-c.rust.key.bin"
    match ← computeFileBlake3 repoRoot env rustKeyPath with
    | .ok rustVkDigest =>
      unless rustVkDigest == aggrPin.key do
        IO.eprintln s!"[check-formal-keys] exported aggregation-v7-c Rust VK hashes to {rustVkDigest}, expected {aggrPin.key}"
        return 1
    | .error e =>
      IO.eprintln s!"[check-formal-keys] failed to hash {rustKeyPath}: {e}"
      return 1
    let kp := keyParityBin repoRoot
    let useKp ← kp.pathExists
    let parityChild ← IO.Process.spawn {
      cmd := if useKp then kp.toString else "lake"
      args := (if useKp then #[] else #["exe", "key-parity"]) ++
        #["ixa", aggrIxa.toString, rustKeyPath.toString]
      cwd := some repoRoot
      env
    }
    let parityCode ← parityChild.wait
    if parityCode == 0 then
      IO.println s!"aggregation-v7-c: Lean<->Rust verifying key byte-equal and matches pinned {aggrPin.key}"
    else
      IO.eprintln s!"LEAN VERIFYING KEY FOR aggregation-v7-c DIFFERS from Rust key of {aggrIxa}"
    return parityCode

/-- Enforce cached artifact BLAKE3 verification and Lean↔Rust verifying-key parity
on a committed or candidate `aggregation-a` pin (`MultiStark.FixedIxvmKey` for `ixvm-a`).
Verifies the cached `stark-export-fixed-ixvm-<identity>.ixa` digest, exports
`aggregation-a.rust.key.bin` via `formal-keys --export --only --aggr-a`, checks its digest
against `aggrPin.key`, and runs `key-parity ixa`. -/
def checkIxvmAAggrParity (repoRoot : FilePath) (env : Array (String × Option String))
    (aggrPin : CompiledIxvmKeyPin) : IO UInt32 := do
  let some aggrIxa ← locateCompiledAggrArtifact repoRoot env aggrPin
    | IO.eprintln s!"[check-formal-keys] missing cached stark-export-fixed-ixvm-{aggrPin.identity}.ixa after formal-keys --with-aggr-a"
      return 1
  match ← computeFileBlake3 repoRoot env aggrIxa with
  | .ok actualPkg =>
    unless actualPkg == aggrPin.identity do
      IO.eprintln s!"[check-formal-keys] {aggrIxa} hashes to {actualPkg}, expected {aggrPin.identity}"
      return 1
  | .error e =>
    IO.eprintln s!"[check-formal-keys] failed to hash {aggrIxa}: {e}"
    return 1
  IO.FS.withTempDir fun dir => do
    let fk := formalKeysBin repoRoot
    let useFk ← fk.pathExists
    let expOut ← IO.Process.output {
      cmd := if useFk then fk.toString else "lake"
      args := (if useFk then #[] else #["exe", "formal-keys"]) ++
        #["--export", dir.toString, "--only", "--aggr-a", aggrIxa.toString]
      cwd := some repoRoot
      env
    }
    unless expOut.exitCode == 0 do
      if !expOut.stdout.isEmpty then IO.eprint expOut.stdout
      if !expOut.stderr.isEmpty then IO.eprint expOut.stderr
      IO.eprintln s!"[check-formal-keys] `formal-keys --export --only --aggr-a` failed on {aggrIxa}"
      return expOut.exitCode
    let rustKeyPath := dir / "aggregation-v7-a.rust.key.bin"
    match ← computeFileBlake3 repoRoot env rustKeyPath with
    | .ok rustVkDigest =>
      unless rustVkDigest == aggrPin.key do
        IO.eprintln s!"[check-formal-keys] exported aggregation-v7-a Rust VK hashes to {rustVkDigest}, expected {aggrPin.key}"
        return 1
    | .error e =>
      IO.eprintln s!"[check-formal-keys] failed to hash {rustKeyPath}: {e}"
      return 1
    let kp := keyParityBin repoRoot
    let useKp ← kp.pathExists
    let parityChild ← IO.Process.spawn {
      cmd := if useKp then kp.toString else "lake"
      args := (if useKp then #[] else #["exe", "key-parity"]) ++
        #["ixa", aggrIxa.toString, rustKeyPath.toString]
      cwd := some repoRoot
      env
    }
    let parityCode ← parityChild.wait
    if parityCode == 0 then
      IO.println s!"aggregation-v7-a: Lean<->Rust verifying key byte-equal and matches pinned {aggrPin.key}"
    else
      IO.eprintln s!"LEAN VERIFYING KEY FOR aggregation-v7-a DIFFERS from Rust key of {aggrIxa}"
    return parityCode

/-- Specification of one concurrent `key-parity` verification subprocess. -/
private structure ParityJob where
  args : Array String
  okLine : String := ""
  errLine : String := ""
  unchangedReason : String := ""
  deriving Inhabited

/-- Captured result of one concurrent `key-parity` subprocess. -/
private structure ParityResult where
  exitCode : UInt32
  stdout : String := ""
  stderr : String := ""
  deriving Inhabited

/-- Run all queued `key-parity` jobs concurrently via `IO.asTask`, invoking
`.lake/build/bin/key-parity` directly, and await every task before returning. -/
private def runParityJobsParallel (repoRoot : FilePath) (env : Array (String × Option String))
    (jobs : Array ParityJob) : IO (Array (ParityJob × ParityResult)) := do
  let kp := keyParityBin repoRoot
  let useKp ← kp.pathExists
  let tasks ← jobs.mapM fun job =>
    IO.asTask do
      let out ← IO.Process.output {
        cmd := if useKp then kp.toString else "lake"
        args := (if useKp then #[] else #["exe", "key-parity"]) ++ job.args
        cwd := some repoRoot
        env
      }
      return ({ exitCode := out.exitCode, stdout := out.stdout, stderr := out.stderr } : ParityResult)
  let mut results : Array (ParityJob × ParityResult) := Array.mkEmpty jobs.size
  for (job, t) in jobs.zip tasks do
    match ← IO.wait t with
    | .ok res => results := results.push (job, res)
    | .error e =>
      results := results.push (job, { exitCode := 1, stderr := s!"{e}\n" })
  return results

/-- Prepare all fail-closed `.ixa` and exported `.rust.key.bin` digest checks (reusing the
single `--also-export` directory populated by `formal-keys` whenever present, and falling back
to selective `--export --only` otherwise), then execute all `key-parity` checks
(`pins ixvm-a`, `pins aggregation-v7`, and `ixa` for `ixvm-c`, `aggregation-v7-a`,
`aggregation-v7-c`) concurrently via `IO.asTask`. -/
def runAllParityChecksParallel (repoRoot : FilePath) (env : Array (String × Option String))
    (exportDir : FilePath) (pinText : String) (pinLabel : FilePath)
    (compiledPin : CompiledIxvmKeyPin)
    (aggrAPin? aggrCPin? : Option CompiledIxvmKeyPin)
    (compiledArtEnv? : Option String) (requireParity : Bool)
    (preExportedIxvmCPath? : Option FilePath) (preExportedAggrA alreadyDerivedAggrC : Bool)
    (unchangedPrefix? : Option String := none) : IO UInt32 := do
  let failUnchanged (reason : String) (code : UInt32 := 1) : IO UInt32 := do
    if let some pfx := unchangedPrefix? then
      IO.eprintln s!"{pfx}{reason}"
    return code
  let (forKeyParity, _) := stripPinTextForKeyParity pinText
  let pinsPath := exportDir / "formal-aiur.keys.pins"
  IO.FS.writeFile pinsPath forKeyParity
  let mut jobs : Array ParityJob := #[
    { args := #["pins", pinsPath.toString, "ixvm-a"] },
    { args := #["pins", pinsPath.toString, "aggregation-v7"] }
  ]
  let fk := formalKeysBin repoRoot
  let useFk ← fk.pathExists
  let exportSelective (subDirName : String) (extraArgs : Array String) (desc : String) :
      IO (Except UInt32 FilePath) := do
    let subDir := exportDir / subDirName
    let expOut ← IO.Process.output {
      cmd := if useFk then fk.toString else "lake"
      args := (if useFk then #[] else #["exe", "formal-keys"]) ++
        #["--export", subDir.toString, "--only"] ++ extraArgs
      cwd := some repoRoot
      env
    }
    unless expOut.exitCode == 0 do
      if !expOut.stdout.isEmpty then IO.eprint expOut.stdout
      if !expOut.stderr.isEmpty then IO.eprint expOut.stderr
      IO.eprintln s!"[check-formal-keys] `formal-keys --export --only {desc}` failed"
      return .error expOut.exitCode
    return .ok subDir

  -- 1. Prep `ixvm-c` parity job.
  let ixvmCArt? ← match ← locateCompiledIxvmArtifact repoRoot compiledPin compiledArtEnv? with
    | .ok p? => pure p?
    | .error e =>
      IO.eprintln s!"[check-formal-keys] {e}"
      return ← failUnchanged "ixvm-c Lean<->Rust key parity failed"
  match ixvmCArt? with
  | none =>
    if requireParity then
      IO.eprintln "[check-formal-keys] IX_REQUIRE_IXVM_C_PARITY=1 set, but no ixvm-c.ixa found (set IX_IXVM_COMPILED_ARTIFACT)"
      return ← failUnchanged "ixvm-c Lean<->Rust key parity failed"
    else
      IO.println "[check-formal-keys] note: no local ixvm-c.ixa found (set IX_IXVM_COMPILED_ARTIFACT to also run Lean<->Rust key-parity ixa)"
  | some artPath =>
    match ← computeFileBlake3 repoRoot env artPath with
    | .ok actualPkg =>
      unless actualPkg == compiledPin.identity do
        IO.eprintln s!"[check-formal-keys] {artPath} hashes to {actualPkg}, expected {compiledPin.identity}"
        return ← failUnchanged "ixvm-c Lean<->Rust key parity failed"
    | .error e =>
      IO.eprintln s!"[check-formal-keys] failed to hash {artPath}: {e}"
      return ← failUnchanged "ixvm-c Lean<->Rust key parity failed"
    let preKey := exportDir / "ixvm-c.rust.key.bin"
    let rustKeyPath ←
      if preExportedIxvmCPath? == some artPath && (← preKey.pathExists) then
        pure preKey
      else
        match ← exportSelective "ixvm-c" #["--ixvm-c", artPath.toString] s!"--ixvm-c {artPath}" with
        | .ok subDir => pure (subDir / "ixvm-c.rust.key.bin")
        | .error code => return ← failUnchanged "ixvm-c Lean<->Rust key parity failed" code
    match ← computeFileBlake3 repoRoot env rustKeyPath with
    | .ok rustVkDigest =>
      unless rustVkDigest == compiledPin.key do
        IO.eprintln s!"[check-formal-keys] exported ixvm-c Pure v7 Rust VK hashes to {rustVkDigest}, expected {compiledPin.key}"
        return ← failUnchanged "ixvm-c Lean<->Rust key parity failed"
    | .error e =>
      IO.eprintln s!"[check-formal-keys] failed to hash {rustKeyPath}: {e}"
      return ← failUnchanged "ixvm-c Lean<->Rust key parity failed"
    jobs := jobs.push {
      args := #["ixa", artPath.toString, rustKeyPath.toString]
      okLine := s!"ixvm-c: Lean<->Rust verifying key byte-equal and matches pinned {compiledPin.key}"
      errLine := s!"LEAN VERIFYING KEY FOR ixvm-c DIFFERS from Rust key of {artPath}"
      unchangedReason := "ixvm-c Lean<->Rust key parity failed"
    }

  -- 2. Prep `aggregation-v7-a` parity job.
  if let some aggrAPin := aggrAPin? then
    let some aggrIxa ← locateCompiledAggrArtifact repoRoot env aggrAPin
      | IO.eprintln s!"[check-formal-keys] missing cached stark-export-fixed-ixvm-{aggrAPin.identity}.ixa after formal-keys --with-aggr-a"
        return ← failUnchanged "aggregation-a pin/parity check failed"
    match ← computeFileBlake3 repoRoot env aggrIxa with
    | .ok actualPkg =>
      unless actualPkg == aggrAPin.identity do
        IO.eprintln s!"[check-formal-keys] {aggrIxa} hashes to {actualPkg}, expected {aggrAPin.identity}"
        return ← failUnchanged "aggregation-a pin/parity check failed"
    | .error e =>
      IO.eprintln s!"[check-formal-keys] failed to hash {aggrIxa}: {e}"
      return ← failUnchanged "aggregation-a pin/parity check failed"
    let preKey := exportDir / "aggregation-v7-a.rust.key.bin"
    let rustKeyPath ←
      if preExportedAggrA && (← preKey.pathExists) then
        pure preKey
      else
        match ← exportSelective "aggr-a" #["--aggr-a", aggrIxa.toString] s!"--aggr-a {aggrIxa}" with
        | .ok subDir => pure (subDir / "aggregation-v7-a.rust.key.bin")
        | .error code => return ← failUnchanged "aggregation-a pin/parity check failed" code
    match ← computeFileBlake3 repoRoot env rustKeyPath with
    | .ok rustVkDigest =>
      unless rustVkDigest == aggrAPin.key do
        IO.eprintln s!"[check-formal-keys] exported aggregation-v7-a Rust VK hashes to {rustVkDigest}, expected {aggrAPin.key}"
        return ← failUnchanged "aggregation-a pin/parity check failed"
    | .error e =>
      IO.eprintln s!"[check-formal-keys] failed to hash {rustKeyPath}: {e}"
      return ← failUnchanged "aggregation-a pin/parity check failed"
    jobs := jobs.push {
      args := #["ixa", aggrIxa.toString, rustKeyPath.toString]
      okLine := s!"aggregation-v7-a: Lean<->Rust verifying key byte-equal and matches pinned {aggrAPin.key}"
      errLine := s!"LEAN VERIFYING KEY FOR aggregation-v7-a DIFFERS from Rust key of {aggrIxa}"
      unchangedReason := "aggregation-a pin/parity check failed"
    }

  -- 3. Prep `aggregation-v7-c` parity job (skipping redundant derivation when Call 1 already derived it).
  if let some aggrCPin := aggrCPin? then
    match ixvmCArt? with
    | none =>
      if requireParity then
        IO.eprintln "[check-formal-keys] IX_REQUIRE_IXVM_C_PARITY=1 set, but no ixvm-c.ixa found to verify committed aggregation-c pin (set IX_IXVM_COMPILED_ARTIFACT)"
        return ← failUnchanged "aggregation-c pin/parity check failed"
      else
        IO.println "[check-formal-keys] note: no local ixvm-c.ixa found (set IX_IXVM_COMPILED_ARTIFACT to also verify aggregation-c pin and Lean<->Rust key-parity ixa)"
    | some artPath =>
      let fallbackDir := exportDir / "aggr-c-derive"
      unless alreadyDerivedAggrC do
        let child ← IO.Process.spawn {
          cmd := if useFk then fk.toString else "lake"
          args := (if useFk then #[] else #["exe", "formal-keys"]) ++
            #["--also-export", fallbackDir.toString, "--ixvm-c", artPath.toString, "--with-aggr-c"]
          cwd := some repoRoot
          env
          stdout := .piped
          stderr := .inherit
        }
        let derivedOut ← child.stdout.readToEnd
        let exeCode ← child.wait
        unless exeCode == 0 do
          IO.eprintln s!"[check-formal-keys] `formal-keys --ixvm-c {artPath} --with-aggr-c` failed with exit code {exeCode}"
          return ← failUnchanged "aggregation-c pin/parity check failed" exeCode
        let (_, derivedAggrC?) ← match splitOptionalCompiledAggrPin derivedOut with
          | .ok pair => pure pair
          | .error e =>
            IO.eprintln s!"[check-formal-keys] derived aggregation-c line invalid: {e}"
            return ← failUnchanged "aggregation-c pin/parity check failed"
        let some derivedAggrC := derivedAggrC?
          | IO.eprintln "[check-formal-keys] `formal-keys --with-aggr-c` produced no `aggregation-c` line"
            return ← failUnchanged "aggregation-c pin/parity check failed"
        unless derivedAggrC == aggrCPin do
          IO.eprintln s!"COMPILED AGGR PIN MISMATCH: {pinRelPath} pins `{aggrCPin.rawLine}`, \
            derived `{derivedAggrC.rawLine}`"
          return ← failUnchanged "aggregation-c pin/parity check failed"
      let some aggrIxa ← locateCompiledAggrArtifact repoRoot env aggrCPin
        | IO.eprintln s!"[check-formal-keys] missing cached stark-export-fixed-ixvm-{aggrCPin.identity}.ixa after formal-keys --with-aggr-c"
          return ← failUnchanged "aggregation-c pin/parity check failed"
      match ← computeFileBlake3 repoRoot env aggrIxa with
      | .ok actualPkg =>
        unless actualPkg == aggrCPin.identity do
          IO.eprintln s!"[check-formal-keys] {aggrIxa} hashes to {actualPkg}, expected {aggrCPin.identity}"
          return ← failUnchanged "aggregation-c pin/parity check failed"
      | .error e =>
        IO.eprintln s!"[check-formal-keys] failed to hash {aggrIxa}: {e}"
        return ← failUnchanged "aggregation-c pin/parity check failed"
      let preKey := exportDir / "aggregation-v7-c.rust.key.bin"
      let fbKey := fallbackDir / "aggregation-v7-c.rust.key.bin"
      let rustKeyPath ←
        if alreadyDerivedAggrC && (← preKey.pathExists) then
          pure preKey
        else if ← fbKey.pathExists then
          pure fbKey
        else
          match ← exportSelective "aggr-c" #["--aggr-c", aggrIxa.toString] s!"--aggr-c {aggrIxa}" with
          | .ok subDir => pure (subDir / "aggregation-v7-c.rust.key.bin")
          | .error code => return ← failUnchanged "aggregation-c pin/parity check failed" code
      match ← computeFileBlake3 repoRoot env rustKeyPath with
      | .ok rustVkDigest =>
        unless rustVkDigest == aggrCPin.key do
          IO.eprintln s!"[check-formal-keys] exported aggregation-v7-c Rust VK hashes to {rustVkDigest}, expected {aggrCPin.key}"
          return ← failUnchanged "aggregation-c pin/parity check failed"
      | .error e =>
        IO.eprintln s!"[check-formal-keys] failed to hash {rustKeyPath}: {e}"
        return ← failUnchanged "aggregation-c pin/parity check failed"
      jobs := jobs.push {
        args := #["ixa", aggrIxa.toString, rustKeyPath.toString]
        okLine := s!"aggregation-v7-c: Lean<->Rust verifying key byte-equal and matches pinned {aggrCPin.key}"
        errLine := s!"LEAN VERIFYING KEY FOR aggregation-v7-c DIFFERS from Rust key of {aggrIxa}"
        unchangedReason := "aggregation-c pin/parity check failed"
      }

  -- Execute all `key-parity` checks concurrently and report results in deterministic order.
  let results ← runParityJobsParallel repoRoot env jobs
  let mut leanFailCode : UInt32 := 0
  for i in [:min 2 results.size] do
    if let some (_, res) := results[i]? then
      if !res.stdout.isEmpty then IO.print res.stdout
      if !res.stderr.isEmpty then IO.eprint res.stderr
      if res.exitCode != 0 && leanFailCode == 0 then
        leanFailCode := res.exitCode
  if leanFailCode == 0 then
    IO.println "the verifying keys computed in Lean are the pinned ones"
  else
    IO.eprintln s!"LEAN VERIFYING KEYS DIFFER from {pinLabel}: the pins are not the keys \
      Lean computes from the program sources"
    return ← failUnchanged "the keys Lean computes differ from the candidate pins" leanFailCode
  for i in [2:results.size] do
    if let some (job, res) := results[i]? then
      if !res.stdout.isEmpty then IO.print res.stdout
      if !res.stderr.isEmpty then IO.eprint res.stderr
      if res.exitCode == 0 then
        IO.println job.okLine
      else
        IO.eprintln job.errLine
        return ← failUnchanged job.unchangedReason res.exitCode
  return 0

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

/-- Verify optional committed Pure Protocol `v7` `frontend-*` / `frontend-*-pin` pins against
`tools/frontend-*.pin.json`, `tools/frontend.certified-bindings.json`, and `vk-b2m16` triples.
Quarantines legacy unrotated Protocol `v6` `tools/frontend-*.pin.json` files when omitted from
`tools/formal-aiur.keys`, while failing closed on any unpinned Pure `v7` `tools/frontend-*.pin.json`,
missing/non-`v7` `tools/frontend-*.pin.json` for a committed `frontend-*` pin, missing `vk-b2m16`
triple (`<prog>`, `<prog>-vk64`, `<prog>-zk-vk64`), missing `<prog>-pin` provenance digest,
missing/null `vk_blake3`, allowlist/provenance policy failure, or `<prog>-pin` BLAKE3 mismatch. -/
def checkFrontendPinFiles (repoRoot : FilePath) (fp : FrontendPins)
    (vkB2m16s : Array (String × String) := #[]) : IO UInt32 := do
  for program in frontendPrograms do
    let rel := frontendPinRelPath program
    let fullPath := repoRoot / rel
    if (← fullPath.pathExists) && (fp.findKey? program).isNone then
      let pinBytes ← IO.FS.readBinFile fullPath
      let isV7 := match String.fromUTF8? pinBytes with
        | some t => isV7FrontendPinJson t
        | none => false
      if isV7 then
        IO.eprintln s!"UNPINNED V7 FRONTEND PIN FILE: {rel} declares protocol=v7, but {pinRelPath} has no `{program}` pin line"
        return 1
      else
        IO.println s!"[check-formal-keys] quarantined retired Protocol v6 frontend pin file {rel} (excluded from Pure v7 {pinRelPath})"
  if let .error e := checkFrontendPinPairing fp then
    IO.eprintln s!"FRONTEND PIN PAIRING ERROR: {e}"
    return 1
  if fp.keys.isEmpty then
    return 0
  if let .error e := checkFrontendV7VkB2m16 fp vkB2m16s then
    IO.eprintln s!"FRONTEND V7 VK-B2M16 ERROR: {e}"
    return 1
  let allowlistPath := repoRoot / frontendAllowlistRelPath
  unless ← allowlistPath.pathExists do
    IO.eprintln s!"FRONTEND ALLOWLIST MISSING: {frontendAllowlistRelPath} does not exist"
    return 1
  let allowlistBytes ← IO.FS.readBinFile allowlistPath
  let allowlistDigest ← match parseFrontendAllowlistJson frontendAllowlistRelPath.toString allowlistBytes with
    | .ok d => pure d
    | .error e =>
      IO.eprintln s!"INVALID FRONTEND ALLOWLIST {frontendAllowlistRelPath}: {e}"
      return 1
  for pin in fp.keys do
    let rel := frontendPinRelPath pin.program
    let fullPath := repoRoot / rel
    unless ← fullPath.pathExists do
      IO.eprintln s!"FRONTEND PIN MISSING: {rel} does not exist (required by `{pin.program}` in {pinRelPath})"
      return 1
    let pinBytes ← IO.FS.readBinFile fullPath
    let pinText ← match String.fromUTF8? pinBytes with
      | some t => pure t
      | none =>
        IO.eprintln s!"INVALID FRONTEND PIN FILE {rel}: not valid UTF-8"
        return 1
    match validateFrontendPinJson rel.toString pinText allowlistDigest pin with
    | .ok () => pure ()
    | .error e =>
      IO.eprintln s!"INVALID FRONTEND PIN FILE {rel}: {e}"
      return 1
    let expectedDigest ← match fp.findPinDigest? pin.program with
      | some d => pure d
      | none =>
        IO.eprintln s!"FRONTEND PIN DIGEST MISSING: {pinRelPath} pins `{pin.program}` without `{pin.program}-pin`"
        return 1
    let actualDigest := Tiling2Derive.hexOf (Tiling2Derive.blake3 pinBytes)
    unless actualDigest == expectedDigest do
      IO.eprintln s!"FRONTEND PIN DIGEST MISMATCH: {rel} hashes to {actualDigest}, \
        but {pinRelPath} `{pin.program}-pin` pins {expectedDigest}"
      return 1
    IO.println s!"frontend pin {rel} matches {pin.program} and {pin.program}-pin ({expectedDigest})"
  return 0

def run (opts : Options) : IO UInt32 := do
  let mode := opts.mode
  let repoRoot ← findRepoRoot (← IO.currentDir)
  let compiledArtEnv? := match ← IO.getEnv "IX_IXVM_COMPILED_ARTIFACT" with
    | some v => if v.isEmpty then none else some v
    | none => none
  let requireParity := (← IO.getEnv "IX_REQUIRE_IXVM_C_PARITY") == some "1"
  let env ← lakeChildEnv
  let pinPath := repoRoot / pinRelPath
  let compiledPinPath := repoRoot / compiledPinRelPath

  if mode == .checkTiling2 then
    let (_, tiling2Pins) ← match splitOptionalTiling2Pins (← IO.FS.readFile pinPath) with
      | .ok pair => pure pair
      | .error e =>
        IO.eprintln s!"INVALID TILING2 PIN in {pinRelPath}: {e}"
        return 1
    let outerDir := repoRoot / "tools" / "ep1-tiling2"
    let hops ← match checkTiling2ManifestConsistency
        (← IO.FS.readFile (outerDir / "manifest.json")) tiling2Pins with
      | .ok h => pure h
      | .error e =>
        IO.eprintln s!"TILING2 MANIFEST INCONSISTENT: {e}"
        return 1
    if hops == 0 then
      IO.println s!"no lean-tiling2-v1 pins in {pinRelPath}"
      return 0
    match ← Tiling2Derive.checkPins outerDir tiling2Pins with
    | .ok n =>
      IO.println s!"{n} lean-tiling2-v1 pin(s) in {pinRelPath} re-derived from {outerDir}"
      return 0
    | .error e =>
      IO.eprintln s!"TILING2 PINS DO NOT MATCH THE COMMITTED OUTER KEYS: {e}"
      return 1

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
    let fk := formalKeysBin repoRoot
    let useFk ← fk.pathExists
    let child ← IO.Process.spawn {
      cmd := if useFk then fk.toString else "lake"
      args := (if useFk then #[] else #["exe", "formal-keys"]) ++
        #["--tiling2", bundleDir, outDir.toString]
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

  -- Build `formal-keys` and `key-parity` once up front; surface diagnostics on failure.
  let buildCode ← buildFormalKeysAndParity repoRoot env
  unless buildCode == 0 do
    return buildCode

  -- Read existing committed `aggregation-c`, `aggregation-a`, and `ixvm-c` upfront so both
  -- `--update` and `--check` derive and export all Rust keys in a single `formal-keys`
  -- invocation (no duplicate keygen across parity checks).
  let existingAggrCUpfront? : Option CompiledIxvmKeyPin ←
    if mode == .update && (← pinPath.pathExists) then
      let existing ← IO.FS.readFile pinPath
      match splitOptionalCompiledAggrPin existing with
      | .ok (_, ac?) => pure ac?
      | .error e =>
        IO.eprintln s!"INVALID COMPILED AGGR PIN in {pinRelPath}: {e}"
        return 1
    else pure none
  let existingAggrAUpfront? : Option CompiledIxvmKeyPin ←
    if (mode == .update || mode == .check) && (← pinPath.pathExists) then
      let existing ← IO.FS.readFile pinPath
      match splitOptionalIxvmAAggrPin existing with
      | .ok (_, aa?) => pure aa?
      | .error e =>
        IO.eprintln s!"INVALID IXVM-A AGGR PIN in {pinRelPath}: {e}"
        return 1
    else pure none
  let (existingCompiledForCheck?, existingAggrCForCheck?) :
      Option CompiledIxvmKeyPin × Option CompiledIxvmKeyPin ←
    if mode == .check && (← pinPath.pathExists) then
      let existing ← IO.FS.readFile pinPath
      let c? := match splitOptionalCompiledPin existing with
        | .ok (_, some c) => some c
        | _ => none
      let ac? := match splitOptionalCompiledAggrPin existing with
        | .ok (_, some ac) => some ac
        | _ => none
      pure (c?, ac?)
    else pure (none, none)

  -- Derive current pin file contents from the checkout's certified programs.
  -- Pass `--ixvm-c <path>` whenever a local `ixvm-c*.ixa` exists (in `--update` or `--check`)
  -- and `--also-export <exportDir>` so parity checks reuse the exported Rust keys directly.
  let call1IxvmCPath? : Option FilePath ←
    if mode == .update then
      match ← locateCompiledIxvmForUpdate repoRoot compiledArtEnv? with
      | .ok p? => pure p?
      | .error e =>
        IO.eprintln s!"[check-formal-keys] {e}"
        return 1
    else if let some cPin := existingCompiledForCheck? then
      match ← locateCompiledIxvmArtifact repoRoot cPin compiledArtEnv? with
      | .ok (some artPath) =>
        match ← computeFileBlake3 repoRoot env artPath with
        | .ok actualPkg =>
          unless actualPkg == cPin.identity do
            IO.eprintln s!"[check-formal-keys] {artPath} hashes to {actualPkg}, expected {cPin.identity}"
            return 1
          pure (some artPath)
        | .error e =>
          IO.eprintln s!"[check-formal-keys] failed to hash {artPath}: {e}"
          return 1
      | .ok none => pure none
      | .error e =>
        IO.eprintln s!"[check-formal-keys] {e}"
        return 1
    else pure none

  IO.FS.withTempDir fun exportDir => do
    let fk := formalKeysBin repoRoot
    let useFk ← fk.pathExists
    let mut formalKeysArgs : Array String :=
      (if useFk then #[] else #["exe", "formal-keys"]) ++ #["--also-export", exportDir.toString]
    if let some path := call1IxvmCPath? then
      formalKeysArgs := formalKeysArgs ++ #["--ixvm-c", path.toString]
    let wantAggrC := shouldDeriveCompiledAggr opts.withAggrC existingAggrCUpfront?
    let call1WithAggrC :=
      (mode == .update && wantAggrC && (call1IxvmCPath?.isSome || opts.withAggrC)) ||
      (mode == .check && call1IxvmCPath?.isSome && (existingAggrCForCheck?.isSome || opts.withAggrC))
    if call1WithAggrC then
      formalKeysArgs := formalKeysArgs.push "--with-aggr-c"
    let wantAggrA := shouldDeriveIxvmAAggr opts.withAggrA existingAggrAUpfront?
    if wantAggrA then
      formalKeysArgs := formalKeysArgs.push "--with-aggr-a"
    let child ← IO.Process.spawn {
      cmd := if useFk then fk.toString else "lake"
      args := formalKeysArgs
      cwd := some repoRoot
      env
      stdout := .piped
      stderr := .inherit
    }
    let actual ← child.stdout.readToEnd
    let exeCode ← child.wait
    unless exeCode == 0 do
      IO.eprintln s!"[check-formal-keys] `formal-keys` failed with exit code {exeCode}"
      return exeCode

    let (actualNoVkB2m, actualVkB2m) ← match splitOptionalVkB2m16Lines actual with
      | .ok pair => pure pair
      | .error e =>
        IO.eprintln s!"[check-formal-keys] derived pin file has invalid vk-b2m16 line: {e}"
        return 1
    let (actualNoPinDigest, actualPinDigest?) ← match splitOptionalCompiledPinDigest actualNoVkB2m with
      | .ok pair => pure pair
      | .error e =>
        IO.eprintln s!"[check-formal-keys] derived pin file has invalid ixvm-c-pin line: {e}"
        return 1
    let (actualNoAggrC, actualAggrC?) ← match splitOptionalCompiledAggrPin actualNoPinDigest with
      | .ok pair => pure pair
      | .error e =>
        IO.eprintln s!"[check-formal-keys] derived pin file has invalid aggregation-c line: {e}"
        return 1
    let (actualNoAggrA, actualAggrA?) ← match splitOptionalIxvmAAggrPin actualNoAggrC with
      | .ok pair => pure pair
      | .error e =>
        IO.eprintln s!"[check-formal-keys] derived pin file has invalid aggregation-a line: {e}"
        return 1
    let (actualNoFrontend, actualFrontendPins) ← match splitOptionalFrontendPins actualNoAggrA with
      | .ok pair => pure pair
      | .error e =>
        IO.eprintln s!"[check-formal-keys] derived pin file has invalid frontend pin line: {e}"
        return 1
    let (actualNoCompiled, actualCompiled?) ← match splitOptionalCompiledPin actualNoFrontend with
      | .ok pair => pure pair
      | .error e =>
        IO.eprintln s!"[check-formal-keys] derived pin file has invalid ixvm-c line: {e}"
        return 1
    let (actualNoT2, _) ← match splitOptionalTiling2Pins actualNoCompiled with
      | .ok pair => pure pair
      | .error e =>
        IO.eprintln s!"[check-formal-keys] derived pin file has invalid lean-tiling2-v1 line: {e}"
        return 1
    let (actualNoBindC, _) ← match splitCompiledBindingLine actualNoT2 with
      | .ok pair => pure pair
      | .error e =>
        IO.eprintln s!"[check-formal-keys] derived pin file has invalid binding-c line: {e}"
        return 1
    let (actualBody, _) ← match splitBindingLine actualNoBindC with
      | .ok pair => pure pair
      | .error e =>
        IO.eprintln s!"[check-formal-keys] derived pin file has invalid binding line: {e}"
        return 1

    let existingTiling2 ←
      if ← pinPath.pathExists then
        let existing ← IO.FS.readFile pinPath
        match splitOptionalTiling2Pins existing with
        | .ok (_, t2) => pure t2
        | .error e =>
          IO.eprintln s!"INVALID TILING2 PIN in {pinRelPath}: {e}"
          return 1
      else pure #[]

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
      let existingAggrC? ←
        if ← pinPath.pathExists then
          let existing ← IO.FS.readFile pinPath
          match splitOptionalCompiledAggrPin existing with
          | .ok (_, ac?) => pure ac?
          | .error e =>
            IO.eprintln s!"INVALID COMPILED AGGR PIN in {pinRelPath}: {e}"
            return 1
        else pure none
      let existingAggrA? ←
        if ← pinPath.pathExists then
          let existing ← IO.FS.readFile pinPath
          match splitOptionalIxvmAAggrPin existing with
          | .ok (_, aa?) => pure aa?
          | .error e =>
            IO.eprintln s!"INVALID IXVM-A AGGR PIN in {pinRelPath}: {e}"
            return 1
        else pure none
      let existingIxvmALine? ←
        if ← pinPath.pathExists then
          pure (extractIxvmAPinLine (← IO.FS.readFile pinPath))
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
      let existingFrontendPins : FrontendPins ←
        if ← pinPath.pathExists then
          let existing ← IO.FS.readFile pinPath
          match splitOptionalFrontendPins existing with
          | .ok (_, fp) => pure fp
          | .error e =>
            IO.eprintln s!"INVALID FRONTEND PIN in {pinRelPath}: {e}"
            return 1
        else pure {}
      let mut freshFePinDigests : Array (String × String) := #[]
      for program in frontendPrograms do
        let fePinPath := repoRoot / frontendPinRelPath program
        if ← fePinPath.pathExists then
          let bytes ← IO.FS.readBinFile fePinPath
          freshFePinDigests := freshFePinDigests.push (program, Tiling2Derive.hexOf (Tiling2Derive.blake3 bytes))
      let updatedFrontendPins := resolveUpdatedFrontendPins actualFrontendPins existingFrontendPins freshFePinDigests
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
      let aggrCPin? ← match resolveUpdatedCompiledAggrPin actualAggrC? existingAggrC?
          compiledPin existingCompiled? with
        | .ok p? => pure p?
        | .error e =>
          IO.eprintln e
          return 1
      let aggrAPin? ← match resolveUpdatedIxvmAAggrPin actualAggrA? existingAggrA?
          (extractIxvmAPinLine actualBody) existingIxvmALine? with
        | .ok p? => pure p?
        | .error e =>
          IO.eprintln e
          return 1
      let freshPinDigest? ←
        if ← compiledPinPath.pathExists then
          match ← computeFileBlake3 repoRoot env compiledPinPath with
          | .ok d => pure (some d)
          | .error e =>
            IO.eprintln s!"[check-formal-keys] failed to hash {compiledPinRelPath}: {e}"
            return 1
        else pure none
      let pinDigest? := actualPinDigest?.orElse (fun _ => freshPinDigest?.orElse (fun _ => existingPinDigest?))
      let pinCheckCode ← checkCompiledIxvmPinFile repoRoot env compiledPin pinDigest?
      unless pinCheckCode == 0 do
        return pinCheckCode
      let existingVkB2m ←
        if ← pinPath.pathExists then
          let existing ← IO.FS.readFile pinPath
          match splitOptionalVkB2m16Lines existing with
          | .ok (_, b2m) => pure b2m
          | .error e =>
            IO.eprintln s!"INVALID VK-B2M16 PIN in {pinRelPath}: {e}"
            return 1
        else pure #[]
      let mergedVkB2m := mergeVkB2m16Lines actualVkB2m existingVkB2m
      let fePinCheckCode ← checkFrontendPinFiles repoRoot updatedFrontendPins mergedVkB2m
      unless fePinCheckCode == 0 do
        return fePinCheckCode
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
      let preservedCompiledBinding? ← match opts.compiledBindingDigest? with
        | some d => pure (some d)
        | none =>
          if ← pinPath.pathExists then
            let existing ← IO.FS.readFile pinPath
            match splitCompiledBindingLine existing with
            | .ok (_, bc?) => pure bc?
            | .error e =>
              IO.eprintln s!"[check-formal-keys] invalid binding-c line in {pinRelPath}: {e}"
              return 1
          else pure none
      let candidateText :=
        withOptionalVkB2m16Lines
          (withCompiledBindingLine
            (withBindingLine
              (withOptionalTiling2Pins
                (withOptionalFrontendPins
                  (withOptionalCompiledAggrPin
                    (withOptionalIxvmAAggrPin
                      (withOptionalCompiledPinDigest (withCompiledPin actualBody compiledPin.rawLine) pinDigest?)
                      aggrAPin?)
                    aggrCPin?)
                  updatedFrontendPins)
                existingTiling2)
              preservedBinding?)
            preservedCompiledBinding?)
          mergedVkB2m
      -- Compare before writing: all Lean<->Rust key-parity checks run in parallel against
      -- the candidate pins before the committed file changes; any mismatch leaves it as it was.
      let parityCode ← runAllParityChecksParallel repoRoot env exportDir candidateText pinRelPath
        compiledPin aggrAPin? aggrCPin? compiledArtEnv? requireParity
        call1IxvmCPath? wantAggrA (call1WithAggrC && actualAggrC?.isSome && actualAggrC? == aggrCPin?)
        (unchangedPrefix? := some s!"{pinRelPath} left unchanged: ")
      unless parityCode == 0 do
        return parityCode
      IO.FS.writeFile pinPath candidateText
      IO.println s!"updated {pinRelPath}"
      IO.println "commit it on its own, after review, with the reason the circuits changed"
      return 0

    unless ← pinPath.pathExists do
      IO.eprintln s!"VERIFYING KEYS MISSING: committed pin file {pinRelPath} does not exist"
      return 1

    let committed ← IO.FS.readFile pinPath
    match rejectRetiredV6KeyLines committed with
    | .ok () => pure ()
    | .error e =>
      IO.eprintln s!"RETIRED PROTOCOL V6 PIN in {pinRelPath}: {e}"
      return 1
    let (committedNoVkB2m, committedVkB2m) ← match splitOptionalVkB2m16Lines committed with
      | .ok pair => pure pair
      | .error e =>
        IO.eprintln s!"INVALID VK-B2M16 PIN in {pinRelPath}: {e}"
        return 1
    let (committedNoPinDigest, committedPinDigest?) ← match splitOptionalCompiledPinDigest committedNoVkB2m with
      | .ok pair => pure pair
      | .error e =>
        IO.eprintln s!"INVALID COMPILED IXVM PIN DIGEST in {pinRelPath}: {e}"
        return 1
    let (committedNoAggrC, committedAggrC?) ← match splitOptionalCompiledAggrPin committedNoPinDigest with
      | .ok pair => pure pair
      | .error e =>
        IO.eprintln s!"INVALID COMPILED AGGR PIN in {pinRelPath}: {e}"
        return 1
    let (committedNoAggrA, committedAggrA?) ← match splitOptionalIxvmAAggrPin committedNoAggrC with
      | .ok pair => pure pair
      | .error e =>
        IO.eprintln s!"INVALID IXVM-A AGGR PIN in {pinRelPath}: {e}"
        return 1
    let (committedNoFrontend, committedFrontendPins) ← match splitOptionalFrontendPins committedNoAggrA with
      | .ok pair => pure pair
      | .error e =>
        IO.eprintln s!"INVALID FRONTEND PIN in {pinRelPath}: {e}"
        return 1
    let (committedNoCompiled, compiledPin) ← match splitRequiredCompiledPin committedNoFrontend with
      | .ok pair => pure pair
      | .error e =>
        IO.eprintln s!"INVALID OR MISSING REQUIRED COMPILED IXVM PIN in {pinRelPath}: {e}"
        return 1
    let (committedNoT2, tiling2Pins) ← match splitOptionalTiling2Pins committedNoCompiled with
      | .ok pair => pure pair
      | .error e =>
        IO.eprintln s!"INVALID TILING2 PIN in {pinRelPath}: {e}"
        return 1
    let (committedNoBindC, committedCompiledBinding?) ← match splitCompiledBindingLine committedNoT2 with
      | .ok pair => pure pair
      | .error e =>
        IO.eprintln s!"INVALID COMPILED BINDING PIN in {pinRelPath}: {e}"
        return 1
    let (committedBody, committedBinding?) ← match splitBindingLine committedNoBindC with
      | .ok pair => pure pair
      | .error e =>
        IO.eprintln s!"INVALID BINDING PIN in {pinRelPath}: {e}"
        return 1
    if let some expectedBinding := opts.bindingDigest? then
      unless committedBinding? == some expectedBinding do
        IO.eprintln s!"BINDING PIN MISMATCH: {pinRelPath} pins {committedBinding?}, expected {expectedBinding}"
        return 1
    if let some expectedCompiledBinding := opts.compiledBindingDigest? then
      unless committedCompiledBinding? == some expectedCompiledBinding do
        IO.eprintln s!"COMPILED BINDING PIN MISMATCH: {pinRelPath} pins {committedCompiledBinding?}, expected {expectedCompiledBinding}"
        return 1
    if let some derivedCompiled := actualCompiled? then
      unless compiledPin == derivedCompiled do
        IO.eprintln s!"COMPILED IXVM PIN MISMATCH: {pinRelPath} pins `{compiledPin.rawLine}`, \
          derived `{derivedCompiled.rawLine}`"
        return 1
    if let some derivedAggrC := actualAggrC? then
      unless committedAggrC? == some derivedAggrC do
        IO.eprintln s!"COMPILED AGGR PIN MISMATCH: {pinRelPath} pins `{committedAggrC?.map (·.rawLine)}`, \
          derived `{derivedAggrC.rawLine}`"
        return 1
    if let some committedAggrA := committedAggrA? then
      let some derivedAggrA := actualAggrA?
        | IO.eprintln "[check-formal-keys] `formal-keys --with-aggr-a` produced no `aggregation-a` line"
          return 1
      unless committedAggrA == derivedAggrA do
        IO.eprintln s!"IXVM-A AGGR PIN MISMATCH: {pinRelPath} pins `{committedAggrA.rawLine}`, \
          derived `{derivedAggrA.rawLine}`"
        return 1
    else if let some derivedAggrA := actualAggrA? then
      IO.eprintln s!"IXVM-A AGGR PIN MISMATCH: {pinRelPath} pins no `aggregation-a`, \
        derived `{derivedAggrA.rawLine}`"
      return 1
    if let some derivedPinDigest := actualPinDigest? then
      unless committedPinDigest? == some derivedPinDigest do
        IO.eprintln s!"COMPILED IXVM PIN DIGEST MISMATCH: {pinRelPath} pins {committedPinDigest?}, \
          derived {derivedPinDigest}"
        return 1
    for derivedFe in actualFrontendPins.keys do
      let gotFe := committedFrontendPins.findKey? derivedFe.program
      unless gotFe == some derivedFe do
        let gotLine := gotFe.map (·.rawLine)
        IO.eprintln s!"FRONTEND PIN MISMATCH: {pinRelPath} pins `{gotLine}`, derived `{derivedFe.rawLine}`"
        return 1
    for (program, derivedDig) in actualFrontendPins.pinDigests do
      let gotDig := committedFrontendPins.findPinDigest? program
      unless gotDig == some derivedDig do
        IO.eprintln s!"FRONTEND PIN DIGEST MISMATCH: {pinRelPath} pins {gotDig}, \
          derived {derivedDig} for {program}-pin"
        return 1
    for (program, derivedB2m) in actualVkB2m do
      let gotB2m := (committedVkB2m.find? (·.1 == program)).map (·.2)
      unless gotB2m == some derivedB2m do
        IO.eprintln s!"VK-B2M16 PIN MISMATCH for `{program}`: {pinRelPath} pins {gotB2m}, derived {derivedB2m}"
        return 1
    unless committedBody == actualBody do
      IO.eprintln s!"VERIFYING KEYS CHANGED: the certified programs differ from {pinRelPath}"
      let diffText := formatLineDiff committedBody actualBody
      unless diffText.isEmpty do
        IO.eprintln diffText
      IO.eprintln ""
      IO.eprintln "Review the change. If it is intended, update the pins in a separate commit (see Scripts/CheckFormalKeys.lean)."
      return 1
    if !tiling2Pins.isEmpty then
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
          cmd := if useFk then fk.toString else "lake"
          args := (if useFk then #[] else #["exe", "formal-keys"]) ++
            #["--check-tiling2", outerDir.toString]
          cwd := some repoRoot
          env
        }
        unless checkOut.exitCode == 0 do
          if !checkOut.stdout.isEmpty then IO.eprint checkOut.stdout
          if !checkOut.stderr.isEmpty then IO.eprint checkOut.stderr
          IO.eprintln s!"TILING2 BUNDLED ASSETS FAILED BLAKE3 CHECK under {outerDir}"
          return checkOut.exitCode
        match ← Tiling2Derive.checkPins outerDir tiling2Pins with
        | .ok n =>
          IO.println s!"{n} lean-tiling2-v1 pin(s) in {pinRelPath} re-derived from {outerDir}"
        | .error e =>
          IO.eprintln s!"TILING2 PINS DO NOT MATCH THE COMMITTED OUTER KEYS: {e}"
          return 1

    let feSuffix :=
      if committedFrontendPins.keys.isEmpty then ""
      else s!" and {committedFrontendPins.keys.size} frontend pin(s)"
    if tiling2Pins.isEmpty then
      IO.println s!"verifying keys match {pinRelPath} (including required ixvm-c pin{feSuffix})"
    else
      IO.println s!"verifying keys match {pinRelPath} (including required ixvm-c pin, {tiling2Pins.size} lean-tiling2-v1 pin(s){feSuffix})"
    let pinFileCode ← checkCompiledIxvmPinFile repoRoot env compiledPin committedPinDigest?
    unless pinFileCode == 0 do
      return pinFileCode
    let fePinFileCode ← checkFrontendPinFiles repoRoot committedFrontendPins committedVkB2m
    unless fePinFileCode == 0 do
      return fePinFileCode
    runAllParityChecksParallel repoRoot env exportDir committed pinRelPath
      compiledPin committedAggrA? committedAggrC? compiledArtEnv? requireParity
      call1IxvmCPath? wantAggrA (call1WithAggrC && actualAggrC?.isSome && committedAggrC? == actualAggrC?)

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
