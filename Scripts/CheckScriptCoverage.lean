/-! # CI Script & Closure-Manifest Coverage Gate (`Scripts/CheckScriptCoverage.lean`)

Ensures every `Scripts/{Check,Verify}*.{lean,sh}` (up to depth 2 under `Scripts/`) and
every pinned `*ClosureManifest.lean` file in the repository either:
1. appears inside a `run:` execution block in `.github/workflows/ci.yml` (directly by path
   or via its `lakefile.lean` executable wrapper — NOT merely in a `paths:` filter!), OR
2. is explicitly listed in the `#guard`-capped `manualOnlyScripts` table below with a reason.

`IxCK/Kernel/Audit/ClosureManifest.lean` is excluded as the reusable SHA-256 engine library
(not a pinned closure manifest); all 10 pinned `*ClosureManifest.lean` manifests must execute
in `ci.yml` `run:` blocks.

Zero external imports: runs directly under bare `lean --run`.

Usage:
  `lean --run Scripts/CheckScriptCoverage.lean [--self-test]`
-/

namespace CheckScriptCoverage

open System (FilePath)

private def hasSub (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

/-- Scripts executed via compiled `lake exe` wrappers in `ci.yml` `run:` blocks. -/
def exeWrappers : Array (String × String) := #[
  ("Scripts/CheckIxvmChildKeys.lean", "check-ixvm-child-keys"),
  ("Scripts/CheckPinnedProfile.lean", "check-pinned-profile"),
  ("Scripts/CheckEp1PinnedKeys.lean", "ep1-pinned-keys"),
  ("Scripts/VerifyMultiStark.lean", "verify-multistark")
]

/-- Explicit `#guard`-capped list of manual/offline/artifact-bound `Check*`/`Verify*` scripts
not yet invoked directly in a `ci.yml` `run:` block. Size may only decrease! -/
def manualOnlyScripts : Array (String × String) := #[
  ("Scripts/CheckEp1ClaimPins.lean", "requires exported 1-hop claim-binding EP1 artifacts"),
  ("Scripts/CheckEp1Tiling2PinnedKeys.lean", "requires exported 4-hop tiling2 outer bundle"),
  ("Scripts/CheckHop1SegLink.lean", "requires built segmented hop-1 .ixa artifact"),
  ("Scripts/CheckHop1SegPins.lean", "requires exported segmented hop-1 verifying key"),
  ("Scripts/CheckHop1Shards.lean", "requires segmented hop-1 proof/shard fixture"),
  ("Scripts/CheckIxvmFir.lean", "generated from CheckIxvmFir.lean.in and invoked by CheckIxvmFirDriver.lean"),
  ("Scripts/CheckNarrowMatches.lean", "requires prebuilt narrow hop .ixa packages"),
  ("Scripts/CheckRoleSpecDependencies.lean", "manual role-spec audit helper"),
  ("Scripts/CheckTiling2FixedRoot.lean", "requires built tiling2 hop key bytes"),
  ("Scripts/CheckTiling2Keys.lean", "requires exported tiling2 hop verifying keys"),
  ("Scripts/CheckTiling2Links.lean", "requires exported tiling2 predecessor/current VK pair"),
  ("Scripts/CheckWideHopPins.lean", "requires exported wide hop-1 verifying key"),
  ("Scripts/VerifyEp1Elf.lean", "requires compiled Mode 0x03 EP1 ELF binary")
]

def maxManualOnlyScripts : Nat := 13

#guard manualOnlyScripts.size ≤ maxManualOnlyScripts

/-- Reusable manifest engine library (not a pinned closure manifest). -/
def nonManifestLibraries : Array String := #[
  "IxCK/Kernel/Audit/ClosureManifest.lean"
]

/-- Extract ONLY lines that belong to YAML `run:` steps (inline or block scalar `|`/`>`),
ignoring `paths:` / `filters:` blocks so a filter-only entry can never pass coverage. -/
def extractRunBlockText (yml : String) : String := Id.run do
  let mut kept : Array String := #[]
  let mut inBlock := false
  let mut blockIndent : Nat := 0
  for raw in yml.splitOn "\n" do
    let trimmed := raw.trimAsciiStart.toString
    if trimmed.isEmpty then
      continue
    let indent := raw.length - trimmed.length
    if inBlock then
      if indent > blockIndent then
        kept := kept.push raw
        continue
      else
        inBlock := false
    if trimmed.startsWith "run:" then
      let rhs := (trimmed.drop 4).trimAscii.toString
      if rhs == "|" || rhs == "|-" || rhs == "|+" || rhs == ">" || rhs == ">-" || rhs == ">+" then
        inBlock := true
        blockIndent := indent
      else if !rhs.isEmpty then
        kept := kept.push rhs
    else if trimmed.startsWith "- run:" then
      let rhs := (trimmed.drop 6).trimAscii.toString
      if rhs == "|" || rhs == "|-" || rhs == "|+" || rhs == ">" || rhs == ">-" || rhs == ">+" then
        inBlock := true
        blockIndent := indent + 2
      else if !rhs.isEmpty then
        kept := kept.push rhs
  return "\n".intercalate kept.toList

private def isCheckOrVerifyScript (name : String) : Bool :=
  (name.startsWith "Check" || name.startsWith "Verify") &&
    (name.endsWith ".lean" || name.endsWith ".sh")

partial def collectScripts (dir : FilePath) (depth : Nat) : IO (Array String) := do
  if !(← dir.pathExists) then return #[]
  let mut out : Array String := #[]
  for entry in (← dir.readDir).qsort (fun a b => a.fileName < b.fileName) do
    let name := entry.fileName
    if name.startsWith "." then continue
    let p := entry.path
    if ← p.isDir then
      if depth < 1 then
        out := out ++ (← collectScripts p (depth + 1))
    else if isCheckOrVerifyScript name then
      out := out.push p.toString
  return out

partial def collectManifests (dir : FilePath) : IO (Array String) := do
  if !(← dir.pathExists) then return #[]
  let mut out : Array String := #[]
  for entry in (← dir.readDir).qsort (fun a b => a.fileName < b.fileName) do
    let name := entry.fileName
    if name.startsWith "." || name == "target" || name == ".lake" then continue
    let p := entry.path
    if ← p.isDir then
      out := out ++ (← collectManifests p)
    else if name.endsWith "ClosureManifest.lean" then
      let rel := p.toString
      let clean := if rel.startsWith "./" then (rel.drop 2).toString else rel
      out := out.push clean
  return out

def checkCoverage (runText : String) (scripts manifests : Array String)
    (wrappers : Array (String × String) := exeWrappers)
    (manual : Array (String × String) := manualOnlyScripts) : List String := Id.run do
  let mut errs : List String := []
  if manual.size > maxManualOnlyScripts then
    errs := errs ++ [s!"manualOnlyScripts grew from {maxManualOnlyScripts} to {manual.size}"]
  for s in scripts do
    let inRun := hasSub runText s
    let viaExe := match wrappers.find? (·.1 == s) with
      | some (_, exe) => hasSub runText exe
      | none => false
    let isManual := manual.any (·.1 == s)
    if !(inRun || viaExe || isManual) then
      errs := errs ++ [s!"uncovered script (not in any ci.yml `run:` block or manualOnlyScripts): {s}"]
    if (inRun || viaExe) && isManual then
      errs := errs ++ [s!"stale manualOnlyScripts entry (now covered in ci.yml `run:`): {s}"]
  for m in manifests do
    if nonManifestLibraries.contains m then continue
    unless hasSub runText m do
      errs := errs ++ [s!"uncovered closure manifest (not referenced in any ci.yml `run:` block): {m}"]
  return errs

def selfTest : IO Unit := do
  let yml :=
    "jobs:\n" ++
    "  changes:\n" ++
    "    steps:\n" ++
    "      - with:\n" ++
    "          filters: |\n" ++
    "            - 'Scripts/CheckFilterOnly.lean'\n" ++
    "      - name: Run real check\n" ++
    "        run: lean --run Scripts/CheckReal.lean\n" ++
    "      - name: Block run\n" ++
    "        run: |\n" ++
    "          lake env lean Scripts/CheckBlock.lean\n" ++
    "          pinned=$(cat Ix/Cert/ClosureManifest.lean)\n"
  let runText := extractRunBlockText yml
  -- Negative: filter-only script MUST be rejected
  if (checkCoverage runText #["Scripts/CheckFilterOnly.lean"] #[] #[] #[]).isEmpty then
    throw <| IO.userError "self-test missed script appearing only in paths filter"
  -- Positive: inline run, block run, and manifest all accepted
  unless (checkCoverage runText #["Scripts/CheckReal.lean", "Scripts/CheckBlock.lean"]
      #["Ix/Cert/ClosureManifest.lean"] #[] #[]).isEmpty do
    throw <| IO.userError "self-test rejected scripts/manifest inside run: blocks"
  -- Negative: missing manifest caught
  if (checkCoverage runText #[] #["Ix/Cert/MissingClosureManifest.lean"] #[] #[]).isEmpty then
    throw <| IO.userError "self-test missed uncovered ClosureManifest.lean"
  -- Negative: stale manualOnlyScripts entry caught
  if (checkCoverage runText #["Scripts/CheckReal.lean"] #[] #[]
      #[("Scripts/CheckReal.lean", "manual")]).isEmpty then
    throw <| IO.userError "self-test missed stale manualOnlyScripts entry"

end CheckScriptCoverage

def main (args : List String) : IO UInt32 := do
  CheckScriptCoverage.selfTest
  if args == ["--self-test"] then
    IO.println "[script-coverage] self-test passed."
    return 0
  let yml ← IO.FS.readFile ".github/workflows/ci.yml"
  let runText := CheckScriptCoverage.extractRunBlockText yml
  let scripts ← CheckScriptCoverage.collectScripts "Scripts" 0
  let manifests ← CheckScriptCoverage.collectManifests "."
  let pinnedCount := manifests.foldl (init := 0) fun acc m =>
    if CheckScriptCoverage.nonManifestLibraries.contains m then acc else acc + 1
  let errs := CheckScriptCoverage.checkCoverage runText scripts manifests
  unless errs.isEmpty do
    for e in errs do IO.eprintln s!"[script-coverage] VIOLATION: {e}"
    IO.eprintln s!"[script-coverage] FAILED: {errs.length} coverage issue(s)."
    return 1
  IO.println s!"[script-coverage] OK: {scripts.size} Check*/Verify* scripts ({CheckScriptCoverage.manualOnlyScripts.size}/{CheckScriptCoverage.maxManualOnlyScripts} manual-only) and {pinnedCount} pinned *ClosureManifest.lean manifests covered in ci.yml `run:` blocks."
  return 0
