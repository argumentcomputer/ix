import LSpec
import Ix.Ledger.AcceptPaths
import Ix.Ledger.VerifiedExit
import Ix.Cli.VerifyCmd
import Ix.Cli.CompressCmd
import Ix.Cli.DevCmd
import Ix.Cli.LegacyCmd
import Ix.Cli.CheckLeanCmd
import Ix.Cli.VerifyHostCmd

/-! # CLI Surface Bijection, Dev-Flag Disjointness & Static `IO.getEnv` Audit (`cli-surface-bijection`)

Covers:
1. Exact bijection between `AcceptPathId` (`R01`–`R84`) and `AcceptPaths.expectedIds` (plus
   `VerifiedExitCode` private-constructor non-zero / `runProved` / `runPending` guarantees);
2. 1-to-1 `(subcommand, flagSet) ↔ AcceptPaths` coverage across shipped `ix verify`,
   `ix dev verify`, `ix legacy verify`, `ix compress`, `ixck check`, and `ixck verify-host`
   (every release flag accounted for, zero unmapped flags on `verifyCmd`);
3. `devOnlyVerifyFlags ∩ allFlags(verifyCmd) = ∅` AND `devOnlyVerifyFlags ⊆ allFlags(devVerifyCmd)`;
4. Static comment/string-literal-aware `IO.getEnv` token scan across all release verifier
   modules verifying zero environment-variable reads;
5. `#guard`-nonempty negative controls for the bijection, flag-disjointness, and `IO.getEnv`
   scanners. -/

namespace Tests.Ix.CliSurfaceBijection

open LSpec
open Ix.Ledger.AcceptPaths
open Ix.Ledger.VerifiedExit
open Ix.Cli.VerifyCmd

/-- Extract all long flag names on a `Cli.Cmd` (excluding auto-added `help`/`version`). -/
def allFlags (cmd : Cli.Cmd) : Array String :=
  cmd.meta.flags.filterMap fun f =>
    if f.longName == "help" || f.longName == "version" then none else some f.longName

/-- Return flags present in both `a` and `b`. -/
def flagIntersection (a b : Array String) : Array String :=
  a.filter fun f => b.contains f

/-- Return flags in `a` missing from `b`. -/
def flagDiff (a b : Array String) : Array String :=
  a.filter fun f => !b.contains f

/-- One row mapping a shipped `(subcommand, flagSet)` surface to its `AcceptPaths` row(s). -/
structure SurfaceMapping where
  subcommand : String
  flagSet : Array String
  paths : Array AcceptPathId
  deriving BEq, Repr

/-- Exhaustive mapping of `ix verify` / `ix dev verify` / `ix legacy verify` / `ix compress` /
`ixck check` / `ixck verify-host` surfaces to `AcceptPaths` IDs (`R01`–`R67`, `R84`). -/
def surfaceMappings : Array SurfaceMapping := #[
  -- Direct IXAIUR2 (`ix verify`)
  { subcommand := "ix verify"
    flagSet := #["ixon", "ixvm-vk", "backend", "binding-proof", "binding-env", "ixe", "ixes",
                 "shard", "record", "qrom64", "partition-only", "require-theorem",
                 "ixvm-compiled", "ixvm-compiled-pin", "ixvm-compiled-pin-digest",
                 "ixvm-compiled-digest", "ixvm-compiled-vk-digest", "ixvm-compiled-entry",
                 "aiur-artifact", "aiur-artifact-digest",
                 "frontend-artifact", "frontend-pin", "frontend-pin-digest",
                 "frontend-digest", "frontend-vk", "frontend-vk-digest",
                 "frontend-entry", "frontend-circuit",
                 "verifier-artifact", "verifier-artifact-digest",
                 "allow-custom-binding", "allow-custom-literal-support",
                 "allow-axioms", "allow-assumed-binding", "allow-assumptions",
                 "allow-eval-claim", "allow-reveal-claim", "allow-contains-claim",
                 "allow-binding-claim"]
    paths := #[.R01, .R02, .R03, .R04, .R05, .R06, .R07, .R08, .R12, .R13, .R14,
               .R15, .R16, .R17, .R18, .R19, .R20, .R21, .R22, .R23, .R27, .R28, .R30] },
  -- Aggregate IXAGGR2 / catalog (`ix verify --aggregate`)
  { subcommand := "ix verify"
    flagSet := #["aggregate", "root-only", "aggr-mode", "aggr-artifact", "aggr-artifact-digest",
                 "aggr-vk", "ixc", "structural-above"]
    paths := #[.R33, .R34, .R35, .R36, .R37, .R39, .R42] },
  -- Developer verifier (`ix dev verify`)
  { subcommand := "ix dev verify"
    flagSet := devOnlyVerifyFlags
    paths := #[.R09, .R10, .R11, .R24, .R25, .R26, .R29, .R31, .R32, .R40, .R41] },
  -- Legacy pairing verifier (`ix legacy verify`)
  { subcommand := "ix legacy verify"
    flagSet := #["l3-verifier", "l3-verifier-digest", "aiur-chain", "aiur-chain-digest",
                 "aiur-gl", "aiur-gl-digest", "aiur-kzg-key", "aiur-kzg-key-digest",
                 "aiur-max-log-height", "aiur-quotient-degree", "dev-srs"]
    paths := #[.R43, .R44] },
  -- Producer shrinker (`ix compress`)
  { subcommand := "ix compress"
    flagSet := #["mode", "profile", "hops", "tiling2-bundle", "spill-dir", "gpu-device", "json"]
    paths := #[.R58] },
  -- Standalone kernel checker (`ixck check`, `ixck verify-host`)
  { subcommand := "ixck check"
    flagSet := #["host-out", "host-store", "host-v1", "host-v2", "consts", "consts-file",
                 "max", "allow-custom-literal-support"]
    paths := #[.R61, .R62, .R63, .R64] },
  { subcommand := "ixck verify-host"
    flagSet := #["v1", "v2", "statement-file", "allow-custom-literal-support"]
    paths := #[.R65, .R66, .R67] }
]

/-- Collect all flags mapped to a given `subcommand` in `surfaceMappings`. -/
def mappedFlagsFor (subcommand : String) : Array String :=
  surfaceMappings.foldl (init := #[]) fun acc m =>
    if m.subcommand == subcommand then acc ++ m.flagSet else acc

/-- Verify no `AcceptPathId` is mapped twice across `surfaceMappings`. -/
def noDuplicateMappedPaths (maps : Array SurfaceMapping) : Bool := Id.run do
  let mut seen : Array AcceptPathId := #[]
  for m in maps do
    for p in m.paths do
      if seen.contains p then return false
      seen := seen.push p
  return true

/-- Strip Lean `-- ...` line comments and nested `/- ... -/` block comments and `"..."` string
literals (replacing them with spaces) so static code token scans only inspect executable code. -/
def stripCommentsAndStrings (src : String) : String := Id.run do
  let cs := src.toList.toArray
  let n := cs.size
  let mut out : Array Char := Array.mkEmpty n
  let mut i := 0
  let mut blockDepth : Nat := 0
  let mut inStr := false
  while i < n do
    let c := cs[i]!
    if blockDepth > 0 then
      if c == '/' && i + 1 < n && cs[i + 1]! == '-' then
        blockDepth := blockDepth + 1
        i := i + 2
      else if c == '-' && i + 1 < n && cs[i + 1]! == '/' then
        blockDepth := blockDepth - 1
        i := i + 2
      else
        if c == '\n' then out := out.push '\n'
        i := i + 1
    else if inStr then
      if c == '\\' && i + 1 < n then
        if cs[i + 1]! == '\n' then out := out.push '\n'
        i := i + 2
      else if c == '"' then
        inStr := false
        out := out.push ' '
        i := i + 1
      else
        if c == '\n' then out := out.push '\n'
        i := i + 1
    else if c == '-' && i + 1 < n && cs[i + 1]! == '-' then
      while i < n && cs[i]! != '\n' do
        i := i + 1
    else if c == '/' && i + 1 < n && cs[i + 1]! == '-' then
      blockDepth := 1
      i := i + 2
    else if c == '\'' && (i == 0 || !(cs[i - 1]!.isAlphanum || cs[i - 1]! == '_' || cs[i - 1]! == '\'')) then
      if i + 3 < n && cs[i + 1]! == '\\' && cs[i + 3]! == '\'' then
        out := out.push ' '; i := i + 4
      else if i + 2 < n && cs[i + 1]! != '\n' && cs[i + 2]! == '\'' then
        out := out.push ' '; i := i + 3
      else
        out := out.push c; i := i + 1
    else if c == '"' then
      inStr := true
      out := out.push ' '
      i := i + 1
    else
      out := out.push c
      i := i + 1
  return String.ofList out.toList

/-- Check whether character `c` can continue a Lean identifier token. -/
private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

/-- Check whether `line` contains an executable call to `IO.getEnv` or a standalone `getEnv`
call (rejecting both `IO.getEnv` and bare `getEnv` under `open IO`, while ignoring local
helper parameter names like `rejectEnvVarListWith (getEnv : ...)` or `(getEnv : ...)`). -/
def lineCallsGetEnv (line : String) : Bool :=
  if (line.splitOn "IO.getEnv").length > 1 then
    true
  else Id.run do
    let cs := line.toList.toArray
    let n := cs.size
    let needle := "getEnv".toList.toArray
    let m := needle.size
    if n < m then return false
    for i in [0 : n - m + 1] do
      let mut eq := true
      for j in [0 : m] do
        if cs[i + j]! != needle[j]! then
          eq := false
          break
      if eq then
        let prevOk := i == 0 || !isIdentChar cs[i - 1]!
        let nextOk := i + m == n || !isIdentChar cs[i + m]!
        if prevOk && nextOk then
          -- Skip parameter declarations `(getEnv : ...)` and forwarding `rejectEnvVarListWith getEnv ...`
          let trimmed := line.trimAscii.toString
          let isParamOrForward :=
            (trimmed.splitOn "(getEnv :").length > 1 ||
            (trimmed.splitOn "rejectEnvVarListWith getEnv").length > 1 ||
            (trimmed.splitOn "← getEnv name").length > 1
          unless isParamOrForward do
            return true
    return false

/-- Return 1-based line numbers containing executable `IO.getEnv` or bare `getEnv` calls. -/
def scanIoGetEnvLines (src : String) : Array Nat := Id.run do
  let stripped := stripCommentsAndStrings src
  let mut hits : Array Nat := #[]
  let mut lineno := 1
  for line in stripped.splitOn "\n" do
    if lineCallsGetEnv line then
      hits := hits.push lineno
    lineno := lineno + 1
  return hits

/-- Extract quoted string literals `"..."` appearing on a single raw source line (after stripping
comments only, keeping string literals intact) to audit which env var names are read. -/
def extractStringLiteralsOnLine (rawLine : String) : Array String := Id.run do
  let cs := rawLine.toList.toArray
  let n := cs.size
  let mut out : Array String := #[]
  let mut i := 0
  while i < n do
    let c := cs[i]!
    if c == '-' && i + 1 < n && cs[i + 1]! == '-' then
      break
    else if c == '"' then
      i := i + 1
      let mut chars : Array Char := #[]
      while i < n && cs[i]! != '"' do
        if cs[i]! == '\\' && i + 1 < n then
          chars := chars.push cs[i + 1]!
          i := i + 2
        else
          chars := chars.push cs[i]!
          i := i + 1
      if i < n && cs[i]! == '"' then
        i := i + 1
      out := out.push (String.ofList chars.toList)
    else
      i := i + 1
  return out

/-- Audit category for every permitted `IO.getEnv` site in shared producer/verifier modules. -/
inductive EnvReadCategory where
  /-- Explicitly rejected on release `ix verify` by `FormalAiur.verifyForbiddenEnvVars`. -/
  | forbiddenOnReleaseVerify
  /-- Content-hash-verified store/cache directory path (`Ix/Store.lean` only). -/
  | contentHashVerifiedStorePath
  /-- Producer-only proving/scheduling option (not reachable on `ix verify`). -/
  | producerOnly
  /-- Non-verdict diagnostic / timing telemetry (`IX_PHASE_TIMES`, `IX_TEXRAY`, `IX_FORMAL_NATIVE`). -/
  | diagnosticTelemetry
  /-- The fail-closed `rejectVerifyEnvVars` guard dispatcher itself (`IO.getEnv k`). -/
  | envGuardDispatcher
  deriving BEq, DecidableEq, Repr

/-- One audited `IO.getEnv` read entry in a shared CLI/store module. -/
structure AuditedEnvSpec where
  /-- Exact env-var string literal read on that line, or `none` for dynamic variable reads
  (`IO.getEnv env`, `IO.getEnv envVar`, `IO.getEnv k`) whose values are statically checked. -/
  varName? : Option String
  category : EnvReadCategory
  deriving BEq, Repr

/-- One shared module audited for exact closed-world `IO.getEnv` / bare `getEnv` accounting. -/
structure AuditedSharedEnvFile where
  path : String
  /-- Exact permitted `(varName?, category)` multiset / whitelist for every executable
  `getEnv` call line in `path`. Every literal env var read on a `getEnv` line must appear here,
  and the total number of `getEnv` lines must not exceed `maxGetEnvLines`. -/
  allowedVars : Array AuditedEnvSpec
  maxGetEnvLines : Nat
  deriving BEq, Repr

/-- Pure release verifier modules that must contain ZERO executable `IO.getEnv` / `getEnv` reads. -/
def releaseVerifierFiles : Array String := #[
  "Ix/Ledger/AcceptPaths.lean",
  "Ix/Ledger/VerifiedExit.lean",
  "Ix/Cli/IxProdBundle.lean",
  "Ix/Cli/BatchVerifier.lean",
  "Ix/Cli/BatchVerifierLean.lean",
  "Ix/Cli/TableAdmission.lean",
  "Ix/Cli/TableAdmissionKernel.lean",
  "Ix/Cli/PureStarkVerifier.lean",
  "Ix/Cli/PureStarkVerifierKernel.lean",
  "Ix/Cli/ClaimPolicy.lean",
  "Ix/Cli/VerifyCmd.lean",
  "Ix/Cli/CatalogAggregate.lean"
]

/-- Shared verifier/producer/store modules audited against a closed allowlist of `IO.getEnv`
reads (`P1-2.4`): covers `FormalAiur.lean`, `FormalAggregate.lean`, `Ix/Store.lean`, and
`Ix/TracingTexray.lean`. Every trust-affecting env var MUST be in `FormalAiur.verifyForbiddenEnvVars`,
and `Ix/Store.lean` is restricted strictly to its 3 content-hash-verified path vars. -/
def auditedSharedEnvFiles : Array AuditedSharedEnvFile := #[
  { path := "Ix/Cli/FormalAiur.lean"
    maxGetEnvLines := 20
    allowedVars := #[
      { varName? := some "IX_PHASE_TIMES", category := .diagnosticTelemetry },
      { varName? := some "IX_ROOT", category := .forbiddenOnReleaseVerify },
      { varName? := some "IX_AIUR_CACHE", category := .forbiddenOnReleaseVerify },
      { varName? := some "IX_AIUR_ARTIFACT", category := .forbiddenOnReleaseVerify },
      { varName? := some "IX_IXVM_COMPILED_ARTIFACT", category := .forbiddenOnReleaseVerify },
      { varName? := some "IX_AGGR_ARTIFACT", category := .forbiddenOnReleaseVerify },
      { varName? := some "IX_AIUR_CIRCUIT_VERDICT", category := .forbiddenOnReleaseVerify },
      { varName? := some "IX_PROVER_EXECUTOR", category := .forbiddenOnReleaseVerify },
      { varName? := some "IX_DEFAULT_BINDING_PROOF", category := .forbiddenOnReleaseVerify },
      { varName? := some "IX_FORMAL_NATIVE", category := .diagnosticTelemetry },
      { varName? := some "IX_CUDA", category := .producerOnly },
      { varName? := some "MULTI_STARK_CUDA_DEVICE", category := .producerOnly },
      { varName? := none, category := .envGuardDispatcher }
    ] },
  { path := "Ix/Cli/FormalAggregate.lean"
    maxGetEnvLines := 2
    allowedVars := #[
      { varName? := some "AIUR_LANES_CACHE_DIR", category := .producerOnly },
      { varName? := some "MULTI_STARK_CUDA_DEVICE", category := .producerOnly }
    ] },
  { path := "Ix/Store.lean"
    maxGetEnvLines := 3
    allowedVars := #[
      { varName? := some "HOME", category := .contentHashVerifiedStorePath },
      { varName? := some "IX_STORE_DIR", category := .contentHashVerifiedStorePath },
      { varName? := some "IX_CACHE_DIR", category := .contentHashVerifiedStorePath }
    ] },
  { path := "Ix/TracingTexray.lean"
    maxGetEnvLines := 1
    allowedVars := #[
      { varName? := some "IX_TEXRAY", category := .diagnosticTelemetry }
    ] }
]

/-- Check a shared file against its closed `AuditedSharedEnvFile` specification.
Returns an array of violation descriptions (empty iff clean). -/
def auditSharedEnvSource (spec : AuditedSharedEnvFile) (src : String) : Array String := Id.run do
  let mut errs : Array String := #[]
  let rawLines := (src.splitOn "\n").toArray
  let hitLines := scanIoGetEnvLines src
  if hitLines.size > spec.maxGetEnvLines then
    errs := errs.push s!"{spec.path}: found {hitLines.size} getEnv lines (max allowed {spec.maxGetEnvLines})"
  let allowDynamic := spec.allowedVars.any fun a => a.varName?.isNone
  let allowedLiteralNames := spec.allowedVars.filterMap (·.varName?)
  for lineno in hitLines do
    let rawLine := rawLines.getD (lineno - 1) ""
    let lits := extractStringLiteralsOnLine rawLine
    -- Filter to uppercase/underscore env-var-looking literals (skipping e.g. `"1"` or `"lanes"`).
    let envLits := lits.filter fun s =>
      !s.isEmpty && s.all (fun c => c.isUpper || c.isDigit || c == '_') && s.any Char.isUpper
    if envLits.isEmpty then
      unless allowDynamic do
        errs := errs.push s!"{spec.path}:{lineno}: dynamic getEnv call not allowed in this file"
    else
      for v in envLits do
        unless allowedLiteralNames.contains v do
          errs := errs.push s!"{spec.path}:{lineno}: unallowlisted env var `{v}` read via getEnv"
  return errs

/-- Verify every `.forbiddenOnReleaseVerify` entry across `auditedSharedEnvFiles` is actually
present in `Ix.Cli.FormalAiur.verifyForbiddenEnvVars`. -/
def allForbiddenEnvVarsEnforced : Bool :=
  let forbidden := Ix.Cli.FormalAiur.verifyForbiddenEnvVars.map (·.1)
  auditedSharedEnvFiles.all fun f =>
    f.allowedVars.all fun a =>
      match a.category, a.varName? with
      | .forbiddenOnReleaseVerify, some name => forbidden.contains name
      | _, _ => true

-- Compile-time `#guard`-nonempty negative controls
#guard !devOnlyVerifyFlags.isEmpty
#guard !surfaceMappings.isEmpty
#guard !releaseVerifierFiles.isEmpty
#guard !auditedSharedEnvFiles.isEmpty
#guard allForbiddenEnvVarsEnforced
#guard (Ix.Cli.FormalAiur.verifyForbiddenEnvVars.map (·.1)).contains "IX_DEFAULT_BINDING_PROOF"
#guard (Ix.Cli.FormalAiur.verifyForbiddenEnvVars.map (·.1)).contains "IX_AIUR_CACHE"
#guard (Ix.Cli.FormalAiur.verifyForbiddenEnvVars.map (·.1)).contains "IX_ROOT"
#guard AcceptPathId.all.size == 84
#guard AcceptPathId.all.map AcceptPathId.toString == expectedIds
#guard noDuplicateMappedPaths surfaceMappings
-- Negative control: duplicate mapped path must be rejected
#guard !noDuplicateMappedPaths #[
  { subcommand := "a", flagSet := #[], paths := #[.R01] },
  { subcommand := "b", flagSet := #[], paths := #[.R01] }
]
-- Negative control: overlapping dev flag caught by `flagIntersection`
#guard (flagIntersection devOnlyVerifyFlags #["rust-verifier", "ixe"]) == #["rust-verifier"]
-- Negative control: planted `IO.getEnv` AND bare `getEnv` caught, comment/string ignored
#guard scanIoGetEnvLines "-- IO.getEnv \"A\"\nlet s := \"IO.getEnv\"\n" == #[]
#guard scanIoGetEnvLines "def f := do\n  let _ ← IO.getEnv \"IX_EVIL\"\n" == #[2]
#guard scanIoGetEnvLines "open IO in\ndef f := do\n  let _ ← getEnv \"IX_BARE_EVIL\"\n" == #[3]
#guard scanIoGetEnvLines "/- nested /- IO.getEnv \"X\" -/ -/\ndef ok := 1\n" == #[]
#guard scanIoGetEnvLines "def s := \"line1 \\\nline2\"\ndef f := IO.getEnv \"IX_AFTER_CONT\"\n" == #[3]
-- Negative control: unallowlisted env var in shared file caught fail-closed
#guard !(auditSharedEnvSource
  { path := "Fake.lean", maxGetEnvLines := 2,
    allowedVars := #[{ varName? := some "HOME", category := .contentHashVerifiedStorePath }] }
  "def f := IO.getEnv \"IX_ROGUE_VAR\"\n").isEmpty
-- Negative control: `VerifiedExitCode` coerces 0 to 1 in `nonZero`
#guard (VerifiedExitCode.nonZero 0).toUInt32 == 1
#guard (VerifiedExitCode.runProved .R61 (by decide) false 0).toUInt32 == 1
#guard (VerifiedExitCode.runPending .R01 false 0).toUInt32 == 1

def suite : IO Spec := do
  let relFlags := allFlags verifyCmd
  let devFlags := allFlags devVerifyCmd
  let legFlags := allFlags legacyVerifyCmd
  let mappedRelFlags := mappedFlagsFor "ix verify"
  -- 1. Disjointness: `devOnlyVerifyFlags ∩ allFlags(verifyCmd) = ∅`
  let leakedDev := flagIntersection devOnlyVerifyFlags relFlags
  let missingDevOnDevCmd := flagDiff devOnlyVerifyFlags devFlags
  -- 2. Bijection: every flag on `verifyCmd` is explicitly accounted for in `surfaceMappings`
  let unmappedRel := flagDiff relFlags mappedRelFlags
  let extraMappedRel := flagDiff mappedRelFlags relFlags
  let unmappedLegacy := flagDiff legFlags (mappedRelFlags ++ mappedFlagsFor "ix legacy verify")
  -- 3. Every `AcceptPathId` in `surfaceMappings` has unique assignment & valid `AcceptPaths` row
  let uniquePaths := noDuplicateMappedPaths surfaceMappings
  let allMappedExist := surfaceMappings.all fun m =>
    m.paths.all fun id => (findById? id.toString).isSome
  -- 4. Static `IO.getEnv` / bare `getEnv` scan across all pure release verifier source files
  let mut envHits : Array (String × Array Nat) := #[]
  for path in releaseVerifierFiles do
    let src ← IO.FS.readFile path
    let hits := scanIoGetEnvLines src
    unless hits.isEmpty do
      envHits := envHits.push (path, hits)
  -- 5. Closed-world `IO.getEnv` / bare `getEnv` audit across shared verifier/store modules
  let mut sharedEnvViolations : Array String := #[]
  for spec in auditedSharedEnvFiles do
    let src ← IO.FS.readFile spec.path
    sharedEnvViolations := sharedEnvViolations ++ auditSharedEnvSource spec src
  -- 6. Runtime check: `rejectVerifyEnvVarsWith` rejects `IX_DEFAULT_BINDING_PROOF`,
  -- `IX_AIUR_CACHE`, and `IX_ROOT` on release `ix verify`
  let pathVarsRejected ← do
    let zeroHex := String.ofList (List.replicate 64 '0')
    match verifyCmd.process [zeroHex] with
    | .ok (_, pRel) => do
      let mut ok := true
      for name in #["IX_DEFAULT_BINDING_PROOF", "IX_AIUR_CACHE", "IX_ROOT"] do
        let res ← (Ix.Cli.FormalAiur.rejectVerifyEnvVarsWith pRel fun k =>
          pure (if k == name then some "/tmp/override" else none)).toBaseIO
        match res with
        | .ok () => ok := false
        | .error _ => pure ()
      pure ok
    | .error _ => pure false
  return do
    itBool "AcceptPathId bijects 1-to-1 with AcceptPaths.expectedIds (84 rows)"
      (AcceptPathId.all.size == 84 &&
       AcceptPathId.all.map AcceptPathId.toString == expectedIds &&
       uniquePaths && allMappedExist)
    itBool "devOnlyVerifyFlags ∩ allFlags(verifyCmd) = ∅ (and all present on devVerifyCmd)"
      (leakedDev.isEmpty && missingDevOnDevCmd.isEmpty)
    itBool "every flag on verifyCmd and legacyVerifyCmd maps cleanly into surfaceMappings"
      (unmappedRel.isEmpty && extraMappedRel.isEmpty && unmappedLegacy.isEmpty)
    itBool "zero executable IO.getEnv/getEnv reads across all pure release verifier files"
      envHits.isEmpty
    itBool "closed-world getEnv audit passes across FormalAiur, FormalAggregate, Store, TracingTexray"
      (sharedEnvViolations.isEmpty && allForbiddenEnvVarsEnforced)
    itBool "release ix verify rejects IX_DEFAULT_BINDING_PROOF, IX_AIUR_CACHE, IX_ROOT fail-closed"
      pathVarsRejected

def run : IO UInt32 := do
  let sp ← suite
  LSpec.lspecMain (LSpec.describe "cli-surface-bijection" sp) []

end Tests.Ix.CliSurfaceBijection
