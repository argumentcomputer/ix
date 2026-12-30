import Ix.Address
import IxDE.PreIxon.Core
import IxDE.Store.Core
import IxDE.Server.Unix
import IxDE.Server.Safety
import IxDE.Server.Journal
import IxDE.Server.Fronts

/-!
# `IxDE.Server.DevBuild` — Server-Wide `ixcc-dev` Shared-Cache Compiler & Confined `ixosd-native` Test Runner

Wires `IxOS`'s fast per-Ixon-definition content-cached dev compiler (`ixcc-dev`), self-hosted
zero-libc Lean/PreIxon frontend (`lean-frontend-native`), and 4-core static zero-libc
`ixosd-native` SIP sandbox directly into `ixde-server` (Phase 1):

1. **Server-Wide Shared `.ixobj` Cache (`<homeDir>/ixcc-dev-cache/`):**
   - Shared across ALL Fronts and ALL disjoint agents on the server (`0700` private dir).
   - Every per-definition unit compiled by Agent A populates L1 `(addr, prof, flags)` + L2
     body-independent `templateHash` entries reused instantaneously by Agent B across fronts!
2. **Pure `ixcc-dev --stats` Telemetry Parser (`parseIxccDevStats`):**
   - Extracts exact `units`, `addrHits`, `templateHits`, `misses`, `totalMs` cleanly without
     shell scraping or JSON.
3. **Zero-Shell Subprocess Execution (`IO.Process.output` with explicit `Array String` args):**
   - Supports three compilation sources:
     * `"workspace"`: exports resolved `PreModule` from `IxDE.Store.IxStoreRepo` (fails closed on
       unresolved conflicts!), topologically sorts via `topoSortPreDecls`, compiles via
       `lean-frontend-native --from-pre-sexpr` → `.ixe` → `ixcc-dev --cache-dir <shared>`.
     * `"lane-file"`: compiles a confined `.lean` file from a lane via `lean-frontend-native`
       (default, zero host Lean!) or `ix compile --no-build --equations` (`frontend = "ix"`,
       supporting full Lean 4.37 + `--ixsip --ixos` actors!) → `ixcc-dev --cache-dir <shared>`.
     * `"ixe"`: compiles a confined pre-built `.ixe` directly through `ixcc-dev --cache-dir <shared>`.
   - Supports two confined test execution modes:
     * `"exe"`: static zero-libc seccomp-confined Linux executable emitted by `ixcc-dev --exe`.
     * `"ixsip"`: D20 `.ixsip` (`ixcc-dev --ixos --ixsip`) executed live on a dedicated 4-core
       `ixosd-native` daemon (`--cores 4 --slabs 64`), verifying exact actor log output AND
       zero leaked slabs (`free=64`)!

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Server.DevBuild

open IxDE.PreIxon
open IxDE.Store
open IxDE.Server.Unix
open IxDE.Server.Safety
open IxDE.Server.Journal
open IxDE.Server.Fronts

/-! ## Section 1: Toolchain Configuration & Pure Stats Parsing -/

/-- Server-wide dev-compiler and sandbox runtime toolchain paths. -/
structure DevToolchainConfig where
  ixccDevPath?  : Option System.FilePath := none
  frontendPath? : Option System.FilePath := none
  ixBinPath?    : Option System.FilePath := none
  ixosdPath?    : Option System.FilePath := none
  ixosctlPath?  : Option System.FilePath := none
  cacheDir      : System.FilePath
  workDir       : System.FilePath
  deriving Repr, Inhabited

/-- Structured cache & timing telemetry parsed from `ixcc-dev --stats`. -/
structure DevBuildStats where
  units        : Nat := 0
  addrHits     : Nat := 0
  templateHits : Nat := 0
  misses       : Nat := 0
  totalMs      : String := ""
  rawLine      : String := ""
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Result of compiling a workspace, lane file, or `.ixe` through `ixcc-dev`. -/
structure DevCompileResult where
  artifactPath   : System.FilePath
  artifactDigest : Address
  artifactBytes  : Nat
  mode           : String
  frontend       : String
  rootConst      : String
  stats          : DevBuildStats
  deriving BEq, Repr, Inhabited

/-- Result of executing a compiled artifact in a confined `--exe` (seccomp) or `ixosd-native` SIP sandbox. -/
structure DevTestResult where
  compile     : DevCompileResult
  sandboxMode : String
  exitCode    : UInt32
  stdout      : String
  stderr      : String
  slabsFree?  : Option String := none
  matched     : Bool
  deriving BEq, Repr, Inhabited

private def hasPrefixChars : List Char → List Char → Bool
  | [], _ => true
  | _, [] => false
  | p :: ps, c :: cs => p == c && hasPrefixChars ps cs

private def afterSubstrChars (needle : List Char) : List Char → Option (List Char)
  | [] => if needle.isEmpty then some [] else none
  | c :: cs =>
    if hasPrefixChars needle (c :: cs) then some ((c :: cs).drop needle.length)
    else afterSubstrChars needle cs

private def containsSubstrChars (hay needle : List Char) : Bool :=
  (afterSubstrChars needle hay).isSome

private def splitLinesCharsGo (cur : List Char) (acc : List (List Char)) :
    List Char → List (List Char)
  | [] => (cur.reverse :: acc).reverse
  | '\n' :: rest => splitLinesCharsGo [] (cur.reverse :: acc) rest
  | c :: rest => splitLinesCharsGo (c :: cur) acc rest

private def trimAsciiChars (cs : List Char) : List Char :=
  let isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n'
  ((cs.dropWhile isWs).reverse.dropWhile isWs).reverse

private def parseDigitsNatGo (acc : Nat) : List Char → Nat
  | [] => acc
  | c :: rest => parseDigitsNatGo (acc * 10 + (c.toNat - '0'.toNat)) rest

private def parseNatAfterKey (lineChars : List Char) (key : String) : Option Nat :=
  match afterSubstrChars key.toList lineChars with
  | some rest =>
    let digits := rest.takeWhile Char.isDigit
    if digits.isEmpty then none else some (parseDigitsNatGo 0 digits)
  | none => none

private def parseTokenAfterKey (lineChars : List Char) (key : String) : String :=
  match afterSubstrChars key.toList lineChars with
  | some rest =>
    String.ofList (rest.takeWhile fun c => c != ' ' && c != ']' && c != ')' && c != '\n' && c != '\r')
  | none => ""

/-- Pure, total kernel-reducible parser for `ixcc-dev --stats` output lines:
    `ixcc-dev: units=16 (addrHits=10 templateHits=3 misses=1) ... [index=0.1ms ... total=2.9ms]`. -/
def parseIxccDevStats (stdout stderr : String) : DevBuildStats :=
  let lines := splitLinesCharsGo [] [] (stdout ++ "\n" ++ stderr).toList
  match lines.find? (fun ln => containsSubstrChars ln "ixcc-dev:".toList && containsSubstrChars ln "units=".toList) with
  | none => {}
  | some ln =>
    { units := (parseNatAfterKey ln "units=").getD 0
      addrHits := (parseNatAfterKey ln "addrHits=").getD 0
      templateHits := (parseNatAfterKey ln "templateHits=").getD 0
      misses := (parseNatAfterKey ln "misses=").getD 0
      totalMs := parseTokenAfterKey ln "total="
      rawLine := String.ofList (trimAsciiChars ln) }

/-- Format a compact human-readable summary of `DevBuildStats`. -/
def DevBuildStats.summary (s : DevBuildStats) : String :=
  let tPart := if s.totalMs.isEmpty then "" else s!" total={s.totalMs}"
  s!"units={s.units} addrHits={s.addrHits} templateHits={s.templateHits} misses={s.misses}{tPart}"

/-- Sanitize a Lean/PreIxon constant name (`A.B.foo`) into `ixcc-dev`'s canonical C symbol (`cx_A_B_foo`). -/
def sanitizeEntrySym (rootConst : String) : String :=
  let cleaned := String.ofList <| rootConst.toList.map fun c =>
    if c.isAlphanum || c == '_' then c else '_'
  if cleaned == "init" then "cx_root_init" else s!"cx_{cleaned}"

/-- Deterministic 64-hex (256-bit) actor entrypoint address derived from `(target, rootConst)`
    via `B2M16` (first 32 bytes / 64 hex chars, matching `ixosctl spawn` 256-bit target address). -/
def deriveActorEntryHex64 (target rootConst : String) : String :=
  let digest := Address.b2m16Pure s!"ixde-dev-actor:{target}:{rootConst}".toUTF8
  hexOfBytes (digest.hash.extract 0 32)

/-! ## Section 2: Toolchain Auto-Discovery -/

private def findExistingFile (candidates : List System.FilePath) : IO (Option System.FilePath) := do
  for p in candidates do
    if ← p.pathExists then
      return some p
  return none

/-- Auto-discover `ixcc-dev`, `lean-frontend-native`, `ix`, `ixosd-native`, and `ixosctl`
    relative to `repoRoot` (or explicit CLI overrides) and create `0700` shared cache & work dirs. -/
def discoverToolchain (repoRoot homeDir : System.FilePath)
    (ixccDevOverride? : Option System.FilePath := none)
    (frontendOverride? : Option System.FilePath := none)
    (ixBinOverride? : Option System.FilePath := none)
    (ixosdOverride? : Option System.FilePath := none)
    (ixosctlOverride? : Option System.FilePath := none)
    (cacheDirOverride? : Option System.FilePath := none) : IO DevToolchainConfig := do
  let cacheDir := cacheDirOverride?.getD (homeDir / "ixcc-dev-cache")
  let workDir := homeDir / "dev-work"
  Unix.ensurePrivateDir cacheDir.toString
  Unix.ensurePrivateDir workDir.toString
  let resolve (ov? : Option System.FilePath) (defaults : List System.FilePath) : IO (Option System.FilePath) :=
    match ov? with
    | some p => pure (some p)
    | none => findExistingFile defaults
  let ixccDevPath? ← resolve ixccDevOverride? [
    repoRoot / "IxOS" / ".lake" / "build" / "bin" / "ixcc-dev"
  ]
  let frontendPath? ← resolve frontendOverride? [
    repoRoot / "IxOS" / ".lake" / "build" / "bin" / "lean-frontend-native"
  ]
  let ixBinPath? ← resolve ixBinOverride? [
    repoRoot / ".lake" / "build" / "bin" / "ix"
  ]
  let ixosdPath? ← resolve ixosdOverride? [
    repoRoot / "IxOS" / ".lake" / "build" / "bin" / "ixosd-native"
  ]
  let ixosctlPath? ← resolve ixosctlOverride? [
    repoRoot / "IxOS" / ".lake" / "build" / "bin" / "ixosctl"
  ]
  pure { ixccDevPath?, frontendPath?, ixBinPath?, ixosdPath?, ixosctlPath?, cacheDir, workDir }

/-! ## Section 3: Zero-Shell Process Execution Helpers -/

private def mkWorkSubdir (tc : DevToolchainConfig) (tag : String) : IO System.FilePath := do
  let rand ← Unix.csprngHex 8
  let safeTag := String.ofList (tag.toList.take 24 |>.map fun c => if c.isAlphanum || c == '-' || c == '_' then c else '_')
  let dir := tc.workDir / s!"{safeTag}-{rand}"
  Unix.ensurePrivateDir dir.toString
  pure dir

private def rmDirQuiet (p : System.FilePath) : IO Unit := do
  try
    if ← p.pathExists then IO.FS.removeDirAll p
  catch _ => pure ()

private def runCmd (exe : System.FilePath) (args : Array String)
    (cwd? : Option System.FilePath := none)
    (env : Array (String × Option String) := #[]) : IO IO.Process.Output :=
  IO.Process.output { cmd := exe.toString, args, cwd := cwd?, env }

private def buildLeanPathEnv (repoRoot : System.FilePath) : IO (Array (String × Option String)) := do
  let mut parts : List String := []
  let ixosLib := repoRoot / "IxOS" / ".lake" / "build" / "lib" / "lean"
  let rootLib := repoRoot / ".lake" / "build" / "lib" / "lean"
  if ← ixosLib.pathExists then parts := parts ++ [ixosLib.toString]
  if ← rootLib.pathExists then parts := parts ++ [rootLib.toString]
  let baseLp? ← IO.getEnv "LEAN_PATH"
  if let some b := baseLp? then
    if !b.isEmpty then parts := parts ++ [b]
  if parts.isEmpty then pure #[]
  else pure #[("LEAN_PATH", some (":".intercalate parts))]

/-- Emit `.ixe` from a PreIxon S-expr file or `.lean` file using `lean-frontend-native`
    (100% static zero-libc, ZERO host Lean!) or `ix compile` (`frontend = "ix"`). -/
private def produceIxe (tc : DevToolchainConfig) (repoRoot : System.FilePath)
    (srcPath outIxe : System.FilePath) (rootConst frontend : String) (isPreSexpr : Bool) :
    IO (Except String String) := do
  if frontend == "ix" then
    let some ixBin := tc.ixBinPath?
      | return .error "devBuild: `ix` binary not found (configure --ix-bin)"
    let lpEnv ← buildLeanPathEnv repoRoot
    let out ← runCmd ixBin
      #["compile", "--no-build", "--consts", rootConst, "--equations", "--out", outIxe.toString, srcPath.toString]
      (some repoRoot) lpEnv
    if out.exitCode != 0 then
      return .error s!"ix compile failed (exit {out.exitCode}): {out.stderr.trimAscii.toString} {out.stdout.trimAscii.toString}"
    return .ok "ix"
  else
    let some feBin := tc.frontendPath?
      | return .error "devBuild: `lean-frontend-native` binary not found (configure --frontend)"
    let args : Array String :=
      if isPreSexpr then
        #["--from-pre-sexpr", srcPath.toString, "--main", rootConst, "-o", outIxe.toString]
      else
        #[srcPath.toString, "--main", rootConst, "-o", outIxe.toString]
    let out ← runCmd feBin args
    if out.exitCode != 0 then
      return .error s!"lean-frontend-native failed (exit {out.exitCode}): {out.stderr.trimAscii.toString} {out.stdout.trimAscii.toString}"
    return .ok "native"

/-- Compile an `.ixe` via `ixcc-dev` using the server-wide shared content cache (`tc.cacheDir`). -/
private def runIxccDev (tc : DevToolchainConfig) (ixePath outArtifact : System.FilePath)
    (targetLabel rootConst mode frontend : String) : IO (Except String DevCompileResult) := do
  let some devBin := tc.ixccDevPath?
    | return .error "devBuild: `ixcc-dev` binary not found (configure --ixcc-dev)"
  let args : Array String :=
    if mode == "ixsip" then
      let entrySym := sanitizeEntrySym rootConst ++ ".placed"
      let entryAddr := deriveActorEntryHex64 targetLabel rootConst
      #["compile", ixePath.toString,
        "--root", rootConst,
        "--ixos",
        "--cache-dir", tc.cacheDir.toString,
        "--entry", s!"{entrySym}={entryAddr}:actor",
        "--ixsip", outArtifact.toString,
        "--stats"]
    else
      #["compile", ixePath.toString,
        "--root", rootConst,
        "--cache-dir", tc.cacheDir.toString,
        "--exe", outArtifact.toString,
        "--stats"]
  let out ← runCmd devBin args
  if out.exitCode != 0 then
    return .error s!"ixcc-dev failed (exit {out.exitCode}): {out.stderr.trimAscii.toString} {out.stdout.trimAscii.toString}"
  let bytes ← IO.FS.readBinFile outArtifact
  let dig := Address.b2m16Pure bytes
  let stats := parseIxccDevStats out.stdout out.stderr
  return .ok {
    artifactPath := outArtifact
    artifactDigest := dig
    artifactBytes := bytes.size
    mode
    frontend
    rootConst
    stats
  }

/-! ## Section 4: Public Compile & Confined Sandbox Test Entrypoints -/

/-- Compile a `IxDE.Store` JJ workspace (`PreIxon` → topo-sorted S-expr → `.ixe` → `ixcc-dev` shared cache).
    Fails closed if the workspace does not exist, has unresolved conflicts, or lacks declarations. -/
def compileWorkspace (tc : DevToolchainConfig) (repoRoot : System.FilePath)
    (repo : IxStoreRepo) (wsName rootConst mode frontend : String) :
    IO (Except String (DevCompileResult × System.FilePath)) := do
  let some cid := findWorkspace repo wsName
    | return .error s!"devBuild: unknown store workspace '{wsName}'"
  let preMod ← match exportCommitModule repo cid with
    | .error (.unresolvedConflict nm) =>
      return .error s!"devBuild: workspace '{wsName}' has unresolved conflict on '{nm}'"
    | .error _ =>
      return .error s!"devBuild: failed to export workspace '{wsName}'"
    | .ok m => pure m
  if preMod.decls.isEmpty then
    return .error s!"devBuild: workspace '{wsName}' has no declarations"
  let sortedMod : PreModule := { preMod with decls := topoSortPreDecls preMod.decls }
  let wdir ← mkWorkSubdir tc s!"ws-{wsName}"
  let sexprPath := wdir / "module.sexpr"
  let ixePath := wdir / "module.ixe"
  let outPath := wdir / (if mode == "ixsip" then "out.ixsip" else "out.exe")
  let sexprTxt := printPreModule sortedMod
  IO.FS.writeFile sexprPath sexprTxt
  let effFe ← match ← produceIxe tc repoRoot sexprPath ixePath rootConst frontend true with
    | .error e =>
      rmDirQuiet wdir
      return .error e
    | .ok fe => pure fe
  match ← runIxccDev tc ixePath outPath wsName rootConst mode effFe with
  | .error e =>
    rmDirQuiet wdir
    return .error e
  | .ok res => return .ok (res, wdir)

/-- Compile a lane `.lean` source string (from lane overlay or confined repo) via `ixcc-dev` shared cache. -/
def compileLaneLeanSource (tc : DevToolchainConfig) (repoRoot : System.FilePath)
    (targetLabel leanSrc rootConst mode frontend : String) :
    IO (Except String (DevCompileResult × System.FilePath)) := do
  let wdir ← mkWorkSubdir tc "lane-src"
  let srcPath := wdir / "Source.lean"
  let ixePath := wdir / "module.ixe"
  let outPath := wdir / (if mode == "ixsip" then "out.ixsip" else "out.exe")
  IO.FS.writeFile srcPath leanSrc
  let effFe ← match ← produceIxe tc repoRoot srcPath ixePath rootConst frontend false with
    | .error e =>
      rmDirQuiet wdir
      return .error e
    | .ok fe => pure fe
  match ← runIxccDev tc ixePath outPath targetLabel rootConst mode effFe with
  | .error e =>
    rmDirQuiet wdir
    return .error e
  | .ok res => return .ok (res, wdir)

/-- Compile an existing confined `.ixe` file directly through `ixcc-dev`'s shared server cache. -/
def compileConfinedIxe (tc : DevToolchainConfig) (ixeAbsPath : System.FilePath)
    (targetLabel rootConst mode : String) :
    IO (Except String (DevCompileResult × System.FilePath)) := do
  let wdir ← mkWorkSubdir tc "ixe-direct"
  let outPath := wdir / (if mode == "ixsip" then "out.ixsip" else "out.exe")
  match ← runIxccDev tc ixeAbsPath outPath targetLabel rootConst mode "ixe" with
  | .error e =>
    rmDirQuiet wdir
    return .error e
  | .ok res => return .ok (res, wdir)

/-- Execute a compiled `DevCompileResult` inside its confined sandbox:
    - `mode = "exe"`: runs static zero-libc seccomp-confined ELF with `runArgs`
    - `mode = "ixsip"`: boots ephemeral 4-core `ixosd-native` (`--slabs 64`), loads `.ixsip`,
      spawns the actor, waits for exit, checks `free=64` (zero slab leaks), and shuts down cleanly! -/
def runCompiledTest (tc : DevToolchainConfig) (comp : DevCompileResult)
    (targetLabel : String) (runArgs : List String) (expected? : Option String)
    (wdir : System.FilePath) : IO (Except String DevTestResult) := do
  if comp.mode == "ixsip" then
    let some ixosd := tc.ixosdPath?
      | return .error "devTest: `ixosd-native` binary not found (configure --ixosd)"
    let some ixosctl := tc.ixosctlPath?
      | return .error "devTest: `ixosctl` binary not found (configure --ixosctl)"
    let sockPath := wdir / "ixosd.sock"
    let actorAddr := deriveActorEntryHex64 targetLabel comp.rootConst
    let child ← IO.Process.spawn {
      cmd := ixosd.toString
      args := #["--cores", "4", "--slabs", "64", "--socket", sockPath.toString, "--dev-allow-unsigned"]
      stdout := .piped
      stderr := .piped
    }
    let outTask ← IO.asTask (prio := .dedicated) child.stdout.readToEnd
    let errTask ← IO.asTask (prio := .dedicated) child.stderr.readToEnd
    try
      -- Wait up to 2.5s for Unix socket readiness (bounded 50 × 50ms)
      let mut ready := false
      for _ in List.range 50 do
        if ← sockPath.pathExists then
          ready := true
          break
        IO.sleep 50
      if !ready then
        return .error "devTest(ixosd): ixosd-native socket did not become ready"
      let loadOut ← runCmd ixosctl #["--socket", sockPath.toString, "load", comp.artifactPath.toString]
      if loadOut.exitCode != 0 then
        return .error s!"devTest(ixosd): ixosctl load failed: {loadOut.stderr} {loadOut.stdout}"
      let spawnOut ← runCmd ixosctl #["--socket", sockPath.toString, "spawn", "0", actorAddr]
      if spawnOut.exitCode != 0 then
        return .error s!"devTest(ixosd): ixosctl spawn failed: {spawnOut.stderr} {spawnOut.stdout}"
      -- Bounded poll until actor finishes (up to 4s = 80 × 50ms)
      for _ in List.range 80 do
        let psOut ← runCmd ixosctl #["--socket", sockPath.toString, "ps"]
        let s := psOut.stdout
        if !s.contains "running" && !s.contains "runnable" && !s.contains "blocked" then
          break
        IO.sleep 50
      let memOut ← runCmd ixosctl #["--socket", sockPath.toString, "memstat"]
      let memStr := memOut.stdout.trimAscii.toString
      let _ ← runCmd ixosctl #["--socket", sockPath.toString, "shutdown"]
      let _ ← child.wait
      let logOut := match ← IO.wait outTask with | .ok s => s | .error _ => ""
      let logErr := match ← IO.wait errTask with | .ok s => s | .error _ => ""
      let logTxt := logOut ++ "\n" ++ logErr
      let noLeaks := memStr.contains "free=64"
      let expOk := match expected? with
        | none => true
        | some sub => logTxt.contains sub
      let ok := noLeaks && expOk
      return .ok {
        compile := comp
        sandboxMode := "ixosd-native-sip"
        exitCode := if ok then 0 else 1
        stdout := logTxt.trimAscii.toString
        stderr := if noLeaks then "" else s!"slab leak detected: {memStr}"
        slabsFree? := some memStr
        matched := ok
      }
    finally
      try
        let _ ← runCmd ixosctl #["--socket", sockPath.toString, "shutdown"]
      catch _ => pure ()
      try child.kill catch _ => pure ()
      try let _ ← child.wait catch _ => pure ()
  else
    let out ← runCmd comp.artifactPath runArgs.toArray
    let trimmed := out.stdout.trimAscii.toString
    let expOk := match expected? with
      | none => out.exitCode == 0
      | some exp => out.exitCode == 0 && trimmed == exp
    return .ok {
      compile := comp
      sandboxMode := "ixcc-dev-seccomp-exe"
      exitCode := out.exitCode
      stdout := trimmed
      stderr := out.stderr.trimAscii.toString
      slabsFree? := none
      matched := expOk
    }

/-- Clean up a temporary per-invocation work directory (keeping `tc.cacheDir` persistent!). -/
def cleanupWorkDir (wdir : System.FilePath) : IO Unit :=
  rmDirQuiet wdir

/-! ## Section 5: Pure Unit Witnesses & Soundness Lemmas (Standard Axioms Only) -/

theorem parseIxccDevStats_sample :
    parseIxccDevStats
      "ixcc-dev: units=16 (addrHits=10 templateHits=3 misses=1) text=20000B out=/tmp/x [index=0.1ms compile=1.2ms link=0.1ms emit=1.5ms total=2.9ms]\n"
      "" =
    { units := 16, addrHits := 10, templateHits := 3, misses := 1, totalMs := "2.9ms",
      rawLine := "ixcc-dev: units=16 (addrHits=10 templateHits=3 misses=1) text=20000B out=/tmp/x [index=0.1ms compile=1.2ms link=0.1ms emit=1.5ms total=2.9ms]" } := by
  decide

theorem sanitizeEntrySym_init :
    sanitizeEntrySym "init" = "cx_root_init" := rfl

theorem sanitizeEntrySym_qualified :
    sanitizeEntrySym "DevActor.devEchoStep" = "cx_DevActor_devEchoStep" := rfl

end IxDE.Server.DevBuild
