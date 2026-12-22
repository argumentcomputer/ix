import Lean

/-!
Integration gate for the separate formal packages (`IxVM`, `MultiStark`, `Aiur`)
and the `ix` CLI. Replaces `tools/ixvm/check-formal.sh`.

Run from the repository root:

```sh
lean --run Scripts/CheckFormal.lean [--dry-run | --self-test | --security-128-gate | --non-vacuity-gate | --help]
```

Environment variables:
- `IX_TEST_OUTPUT_DIR`: keep exported artifacts and logs in this directory
  instead of a temporary directory (which is otherwise removed on exit).
- `IX_TEST_CUDA=1`: also build CUDA hosts into `target/formal-cuda`, run the
  single-device controller gate, and run full CPU/CUDA proof parity.
- `MULTI_STARK_CUDA_DEVICE`: CUDA device index for the hardware controller gate
  (default `0`).
- `IX_IXVM_COMPILED_ARTIFACT`, `IX_AIUR_ARTIFACT`, `IX_RECURSION_ARTIFACT`,
  `IX_AGGR_ARTIFACT`: reuse pre-exported `.ixa` artifacts instead of re-exporting them
  (`IX_IXVM_COMPILED_ARTIFACT` supplies the default certified compiled `IxVM-C` artifact,
  while `IX_AIUR_ARTIFACT` supplies Aiur-authored `IxVM-A` for isolated `--ixvm-a`
  regression checks).
- `IX_CHECK_FORMAL_SKIP_BUILD=1`: skip the initial `lake build` and `cargo build`
  steps when an upstream CI build job has already compiled all binaries.
- `IX_CHECK_FORMAL_SKIP_AIUR_UNITS=1`: skip `u32_tests` when an upstream CI job
  has already run the standalone Aiur unit tests.
-/

namespace CheckFormal

open System

def usage : String :=
  "usage: lean --run Scripts/CheckFormal.lean [--dry-run | --self-test | --security-128-gate | --non-vacuity-gate | --help]\n\n" ++
  "Integration gate for IxVM-C, IxVM-A, MultiStark, Aiur, and the ix CLI.\n" ++
  "Honors IX_TEST_OUTPUT_DIR, IX_TEST_CUDA, MULTI_STARK_CUDA_DEVICE,\n" ++
  "IX_IXVM_COMPILED_ARTIFACT, IX_AIUR_ARTIFACT, IX_RECURSION_ARTIFACT, and IX_AGGR_ARTIFACT."

inductive Mode where
  | run
  | dryRun
  | selfTest
  | security128Gate
  | nonVacuityGate
  | help
  deriving BEq, Repr

def parseArgs : List String → Except String Mode
  | [] => .ok .run
  | ["--help"] | ["-h"] => .ok .help
  | ["--dry-run"] => .ok .dryRun
  | ["--self-test"] => .ok .selfTest
  | ["--security-128-gate"] => .ok .security128Gate
  | ["--non-vacuity-gate"] => .ok .nonVacuityGate
  | other => .error s!"unexpected arguments: {" ".intercalate other}"

/-- Return the value of an environment variable when it is set and non-empty,
matching bash `${VAR:-}`. -/
def getNonEmptyEnv (name : String) : IO (Option String) := do
  match ← IO.getEnv name with
  | some v => return if v.isEmpty then none else some v
  | none => return none

/-- Update or append an environment override without duplicating keys. -/
def setEnv (env : Array (String × Option String)) (key : String) (val : Option String) :
    Array (String × Option String) :=
  match env.findIdx? (·.1 == key) with
  | some i => env.set! i (key, val)
  | none => env.push (key, val)

/-- Look up the value recorded for `key` in `env`. -/
def getEnvVal (env : Array (String × Option String)) (key : String) : Option String :=
  match env.findIdx? (·.1 == key) with
  | some i => env[i]!.2
  | none => none

/-- Trust-affecting environment variables refused by `ix verify` on release paths
(matching `Ix.Cli.FormalAiur.verifyForbiddenEnvVars`). -/
def verifyForbiddenEnvVars : Array String := #[
  "IX_IXVM_COMPILED_ARTIFACT",
  "IX_IXVM_COMPILED_PIN",
  "IX_IXVM_COMPILED_PIN_DIGEST",
  "IX_IXVM_COMPILED_DIGEST",
  "IX_IXVM_COMPILED_VK_DIGEST",
  "IX_AIUR_ARTIFACT",
  "IX_AIUR_ARTIFACT_DIGEST",
  "IX_AGGR_ARTIFACT",
  "IX_AGGR_ARTIFACT_DIGEST",
  "IX_AGGR_FIXED_IXVM_VK",
  "IX_VERIFIER_ARTIFACT",
  "IX_VERIFIER_ARTIFACT_DIGEST",
  "IX_AIUR_PIN",
  "IX_AIUR_PIN_DIGEST",
  "IX_AIUR_ALLOW_UNSIGNED_PIN",
  "IX_AIUR_ADVICE",
  "IX_AIUR_CIRCUIT_VERDICT",
  "IX_PROVER_EXECUTOR",
  "IX_FRONTEND_PARSE_ARTIFACT",
  "IX_FRONTEND_ELAB_STX_ARTIFACT",
  "IX_FRONTEND_ELAB_ARTIFACT",
  "IX_FRONTEND_IXON_LITE_ARTIFACT"
]

/-- Unset every variable in `verifyForbiddenEnvVars` in place so release `ix verify`
subprocesses receive artifact paths only via CLI flags. -/
def scrubVerifyEnv (env : Array (String × Option String)) :
    Array (String × Option String) :=
  verifyForbiddenEnvVars.foldl (init := env) fun acc k => setEnv acc k none

/-- Explicit artifact CLI flags for direct `ix verify` derived from `env`
(`--ixvm-compiled` for default `IxVM-C`, or `--aiur-artifact` when `ixvmA = true`). -/
def verifyArtifactArgs (env : Array (String × Option String)) (ixvmA : Bool) :
    Array String :=
  if ixvmA then
    match getEnvVal env "IX_AIUR_ARTIFACT" with
    | some p => #["--aiur-artifact", p]
    | none => #[]
  else
    match getEnvVal env "IX_IXVM_COMPILED_ARTIFACT" with
    | some p => #["--ixvm-compiled", p]
    | none => #[]

/-- Extract the last line of stdout, matching `tail -n 1` on a file. -/
def lastLine (text : String) : String :=
  let stripped := if text.endsWith "\n" then (text.dropEnd 1).toString else text
  let line := (stripped.splitOn "\n").getLastD ""
  if line.endsWith "\r" then (line.dropEnd 1).toString else line

/-- Find the repository root from the current directory by walking up to
`lakefile.lean`. -/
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

/-- Create a fresh unique directory `<parent>/<prefix><8 hex chars>`. -/
partial def freshDir (parent : FilePath) (pre : String) : IO FilePath := do
  let stamp := (← IO.monoNanosNow) + 7919 * (← IO.Process.getPID).toNat
  let name := String.ofList ((Nat.toDigits 16 (stamp % 16 ^ 8 + 16 ^ 8)).drop 1)
  let dir := parent / s!"{pre}{name}"
  try
    IO.FS.createDir dir
    return dir
  catch _ =>
    if ← dir.pathExists then freshDir parent pre
    else throw <| IO.userError s!"cannot create directory {dir}"

structure EnvConfig where
  outputDir : Option String := none
  testCuda : Bool := false
  cudaDevice : String := "0"
  compiledIxvmArtifact : Option String := none
  aiurArtifact : Option String := none
  recursionArtifact : Option String := none
  aggrArtifact : Option String := none
  skipBuild : Bool := false
  skipAiurUnits : Bool := false
  deriving BEq, Repr

def readEnvConfig : IO EnvConfig := do
  let outputDir ← getNonEmptyEnv "IX_TEST_OUTPUT_DIR"
  let testCuda := (← getNonEmptyEnv "IX_TEST_CUDA") == some "1"
  let cudaDevice := (← getNonEmptyEnv "MULTI_STARK_CUDA_DEVICE").getD "0"
  let compiledIxvmArtifact ← getNonEmptyEnv "IX_IXVM_COMPILED_ARTIFACT"
  let aiurArtifact ← getNonEmptyEnv "IX_AIUR_ARTIFACT"
  let recursionArtifact ← getNonEmptyEnv "IX_RECURSION_ARTIFACT"
  let aggrArtifact ← getNonEmptyEnv "IX_AGGR_ARTIFACT"
  let skipBuild := (← getNonEmptyEnv "IX_CHECK_FORMAL_SKIP_BUILD") == some "1"
  let skipAiurUnits := (← getNonEmptyEnv "IX_CHECK_FORMAL_SKIP_AIUR_UNITS") == some "1"
  return {
    outputDir, testCuda, cudaDevice, compiledIxvmArtifact, aiurArtifact, recursionArtifact,
    aggrArtifact, skipBuild, skipAiurUnits
  }

/-- A single step in the formal gate plan. -/
inductive Step where
  | exec (cmd : String) (args : Array String) (env : Array (String × Option String))
  | parallel (substeps : Array (String × Array String × Array (String × Option String)))
  | proveAndVerify (proveLog : FilePath) (env : Array (String × Option String))
  | security128Gate (env : Array (String × Option String))
  deriving BEq, Repr

/-- The pinned Aiur-authored IxVM-A program's batch with every circuit at `2^23` rows (a circuit with a
fixed table at its table's height), the documented IxVM shard height: an upper bound on
the columns, constraints and lookup rows of any IxVM shard of that height. Written by
`cargo run --release -p aiur --features stark --example artifact_statistics -- IXVM.ixa 23`
for the artifact pinned in `tools/formal-aiur.keys` (its BLAKE3 is the file's
`artifact_blake3`, checked against `tools/formal-aiur.keys` by `checkIxvmGateFixturePin`);
regenerate it when that pin changes. -/
def ixvmGateInstance : String := "Tests/Fixtures/fri-security/ixvm-2p23.json"

/-- The pinned certified compiled-IxVM (`ixvm-c`) program's batch with every circuit at `2^23` rows
(a circuit with a fixed table at its table's height). Written by
`cargo run --release -p aiur --features stark --example artifact_statistics -- ixvm-c.ixa 23`
for the `ixvm-c` artifact pinned in `tools/formal-aiur.keys` (checked against `tools/formal-aiur.keys`
by `checkIxvmGateFixturePin` and against `IxVmC2p23_{64,4096}ShShape` by `checkIxvmShapeCeilings`);
regenerate it when that pin changes. -/
def ixvmCGateInstance : String := "Tests/Fixtures/fri-security/ixvm-c-2p23.json"

/-- Repository-relative path to the formal Aiur artifact/VK pin file. -/
def formalKeysPath : String := "tools/formal-aiur.keys"

def isLowerHex64 (s : String) : Bool :=
  s.length == 64 && s.toList.all fun c =>
    ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- Extract the pinned `artifact_blake3` (column 2) for `program` from `tools/formal-aiur.keys`. -/
def parsePinnedProgramDigest (keysText : String) (program : String) : Except String String := do
  for rawLine in keysText.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then
      continue
    let cols := (line.splitOn " ").filter (!·.isEmpty)
    match cols with
    | name :: artDigest :: _ =>
      if name == program then
        unless isLowerHex64 artDigest do
          throw s!"malformed artifact_blake3 for '{program}' in {formalKeysPath}: {artDigest}"
        return artDigest
    | _ => pure ()
  throw s!"missing '{program}' entry in {formalKeysPath}"

/-- Extract `artifact_blake3` from a `fri-security` statistics fixture JSON string. -/
def parseFixtureArtifactDigest (jsonText : String) : Except String String := do
  let j ← Lean.Json.parse jsonText
  let digest ← j.getObjValAs? String "artifact_blake3"
  unless isLowerHex64 digest do
    throw s!"malformed artifact_blake3 in fixture JSON: {digest}"
  return digest

/-- Verify that BOTH `ixvmCGateInstance` (`ixvm-c`) and `ixvmGateInstance` (`ixvm-a`) were
generated from the exact artifacts pinned in `tools/formal-aiur.keys` (IX-20 drift gate). -/
def checkIxvmGateFixturePin (cwd : FilePath) : IO (Except String Unit) := do
  let keysFile := cwd / formalKeysPath
  let keysText ← try IO.FS.readFile keysFile catch e =>
    return .error s!"cannot read {keysFile}: {e}"
  for (program, fixtureRel) in #[("ixvm-c", ixvmCGateInstance), ("ixvm-a", ixvmGateInstance)] do
    let fixtureFile := cwd / fixtureRel
    let fixtureText ← try IO.FS.readFile fixtureFile catch e =>
      return .error s!"cannot read {fixtureFile}: {e}"
    let pinned ← match parsePinnedProgramDigest keysText program with
      | .ok d => pure d
      | .error e => return .error e
    let actual ← match parseFixtureArtifactDigest fixtureText with
      | .ok d => pure d
      | .error e => return .error s!"{fixtureRel}: {e}"
    if actual != pinned then
      return .error
        s!"{fixtureRel} artifact_blake3 ({actual}) != pinned {program} artifact_blake3 in {formalKeysPath} ({pinned}); regenerate with artifact_statistics"
  return .ok ()

/-- Strip Lean line/block comments and string literals (preserving newlines) so `#check`
extraction ignores docstrings and commented examples. -/
private def stripLeanCommentsAndStrings (s : String) : String := Id.run do
  let chars := s.toList.toArray
  let mut out : Array Char := Array.mkEmpty chars.size
  let mut i := 0
  let mut blockDepth : Nat := 0
  let mut inLine := false
  let mut inStr := false
  let mut esc := false
  for _ in [:chars.size] do
    if h : i < chars.size then
      let c := chars[i]
      let next? := chars[i + 1]?
      if inLine then
        if c == '\n' then
          inLine := false
          out := out.push '\n'
        else
          out := out.push ' '
        i := i + 1
      else if inStr then
        if esc then
          esc := false
          out := out.push ' '
        else if c == '\\' then
          esc := true
          out := out.push ' '
        else if c == '"' then
          inStr := false
          out := out.push ' '
        else
          out := out.push (if c == '\n' then '\n' else ' ')
        i := i + 1
      else if blockDepth > 0 then
        if c == '/' && next? == some '-' then
          blockDepth := blockDepth + 1
          out := out.push ' ' |>.push ' '
          i := i + 2
        else if c == '-' && next? == some '/' then
          blockDepth := blockDepth - 1
          out := out.push ' ' |>.push ' '
          i := i + 2
        else
          out := out.push (if c == '\n' then '\n' else ' ')
          i := i + 1
      else
        if c == '-' && next? == some '-' then
          inLine := true
          out := out.push ' ' |>.push ' '
          i := i + 2
        else if c == '/' && next? == some '-' then
          blockDepth := 1
          out := out.push ' ' |>.push ' '
          i := i + 2
        else if c == '"' then
          inStr := true
          out := out.push ' '
          i := i + 1
        else
          out := out.push c
          i := i + 1
    else
      break
  return String.ofList out.toList

private def splitWhitespace (s : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut cur : List Char := []
  for c in s.toList do
    if c.isWhitespace then
      if !cur.isEmpty then
        out := out.push (String.ofList cur.reverse)
        cur := []
    else
      cur := c :: cur
  if !cur.isEmpty then
    out := out.push (String.ofList cur.reverse)
  return out

/-- Extract every constant name pinned by `#check` (with optional leading `@`) outside comments. -/
def extractAuditCheckNames (text : String) : Array String := Id.run do
  let toks := splitWhitespace (stripLeanCommentsAndStrings text)
  let mut out : Array String := #[]
  let mut i := 0
  while i < toks.size do
    if toks[i]! == "#check" then
      if h : i + 1 < toks.size then
        let raw := toks[i + 1]
        let name := match raw.toList with
          | '@' :: cs => String.ofList cs
          | _ => raw
        if !name.isEmpty then
          out := out.push name
        i := i + 2
      else
        i := i + 1
    else
      i := i + 1
  return out

/-- Extract every `` ``Name `` root entry listed inside `def roots : Array Lean.Name := #[ ... ]`. -/
def extractManifestRoots (manifestText : String) : Array String := Id.run do
  let stripped := stripLeanCommentsAndStrings manifestText
  let mut inRoots := false
  let mut out : Array String := #[]
  for rawLine in stripped.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if !inRoots then
      if line.startsWith "def roots" then
        inRoots := true
    else
      if line == "]" then
        break
      for tok in splitWhitespace line do
        match tok.toList with
        | '`' :: '`' :: cs =>
          let cleaned := cs.takeWhile fun c => c != ',' && c != ']'
          if !cleaned.isEmpty then
            out := out.push (String.ofList cleaned)
        | _ => pure ()
  return out

/-- Extract direct `import <Mod>` module names from a Lean source file. -/
def extractDirectImports (text : String) : Array String := Id.run do
  let mut out : Array String := #[]
  for rawLine in (stripLeanCommentsAndStrings text).splitOn "\n" do
    let toks := splitWhitespace rawLine
    if toks.size >= 2 && toks[0]! == "import" then
      out := out.push toks[1]!
  return out

/-- Verify that a closure manifest's `roots` match the exact set of constants `#check`ed across
its imported audit files (IX-51 drift gate). Returns the verified root count on success. -/
def checkManifestAuditCompleteness (label : String) (manifestText : String)
    (audits : Array (String × String)) : Except String Nat := do
  let trackedMods : Std.HashSet String :=
    audits.foldl (fun s p => s.insert p.1) {}
  for imp in extractDirectImports manifestText do
    if imp != "IxCK.Kernel.Audit.ClosureManifest" && !trackedMods.contains imp then
      throw s!"{label}: imported module '{imp}' is not covered by the manifest-completeness check"
  let mut audited : Array String := #[]
  let mut auditedSet : Std.HashSet String := {}
  for (_, auditText) in audits do
    for name in extractAuditCheckNames auditText do
      audited := audited.push name
      auditedSet := auditedSet.insert name
  let roots := extractManifestRoots manifestText
  let mut rootSet : Std.HashSet String := {}
  let mut dupRoots : Array String := #[]
  for r in roots do
    if rootSet.contains r then
      dupRoots := dupRoots.push r
    rootSet := rootSet.insert r
  let missing := audited.filter (!rootSet.contains ·)
  let extra := roots.filter (!auditedSet.contains ·)
  if !dupRoots.isEmpty || !missing.isEmpty || !extra.isEmpty then
    throw s!"{label}: roots drifted from audit #check pins (audited={audited.size}, roots={roots.size}, duplicates={dupRoots.size}, missing={missing.size}: {missing.toList.take 10}, extra={extra.size}: {extra.toList.take 10})"
  return roots.size

/-- Extract every constant name pinned by `#print axioms <Name>` outside comments. -/
def extractAuditAxiomNames (text : String) : Array String := Id.run do
  let toks := splitWhitespace (stripLeanCommentsAndStrings text)
  let mut out : Array String := #[]
  let mut i := 0
  while i < toks.size do
    if toks[i]! == "#print" then
      if h : i + 2 < toks.size then
        if toks[i + 1]! == "axioms" then
          let name := toks[i + 2]
          if !name.isEmpty then
            out := out.push name
          i := i + 3
        else
          i := i + 1
      else
        i := i + 1
    else
      i := i + 1
  return out

/-- Verify that an axiom-audited closure manifest's `roots` (such as
`Ix.Cert.Security.ClosureManifest`) covers every `#print axioms <Name>` constant across its
imported audit modules with zero duplicates and no untracked imports. -/
def checkAxiomManifestCompleteness (label : String) (manifestText : String)
    (audits : Array (String × String)) : Except String (Nat × Nat) := do
  let trackedMods : Std.HashSet String :=
    audits.foldl (fun s p => s.insert p.1) {}
  for imp in extractDirectImports manifestText do
    if imp != "IxCK.Kernel.Audit.ClosureManifest" &&
        imp != "IxCK.Kernel.Audit.Axioms" &&
        !trackedMods.contains imp then
      throw s!"{label}: imported module '{imp}' is not covered by the manifest-completeness check"
  let mut audited : Array String := #[]
  for (_, auditText) in audits do
    for name in extractAuditAxiomNames auditText do
      audited := audited.push name
  if audited.isEmpty then
    throw s!"{label}: no `#print axioms` constants found in tracked audit module(s)"
  let roots := extractManifestRoots manifestText
  let mut rootSet : Std.HashSet String := {}
  let mut dupRoots : Array String := #[]
  for r in roots do
    if rootSet.contains r then
      dupRoots := dupRoots.push r
    rootSet := rootSet.insert r
  let missing := audited.filter (!rootSet.contains ·)
  if !dupRoots.isEmpty || !missing.isEmpty then
    throw s!"{label}: roots drifted from audit `#print axioms` pins (audited={audited.size}, roots={roots.size}, duplicates={dupRoots.size}: {dupRoots.toList.take 10}, missing={missing.size}: {missing.toList.take 10})"
  return (audited.size, roots.size)

/-- Extract the 64-hex `def pinnedDigest : String := "..."` from a closure manifest Lean file. -/
def extractManifestPinnedDigest (manifestText : String) : Option String := Id.run do
  for rawLine in manifestText.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if line.startsWith "def pinnedDigest" then
      match line.splitOn "\"" with
      | _ :: hex :: _ =>
        if isLowerHex64 hex then return some hex
      | _ => pure ()
  return none

/-- Extract the comma-separated root list from line 1 (`# definitional closure of ...`) of a
committed closure manifest fixture file. -/
def extractFixtureHeaderRoots (fixtureText : String) : Except String (Array String) := do
  let firstLine := (fixtureText.splitOn "\n").headD "" |>.trimAscii.toString
  let pfx := "# definitional closure of "
  unless firstLine.startsWith pfx do
    throw s!"fixture header missing '{pfx}' prefix"
  let body := (firstLine.drop pfx.length).toString.trimAscii.toString
  if body.isEmpty then
    throw "fixture header root list is empty"
  let roots := (body.splitOn ",").toArray.map (fun s => s.trimAscii.toString)
    |>.filter (!·.isEmpty)
  if roots.isEmpty then
    throw "fixture header root list parsed empty"
  return roots

/-- Verify that a standalone closure manifest's `def roots` (such as `IxCCAiur.ClosureManifest`,
`PipelineClosureManifest`, or `CompiledIxVMClosureManifest`) is non-empty, duplicate-free, carries
a valid 64-hex `pinnedDigest`, and matches the exact root list recorded in line 1 of its
committed fixture manifest (with every root present in the fixture). -/
def checkFixtureManifestRoots (label : String) (manifestText fixtureText : String) :
    Except String Nat := do
  let roots := extractManifestRoots manifestText
  if roots.isEmpty then
    throw s!"{label}: no roots found in `def roots`"
  let mut rootSet : Std.HashSet String := {}
  let mut dupRoots : Array String := #[]
  for r in roots do
    if rootSet.contains r then
      dupRoots := dupRoots.push r
    rootSet := rootSet.insert r
  unless dupRoots.isEmpty do
    throw s!"{label}: duplicate roots in `def roots` ({dupRoots.size}: {dupRoots.toList.take 10})"
  let some _ := extractManifestPinnedDigest manifestText
    | throw s!"{label}: missing or malformed 64-hex `def pinnedDigest`"
  let fixtureRoots ← extractFixtureHeaderRoots fixtureText
  if roots != fixtureRoots then
    let missingFromFixture := roots.filter (!fixtureRoots.contains ·)
    let extraInFixture := fixtureRoots.filter (!rootSet.contains ·)
    throw s!"{label}: `def roots` ({roots.size}) drifted from fixture header ({fixtureRoots.size}) (missingFromFixture={missingFromFixture.toList.take 10}, extraInFixture={extraInFixture.toList.take 10})"
  return roots.size

/-- Verify root completeness of `Ix/Cert/StatementClosureManifest.lean`,
`Ix/Cert/AiurCompressionClosureManifest.lean`, `Ix/Cert/Security/ClosureManifest.lean`,
`IxCCAiur/IxCCAiur/Compression/PipelineClosureManifest.lean`, `IxCCAiur/IxCCAiur/ClosureManifest.lean`,
and `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMClosureManifest.lean` against their audit
modules and committed fixture manifests (IX-51). -/
def checkClosureManifestRoots (cwd : FilePath) : IO (Except String Unit) := do
  let specs : Array (String × FilePath × Array (String × FilePath)) := #[
    ("StatementClosureManifest",
      "Ix/Cert/StatementClosureManifest.lean",
      #[
        ("Ix.Cert.MultiStark.Audit", "Ix/Cert/MultiStark/Audit.lean"),
        ("Ix.Cert.MultiStarkRefinement.Audit", "Ix/Cert/MultiStarkRefinement/Audit.lean"),
        ("Ix.Cert.Aggr.Audit", "Ix/Cert/Aggr/Audit.lean"),
        ("Ix.Cert.Compression.Audit", "Ix/Cert/Compression/Audit.lean"),
        ("Ix.Cert.Compression.Bls12381.Audit", "Ix/Cert/Compression/Bls12381/Audit.lean"),
        ("Ix.Cert.Compression.StarkShrinkerAudit", "Ix/Cert/Compression/StarkShrinkerAudit.lean"),
        ("Aiur.Audit", "Aiur/Aiur/Audit.lean")
      ]),
    ("AiurCompressionClosureManifest",
      "Ix/Cert/AiurCompressionClosureManifest.lean",
      #[
        ("Ix.Cert.AiurCompression.Audit", "Ix/Cert/AiurCompression/Audit.lean")
      ])
  ]
  for (label, manifestRel, auditRels) in specs do
    let manifestText ← try IO.FS.readFile (cwd / manifestRel) catch e =>
      return .error s!"{label}: cannot read {manifestRel}: {e}"
    let mut audits : Array (String × String) := #[]
    for (modName, auditRel) in auditRels do
      let text ← try IO.FS.readFile (cwd / auditRel) catch e =>
        return .error s!"{label}: cannot read {auditRel}: {e}"
      audits := audits.push (modName, text)
    match checkManifestAuditCompleteness label manifestText audits with
    | .ok count =>
      IO.println s!"[check-formal:manifests] OK: {label} covers all {count} audited #check constants."
    | .error e =>
      return .error e
  let axiomSpecs : Array (String × FilePath × Array (String × FilePath)) := #[
    ("Release05ClosureManifest",
      "Ix/Cert/Security/ClosureManifest.lean",
      #[
        ("Ix.Cert.Security.SecurityAudit", "Ix/Cert/Security/SecurityAudit.lean"),
        ("Ix.Cert.Security.GuardedField", "Ix/Cert/Security/GuardedField.lean"),
        ("Ix.Cert.Security.GuardedCounts", "Ix/Cert/Security/GuardedCounts.lean"),
        ("Ix.Cert.Security.GuardedArity", "Ix/Cert/Security/GuardedArity.lean"),
        ("Ix.Cert.Security.GuardedPerChannel", "Ix/Cert/Security/GuardedPerChannel.lean")
      ]),
    ("PipelineClosureManifest",
      "IxCCAiur/IxCCAiur/Compression/PipelineClosureManifest.lean",
      #[
        ("IxCCAiur.Compression.PipelineAudit", "IxCCAiur/IxCCAiur/Compression/PipelineAudit.lean")
      ])
  ]
  for (label, manifestRel, auditRels) in axiomSpecs do
    let manifestText ← try IO.FS.readFile (cwd / manifestRel) catch e =>
      return .error s!"{label}: cannot read {manifestRel}: {e}"
    let mut audits : Array (String × String) := #[]
    for (modName, auditRel) in auditRels do
      let text ← try IO.FS.readFile (cwd / auditRel) catch e =>
        return .error s!"{label}: cannot read {auditRel}: {e}"
      audits := audits.push (modName, text)
    match checkAxiomManifestCompleteness label manifestText audits with
    | .ok (auditedCount, rootCount) =>
      IO.println s!"[check-formal:manifests] OK: {label} covers all {auditedCount} audited `#print axioms` constants ({rootCount} total roots)."
    | .error e =>
      return .error e
  let fixtureSpecs : Array (String × FilePath × FilePath) := #[
    ("PipelineClosureManifest",
      "IxCCAiur/IxCCAiur/Compression/PipelineClosureManifest.lean",
      "Tests/Fixtures/pipeline-closure-manifest.txt"),
    ("IxCCAiur.ClosureManifest",
      "IxCCAiur/IxCCAiur/ClosureManifest.lean",
      "Tests/Fixtures/ixvm-c-closure-manifest.txt"),
    ("CompiledIxVMClosureManifest",
      "IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMClosureManifest.lean",
      "Tests/Fixtures/compiled-ixvm-e2e-closure-manifest.txt")
  ]
  for (label, manifestRel, fixtureRel) in fixtureSpecs do
    let manifestText ← try IO.FS.readFile (cwd / manifestRel) catch e =>
      return .error s!"{label}: cannot read {manifestRel}: {e}"
    let fixtureText ← try IO.FS.readFile (cwd / fixtureRel) catch e =>
      return .error s!"{label}: cannot read {fixtureRel}: {e}"
    match checkFixtureManifestRoots label manifestText fixtureText with
    | .ok rootCount =>
      IO.println s!"[check-formal:manifests] OK: {label} matches all {rootCount} fixture-pinned roots."
    | .error e =>
      return .error e
  return .ok ()

/-- Concrete shape ceilings extracted from `abbrev <shapeName> := InnerV6ShapeBounds sys B ...`
in `Ix/Cert/Security/SecurityAudit.lean`. -/
structure ShapeCeiling where
  maxDeg : Nat
  maxCircs : Nat
  maxWidth : Nat
  maxC : Nat
  maxZ : Nat
  maxCoset : Nat
  maxRows : Nat
  maxItems : Nat
  maxLen : Nat
  deriving BEq, Repr

/-- Repository-relative path to the Release `0.5` security audit module whose concrete shape
ceilings (`IxVm2p23_64ShShape`, `IxVm2p23_4096ShShape`) are verified against `ixvmGateInstance`. -/
def release05AuditPath : String := "Ix/Cert/Security/SecurityAudit.lean"

/-- Parse the 9 concrete numeric ceilings of `abbrev <shapeName> ... := InnerV6ShapeBounds sys B ...`
directly from `Ix/Cert/Security/SecurityAudit.lean`. -/
def parseInnerV6ShapeCeiling (auditText : String) (shapeName : String) :
    Except String ShapeCeiling := do
  let toks := splitWhitespace (stripLeanCommentsAndStrings auditText)
  let mut i := 0
  while i + 1 < toks.size do
    if toks[i]! == "abbrev" && toks[i + 1]! == shapeName then
      let mut j := i + 2
      while j < toks.size && toks[j]! != "InnerV6ShapeBounds" do
        j := j + 1
      if j + 11 ≥ toks.size then
        throw s!"{shapeName}: truncated InnerV6ShapeBounds arguments"
      let parseNatAt (k : Nat) : Except String Nat :=
        let tok := toks[k]!
        match tok.toNat? with
        | some n => .ok n
        | none => .error s!"{shapeName}: expected Nat at token '{tok}'"
      return {
        maxDeg := ← parseNatAt (j + 3)
        maxCircs := ← parseNatAt (j + 4)
        maxWidth := ← parseNatAt (j + 5)
        maxC := ← parseNatAt (j + 6)
        maxZ := ← parseNatAt (j + 7)
        maxCoset := ← parseNatAt (j + 8)
        maxRows := ← parseNatAt (j + 9)
        maxItems := ← parseNatAt (j + 10)
        maxLen := ← parseNatAt (j + 11)
      }
    i := i + 1
  throw s!"missing `abbrev {shapeName}` in {release05AuditPath}"

private def tensorNumChallenges (count : Nat) : Nat :=
  if count ≤ 1 then 0 else Nat.log2 (count - 1) + 1

private def quotientChunks (maxDegree : Nat) : Nat :=
  let n := max maxDegree 2 - 2
  2 ^ (if n = 0 then 0 else Nat.log2 n + 1)

private def lookupGroups (lookups groupSize : Nat) : Nat :=
  let gs := max groupSize 1
  max ((lookups + (gs - 1)) / gs) 1

/-- Verify that a `fri-security` JSON fixture (e.g. `ixvm-2p23.json`) matches the shipped inner
`v6` FRI parameters (including `log_final_poly_len = 0`) and satisfies every concrete shape ceiling
(`maxDeg`, `maxCircs`, `maxWidth`, `maxC`, `maxZ`, `maxCoset`, `maxRows`, `maxItems`, `maxLen`,
and `kCol + kOpen ≤ 26`) for `shards` shards (with `claimsPerShard = 64` and `batchMessages = 1024`
headroom). Evaluates `maxZ` and `cosetBound` at full-cap `sysMaxLogDeg = max maxLogDeg (32 - logBlowup)`
(`2^30` for inner `v6`), matching decoded keys (`Key.toPinnedSystem`). -/
def checkFixtureAgainstCeiling (label : String) (jsonText : String) (ceiling : ShapeCeiling)
    (shards : Nat) (claimsPerShard : Nat := 64) (batchMessages : Nat := 1024) :
    Except String String := do
  let j ← Lean.Json.parse jsonText
  let logBlowup ← j.getObjValAs? Nat "log_blowup"
  let cap ← j.getObjValAs? Nat "cap"
  let logFinalPolyLen ← match j.getObjVal? "log_final_poly_len" with
    | .ok v => v.getNat?
    | .error _ => pure 0
  let numQueries ← j.getObjValAs? Nat "num_queries"
  let queryPow ← j.getObjValAs? Nat "query_pow"
  let commitPow ← j.getObjValAs? Nat "commit_pow"
  let maxLogArity ← j.getObjValAs? Nat "max_log_arity"
  let circuits ← j.getObjValAs? (Array Lean.Json) "circuits"
  let mut maxHeight := 0
  let mut maxWidth := 0
  let mut maxC := 0
  let mut maxZ := 0
  let mut rows1 := 0
  let mut lookupRows1 := 0
  let mut maxLen := 0
  for cj in circuits do
    let h ← cj.getObjValAs? Nat "height"
    if h > maxHeight then maxHeight := h
  let maxLogDeg := Nat.log2 maxHeight
  let sysMaxLogDeg := max maxLogDeg (32 - logBlowup)
  let d := 2 ^ sysMaxLogDeg
  for cj in circuits do
    let mainW ← cj.getObjValAs? Nat "main"
    let preW ← cj.getObjValAs? Nat "pre"
    let stage2W ← cj.getObjValAs? Nat "stage2"
    let height ← cj.getObjValAs? Nat "height"
    let lookups ← cj.getObjValAs? Nat "lookups"
    let group ← cj.getObjValAs? Nat "group"
    let maxDeg ← cj.getObjValAs? Nat "max_degree"
    let zeros ← cj.getObjValAs? Nat "zeros"
    let maxLWidth ← cj.getObjValAs? Nat "max_lookup_width"
    let q := quotientChunks maxDeg
    let w := max (max mainW stage2W) (max (q * 3) preW)
    if w > maxWidth then maxWidth := w
    let cVal := zeros + lookupGroups lookups group * 3
    if cVal > maxC then maxC := cVal
    let zVal := max ((max group 1 + 1) * (maxDeg * d)) (d * q + d)
    if zVal > maxZ then maxZ := zVal
    rows1 := rows1 + height
    lookupRows1 := lookupRows1 + height * lookups
    if maxLWidth > maxLen then maxLen := maxLWidth
  let numCircs := circuits.size
  let cosetBound := 8 * numCircs * 2 ^ (sysMaxLogDeg + logBlowup)
  let rows := shards * rows1
  let rowItems := shards * claimsPerShard + shards * lookupRows1 + batchMessages
  let kTensor := tensorNumChallenges maxWidth + tensorNumChallenges (9 * numCircs)
  let checks : List (String × Bool) := [
    (s!"log_blowup={logBlowup} == 2", logBlowup == 2),
    (s!"cap={cap} == 0", cap == 0),
    (s!"log_final_poly_len={logFinalPolyLen} == 0", logFinalPolyLen == 0),
    (s!"num_queries={numQueries} >= 128", 128 ≤ numQueries),
    (s!"query_pow={queryPow} == 20", queryPow == 20),
    (s!"commit_pow={commitPow} == 0", commitPow == 0),
    (s!"max_log_arity={maxLogArity} == 1", maxLogArity == 1),
    (s!"maxLogDegree={maxLogDeg} <= {ceiling.maxDeg}", maxLogDeg ≤ ceiling.maxDeg),
    (s!"circuits={numCircs} <= {ceiling.maxCircs}", numCircs ≤ ceiling.maxCircs),
    (s!"maxWidth={maxWidth} <= {ceiling.maxWidth}", maxWidth ≤ ceiling.maxWidth),
    (s!"maxC={maxC} <= {ceiling.maxC}", maxC ≤ ceiling.maxC),
    (s!"maxZ(2^{sysMaxLogDeg})={maxZ} <= {ceiling.maxZ}", maxZ ≤ ceiling.maxZ),
    (s!"cosetBound(2^{sysMaxLogDeg})={cosetBound} <= {ceiling.maxCoset}", cosetBound ≤ ceiling.maxCoset),
    (s!"rows({shards}sh)={rows} <= {ceiling.maxRows}", rows ≤ ceiling.maxRows),
    (s!"rowItems({shards}sh)={rowItems} <= {ceiling.maxItems}", rowItems ≤ ceiling.maxItems),
    (s!"maxLen={maxLen} <= {ceiling.maxLen}", maxLen ≤ ceiling.maxLen),
    (s!"kCol+kOpen={kTensor} <= 26", kTensor ≤ 26)
  ]
  let failed := checks.filterMap fun (msg, ok) => if ok then none else some msg
  if failed.isEmpty then
    return s!"{label}: deg={maxLogDeg} sysDeg={sysMaxLogDeg} lfp={logFinalPolyLen} circs={numCircs} w={maxWidth} C={maxC} Z={maxZ} coset={cosetBound} rows({shards}sh)={rows} items={rowItems} len={maxLen} k={kTensor}<=26"
  else
    throw s!"{label}: shape ceiling mismatch ({", ".intercalate failed})"

/-- Verify `Tests/Fixtures/fri-security/ixvm-c-2p23.json` against `IxVmC2p23_{64,4096}ShShape`
AND `Tests/Fixtures/fri-security/ixvm-2p23.json` against `IxVm2p23_{64,4096}ShShape`, parsed
directly from `Ix/Cert/Security/SecurityAudit.lean`. -/
def checkIxvmShapeCeilings (cwd : FilePath) : IO (Except String Unit) := do
  let auditFile := cwd / release05AuditPath
  let auditText ← try IO.FS.readFile auditFile catch e =>
    return .error s!"cannot read {auditFile}: {e}"
  let targets : Array (String × Array (String × Nat)) := #[
    (ixvmCGateInstance, #[("IxVmC2p23_64ShShape", 64), ("IxVmC2p23_4096ShShape", 4096)]),
    (ixvmGateInstance, #[("IxVm2p23_64ShShape", 64), ("IxVm2p23_4096ShShape", 4096)])
  ]
  for (fixtureRel, shapes) in targets do
    let fixtureFile := cwd / fixtureRel
    let fixtureText ← try IO.FS.readFile fixtureFile catch e =>
      return .error s!"cannot read {fixtureFile}: {e}"
    for (shapeName, shards) in shapes do
      let ceiling ← match parseInnerV6ShapeCeiling auditText shapeName with
        | .ok c => pure c
        | .error e => return .error e
      match checkFixtureAgainstCeiling shapeName fixtureText ceiling shards with
      | .ok summary =>
        IO.println s!"[check-formal:shapes] OK: {summary}"
      | .error e =>
        return .error e
  return .ok ()

/-- The 128-bit classical & Release `0.5` PQ (`--pq`) `fri-security` gate's cases for one
IxVM statistics instance (`tag`, `st`): `(label, expectPass, cliArgs)`. -/
def security128GateCasesFor (tag : String) (st : String) : Array (String × Bool × Array String) :=
  let run (ext digest : Nat) (params : String) (bits : Nat) (regime : String) : Array String :=
    #[st, "--extension-degree", toString ext, "--digest-bytes", toString digest,
      "--parameters", params, "--require-min-bits", toString bits, "--regime", regime]
  let runPq (ext digest : Nat) (params : String) (bits : Nat) (regime : String) : Array String :=
    #[st, "--extension-degree", toString ext, "--digest-bytes", toString digest,
      "--parameters", params, "--stage1-pinning", "--pq",
      "--require-min-bits", toString bits, "--regime", regime]
  #[
    (s!"{tag} Fp3 v6 default (2,128,0,20), shipped 32B: >= 127b johnson (hash-limited)", true,
      run 3 32 "2,128,0,20" 127 "johnson"),
    (s!"NEG: {tag} Fp3 v6 default (2,128,0,20), shipped 32B: below 128b johnson (127.71)", false,
      run 3 32 "2,128,0,20" 128 "johnson"),
    (s!"{tag} Fp3 v6 default (2,128,0,20) 64B: >= 128b johnson", true,
      run 3 64 "2,128,0,20" 128 "johnson"),
    (s!"{tag} Fp3 UD (2,160,0,20) 64B: >= 128b proven", true,
      run 3 64 "2,160,0,20" 128 "proven"),
    (s!"{tag} Fp3 (2,118,0,20) 64B: >= 128b johnson", true,
      run 3 64 "2,118,0,20" 128 "johnson"),
    (s!"NEG: {tag} Fp2 (2,160,0,20) 64B rejected at 128b proven", false,
      run 2 64 "2,160,0,20" 128 "proven"),
    (s!"NEG: {tag} Fp2 (2,160,0,20) 64B rejected at 128b johnson", false,
      run 2 64 "2,160,0,20" 128 "johnson"),
    (s!"NEG: {tag} Fp3 v5 default (2,100,0,20) 64B rejected at 128b proven", false,
      run 3 64 "2,100,0,20" 128 "proven"),
    (s!"NEG: {tag} Fp3 v5 default (2,100,0,20) 64B rejected at 128b johnson", false,
      run 3 64 "2,100,0,20" 128 "johnson"),
    (s!"NEG: {tag} Fp3 deceptive (4,55,0,0) 64B rejected at 128b proven", false,
      run 3 64 "4,55,0,0" 128 "proven"),
    (s!"NEG: {tag} Fp3 deceptive (4,55,0,0) 64B rejected at 128b johnson", false,
      run 3 64 "4,55,0,0" 128 "johnson"),
    (s!"PQ: {tag} Fp3 v6 default (2,128,0,20), shipped 32B + pinning: >= 64b PQ proven-johnson", true,
      runPq 3 32 "2,128,0,20" 64 "proven-johnson"),
    (s!"PQ: {tag} Fp3 v6 default (2,128,0,20), shipped 32B + pinning: >= 64b PQ johnson", true,
      runPq 3 32 "2,128,0,20" 64 "johnson"),
    (s!"NEG PQ: {tag} Fp3 v6 default (2,128,0,20), shipped 32B + pinning: below 100b PQ proven-johnson", false,
      runPq 3 32 "2,128,0,20" 100 "proven-johnson"),
    (s!"NEG PQ: {tag} Fp3 v6 default (2,128,0,20), shipped 32B + pinning: below 100b PQ johnson", false,
      runPq 3 32 "2,128,0,20" 100 "johnson"),
    (s!"NEG PQ: {tag} Fp3 v6 default (2,128,0,20), 64B + pinning: Fp3 below 100b PQ johnson", false,
      runPq 3 64 "2,128,0,20" 100 "johnson")
  ]

/-- The 128-bit classical & Release `0.5` PQ (`--pq`) `fri-security` gate's cases across BOTH
certified compiled `IxVM-C` (`ixvmCGateInstance`) and Aiur-authored `IxVM-A` (`ixvmGateInstance`).
The shipped 32-byte BLAKE3 digest is hash-limited at 127.71 bits classically (`collisionBitsFor`):
it must reach 127 bits and must not reach 128, so a return to a 4-bits-per-byte hash term fails
the gate. The 128-bit profiles are checked with the 64-byte digest they require, sub-128-bit
parameter sets and `Fp^2` must fail, and the Release `0.5` `--pq` controls verify that shipped
32B `v6` (`Fp^3`) clears `>= 64b` QROM-Q1 while honestly failing `100b` QROM-Q1. -/
def security128GateCases : Array (String × Bool × Array String) :=
  security128GateCasesFor "IxVM-C" ixvmCGateInstance ++
  security128GateCasesFor "IxVM" ixvmGateInstance ++
  #[("PQ: fri-security --pq-self-test", true, #["--pq-self-test"])]

/-- Construct the full ordered command plan for the formal gate. -/
def buildPlan (cfg : EnvConfig) (formalTmp : FilePath) : Array Step := Id.run do
  -- Proving environment settings must not switch the baseline CLI to CUDA or
  -- poison its CPU-only witness generation. The hardware gate scopes them itself.
  let mut env : Array (String × Option String) := #[
    ("IX_CUDA", some "0"),
    ("AIUR_TRACE_ONLY_LOOKUPS", some "0")
  ]
  if let some compiledArt := cfg.compiledIxvmArtifact then
    env := setEnv env "IX_IXVM_COMPILED_ARTIFACT" (some compiledArt)
  let mut steps : Array Step := #[]
  let push (cmd : String) (args : Array String) (e : Array (String × Option String))
      (s : Array Step) : Array Step :=
    s.push (.exec cmd args e)

  unless cfg.skipBuild do
    steps := push "lake" #[
      "build", "ix", "fri-security", "ixvm_a/ixvm-a", "multiStark/stark-export",
      "formal-aiur-tests", "formal-aggregate-tests", "formal-checks",
      "aiur/grouping_example", "aiur/depth_example", "aiur/Aiur.Library.U8Facts",
      "aiur/u32_tests", "aiur/library_tests"
    ] env steps
    steps := push "cargo" #[
      "build", "--release", "--locked", "-p", "ixvm", "-p", "stark-verifier", "-p", "ix-prover",
      "--features", "parallel",
      "--bin", "ixvm-proof", "--bin", "stark-verifier", "--bin", "ix-prover",
      "--example", "claim_fixture"
    ] env steps

  -- 128-bit FRI security gate (positive Fp^3 profiles + sub-128-bit negative controls).
  steps := steps.push (.security128Gate env)

  let aiurArt := match cfg.aiurArtifact with
    | some path => path
    | none => (formalTmp / "ixvm.ixa").toString
  let recArt := match cfg.recursionArtifact with
    | some path => path
    | none => (formalTmp / "recursion.ixa").toString
  let aggrArt := match cfg.aggrArtifact with
    | some path => path
    | none => (formalTmp / "aggregate.ixa").toString

  -- Wave 1: independent codegen/Aiur unit/fixture checks and any missing `.ixa` exports.
  -- The IxVM and MultiStark modules are Lean source (`aiur⟦ … ⟧`). Only
  -- IxVM_A/IxVM_A/Source/KernelRoleSpec.lean is rendered, from IxCK's role specifications.
  let mut wave1 : Array (String × Array String × Array (String × Option String)) := #[
    (".lake/build/bin/ix", #["dev", "codegen", "--check"], env)
  ]
  unless cfg.skipAiurUnits do
    wave1 := wave1.push ("lake", #["env", "Aiur/.lake/build/bin/u32_tests"], env)
  wave1 := wave1 ++ #[
    ("lake", #["env", "Aiur/.lake/build/bin/library_tests",
      (formalTmp / "library.ixa").toString], env),
    ("lake", #["env", "Aiur/.lake/build/bin/grouping_example",
      "crates/aiur/tests/fixtures/grouping.ixa", "--check"], env),
    ("lake", #["env", "Aiur/.lake/build/bin/depth_example",
      "crates/aiur/tests/fixtures/depth.ixa", "--check"], env)
  ]
  if cfg.aiurArtifact.isNone then
    wave1 := wave1.push
      ("lake", #["env", "IxVM_A/.lake/build/bin/ixvm-a", "export-claim-trace", aiurArt], env)
  if cfg.recursionArtifact.isNone then
    wave1 := wave1.push
      ("lake", #["env", "MultiStark/.lake/build/bin/stark-export", "export-trace", recArt], env)
  if cfg.aggrArtifact.isNone then
    wave1 := wave1.push
      ("lake", #["env", "MultiStark/.lake/build/bin/stark-export", "export-trace", aggrArt, "--aggregate"], env)
  steps := steps.push (.parallel wave1)

  env := setEnv env "IX_AIUR_ARTIFACT" (some aiurArt)
  env := setEnv env "IX_AGGR_ARTIFACT" (some aggrArt)

  -- Wave 2: Aiur library check + independent fixture generation for IxVM, recursion, and aggregate.
  let libraryCheckStep : String × Array String × Array (String × Option String) :=
    if cfg.skipBuild then
      ("target/release/examples/library_check", #[(formalTmp / "library.ixa").toString], env)
    else
      ("cargo", #[
        "run", "--release", "--locked", "-p", "aiur", "--features", "stark,parallel",
        "--example", "library_check", "--", (formalTmp / "library.ixa").toString
      ], env)
  steps := steps.push (.parallel #[
    libraryCheckStep,
    ("lake", #["env", ".lake/build/bin/formal-aiur-tests",
      (formalTmp / "claims.ixt").toString], env),
    ("target/release/stark-verifier", #["fixture", (formalTmp / "inner").toString], env),
    (".lake/build/bin/formal-aggregate-tests", #[(formalTmp / "aggregation.ixt").toString], env)
  ])

  -- Wave 3: independent execution checks and range splitting across all three legs
  -- (default compiled IxVM-C check + isolated `--ixvm-a` regression check).
  let verdictEnv := env.push ("IX_AIUR_CIRCUIT_VERDICT", "1")
  steps := steps.push (.parallel #[
    ("target/release/ixvm-proof", #["test", aiurArt, (formalTmp / "claims.ixt").toString], env),
    (".lake/build/bin/ix", #["check", "vm", "--ixe", (formalTmp / "claims.ixt.ixe").toString, "Nat.add_comm"], verdictEnv),
    (".lake/build/bin/ix",
      #["check", "vm", "--backend", "ixvm-a", "--ixe", (formalTmp / "claims.ixt.ixe").toString, "Nat.add_comm"], verdictEnv),
    ("target/release/stark-verifier",
      #["ranges", (formalTmp / "inner" / "proof.bin").toString, (formalTmp / "ranges").toString, "1"], env),
    ("target/release/stark-verifier",
      #["test", recArt, (formalTmp / "inner" / "input.ixi").toString], env),
    ("target/release/stark-verifier",
      #["cases", aggrArt, (formalTmp / "aggregation.ixt").toString], env)
  ])

  -- Wave 4: range verification + independent recursion and aggregate STARK proofs.
  steps := steps.push (.parallel #[
    (".lake/build/bin/formal-checks", #["ranges", formalTmp.toString], env),
    ("target/release/stark-verifier",
      #["prove", recArt, (formalTmp / "inner" / "input.ixi").toString, (formalTmp / "outer").toString], env),
    ("target/release/stark-verifier",
      #["prove", aggrArt, (formalTmp / "aggregation.ixt.wrap.ixi").toString, (formalTmp / "aggregate").toString], env)
  ])

  -- Wave 5: independent STARK verifications of the recursion and aggregate proofs.
  steps := steps.push (.parallel #[
    ("target/release/stark-verifier",
      #["verify", recArt, (formalTmp / "outer" / "public.ixi").toString,
        (formalTmp / "outer" / "proof.bin").toString], env),
    ("target/release/stark-verifier",
      #["verify", recArt, (formalTmp / "outer" / "public.ixi").toString,
        (formalTmp / "outer" / "proof.bin").toString],
      setEnv env "AIUR_TRACE_ONLY_LOOKUPS" (some "1")),
    ("target/release/stark-verifier",
      #["verify", aggrArt, (formalTmp / "aggregate" / "public.ixi").toString,
        (formalTmp / "aggregate" / "proof.bin").toString], env)
  ])

  steps := steps.push (.proveAndVerify (formalTmp / "prove.log") env)

  let ixvmModeArgs : Array String := match cfg.compiledIxvmArtifact with
    | some compiledArt => #["--ixvm-artifact", compiledArt]
    | none => #["--ixvm-a", "--ixvm-artifact", aiurArt]
  let checkingArgs : Array String := match cfg.compiledIxvmArtifact with
    | some compiledArt => #["checking", formalTmp.toString, "--ixvm-artifact", compiledArt,
        "--ixvm-a-artifact", aiurArt]
    | none => #["checking", formalTmp.toString, "--ixvm-a", "--ixvm-artifact", aiurArt]
  let artifactArgs := ixvmModeArgs ++ #[
    "--recursion-artifact", recArt,
    "--aggregate-artifact", aggrArt
  ]
  -- The compiled release uses the committed aggregation-c verifier. Keep
  -- the dynamic artifact for the IxVM-A and independent verifier checks.
  let controllerArgs := if cfg.compiledIxvmArtifact.isSome then
      artifactArgs.push "--pinned-aggregation-c" else artifactArgs
  if cfg.testCuda then
    steps := push ".lake/build/bin/formal-checks"
      (#["controller", formalTmp.toString] ++ controllerArgs) env steps
    steps := push ".lake/build/bin/formal-checks" checkingArgs env steps
  else
    steps := steps.push (.parallel #[
      (".lake/build/bin/formal-checks",
        #["controller", formalTmp.toString] ++ controllerArgs, env),
      (".lake/build/bin/formal-checks", checkingArgs, env)
    ])

  -- Optional hardware gate: prove with CUDA and independently verify with CPU
  -- binaries. The separate target directory is the same one the CLI selects.
  let mut cudaCheckArgs : Array String := #["--cpu-only"]
  if cfg.testCuda then
    steps := push "cargo" #[
      "build", "--release", "--locked", "--target-dir", "target/formal-cuda",
      "-p", "ixvm", "-p", "stark-verifier", "-p", "ix-prover",
      "--features", "parallel,cuda",
      "--bin", "ixvm-proof", "--bin", "stark-verifier", "--bin", "ix-prover"
    ] env steps
    steps := push ".lake/build/bin/formal-checks"
      (#["controller", formalTmp.toString] ++ controllerArgs ++ #["--devices", cfg.cudaDevice])
      env steps
    cudaCheckArgs := #[]
  steps := push ".lake/build/bin/formal-checks"
    (#["cuda", formalTmp.toString] ++ artifactArgs ++ cudaCheckArgs) env steps
  return steps

def formatEnv (env : Array (String × Option String)) : String :=
  " ".intercalate <| env.toList.filterMap fun (k, v) =>
    v.map fun val => s!"{k}={val}"

def formatExec (cmd : String) (args : Array String) (env : Array (String × Option String)) : String :=
  let e := formatEnv env
  let argv := " ".intercalate (cmd :: args.toList)
  if e.isEmpty then argv else s!"{e} {argv}"

def formatStep : Step → String
  | .exec cmd args env => formatExec cmd args env
  | .parallel substeps =>
    let parts := substeps.toList.map fun (cmd, args, env) =>
      formatExec cmd args env
    s!"parallel [{"; ".intercalate parts}]"
  | .proveAndVerify log env =>
    let e := formatEnv env
    let verifyEnv := scrubVerifyEnv env
    let ve := formatEnv verifyEnv
    let veLookup := formatEnv (setEnv verifyEnv "AIUR_TRACE_ONLY_LOOKUPS" (some "1"))
    let vcArgs := " ".intercalate ("verify" :: (verifyArtifactArgs env false).toList)
    let vaArgs := " ".intercalate
      ("verify" :: "--backend" :: "ixvm-a" :: (verifyArtifactArgs env true).toList)
    s!"parallel [" ++
    s!"{e} .lake/build/bin/ix prove claim Nat.add_comm > {log}; " ++
    s!"{ve} .lake/build/bin/ix {vcArgs} <last-line>; " ++
    s!"{veLookup} .lake/build/bin/ix {vcArgs} <last-line> | " ++
    s!"{e} .lake/build/bin/ix prove claim --backend ixvm-a Nat.add_comm > {log}.ixvm-a; " ++
    s!"{ve} .lake/build/bin/ix {vaArgs} <last-line>]"
  | .security128Gate env =>
    let e := formatEnv env
    let base := s!".lake/build/bin/fri-security {ixvmCGateInstance} + {ixvmGateInstance} ({security128GateCases.size} cases)"
    if e.isEmpty then base else s!"{e} {base}"

/-- Remove entries under Lean's `sysroot` from a colon-separated `LD_LIBRARY_PATH`.
Running under an outer `lake env` prepends Lean's bundled `libLLVM` (built without
RTTI) to `LD_LIBRARY_PATH`, which breaks `bindgen`'s `dlopen` of the system
`libclang` when `lake build` or `cargo` builds `lean-ffi`. -/
def stripSysrootFromPath (sysroot : String) (ldPath : String) : Option String :=
  let prefixSlash := if sysroot.endsWith "/" then sysroot else sysroot ++ "/"
  let kept := (ldPath.splitOn ":").filter fun entry =>
    !entry.isEmpty && entry != sysroot && !entry.startsWith prefixSlash
  if kept.isEmpty then none else some (":".intercalate kept)

/-- Sanitize `LD_LIBRARY_PATH` for `lake` and `cargo` child processes. -/
def sanitizeEnvForCmd (sysroot : String) (cmd : String)
    (env : Array (String × Option String)) : IO (Array (String × Option String)) := do
  if cmd != "lake" && cmd != "cargo" then
    return env
  match ← IO.getEnv "LD_LIBRARY_PATH" with
  | none => return env
  | some ldPath =>
    let cleaned := stripSysrootFromPath sysroot ldPath
    if cleaned == some ldPath then return env
    else return setEnv env "LD_LIBRARY_PATH" cleaned

def runExec (cwd : FilePath) (sysroot : String) (cmd : String) (args : Array String)
    (env : Array (String × Option String)) : IO UInt32 := do
  let env ← sanitizeEnvForCmd sysroot cmd env
  let child ← IO.Process.spawn {
    cmd, args, cwd := some cwd, env
    stdout := .inherit, stderr := .inherit
  }
  let code ← child.wait
  unless code == 0 do
    IO.eprintln s!"[check-formal] command failed (exit {code}): {cmd} {" ".intercalate args.toList}"
  return code

def runProveAndVerify (cwd : FilePath) (sysroot : String) (proveLog : FilePath)
    (env : Array (String × Option String)) : IO UInt32 := do
  let verifyEnv := scrubVerifyEnv env
  let runIxvmC : IO UInt32 := do
    let child ← IO.Process.spawn {
      cmd := ".lake/build/bin/ix"
      args := #["prove", "claim", "Nat.add_comm"]
      cwd := some cwd
      env
      stdout := .piped
      stderr := .inherit
    }
    let out ← child.stdout.readToEnd
    let code ← child.wait
    IO.FS.writeFile proveLog out
    IO.print out
    (← IO.getStdout).flush
    unless code == 0 do
      IO.eprintln s!"[check-formal] command failed (exit {code}): .lake/build/bin/ix prove claim Nat.add_comm"
      return code
    let formalProof := lastLine out
    if formalProof.isEmpty then
      IO.eprintln s!"[check-formal] empty proof path in {proveLog}"
      return 1
    let verifyCArgs := #["verify"] ++ verifyArtifactArgs env false ++ #[formalProof]
    let t1 ← IO.asTask (prio := .dedicated)
      (runExec cwd sysroot ".lake/build/bin/ix" verifyCArgs verifyEnv)
    let t2 ← IO.asTask (prio := .dedicated)
      (runExec cwd sysroot ".lake/build/bin/ix" verifyCArgs
        (setEnv verifyEnv "AIUR_TRACE_ONLY_LOOKUPS" (some "1")))
    let rc1 ← IO.ofExcept (← IO.wait t1)
    let rc2 ← IO.ofExcept (← IO.wait t2)
    if rc1 != 0 then return rc1
    return rc2
  -- Isolated Aiur-authored IxVM-A regression leg (`--backend ixvm-a`).
  -- Both legs share only the content-addressed store and pid-scoped atomic
  -- shard-proof index writes; key-pin acceptance checks run in
  -- `formal-checks controller` (`Tests/FormalChecks/Controller.lean`).
  let runIxvmA : IO UInt32 := do
    let ixvmALog := FilePath.mk s!"{proveLog}.ixvm-a"
    let ixvmAChild ← IO.Process.spawn {
      cmd := ".lake/build/bin/ix"
      args := #["prove", "claim", "--backend", "ixvm-a", "Nat.add_comm"]
      cwd := some cwd
      env
      stdout := .piped
      stderr := .inherit
    }
    let ixvmAOut ← ixvmAChild.stdout.readToEnd
    let ixvmACode ← ixvmAChild.wait
    IO.FS.writeFile ixvmALog ixvmAOut
    IO.print ixvmAOut
    (← IO.getStdout).flush
    unless ixvmACode == 0 do
      IO.eprintln s!"[check-formal] command failed (exit {ixvmACode}): .lake/build/bin/ix prove claim --backend ixvm-a Nat.add_comm"
      return ixvmACode
    let ixvmAProof := lastLine ixvmAOut
    if ixvmAProof.isEmpty then
      IO.eprintln s!"[check-formal] empty IxVM-A proof path in {ixvmALog}"
      return 1
    let verifyAArgs := #["verify", "--backend", "ixvm-a"] ++ verifyArtifactArgs env true ++ #[ixvmAProof]
    runExec cwd sysroot ".lake/build/bin/ix" verifyAArgs verifyEnv
  let tC ← IO.asTask (prio := .dedicated) runIxvmC
  let tA ← IO.asTask (prio := .dedicated) runIxvmA
  let rcC ← IO.ofExcept (← IO.wait tC)
  let rcA ← IO.ofExcept (← IO.wait tA)
  if rcC != 0 then return rcC
  return rcA

/-- Run the self-tested 128-bit `fri-security` gate (verifying first that `ixvmCGateInstance`
(`ixvm-c`) and `ixvmGateInstance` (`ixvm`) match the pinned digests in `tools/formal-aiur.keys` and
their proved Release `0.5` shape ceilings, then running the positive `Fp^3` profiles and sub-128-bit
negative controls). -/
def runSecurity128Gate (cwd : FilePath) (sysroot : String)
    (env : Array (String × Option String)) : IO UInt32 := do
  match ← checkIxvmGateFixturePin cwd with
  | .error e =>
    IO.eprintln s!"[check-formal:128b] PIN MISMATCH: {e}"
    return 1
  | .ok () => pure ()
  match ← checkIxvmShapeCeilings cwd with
  | .error e =>
    IO.eprintln s!"[check-formal:shapes] CEILING MISMATCH: {e}"
    return 1
  | .ok () => pure ()
  let binPath := cwd / ".lake" / "build" / "bin" / "fri-security"
  let useBin ← binPath.pathExists
  let (cmd, baseArgs) :=
    if useBin then (binPath.toString, #[])
    else ("lake", #["exe", "fri-security"])
  let env ← sanitizeEnvForCmd sysroot cmd env
  let tasks ← security128GateCases.mapM fun (label, expectPass, cliArgs) => do
    let t ← IO.asTask (prio := .dedicated) (IO.Process.output {
      cmd, args := baseArgs ++ cliArgs, cwd := some cwd, env
    })
    pure (label, expectPass, t)
  let mut firstFail := false
  for (label, expectPass, task) in tasks do
    let out ← IO.ofExcept (← IO.wait task)
    if !firstFail then
      let passed := out.exitCode == 0
      if passed != expectPass then
        let want := if expectPass then "PASS (exit 0)" else "FAIL (non-zero exit)"
        IO.eprintln s!"[check-formal:128b] MISMATCH for '{label}': expected {want}, got exit {out.exitCode}"
        if !out.stdout.isEmpty then IO.eprintln out.stdout
        if !out.stderr.isEmpty then IO.eprintln out.stderr
        firstFail := true
  if firstFail then
    return 1
  IO.println s!"[check-formal:128b] OK: {security128GateCases.size} 128-bit fri-security gate controls passed."
  return 0

/-- Run the non-vacuity witness & live `ixvm-c` pin hygiene gate
(`Scripts/CheckNonVacuityWitnesses.lean`). Uses the active Lean toolchain binary directly so
it runs cleanly under both `lean --run` and `lake env lean --run`. -/
def runNonVacuityWitnessGate (cwd : FilePath) (sysroot : String)
    (extraArgs : Array String := #[]) : IO UInt32 := do
  let sysrootLean := FilePath.mk sysroot / "bin" / "lean"
  let leanCmd := if ← sysrootLean.pathExists then sysrootLean.toString else "lean"
  let scriptPath := cwd / "Scripts" / "CheckNonVacuityWitnesses.lean"
  let child ← IO.Process.spawn {
    cmd := leanCmd
    args := #["--run", scriptPath.toString] ++ extraArgs
    cwd := some cwd
    stdout := .inherit
    stderr := .inherit
  }
  let code ← child.wait
  unless code == 0 do
    IO.eprintln s!"[check-formal:non-vacuity] CheckNonVacuityWitnesses failed with exit code {code}"
  return code

def runStep (cwd : FilePath) (sysroot : String) : Step → IO UInt32
  | .exec cmd args env => runExec cwd sysroot cmd args env
  | .parallel substeps => do
    let tasks ← substeps.mapM fun (cmd, args, env) =>
      IO.asTask (prio := .dedicated) (runExec cwd sysroot cmd args env)
    let mut firstErr : UInt32 := 0
    for task in tasks do
      let code ← IO.ofExcept (← IO.wait task)
      if code != 0 && firstErr == 0 then firstErr := code
    return firstErr
  | .proveAndVerify proveLog env => runProveAndVerify cwd sysroot proveLog env
  | .security128Gate env => runSecurity128Gate cwd sysroot env

def prepareWorkDir (repoRoot : FilePath) (cfg : EnvConfig) : IO (FilePath × Bool) := do
  if let some outDir := cfg.outputDir then
    let p : FilePath := outDir
    let resolved := if p.isAbsolute then p else repoRoot / p
    IO.FS.createDirAll resolved
    return (← IO.FS.realPath resolved, false)
  else if cfg.testCuda then
    let lakeDir := repoRoot / ".lake"
    IO.FS.createDirAll lakeDir
    let dir ← freshDir lakeDir "formal-cuda-check."
    return (← IO.FS.realPath dir, false)
  else
    let tmpBase : FilePath := (← getNonEmptyEnv "TMPDIR").getD "/tmp"
    let dir ← freshDir tmpBase "formal-check."
    return (← IO.FS.realPath dir, true)

def ensure (cond : Bool) (msg : String) : IO Unit :=
  unless cond do throw <| IO.userError msg

def selfTest : IO Unit := do
  ensure ((parseArgs []).toOption == some .run) "default mode"
  ensure ((parseArgs ["--dry-run"]).toOption == some .dryRun) "dry-run mode"
  ensure ((parseArgs ["--self-test"]).toOption == some .selfTest) "self-test mode"
  ensure ((parseArgs ["--security-128-gate"]).toOption == some .security128Gate) "security-128-gate mode"
  ensure ((parseArgs ["--non-vacuity-gate"]).toOption == some .nonVacuityGate) "non-vacuity-gate mode"
  ensure ((parseArgs ["--help"]).toOption == some .help) "help mode"
  ensure ((parseArgs ["--bogus"]).toOption.isNone) "reject unknown flag"
  ensure (lastLine "line1\n/tmp/proof.bin\n" == "/tmp/proof.bin") "lastLine trailing newline"
  ensure (lastLine "line1\n/tmp/proof.bin" == "/tmp/proof.bin") "lastLine no newline"
  ensure (lastLine "line1\r\n/tmp/proof.bin\r\n" == "/tmp/proof.bin") "lastLine CRLF"
  let e0 := setEnv #[("IX_CUDA", some "0"), ("AIUR_TRACE_ONLY_LOOKUPS", some "0")]
    "AIUR_TRACE_ONLY_LOOKUPS" (some "1")
  ensure (e0.size == 2 && e0[1]! == ("AIUR_TRACE_ONLY_LOOKUPS", some "1")) "setEnv replaces in place"
  let scrubbed := scrubVerifyEnv #[
    ("IX_CUDA", some "0"),
    ("IX_IXVM_COMPILED_ARTIFACT", some "/a/ixvm-c.ixa"),
    ("IX_AIUR_ARTIFACT", some "/a/ixvm.ixa"),
    ("IX_AGGR_ARTIFACT", some "/a/aggr.ixa")
  ]
  ensure (getEnvVal scrubbed "IX_CUDA" == some "0") "scrubVerifyEnv keeps IX_CUDA"
  ensure (verifyForbiddenEnvVars.size == 22 && verifyForbiddenEnvVars.all fun k =>
      scrubbed.any fun (ek, ev) => ek == k && ev.isNone)
    "scrubVerifyEnv unsets all 22 forbidden verification env vars"
  let sampleArtEnv : Array (String × Option String) := #[
    ("IX_IXVM_COMPILED_ARTIFACT", some "/a/ixvm-c.ixa"),
    ("IX_AIUR_ARTIFACT", some "/a/ixvm.ixa")
  ]
  ensure (verifyArtifactArgs sampleArtEnv false == #["--ixvm-compiled", "/a/ixvm-c.ixa"])
    "verifyArtifactArgs emits --ixvm-compiled for default IxVM-C"
  ensure (verifyArtifactArgs sampleArtEnv true == #["--aiur-artifact", "/a/ixvm.ixa"])
    "verifyArtifactArgs emits --aiur-artifact for --backend ixvm-a"
  let cpuPlan := buildPlan {} "/tmp/formal"
  let cudaPlan := buildPlan { testCuda := true, cudaDevice := "2" } "/tmp/formal"
  let reusePlan := buildPlan {
    aiurArtifact := some "/a/ixvm.ixa"
    recursionArtifact := some "/a/rec.ixa"
    aggrArtifact := some "/a/aggr.ixa"
  } "/tmp/formal"
  let partialReusePlan := buildPlan {
    aiurArtifact := some "/a/ixvm.ixa"
    recursionArtifact := some "/a/rec.ixa"
  } "/tmp/formal"
  let skipPlan := buildPlan { skipBuild := true, skipAiurUnits := true } "/tmp/formal"
  let compiledPlan := buildPlan { compiledIxvmArtifact := some "/a/ixvm-c.ixa" } "/tmp/formal"
  let countSubsteps (plan : Array Step) : Nat :=
    plan.foldl (init := 0) fun acc s =>
      acc + match s with
      | .parallel substeps => substeps.size
      | _ => 1
  let hasSubcmd (plan : Array Step) (pred : String → Array String → Bool) : Bool :=
    plan.any fun
      | .exec cmd args _ => pred cmd args
      | .parallel substeps => substeps.any fun (cmd, args, _) => pred cmd args
      | .proveAndVerify .. => false
      | .security128Gate .. => false
  let hasEnv (plan : Array Step) (k v : String) : Bool :=
    plan.any fun
      | .exec _ _ env => env.any fun (ek, ev) => ek == k && ev == some v
      | .parallel substeps => substeps.any fun (_, _, env) =>
          env.any fun (ek, ev) => ek == k && ev == some v
      | .proveAndVerify _ env => env.any fun (ek, ev) => ek == k && ev == some v
      | .security128Gate env => env.any fun (ek, ev) => ek == k && ev == some v
  let hasSecurity128Gate (plan : Array Step) : Bool :=
    plan.any fun
      | .security128Gate .. => true
      | _ => false
  ensure (cpuPlan.size == 11) s!"unexpected cpu plan length {cpuPlan.size}"
  ensure (countSubsteps cpuPlan == 31) s!"unexpected cpu substep count {countSubsteps cpuPlan}"
  let cpuParallelControllerChecking := cpuPlan.any fun
    | .parallel substeps =>
      substeps.any (fun (cmd, args, _) => cmd == ".lake/build/bin/formal-checks" && args.contains "controller") &&
      substeps.any (fun (cmd, args, _) => cmd == ".lake/build/bin/formal-checks" && args.contains "checking")
    | _ => false
  ensure cpuParallelControllerChecking "cpu plan runs controller and checking in parallel"
  ensure (compiledPlan.size == cpuPlan.size && countSubsteps compiledPlan == countSubsteps cpuPlan)
    "compiledIxvmArtifact preserves plan shape"
  ensure (hasEnv compiledPlan "IX_IXVM_COMPILED_ARTIFACT" "/a/ixvm-c.ixa")
    "compiledIxvmArtifact propagates IX_IXVM_COMPILED_ARTIFACT into child env"
  ensure (hasSubcmd compiledPlan fun cmd args =>
      cmd == ".lake/build/bin/formal-checks" && args.contains "controller" &&
      args.contains "/a/ixvm-c.ixa" && args.contains "--pinned-aggregation-c" && !args.contains "--ixvm-a")
    "compiledIxvmArtifact runs controller on default compiled IxVM-C"
  ensure (hasSubcmd compiledPlan fun cmd args =>
      cmd == ".lake/build/bin/formal-checks" && args.contains "checking" &&
      args.contains "/a/ixvm-c.ixa" && args.contains "--ixvm-a-artifact" && !args.contains "--ixvm-a")
    "compiledIxvmArtifact runs checking on compiled IxVM-C with --ixvm-a-artifact"
  ensure (hasSubcmd compiledPlan fun cmd args =>
      cmd == ".lake/build/bin/formal-checks" && args.contains "cuda" &&
      args.contains "/a/ixvm-c.ixa" && !args.contains "--pinned-aggregation-c" && !args.contains "--ixvm-a")
    "compiledIxvmArtifact runs cuda parity on default compiled IxVM-C"
  ensure (hasSubcmd cpuPlan fun cmd args =>
      cmd == ".lake/build/bin/formal-checks" && args.contains "controller" && args.contains "--ixvm-a" &&
      !args.contains "--pinned-aggregation-c")
    "default plan without compiledIxvmArtifact passes --ixvm-a to controller"
  ensure (hasSubcmd cpuPlan fun cmd args =>
      cmd == ".lake/build/bin/formal-checks" && args.contains "cuda" && args.contains "--ixvm-a")
    "default plan without compiledIxvmArtifact passes --ixvm-a to cuda"
  ensure (hasSubcmd cpuPlan fun cmd args =>
      cmd == ".lake/build/bin/ix" && args.contains "--backend" && args.contains "ixvm-a")
    "cpu plan preserves isolated --backend ixvm-a check"
  ensure (hasSecurity128Gate cpuPlan) "cpu plan runs 128-bit fri-security gate"
  ensure (hasSecurity128Gate skipPlan) "skipBuild plan still runs 128-bit fri-security gate"
  ensure (hasSubcmd cpuPlan fun cmd args =>
      cmd == ".lake/build/bin/formal-checks" && args.contains "checking")
    "cpu plan runs formal-checks checking gate"
  ensure (cudaPlan.size == cpuPlan.size + 3 && countSubsteps cudaPlan == countSubsteps cpuPlan + 2)
    "cuda runs controller/checking sequentially and adds build + device controller"
  ensure (reusePlan.size == cpuPlan.size && countSubsteps reusePlan == countSubsteps cpuPlan - 3)
    "full artifact reuse skips 3 exports"
  ensure (partialReusePlan.size == cpuPlan.size &&
      countSubsteps partialReusePlan == countSubsteps cpuPlan - 2)
    "partial artifact reuse skips 2 exports"
  ensure (skipPlan.size == cpuPlan.size - 2 &&
      countSubsteps skipPlan == countSubsteps cpuPlan - 3)
    "skipBuild + skipAiurUnits drops 2 build steps and u32_tests"
  ensure (hasSubcmd cpuPlan fun cmd args => cmd == "cargo" && args.contains "library_check")
    "default cpu plan invokes library_check via cargo run"
  ensure (hasSubcmd skipPlan fun cmd _ => cmd == "target/release/examples/library_check")
    "skipBuild invokes target/release/examples/library_check directly"
  ensure (!(hasSubcmd skipPlan fun cmd _ => cmd == "cargo"))
    "skipBuild never invokes cargo"
  let hasCpuOnly := cpuPlan.any fun
    | .exec ".lake/build/bin/formal-checks" args _ => args.contains "--cpu-only"
    | _ => false
  let cudaHasDevice := cudaPlan.any fun
    | .exec ".lake/build/bin/formal-checks" args _ => args.contains "--devices" && args.contains "2"
    | _ => false
  ensure hasCpuOnly "cpu plan runs cuda gate with --cpu-only"
  ensure cudaHasDevice "cuda plan runs controller with requested device"
  ensure (stripSysrootFromPath "/opt/lean" "/opt/lean/lib/lean:/opt/lean/lib:/usr/local/lib" ==
    some "/usr/local/lib") "stripSysrootFromPath removes lean sysroot entries"
  ensure (stripSysrootFromPath "/opt/lean" "/opt/lean/lib/lean:/opt/lean/lib" == none)
    "stripSysrootFromPath unsets empty LD_LIBRARY_PATH"
  -- IX-20 unit & negative controls for artifact_blake3 pin checking (`ixvm-a` and `ixvm-c`).
  let sampleKeys := "# comment\nparameters log_blowup 2 num_queries 128\nixvm-a " ++
    "5d099cadc8e74f2d687e99ef97d28eaa2a69ec2de2600c34a2c121e6d787c43e " ++
    "49069013194a6f0ef0a14ca0840a2ca356dd43adb9a4abd822d1911716ee590b 0\nixvm-c " ++
    "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa " ++
    "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb 0\n"
  let sampleGoodJson :=
    "{\"artifact_blake3\":\"5d099cadc8e74f2d687e99ef97d28eaa2a69ec2de2600c34a2c121e6d787c43e\"}"
  let sampleStaleJson :=
    "{\"artifact_blake3\":\"e9021411a98be959540bcb027c08cc1ca5e74ca42654a79de2191615f5e4f026\"}"
  ensure ((parsePinnedProgramDigest sampleKeys "ixvm-a").toOption ==
    some "5d099cadc8e74f2d687e99ef97d28eaa2a69ec2de2600c34a2c121e6d787c43e")
    "parsePinnedProgramDigest extracts ixvm-a artifact_blake3"
  ensure ((parsePinnedProgramDigest sampleKeys "ixvm-c").toOption ==
    some "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa")
    "parsePinnedProgramDigest extracts ixvm-c artifact_blake3"
  ensure ((parseFixtureArtifactDigest sampleGoodJson).toOption ==
    (parsePinnedProgramDigest sampleKeys "ixvm-a").toOption)
    "matching fixture digest equals pinned ixvm-a digest"
  ensure ((parseFixtureArtifactDigest sampleStaleJson).toOption !=
    (parsePinnedProgramDigest sampleKeys "ixvm-a").toOption)
    "stale fixture digest mismatches pinned ixvm-a digest"
  -- IX-51 unit & negative controls for closure-manifest root completeness.
  let sampleManifest :=
    "import IxCK.Kernel.Audit.ClosureManifest\nimport Foo.Audit\ndef roots : Array Lean.Name := #[\n  ``Foo.bar,\n  ``Foo.baz\n]\n"
  let sampleAuditOk :=
    "/-- #check @Foo.ignoredInDoc -/\n-- #check @Foo.ignoredInLine\n#guard_msgs in\n#check @Foo.bar\n#check Foo.baz\n"
  let sampleAuditMissing := sampleAuditOk ++ "#check @Foo.qux\n"
  ensure ((checkManifestAuditCompleteness "test-ok" sampleManifest #[("Foo.Audit", sampleAuditOk)]).toOption == some 2)
    "checkManifestAuditCompleteness accepts exact match and ignores comments"
  ensure ((checkManifestAuditCompleteness "test-miss" sampleManifest #[("Foo.Audit", sampleAuditMissing)]).toOption.isNone)
    "checkManifestAuditCompleteness rejects missing audit #check constant"
  let sampleManifestExtra :=
    "import IxCK.Kernel.Audit.ClosureManifest\nimport Foo.Audit\ndef roots : Array Lean.Name := #[\n  ``Foo.bar,\n  ``Foo.baz,\n  ``Foo.stale\n]\n"
  ensure ((checkManifestAuditCompleteness "test-extra" sampleManifestExtra #[("Foo.Audit", sampleAuditOk)]).toOption.isNone)
    "checkManifestAuditCompleteness rejects stale extra root"
  -- Release 0.5 axiom-manifest completeness unit & negative controls.
  let sampleAxiomManifest :=
    "import IxCK.Kernel.Audit.Axioms\nimport IxCK.Kernel.Audit.ClosureManifest\nimport Bar.Audit\ndef roots : Array Lean.Name := #[\n  ``Bar.thm1,\n  ``Bar.thm2,\n  ``Bar.extra\n]\n"
  let sampleAxiomAuditOk :=
    "/-- #print axioms Bar.ignored -/\n#print axioms Bar.thm1\n#print axioms Bar.thm2\n"
  let sampleAxiomAuditMiss := sampleAxiomAuditOk ++ "#print axioms Bar.thm3\n"
  ensure ((checkAxiomManifestCompleteness "ax-ok" sampleAxiomManifest #[("Bar.Audit", sampleAxiomAuditOk)]).toOption == some (2, 3))
    "checkAxiomManifestCompleteness accepts superset of audited #print axioms constants"
  ensure ((checkAxiomManifestCompleteness "ax-miss" sampleAxiomManifest #[("Bar.Audit", sampleAxiomAuditMiss)]).toOption.isNone)
    "checkAxiomManifestCompleteness rejects missing #print axioms constant"
  -- IxCCAiur fixture-manifest root parity unit & negative controls.
  let sampleFixManifest :=
    "def roots : Array Lean.Name := #[\n  ``Bar.thm1,\n  ``Bar.thm2\n]\n" ++
    "def pinnedDigest : String := \"" ++ String.ofList (List.replicate 64 'a') ++ "\"\n"
  let sampleFixOk := "# definitional closure of Bar.thm1, Bar.thm2\n# constants 2\n"
  let sampleFixDrift := "# definitional closure of Bar.thm1\n# constants 1\n"
  let sampleFixDup :=
    "def roots : Array Lean.Name := #[\n  ``Bar.thm1,\n  ``Bar.thm1\n]\n" ++
    "def pinnedDigest : String := \"" ++ String.ofList (List.replicate 64 'a') ++ "\"\n"
  ensure ((checkFixtureManifestRoots "fix-ok" sampleFixManifest sampleFixOk).toOption == some 2)
    "checkFixtureManifestRoots accepts exact root parity with valid pinnedDigest"
  ensure ((checkFixtureManifestRoots "fix-drift" sampleFixManifest sampleFixDrift).toOption.isNone)
    "checkFixtureManifestRoots rejects drifted fixture header roots"
  ensure ((checkFixtureManifestRoots "fix-dup" sampleFixDup sampleFixOk).toOption.isNone)
    "checkFixtureManifestRoots rejects duplicate roots"
  -- Release 0.5 shape-ceiling parser & negative controls (full-cap `2^30` `maxZ` & `cosetBound`).
  let sampleAuditShape :=
    "abbrev TinyShape (sys : System Goldilocks Digest) (B : Bounds) : Prop :=\n  InnerV6ShapeBounds sys B 4 2 16 10 4294967296 34359738368 64 2048 8\n"
  let sampleFixtureJson :=
    "{\"cap\":0,\"commit_pow\":0,\"log_blowup\":2,\"log_final_poly_len\":0,\"max_log_arity\":1,\"num_queries\":128,\"query_pow\":20,\"circuits\":[{\"group\":1,\"height\":16,\"lookups\":2,\"main\":8,\"max_degree\":2,\"max_lookup_width\":8,\"pre\":0,\"stage2\":6,\"zeros\":3}]}"
  match parseInnerV6ShapeCeiling sampleAuditShape "TinyShape" with
  | .ok c =>
    ensure ((checkFixtureAgainstCeiling "tiny-ok" sampleFixtureJson c 1 0 0).toOption.isSome)
      "checkFixtureAgainstCeiling accepts fixture within ceiling"
    ensure ((checkFixtureAgainstCeiling "tiny-over-circs" sampleFixtureJson { c with maxCircs := 0 } 1 0 0).toOption.isNone)
      "checkFixtureAgainstCeiling rejects circuit count exceeding ceiling"
    ensure ((checkFixtureAgainstCeiling "tiny-undercheck-z" sampleFixtureJson { c with maxZ := 256 } 1 0 0).toOption.isNone)
      "checkFixtureAgainstCeiling rejects fixture-height-only maxZ under-check"
    let badLfpFixture := sampleFixtureJson.replace "\"log_final_poly_len\":0" "\"log_final_poly_len\":1"
    ensure ((checkFixtureAgainstCeiling "tiny-bad-lfp" badLfpFixture c 1 0 0).toOption.isNone)
      "checkFixtureAgainstCeiling rejects non-zero log_final_poly_len"
    let weakFixture := sampleFixtureJson.replace "\"num_queries\":128" "\"num_queries\":100"
    ensure ((checkFixtureAgainstCeiling "tiny-weak-q" weakFixture c 1 0 0).toOption.isNone)
      "checkFixtureAgainstCeiling rejects num_queries below 128"
  | .error e => throw <| IO.userError s!"parseInnerV6ShapeCeiling self-test failed: {e}"
  let repoRoot ← findRepoRoot (← IO.currentDir)
  match ← checkClosureManifestRoots repoRoot with
  | .ok () => pure ()
  | .error e => throw <| IO.userError s!"closure manifest root completeness failed: {e}"
  let sysroot := (← Lean.findSysroot).toString
  let gateRc ← runSecurity128Gate repoRoot sysroot #[]
  ensure (gateRc == 0) s!"128-bit fri-security gate failed with exit code {gateRc}"
  let nwRc ← runNonVacuityWitnessGate repoRoot sysroot #[]
  ensure (nwRc == 0) s!"non-vacuity witness & live pin hygiene gate failed with exit code {nwRc}"
  IO.println "CheckFormal self-tests passed."

end CheckFormal

def main (args : List String) : IO UInt32 := do
  match CheckFormal.parseArgs args with
  | .error e =>
    IO.eprintln s!"error: {e}\n{CheckFormal.usage}"
    return 2
  | .ok .help =>
    IO.println CheckFormal.usage
    return 0
  | .ok .selfTest =>
    CheckFormal.selfTest
    return 0
  | .ok .security128Gate =>
    let repoRoot ← CheckFormal.findRepoRoot (← IO.currentDir)
    let sysroot := (← Lean.findSysroot).toString
    CheckFormal.runSecurity128Gate repoRoot sysroot #[]
  | .ok .nonVacuityGate =>
    let repoRoot ← CheckFormal.findRepoRoot (← IO.currentDir)
    let sysroot := (← Lean.findSysroot).toString
    CheckFormal.runNonVacuityWitnessGate repoRoot sysroot #[]
  | .ok .dryRun =>
    let repoRoot ← CheckFormal.findRepoRoot (← IO.currentDir)
    let cfg ← CheckFormal.readEnvConfig
    let formalTmp : System.FilePath :=
      match cfg.outputDir with
      | some d =>
        let p : System.FilePath := d
        if p.isAbsolute then p else repoRoot / p
      | none =>
        if cfg.testCuda then repoRoot / ".lake" / "formal-cuda-check.DRYRUN"
        else "/tmp/formal-check.DRYRUN"
    let steps := CheckFormal.buildPlan cfg formalTmp
    IO.println s!"[check-formal dry-run] cwd={repoRoot} tmp={formalTmp} cuda={cfg.testCuda} steps={steps.size}"
    for (step, idx) in steps.zipIdx do
      IO.println s!"{idx + 1}. {CheckFormal.formatStep step}"
    return 0
  | .ok .run =>
    let repoRoot ← CheckFormal.findRepoRoot (← IO.currentDir)
    match ← CheckFormal.checkClosureManifestRoots repoRoot with
    | .ok () => pure ()
    | .error e =>
      IO.eprintln s!"[check-formal:manifests] ERROR: {e}"
      return 1
    let sysroot := (← Lean.findSysroot).toString
    let nwRc ← CheckFormal.runNonVacuityWitnessGate repoRoot sysroot #[]
    unless nwRc == 0 do
      return nwRc
    let cfg ← CheckFormal.readEnvConfig
    let (formalTmp, cleanup) ← CheckFormal.prepareWorkDir repoRoot cfg
    let steps := CheckFormal.buildPlan cfg formalTmp
    let removeTmp : IO Unit := do
      if cleanup then
        try IO.FS.removeDirAll formalTmp catch _ => pure ()
    try
      for step in steps do
        let code ← CheckFormal.runStep repoRoot sysroot step
        unless code == 0 do
          removeTmp
          return code
      removeTmp
      return 0
    catch e =>
      removeTmp
      throw e
