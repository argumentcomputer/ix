import Lean.CoreM
import Lean.Replay

/-! # Full-Closure & Sharded Certificate Kernel Replay (`Scripts/KernelReplay.lean`)

Re-checks with Lean's kernel every declaration of every project module in the
import closure of the given roots, AND verifies sharded `.olean` certificate
trees in `.lake/ix-link-certs/`, `.lake/fixed-root-certs/`,
`.lake/ixvmc-chain-certs/`, and `.lake/frontend-chain-certs/`.

In addition to kernel type-checking (`env.toKernelEnv.replay newConstants`),
certificate shard replay (`--certs`, `--check-manifest`, `--strict-axioms`, and
`--self-test`) enforces strict TCB axiom hygiene:
- zero custom axioms declared inside any certificate shard;
- zero `sorryAx` references anywhere in the declaration dependency closure;
- zero `Lean.ofReduceBool` / `Lean.trustCompiler` (`native_decide`) references;
- every reachable axiom strictly `⊆ [propext, Classical.choice, Quot.sound]`.

Usage (from the workspace root, inside `lake env`):

  lean --run Scripts/KernelReplay.lean [--jobs N] [--batch N] [--include-deps] [--hash-oleans]
      [--strict-axioms] [--tree DIR:PREFIX]... [--list] [--self PATH] ROOT...
  lean --run Scripts/KernelReplay.lean --certs [--require-all-certs] [--cert-tree NAME:DIR:PREFIX]...
  lean --run Scripts/KernelReplay.lean --check-manifest MANIFEST_PATH
  lean --run Scripts/KernelReplay.lean --self-test
  lean --run Scripts/KernelReplay.lean --worker MODULE...

Manifest format (`--check-manifest`):
  Non-empty, non-`#` lines of either:
    `<tree> <module> <sha256_hex> <olean_path>`
  or
    `<tree> <module> <sha256_hex>`
-/

open Lean

namespace KernelReplay

/-- Root components of modules that belong to the toolchain or to third-party
dependencies, which the gate does not replay unless `--include-deps` is given. -/
def dependencyRoots : List String :=
  ["Init", "Std", "Lean", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets",
   "Plausible", "ImportGraph", "LeanSearchClient"]

def isDependency (m : Name) : Bool :=
  dependencyRoots.contains m.getRoot.toString

/-- Standard Lean foundations allowed in verified certificate shards. -/
def allowedCertAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

/-- Explicit TCB-violation axioms always rejected with a named diagnostic. -/
def isForbiddenSorryOrNative (n : Name) : Option String :=
  if n == `sorryAx then
    some "forbidden sorryAx reference"
  else if n == `Lean.ofReduceBool || n == `Lean.trustCompiler then
    some s!"forbidden native_decide compiler-trust axiom '{n}'"
  else
    none

/-- Descriptor for a sharded `.lake/*-certs/` certificate tree. -/
structure CertShardTree where
  name : String
  dir : System.FilePath
  prefixMod : Name
  deriving BEq, Repr

/-- The four canonical sharded `.lake/*-certs/` certificate directories. -/
def defaultCertShardTrees : Array CertShardTree := #[
  { name := "ix-link-certs",        dir := ".lake/ix-link-certs",        prefixMod := `IxLinkCerts },
  { name := "fixed-root-certs",     dir := ".lake/fixed-root-certs",     prefixMod := `IxFixedRootCerts },
  { name := "ixvmc-chain-certs",    dir := ".lake/ixvmc-chain-certs",    prefixMod := `IxvmCChainCerts },
  { name := "frontend-chain-certs", dir := ".lake/frontend-chain-certs", prefixMod := `FrontendChainCerts }
]

/-! ## Strict Axiom & `sorryAx` / `native_decide` Hygiene Scanner -/

private def usedConstsOfInfo (ci : ConstantInfo) : Array Name :=
  let s0 := ci.type.getUsedConstants
  match ci with
  | .defnInfo v   => s0 ++ v.value.getUsedConstants
  | .thmInfo v    => s0 ++ v.value.getUsedConstants
  | .opaqueInfo v => s0 ++ v.value.getUsedConstants
  | _             => s0

/-- Verify that every declaration in `newConstants` introduces zero custom axioms
and transitively depends ONLY on `[propext, Classical.choice, Quot.sound]`
(explicitly rejecting `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, and
any non-standard axiom). -/
def checkStrictCertAxioms (kEnv : Kernel.Environment)
    (newConstants : Std.HashMap Name ConstantInfo) : Except String Unit := Id.run do
  let mut visited : NameSet := {}
  let mut todo : List Name := []
  for (name, ci) in newConstants.toList do
    if let .axiomInfo _ := ci then
      return .error s!"certificate shard declares forbidden axiom '{name}'"
    if !visited.contains name then
      visited := visited.insert name
      for dep in usedConstsOfInfo ci do
        if !visited.contains dep then
          todo := dep :: todo
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if visited.contains n then continue
      visited := visited.insert n
      if let some reason := isForbiddenSorryOrNative n then
        return .error reason
      match kEnv.find? n with
      | some (.axiomInfo _) =>
        if !allowedCertAxioms.contains n then
          return .error s!"certificate shard depends on non-standard axiom '{n}'"
      | some ci =>
        for dep in usedConstsOfInfo ci do
          if !visited.contains dep then
            todo := dep :: todo
      | none =>
        -- Unknown constant should never pass kernel replay, fail closed anyway.
        return .error s!"unresolved constant '{n}' during axiom hygiene scan"
  return .ok ()

/-! ## Core Kernel Replay (`replayOne` and `replayOLeanFile`) -/

/-- Replay an `.olean` file directly by path, returning the number of replayed
constants. When `strictAxioms = true`, enforces `checkStrictCertAxioms`. -/
unsafe def replayOLeanFile (mFile : System.FilePath) (label : String)
    (strictAxioms : Bool := false) : IO Nat := do
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file '{mFile}' of module {label} does not exist"
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  if h : parts.size = 0 then throw <| IO.userError s!"failed to read module data of {label}" else
  let (mod, _) := parts[0]
  let (_, s) ← importModulesCore mod.imports |>.run
  let env ← finalizeImport s mod.imports {} 0 false false (isModule := true)
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  for name in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
    newConstants := newConstants.insert name ci
  let n := newConstants.size
  let kEnv ← env.toKernelEnv.replay newConstants
  if strictAxioms then
    match checkStrictCertAxioms kEnv newConstants with
    | .ok () => pure ()
    | .error err =>
      env.freeRegions
      throw <| IO.userError s!"axiom hygiene failed for {label}: {err}"
  env.freeRegions
  return n

/-- The toolchain's `replayFromImports`, returning the number of constants replayed. -/
unsafe def replayOne (module : Name) (strictAxioms : Bool := false) : IO Nat := do
  let mFile ← findOLean module
  replayOLeanFile mFile module.toString strictAxioms

unsafe def worker (mods : List String) (strictAxioms : Bool := false) : IO UInt32 := do
  let mut bad := 0
  for a in mods do
    let t0 ← IO.monoMsNow
    try
      let n ← replayOne a.toName strictAxioms
      IO.println s!"REPLAY {a} OK consts={n} {(← IO.monoMsNow) - t0}ms"
    catch e =>
      bad := bad + 1
      let msg := (toString e).replace "\n" " "
      IO.println s!"REPLAY {a} FAIL {msg}"
    (← IO.getStdout).flush
  return if bad == 0 then 0 else 1

/-! ## Manifest Parsing, SHA-256 Verification & Sharded `.lake/*-certs/` Replay -/

private def isHex64 (s : String) : Bool :=
  s.length == 64 && s.toList.all fun c =>
    ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

private def sha256OfFile (path : System.FilePath) : IO (Except String String) := do
  unless ← path.pathExists do
    return .error s!"missing file '{path}'"
  let out ← IO.Process.output { cmd := "sha256sum", args := #["--", path.toString] }
  if out.exitCode != 0 then
    return .error s!"sha256sum failed on '{path}': {out.stderr.trimAscii.toString}"
  match out.stdout.trimAscii.toString.splitOn " " with
  | hex :: _ =>
    if isHex64 hex then return .ok hex.toLower
    else return .error s!"unexpected sha256sum output for '{path}': {out.stdout}"
  | [] => return .error s!"empty sha256sum output for '{path}'"

/-- One manifest row binding a certificate shard module to its expected SHA-256
and `.olean` path. -/
structure ManifestEntry where
  tree : String
  modName : Name
  expectedSha256 : String
  oleanPath? : Option System.FilePath := none
  deriving BEq, Repr

/-- Parse a certificate manifest file fail-closed (rejecting empty manifests,
malformed rows, non-64-hex hashes, and duplicate module entries). -/
def parseManifestText (content : String) : Except String (Array ManifestEntry) := Id.run do
  let mut entries : Array ManifestEntry := #[]
  let mut seenMods : NameSet := {}
  let mut lineNo := 0
  for rawLine in content.splitOn "\n" do
    lineNo := lineNo + 1
    let line := rawLine.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then
      continue
    let toks := (line.splitOn " ").filter (!·.isEmpty)
    match toks with
    | [tree, modStr, sha] =>
      let modName := modStr.toName
      if modName.isAnonymous then
        return .error s!"manifest line {lineNo}: invalid module name '{modStr}'"
      if !isHex64 sha then
        return .error s!"manifest line {lineNo}: invalid 64-hex sha256 '{sha}'"
      if seenMods.contains modName then
        return .error s!"manifest line {lineNo}: duplicate module '{modStr}'"
      seenMods := seenMods.insert modName
      entries := entries.push { tree, modName, expectedSha256 := sha.toLower, oleanPath? := none }
    | [tree, modStr, sha, oleanStr] =>
      let modName := modStr.toName
      if modName.isAnonymous then
        return .error s!"manifest line {lineNo}: invalid module name '{modStr}'"
      if !isHex64 sha then
        return .error s!"manifest line {lineNo}: invalid 64-hex sha256 '{sha}'"
      if seenMods.contains modName then
        return .error s!"manifest line {lineNo}: duplicate module '{modStr}'"
      seenMods := seenMods.insert modName
      entries := entries.push {
        tree, modName, expectedSha256 := sha.toLower, oleanPath? := some (System.FilePath.mk oleanStr)
      }
    | _ =>
      return .error s!"manifest line {lineNo}: expected '<tree> <module> <sha256> [olean]', got '{line}'"
  if entries.isEmpty then
    return .error "manifest contains zero shard entries"
  return .ok entries

/-- Resolve the `.olean` path for a `ManifestEntry`. -/
private def resolveManifestOLean (manifestDir : System.FilePath) (e : ManifestEntry) :
    IO System.FilePath := do
  match e.oleanPath? with
  | some p =>
    if p.isAbsolute then return p else return manifestDir / p
  | none =>
    findOLean e.modName

/-- Verify a certificate manifest file fail-closed:
1. Parse & validate all entries (non-empty, distinct modules, valid 64-hex SHA-256).
2. Confirm every `.olean` exists on disk (rejecting missing shards).
3. Verify exact SHA-256 digest match for every `.olean` (rejecting tampered shards).
4. Kernel-replay every shard with `strictAxioms = true` (rejecting corrupted `.olean`s,
   `sorryAx`, `Lean.ofReduceBool`/`Lean.trustCompiler`, and custom axioms). -/
unsafe def checkManifestFile (manifestPath : System.FilePath) : IO (Except String (Nat × Nat)) := do
  unless ← manifestPath.pathExists do
    return .error s!"manifest file '{manifestPath}' does not exist"
  let text ← IO.FS.readFile manifestPath
  let entries ← match parseManifestText text with
    | .ok es => pure es
    | .error err => return .error err
  let baseDir := manifestPath.parent.getD (System.FilePath.mk ".")
  let mut totalConsts := 0
  for e in entries do
    let oleanPath ←
      try
        resolveManifestOLean baseDir e
      catch ex =>
        return .error s!"shard {e.modName} ({e.tree}): {ex}"
    unless ← oleanPath.pathExists do
      return .error s!"missing shard olean '{oleanPath}' for {e.modName} ({e.tree})"
    match ← sha256OfFile oleanPath with
    | .error err => return .error s!"shard {e.modName} ({e.tree}): {err}"
    | .ok actualSha =>
      if actualSha != e.expectedSha256 then
        return .error s!"tampered shard {e.modName} ({e.tree}): expected sha256 {e.expectedSha256}, got {actualSha}"
    try
      let n ← replayOLeanFile oleanPath e.modName.toString true
      totalConsts := totalConsts + n
    catch ex =>
      return .error s!"kernel replay failed for shard {e.modName} ({e.tree}): {ex}"
  return .ok (entries.size, totalConsts)

/-- Discover all `.olean` files inside a sharded `.lake/*-certs/` directory. -/
def collectCertOLeans (dir : System.FilePath) : IO (Array System.FilePath) := do
  unless ← dir.isDir do return #[]
  let files ← dir.walkDir
  let oleans := files.filter fun f => f.extension == some "olean"
  return oleans.qsort (·.toString < ·.toString)

/-- Replay all discovered sharded `.lake/*-certs/` directories with strict axiom hygiene. -/
unsafe def replayCertTrees (trees : Array CertShardTree) (requireAll : Bool) : IO UInt32 := do
  let mut totalShards := 0
  let mut totalConsts := 0
  let mut failed : Array String := #[]
  for t in trees do
    if !(← t.dir.isDir) then
      if requireAll then
        failed := failed.push s!"missing required cert shard dir '{t.dir}' ({t.name})"
      else
        IO.println s!"[kernel-replay] skip absent cert dir {t.dir} ({t.name})"
      continue
    let manifestPath := t.dir / "manifest.sha256"
    if ← manifestPath.pathExists then
      match ← checkManifestFile manifestPath with
      | .ok (shards, consts) =>
        totalShards := totalShards + shards
        totalConsts := totalConsts + consts
        IO.println s!"[kernel-replay] CERT-MANIFEST {t.name}: OK ({shards} shards, {consts} consts)"
      | .error err =>
        failed := failed.push s!"{t.name}: {err}"
    else
      let oleans ← collectCertOLeans t.dir
      if oleans.isEmpty then
        if requireAll then
          failed := failed.push s!"cert shard dir '{t.dir}' ({t.name}) contains zero .olean shards"
        else
          IO.println s!"[kernel-replay] skip empty cert dir {t.dir} ({t.name})"
        continue
      for olean in oleans do
        try
          let n ← replayOLeanFile olean s!"{t.name}:{olean}" true
          totalShards := totalShards + 1
          totalConsts := totalConsts + n
        catch ex =>
          failed := failed.push s!"{t.name}:{olean}: {ex}"
      IO.println s!"[kernel-replay] CERT-TREE {t.name}: OK ({oleans.size} shards)"
  if !failed.isEmpty then
    IO.eprintln s!"[kernel-replay] CERT REPLAY FAILED ({failed.size} errors):"
    for f in failed do IO.eprintln s!"    {f}"
    return 1
  if totalShards == 0 && requireAll then
    IO.eprintln "[kernel-replay] CERT REPLAY FAILED: zero shards replayed"
    return 1
  IO.println s!"[kernel-replay] CERTS OK: {totalShards} shards, {totalConsts} constants verified"
  return 0

/-! ## Self-Test: Real `.olean` Replay + Missing / Tampered / `sorryAx` / `native_decide` / Custom Axiom Controls -/

private def compileTempShard (leanBin : System.FilePath) (leanPath : System.FilePath)
    (srcPath oleanPath : System.FilePath) : IO (Except String Unit) := do
  let curLeanPath := (← IO.getEnv "LEAN_PATH").getD ""
  let newLeanPath :=
    if curLeanPath.isEmpty then leanPath.toString
    else s!"{leanPath}:{curLeanPath}"
  let out ← IO.Process.output {
    cmd := leanBin.toString
    args := #["--root", leanPath.toString, "-o", oleanPath.toString, srcPath.toString]
    cwd := some leanPath
    env := #[("LEAN_PATH", some newLeanPath)]
  }
  if out.exitCode != 0 then
    return .error s!"lean -o failed for {srcPath}: {out.stdout}\n{out.stderr}"
  return .ok ()

/-- End-to-end `--self-test` verifying real Lean `.olean` certificate replay across
the 4 sharded `.lake/*-certs/` directories and proving fail-closed rejection of:
1. missing shards,
2. tampered `.olean` shards (both manifest SHA-256 and direct kernel replay),
3. `sorryAx` shards (even with valid manifest SHA-256),
4. `native_decide` (`Lean.ofReduceBool` / `Lean.trustCompiler`) shards,
5. custom `axiom` shards. -/
unsafe def selfTest : IO UInt32 := do
  let sysroot ← findSysroot
  let leanBin := sysroot / "bin" / "lean"
  let nonce ← IO.monoNanosNow
  let tmpRoot := System.FilePath.mk s!"/tmp/ix_kernel_replay_selftest_{nonce}"
  try
    -- Create the 4 sharded cert tree layout inside the isolated temp sandbox
    for t in defaultCertShardTrees do
      IO.FS.createDirAll (tmpRoot / t.name)
    let certDir := tmpRoot / "fixed-root-certs"
    let goodSrc := certDir / "GoodShard.lean"
    let goodOlean := certDir / "GoodShard.olean"
    IO.FS.writeFile goodSrc (
      "namespace IxFixedRootCerts\n" ++
      "theorem shard0_ok : 2 + 2 = 4 := rfl\n" ++
      "theorem shard0_propext (P : Prop) (h : P) : P := h\n" ++
      "end IxFixedRootCerts\n"
    )
    match ← compileTempShard leanBin certDir goodSrc goodOlean with
    | .error err => throw <| IO.userError err
    | .ok () => pure ()

    -- 1. Positive check: valid manifest + valid .olean shard replays with strict axioms
    let goodSha ← match ← sha256OfFile goodOlean with
      | .ok h => pure h
      | .error err => throw <| IO.userError err
    let manifestOk := certDir / "manifest.sha256"
    IO.FS.writeFile manifestOk s!"fixed-root-certs GoodShard {goodSha} GoodShard.olean\n"
    match ← checkManifestFile manifestOk with
    | .ok (shards, consts) =>
      unless shards == 1 && consts > 0 do
        throw <| IO.userError s!"self-test expected 1 shard & >0 consts, got ({shards}, {consts})"
    | .error err =>
      throw <| IO.userError s!"self-test rejected valid cert shard: {err}"

    -- 2. Negative control: missing shard in manifest MUST be rejected
    let manifestMissing := certDir / "manifest_missing.sha256"
    IO.FS.writeFile manifestMissing
      (s!"fixed-root-certs GoodShard {goodSha} GoodShard.olean\n" ++
       s!"ix-link-certs MissingShard {goodSha} MissingShard.olean\n")
    match ← checkManifestFile manifestMissing with
    | .ok _ => throw <| IO.userError "self-test FAILED: accepted manifest with missing shard"
    | .error _ => pure ()

    -- 3. Negative control: tampered .olean MUST be rejected by manifest AND direct kernel replay
    let tamperedOlean := certDir / "TamperedShard.olean"
    let goodBytes ← IO.FS.readBinFile goodOlean
    let mid := goodBytes.size / 2
    let tamperedBytes := goodBytes.set! mid (goodBytes[mid]! ^^^ 0xFF)
    IO.FS.writeBinFile tamperedOlean tamperedBytes
    let manifestTampered := certDir / "manifest_tampered.sha256"
    IO.FS.writeFile manifestTampered s!"fixed-root-certs GoodShard {goodSha} TamperedShard.olean\n"
    match ← checkManifestFile manifestTampered with
    | .ok _ => throw <| IO.userError "self-test FAILED: accepted tampered shard via manifest"
    | .error _ => pure ()
    let tamperedReplayOk ← try
      discard <| replayOLeanFile tamperedOlean "TamperedShard" true
      pure true
    catch _ =>
      pure false
    if tamperedReplayOk then
      throw <| IO.userError "self-test FAILED: direct replayOLeanFile accepted tampered .olean"

    -- 4. Negative control: sorryAx shard MUST be rejected even when manifest SHA-256 matches!
    let sorrySrc := certDir / "SorryShard.lean"
    let sorryOlean := certDir / "SorryShard.olean"
    IO.FS.writeFile sorrySrc "theorem forged_cert : False := sorry\n"
    match ← compileTempShard leanBin certDir sorrySrc sorryOlean with
    | .error err => throw <| IO.userError err
    | .ok () => pure ()
    let sorrySha ← match ← sha256OfFile sorryOlean with
      | .ok h => pure h
      | .error err => throw <| IO.userError err
    let manifestSorry := certDir / "manifest_sorry.sha256"
    IO.FS.writeFile manifestSorry s!"ixvmc-chain-certs SorryShard {sorrySha} SorryShard.olean\n"
    match ← checkManifestFile manifestSorry with
    | .ok _ => throw <| IO.userError "self-test FAILED: accepted sorryAx cert shard"
    | .error err =>
      unless (err.splitOn "sorryAx").length > 1 do
        throw <| IO.userError s!"self-test expected sorryAx error diagnostic, got: {err}"

    -- 5. Negative control: native_decide shard MUST be rejected (zero native_decide TCB rule!)
    let nativeSrc := certDir / "NativeShard.lean"
    let nativeOlean := certDir / "NativeShard.olean"
    IO.FS.writeFile nativeSrc "theorem forged_native : 1 + 1 = 2 := by native_decide\n"
    match ← compileTempShard leanBin certDir nativeSrc nativeOlean with
    | .error err => throw <| IO.userError err
    | .ok () => pure ()
    let nativeSha ← match ← sha256OfFile nativeOlean with
      | .ok h => pure h
      | .error err => throw <| IO.userError err
    let manifestNative := certDir / "manifest_native.sha256"
    IO.FS.writeFile manifestNative s!"frontend-chain-certs NativeShard {nativeSha} NativeShard.olean\n"
    match ← checkManifestFile manifestNative with
    | .ok _ => throw <| IO.userError "self-test FAILED: accepted native_decide cert shard"
    | .error err =>
      unless (err.splitOn "native_decide").length > 1 || (err.splitOn "ofReduceBool").length > 1 do
        throw <| IO.userError s!"self-test expected native_decide error diagnostic, got: {err}"

    -- 6. Negative control: custom axiom shard MUST be rejected!
    let axSrc := certDir / "AxiomShard.lean"
    let axOlean := certDir / "AxiomShard.olean"
    IO.FS.writeFile axSrc "axiom badCertAxiom : False\n"
    match ← compileTempShard leanBin certDir axSrc axOlean with
    | .error err => throw <| IO.userError err
    | .ok () => pure ()
    let axSha ← match ← sha256OfFile axOlean with
      | .ok h => pure h
      | .error err => throw <| IO.userError err
    let manifestAx := certDir / "manifest_axiom.sha256"
    IO.FS.writeFile manifestAx s!"ix-link-certs AxiomShard {axSha} AxiomShard.olean\n"
    match ← checkManifestFile manifestAx with
    | .ok _ => throw <| IO.userError "self-test FAILED: accepted custom axiom cert shard"
    | .error err =>
      unless (err.splitOn "axiom").length > 1 do
        throw <| IO.userError s!"self-test expected forbidden axiom diagnostic, got: {err}"

    IO.FS.removeDirAll tmpRoot
    IO.println "[kernel-replay] self-test passed (6/6: valid shard + missing + tampered + sorryAx + native_decide + custom axiom)."
    return 0
  catch e =>
    if ← tmpRoot.pathExists then
      IO.FS.removeDirAll tmpRoot
    IO.eprintln s!"[kernel-replay] self-test FAILED: {e}"
    return 1

/-! ## Main: the closure of the roots, replayed in worker processes -/

/-- The modules `m` imports, read from its `.olean` header. -/
unsafe def importsOf (m : Name) : IO (Array Name) := do
  let mFile ← findOLean m
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file '{mFile}' of module {m} does not exist (build it first)"
  let parts ← readModuleDataParts #[mFile]
  if h : parts.size = 0 then throw <| IO.userError s!"failed to read module data of {m}" else
  return parts[0].1.imports.map (·.module)

/-- The import closure of `roots`, roots included, in a deterministic order. -/
unsafe def closure (roots : Array Name) (expand : Name → Bool) : IO (Array Name) := do
  let mut seen : NameSet := {}
  let mut todo := roots.toList
  let mut out : Array Name := #[]
  while true do
    match todo with
    | [] => break
    | m :: rest =>
      todo := rest
      if seen.contains m then continue
      seen := seen.insert m
      out := out.push m
      if expand m then
        for i in ← importsOf m do
          unless seen.contains i do todo := i :: todo
  return out.qsort (·.toString < ·.toString)

/-- The non-empty components of a path. -/
def comps (p : System.FilePath) : List String :=
  p.components.filter (fun c => c != "" && c != ".")

/-- The modules of the `.lean` files under `dir`, named `pfx` plus their path
below `dir`; `.lake` directories and `lakefile.lean` are skipped. -/
def treeModules (dir : System.FilePath) (pfx : Name) : IO (Array Name) := do
  unless ← dir.isDir do
    throw <| IO.userError s!"--tree: {dir} is not a directory"
  let files ← dir.walkDir fun d => return d.fileName != some ".lake"
  let dc := comps dir
  let mut out := #[]
  for f in files do
    if f.extension != some "lean" || f.fileName == some "lakefile.lean" then continue
    let fc := comps f
    unless fc.take dc.length == dc do
      throw <| IO.userError s!"--tree: {f} is not below {dir}"
    let rel := fc.drop dc.length
    let some last := rel.getLast? | continue
    let parts := rel.dropLast ++ [String.ofList (last.toList.take (last.length - 5))]
    out := out.push (parts.foldl Name.str pfx)
  return out.qsort (·.toString < ·.toString)

structure Options where
  roots : Array Name := #[]
  trees : Array (System.FilePath × Name) := #[]
  certTrees : Array CertShardTree := #[]
  runCerts : Bool := false
  requireAllCerts : Bool := false
  checkManifest? : Option System.FilePath := none
  selfTest : Bool := false
  strictAxioms : Bool := false
  jobs : Nat := 4
  batch : Nat := 12
  includeDeps : Bool := false
  hashOleans : Bool := false
  list : Bool := false
  self : String := "Scripts/KernelReplay.lean"

def parse : List String → Options → Except String Options
  | [], o => .ok o
  | "--include-deps" :: rest, o => parse rest { o with includeDeps := true }
  | "--hash-oleans" :: rest, o => parse rest { o with hashOleans := true }
  | "--list" :: rest, o => parse rest { o with list := true }
  | "--strict-axioms" :: rest, o => parse rest { o with strictAxioms := true }
  | "--certs" :: rest, o => parse rest { o with runCerts := true }
  | "--require-all-certs" :: rest, o => parse rest { o with runCerts := true, requireAllCerts := true }
  | "--self-test" :: rest, o => parse rest { o with selfTest := true }
  | ["--check-manifest"], _ => .error "--check-manifest requires a file path"
  | "--check-manifest" :: p :: rest, o =>
    if o.checkManifest?.isSome then .error "duplicate --check-manifest option"
    else parse rest { o with checkManifest? := some (System.FilePath.mk p) }
  | "--cert-tree" :: v :: rest, o =>
    match v.splitOn ":" with
    | [name, dir, pfx] =>
      if name.isEmpty || dir.isEmpty || pfx.isEmpty then
        .error s!"--cert-tree takes NAME:DIR:PREFIX, got {v}"
      else
        parse rest { o with
          runCerts := true
          certTrees := o.certTrees.push { name, dir := System.FilePath.mk dir, prefixMod := pfx.toName }
        }
    | _ => .error s!"--cert-tree takes NAME:DIR:PREFIX, got {v}"
  | "--jobs" :: v :: rest, o =>
    match v.toNat? with
    | some n => if n == 0 then .error "--jobs must be positive" else parse rest { o with jobs := n }
    | none => .error s!"--jobs: not a number: {v}"
  | "--batch" :: v :: rest, o =>
    match v.toNat? with
    | some n => if n == 0 then .error "--batch must be positive" else parse rest { o with batch := n }
    | none => .error s!"--batch: not a number: {v}"
  | "--self" :: v :: rest, o => parse rest { o with self := v }
  | "--tree" :: v :: rest, o =>
    match v.splitOn ":" with
    | [d, p] =>
      if d.isEmpty || p.isEmpty then .error s!"--tree takes DIR:PREFIX, got {v}"
      else parse rest { o with trees := o.trees.push (d, p.toName) }
    | _ => .error s!"--tree takes DIR:PREFIX, got {v}"
  | a :: rest, o =>
    if a.startsWith "-" then .error s!"unknown option {a}"
    else
      let m := a.toName
      if m.isAnonymous then .error s!"not a module name: {a}"
      else parse rest { o with roots := o.roots.push m }

/-- The result of one worker process: the `REPLAY` lines it printed and its exit code. -/
structure BatchResult where
  mods : Array Name
  lines : Array String
  exitCode : UInt32
  stderr : String

def isInterpretedLean (app : System.FilePath) : Bool :=
  app.fileName == some "lean" || app.fileName == some "lean.exe"

def runBatch (self : String) (strictAxioms : Bool) (mods : Array Name) : IO BatchResult := do
  let app ← IO.appPath
  let workerFlag := if strictAxioms then "--worker-strict" else "--worker"
  let args := if isInterpretedLean app then
      #["--run", self, workerFlag] ++ mods.map (·.toString)
    else
      #[workerFlag] ++ mods.map (·.toString)
  let out ← IO.Process.output { cmd := app.toString, args }
  let lines := (out.stdout.splitOn "\n").toArray.filter (·.startsWith "REPLAY ")
  return { mods, lines, exitCode := out.exitCode, stderr := out.stderr }

unsafe def main (o : Options) : IO UInt32 := do
  if o.selfTest then
    return ← selfTest
  if let some mPath := o.checkManifest? then
    match ← checkManifestFile mPath with
    | .ok (shards, consts) =>
      IO.println s!"[kernel-replay] MANIFEST OK: {shards} shards, {consts} constants replayed ({mPath})"
      return 0
    | .error err =>
      IO.eprintln s!"[kernel-replay] MANIFEST FAIL ({mPath}): {err}"
      return 1
  if o.runCerts && o.roots.isEmpty && o.trees.isEmpty then
    let trees := if o.certTrees.isEmpty then defaultCertShardTrees else o.certTrees
    return ← replayCertTrees trees o.requireAllCerts
  let mut roots := o.roots
  for (dir, pfx) in o.trees do
    roots := roots ++ (← treeModules dir pfx)
  if roots.isEmpty then
    IO.eprintln "[kernel-replay] no roots given (pass ROOT..., --tree, --certs, --check-manifest, or --self-test)"
    return 2
  let all ← closure roots fun m => o.includeDeps || !isDependency m
  let selected := all.filter fun m => o.includeDeps || !isDependency m
  let skipped := all.size - selected.size
  let rootsSet : NameSet := roots.foldl (·.insert ·) {}
  for r in roots do
    if isDependency r && !o.includeDeps then
      IO.eprintln s!"[kernel-replay] root {r} is a dependency module; pass --include-deps to replay it"
      return 2
  IO.println s!"[kernel-replay] {roots.size} roots; import closure {all.size} modules; \
    replaying {selected.size} ({skipped} toolchain/third-party modules not replayed: \
    {dependencyRoots})"
  if o.hashOleans then
    let mut paths := #[]
    for m in selected do
      let path ← findOLean m
      paths := paths.push path.toString
      for ext in ["private", "server"] do
        let sidecar := path.addExtension ext
        if ← sidecar.pathExists then paths := paths.push sidecar.toString
      if paths.size ≥ 128 then
        IO.print (← IO.Process.run { cmd := "sha256sum", args := #["--"] ++ paths })
        paths := #[]
    if !paths.isEmpty then
      IO.print (← IO.Process.run { cmd := "sha256sum", args := #["--"] ++ paths })
  if o.list then
    for m in selected do
      IO.println s!"{if rootsSet.contains m then "root " else "      "}{m}"
    return 0
  let app ← IO.appPath
  if isInterpretedLean app then
    unless ← System.FilePath.pathExists o.self do
      IO.eprintln s!"[kernel-replay] cannot find this script at {o.self} (pass --self PATH)"
      return 2
  let mut batches : Array (Array Name) := #[]
  let mut i := 0
  while i < selected.size do
    batches := batches.push (selected.extract i (i + o.batch))
    i := i + o.batch
  let queue ← IO.mkRef batches.toList
  let t0 ← IO.monoMsNow
  let lane : IO (Array BatchResult) := do
    let mut acc := #[]
    while true do
      let next ← queue.modifyGet fun q => (q.head?, q.tail)
      match next with
      | none => break
      | some mods =>
        let r ← runBatch o.self o.strictAxioms mods
        for l in r.lines do
          if (l.splitOn " ").getD 2 "" != "OK" then IO.println l
        acc := acc.push r
    return acc
  let mut tasks := #[]
  for _ in [0:o.jobs] do
    tasks := tasks.push (← IO.asTask lane (prio := .dedicated))
  let mut results : Array BatchResult := #[]
  for t in tasks do
    match t.get with
    | .ok rs => results := results ++ rs
    | .error e =>
      IO.eprintln s!"[kernel-replay] a worker lane failed: {e}"
      return 1
  let mut ok : NameSet := {}
  let mut failed : Array String := #[]
  let mut consts := 0
  for r in results do
    for l in r.lines do
      match l.splitOn " " with
      | _ :: m :: "OK" :: c :: _ =>
        if ok.contains m.toName || !(r.mods.contains m.toName) then
          failed := failed.push s!"unexpected or repeated success for {m}"
        ok := ok.insert m.toName
        consts := consts + ((c.dropPrefix? "consts=").bind (·.toString.toNat?)).getD 0
      | _ :: m :: _ => failed := failed.push s!"{m}: {l}"
      | _ => pure ()
    if r.exitCode != 0 then
      failed := failed.push s!"worker for {r.mods.size} modules exited {r.exitCode}"
      IO.eprintln s!"[kernel-replay] worker for {r.mods.size} modules exited {r.exitCode}: \
        {String.ofList (r.stderr.toList.take 2000)}"
  let missing := selected.filter (!ok.contains ·)
  let secs := ((← IO.monoMsNow) - t0) / 1000
  if !missing.isEmpty || !failed.isEmpty then
    IO.eprintln s!"[kernel-replay] FAILED: {missing.size} of {selected.size} modules not replayed \
      successfully ({secs}s)"
    for f in failed do IO.eprintln s!"    {f}"
    for m in missing do
      unless failed.any (·.startsWith s!"{m}:") do
        IO.eprintln s!"    {m}: no result (worker crashed or was killed)"
    return 1
  IO.println s!"[kernel-replay] OK: {selected.size} modules, {consts} constants replayed \
    in {secs}s ({o.jobs} workers)"
  if o.runCerts then
    let trees := if o.certTrees.isEmpty then defaultCertShardTrees else o.certTrees
    return ← replayCertTrees trees o.requireAllCerts
  return 0

end KernelReplay

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | "--worker" :: mods => KernelReplay.worker mods false
  | "--worker-strict" :: mods => KernelReplay.worker mods true
  | _ =>
    match KernelReplay.parse args {} with
    | .error e =>
      IO.eprintln s!"[kernel-replay] {e}"
      return 2
    | .ok o => KernelReplay.main o
