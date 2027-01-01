import Ix.Prover.Compiler
import Ix.Cli.FormalAiur
import Ix.Cli.FormalKeys
import Ix.Cli.FormalAggregate
import Ix.Cli.StarkShrinker
import Ix.Cert.MultiStark.FixedIxvmKeyCheck

/-! `formal-keys`: the pin file (`tools/formal-aiur.keys`) of the checkout's
certified Pure `v7` (`mla=4, lfp=8`) IxVM-A (`ixvm-a`) and aggregation
(`aggregation-v7`) programs on stdout, plus optionally the compiled IxVM-C
(`ixvm-c`) and fixed-key aggregation (`aggregation-v7-a`, `aggregation-v7-c`)
pins when `--ixvm-c` / `--with-ixvm-c` / `--with-aggr-a` / `--with-aggr-c` are
supplied. Legacy Protocol `v6` (`verifier` and `shrinker` lines) is retired in
Ix 0.6.0. `Scripts/CheckFormalKeys.lean` compares the output with the committed
file. `formal-keys --export <dir> [--ixvm-c <artifact.ixa> | --with-ixvm-c]`
writes instead each program's key bytes and fixed source (`System.key`,
`System.fixedSource`) to `<dir>/<program>.rust.{key,source}.bin`. -/

/-- The entry function index acceptance derives for `target`'s `system`
(`FormalAggregate.identity`), for the programs whose index is pinned. -/
def entryIndex (target : Ix.FormalProver.Target) (system : Ix.FormalProver.System) :
    IO (Option Nat) :=
  match target with
  | .ixvm => do
    let identity ← Ix.Cli.FormalAggregate.identity system false
    return some identity.index
  | .aggregation => do
    let identity ← Ix.Cli.FormalAggregate.identity system true
    return some identity.index
  | .verifier => pure none

private structure KeysArgs where
  exportDir? : Option String := none
  alsoExportDir? : Option String := none
  only : Bool := false
  ixvmCPath? : Option String := none
  withIxvmC : Bool := false
  aggrCPath? : Option String := none
  withAggrC : Bool := false
  aggrAPath? : Option String := none
  withAggrA : Bool := false

private def parseKeysArgs : List String → Except String KeysArgs := go {}
where
  go (acc : KeysArgs) : List String → Except String KeysArgs
    | [] => .ok acc
    | "--export" :: dir :: rest => go { acc with exportDir? := some dir } rest
    | "--also-export" :: dir :: rest => go { acc with alsoExportDir? := some dir } rest
    | "--only" :: rest => go { acc with only := true } rest
    | "--ixvm-c" :: path :: rest => go { acc with ixvmCPath? := some path } rest
    | "--with-ixvm-c" :: rest => go { acc with withIxvmC := true } rest
    | "--aggr-c" :: path :: rest => go { acc with aggrCPath? := some path } rest
    | "--with-aggr-c" :: rest => go { acc with withAggrC := true } rest
    | "--aggr-a" :: path :: rest => go { acc with aggrAPath? := some path } rest
    | "--with-aggr-a" :: rest => go { acc with withAggrA := true } rest
    | other => .error s!"usage: formal-keys [--export <dir>] [--also-export <dir>] [--only] [--ixvm-c <artifact.ixa> | --with-ixvm-c] [--aggr-c <artifact.ixa> | --with-aggr-c] [--aggr-a <artifact.ixa> | --with-aggr-a] (unexpected: {" ".intercalate other})"

open Ix.Cli Ix.Cli.FormalAiur in
def main (args : List String) : IO UInt32 := do
  if let ["--check-tiling2", outerDir] := args then
    let dir := System.FilePath.mk outerDir
    let manifestPath := dir / "manifest.json"
    let text ← IO.FS.readFile manifestPath
    let j ← IO.ofExcept ((Lean.Json.parse text).mapError fun e =>
      s!"{manifestPath}: invalid JSON: {e}")
    let ver ← IO.ofExcept ((j.getObjValAs? Nat "version").mapError fun e =>
      s!"{manifestPath}: version: {e}")
    unless ver == 1 do
      throw (IO.userError s!"{manifestPath}: unsupported version {ver} (expected 1)")
    let hops ← IO.ofExcept ((j.getObjValAs? Nat "hops").mapError fun e =>
      s!"{manifestPath}: hops: {e}")
    if hops == 0 then return 0
    let isSafeName (s : String) : Bool :=
      !s.isEmpty && !s.contains '/' && !s.contains '\\' &&
        s != "." && s != ".." && (s.splitOn "..").length == 1
    let checkFile (label name wantHex : String) : IO Unit := do
      unless isSafeName name do
        throw (IO.userError s!"{manifestPath}: invalid {label} filename '{name}'")
      let path := dir / name
      unless ← path.pathExists do
        throw (IO.userError s!"{manifestPath}: missing {label} file {path}")
      let got := FormalKeys.keyDigest (← IO.FS.readBinFile path)
      unless got == wantHex do
        throw (IO.userError s!"{path}: BLAKE3 mismatch ({got} != {wantHex})")
    let metaFile ← IO.ofExcept ((j.getObjValAs? String "meta_file").mapError fun e =>
      s!"{manifestPath}: meta_file: {e}")
    let metaHex ← IO.ofExcept ((j.getObjValAs? String "meta_blake3").mapError fun e =>
      s!"{manifestPath}: meta_blake3: {e}")
    checkFile "meta_file" metaFile metaHex
    let entries ← IO.ofExcept ((j.getObjVal? "entries").mapError fun e =>
      s!"{manifestPath}: entries: {e}")
    let expectedProfiles : Array String :=
      match entries.getObjVal? "stark-balanced-lb5" with
      | .ok _ => #["balanced-lb5", "fast-lb5", "compact-lb5"]
      | .error _ => #["balanced", "fast", "compact"]
    for mode in #["stark", "stark-zk"] do
      for prof in expectedProfiles do
        let key := s!"{mode}-{prof}"
        let entry ← IO.ofExcept ((entries.getObjVal? key).mapError fun _ =>
          s!"{manifestPath}: missing entries.{key}")
        let vkFile ← IO.ofExcept ((entry.getObjValAs? String "vk_file").mapError fun e =>
          s!"{manifestPath}: entries.{key}.vk_file: {e}")
        let vkHex ← IO.ofExcept ((entry.getObjValAs? String "vk_blake3").mapError fun e =>
          s!"{manifestPath}: entries.{key}.vk_blake3: {e}")
        checkFile s!"entries.{key}.vk_file" vkFile vkHex
    return 0
  if let ["--tiling2", bundleDir, outDir] := args then
    let gpus := (← Ix.Cli.FormalAiur.resources).gpus
    let (hasDevice, device) ← if gpus > 0 then
        let first := ((← IO.getEnv "MULTI_STARK_CUDA_DEVICE").bind String.toNat?).getD 0
        pure (true, first.toUInt32)
      else
        pure (false, (0 : UInt32))
    let cacheDir ← match ← IO.getEnv "IX_PROVER_KEY_CACHE" with
      | some d => pure d
      | none => pure ""
    let lines ← StarkShrinker.exportTiling2PinsRaw bundleDir outDir hasDevice device cacheDir
    IO.print lines
    return 0
  let opts ← IO.ofExcept (parseKeysArgs args)
  let registry ← Ix.FormalProver.Registry.new
  let selectiveExport := opts.exportDir?.isSome && opts.only
  let needDefaultIxvm := !selectiveExport || (opts.withAggrA && opts.aggrAPath?.isNone)
  let needDefaultAggr := !selectiveExport
  let targets : Array Ix.FormalProver.Target :=
    (if needDefaultIxvm then #[.ixvm] else #[]) ++
    (if needDefaultAggr then #[.aggregation] else #[])
  -- Explicitly derive IxVM-A (`forceIxvmA := true`) for the `"ixvm-a"` pin line even
  -- though CLI defaults now select compiled IxVM-C (`ixvm-c`).
  let selected : Array Selected ←
    if targets.isEmpty then
      pure #[]
    else
      let resolved ← targetPathsWithPin default targets (forceIxvmA := true)
      (targets.zip resolved).mapM fun (target, path, _) => do
        let s ← Selected.load registry path
        checkExecutor target s
        return s
  let ixvmCSelected? : Option Selected ← match opts.ixvmCPath?, opts.withIxvmC || opts.withAggrC with
    | some path, _ => do
      let s ← Selected.load registry path
      pure (some s)
    | none, true => do
      let (path, pin) ← resolveCompiledIxvmArtifact default
      let s := { ← Selected.load registry path with compiledPin? := some pin }
      pure (some s)
    | none, false => pure none
  let admCfg : BatchVerifier.Config := {
    hooks := {
      fixedIxvmKeyAdmissible? :=
        some Ix.Cert.MultiStark.FixedIxvmKeyCheck.fixedIxvmKeyAdmissibleV7OrV6
    }
  }
  -- Derive / load `aggregation-v7-c` and `aggregation-v7-a` concurrently; `Registry`
  -- synchronizes per-program slots internally via mutexes.
  let aggrCTask : Task (Except IO.Error (Option Selected)) ← IO.asTask do
    match opts.aggrCPath?, opts.withAggrC with
    | some path, _ => do
      let s ← Selected.load registry path
      pure (some s)
    | none, true => do
      let some cs := ixvmCSelected?
        | throw (IO.userError "--with-aggr-c requires an ixvm-c artifact (--ixvm-c or --with-ixvm-c)")
      let cKey ← (← cs.system).key
      let s ← fixedIxvmAggregationArtifact default registry cKey (vcfg := admCfg)
      pure (some s)
    | none, false => pure none
  let aggrATask : Task (Except IO.Error (Option Selected)) ← IO.asTask do
    match opts.aggrAPath?, opts.withAggrA with
    | some path, _ => do
      let s ← Selected.load registry path
      pure (some s)
    | none, true => do
      let some (_, ixvmASel) := (targets.zip selected).find? (·.1 == .ixvm)
        | throw (IO.userError "missing ixvm-a program for --with-aggr-a")
      let aKey ← (← ixvmASel.system).key
      let s ← fixedIxvmAggregationArtifact default registry aKey (vcfg := admCfg)
      pure (some s)
    | none, false => pure none
  let aggrCRes ← IO.wait aggrCTask
  let aggrARes ← IO.wait aggrATask
  let aggrCSelected? ← match aggrCRes with
    | .ok v => pure v
    | .error e => throw e
  let aggrASelected? ← match aggrARes with
    | .ok v => pure v
    | .error e => throw e
  if let some dir := opts.exportDir? then
    IO.FS.createDirAll dir
    let mut exportItems : Array (String × Selected) := #[]
    unless selectiveExport do
      for (target, s) in targets.zip selected do
        exportItems := exportItems.push (generatedName target, s)
    if let some s := ixvmCSelected? then
      exportItems := exportItems.push (FormalKeys.compiledIxvmProgram, s)
    if let some s := aggrASelected? then
      exportItems := exportItems.push (FormalKeys.ixvmAFixedAggrProgram, s)
    if let some s := aggrCSelected? then
      exportItems := exportItems.push (FormalKeys.compiledAggrProgram, s)
    let prepTasks ← exportItems.mapM fun (name, s) =>
      IO.asTask do
        let system ← s.system
        let keyBytes ← system.key
        let srcBytes ← system.fixedSource
        return (name, keyBytes, srcBytes)
    let mut results : Array (Except IO.Error (String × ByteArray × ByteArray)) :=
      Array.mkEmpty prepTasks.size
    for t in prepTasks do
      results := results.push (← IO.wait t)
    for r in results do
      let (name, keyBytes, srcBytes) ← match r with
        | .ok v => pure v
        | .error e => throw e
      IO.FS.writeBinFile (System.FilePath.mk dir / s!"{name}.rust.key.bin") keyBytes
      IO.FS.writeBinFile (System.FilePath.mk dir / s!"{name}.rust.source.bin") srcBytes
      IO.eprintln s!"{name}: wrote the key and the fixed source to {dir}"
    return 0
  if let some dir := opts.alsoExportDir? then
    IO.FS.createDirAll dir
  let mut pinItems : Array (String × String × Ix.FormalProver.Target × Selected × Bool) := #[]
  for (target, s) in targets.zip selected do
    let pinProgram := match target with
      | .ixvm => FormalKeys.ixvmAProgram
      | .aggregation => FormalKeys.aggrV7Program
      | _ => generatedName target
    pinItems := pinItems.push (pinProgram, generatedName target, target, s, true)
    if target == .ixvm then
      if let some cs := ixvmCSelected? then
        pinItems := pinItems.push
          (FormalKeys.compiledIxvmProgram, FormalKeys.compiledIxvmProgram, .ixvm, cs, false)
    if target == .aggregation then
      if let some ags := aggrASelected? then
        pinItems := pinItems.push
          (FormalKeys.ixvmAFixedAggrProgram, FormalKeys.ixvmAFixedAggrProgram, .aggregation, ags, false)
      if let some ags := aggrCSelected? then
        pinItems := pinItems.push
          (FormalKeys.compiledAggrProgram, FormalKeys.compiledAggrProgram, .aggregation, ags, false)
  let alsoExport := opts.alsoExportDir?.isSome
  let deriveTasks ← pinItems.mapM fun (pinProgram, exportName, target, s, useProgId) =>
    IO.asTask do
      let system ← s.system
      let keyBytes ← system.key
      let zkKeyBytes ← system.zkKey
      let entry ← entryIndex target system
      let identity ←
        if useProgId then
          pure (hexOfBytes (← s.program.identity))
        else
          pure (FormalKeys.keyDigest (← IO.FS.readBinFile s.path))
      let srcBytes? ← if alsoExport then some <$> system.fixedSource else pure none
      return (pinProgram, exportName, identity, keyBytes, zkKeyBytes, entry, srcBytes?)
  let mut derivedResults :
      Array (Except IO.Error (String × String × String × ByteArray × ByteArray × Option Nat × Option ByteArray)) :=
    Array.mkEmpty deriveTasks.size
  for t in deriveTasks do
    derivedResults := derivedResults.push (← IO.wait t)
  let mut pins : Array FormalKeys.Pin := #[]
  let mut extraB2m : Array String := #[]
  let pushV7AuxB2m (prog : String) (vkBytes zkVkBytes : ByteArray)
      (acc : Array String) : IO (Array String) := do
    unless vkBytes.size ≥ 70 && zkVkBytes.size ≥ 70 do
      throw (IO.userError s!"{prog}: Pure v7 key too short ({vkBytes.size}/{zkVkBytes.size} B)")
    let vk64 := hexOfBytes (vkBytes.extract 6 70)
    let zkVk64 := hexOfBytes (zkVkBytes.extract 6 70)
    let zkFull := FormalKeys.keyDigestB2m16 zkVkBytes
    return acc
      |>.push s!"vk-b2m16 {prog}-vk64 {vk64}"
      |>.push s!"vk-b2m16 {prog}-zk-vk64 {zkVk64}"
      |>.push s!"vk-b2m16 {prog}-zk {zkFull}"
  for r in derivedResults do
    let (pinProgram, exportName, identity, keyBytes, zkKeyBytes, entry, srcBytes?) ← match r with
      | .ok v => pure v
      | .error e => throw e
    if let some dir := opts.alsoExportDir? then
      IO.FS.writeBinFile (System.FilePath.mk dir / s!"{exportName}.rust.key.bin") keyBytes
      if let some srcBytes := srcBytes? then
        IO.FS.writeBinFile (System.FilePath.mk dir / s!"{exportName}.rust.source.bin") srcBytes
    pins := pins.push {
      program := pinProgram
      identity
      key := FormalKeys.keyDigest keyBytes
      entry
      keyB2m16 := some (FormalKeys.keyDigestB2m16 keyBytes)
    }
    extraB2m ← pushV7AuxB2m pinProgram keyBytes zkKeyBytes extraB2m
  let auxBlock :=
    if extraB2m.isEmpty then "" else "\n".intercalate extraB2m.toList ++ "\n"
  IO.print (FormalKeys.render pins "" ++ auxBlock)
  return 0
