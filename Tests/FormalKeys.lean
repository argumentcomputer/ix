import Ix.Prover.Compiler
import Ix.Cli.FormalAiur
import Ix.Cli.FormalKeys
import Ix.Cli.FormalAggregate
import Ix.Cli.StarkShrinker
import Ix.Cert.MultiStark.FixedIxvmKeyCheck

/-! `formal-keys`: the pin file (`tools/formal-aiur.keys`) of the checkout's
certified IxVM-A (`ixvm-a`), recursive verifier (`verifier`), and aggregation
(`aggregation`) programs on stdout, plus optionally the compiled IxVM-C
(`ixvm-c`) pin when `--ixvm-c <artifact.ixa>` or `--with-ixvm-c` is supplied.
Each program comes from the artifact cache, misses compiling in process; its key
is derived under the default STARK parameters, and the IxVM and aggregation
programs' entry function indices as acceptance derives them. The `shrinker`
lines are the Endpoint 1 STARK shrinker keys derived from the verifier
program (`StarkShrinker.aiurPinLines`), which builds one outer system per
admitted profile. `Scripts/CheckFormalKeys.lean` compares the output with the
committed file. `formal-keys --export <dir> [--ixvm-c <artifact.ixa> | --with-ixvm-c]`
writes instead each program's key bytes and fixed source (`System.key`,
`System.fixedSource`) to `<dir>/<program>.rust.{key,source}.bin`.
`formal-keys --export-keys <dir>` writes each selected program's key bytes to
`<dir>/<program>.rust.key.bin` while still emitting the normal pin-file output on stdout. -/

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
  exportKeysDir? : Option String := none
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
    | "--export-keys" :: dir :: rest => go { acc with exportKeysDir? := some dir } rest
    | "--ixvm-c" :: path :: rest => go { acc with ixvmCPath? := some path } rest
    | "--with-ixvm-c" :: rest => go { acc with withIxvmC := true } rest
    | "--aggr-c" :: path :: rest => go { acc with aggrCPath? := some path } rest
    | "--with-aggr-c" :: rest => go { acc with withAggrC := true } rest
    | "--aggr-a" :: path :: rest => go { acc with aggrAPath? := some path } rest
    | "--with-aggr-a" :: rest => go { acc with withAggrA := true } rest
    | other => .error s!"usage: formal-keys [--export <dir>] [--export-keys <dir>] [--ixvm-c <artifact.ixa> | --with-ixvm-c] [--aggr-c <artifact.ixa> | --with-aggr-c] [--aggr-a <artifact.ixa> | --with-aggr-a] (unexpected: {" ".intercalate other})"

open Ix.Cli Ix.Cli.FormalAiur in
def main (args : List String) : IO UInt32 := do
  Ix.Cli.FormalAiur.installFixedIxvmKeyAdmissible
    Ix.Cert.MultiStark.FixedIxvmKeyCheck.fixedIxvmKeyAdmissible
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
      let got := toString (Address.blake3 (← IO.FS.readBinFile path))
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
  let targets : Array Ix.FormalProver.Target := #[.ixvm, .verifier, .aggregation]
  -- Explicitly derive IxVM-A (`forceIxvmA := true`) for the `"ixvm-a"` pin line even
  -- though CLI defaults now select compiled IxVM-C (`ixvm-c`).
  let resolved ← targetPathsWithPin default targets (forceIxvmA := true)
  let selected ← (targets.zip resolved).mapM fun (target, path, _) => do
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
  let aggrCSelected? : Option Selected ← match opts.aggrCPath?, opts.withAggrC with
    | some path, _ => do
      let s ← Selected.load registry path
      pure (some s)
    | none, true => do
      let some cs := ixvmCSelected?
        | throw (IO.userError "--with-aggr-c requires an ixvm-c artifact (--ixvm-c or --with-ixvm-c)")
      let cKey ← (← cs.system).key
      let s ← fixedIxvmAggregationArtifact default registry cKey
      pure (some s)
    | none, false => pure none
  let aggrASelected? : Option Selected ← match opts.aggrAPath?, opts.withAggrA with
    | some path, _ => do
      let s ← Selected.load registry path
      pure (some s)
    | none, true => do
      let some (_, ixvmASel) := (targets.zip selected).find? (·.1 == .ixvm)
        | throw (IO.userError "missing ixvm-a program for --with-aggr-a")
      let aKey ← (← ixvmASel.system).key
      let s ← fixedIxvmAggregationArtifact default registry aKey
      pure (some s)
    | none, false => pure none
  if let some dir := opts.exportDir? then
    IO.FS.createDirAll dir
    for (target, s) in targets.zip selected do
      let system ← s.system
      let name := generatedName target
      IO.FS.writeBinFile (System.FilePath.mk dir / s!"{name}.rust.key.bin") (← system.key)
      IO.FS.writeBinFile (System.FilePath.mk dir / s!"{name}.rust.source.bin")
        (← system.fixedSource)
      IO.eprintln s!"{name}: wrote the key and the fixed source to {dir}"
    if let some s := ixvmCSelected? then
      let system ← s.system
      let name := FormalKeys.compiledIxvmProgram
      IO.FS.writeBinFile (System.FilePath.mk dir / s!"{name}.rust.key.bin") (← system.key)
      IO.FS.writeBinFile (System.FilePath.mk dir / s!"{name}.rust.source.bin")
        (← system.fixedSource)
      IO.eprintln s!"{name}: wrote the key and the fixed source to {dir}"
    if let some s := aggrASelected? then
      let system ← s.system
      let name := FormalKeys.ixvmAFixedAggrProgram
      IO.FS.writeBinFile (System.FilePath.mk dir / s!"{name}.rust.key.bin") (← system.key)
      IO.FS.writeBinFile (System.FilePath.mk dir / s!"{name}.rust.source.bin")
        (← system.fixedSource)
      IO.eprintln s!"{name}: wrote the key and the fixed source to {dir}"
    if let some s := aggrCSelected? then
      let system ← s.system
      let name := FormalKeys.compiledAggrProgram
      IO.FS.writeBinFile (System.FilePath.mk dir / s!"{name}.rust.key.bin") (← system.key)
      IO.FS.writeBinFile (System.FilePath.mk dir / s!"{name}.rust.source.bin")
        (← system.fixedSource)
      IO.eprintln s!"{name}: wrote the key and the fixed source to {dir}"
    return 0
  if let some dir := opts.exportKeysDir? then
    IO.FS.createDirAll dir
  let maybeWriteKey (name : String) (keyBytes : ByteArray) : IO Unit := do
    if let some dir := opts.exportKeysDir? then
      IO.FS.writeBinFile (System.FilePath.mk dir / s!"{name}.rust.key.bin") keyBytes
  let mut pins : Array FormalKeys.Pin := #[]
  for (target, s) in targets.zip selected do
    let system ← s.system
    let keyBytes ← system.key
    maybeWriteKey (generatedName target) keyBytes
    let entry ← entryIndex target system
    let pinProgram := match target with
      | .ixvm => FormalKeys.ixvmAProgram
      | _ => generatedName target
    pins := pins.push {
      program := pinProgram
      identity := hexOfBytes (← s.program.identity)
      key := FormalKeys.keyDigest keyBytes
      entry
    }
    if target == .ixvm then
      if let some cs := ixvmCSelected? then
        let cSystem ← cs.system
        let cKeyBytes ← cSystem.key
        maybeWriteKey FormalKeys.compiledIxvmProgram cKeyBytes
        let cEntry ← entryIndex .ixvm cSystem
        let rawBytes ← IO.FS.readBinFile cs.path
        pins := pins.push {
          program := FormalKeys.compiledIxvmProgram
          identity := toString (Address.blake3 rawBytes)
          key := FormalKeys.keyDigest cKeyBytes
          entry := cEntry
        }
    if target == .aggregation then
      if let some ags := aggrASelected? then
        let aSystem ← ags.system
        let aKeyBytes ← aSystem.key
        maybeWriteKey FormalKeys.ixvmAFixedAggrProgram aKeyBytes
        let aEntry ← entryIndex .aggregation aSystem
        let rawBytes ← IO.FS.readBinFile ags.path
        pins := pins.push {
          program := FormalKeys.ixvmAFixedAggrProgram
          identity := toString (Address.blake3 rawBytes)
          key := FormalKeys.keyDigest aKeyBytes
          entry := aEntry
        }
      if let some ags := aggrCSelected? then
        let aSystem ← ags.system
        let aKeyBytes ← aSystem.key
        maybeWriteKey FormalKeys.compiledAggrProgram aKeyBytes
        let aEntry ← entryIndex .aggregation aSystem
        let rawBytes ← IO.FS.readBinFile ags.path
        pins := pins.push {
          program := FormalKeys.compiledAggrProgram
          identity := toString (Address.blake3 rawBytes)
          key := FormalKeys.keyDigest aKeyBytes
          entry := aEntry
        }
  let some verifier := (targets.zip selected).find? (·.1 == .verifier)
    | throw (IO.userError "no verifier program selected")
  let shrinker ← StarkShrinker.aiurPinLines verifier.2.path (← verifier.2.program.identity)
  IO.print (FormalKeys.render pins shrinker)
  return 0
