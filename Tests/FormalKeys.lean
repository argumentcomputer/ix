import Ix.FormalCompiler
import Ix.Cli.FormalAiur
import Ix.Cli.FormalKeys
import Ix.Cli.FormalAggregate
import Ix.Cli.StarkShrinker

/-! `formal-keys`: the pin file (`tools/formal-aiur.keys`) of the checkout's
certified IxVM-A (`ixvm`), recursive verifier (`verifier`), and aggregation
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
  ixvmCPath? : Option String := none
  withIxvmC : Bool := false
  aggrCPath? : Option String := none
  withAggrC : Bool := false

private def parseKeysArgs : List String → Except String KeysArgs := go {}
where
  go (acc : KeysArgs) : List String → Except String KeysArgs
    | [] => .ok acc
    | "--export" :: dir :: rest => go { acc with exportDir? := some dir } rest
    | "--ixvm-c" :: path :: rest => go { acc with ixvmCPath? := some path } rest
    | "--with-ixvm-c" :: rest => go { acc with withIxvmC := true } rest
    | "--aggr-c" :: path :: rest => go { acc with aggrCPath? := some path } rest
    | "--with-aggr-c" :: rest => go { acc with withAggrC := true } rest
    | other => .error s!"usage: formal-keys [--export <dir>] [--ixvm-c <artifact.ixa> | --with-ixvm-c] [--aggr-c <artifact.ixa> | --with-aggr-c] (unexpected: {" ".intercalate other})"

open Ix.Cli Ix.Cli.FormalAiur in
def main (args : List String) : IO UInt32 := do
  let opts ← IO.ofExcept (parseKeysArgs args)
  let registry ← Ix.FormalProver.Registry.new
  let targets : Array Ix.FormalProver.Target := #[.ixvm, .verifier, .aggregation]
  -- Explicitly derive IxVM-A (`forceIxvmA := true`) for the `"ixvm"` pin line even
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
    if let some s := aggrCSelected? then
      let system ← s.system
      let name := FormalKeys.compiledAggrProgram
      IO.FS.writeBinFile (System.FilePath.mk dir / s!"{name}.rust.key.bin") (← system.key)
      IO.FS.writeBinFile (System.FilePath.mk dir / s!"{name}.rust.source.bin")
        (← system.fixedSource)
      IO.eprintln s!"{name}: wrote the key and the fixed source to {dir}"
    return 0
  let mut pins : Array FormalKeys.Pin := #[]
  for (target, s) in targets.zip selected do
    let system ← s.system
    let entry ← entryIndex target system
    pins := pins.push {
      program := generatedName target
      identity := hexOfBytes (← s.program.identity)
      key := FormalKeys.keyDigest (← system.key)
      entry
    }
    if target == .ixvm then
      if let some cs := ixvmCSelected? then
        let cSystem ← cs.system
        let cEntry ← entryIndex .ixvm cSystem
        let rawBytes ← IO.FS.readBinFile cs.path
        pins := pins.push {
          program := FormalKeys.compiledIxvmProgram
          identity := toString (Address.blake3 rawBytes)
          key := FormalKeys.keyDigest (← cSystem.key)
          entry := cEntry
        }
    if target == .aggregation then
      if let some ags := aggrCSelected? then
        let aSystem ← ags.system
        let aEntry ← entryIndex .aggregation aSystem
        let rawBytes ← IO.FS.readBinFile ags.path
        pins := pins.push {
          program := FormalKeys.compiledAggrProgram
          identity := toString (Address.blake3 rawBytes)
          key := FormalKeys.keyDigest (← aSystem.key)
          entry := aEntry
        }
  let some verifier := (targets.zip selected).find? (·.1 == .verifier)
    | throw (IO.userError "no verifier program selected")
  let shrinker ← StarkShrinker.aiurPinLines verifier.2.path (← verifier.2.program.identity)
  IO.print (FormalKeys.render pins shrinker)
  return 0
