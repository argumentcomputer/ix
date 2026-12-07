import Ix.FormalCompiler
import Ix.Cli.FormalAiur
import Ix.Cli.FormalKeys
import Ix.Cli.FormalAggregate
import Ix.Cli.StarkShrinker

/-! `formal-keys`: the pin file (`tools/formal-aiur.keys`) of the checkout's
certified IxVM, recursive verifier and aggregation programs, on stdout. Each
program comes from the artifact cache, misses compiling in process; its key is
derived under the default STARK parameters, and the IxVM and aggregation
programs' entry function indices as acceptance derives them. The `shrinker`
lines are the Endpoint 1 STARK shrinker keys derived from the verifier
program (`StarkShrinker.aiurPinLines`), which builds one outer system per
admitted profile. `Scripts/CheckFormalKeys.lean` compares the output with the
committed file. `formal-keys --export <dir>` writes instead each program's key bytes and fixed
source (`System.key`, `System.fixedSource`) to `<dir>/<program>.rust.{key,source}.bin`. -/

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

open Ix.Cli Ix.Cli.FormalAiur in
def main (args : List String) : IO UInt32 := do
  if let ["--tiling2", bundleDir, outDir] := args then
    let gpus := (← Ix.Cli.FormalAiur.resources).gpus
    let (hasDevice, device) ← if gpus > 0 then
        let first := ((← IO.getEnv "MULTI_STARK_CUDA_DEVICE").bind String.toNat?).getD 0
        pure (true, first.toUInt32)
      else
        pure (false, (0 : UInt32))
    let cacheDir ← match ← IO.getEnv "IX_PROVER_KEY_CACHE" with
      | some d => if !d.isEmpty then pure d else pure ""
      | none =>
        let nvme : System.FilePath := "/opt/dlami/nvme"
        if ← nvme.isDir then pure (nvme / "ix-prover-key-cache").toString
        else pure ""
    let lines ← StarkShrinker.exportTiling2PinsRaw bundleDir outDir hasDevice device cacheDir
    IO.print lines
    return 0
  let targets : Array Ix.FormalProver.Target := #[.ixvm, .verifier, .aggregation]
  let selected ← selectAll default (← Ix.FormalProver.Registry.new) targets
  if let ["--export", dir] := args then
    IO.FS.createDirAll dir
    for (target, s) in targets.zip selected do
      let system ← s.system
      let name := generatedName target
      IO.FS.writeBinFile (System.FilePath.mk dir / s!"{name}.rust.key.bin") (← system.key)
      IO.FS.writeBinFile (System.FilePath.mk dir / s!"{name}.rust.source.bin")
        (← system.fixedSource)
      IO.eprintln s!"{name}: wrote the key and the fixed source to {dir}"
    return 0
  let pins ← (targets.zip selected).mapM fun (target, s) => do
    let system ← s.system
    let entry ← entryIndex target system
    return ({ program := generatedName target, identity := hexOfBytes (← s.program.identity)
              key := FormalKeys.keyDigest (← system.key), entry } : FormalKeys.Pin)
  let some verifier := (targets.zip selected).find? (·.1 == .verifier)
    | throw (IO.userError "no verifier program selected")
  let shrinker ← StarkShrinker.aiurPinLines verifier.2.path (← verifier.2.program.identity)
  IO.print (FormalKeys.render pins shrinker)
  return 0
