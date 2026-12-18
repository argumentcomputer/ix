module
public import Cli
public import Ix.Cli.FormalAiur
public import Ix.Cli.Options
public import Ix.Claim
public import Ix.ClaimContext
public import Ix.IxVM.ClaimHarness
public import Ix.Ixon
public import Ix.Store
public import Lean.Data.Json

/-! # `ix prove binding`: Role-Binding Claim Prover CLI

Proves the `binding` claim for an `.ixe` environment's role binding (showing the table binds
every role and each bound constant meets its specification in this specification set).
Mounted as a symmetric subcommand of `ix prove`. -/

public section

namespace Ix.Cli.ProveBindingCmd

open Ix.Cli.Options

def runProveBinding (p : Cli.Parsed) : IO UInt32 := do
  try
    FormalAiur.rejectIxvmACompiledConflict p
    FormalAiur.checkDevKeysIxvmGuard p
  catch e =>
    IO.eprintln s!"{e}"; return exitUsage
  let some ixeArg := p.positionalArg? "ixe"
    | p.printError "error: must specify <ixe>"; return exitUsage
  let path := ixeArg.as! String
  try
    let bytes ← IO.FS.readBinFile path
    let env ← match Ixon.deEnvAnon bytes with
      | .error e => IO.eprintln s!"Failed to deserialize {path}: {e}"; return exitError
      | .ok env => pure env
    let some binding := env.roleBinding
      | IO.eprintln s!"{path} carries no role binding; a binding claim names one"; return exitError
    let env ← match IxVM.ClaimHarness.withRoleTable env binding.bytes with
      | .error e => IO.eprintln s!"role table support: {e}"; return exitError
      | .ok env => pure env
    let ctx ← IO.ofExcept (Ix.ClaimContext.ofBinding binding.address)
    let claim := Ix.Claim.binding ctx.spec ctx.binding
    let witness ← match IxVM.ClaimHarness.buildClaimWitness env claim {} with
      | .error e => IO.eprintln s!"binding claim witness: {e}"; return exitError
      | .ok w => pure w
    let selected ← FormalAiur.artifact p (← FormalProver.Registry.new)
    FormalAiur.checkCompiledProvingIdentity p selected
    let options ← FormalAiur.hostOptions p
    unless p.hasFlag "json" do
      IO.println s!"Proving the binding claim for {binding.address}"
      (← IO.getStdout).flush
    let result ← FormalAiur.one p selected options "prove" claim
      (fun _ => FormalAiur.bufferRequest witness.input witness.inputIOBuffer)
      s!"binding claim for {binding.address}"
    let some address := result.address
      | IO.eprintln s!"binding claim failed with status {result.code}"; return exitError
    let wrapperBytes ← StoreIO.toIO (Store.read address)
    let out : String := match p.flag? "out" with
      | some flag => flag.as! String
      | none => s!"binding-{binding.address}.proof"
    writeAtomic out wrapperBytes
    if p.hasFlag "json" then
      IO.println (Lean.Json.mkObj [
        ("ok", Lean.Json.bool true),
        ("binding", Lean.Json.str (toString binding.address)),
        ("proof", Lean.Json.str (toString address)),
        ("out", Lean.Json.str out)
      ]).compress
    else
      IO.println s!"{address} written to {out}"
    return exitOk
  catch e =>
    IO.eprintln s!"error: {e.toString}"
    return exitError

end Ix.Cli.ProveBindingCmd

open Ix.Cli.ProveBindingCmd Ix.Cli.Options in
def proveBindingCmd : Cli.Cmd :=
  withFlags `[Cli|
    binding VIA runProveBinding;
    "Prove the `binding` claim for the role binding carried by an `.ixe` (pass via `--binding-proof` to `ix prove env`, `ix aggregate`, or `ix verify`)."

    FLAGS:
      "max-ram" : Nat; "Positive prover RAM budget in GiB (omit for default: 80% of physical/cgroup RAM)."
      "gpu-device" : Nat; "CUDA device index (requires a CUDA build)."
      "shard-rows" : Nat; "Maximum rows per function/memory chip per trace shard (power of two; default 0)."
      "retention" : String; "Trace-shard retention policy: `auto`, `retain`, or `regenerate`."
      "no-index"; "Do not record the proof in the shard-proof index."

    ARGS:
      ixe : String; "Path to a bound `.ixe` file."
  ] (#[
    outFlag "Output proof file path (default: `binding-<binding-hash>.proof`). Also persisted to the store.",
    jsonFlag
  ] ++ ixvmBackendFlags)

open Ix.Cli.Options in
def devProveBindingCmd : Cli.Cmd :=
  renameCmd (withFlags proveBindingCmd ixvmDevOnlyFlags) "binding"
    (some "Developer variant of `ix prove binding` enabling `--dev-keys` and `--allow-uncertified-ixvm` (not production-secure).")

end
