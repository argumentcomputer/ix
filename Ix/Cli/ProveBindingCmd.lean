module
public import Cli
public import Ix.Cli.FormalAiur
public import Ix.Claim
public import Ix.ClaimContext
public import Ix.IxVM.ClaimHarness
public import Ix.Ixon
public import Ix.Store

/-! # `ix prove-binding`: Role-Binding Claim Prover CLI

Proves the `binding` claim for an `.ixe` environment's role binding (showing the table binds
every role and each bound constant meets its specification in this specification set).
Because the claim depends only on the specification digest and table hash, one proof serves
every aggregate over that binding (`ix aggregate --binding-proof`, `ix prove --lanes
--binding-proof`, or `ix verify --binding-proof`). Supports default compiled `IxVM-C`
and `--ixvm-a` artifacts. -/

public section

namespace Ix.Cli.ProveBindingCmd

def runProveBinding (p : Cli.Parsed) : IO UInt32 := do
  try
    FormalAiur.rejectIxvmACompiledConflict p
    FormalAiur.checkDevKeysIxvmGuard p
  catch e =>
    IO.eprintln s!"{e}"; return 1
  let some ixeArg := p.positionalArg? "ixe"
    | p.printError "error: must specify <ixe>"; return 1
  let path := ixeArg.as! String
  let bytes ← IO.FS.readBinFile path
  let env ← match Ixon.deEnvAnon bytes with
    | .error e => IO.eprintln s!"Failed to deserialize {path}: {e}"; return 1
    | .ok env => pure env
  let some binding := env.roleBinding
    | IO.eprintln s!"{path} carries no role binding; a binding claim names one"; return 1
  -- The table's own support (its roles' records, the evidence theorems and
  -- their closures) wherever the environment lacks it.
  let env ← match IxVM.ClaimHarness.withRoleTable env binding.bytes with
    | .error e => IO.eprintln s!"role table support: {e}"; return 1
    | .ok env => pure env
  let ctx ← IO.ofExcept (Ix.ClaimContext.ofBinding binding.address)
  let claim := Ix.Claim.binding ctx.spec ctx.binding
  let witness ← match IxVM.ClaimHarness.buildClaimWitness env claim {} with
    | .error e => IO.eprintln s!"binding claim witness: {e}"; return 1
    | .ok w => pure w
  let selected ← FormalAiur.artifact p (← FormalProver.Registry.new)
  FormalAiur.checkCompiledProvingIdentity p selected
  let options ← FormalAiur.hostOptions p
  IO.println s!"Proving the binding claim for {binding.address}"
  (← IO.getStdout).flush
  let result ← FormalAiur.one p selected options "prove" claim
    (fun _ => FormalAiur.bufferRequest witness.input witness.inputIOBuffer)
    s!"binding claim for {binding.address}"
  let some address := result.address
    | IO.eprintln s!"binding claim failed with status {result.code}"; return 1
  let wrapperBytes ← StoreIO.toIO (Store.read address)
  let out : String := match p.flag? "out" with
    | some flag => flag.as! String
    | none => s!"binding-{binding.address}.proof"
  IO.FS.writeBinFile out wrapperBytes
  IO.println s!"{address} written to {out}"
  return 0

end Ix.Cli.ProveBindingCmd

open Ix.Cli.ProveBindingCmd in
def proveBindingCmd : Cli.Cmd := `[Cli|
  "prove-binding" VIA runProveBinding;
  "Prove the `binding` claim for the role binding an .ixe carries: the table binds every role and each bound constant meets its specification. One proof serves every aggregate over that binding; pass it to `ix aggregate --binding-proof` or `ix prove --lanes --binding-proof`, or check it beside claims proven with `--assume-binding` with `ix verify --binding-proof`."

  FLAGS:
    out : String; "Where to write the proof (an `Ixon.Proof`; default `binding-<binding hash>.proof`). It is also persisted to `~/.ix/store/`."
    "max-ram" : Nat; "Prover RAM budget in GiB (default 0: MemTotal less 20%); over-budget executions prove as trace shards."
    "aiur-artifact" : String; "Trusted exported IxVM artifact (admitted as compiled IxVM-C by default, or as Aiur-authored IxVM-A with --ixvm-a; otherwise resolve/cache default artifacts)."
    "aiur-artifact-digest" : String; "Refuse an IxVM artifact whose BLAKE3 digest is not this one."
    "ixvm-a"; "Use the isolated independent-TCB Aiur-authored IxVM-A backend instead of the default compiled IxVM-C backend."
    "ixvm-compiled" : String; "Override the default compiled IxVM-C artifact with an explicit IxCCAiur-compiled `.ixa` artifact (`ixcc-aiur --certified-build --preset ixvm`); verifies `<path>.pin.json` (or --ixvm-compiled-pin) fail-closed."
    "ixvm-compiled-pin" : String; "Explicit `ixcc-aiur-pin/1` JSON pin file for default compiled IxVM-C / --ixvm-compiled (default: `<--ixvm-compiled>.pin.json`)."
    "ixvm-compiled-pin-digest" : String; "Pin the 64-hex BLAKE3 digest of the `.ixa.pin.json` file bytes (or IX_IXVM_COMPILED_PIN_DIGEST)."
    "ixvm-compiled-digest" : String; "Refuse a compiled IxVM-C artifact whose BLAKE3 digest is not these 64 hex digits (or IX_IXVM_COMPILED_DIGEST)."
    "ixvm-compiled-vk-digest" : String; "Pin the 64-hex BLAKE3 digest of the compiled IxVM Protocol v6 verifying key (or IX_IXVM_COMPILED_VK_DIGEST)."
    "ixvm-compiled-entry" : Nat; "Pin the compiled IxVM entry function index (checked against the loaded artifact and/or `ixvm-c` pin)."
    "allow-uncertified-ixvm"; "With default compiled IxVM-C (or --ixvm-compiled): explicitly opt in to an uncertified compiled IxVM artifact."
    "dev-keys"; "With an explicit custom compiled IxVM-C override (--ixvm-compiled, --aiur-artifact, or non-pinned IX_IXVM_COMPILED_ARTIFACT): allow an unpinned compiled IxVM artifact (bare --dev-keys cannot bypass the committed ixvm-c pin; unsupported with --ixvm-a; not production-secure)."
    "gpu-device" : Nat; "Use this CUDA device with the Aiur host (requires a CUDA build)."
    "shard-rows" : Nat; "Maximum rows per function/memory chip per trace shard (power of two; default 0)."
    "retention" : String; "What the batch keeps between its two rounds: auto, retain, or regenerate."
    "no-index"; "Do not record the proof in the shard-proof index."

  ARGS:
    ixe : String; "Path to an .ixe that carries the role binding."
]

end
