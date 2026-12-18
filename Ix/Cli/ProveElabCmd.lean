module
public import Cli
public import Ix.Cli.FormalAiur
public import Ix.Cli.Options
public import Ix.Claim
public import Ix.Ixon.ElabClaim
public import Ix.Frontend.Circuit.Witness
public import Ix.Store
public import Lean.Data.Json

/-! # `ix prove elab`: Certified Frontend Elaboration Claim Prover CLI

Generates a Protocol `v6` STARK proof (`Ixon.Proof` under tag `0xF8 0x02`
wrapping `Ix.Claim.elab`) for a `.ix` source file (or pre-built `ElabClaim`
and syntax/source blob) using one of the four certified `VerifyParams`-ABI
frontend circuits (`verifyParsePure`, `verifyElabStxPure`, `verifyElabPure`,
`verifyElabIxonLitePure`).

Mounted as a symmetric subcommand of `ix prove`. -/

public section

namespace Ix.Cli.ProveElabCmd

open Ix.Cli.Options
open Ix.Frontend.Circuit.Witness

private def parseOutputKind (s : String) : Except String Ixon.ElabOutputKind :=
  match s with
  | "parse" | "parseOnly" => .ok .parseOnly
  | "alpha" | "alphaEnv"  => .ok .alphaEnv
  | "ixon"  | "ixonEnv"   => .ok .ixonEnv
  | "single" | "singleConst" => .ok .singleConst
  | other => .error s!"invalid --kind '{other}' (expected parse, alpha, ixon, or single)"

private def invocationToBuffer (inv : Ix.AiurInvocation.Invocation) : Array Aiur.G × Aiur.IOBuffer :=
  let input := inv.args.map fun n => Aiur.G.ofNat n
  let buf := inv.streams.foldl (init := (default : Aiur.IOBuffer)) fun acc s =>
    acc.extend (Aiur.G.ofNat s.channel) (s.key.map Aiur.G.ofNat) (s.values.map Aiur.G.ofNat)
  (input, buf)

def runProveElab (p : Cli.Parsed) : IO UInt32 := do
  let sourceArg? := p.positionalArg? "source"
  let claimPath? := (p.flag? "claim").map (·.as! String)
  let stxPath? := (p.flag? "stx").map (·.as! String)
  let circuitOverride? ← match (p.flag? "frontend-circuit").map (·.as! String) with
    | none => pure none
    | some raw =>
      match FrontendCircuitKind.ofString? raw with
      | some k => pure (some k)
      | none =>
        IO.eprintln s!"error: invalid --frontend-circuit '{raw}' (expected parse, elab-stx, elab, or ixon-lite)"
        return exitUsage
  if sourceArg?.isNone && stxPath?.isNone then
    p.printError "error: must specify <source.ix> (or --stx <stx.bin> with --claim <claim.bin>)"
    return exitUsage
  try
    let (elabClaim, kind, inv) ← match claimPath? with
      | some cPath =>
        let claimBytes ← IO.FS.readBinFile cPath
        let ec ← IO.ofExcept (Ixon.ElabClaim.de claimBytes)
        let k ← match circuitOverride? with
          | some k => pure k
          | none => IO.ofExcept (selectForClaim ec)
        let blobBytes ← match k with
          | .elabStx =>
            let some sp := stxPath?
              | throw (IO.userError "elab-stx claim with --claim requires --stx <stx.bin>")
            IO.FS.readBinFile sp
          | _ =>
            let some srcArg := sourceArg?
              | throw (IO.userError s!"{k.programName} with --claim requires <source.ix>")
            IO.FS.readBinFile (srcArg.as! String)
        let (inv, _) ← IO.ofExcept (buildInvocation k ec blobBytes)
        pure (ec, k, inv)
      | none =>
        let some srcArg := sourceArg?
          | throw (IO.userError "must specify <source.ix>")
        let srcText ← IO.FS.readFile (srcArg.as! String)
        let outKind ← match (p.flag? "kind").map (·.as! String) with
          | some ks => IO.ofExcept (parseOutputKind ks)
          | none =>
            match circuitOverride? with
            | some .parse => pure .parseOnly
            | some .elab | some .elabStx => pure .alphaEnv
            | some .elabIxonLite | none => pure .ixonEnv
        let seedPrelude := !p.hasFlag "no-prelude" && outKind != .parseOnly
        let includeSyntax := p.hasFlag "with-syntax" || circuitOverride? == some .elabStx
        let includeExports := p.hasFlag "with-exports"
        let compositionalStx := circuitOverride? == some .elabStx
        let built ← IO.ofExcept (buildFromSource srcText outKind seedPrelude includeSyntax
          includeExports (compositionalStx := compositionalStx))
        let k := circuitOverride?.getD built.circuitKind
        let inv ← if k == built.circuitKind then pure built.invocation
          else Prod.fst <$> IO.ofExcept (buildInvocation k built.claim built.blobBytes)
        pure (built.claim, k, inv)
    if let some cOut := (p.flag? "claim-out").map (·.as! String) then
      writeAtomic cOut (Ixon.ElabClaim.ser elabClaim)
    let (path, pin) ← FormalAiur.resolveCompiledFrontendArtifact p kind
    let registry ← FormalProver.Registry.new
    let selected := { ← FormalAiur.Selected.load registry path with compiledPin? := some pin }
    let livePkgAddr ← FormalAiur.checkLoadedProgramIdentity selected pin
    let system ← selected.system
    let (key, index, channel) ← system.identity false
    unless channel == Aiur.functionChannel.n do
      throw (IO.userError s!"unexpected formal call namespace: expected {Aiur.functionChannel.n}, got {channel}")
    if let .error err := Ix.Cert.MultiStark.StarkKey.validateV6 key then
      throw (IO.userError s!"{kind.programName} verifying key failed pure-Lean v6 validation: {err}")
    let explicitPkg? ← ((p.flag? "frontend-digest").map (·.as! String)).mapM
      (FormalKeys.normalizeHex64 "--frontend-digest")
    let explicitVk? ← ((p.flag? "frontend-vk-digest").map (·.as! String)).mapM
      (FormalKeys.normalizeHex64 "--frontend-vk-digest")
    let cliEntry? := (p.flag? "frontend-entry").map (·.as! Nat)
    let allowDevKeys ← FormalAiur.devKeysForFrontend p kind
    FormalAiur.checkCompiledVkConsistency explicitVk? pin.vkBlake3?
    let _ ← FormalKeys.checkCompiledFrontend kind.programName livePkgAddr key index
      explicitPkg? explicitVk? (pin.vkBlake3?.map toString) cliEntry? allowDevKeys pin.entryIndex?
    let options ← FormalAiur.hostOptions p
    let claim := Ix.Claim.elab elabClaim
    let claimDigest := Address.blake3 (Ix.Claim.ser claim)
    let mode := if p.hasFlag "exec-only" then "execute" else "prove"
    let (inputG, ioBuf) := invocationToBuffer inv
    unless p.hasFlag "json" do
      IO.println s!"[{kind.programName}] {mode} ElabClaim {claimDigest} (kind={repr elabClaim.kind}, output={elabClaim.outputAddr})"
      (← IO.getStdout).flush
    let result ← FormalAiur.one p selected options mode claim
      (fun _ => FormalAiur.bufferRequest inputG ioBuf "IxVM::verify_claim")
      s!"{kind.programName} elab claim {claimDigest}"
    if mode == "execute" then
      if result.code != 0 then
        IO.eprintln s!"{kind.programName} execution failed with status {result.code}"
        return exitError
      if p.hasFlag "json" then
        IO.println (Lean.Json.mkObj [
          ("ok", Lean.Json.bool true),
          ("mode", Lean.Json.str "execute"),
          ("checkOnly", Lean.Json.bool true),
          ("proofProduced", Lean.Json.bool false),
          ("proofVerified", Lean.Json.bool false),
          ("theorem", Lean.Json.null),
          ("circuit", Lean.Json.str kind.programName),
          ("claim", Lean.Json.str (toString claimDigest)),
          ("source", Lean.Json.str (toString elabClaim.sourceAddr)),
          ("output", Lean.Json.str (toString elabClaim.outputAddr))
        ]).compress
      else
        IO.println s!"exec-only: {kind.programName} executed ElabClaim {claimDigest} (execution only; no proof produced or verified; theorem: none)"
      return exitOk
    let some address := result.address
      | IO.eprintln s!"{kind.programName} proving failed with status {result.code}"; return exitError
    let wrapperBytes ← StoreIO.toIO (Store.read address)
    let out : String := match p.flag? "out" with
      | some flag => flag.as! String
      | none => s!"elab-{claimDigest}.proof"
    writeAtomic out wrapperBytes
    if p.hasFlag "json" then
      IO.println (Lean.Json.mkObj [
        ("ok", Lean.Json.bool true),
        ("circuit", Lean.Json.str kind.programName),
        ("claim", Lean.Json.str (toString claimDigest)),
        ("source", Lean.Json.str (toString elabClaim.sourceAddr)),
        ("output", Lean.Json.str (toString elabClaim.outputAddr)),
        ("proof", Lean.Json.str (toString address)),
        ("out", Lean.Json.str out)
      ]).compress
    else
      IO.println s!"{address} written to {out}"
    return exitOk
  catch e =>
    IO.eprintln s!"error: {e.toString}"
    return exitError

private def proveElabDevOnlyFlags : Array Cli.Flag := #[
  boolFlag "allow-uncertified-ixvm" "Opt in to an uncertified frontend artifact (not covered by frontend soundness theorems).",
  boolFlag "dev-keys" "Allow unpinned development frontend artifact/keys (not production-secure)."
]

end Ix.Cli.ProveElabCmd

open Ix.Cli.ProveElabCmd Ix.Cli.Options in
def proveElabCmd : Cli.Cmd :=
  withFlags `[Cli|
    "elab" VIA runProveElab;
    "Prove a frontend `ElabClaim` (`0xE8 0x0B`) with a certified frontend circuit (`verifyParsePure`, `verifyElabStxPure`, `verifyElabPure`, or `verifyElabIxonLitePure`)."

    FLAGS:
      "kind" : String; "ElabClaim output kind: `parse`, `alpha`, `ixon` (default), or `single`."
      "no-prelude"; "Elaborate without seeding the standard Ix prelude (sets seedPrelude = false)."
      "with-syntax"; "Include canonical syntaxAddr (flags |= 0x04) in the ElabClaim."
      "with-exports"; "Include canonical exportsAddr (flags |= 0x08) in the ElabClaim."
      "claim" : String; "Path to an existing canonical ElabClaim (0xE8 0x0B) file to prove."
      "stx" : String; "Path to canonical syntax wire bytes (for compositional `elab-stx` with `--claim`)."
      "claim-out" : String; "Also write canonical ElabClaim bytes to path."
      "exec-only"; "Execute the frontend circuit without generating a STARK proof."
      "max-ram" : Nat; "Positive prover RAM budget in GiB (omit for default: 80% of physical/cgroup RAM)."
      "gpu-device" : Nat; "CUDA device index (requires a CUDA build)."
      "shard-rows" : Nat; "Maximum rows per chip per trace shard (power of two; default 0)."
      "retention" : String; "Trace-shard retention policy: `auto`, `retain`, or `regenerate`."
      "no-index"; "Neither read nor write the shard-proof index."

    ARGS:
      source : String; "Path to `.ix` source file (required unless proving `--stx` with `--claim`)."
  ] (#[
    outFlag "Output proof file path (default: `elab-<claim-hash>.proof`). Also persisted to the store.",
    jsonFlag
  ] ++ frontendArtifactFlags)

open Ix.Cli.ProveElabCmd Ix.Cli.Options in
def devProveElabCmd : Cli.Cmd :=
  renameCmd (withFlags proveElabCmd proveElabDevOnlyFlags) "elab"
    (some "Developer variant of `ix prove elab` enabling `--dev-keys` and `--allow-uncertified-ixvm` (not production-secure).")

end
