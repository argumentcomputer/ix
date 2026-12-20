module

public import Cli
public import Ix.Cli.CheckLeanCmd
public import Ix.Cli.KernelLimits
public import Ix.Cli.Options
public import Ix.HostAdmission
public import Ix.Store

/-! # Host Admission Statement Replay (`ixck verify-host`)

Authenticates a stored host admission statement by content address and replays complete
IxCK artifact admission on the supplied `.ixe` file under the kernel limits (`Ix.Cli.KernelLimits`).
Primary entrypoint is `ixck verify-host`; `ix verify-host` is retained as a one-release deprecated
alias (`deprecatedVerifyHostCmd`). -/

public section

namespace Ix.Cli.VerifyHostCmd

/-- Replay authenticates the statement and checks the admitted records
against the original envelope in either receipt format. -/
def verifyFile (checker : Option Address) (address : Address) (bytes file : ByteArray)
    (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (pins : Ix.Kernel.Admission.RolePins) :
    Except Ix.HostAdmission.Error (Σ s, Ix.HostAdmission.Checked s artifact limits) := do
  let out ← match checker with
    | some build => Ix.HostAdmission.V2.verifyAddressed build address bytes artifact limits pins
    | none => Ix.HostAdmission.verifyAddressed address bytes artifact limits pins
  unless Ix.HostAdmission.FileFrame.check file artifact out.1.contentRoot do
    throw (.identity "host statement: file framing differs from the admitted artifact")
  return out

open Ix.Cli.KernelLimits in
/-- The replay, on the thread `runVerifyHostCmd` sized for it: the artifact
loaded (every record scanned before it is decoded), its role binding compared
with the default role table (`CheckLeanCmd.bindingGate`), and admitted again
under the settings and `CheckLeanCmd.rolePins allowCustom`. -/
def replay (address : Address) (bytes raw : ByteArray) (settings : Ix.Kernel.Host.Resolved)
    (allowCustom : Bool := false) (v2 : Bool := false) : IO UInt32 := do
  let decline (r : Ix.Kernel.Admission.Resource) : IO UInt32 := do
    IO.eprintln s!"[verify-host] {Ix.Kernel.Host.declineMessage settings r}"
    return Ix.Kernel.Host.exitDeclined
  let env ← match Ixon.deEnvVerifiedForVerify raw settings.limits.maxDepth
      (settings.limits.workers.getD 32) with
    | .ok value => pure value
    | .error message =>
      if let some r := loaderLimitOf message then return (← decline r)
      IO.eprintln s!"[verify-host] {message}"; return 3
  -- the binding, against the default role table (`CheckLeanCmd.bindingGate`), before the
  -- replay; a binding that does not admit is refused by the replay itself
  if let some rawBinding := env.roleBinding then
    if let .ok table := Ix.Kernel.Admission.admitBinding Address.admissionHash
        ⟨rawBinding.address, rawBinding.bytes⟩ then
      let comparison ← IO.ofExcept (CheckLeanCmd.compareBinding (some rawBinding.address) table)
      if let .error e ← CheckLeanCmd.bindingGate comparison "[verify-host]" allowCustom then
        IO.eprintln s!"[verify-host] {e.message}"
        return e.exitCode
  let checker? ← if v2 then some <$> Ix.HostAdmission.V2.buildId else pure none
  let pins := CheckLeanCmd.rolePins allowCustom
  match ← IO.lazyPure fun _ => verifyFile checker? address bytes raw env settings.limits pins with
  | .error error =>
    if let some r := hostLimitOf error then return (← decline r)
    IO.eprintln s!"[verify-host] {error}"; return 3
  | .ok ⟨statement, checked⟩ =>
    IO.println "[verify-host] published names not compared"
    let count := checked.run.prepared.records.length
    match statement.kind with
    | .logical => IO.println s!"[verify-host] {address}: logical admission replayed for all {count} records"
    | .tiered .. =>
      IO.println s!"[verify-host] {address}: admission replayed for all {count} records; {checked.run.typed.length} tier constants typed only"
      let tier ← IO.ofExcept (CheckLeanCmd.tierNotice env)
      tier.print "[verify-host]"
      if tier.active then return CheckLeanCmd.exitTier
    return 0

/-- A stored host statement is untrusted input. Both read paths authenticate
the requested address and replay admission of the complete supplied artifact,
under the kernel's limits (`--max-*`, `--level-budget`, `--workers`, `IX_KERNEL_*`;
`ixck check`'s defaults), on a thread sized from them. The artifact's role
binding is compared with the default role table first (`CheckLeanCmd.bindingGate`,
on the table the binding's admission gives, which the replay admits again), so a
binding that moves a pinned role is refused before the replay; with
`--allow-custom-literal-support` the replay runs the kernel's strict admission
under `RolePins.trustAnchors` (`CheckLeanCmd.rolePins`), allowing custom
literal-support bindings while still refusing moved `True` or `True.intro`. A
v1 host statement omits the initial limits. Tighter limits can cause a decline
(exit 6). With `--v2` the statement must match local settings and build identity. -/
def runVerifyHostCmd (p : Cli.Parsed) : IO UInt32 := do
  let some expected := p.positionalArg? "statement"
    | p.printError "error: must specify <statement> address"; return 2
  let some address := Address.fromString (expected.as! String) | do
    IO.eprintln "[verify-host] statement address must be 64 hexadecimal characters"
    return 2
  let some path := p.positionalArg? "path"
    | p.printError "error: must specify <path> to a .ixe artifact"; return 2
  let settings ← match ← Ix.Cli.KernelLimits.resolveCli CheckLeanCmd.artifactLimits p with
    | .ok s => pure s
    | .error e => IO.eprintln s!"[verify-host] {e}"; return 2
  try
    if let some h := Ix.Kernel.Host.header settings then IO.eprintln s!"[verify-host] {h}"
    if let some why ← Ix.Cli.KernelLimits.prepareThreads settings then
      IO.eprintln s!"[verify-host] {why}"; return 2
    let bytes ← match p.flag? "statement-file" with
      | some file => IO.FS.readBinFile (file.as! String)
      | none => StoreIO.toIO (Store.read address)
    let raw ← IO.FS.readBinFile (path.as! String)
    let allowCustom := p.hasFlag "allow-custom-literal-support"
    Ix.Cli.KernelLimits.onKernelThread (replay address bytes raw settings allowCustom (p.hasFlag "v2"))
  catch error => IO.eprintln s!"[verify-host] {error}"; return 1

end Ix.Cli.VerifyHostCmd

open Ix.Cli.VerifyHostCmd Ix.Cli.Options in
def verifyHostCmd : Cli.Cmd :=
  withFlags `[Cli|
    "verify-host" VIA runVerifyHostCmd;
    "Authenticate a host admission statement and replay complete artifact admission (exit 0 ok, 3 refused, 6 limit, 9 tier, 2 usage, 1 infra)."
    FLAGS:
      "v2"; "Require IXHC v2 with this executable digest, reference table, pin policy and limits. Default replay accepts only v1."
      "statement-file" : String; "Read expected statement bytes from this file instead of the store; its address is still checked."
      "allow-custom-literal-support"; "Replay under RolePins.trustAnchors (leaves literal-support roles unpinned while keeping True/True.intro pinned)."
    ARGS:
      statement : String; "Content address of the expected host admission statement."
      path : String; "Path to the complete .ixe artifact to admit again."
  ] kernelLimitFlags

end
