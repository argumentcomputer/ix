module

public import Cli
public import Ix.Cli.CheckLeanCmd
public import Ix.Cli.KernelLimits
public import Ix.HostAdmission
public import Ix.Store

/-! # Host Admission Statement Replay (`ixck verify-host`)

Authenticates a stored host admission statement by content address and replays complete
IxCK artifact admission on the supplied `.ixe` file under the kernel limits (`Ix.Cli.KernelLimits`).
Primary entrypoint is `ixck verify-host`; `ix verify-host` is retained as a one-release deprecated
alias (`deprecatedVerifyHostCmd`). -/

public section

namespace Ix.Cli.VerifyHostCmd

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
  let parts ← match Ixon.deEnvVerifiedLazy raw settings.limits.maxDepth with
    | .ok value => pure value
    | .error message =>
      if let some r := loaderLimitOf message then return (← decline r)
      IO.eprintln s!"[verify-host] {message}"; return 3
  -- the binding, against the default role table (`CheckLeanCmd.bindingGate`), before the
  -- replay; a binding that does not admit is refused by the replay itself
  if let some rawBinding := parts.env.roleBinding then
    if let .ok table := Ix.Kernel.Admission.admitBinding Address.admissionHash
        ⟨rawBinding.address, rawBinding.bytes⟩ then
      let comparison ← IO.ofExcept (CheckLeanCmd.compareBinding (some rawBinding.address) table)
      if let .error e ← CheckLeanCmd.bindingGate comparison "[verify-host]" allowCustom then
        IO.eprintln s!"[verify-host] {e.message}"
        return e.exitCode
  let checker? ← if v2 then some <$> Ix.HostAdmission.V2.buildId else pure none
  let pins := CheckLeanCmd.rolePins allowCustom
  match ← IO.lazyPure fun _ =>
      match checker? with
      | some checker =>
        Ix.HostAdmission.V2.verifyAddressed checker address bytes parts.env settings.limits pins
      | none => Ix.HostAdmission.verifyAddressed address bytes parts.env settings.limits pins with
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
      let tier ← IO.ofExcept (CheckLeanCmd.tierNotice parts.env)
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
  let some expected := p.positionalArg? "statement" | return 2
  let some address := Address.fromString (expected.as! String) | do
    IO.eprintln "[verify-host] statement address must be 64 hexadecimal characters"
    return 2
  let some path := p.positionalArg? "path" | return 2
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

/-- Deprecation notice printed to stderr when invoked via the legacy `ix verify-host` alias. -/
def deprecatedVerifyHostNotice : String :=
  "warning: `ix verify-host` is deprecated and will be removed in a future release; use `ixck verify-host` instead"

/-- Legacy `ix verify-host` alias: prints a deprecation notice to stderr and runs `runVerifyHostCmd`. -/
def runDeprecatedVerifyHostCmd (p : Cli.Parsed) : IO UInt32 := do
  IO.eprintln deprecatedVerifyHostNotice
  runVerifyHostCmd p

end Ix.Cli.VerifyHostCmd

open Ix.Cli.VerifyHostCmd in
def verifyHostCmd : Cli.Cmd := `[Cli|
  "verify-host" VIA runVerifyHostCmd;
  "Authenticate a host admission statement and replay complete artifact admission. The artifact's role binding is printed and compared with the default role table; one that puts a literal-support role elsewhere than the default table's record is refused (exit 3) unless --allow-custom-literal-support, and one that puts True or True.intro elsewhere is always refused (exit 3). Published names are not compared. Exit 9 indicates successful replay with a tier axiom or a main in the typing tier. Exit 0: replayed without a tier warning; 3: the statement or the artifact was refused; 6: declined by a kernel limit, which the message names with the flag and variable that raise it; 2: usage, including a malformed limit and a run whose threads cannot fit the address-space limit; 1: infrastructure"
  FLAGS:
    "v2"; "Require IXHC v2 with this executable digest, reference table, pin policy and limits. Default replay accepts only v1"
    "statement-file" : String; "Read expected statement bytes from this file instead of the store; its address is still checked"
    "allow-custom-literal-support"; "Accept a statement whose role binding puts a literal-support role elsewhere than the default table's record (see ixck check --help): the replay's strict admission then runs under RolePins.trustAnchors, leaving String, String.ofList, List, List.nil, List.cons, Char and Char.ofNat unpinned while still pinning True and True.intro to the default role table (moved True or True.intro is always refused); the run prints a warning naming the unpinned roles"
    workers : String; "Bound on the tasks of the entry's phase B (else IX_KERNEL_WORKERS; default unbounded)"
    "max-records" : String; "Kernel limit: records in the artifact (else IX_KERNEL_MAX_RECORDS; default 4194304)"
    "max-blobs" : String; "Kernel limit: blobs in the artifact (else IX_KERNEL_MAX_BLOBS; default 4194304)"
    "max-total-bytes" : String; "Kernel limit: payload bytes of records and blobs (else IX_KERNEL_MAX_TOTAL_BYTES; default 17179869184)"
    "max-record-bytes" : String; "Kernel limit: one record's payload bytes (else IX_KERNEL_MAX_RECORD_BYTES; default 268435456)"
    "max-record-univ-nodes" : String; "Kernel limit: one record's universe nodes, expanded (else IX_KERNEL_MAX_RECORD_UNIV_NODES; default 67108864)"
    "max-depth" : String; "Kernel limit: how deep a record nests, as stored and with shares expanded (else IX_KERNEL_MAX_DEPTH; default 16384); the threads get 16 KiB of stack per level, at least 256 MiB"
    "level-budget" : String; "Kernel limit: work budget per one-directional universe-level comparison (else IX_KERNEL_LEVEL_BUDGET; default 65536)"
  ARGS:
    statement : String; "Content address of the expected host admission statement"
    path : String; "Path to the complete .ixe artifact to admit again"
]

/-- One-release deprecated `ix verify-host` alias pointing users to `ixck verify-host`. -/
def deprecatedVerifyHostCmd : Cli.Cmd :=
  .init { verifyHostCmd.meta with
    description := "DEPRECATED (use `ixck verify-host` instead): " ++ verifyHostCmd.meta.description }
    Ix.Cli.VerifyHostCmd.runDeprecatedVerifyHostCmd verifyHostCmd.subCmds verifyHostCmd.extension?

end
