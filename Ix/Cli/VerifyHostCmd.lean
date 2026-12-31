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

/-- Pure outcome of replaying an addressed host admission statement. `replay`
executes `replayPure` directly, prints `stdout`, `tier?`, and `stderr` in that
order, throws `IO.userError` on `.failed`, and otherwise returns `exitCode`. -/
inductive ReplayOutcome where
  | ok (stdout : Array String) (tier? : Option CheckLeanCmd.TierNotice)
  | refused (stdout : Array String) (tier? : Option CheckLeanCmd.TierNotice)
      (stderr : Array String) (code : UInt32)
  | failed (stdout : Array String) (tier? : Option CheckLeanCmd.TierNotice)
      (message : String)

def ReplayOutcome.stdout : ReplayOutcome → Array String
  | .ok out _ | .refused out .. | .failed out .. => out

def ReplayOutcome.tier? : ReplayOutcome → Option CheckLeanCmd.TierNotice
  | .ok _ t | .refused _ t .. | .failed _ t _ => t

def ReplayOutcome.stderr : ReplayOutcome → Array String
  | .ok .. | .failed .. => #[]
  | .refused _ _ err _ => err

@[expose] def ReplayOutcome.exitCode : ReplayOutcome → UInt32
  | .ok .. => 0
  | .refused _ _ _ code => code
  | .failed .. => 1

private def replayPureCore {E₁ E₂ : Type} {limits : Ix.Kernel.Admission.Limits}
    (envRes : Except String Ixon.Env)
    (loadLim : String → Option E₁)
    (gateOf : Ixon.Env → Except ReplayOutcome (Array String))
    (verOf : (env : Ixon.Env) → Except E₂
      ((statement : Ix.HostAdmission.Statement) ×
        Ix.HostAdmission.Checked statement env limits))
    (hostLim : E₂ → Option E₁)
    (tierOf : Ixon.Env → Except String CheckLeanCmd.TierNotice)
    (decline : Array String → E₁ → ReplayOutcome)
    (refuseLoad : String → ReplayOutcome)
    (refuseHost : Array String → E₂ → ReplayOutcome)
    (okLog : Array String → Nat → ReplayOutcome)
    (tierLine : Array String → Nat → Nat → Array String) : ReplayOutcome :=
  match envRes with
  | .error m => match loadLim m with | some r => decline #[] r | none => refuseLoad m
  | .ok env =>
    match gateOf env with
    | .error o => o
    | .ok lines =>
      match verOf env with
      | .error e => match hostLim e with | some r => decline lines r | none => refuseHost lines e
      | .ok ⟨s, c⟩ =>
        let ls := lines.push "[verify-host] published names not compared"
        match s.kind with
        | .logical => okLog ls c.run.prepared.records.length
        | .tiered .. =>
          let ls := tierLine ls c.run.prepared.records.length c.run.typed.length
          match tierOf env with
          | .error m => .failed ls none m
          | .ok t => if t.active then .refused ls (some t) #[] CheckLeanCmd.exitTier else .ok ls (some t)

private def gatePureCore {α β ε : Type} (rb : Option α)
    (admit : α → Except ε β)
    (cmp : α → β → Except String CheckLeanCmd.BindingComparison)
    (gateFn : CheckLeanCmd.BindingComparison → Array String × Except CheckLeanCmd.DriverError Unit) :
    Except ReplayOutcome (Array String) :=
  match rb with
  | none => .ok #[]
  | some rawBinding =>
    match admit rawBinding with
    | .error _ => .ok #[]
    | .ok table =>
      match cmp rawBinding table with
      | .error message => .error (.failed #[] none message)
      | .ok comparison =>
        let (lines, result) := gateFn comparison
        match result with
        | .error e => .error (.refused lines none #[s!"[verify-host] {e.message}"] e.exitCode)
        | .ok () => .ok lines

private theorem gatePureCore_err_ne_zero {α β ε : Type} {rb : Option α}
    {admit : α → Except ε β}
    {cmp : α → β → Except String CheckLeanCmd.BindingComparison}
    {gateFn : CheckLeanCmd.BindingComparison → Array String × Except CheckLeanCmd.DriverError Unit}
    {o : ReplayOutcome} (hG : gatePureCore rb admit cmp gateFn = .error o) :
    o.exitCode ≠ (0 : UInt32) := by
  have hOne : (1 : UInt32) ≠ 0 := by decide
  unfold gatePureCore at hG
  cases rb with
  | none => cases hG
  | some rawBinding =>
    dsimp only at hG
    cases hA : admit rawBinding with
    | error _ => rw [hA] at hG; cases hG
    | ok table =>
      rw [hA] at hG; dsimp only at hG
      cases hC : cmp rawBinding table with
      | error message => rw [hC] at hG; cases hG; exact hOne
      | ok comparison =>
        rw [hC] at hG; dsimp only at hG
        cases hB : gateFn comparison with
        | mk lines result =>
          rw [hB] at hG; dsimp only at hG
          cases result with
          | error e => cases hG; exact CheckLeanCmd.DriverError.exitCode_ne_zero e
          | ok _ => cases hG

private def gatePure (allowCustom : Bool) (env : Ixon.Env) : Except ReplayOutcome (Array String) :=
  gatePureCore env.roleBinding
    (fun rawBinding => Ix.Kernel.Admission.admitBinding Address.admissionHash
      ⟨rawBinding.address, rawBinding.bytes⟩)
    (fun rawBinding table => CheckLeanCmd.compareBinding (some rawBinding.address) table)
    (fun comparison => CheckLeanCmd.bindingGatePure comparison "[verify-host]" allowCustom)

private theorem gatePure_err_ne_zero (allowCustom : Bool) (env : Ixon.Env) (o : ReplayOutcome)
    (hG : gatePure allowCustom env = .error o) : o.exitCode ≠ (0 : UInt32) :=
  gatePureCore_err_ne_zero hG

open Ix.Cli.KernelLimits in
/-- Pure, total verdict helper executed by `replay` given the caller's optional
`--v2` checker executable digest: decodes and authenticates `raw`, checks the
role binding against the default role table (`CheckLeanCmd.bindingGatePure`),
replays `Ix.HostAdmission.V2.verifyAddressed` (v2, default) or
`Ix.HostAdmission.verifyAddressed` (v1, via `--v1`) under `settings.limits` and
`CheckLeanCmd.rolePins allowCustom`, and inspects `CheckLeanCmd.tierNotice` on
tiered statements. -/
def replayPure (address : Address) (bytes raw : ByteArray) (settings : Ix.Kernel.Host.Resolved)
    (allowCustom : Bool := false) (checker? : Option Address := none) : ReplayOutcome :=
  replayPureCore
    (Ixon.deEnvVerifiedForVerify raw settings.limits.maxDepth (settings.limits.workers.getD 32))
    loaderLimitOf
    (gatePure allowCustom)
    (fun env =>
      match checker? with
      | some checker =>
        Ix.HostAdmission.V2.verifyAddressed checker address bytes env
          settings.limits (CheckLeanCmd.rolePins allowCustom)
      | none =>
        Ix.HostAdmission.verifyAddressed address bytes env
          settings.limits (CheckLeanCmd.rolePins allowCustom))
    hostLimitOf
    CheckLeanCmd.tierNotice
    (fun stdout r => .refused stdout none #[s!"[verify-host] {Ix.Kernel.Host.declineMessage settings r}"]
      Ix.Kernel.Host.exitDeclined)
    (fun message => .refused #[] none #[s!"[verify-host] {message}"] 3)
    (fun lines error => .refused lines none #[s!"[verify-host] {error}"] 3)
    (fun lines count =>
      .ok (lines.push s!"[verify-host] {address}: logical admission replayed for all {count} records") none)
    (fun lines count typed =>
      lines.push s!"[verify-host] {address}: admission replayed for all {count} records; {typed} tier constants typed only")

/-- When `replayPure` yields exit code `0`, it returned `.ok` (never a `.failed`
error), `Ixon.deEnvVerifiedForVerify` decoded `raw` to `env`, and
`Ix.HostAdmission.V2.verifyAddressed` (`checker? = some checker`) or
`Ix.HostAdmission.verifyAddressed` (`checker? = none`) returned
`.ok ⟨statement, checked⟩` under `settings.limits` and
`CheckLeanCmd.rolePins allowCustom`; for tiered statements, `tierNotice env`
also succeeded with `active = false`. -/
private theorem replayPureCore_zero {E₁ E₂ : Type} {limits : Ix.Kernel.Admission.Limits}
    {envRes : Except String Ixon.Env}
    {loadLim : String → Option E₁}
    {gateOf : Ixon.Env → Except ReplayOutcome (Array String)}
    {verOf : (env : Ixon.Env) → Except E₂
      ((statement : Ix.HostAdmission.Statement) ×
        Ix.HostAdmission.Checked statement env limits)}
    {hostLim : E₂ → Option E₁}
    {tierOf : Ixon.Env → Except String CheckLeanCmd.TierNotice}
    {decline : Array String → E₁ → ReplayOutcome}
    {refuseLoad : String → ReplayOutcome}
    {refuseHost : Array String → E₂ → ReplayOutcome}
    {okLogOut : Array String → Nat → Array String}
    {tierLine : Array String → Nat → Nat → Array String}
    (h : (replayPureCore envRes loadLim gateOf verOf hostLim tierOf decline refuseLoad refuseHost
      (fun ls n => .ok (okLogOut ls n) none) tierLine).exitCode = (0 : UInt32))
    (hGate : ∀ env o, gateOf env = .error o → o.exitCode ≠ (0 : UInt32))
    (hDec : ∀ ls r, (decline ls r).exitCode ≠ (0 : UInt32))
    (hRL : ∀ m, (refuseLoad m).exitCode ≠ (0 : UInt32))
    (hRH : ∀ ls e, (refuseHost ls e).exitCode ≠ (0 : UInt32)) :
    (∃ stdout tier?,
      replayPureCore envRes loadLim gateOf verOf hostLim tierOf decline refuseLoad refuseHost
        (fun ls n => .ok (okLogOut ls n) none) tierLine = .ok stdout tier?) ∧
    ∃ (env : Ixon.Env) (statement : Ix.HostAdmission.Statement)
      (checked : Ix.HostAdmission.Checked statement env limits),
      envRes = .ok env ∧ verOf env = .ok ⟨statement, checked⟩ ∧
      (match statement.kind with
        | .logical => True
        | .tiered .. => ∃ tier, tierOf env = .ok tier ∧ tier.active = false) := by
  have hOne : (1 : UInt32) ≠ 0 := by decide
  unfold replayPureCore at h ⊢
  cases envRes with
  | error m =>
    cases hL : loadLim m with
    | some r => simp only [hL] at h; exact absurd h (hDec #[] r)
    | none => simp only [hL] at h; exact absurd h (hRL m)
  | ok env =>
    cases hG : gateOf env with
    | error o => simp only [hG] at h; exact absurd h (hGate env o hG)
    | ok lines =>
      simp only [hG] at h ⊢
      cases hV : verOf env with
      | error e =>
        simp only [hV] at h
        cases hL : hostLim e with
        | some r => simp only [hL] at h; exact absurd h (hDec lines r)
        | none => simp only [hL] at h; exact absurd h (hRH lines e)
      | ok w =>
        rcases w with ⟨s, c⟩
        simp only [hV] at h ⊢
        cases hK : s.kind with
        | logical =>
          exact ⟨⟨okLogOut (lines.push "[verify-host] published names not compared")
            c.run.prepared.records.length, none, rfl⟩, env, s, c, rfl, hV, by rw [hK]; trivial⟩
        | tiered lr tr =>
          simp only [hK] at h ⊢
          cases hT : tierOf env with
          | error m => simp only [hT] at h; exact absurd h hOne
          | ok t =>
            simp only [hT] at h ⊢
            cases hA : t.active with
            | true => simp only [hA, ↓reduceIte] at h; exact absurd h CheckLeanCmd.exitTier_ne_zero
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨⟨tierLine (lines.push "[verify-host] published names not compared")
                c.run.prepared.records.length c.run.typed.length, some t, rfl⟩,
                env, s, c, rfl, hV, by rw [hK]; exact ⟨t, hT, hA⟩⟩

theorem replayPure_zero (address : Address) (bytes raw : ByteArray)
    (settings : Ix.Kernel.Host.Resolved) (allowCustom : Bool)
    (checker? : Option Address)
    (h : (replayPure address bytes raw settings allowCustom checker?).exitCode = 0) :
    (∃ stdout tier?,
      replayPure address bytes raw settings allowCustom checker? = .ok stdout tier?) ∧
    ∃ (env : Ixon.Env) (statement : Ix.HostAdmission.Statement)
      (checked : Ix.HostAdmission.Checked statement env settings.limits),
      Ixon.deEnvVerifiedForVerify raw settings.limits.maxDepth
        (settings.limits.workers.getD 32) = .ok env ∧
      (match (generalizing := false) checker? with
        | some checker =>
          Ix.HostAdmission.V2.verifyAddressed checker address bytes env
            settings.limits (CheckLeanCmd.rolePins allowCustom) =
              .ok ⟨statement, checked⟩
        | none =>
          Ix.HostAdmission.verifyAddressed address bytes env
            settings.limits (CheckLeanCmd.rolePins allowCustom) =
              .ok ⟨statement, checked⟩) ∧
      (match statement.kind with
        | .logical => True
        | .tiered .. =>
          ∃ tier, CheckLeanCmd.tierNotice env = .ok tier ∧ tier.active = false) := by
  have hDecNe : Ix.Kernel.Host.exitDeclined ≠ 0 := by decide
  have hThree : (3 : UInt32) ≠ 0 := by decide
  have hRes := replayPureCore_zero h (gatePure_err_ne_zero allowCustom)
    (fun _ _ => hDecNe) (fun _ => hThree) (fun _ _ => hThree)
  rcases hRes with ⟨hOut, env, statement, checked, hEnv, hVer, hTier⟩
  refine ⟨hOut, env, statement, checked, hEnv, ?_, hTier⟩
  cases checker? <;> exact hVer

/-- The replay, on the thread `runVerifyHostCmd` sized for it: executes
`replayPure` (with the current executable digest when `v2` is set; default `true`),
emits its recorded output, throws on an internal `.failed` error, and returns its
exit code. -/
def replay (address : Address) (bytes raw : ByteArray) (settings : Ix.Kernel.Host.Resolved)
    (allowCustom : Bool := false) (v2 : Bool := true) : IO UInt32 := do
  let checker? ← if v2 then some <$> Ix.HostAdmission.V2.buildId else pure none
  let outcome ← IO.lazyPure fun _ =>
    replayPure address bytes raw settings allowCustom checker?
  for line in outcome.stdout do IO.println line
  if let some tier := outcome.tier? then tier.print "[verify-host]"
  for line in outcome.stderr do IO.eprintln line
  match outcome with
  | .ok .. | .refused .. => return outcome.exitCode
  | .failed _ _ message => throw (IO.userError message)

/-- A stored host statement is untrusted input. Both read paths authenticate
the requested address and replay admission of the complete supplied artifact,
under the kernel's limits (`--max-*`, `--level-budget`, `--workers`, `IX_KERNEL_*`;
`ixck check`'s defaults), on a thread sized from them. The artifact's role
binding is compared with the default role table first (`CheckLeanCmd.bindingGatePure`,
on the table the binding's admission gives, which the replay admits again), so a
binding that moves a pinned role is refused before the replay; with
`--allow-custom-literal-support` the replay runs the kernel's strict admission
under `RolePins.trustAnchors` (`CheckLeanCmd.rolePins`), allowing custom
literal-support bindings while still refusing moved `True` or `True.intro`. By
default IXHC v2 is required (binding executable digest, reference table, pin
policy, and initial limits); `--v1` opts into legacy IXHC v1 replay. Tighter
limits can cause a decline (exit 6). -/
def runVerifyHostCmd (p : Cli.Parsed) : IO UInt32 := do
  let some expected := p.positionalArg? "statement"
    | p.printError "error: must specify <statement> address"; return 2
  let some address := Address.fromString (expected.as! String) | do
    IO.eprintln s!"[verify-host] statement address must be {Address.hexLen} hexadecimal characters"
    return 2
  let some path := p.positionalArg? "path"
    | p.printError "error: must specify <path> to a .ixe artifact"; return 2
  if p.hasFlag "v1" && p.hasFlag "v2" then
    IO.eprintln "[verify-host] --v1 and --v2 cannot be combined"
    return 2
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
    let v2 := !p.hasFlag "v1"
    Ix.Cli.KernelLimits.onKernelThread (replay address bytes raw settings allowCustom v2)
  catch error => IO.eprintln s!"[verify-host] {error}"; return 1

end Ix.Cli.VerifyHostCmd

open Ix.Cli.VerifyHostCmd Ix.Cli.Options in
def verifyHostCmd : Cli.Cmd :=
  withFlags `[Cli|
    "verify-host" VIA runVerifyHostCmd;
    "Authenticate a host admission statement and replay complete artifact admission (exit 0 ok, 3 refused, 6 limit, 9 tier, 2 usage, 1 infra)."
    FLAGS:
      "v2"; "Require IXHC v2 with this executable digest, reference table, pin policy and limits (default)."
      "v1"; "Opt in to legacy IXHC v1 replay (omits executable digest, reference table, pin policy, and initial limits)."
      "statement-file" : String; "Read expected statement bytes from this file instead of the store; its address is still checked."
      "allow-custom-literal-support"; "Replay under RolePins.trustAnchors (leaves literal-support roles unpinned while keeping True/True.intro pinned)."
    ARGS:
      statement : String; "Content address of the expected host admission statement."
      path : String; "Path to the complete .ixe artifact to admit again."
  ] kernelLimitFlags

end
