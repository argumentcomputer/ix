import Tests.Ix.RoleGeneration
import Ix.HostAdmission.V2
import Ix.Cli.CheckLeanCmd
import LSpec

namespace Tests.Ix.HostAdmissionCli

private def ensure (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

/-- `artifact` with its `String.ofList` role moved to an alias of the bound
constant (a definition of the same type whose value is `String.ofList`), and the
published name `String.ofList` with it, as an artifact's author can (for example,
binding `String.ofList` to a definition returning the empty string allows a
statement false in Lean to be accepted under that binding). The alias computes
what Lean's does, so the kernel admits the artifact; the command line must still
refuse the moved literal support unless `--allow-custom-literal-support`. Returns
the artifact, the default record's address and the alias's. -/
private def movedLiteralSupport (artifact : Ixon.Env) (table : _root_.Ix.Kernel.RoleTable) :
    Except String (Ixon.Env × Address × Address) := do
  let some real := table.addressOf? .stringOfList | throw "fixture binds no String.ofList"
  let some lazy := artifact.consts[real]? | throw "fixture has no String.ofList record"
  let original ← lazy.get
  let .defn definition := original.info | throw "the String.ofList record is not a definition"
  let aliasRecord : Ixon.Constant := { original with
    refs := original.refs.push real
    info := .defn { definition with value := .ref original.refs.size.toUInt64 #[] } }
  let aliasAddress := Address.admissionHash (Ixon.serConstant aliasRecord)
  let bound := table.bound.toList.map fun (r, a) =>
    if r == _root_.Ix.Kernel.Role.stringOfList then (r, aliasAddress) else (r, a)
  let moved := _root_.Ix.Kernel.RoleTable.ofEntries table.version bound table.evidence.toList
  moved.check
  let bytes := moved.toBytes
  let named := artifact.named.toList.map fun (n, entry) =>
    if entry.addr == real then (n, { entry with addr := aliasAddress }) else (n, entry)
  return ({ artifact with
    consts := artifact.consts.insert aliasAddress (Ixon.LazyConstant.ofConstant aliasRecord)
    named := Std.HashMap.ofList named
    roleBinding := some ⟨Address.admissionHash bytes, bytes⟩ }, real, aliasAddress)

/-- `artifact` with its `True` role moved to a fresh alias (an alias of `True`
so the kernel would otherwise accept the binding by type), testing that even
`--allow-custom-literal-support` refuses moved trust-anchor roles. -/
private def movedTrueRole (artifact : Ixon.Env) (table : _root_.Ix.Kernel.RoleTable) :
    Except String (Ixon.Env × Address × Address) := do
  let some real := table.addressOf? .true | throw "fixture binds no True"
  let aliasRecord : Ixon.Constant := {
    info := .defn { kind := .defn, safety := .safe, lvls := 0, typ := .sort 0, value := .ref 0 #[] }
    sharing := #[], refs := #[real], univs := #[.zero], binders := #[] }
  let aliasAddress := Address.admissionHash (Ixon.serConstant aliasRecord)
  let bound := table.bound.toList.map fun (r, a) =>
    if r == _root_.Ix.Kernel.Role.true then (r, aliasAddress) else (r, a)
  let moved := _root_.Ix.Kernel.RoleTable.ofEntries table.version bound table.evidence.toList
  moved.check
  let bytes := moved.toBytes
  let named := artifact.named.toList.map fun (n, entry) =>
    if entry.addr == real then (n, { entry with addr := aliasAddress }) else (n, entry)
  return ({ artifact with
    consts := artifact.consts.insert aliasAddress (Ixon.LazyConstant.ofConstant aliasRecord)
    named := Std.HashMap.ofList named
    roleBinding := some ⟨Address.admissionHash bytes, bytes⟩ }, real, aliasAddress)

/-- The command line's binding gate and the kernel's strict admission agree:
on the default role table neither refuses; on
the default table with one literal-support pinned role (`Role.literalSupportPinned`)
moved, both refuse without `--allow-custom-literal-support` (`RolePins.committed`)
and both allow under `--allow-custom-literal-support` (`RolePins.trustAnchors`);
on the default table with `True` or `True.intro` (`Role.trustAnchorsPinned`)
moved, BOTH refuse both without and WITH `--allow-custom-literal-support`.
Returns the number of tables checked. -/
private def gateAgreesWithKernel : IO Nat := do
  let pins := _root_.Ix.Cli.CheckLeanCmd.rolePins
  ensure (pins false == .committed && pins true == .trustAnchors)
    "--allow-custom-literal-support does not select RolePins.trustAnchors"
  let default ← IO.ofExcept _root_.Ix.Kernel.Reader.defaultTable
  let defaultAddress ← IO.ofExcept _root_.Ix.Kernel.Reader.defaultTableAddress
  let c ← IO.ofExcept (_root_.Ix.Cli.CheckLeanCmd.compareBinding (some defaultAddress) default)
  let gateDefault ← _root_.Ix.Cli.CheckLeanCmd.bindingGate c "[gate-agreement]" false
  ensure (gateDefault.isOk && (_root_.Ix.Kernel.Admission.admitPinnedRoles (pins false) default).isOk)
    "the default role table is refused"
  let mut count := 1
  for role in _root_.Ix.Kernel.Role.literalSupportPinned do
    let label := _root_.Ix.Cli.CheckLeanCmd.roleLabel role
    let fresh := Address.admissionHash s!"moved literal-support {label}".toUTF8
    ensure (default.addressOf? role).isSome s!"the default role table does not bind {label}"
    let moved := _root_.Ix.Kernel.RoleTable.ofEntries default.version
      (default.bound.toList.map fun (r, a) => if r == role then (r, fresh) else (r, a))
      default.evidence.toList
    IO.ofExcept moved.check
    let c ← IO.ofExcept
      (_root_.Ix.Cli.CheckLeanCmd.compareBinding (some (Address.admissionHash moved.toBytes)) moved)
    let gateRefusal ← _root_.Ix.Cli.CheckLeanCmd.bindingGate c "[gate-agreement]" false
    match gateRefusal, _root_.Ix.Kernel.Admission.admitPinnedRoles (pins false) moved with
    | .error e, .error _ =>
      ensure (e.message.contains s!"{label} bound to {fresh}" &&
          e.message.contains "--allow-custom-literal-support")
        s!"the refusal of a moved {label} does not name it and the flag: {e.message}"
    | .ok _, _ => throw (IO.userError s!"the command line admits a moved {label}")
    | _, .ok _ => throw (IO.userError s!"the kernel's committed pins admit a moved {label}")
    let gateAllowed ← _root_.Ix.Cli.CheckLeanCmd.bindingGate c "[gate-agreement]" true
    ensure (gateAllowed.isOk && (_root_.Ix.Kernel.Admission.admitPinnedRoles (pins true) moved).isOk)
      s!"--allow-custom-literal-support does not release a moved {label} in both"
    count := count + 1
  for role in _root_.Ix.Kernel.Role.trustAnchorsPinned do
    let label := _root_.Ix.Cli.CheckLeanCmd.roleLabel role
    let fresh := Address.admissionHash s!"moved trust-anchor {label}".toUTF8
    ensure (default.addressOf? role).isSome s!"the default role table does not bind {label}"
    let moved := _root_.Ix.Kernel.RoleTable.ofEntries default.version
      (default.bound.toList.map fun (r, a) => if r == role then (r, fresh) else (r, a))
      default.evidence.toList
    IO.ofExcept moved.check
    let c ← IO.ofExcept
      (_root_.Ix.Cli.CheckLeanCmd.compareBinding (some (Address.admissionHash moved.toBytes)) moved)
    for allow in [false, true] do
      let gateRefusal ← _root_.Ix.Cli.CheckLeanCmd.bindingGate c "[gate-agreement]" allow
      match gateRefusal, _root_.Ix.Kernel.Admission.admitPinnedRoles (pins allow) moved with
      | .error e, .error _ =>
        ensure (e.message.contains s!"{label} bound to {fresh}")
          s!"the refusal of a moved {label} (allow={allow}) does not name it: {e.message}"
      | .ok _, _ => throw (IO.userError s!"the command line admits a moved {label} (allow={allow})")
      | _, .ok _ => throw (IO.userError s!"the kernel admits a moved {label} (allow={allow})")
    count := count + 1
  return count

open _root_.Ix.HostAdmission in
private def exercise (checker : Address) (artifact : Ixon.Env) (expectedPartition : UInt8) :
    IO Unit := do
  let limits := { _root_.Ix.Cli.CheckLeanCmd.artifactLimits with workers := some 2 }
  let (raw, ⟨statement, checked⟩) ← IO.ofExcept ((V2.issue checker artifact limits).mapError toString)
  let v1 ← IO.ofExcept statement.bytes
  let tag ← IO.ofExcept ((V2.mainTag artifact limits checked).mapError toString)
  ensure (tag == expectedPartition) "incorrect main partition"
  -- The process controls cover logical v1/v2 replay as well. Run the
  -- larger matrix of direct refusal controls on the tiered fixture once.
  if expectedPartition != 2 then return
  ensure ((verifyAddressed (Address.admissionHash v1) v1 artifact limits).isOk)
    "existing v1 replay failed"
  ensure (!(verifyAddressed (Address.admissionHash raw) raw artifact limits).isOk)
    "v1 replay accepted a v2 envelope"
  let replay := fun bytes => V2.verifyAddressed checker (Address.admissionHash bytes) bytes artifact limits
  ensure (replay raw).isOk "v2 replay failed"
  ensure (!(replay v1).isOk) "v2 accepted a v1 envelope"
  ensure (!(V2.verifyAddressed checker (Address.admissionHash v1) raw artifact limits).isOk)
    "v2 accepted the wrong storage key"
  let changed := Address.admissionHash "another build".toUTF8
  ensure (!(V2.verifyAddressed changed (Address.admissionHash raw) raw artifact limits).isOk)
    "checker identity was ignored"
  ensure (!(V2.verifyAddressed checker (Address.admissionHash raw) raw artifact limits .trustAnchors).isOk)
    "pin policy was ignored"
  ensure (!(V2.verifyAddressed checker (Address.admissionHash raw) raw artifact
      {limits with workers := some 3}).isOk) "limits were ignored"
  ensure (!(V2.header checker {limits with maxDepth := 2^64} .committed).isOk)
    "limits were truncated"
  ensure (!(V2.header checker limits .asBound).isOk) "released trust anchors"
  let pos := raw.size - v1.size - 1
  ensure (!(replay (raw.set! pos (tag + 1))).isOk) "main partition was ignored"
  ensure (!(replay (raw.push 0)).isOk) "trailing bytes were ignored"
  ensure (!(replay (raw.extract 0 (raw.size - 1))).isOk) "truncation was ignored"
  let (custom, _) ← IO.ofExcept ((V2.issue checker artifact limits .trustAnchors).mapError toString)
  ensure (!(replay custom).isOk) "v2 adopted the issuer's weaker policy"
  ensure (V2.verifyAddressed checker (Address.admissionHash custom) custom artifact limits .trustAnchors).isOk
    "v2 replay failed under matching explicit custom policy"

private def checks : IO Nat := do
  let agreeing ← gateAgreesWithKernel
  IO.println s!"binding gate and kernel pins agree on {agreeing} role tables"
  let (artifact, generated) ← IO.ofExcept (Tests.Ix.RoleGeneration.completeArtifact .natDiv)
  let (movedArtifact, realOfList, aliasOfList) ← IO.ofExcept (movedLiteralSupport artifact generated.table)
  let (movedTrueArtifact, realTrue, aliasTrue) ← IO.ofExcept (movedTrueRole artifact generated.table)
  let some falseAddress := generated.table.addressOf? .false | throw (IO.userError "fixture has no False")
  let unsafeAxiom : Ixon.Constant := {
    info := .axio ⟨true, 0, .ref 0 #[]⟩, sharing := #[], refs := #[falseAddress], univs := #[] }
  -- A repeated subterm alone does not justify a slot. Only one of the
  -- three layouts below can be the production normalization.
  let repeated := { unsafeAxiom with
    info := .axio ⟨true, 0, .app (.ref 0 #[]) (.ref 0 #[])⟩ }
  let redundant := { repeated with sharing := #[.ref 0 #[]] }
  let referenced := { redundant with
    info := .axio ⟨true, 0, .app (.share 0) (.share 0)⟩ }
  let valid := fun (c : Ixon.Constant) (proof : Bool) =>
    IO.ofExcept ((_root_.Ix.HostAdmission.V2.checkSharing
      _root_.Ix.Cli.CheckLeanCmd.artifactLimits proof c (Ixon.serConstant c)).mapError toString)
  let layouts ← #[repeated, redundant, referenced].filterM (valid · false)
  ensure (layouts.size == 1) "sharing policy must select exactly one representation"
  ensure (!(← valid redundant false)) "unused repeated sharing candidate accepted"
  ensure (!(← valid { repeated with sharing := #[.ref 0 #[], .ref 0 #[]] } false))
    "duplicate sharing candidate accepted"
  -- The proof writer and ordinary compiler can publish the same theorem
  -- body in different layouts. Only the matching role may use each layout.
  let evidence ← IO.ofExcept _root_.Ix.Kernel.Reader.evidenceRecords
  ensure (!evidence.isEmpty) "missing role evidence"
  for (_, c) in evidence do
    let n ← IO.ofExcept ((_root_.Ix.HostAdmission.V2.normalizedBody c {}).mapError toString)
    ensure (← valid c true) "pinned proof encoding rejected"
    ensure (← valid n false) "normalized theorem body rejected"
    if Ixon.serConstant c != Ixon.serConstant n then
      ensure (!(← valid n true)) "re-encoded evidence accepted"
    if Ixon.serConstant c != Ixon.serConstant { n with binders := c.binders } then
      ensure (!(← valid c false)) "evidence layout accepted for an ordinary record"
  let unsafeAddress := Address.admissionHash (Ixon.serConstant unsafeAxiom)
  let tierArtifact := { artifact with
    consts := artifact.consts.insert unsafeAddress (Ixon.LazyConstant.ofConstant unsafeAxiom)
    main := some unsafeAddress }
  let checker := Address.admissionHash "test checker".toUTF8
  exercise checker { artifact with main := none } 0
  exercise checker { artifact with main := some falseAddress } 1
  exercise checker tierArtifact 2
  let ix ← IO.FS.realPath ".lake/build/bin/ix"
  let ixck ← IO.FS.realPath ".lake/build/bin/ixck"
  let dir ← IO.FS.createTempDir
  try
    let logical := dir / "logical.ixe"
    let tier := dir / "tier.ixe"
    let unbound := dir / "unbound.ixe"
    let thin := dir / "thin.ixe"
    let statement := dir / "statement.ixhc"
    let tampered := dir / "tampered.ixhc"
    let unused := dir / "must-not-exist.ixhc"
    let moved := dir / "moved-literal-support.ixe"
    let movedTrue := dir / "moved-true.ixe"
    for (path, env) in [(logical, artifact), (tier, tierArtifact), (moved, movedArtifact),
        (movedTrue, movedTrueArtifact),
        (unbound, { artifact with roleBinding := none }),
        (thin, { artifact with assumptions := ({} : Std.HashSet Address).insert falseAddress })] do
      IO.FS.writeBinFile path (← IO.ofExcept (Ixon.serEnv env))
    let vars := #[("IX_KERNEL_CHECK_PROGRESS_MS", some "0"), ("IX_KERNEL_CHECK_SLOW_MS", some "0")]
    let calls ← IO.mkRef 0
    let callIx := fun (args : Array String) (code : UInt32) (text : String) => do
      calls.modify (· + 1)
      let output ← IO.Process.output { cmd := ix.toString, args, env := vars }
      ensure (output.exitCode == code && (output.stdout ++ output.stderr).contains text)
        s!"ix CLI: expected {code}/{text}, got {output.exitCode}\n{output.stdout}\n{output.stderr}"
      return output
    let callIxck := fun (args : Array String) (code : UInt32) (text : String) => do
      calls.modify (· + 1)
      let output ← IO.Process.output { cmd := ixck.toString, args, env := vars }
      ensure (output.exitCode == code && (output.stdout ++ output.stderr).contains text)
        s!"ixck CLI: expected {code}/{text}, got {output.exitCode}\n{output.stdout}\n{output.stderr}"
      return output
    -- Explicit `--host-v1` / `--v1` roundtrip and tamper controls (IXHC v2 is now the default).
    let output ← callIx #["check", "kernel", logical.toString, "--host-out", statement.toString, "--host-v1"]
      0 "host admission statement:"
    let raw ← IO.FS.readBinFile statement
    let address := Address.admissionHash raw
    ensure (output.stdout.contains (toString address)) "reported host address differs from persisted bytes"
    let parsed ← IO.ofExcept (_root_.Ix.HostAdmission.Statement.decode raw)
    ensure (match parsed.kind with | .logical => true | .tiered .. => false)
      "whole CLI statement kind disagrees with actual input"
    let verify := #["verify-host", "--v1", toString address, logical.toString, "--statement-file", statement.toString]
    let replay ← callIxck verify 0 "logical admission replayed"
    ensure (replay.stdout.contains "published names not compared") "replay omitted its name policy"
    let _ ← callIxck (verify.set! 2 (toString (Address.admissionHash "wrong address".toUTF8)))
      3 "stored bytes do not match their address"
    -- Readdress the changed expected statement so replay/equality, rather
    -- than the storage hash guard, must reject it against the same artifact.
    let changed := { parsed with bindingHash := Address.admissionHash "different binding".toUTF8 }
    let changedRaw ← IO.ofExcept changed.bytes
    IO.FS.writeBinFile tampered changedRaw
    let _ ← callIxck #["verify-host", "--v1", toString (Address.admissionHash changedRaw), logical.toString,
      "--statement-file", tampered.toString] 3 "commitments differ from actual admitted artifact"
    for invalid in [unbound, thin] do
      discard <| callIxck (verify.set! 3 invalid.toString) 3 ""
    IO.FS.writeBinFile tampered (raw.set! 4 2)
    discard <| callIxck #["verify-host", "--v1", toString (Address.admissionHash (raw.set! 4 2)), logical.toString,
      "--statement-file", tampered.toString] 3 "unsupported version"
    -- Fail-closed Red-Team B3: exit-9 `tier` runs MUST NOT write `--host-out` or emit
    -- `"host admission statement:"`.
    let tierOut ← callIx #["check", "kernel", tier.toString, "--host-out", unused.toString,
      "--host-v1", "--anon"] _root_.Ix.Cli.CheckLeanCmd.exitTier "host statement output suppressed"
    ensure (!(← unused.pathExists)) "exit-9 tier run persisted a host statement (--host-v1)"
    ensure (!tierOut.stdout.contains "host admission statement:")
      s!"exit-9 tier run emitted host admission statement (--host-v1):\n{tierOut.stdout}"
    let tierLine := s!"tier axiom {unsafeAddress}"
    ensure (tierOut.stdout.contains tierLine)
      s!"exit-9 tier run omitted the unsafe axiom address:\n{tierOut.stdout}"
    -- `verify-host --v1` still replays a pre-existing tiered v1 statement with exit 9 and tamper controls.
    let ⟨tierStmt, _⟩ ← IO.ofExcept
      ((_root_.Ix.HostAdmission.certify tierArtifact _root_.Ix.Cli.CheckLeanCmd.artifactLimits).mapError toString)
    let tierRaw ← IO.ofExcept tierStmt.bytes
    IO.FS.writeBinFile statement tierRaw
    let tierAddr := Address.admissionHash tierRaw
    let tierVerify := #["verify-host", "--v1", toString tierAddr, tier.toString, "--statement-file", statement.toString]
    let tierReplay ← callIxck tierVerify _root_.Ix.Cli.CheckLeanCmd.exitTier "tier constants typed only"
    ensure (tierReplay.stdout.contains "published names not compared") "tier replay omitted its name policy"
    ensure (tierReplay.stdout.contains tierLine) "tier replay omitted the unsafe axiom address"
    let _ ← callIxck (tierVerify.set! 2 (toString (Address.admissionHash "wrong address".toUTF8)))
      3 "stored bytes do not match their address"
    let tierChanged := { tierStmt with bindingHash := Address.admissionHash "different binding".toUTF8 }
    let tierChangedRaw ← IO.ofExcept tierChanged.bytes
    IO.FS.writeBinFile tampered tierChangedRaw
    let _ ← callIxck #["verify-host", "--v1", toString (Address.admissionHash tierChangedRaw), tier.toString,
      "--statement-file", tampered.toString] 3 "commitments differ from actual admitted artifact"
    for invalid in [unbound, thin] do
      discard <| callIxck (tierVerify.set! 3 invalid.toString) 3 ""
    IO.FS.writeBinFile tampered (tierRaw.set! 4 2)
    discard <| callIxck #["verify-host", "--v1", toString (Address.admissionHash (tierRaw.set! 4 2)), tier.toString,
      "--statement-file", tampered.toString] 3 "unsupported version"
    for flags in [#["--consts", "Nat.div"], #["--max", "1"]] do
      let _ ← callIx (#["check", "kernel", logical.toString, "--host-out", unused.toString] ++ flags)
        2 "requires a complete bound artifact check"
      ensure (!(← unused.pathExists)) "ineligible selection persisted a host statement"
    let _ ← callIx #["check", "kernel", thin.toString, "--host-out", unused.toString]
      3 "thin artifact assumptions"
    ensure (!(← unused.pathExists)) "thin refusal persisted a closed host statement"
    -- The binding is printed and compared with the default role table; literal
    -- support moved off the default table's records is refused by both commands unless
    -- --allow-custom-literal-support, which prints a warning.
    let honest ← callIx #["check", "kernel", logical.toString] 0
      "literal support: every bound literal-support role is at the default table's record"
    ensure (honest.stdout.contains "[check] role binding: ") "check kernel did not print the binding"
    let movedLine := s!"String.ofList bound to {aliasOfList}, not the default table's {realOfList}"
    for flags in [#[], #["--anon"]] do
      let out ← callIx (#["check", "kernel", moved.toString, "--host-out", unused.toString] ++ flags) 3
        "--allow-custom-literal-support"
      ensure (out.stdout.contains movedLine && !out.stdout.contains "accepted all")
        s!"moved literal support: refusal did not name the role, or the run went on\n{out.stdout}"
      ensure (!(← unused.pathExists)) "a refused binding persisted a host statement"
    let allowed ← callIx #["check", "kernel", moved.toString, "--allow-custom-literal-support",
      "--host-out", statement.toString, "--host-v1"] 0 "WARNING (--allow-custom-literal-support)"
    ensure (allowed.stdout.contains movedLine && allowed.stdout.contains "accepted all")
      s!"--allow-custom-literal-support did not report the role or the admission\n{allowed.stdout}"
    -- the flag runs under RolePins.trustAnchors: releases only the literal-support roles
    -- while keeping True and True.intro pinned to the default role table
    let released := "RolePins.trustAnchors"
    let truePinned := "True and True.intro remain pinned"
    ensure (allowed.stdout.contains released && allowed.stdout.contains truePinned)
      s!"--allow-custom-literal-support did not describe RolePins.trustAnchors\n{allowed.stdout}"
    -- Moved True is STILL refused (exit 3) even under --allow-custom-literal-support
    let movedTrueLine := s!"True bound to {aliasTrue}, not the default table's {realTrue}"
    for flags in [#[], #["--allow-custom-literal-support"]] do
      let refusedTrue ← callIx (#["check", "kernel", movedTrue.toString, "--host-out", unused.toString] ++ flags) 3
        "True and True.intro remain pinned"
      ensure (refusedTrue.stdout.contains movedTrueLine && !refusedTrue.stdout.contains "accepted all")
        s!"moved True was not refused with flags {flags}\n{refusedTrue.stdout}"
      ensure (!(← unused.pathExists)) "a refused moved-True binding persisted a host statement"
    let movedAddress := Address.admissionHash (← IO.FS.readBinFile statement)
    let replay := #["verify-host", "--v1", toString movedAddress, moved.toString, "--statement-file", statement.toString]
    let refusedReplay ← callIxck replay 3 "--allow-custom-literal-support"
    ensure (refusedReplay.stdout.contains movedLine && !refusedReplay.stdout.contains "replayed")
      s!"verify-host accepted moved literal support by default\n{refusedReplay.stdout}"
    let allowedReplay ← callIxck (replay.push "--allow-custom-literal-support") 0
      "WARNING (--allow-custom-literal-support)"
    ensure (allowedReplay.stdout.contains released && allowedReplay.stdout.contains truePinned &&
        allowedReplay.stdout.contains "replayed")
      s!"verify-host under the flag did not describe RolePins.trustAnchors\n{allowedReplay.stdout}"
    for invalid in ["bad-address", String.ofList (List.replicate 64 'a')] do
      let _ ← callIxck #["verify-host", invalid, logical.toString] 2
        s!"{Address.hexLen} hexadecimal characters"
    let _ ← callIxck #["verify-host", toString falseAddress, logical.toString,
      "--statement-file", (dir / "missing").toString] 1 ""
    let ixckHelp ← callIxck #["--help"] 0 "verify-host"
    ensure (ixckHelp.stdout.contains "check") s!"ixck --help omitted `check`:\n{ixckHelp.stdout}"
    -- Fail-closed Red-Team B3 on tier twins (`unsafeAxiom` -> exit 9): neither `--host-v1` nor
    -- default v2 writes `--host-out` or emits `"host admission statement:"`.
    let extraSlot := { unsafeAxiom with sharing := #[.ref 0 #[]] }
    let noBinders := { unsafeAxiom with info := .axio ⟨true, 0, .all (.ref 0 #[]) (.ref 0 #[])⟩ }
    ensure (noBinders.bindersCanonical && !noBinders.bindersComplete)
      "expected a canonical but incomplete binder section"
    for twin in [extraSlot, noBinders] do
      let twinAddress := Address.admissionHash (Ixon.serConstant twin)
      let twinEnv := { artifact with
        consts := artifact.consts.insert twinAddress (Ixon.LazyConstant.ofConstant twin)
        main := some twinAddress }
      let twinPath := dir / s!"{twinAddress}.ixe"
      IO.FS.writeBinFile twinPath (← IO.ofExcept (Ixon.serEnv twinEnv))
      for hostFlags in [#["--host-v1"], #[]] do
        let twinOut ← callIxck (#["check", twinPath.toString, "--host-out", unused.toString] ++ hostFlags)
          _root_.Ix.Cli.CheckLeanCmd.exitTier "host statement output suppressed"
        ensure (!(← unused.pathExists))
          s!"exit-9 tier twin run persisted a host statement with flags {hostFlags}"
        ensure (!twinOut.stdout.contains "host admission statement:")
          s!"exit-9 tier twin run emitted host admission statement with flags {hostFlags}:\n{twinOut.stdout}"
    -- Logical twins (exit 0 under `--host-v1`): V2 (default) still declines issuance for
    -- non-canonical sharing and incomplete binder data without writing `--host-out`.
    let extraSlotLogical : Ixon.Constant := {
      info := .defn { kind := .defn, safety := .safe, lvls := 0, typ := .sort 0, value := .ref 0 #[] }
      sharing := #[.ref 0 #[]], refs := #[falseAddress], univs := #[.zero], binders := #[] }
    let noBindersLogical : Ixon.Constant := {
      info := .defn { kind := .thm, safety := .safe, lvls := 0
                      typ := .all (.ref 0 #[]) (.ref 0 #[]), value := .lam (.ref 0 #[]) (.var 0) }
      sharing := #[], refs := #[falseAddress], univs := #[], binders := #[] }
    ensure (noBindersLogical.bindersCanonical && !noBindersLogical.bindersComplete)
      "expected a canonical but incomplete logical binder section"
    for (twin, reason) in [(extraSlotLogical, "requires canonical sharing"),
        (noBindersLogical, "requires complete canonical binder and mode data")] do
      let twinAddress := Address.admissionHash (Ixon.serConstant twin)
      let twinEnv := { artifact with
        consts := artifact.consts.insert twinAddress (Ixon.LazyConstant.ofConstant twin)
        main := some twinAddress }
      let twinPath := dir / s!"{twinAddress}.ixe"
      IO.FS.writeBinFile twinPath (← IO.ofExcept (Ixon.serEnv twinEnv))
      let _ ← callIxck #["check", twinPath.toString, "--host-out", statement.toString, "--host-v1"]
        0 "host admission statement:"
      let _ ← callIxck #["check", twinPath.toString, "--host-out", unused.toString] 3 reason
      ensure (!(← unused.pathExists)) s!"default v2 issued a receipt despite {reason}"
    -- Default `ixck check --host-out` issues IXHC v2, and default `ixck verify-host` replays IXHC v2.
    -- Whole admission and the per-record fallback must both emit a single JSON value.
    for mode in [#[], #["--per-const", (dir / "ixck-records.csv").toString]] do
      let checked ← callIxck (#["check", logical.toString, "--json", "--workers", "2"] ++ mode) 0 ""
      let verdict ← IO.ofExcept (Lean.Json.parse checked.stdout)
      let failed ← IO.ofExcept (verdict.getObjValAs? Nat "failed")
      ensure (failed == 0 && checked.stderr.contains "role binding:")
        s!"unexpected JSON verdict or missing diagnostics {checked.stdout} {checked.stderr}"
    let ixckStmt := dir / "ixck-statement.ixhc"
    let ixckCheckedV1 ← callIxck #["check", logical.toString, "--host-out", ixckStmt.toString, "--host-v1"] 0
      "host admission statement:"
    ensure (!ixckCheckedV1.stderr.contains "deprecated")
      s!"ixck check unexpectedly printed deprecation warning:\n{ixckCheckedV1.stderr}"
    let ixckRawV1 ← IO.FS.readBinFile ixckStmt
    let ixckAddrV1 := Address.admissionHash ixckRawV1
    let _ ← callIxck #["verify-host", "--v1", toString ixckAddrV1, logical.toString,
      "--statement-file", ixckStmt.toString] 0 "logical admission replayed"
    let _ ← callIxck #["verify-host", toString ixckAddrV1, logical.toString,
      "--statement-file", ixckStmt.toString] 3 "v2 version"
    let v2Check ← callIxck #["check", logical.toString, "--host-out", ixckStmt.toString,
      "--workers", "2"] 0 "IXHC v2, checker build"
    ensure (v2Check.stdout.contains "host admission statement:")
      s!"exit-0 v2 check omitted host admission statement:\n{v2Check.stdout}"
    let rawV2 ← IO.FS.readBinFile ixckStmt
    let addrV2 := Address.admissionHash rawV2
    ensure (v2Check.stdout.contains (toString addrV2)) "v2 address differs from bytes"
    let verifyV2 := #["verify-host", toString addrV2, logical.toString, "--statement-file", ixckStmt.toString]
    let _ ← callIxck (verifyV2 ++ #["--v1"]) 3 "unsupported version"
    let _ ← callIxck (verifyV2 ++ #["--workers", "2"]) 0 "admission replayed"
    let _ ← callIxck (verifyV2 ++ #["--workers", "3"]) 3 "limits or pin policy differs"
    discard <| callIxck (verifyV2 ++ #["--workers", "2", "--allow-custom-literal-support"])
      3 "limits or pin policy differs"
    -- Fail-closed Red-Team B3 on default v2 `tier` (exit 9): MUST NOT write `--host-out` or emit
    -- `"host admission statement:"`.
    let v2TierCheck ← callIxck #["check", tier.toString, "--host-out", unused.toString,
      "--workers", "2"] _root_.Ix.Cli.CheckLeanCmd.exitTier "host statement output suppressed"
    ensure (!(← unused.pathExists)) "exit-9 tier run persisted a host statement (default v2)"
    ensure (!v2TierCheck.stdout.contains "host admission statement:")
      s!"exit-9 tier run emitted host admission statement (default v2):\n{v2TierCheck.stdout}"
    ensure (!v2TierCheck.stdout.contains "IXHC v2, checker build")
      s!"exit-9 tier run emitted IXHC v2 framing header:\n{v2TierCheck.stdout}"
    let warning := s!"WARNING main {unsafeAddress} belongs to the typing tier"
    ensure (v2TierCheck.stdout.contains warning)
      s!"exit-9 tier run omitted the main partition warning:\n{v2TierCheck.stdout}"
    -- `ixck verify-host` still replays a pre-existing v2 tiered receipt with exit 9 and tamper controls.
    let ixckBuildId := Address.admissionHash (← IO.FS.readBinFile ixck)
    let tierLimitsV2 := { _root_.Ix.Cli.CheckLeanCmd.artifactLimits with workers := some 2 }
    let (tierRawV2, _) ← IO.ofExcept
      ((_root_.Ix.HostAdmission.V2.issue ixckBuildId tierArtifact tierLimitsV2).mapError toString)
    IO.FS.writeBinFile ixckStmt tierRawV2
    let tierAddrV2 := Address.admissionHash tierRawV2
    let tierVerifyV2 := #["verify-host", toString tierAddrV2, tier.toString, "--statement-file", ixckStmt.toString]
    let _ ← callIxck (tierVerifyV2 ++ #["--v1"]) 3 "unsupported version"
    let v2TierReplay ← callIxck (tierVerifyV2 ++ #["--workers", "2"]) _root_.Ix.Cli.CheckLeanCmd.exitTier
      "admission replayed"
    ensure (v2TierReplay.stdout.contains warning)
      s!"v2 tier replay omitted the main partition warning:\n{v2TierReplay.stdout}"
    let _ ← callIxck (tierVerifyV2 ++ #["--workers", "3"]) 3 "limits or pin policy differs"
    discard <| callIxck (tierVerifyV2 ++ #["--workers", "2", "--allow-custom-literal-support"])
      3 "limits or pin policy differs"
    let count ← calls.get
    IO.println s!"host admission CLI: {count} process controls passed"
    return count
  finally
    IO.FS.removeDirAll dir

def suite : LSpec.Spec :=
  it "host statement persistence, addressed replay and actual CLI refusals" do
    let _ ← checks

end Tests.Ix.HostAdmissionCli
