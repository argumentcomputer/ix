module

public import LSpec
public import Ix.Cli.ClaimPolicy
public import Ix.Cli.VerifyCmd

/-! # Negative-control and regression tests for `Ix.Cli.ClaimPolicy`

Covers:
1. Missing role-table bytes under `--allow-custom-literal-support` (`R23b`): `admitPure`,
   `admit`, `checkPinnedLiteralRolesPure`, and `checkPinnedLiteralRoles` all fail closed so
   `True` / `True.intro` trust-anchor checks can never be skipped.
2. `--allow-custom-binding` pin-bypass closure: passing `--allow-custom-binding` (with or
   without `--binding-proof`) never bypasses `checkPinnedLiteralRolesPure` /
   `checkPinnedLiteralRoles`.
3. `BatchVerifier.Mode.internal` fail-closed handling: `.internal` is treated as non-`.lean`
   (Rust-only) in `isLeanVerifier`, `theoremApplies`, `theoremLine`, `statement`,
   `statementDynamicBytes`, `admitPure`, `admit`, and `admitDynamicBytes`.
4. Handwritten direct route (`R07`): `theoremApplies` returns `false` and `theoremLine` begins
   with `"theorem: none"` (while retaining `IxVM.Refinement.Endpoint.circuitComposed` in
   explanatory prose); `admitPure` / `admit` refuse under `--require-theorem`; aggregation
   lines no longer mention `heuristic per-level error` or stale `ChildKnowledgeAfter` and note
   the relativized-ROM model.
5. `admitDynamicBytes` and `statementDynamicBytes`: `checkPinnedLiteralRoles` runs for every
   non-default concrete role table, and `verifierMode` propagates into `statementDynamicBytes`
   without emitting a duplicate `theorem:` line.
6. `refusalDynamicLinkStatement`: `.custom` codec tags are refused fail-closed, while
   `.rawWords` remains accepted when pinned by `--allow-dynamic-circuit <vk>:<entry>:<nin>:<nout>`. -/

public section

namespace Tests.ClaimPolicyNegative

open LSpec Ix.Cli Ix.Cli.ClaimPolicy

set_option compiler.extract_closed false

private def addr (s : String) : Address := Address.blake3 s.toUTF8

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def countOccurrences (haystack needle : String) : Nat :=
  (haystack.splitOn needle).length - 1

private def failsSaying (act : IO α) (needle : String) : IO Bool := do
  match ← act.toBaseIO with
  | .ok _ => pure false
  | .error e => pure (hasSubstr (toString e) needle)

private def isErrSaying (res : Except String α) (needle : String) : Bool :=
  match res with
  | .ok _ => false
  | .error e => hasSubstr e needle

private def parseVerify (args : List String) : IO Cli.Parsed := do
  match verifyCmd.parse args with
  | .ok (_, parsed) => pure parsed
  | .error _ => throw (IO.userError s!"claim-policy-negative: failed to parse verify args {args}")

private def parseDevVerify (args : List String) : IO Cli.Parsed := do
  match devVerifyCmd.parse args with
  | .ok (_, parsed) => pure parsed
  | .error _ => throw (IO.userError s!"claim-policy-negative: failed to parse dev verify args {args}")

private def cfgFor (m : BatchVerifier.Mode) : BatchVerifier.Config := { mode := m }

private def mkMovedTable (defaultTbl : Ix.Kernel.RoleTable) (role : Ix.Kernel.Role)
    (tag : String) : Address × ByteArray × Ixon.Env :=
  let bound := defaultTbl.bound.map fun (r, a) => if r == role then (r, addr tag) else (r, a)
  let bytes := ({ defaultTbl with bound } : Ix.Kernel.RoleTable).toBytes
  let a := Address.admissionHash bytes
  (a, bytes, { roleBinding := some { address := a, bytes } })

/-- Negative controls for `R23b` and the `--allow-custom-binding` pin-bypass fix. -/
def pinnedRoleNegativeTests : IO Spec := do
  let spec ← IO.ofExcept Ix.SpecDigest.specDigest
  let defaultTable ← IO.ofExcept Ix.Kernel.Reader.defaultTableAddress
  let defaultTbl ← IO.ofExcept Ix.Kernel.Reader.defaultTable
  let (movedAddr, movedBytes, movedEnv) := mkMovedTable defaultTbl .stringOfList "neg-moved-str"
  let (movedTrueAddr, movedTrueBytes, movedTrueEnv) := mkMovedTable defaultTbl .true "neg-moved-true"
  let (movedIntroAddr, movedIntroBytes, movedIntroEnv) :=
    mkMovedTable defaultTbl .trueIntro "neg-moved-true-intro"
  let (unpinnedAddr, unpinnedBytes, _) := mkMovedTable defaultTbl .bool "neg-moved-bool"
  let movedCtx : Ix.ClaimContext := { spec, binding := movedAddr, axioms := none }
  let movedTrueCtx : Ix.ClaimContext := { spec, binding := movedTrueAddr, axioms := none }
  let movedIntroCtx : Ix.ClaimContext := { spec, binding := movedIntroAddr, axioms := none }
  let unpinnedCtx : Ix.ClaimContext := { spec, binding := unpinnedAddr, axioms := none }
  let movedClaim : Ix.Claim := .checkEnv movedCtx (addr "neg-root") none
  let movedTrueClaim : Ix.Claim := .checkEnv movedTrueCtx (addr "neg-root") none
  let movedIntroClaim : Ix.Claim := .checkEnv movedIntroCtx (addr "neg-root") none
  let unpinnedClaim : Ix.Claim := .checkEnv unpinnedCtx (addr "neg-root") none
  let zeroHex := String.ofList (List.replicate 64 '0')

  -- 1. R23b: missing role-table bytes rejected under customLiteralSupport = true
  let r23bPure := isErrSaying
    (checkPinnedLiteralRolesPure { customLiteralSupport := true } defaultTable movedCtx none)
    "trust-anchor"
  let r23bPureBytesMsg := isErrSaying
    (checkPinnedLiteralRolesPure { customLiteralSupport := true } defaultTable movedCtx none)
    "requires role-table bytes"
  let r23bAdmitPureBinding := isErrSaying
    (admitPure {
      policy := { customLiteralSupport := true }
      claim := movedClaim
      bindingProof := some movedAddr
      roleTableBytes? := none
    })
    "requires role-table bytes"
  let r23bAdmitPureCustom := isErrSaying
    (admitPure {
      policy := { customBinding := true, customLiteralSupport := true }
      claim := movedClaim
      roleTableBytes? := none
    })
    "requires role-table bytes"
  let r23bIo ← failsSaying
    (checkPinnedLiteralRoles { customLiteralSupport := true } defaultTable movedCtx [])
    "requires role-table bytes"
  let pCustomBoth ← parseVerify ["--allow-custom-binding", "--allow-custom-literal-support", zeroHex]
  let r23bAdmitIo ← failsSaying
    (admit pCustomBoth movedClaim (bindingProof := some movedAddr) (envs := pure []))
    "requires role-table bytes"

  -- 2. customBinding pin-bypass closed (both :760 and :839)
  let cbPureMovedStr := isErrSaying
    (checkPinnedLiteralRolesPure { customBinding := true } defaultTable movedCtx (some movedBytes))
    "moves a pinned literal-support role"
  let cbPureMovedTrue := isErrSaying
    (checkPinnedLiteralRolesPure { customBinding := true, customLiteralSupport := true }
      defaultTable movedTrueCtx (some movedTrueBytes))
    "moves a trust-anchor role"
  let cbPureMovedIntro := isErrSaying
    (checkPinnedLiteralRolesPure { customBinding := true, customLiteralSupport := true }
      defaultTable movedIntroCtx (some movedIntroBytes))
    "moves a trust-anchor role"
  let cbIoMovedStr ← failsSaying
    (checkPinnedLiteralRoles { customBinding := true } defaultTable movedCtx [movedEnv])
    "moves a pinned literal-support role"
  let cbAdmitPureWithBindingProof := isErrSaying
    (admitPure {
      policy := { customBinding := true }
      claim := movedClaim
      bindingProof := some movedAddr
      roleTableBytes? := some movedBytes
    })
    "moves a pinned literal-support role"
  let cbAdmitPureNoBindingProof := isErrSaying
    (admitPure {
      policy := { customBinding := true }
      claim := movedClaim
      roleTableBytes? := some movedBytes
    })
    "moves a pinned literal-support role"
  let cbAdmitPureMissingBytes := isErrSaying
    (admitPure {
      policy := { customBinding := true }
      claim := movedClaim
      roleTableBytes? := none
    })
    "requires role-table bytes"
  let cbAdmitPureTrueAnchor := isErrSaying
    (admitPure {
      policy := { customBinding := true, customLiteralSupport := true }
      claim := movedTrueClaim
      bindingProof := some movedTrueAddr
      roleTableBytes? := some movedTrueBytes
    })
    "moves a trust-anchor role"
  let cbAdmitPureIntroAnchor := isErrSaying
    (admitPure {
      policy := { customBinding := true, customLiteralSupport := true }
      claim := movedIntroClaim
      bindingProof := some movedIntroAddr
      roleTableBytes? := some movedIntroBytes
    })
    "moves a trust-anchor role"
  let pCustomOnly ← parseVerify ["--allow-custom-binding", zeroHex]
  let cbAdmitIoBypassBlocked ← failsSaying
    (admit pCustomOnly movedClaim (bindingProof := some movedAddr) (envs := pure [movedEnv]))
    "moves a pinned literal-support role"
  let cbAdmitIoTrueBlocked ← failsSaying
    (admit pCustomBoth movedTrueClaim (envs := pure [movedTrueEnv]))
    "moves a trust-anchor role"
  let cbAdmitIoIntroBlocked ← failsSaying
    (admit pCustomBoth movedIntroClaim (envs := pure [movedIntroEnv]))
    "moves a trust-anchor role"

  -- 3. Positive controls: valid pinned roles (and moved literal support with intact trust anchors)
  let posMovedStrOptIn :=
    match admitPure {
      policy := { customBinding := true, customLiteralSupport := true }
      claim := movedClaim
      bindingProof := some movedAddr
      roleTableBytes? := some movedBytes
    } with
    | .ok adm => adm.bindingDischarged && !adm.theoremApplies && !adm.warnings.isEmpty
    | .error _ => false
  let posUnpinnedRoleOk :=
    unpinnedAddr != defaultTable &&
    match admitPure {
      policy := { customBinding := true }
      claim := unpinnedClaim
      roleTableBytes? := some unpinnedBytes
    } with
    | .ok adm => !adm.bindingDischarged && !adm.theoremApplies && adm.warnings.isEmpty
    | .error _ => false
  let posDefaultTableNoBytes :=
    match admitPure {
      policy := {}
      claim := .checkEnv { spec, binding := defaultTable, axioms := none } (addr "neg-root") none
      roleTableBytes? := none
    } with
    | .ok adm => adm.warnings.isEmpty && !adm.theoremApplies
    | .error _ => false

  return do
    itBool "R23b: checkPinnedLiteralRolesPure rejects missing bytes with customLiteralSupport=true"
      (r23bPure && r23bPureBytesMsg)
    itBool "R23b: admitPure rejects missing bytes with customLiteralSupport=true (bindingProof & customBinding)"
      (r23bAdmitPureBinding && r23bAdmitPureCustom)
    itBool "R23b: checkPinnedLiteralRoles and admit IO entry points reject missing bytes with customLiteralSupport=true"
      (r23bIo && r23bAdmitIo)
    itBool "customBinding=true never bypasses checkPinnedLiteralRolesPure or checkPinnedLiteralRoles"
      (cbPureMovedStr && cbPureMovedTrue && cbPureMovedIntro && cbIoMovedStr)
    itBool "customBinding=true never bypasses pinned-role checks in admitPure (with or without bindingProof)"
      (cbAdmitPureWithBindingProof && cbAdmitPureNoBindingProof && cbAdmitPureMissingBytes &&
       cbAdmitPureTrueAnchor && cbAdmitPureIntroAnchor)
    itBool "customBinding=true never bypasses pinned-role checks in admit IO wrapper"
      (cbAdmitIoBypassBlocked && cbAdmitIoTrueBlocked && cbAdmitIoIntroBlocked)
    itBool "positive controls: moved literal support with intact trust anchors, unpinned role, and default table"
      (posMovedStrOptIn && posUnpinnedRoleOk && posDefaultTableNoBytes)

/-- Negative controls for `.internal` verifier mode and `R07` (`theoremApplies` / `theoremLine`). -/
def verifierModeAndRouteTests : IO Spec := do
  let spec ← IO.ofExcept Ix.SpecDigest.specDigest
  let defaultTable ← IO.ofExcept Ix.Kernel.Reader.defaultTableAddress
  let ctx : Ix.ClaimContext := { spec, binding := defaultTable, axioms := none }
  let checkClaim : Ix.Claim := .check ctx (addr "neg-c") none
  let checkEnvClaim : Ix.Claim := .checkEnv ctx (addr "neg-root") none
  let zeroHex := String.ofList (List.replicate 64 '0')

  let modeFlagsOk :=
    isLeanVerifier .lean && !isLeanVerifier .rust && !isLeanVerifier .internal
  let internalLineOk :=
    [BatchVerifier.Mode.rust, .internal].all fun m =>
      [Route.direct, .compiledDirect true, .aggregate, .compiledAggregated].all fun r =>
        [checkClaim, checkEnvClaim].all fun c =>
          !theoremApplies c true r m &&
          theoremLine c true false r m (some defaultTable) == some nonLeanVerifierTheoremLine
  let r07AppliesFalse :=
    !theoremApplies checkClaim true .direct .lean &&
    !theoremApplies checkEnvClaim true .direct .lean
  let r07LineHonest :=
    [checkClaim, checkEnvClaim].all fun c =>
      match theoremLine c true false .direct .lean (some defaultTable) with
      | some line =>
        line.startsWith "theorem: none" &&
        !line.startsWith "theorem: IxVM.Refinement.Endpoint.circuitComposed" &&
        hasSubstr line "IxVM.Refinement.Endpoint.circuitComposed" &&
        hasSubstr line "does not yet link STARK acceptance"
      | none => false
  let r07RequireTheoremPure :=
    isErrSaying
      (admitPure {
        claim := checkClaim
        bindingProof := some defaultTable
        route := .direct
        verifierMode := .lean
        requireTheorem := true
      })
      "--require-theorem"
  let pReq ← parseVerify ["--require-theorem", zeroHex]
  let r07RequireTheoremIo ← failsSaying
    (admit pReq checkClaim (bindingProof := some defaultTable) (route := .direct)
      (vcfg := cfgFor .lean))
    "--require-theorem"
  let pPlain ← parseVerify [zeroHex]
  let internalAdmitIo ← do
    let stmt ← admit pPlain checkEnvClaim (bindingProof := some defaultTable) (route := .direct)
      (vcfg := cfgFor .internal)
    pure (hasSubstr stmt nonLeanVerifierTheoremLine && countOccurrences stmt "theorem:" == 1)
  let aggrNoHeuristic :=
    [Route.aggregate, .aggregate true, .compressed, .compressed false false true].all fun r =>
      match theoremLine checkEnvClaim false false r .lean (some defaultTable) with
      | some line =>
        !hasSubstr line "heuristic per-level error" &&
        !hasSubstr line "ChildKnowledgeAfter" &&
        hasSubstr line "relativized-ROM model"
      | none => false

  return do
    itBool "isLeanVerifier accepts only .lean and rejects .rust and .internal" modeFlagsOk
    itBool ".internal and .rust never fall through to .lean in theoremLine or theoremApplies"
      internalLineOk
    itBool "R07: theoremApplies is false on .direct with bindingDischarged=true" r07AppliesFalse
    itBool "R07: theoremLine starts with `theorem: none` while explaining circuitComposed in prose"
      r07LineHonest
    itBool "R07: --require-theorem rejects .direct with bindingDischarged=true in admitPure and admit"
      (r07RequireTheoremPure && r07RequireTheoremIo)
    itBool "admit in Mode.internal reports the Rust-only theorem line once" internalAdmitIo
    itBool "aggregation theoremLine drops `heuristic per-level error` and stale `ChildKnowledgeAfter`"
      aggrNoHeuristic

/-- Negative controls for `statementDynamicBytes`, `admitDynamicBytes`, and `CodecTag.custom`. -/
def dynamicBytesAndCodecTests : IO Spec := do
  let spec ← IO.ofExcept Ix.SpecDigest.specDigest
  let defaultTable ← IO.ofExcept Ix.Kernel.Reader.defaultTableAddress
  let defaultTbl ← IO.ofExcept Ix.Kernel.Reader.defaultTable
  let (movedAddr, _, movedEnv) := mkMovedTable defaultTbl .stringOfList "neg-dyn-moved-str"
  let (movedTrueAddr, _, movedTrueEnv) := mkMovedTable defaultTbl .true "neg-dyn-moved-true"
  let defCtx : Ix.ClaimContext := { spec, binding := defaultTable, axioms := none }
  let movedCtx : Ix.ClaimContext := { spec, binding := movedAddr, axioms := none }
  let vk := addr "neg-dyn-vk"
  let target := addr "neg-dyn-target"
  let cert := addr "neg-dyn-cert"
  let evalTy := addr "neg-dyn-eval-ty"
  let zeroHex := String.ofList (List.replicate 64 '0')

  let stdBytes := Ix.Claim.ser (.checkEnv defCtx (addr "neg-dyn-root") none)
  let dcBytes := Ix.DynamicLink.serEvalDischargedClaim
    { ctx := defCtx, kind := .checkEnv (addr "neg-dyn-root"), assumptions := none }
  let lcBytes := Ix.DynamicLink.serLinkedClaim
    { ctx := defCtx, kind := .checkEnv (addr "neg-dyn-root"), assumptions := none,
      evalAssumptions := none, linkedCircuits := addr "neg-dyn-linked" }
  let dlStmt : Ix.DynamicLink.DynamicLinkStatement :=
    { circuit := { vkDigest := vk, entryIdx := 2 }, pubInputs := #[1, 2], pubOutputs := #[3],
      bridge? := none }
  let dlBytes := Ix.DynamicLink.serDynamicLink dlStmt

  -- 1. statementDynamicBytes: single theorem: line and .rust/.internal propagation on all 4 forms
  let stmtDynNoDup :=
    [stdBytes, dcBytes, lcBytes, dlBytes].all fun bs =>
      [BatchVerifier.Mode.lean, .rust, .internal].all fun m =>
        match statementDynamicBytes bs (route := .aggregate) (verifierMode := m) with
        | .ok s =>
          let oneLine := countOccurrences s "theorem:" == 1
          let modeOk :=
            if isLeanVerifier m then true
            else hasSubstr s nonLeanVerifierTheoremLine
          oneLine && modeOk
        | .error _ => false

  -- 2. admitDynamicBytes: verifierMode propagation without duplicate theorem: line
  let pDyn ← parseDevVerify ["--allow-dynamic-circuit", s!"{vk}:2:2:1", zeroHex]
  let admitDynModeOk ← [BatchVerifier.Mode.lean, .rust, .internal].allM fun m => do
    let sStd ← admitDynamicBytes pDyn stdBytes (route := .direct) (vcfg := cfgFor m)
    let sDl ← admitDynamicBytes pDyn dlBytes (validatedVkDigests := some #[vk]) (vcfg := cfgFor m)
    let check (s : String) :=
      countOccurrences s "theorem:" == 1 &&
      (isLeanVerifier m || hasSubstr s nonLeanVerifierTheoremLine)
    pure (check sStd && check sDl)

  -- 3. admitDynamicBytes: checkPinnedLiteralRoles enforced for non-default custom role tables
  let pDynCustom ← parseDevVerify [
    "--allow-custom-binding", "--allow-eval-claim",
    "--allow-dynamic-circuit", s!"{vk}:2:2:1",
    "--allow-linked-circuit", s!"{vk}:2:{target}:{cert}:{evalTy}",
    zeroHex]
  let pDynCustomLit ← parseDevVerify [
    "--allow-custom-binding", "--allow-custom-literal-support", "--allow-eval-claim",
    "--allow-dynamic-circuit", s!"{vk}:2:2:1",
    "--allow-linked-circuit", s!"{vk}:2:{target}:{cert}:{evalTy}",
    zeroHex]
  let mkBridgedDl (binding : Address) : ByteArray :=
    Ix.DynamicLink.serDynamicLink {
      circuit := { vkDigest := vk, entryIdx := 2 }
      pubInputs := #[1, 2]
      pubOutputs := #[3]
      bridge? := some { spec, binding, targetConst := target, codec := .rawWords, certConst := cert }
    }
  let movedEntry : Ix.DynamicLink.LinkedCircuitEntry := {
    vkDigest := vk, entryIdx := 2, codec := .ixonAddrPair,
    targetConst := target, certConst := cert, evalType := evalTy,
    spec, binding := movedAddr
  }
  let movedLinkedRoot := (Ix.AssumptionTree.canonical #[movedEntry.address]).map (·.root) |>.getD default
  let movedLinkedBytes := Ix.DynamicLink.serLinkedClaim {
    ctx := movedCtx, kind := .checkEnv (addr "neg-dyn-root"), assumptions := none,
    evalAssumptions := none, linkedCircuits := movedLinkedRoot
  }
  let movedStdBytes := Ix.Claim.ser (.checkEnv movedCtx (addr "neg-dyn-root") none)
  let movedDcBytes := Ix.DynamicLink.serEvalDischargedClaim
    { ctx := movedCtx, kind := .checkEnv (addr "neg-dyn-root"), assumptions := none }
  let movedDlBytes := mkBridgedDl movedAddr
  let movedTrueDlBytes := mkBridgedDl movedTrueAddr

  let dynMissingBytesRefused ← do
    let a ← failsSaying
      (admitDynamicBytes pDynCustomLit movedStdBytes (envs := pure []) (vcfg := cfgFor .lean))
      "requires role-table bytes"
    let b ← failsSaying
      (admitDynamicBytes pDynCustomLit movedDcBytes (envs := pure []) (vcfg := cfgFor .lean))
      "requires role-table bytes"
    let c ← failsSaying
      (admitDynamicBytes pDynCustomLit movedLinkedBytes (linkedEntries := some #[movedEntry])
        (envs := pure []) (validatedVkDigests := some #[vk]) (vcfg := cfgFor .lean))
      "requires role-table bytes"
    let d ← failsSaying
      (admitDynamicBytes pDynCustomLit movedDlBytes (envs := pure [])
        (validatedVkDigests := some #[vk]) (vcfg := cfgFor .lean))
      "requires role-table bytes"
    pure (a && b && c && d)
  let dynMovedStrRefused ← do
    let a ← failsSaying
      (admitDynamicBytes pDynCustom movedStdBytes (envs := pure [movedEnv]) (vcfg := cfgFor .lean))
      "moves a pinned literal-support role"
    let b ← failsSaying
      (admitDynamicBytes pDynCustom movedDlBytes (envs := pure [movedEnv])
        (validatedVkDigests := some #[vk]) (vcfg := cfgFor .lean))
      "moves a pinned literal-support role"
    pure (a && b)
  let dynMovedTrueRefused ← failsSaying
    (admitDynamicBytes pDynCustomLit movedTrueDlBytes (envs := pure [movedTrueEnv])
      (validatedVkDigests := some #[vk]) (vcfg := cfgFor .lean))
    "moves a trust-anchor role"
  let dynMovedStrOptInOk ← do
    match ← (admitDynamicBytes pDynCustomLit movedDlBytes (envs := pure [movedEnv])
        (validatedVkDigests := some #[vk]) (vcfg := cfgFor .lean)).toBaseIO with
    | .ok _ => pure true
    | .error _ => pure false

  -- 4. refusalDynamicLinkStatement: .custom codec rejected fail-closed, .rawWords accepted
  let tier1Pol : Policy :=
    { allowedDynamicCircuits := #[{ vkDigest := vk, entryIdx := 2, numInputs := 2, numOutputs := 1 }] }
  let mkCodecStmt (codec : Ix.DynamicLink.CodecTag) : Ix.DynamicLink.DynamicLinkStatement := {
    circuit := { vkDigest := vk, entryIdx := 2 }
    pubInputs := #[1, 2]
    pubOutputs := #[3]
    bridge? := some { spec, binding := defaultTable, targetConst := target, codec, certConst := cert }
  }
  let rawWordsOk :=
    (refusalDynamicLinkStatement tier1Pol (mkCodecStmt .rawWords)).toOption == some none
  let custom3Refused :=
    match refusalDynamicLinkStatement tier1Pol (mkCodecStmt (.custom 3 (by decide))) with
    | .ok (some msg) => hasSubstr msg "unrecognized custom codec tag 3"
    | _ => false
  let custom99Refused :=
    match refusalDynamicLinkStatement tier1Pol (mkCodecStmt (.custom 99 (by decide))) with
    | .ok (some msg) => hasSubstr msg "unrecognized custom codec tag 99"
    | _ => false

  return do
    itBool "statementDynamicBytes propagates verifierMode without duplicate theorem: lines"
      stmtDynNoDup
    itBool "admitDynamicBytes propagates .rust and .internal without duplicate theorem: lines"
      admitDynModeOk
    itBool "admitDynamicBytes rejects missing role-table bytes even with --allow-custom-literal-support"
      dynMissingBytesRefused
    itBool "admitDynamicBytes rejects moved literal-support roles under --allow-custom-binding"
      dynMovedStrRefused
    itBool "admitDynamicBytes rejects moved True trust anchor even with --allow-custom-literal-support"
      dynMovedTrueRefused
    itBool "admitDynamicBytes accepts moved literal-support role with --allow-custom-literal-support when trust anchors hold"
      dynMovedStrOptInOk
    itBool "refusalDynamicLinkStatement accepts pinned rawWords and refuses .custom codec tags fail-closed"
      (rawWordsOk && custom3Refused && custom99Refused)

/-- Combined negative-control suite (ready for registration in `Tests/Main.lean`). -/
def suite : IO Spec := do
  let s1 ← pinnedRoleNegativeTests
  let s2 ← verifierModeAndRouteTests
  let s3 ← dynamicBytesAndCodecTests
  return do
    s1
    s2
    s3

end Tests.ClaimPolicyNegative

end
