import Lean
import Ix.Ledger.AcceptPaths
import IxE2EAudit.Core
import IxE2EAudit.E2EStatementLock
import IxE2EAudit.Registry

set_option autoImplicit false

/-! # `e2e-statement-lock` CLI Executable (`IxE2EAudit.Main`)

Standalone audit-only CLI running the deep `MetaM` kernel-`Expr` statement auditor
against compiled `.olean` closures (`IxE2EAudit.AuditEnv` and `IxE2EAudit.Tests`).

Usage:
  `lake -d IxE2EAudit exe e2e-statement-lock --audit-baseline`
  `lake -d IxE2EAudit exe e2e-statement-lock --strict-release`
  `lake -d IxE2EAudit exe e2e-statement-lock --self-test`
  `lake -d IxE2EAudit exe e2e-statement-lock --print-spec-hashes`
  `lake -d IxE2EAudit exe e2e-statement-lock --list` -/

open Lean
open Ix.Audit.E2ELock

private def usage : String :=
  "usage: e2e-statement-lock [options]\n\n" ++
  "Options:\n" ++
  "  --audit-baseline     Audit all registered .release capstones (Wave 5B.1 ratchet) + self-tests (default)\n" ++
  "  --strict-release     Zero-waiver 1.0 release lock (fails on any remaining banned symbol/debt)\n" ++
  "  --self-test          Run positive & adversarial negative-control test suite only\n" ++
  "  --print-spec-hashes  Print canonical ClosureManifest SHA-256 digests of tracked spec decls\n" ++
  "  --list               List all registered capstones & extensible Wave 5B.2 / IxNN planned slots\n" ++
  "  --verbose, -v        Include non-vacuity witness names and full details\n" ++
  "  --help, -h           Show this help message"

private inductive CliAction where
  | auditBaseline
  | strictRelease
  | selfTest
  | printSpecHashes
  | list
  | help
  deriving BEq

private structure CliOpts where
  action : CliAction := .auditBaseline
  verbose : Bool := false

private def parseArgs (args : List String) : Except String CliOpts := do
  let mut opts : CliOpts := {}
  for a in args do
    match a with
    | "--audit-baseline" => opts := { opts with action := .auditBaseline }
    | "--strict-release" => opts := { opts with action := .strictRelease }
    | "--self-test" => opts := { opts with action := .selfTest }
    | "--print-spec-hashes" => opts := { opts with action := .printSpecHashes }
    | "--list" => opts := { opts with action := .list }
    | "--verbose" | "-v" => opts := { opts with verbose := true }
    | "--help" | "-h" => opts := { opts with action := .help }
    | other => throw s!"unknown option: {other}\n\n{usage}"
  return opts

/-- Load compiled `.olean` modules with `importAll := true` so private kernel proofs and
definitions across Lean 4 `module` boundaries are visible to `Ix.Kernel.Audit.collectCached`
and `ClosureManifest.constBytes`. -/
private def loadAuditEnvironment (mods : Array Name) : IO Environment := do
  initSearchPath (← findSysroot)
  let imports := mods.map fun m => ({ module := m, importAll := true } : Import)
  importModules imports {} (loadExts := false)

/-- Run the adversarial negative-control + positive-control suite dynamically against the
imported `IxE2EAudit.Tests` `.olean` environment (without linking `Tests` into `Main`). -/
private def runDynamicSelfTests (env : Environment) : IO (Nat × Array String × Array String) := do
  let negativeDefs : Array (String × Name × Name × AuditIssueKind × Array SpecHashPin) := #[
    ("NC01-vacuous-False-premise", `IxE2EAudit.Tests.bad_vacuous_false, `IxE2EAudit.Tests.good_mock_nonvac, .unwhitelistedPropHyp, #[]),
    ("NC02-hidden-optParam-letE-abbrev", `IxE2EAudit.Tests.bad_hidden_opt_let_abbrev, `IxE2EAudit.Tests.good_mock_nonvac, .unwhitelistedPropHyp, #[]),
    ("NC03-hidden-autoParam-letE-abbrev", `IxE2EAudit.Tests.bad_hidden_auto_let_abbrev, `IxE2EAudit.Tests.good_mock_nonvac, .unwhitelistedPropHyp, #[]),
    ("NC04-hidden-def-wrapper-telescope", `IxE2EAudit.Tests.bad_hidden_def_wrapper, `IxE2EAudit.Tests.good_mock_nonvac, .unwhitelistedPropHyp, #[]),
    ("NC05-polymorphic-unpinned-VK", `IxE2EAudit.Tests.bad_polymorphic_vk, `IxE2EAudit.Tests.good_mock_nonvac, .unpinnedVerifyArg, #[]),
    ("NC06-wrong-closed-VK", `IxE2EAudit.Tests.bad_wrong_vk, `IxE2EAudit.Tests.good_mock_nonvac, .unpinnedVerifyArg, #[]),
    ("NC07-unused-ghost-data-binder", `IxE2EAudit.Tests.bad_unused_ghost_binder, `IxE2EAudit.Tests.good_mock_nonvac, .dataBijectionMismatch, #[]),
    ("NC08-unwhitelisted-struct-binder", `IxE2EAudit.Tests.bad_unwhitelisted_struct_binder, `IxE2EAudit.Tests.good_mock_nonvac, .forbiddenDataBinder, #[]),
    ("NC09-opaque-Type-quantifier", `IxE2EAudit.Tests.bad_opaque_type_quantifier, `IxE2EAudit.Tests.good_mock_nonvac, .forbiddenTypeCarrier, #[]),
    ("NC10-banned-ChildKnowledgeAfter-direct", `IxE2EAudit.Tests.bad_banned_child_knowledge_direct, `IxE2EAudit.Tests.good_mock_nonvac, .bannedSymbol, #[]),
    ("NC11-banned-ChildKnowledgeAfter-transitive", `IxE2EAudit.Tests.bad_banned_child_knowledge_indirect, `IxE2EAudit.Tests.good_mock_nonvac, .bannedSymbol, #[]),
    ("NC12-missing-requireNonVac-witness", `IxE2EAudit.Tests.good_mock_capstone, `IxE2EAudit.Tests.nonexistent_nonvac_witness, .missingNonVacWitness, #[]),
    ("NC13-vacuous-requireNonVac-witness", `IxE2EAudit.Tests.good_mock_capstone, `IxE2EAudit.Tests.bad_nonvac_vacuous, .invalidNonVacWitness, #[]),
    ("NC14-wrong-fn-requireNonVac-witness", `IxE2EAudit.Tests.good_mock_capstone, `IxE2EAudit.Tests.bad_nonvac_wrong_fn, .invalidNonVacWitness, #[]),
    ("NC15-vacuous-or-False-conclusion", `IxE2EAudit.Tests.bad_vacuous_or_false_concl, `IxE2EAudit.Tests.good_mock_nonvac, .vacuousConclusion, #[]),
    ("NC16-unused-output-in-conclusion", `IxE2EAudit.Tests.bad_unused_output_in_concl, `IxE2EAudit.Tests.good_mock_nonvac, .unusedOutputInConclusion, #[]),
    ("NC17-inverted-verify-equation", `IxE2EAudit.Tests.bad_inverted_verify_eq, `IxE2EAudit.Tests.good_mock_nonvac, .invalidVerifyEq, #[]),
    ("NC18-tampered-spec-hash-pin", `IxE2EAudit.Tests.good_mock_capstone, `IxE2EAudit.Tests.good_mock_nonvac, .specHashMismatch,
      #[{ declName := `IxE2EAudit.Tests.MockSound
          expectedSha256 := "0000000000000000000000000000000000000000000000000000000000000000" }]),
    ("NC24-banned-V7DbExtractionWitness", `IxE2EAudit.Tests.bad_banned_v7_db_extraction, `IxE2EAudit.Tests.good_mock_nonvac, .bannedSymbol, #[]),
    ("NC26-P0-2-strict-lock-bypass-False-imp", `IxE2EAudit.Tests.strict_lock_bypass, `IxE2EAudit.Tests.good_mock_nonvac, .vacuousConclusion, #[]),
    ("NC27-P0-2-conj-bypass-unwhitelisted-prop", `IxE2EAudit.Tests.bad_conj_bypass_unwhitelisted_prop, `IxE2EAudit.Tests.good_mock_nonvac, .unwhitelistedPropHyp, #[]),
    ("NC28-P0-2-conj-bypass-forbidden-Type", `IxE2EAudit.Tests.bad_conj_bypass_forbidden_type, `IxE2EAudit.Tests.good_mock_nonvac, .forbiddenTypeCarrier, #[]),
    ("NC29-P0-2-conj-bypass-sneaky-def", `IxE2EAudit.Tests.bad_conj_bypass_sneaky_def, `IxE2EAudit.Tests.good_mock_nonvac, .vacuousConclusion, #[]),
    ("NC31-P0-2-closed-ground-eq-guard", `IxE2EAudit.Tests.bad_conj_closed_eq_guard, `IxE2EAudit.Tests.good_mock_nonvac, .unwhitelistedPropHyp, #[]),
    ("NC35-P0-2-conj-trivial-not-false", `IxE2EAudit.Tests.bad_conj_not_false, `IxE2EAudit.Tests.good_mock_nonvac, .vacuousConclusion, #[]),
    ("NC36-P0-2-conj-vacuous-lt-zero-guard", `IxE2EAudit.Tests.bad_conj_lt_zero_guard, `IxE2EAudit.Tests.good_mock_nonvac, .unwhitelistedPropHyp, #[]),
    ("NC37-Pass4-V1-ne-self-guard", `IxE2EAudit.Tests.bad_pass4_v1_ne_self, `IxE2EAudit.Tests.good_mock_nonvac, .unwhitelistedPropHyp, #[]),
    ("NC38-Pass4-V1-lt-self-guard", `IxE2EAudit.Tests.bad_pass4_v1_lt_self, `IxE2EAudit.Tests.good_mock_nonvac, .unwhitelistedPropHyp, #[]),
    ("NC39-Pass4-V1-mem-nil-guard", `IxE2EAudit.Tests.bad_pass4_v1_mem_nil, `IxE2EAudit.Tests.good_mock_nonvac, .unwhitelistedPropHyp, #[]),
    ("NC40-Pass4-V1-unconstructed-extractor-eq", `IxE2EAudit.Tests.bad_pass4_v1_unconstructed_extractor, `IxE2EAudit.Tests.good_mock_nonvac, .unwhitelistedPropHyp, #[]),
    ("NC41-Pass4-V1-mul-zero-le-guard", `IxE2EAudit.Tests.bad_pass4_v1_mul_zero_le, `IxE2EAudit.Tests.good_mock_nonvac, .unwhitelistedPropHyp, #[]),
    ("NC42-Pass4-V2-or-refl-vacuous", `IxE2EAudit.Tests.bad_pass4_v2_or_refl, `IxE2EAudit.Tests.good_mock_nonvac, .vacuousConclusion, #[]),
    ("NC48-Pass4-V4-exists-lt-self", `IxE2EAudit.Tests.bad_pass4_v4_exists_lt_self, `IxE2EAudit.Tests.good_mock_nonvac, .unwhitelistedPropHyp, #[]),
    ("NC49-Pass4-V4-exists-chosen-guard", `IxE2EAudit.Tests.bad_pass4_v4_exists_chosen_guard, `IxE2EAudit.Tests.good_mock_nonvac, .unwhitelistedPropHyp, #[]),
    ("NC50-Pass4-V4-exists-empty-list-forall", `IxE2EAudit.Tests.bad_pass4_v4_exists_empty_list_forall, `IxE2EAudit.Tests.good_mock_nonvac, .unwhitelistedPropHyp, #[])
  ]
  let mkPol (id : String) (thm : Name) (nv : Name) (pins : Array SpecHashPin) : PremisePolicy := {
    id := id
    thmName := thm
    verifyFn := `IxE2EAudit.Tests.mockVerify
    returnShape := .exceptOk
    pinnedArgs := #[{ argIndex := 0, allowedConsts := #[`IxE2EAudit.Tests.pinnedMockVk] }]
    allowTypeCarrier := false
    allowedDataTypes := #[`ByteArray, `Nat, `IxE2EAudit.Tests.MockClaim]
    allowedInsts := #[]
    allowedHyps := #[]
    requireNonVac := nv
    nonVacKind := .positiveAccept
    specHashPins := pins
    phase := .strictProved
  }
  runMetaInEnv env do
    let curEnv ← getEnv
    let mut passed : Nat := 0
    let mut fails : Array String := #[]
    let mut logs : Array String := #[]
    let mut cache : Ix.Kernel.Audit.Cache := {}

    -- Positive control: good_mock_capstone with real SHA-256 spec pin
    let mockHash ← match computeDeclSpecSha256 curEnv `IxE2EAudit.Tests.MockSound with
      | .ok h => pure h
      | .error e =>
        fails := fails.push s!"PC01: failed to hash MockSound: {e}"
        pure ""
    let pcPol := mkPol "PC01-good-mock" `IxE2EAudit.Tests.good_mock_capstone
      `IxE2EAudit.Tests.good_mock_nonvac
      #[{ declName := `IxE2EAudit.Tests.MockSound, expectedSha256 := mockHash }]
    let (pcRep, cache') ← auditCapstone .strictRelease pcPol cache
    cache := cache'
    if pcRep.status == .passedStrict then
      passed := passed + 1
      logs := logs.push s!"  [PASS] PC01-good-mock-capstone (strictRelease, nonVac=good_mock_nonvac, specSha256={mockHash.take 16}...)"
    else
      fails := fails.push s!"PC01-good-mock-capstone failed:\n{pcRep.render true}"

    -- Positive controls for `.boolTrue` and `.exceptOkSigma2` + Sigma2 duplicate-output NC23
    let pcBoolPol : PremisePolicy := {
      id := "PC03-good-boolTrue"
      thmName := `IxE2EAudit.Tests.good_mock_bool_capstone
      verifyFn := `IxE2EAudit.Tests.mockVerifyBool
      returnShape := .boolTrue
      pinnedArgs := #[{ argIndex := 0, allowedConsts := #[`IxE2EAudit.Tests.pinnedMockVk] }]
      allowTypeCarrier := false
      allowedDataTypes := #[`ByteArray]
      requireNonVac := `IxE2EAudit.Tests.good_mock_bool_nonvac
      nonVacKind := .positiveAccept
      phase := .strictProved
    }
    let (pcBoolRep, cache') ← auditCapstone .strictRelease pcBoolPol cache
    cache := cache'
    if pcBoolRep.status == .passedStrict then
      passed := passed + 1
      logs := logs.push "  [PASS] PC03-good-boolTrue-capstone (strictRelease, returnShape=boolTrue)"
    else
      fails := fails.push s!"PC03 failed:\n{pcBoolRep.render true}"

    let pcSigPol : PremisePolicy := {
      id := "PC04-good-sigma2"
      thmName := `IxE2EAudit.Tests.good_mock_sigma2_capstone
      verifyFn := `IxE2EAudit.Tests.mockVerifySigma2
      returnShape := .exceptOkSigma2
      pinnedArgs := #[{ argIndex := 0, allowedConsts := #[`IxE2EAudit.Tests.pinnedMockVk] }]
      allowTypeCarrier := false
      allowedDataTypes := #[`ByteArray, `IxE2EAudit.Tests.MockClaim]
      requireNonVac := `IxE2EAudit.Tests.good_mock_sigma2_nonvac
      nonVacKind := .positiveAccept
      phase := .strictProved
    }
    let (pcSigRep, cache') ← auditCapstone .strictRelease pcSigPol cache
    cache := cache'
    if pcSigRep.status == .passedStrict then
      passed := passed + 1
      logs := logs.push "  [PASS] PC04-good-sigma2-capstone (strictRelease, returnShape=exceptOkSigma2)"
    else
      fails := fails.push s!"PC04 failed:\n{pcSigRep.render true}"

    let ncSigPol : PremisePolicy := {
      id := "NC23-sigma2-duplicate-output"
      thmName := `IxE2EAudit.Tests.bad_sigma2_duplicate_output
      verifyFn := `IxE2EAudit.Tests.mockVerifySigma2
      returnShape := .exceptOkSigma2
      pinnedArgs := #[{ argIndex := 0, allowedConsts := #[`IxE2EAudit.Tests.pinnedMockVk] }]
      allowTypeCarrier := false
      allowedDataTypes := #[`ByteArray, `IxE2EAudit.Tests.MockClaim]
      requireNonVac := `IxE2EAudit.Tests.good_mock_sigma2_nonvac
      nonVacKind := .positiveAccept
      phase := .strictProved
    }
    let (ncSigRep, cache') ← auditCapstone .strictRelease ncSigPol cache
    cache := cache'
    if !ncSigRep.ok && ncSigRep.issues.any (·.kind == .dataBijectionMismatch) then
      passed := passed + 1
      logs := logs.push "  [CAUGHT] NC23-sigma2-duplicate-output -> dataBijectionMismatch"
    else
      fails := fails.push s!"NC23 failed:\n{ncSigRep.render true}"

    let ncSigRepAndIo ← do
      let posIoPol : PremisePolicy := {
        id := "PC05-good-ioExceptOkProdDone"
        thmName := `IxE2EAudit.Tests.good_mock_io_done_capstone
        verifyFn := `IxE2EAudit.Tests.mockVerifyIoProdDone
        returnShape := .ioExceptOkProdDone
        pinnedArgs := #[{ argIndex := 0, allowedConsts := #[`IxE2EAudit.Tests.pinnedMockVk] }]
        allowTypeCarrier := false
        allowedDataTypes := #[`ByteArray, `ST.Internal.Void, `IO.RealWorld, `IxE2EAudit.Tests.MockClaim, `Ixon.Env]
        requireNonVac := `IxE2EAudit.Tests.good_mock_io_done_nonvac
        nonVacKind := .positiveAccept
        phase := .strictProved
      }
      let (repIo, cache') ← auditCapstone .strictRelease posIoPol cache
      let ncIoPol : PremisePolicy := { posIoPol with
        id := "NC25-ioExceptOkProdDone-unused-bytes"
        thmName := `IxE2EAudit.Tests.bad_io_done_unused_bytes
      }
      let (repNcIo, cache'') ← auditCapstone .strictRelease ncIoPol cache'
      pure (repIo, repNcIo, cache'')
    let (repIo, repNcIo, cache') := ncSigRepAndIo
    cache := cache'
    if repIo.status == .passedStrict then
      passed := passed + 1
      logs := logs.push "  [PASS] PC05-good-ioExceptOkProdDone-capstone (strictRelease, returnShape=ioExceptOkProdDone)"
    else
      fails := fails.push s!"PC05 failed:\n{repIo.render true}"
    if !repNcIo.ok && repNcIo.issues.any (·.kind == .unusedOutputInConclusion) then
      passed := passed + 1
      logs := logs.push "  [CAUGHT] NC25-ioExceptOkProdDone-unused-bytes -> unusedOutputInConclusion"
    else
      fails := fails.push s!"NC25 failed:\n{repNcIo.render true}"

    -- Negative controls 1..18
    for (label, thm, nv, expKind, pins) in negativeDefs do
      let pol := mkPol label thm nv pins
      let (rep, cache') ← auditCapstone .strictRelease pol cache
      cache := cache'
      if !rep.ok && rep.issues.any (·.kind == expKind) then
        passed := passed + 1
        logs := logs.push s!"  [CAUGHT] {label} -> {expKind.tag}"
      else
        fails := fails.push s!"{label}: expected `{expKind.tag}`, got:\n{rep.render true}"

    -- Negative controls 19..21: programmatic kernel-`Expr` injection of `sorryAx`,
    -- `Lean.ofReduceBool`, and `Lean.trustCompiler`
    match curEnv.find? `IxE2EAudit.Tests.good_mock_capstone with
    | some (.thmInfo goodInfo) =>
      let injCases : Array (String × Name × Array Name × Array Name) := #[
        ("NC19-hard-banned-sorryAx", `sorryAx, #[``sorryAx], #[`IxE2EAudit.Tests.good_mock_capstone]),
        ("NC20-hard-banned-ofReduceBool", `Lean.ofReduceBool, #[`Lean.ofReduceBool], #[]),
        ("NC21-hard-banned-trustCompiler", `Lean.trustCompiler, #[`Lean.trustCompiler], #[])
      ]
      for (label, badSym, fakeAxs, fakeOrigins) in injCases do
        let injPol := mkPol label `IxE2EAudit.Tests.good_mock_capstone `IxE2EAudit.Tests.good_mock_nonvac #[]
        let badDom : Expr :=
          if badSym == ``sorryAx then
            mkApp2 (Expr.const ``sorryAx [Level.succ Level.zero])
              (Expr.sort Level.zero) (Expr.const ``Bool.false [])
          else
            mkApp3 (Expr.const ``Eq [Level.succ Level.zero])
              (Expr.const ``Bool []) (Expr.const badSym []) (Expr.const ``Bool.true [])
        let injectedType := Expr.forallE `hBad badDom goodInfo.type .default
        let (repE, cache') ← auditExprWithPolicy .baseline injPol injectedType
          Ix.Kernel.Audit.logicalAxioms #[badSym] #[] cache false
        cache := cache'
        let (repA, cache'') ← auditExprWithPolicy .baseline injPol goodInfo.type
          (Ix.Kernel.Audit.logicalAxioms ++ fakeAxs) #[badSym] fakeOrigins cache' false
        cache := cache''
        if !repE.ok && repE.issues.any (·.kind == .bannedSymbol) &&
           !repA.ok && repA.issues.any (fun i => i.kind == .bannedSymbol || i.kind == .nonStandardAxiom) then
          passed := passed + 1
          logs := logs.push s!"  [CAUGHT] {label} -> bannedSymbol & nonStandardAxiom"
        else
          fails := fails.push s!"{label}: failed to reject `{badSym}`"
    | _ =>
      fails := fails.push "missing IxE2EAudit.Tests.good_mock_capstone in environment"

    -- Negative control 22: `strictRelease` catches banned `IxCC.Argument.V10.V7KnowledgeSound128`
    let nc22Pol := mkPol "NC22-banned-V7KnowledgeSound128"
      `IxE2EAudit.Tests.bad_banned_v7_knowledge_sound_128 `IxE2EAudit.Tests.good_mock_nonvac #[]
    let (rep22, cache') ← auditCapstone .strictRelease nc22Pol cache
    cache := cache'
    if !rep22.ok && rep22.issues.any (fun i => i.kind == .bannedSymbol && i.symbol? == some `IxCC.Argument.V10.V7KnowledgeSound128) then
      passed := passed + 1
      logs := logs.push "  [CAUGHT] NC22-strict-release-rejects-V7KnowledgeSound128 -> bannedSymbol"
    else
      fails := fails.push s!"NC22 failed:\n{rep22.render true}"

    -- Negative control 30 (`P0-2`): disconnected universal conjunct / unanchored required anchor
    let nc30Pol : PremisePolicy := {
      mkPol "NC30-P0-2-disconnected-anchor" `IxE2EAudit.Tests.bad_conj_disconnected_anchor
        `IxE2EAudit.Tests.good_mock_nonvac #[] with
      requiredAnchors := #[`IxE2EAudit.Tests.MockAnchor]
    }
    let (rep30, cache') ← auditCapstone .strictRelease nc30Pol cache
    cache := cache'
    if !rep30.ok && rep30.issues.any (·.kind == .unanchoredConclusion) then
      passed := passed + 1
      logs := logs.push "  [CAUGHT] NC30-P0-2-disconnected-forall-unanchored -> unanchoredConclusion"
    else
      fails := fails.push s!"NC30 failed:\n{rep30.render true}"

    -- Negative controls 32 & 33 + Positive Control 7 (`P1-3`): tightened `.companionTheorem`
    let nc32Pol : PremisePolicy := {
      mkPol "NC32-P1-3-companion-conditional" `IxE2EAudit.Tests.good_mock_capstone
        `IxE2EAudit.Tests.bad_companion_conditional_verify #[] with
      nonVacKind := .companionTheorem
    }
    let (rep32, cache') ← auditCapstone .strictRelease nc32Pol cache
    cache := cache'
    if !rep32.ok && rep32.issues.any (·.kind == .invalidNonVacWitness) then
      passed := passed + 1
      logs := logs.push "  [CAUGHT] NC32-P1-3-companion-conditional-verify-premise -> invalidNonVacWitness"
    else
      fails := fails.push s!"NC32 failed:\n{rep32.render true}"

    let nc33Pol : PremisePolicy := {
      id := "NC33-P1-3-companion-negative-only"
      thmName := `IxE2EAudit.Tests.good_mock_bool_capstone
      verifyFn := `IxE2EAudit.Tests.mockVerifyBool
      returnShape := .boolTrue
      pinnedArgs := #[{ argIndex := 0, allowedConsts := #[`IxE2EAudit.Tests.pinnedMockVk] }]
      allowTypeCarrier := false
      allowedDataTypes := #[`ByteArray]
      requireNonVac := `IxE2EAudit.Tests.bad_companion_negative_only
      nonVacKind := .companionTheorem
      phase := .strictProved
    }
    let (rep33, cache') ← auditCapstone .strictRelease nc33Pol cache
    cache := cache'
    if !rep33.ok && rep33.issues.any (·.kind == .invalidNonVacWitness) then
      passed := passed + 1
      logs := logs.push "  [CAUGHT] NC33-P1-3-companion-negative-only-false -> invalidNonVacWitness"
    else
      fails := fails.push s!"NC33 failed:\n{rep33.render true}"

    let pc07Pol : PremisePolicy := {
      mkPol "PC07-P1-3-companion-positive" `IxE2EAudit.Tests.good_mock_capstone
        `IxE2EAudit.Tests.good_companion_accept_witness #[] with
      nonVacKind := .companionTheorem
    }
    let (rep07, cache') ← auditCapstone .strictRelease pc07Pol cache
    cache := cache'
    if rep07.status == .passedStrict then
      passed := passed + 1
      logs := logs.push "  [PASS] PC07-P1-3-companion-positive-accept (strictRelease, nonVacKind=companionTheorem)"
    else
      fails := fails.push s!"PC07 failed:\n{rep07.render true}"

    -- Pass-4 `P1-1` Vectors 2 & 3 anchored negative controls (NC43..NC47):
    let pass4AnchoredCases : Array (String × Name × Name × AuditIssueKind) := #[
      ("NC43-Pass4-V2-or-dead-anchor", `IxE2EAudit.Tests.bad_pass4_v2_or_dead_anchor, `IxE2EAudit.Tests.MockAnchor, .unanchoredConclusion),
      ("NC44-Pass4-V3-sneaky-eq-def-stopConsts", `IxE2EAudit.Tests.bad_pass4_v3_sneaky_eq_def, `IxE2EAudit.Tests.SneakyEqGuard, .unwhitelistedPropHyp),
      ("NC45-Pass4-V3-sneaky-conj-false-def-stopConsts", `IxE2EAudit.Tests.bad_pass4_v3_sneaky_conj_false_def, `IxE2EAudit.Tests.SneakyConjFalse, .vacuousConclusion),
      ("NC46-Pass4-V3-sneaky-match-def-stopConsts", `IxE2EAudit.Tests.bad_pass4_v3_sneaky_match_def, `IxE2EAudit.Tests.SneakyMatchWrapper, .vacuousConclusion),
      ("NC47-Pass4-V3-sneaky-prop-struct-stopConsts", `IxE2EAudit.Tests.bad_pass4_v3_sneaky_prop_struct, `IxE2EAudit.Tests.SneakyPropStruct, .vacuousConclusion),
      ("NC51-Pass4-V3-sneaky-irreducible-def", `IxE2EAudit.Tests.bad_pass4_v3_sneaky_irred_def, `IxE2EAudit.Tests.SneakyIrredWrapper, .vacuousConclusion)
    ]
    for (label, thm, anchor, expKind) in pass4AnchoredCases do
      let pol : PremisePolicy := {
        mkPol label thm `IxE2EAudit.Tests.good_mock_nonvac #[] with
        requiredAnchors := #[anchor]
      }
      let (rep, cache') ← auditCapstone .strictRelease pol cache
      cache := cache'
      if !rep.ok && rep.issues.any (·.kind == expKind) then
        passed := passed + 1
        logs := logs.push s!"  [CAUGHT] {label} -> {expKind.tag}"
      else
        fails := fails.push s!"{label}: expected `{expKind.tag}`, got:\n{rep.render true}"

    -- Negative control 34 (`P1-3`): fail-closed budget truncation
    match curEnv.find? `IxE2EAudit.Tests.good_mock_capstone with
    | some (.thmInfo gInfo) =>
      let scanTrunc := scanBannedInExpr curEnv #[] gInfo.type 1
      let normTrunc ← normalizePremise #[] {} gInfo.type false true 0
      if scanTrunc.truncated && normTrunc.truncated then
        passed := passed + 1
        logs := logs.push "  [CAUGHT] NC34-P1-3-budget-truncation -> fail-closed truncated=true"
      else
        fails := fails.push s!"NC34 failed: scan={scanTrunc.truncated}, norm={normTrunc.truncated}"
    | _ => fails := fails.push "NC34: missing good_mock_capstone"

    return (passed, fails, logs)

def main (args : List String) : IO UInt32 := do
  let opts ← match parseArgs args with
    | .ok o => pure o
    | .error msg =>
      IO.eprintln s!"error: {msg}"
      return 2
  match opts.action with
  | .help =>
    IO.println usage
    return 0
  | .list =>
    IO.println s!"Registered .release capstone policies ({IxE2EAudit.Registry.releasePolicies.size}):"
    for p in IxE2EAudit.Registry.releasePolicies do
      let phaseTag := match p.phase with
        | .strictProved => "STRICT-PROVED"
        | .baselineRatchet .. => "BASELINE-RATCHET"
        | .plannedSlot w _ => s!"PLANNED({w})"
      IO.println s!"  - [{phaseTag}] {p.id}: `{p.thmName}` (verify=`{p.verifyFn}`)"
    return 0
  | .printSpecHashes =>
    let env ← loadAuditEnvironment #[`IxE2EAudit.AuditEnv, `IxE2EAudit.Tests]
    IO.println "Canonical ClosureManifest SHA-256 digests:"
    for d in IxE2EAudit.Registry.trackedSpecDecls do
      match computeDeclSpecSha256 env d with
      | .ok h => IO.println ("  { declName := `" ++ toString d ++ ", expectedSha256 := \"" ++ h ++ "\" },")
      | .error e => IO.eprintln s!"  ERROR `{d}`: {e}"
    return 0
  | .selfTest =>
    let env ← loadAuditEnvironment #[`IxE2EAudit.AuditEnv, `IxE2EAudit.Tests]
    IO.println "=== E2EStatementLock Self-Test Suite (Positive + Adversarial Negative Controls) ==="
    let (passed, fails, logs) ← runDynamicSelfTests env
    for l in logs do IO.println l
    if fails.isEmpty then
      IO.println s!"SELF-TEST PASS: {passed}/{passed} controls verified."
      return 0
    else
      for f in fails do IO.eprintln s!"FAIL: {f}"
      IO.eprintln s!"SELF-TEST FAIL: {fails.size} failure(s)."
      return 1
  | .auditBaseline | .strictRelease =>
    let mode : AuditMode := if opts.action == .strictRelease then .strictRelease else .baseline
    let modeLabel := if mode == .strictRelease then "strict-release" else "audit-baseline"
    IO.println s!"=== E2EStatementLock ({modeLabel}) ==="
    -- 1. Validate 84-accept-path release ledger
    match Ix.Ledger.AcceptPaths.validateLedger with
    | .error err =>
      IO.eprintln s!"FAIL: AcceptPaths.validateLedger failed: {err}"
      return 1
    | .ok ls =>
      IO.println s!"Ledger: {ls.total} paths ({ls.releaseCount} release: {ls.provedReleaseCount} proved, {ls.partialProofReleaseCount} partialProof, {ls.pendingReleaseCount} pendingTracks, {ls.zkInProgressCount} zkInProgress; {ls.devCount} dev, {ls.relabelCount} relabel, {ls.removeCount} remove)"
    -- 2. Load compiled kernel environment
    let env ← loadAuditEnvironment #[`IxE2EAudit.AuditEnv, `IxE2EAudit.Tests]
    -- 3. Run adversarial negative-control + positive-control self-tests
    IO.println "\n--- Adversarial Negative & Positive Controls ---"
    let (stPassed, stFails, stLogs) ← runDynamicSelfTests env
    for l in stLogs do IO.println l
    if !stFails.isEmpty then
      for f in stFails do IO.eprintln s!"SELF-TEST FAIL: {f}"
      return 1
    -- 4. Audit every registered `.release` capstone
    IO.println s!"\n--- Registered .release Capstones ({modeLabel}) ---"
    let summary ← runMetaInEnv env <| auditPolicies mode IxE2EAudit.Registry.releasePolicies
    for r in summary.reports do
      IO.println (r.render opts.verbose)
    let nStrict := summary.countStatus .passedStrict
    let nRatchet := summary.countStatus .passedBaselineRatchet
    let nPlanned := summary.countStatus .planned
    let nFailed := summary.countStatus .failed
    let nNonVacPending := summary.countNonVacPending
    IO.println s!"\nSummary ({modeLabel}): selfTests={stPassed}/{stPassed}, strictProved={nStrict}, baselineRatchet={nRatchet}, planned={nPlanned}, failed={nFailed}, nonVacPending={nNonVacPending}/{summary.reports.size}"
    if summary.allPassed then
      IO.println s!"RESULT: PASS ({modeLabel})"
      return 0
    else
      IO.eprintln s!"RESULT: FAIL ({modeLabel}, {nFailed} capstone failure(s))"
      return 1
