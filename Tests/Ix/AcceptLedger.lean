import LSpec
import Ix.Ledger.AcceptPaths
import Ix.Cli.BatchVerifier
import Ix.Cli.CheckLeanCmd
import Ix.Cli.VerifyHostCmd
import Ix.Cli.ClaimPolicy
import Ix.Cli.FormalAiur
import Ix.Cli.VerifyCmd
import Ix.Cli.ProveCmd
import Ix.Cli.ProveBindingCmd
import Ix.Cli.ProveElabCmd
import Ix.Cli.CompressCmd
import Ix.Cli.AggregateCmd
import Ix.Cli.CheckCmd
import Ix.Cli.RefineCmd
import Ix.Cli.CodegenCmd
import Ix.Cli.DevCmd
import Ix.Cli.Options
import Ix.Aiur.Artifact

/-! # Track B: 84-Accept-Path Theorem Ledger & Fail-Closed CLI Unit Tests (`accept-ledger`)

Covers:
1. Structural & soundness invariant validation of `Ix.Ledger.AcceptPaths` (`R01`–`R84`);
2. Strictest verifier defaults (`BatchVerifier.modeRef` default `.lean`, ZK in-progress notice,
   IXHC v2 default on `ixck check --host-out` / `ixck verify-host`);
3. Release vs `ix dev` CLI parse split (positive and negative tests across producers and verifiers,
   plus belt-and-suspenders runtime guard in `VerifyCmd.runVerifyCmd`);
4. `L2` (`CheckLeanCmd.runExit`, `runStatus`, and `runExit_zero` theorem witness);
5. `L3` (`FormalAiur.devKeysForFrontend` bare `--dev-keys` guard);
6. `L4` (removed `IX_IXVM_COMPILED_PIN*`, `IX_*_DIGEST`, `IX_AGGR_FIXED_IXVM_VK`);
7. `R23b` (`ClaimPolicy.checkPinnedLiteralRoles` fail-closed on missing table bytes even under
   `--allow-custom-literal-support`). -/

namespace Tests.Ix.AcceptLedger

open LSpec
open Ix.Ledger.AcceptPaths
open Ix.Cli.Options

private def parseOk (cmd : Cli.Cmd) (args : List String) : Bool :=
  match cmd.process args with
  | .ok _ => true
  | .error _ => false

private def hasSub (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def zeroHex : String :=
  String.ofList (List.replicate 64 '0')

def suite : IO Spec := do
  -- 1. 84-accept-path theorem ledger validation
  let ledgerRes := validateLedger
  let ledgerOk := match ledgerRes with
    | .ok s =>
      s.total == 84 &&
      s.releaseCount > 0 &&
      s.provedReleaseCount > 0 &&
      s.pendingReleaseCount > 0 &&
      s.zkInProgressCount == 1 &&
      s.devCount > 0 &&
      s.relabelCount > 0 &&
      s.removeCount > 0 &&
      s.fixedExitZeroCount ≥ 15
    | .error _ => false
  let allIdsFound := expectedIds.all fun id => (findById? id).isSome
  let noProverInputOnProved := acceptPaths.all fun e =>
    match e.theoremStatus with
    | .proved _ hyps => !hyps.contains .proverInput && !hyps.contains .recursionAssumption
    | _ => true
  let citedNonEmpty := !allCitedTheorems.isEmpty

  -- 2. Strictest defaults & ZK in-progress notice
  let zkNotice := Ix.Cli.BatchVerifier.zkInProgressNotice
  let zkNoticesOk :=
    hasSub zkNotice "ZK IN PROGRESS" &&
    hasSub zkNotice "No privacy claim is made" &&
    hasSub Ix.Cli.BatchVerifier.outerZkNotice zkNotice &&
    hasSub (Ix.Cli.BatchVerifier.outerNoticeFor .lean true false) zkNotice &&
    hasSub (Ix.Cli.BatchVerifier.outerNoticeFor .lean true true) zkNotice &&
    hasSub (Ix.Cli.BatchVerifier.outerNoticeFor .rust true false) zkNotice &&
    hasSub (Ix.Cli.BatchVerifier.outerNoticeFor .rust true true) zkNotice &&
    !hasSub (Ix.Cli.BatchVerifier.outerNoticeFor .lean false false) "ZK IN PROGRESS"

  -- 3. Release vs `ix dev` CLI parse split (negative on release, positive on `ix dev`)
  let releaseVerifyRefusesDevFlags :=
    !parseOk verifyCmd ["--rust-verifier", zeroHex] &&
    !parseOk verifyCmd ["--dev-keys", zeroHex] &&
    !parseOk verifyCmd ["--allow-uncertified-ixvm", zeroHex] &&
    !parseOk verifyCmd ["--dynamic-claim", "c.bin", zeroHex] &&
    !parseOk verifyCmd ["--dynamic-vk", "v.vk", zeroHex] &&
    !parseOk verifyCmd ["--linked-entry", "e.bin", zeroHex] &&
    !parseOk verifyCmd ["--allow-dynamic-circuit", s!"{zeroHex}:0:1:1", zeroHex] &&
    !parseOk verifyCmd ["--allow-linked-circuit", s!"{zeroHex}:0:{zeroHex}:{zeroHex}:{zeroHex}", zeroHex] &&
    !parseOk verifyCmd ["--outer-vk", "o.vk", zeroHex] &&
    !parseOk verifyCmd ["--outer-vk-digest", zeroHex, zeroHex] &&
    !parseOk verifyCmd ["--outer-meta", "o.json", zeroHex] &&
    !parseOk verifyCmd ["--outer-meta-digest", zeroHex, zeroHex] &&
    !parseOk verifyCmd ["--allow-legacy", zeroHex] &&
    !parseOk legacyVerifyCmd ["--allow-legacy", zeroHex]

  let releaseProducersRefuseDevFlags :=
    !parseOk Ix.Cli.ProveCmd.proveClaimCmd ["--dev-keys"] &&
    !parseOk Ix.Cli.ProveCmd.proveClaimCmd ["--allow-uncertified-ixvm"] &&
    !parseOk Ix.Cli.ProveCmd.proveEnvCmd ["--dev-keys", "--ixes", "m.ixes", "e.ixe"] &&
    !parseOk Ix.Cli.ProveCmd.proveEnvCmd ["--allow-uncertified-ixvm", "--ixes", "m.ixes", "e.ixe"] &&
    !parseOk proveBindingCmd ["--dev-keys", "e.ixe"] &&
    !parseOk proveBindingCmd ["--allow-uncertified-ixvm", "e.ixe"] &&
    !parseOk proveElabCmd ["--dev-keys", "s.ix"] &&
    !parseOk proveElabCmd ["--allow-uncertified-ixvm", "s.ix"] &&
    !parseOk compressCmd ["--dev-keys", zeroHex] &&
    !parseOk compressCmd ["--allow-uncertified-ixvm", zeroHex] &&
    !parseOk aggregateCmd ["--dev-keys", "--ixe", "e.ixe", "--ixes", "m.ixes"] &&
    !parseOk aggregateCmd ["--allow-uncertified-ixvm", "--ixe", "e.ixe", "--ixes", "m.ixes"] &&
    !parseOk Ix.Cli.CheckCmd.checkVmCmd ["--dev-keys"] &&
    !parseOk Ix.Cli.CheckCmd.checkVmCmd ["--allow-uncertified-ixvm"] &&
    !parseOk Ix.Cli.RefineCmd.shardRefineCmd ["--dev-keys", "--ixes", "m.ixes", "--out", "o.ixes", "e.ixe"] &&
    !parseOk Ix.Cli.RefineCmd.shardRefineCmd ["--allow-uncertified-ixvm", "--ixes", "m.ixes", "--out", "o.ixes", "e.ixe"]

  let releaseVerifyKeepsPinnedPaths :=
    parseOk verifyCmd ["--root-only", "--aggregate", zeroHex] &&
    parseOk verifyCmd ["--ixvm-vk", "i.vk", zeroHex] &&
    parseOk verifyCmd ["--aggregate", "--aggr-vk", "a.vk", "--ixe", "e.ixe", zeroHex] &&
    parseOk verifyCmd ["--binding-proof", "b.proof", zeroHex] &&
    parseOk verifyCmd ["--backend", "ixvm-a", zeroHex] &&
    parseOk verifyCmd ["--qrom64", zeroHex]

  let devCommandsAcceptDevFlags :=
    parseOk devVerifyCmd ["--rust-verifier", zeroHex] &&
    parseOk devVerifyCmd ["--dev-keys", "--ixvm-compiled", "c.ixa", zeroHex] &&
    parseOk devVerifyCmd ["--allow-uncertified-ixvm", "--ixvm-compiled", "c.ixa", zeroHex] &&
    parseOk devVerifyCmd ["--outer-vk", "o.vk", "--outer-vk-digest", zeroHex,
      "--outer-meta", "o.json", "--outer-meta-digest", zeroHex, zeroHex] &&
    parseOk devVerifyCmd ["--dynamic-claim", "c.bin", "--dynamic-vk", "v.vk",
      "--allow-dynamic-circuit", s!"{zeroHex}:0:1:1", zeroHex] &&
    parseOk devCmd ["verify", "--rust-verifier", zeroHex] &&
    parseOk devCmd ["prove", "claim", "--dev-keys"] &&
    parseOk devCmd ["prove", "env", "--dev-keys", "--ixes", "m.ixes", "e.ixe"] &&
    parseOk devCmd ["prove", "binding", "--dev-keys", "e.ixe"] &&
    parseOk devCmd ["prove", "elab", "--dev-keys", "s.ix"] &&
    parseOk devCmd ["compress", "--dev-keys", zeroHex] &&
    parseOk devCmd ["aggregate", "--dev-keys", "--ixe", "e.ixe", "--ixes", "m.ixes"] &&
    parseOk devCmd ["check-vm", "--dev-keys"] &&
    parseOk codegenCmd ["--check", "--dev-keys"]

  -- Belt-and-suspenders runtime guard: `runVerifyCmd` rejects dev-parsed flags
  let runtimeGuardOk ← match devVerifyCmd.process ["--rust-verifier", zeroHex] with
    | .ok (_, parsed) =>
      let (out, rc) ← IO.FS.withIsolatedStreams (Ix.Cli.VerifyCmd.runVerifyCmd parsed)
      pure (rc == exitUsage && hasSub out "ix dev verify")
    | .error _ => pure false

  -- 4. L2: `CheckLeanCmd.runExit` returns `exitPartial` (4) for selected/declined/unbound
  let emptyReport : Ix.Cli.CheckLeanCmd.CheckReport := {
    targets := #[], execution := .serial, omitted := #[], records := 0
    inputMs := 0, prepareMs := 0, elapsedMs := 0, subjectMicros := 0
    supportMicros := 0, readMicros := 0, bound := true
    artifactAdmission := some (.logical 1)
  }
  let unboundReport : Ix.Cli.CheckLeanCmd.CheckReport :=
    { emptyReport with bound := false, artifactAdmission := none }
  let l2ExitOk :=
    Ix.Cli.CheckLeanCmd.runExit emptyReport true false false == 0 &&
    Ix.Cli.CheckLeanCmd.runStatus emptyReport true false == "ok" &&
    Ix.Cli.CheckLeanCmd.runExit emptyReport false false false == Ix.Cli.CheckLeanCmd.exitPartial &&
    Ix.Cli.CheckLeanCmd.runStatus emptyReport false false == "partial" &&
    Ix.Cli.CheckLeanCmd.runExit emptyReport true false true == Ix.Cli.CheckLeanCmd.exitPartial &&
    Ix.Cli.CheckLeanCmd.runStatus emptyReport true true == "partial" &&
    Ix.Cli.CheckLeanCmd.runExit unboundReport true false false == Ix.Cli.CheckLeanCmd.exitPartial &&
    Ix.Cli.CheckLeanCmd.runStatus unboundReport true false == "partial"
  -- Confirm `runExit_zero` theorem type-checks and enforces all 7 invariants
  let _hZeroWitness : ∀ (r : Ix.Cli.CheckLeanCmd.CheckReport) (w h a : Bool),
      Ix.Cli.CheckLeanCmd.runExit r w h a = 0 →
      r.hasReject = false ∧ r.failures.isEmpty = true ∧ w = true ∧ a = false ∧
      r.artifactAdmission.isSome = true ∧ r.conditionalOn.isEmpty = true ∧ r.tier.active = false :=
    fun _ _ _ _ hz => Ix.Cli.CheckLeanCmd.runExit_zero hz

  -- 5. L3: `FormalAiur.devKeysForFrontend` requires explicit `--frontend-artifact` or `--frontend-vk`
  let l3FrontendGuardOk :=
    (match devVerifyCmd.process ["--dev-keys", zeroHex] with
      | .ok (_, p) => !Ix.Cli.FormalAiur.devKeysForFrontend p
      | .error _ => false) &&
    (match devVerifyCmd.process ["--dev-keys", "--frontend-artifact", "fe.ixa", zeroHex] with
      | .ok (_, p) => Ix.Cli.FormalAiur.devKeysForFrontend p
      | .error _ => false) &&
    (match devVerifyCmd.process ["--dev-keys", "--frontend-vk", "fe.vk", zeroHex] with
      | .ok (_, p) => Ix.Cli.FormalAiur.devKeysForFrontend p
      | .error _ => false)

  -- 6. L4: explicit `--aggr-mode` controls `fixedIxvmVkEnabled`; `AiurArtifact.expected` reads flags only
  let l4AggrModeOk ← do
    let dyn ← match verifyCmd.process ["--aggregate", "--aggr-mode", "dynamic", zeroHex] with
      | .ok (_, p) => pure (!(← Ix.Cli.FormalAiur.fixedIxvmVkEnabled p))
      | .error _ => pure false
    let fix ← match verifyCmd.process ["--aggregate", "--aggr-mode", "fixed", zeroHex] with
      | .ok (_, p) => Ix.Cli.FormalAiur.fixedIxvmVkEnabled p
      | .error _ => pure false
    let noEnvDigest ← pure ((← Ix.AiurArtifact.expected none "IX_AIUR_ARTIFACT").isNone &&
      (← Ix.AiurArtifact.expected (some zeroHex) "IX_AIUR_ARTIFACT") == some zeroHex)
    pure (dyn && fix && noEnvDigest)

  -- 7. R23b: `ClaimPolicy.checkPinnedLiteralRoles` refuses missing role-table bytes even with
  --    `customLiteralSupport := true`
  let r23bOk ← do
    let spec ← IO.ofExcept Ix.SpecDigest.specDigest
    let defaultTable ← IO.ofExcept Ix.Kernel.Reader.defaultTableAddress
    let customAddr := Address.blake3 "r23b-missing-custom-table".toUTF8
    let ctx : Ix.ClaimContext := { spec, binding := customAddr, axioms := none }
    match ← (Ix.Cli.ClaimPolicy.checkPinnedLiteralRoles { customLiteralSupport := true }
        defaultTable ctx []).toBaseIO with
    | .ok () => pure false
    | .error e => pure (hasSub (toString e) "requires role-table bytes" &&
        hasSub (toString e) "True / True.intro")

  -- 8. IXHC v2 default on `ixck check --host-out` / `ixck verify-host`
  let ixhcV2DefaultOk ← do
    let v2Def ← match checkLeanCmd.process ["--host-out", "out.ixhc", "a.ixe"] with
      | .ok (_, p) =>
        match ← Ix.Cli.CheckLeanCmd.parseOptions p "a.ixe" with
        | .ok o => pure o.hostV2
        | .error _ => pure false
      | .error _ => pure false
    let v1Opt ← match checkLeanCmd.process ["--host-out", "out.ixhc", "--host-v1", "a.ixe"] with
      | .ok (_, p) =>
        match ← Ix.Cli.CheckLeanCmd.parseOptions p "a.ixe" with
        | .ok o => pure (!o.hostV2)
        | .error _ => pure false
      | .error _ => pure false
    let conflictRefused ← match checkLeanCmd.process ["--host-out", "out.ixhc", "--host-v1", "--host-v2", "a.ixe"] with
      | .ok (_, p) =>
        match ← Ix.Cli.CheckLeanCmd.parseOptions p "a.ixe" with
        | .ok _ => pure false
        | .error _ => pure true
      | .error _ => pure false
    let verifyHostFlags :=
      parseOk verifyHostCmd [zeroHex, "a.ixe"] &&
      parseOk verifyHostCmd ["--v1", zeroHex, "a.ixe"] &&
      parseOk verifyHostCmd ["--v2", zeroHex, "a.ixe"]
    pure (v2Def && v1Opt && conflictRefused && verifyHostFlags)

  return do
    itBool "84-accept-path theorem ledger validates cleanly (R01..R84 bijection & counts)"
      (ledgerOk && allIdsFound && noProverInputOnProved && citedNonEmpty)
    itBool "ZK in-progress disclosure appears on every hiding outer notice variant"
      zkNoticesOk
    itBool "release `ix verify` and `ix legacy verify` reject bypass, prover-chosen-key, and dead flags at parse time"
      releaseVerifyRefusesDevFlags
    itBool "release producer commands (`prove`, `compress`, `aggregate`, `check vm`, `shard refine`) reject bypass flags"
      releaseProducersRefuseDevFlags
    itBool "release `ix verify` retains pinned paths (--root-only, --ixvm-vk, --aggr-vk, --binding-proof, --backend ixvm-a, --qrom64)"
      releaseVerifyKeepsPinnedPaths
    itBool "`ix dev` mounts dev verify, prove, compress, aggregate, check-vm, and codegen with bypass flags"
      devCommandsAcceptDevFlags
    itBool "`VerifyCmd.runVerifyCmd` runtime guard refuses dev-parsed flags fail-closed"
      runtimeGuardOk
    itBool "L2: `CheckLeanCmd.runExit` exits 4 (`partial`) on selected, --allow-declined, and unbound runs"
      l2ExitOk
    itBool "L3: bare `--dev-keys` cannot bypass committed frontend pin without --frontend-artifact or --frontend-vk"
      l3FrontendGuardOk
    itBool "L4: `--aggr-mode` selects fixed/dynamic cleanly and `AiurArtifact.expected` reads CLI flags only"
      l4AggrModeOk
    itBool "R23b: `ClaimPolicy.checkPinnedLiteralRoles` refuses missing table bytes even under --allow-custom-literal-support"
      r23bOk
    itBool "IXHC v2 is default on `ixck check --host-out` with --host-v1 opt-in and conflict guard"
      ixhcV2DefaultOk

end Tests.Ix.AcceptLedger
