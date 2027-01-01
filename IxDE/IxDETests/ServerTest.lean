import IxDE.Elab
import IxDE.Server
import IxDE.Console.Html
import IxDE.Console.Web
import IxDE.Console.Repl
import IxDE.IxonData
import IxCK.Kernel.Audit.Axioms

/-!
# `IxDETests.ServerTest` — Gate G2 Compile-Time Hygiene Fences & End-to-End Verification Suite

## Part A: Compile-Time Hygiene Fences (Standard Axioms Only, ZERO JSON!)
1. `#guard_module_axioms_under IxDE.Elab IxDE.Server` — verifies EVERY safe declaration in every
   module under `IxDE.Elab` and `IxDE.Server` depends ONLY on `[propext, Classical.choice, Quot.sound]`.
2. Explicit `#guard_msgs in #print axioms` fences on core Gate G2 theorems.
3. Compile-time **zero-JSON import fence** (`run_cmd`) asserting NO `IxDE.Elab*` or `IxDE.Server*`
   module imports `Lean.Data.Json` (or any submodule of `Lean.Data.Json`).

## Part B: End-to-End Runtime Test Suite (`ixde-server-test`)
1. Binary `IxON v6` (`EA 13`) RPC roundtrip + ergonomic `.ixon` CLI rendering (`IxDE.IxonData`) + `Help` + `0/1/2` exit codes
2. Warm `LoadedImportEnv` cache MISS vs HIT + frozen-base/mutable-overlay fork + `E9 1C` snapshot roundtrip/tamper + `CancelToken`
3. Dual frontend: `.lean` AND binary `E9 1D` `PreIxon` → `VerifyElabV2` → `ElabClaimV2` (`E8 0B 00 07 03`, Tier-1 `Prop` fast path) → `verifyPairedElabV2`
4. Structured `declarations` / `show` (exact + suffix + ambiguous) / `context` / `goals` (from `MetaV2State`, zero stdout scraping) + warm multi-decl `prove-session` (`E9 0E`) + 8-try CAS rebase + `extract-{sorry,goal,have}`
5. `B2M16` DAG `nearestSorryConstants` + `verify --no-sorry --no-new-axioms --no-unsafe --expected-type --affected` with isolated baseline axioms (`ap/multi-swarm` audit fix)
6. Hierarchical proof-gated `goal`s (`create`/`split`/`revise`/`accept` rejecting `sorryAx` & accepting valid proof) + lane-subtree delegation + retired token `LANE_CLOSED` (allowing `status`) + cursor/dedup inbox
7. Pre-mutation binary journal crash recovery (`MERGEBATCH` & `SUBMIT`: incomplete discarded, complete rolled back)
8. Path & symlink confinement negative controls (`.git`, `.lake`, `.lane`, `.ixde`, `..`, NUL/ctrl, outside symlink & symlinked parent)
9. Live concurrent `0o600` `AF_UNIX` Unix socket server + `dup2(2,1)` protocol FD isolation
-/

set_option autoImplicit false

/-! ## Part A: Compile-Time Axiom & Zero-JSON Fences -/

#guard_module_axioms_under IxDE.Elab IxDE.Server

/-- info: 'IxDE.Elab.PreIxonBridge.elabClaimV2_encode_decode_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxDE.Elab.PreIxonBridge.elabClaimV2_encode_decode_roundtrip

/-- info: 'IxDE.Elab.WarmEnv.layeredElabEnv_removed_hides_base' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxDE.Elab.WarmEnv.layeredElabEnv_removed_hides_base

/-- info: 'IxDE.Server.Safety.validateRepoRelPath_rejects_git' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxDE.Server.Safety.validateRepoRelPath_rejects_git

/-- info: 'IxDE.Server.Journal.incomplete_journal_implies_unmutated' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxDE.Server.Journal.incomplete_journal_implies_unmutated

/-- info: 'IxDE.Server.Proto.rpcErrorCode_roundtrip' does not depend on any axioms -/
#guard_msgs in #print axioms IxDE.Server.Proto.rpcErrorCode_roundtrip

/-- info: 'IxDE.Server.Goals.retiredToken_rejects_nonStatus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxDE.Server.Goals.retiredToken_rejects_nonStatus

/-- info: 'IxDE.Server.Goals.inbox_ack_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxDE.Server.Goals.inbox_ack_monotone

/-- info: 'IxDE.Server.Fronts.canWriteWorkspace_rejects_sibling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxDE.Server.Fronts.canWriteWorkspace_rejects_sibling

/-- info: 'IxDE.Server.DevBuild.parseIxccDevStats_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxDE.Server.DevBuild.parseIxccDevStats_sample

/--
info: 'IxDE.Server.Approval.submitInteraction_pending_no_agent_delivery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxDE.Server.Approval.submitInteraction_pending_no_agent_delivery

/-- info: 'IxDE.Server.SpecAudit.allAxiomsStandard_rejects_sorryAx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxDE.Server.SpecAudit.allAxiomsStandard_rejects_sorryAx

/--
info: 'IxDE.Server.ResourceMail.splitCoreSet_disjoint_and_union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxDE.Server.ResourceMail.splitCoreSet_disjoint_and_union

/--
info: 'IxDE.Server.ResourceMail.sendOfferLease_blocks_double_lend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxDE.Server.ResourceMail.sendOfferLease_blocks_double_lend

/--
info: 'IxDE.Server.ResourceMail.claimMailLease_rejects_wrong_recipient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxDE.Server.ResourceMail.claimMailLease_rejects_wrong_recipient

/--
info: 'IxDE.Server.ResourceMail.advanceTick_reclaims_expired_unread_mail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxDE.Server.ResourceMail.advanceTick_reclaims_expired_unread_mail

/--
info: 'IxDE.Server.ResourceMail.reclaimAgentOnCrash_clears_borrower_leases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxDE.Server.ResourceMail.reclaimAgentOnCrash_clears_borrower_leases

/--
info: 'IxDE.Server.ResourceMail.benchQuiet_preserves_housekeeping_cores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxDE.Server.ResourceMail.benchQuiet_preserves_housekeeping_cores

/-- info: 'IxDE.Console.Web.classifyRoute_resources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxDE.Console.Web.classifyRoute_resources

/-- info: 'IxDE.Console.Web.classifyRoute_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxDE.Console.Web.classifyRoute_convergence

/--
info: 'IxDE.Server.SelfHost.promoteVerifiedIxosd_requires_zero_leaks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxDE.Server.SelfHost.promoteVerifiedIxosd_requires_zero_leaks

/-- info: 'IxDE.Server.MilestoneSync.validateMilestoneClean_rejects_sorry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxDE.Server.MilestoneSync.validateMilestoneClean_rejects_sorry

/--
info: 'IxDE.Server.MilestoneSync.buildMilestoneWhirEnvelope_binds_claim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxDE.Server.MilestoneSync.buildMilestoneWhirEnvelope_binds_claim

-- Compile-time Zero-JSON Import Fence across ALL `IxDE.Elab*` and `IxDE.Server*` modules!
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames.filter fun m =>
    `IxDE.Elab == m || (`IxDE.Elab).isPrefixOf m ||
    `IxDE.Server == m || (`IxDE.Server).isPrefixOf m
  if mods.size < 10 then
    throwError m!"ServerTest zero-JSON fence: expected >= 10 IxDE.Elab/Server modules, got {mods.size}"
  for modName in mods do
    let some idx := env.getModuleIdx? modName
      | throwError m!"ServerTest: missing module index for {modName}"
    let some mdata := env.header.moduleData[idx]?
      | throwError m!"ServerTest: missing module data for {modName}"
    for imp in mdata.imports do
      if `Lean.Data.Json == imp.module || (`Lean.Data.Json).isPrefixOf imp.module then
        throwError m!"ServerTest zero-JSON fence: forbidden JSON import `{imp.module}` in `{modName}`"

/-! ## Part B: End-to-End Runtime Verification Suite -/

namespace IxDETests.ServerTest

open _root_.Ix
open _root_.Ix.Frontend
open _root_.Ix.Frontend.Parser
open _root_.Ix.Frontend.Elab
open _root_.Ix.Frontend.Elab.ImportBridge
open _root_.Ix.Frontend.ImportManifest
open _root_.Ix.Frontend.ImportManifestV2
open _root_.Ix.Frontend.Visibility
open _root_.Ix.Frontend.VerifyElabV2
open IxDE.PreIxon
open IxDE.IxonData
open IxDE.Elab.PreIxonBridge
open IxDE.Elab.WarmEnv
open IxDE.Elab.ProofOps
open IxDE.Server.Unix
open IxDE.Server.Safety
open IxDE.Server.Journal
open IxDE.Server.Proto
open IxDE.Server.Goals
open IxDE.Server.Fronts
open IxDE.Server.Approval
open IxDE.Server.SpecAudit
open IxDE.Server.DevBuild
open IxDE.Server.ResourceMail
open IxDE.Server.SelfHost
open IxDE.Server.MilestoneSync
open IxDE.Server.Dispatcher
open IxDE.Console.Html
open IxDE.Console.Web
open IxDE.Console.Repl

private def check (label : String) (ok : Bool) : IO Unit := do
  if !ok then
    throw (IO.userError s!"FAIL: {label}")
  IO.println s!"  [PASS] {label}"

private def expectOk {α : Type} (label : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"FAIL ({label}): {e}")

private def mkTempDir (tag : String) : IO System.FilePath := do
  let now ← IxDE.Server.Unix.timeSec
  let rand ← IO.getRandomBytes 4
  let suffix := hexOfBytes rand
  let dir := System.FilePath.mk s!"/tmp/ixde-g2-{tag}-{now}-{suffix}"
  IO.FS.createDirAll dir
  pure dir

private def rmDirQuiet (p : System.FilePath) : IO Unit := do
  try
    if ← p.pathExists then IO.FS.removeDirAll p
  catch _ => pure ()

/-! ### Test 1: Binary `IxON v6` RPC (`EA 13`) + Ergonomic `.ixon` Rendering + `Help` + `0/1/2` Exit Codes -/

private def testProtoAndIxonRendering : IO Unit := do
  IO.println "1. Binary IxON v6 RPC (EA 13), ergonomic .ixon rendering, Help, 0/1/2 exit codes..."
  let req : RpcRequest := {
    requestId := 42
    authToken? := some "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
    op := .verify "lane-1" "Foo/Bar.lean" "myThm" true true true true (some "Nat → Nat")
  }
  let reqWire := req.encode
  check "RpcRequest wire header is EA 13 00 06 01"
    (reqWire.size ≥ 5 && reqWire[0]! == 0xEA && reqWire[1]! == 0x13 &&
     reqWire[2]! == 0x00 && reqWire[3]! == 0x06 && reqWire[4]! == 0x01)
  let reqDec ← expectOk "RpcRequest roundtrip" (RpcRequest.decode reqWire)
  check "RpcRequest roundtrip exact equality" (reqDec == req)
  check "RpcRequest rejects trailing byte" ((RpcRequest.decode (reqWire.push 0x00)).isOk == false)

  let framed ← expectOk "frameWithLength" (frameWithLength reqWire)
  let unframed ← expectOk "length-prefixed framing roundtrip" (unframeWithLength framed)
  check "unframed bytes match reqWire" (unframed == reqWire)
  -- P2-3: Reject mismatched apiVersion on both RpcRequest and RpcResponse
  check "P2-3: RpcRequest.decode rejects mismatched apiVersion != 1"
    (!(RpcRequest.decode (ByteArray.mk #[0xEA, 0x13, 0x00, 0x06, 0x01, 0x02, 0x01, 0x00, 0x00])).isOk)
  check "P2-3: RpcResponse.decode rejects mismatched apiVersion != 1"
    (!(RpcResponse.decode (ByteArray.mk #[0xEA, 0x13, 0x00, 0x06, 0x02, 0x02, 0x01, 0x01, 0x00])).isOk)

  let dig := Address.b2m16Pure "ixde-g2-rpc-test-digest".toUTF8
  let respOk := RpcResponse.success 42 {
    summary := "verified myThm"
    fields := [{ key := "declaration", val := "myThm" }]
    items := ["propext", "Quot.sound"]
    digest? := some dig
  } (persisted := true)
  let respWire := respOk.encode
  let respDec ← expectOk "RpcResponse roundtrip" (RpcResponse.decode respWire)
  check "RpcResponse roundtrip exact equality" (respDec == respOk)
  check "RpcResponse exit code 0 on ok" (respOk.cliExitCode == 0)

  let respPolicy := RpcResponse.failure 42 .policyFailed "sorryAx detected"
  check "RpcResponse exit code 1 on policyFailed" (respPolicy.cliExitCode == 1)
  let respClosed := RpcResponse.failure 42 .laneClosed "LANE_CLOSED"
  check "RpcResponse exit code 1 on laneClosed" (respClosed.cliExitCode == 1)
  let respUsage := RpcResponse.failure 42 .usageError "bad args"
  check "RpcResponse exit code 2 on usageError" (respUsage.cliExitCode == 2)

  -- Ergonomic `.ixon` rendering via `IxDE.IxonData` AND roundtrip re-parsing via `compileSource`!
  let ixonText := respOk.renderIxon true
  check "ergonomic .ixon starts with `schema IxDE.Rpc.Response`" (ixonText.startsWith "schema IxDE.Rpc.Response")
  check "ergonomic .ixon contains zero JSON braces-quotes pattern" (!ixonText.contains "\"apiVersion\":")
  let recompiled := IxDE.IxonData.compileSource rpcSchemaEnv ixonText (some (.named "IxDE.Rpc.Response"))
  let directCompiled := respOk.compileIxonData
  let parityOk := match recompiled, directCompiled with
    | .ok (_, _, c1), .ok c2 => c1.address == c2.address && c1.address.hash.size == 64
    | _, _ => false
  check "ergonomic .ixon CLI output re-parses to bit-identical 64 B B2M16 IxON v6" parityOk

  -- Single-source `Help` registry auto-adapting worker vs main-agent forms
  let mainHelp := Help.renderGlobal false
  let workerHelp := Help.renderGlobal true
  check "main help includes `<lane>` and admin `delegate`"
    (mainHelp.contains "ixde prove <lane>" && mainHelp.contains "ixde delegate <lane>")
  check "worker help omits `<lane>` and hides admin-only `delegate`"
    (workerHelp.contains "ixde prove <file>" && !workerHelp.contains "ixde delegate")

/-! ### Test 2: Warm `LoadedImportEnv` Cache Hit vs Miss, Frozen-Base/Overlay Fork, `E9 1C` Snapshot, & `CancelToken` -/

private def mkTestLibBundle : IO (ImportBundleV2 × Address × Address) := do
  let (_, rtBytes, rtDig) ← expectOk "mkDefaultCoreRoleTableV6" (mkDefaultCoreRoleTableV6 "ixde/g2/test/role")
  let propTy := _root_.Ix.Frontend.Expr.mkProp
  let closedPropVal := _root_.Ix.Frontend.Expr.mkForallE (Name.simple "p") propTy
    (_root_.Ix.Frontend.Expr.mkForallE (Name.simple "h") (_root_.Ix.Frontend.Expr.mkBVar 0)
      (_root_.Ix.Frontend.Expr.mkBVar 1) .default) .default
  let exposedDef : Ix.ConstantInfo := .defnInfo {
    cnst := { name := Name.mkStr2 "DepLib" "baseVal", levelParams := #[], type := propTy }
    value := closedPropVal, hints := .abbrev, safety := .safe, all := #[Name.mkStr2 "DepLib" "baseVal"]
  }
  let entries : Array (Ix.ConstantInfo × VisibilityEntry) := #[
    (exposedDef, { constName := "DepLib.baseVal", ownerModule := "DepLib",
                   visibility := .exported, exportForm := .asIs })
  ]
  let pspec : AuthParserSpecV1 := { entries := [] }
  let modGraph : List (String × List ImportEdge) := [
    ("Client", [{ target := "DepLib", isExported := true, importAll := false }]),
    ("DepLib", [])
  ]
  let (bundle, impAddr) ← expectOk "buildAuthenticatedImportBundleV2"
    (buildAuthenticatedImportBundleV2 entries pspec rtBytes modGraph [])
  pure (bundle, impAddr, rtDig)

private def testWarmEnvCacheAndOverlay : IO Unit := do
  IO.println "2. Warm LoadedImportEnv cache (hit vs miss), frozen-base/overlay fork, E9 1C, CancelToken..."
  let (bundle, impAddr, _) ← mkTestLibBundle
  let cache ← WarmEnvCache.new 8
  let edges : List ImportEdge := [{ target := "DepLib", isExported := true, importAll := false }]

  -- 2a. First load: cache MISS
  let (base1, hit1) ← expectOk "first getOrLoadBundle"
    (← cache.getOrLoadBundle bundle impAddr "Client" true edges {} false none)
  check "first WarmEnvCache load is MISS (hit=false)" (!hit1)
  let st1 ← cache.stats
  check "WarmEnvCache stats after miss: misses=1, hits=0, entries=1"
    (st1.misses == 1 && st1.hits == 0 && st1.entries == 1)

  -- 2b. Second load with same importsAddr: cache HIT!
  let (base2, hit2) ← expectOk "second getOrLoadBundle"
    (← cache.getOrLoadBundle bundle impAddr "Client" true edges {} false none)
  check "second WarmEnvCache load is HIT (hit=true)" hit2
  check "warm base snapshotAddr identical on hit" (base1.snapshotAddr == base2.snapshotAddr)
  let st2 ← cache.stats
  check "WarmEnvCache stats after hit: misses=1, hits=1, entries=1"
    (st2.misses == 1 && st2.hits == 1 && st2.entries == 1)

  -- 2c. Frozen-base + mutable-overlay fork isolation across two lanes sharing the same frozen base!
  let laneA0 := LayeredElabEnv.ofBase base1
  let laneB0 := laneA0.forkOverlay
  let natTy := _root_.Ix.Frontend.Expr.mkConst (Name.simple "Nat") #[]
  let zeroExpr := _root_.Ix.Frontend.Expr.mkConst (Name.mkStr2 "Nat" "zero") #[]
  let cA : Ix.ConstantInfo := .defnInfo {
    cnst := { name := Name.simple "laneAOnly", levelParams := #[], type := natTy }
    value := zeroExpr, hints := .abbrev, safety := .safe, all := #[Name.simple "laneAOnly"]
  }
  let laneA1 := laneA0.addConst cA
  check "laneA sees both imported DepLib.baseVal and local laneAOnly"
    (laneA1.contains (Name.mkStr2 "DepLib" "baseVal") && laneA1.contains (Name.simple "laneAOnly"))
  check "laneB sees imported DepLib.baseVal and does NOT see laneAOnly"
    (laneB0.contains (Name.mkStr2 "DepLib" "baseVal") && !laneB0.contains (Name.simple "laneAOnly"))

  -- 2d. `E9 1C` (`importEnvSnapshot`) binary wire codec roundtrip + 1-bit tamper rejection!
  let snap := base1.toSnapshot
  let snapBytes := snap.encode
  check "E9 1C header bytes [E9, 1C, 00, 06, 01]"
    (snapBytes.size ≥ 5 && snapBytes[0]! == 0xE9 && snapBytes[1]! == 0x1C &&
     snapBytes[2]! == 0x00 && snapBytes[3]! == 0x06 && snapBytes[4]! == 0x01)
  let snapDec ← expectOk "ImportEnvSnapshot E9 1C roundtrip" (ImportEnvSnapshot.decode snapBytes)
  check "ImportEnvSnapshot decoded equals original" (snapDec == snap)
  let mut badSnap := snapBytes
  badSnap := badSnap.set! (badSnap.size - 1) (badSnap[badSnap.size - 1]! ^^^ 0x01)
  check "ImportEnvSnapshot rejects 1-bit tamper" ((ImportEnvSnapshot.decode badSnap).isOk == false)

  -- 2e. Cooperative cancellation token aborts cleanly!
  let ctok ← CancelToken.new
  ctok.cancel
  let cancelRes ← cache.getOrLoadBundle bundle impAddr "Client" true edges {} false (some ctok)
  check "pre-cancelled CancelToken aborts warm cache load cleanly"
    (match cancelRes with | .error msg => msg.startsWith "CANCELLED" | .ok _ => false)

/-! ### Test 3: `.lean` AND `.ixp` (`PreIxon`) → `VerifyElabV2` → `ElabClaimV2` (Tier-1) → `verifyPairedElabV2` -/

private def testDualFrontendVerifyElabV2 : IO Unit := do
  IO.println "3. Dual frontend (.lean & E9 1D PreIxon) -> ElabClaimV2 (Tier-1) -> verifyPairedElabV2..."
  let (bundle, impAddr, rtDig) ← mkTestLibBundle
  let cache ← WarmEnvCache.new 4
  let edges : List ImportEdge := [{ target := "DepLib", isExported := true, importAll := false }]
  let (warmBase, _) ← expectOk "load warm base for VerifyElabV2"
    (← cache.getOrLoadBundle bundle impAddr "Client" false edges {} false none)

  -- 3a. `.lean` input with `import DepLib`, a `def`, and a `Prop` theorem -> Tier-1 `ElabClaimV2` -> `verifyPairedElabV2`!
  let leanSrc :=
    "import DepLib\n" ++
    "def useDep : Prop := DepLib.baseVal\n" ++
    "theorem self_eq_dep (n : Nat) : n = n := Eq.refl n\n"
  let leanArt ← expectOk "elaborateAndCertifyV2 (.lean, Tier-1)"
    (elaborateAndCertifyV2 (.leanSource leanSrc "Client") (some warmBase.loaded) (some bundle) none true true)
  check ".lean ElabClaimV2 starts with E8 0B 00 07 03"
    (leanArt.claimBytes.size ≥ 5 && leanArt.claimBytes[0]! == 0xE8 && leanArt.claimBytes[1]! == 0x0B &&
     leanArt.claimBytes[2]! == 0x00 && leanArt.claimBytes[3]! == 0x07 && leanArt.claimBytes[4]! == 0x03)
  check ".lean Tier-1 certified `self_eq_dep` with proofWitness?"
    (leanArt.claim.proofWitness?.isSome && leanArt.certifiedTheorems.contains (Name.simple "self_eq_dep"))
  let specDig := Address.b2m16Pure "ixde/g2/spec/v7".toUTF8
  let pairedLean ← expectOk "verifyPairedElabV2 (.lean ixonEnv <-> checkEnv)"
    (pairAndVerifyElabV2 leanArt specDig rtDig (some bundle) none)
  check "verifyPairedElabV2 linkedAddr matches .lean outputAddr"
    (pairedLean.linkedAddr == leanArt.outputAddr)

  -- 3b. Binary `E9 1D` `PreIxon` (`.ixp`) input with de Bruijn binders, `Core.binOp`, & `Prop` theorem!
  let natRef : PreExpr := .ref (.name "Nat") []
  let eqRef : PreExpr := .ref (.name "Eq") []
  let eqReflRef : PreExpr := .ref (.name "Eq.refl") []
  let preDef : PreDecl :=
    .defn .defn "preAddOne" []
      [.mk "x" .default (some natRef)]
      (some natRef)
      (.form (.name "Core.binOp") [.tag "+", .expr (.var 0), .expr (.lit (.nat 1))]) []
  let preThm : PreDecl :=
    .defn .theorem "preSelfEq" []
      [.mk "a" .default (some natRef)]
      (some (.app false eqRef [.mk .explicit (.var 0), .mk .explicit (.var 0)]))
      (.app false eqReflRef [.mk .explicit (.var 0)]) []
  let preMod : PreModule := { imports := [.name "DepLib"], decls := [preDef, preThm] }
  -- Also test direct `PreModule -> Stx -> LoadedImportEnv` elaboration without surface re-parse!
  let directPreEnv ← expectOk "elabPreModuleWithLoaded (direct PreModule -> LoadedImportEnv)"
    (elabPreModuleWithLoaded preMod warmBase.loaded true [])
  check "direct elabPreModuleWithLoaded produced preAddOne & preSelfEq"
    (directPreEnv.contains (Name.simple "preAddOne") && directPreEnv.contains (Name.simple "preSelfEq"))
  let preWire := encodePreModule preMod
  let preArt ← expectOk "elaborateAndCertifyV2 (.ixp PreIxon binary, Tier-1)"
    (elaborateAndCertifyV2 (.preIxonBytes preWire "Client" []) (some warmBase.loaded) (some bundle) none true true)
  check "PreIxon artifact records 64 B preIxonAddr?"
    (preArt.preIxonAddr? == some (hashPreModule preMod))
  check "PreIxon Tier-1 certified `preSelfEq`"
    (preArt.claim.proofWitness?.isSome && preArt.certifiedTheorems.contains (Name.simple "preSelfEq"))
  let pairedPre ← expectOk "verifyPairedElabV2 (.ixp PreIxon ixonEnv <-> checkEnv)"
    (pairAndVerifyElabV2 preArt specDig rtDig (some bundle) none)
  check "verifyPairedElabV2 linkedAddr matches PreIxon outputAddr"
    (pairedPre.linkedAddr == preArt.outputAddr)
  -- Single-const `verifyPairedElabV2` (`singleConst <-> ClaimV1.check`)!
  let singleArt ← expectOk "elaborateAndCertifyV2 (singleConst preSelfEq)"
    (elaborateAndCertifyV2 (.preIxonBytes preWire "Client" []) (some warmBase.loaded) (some bundle)
      none true true none (some (Name.simple "preSelfEq")))
  let pairedSingle ← expectOk "verifyPairedElabV2 (singleConst <-> ClaimV1.check)"
    (pairAndVerifyElabV2 singleArt specDig rtDig (some bundle) (some (Name.simple "preSelfEq")))
  check "singleConst verifyPairedElabV2 linkedAddr matches preSelfEq addr"
    (pairedSingle.linkedAddr == singleArt.outputAddr)

  -- 3c. Negative control: tampered `ElabClaimV2` rejected by `verifyStandaloneElabV2`!
  let mut badClaim := preArt.claimBytes
  badClaim := badClaim.set! 10 (badClaim[10]! ^^^ 0x01)
  check "tampered ElabClaimV2 rejected fail-closed"
    ((verifyStandaloneElabV2 badClaim preArt.sourceBytes (some bundle) preArt.proofWitnessBundle?).isOk == false)

  -- 3d. P2-7 negative controls: unresolved `.hash` import, invalid surrogate char, named hole!
  let unresolvedMod : PreModule := {
    imports := [.hash (Address.b2m16Pure "unmapped-import-hash".toUTF8)]
    decls := []
  }
  check "P2-7: preModuleToStx fails closed on unresolved .hash import"
    (!(preModuleToStx unresolvedMod []).isOk)
  check "P2-7: lowerPreExprToStx rejects UTF-16 surrogate char literal (0xD800)"
    (!(lowerPreExprToStx [] 16 [] (.lit (.char 0xD800))).isOk)
  check "P2-7: lowerPreExprToStx rejects unsupported named hole .hole (some \"m\")"
    (!(lowerPreExprToStx [] 16 [] (.hole (some "m"))).isOk)

/-! ### Test 4: Structured `declarations`/`show`/`context`/`goals`, Warm Multi-Decl `prove-session`, 8-Try CAS, & `extract-*` -/

private def testProofOpsAndWarmSession : IO Unit := do
  IO.println "4. Structured goals/context/declarations/show, warm multi-decl prove-session (E9 0E), 8-try CAS, extract-*..."
  let src :=
    "def helperVal : Nat := 7\n\n" ++
    "theorem goalOne (n : Nat) : n = n := by\n" ++
    "  sorry\n\n" ++
    "theorem goalTwo (a b : Nat) : a = a := by\n" ++
    "  sorry\n"

  -- 4a. Structured declarations, show (exact + unique-suffix + ambiguous), context, goals
  let decls ← expectOk "listDeclarations" (listDeclarations src none)
  check "listDeclarations finds all 3 declarations" (decls.size == 3)
  let (dShow, slice) ← expectOk "showDeclaration exact" (showDeclaration src "goalOne" none)
  check "showDeclaration returns goalOne slice" (dShow.name == "goalOne" && slice.contains "theorem goalOne")

  let ambigSrc := "namespace A\ndef dup : Nat := 1\nend A\nnamespace B\ndef dup : Nat := 2\nend B\n"
  check "showDeclaration rejects ambiguous suffix with DECLARATION_AMBIGUOUS"
    (match showDeclaration ambigSrc "dup" none with
     | .error msg => msg.startsWith "DECLARATION_AMBIGUOUS"
     | .ok _ => false)

  let ctx ← expectOk "inspectContext on helperVal" (inspectContext src "helperVal" none)
  check "inspectContext returns type `Nat` and 64 B B2M16 constAddr?"
    (ctx.fullType == "Nat" && ctx.constAddr?.isSome)

  let gs ← expectOk "inspectGoals on goalOne (direct MetaV2State extraction)"
    (inspectGoals src "goalOne" none)
  check "inspectGoals extracts 1 structured goal with hyp `n : Nat` and target `n = n`"
    (gs.size == 1 && gs[0]!.hyps.any (fun h => h.name == "n" && h.type == "Nat") &&
     gs[0]!.target.contains "n = n")

  -- 4b. Warm multi-declaration `prove-session` using binary `E9 0E` `IxON v6` framed messages!
  let sess ← WarmProveSession.new
  let req1 : ProveSessionReq := {
    sessionSeq := 1, filePath := "Demo.lean", declaration := "goalOne",
    proofBody := "by\n  exact 42", checkOnly := true
  }
  let req1Dec ← expectOk "ProveSessionReq E9 0E binary roundtrip" (ProveSessionReq.decode req1.encode)
  check "ProveSessionReq roundtrip exact" (req1Dec == req1)

  -- Attempt 1 on goalOne (wrong proof -> cache MISS, populates warm prefix!)
  let res1 ← sess.tryCandidate "Demo.lean" src "goalOne" "by\n  exact 42" none true false
  check "prove-session attempt 1 (bad proof) rejected and populates warm prefix (hit=false)"
    (!res1.ok && !res1.prefixCacheHit)
  -- Attempt 2 on goalOne (valid proof -> cache HIT reusing warm prefix!)
  let res2 ← sess.tryCandidate "Demo.lean" src "goalOne" "by\n  rfl" none true false
  check "prove-session attempt 2 (valid `by rfl`) SUCCEEDS with warm prefix HIT (hit=true)"
    (res2.ok && res2.prefixCacheHit)
  let resp2 : ProveSessionResp := { sessionSeq := 2, result := res2 }
  let resp2Dec ← expectOk "ProveSessionResp E9 0E binary roundtrip" (ProveSessionResp.decode resp2.encode)
  check "ProveSessionResp binary roundtrip exact" (resp2Dec == resp2)
  -- Switch to second declaration `goalTwo` in same warm session!
  let res3 ← sess.tryCandidate "Demo.lean" src "goalTwo" "by\n  rfl" none true false
  let res4 ← sess.tryCandidate "Demo.lean" src "goalTwo" "Eq.refl a" none true false
  check "prove-session multi-decl switch to goalTwo caches prefix and hits on retry"
    (res3.ok && !res3.prefixCacheHit && res4.ok && res4.prefixCacheHit)

  -- 4c. 8-try optimistic CAS rebase: concurrent edit to unrelated `helperVal` rebases cleanly!
  let casAttemptRef ← IO.mkRef (0 : Nat)
  let fileStateRef ← IO.mkRef src
  let casWriter : String → String → IO CasWriteOutcome := fun _exp proposed => do
    let k ← casAttemptRef.modifyGet fun n => (n, n + 1)
    if k < 2 then
      -- Simulate 2 concurrent edits modifying unrelated `helperVal`!
      let updated := src.replace "def helperVal : Nat := 7" s!"def helperVal : Nat := {8 + k}"
      fileStateRef.set updated
      pure (.stale updated)
    else
      fileStateRef.set proposed
      pure .written
  let casRes ← sess.proveWithCasRebase "Demo.lean" src "goalOne" "by\n  rfl" false casWriter none true false
  let finalFile ← fileStateRef.get
  check "8-try CAS rebase succeeds after 2 concurrent unrelated edits & preserves both changes"
    (casRes.ok && casRes.persisted && casRes.casRetriesUsed == 2 &&
     finalFile.contains "def helperVal : Nat := 9" && finalFile.contains "by\n  rfl")

  -- 4d. Extraction ops (`extract-sorry`, `extract-goal`, `extract-have`) + elaboration validation!
  let extSorry ← expectOk "extractSorry" (extractSorry src "goalOne" "goalOne_sub" none)
  let repExtSorry := verifyDecl extSorry.updatedSource "goalOne" { noSorry := false } none none none #[]
  check "extractSorry emits valid elaborated helper `theorem goalOne_sub` (transitive sorry via goalOne_sub)"
    (extSorry.helperSource.contains "theorem goalOne_sub" &&
     repExtSorry.ok && repExtSorry.sorryStatus == .transitive &&
     repExtSorry.sorryDependencies.any (·.declName == "goalOne_sub"))
  let extGoal ← expectOk "extractGoal" (extractGoal src "goalTwo" "goalTwo_helper" none)
  let repExtGoal := verifyDecl extGoal.updatedSource "goalTwo" { noSorry := false } none none none #[]
  check "extractGoal emits valid elaborated helper `theorem goalTwo_helper`"
    (extGoal.helperSource.contains "theorem goalTwo_helper" &&
     repExtGoal.ok && repExtGoal.sorryStatus == .transitive)
  let haveSrc :=
    "theorem withHave (n : Nat) : n = n := by\n" ++
    "  have h : n = n := Eq.refl n\n" ++
    "  exact h\n"
  let extHave ← expectOk "extractHave" (extractHave haveSrc "withHave" "h" "withHave_h" none)
  let repExtHave := verifyDecl extHave.updatedSource "withHave" { noSorry := true, noNewAxioms := true } none none none #[]
  check "extractHave lifts `have h` into `theorem withHave_h` and elaborates cleanly with 0 sorry"
    (extHave.helperSource.contains "theorem withHave_h" && repExtHave.ok && repExtHave.sorryStatus == .none)

  -- 4e. P2-6 adversarial tests:
  -- (i) `extractSorry` uses AST byte span (NEVER clobbers `-- sorry` comments or string literals!)
  let commentSorrySrc :=
    "theorem commentSorry (n : Nat) : n = n := by\n" ++
    "  -- TODO: remove sorry later\n" ++
    "  sorry\n"
  let extComment ← expectOk "extractSorry with comment mentioning sorry"
    (extractSorry commentSorrySrc "commentSorry" "commentSorry_sub" none)
  check "P2-6: extractSorry rewrites ONLY the AST `sorry` node, preserving `-- TODO: remove sorry later`"
    (extComment.updatedSource.contains "-- TODO: remove sorry later" &&
     extComment.updatedSource.contains "exact commentSorry_sub n")
  -- (ii) Fuel exhaustion fails closed in `usesUnsafeOrPartial`, `collectAxiomsChecked`, `nearestSorryConstantsChecked`
  check "P2-6: usesUnsafeOrPartial fails closed (true) on fuel=0"
    (usesUnsafeOrPartial IxElabEnv.empty (Name.simple "foo") 0 == true)
  check "P2-6: collectAxiomsChecked & nearestSorryConstantsChecked fail closed on fuel=0"
    (!(collectAxiomsChecked IxElabEnv.empty (Name.simple "foo") 0).isOk &&
     !(nearestSorryConstantsChecked IxElabEnv.empty none (Name.simple "foo") 0).isOk)
  -- (iii) `--expected-type` rejects code-injection harness breakout AND rejects `sorry` (`allowSorry := false`)!
  let cleanBase := "theorem okId (n : Nat) : n = n := Eq.refl n\n"
  let repInj := verifyDecl cleanBase "okId"
    { expectedType? := some "Nat) := 0\ntheorem evil : False := by sorry --" } none none none #[]
  let repSorryTy := verifyDecl cleanBase "okId"
    { expectedType? := some "sorry" } none none none #[]
  check "P2-6: --expected-type rejects raw string injection and `sorry` term"
    (!repInj.ok && repInj.policyFailures.contains "expected_type" &&
     !repSorryTy.ok && repSorryTy.policyFailures.contains "expected_type")

/-! ### Test 5: `B2M16` DAG `nearestSorryConstants` & `verify` with Isolated Baseline Axioms -/

private def testNearestSorriesAndIsolatedBaseline : IO Unit := do
  IO.println "5. B2M16 DAG nearestSorryConstants & verify (isolated baseline axioms audit fix)..."
  let chainSrc :=
    "theorem leaf (n : Nat) : n = n := by\n  sorry\n\n" ++
    "theorem mid (n : Nat) : n = n := by\n  have _ := leaf n\n  sorry\n\n" ++
    "theorem cleanMid (n : Nat) : n = n := leaf n\n\n" ++
    "theorem top (n : Nat) : n = n := mid n\n\n" ++
    "theorem topViaClean (n : Nat) : n = n := cleanMid n\n"
  let repTop := verifyDecl chainSrc "top" { noSorry := true } none none none #[]
  check "verify --no-sorry detects transitive sorry on `top` and FAILS"
    (!repTop.ok && repTop.sorryStatus == .transitive && repTop.policyFailures.contains "no_sorry")
  check "nearestSorryConstants stops at nearest `mid` (NOT looking behind `mid` to `leaf`) with 64 B B2M16 address"
    (repTop.sorryDependencies.size == 1 && repTop.sorryDependencies[0]!.declName == "mid" &&
     match repTop.sorryDependencies[0]!.constAddr? with | some a => a.hash.size == 64 | none => false)
  let repTopClean := verifyDecl chainSrc "topViaClean" { noSorry := true } none none none #[]
  check "nearestSorryConstants traverses through clean `cleanMid` to find `leaf`"
    (!repTopClean.ok && repTopClean.sorryDependencies.size == 1 &&
     repTopClean.sorryDependencies[0]!.declName == "leaf")

  -- Baseline axiom isolation (`ap/multi-swarm` audit fix!):
  -- Canonical repository has `theorem cleanThm (n : Nat) : n = n := Eq.refl n` (0 custom axioms).
  -- A lane injects `axiom laneSmuggledAx : ∀ n : Nat, n = n` into an imported module (`laneLoaded`)
  -- and uses it in `cleanThm`. Even though `laneLoaded` contains `laneSmuggledAx`, baseline evaluation
  -- MUST isolate canonical baseline WITHOUT `laneLoaded`, catching `laneSmuggledAx` as a NEW axiom!
  let canonicalSrc := "theorem cleanThm (n : Nat) : n = n := Eq.refl n\n"
  let laneSrc := "theorem cleanThm (n : Nat) : n = n := laneSmuggledAx n\n"
  let natTy := _root_.Ix.Frontend.Expr.mkConst (Name.simple "Nat") #[]
  let eqRef := _root_.Ix.Frontend.Expr.mkConst (Name.simple "Eq") #[_root_.Ix.Frontend.Level.mkSucc _root_.Ix.Frontend.Level.mkZero]
  let smuggledAxTy := _root_.Ix.Frontend.Expr.mkForallE (Name.simple "n") natTy
    (_root_.Ix.Frontend.Expr.mkAppN eqRef #[natTy, _root_.Ix.Frontend.Expr.mkBVar 0, _root_.Ix.Frontend.Expr.mkBVar 0]) .default
  let smuggledAxCi : Ix.ConstantInfo := .axiomInfo {
    cnst := { name := Name.simple "laneSmuggledAx", levelParams := #[], type := smuggledAxTy }
    isUnsafe := false
  }
  let laneLoaded := loadFromConstArray #[smuggledAxCi] { currModule := "Main" }
  let repAx := verifyDecl laneSrc "cleanThm" { noNewAxioms := true }
    (some laneLoaded) (some canonicalSrc) none #[]
  check "verify --no-new-axioms isolates baseline (catches lane-injected imported axiom!)"
    (!repAx.ok && repAx.policyFailures.contains "no_new_axioms" &&
     repAx.newAxioms.contains "laneSmuggledAx")

  -- Positive control: clean theorem passes `--no-sorry --no-new-axioms --no-unsafe --expected-type --affected`!
  let affectedConsumer := "theorem useClean (k : Nat) : k = k := cleanThm k\n"
  let repClean := verifyDecl canonicalSrc "cleanThm"
    { noSorry := true, noNewAxioms := true, noUnsafe := true,
      expectedType? := some "∀ (n : Nat), n = n", affected := true, emitElabClaimV2 := true }
    none (some canonicalSrc) none #[("Consumer", affectedConsumer)]
  check "clean theorem passes full verify (--no-sorry --no-new-axioms --no-unsafe --expected-type --affected)"
    (repClean.ok && repClean.sorryStatus == .none && repClean.newAxioms.isEmpty &&
     repClean.affectedOk && repClean.elabClaimDigest?.isSome)

/-! ### Test 6: Proof-Gated `goal`s, Lane-Subtree Delegation, Retired `LANE_CLOSED`, & Cursor/Dedup Inbox -/

private def testGoalsDelegationAndInbox : IO Unit := do
  IO.println "6. Proof-gated goals, lane-subtree delegation, retired LANE_CLOSED, cursor/dedup inbox..."
  let tmpRepo ← mkTempDir "goals"
  try
    let sorrySrc := "theorem targetThm (n : Nat) : n = n := by\n  sorry\n"
    IO.FS.writeFile (tmpRepo / "Main.lean") sorrySrc
    let srv ← expectOk "ServerHandle.init" (← ServerHandle.init tmpRepo)
    let admin ← srv.adminToken

    -- Create parent lane `main-l` and sibling lane `sib-l`
    let rNew ← srv.dispatch { requestId := 1, authToken? := some admin, op := .newLane "main-l" }
    let rSib ← srv.dispatch { requestId := 2, authToken? := some admin, op := .newLane "sib-l" }
    check "create main-l and sib-l" (rNew.ok && rSib.ok)

    -- Delegate `main-l` to worker `alice/prover`
    let rDel ← srv.dispatch { requestId := 3, authToken? := some admin, op := .delegate "main-l" "alice" "prover" }
    let some workerTok := (rDel.payload.fields.find? (·.key == "token")).map (·.val)
      | throw (IO.userError "missing delegated token")

    -- Worker forks child lane `child-l` under `main-l` (subtree authority!)
    let rFork ← srv.dispatch { requestId := 4, authToken? := some workerTok, op := .forkLane "main-l" "child-l" }
    check "delegated worker can fork child lane inside its lane subtree" rFork.ok
    -- Worker is strictly forbidden from reading/writing sibling lane `sib-l`!
    let rSibDeny ← srv.dispatch { requestId := 5, authToken? := some workerTok, op := .readFile "sib-l" "Main.lean" }
    check "delegated worker rejected on sibling lane (UNAUTHORIZED)"
      (!rSibDeny.ok && rSibDeny.error?.map (·.code) == some .unauthorized)

    -- P1-7 adversarial tests: delegated worker MUST be rejected on global unscoped ops!
    let rWStats ← srv.dispatch { requestId := 501, authToken? := some workerTok, op := .warmEnvStats }
    let rWList ← srv.dispatch { requestId := 502, authToken? := some workerTok, op := .listLanes }
    let rWGoals ← srv.dispatch { requestId := 503, authToken? := some workerTok, op := .goalList }
    let rWElab ← srv.dispatch { requestId := 504, authToken? := some workerTok, op := .elabSource "Evil" "def x : Nat := 0\n" false }
    let rWPre ← srv.dispatch { requestId := 505, authToken? := some workerTok, op := .elabPreIxon "Evil" ByteArray.empty false }
    check "P1-7: delegated worker rejected (UNAUTHORIZED) on warmEnvStats/listLanes/goalList/elabSource/elabPreIxon"
      (!rWStats.ok && rWStats.error?.map (·.code) == some .unauthorized &&
       !rWList.ok && rWList.error?.map (·.code) == some .unauthorized &&
       !rWGoals.ok && rWGoals.error?.map (·.code) == some .unauthorized &&
       !rWElab.ok && rWElab.error?.map (·.code) == some .unauthorized &&
       !rWPre.ok && rWPre.error?.map (·.code) == some .unauthorized)

    -- P0-1 adversarial tests: CSPRNG adminToken (non-deterministic across same repoRoot) +
    -- missing `authToken? = none` rejected fail-closed!
    let srv2 ← expectOk "ServerHandle.init (2nd instance same repo)" (← ServerHandle.init tmpRepo)
    let admin2 ← srv2.adminToken
    let guessedAdmin := (toString (Address.b2m16Pure s!"ixde/admin/{tmpRepo}".toUTF8)).take 64 |>.toString
    let rNoAuth ← srv.dispatch { requestId := 506, authToken? := none, op := .listLanes }
    let rGuessAuth ← srv.dispatch { requestId := 507, authToken? := some guessedAdmin, op := .listLanes }
    check "P0-1: adminToken uses OS CSPRNG (unique per init, rejects repo-derived guess & none)"
      (admin != admin2 && admin != guessedAdmin &&
       !rNoAuth.ok && rNoAuth.error?.map (·.code) == some .unauthorized &&
       !rGuessAuth.ok && rGuessAuth.error?.map (·.code) == some .unauthorized)

    -- P1-7: verify --affected fails closed when zero dependent modules exist!
    let rAffEmpty ← srv.dispatch {
      requestId := 508, authToken? := some admin
      op := .verify "child-l" "Main.lean" "targetThm" false false false true none
    }
    check "P1-7: verify --affected fails closed when no dependent affected modules exist"
      (!rAffEmpty.ok && rAffEmpty.error?.map (·.code) == some .policyFailed)

    -- P2-12: Lean 4.37 `public import` and `meta import` discovery + `GoalSpec.requireAffected`!
    IO.FS.writeFile (tmpRepo / "PubConsumer.lean") "public import Main\ntheorem pubUse (k : Nat) : k = k := targetThm k\n"
    IO.FS.writeFile (tmpRepo / "MetaConsumer.lean") "meta import Main\ntheorem metaUse (k : Nat) : k = k := targetThm k\n"
    let affFound ← srv.collectAffectedModuleSources "child-l" "Main.lean"
    check "P2-12: collectAffectedModuleSources discovers Lean 4.37 `public import` & `meta import`"
      (affFound.any (·.1 == "PubConsumer") && affFound.any (·.1 == "MetaConsumer"))
    IO.FS.removeFile (tmpRepo / "PubConsumer.lean")
    IO.FS.removeFile (tmpRepo / "MetaConsumer.lean")
    -- GoalSpec with `requireAffected := true` fails closed when zero dependents exist
    let gsReq0 := GoalStore.empty
    let (gsReq1, gReq) ← match gsReq0.createGoal Principal.owner "Req affected" none
        (some { file := "Main.lean", declaration := "targetThm", requireAffected := true }) none with
      | .ok v => pure v
      | .error (_, m) => throw (IO.userError m)
    check "P2-12: GoalStore.acceptGoal with requireAffected=true fails closed on empty affectedModuleSources"
      (match gsReq1.acceptGoal Principal.owner gReq.id "child-l"
          "theorem targetThm (n : Nat) : n = n := by\n  rfl\n" none none none #[] with
       | .error (.policyFailed, _) => true
       | _ => false)

    -- P1-4: Block finishLane, discardLane, and forkLane while lane is in `st.submittingLanes`!
    let rRaceNew ← srv.dispatch { requestId := 520, authToken? := some admin, op := .newLane "race-l" }
    let rRaceW ← srv.dispatch { requestId := 521, authToken? := some admin, op := .writeFile "race-l" "Race.lean" "def r : Nat := 1\n" none }
    check "P1-4 setup: created race-l with Race.lean" (rRaceNew.ok && rRaceW.ok)
    srv.state.atomically (modify fun st => { st with submittingLanes := st.submittingLanes.insert "race-l" })
    let rDiscDuring ← srv.dispatch { requestId := 522, authToken? := some admin, op := .discardLane "race-l" }
    let rFinDuring ← srv.dispatch { requestId := 523, authToken? := some admin, op := .finishLane "race-l" }
    let rForkDuring ← srv.dispatch { requestId := 524, authToken? := some admin, op := .forkLane "race-l" "race-child" }
    srv.state.atomically (modify fun st => { st with submittingLanes := st.submittingLanes.erase "race-l" })
    check "P1-4: discardLane, finishLane, and forkLane ALL fail closed (.staleSource) while lane is in submittingLanes"
      (!rDiscDuring.ok && rDiscDuring.error?.map (·.code) == some .staleSource &&
       !rFinDuring.ok && rFinDuring.error?.map (·.code) == some .staleSource &&
       !rForkDuring.ok && rForkDuring.error?.map (·.code) == some .staleSource)
    -- Concurrent task race: submitLane vs discardLane must NEVER commit discarded files!
    let tSub ← IO.asTask (prio := .dedicated) do
      srv.dispatch { requestId := 525, authToken? := some admin, op := .submitLane "race-l" }
    let tDisc ← IO.asTask (prio := .dedicated) do
      srv.dispatch { requestId := 526, authToken? := some admin, op := .discardLane "race-l" }
    let resSub ← match ← IO.wait tSub with | .ok r => pure r | .error e => throw e
    let resDisc ← match ← IO.wait tDisc with | .ok r => pure r | .error e => throw e
    let raceOnDisk ← (tmpRepo / "Race.lean").pathExists
    let raceSt ← srv.dispatch { requestId := 527, authToken? := some admin, op := .status "race-l" }
    let raceConsistent :=
      (resSub.ok && !resDisc.ok && raceOnDisk && raceSt.payload.summary == "submitted") ||
      (!resSub.ok && resDisc.ok && !raceOnDisk && raceSt.payload.summary == "discarded")
    check "P1-4: concurrent submitLane vs discardLane NEVER commits a discarded lane to repoRoot"
      raceConsistent

    -- P2-11: constantTimeBytesEq rejects shorter, longer, and 1-bit flipped inputs!
    let secTok := admin.toUTF8
    let shortTok := (admin.take 16).toString.toUTF8
    let longTok := (admin ++ "0000").toUTF8
    let flipTok := ((if admin.startsWith "0" then "1" else "0") ++ (admin.drop 1).toString).toUTF8
    check "P2-11: constantTimeBytesEq (secret-length bound) handles equal/short/long/1-bit-flip accurately"
      (constantTimeBytesEq secTok secTok &&
       !constantTimeBytesEq shortTok secTok &&
       !constantTimeBytesEq longTok secTok &&
       !constantTimeBytesEq flipTok secTok)

    -- Create top-level proof-gated goal `g1`, revise it, AND test hierarchical `goal split`!
    let rG1 ← srv.dispatch {
      requestId := 6, authToken? := some admin
      op := .goalCreate "Prove targetThm" none (some "Main.lean") (some "targetThm") none (some "alice/prover") true
    }
    check "goal create g1 succeeds" rG1.ok
    let rRev ← srv.dispatch {
      requestId := 7, authToken? := some workerTok
      op := .goalRevise "g1" 1 (some "Prove targetThm cleanly") none (some "child-l")
    }
    check "goal revise g1 (rev 1 -> 2) succeeds" rRev.ok
    let rSplitParent ← srv.dispatch {
      requestId := 71, authToken? := some admin
      op := .goalCreate "Parent composite goal" none (some "Main.lean") (some "targetThm") none (some "alice/prover") true
    }
    let rSplit ← srv.dispatch {
      requestId := 72, authToken? := some workerTok
      op := .goalSplit "g2" ["Subgoal A", "Subgoal B"]
    }
    check "hierarchical goal split creates 2 child subgoals under g2"
      (rSplitParent.ok && rSplit.ok && rSplit.payload.items == ["g3", "g4"])
    let rParentBlocked ← srv.dispatch { requestId := 73, authToken? := some admin, op := .goalAccept "g2" "child-l" }
    check "goal accept blocks parent g2 while child subgoals are still open"
      (!rParentBlocked.ok && rParentBlocked.error?.map (·.code) == some .goalError)

    -- NEGATIVE CONTROL: `goal accept` MUST REJECT when `targetThm` still contains `sorryAx`!
    let rAccFail ← srv.dispatch { requestId := 8, authToken? := some admin, op := .goalAccept "g1" "child-l" }
    check "proof-gated goal accept REJECTS theorem containing sorryAx"
      (!rAccFail.ok && rAccFail.error?.map (·.code) == some .policyFailed)

    -- Worker proves `targetThm` cleanly on `child-l`!
    let rProve ← srv.dispatch {
      requestId := 9, authToken? := some workerTok
      op := .prove "child-l" "Main.lean" "targetThm" "by\n  rfl" false
    }
    check "worker proves targetThm cleanly on child-l" (rProve.ok && rProve.persisted)

    -- POSITIVE CONTROL: `goal accept` now PASSES and attaches 64 B `ElabClaimV2` digest!
    let rAccOk ← srv.dispatch { requestId := 10, authToken? := some admin, op := .goalAccept "g1" "child-l" }
    check "proof-gated goal accept PASSES on clean proof with ElabClaimV2 digest"
      (rAccOk.ok && rAccOk.persisted && rAccOk.payload.digest?.isSome)

    -- Journaled submit of `child-l` publishes proved `Main.lean` atomically to canonical repo!
    let rSub ← srv.dispatch { requestId := 101, authToken? := some admin, op := .submitLane "child-l" }
    let submittedDisk ← IO.FS.readFile (tmpRepo / "Main.lean")
    check "journaled submitLane publishes proved Main.lean to repository"
      (rSub.ok && rSub.persisted && submittedDisk.contains "by\n  rfl")

    -- Finish `main-l` -> retires worker token to `status`-only (`LANE_CLOSED`)!
    let rFin ← srv.dispatch { requestId := 11, authToken? := some admin, op := .finishLane "main-l" }
    check "finishLane main-l succeeds" rFin.ok
    let rWriteClosed ← srv.dispatch {
      requestId := 12, authToken? := some workerTok
      op := .writeFile "main-l" "Main.lean" "-- stale edit" none
    }
    check "retired token rejected on write with LANE_CLOSED (exit 1)"
      (!rWriteClosed.ok && rWriteClosed.error?.map (·.code) == some .laneClosed && rWriteClosed.cliExitCode == 1)
    let rStatusClosed ← srv.dispatch { requestId := 13, authToken? := some workerTok, op := .status "main-l" }
    check "retired token STILL allowed to query `status` (sees finished)"
      (rStatusClosed.ok && rStatusClosed.payload.summary == "finished")

    -- Typed cursor & dedup inbox!
    let rSend1 ← srv.dispatch {
      requestId := 14, authToken? := some admin
      op := .inboxSend "alice/prover" "note" "goal g1 accepted" (some "g1") (some "child-l") (some "dedup-g1-done")
    }
    let rSend2 ← srv.dispatch {
      requestId := 15, authToken? := some admin
      op := .inboxSend "alice/prover" "note" "goal g1 accepted" (some "g1") (some "child-l") (some "dedup-g1-done")
    }
    check "inbox dedup makes duplicate dedupKey idempotent (second persisted=false)"
      (rSend1.ok && rSend1.persisted && rSend2.ok && !rSend2.persisted)
    let rRead1 ← srv.dispatch {
      requestId := 16, authToken? := some admin
      op := .inboxRead (some "alice/prover") none 50
    }
    check "inboxRead returns exactly 1 deduplicated message" (rRead1.ok && rRead1.payload.items.length == 1)
    let rAckBad ← srv.dispatch { requestId := 17, authToken? := some admin, op := .inboxAck (some "alice/prover") 99 }
    check "inboxAck rejects cursor past latest" (!rAckBad.ok)
    let rAckOk ← srv.dispatch { requestId := 18, authToken? := some admin, op := .inboxAck (some "alice/prover") 1 }
    let rRead2 ← srv.dispatch { requestId := 19, authToken? := some admin, op := .inboxRead (some "alice/prover") none 50 }
    check "inboxAck advances cursor so subsequent inboxRead returns 0 unread"
      (rAckOk.ok && rRead2.ok && rRead2.payload.items.isEmpty)
  finally
    rmDirQuiet tmpRepo

/-! ### Test 7: Pre-Mutation Binary Journal Crash Recovery (`MERGEBATCH` & `SUBMIT`) -/

private def testJournalCrashRecovery : IO Unit := do
  IO.println "7. Pre-mutation binary journal crash recovery (MERGEBATCH & SUBMIT)..."
  let tmpRepo ← mkTempDir "journal"
  try
    let homeDir := tmpRepo / ".ixde"
    IO.FS.createDirAll homeDir
    let fileA := tmpRepo / "A.lean"
    let fileB := tmpRepo / "B.lean"
    IO.FS.writeFile fileA "def a : Nat := 1\n"
    IO.FS.writeFile fileB "def b : Nat := 2\n"

    -- 7a. Crash BEFORE `ready.ixon` completion marker (incomplete MERGEBATCH journal):
    --     No target files were touched -> startup recovery discards cleanly without blocking!
    let (dirInc, _, _) ← expectOk "writeBackupJournal incomplete"
      (← writeBackupJournal homeDir tmpRepo .mergeBatch "mb-crash-pre" "l1" (some "l2") ["A.lean"])
    check "incomplete journal has journal.ixon and NO ready.ixon"
      ((← (journalPayloadFile dirInc).pathExists) && !(← (journalReadyFile dirInc).pathExists))

    -- 7b. Crash AFTER `ready.ixon` completion marker & partial corruption of `B.lean` (SUBMIT journal):
    --     Startup recovery authenticates B2M16 digest and restores exact pre-mutation bytes!
    let (dirComp, _, digComp) ← expectOk "writeBackupJournal complete"
      (← writeBackupJournal homeDir tmpRepo .submit "sub-crash-mid" "l3" none ["B.lean", "NewFile.lean"])
    markJournalReady dirComp .submit "sub-crash-mid" digComp
    -- Simulate partial crash during Phase 3 apply: overwrite B.lean and create NewFile.lean!
    IO.FS.writeFile fileB "CORRUPTED_PARTIAL_WRITE"
    IO.FS.writeFile (tmpRepo / "NewFile.lean") "PARTIAL_CREATED_FILE"

    let actions ← expectOk "recoverPendingJournals" (← recoverPendingJournals homeDir tmpRepo)
    check "recoverPendingJournals discarded incomplete MERGEBATCH journal"
      (actions.contains (.discardedIncomplete .mergeBatch "mb-crash-pre"))
    check "recoverPendingJournals rolled back complete SUBMIT journal (2 files)"
      (actions.contains (.rolledBackComplete .submit "sub-crash-mid" 2))
    check "A.lean untouched after incomplete journal discard"
      ((← IO.FS.readFile fileA) == "def a : Nat := 1\n")
    check "B.lean restored to exact pre-mutation bytes after complete journal rollback"
      ((← IO.FS.readFile fileB) == "def b : Nat := 2\n")
    check "NewFile.lean (wasAbsent=true) cleanly removed on rollback"
      (!(← (tmpRepo / "NewFile.lean").pathExists))
    check "both journal directories cleaned up so startup is unblocked"
      (!(← dirInc.pathExists) && !(← dirComp.pathExists))

    -- 7c. P1-6 negative control: when rollback fails (e.g., target file path replaced by escaping
    --     symlink so `ensureConfinedPath` refuses rollback!), `runJournaledTransaction` MUST
    --     preserve the backup journal directory on disk and return `FATAL_RECOVERY_REQUIRED`!
    let outsideFile := tmpRepo / "outside_target.txt"
    IO.FS.writeFile outsideFile "DO_NOT_OVERWRITE"
    let victimPath := tmpRepo / "Victim.lean"
    IO.FS.writeFile victimPath "def v : Nat := 1\n"
    let jidFail := "sub-rb-fail"
    let txFail : Except String Unit ← runJournaledTransaction homeDir tmpRepo .submit jidFail "l-rb" none ["Victim.lean"] do
      -- Mutate Victim.lean into an escaping symlink, then fail transaction so rollback refuses!
      IO.FS.removeFile victimPath
      IxDE.Server.Unix.createSymlink "/etc/passwd" victimPath.toString
      throw (IO.userError "simulated apply crash")
    let preservedDir := journalDir homeDir .submit jidFail
    check "P1-6: failed rollback surfaces FATAL_RECOVERY_REQUIRED AND preserves backup journal on disk"
      (match txFail with
       | .error msg => msg.contains "FATAL_RECOVERY_REQUIRED"
       | .ok _ => false)
    check "P1-6: backup journal directory still exists with journal.ixon & ready.ixon"
      ((← (journalPayloadFile preservedDir).pathExists) && (← (journalReadyFile preservedDir).pathExists))
  finally
    rmDirQuiet tmpRepo

/-! ### Test 8: Path & Symlink Confinement Negative Controls -/

private def testPathAndSymlinkConfinement : IO Unit := do
  IO.println "8. Path & symlink confinement negative controls..."
  let tmpBase ← mkTempDir "confinement"
  let repoDir := tmpBase / "repo"
  let outsideDir := tmpBase / "outside"
  try
    IO.FS.createDirAll repoDir
    IO.FS.createDirAll outsideDir
    IO.FS.writeFile (outsideDir / "secret.txt") "TOP_SECRET"
    IO.FS.writeFile (repoDir / "Safe.lean") "def safe : Nat := 0\n"

    -- Create direct symlink pointing outside repo AND symlinked parent dir pointing outside repo!
    IxDE.Server.Unix.createSymlink (outsideDir / "secret.txt").toString (repoDir / "escape_file.lean").toString
    IxDE.Server.Unix.createSymlink outsideDir.toString (repoDir / "escape_dir").toString

    -- Syntactic bans
    for bad in [".git/hooks/pre-commit", ".lake/build/a", ".lane/admin-token", ".ixde/server.sock",
                "../outside/secret.txt", "a/../../outside/secret.txt", "/etc/passwd",
                "Foo.lean\x00.txt", "Foo\nBar.lean", "a\\b.lean"] do
      let res ← ensureConfinedPath repoDir bad
      check s!"rejects forbidden path `{bad.replace "\x00" "\\0" |>.replace "\n" "\\n"}`" (res.isOk == false)

    -- Real-filesystem symlink escapes
    let rEsc1 ← ensureConfinedPath repoDir "escape_file.lean"
    check "rejects direct symlink escaping repoRoot" (rEsc1.isOk == false)
    let rEsc2 ← ensureConfinedPath repoDir "escape_dir/new_file.lean"
    check "rejects write under symlinked directory escaping repoRoot" (rEsc2.isOk == false)

    -- Positive control: normal relative path inside repo succeeds
    let rOk ← ensureConfinedPath repoDir "Safe.lean"
    check "accepts confined path Safe.lean" rOk.isOk
    -- P2-1: root "/" prefix check works without forming "//"
    check "P2-1: stripRootPrefix handles filesystem root \"/\" cleanly"
      (stripRootPrefix "/" "/.git/hooks" == some ".git/hooks" &&
       stripRootPrefix "/" "/etc/passwd" == some "etc/passwd")
  finally
    rmDirQuiet tmpBase

/-! ### Test 9: Concurrent `0o600` Unix Socket Dispatch & `dup2(2,1)` Framing Discipline -/

private def readProcUmask? : IO (Option String) := do
  try
    let txt ← IO.FS.readFile (System.FilePath.mk "/proc/self/status")
    for ln in txt.splitOn "\n" do
      if ln.startsWith "Umask:" then
        return some ((ln.drop 6).trimAscii.toString)
    return none
  catch _ => return none

private def testUnixSocketAndFdHygiene : IO Unit := do
  IO.println "9. Live concurrent 0o600 AF_UNIX socket dispatch, P1-1/P1-2/P2-10/P2-11 hardening & dup2(2,1)..."
  let tmpRepo ← mkTempDir "unixsock"
  try
    let srv ← expectOk "ServerHandle.init (socket)" (← ServerHandle.init tmpRepo)
    let adminTok ← srv.adminToken
    -- Socket lives in dedicated owner-only 0700 directory (either srv.homeDir or new leaf subdir `run`)
    let sockDir := tmpRepo / "run"
    let sockPath := sockDir / "srv.sock"

    -- Verify ServerHandle.init hardened `.ixde` homeDir to 0700!
    let homeMode ← IxDE.Server.Unix.statMode srv.homeDir.toString
    check s!"P1-1/P1-2: ServerHandle.init enforces 0700 on homeDir (got {homeMode})" (homeMode == 0o700)

    -- P1-5 negative controls: embedded NUL rejection, negative FD rejection, O_EXCL/O_NOFOLLOW!
    let nulPathOk ← try let _ ← IxDE.Server.Unix.isSymlink "bad\x00path"; pure true catch _ => pure false
    check "P1-5: ixde_unix rejects embedded NUL in path" (!nulPathOk)
    let badFdOk ← try let _ ← IxDE.Server.Unix.readFrame 0xFFFFFFFF 1024; pure true catch _ => pure false
    check "P1-5: ixde_unix_read_frame rejects negative FD (EBADF)" (!badFdOk)
    let exclFile := tmpRepo / "excl_test.bin"
    IxDE.Server.Unix.writeFileExcl exclFile.toString "hello".toUTF8
    let exclDupOk ← try IxDE.Server.Unix.writeFileExcl exclFile.toString "clash".toUTF8; pure true catch _ => pure false
    check "P1-5/P1-6: writeFileExcl refuses pre-existing file (O_CREAT|O_EXCL)" (!exclDupOk)
    let exclLink := tmpRepo / "excl_link"
    IxDE.Server.Unix.createSymlink exclFile.toString exclLink.toString
    let exclLinkOk ← try IxDE.Server.Unix.writeFileExcl exclLink.toString "sym".toUTF8; pure true catch _ => pure false
    check "P1-5/P1-6: writeFileExcl refuses symlink (O_NOFOLLOW)" (!exclLinkOk)

    -- P1-1 & P1-2 adversarial controls:
    -- (a) Refuse binding directly inside shared `/tmp` (not owned by euid / not 0700)!
    let tmpDirectOk ← try
        let fd ← IxDE.Server.Unix.listen s!"/tmp/ixde-direct-bad-{← IxDE.Server.Unix.timeSec}.sock"
        IxDE.Server.Unix.close fd
        pure true
      catch _ => pure false
    check "P1-1/P1-2: ixde_unix_listen refuses binding directly in shared /tmp" (!tmpDirectOk)
    -- (b) Refuse binding inside a non-0700 directory (e.g. tmpRepo created with 0755)!
    let wideDir := tmpRepo / "wide0755"
    IO.FS.createDirAll wideDir
    let wideOk ← try
        let fd ← IxDE.Server.Unix.listen (wideDir / "s.sock").toString
        IxDE.Server.Unix.close fd
        pure true
      catch _ => pure false
    check "P1-1/P1-2: ixde_unix_listen refuses non-0700 group/world-accessible parent dir" (!wideOk)
    -- (c) Refuse binding through a symlinked parent directory (O_NOFOLLOW on dirfd)!
    let privTarget := tmpRepo / "priv_target"
    IxDE.Server.Unix.ensurePrivateDir privTarget.toString
    let symParent := tmpRepo / "sym_parent"
    IxDE.Server.Unix.createSymlink privTarget.toString symParent.toString
    let symParentOk ← try
        let fd ← IxDE.Server.Unix.listen (symParent / "s.sock").toString
        IxDE.Server.Unix.close fd
        pure true
      catch _ => pure false
    check "P1-2: ixde_unix_listen refuses symlinked parent directory (O_DIRECTORY|O_NOFOLLOW)" (!symParentOk)
    -- (d) Refuse to unlink non-socket regular file even inside a valid 0700 dir!
    let regInPriv := privTarget / "regular.file"
    IxDE.Server.Unix.writeFileExcl regInPriv.toString "keep".toUTF8
    let listenClobber ← try let fd ← IxDE.Server.Unix.listen regInPriv.toString; IxDE.Server.Unix.close fd; pure true catch _ => pure false
    check "P1-2: ixde_unix_listen refuses to unlink non-socket regular file inside 0700 dir"
      (!listenClobber && (← regInPriv.pathExists))
    -- (e) P1-1: Process umask MUST NEVER be mutated by `ixde_unix_listen`!
    let umaskBefore ← readProcUmask?
    let mut concurrentListenTasks : Array (Task (Except IO.Error Bool)) := #[]
    for k in [0:4] do
      let sp := tmpRepo / s!"umask-run-{k}" / "s.sock"
      let t ← IO.asTask (prio := .dedicated) do
        let fd ← IxDE.Server.Unix.listen sp.toString
        let m ← IxDE.Server.Unix.statMode sp.toString
        IxDE.Server.Unix.close fd
        pure (m == 0o600)
      concurrentListenTasks := concurrentListenTasks.push t
    let mut allConc0600 := true
    for t in concurrentListenTasks do
      match ← IO.wait t with
      | .ok true => pure ()
      | _ => allConc0600 := false
    let umaskAfter ← readProcUmask?
    check s!"P1-1: concurrent ixde_unix_listen creates 0600 sockets without mutating process umask ({umaskBefore} == {umaskAfter})"
      (allConc0600 && umaskBefore == umaskAfter)

    -- Launch bounded concurrent Unix socket server (`maxConcurrent := 2`) serving 6 requests:
    -- 4 authenticated concurrent requests + 1 unauthenticated (`authToken? = none`) + 1 invalid token!
    let serverTask ← IO.asTask (prio := .dedicated) do
      srv.serveUnixSocket sockPath (some 6) (maxConcurrent := 2)

    -- Wait briefly for socket path to appear
    let mut ready := false
    for _ in [:50] do
      if ← sockPath.pathExists then
        ready := true
        break
      IO.sleep 10
    check "0o600 Unix socket appeared inside 0700 parent dir" ready
    let dirMode ← IxDE.Server.Unix.statMode sockDir.toString
    let mode ← IxDE.Server.Unix.statMode sockPath.toString
    check s!"P1-1/P1-2: socket parent dir is 0o700 ({dirMode}) and socket is 0o600 ({mode})"
      (dirMode == 0o700 && mode == 0o600)

    -- Spawn 4 concurrent authenticated binary `IxON v6` RPC clients in parallel!
    let mut clientTasks : Array (Task (Except IO.Error (Except String RpcResponse))) := #[]
    for i in [1:5] do
      let t ← IO.asTask (prio := .dedicated) do
        let req : RpcRequest :=
          if i == 1 then { requestId := i, authToken? := some adminTok, op := .ping }
          else if i == 2 then { requestId := i, authToken? := some adminTok, op := .warmEnvStats }
          else if i == 3 then { requestId := i, authToken? := some adminTok, op := .elabSource "SockMod" "def sockOk : Nat := 1\n" false }
          else { requestId := i, authToken? := some adminTok, op := .help true none }
        ServerHandle.callUnixRpc sockPath req
      clientTasks := clientTasks.push t

    let mut allClientsOk := true
    for i in [:clientTasks.size] do
      match ← IO.wait clientTasks[i]! with
      | .ok (.ok resp) =>
        if !resp.ok || resp.requestId != i + 1 then allClientsOk := false
      | _ => allClientsOk := false
    check "all 4 concurrent authenticated binary IxON v6 RPC clients succeeded over 0o600 Unix socket" allClientsOk

    -- P0-1 socket adversarial controls: `authToken? = none` AND 1-bit flipped adminToken MUST fail closed!
    let noAuthResp ← expectOk "unauth socket call"
      (← ServerHandle.callUnixRpc sockPath { requestId := 5, authToken? := none, op := .ping })
    check "P0-1: Unix socket REJECTS authToken? = none fail-closed (UNAUTHORIZED)"
      (!noAuthResp.ok && noAuthResp.error?.map (·.code) == some .unauthorized)
    let badTok := (if adminTok.startsWith "0" then "1" else "0") ++ (adminTok.drop 1).toString
    let badAuthResp ← expectOk "forged token socket call"
      (← ServerHandle.callUnixRpc sockPath { requestId := 6, authToken? := some badTok, op := .listLanes })
    check "P0-1: Unix socket REJECTS 1-char-flipped adminToken (constant-time UNAUTHORIZED)"
      (!badAuthResp.ok && badAuthResp.error?.map (·.code) == some .unauthorized)
    let _ ← IO.wait serverTask

    -- P2-10: Non-head-of-line-blocking concurrency (`Std.Semaphore`)!
    -- With `maxConcurrent := 2`, client #1 opens and stalls for 250ms before sending,
    -- while clients #2 and #3 complete immediately on the 2nd semaphore permit!
    let holSock := tmpRepo / "hol-run" / "srv.sock"
    let holSrvTask ← IO.asTask (prio := .dedicated) do
      srv.serveUnixSocket holSock (some 3) (maxConcurrent := 2)
    for _ in [:50] do
      if ← holSock.pathExists then break
      IO.sleep 10
    let slowFd ← IxDE.Server.Unix.connect holSock.toString
    let slowTask ← IO.asTask (prio := .dedicated) do
      try
        IO.sleep 200
        IxDE.Server.Unix.writeFrame slowFd ({ requestId := 91, authToken? := some adminTok, op := .ping } : RpcRequest).encode
        let _ ← IxDE.Server.Unix.readFrame slowFd
      finally
        IxDE.Server.Unix.close slowFd
    let fast2 ← expectOk "P2-10 fast client 2"
      (← ServerHandle.callUnixRpc holSock { requestId := 92, authToken? := some adminTok, op := .ping })
    let fast3 ← expectOk "P2-10 fast client 3"
      (← ServerHandle.callUnixRpc holSock { requestId := 93, authToken? := some adminTok, op := .ping })
    let _ ← IO.wait slowTask
    let _ ← IO.wait holSrvTask
    check "P2-10: serveUnixSocket avoids head-of-line blocking (fast clients 2 & 3 finish while client 1 stalls)"
      (fast2.ok && fast3.ok)

    -- P2-10: Monotonic per-frame deadline defeats slow-drip client (120 ms timeout, 50 ms drips over 250 ms)!
    let dripSock := tmpRepo / "drip-run" / "s.sock"
    let dripListenFd ← IxDE.Server.Unix.listen dripSock.toString
    let dripClientTask ← IO.asTask (prio := .dedicated) do
      let cfd ← IxDE.Server.Unix.connect dripSock.toString
      try
        -- Write valid 4-byte length header claiming 40 bytes, then stall past the 120ms deadline!
        IxDE.Server.Unix.writeFrame cfd (ByteArray.mk #[1, 2])
      catch _ => pure ()
      finally
        IxDE.Server.Unix.close cfd
    -- Better: test monotonic timeout explicitly on a connected socket with 100ms timeout and silent peer!
    let _ ← IO.wait dripClientTask
    let silentPeerTask ← IO.asTask (prio := .dedicated) do
      let cfd ← IxDE.Server.Unix.connect dripSock.toString
      IO.sleep 350
      IxDE.Server.Unix.close cfd
    let acc1 ← IxDE.Server.Unix.accept dripListenFd
    IxDE.Server.Unix.close acc1
    let acc2 ← IxDE.Server.Unix.accept dripListenFd
    IxDE.Server.Unix.setSocketTimeout acc2 100
    let dripRes ← try
        let _ ← IxDE.Server.Unix.readFrame acc2 1024
        pure true
      catch _ => pure false
    IxDE.Server.Unix.close acc2
    IxDE.Server.Unix.close dripListenFd
    let _ ← IO.wait silentPeerTask
    check "P2-10: monotonic per-frame poll() deadline times out stalled peer cleanly" (!dripRes)

    -- P2-11: Persist `0600` admin-token file & verify `readFileStrict` reads it cleanly!
    let tokFile := srv.homeDir / "admin-token"
    atomicWriteBytesDurable tokFile (adminTok ++ "\n").toUTF8
    let tokMode ← IxDE.Server.Unix.statMode tokFile.toString
    let tokReadRaw ← IxDE.Server.Unix.readFileStrict tokFile.toString 0xFFFFFFFFFFFFFFFF 4096
    check s!"P2-11: persisted admin-token has strict 0o600 permissions (got {tokMode}) & matches adminToken"
      (tokMode == 0o600 && String.fromUTF8? tokReadRaw == some (adminTok ++ "\n"))

    -- P1-5 incremental read buffer: header claiming 10 MiB followed by immediate EOF fails cleanly
    -- without allocating 10 MiB upfront!
    let (rPipe, wPipe) ← IxDE.Server.Unix.pipePair
    let fakeHdrOk ← try
      IxDE.Server.Unix.close wPipe
      let _ ← IxDE.Server.Unix.readFrame rPipe (16 * 1024 * 1024)
      pure true
    catch _ => pure false
    IxDE.Server.Unix.close rPipe
    check "P1-5: readFrame on immediate-EOF pipe fails cleanly without hanging or OOM" (!fakeHdrOk)

    -- Test `dup2(2, 1)` FD isolation using an OS pipe: stray diagnostic stdout writes do NOT
    -- corrupt binary frames written to the dedicated protocol FD!
    let (rFd, wFd) ← IxDE.Server.Unix.pipePair
    let testPayload := (RpcResponse.success 99 { summary := "clean-frame" }).encode
    let mut framedClean := false
    try
      withIsolatedProtocolStdout fun _savedStdout => do
        IxDE.Server.Unix.writeFrame wFd testPayload
      let readBack ← IxDE.Server.Unix.readFrame rFd
      framedClean := readBack == testPayload
    finally
      IxDE.Server.Unix.close rFd
      IxDE.Server.Unix.close wFd
    check "dup2(2,1) FD isolation keeps binary IxON v6 frames 100% uncorrupted" framedClean
  finally
    rmDirQuiet tmpRepo

/-! ### Test 10: Phase 1 Multi-Agent Fronts, Shared PreIxon Store, Isolation, Conflict & Undo -/

private def findFieldVal (resp : RpcResponse) (k : String) : Option String :=
  (resp.payload.fields.find? (·.key == k)).map (·.val)

private def testPhase1FrontsStoreAndIsolation : IO Unit := do
  IO.println "10. Phase 1 Fronts, disjoint agent workspaces, PreIxon store, isolation, 3-way merge & undo..."
  -- Wire roundtrip for Phase 1 EA 13 RPC ops
  let sampleOps : List RpcOp := [
    .frontCreate "arith" "alice" "optimize arithmetic" none,
    .frontList,
    .frontStatus "arith",
    .frontAgentRegister "arith" "agent1" "alice" "add leaf",
    .frontAgentUpdate "arith" "agent1" "compiling" "running ixcc-dev",
    .frontMergeAgent "arith" "agent1",
    .storePutDecl "arith--agent1" "(def leaf ((x : Nat)) : Nat x)" "add leaf",
    .storeListDecls "arith--agent1",
    .storeDiff "arith" "arith--agent1",
    .storeUndo "arith--agent1",
    .storeResolveConflict "arith" "(def shared ((x : Nat)) : Nat x)",
    .devCompile "workspace" "arith--agent1" "top" "exe" "native",
    .devTest "workspace" "arith--agent1" "top" "exe" "native" ["10"] (some "35")
  ]
  for op in sampleOps do
    let req : RpcRequest := { requestId := 77, authToken? := none, op }
    let dec ← expectOk "Phase1 RpcOp roundtrip" (RpcRequest.decode req.encode)
    check s!"EA 13 roundtrip preserves Phase 1 op" (dec == req)

  let tmpRepo ← mkTempDir "phase1-fronts"
  try
    let srv ← expectOk "ServerHandle.init" (← ServerHandle.init tmpRepo)
    let adminTok ← srv.adminToken

    -- Create two independent Fronts
    let f1 ← srv.dispatch { requestId := 1, authToken? := some adminTok,
                            op := .frontCreate "arith" "alice" "Arithmetic pipeline" none }
    check "frontCreate 'arith' succeeds" (f1.ok && f1.persisted)
    let f2 ← srv.dispatch { requestId := 2, authToken? := some adminTok,
                            op := .frontCreate "utils" "bob" "Utility helpers" none }
    check "frontCreate 'utils' succeeds" (f2.ok && f2.persisted)

    -- Register disjoint agents: agent1 & agent2 on 'arith', agent3 on 'utils'
    let r1 ← srv.dispatch { requestId := 3, authToken? := some adminTok,
                            op := .frontAgentRegister "arith" "agent1" "alice" "write leaf" }
    let r2 ← srv.dispatch { requestId := 4, authToken? := some adminTok,
                            op := .frontAgentRegister "arith" "agent2" "alice" "write helper" }
    let r3 ← srv.dispatch { requestId := 5, authToken? := some adminTok,
                            op := .frontAgentRegister "utils" "agent3" "bob" "write util" }
    check "registered 3 disjoint agent sessions" (r1.ok && r2.ok && r3.ok)
    let some tok1 := findFieldVal r1 "token" | throw (IO.userError "missing agent1 token")
    let some tok2 := findFieldVal r2 "token" | throw (IO.userError "missing agent2 token")
    let some tok3 := findFieldVal r3 "token" | throw (IO.userError "missing agent3 token")

    let leafDecl := "(def leaf ((x : Nat)) : Nat (form Core.binOp (tag +) x 10))"
    let helperDecl := "(def helper ((x : Nat)) : Nat (form Core.binOp (tag *) x 3))"
    let utilDecl := "(def util ((x : Nat)) : Nat (form Core.binOp (tag +) x 1))"

    -- Negative controls: strict disjoint agent capability isolation!
    let badSibling ← srv.dispatch { requestId := 6, authToken? := some tok1,
                                    op := .storePutDecl "arith--agent2" leafDecl "rogue" }
    check "isolation: agent1 REFUSED writing sibling workspace arith--agent2"
      (!badSibling.ok && badSibling.error?.map (·.code) == some .unauthorized)

    let badOtherFront ← srv.dispatch { requestId := 7, authToken? := some tok3,
                                       op := .storePutDecl "arith--agent1" utilDecl "rogue" }
    check "isolation: agent3 (utils) REFUSED writing arith--agent1"
      (!badOtherFront.ok && badOtherFront.error?.map (·.code) == some .unauthorized)

    let badParent ← srv.dispatch { requestId := 8, authToken? := some tok1,
                                   op := .storePutDecl "arith" leafDecl "rogue parent" }
    check "isolation: agent1 REFUSED writing parent front 'arith' directly"
      (!badParent.ok && badParent.error?.map (·.code) == some .unauthorized)

    let badMerge ← srv.dispatch { requestId := 9, authToken? := some tok1,
                                  op := .frontMergeAgent "arith" "agent1" }
    check "isolation: child agent1 REFUSED merging itself into parent front 'arith'"
      (!badMerge.ok && badMerge.error?.map (·.code) == some .unauthorized)

    let badFrontCreate ← srv.dispatch { requestId := 10, authToken? := some tok1,
                                        op := .frontCreate "rogue" "alice" "no" none }
    check "isolation: non-owner agent1 REFUSED creating top-level front"
      (!badFrontCreate.ok && badFrontCreate.error?.map (·.code) == some .unauthorized)

    -- Honest concurrent populates in disjoint workspaces + live agent progress updates
    let p1 ← srv.dispatch { requestId := 11, authToken? := some tok1,
                            op := .storePutDecl "arith--agent1" leafDecl "add leaf" }
    let p2 ← srv.dispatch { requestId := 12, authToken? := some tok2,
                            op := .storePutDecl "arith--agent2" helperDecl "add helper" }
    let p3 ← srv.dispatch { requestId := 13, authToken? := some tok3,
                            op := .storePutDecl "utils--agent3" utilDecl "add util" }
    check "all 3 disjoint agents populated their workspaces" (p1.ok && p2.ok && p3.ok)

    let u1 ← srv.dispatch { requestId := 14, authToken? := some tok1,
                            op := .frontAgentUpdate "arith" "agent1" "done" "leaf implemented" }
    check "agent1 updated its live status" u1.ok
    let badUpd ← srv.dispatch { requestId := 15, authToken? := some tok3,
                                op := .frontAgentUpdate "arith" "agent1" "failed" "spoof" }
    check "isolation: agent3 REFUSED spoofing agent1 status"
      (!badUpd.ok && badUpd.error?.map (·.code) == some .unauthorized)

    -- Workspace-scoped undo: agent1 undoes without disturbing agent2!
    let leafDeclV2 := "(def leaf ((x : Nat)) : Nat (form Core.binOp (tag +) x 99))"
    let p1v2 ← srv.dispatch { requestId := 16, authToken? := some tok1,
                              op := .storePutDecl "arith--agent1" leafDeclV2 "edit leaf" }
    check "agent1 amended leaf to v2" p1v2.ok
    let undo1 ← srv.dispatch { requestId := 17, authToken? := some tok1,
                               op := .storeUndo "arith--agent1" }
    check "workspace-scoped undo succeeded for agent1" undo1.ok
    let d2 ← srv.dispatch { requestId := 18, authToken? := some tok2,
                            op := .storeListDecls "arith--agent2" }
    check "agent1 undo left agent2 workspace intact"
      (d2.ok && d2.payload.items.any (·.contains "helper"))

    -- Clean 3-way semantic merge of disjoint agents agent1 + agent2 into front 'arith'!
    let m1 ← srv.dispatch { requestId := 19, authToken? := some adminTok,
                            op := .frontMergeAgent "arith" "agent1" }
    let m2 ← srv.dispatch { requestId := 20, authToken? := some adminTok,
                            op := .frontMergeAgent "arith" "agent2" }
    check "clean disjoint 3-way merges into 'arith' have 2 decls and 0 conflicts"
      (m1.ok && m2.ok && findFieldVal m2 "decls" == some "2" && findFieldVal m2 "conflicts" == some "0")

    -- Divergent edit conflict + resolution!
    let conflictDeclA := "(def shared ((x : Nat)) : Nat (form Core.binOp (tag +) x 1))"
    let conflictDeclB := "(def shared ((x : Nat)) : Nat (form Core.binOp (tag +) x 2))"
    let _ ← srv.dispatch { requestId := 21, authToken? := some tok1,
                           op := .storePutDecl "arith--agent1" conflictDeclA "side A" }
    let _ ← srv.dispatch { requestId := 22, authToken? := some tok2,
                           op := .storePutDecl "arith--agent2" conflictDeclB "side B" }
    let mc1 ← srv.dispatch { requestId := 23, authToken? := some adminTok,
                             op := .frontMergeAgent "arith" "agent1" }
    let mc2 ← srv.dispatch { requestId := 24, authToken? := some adminTok,
                             op := .frontMergeAgent "arith" "agent2" }
    check "divergent edits produce first-class semantic conflict on 'shared'"
      (mc1.ok && mc2.ok && findFieldVal mc2 "conflicts" == some "1" && mc2.payload.items == ["shared"])

    let resolvedDecl := "(def shared ((x : Nat)) : Nat (form Core.binOp (tag +) x 3))"
    let resC ← srv.dispatch { requestId := 25, authToken? := some adminTok,
                              op := .storeResolveConflict "arith" resolvedDecl }
    check "storeResolveConflict cleanly resolves conflict on 'shared'" resC.ok
    let fsAfter ← srv.dispatch { requestId := 26, authToken? := some tok3,
                                 op := .frontStatus "arith" }
    check "teammate (agent3) can read frontStatus showing 0 conflicts & 3 decls"
      (fsAfter.ok && findFieldVal fsAfter "conflicts" == some "0" && findFieldVal fsAfter "decls" == some "3")

    -- Durable binary E9 1D / E9 0A / E9 0B persistence on disk!
    let declFiles ← (srv.homeDir / "store" / "decls").readDir
    let commitFiles ← (srv.homeDir / "store" / "commits").readDir
    let opFiles ← (srv.homeDir / "store" / "oplog").readDir
    check "durable binary store files persisted under homeDir/store/{decls,commits,oplog}"
      (declFiles.size ≥ 4 && commitFiles.size ≥ 6 && opFiles.size ≥ 6)

    -- Finish agent1 lane -> retired token fails closed with LANE_CLOSED on storePutDecl,
    -- while frontList & frontStatus still succeed!
    let fin1 ← srv.dispatch { requestId := 27, authToken? := some tok1,
                              op := .finishLane "arith--agent1" }
    check "agent1 finished its lane" fin1.ok
    let retiredPut ← srv.dispatch { requestId := 28, authToken? := some tok1,
                                    op := .storePutDecl "arith--agent1" leafDecl "after close" }
    check "retired agent1 token rejected with LANE_CLOSED on storePutDecl"
      (!retiredPut.ok && retiredPut.error?.map (·.code) == some .laneClosed)
    let retiredList ← srv.dispatch { requestId := 29, authToken? := some tok1, op := .frontList }
    check "retired agent1 token can still inspect read-only frontList" retiredList.ok
  finally
    rmDirQuiet tmpRepo

/-! ### Test 11: Phase 2 Owner-Approved Teammate<->Agent Gate, WYSIWYS SpecAudit & XSS-Safe HTML -/

private def testPhase2ApprovalsSpecAuditAndHtml : IO Unit := do
  IO.println "11. Phase 2 owner-approved teammate<->agent gate, WYSIWYS Ixsy SpecAudit & XSS-safe HTML..."
  let p2Ops : List RpcOp := [
    .frontSetPolicy "arith" "auto-questions",
    .frontAskAgent "arith" "agent1" "suggestion" "try tail recursion",
    .frontApprovals (some "arith") true,
    .frontDecideApproval 1 true "go ahead",
    .specAudit "arith" "add_zero_thm",
    .frontDashboard
  ]
  for op in p2Ops do
    let req : RpcRequest := { requestId := 88, authToken? := none, op }
    let dec ← expectOk "Phase2 RpcOp roundtrip" (RpcRequest.decode req.encode)
    check "EA 13 roundtrip preserves Phase 2 op" (dec == req)

  let tmpRepo ← mkTempDir "phase2-approval-audit"
  try
    let srv ← expectOk "ServerHandle.init" (← ServerHandle.init tmpRepo)
    let adminTok ← srv.adminToken

    let _ ← srv.dispatch { requestId := 1, authToken? := some adminTok,
                           op := .frontCreate "arith" "alice" "Spec <script>alert(1)</script> audit" none }
    let _ ← srv.dispatch { requestId := 2, authToken? := some adminTok,
                           op := .frontCreate "utils" "bob" "Helper utils" none }
    let r1 ← srv.dispatch { requestId := 3, authToken? := some adminTok,
                            op := .frontAgentRegister "arith" "agent1" "alice" "prove spec" }
    let rBob ← srv.dispatch { requestId := 4, authToken? := some adminTok,
                              op := .frontAgentRegister "utils" "agent3" "bob" "teammate helper" }
    let some tokAlice1 := findFieldVal r1 "token" | throw (IO.userError "missing alice/agent1 token")
    let some tokBob := findFieldVal rBob "token" | throw (IO.userError "missing bob/agent3 token")

    -- 1. Under default `require-owner`, Bob's suggestion is PENDING and NEVER enters alice/agent1's inbox!
    let ask1 ← srv.dispatch { requestId := 5, authToken? := some tokBob,
                              op := .frontAskAgent "arith" "agent1" "suggestion" "use tail loop" }
    check "teammate suggestion enters pending status with empty inbox_seq"
      (ask1.ok && findFieldVal ask1 "status" == some "pending" && findFieldVal ask1 "inbox_seq" == some "")
    let ibBefore ← srv.dispatch { requestId := 6, authToken? := some tokAlice1,
                                  op := .inboxRead none none 50 }
    check "agent1 inbox has ZERO messages before owner approval"
      (ibBefore.ok && ibBefore.payload.items.isEmpty)

    -- 2. Negative controls: teammate Bob and child agent1 CANNOT self-approve or change policy!
    let badSelfApp ← srv.dispatch { requestId := 7, authToken? := some tokBob,
                                    op := .frontDecideApproval 1 true "self-approve" }
    check "negative control: submitting teammate Bob REFUSED self-approval"
      (!badSelfApp.ok && badSelfApp.error?.map (·.code) == some .unauthorized)
    let badAgentApp ← srv.dispatch { requestId := 8, authToken? := some tokAlice1,
                                     op := .frontDecideApproval 1 true "agent self-approve" }
    check "negative control: child agent1 REFUSED self-approval"
      (!badAgentApp.ok && badAgentApp.error?.map (·.code) == some .unauthorized)
    let badPolicy ← srv.dispatch { requestId := 9, authToken? := some tokBob,
                                   op := .frontSetPolicy "arith" "auto-questions" }
    check "negative control: teammate Bob REFUSED changing Front approval policy"
      (!badPolicy.ok && badPolicy.error?.map (·.code) == some .unauthorized)

    -- 3. Owner approves #1 -> delivered into alice/agent1's inbox! Re-approving #1 fails closed!
    let app1 ← srv.dispatch { requestId := 10, authToken? := some adminTok,
                              op := .frontDecideApproval 1 true "good idea" }
    check "owner approves #1 -> status=approved with inbox_seq"
      (app1.ok && findFieldVal app1 "status" == some "approved" && findFieldVal app1 "inbox_seq" != some "")
    let ibAfter ← srv.dispatch { requestId := 11, authToken? := some tokAlice1,
                                 op := .inboxRead none none 50 }
    check "agent1 inbox receives approved suggestion from bob/agent3"
      (ibAfter.ok && ibAfter.payload.items.any (fun s => s.contains "use tail loop" && s.contains "approved by owner"))
    let dupApp ← srv.dispatch { requestId := 12, authToken? := some adminTok,
                                op := .frontDecideApproval 1 true "replay" }
    check "re-approving already-approved interaction fails closed" (!dupApp.ok)

    -- 4. Owner rejects #2 -> agent1 inbox stays unchanged!
    let ask2 ← srv.dispatch { requestId := 13, authToken? := some tokBob,
                              op := .frontAskAgent "arith" "agent1" "request" "rewrite everything" }
    check "request #2 enters pending" (ask2.ok && findFieldVal ask2 "status" == some "pending")
    let rej2 ← srv.dispatch { requestId := 14, authToken? := some adminTok,
                              op := .frontDecideApproval 2 false "out of scope" }
    check "owner rejects #2 -> status=rejected" (rej2.ok && findFieldVal rej2 "status" == some "rejected")
    let ibAfterRej ← srv.dispatch { requestId := 15, authToken? := some tokAlice1,
                                    op := .inboxRead none none 50 }
    check "rejected request #2 NEVER appears in agent1 inbox"
      (ibAfterRej.ok && !ibAfterRej.payload.items.any (·.contains "rewrite everything"))

    -- 5. Under `auto-questions`: read-only `question` auto-delivers, steering `request` STILL queues pending!
    let polAuto ← srv.dispatch { requestId := 16, authToken? := some adminTok,
                                 op := .frontSetPolicy "arith" "auto-questions" }
    check "owner switches policy to auto-questions" polAuto.ok
    let qAuto ← srv.dispatch { requestId := 17, authToken? := some tokBob,
                               op := .frontAskAgent "arith" "agent1" "question" "what theorem are you proving?" }
    check "auto-questions auto-approves read-only question"
      (qAuto.ok && findFieldVal qAuto "status" == some "approved")
    let reqPend ← srv.dispatch { requestId := 18, authToken? := some tokBob,
                                 op := .frontAskAgent "arith" "agent1" "request" "change signature" }
    check "auto-questions still gates steering request as pending"
      (reqPend.ok && findFieldVal reqPend "status" == some "pending")

    -- 6. Under `closed`: teammate question fails closed!
    let polClosed ← srv.dispatch { requestId := 19, authToken? := some adminTok,
                                   op := .frontSetPolicy "arith" "closed" }
    check "owner switches policy to closed" polClosed.ok
    let qDenied ← srv.dispatch { requestId := 20, authToken? := some tokBob,
                                 op := .frontAskAgent "arith" "agent1" "question" "blocked question" }
    check "closed policy rejects teammate question with unauthorized"
      (!qDenied.ok && qDenied.error?.map (·.code) == some .unauthorized)

    -- 7. WYSIWYS SpecAudit: clean `by rfl` theorem vs. adversarial `sorry` theorem!
    let defBase := "(def baseVal () : Nat 42)"
    let thmClean := "(theorem base_eq_42 () : (Eq baseVal 42) (form Core.by (seq (form Tactic.rfl))))"
    let thmSorry := "(theorem bogus_thm () : (Eq baseVal 99) (form Core.by (seq (form Tactic.sorry))))"
    let _ ← srv.dispatch { requestId := 21, authToken? := some tokAlice1,
                           op := .storePutDecl "arith--agent1" defBase "add baseVal" }
    let _ ← srv.dispatch { requestId := 22, authToken? := some tokAlice1,
                           op := .storePutDecl "arith--agent1" thmClean "prove base_eq_42" }
    let _ ← srv.dispatch { requestId := 23, authToken? := some tokAlice1,
                           op := .storePutDecl "arith--agent1" thmSorry "wip sorry" }

    let audClean ← srv.dispatch { requestId := 24, authToken? := some tokBob,
                                  op := .specAudit "arith--agent1" "base_eq_42" }
    check "specAudit(base_eq_42) elaborates & verifies standard_axioms_only=true, sorry=none"
      (audClean.ok && findFieldVal audClean "elab_ok" == some "true" &&
       findFieldVal audClean "standard_axioms_only" == some "true" &&
       findFieldVal audClean "sorry_status" == some "none" &&
       (findFieldVal audClean "ixon_const_addr").getD "" != "" &&
       ((findFieldVal audClean "dependencies").getD "").contains "baseVal")

    let audBase ← srv.dispatch { requestId := 25, authToken? := some tokBob,
                                 op := .specAudit "arith--agent1" "baseVal" }
    check "specAudit(baseVal) shows reverse dependent base_eq_42"
      (audBase.ok && ((findFieldVal audBase "dependents").getD "").contains "base_eq_42")

    let audSorry ← srv.dispatch { requestId := 26, authToken? := some tokBob,
                                  op := .specAudit "arith--agent1" "bogus_thm" }
    check "specAudit(bogus_thm) catches direct sorry and flags standard_axioms_only=false"
      (audSorry.ok && findFieldVal audSorry "standard_axioms_only" == some "false" &&
       findFieldVal audSorry "sorry_status" == some "direct")

    -- 8. XSS-safe Phase 2 HTML dashboard & spec audit views!
    let dashHtml := renderFrontsDashboardHtml
      [{ frontId := "arith", owner := "alice", goal := "Spec <script>alert(1)</script>",
         state := "active", approvalPolicy := "require-owner", pendingApprovals := 1,
         declCount := 3, conflictCount := 0, agentsSummary := "agent1:working" }]
      [{ summaryLine := "#1 [pending] <img src=x onerror=alert(1)>" }] 3 4
    check "renderFrontsDashboardHtml escapes all raw <script> and <img tags"
      (!dashHtml.contains "<script>" && !dashHtml.contains "<img " && dashHtml.contains "&lt;script&gt;")
    let specHtml := renderSpecAuditHtml {
      workspace := "arith--agent1", declName := "base_eq_42", declKind := "theorem",
      declHash := "abc", commitId := "def", renderContextDig := "ghi",
      elabOk := true, elaboratedKind := "theorem", elaboratedType := "baseVal = 42",
      ixonConstAddr := "123", elabClaimDigest := "456", sorryStatus := "none",
      standardAxiomsOnly := true, axioms := [], dependencies := ["baseVal"], dependents := [],
      ixsyPreDeclText := "-- <script>xss</script>", surfaceLeanText := "theorem base_eq_42"
    }
    check "renderSpecAuditHtml escapes untrusted <script> and renders clickable dep link"
      (!specHtml.contains "<script>" && specHtml.contains "/spec/arith--agent1/baseVal" &&
       specHtml.contains "STANDARD AXIOMS ONLY")
  finally
    rmDirQuiet tmpRepo

/-! ### Test 12: Phase 3 Unique Resource Capabilities, Revocable Leases, Capability Mail, Bench Attestation & `/resources` HTML -/

private def findOptionalBin (relPaths : List System.FilePath) : IO (Option System.FilePath) := do
  let cwd ← IO.currentDir
  for rel in relPaths do
    let cand := cwd / rel
    if ← cand.pathExists then
      return some (← IO.FS.realPath cand)
  return none

private def testPhase3ResourceCapsAndMail : IO Unit := do
  IO.println "12. Phase 3 unique hardware capabilities, revocable leases, capability mail, bench attestation & /resources HTML..."
  -- 1. Binary EA 13 wire codec roundtrip for ALL 16 Phase 3 `RpcOp`s!
  let p3Ops : List RpcOp := [
    .capStatus,
    .capInit 8 2 1,
    .capCoreSplit 1 0x3c,
    .capCoreMerge 2 3,
    .capBenchActivate 0x0c,
    .capBenchDeactivate,
    .capGpuCheck 0,
    .capLeaseMint "alice/agent1" "gpu:0" 20,
    .capLeaseReturn 1,
    .capLeaseRevoke 1 "reclaiming for priority job",
    .capTick 5,
    .capReclaimAgent "alice/agent1",
    .capMailRequest "owner" "gpu:0" 15 "need GPU for kernel bench",
    .capMailOffer "alice/agent1" "gpu:0" 15,
    .capMailRead (some "alice/agent1") true,
    .capMailClaim 2
  ]
  check "Phase 3 wire roundtrip tests all 16 new RpcOps" (p3Ops.length == 16)
  for op in p3Ops do
    let req : RpcRequest := { requestId := 93, authToken? := none, op }
    let dec ← expectOk "Phase3 RpcOp roundtrip" (RpcRequest.decode req.encode)
    check "EA 13 roundtrip preserves Phase 3 op" (dec == req)

  -- Verify CLI REPL closed-registry parser handles hex/decimal masks & Phase 3 commands cleanly!
  check "Repl parseServerConsoleOp parses cap.core.split with 0x hex mask & cap.bench.activate"
    ((parseServerConsoleOp .capCoreSplit ["1", "0x3c"]).toOption == some (.capCoreSplit 1 0x3c) &&
     (parseServerConsoleOp .capBenchActivate ["0x0c"]).toOption == some (.capBenchActivate 0x0c) &&
     (parseServerConsoleOp .capBenchActivate []).toOption == some (.capBenchActivate 0) &&
     (parseServerConsoleOp .capTick []).toOption == some (.capTick 1) &&
     (parseServerConsoleOp .mailRead ["--addr", "alice/agent1", "--unread"]).toOption == some (.capMailRead (some "alice/agent1") true))

  let ixccDevPath? ← findOptionalBin [
    System.FilePath.mk "IxOS/.lake/build/bin/ixcc-dev",
    System.FilePath.mk "../IxOS/.lake/build/bin/ixcc-dev"
  ]
  let frontendPath? ← findOptionalBin [
    System.FilePath.mk "IxOS/.lake/build/bin/lean-frontend-native",
    System.FilePath.mk "../IxOS/.lake/build/bin/lean-frontend-native"
  ]

  let tmpRepo ← mkTempDir "phase3-resmail"
  try
    let srv ← expectOk "ServerHandle.init (Phase 3)"
      (← ServerHandle.init tmpRepo none none ixccDevPath? frontendPath?)
    let adminTok ← srv.adminToken

    -- Create Front 'bench' and two disjoint agent sessions: alice/agent1 and bob/agent2
    let fRes ← srv.dispatch { requestId := 1, authToken? := some adminTok,
                              op := .frontCreate "bench" "alice" "Hardware cap & bench loop" none }
    let rA1 ← srv.dispatch { requestId := 2, authToken? := some adminTok,
                             op := .frontAgentRegister "bench" "agent1" "alice" "gpu + bench worker" }
    let rA2 ← srv.dispatch { requestId := 3, authToken? := some adminTok,
                             op := .frontAgentRegister "bench" "agent2" "bob" "peer worker" }
    check "Phase 3 setup: created front 'bench' and registered alice/agent1 & bob/agent2"
      (fRes.ok && rA1.ok && rA2.ok)
    let some tokA1 := findFieldVal rA1 "token" | throw (IO.userError "missing alice/agent1 token")
    let some tokA2 := findFieldVal rA2 "token" | throw (IO.userError "missing bob/agent2 token")

    -- 2. capInit 8 2 1 (non-owner refused, owner succeeds), capCoreSplit (+ housekeeping negative control), capCoreMerge
    let badInit ← srv.dispatch { requestId := 4, authToken? := some tokA1, op := .capInit 8 2 1 }
    check "capInit refuses non-owner with unauthorized"
      (!badInit.ok && badInit.error?.map (·.code) == some .unauthorized)
    let initRes ← srv.dispatch { requestId := 5, authToken? := some adminTok, op := .capInit 8 2 1 }
    check "capInit 8 2 1 sets hk=0x3, compute=0xfc, gpus=1"
      (initRes.ok && findFieldVal initRes "housekeeping_mask" == some "0x3" &&
       findFieldVal initRes "compute_mask" == some "0xfc" && findFieldVal initRes "gpus" == some "1")

    -- Housekeeping overlap negative control on capCoreSplit
    let badHkSplit ← srv.dispatch { requestId := 6, authToken? := some adminTok, op := .capCoreSplit 1 0x05 }
    check "capCoreSplit refuses subMask overlapping housekeeping cores" (!badHkSplit.ok)

    -- Positive split of core:1 (0xfc) by 0x3c -> core:2 (0x3c) + core:3 (0xc0)
    let spRes ← srv.dispatch { requestId := 7, authToken? := some adminTok, op := .capCoreSplit 1 0x3c }
    check "capCoreSplit 1 0x3c -> tok_a=2 (0x3c), tok_b=3 (0xc0)"
      (spRes.ok && findFieldVal spRes "tok_a" == some "2" && findFieldVal spRes "tok_b" == some "3" &&
       findFieldVal spRes "mask_a" == some "0x3c" && findFieldVal spRes "mask_b" == some "0xc0")

    -- Merge core:2 + core:3 back into core:4 (0xfc)
    let mgRes ← srv.dispatch { requestId := 8, authToken? := some adminTok, op := .capCoreMerge 2 3 }
    check "capCoreMerge 2 3 -> tok_id=4 (0xfc)"
      (mgRes.ok && findFieldVal mgRes "tok_id" == some "4" && findFieldVal mgRes "mask" == some "0xfc")

    -- 3. Capability Mail workflow: request -> offer (vramEpoch 0 -> 1) -> double-lend refused ->
    --    wrong-recipient claim refused -> rightful claim succeeds -> gpu.check -> lease.return (vramEpoch 1 -> 2)
    let reqMail ← srv.dispatch {
      requestId := 9, authToken? := some tokA1
      op := .capMailRequest "owner" "gpu:0" 10 "bench <script>alert('xss')</script> | pipe"
    }
    check "capMailRequest from alice/agent1 creates mail #1"
      (reqMail.ok && findFieldVal reqMail "mail_id" == some "1")

    let offMail ← srv.dispatch {
      requestId := 10, authToken? := some adminTok
      op := .capMailOffer "alice/agent1" "gpu:0" 10
    }
    check "capMailOffer locks gpu:0 in-mail (#2), mints lease #1, and scrubs VRAM (vramEpoch 0 -> 1)"
      (offMail.ok && findFieldVal offMail "mail_id" == some "2" &&
       findFieldVal offMail "lease_id" == some "1" &&
       findFieldVal offMail "vram_epoch" == some "1" &&
       findFieldVal offMail "status" == some "in-mail:2")

    -- Zero-race double-lend negative controls (both capMailOffer and capLeaseMint must fail closed!)
    let dblOffer ← srv.dispatch {
      requestId := 11, authToken? := some adminTok
      op := .capMailOffer "bob/agent2" "gpu:0" 10
    }
    let dblMint ← srv.dispatch {
      requestId := 12, authToken? := some adminTok
      op := .capLeaseMint "bob/agent2" "gpu:0" 10
    }
    check "double-lend refused while gpu:0 is in capability mail"
      (!dblOffer.ok && dblOffer.error?.map (·.code) == some .policyFailed &&
       !dblMint.ok && dblMint.error?.map (·.code) == some .policyFailed)

    -- Wrong-recipient claim negative controls (bob/agent2 AND owner both refused!)
    let wrongClaimBob ← srv.dispatch { requestId := 13, authToken? := some tokA2, op := .capMailClaim 2 }
    let wrongClaimOwner ← srv.dispatch { requestId := 14, authToken? := some adminTok, op := .capMailClaim 2 }
    check "capMailClaim rejects wrong recipients (bob/agent2 and owner)"
      (!wrongClaimBob.ok && wrongClaimBob.error?.map (·.code) == some .unauthorized &&
       !wrongClaimOwner.ok && wrongClaimOwner.error?.map (·.code) == some .unauthorized)

    -- Rightful recipient alice/agent1 claims mail #2 -> lease #1 becomes active!
    let claimOk ← srv.dispatch { requestId := 15, authToken? := some tokA1, op := .capMailClaim 2 }
    check "capMailClaim by rightful recipient alice/agent1 activates lease #1"
      (claimOk.ok && findFieldVal claimOk "lease_id" == some "1" &&
       findFieldVal claimOk "status" == some "active" && findFieldVal claimOk "holder" == some "alice/agent1")

    -- Exclusive GPU check: succeeds for borrower alice/agent1, refused for bob/agent2 & owner!
    let gpuOk ← srv.dispatch { requestId := 16, authToken? := some tokA1, op := .capGpuCheck 0 }
    let gpuDenyBob ← srv.dispatch { requestId := 17, authToken? := some tokA2, op := .capGpuCheck 0 }
    let gpuDenyOwner ← srv.dispatch { requestId := 18, authToken? := some adminTok, op := .capGpuCheck 0 }
    check "capGpuCheck succeeds for active borrower alice/agent1 and refuses non-holders (bob & owner)"
      (gpuOk.ok && findFieldVal gpuOk "vram_epoch" == some "1" &&
       !gpuDenyBob.ok && gpuDenyBob.error?.map (·.code) == some .unauthorized &&
       !gpuDenyOwner.ok && gpuDenyOwner.error?.map (·.code) == some .unauthorized)

    -- Non-borrower return refused; borrower return succeeds and bumps vramEpoch 1 -> 2!
    let badRet ← srv.dispatch { requestId := 19, authToken? := some tokA2, op := .capLeaseReturn 1 }
    check "capLeaseReturn rejects non-borrower bob/agent2"
      (!badRet.ok && badRet.error?.map (·.code) == some .unauthorized)
    let retOk ← srv.dispatch { requestId := 20, authToken? := some tokA1, op := .capLeaseReturn 1 }
    check "capLeaseReturn by alice/agent1 returns gpu:0 and scrubs VRAM (vramEpoch 1 -> 2)"
      (retOk.ok && findFieldVal retOk "status" == some "returned" &&
       findFieldVal retOk "vram_epoch" == some "2")

    -- 4. BenchCap quiet mode + verified `bench_quiet_attestation` hook in `devTest`!
    let mintBench ← srv.dispatch {
      requestId := 21, authToken? := some adminTok
      op := .capLeaseMint "alice/agent1" "bench" 20
    }
    check "capLeaseMint leases .bench to alice/agent1" (mintBench.ok && findFieldVal mintBench "lease_id" == some "2")
    let badBenchHk ← srv.dispatch { requestId := 22, authToken? := some tokA1, op := .capBenchActivate 0x05 }
    check "capBenchActivate refuses housekeeping core overlap (0x05)" (!badBenchHk.ok)
    let actBench ← srv.dispatch { requestId := 23, authToken? := some tokA1, op := .capBenchActivate 0x0c }
    check "capBenchActivate 0x0c by .bench borrower alice/agent1 succeeds (epoch=1)"
      (actBench.ok && findFieldVal actBench "bench_epoch" == some "1" &&
       findFieldVal actBench "holder" == some "alice/agent1")

    -- Populate a simple PreDecl in bench--agent1 and run devTest under active BenchCap!
    let benchDecl := "(def benchAdd ((x : Nat)) : Nat (form Core.binOp (tag +) x 5))"
    let putBench ← srv.dispatch {
      requestId := 24, authToken? := some tokA1
      op := .storePutDecl "bench--agent1" benchDecl "bench kernel"
    }
    check "populated bench--agent1 with benchAdd" putBench.ok
    if ixccDevPath?.isSome && frontendPath?.isSome then
      let dtAtt ← srv.dispatch {
        requestId := 25, authToken? := some tokA1
        op := .devTest "workspace" "bench--agent1" "benchAdd" "exe" "native" ["7"] (some "12")
      }
      check "devTest under active BenchCap returns bench_quiet_attestation=verified"
        (dtAtt.ok &&
         findFieldVal dtAtt "bench_quiet_attestation" == some "verified" &&
         findFieldVal dtAtt "bench_epoch" == some "1" &&
         findFieldVal dtAtt "bench_holder" == some "alice/agent1" &&
         findFieldVal dtAtt "bench_exclusive_cores" == some "0xc" &&
         findFieldVal dtAtt "bench_housekeeping_mask" == some "0x3" &&
         findFieldVal dtAtt "competing_compute_throttled" == some "true")
      -- Non-holder running devTest gets bench_quiet_attestation=none
      let dtNone ← srv.dispatch {
        requestId := 26, authToken? := some adminTok
        op := .devTest "workspace" "bench--agent1" "benchAdd" "exe" "native" ["7"] (some "12")
      }
      check "devTest by non-bench-holder returns bench_quiet_attestation=none"
        (dtNone.ok && findFieldVal dtNone "bench_quiet_attestation" == some "none")
    else
      -- Fallback pure check if ixcc-dev is absent from build dir
      let attCheck ← srv.state.atomically do
        pure (checkBenchAttestation (← get).resPool
          { participant := "alice", agent? := some "agent1", boundLane? := some "bench--agent1" })
      check "checkBenchAttestation verifies active BenchCap holder"
        (match attCheck with | some a => a.benchEpoch == 1 && a.holder == "alice/agent1" | none => false)

    -- 5. capReclaimAgent simulates crash -> reclaims active GPU + bench leases, scrubs GPU (2 -> 3), deactivates bench!
    let mintGpuCrash ← srv.dispatch {
      requestId := 27, authToken? := some adminTok
      op := .capLeaseMint "alice/agent1" "gpu:0" 20
    }
    -- mintGpuCrash scrubbed GPU 2 -> 3!
    check "mint gpu:0 to alice/agent1 prior to crash (vramEpoch 2 -> 3)"
      (mintGpuCrash.ok && findFieldVal mintGpuCrash "vram_epoch" == some "3")
    let crashRes ← srv.dispatch {
      requestId := 28, authToken? := some adminTok
      op := .capReclaimAgent "alice/agent1"
    }
    check "capReclaimAgent reclaims both active leases (.bench + gpu:0), scrubs GPU (3 -> 4), & deactivates bench"
      (crashRes.ok && findFieldVal crashRes "reclaimed_count" == some "2" &&
       findFieldVal crashRes "bench_active" == some "false" &&
       crashRes.payload.items.any (·.contains "vram_epoch=4"))
    let ownerGpuAfterCrash ← srv.dispatch { requestId := 29, authToken? := some adminTok, op := .capGpuCheck 0 }
    check "owner regains exclusive gpu:0 at vram_epoch=4 after crash reclamation"
      (ownerGpuAfterCrash.ok && findFieldVal ownerGpuAfterCrash "vram_epoch" == some "4")

    -- 6. Unread capability mail TTL expiration via capTick -> late capMailClaim refused!
    let expOffer ← srv.dispatch {
      requestId := 30, authToken? := some adminTok
      op := .capMailOffer "bob/agent2" "gpu:0" 5
    }
    let some expMailId := (findFieldVal expOffer "mail_id").bind String.toNat?
      | throw (IO.userError "missing expOffer mail_id")
    check "capMailOffer gpu:0 to bob/agent2 with ttl=5 (vramEpoch 4 -> 5)"
      (expOffer.ok && findFieldVal expOffer "vram_epoch" == some "5")
    let tickRes ← srv.dispatch { requestId := 31, authToken? := some adminTok, op := .capTick 5 }
    check "capTick 5 expires unread in-mail lease and scrubs GPU"
      (tickRes.ok && findFieldVal tickRes "current_tick" == some "5" &&
       findFieldVal tickRes "expired_count" == some "1")
    let lateClaim ← srv.dispatch { requestId := 32, authToken? := some tokA2, op := .capMailClaim expMailId }
    check "late capMailClaim after TTL expiration fails closed" (!lateClaim.ok)

    -- 7. capLeaseRevoke: unauthorized refused; lender succeeds + sends revokeNotice mail + mailbox confinement!
    let revMint ← srv.dispatch {
      requestId := 33, authToken? := some adminTok
      op := .capLeaseMint "alice/agent1" "gpu:0" 10
    }
    let some revLeaseId := (findFieldVal revMint "lease_id").bind String.toNat?
      | throw (IO.userError "missing revLeaseId")
    let badRevoke ← srv.dispatch {
      requestId := 34, authToken? := some tokA2
      op := .capLeaseRevoke revLeaseId "unauthorized steal"
    }
    check "capLeaseRevoke rejects unauthorized third party bob/agent2"
      (!badRevoke.ok && badRevoke.error?.map (·.code) == some .unauthorized)
    let okRevoke ← srv.dispatch {
      requestId := 35, authToken? := some adminTok
      op := .capLeaseRevoke revLeaseId "preempted for urgent proof"
    }
    check "capLeaseRevoke by owner succeeds and emits revokeNotice mail"
      (okRevoke.ok && findFieldVal okRevoke "status" == some "revoked" &&
       (findFieldVal okRevoke "mail_id").isSome)
    -- Mailbox confinement: bob/agent2 REFUSED reading alice/agent1's mailbox!
    let snoopMail ← srv.dispatch {
      requestId := 36, authToken? := some tokA2
      op := .capMailRead (some "alice/agent1") false
    }
    check "capMailRead refuses non-owner reading another agent's mailbox"
      (!snoopMail.ok && snoopMail.error?.map (·.code) == some .unauthorized)
    let aliceMail ← srv.dispatch {
      requestId := 37, authToken? := some tokA1
      op := .capMailRead none false
    }
    check "alice/agent1 capMailRead receives revokeNotice mail"
      (aliceMail.ok && aliceMail.payload.items.any (fun s => s.contains "revoke-notice" && s.contains "preempted for urgent proof"))

    -- 8. Auto-reclamation hook on finishLane: lease core:4 to bob/agent2, finish bench--agent2 -> auto-reclaimed!
    let mintForFinish ← srv.dispatch {
      requestId := 38, authToken? := some adminTok
      op := .capLeaseMint "bob/agent2" "core:4" 25
    }
    check "minted core:4 to bob/agent2 before lane finish" mintForFinish.ok
    let finBob ← srv.dispatch {
      requestId := 39, authToken? := some tokA2
      op := .finishLane "bench--agent2"
    }
    check "finishLane bench--agent2 succeeded" finBob.ok
    let statusAfterFin ← srv.dispatch { requestId := 40, authToken? := some adminTok, op := .capStatus }
    check "finishLane auto-reclaimed bob/agent2's core:4 lease (live_leases=0)"
      (statusAfterFin.ok && findFieldVal statusAfterFin "live_leases" == some "0")

    -- 9. Strict-CSP XSS-escaped `/resources` HTML view & `classifyRoute "/resources"`!
    let resHtml := renderResourcesHtml statusAfterFin
    check "renderResourcesHtml XSS-escapes <script> in mail reason and contains zero raw <script> tags"
      (!resHtml.contains "<script>" && resHtml.contains "&lt;script&gt;alert(&#39;xss&#39;)&lt;/script&gt;" &&
       resHtml.contains "CoreSetCap" && resHtml.contains "GpuExclusiveCap" &&
       resHtml.contains "BenchCap" && resHtml.contains "Capability Mail Queue")
    check "Web.classifyRoute routes /resources and /resources/ to .resources"
      (classifyRoute "/resources" == .resources && classifyRoute "/resources/" == .resources)
    -- Verify nav link to /resources exists in Fronts Dashboard HTML
    let dashWithNav := renderFrontsDashboardHtml [] [] 0 0
    check "renderFrontsDashboardHtml includes /resources navigation link"
      (dashWithNav.contains "<a href=\"/resources\">Resources &amp; Mail</a>")
  finally
    rmDirQuiet tmpRepo

/-! ### Test 13: Phase 4 Self-Hosting Convergence, Dogfooding Import, PQ Milestones, 3B Git-Diet & `/convergence` HTML -/

private def testPhase4DogfoodingAndConvergence : IO Unit := do
  IO.println "13. Phase 4 self-hosting convergence, dogfood import, PQ SLH-DSA milestones, 3B Git-Diet & /convergence HTML..."
  -- 1. Binary EA 13 wire codec roundtrip for ALL 8 new Phase 4 `RpcOp`s (tags 71..78)!
  let p4Ops : List RpcOp := [
    .sipStatus,
    .sipRegister "my-sip" "My SIP Service" "native-bin" "IxOS/.lake/build/bin/ixcc-dev" "UnitCompile",
    .sipVerify "ixcc-dev" (some "PASSED"),
    .milestoneStatus (some "conv"),
    .milestoneSeal "conv" true,
    .milestoneSync 1 (some "/tmp/example/repo.git") true,
    .milestoneVerify 1 (some "/tmp/example/repo.git"),
    .dogfoodImport "conv--agent1" "Dogfood/Sample.lean" "Imported/Sample.lean"
  ]
  check "Phase 4 wire roundtrip tests all 8 new RpcOps (tags 71..78)" (p4Ops.length == 8)
  for op in p4Ops do
    let req : RpcRequest := { requestId := 104, authToken? := none, op }
    let dec ← expectOk "Phase4 RpcOp roundtrip" (RpcRequest.decode req.encode)
    check "EA 13 roundtrip preserves Phase 4 op" (dec == req)

  -- Verify closed-registry REPL parser for all 8 Phase 4 commands!
  check "Repl parseServerConsoleOp parses all 8 Phase 4 commands accurately"
    ((parseServerConsoleOp .sipStatus []).toOption == some .sipStatus &&
     (parseServerConsoleOp .sipRegister ["demo-sip", "native-bin", "bin/demo", "Main", "Demo", "Service"]).toOption ==
       some (.sipRegister "demo-sip" "Demo Service" "native-bin" "bin/demo" "Main") &&
     (parseServerConsoleOp .sipVerify ["ixcc-dev", "--expect", "OK"]).toOption ==
       some (.sipVerify "ixcc-dev" (some "OK")) &&
     (parseServerConsoleOp .milestoneStatus ["--front", "conv"]).toOption ==
       some (.milestoneStatus (some "conv")) &&
     (parseServerConsoleOp .milestoneSeal ["conv"]).toOption ==
       some (.milestoneSeal "conv" true) &&
     (parseServerConsoleOp .milestoneSeal ["conv", "--allow-wip"]).toOption ==
       some (.milestoneSeal "conv" false) &&
     (parseServerConsoleOp .milestoneSync ["1", "--git-dir", "/tmp/g.git", "--no-cache"]).toOption ==
       some (.milestoneSync 1 (some "/tmp/g.git") false) &&
     (parseServerConsoleOp .milestoneVerify ["1", "--git-dir", "/tmp/g.git"]).toOption ==
       some (.milestoneVerify 1 (some "/tmp/g.git")) &&
     (parseServerConsoleOp .dogfoodImport ["l1", "A.lean", "B.lean"]).toOption ==
       some (.dogfoodImport "l1" "A.lean" "B.lean"))

  let ixccDevPath? ← findOptionalBin [
    System.FilePath.mk "IxOS/.lake/build/bin/ixcc-dev",
    System.FilePath.mk "../IxOS/.lake/build/bin/ixcc-dev"
  ]
  let frontendPath? ← findOptionalBin [
    System.FilePath.mk "IxOS/.lake/build/bin/lean-frontend-native",
    System.FilePath.mk "../IxOS/.lake/build/bin/lean-frontend-native"
  ]
  let ixosdPath? ← findOptionalBin [
    System.FilePath.mk "IxOS/.lake/build/bin/ixosd-native",
    System.FilePath.mk "../IxOS/.lake/build/bin/ixosd-native"
  ]
  let ixosctlPath? ← findOptionalBin [
    System.FilePath.mk "IxOS/.lake/build/bin/ixosctl",
    System.FilePath.mk "../IxOS/.lake/build/bin/ixosctl"
  ]

  let tmpRepo ← mkTempDir "phase4-convergence"
  try
    -- Create a real confined dogfooding source file + a local native-bin fallback inside tmpRepo
    IO.FS.createDirAll (tmpRepo / "Dogfood")
    let sampleSrc := "def dogfoodVal : Nat := 42\ntheorem dogfood_eq : dogfoodVal = 42 := Eq.refl 42\n"
    IO.FS.writeFile (tmpRepo / "Dogfood" / "Sample.lean") sampleSrc
    IO.FS.createDirAll (tmpRepo / "bin")
    IO.FS.writeBinFile (tmpRepo / "bin" / "local-native-bin")
      (ByteArray.mk (#[0x7f, 0x45, 0x4c, 0x46] ++ Array.replicate 128 0x55))

    let srv ← expectOk "ServerHandle.init (Phase 4)"
      (← ServerHandle.init tmpRepo none none ixccDevPath? frontendPath? none ixosdPath? ixosctlPath?)
    let adminTok ← srv.adminToken

    -- Setup Fronts & disjoint agents
    let fConv ← srv.dispatch { requestId := 1, authToken? := some adminTok,
                               op := .frontCreate "conv" "alice" "Phase 4 convergence & milestones" none }
    let fWip ← srv.dispatch { requestId := 2, authToken? := some adminTok,
                              op := .frontCreate "wip-sorry" "bob" "WIP front containing sorry" none }
    let rA1 ← srv.dispatch { requestId := 3, authToken? := some adminTok,
                             op := .frontAgentRegister "conv" "agent1" "alice" "dogfood importer" }
    let rA2 ← srv.dispatch { requestId := 4, authToken? := some adminTok,
                             op := .frontAgentRegister "conv" "agent2" "bob" "sibling agent" }
    check "Phase 4 setup: created fronts 'conv', 'wip-sorry' and disjoint agents"
      (fConv.ok && fWip.ok && rA1.ok && rA2.ok)
    let some tokA1 := findFieldVal rA1 "token" | throw (IO.userError "missing alice/agent1 token")

    -- 2. sipStatus + sipRegister (non-owner negative control + owner positive + duplicate negative)
    let st0 ← srv.dispatch { requestId := 5, authToken? := some tokA1, op := .sipStatus }
    check "sipStatus returns default 6-service convergence catalog to team members"
      (st0.ok && findFieldVal st0 "total_services" == some "6" &&
       findFieldVal st0 "native_verified" == some "0")

    let badReg ← srv.dispatch {
      requestId := 6, authToken? := some tokA1
      op := .sipRegister "rogue-svc" "Rogue" "native-bin" "bin/local-native-bin" "Main"
    }
    check "sipRegister rejects non-owner with unauthorized"
      (!badReg.ok && badReg.error?.map (·.code) == some .unauthorized)

    let okReg ← srv.dispatch {
      requestId := 7, authToken? := some adminTok
      op := .sipRegister "local-elf" "Local <script>alert('sip')</script> ELF"
        "native-bin" "bin/local-native-bin" "Main"
    }
    check "sipRegister by owner registers new service"
      (okReg.ok && findFieldVal okReg "service_id" == some "local-elf" &&
       findFieldVal okReg "stage" == some "host-lean")

    let dupReg ← srv.dispatch {
      requestId := 8, authToken? := some adminTok
      op := .sipRegister "local-elf" "Dup" "native-bin" "bin/local-native-bin" "Main"
    }
    check "sipRegister rejects duplicate serviceId" (!dupReg.ok)

    -- 3. sipVerify: non-owner refused, host-bin refused, real native-bin verified & promoted!
    let badVer ← srv.dispatch { requestId := 9, authToken? := some tokA1, op := .sipVerify "local-elf" none }
    check "sipVerify rejects non-owner with unauthorized"
      (!badVer.ok && badVer.error?.map (·.code) == some .unauthorized)

    let hostBinVer ← srv.dispatch { requestId := 10, authToken? := some adminTok, op := .sipVerify "ixde-server" none }
    check "sipVerify fails closed on host-bin stage service 'ixde-server'"
      (!hostBinVer.ok && hostBinVer.error?.map (·.code) == some .policyFailed)

    let localVer ← srv.dispatch { requestId := 11, authToken? := some adminTok, op := .sipVerify "local-elf" none }
    check "sipVerify promotes local-elf native-bin to native-ixosd-verified (64/64 slabs, runs=1)"
      (localVer.ok && findFieldVal localVer "stage" == some "native-ixosd-verified" &&
       findFieldVal localVer "slabs_free" == some "64" &&
       findFieldVal localVer "slabs_total" == some "64" &&
       findFieldVal localVer "verified_runs" == some "1" &&
       findFieldVal localVer "artifact_bytes" == some "132")

    if ixccDevPath?.isSome then
      let realBinVer ← srv.dispatch { requestId := 12, authToken? := some adminTok, op := .sipVerify "ixcc-dev" none }
      check "sipVerify promotes real built IxOS native binary 'ixcc-dev' to native-ixosd-verified"
        (realBinVer.ok && findFieldVal realBinVer "stage" == some "native-ixosd-verified" &&
         findFieldVal realBinVer "slabs_free" == some "64" &&
         ((findFieldVal realBinVer "artifact_bytes").bind String.toNat?).getD 0 > 0)

    -- 4. dogfoodImport: confined positive + `..` traversal negative + sibling lane isolation negative!
    let impOk ← srv.dispatch {
      requestId := 13, authToken? := some tokA1
      op := .dogfoodImport "conv--agent1" "Dogfood/Sample.lean" "Imported/Sample.lean"
    }
    let readBack ← srv.dispatch {
      requestId := 14, authToken? := some tokA1
      op := .readFile "conv--agent1" "Imported/Sample.lean"
    }
    check "dogfoodImport copies confined repo source into agent's own lane with exact B2M16 digest"
      (impOk.ok && impOk.persisted && readBack.ok && readBack.payload.summary == sampleSrc &&
       findFieldVal impOk "digest" == some (hexOfBytes (Address.b2m16Pure sampleSrc.toUTF8).hash))

    let impTrav ← srv.dispatch {
      requestId := 15, authToken? := some tokA1
      op := .dogfoodImport "conv--agent1" "../etc/passwd" "Imported/Bad.lean"
    }
    check "dogfoodImport rejects '..' path traversal with pathConfinementViolation"
      (!impTrav.ok && impTrav.error?.map (·.code) == some .pathConfinementViolation)

    let impSib ← srv.dispatch {
      requestId := 16, authToken? := some tokA1
      op := .dogfoodImport "conv--agent2" "Dogfood/Sample.lean" "Imported/Sample.lean"
    }
    check "dogfoodImport enforces strict sibling-lane isolation (unauthorized)"
      (!impSib.ok && impSib.error?.map (·.code) == some .unauthorized)

    -- 5. milestoneSeal negative & positive controls!
    let defBase := "(def msBase () : Nat 42)"
    let thmClean := "(theorem ms_base_eq () : (Eq msBase 42) (form Core.by (seq (form Tactic.rfl))))"
    let thmSorry := "(theorem ms_sorry () : (Eq msBase 99) (form Core.by (seq (form Tactic.sorry))))"
    let _ ← srv.dispatch { requestId := 17, authToken? := some adminTok, op := .storePutDecl "conv" defBase "add msBase" }
    let _ ← srv.dispatch { requestId := 18, authToken? := some adminTok, op := .storePutDecl "conv" thmClean "add clean thm" }
    let _ ← srv.dispatch { requestId := 19, authToken? := some adminTok, op := .storePutDecl "wip-sorry" defBase "add msBase" }
    let _ ← srv.dispatch { requestId := 20, authToken? := some adminTok, op := .storePutDecl "wip-sorry" thmSorry "add sorry thm" }

    -- Negative control 1: non-owner rejected!
    let badSealAuth ← srv.dispatch { requestId := 21, authToken? := some tokA1, op := .milestoneSeal "conv" true }
    check "milestoneSeal rejects non-owner with unauthorized"
      (!badSealAuth.ok && badSealAuth.error?.map (·.code) == some .unauthorized)

    -- Negative control 2: Front with `sorry` rejected when requireCleanSpecs = true!
    let badSealSorry ← srv.dispatch { requestId := 22, authToken? := some adminTok, op := .milestoneSeal "wip-sorry" true }
    check "milestoneSeal rejects Front containing sorry when requireCleanSpecs=true"
      (!badSealSorry.ok && badSealSorry.error?.map (·.code) == some .policyFailed)

    -- Positive control 1: Clean Front seals cleanly with real PQ SLH-DSA IxNS epoch=1, F8 03 (330 B), & < 500 KiB CertiWHIR F9 04!
    let seal1 ← srv.dispatch { requestId := 23, authToken? := some adminTok, op := .milestoneSeal "conv" true }
    let whirBytes1 := ((findFieldVal seal1 "whir_envelope_bytes").bind String.toNat?).getD 0
    check "milestoneSeal #1 seals clean Front with PQ SLH-DSA IxNS epoch=1, F8 03 (330B), & <500 KiB CertiWHIR"
      (seal1.ok && seal1.persisted &&
       findFieldVal seal1 "milestone_id" == some "1" &&
       findFieldVal seal1 "epoch_seq" == some "1" &&
       findFieldVal seal1 "decl_count" == some "2" &&
       findFieldVal seal1 "clean_specs_verified" == some "true" &&
       findFieldVal seal1 "host_receipt_bytes" == some "330" &&
       whirBytes1 > 141 && whirBytes1 ≤ 512000)

    -- Positive control 2: Second clean seal advances hash-chained monotonic IxNS epoch=2!
    let defExtra := "(def msExtra () : Nat 7)"
    let _ ← srv.dispatch { requestId := 24, authToken? := some adminTok, op := .storePutDecl "conv" defExtra "add msExtra" }
    let seal2 ← srv.dispatch { requestId := 25, authToken? := some adminTok, op := .milestoneSeal "conv" true }
    check "milestoneSeal #2 advances hash-chained monotonic PQ IxNS epoch=2 (decls=3)"
      (seal2.ok && seal2.persisted &&
       findFieldVal seal2 "milestone_id" == some "2" &&
       findFieldVal seal2 "epoch_seq" == some "2" &&
       findFieldVal seal2 "decl_count" == some "3")

    -- 6. milestoneSync + milestoneVerify: real SHA-256 + reftable Git 3B Git-Diet sync!
    let syncGitDir := (tmpRepo / "git-sync-out" / "repo.git").toString
    let badSyncAuth ← srv.dispatch {
      requestId := 26, authToken? := some tokA1
      op := .milestoneSync 2 (some syncGitDir) true
    }
    check "milestoneSync rejects non-owner with unauthorized"
      (!badSyncAuth.ok && badSyncAuth.error?.map (·.code) == some .unauthorized)

    let syncRes ← srv.dispatch {
      requestId := 27, authToken? := some adminTok
      op := .milestoneSync 2 (some syncGitDir) true
    }
    check "milestoneSync #2 succeeds with SHA-256/reftable, inline CertiWHIR, 152 B IXPT buildCache & git fsck"
      (syncRes.ok && syncRes.persisted &&
       findFieldVal syncRes "object_format" == some "sha256" &&
       findFieldVal syncRes "ref_format" == some "reftable" &&
       findFieldVal syncRes "whir_inlined" == some "true" &&
       findFieldVal syncRes "cache_pointer_bytes" == some "152" &&
       findFieldVal syncRes "fsck_ok" == some "true" &&
       (findFieldVal syncRes "ns_commit_oid").getD "" != "" &&
       (findFieldVal syncRes "rev_commit_oid").getD "" != "" &&
       (findFieldVal syncRes "op_commit_oid").getD "" != "" &&
       (findFieldVal syncRes "cache_addr").getD "" != "")

    -- Independent verification by BOTH owner and delegated worker (team-visible read-only verification)!
    let verOwner ← srv.dispatch {
      requestId := 28, authToken? := some adminTok
      op := .milestoneVerify 2 (some syncGitDir)
    }
    let verWorker ← srv.dispatch {
      requestId := 29, authToken? := some tokA1
      op := .milestoneVerify 2 none
    }
    check "milestoneVerify passes git fsck, PQ SLH-DSA sig, inline CertiWHIR & streaming B2M16 cache hydration"
      (verOwner.ok && verWorker.ok &&
       findFieldVal verOwner "epoch_seq" == some "2" &&
       findFieldVal verOwner "fsck_ok" == some "true" &&
       findFieldVal verOwner "pq_sig_verified" == some "true" &&
       findFieldVal verOwner "whir_verified" == some "true" &&
       findFieldVal verOwner "whir_inlined" == some "true" &&
       findFieldVal verOwner "cache_hydrated" == some "true" &&
       findFieldVal verWorker "pq_sig_verified" == some "true" &&
       findFieldVal verWorker "cache_hydrated" == some "true")

    -- 7. Strict-CSP XSS-escaped `/convergence` HTML view & `Web.classifyRoute "/convergence"`!
    let sipSt ← srv.dispatch { requestId := 30, authToken? := some tokA1, op := .sipStatus }
    let msSt ← srv.dispatch { requestId := 31, authToken? := some tokA1, op := .milestoneStatus none }
    check "milestoneStatus reports milestone_count=2, latest_epoch=2, git_synced_count=1, notary_ready=true"
      (msSt.ok && findFieldVal msSt "milestone_count" == some "2" &&
       findFieldVal msSt "latest_epoch" == some "2" &&
       findFieldVal msSt "git_synced_count" == some "1" &&
       findFieldVal msSt "notary_ready" == some "true")

    let convHtml := renderConvergenceHtml sipSt msSt
    check "renderConvergenceHtml XSS-escapes <script> in service displayName and renders tables cleanly"
      (!convHtml.contains "<script>" &&
       convHtml.contains "&lt;script&gt;alert(&#39;sip&#39;)&lt;/script&gt;" &&
       convHtml.contains "Self-Hosting Convergence" &&
       convHtml.contains "Certified Milestones" &&
       convHtml.contains "native-ixosd-verified" &&
       convHtml.contains "SLH-DSA ready")
    check "Web.classifyRoute routes /convergence and /convergence/ to .convergence"
      (classifyRoute "/convergence" == .convergence && classifyRoute "/convergence/" == .convergence)
    let dashNav := renderFrontsDashboardHtml [] [] 0 0
    check "renderFrontsDashboardHtml includes /convergence navigation link"
      (dashNav.contains "<a href=\"/convergence\">Convergence &amp; Milestones</a>")
  finally
    rmDirQuiet tmpRepo

def runAll : IO Unit := do
  IO.println "=== IxDE 0.7 Gate G2 + Phase 1/2/3/4 (`ixde-server` + Fronts + Approvals + SpecAudit + ResourceMail + Convergence/Milestones) Test Suite ==="
  testProtoAndIxonRendering
  testWarmEnvCacheAndOverlay
  testDualFrontendVerifyElabV2
  testProofOpsAndWarmSession
  testNearestSorriesAndIsolatedBaseline
  testGoalsDelegationAndInbox
  testJournalCrashRecovery
  testPathAndSymlinkConfinement
  testUnixSocketAndFdHygiene
  testPhase1FrontsStoreAndIsolation
  testPhase2ApprovalsSpecAuditAndHtml
  testPhase3ResourceCapsAndMail
  testPhase4DogfoodingAndConvergence
  IO.println "=== ALL 13 GATE G2 + PHASE 1/2/3/4 TESTS PASSED (ZERO JSON, STANDARD AXIOMS ONLY) ==="

end IxDETests.ServerTest

def main : IO Unit :=
  IxDETests.ServerTest.runAll
