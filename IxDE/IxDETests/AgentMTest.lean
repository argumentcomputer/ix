import Lean
import IxDE.AgentM
import IxDE.Infra

/-!
# `IxDETests.AgentMTest` — Gate G4 Axiom Fences & `D02`/`D07`/`D08` Negative-Control Suite

1. **Kernel-Checked Axiom Fences (`#guard_msgs in #print axioms`):**
   Locks every headline theorem across `IxDE.AgentM.{Core,Meter,Grant,Turn,Episode,Boundary}`
   and `IxDE.Infra.{Spec,Policy,Machine,Proof}` to standard Lean axioms only (subset of
   `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero `Lean.ofReduceBool`).
2. **Executable `D02`/`D07`/`D08` Negative-Control & Integration Runner (`ixde-agentm-test`):**
   - `AgentM.Core`: `GasBound`, `interpMetered_eq`, `drive`/`driveO`, 6-level spawn spectrum (`L0`–`L4⁻`),
     `E9 0D` `StoredPlanRecord` binary codec roundtrip & tamper rejection.
   - `Grant` & `Meter`: 17-axis lattice `Le`, `SpawnDerived` child escalation refusal, retired token
     `LANE_CLOSED` write refusal + `status` allowance, lane-subtree outside refusal, per-origin
     commutative inbox, 12-D `Meter` disjoint invariant, and `Stop` succeeding at `0` budget /
     `100,000`-message inbox flood.
   - `Turn`, `Episode`, `CommandReceipt`, `Bridge`: `Turn.resume` crash replay (budget never resets),
     `Episode.check` tamper rejection, `E9 0B` `EventsLogEnvelope` ordered `B2M16` chain tamper
     rejection, duplicate ordinal with mutated source bytes refused, `IxOS.Agent` `capMask = 0`
     bridge, `GuardrailReceiptV2` `u64` spend > `$655.35` gate.
   - `Boundary` (`E0`, `AMSD4`, `AMSD4C1`): crash simulation at every `PendingBoundary` phase,
     unsigned/wrong-effect PQ `OperatorResolutionEvidence` refused, `AMSD4` unescalated touch to
     `flake.nix`, `Cargo.toml`, `docs/claims.md` refused, human-only landing authority, `AMSD4C1`
     cost regression gate.
   - `IxDE.Infra`: `E9 1F..23` canonical binary codec roundtrips & `0xFF.*`/trailing-byte rejection,
     `CUE` semilattice `⊥` conflict detection, Cedar policy forbidding port 22 / unencrypted EBS /
     infinite lease / unapproved family / unapproved `.orphan` / mutable Git Object Lock, all 4
     interpreters (`dryRunPlan`, `costBound`, `awsLive`, `mockCloud`), crash mid-`CreateFleet`
     recovery (< 8 h AND > 8 h `ClientToken` expiry via `tag:ixde:LeaseId`, zero duplicate launches!),
     `IdempotentParameterMismatch`, Spot 2-min reclaim, S3 `412`, reverse `undo` saga, EC2 60 s-min
     + stopped EBS billing, ESR stabilization, and `Stop` lane terminating a live GPU box at `0`
     remaining cloud budget!
-/

set_option autoImplicit false

open IxDE.AgentM
open IxDE.AgentM.Wire
open IxDE.AgentM.AgentM
open IxDE.AgentM.Turn
open IxDE.AgentM.Boundary
open IxDE.Infra
open IxDE.Infra.Aws
open IxDE.Infra.Aws.Xml
open IxDE.Infra.Aws.CeDecode

/-! ## 1. Standard-Axiom Fences (`#guard_msgs in #print axioms`) -/

section AxiomFences

/--
info: 'IxDE.AgentM.AgentM.Runs.gas_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.AgentM.AgentM.Runs.gas_le

/--
info: 'IxDE.AgentM.AgentM.interpMetered_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.AgentM.AgentM.interpMetered_eq

/--
info: 'IxDE.AgentM.AgentM.interpOracle_driveO' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.AgentM.AgentM.interpOracle_driveO

/--
info: 'IxDE.AgentM.AgentM.driveO_gas' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.AgentM.AgentM.driveO_gas

/--
info: 'IxDE.AgentM.AgentM.mrecF_gas' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.AgentM.AgentM.mrecF_gas

/--
info: 'IxDE.AgentM.AgentM.spawnCount_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.AgentM.AgentM.spawnCount_le

/--
info: 'IxDE.AgentM.AgentM.CombPlan.gas_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.AgentM.AgentM.CombPlan.gas_sound

/--
info: 'IxDE.AgentM.AgentM.store_spawn_conserves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.AgentM.AgentM.store_spawn_conserves

/--
info: 'IxDE.AgentM.AgentM.runMeteredLogged_cost_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.AgentM.AgentM.runMeteredLogged_cost_le

/--
info: 'IxDE.AgentM.Meter.le_antisymm' does not depend on any axioms
-/
#guard_msgs in
#print axioms IxDE.AgentM.Meter.le_antisymm

/--
info: 'IxDE.AgentM.BudgetAccount.stopLane_never_blocked' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms IxDE.AgentM.BudgetAccount.stopLane_never_blocked

/--
info: 'IxDE.AgentM.BudgetAccount.reserve_preserves_wf' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms IxDE.AgentM.BudgetAccount.reserve_preserves_wf

/--
info: 'IxDE.AgentM.Grant.le_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.AgentM.Grant.le_antisymm

/--
info: 'IxDE.AgentM.Grant.deriveSpawnChild_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.AgentM.Grant.deriveSpawnChild_sound

/--
info: 'IxDE.AgentM.InboxCursorState.applySelection_commutes_of_distinct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.AgentM.InboxCursorState.applySelection_commutes_of_distinct

/--
info: 'IxDE.AgentM.retired_token_refuses_write' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.AgentM.retired_token_refuses_write

/--
info: 'IxDE.AgentM.Turn.replay_adequate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.AgentM.Turn.replay_adequate

/--
info: 'IxDE.AgentM.Turn.resume_append' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms IxDE.AgentM.Turn.resume_append

/--
info: 'IxDE.AgentM.Turn.meter12_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.AgentM.Turn.meter12_append

/--
info: 'IxDE.AgentM.Episode.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.AgentM.Episode.check_sound

/--
info: 'IxDE.AgentM.CommandLedger.submit_rejects_mutated_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.AgentM.CommandLedger.submit_rejects_mutated_duplicate

/--
info: 'IxDE.AgentM.Boundary.finalBoundary_requires_verified_pq_resolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.AgentM.Boundary.finalBoundary_requires_verified_pq_resolution

/--
info: 'IxDE.AgentM.Boundary.sd4_rejects_unescalated_boundary_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.AgentM.Boundary.sd4_rejects_unescalated_boundary_root

/--
info: 'IxDE.AgentM.Boundary.landing_requires_human_operator' does not depend on any axioms
-/
#guard_msgs in
#print axioms IxDE.AgentM.Boundary.landing_requires_human_operator

/--
info: 'IxDE.AgentM.Boundary.checkCostGate_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.AgentM.Boundary.checkCostGate_ok_iff

/--
info: 'IxDE.Infra.PolicyLattice.meet_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Infra.PolicyLattice.meet_assoc

/--
info: 'IxDE.Infra.PolicyLattice.meet_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Infra.PolicyLattice.meet_comm

/--
info: 'IxDE.Infra.PolicyLattice.meet_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Infra.PolicyLattice.meet_idem

/--
info: 'IxDE.Infra.cedar_forbid_overrides_permit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Infra.cedar_forbid_overrides_permit

/--
info: 'IxDE.Infra.mockCloud_crash_recovery_zero_duplicate_launch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Infra.mockCloud_crash_recovery_zero_duplicate_launch

/--
info: 'IxDE.Infra.reconcile_esr_stabilizes_from_under' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Infra.reconcile_esr_stabilizes_from_under

/--
info: 'IxDE.Infra.stop_lane_terminates_at_zero_cloud_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Infra.stop_lane_terminates_at_zero_cloud_budget

/--
info: 'IxDE.AgentM.Wire.stripE9Header_rejects_dev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.AgentM.Wire.stripE9Header_rejects_dev

/--
info: 'IxDE.AgentM.Grant.toIxOSAgentProfile_zero_ambient' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms IxDE.AgentM.Grant.toIxOSAgentProfile_zero_ambient

/--
info: 'IxDE.AgentM.GuardrailReceiptV2.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.AgentM.GuardrailReceiptV2.check_sound

/--
info: 'IxDE.Infra.synthesizeMinimalIam_no_wildcard_admin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Infra.synthesizeMinimalIam_no_wildcard_admin

/--
info: 'IxDE.Infra.defaultPolicy_forbids_public_ssh_22' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Infra.defaultPolicy_forbids_public_ssh_22

/--
info: 'IxDE.Infra.defaultPolicy_forbids_unencrypted_ebs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Infra.defaultPolicy_forbids_unencrypted_ebs

/--
info: 'IxDE.Infra.defaultPolicy_forbids_infinite_lease' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Infra.defaultPolicy_forbids_infinite_lease

/--
info: 'IxDE.Infra.defaultPolicy_forbids_unapproved_family' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Infra.defaultPolicy_forbids_unapproved_family

/--
info: 'IxDE.Infra.mockCloud_idempotent_mismatch_no_launch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Infra.mockCloud_idempotent_mismatch_no_launch

/--
info: 'IxDE.Infra.mockCloud_s3_412_no_overwrite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Infra.mockCloud_s3_412_no_overwrite

/--
info: 'IxDE.Infra.ec2RunningCents_min_60s' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Infra.ec2RunningCents_min_60s

/--
info: 'IxDE.Infra.ebsStoppedCents_positive_while_stopped' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Infra.ebsStoppedCents_positive_while_stopped

/--
info: 'IxDE.Infra.ec2RunningCents_saturates_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Infra.ec2RunningCents_saturates_no_wrap

/--
info: 'IxDE.Infra.infraReceipt_drift_saturates_and_flags' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Infra.infraReceipt_drift_saturates_and_flags

/--
info: 'IxDE.Infra.defaultPolicy_forbids_unencrypted_storage_with_fleet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Infra.defaultPolicy_forbids_unencrypted_storage_with_fleet

/--
info: 'IxDE.Infra.defaultPolicy_forbids_unapproved_storage_region_with_fleet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Infra.defaultPolicy_forbids_unapproved_storage_region_with_fleet

/--
info: 'IxDE.Infra.defaultPolicy_forbids_provision_stop_lane_spoof' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Infra.defaultPolicy_forbids_provision_stop_lane_spoof

/--
info: 'IxDE.Infra.costBoundFleet_rejects_missing_guardrail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Infra.costBoundFleet_rejects_missing_guardrail

/--
info: 'IxDE.Infra.costBoundFleet_requires_verified_guardrail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.Infra.costBoundFleet_requires_verified_guardrail

-- Compile-time Zero-JSON import fence across ALL IxDE.AgentM & IxDE.Infra (incl. IxDE.Infra.Aws)!
open Lean in
run_meta do
  let env ← getEnv
  let mods := env.header.moduleNames.filter fun m =>
    `IxDE.AgentM == m || (`IxDE.AgentM).isPrefixOf m ||
    `IxDE.Infra == m || (`IxDE.Infra).isPrefixOf m
  if mods.size < 16 then
    throwError m!"AgentMTest zero-JSON fence: expected >= 16 AgentM+Infra modules, got {mods.size}"
  for modName in mods do
    let some idx := env.getModuleIdx? modName
      | throwError m!"AgentMTest: missing module index for {modName}"
    let some mdata := env.header.moduleData[idx]?
      | throwError m!"AgentMTest: missing module data for {modName}"
    for imp in mdata.imports do
      if `Lean.Data.Json == imp.module || (`Lean.Data.Json).isPrefixOf imp.module then
        throwError m!"AgentMTest zero-JSON fence: forbidden JSON import `{imp.module}` in `{modName}`"

end AxiomFences

/-! ## 2. Executable Negative-Control & Integration Test Suite -/

private instance {ε α : Type} [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error e1, .error e2 => e1 == e2
    | _, _ => false

private def check (label : String) (ok : Bool) : IO Unit := do
  if !ok then
    throw <| IO.userError s!"FAIL: {label}"
  IO.println s!"  [PASS] {label}"

private def mkAddr (tag : String) : Address :=
  Address.b2m16Pure tag.toUTF8

/-- Deterministic mock PQ verifier for executable tests: accepts iff `sigBytes == payloadAddr.hash`. -/
private def mockVerifyPq : PqVerifier :=
  fun _ _ payloadAddr sigBytes => sigBytes == payloadAddr.hash

private inductive DemoOp where
  | readFile (path : String)
  | checkProof (decl : String)
  deriving BEq, DecidableEq, Repr

private def demoSig : Sig where
  Op := DemoOp
  Res := fun
    | .readFile _ => String
    | .checkProof _ => Bool

private instance : DecidableEq demoSig.Op :=
  inferInstanceAs (DecidableEq DemoOp)

private def demoCost : demoSig.Op → Nat
  | .readFile _ => 2
  | .checkProof _ => 5

private def testAgentMCore : IO Unit := do
  IO.println "1. AgentM.Core (ITree, GasBound, interpMetered, driveO, 6-level spawn, E9 0D)..."
  let plan : AgentM demoSig Bool := do
    let _ ← AgentM.trigger (S := demoSig) (DemoOp.readFile "IxDE/AgentM/Core.lean")
    let ok ← AgentM.trigger (S := demoSig) (DemoOp.checkProof "Runs.gas_le")
    pure ok
  let env : ∀ o : demoSig.Op, demoSig.Res o := fun
    | .readFile _ => "contents"
    | .checkProof _ => true
  let unmetered : Bool := plan.interp (m := Id) (fun o => pure (env o))
  let meteredOk : Option Bool := plan.interpMetered (m := Id) (fun o => pure (env o)) demoCost 7
  let meteredOog : Option Bool := plan.interpMetered (m := Id) (fun o => pure (env o)) demoCost 6
  check "interpMetered matches interp at exact certified gas (7)" (meteredOk == some unmetered)
  check "interpMetered fails closed below certified gas (6)" (meteredOog == none)

  -- D08 negative control: fork-bomb / fuel exhaustion in L3 CombPlan & L4- metered fallback
  let comb : CombPlan (SpawnSig String Unit) demoSig :=
    .repeatN 3 (.seq (.tool (.readFile "a")) (.spawn { template := "worker", prompt := "prove" }))
  let childBound : (SpawnSig String Unit).Op → Nat := fun _ => 5
  check "L3 CombPlan static gas computed without proof search" (comb.gas childBound demoCost == 27)
  let uncertRes := runMeteredLogged env demoCost plan 4 []
  check "L4- uncertified fallback halts when gas runs out (4 < 7)"
    (uncertRes.1 == none && traceCost demoCost uncertRes.2 ≤ 4)

  -- E9 0D StoredPlanRecord binary roundtrip + tamper / trailing-byte rejection
  let sp : StoredPlanRecord := {
    planName := "ixde.g4.cert.plan"
    spawnLevel := .l4StoredPlan
    certifiedGasBound := 42
    envRoot := mkAddr "env-root-v6"
    programAddr := mkAddr "prog-addr"
    grantAddr := mkAddr "grant-addr"
  }
  let enc := sp.encode
  check "E9 0D StoredPlanRecord header [E9, 0D, 00, 06]"
    (enc.size ≥ 4 && enc[0]! == 0xE9 && enc[1]! == 0x0D && enc[2]! == 0x00 && enc[3]! == 0x06)
  check "E9 0D StoredPlanRecord binary roundtrip" (StoredPlanRecord.decode enc == .ok sp)
  check "E9 0D StoredPlanRecord rejects trailing byte" ((StoredPlanRecord.decode (enc.push 0xAA)).isOk == false)
  let devEnc := ByteArray.mk (#[0xE9, 0x0D, 0xFF, 0x06] ++ (enc.extract 4 enc.size).data)
  check "E9 0D StoredPlanRecord rejects 0xFF.* dev version" ((StoredPlanRecord.decode devEnc).isOk == false)

private def testGrantMeterAndInbox : IO Unit := do
  IO.println "2. Grant (17-axis, SpawnDerived, LANE_CLOSED, inbox) & 12-D Meter + Stop Lane..."
  let parentDid := "did:ixde:parent-01"
  let childDid := "did:ixde:child-01"
  let parentBudget : Meter := {
    localOps := 100, kernelTicks := 1000000, checkedBytes := 1048576,
    projectionCpuMillis := 60000, projectionWallMillis := 60000, projectionPeakRssBytes := 4294967296,
    inputTokens := 100000, outputTokens := 20000, cloudCents := 50000,
    externalReserved := 20, externalSettled := 20, spawnedChildGrants := 4
  }
  let parentGrant : Grant := {
    localOps := [.read, .write, .edit]
    readRoots := [ProjectPath.ofSlash "IxDE"]
    writeRoots := [ProjectPath.ofSlash "IxDE/IxDE"]
    computeClasses := [.verifyElabV2, .ixccIncremental]
    projectionClasses := [.readOnly]
    buildTargets := ["ixde-agentm-test"]
    humanAsk := true
    providersModels := [{ provider := "anthropic", model := "claude-4", maxTokens := 8192 }]
    networkClass := .controlled
    resourceBudget := parentBudget
    signingSlots := [
      { purpose := .identityAcceptance, actorDid := parentDid },
      { purpose := .turnProvenance, actorDid := parentDid },
      { purpose := .gitCommitProvenance, actorDid := parentDid },
      { purpose := .messageAuthorship, actorDid := parentDid },
      { purpose := .spawnIdentity, actorDid := parentDid },
      { purpose := .wikiAuthorship, actorDid := parentDid }
    ]
    communicationEndpoints := ["inbox:self"]
    wikiRead := true
  }

  -- Valid SpawnDerived child
  let childBudget : Meter := { parentBudget with cloudCents := 10000, spawnedChildGrants := 2 }
  let childRes := Grant.deriveSpawnChild parentGrant parentDid childDid "parent:return" childBudget
  check "SpawnDerived succeeds with strictly attenuated child budget" childRes.isOk
  let some childGrant := childRes.toOption | throw (IO.userError "expected valid child grant")
  check "SpawnDerived child does NOT inherit wikiAuthorship signing slot"
    (!childGrant.allowsSigning .wikiAuthorship childDid)

  -- D07 negative controls: child grant escalation attempts
  let badFuelBudget := { parentBudget with spawnedChildGrants := 4 }
  check "D07: SpawnDerived refuses non-decreasing spawnedChildGrants (4 vs 4)"
    ((Grant.deriveSpawnChild parentGrant parentDid childDid "parent:return" badFuelBudget).isOk == false)
  let badCloudBudget := { parentBudget with cloudCents := 60000, spawnedChildGrants := 1 }
  check "D07: SpawnDerived refuses child cloudCents escalation (60000 > 50000)"
    ((Grant.deriveSpawnChild parentGrant parentDid childDid "parent:return" badCloudBudget).isOk == false)
  check "D07: SpawnDerived refuses identical parent/child DID"
    ((Grant.deriveSpawnChild parentGrant parentDid parentDid "parent:return" childBudget).isOk == false)
  let escalatedGrant := { childGrant with writeRoots := [ProjectPath.root] }
  check "D07: Grant.leB refuses child write-root escalation to project root"
    (escalatedGrant.leB parentGrant == false)

  -- Lane-subtree authority & retired token LANE_CLOSED write refusal
  let tok : DelegatedLaneToken := {
    tokenId := mkAddr "lane-tok-1"
    laneRoot := ⟨["main", "g4"]⟩
    grant := parentGrant
    status := .active
  }
  check "lane-subtree allows write inside delegated subtree"
    (checkLaneAction tok (.writeLane ⟨["main", "g4", "worker-1"]⟩) == .ok ())
  check "D07: lane-subtree refuses write outside subtree"
    (checkLaneAction tok (.writeLane ⟨["main", "g0"]⟩) == .error .outsideSubtree)
  check "D07: lane-subtree refuses child grant escalation"
    (checkLaneAction tok (.delegateChild ⟨["main", "g4", "sub"]⟩ escalatedGrant) == .error .grantEscalation)
  let retiredTok := tok.retire
  check "D07: retired token refuses write with LANE_CLOSED"
    (checkLaneAction retiredTok (.writeLane ⟨["main", "g4", "worker-1"]⟩) == .error .laneClosed)
  check "D07: retired token refuses delegation with LANE_CLOSED"
    (checkLaneAction retiredTok (.delegateChild ⟨["main", "g4", "sub"]⟩ childGrant) == .error .laneClosed)
  check "retired token still allows read-only status"
    (checkLaneAction retiredTok .status == .ok ())

  -- Per-origin commutative inbox
  let selA : InboxQueueSelection := {
    origin := ⟨"did:ixde:alice"⟩, previousCursor := none,
    selectedHead := some (mkAddr "msg-a-1"), messageAddrs := [mkAddr "msg-a-1"]
  }
  let selB : InboxQueueSelection := {
    origin := ⟨"did:ixde:bob"⟩, previousCursor := none,
    selectedHead := some (mkAddr "msg-b-1"), messageAddrs := [mkAddr "msg-b-1"]
  }
  let sAB := (InboxCursorState.empty.applySelection selA).applySelection selB
  let sBA := (InboxCursorState.empty.applySelection selB).applySelection selA
  check "per-origin inbox selections commute on distinct origins"
    (sAB selA.origin == sBA selA.origin && sAB selB.origin == sBA selB.origin)

  -- 12-D Meter binary roundtrip + disjoint accounting + Stop lane at 0 budget & inbox flood
  check "12-D Meter binary 96-byte roundtrip"
    (Meter.decodeBytes parentBudget.encodeBytes == some (parentBudget, []))
  let exhausted : BudgetAccount := {
    grant := parentBudget, charged := parentBudget,
    reserved := Meter.zero, delegated := Meter.zero, maxInboxDepth := 64
  }
  check "D02: ordinary cloud work refused at 0 remaining cloudCents"
    (exhausted.admitControlOp 0 (.ordinaryWork { cloudCents := 1 }) == false)
  check "D02: ordinary work refused under 100,000-message inbox flood"
    ((BudgetAccount.init parentBudget 64).admitControlOp 100000 (.ordinaryWork { localOps := 1 }) == false)
  check "D02: Stop lane SUCCEEDS at 0 budget AND 100,000-message inbox flood!"
    (exhausted.admitControlOp 100000 .stop &&
     exhausted.admitControlOp 100000 .recordFailure &&
     exhausted.admitControlOp 100000 .settlePending &&
     exhausted.admitControlOp 100000 .emergencyTerminateInfra)

  -- IxOS.Agent & GuardrailGate bridges
  let ixosProf := parentGrant.toIxOSAgentProfile { reqChan := 0, respChan := 1 } (some { reqChan := 2, respChan := 3 })
  check "IxOS.Agent bridge enforces capMask = 0" (ixosProf.capMask == 0 && ixosProf.netCap.isSome)
  let noNetGrant := { parentGrant with networkClass := .none }
  check "IxOS.Agent bridge strips NetCap when networkClass = .none"
    ((noNetGrant.toIxOSAgentProfile { reqChan := 0, respChan := 1 } (some { reqChan := 2, respChan := 3 })).netCap == none)
  let intent := mkAddr "user-intent-gpu-fleet"
  let grOk : GuardrailReceiptV2 := {
    intentHash := intent, toolId := 7, spendCents := 120000, maxSpendCents := 250000,
    policyFlags := 1, weightBlobRoot := mkAddr "weights-e9-14", minMargin := 2,
    observedMargin := 10, argsDigest := mkAddr "fleet-args"
  }
  let grOver := { grOk with spendCents := 300000 }
  check "GuardrailReceiptV2 supports u64 spend > $655.35 (120000 <= 250000 cents)"
    (grOk.check intent && !grOk.fitsU16Compat && grOk.digest.hash.size == 64)
  check "D02: GuardrailReceiptV2 rejects spend > maxSpendCents (300000 > 250000)"
    (!grOver.check intent)

private def testTurnEpisodeCommandLedger : IO Unit := do
  IO.println "3. Turn.resume, Episode (E9 0B), & Ordinal CommandReceipt..."
  let plan : AgentM demoSig Bool := do
    let _ ← AgentM.trigger (S := demoSig) (DemoOp.readFile "a.lean")
    let ok ← AgentM.trigger (S := demoSig) (DemoOp.checkProof "thm1")
    pure ok
  let env : ∀ o : demoSig.Op, demoSig.Res o := fun
    | .readFile _ => "src"
    | .checkProof _ => true
  let ev1 : Event demoSig := ⟨DemoOp.readFile "a.lean", "src"⟩
  let ev2 : Event demoSig := ⟨DemoOp.checkProof "thm1", true⟩
  -- Simulate crash after ev1 and resume with ev2
  let afterCrash := Turn.resume plan [ev1]
  let resumed := afterCrash.bind fun u => Turn.resume u [ev2]
  let fullReplay := Turn.resume plan [ev1, ev2]
  let sameRet := match resumed, fullReplay with
    | some (.ret a), some (.ret b) => a == b && a == true
    | _, _ => false
  check "Turn.resume crash-prefix + suffix equals full replay" sameRet
  check "Turn.meter cannot reset across crash boundary"
    (Turn.meter demoCost ⟨[ev1, ev2]⟩ == Turn.meter demoCost ⟨[ev1]⟩ + Turn.meter demoCost ⟨[ev2]⟩)

  let hdr : EpisodeHeader := {
    signatureName := "demoSig", planAddr := mkAddr "plan", grantAddr := mkAddr "grant",
    envRoot := mkAddr "env", budget := 10
  }
  let ep : Episode demoSig Bool := Episode.record (m := Id) hdr demoCost (fun o => pure (env o)) 16 plan
  check "Episode.check accepts genuine recorded episode" (ep.check plan demoCost)
  let tamperedCharge := { ep with charged := 0 }
  check "D02: Episode.check rejects tampered zero charge" (!tamperedCharge.check plan demoCost)
  let tamperedOutcome := { ep with outcome := some false }
  check "D02: Episode.check rejects tampered outcome" (!tamperedOutcome.check plan demoCost)

  -- E9 0B EventsLogEnvelope roundtrip, unique sub-kind 0x20 (P1-4), & order-tamper detection (R8!)
  let e0 : WireEventEntry := { ordinal := 0, opAddr := mkAddr "op0", responseAddr := mkAddr "res0", meterDelta := { localOps := 1 } }
  let e1 : WireEventEntry := { ordinal := 1, opAddr := mkAddr "op1", responseAddr := mkAddr "res1", meterDelta := { kernelTicks := 50 } }
  let logEnv := EventsLogEnvelope.build hdr [e0, e1] { localOps := 1, kernelTicks := 50 }
  let logBytes := logEnv.encode
  check "P1-4: E9 0B EventsLogEnvelope encodes unique sub-kind byte 0x20 at offset 4"
    (logBytes.size ≥ 5 && logBytes[0]! == 0xE9 && logBytes[1]! == 0x0B &&
     logBytes[2]! == 0x00 && logBytes[3]! == 0x06 && logBytes[4]! == EventsLogEnvelope.SUBKIND_EPISODE)
  check "E9 0B EventsLogEnvelope binary roundtrip" (EventsLogEnvelope.decode logBytes == .ok logEnv)
  check "P1-4: E9 0B EventsLogEnvelope fails closed on colliding/unknown sub-kinds (0x01, 0x02, 0x13, 0x40, 0xFF)"
    ([0x01, 0x02, 0x13, 0x40, 0x42, 0xFF].all fun badSk =>
      !(EventsLogEnvelope.decode (logBytes.set! 4 badSk)).isOk)
  let swapped := { logEnv with entries := [e1, e0] }
  check "D02/R8: E9 0B rejects reordered events against ordered B2M16 chainDigest"
    ((EventsLogEnvelope.decode swapped.encode).isOk == false)

  -- Ordinal-addressed CommandReceipt negative controls
  let ledger0 : CommandLedger := { sessionManifestAddr := mkAddr "manifest", commandLimit := 4 }
  let src0 := "check theorem foo".toUTF8
  let .ok (ledger1, rec0) := ledger0.submit 0 src0 (mkAddr "term0") (mkAddr "nf0") { localOps := 1 }
    | throw (IO.userError "expected ordinal 0 submit ok")
  check "CommandLedger idempotently accepts duplicate ordinal 0 with EXACT same source bytes"
    (ledger1.submit 0 src0 (mkAddr "term0") (mkAddr "nf0") { localOps := 1 } == .ok (ledger1, rec0))
  let mutatedSrc0 := "check theorem EVIL".toUTF8
  let dupMutRes := ledger1.submit 0 mutatedSrc0 (mkAddr "term0") (mkAddr "nf0") { localOps := 1 }
  check "D02: CommandLedger REFUSES duplicate ordinal 0 with mutated source bytes"
    (match dupMutRes with | .error (.duplicateOrdinalMutatedSource 0 _ _) => true | _ => false)
  check "D02: CommandLedger refuses out-of-order ordinal (2 before 1)"
    (match ledger1.submit 2 src0 (mkAddr "t") (mkAddr "n") {} with | .error (.outOfOrderOrdinal 1 2) => true | _ => false)

private def testBoundaryAMSD4 : IO Unit := do
  IO.println "4. E0 PendingBoundary, PQ Resolution, AMSD4 & AMSD4C1..."
  let sessAddr := mkAddr "sess-01"
  let specAddr := mkAddr "spec-01"
  let tok := deriveClientToken sessAddr 1 0 specAddr
  check "deterministic B2M16 ClientToken has exact length 64" (tok.length == 64)
  check "ClientToken is deterministic across identical coordinates"
    (tok == deriveClientToken sessAddr 1 0 specAddr)

  let effId := mkAddr "eff-01"
  let pbPrep : PendingBoundary := {
    sessionManifestAddr := sessAddr, expectedPreviousTurnAddr := none, nextSequence := 1,
    opIndex := 0, projectTreeAddr := mkAddr "tree-0", meterBefore := Meter.zero,
    effectId := effId, clientToken := tok, boundaryClass := .infra,
    opAddress := mkAddr "op-create", requestAddress := mkAddr "req-create",
    reservation := { cloudCents := 5000, externalReserved := 1 },
    dispatchState := .prepared, providerRequestId := none
  }
  let pbDisp := { pbPrep with dispatchState := .dispatched (mkAddr "ev-disp"), providerRequestId := some "req-aws-1" }
  let pbResp := { pbDisp with dispatchState := .responseRecorded (mkAddr "resp-1") (mkAddr "ev-resp") }
  let pbUnk := { pbDisp with dispatchState := .outcomeUnknown (mkAddr "ev-unk") }

  let validResNoSig : OperatorResolutionEvidence := {
    effectId := effId, operatorPrincipal := mkAddr "op-human",
    decision := .confirm (mkAddr "resp-op") (mkAddr "ev-op"),
    attestation := { alg := .slhDsaBlake2b256s, signerKeyAddr := mkAddr "pq-key", sigBytes := ByteArray.empty }
  }
  let validRes : OperatorResolutionEvidence := {
    validResNoSig with
    attestation := { validResNoSig.attestation with sigBytes := validResNoSig.signingPayloadAddr.hash }
  }
  let wrongEffectRes : OperatorResolutionEvidence :=
    let base := { validRes with effectId := mkAddr "wrong-eff" }
    { base with attestation := { base.attestation with sigBytes := base.signingPayloadAddr.hash } }
  let resAddrValid := mkAddr "res-valid"
  let resAddrUnsigned := mkAddr "res-unsigned"
  let resAddrWrongEff := mkAddr "res-wrong-eff"
  let loadRes : Address → Option OperatorResolutionEvidence := fun a =>
    if a == resAddrValid then some validRes
    else if a == resAddrUnsigned then some validResNoSig
    else if a == resAddrWrongEff then some wrongEffectRes
    else none
  let pbResolved := { pbUnk with dispatchState := .resolved resAddrValid }
  let pbResolvedBadSig := { pbUnk with dispatchState := .resolved resAddrUnsigned }
  let pbResolvedWrongEff := { pbUnk with dispatchState := .resolved resAddrWrongEff }

  -- Crash recovery at EVERY PendingBoundary phase!
  check "D02: crash at .prepared -> beginDispatch, no finalBoundary"
    (recoveryAction loadRes mockVerifyPq .idempotentByEffectId pbPrep == .beginDispatch &&
     finalBoundary? loadRes mockVerifyPq pbPrep == none)
  check "D02: crash at .dispatched (idempotent) -> retryIdempotent, no finalBoundary"
    (recoveryAction loadRes mockVerifyPq .idempotentByEffectId pbDisp == .retryIdempotent &&
     finalBoundary? loadRes mockVerifyPq pbDisp == none)
  check "D02: crash at .dispatched (unrecoverable) -> markOutcomeUnknown"
    (recoveryAction loadRes mockVerifyPq .none pbDisp == .markOutcomeUnknown)
  check "D02: crash at .responseRecorded -> readyToFinalize with FinalBoundary"
    (recoveryAction loadRes mockVerifyPq .none pbResp == .readyToFinalize &&
     (finalBoundary? loadRes mockVerifyPq pbResp).isSome)
  check "D02: crash at .outcomeUnknown -> awaitOperator, no finalBoundary"
    (recoveryAction loadRes mockVerifyPq .none pbUnk == .awaitOperator &&
     finalBoundary? loadRes mockVerifyPq pbUnk == none)
  check "D02: crash at .resolved (PQ-verified) -> readyToFinalize"
    (transitionAllowed loadRes mockVerifyPq pbUnk pbResolved &&
     recoveryAction loadRes mockVerifyPq .none pbResolved == .readyToFinalize &&
     (finalBoundary? loadRes mockVerifyPq pbResolved).isSome)
  check "D02: unsigned PQ OperatorResolutionEvidence REFUSED"
    (!transitionAllowed loadRes mockVerifyPq pbUnk pbResolvedBadSig &&
     finalBoundary? loadRes mockVerifyPq pbResolvedBadSig == none)
  check "D02: wrong-effect PQ OperatorResolutionEvidence REFUSED"
    (!transitionAllowed loadRes mockVerifyPq pbUnk pbResolvedWrongEff &&
     finalBoundary? loadRes mockVerifyPq pbResolvedWrongEff == none)
  let pbDowngraded := { pbResp with providerRequestId := none }
  check "D02: providerRequestId downgrade refused"
    (!transitionAllowed loadRes mockVerifyPq pbDisp pbDowngraded)

  -- AMSD4 negative controls: flake.nix, Cargo.toml, docs/claims.md
  for boundaryPath in ["flake.nix", "Cargo.toml", "docs/claims.md"] do
    let item : Sd4WorkItem := {
      itemId := "sd4-test", checkTarget := "ixde-agentm-test",
      existingRoots := [ProjectPath.ofSlash boundaryPath], newRoots := [],
      maxFiles := 4, maxBytes := 65536, boundaryEscalated := false,
      task := s!"unescalated edit to {boundaryPath}"
    }
    check s!"D08: AMSD4 refuses unescalated touch to {boundaryPath}"
      (validateSd4WorkItem mockVerifyPq item == .error (.unescalatedBoundaryRoot (ProjectPath.ofSlash boundaryPath)))

  let escBase : Sd4WorkItem := {
    itemId := "sd4-esc", checkTarget := "ixde-agentm-test",
    existingRoots := [ProjectPath.ofSlash "flake.nix"], newRoots := [],
    maxFiles := 4, maxBytes := 65536, boundaryEscalated := true,
    operatorEscalationSig? := none, task := "operator-approved flake update"
  }
  let escSigned := {
    escBase with
    operatorEscalationSig? := some {
      alg := .mlDsa87CoSig, signerKeyAddr := mkAddr "human-key",
      sigBytes := escBase.escalationPayloadAddr.hash
    }
  }
  check "D08: AMSD4 refuses boundaryEscalated=true without PQ signature"
    (validateSd4WorkItem mockVerifyPq escBase == .error .missingOperatorEscalationSignature)
  check "AMSD4 accepts operator-escalated boundary touch with valid PQ signature"
    (validateSd4WorkItem mockVerifyPq escSigned == .ok ())

  -- Human-only landing authority
  let candRev := mkAddr "candidate-rev-1"
  check "D08: agent CANNOT land candidate revision (human-only landing)"
    (checkLandingAuthority mockVerifyPq candRev (.agent "did:ixde:agent-01") ==
      .error (.agentCannotLand "did:ixde:agent-01"))
  let humanSig : PqSignatureAttestation := {
    alg := .slhDsaBlake2b256s, signerKeyAddr := mkAddr "human-key", sigBytes := candRev.hash
  }
  check "PQ-signed human operator CAN land candidate revision"
    (checkLandingAuthority mockVerifyPq candRev (.humanOperator (mkAddr "human") humanSig) == .ok ())

  -- AMSD4C1 cost-regression gate
  let baseCost : CostMetrics := {
    inputTokens := 10000, outputTokens := 2000, wallMillis := 30000,
    peakRssBytes := 4294967296, cloudCents := 500
  }
  check "AMSD4C1 passes flat-or-improving cost metrics"
    (checkCostGate baseCost { baseCost with cloudCents := 450, wallMillis := 25000 } == .ok ())
  check "D08: AMSD4C1 rejects cloudCents cost regression (600 > 500)"
    (checkCostGate baseCost { baseCost with cloudCents := 600 } ==
      .error (.regression .cloudCents 500 600))

private def testInfraFourInterpreters : IO Unit := do
  IO.println "5. IxDE.Infra (E9 1F..23, CUE ⊓, Cedar, dryRun/costBound/awsLive/mockCloud)..."
  let sku : SkuSnapshot := {
    snapshotId := mkAddr "aws-price-2026-12"
    capturedEpochSec := 1798500000
    entries := [
      { region := "us-east-1", instanceFamily := "g7e.24xlarge",
        onDemandCentsHour := 3200, spotMaxCentsHour := 1400, ebsCentsGiBMonth := 8 },
      { region := "us-east-1", instanceFamily := "r8i.4xlarge",
        onDemandCentsHour := 110, spotMaxCentsHour := 45, ebsCentsGiBMonth := 8 }
    ]
    safetyMultiplierBps := 10500
  }
  let costPol : InfraCostPolicy := {
    skuSnapshot := sku
    maxSpendCents := 200000
    maxLeaseSeconds := 14400
    allowedRegions := ["us-east-1", "us-west-2"]
    allowedFamilies := ["g7e.24xlarge", "r8i.4xlarge"]
    requireEncryptedEbs := true
    forbidPublicSsh := true
    requireImdsV2 := true
    requireFiniteLease := true
    idleReapMinutes := 10
  }
  let fleetSpec : InfraFleetSpec := {
    name := "gpu-prover-1"
    region := "us-east-1"
    instanceFamily := "g7e.24xlarge"
    instanceCount := 1
    isSpot := true
    leaseTtlSeconds := 7200
    accessMode := .tailscale (mkAddr "device-cert-ea00")
    imdsV2Required := true
    ebs := { sizeGiB := 512, encrypted := true, kmsKeyId := some "kms/ixde", hourlyCents := 6, deletionPolicy := .delete }
    deletionPolicy := .delete
    orphanApproved := false
    leaseId := "lease-gpu-001"
  }
  let storageSpec : InfraStorageSpec := {
    bucketName := "ixde-store-v10"
    region := "us-east-1"
    prefixPath := "v10/epochs/"
    objectLockEnabled := true
    isMutableGitRefPrefix := false
    cacheTtlDays := 21
    encrypted := true
    requireConditionalWrites := true
    deletionPolicy := .orphan
    orphanApproved := true
  }
  let receipt := InfraReceipt.compute fleetSpec.address fleetSpec.leaseId 3000 3250 ["i-ixde-1"]
  let walSample : InfraWalEntry := {
    planAddr := mkAddr "plan-1", stepIdx := 0,
    clientToken := deriveClientToken (mkAddr "s") 1 0 fleetSpec.address,
    leaseId := fleetSpec.leaseId, specAddr := fleetSpec.address,
    instanceId? := some "i-ixde-1", createdEpochSec := 1000, phase := .adopted "i-ixde-1"
  }

  -- E9 1F..23 binary roundtrips & trailing-byte / dev-version rejection (ZERO JSON!)
  check "E9 1F InfraFleetSpec binary roundtrip" (InfraFleetSpec.decode fleetSpec.encode == .ok fleetSpec)
  check "E9 20 InfraStorageSpec binary roundtrip" (InfraStorageSpec.decode storageSpec.encode == .ok storageSpec)
  check "E9 21 InfraCostPolicy binary roundtrip" (InfraCostPolicy.decode costPol.encode == .ok costPol)
  check "E9 22 InfraReceipt binary roundtrip + >5% drift flagged (833 bps)"
    (InfraReceipt.decode receipt.encode == .ok receipt && receipt.driftFlagged)
  check "E9 23 InfraWalEntry binary roundtrip" (InfraWalEntry.decode walSample.encode == .ok walSample)
  check "E9 1F rejects trailing byte" ((InfraFleetSpec.decode (fleetSpec.encode.push 0x00)).isOk == false)

  -- CUE semilattice meet & ⊥ conflict detection
  let orgPol := PolicyLattice.ofCostPolicy costPol
  let projPol := PolicyLattice.ofCostPolicy { costPol with allowedRegions := ["us-east-1"], maxSpendCents := 100000 }
  let conflictPol := PolicyLattice.ofCostPolicy { costPol with allowedRegions := ["eu-central-1"] }
  check "CUE semilattice meet narrows budget/regions without conflict"
    (orgPol ⊓ projPol != .bot)
  check "CUE semilattice detects ⊥ conflict on disjoint regions"
    (orgPol ⊓ conflictPol == .bot)

  -- Cedar policy negative controls
  let cedarRules := defaultIxdeCedarPolicy costPol
  check "Cedar allows compliant encrypted SSM/Tailscale fleet"
    (cedarEval cedarRules { fleet? := some fleetSpec, estimatedCents := 3000 } == .allow)
  let badSsh := { fleetSpec with accessMode := .sshPublicPort22 }
  check "D02: Cedar FORBIDS public SSH port 22 (0.0.0.0/0)"
    (cedarEval cedarRules { fleet? := some badSsh, estimatedCents := 3000 } != .allow)
  let badEbs := { fleetSpec with ebs := { fleetSpec.ebs with encrypted := false } }
  check "D02: Cedar FORBIDS unencrypted EBS"
    (cedarEval cedarRules { fleet? := some badEbs, estimatedCents := 3000 } != .allow)
  let badInfLease := { fleetSpec with leaseTtlSeconds := 0 }
  check "D02: Cedar FORBIDS infinite lease (leaseTtlSeconds = 0)"
    (cedarEval cedarRules { fleet? := some badInfLease, estimatedCents := 3000 } != .allow)
  let badFamily := { fleetSpec with instanceFamily := "p5en.48xlarge" }
  check "D02: Cedar FORBIDS unapproved instance family"
    (cedarEval cedarRules { fleet? := some badFamily, estimatedCents := 3000 } != .allow)
  let badOrphan := { fleetSpec with deletionPolicy := .orphan, orphanApproved := false }
  check "D02: Cedar FORBIDS unapproved .orphan deletionPolicy"
    (cedarEval cedarRules { fleet? := some badOrphan, estimatedCents := 3000 } != .allow)
  let badGitLock := { storageSpec with isMutableGitRefPrefix := true, objectLockEnabled := true }
  check "D02: Cedar FORBIDS Object Lock on mutable Git ref prefix"
    (cedarEval cedarRules { storage? := some badGitLock, estimatedCents := 0 } != .allow)
  -- P1-10 negative controls: storage violations MUST NOT be masked when fleet is Some!
  let badStorageUnenc := { storageSpec with encrypted := false }
  check "P1-10: Cedar FORBIDS unencrypted storage even when fleet is Some (encrypted)"
    (cedarEval cedarRules { fleet? := some fleetSpec, storage? := some badStorageUnenc, estimatedCents := 3000 } != .allow)
  let badStorageReg := { storageSpec with region := "eu-central-1" }
  check "P1-10: Cedar FORBIDS out-of-region storage even when fleet is Some (approved region)"
    (cedarEval cedarRules { fleet? := some fleetSpec, storage? := some badStorageReg, estimatedCents := 3000 } != .allow)
  -- P2-13 negative control: isStopLane=true CANNOT bypass Cedar on .provision requests!
  check "P2-13: Cedar FORBIDS spoofed isStopLane=true on .provision request (SSH port 22)"
    (cedarEval cedarRules { opKind := .provision, fleet? := some badSsh, estimatedCents := 3000, isStopLane := true } != .allow)
  check "P2-13: Cedar ALLOWS genuine .terminate stop-lane request even over spend cap"
    (cedarEval cedarRules { opKind := .terminate, fleet? := some fleetSpec, estimatedCents := 999999, isStopLane := true } == .allow)

  -- P1-9 negative controls: saturating billing & driftBps (ZERO wraparound!)
  let hugeEc2 := ec2RunningCents UINT64_MAX 7200
  check "P1-9: ec2RunningCents saturates at UINT64_MAX (zero mod-2^64 wrap)"
    (hugeEc2 == UINT64_MAX)
  let hugeEbs := ebsStoppedCents UINT64_MAX 7200
  check "P1-9: ebsStoppedCents saturates at UINT64_MAX (zero mod-2^64 wrap)"
    (hugeEbs == UINT64_MAX)
  check "P1-9: awsLiveTickBilling saturates at UINT64_MAX (zero addition wrap)"
    (awsLiveTickBilling UINT64_MAX UINT64_MAX 7200 true == UINT64_MAX)
  let hugeDrift := InfraReceipt.compute fleetSpec.address fleetSpec.leaseId 1 11068046444225731 ["i-1"]
  check "P1-9: InfraReceipt.driftBps saturates at UINT64_MAX and flags drift (no wrap below 500 bps!)"
    (hugeDrift.driftBps == UINT64_MAX && hugeDrift.driftFlagged)
  let hugeSpec := { fleetSpec with instanceCount := UINT64_MAX }
  check "P1-9: worstCaseFleetCents fails closed (none) on overflow"
    (worstCaseFleetCents sku hugeSpec == none)
  -- Per-region client token distinctness (P1-11 parity)
  let regTokA := deriveRegionClientToken (mkAddr "sess") 1 0 fleetSpec.address "us-east-1"
  let regTokB := deriveRegionClientToken (mkAddr "sess") 1 0 fleetSpec.address "us-west-2"
  check "P1-11: deriveRegionClientToken produces distinct 64-hex tokens per region"
    (regTokA.length == 64 && regTokB.length == 64 && regTokA != regTokB)

  -- Interpreter 1: dryRunPlan
  let tok := deriveClientToken (mkAddr "sess") 1 0 fleetSpec.address
  let (_, drNew) := dryRunPlan sku [] (ensureFleetPlan fleetSpec tok)
  let (_, drExist) := dryRunPlan sku [fleetSpec.leaseId] (ensureFleetPlan fleetSpec tok)
  check "Interpreter 1 (dryRunPlan) plans +create with worst-case cost when missing"
    (drNew.diffs.length == 1 && drNew.totalWorstCaseCents > 0)
  check "Interpreter 1 (dryRunPlan) plans zero cost when lease already exists"
    (drExist.diffs.isEmpty && drExist.totalWorstCaseCents == 0)

  -- Interpreter 2: costBound (P1-10: real verified GuardrailReceiptV2 required!)
  let acct0 := BudgetAccount.init { cloudCents := 100000, externalReserved := 10 }
  let estFleet := (worstCaseFleetCents sku fleetSpec).getD 0
  let realGr : GuardrailReceiptV2 := {
    intentHash := mkAddr "intent"
    toolId := 0x0703
    spendCents := estFleet
    maxSpendCents := 100000
    policyFlags := 1
    weightBlobRoot := mkAddr "weights"
    minMargin := 2
    observedMargin := 18
    argsDigest := fleetSpec.address
  }
  let validGrDigest := realGr.digest
  let mockGrVerifier : GuardrailVerifier := fun r => r.digest == validGrDigest
  let cbOk := costBoundFleet orgPol projPol .top costPol (mkAddr "intent") (mkAddr "weights")
    acct0 0 fleetSpec (some realGr) mockGrVerifier
  check "Interpreter 2 (costBound) admits compliant fleet with verified u64 GuardrailReceiptV2"
    (match cbOk with | .ok o => o.guardrail == realGr && o.guardrail.check (mkAddr "intent") | .error _ => false)
  let overNarrowCapGr := { realGr with maxSpendCents := costPol.maxSpendCents }
  let cbOverNarrow := costBoundFleet orgPol projPol .top costPol (mkAddr "intent") (mkAddr "weights")
    acct0 0 fleetSpec (some overNarrowCapGr) (fun _ => true)
  check "P1-10: costBoundFleet rejects GuardrailReceiptV2 exceeding narrowed PolicyLattice cap"
    (match cbOverNarrow with | .error (.missingOrInvalidGuardrail _) => true | _ => false)
  let cbMissingGr := costBoundFleet orgPol projPol .top costPol (mkAddr "intent") (mkAddr "weights")
    acct0 0 fleetSpec none mockGrVerifier
  check "P1-10: costBoundFleet REFUSES missing GuardrailReceiptV2 (no fabricated receipts!)"
    (match cbMissingGr with | .error (.missingOrInvalidGuardrail _) => true | _ => false)
  let forgedGr := { realGr with observedMargin := 100 }
  let cbForgedGr := costBoundFleet orgPol projPol .top costPol (mkAddr "intent") (mkAddr "weights")
    acct0 0 fleetSpec (some forgedGr) mockGrVerifier
  check "P1-10: costBoundFleet REFUSES unverified/forged GuardrailReceiptV2"
    (match cbForgedGr with | .error (.missingOrInvalidGuardrail _) => true | _ => false)
  let wrongToolGr := { realGr with toolId := 0x9999 }
  let cbWrongTool := costBoundFleet orgPol projPol .top costPol (mkAddr "intent") (mkAddr "weights")
    acct0 0 fleetSpec (some wrongToolGr) (fun _ => true)
  check "P2-7: costBoundFleet REFUSES GuardrailReceiptV2 with mismatched toolId"
    (match cbWrongTool with | .error (.missingOrInvalidGuardrail _) => true | _ => false)
  let cbFailClosedVer := costBoundFleet orgPol projPol .top costPol (mkAddr "intent") (mkAddr "weights")
    acct0 0 fleetSpec (some realGr) failClosedGuardrailVerifier
  check "P2-7: failClosedGuardrailVerifier rejects receipts fail-closed"
    (match cbFailClosedVer with | .error (.missingOrInvalidGuardrail _) => true | _ => false)
  let cbBadSsh := costBoundFleet orgPol projPol .top costPol (mkAddr "intent") (mkAddr "weights")
    acct0 0 badSsh (some realGr) mockGrVerifier
  check "Interpreter 2 (costBound) rejects public SSH port 22 via Cedar"
    (match cbBadSsh with | .error (.cedarDenied _) => true | .error _ | .ok _ => false)
  let cbConflict := costBoundFleet orgPol conflictPol .top costPol (mkAddr "intent") (mkAddr "weights")
    acct0 0 fleetSpec (some realGr) mockGrVerifier
  check "Interpreter 2 (costBound) rejects CUE ⊥ policy conflict"
    (cbConflict == .error .policyLatticeConflict)
  check "P1-10: checkStoragePolicy rejects PolicyLattice conflict (⊥)"
    (checkStoragePolicy orgPol conflictPol .top costPol storageSpec == .error .policyLatticeConflict)

  -- Interpreters 3 & 4 (awsLive + mockCloud): crash mid-CreateFleet (< 8 h AND > 8 h!)
  let st0 : MockCloudState := { clockEpochSec := 1000 }
  let (stCrashed, walAtCrash, _) := st0.simulateCrashMidCreateFleet (mkAddr "plan") 0 fleetSpec tok 1400
  check "mockCloud crash mid-CreateFleet leaves 1 live box while client WAL lacks InstanceId"
    (stCrashed.launchCount == 1 && walAtCrash.instanceId? == none)

  -- Recovery 1: within 8 h (+600 s) -> idempotent ClientToken cache hit, zero duplicate!
  let (effShort, resShort, walShort) :=
    awsLiveLaunchOrRecover (MockCloudState.backend 1400)
      (mkAddr "sess") (mkAddr "plan") 1 0 fleetSpec (some walAtCrash)
      { backend := stCrashed.advanceClock 600 }
  check "D02: crash recovery < 8 h adopts i-ixde-1 with ZERO duplicate launch"
    (resShort == .launched "i-ixde-1" true && walShort.instanceId? == some "i-ixde-1" &&
     effShort.backend.launchCount == 1)

  -- Recovery 2: > 8 h (+30000 s > 28800 s) -> ClientToken EXPIRED! Recovers via tag:ixde:LeaseId!
  let stExpired := stCrashed.advanceClock 30000
  check "ClientToken cache genuinely expired after +30000 s (> 8 h)"
    (stExpired.lookupLiveToken tok == none)
  let (effLong, resLong, walLong) :=
    awsLiveLaunchOrRecover (MockCloudState.backend 1400)
      (mkAddr "sess") (mkAddr "plan") 1 0 fleetSpec (some walAtCrash)
      { backend := stExpired }
  check "D02: crash recovery > 8 h adopts live box via tag:ixde:LeaseId with ZERO duplicate launch!"
    (resLong == .launched "i-ixde-1" true && walLong.instanceId? == some "i-ixde-1" &&
     effLong.backend.launchCount == 1)

  -- IdempotentParameterMismatch
  let mutatedSpec := { fleetSpec with instanceFamily := "r8i.4xlarge" }
  let (stMis, resMis) := stCrashed.createFleet mutatedSpec tok 110
  check "D02: IdempotentParameterMismatch rejected with zero new launch"
    (resMis == .idempotentParameterMismatch && stMis.launchCount == 1)

  -- Spot 2-min reclaim + S3 412 CAS safety
  let ckptAddr1 := mkAddr "spot-ckpt-1"
  let ckptAddr2 := mkAddr "spot-ckpt-2"
  let (stReclaimed, s3First, termOk) :=
    stCrashed.handleSpotTwoMinReclaim "i-ixde-1" "v10/ckpt/lease-gpu-001" ckptAddr1
  check "D02: Spot 2-min reclaim checkpoints to S3 CAS & cleanly terminates box"
    (s3First == .stored ckptAddr1 && termOk && stReclaimed.liveByLease fleetSpec.leaseId == [])
  let (st412, res412) := stReclaimed.putS3Cas "v10/ckpt/lease-gpu-001" ckptAddr2 true
  check "D02: S3 If-None-Match:* returns 412 without overwriting existing CAS object"
    (res412 == .preconditionFailed412 ckptAddr1 && st412 == stReclaimed)

  -- Reverse undo saga respecting DeletionPolicy (.delete terminates, .orphan preserves)
  let (effFresh1, _, _) := awsLiveLaunchOrRecover (MockCloudState.backend 1400)
    (mkAddr "sess") (mkAddr "plan") 2 0 fleetSpec none { backend := {} }
  let orphanSpec := { fleetSpec with leaseId := "lease-orphan-002", deletionPolicy := .orphan, orphanApproved := true }
  let (effFresh2, _, _) := awsLiveLaunchOrRecover (MockCloudState.backend 1400)
    (mkAddr "sess") (mkAddr "plan") 2 1 orphanSpec none effFresh1
  let effRolled := awsLiveRollbackSaga (MockCloudState.backend 1400) effFresh2
  check "Reverse undo saga terminates .delete box and preserves .orphan box"
    (effRolled.backend.liveByLease fleetSpec.leaseId == [] &&
     effRolled.backend.liveByLease orphanSpec.leaseId == ["i-ixde-2"])

  -- Live EC2 60 s-min + continuous stopped EBS billing
  check "EC2 1-second run charges full 60-second minimum"
    (ec2RunningCents 3600 1 == ec2RunningCents 3600 60 && ec2RunningCents 3600 1 == 60)
  check "Stopped EC2 box continues accruing EBS billing"
    (awsLiveTickBilling 3600 12 3600 false == 12)

  -- Anvil-style ESR stabilization & Stop-lane termination at 0 cloud budget
  let stEsr := MockCloudState.reconcileFleetLoop fleetSpec 3 5 {}
  check "ESR reconciliation converges from 0 -> 3 instances and stabilizes"
    ((stEsr.liveByLease fleetSpec.leaseId).length == 3 && stEsr.launchCount == 3 &&
     stEsr.reconcileFleetStep fleetSpec 3 99 == stEsr)

  let zeroBudgetAcct : BudgetAccount := {
    grant := { cloudCents := 5000 }, charged := { cloudCents := 5000 },
    reserved := Meter.zero, delegated := Meter.zero, maxInboxDepth := 10
  }
  let stopTerm := MockCloudState.executeStopTerminate zeroBudgetAcct 999999 stCrashed "i-ixde-1"
  check "D02: Stop lane terminates live GPU box at 0 remaining cloudCents AND 999,999 inbox flood!"
    (match stopTerm with
     | some (a', s', true) => a'.stopped && s'.liveByLease fleetSpec.leaseId == []
     | _ => false)

private def testPureLeanAwsActuator : IO Unit := do
  IO.println "6. Pure-Lean IxDE.Infra.Aws (SigV4, Xml, CeDecode, DiskWal, Transport, Actuator)..."

  -- 6a. Pure-Lean SHA-256, HMAC-SHA256, Base64, UTC calendar & SigV4 sign/verify
  check "SHA-256 FIPS 180-4 'abc' vector exact"
    (sha256Hex "abc".toUTF8 == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
  check "HMAC-SHA256 RFC 4231 Test Case 2 exact"
    (bytesToHexLower (hmacSha256 "Jefe".toUTF8 "what do ya want for nothing?".toUTF8) ==
      "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843")
  check "Base64 SHA-256 empty payload vector exact"
    (sha256Base64 ByteArray.empty == "47DEQpj8HBSa+/TImW+5JCeuQeRkm5NMpJWZG3hSuFU=")

  let leapTs := UtcTimestamp.fromUnixSecs 1709251199
  check "Howard Hinnant UTC leap-year 2024-02-29T23:59:59Z exact"
    (leapTs.rfc3339 == "2024-02-29T23:59:59Z" &&
     UtcTimestamp.parseAmzDate leapTs.amzDate == .ok leapTs)
  check "SigV4 parseAmzDate rejects non-leap Feb 29, month 13, hour 25"
    (!(UtcTimestamp.parseAmzDate "20230229T000000Z").isOk &&
     !(UtcTimestamp.parseAmzDate "20261301T000000Z").isOk &&
     !(UtcTimestamp.parseAmzDate "20260101T250000Z").isOk)

  let creds : AwsCredentials := {
    accessKeyId := "AKIAIXDETESTEXAMPLE"
    secretAccessKey := "wJalrXUtnFEMI/K7MDENG/bPxRfiCYIXDETESTKEY"
    sessionToken? := some "FwoGZXIvYXdzEIXDESESSIONTOKEN"
  }
  let credRepr := toString (repr creds)
  check "AwsCredentials Repr redacts secret key & session token"
    ((credRepr.splitOn "wJalrXUtnFEMI").length == 1 &&
     (credRepr.splitOn "FwoGZXIvYXdz").length == 1 &&
     (credRepr.splitOn "<redacted>").length > 1)

  let sampleReq : HttpRequest := {
    method := .get, scheme := .https, host := "iam.amazonaws.com", path := "/",
    query := [("Action", "ListUsers"), ("Version", "2010-05-08")],
    headers := [("content-type", "application/x-www-form-urlencoded; charset=utf-8")]
  }
  let (signedReq, art) := signRequest sampleReq creds "us-east-1" "iam" leapTs
  check "SigV4 signRequest + verifyRequestSignature roundtrip (w/ STS session token)"
    (art.amzDate == "20240229T235959Z" &&
     verifyRequestSignature signedReq creds == .ok ("us-east-1", "iam"))
  let tamperedBodyReq := { signedReq with body := signedReq.body.push 0x01 }
  check "SigV4 rejects 1-bit body tamper"
    (!(verifyRequestSignature tamperedBodyReq creds).isOk)
  let badStsReq := signedReq.setHeader "x-amz-security-token" "FORGEDTOKEN"
  check "SigV4 rejects tampered x-amz-security-token"
    (!(verifyRequestSignature badStsReq creds).isOk)
  let unsortedAuth :=
    s!"AWS4-HMAC-SHA256 Credential={creds.accessKeyId}/20240229/us-east-1/iam/aws4_request, SignedHeaders=x-amz-date;host, Signature={art.signature}"
  let unsortedReq := signedReq.setHeader "authorization" unsortedAuth
  check "P2-9: SigV4 rejects unsorted SignedHeaders"
    (!(verifyRequestSignature unsortedReq creds).isOk)
  let dupAuthReq := { signedReq with headers := signedReq.headers ++ [("authorization", art.authorization)] }
  check "P2-9: SigV4 rejects duplicate Authorization headers"
    (!(verifyRequestSignature dupAuthReq creds).isOk)

  -- 6b. P1-15 & P2-10 XML single-pass unescape, Unicode scalar bound, DOCTYPE & comment/CDATA/PI safety
  check "P1-15 & P2-10: XML unescapeXml is single-pass & rejects >0x10FFFF wrap (&#4294967361; != 'A')"
    (unescapeXml "&amp;lt;" == "&lt;" &&
     unescapeXml "&amp;amp;gt;" == "&amp;gt;" &&
     unescapeXml "a&amp;b &lt;c&gt; &quot;d&quot; &apos;e&apos; &#65; &#x42;" == "a&b <c> \"d\" 'e' A B" &&
     unescapeXml "&#4294967361;" == "&#4294967361;")
  let spoofXml :=
    "<R><!-- <instanceId>i-evil</instanceId> --><![CDATA[<instanceId>i-cdata</instanceId>]]><?pi <instanceId>i-pi</instanceId>?><instanceId attr=\"a>b\">i-real</instanceId></R>"
  check "P1-15: XML allTagBodies skips comments, CDATA, PIs & handles quoted '>' in attributes"
    (allTagBodies spoofXml "instanceId" == ["i-real"] &&
     firstTagText spoofXml "instanceId" == some "i-real")
  let doctypeXml :=
    "<!DOCTYPE foo [ <!ENTITY x \"<instanceId>i-evil</instanceId>\"> ]><R><instanceId>i-after</instanceId></R>"
  check "P2-10: XML rejects <!DOCTYPE internal subset breakout fail-closed"
    (allTagBodies doctypeXml "instanceId" == [] &&
     !(bodyAsXmlStr doctypeXml.toUTF8).isOk)

  -- 6c. P1-14 & P2-10 Cost Explorer zero-dep structural parser (no raw .find("Amount")!)
  let ceMulti :=
    "{\"ResultsByTime\":[{\"TimePeriod\":{\"Start\":\"2026-12-27\",\"End\":\"2026-12-28\"},\"Total\":{\"UnblendedCost\":{\"Amount\":\"10.254\",\"Unit\":\"USD\"}},\"Groups\":[{\"Metrics\":{\"UnblendedCost\":{\"Amount\":\"999.99\",\"Unit\":\"USD\"}}}],\"Note\":\"\\\"Amount\\\": \\\"888.88\\\"\"},{\"TimePeriod\":{\"Start\":\"2026-12-28\",\"End\":\"2026-12-29\"},\"Total\":{\"UnblendedCost\":{\"Amount\":\"22.246\",\"Unit\":\"USD\"}}}]}"
  check "P1-14: CeDecode sums ONLY ResultsByTime[*].Total.UnblendedCost (ignores Groups & spoofed strings!)"
    (decodeCostExplorerTotalCents ceMulti.toUTF8 == .ok 3250)
  let ceDupPeriod :=
    "{\"ResultsByTime\":[{\"TimePeriod\":{\"Start\":\"2026-12-28\",\"End\":\"2026-12-29\"},\"Total\":{\"UnblendedCost\":{\"Amount\":\"10.00\",\"Unit\":\"USD\"}}},{\"TimePeriod\":{\"Start\":\"2026-12-28\",\"End\":\"2026-12-29\"},\"Total\":{\"UnblendedCost\":{\"Amount\":\"10.00\",\"Unit\":\"USD\"}}}]}"
  check "P2-10: CeDecode rejects duplicate TimePeriod entries fail-closed"
    (!(decodeCostExplorerTotalCents ceDupPeriod.toUTF8).isOk)
  check "P2-10: encodeCostExplorerRequestChecked validates YYYY-MM-DD dates & start <= end"
    ((encodeCostExplorerRequestChecked "lease-1" "2026-12-28" "2026-12-29").isOk &&
     !(encodeCostExplorerRequestChecked "lease-1" "2026-02-29" "2026-03-01").isOk &&
     !(encodeCostExplorerRequestChecked "lease-1" "2026-12-30" "2026-12-29").isOk &&
     !(encodeCostExplorerRequestChecked "lease-1" "not-a-date" "2026-12-29").isOk)
  let ceNonUsd :=
    "{\"ResultsByTime\":[{\"Total\":{\"UnblendedCost\":{\"Amount\":\"10.00\",\"Unit\":\"EUR\"}}}]}"
  check "P1-14: CeDecode rejects non-USD Unit fail-closed"
    (!(decodeCostExplorerTotalCents ceNonUsd.toUTF8).isOk)
  let ceDupKey :=
    "{\"ResultsByTime\":[{\"Total\":{\"UnblendedCost\":{\"Amount\":\"1.00\",\"Amount\":\"2.00\",\"Unit\":\"USD\"}}}]}"
  check "P1-14: CeDecode rejects duplicate JSON keys fail-closed"
    (!(decodeCostExplorerTotalCents ceDupKey.toUTF8).isOk)
  check "P1-14: parseUsdDecimalToCents rejects multi-sign/multi-dot/negative & accepts -0.00"
    (parseUsdDecimalToCents "-0.00" == .ok 0 &&
     parseUsdDecimalToCents "12.345" == .ok 1235 &&
     !(parseUsdDecimalToCents "--0.00").isOk &&
     !(parseUsdDecimalToCents "-0.0.0").isOk &&
     !(parseUsdDecimalToCents "-1.00").isOk &&
     !(parseUsdDecimalToCents ".5").isOk &&
     !(parseUsdDecimalToCents "1.").isOk)
  let ceReqStr := (String.fromUTF8? (encodeCostExplorerRequest "lease\"\n\x00x" "2026-12-28" "2026-12-29")).getD ""
  check "CeDecode encodeCostExplorerRequest escapes quotes, newlines & NUL control chars"
    ((ceReqStr.splitOn "\\u0000").length > 1 && (ceReqStr.splitOn "\\n").length > 1)

  -- 6d. P1-12 Transport CRLF injection, trailing-dot DNS guard & bounded HTTP response DoS defense
  let crlfHdrReq := { sampleReq with headers := [("x-test", "ok\r\nEvil: injected")] }
  check "P1-12: validateHttpRequest rejects CRLF in header value"
    (!(validateHttpRequest crlfHdrReq).isOk)
  let badHdrNameReq := { sampleReq with headers := [("x-bad:name", "v")] }
  check "P1-12: validateHttpRequest rejects ':' in header name"
    (!(validateHttpRequest badHdrNameReq).isOk)
  let crlfPathReq := { sampleReq with path := "/ok HTTP/1.1\r\nHost: evil" }
  check "P1-12: validateHttpRequest rejects CRLF/space in HTTP path"
    (!(validateHttpRequest crlfPathReq).isOk)
  check "P1-12: checkEndpointPolicy blocks *.amazonaws.com AND trailing-dot *.amazonaws.com."
    (!(checkEndpointPolicy false "ec2.us-east-1.amazonaws.com").isOk &&
     !(checkEndpointPolicy false "ec2.us-east-1.amazonaws.com.").isOk &&
     !(checkEndpointPolicy false "s3.amazonaws.com.cn.").isOk &&
     (checkEndpointPolicy true "ec2.us-east-1.amazonaws.com").isOk)
  let hugeClResp := "HTTP/1.1 200 OK\r\nContent-Length: 999999999999\r\n\r\nhi".toUTF8
  check "P1-12: parseHttp1Response rejects malicious oversized Content-Length BEFORE allocation"
    (!(parseHttp1Response 1024 false hugeClResp).isOk)
  let oversizedChunk := "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n14\r\n01234567890123456789\r\n0\r\n\r\n".toUTF8
  check "P1-12: parseHttp1Response rejects oversized chunked response"
    (!(parseHttp1Response 16 false oversizedChunk).isOk)
  let smuggleResp := "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nContent-Length: 5\r\n\r\n0\r\n\r\n".toUTF8
  check "P1-12: parseHttp1Response rejects Transfer-Encoding + Content-Length smuggling"
    (!(parseHttp1Response 1024 false smuggleResp).isOk)
  let validChunked := "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n6\r\n world\r\n0\r\n\r\n".toUTF8
  check "parseHttp1Response decodes valid bounded chunked HTTP/1.1 response"
    (match parseHttp1Response 1024 false validChunked with
     | .ok r => r.status == 200 && r.body == "hello world".toUTF8
     | .error _ => false)
  let with100Continue := "HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok".toUTF8
  check "P1-10: parseHttp1Response skips interim 100 Continue and parses final 200 OK"
    (match parseHttp1Response 1024 false with100Continue with
     | .ok r => r.status == 200 && r.body == "ok".toUTF8
     | .error _ => false)
  let bareLfResp := "HTTP/1.1 200 OK\nContent-Length: 2\n\nok".toUTF8
  let badVerResp := "HTTP/2.0 200 OK\r\nContent-Length: 2\r\n\r\nok".toUTF8
  let badTeResp := "HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip\r\nContent-Length: 2\r\n\r\nok".toUTF8
  let truncTrailerChunk := "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nhi\r\n0\r\n".toUTF8
  check "P2-9: parseHttp1Response rejects bare LF, HTTP/2.0, non-identity TE+CL & unterminated chunked trailer"
    (!(parseHttp1Response 1024 false bareLfResp).isOk &&
     !(parseHttp1Response 1024 false badVerResp).isOk &&
     !(parseHttp1Response 1024 false badTeResp).isOk &&
     !(parseHttp1Response 1024 false truncTrailerChunk).isOk)
  let curlArgs := buildCurlArgs "https://example.invalid/" "=https" "PUT" 30 1024 (some "/tmp/body.tmp")
  let curlCfg := formatCurlHeaderConfig signedReq.headers
  check "P1-10: curlLiveTransport passes headers via stdin --config - (zero secrets in argv) & disables Expect:"
    (curlArgs.contains "--config" && curlArgs.contains "-" &&
     !curlArgs.contains "-H" &&
     !(curlArgs.any fun a => (a.splitOn "Authorization").length > 1 || (a.splitOn "FwoGZXIv").length > 1) &&
     (curlCfg.splitOn "header = \"Expect:\"").length > 1 &&
     (curlCfg.splitOn "authorization: AWS4-HMAC-SHA256").length > 1 &&
     (curlCfg.splitOn "x-amz-security-token:").length > 1)
  let liveGuardRes ← (curlLiveTransport (allowLiveAws := false)).execute
    { sampleReq with host := "ec2.us-east-1.amazonaws.com." }
  check "P1-12: curlLiveTransport refuses live *.amazonaws.com. when allowLiveAws := false"
    (!liveGuardRes.isOk)

  -- 6e. P1-13 DiskWal full 64 B (128-hex) digest, identity check, & dir fsync error propagation
  let nanos ← IO.monoNanosNow
  let walDir : System.FilePath := s!"/tmp/ixde-aws-wal-test-{nanos}"
  let .ok wal ← DiskWal.openDir walDir | throw (IO.userError "DiskWal.openDir failed")
  let ePath := wal.entryPath "lease-wal-01" 0
  let expectedHex128 := bytesToHexLower (Address.b2m16Pure "lease-wal-01".toUTF8).hash
  check "P1-13: DiskWal filename uses full 64 B (128-hex) B2M16 digest (NOT 96-bit truncated)"
    (expectedHex128.length == 128 && (ePath.toString.splitOn expectedHex128).length > 1)
  let sampleWalEntry : InfraWalEntry := {
    planAddr := mkAddr "plan-w", stepIdx := 0,
    clientToken := deriveRegionClientToken (mkAddr "s") 1 0 (mkAddr "sp") "us-east-1",
    leaseId := "lease-wal-01", specAddr := mkAddr "sp",
    instanceId? := none, createdEpochSec := 1798500000, phase := .dispatched
  }
  let writeRes ← wal.writeEntry sampleWalEntry
  check "P1-13: DiskWal atomic write-tmp + fsync(file) + rename + fsync(dir) succeeds"
    writeRes.isOk
  let readRes ← wal.readEntry "lease-wal-01" 0
  check "P1-13: DiskWal readEntry verifies E9 23 decode & identity match"
    (readRes == .ok (some sampleWalEntry))
  -- Fault test: dir fsync failure MUST propagate (NEVER silently swallowed!)
  let failDirFsync : PathSyncFn := fun p => do
    if p == walDir then return .error "injected EIO on dir fsync"
    else osFsyncPath p
  let walFailSync : DiskWal := { wal with fsyncPath := failDirFsync }
  let failWrite ← walFailSync.writeEntry { sampleWalEntry with stepIdx := 1 }
  check "P1-13: DiskWal propagates directory fsync error (NEVER swallows!)"
    (!failWrite.isOk)
  -- Fault test: identity mismatch inside WAL file rejected fail-closed by BOTH readEntry & loadAll (P2-8)!
  let wrongIdEntry := { sampleWalEntry with leaseId := "lease-SPOOFED" }
  IO.FS.writeBinFile (wal.entryPath "lease-mismatch" 0) wrongIdEntry.encode
  let mismatchRead ← wal.readEntry "lease-mismatch" 0
  let mismatchLoadAll ← wal.loadAll
  check "P1-13 & P2-8: DiskWal readEntry & loadAll reject filename/identity mismatch inside WAL file"
    (!mismatchRead.isOk && !mismatchLoadAll.isOk)
  try IO.FS.removeDirAll walDir catch _ => pure ()

  -- 6f. P1-11 S3 bucket & key validation negative controls
  check "P1-11: validateS3BucketName accepts valid bucket & rejects invalid/IPv4/traversal"
    ((validateS3BucketName "ixde-store-v10").isOk &&
     !(validateS3BucketName "Bad_Bucket").isOk &&
     !(validateS3BucketName "192.168.1.1").isOk &&
     !(validateS3BucketName "bad..bucket").isOk &&
     !(validateS3BucketName "a/b").isOk)
  check "P1-11: validateS3ObjectKey rejects '..', leading '/', '?', '#', '%', '\\r\\n', NUL"
    ((validateS3ObjectKey "v10/epochs/ab/deadbeef").isOk &&
     !(validateS3ObjectKey "../etc/passwd").isOk &&
     !(validateS3ObjectKey "v10/a/../b").isOk &&
     !(validateS3ObjectKey "/leading/slash").isOk &&
     !(validateS3ObjectKey "v10/key?acl=public").isOk &&
     !(validateS3ObjectKey "v10/key#frag").isOk &&
     !(validateS3ObjectKey "v10/key\r\nX-Inject: 1").isOk)

  -- 6g. Full Pure-Lean IxAwsActuator fault injection (crash <8h & >=8h, multi-region per-region
  --     ClientToken, throttle reconciliation, IdempotentParameterMismatch, DryRun auth fail,
  --     S3 412 + 1-bit B2M16 corruption, CR, Spot reclaim, Stop-lane at 0 budget, CostExplorer!)
  let walDir2 : System.FilePath := s!"/tmp/ixde-aws-act-test-{nanos}"
  let .ok wal2 ← DiskWal.openDir walDir2 | throw (IO.userError "DiskWal.openDir 2 failed")
  let mock ← MockAwsTransport.create {
    verifySigv4Creds? := some creds
    crashAfterLaunchOnce := true
    ceCostsUsd := [("lease-act-crash", "32.50")]
  }
  let act : IxAwsActuator := {
    transport := mock.transport
    creds := creds
    wal := wal2
    clock := mock.clockFn
  }

  let sku : SkuSnapshot := {
    snapshotId := mkAddr "aws-price-2026-12"
    capturedEpochSec := 1798500000
    entries := [
      { region := "us-east-1", instanceFamily := "g7e.24xlarge",
        onDemandCentsHour := 3200, spotMaxCentsHour := 1400, ebsCentsGiBMonth := 8 },
      { region := "us-east-1", instanceFamily := "g7e.8xlarge",
        onDemandCentsHour := 1100, spotMaxCentsHour := 500, ebsCentsGiBMonth := 8 },
      { region := "us-east-1", instanceFamily := "r8i.4xlarge",
        onDemandCentsHour := 110, spotMaxCentsHour := 45, ebsCentsGiBMonth := 8 },
      { region := "us-west-2", instanceFamily := "g7e.24xlarge",
        onDemandCentsHour := 3200, spotMaxCentsHour := 1400, ebsCentsGiBMonth := 8 },
      { region := "us-west-2", instanceFamily := "g7e.8xlarge",
        onDemandCentsHour := 1100, spotMaxCentsHour := 500, ebsCentsGiBMonth := 8 },
      { region := "us-west-2", instanceFamily := "r8i.4xlarge",
        onDemandCentsHour := 110, spotMaxCentsHour := 45, ebsCentsGiBMonth := 8 }
    ]
    safetyMultiplierBps := 10500
  }
  let costPol : InfraCostPolicy := {
    skuSnapshot := sku, maxSpendCents := 200000, maxLeaseSeconds := 14400,
    allowedRegions := ["us-east-1", "us-west-2"],
    allowedFamilies := ["g7e.24xlarge", "g7e.8xlarge", "r8i.4xlarge"]
  }
  let orgPol := PolicyLattice.ofCostPolicy costPol
  let acct := BudgetAccount.init { cloudCents := 100000, externalReserved := 10 } 64
  let mkFleet (lid : String) : InfraFleetSpec := {
    name := "gpu-prover-1", region := "us-east-1", instanceFamily := "g7e.24xlarge",
    instanceCount := 1, isSpot := true, leaseTtlSeconds := 7200,
    accessMode := .tailscale (mkAddr "device-cert-ea00"), imdsV2Required := true,
    ebs := { sizeGiB := 512, encrypted := true, kmsKeyId := some "kms/ixde", hourlyCents := 6 },
    deletionPolicy := .delete, orphanApproved := false, leaseId := lid
  }
  let mkVerifiedGr (intentHash weights : Address) (spec : InfraFleetSpec) :
      GuardrailReceiptV2 × GuardrailVerifier :=
    let est := (worstCaseFleetCents sku spec).getD 0
    let gr : GuardrailReceiptV2 := {
      intentHash, toolId := 0x0703, spendCents := est, maxSpendCents := costPol.maxSpendCents,
      policyFlags := 1, weightBlobRoot := weights, minMargin := 2, observedMargin := 16,
      argsDigest := spec.address
    }
    (gr, fun r => r.digest == gr.digest)

  let crashSpec := mkFleet "lease-act-crash"
  let (crashGr, crashVer) := mkVerifiedGr (mkAddr "intent-c") (mkAddr "weights") crashSpec

  -- Missing GuardrailReceiptV2 MUST fail closed before any AWS call!
  let noGrRes ← act.ec2CreateFleetSweep orgPol .top .top costPol (mkAddr "sess") (mkAddr "plan")
    (mkAddr "intent-c") (mkAddr "weights") 1 0 acct 0 crashSpec none crashVer
    "ixde-compute-default" ["us-east-1"] ["g7e.24xlarge"]
  check "P1-10: IxAwsActuator.ec2CreateFleetSweep rejects missing GuardrailReceiptV2"
    (match noGrRes with | .error (.guardrailViolation _) => true | _ => false)

  -- Crash mid-CreateFleet -> leaves WAL in Dispatched (instanceId? = none), mock launched 1 box!
  let crashRes ← act.ec2CreateFleetSweep orgPol .top .top costPol (mkAddr "sess") (mkAddr "plan")
    (mkAddr "intent-c") (mkAddr "weights") 1 0 acct 0 crashSpec (some crashGr) crashVer
    "ixde-compute-default" ["us-east-1"] ["g7e.24xlarge"]
  check "Actuator crash mid-CreateFleet returns transport error while AWS launched 1 box"
    (match crashRes with | .error (.transport _) => true | _ => false)
  let persistedWal ← wal2.readEntry "lease-act-crash" 0
  let some pw := persistedWal.toOption.join | throw (IO.userError "expected persisted WAL")
  check "Actuator persisted E9 23 Dispatched WAL before crash"
    (pw.phase == .dispatched && pw.instanceId? == none && pw.clientToken.length == 64)

  -- Recovery A (< 8 h = +600 s) -> idempotent ClientToken cache hit, launchCount stays 1!
  mock.stateRef.modify fun s => s.advanceClock 600
  let recShort ← act.ec2CreateFleetSweep orgPol .top .top costPol (mkAddr "sess") (mkAddr "plan")
    (mkAddr "intent-c") (mkAddr "weights") 1 0 acct 0 crashSpec (some crashGr) crashVer
    "ixde-compute-default" ["us-east-1"] ["g7e.24xlarge"]
  let stAfterShort ← mock.stateRef.get
  check "Actuator < 8 h crash recovery adopts i-ixde-0001 with ZERO duplicate launch (SigV4 verified!)"
    (match recShort with
     | .ok o => o.instanceId == "i-ixde-0001" && o.wasIdempotentReplay &&
                stAfterShort.launchCount == 1 && stAfterShort.sigv4VerifiedCount >= 4
     | .error _ => false)

  -- Recovery B (>= 8 h = +30000 s > 28800 s) -> ClientToken expired! Recovers via tag:ixde:LeaseId!
  let _ ← wal2.writeEntry { pw with instanceId? := none, phase := .dispatched }
  mock.stateRef.modify fun s => s.advanceClock 30000
  let stBeforeLong ← mock.stateRef.get
  check "Mock ClientToken cache genuinely expired after > 8 h"
    (!stBeforeLong.hasLiveToken "us-east-1" pw.clientToken)
  let recLong ← act.ec2CreateFleetSweep orgPol .top .top costPol (mkAddr "sess") (mkAddr "plan")
    (mkAddr "intent-c") (mkAddr "weights") 1 0 acct 0 crashSpec (some crashGr) crashVer
    "ixde-compute-default" ["us-east-1"] ["g7e.24xlarge"]
  let stAfterLong ← mock.stateRef.get
  check "Actuator >= 8 h crash recovery adopts i-ixde-0001 via tag:ixde:LeaseId with ZERO duplicate launch!"
    (match recLong with
     | .ok o => o.instanceId == "i-ixde-0001" && o.wasIdempotentReplay && stAfterLong.launchCount == 1
     | .error _ => false)

  -- CostExplorer reconciliation -> canonical E9 22 InfraReceipt flagging 833 bps (>5%) drift!
  let ceRec ← act.ceGetCostAndUsage crashSpec.address "lease-act-crash" "2026-12-28" "2026-12-29" 3000 ["i-ixde-0001"]
  check "Actuator CostExplorer reconciliation emits E9 22 InfraReceipt flagging > 5% drift (833 bps)"
    (match ceRec with
     | .ok r => r.observedCents == 3250 && r.driftBps == 833 && r.driftFlagged &&
                InfraReceipt.decode r.encode == .ok r
     | .error _ => false)

  -- Multi-region sweep (P1-11): us-east-1 capacity miss -> us-west-2 launch with DISTINCT per-region ClientToken!
  mock.stateRef.modify fun s =>
    { s.setRegionFault "us-east-1" .insufficientCapacity with recordedClientTokens := [] }
  let sweepSpec := mkFleet "lease-act-sweep"
  let (sweepGr, sweepVer) := mkVerifiedGr (mkAddr "intent-sw") (mkAddr "weights") sweepSpec
  let sweepRes ← act.ec2CreateFleetSweep orgPol .top .top costPol (mkAddr "sess-sw") (mkAddr "plan-sw")
    (mkAddr "intent-sw") (mkAddr "weights") 2 0 acct 0 sweepSpec (some sweepGr) sweepVer
    "ixde-compute-default" ["us-east-1", "us-west-2"] ["g7e.24xlarge", "g7e.8xlarge"]
  let stSweep ← mock.stateRef.get
  let toksUse1 := stSweep.recordedClientTokens.filterMap fun (r, t) => if r == "us-east-1" then some t else none
  let toksUsw2 := stSweep.recordedClientTokens.filterMap fun (r, t) => if r == "us-west-2" then some t else none
  check "P1-11: multi-region sweep uses STRICTLY DISTINCT per-region ClientTokens (us-east-1 != us-west-2)"
    (match sweepRes, toksUse1, toksUsw2 with
     | .ok o, t1 :: _, t2 :: _ => o.region == "us-west-2" && t1 != t2 && o.clientToken == t2
     | _, _, _ => false)

  -- Multi-region throttle reconciliation (P1-11): us-east-1 silently launches then returns 503 Throttling ->
  -- actuator MUST reconcile us-east-1 via ByLeaseId and adopt WITHOUT launching duplicate in us-west-2!
  let launchesBeforeThrot := stSweep.launchCount
  mock.stateRef.modify fun s =>
    { s.setRegionFault "us-east-1" .throttled with silentLaunchOnThrottle := true }
  let throtSpec := mkFleet "lease-act-throttle"
  let (throtGr, throtVer) := mkVerifiedGr (mkAddr "intent-th") (mkAddr "weights") throtSpec
  let throtRes ← act.ec2CreateFleetSweep orgPol .top .top costPol (mkAddr "sess-th") (mkAddr "plan-th")
    (mkAddr "intent-th") (mkAddr "weights") 3 0 acct 0 throtSpec (some throtGr) throtVer
    "ixde-compute-default" ["us-east-1", "us-west-2"] ["g7e.24xlarge"]
  let stAfterThrot ← mock.stateRef.get
  check "P1-11: multi-region throttle reconciles & adopts us-east-1 box with ZERO duplicate in us-west-2"
    (match throtRes with
     | .ok o => o.region == "us-east-1" && o.wasIdempotentReplay &&
                stAfterThrot.launchCount == launchesBeforeThrot + 1
     | .error _ => false)

  -- S3 CAS: If-None-Match:* 412, If-Match, x-amz-checksum-sha256, 1-bit B2M16 corruption rejection!
  let storageSpec : InfraStorageSpec := {
    bucketName := "ixde-store-v10", region := "us-east-1", prefixPath := "v10/epochs/",
    objectLockEnabled := true, isMutableGitRefPrefix := false, cacheTtlDays := 21,
    encrypted := true, requireConditionalWrites := true, deletionPolicy := .orphan, orphanApproved := true
  }
  let payload := "IxStore v10 pure-Lean B2M16 CAS epoch payload!".toUTF8
  let payloadAddr := Address.b2m16Pure payload
  let put1 ← act.s3CasPut orgPol .top .top costPol storageSpec none payload .ifNoneMatchStar
  let (s3Key, s3Etag) ← match put1 with
    | .ok (.stored k a etag _) =>
        let stS3 ← mock.stateRef.get
        let storedLock := (stS3.s3Objects.find? fun kv => kv.1 == k).bind fun kv => kv.2.objectLock
        check "Actuator S3 CAS Put stores payload w/ matching B2M16 addr & GOVERNANCE Object Lock"
          (a == payloadAddr && storedLock == some "GOVERNANCE")
        pure (k, etag)
    | other => throw (IO.userError s!"expected S3 stored, got {repr other}")
  let putDup ← act.s3CasPut orgPol .top .top costPol storageSpec (some s3Key) "overwrite".toUTF8 .ifNoneMatchStar
  check "Actuator S3 CAS If-None-Match:* returns 412 PreconditionFailed on existing key"
    (match putDup with | .ok (.preconditionFailed412 _ _) => true | _ => false)
  let putBadEtag ← act.s3CasPut orgPol .top .top costPol storageSpec (some s3Key) payload (.ifMatch "\"wrong\"")
  check "Actuator S3 CAS wrong If-Match ETag returns 412"
    (match putBadEtag with | .ok (.preconditionFailed412 _ _) => true | _ => false)
  let putGoodEtag ← act.s3CasPut orgPol .top .top costPol storageSpec (some s3Key) payload (.ifMatch s3Etag)
  check "Actuator S3 CAS matching If-Match ETag succeeds"
    (match putGoodEtag with | .ok (.stored _ _ _ _) => true | _ => false)
  let getOk ← act.s3CasGet storageSpec (some s3Key) payloadAddr
  check "Actuator S3 CAS Get passes fail-closed B2M16 verification" (getOk == .ok payload)
  mock.stateRef.modify fun s => s.corruptS3OnGet s3Key 7
  let getCorrupt ← act.s3CasGet storageSpec (some s3Key) payloadAddr
  check "Actuator S3 CAS Get REJECTS 1-bit transit corruption via B2M16 == addr!"
    (match getCorrupt with | .error (.s3IntegrityMismatch _ _ _) => true | _ => false)
  let badTraversalPut ← act.s3CasPut orgPol .top .top costPol storageSpec (some "../evil") payload .ifNoneMatchStar
  check "P1-11: Actuator S3 CAS Put rejects path traversal key_override"
    (match badTraversalPut with | .error (.invalidInput _) => true | _ => false)

  -- IdempotentParameterMismatch & DryRunUnauthorized via IxAwsActuator
  let some sweepOut := sweepRes.toOption | throw (IO.userError "expected sweepRes ok")
  let launchesBeforeMis := (← mock.stateRef.get).launchCount
  let mutatedSpec := { sweepSpec with instanceFamily := "r8i.4xlarge", leaseId := "lease-act-mismatch" }
  let (mutGr, mutVer) := mkVerifiedGr (mkAddr "intent-mis") (mkAddr "weights") mutatedSpec
  let _ ← wal2.writeEntry {
    planAddr := mkAddr "plan-sw", stepIdx := 0, clientToken := sweepOut.clientToken,
    leaseId := mutatedSpec.leaseId, specAddr := mutatedSpec.address,
    instanceId? := none, createdEpochSec := (← mock.clockFn), phase := .dispatched
  }
  let misRes ← act.ec2CreateFleetSweep orgPol .top .top costPol (mkAddr "sess-sw") (mkAddr "plan-sw")
    (mkAddr "intent-mis") (mkAddr "weights") 2 0 acct 0 mutatedSpec (some mutGr) mutVer
    "ixde-compute-default" ["us-west-2"] ["r8i.4xlarge"]
  check "Actuator IdempotentParameterMismatch rejected with 0 new launches"
    (match misRes with
     | .error (.idempotentParameterMismatch _) => true
     | _ => false)
  check "Actuator IdempotentParameterMismatch did not increment launchCount"
    ((← mock.stateRef.get).launchCount == launchesBeforeMis)

  mock.stateRef.modify fun s => s.setRegionFault "us-west-2" .dryRunUnauthorized
  let drySpec := mkFleet "lease-act-dryrun"
  let (dryGr, dryVer) := mkVerifiedGr (mkAddr "intent-dr") (mkAddr "weights") drySpec
  let drRes ← act.ec2CreateFleetSweep orgPol .top .top costPol (mkAddr "sess-dr") (mkAddr "plan-dr")
    (mkAddr "intent-dr") (mkAddr "weights") 9 0 acct 0 drySpec (some dryGr) dryVer
    "ixde-compute-default" ["us-west-2"] ["g7e.24xlarge"]
  let dryWal ← wal2.readEntry drySpec.leaseId 0
  check "P1-9: Actuator DryRun=true UnauthorizedOperation aborts & NEVER marks WAL .dispatched (stays .prepared!)"
    (match drRes, dryWal with
     | .error (.dryRunPreflightFailed "UnauthorizedOperation" _), .ok (some w) => w.phase == .prepared
     | _, _ => false)

  -- P1-9 adversarial regression: cheap spec + cheap GuardrailReceiptV2 CANNOT launch expensive candidateTypes!
  let cheapSpec := { mkFleet "lease-p19-bypass" with instanceFamily := "r8i.4xlarge" }
  let (cheapGr, cheapVer) := mkVerifiedGr (mkAddr "intent-p19") (mkAddr "weights") cheapSpec
  let p19BypassRes ← act.ec2CreateFleetSweep orgPol .top .top costPol (mkAddr "sess-p19") (mkAddr "plan-p19")
    (mkAddr "intent-p19") (mkAddr "weights") 11 0 acct 0 cheapSpec (some cheapGr) cheapVer
    "ixde-compute-default" ["us-east-1"] ["g7e.24xlarge"]
  check "P1-9: ec2CreateFleetSweep REJECTS cheap spec/guardrail paired with pricier candidateType!"
    (match p19BypassRes with | .error (.guardrailViolation _) => true | _ => false)

  -- P1-9 adversarial regression: unpriced candidate in sweepRegions × candidateTypes fails closed!
  let unpricedCostPol := { costPol with allowedFamilies := costPol.allowedFamilies ++ ["g6e.2xlarge"] }
  let unpricedOrgPol := PolicyLattice.ofCostPolicy unpricedCostPol
  let p19UnpricedRes ← act.ec2CreateFleetSweep unpricedOrgPol .top .top unpricedCostPol
    (mkAddr "sess-p19u") (mkAddr "plan-p19u") (mkAddr "intent-p19") (mkAddr "weights") 12 0 acct 0
    cheapSpec (some cheapGr) cheapVer "ixde-compute-default" ["us-east-1"] ["g6e.2xlarge"]
  check "P1-9: ec2CreateFleetSweep fails closed on unpriced (region, candidateType) pair"
    (match p19UnpricedRes with | .error (.missingSkuPricing "us-east-1" "g6e.2xlarge") => true | _ => false)

  -- P2-9 adversarial regression: s3CasPut refuses Object Lock outside v10/epochs/ client-side!
  let badLockPrefixPut ← act.s3CasPut orgPol .top .top costPol storageSpec
    (some "v10/cache/should-not-lock") payload .ifNoneMatchStar
  check "P2-9: s3CasPut client-side refuses Object-Lock headers outside v10/epochs/"
    (match badLockPrefixPut with | .error (.cedarDenied _) => true | _ => false)

  -- P2-10 adversarial regression: ceGetCostAndUsage rejects invalid YYYY-MM-DD dates!
  let badDateCe ← act.ceGetCostAndUsage crashSpec.address "lease-act-crash" "2026-02-29" "2026-03-01" 3000 []
  check "P2-10: ceGetCostAndUsage rejects non-leap/invalid YYYY-MM-DD date"
    (match badDateCe with | .error (.invalidInput _) => true | _ => false)

  -- Capacity Reservation (create + idempotent replay + cancel) & Resize (allowed vs Cedar-denied)
  let crReq : CapacityReservationRequest := {
    region := "us-east-1", availabilityZone := "us-east-1a", instanceType := "g7e.24xlarge",
    instanceCount := 1, leaseId := "lease-cr-01", durationSeconds := 3600,
    maxCostCents := 4000, intentHash := mkAddr "cr-intent"
  }
  let cr1Res ← act.ec2CreateCapacityReservation costPol (mkAddr "sess") 10 0 acct 0 crReq
  let (acctCr, cr1) ← match cr1Res with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"CR create failed: {repr e}")
  let crReplay ← act.ec2CreateCapacityReservation costPol (mkAddr "sess") 10 0 acctCr 0 crReq
  let crCancel ← act.ec2CancelCapacityReservation "us-east-1" cr1.reservationId
  check "Actuator CapacityReservation create (64-hex token) + idempotent replay + cancel"
    (cr1.clientToken.length == 64 &&
     (match crReplay with | .ok (_, r2) => r2.reservationId == cr1.reservationId | .error _ => false) &&
     crCancel == .ok true)

  let resizeDenied ← act.ec2ResizeInstance "us-west-2" sweepOut.instanceId "p5en.48xlarge" costPol acct 0 500
  check "Actuator ec2ResizeInstance refuses unapproved family via Cedar"
    (match resizeDenied with | .error (.cedarDenied _) => true | _ => false)
  let tinyAcct := BudgetAccount.init { cloudCents := 100, externalReserved := 10 } 64
  let resizeRepriceDenied ← act.ec2ResizeInstance "us-west-2" sweepOut.instanceId "g7e.24xlarge" costPol tinyAcct 0 0
  check "P2-9: ec2ResizeInstance re-prices newInstanceType against SkuSnapshot (blocks $0 spoof)"
    (match resizeRepriceDenied with | .error (.budgetExhausted _ _) => true | _ => false)
  let resizeOk ← act.ec2ResizeInstance "us-west-2" sweepOut.instanceId "r8i.4xlarge" costPol acct 0 500
  check "Actuator ec2ResizeInstance succeeds on approved family r8i.4xlarge" resizeOk.isOk

  -- Stop-lane termination at 0 remaining cloudCents & 999,999 inbox flood + Reverse Undo Saga!
  let exhaustedAcct : BudgetAccount := {
    grant := { cloudCents := 5000, externalReserved := 10 },
    charged := { cloudCents := 5000, externalReserved := 10 },
    reserved := Meter.zero, delegated := Meter.zero, maxInboxDepth := 10
  }
  let startDenied ← act.ec2StartInstance "us-east-1" "i-ixde-0001" exhaustedAcct 0 100
  check "Actuator refuses ordinary ec2StartInstance at 0 remaining budget"
    (match startDenied with | .error (.budgetExhausted _ _) => true | _ => false)
  let termOk ← act.ec2TerminateInstance "us-east-1" "i-ixde-0001" exhaustedAcct 999999
  check "Actuator Stop-lane ec2TerminateInstance SUCCEEDS at 0 budget AND 999,999 inbox flood!"
    (match termOk with | .ok (a', "terminated") => a'.stopped | _ => false)

  -- Reverse Propellor undo saga at 0 budget: terminates .delete box, preserves .orphan box!
  let some throtOut := throtRes.toOption | throw (IO.userError "expected throtRes ok")
  let completedSaga : List (RevertableSpec Unit UndoAction) := [
    { specId := sweepSpec.leaseId, deletionPolicy := .orphan, setup := (),
      undo := .terminateInstance "us-west-2" sweepOut.instanceId },
    { specId := throtSpec.leaseId, deletionPolicy := .delete, setup := (),
      undo := .terminateInstance "us-east-1" throtOut.instanceId }
  ]
  let sagaRes ← act.executeRollbackSaga completedSaga exhaustedAcct 999999
  let stSaga ← mock.stateRef.get
  check "Actuator reverse undo saga at 0 budget terminates .delete box & preserves .orphan box"
    (sagaRes.isOk &&
     stSaga.liveInstancesByLease throtSpec.leaseId == [] &&
     stSaga.liveInstancesByLease sweepSpec.leaseId == [sweepOut.instanceId])

  -- P2-2: Verify `writeSecretTempFile0600` uses CSPRNG-named 0700 private dir + 0600 exclusive file + closed handle!
  let tmp1 ← match ← writeSecretTempFile0600 "ixde-p22-test" "secret-body-1".toUTF8 with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"P2-2 writeSecretTempFile0600 #1 failed: {e}")
  let tmp2 ← match ← writeSecretTempFile0600 "ixde-p22-test" "secret-body-2".toUTF8 with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"P2-2 writeSecretTempFile0600 #2 failed: {e}")
  let dirMode1 ← IxDE.Server.Unix.statMode tmp1.1.toString
  let fileMode1 ← IxDE.Server.Unix.statMode tmp1.2.toString
  let body1 ← IO.FS.readBinFile tmp1.2
  try IO.FS.removeFile tmp1.2 catch _ => pure ()
  try IO.FS.removeDir tmp1.1 catch _ => pure ()
  try IO.FS.removeFile tmp2.2 catch _ => pure ()
  try IO.FS.removeDir tmp2.1 catch _ => pure ()
  check "P2-2: writeSecretTempFile0600 uses unique CSPRNG 0700 dir + 0600 file + closed/flushed bytes"
    (dirMode1 == 0o700 && fileMode1 == 0o600 &&
     tmp1.1 != tmp2.1 && tmp1.2 != tmp2.2 &&
     body1 == "secret-body-1".toUTF8)

  try IO.FS.removeDirAll walDir2 catch _ => pure ()

def main : IO UInt32 := do
  IO.println "=== IxDE 0.7 Gate G4 AgentM + Infra Verification Suite ==="
  testAgentMCore
  testGrantMeterAndInbox
  testTurnEpisodeCommandLedger
  testBoundaryAMSD4
  testInfraFourInterpreters
  testPureLeanAwsActuator
  IO.println "=== ALL IxDE Gate G4 AgentM + Infra CHECKS PASSED ==="
  return 0
