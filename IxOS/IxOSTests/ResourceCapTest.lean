import IxOS.ResourceCap
import IxOS.ResourceCapProof
import IxOS.Mail

/-!
# `IxOSTests.ResourceCapTest` — Phase 3 Axiom Fences & Execution Tests (`ResourceCap`, `ResourceCapProof`, `Mail`)

1. **Standard-axiom `#guard_msgs in #print axioms` fences** covering every formal theorem in
   `IxOS.ResourceCapProof` and `IxOS.Mail` plus the shipped pure-Ix actor entrypoint
   `IxOS.Mail.runMailSipActor` (exclusively `[propext, Classical.choice, Quot.sound]` or
   empty — zero `sorry`, zero `native_decide`, zero `bv_decide`, zero custom axioms).
2. **Executable positive & adversarial test suite (`runTests`)** exercising `MonitorState.step`,
   `ResourceCapState`, `IxOS.Mail.evalLendingPolicy`, `IxOS.Mail.stepMailBroker`, and
   `IxOS.Mail.runMailSipActor`:
   - `CoreSetCap` separation algebra & housekeeping core reservation (`0x3` vs `0xFC`);
   - `BenchCap` quiet-machine benchmark mode, attestation & housekeeping preservation;
   - Zero-race Capability Mail GPU lending, `.inMail` exclusivity & mandatory VRAM scrubs;
   - Automatic reclamation on `exitSip`, `killSip`, `killAccount`, `revokeResourceLease`,
     and unread-mail TTL expiry (`tickResources`);
   - Pure-Ix `IxOS.Mail` lending policy, broker exclusivity & `CapActorStep` SIP actor.
-/

set_option autoImplicit false

namespace IxOSTests.ResourceCapTest

open IxOS
open IxOS.Mail
open IxOS.Steward (CapActorEvent CapActorStep)

/-! ## 1. Standard-Axiom Fences -/

-- `IxOS.ResourceCapProof` (24 theorems)

/-- info: 'IxOS.computeMaskOf_disjoint_housekeeping' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.computeMaskOf_disjoint_housekeeping

/-- info: 'IxOS.computeMaskOf_union_housekeeping' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.computeMaskOf_union_housekeeping

/-- info: 'IxOS.coreSet_split_disjoint_and_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.coreSet_split_disjoint_and_union

/-- info: 'IxOS.coreSet_merge_disjoint_housekeeping' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.coreSet_merge_disjoint_housekeeping

/-- info: 'IxOS.housekeeping_never_throttled_in_bench_mode' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.housekeeping_never_throttled_in_bench_mode

/-- info: 'IxOS.bench_mode_throttles_competing_compute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.bench_mode_throttles_competing_compute

/-- info: 'IxOS.inMail_lease_has_no_effective_holder' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxOS.inMail_lease_has_no_effective_holder

/-- info: 'IxOS.mintLease_rejects_when_live_lease_exists' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxOS.mintLease_rejects_when_live_lease_exists

/-- info: 'IxOS.sendLeaseOfferMail_rejects_when_live_lease_exists' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxOS.sendLeaseOfferMail_rejects_when_live_lease_exists

/-- info: 'IxOS.revokeLease_rejects_non_lender' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.revokeLease_rejects_non_lender

/-- info: 'IxOS.returnLease_rejects_non_borrower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.returnLease_rejects_non_borrower

/-- info: 'IxOS.claimLeaseMail_rejects_wrong_recipient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.claimLeaseMail_rejects_wrong_recipient

/-- info: 'IxOS.scrubGpu_bumps_vram_epoch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.scrubGpu_bumps_vram_epoch

/-- info: 'IxOS.mintLease_gpu_scrubs_vram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.mintLease_gpu_scrubs_vram

/-- info: 'IxOS.sendLeaseOfferMail_gpu_scrubs_vram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.sendLeaseOfferMail_gpu_scrubs_vram

/-- info: 'IxOS.returnLease_gpu_scrubs_vram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.returnLease_gpu_scrubs_vram

/-- info: 'IxOS.revokeLease_gpu_scrubs_vram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.revokeLease_gpu_scrubs_vram

/-- info: 'IxOS.advanceTick_expires_due_leases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.advanceTick_expires_due_leases

/-- info: 'IxOS.advanceTick_no_live_due_leases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.advanceTick_no_live_due_leases

/-- info: 'IxOS.reclaimSipResources_clears_borrower_leases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.reclaimSipResources_clears_borrower_leases

/-- info: 'IxOS.reclaimSipResources_deactivates_bench' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.reclaimSipResources_deactivates_bench

/-- info: 'IxOS.monitor_exitSip_reclaims_borrowed_leases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.monitor_exitSip_reclaims_borrowed_leases

/-- info: 'IxOS.monitor_killSip_reclaims_borrowed_leases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.monitor_killSip_reclaims_borrowed_leases

/-- info: 'IxOS.resourceCap_non_vacuity_witness' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxOS.resourceCap_non_vacuity_witness

-- `IxOS.Mail` (24 theorems + shipped actor `runMailSipActor`)

/-- info: 'IxOS.Mail.u64LtFull_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Mail.u64LtFull_iff

/-- info: 'IxOS.Mail.u64LeFull_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Mail.u64LeFull_iff

/-- info: 'IxOS.Mail.nonZeroId_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Mail.nonZeroId_ne_zero

/-- info: 'IxOS.Mail.nextNonZeroId_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Mail.nextNonZeroId_ne_zero

/-- info: 'IxOS.Mail.evalLendingPolicy_closed_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Mail.evalLendingPolicy_closed_refuses

/-- info: 'IxOS.Mail.evalLendingPolicy_askOwner_escalates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Mail.evalLendingPolicy_askOwner_escalates

/-- info: 'IxOS.Mail.evalLendingPolicy_auto_zero_ttl_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Mail.evalLendingPolicy_auto_zero_ttl_refuses

/-- info: 'IxOS.Mail.evalLendingPolicy_auto_busy_escalates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Mail.evalLendingPolicy_auto_busy_escalates

/-- info: 'IxOS.Mail.evalLendingPolicy_auto_over_ttl_escalates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Mail.evalLendingPolicy_auto_over_ttl_escalates

/-- info: 'IxOS.Mail.evalLendingPolicy_auto_idle_within_ttl_grants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Mail.evalLendingPolicy_auto_idle_within_ttl_grants

/-- info: 'IxOS.Mail.stepMailBroker_offer_rejects_double_lease' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Mail.stepMailBroker_offer_rejects_double_lease

/-- info: 'IxOS.Mail.stepMailBroker_request_rejects_double_lease' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Mail.stepMailBroker_request_rejects_double_lease

/-- info: 'IxOS.Mail.stepMailBroker_return_rejects_wrong_borrower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Mail.stepMailBroker_return_rejects_wrong_borrower

/-- info: 'IxOS.Mail.stepMailBroker_revoke_rejects_non_lender' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Mail.stepMailBroker_revoke_rejects_non_lender

/-- info: 'IxOS.Mail.stepMailBroker_setPolicy_rejects_non_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Mail.stepMailBroker_setPolicy_rejects_non_owner

/-- info: 'IxOS.Mail.stepMailBroker_setBusy_rejects_non_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Mail.stepMailBroker_setBusy_rejects_non_owner

/-- info: 'IxOS.Mail.stepMailBroker_closed_request_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Mail.stepMailBroker_closed_request_refuses

/-- info: 'IxOS.Mail.stepMailBroker_closed_offer_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Mail.stepMailBroker_closed_offer_refuses

/-- info: 'IxOS.Mail.stepMailBroker_autoGrant_establishes_lease' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Mail.stepMailBroker_autoGrant_establishes_lease

/-- info: 'IxOS.Mail.stepMailBroker_return_clears_lease' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Mail.stepMailBroker_return_clears_lease

/-- info: 'IxOS.Mail.stepMailBroker_revoke_clears_lease' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Mail.stepMailBroker_revoke_clears_lease

/-- info: 'IxOS.Mail.runMailSipActor_init_recvs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Mail.runMailSipActor_init_recvs

/-- info: 'IxOS.Mail.runMailSipActor_waitReq_dispatches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Mail.runMailSipActor_waitReq_dispatches

/-- info: 'IxOS.Mail.runMailSipActor_quit_exits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Mail.runMailSipActor_quit_exits

/-- info: 'IxOS.Mail.runMailSipActor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Mail.runMailSipActor

/-! ## 2. Test Helpers -/

private def check (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL [ResourceCapTest]: {label}")

private def isRejected : MonitorResp → Bool
  | .rejected _ => true
  | _           => false

private def testEntryAddr : Digest :=
  Digest.ofNats 0xA1 0xB2 0xC3 0xD4

private def testCodeMod : CodeModule :=
  { id            := 0
    elfHash       := Digest.ofNats 0x11 0x22 0x33 0x44
    envRoot       := Digest.ofNats 0x55 0x66 0x77 0x88
    targetAddr    := testEntryAddr
    codeBase      := 0x400000
    textSize      := 4096
    ring0Admitted := true
    entries       :=
      [{ targetAddr := testEntryAddr
         textOffset := 0
         kind       := .actor
         params     := []
         retType    := Digest.ofNats 1 0 0 0 }] }

/-- Boot an 8-core `MonitorState` with an admitted module, spawn `n` live SIPs
(`0 .. n - 1`), and run `.initResourceCaps 2 1 0` (2 housekeeping cores `0x3`,
6 compute cores `0xFC`, 1 GPU `0`, root holder `0`). -/
private def bootEightCoreMonitor (numSips : Nat) : IO (MonitorState × CodeId × List SipId) := do
  let mem := MemPool.mkUniform 0x1000000 4096 16 8
  let st0 := MonitorState.init 8 mem
  let (st1, rAdmit) := st0.step (.admitCode testCodeMod)
  let codeId ← match rAdmit with
    | .codeAdmitted cid _ => pure cid
    | other => throw (IO.userError s!"FAIL [ResourceCapTest]: admitCode failed: {repr other}")
  let mut st := st1
  let mut sips : List SipId := []
  for i in List.range numSips do
    let stackBase : UInt64 := 0x2000000 + UInt64.ofNat (i * 0x10000)
    let (st', rSpawn) := st.step (.spawnSip codeId 1000 stackBase 8192)
    match rSpawn with
    | .sipSpawned sid =>
      st := st'
      sips := sips ++ [sid]
    | other => throw (IO.userError s!"FAIL [ResourceCapTest]: spawnSip failed: {repr other}")
  let rootSip := sips.headD 0
  let (stInit, rInit) := st.step (.initResourceCaps 2 1 rootSip)
  check "initResourceCaps 2 hk cores, 1 GPU succeeds" (rInit == .ok)
  pure (stInit, codeId, sips)

/-! ## 3. Test Suite 1: `CoreSetCap` Separation Algebra & Housekeeping Reservation -/

private def testCoreSetCap : IO Unit := do
  let (st0, _, sips) ← bootEightCoreMonitor 3
  let rootSip := sips[0]!
  let borrowerA := sips[1]!

  check "8-core monitor initialized with housekeepingMask=0x3 and computeMask=0xFC"
    (st0.resCaps.numCores == 8 &&
     st0.resCaps.housekeepingMask == 0x3 &&
     st0.resCaps.computeMask == 0xFC &&
     st0.resCaps.rootHolder == rootSip &&
     (st0.resCaps.housekeepingMask &&& st0.resCaps.computeMask) == 0 &&
     (st0.resCaps.housekeepingMask ||| st0.resCaps.computeMask) == 0xFF)
  check "initial compute CoreSetToken 0 holds full computeMask 0xFC"
    (match st0.resCaps.findCoreToken? 0 with
     | some tok => tok.mask == 0xFC && tok.rootOwner == rootSip
     | none => false)

  -- Negative controls: housekeeping overlap, empty/full subset, non-owner, dead SIP
  let (_, rHk0) := st0.step (.splitCoreSet rootSip 0 0x01)
  let (_, rHk1) := st0.step (.splitCoreSet rootSip 0 0x02)
  let (_, rHkMix) := st0.step (.splitCoreSet rootSip 0 0x05)
  let (_, rEmpty) := st0.step (.splitCoreSet rootSip 0 0x00)
  let (_, rFull) := st0.step (.splitCoreSet rootSip 0 0xFC)
  let (_, rNonOwner) := st0.step (.splitCoreSet borrowerA 0 0x0C)
  let (_, rDeadRoot) := st0.step (.initResourceCaps 2 1 999)
  check "splitCoreSet rejects core 0 (housekeeping)" (isRejected rHk0)
  check "splitCoreSet rejects core 1 (housekeeping)" (isRejected rHk1)
  check "splitCoreSet rejects mask overlapping housekeeping (0x05)" (isRejected rHkMix)
  check "splitCoreSet rejects empty subMask (0x00)" (isRejected rEmpty)
  check "splitCoreSet rejects non-proper full mask (0xFC)" (isRejected rFull)
  check "splitCoreSet rejects non-owner caller" (isRejected rNonOwner)
  check "initResourceCaps rejects non-live rootSip" (isRejected rDeadRoot)

  -- Positive: split 0xFC into 0x0C (cores 2-3) and 0xF0 (cores 4-7)
  let (st1, rSplit) := st0.step (.splitCoreSet rootSip 0 0x0C)
  let (idA, idB) ← match rSplit with
    | .coreSetSplit a b => pure (a, b)
    | other => throw (IO.userError s!"FAIL [ResourceCapTest]: splitCoreSet failed: {repr other}")
  let tokA ← match st1.resCaps.findCoreToken? idA with
    | some t => pure t
    | none => throw (IO.userError "FAIL [ResourceCapTest]: missing tokA after split")
  let tokB ← match st1.resCaps.findCoreToken? idB with
    | some t => pure t
    | none => throw (IO.userError "FAIL [ResourceCapTest]: missing tokB after split")
  check "split produces disjoint 0x0C and 0xF0 unioning to 0xFC, both disjoint from 0x3"
    (tokA.mask == 0x0C &&
     tokB.mask == 0xF0 &&
     (tokA.mask &&& tokB.mask) == 0 &&
     (tokA.mask ||| tokB.mask) == 0xFC &&
     (tokA.mask &&& 0x3) == 0 &&
     (tokB.mask &&& 0x3) == 0 &&
     (st1.resCaps.findCoreToken? 0).isNone)

  -- Negative control: cannot split or merge a CoreSetToken while actively leased
  let (st2, rLease) := st1.step (.mintResourceLease rootSip borrowerA (.coreSet idB) 25)
  let lidB ← match rLease with
    | .leaseMinted lid _ => pure lid
    | other => throw (IO.userError s!"FAIL [ResourceCapTest]: mint coreSet lease failed: {repr other}")
  let (_, rSplitLeasedRoot) := st2.step (.splitCoreSet rootSip idB 0x30)
  let (_, rSplitLeasedBorr) := st2.step (.splitCoreSet borrowerA idB 0x30)
  let (_, rMergeLeased) := st2.step (.mergeCoreSet rootSip idA idB)
  check "cannot split CoreSetToken while actively leased (root)" (isRejected rSplitLeasedRoot)
  check "cannot split CoreSetToken while actively leased (borrower)" (isRejected rSplitLeasedBorr)
  check "cannot merge CoreSetToken while actively leased" (isRejected rMergeLeased)

  -- Return lease on idB, then test merge negative controls and positive merge back to 0xFC
  let (st3, rRet) := st2.step (.returnResourceLease borrowerA lidB)
  check "borrower returns coreSet lease cleanly" (rRet == .ok)

  let (_, rMergeSelf) := st3.step (.mergeCoreSet rootSip idA idA)
  let (_, rMergeNonOwner) := st3.step (.mergeCoreSet borrowerA idA idB)
  check "mergeCoreSet rejects merging same token with itself" (isRejected rMergeSelf)
  check "mergeCoreSet rejects non-owner caller" (isRejected rMergeNonOwner)

  -- Negative control: merging two distinct tokens with overlapping masks fails closed
  let overlapRc : ResourceCapState :=
    { st3.resCaps with
      coreTokens :=
        [{ id := 10, rootOwner := rootSip, mask := 0x0C },
         { id := 11, rootOwner := rootSip, mask := 0x18 }] }
  check "mergeCoreSet rejects distinct tokens with overlapping bitmasks (0x0C & 0x18 != 0)"
    (match overlapRc.mergeCoreSet rootSip 10 11 with
     | .error _ => true
     | .ok _ => false)

  -- Positive: merge disjoint tokens idA (0x0C) and idB (0xF0) back into 0xFC
  let (st4, rMerge) := st3.step (.mergeCoreSet rootSip idA idB)
  let idM ← match rMerge with
    | .coreSetMerged m => pure m
    | other => throw (IO.userError s!"FAIL [ResourceCapTest]: mergeCoreSet failed: {repr other}")
  check "merged CoreSetToken restores full computeMask 0xFC disjoint from 0x3"
    (match st4.resCaps.findCoreToken? idM with
     | some tokM =>
       tokM.mask == 0xFC &&
       (tokM.mask &&& 0x3) == 0 &&
       (st4.resCaps.findCoreToken? idA).isNone &&
       (st4.resCaps.findCoreToken? idB).isNone
     | none => false)

/-! ## 4. Test Suite 2: `BenchCap` Quiet-Benchmark Mode & Housekeeping Preservation -/

private def testBenchCap : IO Unit := do
  let (st0, _, sips) ← bootEightCoreMonitor 4
  let rootSip := sips[0]!
  let hkSip := sips[1]!
  let computeSipA := sips[2]!
  let computeSipB := sips[3]!

  -- Negative controls: non-holder activation and housekeeping overlap
  let (_, rNonHolder) := st0.step (.activateBench computeSipA 0x0C)
  let (_, rOverlap0) := st0.step (.activateBench rootSip 0x01)
  let (_, rOverlap1) := st0.step (.activateBench rootSip 0x06)
  let (_, rOverlapBoth) := st0.step (.activateBench rootSip 0x03)
  let (_, rDeactInactive) := st0.step (.deactivateBench rootSip)
  check "non-holder cannot activate BenchCap" (isRejected rNonHolder)
  check "activateBench rejects exclusiveCoreMask overlapping core 0" (isRejected rOverlap0)
  check "activateBench rejects exclusiveCoreMask overlapping core 1" (isRejected rOverlap1)
  check "activateBench rejects exclusiveCoreMask matching housekeepingMask 0x03" (isRejected rOverlapBoth)
  check "deactivateBench rejects when bench mode is inactive" (isRejected rDeactInactive)

  -- Positive: activate BenchCap on compute cores 0xF0
  let (st1, rAct) := st0.step (.activateBench rootSip 0xF0)
  let att ← match rAct with
    | .benchActivated a => pure a
    | other => throw (IO.userError s!"FAIL [ResourceCapTest]: activateBench failed: {repr other}")
  check "activateBench produces valid BenchAttestation"
    (att.holderSip == rootSip &&
     att.benchEpoch == 1 &&
     att.exclusiveCoreMask == 0xF0 &&
     att.housekeepingMask == 0x3 &&
     att.competingThrottled == true &&
     st1.resCaps.bench.active == true &&
     st1.resCaps.bench.activeHolder? == some rootSip)

  -- Verify effectiveFuelWeight: housekeeping & bench holder keep baseWeight; competing compute -> 0
  check "effectiveFuelWeight preserves baseWeight for housekeeping SIPs in bench mode"
    (st1.resCaps.effectiveFuelWeight hkSip true 100 == 100 &&
     st1.resCaps.effectiveFuelWeight computeSipA true 42 == 42)
  check "effectiveFuelWeight preserves baseWeight for active BenchCap holder"
    (st1.resCaps.effectiveFuelWeight rootSip false 100 == 100)
  check "effectiveFuelWeight throttles competing non-housekeeping compute SIPs to 0"
    (st1.resCaps.effectiveFuelWeight computeSipA false 100 == 0 &&
     st1.resCaps.effectiveFuelWeight computeSipB false 75 == 0)

  -- Negative control: non-holder non-root cannot deactivate
  let (_, rBadDeact) := st1.step (.deactivateBench computeSipA)
  check "unauthorized SIP cannot deactivate BenchCap" (isRejected rBadDeact)

  -- Positive: deactivate BenchCap restores competing compute fuel weight
  let (st2, rDeact) := st1.step (.deactivateBench rootSip)
  check "deactivateBench clears bench mode and restores compute SIP fuel weights"
    (rDeact == .ok &&
     st2.resCaps.bench.active == false &&
     st2.resCaps.bench.activeHolder? == none &&
     st2.resCaps.effectiveFuelWeight computeSipA false 100 == 100 &&
     st2.resCaps.effectiveFuelWeight computeSipB false 75 == 75)

/-! ## 5. Test Suite 3: Zero-Race Capability Mail GPU Lending & Mandatory VRAM Scrub -/

private def testCapMailGpuLending : IO Unit := do
  let (st0, _, sips) ← bootEightCoreMonitor 3
  let rootSip := sips[0]!
  let borrowerA := sips[1]!
  let borrowerB := sips[2]!

  check "GPU 0 starts clean at vramEpoch=0, scrubCount=0 owned by rootSip"
    (match st0.resCaps.findGpu? 0 with
     | some g =>
       g.rootOwner == rootSip && g.vramEpoch == 0 && g.scrubCount == 0 &&
       g.quiesced == true && g.dirtyBy? == none &&
       st0.resCaps.effectiveHolder? (.gpu 0) == some rootSip
     | none => false)

  -- Check markGpuDirty directly: unauthorized caller fails closed; holder dirties VRAM
  check "markGpuDirty rejects non-holder and marks dirty for holder"
    (match st0.resCaps.markGpuDirty borrowerA 0 with
     | .error _ =>
       match st0.resCaps.markGpuDirty rootSip 0 with
       | .ok rcDirty =>
         match rcDirty.findGpu? 0 with
         | some g => g.quiesced == false && g.dirtyBy? == some rootSip
         | none => false
       | .error _ => false
     | .ok _ => false)

  -- Step 1: borrowerA sends Capability Mail lease request for .gpu 0 to rootSip
  let (st1, rReq) := st0.step (.sendCapMailRequest borrowerA rootSip (.gpu 0) 50 "vram-job")
  let reqMid ← match rReq with
    | .capMailSent mid none => pure mid
    | other => throw (IO.userError s!"FAIL [ResourceCapTest]: sendCapMailRequest failed: {repr other}")
  check "requestLease mail delivered unread to rootSip"
    (match st1.resCaps.findMail? reqMid with
     | some m =>
       m.fromSip == borrowerA && m.toSip == rootSip && !m.claimed &&
       m.kind == .requestLease (.gpu 0) 50 "vram-job"
     | none => false)

  -- Step 2: rootSip sends Capability Mail offer for .gpu 0 (ttl = 50) to borrowerA
  let (st2, rOffer) := st1.step (.sendCapMailOffer rootSip borrowerA (.gpu 0) 50)
  let (offerMid, leaseId) ← match rOffer with
    | .capMailSent mid (some lid) => pure (mid, lid)
    | other => throw (IO.userError s!"FAIL [ResourceCapTest]: sendCapMailOffer failed: {repr other}")
  check "sendCapMailOffer scrubs GPU (vramEpoch 0->1, scrubCount=1), marks .inMail, effectiveHolder?=none"
    (match st2.resCaps.findGpu? 0, st2.resCaps.findLease? leaseId with
     | some g, some l =>
       g.vramEpoch == 1 &&
       g.scrubCount == 1 &&
       g.quiesced == true &&
       g.dirtyBy? == none &&
       l.state == .inMail offerMid &&
       l.lender == rootSip &&
       l.borrower == borrowerA &&
       l.expiresAtTick == st2.resCaps.currentTick + 50 &&
       st2.resCaps.effectiveHolder? (.gpu 0) == none &&
       st2.resCaps.canLend rootSip (.gpu 0) == false
     | _, _ => false)

  -- Negative controls while .inMail
  let (_, rDoubleOffer) := st2.step (.sendCapMailOffer rootSip borrowerB (.gpu 0) 50)
  let (_, rDoubleMint) := st2.step (.mintResourceLease rootSip borrowerB (.gpu 0) 50)
  let (_, rStealClaim) := st2.step (.claimCapMailLease borrowerB offerMid)
  let (_, rLenderClaim) := st2.step (.claimCapMailLease rootSip offerMid)
  let (_, rPrematureRet) := st2.step (.returnResourceLease borrowerA leaseId)
  check "double-lending .gpu 0 via sendCapMailOffer while .inMail fails closed" (isRejected rDoubleOffer)
  check "double-lending .gpu 0 via mintResourceLease while .inMail fails closed" (isRejected rDoubleMint)
  check "borrowerB stealing borrowerA's offer mail via claimCapMailLease fails closed" (isRejected rStealClaim)
  check "rootSip claiming its own offer mail fails closed" (isRejected rLenderClaim)
  check "borrowerA cannot return lease before claiming it (.inMail)" (isRejected rPrematureRet)

  -- Step 3: borrowerA claims the offer mail -> lease becomes .active
  let (st3, rClaim) := st2.step (.claimCapMailLease borrowerA offerMid)
  check "borrowerA claims mail -> lease becomes .active and effectiveHolder?=some borrowerA"
    (rClaim == .capMailClaimed leaseId &&
     (match st3.resCaps.findLease? leaseId with
      | some l => l.state == .active
      | none => false) &&
     (match st3.resCaps.findMail? offerMid with
      | some m => m.claimed == true
      | none => false) &&
     st3.resCaps.effectiveHolder? (.gpu 0) == some borrowerA)

  -- Negative controls while .active
  let (_, rDoubleClaim) := st3.step (.claimCapMailLease borrowerA offerMid)
  let (_, rDoubleActive) := st3.step (.mintResourceLease rootSip borrowerB (.gpu 0) 20)
  let (_, rWrongReturn) := st3.step (.returnResourceLease borrowerB leaseId)
  let (_, rWrongRevoke) := st3.step (.revokeResourceLease borrowerB leaseId "hijack")
  let (_, rBorrRevoke) := st3.step (.revokeResourceLease borrowerA leaseId "self-revoke")
  let (_, rLenderRet) := st3.step (.returnResourceLease rootSip leaseId)
  check "double-claiming already claimed offer mail fails closed" (isRejected rDoubleClaim)
  check "double-lending while lease is .active fails closed" (isRejected rDoubleActive)
  check "borrowerB cannot return borrowerA's active lease" (isRejected rWrongReturn)
  check "borrowerB cannot revoke borrowerA's active lease" (isRejected rWrongRevoke)
  check "borrowerA cannot revoke its own borrowed lease (must return)" (isRejected rBorrRevoke)
  check "rootSip cannot call returnResourceLease on borrowerA's lease" (isRejected rLenderRet)

  -- Step 4: borrowerA voluntarily returns lease -> vramEpoch 1->2, scrubCount=2, receipt mailed
  let (st4, rRet) := st3.step (.returnResourceLease borrowerA leaseId)
  check "returnResourceLease scrubs GPU (vramEpoch 1->2, scrubCount=2), restores rootSip, delivers receipt"
    (rRet == .ok &&
     (match st4.resCaps.findGpu? 0, st4.resCaps.findLease? leaseId with
      | some g, some l =>
        g.vramEpoch == 2 &&
        g.scrubCount == 2 &&
        g.quiesced == true &&
        g.dirtyBy? == none &&
        l.state == .returned
      | _, _ => false) &&
     st4.resCaps.effectiveHolder? (.gpu 0) == some rootSip &&
     st4.resCaps.canLend rootSip (.gpu 0) == true &&
     (st4.resCaps.unreadMailFor rootSip).any fun m =>
       m.fromSip == borrowerA &&
       m.toSip == rootSip &&
       m.kind == .returnLease leaseId (.gpu 0))

/-! ## 6. Test Suite 4: Automatic Reclamation (`exitSip`, `killSip`, `killAccount`, `revoke`, TTL) -/

private def testReclamationAndExpiry : IO Unit := do
  let (st0, _, sips) ← bootEightCoreMonitor 4
  let rootSip := sips[0]!
  let borrowerA := sips[1]!
  let borrowerB := sips[2]!
  let borrowerC := sips[3]!

  -- 4a. `exitSip` reclaims BOTH .gpu 0 and active .bench leases, resets bench, scrubs GPU
  let (st1, rGpuL) := st0.step (.mintResourceLease rootSip borrowerA (.gpu 0) 40)
  let gpuLid ← match rGpuL with
    | .leaseMinted lid _ => pure lid
    | other => throw (IO.userError s!"FAIL [ResourceCapTest]: mint gpu lease failed: {repr other}")
  let (st2, rBenchL) := st1.step (.mintResourceLease rootSip borrowerA .bench 40)
  let benchLid ← match rBenchL with
    | .leaseMinted lid _ => pure lid
    | other => throw (IO.userError s!"FAIL [ResourceCapTest]: mint bench lease failed: {repr other}")
  let (st3, rActB) := st2.step (.activateBench borrowerA 0x0C)
  check "borrowerA activates leased BenchCap and holds both .gpu 0 and .bench"
    (match rActB with
     | .benchActivated att =>
       att.holderSip == borrowerA &&
       st3.resCaps.bench.active == true &&
       st3.resCaps.bench.activeHolder? == some borrowerA &&
       st3.resCaps.effectiveHolder? (.gpu 0) == some borrowerA &&
       st3.resCaps.effectiveFuelWeight borrowerB false 50 == 0 &&
       st3.resCaps.effectiveFuelWeight borrowerB true 50 == 50
     | _ => false)
  let gpuEpochBeforeExit := (st3.resCaps.findGpu? 0).map (·.vramEpoch) |>.getD 0
  let gpuScrubBeforeExit := (st3.resCaps.findGpu? 0).map (·.scrubCount) |>.getD 0

  let (st4, rExit) := st3.step (.exitSip borrowerA 0)
  check "exitSip reclaims BOTH .gpu 0 and .bench leases, resets bench.active, scrubs GPU, restores rootSip"
    (rExit == .ok &&
     (match st4.resCaps.findLease? gpuLid, st4.resCaps.findLease? benchLid with
      | some lg, some lb => lg.state == .reclaimedOnExit && lb.state == .reclaimedOnExit
      | _, _ => false) &&
     st4.resCaps.liveLeasesForBorrower borrowerA == [] &&
     st4.resCaps.bench.active == false &&
     st4.resCaps.bench.activeHolder? == none &&
     (match st4.resCaps.findGpu? 0 with
      | some g =>
        g.vramEpoch == gpuEpochBeforeExit + 1 &&
        g.scrubCount == gpuScrubBeforeExit + 1 &&
        g.quiesced == true &&
        g.dirtyBy? == none
      | none => false) &&
     st4.resCaps.effectiveHolder? (.gpu 0) == some rootSip &&
     st4.resCaps.effectiveHolder? .bench == some rootSip)

  -- 4b. `killSip` on an active `.coreSet` lease automatically reclaims it
  let (st5, rCoreL) := st4.step (.mintResourceLease rootSip borrowerB (.coreSet 0) 30)
  let coreLid ← match rCoreL with
    | .leaseMinted lid _ => pure lid
    | other => throw (IO.userError s!"FAIL [ResourceCapTest]: mint coreSet lease failed: {repr other}")
  check "borrowerB holds active .coreSet 0 lease prior to killSip"
    (st5.resCaps.effectiveHolder? (.coreSet 0) == some borrowerB)
  let (st6, rKill) := st5.step (.killSip borrowerB .oom)
  check "killSip .oom automatically reclaims active .coreSet lease back to rootSip"
    (rKill == .ok &&
     (match st6.resCaps.findLease? coreLid with
      | some l => l.state == .reclaimedOnExit
      | none => false) &&
     st6.resCaps.liveLeasesForBorrower borrowerB == [] &&
     st6.resCaps.effectiveHolder? (.coreSet 0) == some rootSip &&
     st6.resCaps.canLend rootSip (.coreSet 0) == true)

  -- 4c. `killAccount` reclaims both active and unread `.inMail` leases across account SIPs
  -- Create root account 0 first so the dedicated tenant account gets a distinct AccountId (1)
  -- and killing the tenant account leaves `rootSip` and `borrowerC` (account 0) alive.
  let (st7a, rRootAcct) := st6.step (.createAccount 0 (Digest.ofNats 0 0 0 1) none 16 1)
  check "createAccount for root account 0 succeeds" (rRootAcct == .accountCreated 0)
  let (st7, rAcct) := st7a.step (.createAccount 42 (Digest.ofNats 9 8 7 6) (some 0) 8 1)
  let acctId ← match rAcct with
    | .accountCreated aid => pure aid
    | other => throw (IO.userError s!"FAIL [ResourceCapTest]: createAccount failed: {repr other}")
  check "tenant account has distinct AccountId != 0" (acctId != 0)
  let (st8, rSp1) := st7.step (.spawnEntry none acctId testEntryAddr [] 1000 0x3000000 8192)
  let acctSip1 ← match rSp1 with
    | .sipSpawned sid => pure sid
    | other => throw (IO.userError s!"FAIL [ResourceCapTest]: spawnEntry 1 failed: {repr other}")
  let (st9, rSp2) := st8.step (.spawnEntry none acctId testEntryAddr [] 1000 0x3010000 8192)
  let acctSip2 ← match rSp2 with
    | .sipSpawned sid => pure sid
    | other => throw (IO.userError s!"FAIL [ResourceCapTest]: spawnEntry 2 failed: {repr other}")
  let (st10, rAcctGpu) := st9.step (.mintResourceLease rootSip acctSip1 (.gpu 0) 25)
  let acctGpuLid ← match rAcctGpu with
    | .leaseMinted lid _ => pure lid
    | other => throw (IO.userError s!"FAIL [ResourceCapTest]: mint acct gpu failed: {repr other}")
  let (st11, rAcctBench) := st10.step (.sendCapMailOffer rootSip acctSip2 .bench 25)
  let (acctBenchMid, acctBenchLid) ← match rAcctBench with
    | .capMailSent mid (some lid) => pure (mid, lid)
    | other => throw (IO.userError s!"FAIL [ResourceCapTest]: offer acct bench failed: {repr other}")
  let gpuEpochBeforeKillAcct := (st11.resCaps.findGpu? 0).map (·.vramEpoch) |>.getD 0

  let (st12, rKillAcct) := st11.step (.killAccount acctId .monitorKill)
  check "killAccount reclaims active .gpu 0 and unread .inMail .bench leases, scrubs GPU, spares other accounts"
    (rKillAcct == .ok &&
     st12.isLiveSip rootSip &&
     st12.isLiveSip borrowerC &&
     !st12.isLiveSip acctSip1 &&
     !st12.isLiveSip acctSip2 &&
     (match st12.resCaps.findLease? acctGpuLid, st12.resCaps.findLease? acctBenchLid with
      | some lg, some lb => lg.state == .reclaimedOnExit && lb.state == .reclaimedOnExit
      | _, _ => false) &&
     (match st12.resCaps.findMail? acctBenchMid with
      | some m => m.claimed == true
      | none => false) &&
     (match st12.resCaps.findGpu? 0 with
      | some g => g.vramEpoch == gpuEpochBeforeKillAcct + 1 && g.quiesced == true
      | none => false) &&
     st12.resCaps.effectiveHolder? (.gpu 0) == some rootSip &&
     st12.resCaps.effectiveHolder? .bench == some rootSip)

  -- 4d. Unread-mail TTL expiry (`tickResources 10`)
  let gpuEpochBeforeUnread := (st12.resCaps.findGpu? 0).map (·.vramEpoch) |>.getD 0
  let (st13, rUnreadOffer) := st12.step (.sendCapMailOffer rootSip borrowerC (.gpu 0) 10)
  let (unreadMid, unreadLid) ← match rUnreadOffer with
    | .capMailSent mid (some lid) => pure (mid, lid)
    | other => throw (IO.userError s!"FAIL [ResourceCapTest]: unread offer failed: {repr other}")
  check "unread offer bumps GPU epoch and places lease in .inMail"
    ((match st13.resCaps.findGpu? 0 with
      | some g => g.vramEpoch == gpuEpochBeforeUnread + 1
      | none => false) &&
     (match st13.resCaps.findLease? unreadLid with
      | some l => l.state == .inMail unreadMid
      | none => false) &&
     st13.resCaps.effectiveHolder? (.gpu 0) == none)

  -- Tick 10 expires the unread mail lease, scrubs GPU again, restores rootSip
  let (st14, rTick) := st13.step (.tickResources 10)
  check "tickResources 10 expires unread .inMail lease, scrubs GPU, and restores rootSip"
    (rTick == .ok &&
     (match st14.resCaps.findLease? unreadLid with
      | some l => l.state == .expired
      | none => false) &&
     (match st14.resCaps.findMail? unreadMid with
      | some m => m.claimed == true
      | none => false) &&
     (match st14.resCaps.findGpu? 0 with
      | some g => g.vramEpoch == gpuEpochBeforeUnread + 2 && g.quiesced == true
      | none => false) &&
     st14.resCaps.effectiveHolder? (.gpu 0) == some rootSip)

  -- Late claim by borrowerC after TTL expiry must fail closed
  let (_, rLateClaim) := st14.step (.claimCapMailLease borrowerC unreadMid)
  check "late claimCapMailLease after TTL expiry fails closed" (isRejected rLateClaim)

  -- 4e. Explicit `revokeResourceLease` on active lease
  let (st15, rRevTarget) := st14.step (.mintResourceLease rootSip borrowerC (.gpu 0) 50)
  let revLid ← match rRevTarget with
    | .leaseMinted lid _ => pure lid
    | other => throw (IO.userError s!"FAIL [ResourceCapTest]: mint for revoke failed: {repr other}")
  let gpuEpochBeforeRevoke := (st15.resCaps.findGpu? 0).map (·.vramEpoch) |>.getD 0
  let gpuScrubBeforeRevoke := (st15.resCaps.findGpu? 0).map (·.scrubCount) |>.getD 0

  let (st16, rRevoke) := st15.step (.revokeResourceLease rootSip revLid "owner-preempt")
  check "revokeResourceLease marks .revoked, scrubs GPU, restores rootSip, delivers revokeNotice mail"
    (rRevoke == .ok &&
     (match st16.resCaps.findLease? revLid with
      | some l => l.state == .revoked
      | none => false) &&
     (match st16.resCaps.findGpu? 0 with
      | some g =>
        g.vramEpoch == gpuEpochBeforeRevoke + 1 &&
        g.scrubCount == gpuScrubBeforeRevoke + 1 &&
        g.quiesced == true &&
        g.dirtyBy? == none
      | none => false) &&
     st16.resCaps.effectiveHolder? (.gpu 0) == some rootSip &&
     (st16.resCaps.unreadMailFor borrowerC).any fun m =>
       m.fromSip == rootSip &&
       m.toSip == borrowerC &&
       m.kind == .revokeNotice revLid (.gpu 0) "owner-preempt")

/-! ## 7. Test Suite 5: Pure-Ix `IxOS.Mail` SIP Actor & Lending Policy -/

private def testPureIxMailActor : IO Unit := do
  -- 5a. `evalLendingPolicy` decision matrix
  check "evalLendingPolicy: .closed unconditionally refuses"
    (evalLendingPolicy (.closed 0) false 10 == .refusePolicy &&
     evalLendingPolicy (.closed 0) true 10 == .refusePolicy &&
     evalLendingPolicy (.closed 0) false 0 == .refusePolicy)
  check "evalLendingPolicy: .askOwner unconditionally escalates"
    (evalLendingPolicy (.askOwner 0) false 10 == .escalateOwner &&
     evalLendingPolicy (.askOwner 0) true 60 == .escalateOwner &&
     evalLendingPolicy (.askOwner 0) false 0 == .escalateOwner)
  check "evalLendingPolicy: .autoWhenIdle 60 grants iff idle & 0 < ttl <= 60; refuses 0; escalates busy or > 60"
    (evalLendingPolicy (.autoWhenIdle 60) false 60 == .autoGrant &&
     evalLendingPolicy (.autoWhenIdle 60) false 1 == .autoGrant &&
     evalLendingPolicy (.autoWhenIdle 60) true 30 == .escalateOwner &&
     evalLendingPolicy (.autoWhenIdle 60) false 61 == .escalateOwner &&
     evalLendingPolicy (.autoWhenIdle 60) false 0x8000000000000001 == .escalateOwner &&
     evalLendingPolicy (.autoWhenIdle 60) false 0 == .refusePolicy &&
     evalLendingPolicy (.autoWhenIdle 60) true 0 == .refusePolicy)

  -- 5b. `stepMailBroker` end-to-end exclusivity, authorization, and lifecycle
  let owner : UInt64 := 10
  let peerA : UInt64 := 20
  let peerB : UInt64 := 30
  let b0 := MailBrokerState.init owner

  -- Non-owner cannot mutate policy or busy state
  let (bBadPol, rBadPol) := stepMailBroker b0 (.setPolicy peerA (.autoWhenIdle 60))
  let (bBadBusy, rBadBusy) := stepMailBroker b0 (.setBusy peerA 1)
  check "stepMailBroker rejects non-owner setPolicy and setBusy with zero state change"
    (bBadPol == b0 && rBadPol == .rejected errMailPerm "only owner may update lending policy" &&
     bBadBusy == b0 && rBadBusy == .rejected errMailPerm "only owner may update busy state")

  -- Default `.askOwner 0` escalates without activating a lease
  let (bEsc, rEsc) := stepMailBroker b0 (.requestLease peerA owner (.resGpu 0) 30 "ask")
  check "stepMailBroker default .askOwner escalates without setting activeLeaseId"
    (bEsc.activeLeaseId == 0 && bEsc.activeLeaseCount == 0 &&
     match rEsc with | .escalatedToOwner _ "ask" => true | _ => false)

  -- Owner switches to `.autoWhenIdle 60`
  let (b1, rSetPol) := stepMailBroker bEsc (.setPolicy owner (.autoWhenIdle 60))
  check "owner updates policy to .autoWhenIdle 60"
    (b1.policy == .autoWhenIdle 60 &&
     match rSetPol with | .accepted _ 0 "policy-updated" => true | _ => false)

  -- Auto-grant sets active lease
  let (b2, rAuto) := stepMailBroker b1 (.requestLease peerA owner (.resGpu 0) 45 "gpu-work")
  let autoLid ← match rAuto with
    | .accepted _ lid "auto-granted" => pure lid
    | other => throw (IO.userError s!"FAIL [ResourceCapTest]: auto-grant failed: {repr other}")
  check "stepMailBroker auto-grant activates exclusive lease"
    (autoLid != 0 &&
     b2.activeLeaseId == autoLid &&
     b2.activeLeaseCount == 1 &&
     b2.activeBorrower == peerA &&
     b2.activeLender == owner)

  -- Double-offer and double-request refused while active
  let (bDblOff, rDblOff) := stepMailBroker b2 (.offerLease owner peerB 0 (.resGpu 0) 20)
  let (bDblReq, rDblReq) := stepMailBroker b2 (.requestLease peerB owner (.resGpu 0) 20 "dup")
  check "stepMailBroker refuses double offer and double request while lease active"
    (bDblOff == b2 && rDblOff == .rejected errMailBusy "exclusive lease already active" &&
     bDblReq == b2 && rDblReq == .rejected errMailBusy "exclusive lease already active")

  -- Wrong-borrower return and unauthorized revoke refused
  let (bBadRet, rBadRet) := stepMailBroker b2 (.returnLease peerB owner autoLid (.resGpu 0))
  let (bBadRev, rBadRev) := stepMailBroker b2 (.revokeLease peerB peerA autoLid "hijack")
  check "stepMailBroker refuses wrong-borrower return and non-lender revoke"
    (bBadRet == b2 && rBadRet == .rejected errMailPerm "only active borrower may return lease" &&
     bBadRev == b2 && rBadRev == .rejected errMailPerm "only lender or owner may revoke lease")

  -- Rightful return clears active lease
  let (b3, rGoodRet) := stepMailBroker b2 (.returnLease peerA owner autoLid (.resGpu 0))
  check "stepMailBroker rightful return clears active lease"
    (b3.activeLeaseId == 0 &&
     b3.activeLeaseCount == 0 &&
     b3.activeBorrower == 0 &&
     b3.activeLender == 0 &&
     match rGoodRet with | .accepted _ lid "lease-returned" => lid == autoLid | _ => false)

  -- Manual offer + owner revoke clears active lease
  let (b4, rManOff) := stepMailBroker b3 (.offerLease owner peerB 0 (.resBench 0) 30)
  let manLid ← match rManOff with
    | .accepted _ lid "lease-offered" => pure lid
    | other => throw (IO.userError s!"FAIL [ResourceCapTest]: manual offer failed: {repr other}")
  check "stepMailBroker manual offer sets active lease for peerB"
    (b4.activeLeaseId == manLid && b4.activeBorrower == peerB && b4.activeLender == owner)

  let (b5, rOwnerRev) := stepMailBroker b4 (.revokeLease owner peerB manLid "preempt")
  check "stepMailBroker owner revoke clears active lease"
    (b5.activeLeaseId == 0 &&
     b5.activeLeaseCount == 0 &&
     b5.activeBorrower == 0 &&
     b5.activeLender == 0 &&
     match rOwnerRev with | .accepted _ lid "lease-revoked" => lid == manLid | _ => false)

  -- `.closed` policy refuses BOTH `requestLease` AND `offerLease`
  let bClosed := MailBrokerState.initClosed owner
  let (bClReq, rClReq) := stepMailBroker bClosed (.requestLease peerA owner (.resGpu 0) 10 "try")
  let (bClOff, rClOff) := stepMailBroker bClosed (.offerLease owner peerA 0 (.resGpu 0) 10)
  check "stepMailBroker .closed policy refuses both requestLease and offerLease"
    (bClReq == bClosed && rClReq == .rejected errMailAcces "lending policy refused request" &&
     bClOff == bClosed && rClOff == .rejected errMailAcces "lending policy is closed")

  -- 5c. `runMailSipActor` init / dispatch / quit transitions
  let sInit := runMailSipActor .init .init
  let stWait0 ← match sInit with
    | CapActorStep.recv 0 next => pure next
    | _ => throw (IO.userError "FAIL [ResourceCapTest]: runMailSipActor init did not recv on ch0")

  let sPol := runMailSipActor stWait0 (.okObj (.setPolicy 0 (.autoWhenIdle 60)) 0)
  let stWaitSend1 ← match sPol with
    | CapActorStep.sendFrozen 1 (.accepted _ 0 "policy-updated") next => pure next
    | _ => throw (IO.userError "FAIL [ResourceCapTest]: actor setPolicy dispatch mismatch")

  let stWait1 ← match runMailSipActor stWaitSend1 (.okWord 0) with
    | CapActorStep.recv 0 next => pure next
    | _ => throw (IO.userError "FAIL [ResourceCapTest]: actor waitSend did not loop to recv 0")

  let sReq := runMailSipActor stWait1 (.okObj (.requestLease 2 0 (.resGpu 0) 25 "gpu") 0)
  let (actorLid, stWaitSend2) ← match sReq with
    | CapActorStep.sendFrozen 1 (.accepted _ lid "auto-granted") next => pure (lid, next)
    | _ => throw (IO.userError "FAIL [ResourceCapTest]: actor requestLease dispatch mismatch")
  check "runMailSipActor auto-granted non-zero leaseId" (actorLid != 0)

  let stWait2 ← match runMailSipActor stWaitSend2 (.okWord 0) with
    | CapActorStep.recv 0 next => pure next
    | _ => throw (IO.userError "FAIL [ResourceCapTest]: actor waitSend2 did not loop to recv 0")

  let sInbox := runMailSipActor stWait2 (.okObj (.queryInbox 0) 0)
  let stWaitSend3 ← match sInbox with
    | CapActorStep.sendFrozen 1 (.inboxSummary _ 1) next => pure next
    | _ => throw (IO.userError "FAIL [ResourceCapTest]: actor queryInbox activeLeaseCount != 1")

  let stWait3 ← match runMailSipActor stWaitSend3 (.okWord 0) with
    | CapActorStep.recv 0 next => pure next
    | _ => throw (IO.userError "FAIL [ResourceCapTest]: actor waitSend3 did not loop to recv 0")

  let sQuit := runMailSipActor stWait3 (.okObj (.quit 7) 0)
  let stWaitQuit ← match sQuit with
    | CapActorStep.sendFrozen 1 (.bye 7) next => pure next
    | _ => throw (IO.userError "FAIL [ResourceCapTest]: actor quit did not send .bye 7")

  check "runMailSipActor exits with quit code after sending .bye"
    (match runMailSipActor stWaitQuit (.okWord 0) with
     | CapActorStep.exit 7 => true
     | _ => false)

  check "runMailSipActor exits 0 cleanly on channel error/EOF"
    (match runMailSipActor stWait3 (.err 1) with
     | CapActorStep.exit 0 => true
     | _ => false)

def runTests : IO Unit := do
  testCoreSetCap
  IO.println "  [PASS] ResourceCap: CoreSetCap separation algebra & housekeeping reservation"
  testBenchCap
  IO.println "  [PASS] ResourceCap: BenchCap quiet-benchmark mode & housekeeping preservation"
  testCapMailGpuLending
  IO.println "  [PASS] ResourceCap: zero-race Capability Mail GPU lending & mandatory VRAM scrub"
  testReclamationAndExpiry
  IO.println "  [PASS] ResourceCap: reclamation on exitSip, killSip, killAccount, revoke & TTL expiry"
  testPureIxMailActor
  IO.println "  [PASS] Mail: pure-Ix lending policy, exclusive broker & CapActorStep SIP actor"
  IO.println "ALL IXOS RESOURCE CAPABILITY & MAIL TESTS PASSED!"

end IxOSTests.ResourceCapTest
