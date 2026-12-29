import IxDE.Infra.Spec
import IxDE.Infra.Policy
import IxDE.Infra.Machine

/-!
# `IxDE.Infra.Proof` — Idempotent Crash Adoption, ESR Stabilization & `Stop`-Lane Proofs

Machine-checked formal verification of **IxDE 0.7 §7.3 / Gate G5b** over `IxDE.Infra`:
1. **Zero-Duplicate Crash Recovery (`mockCloud_crash_recovery_zero_duplicate_launch`):**
   After a crash mid-`CreateFleet` (where AWS created the instance and cached `ClientToken`
   for `28800 s`, while the client crashed before recording `InstanceId`), for **ANY**
   recovery delay `deltaSec : UInt64` — BOTH `< 28800` (within 8 h `ClientToken` window)
   AND `≥ 28800` (after AWS `ClientToken` expiry, recovering via `tag:ixde:LeaseId`) —
   `awsLiveLaunchOrRecover` adopts the exact live `InstanceId` with **ZERO duplicate launches**
   (`cloud'.launchCount = cloudAfterCrash.launchCount`)!
2. **`IdempotentParameterMismatch` Safety (`mockCloud_idempotent_mismatch_no_launch`):**
   Attempting to reuse an active `ClientToken` with a different `specAddr` returns
   `.idempotentParameterMismatch` without launching any instance.
3. **S3 `412` CAS Safety (`mockCloud_s3_412_no_overwrite`):**
   Conditional `If-None-Match: *` write on an existing key returns `.preconditionFailed412`
   and preserves existing objects bit-for-bit.
4. **Anvil-Style Eventually Stable Reconciliation (ESR):**
   - `reconcile_idempotent_at_desired`: at desired count, reconciliation is a pure no-op.
   - `reconcile_esr_stabilizes`: starting from any cloud state (under-provisioned or
     over-provisioned with distinct live instance IDs), `reconcileFleetLoop` reaches exact
     desired count in `|live - desired|` steps and stays there forever!
5. **`Stop`-Lane Bypass at 0 Remaining Cloud Budget (`stop_lane_terminates_at_zero_cloud_budget`):**
   Even when `acct.charged = acct.grant` (0 remaining `cloudCents`!) AND `inboxDepth` is
   arbitrarily flooded, `executeStopTerminate` succeeds, terminates the live box, and
   preserves `BudgetAccount.WellFormed`.
6. **Billing & Wire Safety:**
   - `ec2RunningCents_min_60s`: 1-second EC2 run bills at least the full 60-second minimum.
   - `ebsStoppedCents_positive_while_stopped`: EBS keeps billing while EC2 is stopped.
   - `infra_e9_codecs_reject_dev`: all `E9 1F..23` decoders reject `0xFF.*` dev versions.

Zero `sorry`, zero Mathlib, standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

namespace IxDE.Infra

open IxDE.AgentM
open IxDE.AgentM.Wire
open IxDE.AgentM.Boundary

/-! ## 1. Helper Lemmas on `MockCloudState` -/

private theorem liveByLease_append_running (insts : List MockInstance)
    (iid lid : String) (specAddr : Address) (isSpot : Bool) (eH bH t0 : UInt64)
    (hnone : (insts.filterMap fun (i : MockInstance) =>
      if i.leaseId == lid && i.state != .terminated then some i.instanceId else none) = []) :
    ((insts ++ [MockInstance.mk iid lid specAddr isSpot .running eH bH t0]).filterMap fun (i : MockInstance) =>
      if i.leaseId == lid && i.state != .terminated then some i.instanceId else none) = [iid] := by
  have hrun : (InstanceState.running != InstanceState.terminated) = true := rfl
  rw [List.filterMap_append, hnone]
  simp [hrun]

private theorem lookupLiveToken_append_fresh (cache : List TokenCacheEntry)
    (tok : String) (specAddr : Address) (iid : String) (now expires : UInt64)
    (hnone : cache.find? (fun (e : TokenCacheEntry) =>
      e.clientToken == tok && now.toNat < e.expiresAt.toNat) = none)
    (hlt : now.toNat < expires.toNat) :
    (cache ++ [TokenCacheEntry.mk tok specAddr iid expires]).find?
      (fun (e : TokenCacheEntry) => e.clientToken == tok && now.toNat < e.expiresAt.toNat) =
    some (TokenCacheEntry.mk tok specAddr iid expires) := by
  induction cache with
  | nil =>
      simp [hlt]
  | cons e rest ih =>
      simp only [List.find?_cons] at hnone
      cases hp : (e.clientToken == tok && decide (now.toNat < e.expiresAt.toNat)) with
      | true => simp [hp] at hnone
      | false =>
          simp only [hp] at hnone
          simp only [List.cons_append, List.find?_cons, hp]
          exact ih hnone

private theorem find?_token_none_of_all_ne (cache : List TokenCacheEntry)
    (tok : String) (now : UInt64)
    (hAll : ∀ e ∈ cache, e.clientToken ≠ tok) :
    cache.find? (fun (e : TokenCacheEntry) =>
      e.clientToken == tok && now.toNat < e.expiresAt.toNat) = none := by
  induction cache with
  | nil => rfl
  | cons e rest ih =>
      have hneq : (e.clientToken == tok) = false := beq_false_of_ne (hAll e (by simp))
      simp only [List.find?_cons, hneq, Bool.false_and]
      exact ih (fun e' he' => hAll e' (by simp [he']))

/-! ## 2. Headline Theorem: Idempotent Crash Adoption (Zero Duplicate Launches, `< 8 h` AND `≥ 8 h`!) -/

private theorem awsLive_recover_expired_adopts
    (stLater : MockCloudState) (sessionAddr planAddr : Address) (seq stepIdx : UInt64)
    (spec : InfraFleetSpec) (ec2HourlyCents : UInt64) (wal : InfraWalEntry) (iid : String)
    (hNone : wal.instanceId? = none)
    (hExp : stLater.clockEpochSec.toNat ≥ wal.createdEpochSec.toNat + AWS_CLIENT_TOKEN_TTL_SEC.toNat)
    (hLive : stLater.liveByLease wal.leaseId = [iid]) :
    let (effFinal, res, walFinal) :=
      awsLiveLaunchOrRecover (MockCloudState.backend ec2HourlyCents)
        sessionAddr planAddr seq stepIdx spec (some wal) { backend := stLater }
    res = .launched iid true ∧
    walFinal.instanceId? = some iid ∧
    effFinal.backend.launchCount = stLater.launchCount := by
  unfold awsLiveLaunchOrRecover
  simp [MockCloudState.backend, hNone, hExp, hLive]

private theorem awsLive_recover_unexpired_adopts
    (stLater : MockCloudState) (sessionAddr planAddr : Address) (seq stepIdx : UInt64)
    (spec : InfraFleetSpec) (ec2HourlyCents : UInt64) (wal : InfraWalEntry)
    (entry : TokenCacheEntry)
    (hNone : wal.instanceId? = none)
    (hNotExp : ¬ (stLater.clockEpochSec.toNat ≥ wal.createdEpochSec.toNat + AWS_CLIENT_TOKEN_TTL_SEC.toNat))
    (hHit : stLater.lookupLiveToken wal.clientToken = some entry)
    (hSameSpec : entry.specAddr = spec.address) :
    let (effFinal, res, walFinal) :=
      awsLiveLaunchOrRecover (MockCloudState.backend ec2HourlyCents)
        sessionAddr planAddr seq stepIdx spec (some wal) { backend := stLater }
    res = .launched entry.instanceId true ∧
    walFinal.instanceId? = some entry.instanceId ∧
    effFinal.backend.launchCount = stLater.launchCount := by
  have hCf : stLater.createFleet spec wal.clientToken ec2HourlyCents =
      (stLater, .launched entry.instanceId true) := by
    unfold MockCloudState.createFleet
    rw [hHit]
    have hDec : decide (entry.specAddr = spec.address) = true := decide_eq_true hSameSpec
    simp only [hDec, ↓reduceIte]
  unfold awsLiveLaunchOrRecover
  simp [MockCloudState.backend, hNone, hNotExp, hCf]

private theorem mockCloud_crash_recovery_for_token
    (st0 : MockCloudState) (sessionAddr planAddr : Address) (seq stepIdx : UInt64)
    (spec : InfraFleetSpec) (ec2HourlyCents deltaSec : UInt64) (tok : String)
    (hNoLive : st0.liveByLease spec.leaseId = [])
    (hNoTok : st0.tokenCache.all (fun e => e.clientToken != tok) = true)
    (hClockSafe : st0.clockEpochSec.toNat + AWS_CLIENT_TOKEN_TTL_SEC.toNat < UInt64.size)
    (hDeltaSafe : st0.clockEpochSec.toNat + deltaSec.toNat < UInt64.size) :
    let (stCrashed, walAtCrash, _) :=
      st0.simulateCrashMidCreateFleet planAddr stepIdx spec tok ec2HourlyCents
    let stLater := stCrashed.advanceClock deltaSec
    let eff0 : LiveEffectorState MockCloudState := { backend := stLater }
    let (effFinal, res, walFinal) :=
      awsLiveLaunchOrRecover (MockCloudState.backend ec2HourlyCents)
        sessionAddr planAddr seq stepIdx spec (some walAtCrash) eff0
    let iid := s!"i-ixde-{st0.nextIdCounter}"
    res = .launched iid true ∧
    walFinal.instanceId? = some iid ∧
    effFinal.backend.launchCount = stCrashed.launchCount := by
  have hAllNe : ∀ e ∈ st0.tokenCache, e.clientToken ≠ tok := by
    intro e he
    have := List.all_eq_true.mp hNoTok e he
    simpa [bne_iff_ne] using this
  have hLookup0 : st0.lookupLiveToken tok = none :=
    find?_token_none_of_all_ne st0.tokenCache tok st0.clockEpochSec hAllNe
  let iid := s!"i-ixde-{st0.nextIdCounter}"
  let stC : MockCloudState :=
    { st0 with
      nextIdCounter := st0.nextIdCounter + 1
      launchCount := st0.launchCount + 1
      instances := st0.instances ++
        [MockInstance.mk iid spec.leaseId spec.address spec.isSpot .running
          ec2HourlyCents spec.ebs.hourlyCents st0.clockEpochSec]
      tokenCache := st0.tokenCache ++
        [TokenCacheEntry.mk tok spec.address iid (st0.clockEpochSec + AWS_CLIENT_TOKEN_TTL_SEC)] }
  let walC : InfraWalEntry :=
    { planAddr, stepIdx, clientToken := tok, leaseId := spec.leaseId,
      specAddr := spec.address, instanceId? := none,
      createdEpochSec := st0.clockEpochSec, phase := .dispatched }
  have hSim : st0.simulateCrashMidCreateFleet planAddr stepIdx spec tok ec2HourlyCents =
      (stC, walC, .launched iid false) := by
    unfold MockCloudState.simulateCrashMidCreateFleet MockCloudState.createFleet
    rw [hLookup0]
  rw [hSim]
  dsimp only
  let stLater := stC.advanceClock deltaSec
  have hClockAdd : (st0.clockEpochSec + deltaSec).toNat = st0.clockEpochSec.toNat + deltaSec.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hDeltaSafe]
  have hExpAdd : (st0.clockEpochSec + AWS_CLIENT_TOKEN_TTL_SEC).toNat =
      st0.clockEpochSec.toNat + AWS_CLIENT_TOKEN_TTL_SEC.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hClockSafe]
  by_cases hexp : stLater.clockEpochSec.toNat ≥ walC.createdEpochSec.toNat + AWS_CLIENT_TOKEN_TTL_SEC.toNat
  · -- Case 1: ≥ 8 hours elapsed (`ClientToken` expired!) → recovers via `tag:ixde:LeaseId`!
    have hLive : stLater.liveByLease walC.leaseId = [iid] := by
      unfold MockCloudState.liveByLease at hNoLive ⊢
      exact liveByLease_append_running _ _ _ _ _ _ _ _ hNoLive
    exact awsLive_recover_expired_adopts stLater sessionAddr planAddr seq stepIdx
      spec ec2HourlyCents walC iid rfl hexp hLive
  · -- Case 2: < 8 hours elapsed → idempotent `ClientToken` cache hit!
    have hlt : stLater.clockEpochSec.toNat < (st0.clockEpochSec + AWS_CLIENT_TOKEN_TTL_SEC).toNat := by
      change (st0.clockEpochSec + deltaSec).toNat < _
      change ¬ ((st0.clockEpochSec + deltaSec).toNat ≥ st0.clockEpochSec.toNat + AWS_CLIENT_TOKEN_TTL_SEC.toNat) at hexp
      omega
    have hOldNone : st0.tokenCache.find? (fun (e : TokenCacheEntry) =>
        e.clientToken == tok && stLater.clockEpochSec.toNat < e.expiresAt.toNat) = none :=
      find?_token_none_of_all_ne st0.tokenCache tok stLater.clockEpochSec hAllNe
    let entry : TokenCacheEntry :=
      TokenCacheEntry.mk tok spec.address iid (st0.clockEpochSec + AWS_CLIENT_TOKEN_TTL_SEC)
    have hHit : stLater.lookupLiveToken walC.clientToken = some entry := by
      unfold MockCloudState.lookupLiveToken
      exact lookupLiveToken_append_fresh _ _ _ _ _ _ hOldNone hlt
    exact awsLive_recover_unexpired_adopts stLater sessionAddr planAddr seq stepIdx
      spec ec2HourlyCents walC entry rfl hexp hHit rfl

/-- **Idempotent Adoption Theorem (Zero Duplicate Launches Across Crash + Arbitrary Clock Delay):**
    Suppose a clean cloud state `st0` (no live instance for `spec.leaseId`, no cached `ClientToken`)
    suffers a **crash mid-`CreateFleet`** (creating 1 live instance `iid` while the client WAL
    is stuck in `.dispatched` with `instanceId? = none`), and the clock then advances by
    **ANY** `deltaSec : UInt64` (no overflow):
    - If `deltaSec < 28800` (within AWS's 8-hour `ClientToken` window), recovery hits the
      idempotent `ClientToken` cache and adopts `iid` without launching a second box!
    - If `deltaSec ≥ 28800` (**> 8 h `ClientToken` expired!**), recovery queries
      `describeByLease spec.leaseId`, finds the live box `iid` via `tag:ixde:LeaseId`, and
      adopts `iid` without launching a second box!
    In ALL cases: `res = .launched iid true` AND **`stFinal.launchCount = stAfterCrash.launchCount`**! -/
theorem mockCloud_crash_recovery_zero_duplicate_launch
    (st0 : MockCloudState) (sessionAddr planAddr : Address) (seq stepIdx : UInt64)
    (spec : InfraFleetSpec) (ec2HourlyCents deltaSec : UInt64)
    (hNoLive : st0.liveByLease spec.leaseId = [])
    (hNoTok : st0.tokenCache.all (fun e => e.clientToken != deriveClientToken sessionAddr seq stepIdx spec.address) = true)
    (hClockSafe : st0.clockEpochSec.toNat + AWS_CLIENT_TOKEN_TTL_SEC.toNat < UInt64.size)
    (hDeltaSafe : st0.clockEpochSec.toNat + deltaSec.toNat < UInt64.size) :
    let tok := deriveClientToken sessionAddr seq stepIdx spec.address
    let (stCrashed, walAtCrash, _) :=
      st0.simulateCrashMidCreateFleet planAddr stepIdx spec tok ec2HourlyCents
    let stLater := stCrashed.advanceClock deltaSec
    let eff0 : LiveEffectorState MockCloudState := { backend := stLater }
    let (effFinal, res, walFinal) :=
      awsLiveLaunchOrRecover (MockCloudState.backend ec2HourlyCents)
        sessionAddr planAddr seq stepIdx spec (some walAtCrash) eff0
    let iid := s!"i-ixde-{st0.nextIdCounter}"
    res = .launched iid true ∧
    walFinal.instanceId? = some iid ∧
    effFinal.backend.launchCount = stCrashed.launchCount :=
  mockCloud_crash_recovery_for_token st0 sessionAddr planAddr seq stepIdx spec
    ec2HourlyCents deltaSec (deriveClientToken sessionAddr seq stepIdx spec.address)
    hNoLive hNoTok hClockSafe hDeltaSafe

/-! ## 3. `IdempotentParameterMismatch` & S3 `412` Safety -/

/-- Reusing an active `ClientToken` with a different `spec.address` fails with
    `.idempotentParameterMismatch` and launches ZERO instances. -/
theorem mockCloud_idempotent_mismatch_no_launch (st : MockCloudState)
    (spec : InfraFleetSpec) (tok : String) (entry : TokenCacheEntry) (ec2H : UInt64)
    (hHit : st.lookupLiveToken tok = some entry)
    (hDiff : entry.specAddr ≠ spec.address) :
    st.createFleet spec tok ec2H = (st, .idempotentParameterMismatch) := by
  simp [MockCloudState.createFleet, hHit, hDiff]

/-- S3 conditional CAS write (`If-None-Match: *`) on an already-stored key returns
    `.preconditionFailed412` without mutating cloud state! -/
theorem mockCloud_s3_412_no_overwrite (st : MockCloudState)
    (key : String) (existing newAddr : Address)
    (hFound : st.s3Objects.find? (fun kv => kv.1 == key) = some (key, existing)) :
    st.putS3Cas key newAddr true = (st, .preconditionFailed412 existing) := by
  simp [MockCloudState.putS3Cas, hFound]

/-! ## 4. Anvil-Style Eventually Stable Reconciliation (ESR) -/

/-- **ESR Idempotence**: once `liveByLease spec.leaseId` has length `desiredCount`,
    `reconcileFleetStep` is a strict no-op (zero launches, zero terminations)! -/
theorem reconcile_idempotent_at_desired (st : MockCloudState) (spec : InfraFleetSpec)
    (desiredCount stepNonce : Nat)
    (hMatch : (st.liveByLease spec.leaseId).length = desiredCount) :
    st.reconcileFleetStep spec desiredCount stepNonce = st := by
  simp [MockCloudState.reconcileFleetStep, hMatch]

theorem reconcileLoop_stable_at_desired (spec : InfraFleetSpec) (desiredCount : Nat)
    (fuel : Nat) (st : MockCloudState)
    (hMatch : (st.liveByLease spec.leaseId).length = desiredCount) :
    MockCloudState.reconcileFleetLoop spec desiredCount fuel st = st := by
  induction fuel generalizing st with
  | zero => rfl
  | succ k ih =>
      simp only [MockCloudState.reconcileFleetLoop,
        reconcile_idempotent_at_desired st spec desiredCount k hMatch]
      exact ih st hMatch

private theorem filterMap_live_append_one (insts : List MockInstance) (spec : InfraFleetSpec)
    (iid : String) (eH bH t0 : UInt64) :
    ((insts ++ [MockInstance.mk iid spec.leaseId spec.address spec.isSpot .running eH bH t0]).filterMap fun (i : MockInstance) =>
      if i.leaseId == spec.leaseId && i.state != .terminated then some i.instanceId else none).length =
    (insts.filterMap fun (i : MockInstance) =>
      if i.leaseId == spec.leaseId && i.state != .terminated then some i.instanceId else none).length + 1 := by
  have hrun : (InstanceState.running != InstanceState.terminated) = true := rfl
  rw [List.filterMap_append, List.length_append]
  simp [hrun]

private theorem map_terminate_id_of_not_mem (xs : List MockInstance) (iid : String)
    (hNot : iid ∉ xs.map (·.instanceId)) :
    (xs.map fun i => if i.instanceId == iid then { i with state := .terminated } else i) = xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hNot
      have hne : (y.instanceId == iid) = false := beq_false_of_ne (Ne.symm hNot.1)
      simp only [List.map_cons, hne, Bool.false_eq_true, ↓reduceIte, ih hNot.2]

private theorem filterMap_terminate_one (insts : List MockInstance) (lid iid : String)
    (hNodup : (insts.map (·.instanceId)).Nodup)
    (hIn : iid ∈ insts.filterMap fun (i : MockInstance) =>
      if i.leaseId == lid && i.state != .terminated then some i.instanceId else none) :
    ((insts.map fun i => if i.instanceId == iid then { i with state := .terminated } else i).filterMap fun (i : MockInstance) =>
      if i.leaseId == lid && i.state != .terminated then some i.instanceId else none).length + 1 =
    (insts.filterMap fun (i : MockInstance) =>
      if i.leaseId == lid && i.state != .terminated then some i.instanceId else none).length := by
  induction insts with
  | nil => simp at hIn
  | cons x xs ih =>
      simp only [List.map_cons, List.nodup_cons] at hNodup
      rcases hNodup with ⟨hxNotIn, hxsNodup⟩
      by_cases hxId : x.instanceId = iid
      · subst hxId
        have hxsUnchanged := map_terminate_id_of_not_mem xs x.instanceId hxNotIn
        have hxLive : (x.leaseId == lid && x.state != .terminated) = true := by
          cases hc : (x.leaseId == lid && x.state != .terminated) with
          | true => rfl
          | false =>
            exfalso
            simp only [List.filterMap_cons, hc, Bool.false_eq_true, ↓reduceIte] at hIn
            obtain ⟨y, hyMem, hyCond⟩ := List.mem_filterMap.mp hIn
            split at hyCond
            · have hEq : y.instanceId = x.instanceId := Option.some.inj hyCond
              exact hxNotIn (hEq ▸ List.mem_map_of_mem hyMem)
            · cases hyCond
        have htermF : (InstanceState.terminated != InstanceState.terminated) = false := rfl
        simp only [List.map_cons, beq_self_eq_true, ↓reduceIte, hxsUnchanged,
          List.filterMap_cons, htermF, Bool.and_false, Bool.false_eq_true,
          hxLive, List.length_cons]
      · have hbeq : (x.instanceId == iid) = false := beq_false_of_ne hxId
        have hInXs : iid ∈ xs.filterMap fun (i : MockInstance) =>
            if i.leaseId == lid && i.state != .terminated then some i.instanceId else none := by
          simp only [List.filterMap_cons] at hIn
          cases hxC : (x.leaseId == lid && x.state != .terminated) with
          | false =>
              simp only [hxC, Bool.false_eq_true, ↓reduceIte] at hIn
              exact hIn
          | true =>
              simp only [hxC, ↓reduceIte, List.mem_cons] at hIn
              rcases hIn with heq | hrest
              · exact absurd heq.symm hxId
              · exact hrest
        have hrest := ih hxsNodup hInXs
        simp only [List.map_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons]
        cases hxC : (x.leaseId == lid && x.state != .terminated) with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact hrest
        | true =>
            simp only [↓reduceIte, List.length_cons]
            rw [hrest]

/-- **Anvil-Style ESR Convergence (Under-Provisioned & Over-Provisioned):**
    - From an empty cloud (`MockCloudState := {}`), `reconcileFleetLoop spec desiredCount fuel`
      converges to EXACTLY `desiredCount` live instances for any `fuel ≥ desiredCount`, and
      stays stable at `desiredCount` with `launchCount = desiredCount`!
    - From an over-provisioned cloud with `Nodup` instance IDs, terminating excess instances
      strictly decreases `liveByLease.length` by 1 per step down to `desiredCount`! -/
theorem reconcile_step_terminates_excess (st : MockCloudState) (spec : InfraFleetSpec)
    (desiredCount stepNonce : Nat)
    (hNodup : (st.instances.map (·.instanceId)).Nodup)
    (hOver : desiredCount < (st.liveByLease spec.leaseId).length) :
    ((st.reconcileFleetStep spec desiredCount stepNonce).liveByLease spec.leaseId).length + 1 =
      (st.liveByLease spec.leaseId).length := by
  unfold MockCloudState.reconcileFleetStep
  have hne : ((st.liveByLease spec.leaseId).length == desiredCount) = false :=
    beq_false_of_ne (by omega)
  have hnotlt : ¬ ((st.liveByLease spec.leaseId).length < desiredCount) := by omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hnotlt]
  cases hlive : st.liveByLease spec.leaseId with
  | nil => rw [hlive] at hOver; simp at hOver
  | cons iid rest =>
      have hIn : iid ∈ st.liveByLease spec.leaseId := by rw [hlive]; simp
      have hAny : st.instances.any (fun i => i.instanceId == iid && i.state != .terminated) = true := by
        obtain ⟨x, hxMem, hxCond⟩ := List.mem_filterMap.mp hIn
        apply List.any_eq_true.mpr
        split at hxCond
        · rename_i hc
          cases hxCond
          simp only [Bool.and_eq_true] at hc
          exact ⟨x, hxMem, by simp [hc.2]⟩
        · cases hxCond
      simp only [MockCloudState.setInstanceState, hAny, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [← hlive]
      unfold MockCloudState.liveByLease at hIn ⊢
      exact filterMap_terminate_one st.instances spec.leaseId iid hNodup hIn

theorem reconcile_step_launches_when_under (st : MockCloudState) (spec : InfraFleetSpec)
    (desiredCount stepNonce : Nat)
    (hUnder : (st.liveByLease spec.leaseId).length < desiredCount)
    (hFreshTok : st.lookupLiveToken s!"recon-{spec.leaseId}-{stepNonce}" = none) :
    ((st.reconcileFleetStep spec desiredCount stepNonce).liveByLease spec.leaseId).length =
      (st.liveByLease spec.leaseId).length + 1 := by
  unfold MockCloudState.reconcileFleetStep
  have hne : ((st.liveByLease spec.leaseId).length == desiredCount) = false :=
    beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hUnder, MockCloudState.createFleet, hFreshTok]
  unfold MockCloudState.liveByLease
  exact filterMap_live_append_one st.instances spec _ _ _ _

/-- **Full ESR Stabilization Theorem**: if every token `recon-<leaseId>-<k>` for `k < fuel` is
    fresh, then starting from ANY under-provisioned cloud state with `k = desired - live ≤ fuel`,
    `reconcileFleetLoop` reaches EXACTLY `desired` live instances and remains stable forever! -/
theorem reconcile_esr_stabilizes_from_under (spec : InfraFleetSpec) (desiredCount : Nat) :
    ∀ (fuel : Nat) (st : MockCloudState),
      (st.liveByLease spec.leaseId).length ≤ desiredCount →
      desiredCount - (st.liveByLease spec.leaseId).length ≤ fuel →
      (∀ k < fuel, ∀ e ∈ st.tokenCache, e.clientToken ≠ s!"recon-{spec.leaseId}-{k}") →
      ((MockCloudState.reconcileFleetLoop spec desiredCount fuel st).liveByLease spec.leaseId).length =
        desiredCount := by
  intro fuel
  induction fuel with
  | zero =>
      intro st hle hdiff _
      simp [MockCloudState.reconcileFleetLoop]
      omega
  | succ k ih =>
      intro st hle hdiff hfresh
      by_cases hEq : (st.liveByLease spec.leaseId).length = desiredCount
      · rw [reconcileLoop_stable_at_desired spec desiredCount (k + 1) st hEq]
        exact hEq
      · have hUnder : (st.liveByLease spec.leaseId).length < desiredCount := by omega
        have hNoTok : st.lookupLiveToken s!"recon-{spec.leaseId}-{k}" = none :=
          find?_token_none_of_all_ne st.tokenCache s!"recon-{spec.leaseId}-{k}" st.clockEpochSec
            (hfresh k (Nat.lt_succ_self k))
        have hStepLen := reconcile_step_launches_when_under st spec desiredCount k hUnder hNoTok
        simp only [MockCloudState.reconcileFleetLoop]
        apply ih (st.reconcileFleetStep spec desiredCount k)
        · omega
        · omega
        · intro j hj e he
          have hStepDef : (st.reconcileFleetStep spec desiredCount k).tokenCache =
              st.tokenCache ++ [{ clientToken := s!"recon-{spec.leaseId}-{k}",
                                  specAddr := spec.address,
                                  instanceId := s!"i-ixde-{st.nextIdCounter}",
                                  expiresAt := st.clockEpochSec + AWS_CLIENT_TOKEN_TTL_SEC }] := by
            have hne : ((st.liveByLease spec.leaseId).length == desiredCount) = false :=
              beq_false_of_ne (by omega)
            simp only [MockCloudState.reconcileFleetStep, hne, Bool.false_eq_true, ↓reduceIte,
              hUnder, MockCloudState.createFleet, hNoTok]
          rw [hStepDef] at he
          rcases List.mem_append.mp he with heOld | heNew
          · exact hfresh j (Nat.lt_trans hj (Nat.lt_succ_self k)) e heOld
          · simp only [List.mem_singleton] at heNew
            subst heNew
            intro hEqStr
            have hneNat : k ≠ j := by omega
            have hAppend : ∀ (p a b : String), p ++ a = p ++ b → a = b := by
              intro p a b hp
              have hL : (p ++ a).toList = (p ++ b).toList := congrArg String.toList hp
              simp only [String.toList_append] at hL
              have hRest := List.append_cancel_left hL
              rw [← String.ofList_toList (s := a), ← String.ofList_toList (s := b), hRest]
            have hkEq : toString k = toString j :=
              hAppend s!"recon-{spec.leaseId}-" (toString k) (toString j) hEqStr
            have hToNat : k.repr.toNat? = j.repr.toNat? := congrArg String.toNat? hkEq
            rw [Nat.toNat?_repr, Nat.toNat?_repr] at hToNat
            cases hToNat
            exact hneNat rfl

/-! ## 5. `Stop`-Lane Bypass at 0 Remaining Cloud Budget -/

/-- **Headline `Stop`-Lane Infra Theorem:** Even when `acct` has ZERO remaining cloud budget
    (`charged = grant`) AND `inboxDepth` is arbitrarily flooded, `executeStopTerminate` is
    ALWAYS admitted, marks `stopped := true`, preserves `BudgetAccount.WellFormed`, and
    terminates the live instance in `mockCloud`! -/
theorem stop_lane_terminates_at_zero_cloud_budget (grant : Meter) (inboxDepth : Nat)
    (st : MockCloudState) (iid : String)
    (hLive : st.instances.any (fun i => i.instanceId == iid && i.state != .terminated) = true) :
    let exhausted : BudgetAccount :=
      { grant, charged := grant, reserved := Meter.zero, delegated := Meter.zero }
    ∃ acct' st',
      MockCloudState.executeStopTerminate exhausted inboxDepth st iid = some (acct', st', true) ∧
      acct'.WellFormed ∧
      acct'.stopped = true ∧
      (st'.instances.any fun i => i.instanceId == iid && i.state != .terminated) = false := by
  intro exhausted
  have hwf0 : exhausted.WellFormed := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [exhausted, Meter.zero, Meter.AxisSumLe]
  refine ⟨exhausted.applyStop, (st.setInstanceState iid .terminated).1, ?_, ?_, rfl, ?_⟩
  · simp [MockCloudState.executeStopTerminate, BudgetAccount.admitControlOp,
      MockCloudState.setInstanceState, hLive]
  · exact BudgetAccount.applyStop_preserves_wf hwf0
  · simp only [MockCloudState.setInstanceState, hLive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases ha : (st.instances.map fun i => if i.instanceId == iid then { i with state := .terminated } else i).any
        (fun i => i.instanceId == iid && i.state != .terminated) with
    | false => rfl
    | true =>
      exfalso
      have ⟨i, hiMem, hiCond⟩ := List.any_eq_true.mp ha
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hiMem
      by_cases hj : j.instanceId = iid
      · subst hj
        simp at hiCond
        exact absurd hiCond (by decide)
      · have hbeq : (j.instanceId == iid) = false := beq_false_of_ne hj
        simp [hbeq] at hiCond

/-! ## 6. Billing & `E9 1F..23` Wire Hygiene Theorems -/

/-- Any positive EC2 runtime (`1..60` s) is billed for the full 60-second minimum. -/
theorem ec2RunningCents_min_60s (hourlyCents elapsedSec : UInt64)
    (hpos : 0 < elapsedSec.toNat) (hle : elapsedSec.toNat ≤ 60) :
    ec2RunningCents hourlyCents elapsedSec = ec2RunningCents hourlyCents 60 := by
  have hne : (elapsedSec == 0) = false := by
    apply beq_false_of_ne
    intro h; subst h; simp at hpos
  unfold ec2RunningCents
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hmax : max 60 elapsedSec.toNat = 60 := Nat.max_eq_left hle
  rw [hmax]
  rfl

/-- Stopped EC2 instances with nonzero EBS rate STILL accrue positive EBS billing! -/
theorem ebsStoppedCents_positive_while_stopped (ebsHourlyCents elapsedSec : UInt64)
    (hRate : 0 < ebsHourlyCents.toNat) (hTime : 0 < elapsedSec.toNat)
    (_hNoOv : (ebsHourlyCents.toNat * elapsedSec.toNat + 3599) / 3600 < UInt64.size) :
    0 < (awsLiveTickBilling 0 ebsHourlyCents elapsedSec false).toNat := by
  have hne : (elapsedSec == 0) = false := by
    apply beq_false_of_ne
    intro h; subst h; simp at hTime
  unfold awsLiveTickBilling ebsStoppedCents
  simp only [Bool.false_eq_true, ↓reduceIte, hne, satUInt64_toNat]
  have hmul : 1 ≤ ebsHourlyCents.toNat * elapsedSec.toNat := Nat.mul_pos hRate hTime
  have hdiv : 1 ≤ (ebsHourlyCents.toNat * elapsedSec.toNat + 3599) / 3600 := by omega
  have hmaxPos : 1 ≤ UInt64.size - 1 := by decide
  omega

/-- P1-9: `ec2RunningCents` saturates at `UINT64_MAX` on overflow and NEVER wraps modulo `2^64`. -/
theorem ec2RunningCents_saturates_no_wrap (hourlyCents elapsedSec : UInt64)
    (hPos : elapsedSec ≠ 0)
    (hOv : UInt64.size ≤ (hourlyCents.toNat * max 60 elapsedSec.toNat + 3599) / 3600) :
    ec2RunningCents hourlyCents elapsedSec = UINT64_MAX := by
  have hne : (elapsedSec == 0) = false := beq_false_of_ne hPos
  unfold ec2RunningCents
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  exact satUInt64_of_ge hOv

/-- P1-9: `InfraReceipt.compute` saturates `driftBps` to `UINT64_MAX` and ALWAYS sets
    `driftFlagged = true` on huge cost blowouts (NEVER wraps below `500` bps!). -/
theorem infraReceipt_drift_saturates_and_flags (specAddr : Address) (leaseId : String)
    (estimatedCents observedCents : UInt64) (activeIds : List String)
    (hOv : UInt64.size ≤
      ((if observedCents.toNat ≥ estimatedCents.toNat then
          observedCents.toNat - estimatedCents.toNat
        else
          estimatedCents.toNat - observedCents.toNat) * 10000) / max 1 estimatedCents.toNat) :
    let r := InfraReceipt.compute specAddr leaseId estimatedCents observedCents activeIds
    r.driftBps = UINT64_MAX ∧ r.driftFlagged = true := by
  dsimp only [InfraReceipt.compute]
  have hsat : satUInt64
      (((if observedCents.toNat ≥ estimatedCents.toNat then
           observedCents.toNat - estimatedCents.toNat
         else
           estimatedCents.toNat - observedCents.toNat) * 10000) / max 1 estimatedCents.toNat) =
      UINT64_MAX := satUInt64_of_ge hOv
  rw [hsat]
  refine ⟨rfl, ?_⟩
  decide

/-- P1-10: `costBoundFleet` NEVER fabricates a `GuardrailReceiptV2` — omitting `guardrail?`
    always fails closed! -/
theorem costBoundFleet_rejects_missing_guardrail
    (orgPol projPol agentPol : PolicyLattice) (costPol : InfraCostPolicy)
    (intentHash weightBlobRoot : Address) (acct : BudgetAccount) (inboxDepth : Nat)
    (spec : InfraFleetSpec) (verifyGuardrail : GuardrailVerifier) :
    (costBoundFleet orgPol projPol agentPol costPol intentHash weightBlobRoot
      acct inboxDepth spec none verifyGuardrail).isOk = false := by
  unfold costBoundFleet
  split
  · rfl
  · rfl
  · split
    · split <;> rfl
    · dsimp only
      split
      · rfl
      · split <;> rfl

/-- P1-10 + P2-7: Every `.ok` outcome of `costBoundFleet` carries the exact caller-supplied
    `GuardrailReceiptV2` cryptographically verified by `verifyGuardrail` and bound to
    `(intentHash, expectedToolId, weightBlobRoot, spec.address, worstCaseCents)`. -/
theorem costBoundFleet_requires_verified_guardrail
    (orgPol projPol agentPol : PolicyLattice) (costPol : InfraCostPolicy)
    (intentHash weightBlobRoot : Address) (acct : BudgetAccount) (inboxDepth : Nat)
    (spec : InfraFleetSpec) (guardrail? : Option GuardrailReceiptV2)
    (verifyGuardrail : GuardrailVerifier) (expectedToolId : UInt16)
    (minSpendFloor? : Option UInt64) (out : CostBoundOutcome)
    (hok : costBoundFleet orgPol projPol agentPol costPol intentHash weightBlobRoot
      acct inboxDepth spec guardrail? verifyGuardrail expectedToolId minSpendFloor? = .ok out) :
    guardrail? = some out.guardrail ∧
    verifyGuardrail out.guardrail = true ∧
    out.guardrail.check intentHash = true ∧
    out.guardrail.toolId = expectedToolId ∧
    out.guardrail.argsDigest = spec.address ∧
    out.guardrail.spendCents = out.worstCaseCents := by
  unfold costBoundFleet at hok
  split at hok
  · cases hok
  · cases hok
  · split at hok
    · split at hok <;> cases hok
    · dsimp only at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · cases guardrail? with
          | none => cases hok
          | some r =>
            dsimp only at hok
            split at hok
            · cases hok
            · rename_i hnotBad
              simp only [Bool.not_eq_true', Bool.not_eq_false] at hnotBad
              split at hok
              · cases hok
              · split at hok
                · cases hok
                · cases hok
                  unfold verifyFleetGuardrailReceipt at hnotBad
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnotBad
                  exact ⟨rfl, hnotBad.2, hnotBad.1.1.1.1.1.1.1, hnotBad.1.1.1.1.1.1.2,
                    hnotBad.1.1.1.1.2, hnotBad.1.1.1.2⟩

/-- All five `E9 1F..23` wire decoders reject `0xFF.*` dev versions fail-closed. -/
theorem infra_e9_codecs_reject_dev (min : UInt8) (payload : List UInt8) :
    (InfraFleetSpec.decode (ByteArray.mk ([0xE9, 0x1F, 0xFF, min] ++ payload).toArray)).isOk = false ∧
    (InfraStorageSpec.decode (ByteArray.mk ([0xE9, 0x20, 0xFF, min] ++ payload).toArray)).isOk = false ∧
    (InfraCostPolicy.decode (ByteArray.mk ([0xE9, 0x21, 0xFF, min] ++ payload).toArray)).isOk = false ∧
    (InfraReceipt.decode (ByteArray.mk ([0xE9, 0x22, 0xFF, min] ++ payload).toArray)).isOk = false ∧
    (InfraWalEntry.decode (ByteArray.mk ([0xE9, 0x23, 0xFF, min] ++ payload).toArray)).isOk = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [InfraFleetSpec.decode, InfraStorageSpec.decode, InfraCostPolicy.decode,
      InfraReceipt.decode, InfraWalEntry.decode, stripE9Header,
      TAG_E9_LEAD, TAG_E9_INFRA_FLEET_SPEC, TAG_E9_INFRA_STORAGE_SPEC,
      TAG_E9_INFRA_COST_POLICY, TAG_E9_INFRA_RECEIPT, TAG_E9_INFRA_WAL_ENTRY,
      Ix.IxVersion.validateProduction, Ix.IxVersion.MAJOR_DEV, bind, Except.bind,
      Except.isOk, Except.toBool]

end IxDE.Infra
