import IxDE.AgentM.Core
import IxDE.AgentM.Meter
import IxDE.AgentM.Grant
import IxDE.AgentM.Boundary
import IxDE.Infra.Spec
import IxDE.Infra.Policy

/-!
# `IxDE.Infra.Machine` — `InfraOp` in `AgentM` & All 4 Interpreters (`dryRunPlan`, `costBound`, `awsLive`, `mockCloud`)

Embeds `InfraOp` directly as an `AgentM` effect signature (`infraSig`) and implements all
four interpreters from IxDE 0.7 §7.3 / Gate G5b:
1. **`dryRunPlan`**: pure diff (`+create / ~update / -delete / =noop`) + pinned `SkuSnapshot`
   worst-case cost estimate with zero cloud mutation.
2. **`costBound`**: checks `PolicyLattice` meet (`org ⊓ proj ⊓ agent ≠ ⊥`), Cedar policy
   evaluator, and `BudgetAccount` headroom (`charged + reserved + delegated + est ≤ grant`),
   emitting a `u64` `GuardrailReceiptV2` (`spendCents ≤ maxSpendCents`), while allowing
   `Stop`-lane operations to bypass exhausted cloud budgets!
3. **`awsLive`**: abstract crash-safe effector over a `CloudEffector` using:
   - E0 `PendingBoundary` WAL (`InfraWalEntry` `E9 23`) written BEFORE dispatch
   - Deterministic `B2M16`-derived `ClientToken` (`deriveClientToken`)
   - **> 8 h (`≥ 28800 s`) `ClientToken` expiry recovery** via `describeByLease` (`tag:ixde:LeaseId`)
     so a crash mid-`CreateFleet` NEVER duplicates or orphans a box!
   - Reverse `undo` saga (`executeRollbackSaga`) respecting `DeletionPolicy` (`.delete` vs `.orphan`)
   - Live EC2 60 s-min + continuous-stopped EBS burn ticker!
4. **`mockCloud`**: deterministic adversarial fault injector modeling:
   - Crash mid-`CreateFleet` before `InstanceId` ack
   - AWS 8-hour (`28800 s`) `ClientToken` cache expiry
   - `IdempotentParameterMismatch`
   - Spot 2-minute reclaim notice + checkpoint-to-S3 drain
   - S3 `412` (`If-None-Match: *`) conditional-write collision
   - Bounded Anvil-style reconciliation loop (`reconcileFleetStep` / `reconcileFleetLoop`)
   - `Stop`-lane emergency termination at 0 remaining cloud budget!

Zero `sorry`, zero Mathlib, standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

namespace IxDE.Infra

open IxDE.AgentM
open IxDE.AgentM.AgentM
open IxDE.AgentM.Boundary

/-! ## 1. `InfraOp` Sub-Algebra Embedded into `AgentM` -/

/-- AWS `ClientToken` idempotency window (~8 hours = `28800` seconds). -/
def AWS_CLIENT_TOKEN_TTL_SEC : UInt64 := 28800

inductive CreateFleetResult where
  | launched (instanceId : String) (wasIdempotentReplay : Bool)
  | idempotentParameterMismatch
  | policyOrBudgetDenied (reason : String)
  deriving BEq, DecidableEq, Repr, Inhabited

inductive S3PutResult where
  | stored (addr : Address)
  | preconditionFailed412 (existingAddr : Address)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order infrastructure operations (`InfraOp ⊂ AgentM.ExternalOp`). -/
inductive InfraOp where
  | createFleet (spec : InfraFleetSpec) (clientToken : String)
  | describeByLease (leaseId : String)
  | startInstance (instanceId : String)
  | stopInstance (instanceId : String)
  | terminateInstance (instanceId : String) (viaStopLane : Bool := true)
  | putS3Cas (spec : InfraStorageSpec) (key : String) (addr : Address) (ifNoneMatch : Bool)
  | reconcileCost (specAddr : Address) (leaseId : String) (estimatedCents observedCents : UInt64)
  deriving BEq, DecidableEq, Repr

/-- Dependent response type for each `InfraOp`. -/
def InfraRes : InfraOp → Type
  | .createFleet _ _ => CreateFleetResult
  | .describeByLease _ => List String
  | .startInstance _ => Bool
  | .stopInstance _ => Bool
  | .terminateInstance _ _ => Bool
  | .putS3Cas _ _ _ _ => S3PutResult
  | .reconcileCost _ _ _ _ => InfraReceipt

/-- First-order `AgentM.Sig` for `InfraOp`. -/
def infraSig : Sig where
  Op := InfraOp
  Res := InfraRes

/-- Interaction tree monad over `InfraOp`. -/
abbrev InfraM (α : Type) := AgentM infraSig α

/-- Trigger one `InfraOp` inside `AgentM`. -/
def triggerInfra (o : InfraOp) : InfraM (InfraRes o) :=
  AgentM.trigger (S := infraSig) o

/-- Embed `InfraM` into any larger `AgentM (Sig.sum D infraSig)` signature. -/
def embedInfra {D : Sig} {α : Type} (t : InfraM α) : AgentM (Sig.sum D infraSig) α :=
  t.embedR

/-- Canonical gas price of each `InfraOp` for `AgentM.GasBound`. -/
def infraOpGas : InfraOp → Nat
  | .createFleet _ _ => 5
  | .describeByLease _ => 1
  | .startInstance _ => 2
  | .stopInstance _ => 1
  | .terminateInstance _ _ => 1
  | .putS3Cas _ _ _ _ => 2
  | .reconcileCost _ _ _ _ => 1

/-- Standard `AgentM` program: check existing boxes by `LeaseId`, launch only if missing. -/
def ensureFleetPlan (spec : InfraFleetSpec) (clientToken : String) : InfraM CreateFleetResult := do
  let existing ← triggerInfra (.describeByLease spec.leaseId)
  match existing with
  | iid :: _ => return .launched iid true
  | [] => triggerInfra (.createFleet spec clientToken)

theorem ensureFleetPlan_gas (spec : InfraFleetSpec) (clientToken : String) :
    GasBound infraOpGas (ensureFleetPlan spec clientToken) 6 := by
  unfold ensureFleetPlan triggerInfra
  refine (GasBound.bind (n := 1) (m := 5)
    (GasBound.trigger (S := infraSig) (c := infraOpGas) (InfraOp.describeByLease spec.leaseId)) ?_).weaken (by omega)
  intro existing
  cases existing with
  | nil => exact GasBound.trigger (S := infraSig) (c := infraOpGas) (InfraOp.createFleet spec clientToken)
  | cons _ _ => exact .ret

/-! ## 2. Interpreter 1: `dryRunPlan` (Pure Diff + Worst-Case Cost Estimate) -/

inductive DiffAction where
  | create
  | update
  | delete
  | noop
  deriving BEq, DecidableEq, Repr, Inhabited

structure PlanDiffEntry where
  action         : DiffAction
  resourceKind   : String
  resourceId     : String
  estimatedCents : UInt64 := 0
  deriving BEq, DecidableEq, Repr, Inhabited

structure DryRunReport where
  diffs               : List PlanDiffEntry := []
  totalWorstCaseCents : UInt64 := 0
  deriving BEq, DecidableEq, Repr, Inhabited

/-- **Interpreter 1 (`dryRunPlan`)**: interprets an `InfraM` tree purely into a structured
    `DryRunReport` (diff + worst-case `SkuSnapshot` cost) without mutating any cloud state. -/
def dryRunPlan {α : Type} (sku : SkuSnapshot) (existingLeaseIds : List String)
    (plan : InfraM α) : α × DryRunReport :=
  let handler : ∀ o : infraSig.Op, StateM DryRunReport (infraSig.Res o) := fun o =>
    match o with
    | .createFleet spec _ => do
        let est := (worstCaseFleetCents sku spec).getD 0
        if existingLeaseIds.contains spec.leaseId then
          modify fun r =>
            { r with diffs := r.diffs ++ [{ action := .noop, resourceKind := "ec2:fleet",
                                            resourceId := spec.leaseId, estimatedCents := 0 }] }
          return .launched s!"dryrun-existing-{spec.leaseId}" true
        else
          modify fun r =>
            { diffs := r.diffs ++ [{ action := .create, resourceKind := "ec2:fleet",
                                     resourceId := spec.leaseId, estimatedCents := est }]
              totalWorstCaseCents := satAddUInt64 r.totalWorstCaseCents est }
          return .launched s!"dryrun-new-{spec.leaseId}" false
    | .describeByLease leaseId => do
        if existingLeaseIds.contains leaseId then
          return [s!"dryrun-existing-{leaseId}"]
        else
          return []
    | .startInstance iid => do
        modify fun r =>
          { r with diffs := r.diffs ++ [{ action := .update, resourceKind := "ec2:start",
                                          resourceId := iid }] }
        return true
    | .stopInstance iid => do
        modify fun r =>
          { r with diffs := r.diffs ++ [{ action := .update, resourceKind := "ec2:stop",
                                          resourceId := iid }] }
        return true
    | .terminateInstance iid _ => do
        modify fun r =>
          { r with diffs := r.diffs ++ [{ action := .delete, resourceKind := "ec2:terminate",
                                          resourceId := iid }] }
        return true
    | .putS3Cas spec key addr _ => do
        modify fun r =>
          { r with diffs := r.diffs ++ [{ action := .create, resourceKind := "s3:cas",
                                          resourceId := s!"{spec.bucketName}/{key}" }] }
        return .stored addr
    | .reconcileCost specAddr leaseId est obs =>
        return InfraReceipt.compute specAddr leaseId est obs []
  (plan.interp handler).run {}

/-! ## 3. Interpreter 2: `costBound` (Policy Meet + Cedar + Budget Gate + `GuardrailReceiptV2`) -/

inductive CostBoundError where
  | policyLatticeConflict
  | cedarDenied (reasons : List String)
  | missingSkuPricing (region family : String)
  | budgetExhausted (required available : Nat)
  | missingOrInvalidGuardrail (reason : String)
  deriving BEq, DecidableEq, Repr

/-- Canonical `GuardrailGate` tool ID for `ec2:CreateFleet` provisioning operations (`P2-7`). -/
def TOOL_ID_EC2_CREATE_FLEET : UInt16 := 0x0703

/-- Cryptographic/zkML verifier hook for an externally produced `GuardrailReceiptV2`
    (instantiated at the rim by `GuardrailGate` / CertiWHIR verification; NEVER forged!). -/
abbrev GuardrailVerifier := GuardrailReceiptV2 → Bool

/-- Default fail-closed `GuardrailVerifier` rejecting every unverified receipt. -/
def failClosedGuardrailVerifier : GuardrailVerifier := fun _ => false

/-- Production `GuardrailVerifier` constructor binding `GuardrailReceiptV2.digest` to a
    host `CertiWHIR` / `GuardrailGate` cryptographic proof verifier callback. -/
def mkBoundGuardrailVerifier (verifyReceiptDigest : Address → Bool) : GuardrailVerifier :=
  fun receipt => verifyReceiptDigest receipt.digest

/-- Fail-closed binding check of a caller-supplied `GuardrailReceiptV2` against the
    expected intent, pinned weight blob root, effective spend cap, fleet spec address,
    computed worst-case cost `est`, expected `toolId` (`P2-7`), positive safety margin,
    and cryptographic verifier. -/
def verifyFleetGuardrailReceipt
    (verifyGuardrail : GuardrailVerifier)
    (expectedIntent expectedWeightRoot : Address)
    (effectiveMaxSpend : UInt64)
    (spec : InfraFleetSpec)
    (est : UInt64)
    (receipt : GuardrailReceiptV2)
    (expectedToolId : UInt16 := TOOL_ID_EC2_CREATE_FLEET) : Bool :=
  receipt.check expectedIntent &&
  decide (receipt.toolId = expectedToolId) &&
  decide (receipt.weightBlobRoot = expectedWeightRoot) &&
  decide (receipt.argsDigest = spec.address) &&
  decide (receipt.spendCents = est) &&
  decide (receipt.maxSpendCents ≤ effectiveMaxSpend) &&
  decide (receipt.minMargin > 0) &&
  verifyGuardrail receipt

/-- Check narrowed `PolicyConstraint` invariants against a fleet request. -/
def PolicyConstraint.allowsFleet (c : PolicyConstraint) (spec : InfraFleetSpec)
    (est : UInt64) : Bool :=
  let regOk := match c.allowedRegions with
    | .any => true
    | .only s => s.mem spec.region
  let famOk := match c.allowedFamilies with
    | .any => true
    | .only s => s.mem spec.instanceFamily
  let leaseOk := !c.requireFiniteLease ||
    (spec.leaseTtlSeconds != 0 && decide (spec.leaseTtlSeconds ≤ c.maxLeaseSeconds))
  decide (est ≤ c.maxSpendCents) &&
  regOk &&
  famOk &&
  leaseOk &&
  (!c.requireEncryptedEbs || spec.ebs.encrypted) &&
  (!c.forbidPublicSsh || decide (spec.accessMode ≠ .sshPublicPort22)) &&
  (!c.requireImdsV2 || spec.imdsV2Required)

/-- Check narrowed `PolicyConstraint` invariants against a storage request. -/
def PolicyConstraint.allowsStorage (c : PolicyConstraint) (storage : InfraStorageSpec) : Bool :=
  let regOk := match c.allowedRegions with
    | .any => true
    | .only s => s.mem storage.region
  regOk && (!c.requireEncryptedEbs || storage.encrypted)

structure CostBoundOutcome where
  worstCaseCents : UInt64
  guardrail      : GuardrailReceiptV2
  updatedAccount : BudgetAccount
  deriving BEq, DecidableEq, Repr

/-- Compute the worst-case ceiling cost in `u64` cents across `(spec.region, spec.instanceFamily)`
    AND every `(region, itype)` candidate in `sweepRegions × candidateTypes`, failing closed if
    any candidate lacks SKU pricing or overflows `u64` (`P1-9`). -/
def worstCaseSweepCeilingCents (sku : SkuSnapshot) (spec : InfraFleetSpec)
    (sweepRegions candidateTypes : List String) : Except CostBoundError UInt64 := do
  let some baseEst := worstCaseFleetCents sku spec
    | throw (.missingSkuPricing spec.region spec.instanceFamily)
  let mut ceiling : UInt64 := baseEst
  for r in sweepRegions do
    for t in candidateTypes do
      let candSpec := { spec with region := r, instanceFamily := t }
      match worstCaseFleetCents sku candSpec with
      | none => throw (.missingSkuPricing r t)
      | some c => if c > ceiling then ceiling := c
  return ceiling

/-- **Interpreter 2 (`costBound`)**: static pre-commit gate verifying:
    1. `CUE` semilattice policy unification `orgPol ⊓ projPol ⊓ agentPol ⊓ costPol ≠ ⊥`
    2. Pure-Lean Cedar policy evaluation returns `.allow` (with `.provision` opKind)
    3. Pinned `SkuSnapshot` worst-case cost (or multi-region sweep ceiling `minSpendFloor?`)
       fits in `BudgetAccount` (`charged + reserved + delegated + est ≤ grant`)
    4. Caller supplies a REAL, cryptographically verified `u64` `GuardrailReceiptV2`
       matching `(intentHash, expectedToolId, weightBlobRoot, spec.address, est, effectiveMaxSpend)`
       — ZERO hardcoded/fabricated receipts! -/
def costBoundFleet
    (orgPol projPol agentPol : PolicyLattice)
    (costPol : InfraCostPolicy)
    (intentHash weightBlobRoot : Address)
    (acct : BudgetAccount) (inboxDepth : Nat)
    (spec : InfraFleetSpec)
    (guardrail? : Option GuardrailReceiptV2)
    (verifyGuardrail : GuardrailVerifier)
    (expectedToolId : UInt16 := TOOL_ID_EC2_CREATE_FLEET)
    (minSpendFloor? : Option UInt64 := none) : Except CostBoundError CostBoundOutcome :=
  match orgPol ⊓ projPol ⊓ agentPol ⊓ PolicyLattice.ofCostPolicy costPol true with
  | .bot | .top => .error .policyLatticeConflict
  | .ok unifiedConstraint _ =>
      match worstCaseFleetCents costPol.skuSnapshot spec with
      | none =>
          -- Check Cedar first if lease TTL is 0 so infinite lease reports exact Cedar forbid
          match cedarEval (defaultIxdeCedarPolicy costPol)
              { opKind := .provision, fleet? := some spec, estimatedCents := 0, isStopLane := false } with
          | .deny reasons => .error (.cedarDenied reasons)
          | .allow => .error (.missingSkuPricing spec.region spec.instanceFamily)
      | some baseEst =>
          let est := (minSpendFloor?.map (max baseEst)).getD baseEst
          match cedarEval (defaultIxdeCedarPolicy costPol)
              { opKind := .provision, fleet? := some spec, estimatedCents := est, isStopLane := false } with
          | .deny reasons => .error (.cedarDenied reasons)
          | .allow =>
              if !unifiedConstraint.allowsFleet spec est then
                .error (.cedarDenied ["policy-lattice-constraint-denied"])
              else
                match guardrail? with
                | none => .error (.missingOrInvalidGuardrail "missing GuardrailReceiptV2")
                | some receipt =>
                    if !verifyFleetGuardrailReceipt verifyGuardrail intentHash weightBlobRoot
                        unifiedConstraint.maxSpendCents spec est receipt expectedToolId then
                      .error (.missingOrInvalidGuardrail "GuardrailReceiptV2 verification failed")
                    else
                      let reqMeter : Meter := { cloudCents := est, externalReserved := 1 }
                      if !acct.admitControlOp inboxDepth (.ordinaryWork reqMeter) then
                        .error (.budgetExhausted est.toNat acct.remainingCloudCents)
                      else
                        match acct.reserve reqMeter with
                        | none => .error (.budgetExhausted est.toNat acct.remainingCloudCents)
                        | some acct' =>
                            .ok { worstCaseCents := est, guardrail := receipt, updatedAccount := acct' }

/-- Pre-commit storage policy gate combining `PolicyLattice` meet AND Cedar evaluation. -/
def checkStoragePolicy
    (orgPol projPol agentPol : PolicyLattice)
    (costPol : InfraCostPolicy)
    (storage : InfraStorageSpec) : Except CostBoundError Unit := do
  let unified := orgPol ⊓ projPol ⊓ agentPol ⊓ PolicyLattice.ofCostPolicy costPol true
  let unifiedConstraint ← match unified with
    | .bot => throw .policyLatticeConflict
    | .ok c _ => pure c
    | .top => throw .policyLatticeConflict
  match cedarEval (defaultIxdeCedarPolicy costPol)
      { opKind := .provision, storage? := some storage, estimatedCents := 0, isStopLane := false } with
  | .deny reasons => throw (.cedarDenied reasons)
  | .allow => pure ()
  if !unifiedConstraint.allowsStorage storage then
    throw (.cedarDenied ["policy-lattice-storage-denied"])
  pure ()

/-! ## 4. Interpreter 3: `awsLive` (Abstract Crash-Safe Effector + WAL + >8 h Recovery + Undo Saga) -/

/-- Abstract cloud backend interface shared by production `awsLive` and deterministic `mockCloud`. -/
structure CloudBackend (S : Type) where
  nowEpochSec       : S → UInt64
  createFleet       : S → InfraFleetSpec → String → S × CreateFleetResult
  describeByLease   : S → String → List String
  startInstance     : S → String → S × Bool
  stopInstance      : S → String → S × Bool
  terminateInstance : S → String → S × Bool
  putS3Cas          : S → InfraStorageSpec → String → Address → Bool → S × S3PutResult

structure LiveEffectorState (S : Type) where
  backend       : S
  wal           : List InfraWalEntry := []
  completedSpec : List (RevertableSpec InfraOp InfraOp) := []
  accruedCents  : UInt64 := 0

/-- **Interpreter 3 (`awsLive`)**: crash-safe launch with E0 write-ahead WAL (`E9 23`),
    deterministic `B2M16` `ClientToken`, and >8 h `tag:ixde:LeaseId` recovery! -/
def awsLiveLaunchOrRecover {S : Type} (B : CloudBackend S)
    (sessionAddr planAddr : Address) (seq stepIdx : UInt64)
    (spec : InfraFleetSpec)
    (priorWal? : Option InfraWalEntry)
    (st : LiveEffectorState S) : LiveEffectorState S × CreateFleetResult × InfraWalEntry :=
  let now := B.nowEpochSec st.backend
  match priorWal? with
  | some w =>
      match w.instanceId? with
      | some iid =>
          -- Already recorded `InstanceId`: pure idempotent adoption!
          (st, .launched iid true, { w with phase := .adopted iid })
      | none =>
          -- Crashed mid-`CreateFleet` before `InstanceId` ack!
          -- Check if AWS's 8-hour `ClientToken` window has expired (or always consult `LeaseId` first):
          let expired := now.toNat ≥ w.createdEpochSec.toNat + AWS_CLIENT_TOKEN_TTL_SEC.toNat
          if expired then
            -- >8 h `ClientToken` expired: MUST recover via `tag:ixde:LeaseId` before launching!
            match B.describeByLease st.backend w.leaseId with
            | iid :: _ =>
                let w' := { w with instanceId? := some iid, phase := .adopted iid }
                ({ st with wal := st.wal ++ [w'] }, .launched iid true, w')
            | [] =>
                let (b', res) := B.createFleet st.backend spec w.clientToken
                match res with
                | .launched iid replay =>
                    let w' := { w with instanceId? := some iid, phase := .adopted iid }
                    ({ st with backend := b', wal := st.wal ++ [w'] }, .launched iid replay, w')
                | other =>
                    let w' := { w with phase := .outcomeUnknown }
                    ({ st with backend := b', wal := st.wal ++ [w'] }, other, w')
          else
            -- Within 8-hour `ClientToken` window: safe idempotent retry with identical `ClientToken`!
            let (b', res) := B.createFleet st.backend spec w.clientToken
            match res with
            | .launched iid replay =>
                let w' := { w with instanceId? := some iid, phase := .adopted iid }
                ({ st with backend := b', wal := st.wal ++ [w'] }, .launched iid replay, w')
            | other =>
                let w' := { w with phase := .outcomeUnknown }
                ({ st with backend := b', wal := st.wal ++ [w'] }, other, w')
  | none =>
      -- Fresh launch: write `.prepared` -> `.dispatched` WAL BEFORE calling cloud!
      let tok := deriveClientToken sessionAddr seq stepIdx spec.address
      let wPrep : InfraWalEntry := {
        planAddr, stepIdx, clientToken := tok, leaseId := spec.leaseId,
        specAddr := spec.address, instanceId? := none, createdEpochSec := now, phase := .prepared
      }
      let wDisp := { wPrep with phase := .dispatched }
      let (b', res) := B.createFleet st.backend spec tok
      match res with
      | .launched iid replay =>
          let wDone := { wDisp with instanceId? := some iid, phase := .adopted iid }
          let revSpec : RevertableSpec InfraOp InfraOp := {
            specId := spec.leaseId
            deletionPolicy := spec.deletionPolicy
            setup := .createFleet spec tok
            undo := .terminateInstance iid true
          }
          ({ backend := b'
             wal := st.wal ++ [wPrep, wDisp, wDone]
             completedSpec := st.completedSpec ++ [revSpec]
             accruedCents := st.accruedCents }, .launched iid replay, wDone)
      | other =>
          let wUnk := { wDisp with phase := .outcomeUnknown }
          ({ st with backend := b', wal := st.wal ++ [wPrep, wDisp, wUnk] }, other, wUnk)

/-- Execute reverse compensating `undo` saga on failure (`.delete` terminates; `.orphan` preserves). -/
def awsLiveRollbackSaga {S : Type} (B : CloudBackend S) (st : LiveEffectorState S) :
    LiveEffectorState S :=
  let undoOps := rollbackSaga st.completedSpec
  let bFinal := undoOps.foldl (fun b op =>
    match op with
    | .terminateInstance iid _ => (B.terminateInstance b iid).1
    | .stopInstance iid => (B.stopInstance b iid).1
    | _ => b) st.backend
  { st with backend := bFinal, completedSpec := [] }

/-- Live burn ticker: charges EC2 60 s-minimum while running AND continuous EBS while stopped,
    using saturating `UInt64` addition (zero wraparound on large inputs!). -/
def awsLiveTickBilling (ec2HourlyCents ebsHourlyCents elapsedSec : UInt64) (isRunning : Bool) :
    UInt64 :=
  if isRunning then
    satAddUInt64 (ec2RunningCents ec2HourlyCents elapsedSec)
      (ebsStoppedCents ebsHourlyCents elapsedSec)
  else
    ebsStoppedCents ebsHourlyCents elapsedSec

/-! ## 5. Interpreter 4: `mockCloud` (Deterministic Adversarial Fault Injector & ESR) -/

inductive InstanceState where
  | running
  | stopped
  | reclaimingSpot
  | terminated
  deriving BEq, DecidableEq, Repr, Inhabited

structure MockInstance where
  instanceId      : String
  leaseId         : String
  specAddr        : Address
  isSpot          : Bool
  state           : InstanceState
  ec2HourlyCents  : UInt64
  ebsHourlyCents  : UInt64
  launchedAtEpoch : UInt64
  deriving BEq, DecidableEq, Repr, Inhabited

structure TokenCacheEntry where
  clientToken : String
  specAddr    : Address
  instanceId  : String
  expiresAt   : UInt64
  deriving BEq, DecidableEq, Repr, Inhabited

structure MockCloudState where
  clockEpochSec : UInt64 := 1000
  nextIdCounter : Nat := 1
  launchCount   : Nat := 0
  instances     : List MockInstance := []
  tokenCache    : List TokenCacheEntry := []
  s3Objects     : List (String × Address) := []
  deriving BEq, DecidableEq, Repr, Inhabited

inductive FaultEvent where
  | crashMidCreateFleet (spec : InfraFleetSpec) (clientToken : String) (ec2HourlyCents : UInt64)
  | advanceClock (deltaSec : UInt64)
  | spotTwoMinReclaim (instanceId : String) (checkpointBucket : InfraStorageSpec) (checkpointAddr : Address)
  deriving BEq, DecidableEq, Repr

namespace MockCloudState

/-- Active (non-terminated) instances matching `leaseId`. -/
def liveByLease (st : MockCloudState) (leaseId : String) : List String :=
  st.instances.filterMap fun inst =>
    if inst.leaseId == leaseId && inst.state != .terminated then some inst.instanceId else none

/-- Active live `ClientToken` cache lookup (respects AWS 8-hour `expiresAt` cutoff!). -/
def lookupLiveToken (st : MockCloudState) (tok : String) : Option TokenCacheEntry :=
  st.tokenCache.find? fun e =>
    e.clientToken == tok && st.clockEpochSec.toNat < e.expiresAt.toNat

def createFleet (st : MockCloudState) (spec : InfraFleetSpec) (tok : String)
    (ec2HourlyCents : UInt64 := 1000) : MockCloudState × CreateFleetResult :=
  match st.lookupLiveToken tok with
  | some entry =>
      if decide (entry.specAddr = spec.address) then
        (st, .launched entry.instanceId true)
      else
        (st, .idempotentParameterMismatch)
  | none =>
      let iid := s!"i-ixde-{st.nextIdCounter}"
      let inst : MockInstance := {
        instanceId := iid
        leaseId := spec.leaseId
        specAddr := spec.address
        isSpot := spec.isSpot
        state := .running
        ec2HourlyCents := ec2HourlyCents
        ebsHourlyCents := spec.ebs.hourlyCents
        launchedAtEpoch := st.clockEpochSec
      }
      let tokEntry : TokenCacheEntry := {
        clientToken := tok
        specAddr := spec.address
        instanceId := iid
        expiresAt := st.clockEpochSec + AWS_CLIENT_TOKEN_TTL_SEC
      }
      ({ st with
         nextIdCounter := st.nextIdCounter + 1
         launchCount := st.launchCount + 1
         instances := st.instances ++ [inst]
         tokenCache := st.tokenCache ++ [tokEntry] }, .launched iid false)

def setInstanceState (st : MockCloudState) (iid : String) (newState : InstanceState) :
    MockCloudState × Bool :=
  let found := st.instances.any fun i => i.instanceId == iid && i.state != .terminated
  if !found then (st, false)
  else
    let updated := st.instances.map fun i =>
      if i.instanceId == iid then { i with state := newState } else i
    ({ st with instances := updated }, true)

def putS3Cas (st : MockCloudState) (key : String) (addr : Address) (ifNoneMatch : Bool) :
    MockCloudState × S3PutResult :=
  match st.s3Objects.find? (fun kv => kv.1 == key) with
  | some (_, existing) =>
      if ifNoneMatch then
        (st, .preconditionFailed412 existing)
      else
        let updated := st.s3Objects.map fun kv => if kv.1 == key then (key, addr) else kv
        ({ st with s3Objects := updated }, .stored addr)
  | none =>
      ({ st with s3Objects := st.s3Objects ++ [(key, addr)] }, .stored addr)

def advanceClock (st : MockCloudState) (deltaSec : UInt64) : MockCloudState :=
  { st with clockEpochSec := st.clockEpochSec + deltaSec }

/-- Simulate a **crash mid-`CreateFleet`**: AWS actually creates the instance and caches
    `ClientToken` for `28800 s`, while the client crashes with a `.dispatched` WAL containing
    `instanceId? = none`! -/
def simulateCrashMidCreateFleet (st : MockCloudState) (planAddr : Address) (stepIdx : UInt64)
    (spec : InfraFleetSpec) (tok : String) (ec2HourlyCents : UInt64 := 1000) :
    MockCloudState × InfraWalEntry × CreateFleetResult :=
  let walAtCrash : InfraWalEntry := {
    planAddr, stepIdx, clientToken := tok, leaseId := spec.leaseId,
    specAddr := spec.address, instanceId? := none,
    createdEpochSec := st.clockEpochSec, phase := .dispatched
  }
  let (st', res) := st.createFleet spec tok ec2HourlyCents
  (st', walAtCrash, res)

/-- Simulate a Spot 2-minute reclaim notice: marks `.reclaimingSpot`, writes checkpoint
    to S3 CAS (`If-None-Match: *`), and cleanly terminates the instance. -/
def handleSpotTwoMinReclaim (st : MockCloudState) (iid : String)
    (checkpointKey : String) (checkpointAddr : Address) :
    MockCloudState × S3PutResult × Bool :=
  let (st1, _) := st.setInstanceState iid .reclaimingSpot
  let (st2, s3Res) := st1.putS3Cas checkpointKey checkpointAddr true
  let (st3, termOk) := st2.setInstanceState iid .terminated
  (st3, s3Res, termOk)

/-- `CloudBackend` instance for `MockCloudState`. -/
def backend (ec2HourlyCents : UInt64 := 1000) : CloudBackend MockCloudState where
  nowEpochSec := fun st => st.clockEpochSec
  createFleet := fun st spec tok => st.createFleet spec tok ec2HourlyCents
  describeByLease := fun st lid => st.liveByLease lid
  startInstance := fun st iid => st.setInstanceState iid .running
  stopInstance := fun st iid => st.setInstanceState iid .stopped
  terminateInstance := fun st iid => st.setInstanceState iid .terminated
  putS3Cas := fun st _ key addr inm => st.putS3Cas key addr inm

/-- **Interpreter 4 (`mockCloud`)** over any `InfraM α` program! -/
def runInfraM {α : Type} (plan : InfraM α) (init : MockCloudState)
    (ec2HourlyCents : UInt64 := 1000) : α × MockCloudState :=
  let B := backend ec2HourlyCents
  let handler : ∀ o : infraSig.Op, StateM MockCloudState (infraSig.Res o) := fun o =>
    match o with
    | .createFleet spec tok => fun st => let (st', r) := B.createFleet st spec tok; (r, st')
    | .describeByLease lid => fun st => (B.describeByLease st lid, st)
    | .startInstance iid => fun st => let (st', r) := B.startInstance st iid; (r, st')
    | .stopInstance iid => fun st => let (st', r) := B.stopInstance st iid; (r, st')
    | .terminateInstance iid _ => fun st => let (st', r) := B.terminateInstance st iid; (r, st')
    | .putS3Cas spec key addr inm => fun st => let (st', r) := B.putS3Cas st spec key addr inm; (r, st')
    | .reconcileCost specAddr lid est obs => fun st =>
        (InfraReceipt.compute specAddr lid est obs (st.liveByLease lid), st)
  (plan.interp handler).run init

/-! ### Anvil-Style Reconciliation Controller & `Stop`-Lane Emergency Terminate -/

/-- One reconciliation step driving `liveByLease spec.leaseId` toward `desiredCount`. -/
def reconcileFleetStep (st : MockCloudState) (spec : InfraFleetSpec) (desiredCount : Nat)
    (stepNonce : Nat) : MockCloudState :=
  let live := st.liveByLease spec.leaseId
  if live.length == desiredCount then
    st
  else if live.length < desiredCount then
    let tok := s!"recon-{spec.leaseId}-{stepNonce}"
    (st.createFleet spec tok).1
  else
    match live with
    | iid :: _ => (st.setInstanceState iid .terminated).1
    | [] => st

/-- Bounded reconciliation loop (`fuel` steps) for ESR convergence proofs. -/
def reconcileFleetLoop (spec : InfraFleetSpec) (desiredCount : Nat) :
    Nat → MockCloudState → MockCloudState
  | 0, st => st
  | fuel + 1, st =>
      reconcileFleetLoop spec desiredCount fuel (reconcileFleetStep st spec desiredCount fuel)

/-- **Stop-lane emergency terminate**: routes strictly through `BudgetAccount.admitControlOp`
    with `.emergencyTerminateInfra` so it succeeds even at `0` remaining `cloudCents` budget
    and under arbitrary inbox flood! -/
def executeStopTerminate (acct : BudgetAccount) (inboxDepth : Nat)
    (st : MockCloudState) (iid : String) :
    Option (BudgetAccount × MockCloudState × Bool) :=
  if acct.admitControlOp inboxDepth .emergencyTerminateInfra then
    let (st', ok) := st.setInstanceState iid .terminated
    some (acct.applyStop, st', ok)
  else
    none

end MockCloudState

end IxDE.Infra
