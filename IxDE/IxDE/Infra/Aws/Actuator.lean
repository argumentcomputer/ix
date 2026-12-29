import Ix.Address
import IxDE.AgentM.Meter
import IxDE.AgentM.Grant
import IxDE.AgentM.Boundary
import IxDE.Infra.Spec
import IxDE.Infra.Policy
import IxDE.Infra.Machine
import IxDE.Infra.Aws.SigV4
import IxDE.Infra.Aws.Xml
import IxDE.Infra.Aws.CeDecode
import IxDE.Infra.Aws.DiskWal
import IxDE.Infra.Aws.Transport

/-!
# `IxDE.Infra.Aws.Actuator` — Pure-Lean Minimal Audited AWS Actuator (~10 Ops)

Replaces the duplicate Rust crate with a 100% pure-Lean actuator calling
`IxDE.Infra.{Spec,Policy,Machine}` directly (zero duplicate codecs, zero duplicate policy
or billing logic, zero JSON, zero `partial`, zero `unsafe`):

1. `ec2DescribeSubnets` & `ec2DescribeInstanceTypeOfferings` + `buildFleetOverrides`
2. `ec2DryRunCreateFleet` (`DryRun=true` IAM preflight expecting `412 DryRunOperation`)
3. `ec2CreateFleetSweep`:
   - Layer 1 gate via `IxDE.Infra.costBoundFleet` requiring a REAL verified `GuardrailReceiptV2`
   - **Per-region deterministic `ClientToken`** via `deriveRegionClientToken` (P1-11: zero
     cross-region token collision/reuse!)
   - Atomic `DiskWal` `E9 23` persistence BEFORE AWS call
   - `< 8 h` AND `>= 8 h` (`tag:ixde:LeaseId`) crash recovery + multi-region reconciliation
     across throttled/crashed regions with **ZERO duplicate launches**!
4. `ec2DescribeInstances` (`byLeaseId`, `byClientToken`, `byInstanceIds`)
5. `ec2StartInstance`, `ec2StopInstance`, `ec2TerminateInstance`, `ec2ResizeInstance`
   (`Stop`/`Terminate` routed through reserved `Stop` lane even at `0` budget & inbox flood!)
   + `executeRollbackSaga` respecting `DeletionPolicy` (`.delete` vs `.orphan`)
6. `ec2CreateCapacityReservation` / `ec2CancelCapacityReservation`
7. `s3CasPut` / `s3CasGet`:
   - Strict `validateS3BucketName`, `validateS3ObjectKey`, `validateAwsRegion` (P1-11!)
   - `checkStoragePolicy` (`PolicyLattice` meet + Cedar!)
   - `If-None-Match: *` / `If-Match`, `x-amz-checksum-sha256`, `x-amz-server-side-encryption: aws:kms`,
     `x-amz-object-lock-*` on immutable epoch puts
   - Unconditional `Address.b2m16Pure body == expectedAddr` fail-closed re-verification on GET!
8. `ceGetCostAndUsage` → `CeDecode.decodeCostExplorerTotalCents` → canonical binary `E9 22` `InfraReceipt`!

Standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

namespace IxDE.Infra.Aws

open IxDE.AgentM
open IxDE.AgentM.Boundary
open IxDE.Infra
open IxDE.Infra.Aws.Xml
open IxDE.Infra.Aws.CeDecode

private def EC2_API_VERSION : String := "2016-11-15"
private def THROTTLE_CODES : List String := ["RequestLimitExceeded", "Throttling", "ThrottlingException"]
private def QUOTA_CODES : List String := ["VcpuLimitExceeded", "InstanceLimitExceeded"]
private def CAPACITY_CODES : List String := ["InsufficientInstanceCapacity"]

/-! ## 1. Strict S3 Bucket, Object Key & AWS Region Validators (P1-11) -/

private def isLowerAsciiAlnum (b : UInt8) : Bool :=
  (b ≥ 'a'.toNat.toUInt8 && b ≤ 'z'.toNat.toUInt8) ||
  (b ≥ '0'.toNat.toUInt8 && b ≤ '9'.toNat.toUInt8)

private def looksLikeIpv4 (s : String) : Bool :=
  let parts := s.splitOn "."
  parts.length == 4 && parts.all fun p =>
    let bs := p.toUTF8
    bs.size >= 1 && bs.size <= 3 &&
    Id.run do
      for i in [:bs.size] do
        let b := bs.get! i
        if b < '0'.toNat.toUInt8 || b > '9'.toNat.toUInt8 then return false
      return true

/-- Strictly validate an AWS S3 bucket name (`[a-z0-9.-]{3,63}`, starts/ends alnum,
    no `..`, `.-`, `-.`, no IPv4 form, no `/`, `?`, `#`, whitespace, or control chars). -/
def validateS3BucketName (bucket : String) : Except String Unit := do
  let bs := bucket.toUTF8
  if bs.size < 3 || bs.size > 63 then
    throw s!"invalid S3 bucket name length ({bs.size}): '{bucket}'"
  if !isLowerAsciiAlnum (bs.get! 0) || !isLowerAsciiAlnum (bs.get! (bs.size - 1)) then
    throw s!"S3 bucket name must start and end with lowercase alphanumeric: '{bucket}'"
  let mut prev : UInt8 := 0
  for i in [:bs.size] do
    let b := bs.get! i
    if !(isLowerAsciiAlnum b || b == '.'.toNat.toUInt8 || b == '-'.toNat.toUInt8) then
      throw s!"invalid character in S3 bucket name: '{bucket}'"
    if i > 0 then
      let dot := '.'.toNat.toUInt8
      let dash := '-'.toNat.toUInt8
      if (prev == dot && b == dot) || (prev == dot && b == dash) || (prev == dash && b == dot) then
        throw s!"invalid adjacent separator in S3 bucket name: '{bucket}'"
    prev := b
  if looksLikeIpv4 bucket then
    throw s!"S3 bucket name must not be formatted as an IPv4 address: '{bucket}'"
  pure ()

/-- Strictly validate an S3 object key or `key_override` against path traversal (`..`, `.`),
    leading/trailing `/`, empty segments (`//`), query/fragment smuggling (`?`, `#`, `%`),
    backslashes, whitespace, and control/CRLF/NUL characters! -/
def validateS3ObjectKey (key : String) : Except String String := do
  let bs := key.toUTF8
  if bs.size == 0 || bs.size > 1024 then
    throw s!"invalid S3 object key length ({bs.size})"
  if key.startsWith "/" || key.endsWith "/" then
    throw s!"S3 object key must not start or end with '/': '{key}'"
  for i in [:bs.size] do
    let b := bs.get! i
    -- Reject control chars (incl. \0, \r, \n, \t), space, DEL, ?, #, %, \
    if b <= 0x20 || b >= 0x7F ||
       b == '?'.toNat.toUInt8 || b == '#'.toNat.toUInt8 ||
       b == '%'.toNat.toUInt8 || b == '\\'.toNat.toUInt8 then
      throw s!"invalid character in S3 object key: '{key}'"
  let segments := key.splitOn "/"
  for seg in segments do
    if seg.isEmpty || seg == "." || seg == ".." then
      throw s!"path traversal or empty segment rejected in S3 object key: '{key}'"
  return key

/-- Strictly validate an AWS region identifier (e.g. `us-east-1`). -/
def validateAwsRegion (region : String) : Except String Unit := do
  let bs := region.toUTF8
  if bs.size < 4 || bs.size > 32 then
    throw s!"invalid AWS region '{region}'"
  if !isLowerAsciiAlnum (bs.get! 0) || !isLowerAsciiAlnum (bs.get! (bs.size - 1)) then
    throw s!"invalid AWS region '{region}'"
  for i in [:bs.size] do
    let b := bs.get! i
    if !(isLowerAsciiAlnum b || b == '-'.toNat.toUInt8) then
      throw s!"invalid character in AWS region '{region}'"
  pure ()

/-! ## 2. Actuator Types & Sweep Planning Helpers -/

structure EndpointOverride where
  scheme : HttpScheme
  host   : String
  port?  : Option UInt16 := none
  deriving BEq, Repr, Inhabited

structure SubnetInfo where
  subnetId         : String
  availabilityZone : String
  deriving BEq, DecidableEq, Repr, Inhabited

structure InstanceOffering where
  instanceType     : String
  availabilityZone : String
  deriving BEq, DecidableEq, Repr, Inhabited

structure FleetOverride where
  instanceType     : String
  subnetId         : String
  priority         : Nat
  availabilityZone : String
  deriving BEq, DecidableEq, Repr, Inhabited

def buildFleetOverrides (types : List String) (subnets : List SubnetInfo)
    (offerings : List InstanceOffering) : List FleetOverride := Id.run do
  let mut out : Array FleetOverride := #[]
  let mut prio : Nat := 0
  for itype in types do
    for sub in subnets do
      let offered := offerings.any fun o =>
        o.instanceType == itype && o.availabilityZone == sub.availabilityZone
      if offered then
        out := out.push {
          instanceType := itype, subnetId := sub.subnetId,
          priority := prio, availabilityZone := sub.availabilityZone
        }
    prio := prio + 1
  return out.toList

inductive SweepRegionOutcome where
  | miss
  | throttled
  | exhausted
  deriving BEq, DecidableEq, Repr, Inhabited

structure FleetItemError where
  errorCode     : String
  errorMessage  : String
  instanceType? : Option String := none
  subnetId?     : Option String := none
  deriving BEq, Repr, Inhabited

def classifyFleetErrors (errors : List FleetItemError) : SweepRegionOutcome :=
  let codes := errors.map (·.errorCode)
  if codes.any (fun c => THROTTLE_CODES.contains c) then .throttled
  else if !codes.isEmpty && codes.all (fun c => QUOTA_CODES.contains c) then .exhausted
  else .miss

inductive InstanceQuery where
  | byLeaseId (leaseId : String)
  | byClientToken (clientToken : String)
  | byInstanceIds (instanceIds : List String)
  deriving BEq, Repr

structure Ec2InstanceInfo where
  instanceId             : String
  state                  : String
  instanceType           : String
  availabilityZone       : String
  clientToken?           : Option String := none
  capacityReservationId? : Option String := none
  tags                   : List (String × String) := []
  deriving BEq, Repr, Inhabited

def Ec2InstanceInfo.isLive (info : Ec2InstanceInfo) : Bool :=
  info.state != "terminated" && info.state != "shutting-down"

structure CreateFleetOutcome where
  region              : String
  instanceId          : String
  wasIdempotentReplay : Bool
  clientToken         : String
  walEntry            : InfraWalEntry
  guardrail           : GuardrailReceiptV2
  updatedAccount      : BudgetAccount
  worstCaseCents      : UInt64
  deriving BEq, Repr

structure CapacityReservationRequest where
  region          : String
  availabilityZone : String
  instanceType    : String
  instanceCount   : UInt64
  leaseId         : String
  durationSeconds : UInt64
  maxCostCents    : UInt64
  intentHash      : Address
  deriving BEq, Repr

structure CapacityReservationOutcome where
  reservationId  : String
  clientToken    : String
  endDateRfc3339 : String
  deriving BEq, Repr

inductive S3Precondition where
  | ifNoneMatchStar
  | ifMatch (etag : String)
  deriving BEq, Repr

inductive S3PutOutcome where
  | stored (key : String) (addr : Address) (etag : String) (sha256B64 : String)
  | preconditionFailed412 (key : String) (existingEtag? : Option String)
  deriving BEq, Repr

inductive UndoAction where
  | terminateInstance (region instanceId : String)
  | stopInstance (region instanceId : String)
  | cancelCapacityReservation (region reservationId : String)
  deriving BEq, Repr

/-- Structured actuator errors mirroring `IxDE.Infra` & AWS API failures. -/
inductive AwsActuatorError where
  | policyLatticeConflict
  | cedarDenied (reasons : List String)
  | missingSkuPricing (region family : String)
  | budgetExhausted (required available : Nat)
  | guardrailViolation (reason : String)
  | walIo (msg : String)
  | transport (msg : String)
  | awsApi (status : Nat) (code message : String)
  | dryRunPreflightFailed (code message : String)
  | idempotentParameterMismatch (clientToken : String)
  | noCapacity (summary : String)
  | quotaExhausted (summary : String)
  | s3IntegrityMismatch (key expected actual : String)
  | xmlDecode (msg : String)
  | costExplorerDecode (msg : String)
  | invalidInput (msg : String)
  deriving BEq, Repr

private def ofCostBoundError : CostBoundError → AwsActuatorError
  | .policyLatticeConflict => .policyLatticeConflict
  | .cedarDenied rs => .cedarDenied rs
  | .missingSkuPricing r f => .missingSkuPricing r f
  | .budgetExhausted req avail => .budgetExhausted req avail
  | .missingOrInvalidGuardrail reason => .guardrailViolation reason

/-- Minimal audited Pure-Lean AWS Actuator (~10 operations). -/
structure IxAwsActuator where
  transport         : AwsTransport
  creds             : AwsCredentials
  wal               : DiskWal
  endpointOverride? : Option EndpointOverride := none
  clock             : IO UInt64

namespace IxAwsActuator

/-- Mandatory `ixde:*` tags attached to every compute resource at creation time. -/
def mandatoryTags (spec : InfraFleetSpec) (intentHash : Address)
    (maxCostCents nowEpochSec : UInt64) : List (String × String) :=
  let expiresAt := (UtcTimestamp.fromUnixSecs (satAddUInt64 nowEpochSec spec.leaseTtlSeconds)).rfc3339
  let dpStr := match spec.deletionPolicy with | .delete => "delete" | .orphan => "orphan"
  [ ("Name", spec.name),
    ("ixde:ManagedBy", "ixde"),
    ("ixde:LeaseId", spec.leaseId),
    ("ixde:IntentHash", bytesToHexLower intentHash.hash),
    ("ixde:ExpiresAt", expiresAt),
    ("ixde:MaxCostCents", toString maxCostCents.toNat),
    ("ixde:DeletionPolicy", dpStr) ]

private def ec2Endpoint (act : IxAwsActuator) (region : String) :
    HttpScheme × String × Option UInt16 :=
  match act.endpointOverride? with
  | some ov => (ov.scheme, ov.host, ov.port?)
  | none => (.https, s!"ec2.{region}.amazonaws.com", none)

private def s3Endpoint (act : IxAwsActuator) (bucket region : String) :
    HttpScheme × String × Option UInt16 × Bool :=
  match act.endpointOverride? with
  | some ov => (ov.scheme, ov.host, ov.port?, true)
  | none => (.https, s!"{bucket}.s3.{region}.amazonaws.com", none, false)

private def ceEndpoint (act : IxAwsActuator) : HttpScheme × String × Option UInt16 :=
  match act.endpointOverride? with
  | some ov => (ov.scheme, ov.host, ov.port?)
  | none => (.https, "ce.us-east-1.amazonaws.com", none)

private def sendEc2Query (act : IxAwsActuator) (region action : String)
    (params : List (String × String)) : IO (Except AwsActuatorError HttpResponse) := do
  match validateAwsRegion region with
  | .error e => return .error (.invalidInput e)
  | .ok () => pure ()
  let allPairs := [("Action", action), ("Version", EC2_API_VERSION)] ++ params
  let formBody := String.intercalate "&" <| allPairs.map fun (k, v) =>
    s!"{awsUriEncode k true}={awsUriEncode v true}"
  let (scheme, host, port?) := act.ec2Endpoint region
  let baseReq : HttpRequest := {
    method := .post, scheme, host, port?, path := "/",
    headers := [("content-type", "application/x-www-form-urlencoded; charset=utf-8")],
    body := formBody.toUTF8
  }
  let ts := UtcTimestamp.fromUnixSecs (← act.clock)
  let (signedReq, _) := signRequest baseReq act.creds region "ec2" ts
  match ← act.transport.execute signedReq with
  | .error e => return .error (.transport e)
  | .ok resp => return .ok resp

private def expectEc2Ok (resp : HttpResponse) : Except AwsActuatorError Unit :=
  if resp.status >= 200 && resp.status < 300 then .ok ()
  else match parseAwsErrorXml resp.body with
    | some (code, msg) => .error (.awsApi resp.status code msg)
    | none => .error (.awsApi resp.status "UnknownError" ((String.fromUTF8? resp.body).getD "<binary>"))

-- ---------------------------------------------------------------------------
-- 1. EC2 Discovery (`DescribeSubnets` & `DescribeInstanceTypeOfferings`)
-- ---------------------------------------------------------------------------

def ec2DescribeSubnets (act : IxAwsActuator) (region : String) :
    IO (Except AwsActuatorError (List SubnetInfo)) := do
  let params := [("Filter.1.Name", "default-for-az"), ("Filter.1.Value.1", "true")]
  match ← act.sendEc2Query region "DescribeSubnets" params with
  | .error e => return .error e
  | .ok resp =>
      match expectEc2Ok resp with
      | .error e => return .error e
      | .ok () =>
          match bodyAsXmlStr resp.body with
          | .error e => return .error (.xmlDecode e)
          | .ok xml =>
              let set := (firstTagBody xml "subnetSet").getD xml
              let out := (allTagBodies set "item").filterMap fun item => do
                let sid ← firstTagText item "subnetId"
                let az ← firstTagText item "availabilityZone"
                return { subnetId := sid, availabilityZone := az }
              return .ok out

def ec2DescribeInstanceTypeOfferings (act : IxAwsActuator) (region : String)
    (instanceTypes : List String) : IO (Except AwsActuatorError (List InstanceOffering)) := do
  let mut params : List (String × String) := [
    ("LocationType", "availability-zone"),
    ("Filter.1.Name", "instance-type")
  ]
  let mut idx : Nat := 1
  for itype in instanceTypes do
    params := params ++ [(s!"Filter.1.Value.{idx}", itype)]
    idx := idx + 1
  match ← act.sendEc2Query region "DescribeInstanceTypeOfferings" params with
  | .error e => return .error e
  | .ok resp =>
      match expectEc2Ok resp with
      | .error e => return .error e
      | .ok () =>
          match bodyAsXmlStr resp.body with
          | .error e => return .error (.xmlDecode e)
          | .ok xml =>
              let set := (firstTagBody xml "instanceTypeOfferingSet").getD xml
              let out := (allTagBodies set "item").filterMap fun item => do
                let itype ← firstTagText item "instanceType"
                let az ← firstTagText item "location"
                return { instanceType := itype, availabilityZone := az }
              return .ok out

-- ---------------------------------------------------------------------------
-- 2. EC2 `DescribeInstances`
-- ---------------------------------------------------------------------------

def ec2DescribeInstances (act : IxAwsActuator) (region : String) (query : InstanceQuery) :
    IO (Except AwsActuatorError (List Ec2InstanceInfo)) := do
  let params : List (String × String) := match query with
    | .byLeaseId lid => [("Filter.1.Name", "tag:ixde:LeaseId"), ("Filter.1.Value.1", lid)]
    | .byClientToken tok => [("Filter.1.Name", "client-token"), ("Filter.1.Value.1", tok)]
    | .byInstanceIds ids => Id.run do
        let mut ps : List (String × String) := []
        let mut idx : Nat := 1
        for id in ids do
          ps := ps ++ [(s!"InstanceId.{idx}", id)]
          idx := idx + 1
        return ps
  match ← act.sendEc2Query region "DescribeInstances" params with
  | .error e => return .error e
  | .ok resp =>
      match expectEc2Ok resp with
      | .error e => return .error e
      | .ok () =>
          match bodyAsXmlStr resp.body with
          | .error e => return .error (.xmlDecode e)
          | .ok xml =>
              let mut out : Array Ec2InstanceInfo := #[]
              for instSet in allTagBodies xml "instancesSet" do
                for item in allTagBodies instSet "item" do
                  let some iid := firstTagText item "instanceId" | continue
                  let state :=
                    (firstTagBody item "instanceState" |>.bind fun s => firstTagText s "name").getD "unknown"
                  let itype := (firstTagText item "instanceType").getD ""
                  let az :=
                    (firstTagBody item "placement" |>.bind fun p => firstTagText p "availabilityZone").getD ""
                  let ctok := (firstTagText item "clientToken").filter fun s => !s.isEmpty
                  let crId := (firstTagText item "capacityReservationId").filter fun s => !s.isEmpty
                  let tags := match firstTagBody item "tagSet" with
                    | none => []
                    | some ts => (allTagBodies ts "item").filterMap fun ti => do
                        let k ← firstTagText ti "key"
                        let v ← firstTagText ti "value"
                        return (k, v)
                  out := out.push {
                    instanceId := iid, state, instanceType := itype, availabilityZone := az,
                    clientToken? := ctok, capacityReservationId? := crId, tags
                  }
              return .ok out.toList

-- ---------------------------------------------------------------------------
-- 3. EC2 `DryRun=true` IAM Preflight + Multi-Region `CreateFleet` Sweep
-- ---------------------------------------------------------------------------

private def buildCreateFleetParams (launchTemplateName : String) (spec : InfraFleetSpec)
    (overrides : List FleetOverride) (clientToken : String) (tags : List (String × String))
    (dryRun : Bool) : List (String × String) := Id.run do
  let mut params : List (String × String) := [
    ("Type", "instant"),
    ("ClientToken", clientToken),
    ("LaunchTemplateConfigs.1.LaunchTemplateSpecification.LaunchTemplateName", launchTemplateName),
    ("LaunchTemplateConfigs.1.LaunchTemplateSpecification.Version", "$Default"),
    ("TargetCapacitySpecification.TotalTargetCapacity", toString spec.instanceCount.toNat),
    ("TargetCapacitySpecification.DefaultTargetCapacityType", if spec.isSpot then "spot" else "on-demand"),
    ("OnDemandOptions.AllocationStrategy", "prioritized"),
    ("OnDemandOptions.CapacityReservationOptions.UsageStrategy", "use-capacity-reservations-first"),
    ("IxdeSpecAddress", bytesToHexLower spec.address.hash)
  ]
  if dryRun then
    params := params ++ [("DryRun", "true")]
  let mut idx : Nat := 1
  for ov in overrides do
    params := params ++ [
      (s!"LaunchTemplateConfigs.1.Overrides.{idx}.InstanceType", ov.instanceType),
      (s!"LaunchTemplateConfigs.1.Overrides.{idx}.SubnetId", ov.subnetId),
      (s!"LaunchTemplateConfigs.1.Overrides.{idx}.Priority", s!"{ov.priority}.0")
    ]
    idx := idx + 1
  let mut rIdx : Nat := 1
  for resType in ["instance", "volume"] do
    params := params ++ [(s!"TagSpecification.{rIdx}.ResourceType", resType)]
    let mut tIdx : Nat := 1
    for (k, v) in tags do
      params := params ++ [
        (s!"TagSpecification.{rIdx}.Tag.{tIdx}.Key", k),
        (s!"TagSpecification.{rIdx}.Tag.{tIdx}.Value", v)
      ]
      tIdx := tIdx + 1
    rIdx := rIdx + 1
  return params

/-- Run `CreateFleet` with `DryRun=true` to verify IAM authorization (`412 DryRunOperation`). -/
def ec2DryRunCreateFleet (act : IxAwsActuator) (region launchTemplateName : String)
    (spec : InfraFleetSpec) (overrides : List FleetOverride) (clientToken : String)
    (tags : List (String × String)) : IO (Except AwsActuatorError Unit) := do
  let params := buildCreateFleetParams launchTemplateName spec overrides clientToken tags true
  match ← act.sendEc2Query region "CreateFleet" params with
  | .error e => return .error e
  | .ok resp =>
      match parseAwsErrorXml resp.body with
      | some (code, msg) =>
          if code == "DryRunOperation" then return .ok ()
          else return .error (.dryRunPreflightFailed code msg)
      | none =>
          if resp.status >= 200 && resp.status < 300 then return .ok ()
          else return .error (.dryRunPreflightFailed s!"HTTP_{resp.status}" ((String.fromUTF8? resp.body).getD ""))

private def findLiveByLeaseAcrossRegions (act : IxAwsActuator) (regions : List String)
    (leaseId : String) : IO (Except AwsActuatorError (Option (String × Ec2InstanceInfo))) := do
  for region in regions do
    match ← act.ec2DescribeInstances region (.byLeaseId leaseId) with
    | .error e => return .error e
    | .ok found =>
        if let some live := found.find? Ec2InstanceInfo.isLive then
          return .ok (some (region, live))
  return .ok none

/-- Crash-safe multi-region prioritized `CreateFleet` sweep:
    - Enforces Layer 1 `costBoundFleet` (`PolicyLattice` meet + Cedar + `SkuSnapshot` +
      `BudgetAccount` + REAL cryptographically verified `GuardrailReceiptV2`!).
    - Derives a distinct **per-region `ClientToken`** via `deriveRegionClientToken` (P1-11).
    - Persists `E9 23` `DiskWal` (`prepared` -> `dispatched` -> `adopted`) BEFORE each launch.
    - Recovers `< 8 h` (idempotent `ClientToken` cache hit) AND `>= 8 h` (`tag:ixde:LeaseId`
      sweep across all candidate regions) + reconciles throttled regions before moving on,
      guaranteeing **ZERO duplicate launches**! -/
def ec2CreateFleetSweep (act : IxAwsActuator)
    (orgPol projPol agentPol : PolicyLattice)
    (costPol : InfraCostPolicy)
    (sessionAddr planAddr intentHash weightBlobRoot : Address)
    (seq stepIdx : UInt64)
    (acct : BudgetAccount) (inboxDepth : Nat)
    (spec : InfraFleetSpec)
    (guardrail? : Option GuardrailReceiptV2)
    (verifyGuardrail : GuardrailVerifier)
    (launchTemplateName : String)
    (sweepRegions candidateTypes : List String) :
    IO (Except AwsActuatorError CreateFleetOutcome) := do
  let regionsToTry := if sweepRegions.isEmpty then [spec.region] else sweepRegions
  let typesToTry := if candidateTypes.isEmpty then [spec.instanceFamily] else candidateTypes

  for r in regionsToTry do
    if !costPol.allowedRegions.contains r then
      return .error (.cedarDenied [s!"forbid-unapproved-sweep-region:{r}"])
  for t in typesToTry do
    if !costPol.allowedFamilies.contains t then
      return .error (.cedarDenied [s!"forbid-unapproved-sweep-family:{t}"])

  -- P1-9: Compute worst-case ceiling price across ALL `sweepRegions × candidateTypes`
  -- BEFORE guardrail check (fails closed if any pair lacks SKU pricing or exceeds guardrail!).
  let sweepCeilingCents ← match worstCaseSweepCeilingCents costPol.skuSnapshot spec regionsToTry typesToTry with
    | .error e => return .error (ofCostBoundError e)
    | .ok c => pure c

  -- Layer 1 hard gate via `IxDE.Infra.Machine.costBoundFleet` against `sweepCeilingCents`
  -- (requires REAL verified GuardrailReceiptV2 covering the sweep ceiling & toolId!).
  let bound ← match costBoundFleet orgPol projPol agentPol costPol intentHash weightBlobRoot
      acct inboxDepth spec guardrail? verifyGuardrail TOOL_ID_EC2_CREATE_FLEET (some sweepCeilingCents) with
    | .error e => return .error (ofCostBoundError e)
    | .ok b => pure b

  let now ← act.clock
  let priorWal? ← match ← act.wal.readEntry spec.leaseId stepIdx with
    | .error e => return .error (.walIo e)
    | .ok w? => pure w?

  -- Crash recovery path if an E9 23 WAL entry already exists for (leaseId, stepIdx).
  if let some w := priorWal? then
    if let some iid := w.instanceId? then
      let adoptedWal := { w with phase := .adopted iid }
      match ← act.wal.writeEntry adoptedWal with
      | .error e => return .error (.walIo e)
      | .ok _ => pure ()
      return .ok {
        region := spec.region, instanceId := iid, wasIdempotentReplay := true,
        clientToken := adoptedWal.clientToken, walEntry := adoptedWal,
        guardrail := bound.guardrail, updatedAccount := bound.updatedAccount,
        worstCaseCents := bound.worstCaseCents
      }
    let expired := now.toNat >= w.createdEpochSec.toNat + AWS_CLIENT_TOKEN_TTL_SEC.toNat
    -- Reconcile all candidate regions whenever ClientToken expired (>= 8 h) OR in multi-region recovery!
    if expired || regionsToTry.length > 1 then
      match ← act.findLiveByLeaseAcrossRegions regionsToTry w.leaseId with
      | .error e => return .error e
      | .ok (some (foundRegion, live)) =>
          let adoptedWal := { w with instanceId? := some live.instanceId, phase := .adopted live.instanceId }
          match ← act.wal.writeEntry adoptedWal with
          | .error e => return .error (.walIo e)
          | .ok _ => pure ()
          return .ok {
            region := foundRegion, instanceId := live.instanceId, wasIdempotentReplay := true,
            clientToken := adoptedWal.clientToken, walEntry := adoptedWal,
            guardrail := bound.guardrail, updatedAccount := bound.updatedAccount,
            worstCaseCents := bound.worstCaseCents
          }
      | .ok none => pure ()

  -- Plan prioritized overrides per region.
  let mut planned : List (String × List FleetOverride) := []
  for region in regionsToTry do
    let subs ← match ← act.ec2DescribeSubnets region with
      | .error e => return .error e
      | .ok s => pure s
    let offs ← match ← act.ec2DescribeInstanceTypeOfferings region typesToTry with
      | .error e => return .error e
      | .ok o => pure o
    let ovs := buildFleetOverrides typesToTry subs offs
    if !ovs.isEmpty then
      planned := planned ++ [(region, ovs)]

  if planned.isEmpty then
    return .error (.noCapacity s!"none of {repr typesToTry} offered across {repr regionsToTry}")

  let tags := mandatoryTags spec intentHash bound.worstCaseCents now
  let mut summaries : List String := []
  let mut quotaExhaustedRegions : Nat := 0
  let totalPlanned := planned.length
  let mut lastWal? : Option InfraWalEntry := priorWal?

  for (region, overrides) in planned do
    -- Per-region deterministic ClientToken (P1-11: distinct per region; never reused cross-region!).
    let defaultRegionTok := deriveRegionClientToken sessionAddr seq stepIdx spec.address region
    let regionTok := match priorWal? with
      | some w =>
          if totalPlanned == 1 || w.clientToken == defaultRegionTok then w.clientToken
          else defaultRegionTok
      | none => defaultRegionTok

    -- Persist atomic E9 23 WAL `.prepared` BEFORE DryRun, then run `DryRun=true` preflight,
    -- and ONLY transition WAL to `.dispatched` AFTER `DryRun=true` succeeds (P1-9!).
    let baseWal : InfraWalEntry := match priorWal? with
      | some w =>
          if w.clientToken == regionTok then w
          else { w with clientToken := regionTok, phase := .prepared }
      | none =>
          { planAddr, stepIdx, clientToken := regionTok, leaseId := spec.leaseId,
            specAddr := spec.address, instanceId? := none,
            createdEpochSec := now, phase := .prepared }
    if priorWal?.isNone then
      match ← act.wal.writeEntry baseWal with
      | .error e => return .error (.walIo e)
      | .ok _ => pure ()

    -- Mandatory DryRun=true IAM preflight BEFORE marking WAL `.dispatched` or mutating AWS!
    match ← act.ec2DryRunCreateFleet region launchTemplateName spec overrides regionTok tags with
    | .error e => return .error e
    | .ok () => pure ()

    let dispWal := { baseWal with phase := .dispatched }
    match ← act.wal.writeEntry dispWal with
    | .error e => return .error (.walIo e)
    | .ok _ => pure ()
    lastWal? := some dispWal

    let params := buildCreateFleetParams launchTemplateName spec overrides regionTok tags false
    let resp ← match ← act.sendEc2Query region "CreateFleet" params with
      | .error e =>
          -- Leave WAL in Dispatched (instanceId? = none) so crash recovery adopts any box!
          return .error e
      | .ok r => pure r

    if !(resp.status >= 200 && resp.status < 300) then
      match parseAwsErrorXml resp.body with
      | some (code, msg) =>
          if code == "IdempotentParameterMismatch" then
            let _ ← act.wal.writeEntry { dispWal with phase := .outcomeUnknown }
            return .error (.idempotentParameterMismatch regionTok)
          if THROTTLE_CODES.contains code then
            -- Reconcile throttled region via tag:ixde:LeaseId BEFORE trying next region (P1-11)!
            match ← act.ec2DescribeInstances region (.byLeaseId spec.leaseId) with
            | .error e => return .error e
            | .ok found =>
                if let some live := found.find? Ec2InstanceInfo.isLive then
                  let adoptedWal := { dispWal with instanceId? := some live.instanceId, phase := .adopted live.instanceId }
                  match ← act.wal.writeEntry adoptedWal with
                  | .error e => return .error (.walIo e)
                  | .ok _ => pure ()
                  return .ok {
                    region, instanceId := live.instanceId, wasIdempotentReplay := true,
                    clientToken := regionTok, walEntry := adoptedWal,
                    guardrail := bound.guardrail, updatedAccount := bound.updatedAccount,
                    worstCaseCents := bound.worstCaseCents
                  }
            summaries := summaries ++ [s!"aws {region}: throttled ({code}): {msg}"]
            continue
          if QUOTA_CODES.contains code then
            quotaExhaustedRegions := quotaExhaustedRegions + 1
            summaries := summaries ++ [s!"aws {region}: quota exhausted ({code}): {msg}"]
            continue
          let _ ← act.wal.writeEntry { dispWal with phase := .outcomeUnknown }
          return .error (.awsApi resp.status code msg)
      | none =>
          return .error (.awsApi resp.status "CreateFleetHttpError" ((String.fromUTF8? resp.body).getD ""))

    let xml ← match bodyAsXmlStr resp.body with
      | .error e => return .error (.xmlDecode e)
      | .ok x => pure x
    let replayFlag :=
      resp.header? "x-ixde-idempotent-replay" == some "true" ||
      firstTagText xml "ixdeIdempotentReplay" == some "true"

    let mut launchedId? : Option String := none
    if let some instSet := firstTagBody xml "fleetInstanceSet" then
      for item in allTagBodies instSet "item" do
        if let some ids := firstTagBody item "instanceIds" then
          if let some idItem := firstTagText ids "item" then
            if !idItem.isEmpty then
              launchedId? := some idItem
              break

    if let some iid := launchedId? then
      let adoptedWal := { dispWal with instanceId? := some iid, phase := .adopted iid }
      match ← act.wal.writeEntry adoptedWal with
      | .error e => return .error (.walIo e)
      | .ok _ => pure ()
      return .ok {
        region, instanceId := iid, wasIdempotentReplay := replayFlag,
        clientToken := regionTok, walEntry := adoptedWal,
        guardrail := bound.guardrail, updatedAccount := bound.updatedAccount,
        worstCaseCents := bound.worstCaseCents
      }

    -- Launch-less 200 response with per-AZ `<errorSet>`.
    let mut fleetErrors : List FleetItemError := []
    if let some errSet := firstTagBody xml "errorSet" then
      for item in allTagBodies errSet "item" do
        fleetErrors := fleetErrors ++ [{
          errorCode := (firstTagText item "errorCode").getD "unknown"
          errorMessage := (firstTagText item "errorMessage").getD ""
          instanceType? := firstTagText item "instanceType"
          subnetId? := firstTagText item "subnetId"
        }]
    summaries := summaries ++ [s!"aws {region}: no capacity ({fleetErrors.length} errors)"]
    if classifyFleetErrors fleetErrors == .exhausted then
      quotaExhaustedRegions := quotaExhaustedRegions + 1

  if let some w := lastWal? then
    let _ ← act.wal.writeEntry { w with phase := .outcomeUnknown }
  let summary := String.intercalate "; " summaries
  if quotaExhaustedRegions == totalPlanned then
    return .error (.quotaExhausted summary)
  else
    return .error (.noCapacity summary)

-- ---------------------------------------------------------------------------
-- 4. EC2 Start / Stop / Terminate / Resize & Reverse Undo Saga (`Stop`-lane!)
-- ---------------------------------------------------------------------------

def ec2StartInstance (act : IxAwsActuator) (region instanceId : String)
    (acct : BudgetAccount) (inboxDepth : Nat) (estimatedCents : UInt64) :
    IO (Except AwsActuatorError (BudgetAccount × String)) := do
  let meter : Meter := { cloudCents := estimatedCents, externalReserved := 1 }
  if !acct.admitControlOp inboxDepth (.ordinaryWork meter) then
    return .error (.budgetExhausted estimatedCents.toNat acct.remainingCloudCents)
  let some nextAcct := acct.reserve meter
    | return .error (.budgetExhausted estimatedCents.toNat acct.remainingCloudCents)
  match ← act.sendEc2Query region "StartInstances" [("InstanceId.1", instanceId)] with
  | .error e => return .error e
  | .ok resp =>
      match expectEc2Ok resp with
      | .error e => return .error e
      | .ok () =>
          match bodyAsXmlStr resp.body with
          | .error e => return .error (.xmlDecode e)
          | .ok xml =>
              let state := (firstTagBody xml "currentState" |>.bind fun s => firstTagText s "name").getD "pending"
              return .ok (nextAcct, state)

/-- Stop a running EC2 instance via the **reserved `Stop` lane** — succeeds even at `0`
    remaining `cloudCents` budget and arbitrary inbox flood! -/
def ec2StopInstance (act : IxAwsActuator) (region instanceId : String)
    (acct : BudgetAccount) (_inboxDepth : Nat) :
    IO (Except AwsActuatorError (BudgetAccount × String)) := do
  match ← act.sendEc2Query region "StopInstances" [("InstanceId.1", instanceId)] with
  | .error e => return .error e
  | .ok resp =>
      match expectEc2Ok resp with
      | .error e => return .error e
      | .ok () =>
          match bodyAsXmlStr resp.body with
          | .error e => return .error (.xmlDecode e)
          | .ok xml =>
              let state := (firstTagBody xml "currentState" |>.bind fun s => firstTagText s "name").getD "stopping"
              return .ok (acct.applyStop, state)

/-- Terminate an EC2 instance via the **reserved `Stop` lane** — NEVER blocked by exhausted
    cloud budget or inbox flood! -/
def ec2TerminateInstance (act : IxAwsActuator) (region instanceId : String)
    (acct : BudgetAccount) (_inboxDepth : Nat) :
    IO (Except AwsActuatorError (BudgetAccount × String)) := do
  match ← act.sendEc2Query region "TerminateInstances" [("InstanceId.1", instanceId)] with
  | .error e => return .error e
  | .ok resp =>
      match expectEc2Ok resp with
      | .error e => return .error e
      | .ok () =>
          match bodyAsXmlStr resp.body with
          | .error e => return .error (.xmlDecode e)
          | .ok xml =>
              let state := (firstTagBody xml "currentState" |>.bind fun s => firstTagText s "name").getD "terminated"
              return .ok (acct.applyStop, state)

def ec2ResizeInstance (act : IxAwsActuator) (region instanceId newInstanceType : String)
    (costPol : InfraCostPolicy) (acct : BudgetAccount) (inboxDepth : Nat)
    (estimatedCents : UInt64) : IO (Except AwsActuatorError BudgetAccount) := do
  if !costPol.allowedRegions.contains region then
    return .error (.cedarDenied [s!"forbid-unapproved-region:{region}"])
  if !costPol.allowedFamilies.contains newInstanceType then
    return .error (.cedarDenied [s!"forbid-unapproved-family:{newInstanceType}"])
  -- P2-9: Re-price `newInstanceType` against pinned `SkuSnapshot` (fail closed if unpriced!).
  let some skuEntry := costPol.skuSnapshot.lookup region newInstanceType
    | return .error (.missingSkuPricing region newInstanceType)
  let minScaledNat : Nat :=
    (skuEntry.onDemandCentsHour.toNat * costPol.skuSnapshot.safetyMultiplierBps.toNat + 9999) / 10000
  let effectiveCents : UInt64 := max estimatedCents (satUInt64 minScaledNat)
  if effectiveCents > costPol.maxSpendCents then
    return .error (.cedarDenied ["forbid-resize-over-spend-cap"])
  let meter : Meter := { cloudCents := effectiveCents, externalReserved := 1 }
  if !acct.admitControlOp inboxDepth (.ordinaryWork meter) then
    return .error (.budgetExhausted effectiveCents.toNat acct.remainingCloudCents)
  let some nextAcct := acct.reserve meter
    | return .error (.budgetExhausted effectiveCents.toNat acct.remainingCloudCents)
  match ← act.sendEc2Query region "StopInstances" [("InstanceId.1", instanceId)] with
  | .error e => return .error e
  | .ok r1 =>
      match expectEc2Ok r1 with
      | .error e => return .error e
      | .ok () => pure ()
  match ← act.sendEc2Query region "ModifyInstanceAttribute"
      [("InstanceId", instanceId), ("InstanceType.Value", newInstanceType)] with
  | .error e =>
      -- P2-9: Best-effort rollback `StartInstances` so instance is not left unexpectedly stopped!
      let _ ← act.sendEc2Query region "StartInstances" [("InstanceId.1", instanceId)]
      return .error e
  | .ok r2 =>
      match expectEc2Ok r2 with
      | .error e =>
          let _ ← act.sendEc2Query region "StartInstances" [("InstanceId.1", instanceId)]
          return .error e
      | .ok () => pure ()
  match ← act.sendEc2Query region "StartInstances" [("InstanceId.1", instanceId)] with
  | .error e => return .error e
  | .ok r3 =>
      match expectEc2Ok r3 with
      | .error e => return .error e
      | .ok () => return .ok nextAcct

-- ---------------------------------------------------------------------------
-- 5. EC2 Capacity Reservations (`Create` / `Cancel`) & Reverse Undo Saga
-- ---------------------------------------------------------------------------

def ec2CreateCapacityReservation (act : IxAwsActuator)
    (costPol : InfraCostPolicy) (sessionAddr : Address) (seq opIdx : UInt64)
    (acct : BudgetAccount) (inboxDepth : Nat) (req : CapacityReservationRequest) :
    IO (Except AwsActuatorError (BudgetAccount × CapacityReservationOutcome)) := do
  if req.durationSeconds == 0 || req.durationSeconds > costPol.maxLeaseSeconds then
    return .error (.cedarDenied ["forbid-infinite-or-excess-lease"])
  if !costPol.allowedRegions.contains req.region then
    return .error (.cedarDenied ["forbid-unapproved-region"])
  if !costPol.allowedFamilies.contains req.instanceType then
    return .error (.cedarDenied ["forbid-unapproved-family"])
  if req.maxCostCents > costPol.maxSpendCents then
    return .error (.cedarDenied ["forbid-over-spend-cap"])
  let meter : Meter := { cloudCents := req.maxCostCents, externalReserved := 1 }
  if !acct.admitControlOp inboxDepth (.ordinaryWork meter) then
    return .error (.budgetExhausted req.maxCostCents.toNat acct.remainingCloudCents)
  let some nextAcct := acct.reserve meter
    | return .error (.budgetExhausted req.maxCostCents.toNat acct.remainingCloudCents)
  let specDigest := Address.b2m16Pure
    s!"cr:{req.region}:{req.availabilityZone}:{req.instanceType}:{req.instanceCount}:{req.leaseId}".toUTF8
  let clientToken := deriveRegionClientToken sessionAddr seq opIdx specDigest req.region
  let endDate := (UtcTimestamp.fromUnixSecs (satAddUInt64 (← act.clock) req.durationSeconds)).rfc3339
  let params : List (String × String) := [
    ("ClientToken", clientToken),
    ("InstanceType", req.instanceType),
    ("InstancePlatform", "Linux/UNIX"),
    ("AvailabilityZone", req.availabilityZone),
    ("InstanceCount", toString req.instanceCount.toNat),
    ("InstanceMatchCriteria", "open"),
    ("EndDateType", "limited"),
    ("EndDate", endDate),
    ("TagSpecification.1.ResourceType", "capacity-reservation"),
    ("TagSpecification.1.Tag.1.Key", "ixde:ManagedBy"),
    ("TagSpecification.1.Tag.1.Value", "ixde"),
    ("TagSpecification.1.Tag.2.Key", "ixde:LeaseId"),
    ("TagSpecification.1.Tag.2.Value", req.leaseId),
    ("TagSpecification.1.Tag.3.Key", "ixde:IntentHash"),
    ("TagSpecification.1.Tag.3.Value", bytesToHexLower req.intentHash.hash),
    ("TagSpecification.1.Tag.4.Key", "ixde:ExpiresAt"),
    ("TagSpecification.1.Tag.4.Value", endDate),
    ("TagSpecification.1.Tag.5.Key", "ixde:MaxCostCents"),
    ("TagSpecification.1.Tag.5.Value", toString req.maxCostCents.toNat)
  ]
  match ← act.sendEc2Query req.region "CreateCapacityReservation" params with
  | .error e => return .error e
  | .ok resp =>
      if !(resp.status >= 200 && resp.status < 300) then
        if let some (code, _) := parseAwsErrorXml resp.body then
          if code == "IdempotentParameterMismatch" then
            return .error (.idempotentParameterMismatch clientToken)
        match expectEc2Ok resp with
        | .error e => return .error e
        | .ok () => pure ()
      match bodyAsXmlStr resp.body with
      | .error e => return .error (.xmlDecode e)
      | .ok xml =>
          let some crId := firstTagText xml "capacityReservationId"
            | return .error (.xmlDecode "missing capacityReservationId in response")
          return .ok (nextAcct, { reservationId := crId, clientToken, endDateRfc3339 := endDate })

def ec2CancelCapacityReservation (act : IxAwsActuator) (region reservationId : String) :
    IO (Except AwsActuatorError Bool) := do
  match ← act.sendEc2Query region "CancelCapacityReservation" [("CapacityReservationId", reservationId)] with
  | .error e => return .error e
  | .ok resp =>
      match expectEc2Ok resp with
      | .error e => return .error e
      | .ok () =>
          match bodyAsXmlStr resp.body with
          | .error e => return .error (.xmlDecode e)
          | .ok xml => return .ok (firstTagText xml "return" == some "true")

/-- Execute a `Propellor`-style reverse compensating `undo` saga respecting `DeletionPolicy`
    (`.delete` runs undo via `Stop` lane; `.orphan` preserves!). -/
def executeRollbackSaga {SetupOp : Type} (act : IxAwsActuator)
    (completed : List (RevertableSpec SetupOp UndoAction))
    (acct : BudgetAccount) (inboxDepth : Nat) : IO (Except AwsActuatorError BudgetAccount) := do
  let mut cur := acct
  for undo in rollbackSaga completed do
    match undo with
    | .terminateInstance region iid =>
        match ← act.ec2TerminateInstance region iid cur inboxDepth with
        | .error e => return .error e
        | .ok (a', _) => cur := a'
    | .stopInstance region iid =>
        match ← act.ec2StopInstance region iid cur inboxDepth with
        | .error e => return .error e
        | .ok (a', _) => cur := a'
    | .cancelCapacityReservation region crId =>
        match ← act.ec2CancelCapacityReservation region crId with
        | .error e => return .error e
        | .ok _ => cur := cur.applyStop
  return .ok cur

-- ---------------------------------------------------------------------------
-- 6. S3 `IxStore v10` `64 B` `B2M16` CAS (`Put` / `Get`, zero DynamoDB!)
-- ---------------------------------------------------------------------------

/-- Canonical `IxStore v10` S3 object key `<prefix><hex[0..2]>/<hex128>`. -/
def casObjectKey (storage : InfraStorageSpec) (addr : Address) : String :=
  let hex := bytesToHexLower addr.hash
  let pfx :=
    if storage.prefixPath.isEmpty || storage.prefixPath.endsWith "/" then storage.prefixPath
    else storage.prefixPath ++ "/"
  s!"{pfx}{(hex.take 2).toString}/{hex}"

/-- Conditional `IxStore v10` S3 CAS write:
    - Strictly validates `bucketName`, `region`, and `key`/`keyOverride` (P1-11!).
    - Enforces `PolicyLattice` meet + Cedar storage policy (`checkStoragePolicy`).
    - Sends `If-None-Match: *` or `If-Match: <etag>`, `x-amz-checksum-sha256`,
      `x-amz-server-side-encryption: aws:kms`, and `x-amz-object-lock-*` when `objectLockEnabled`. -/
def s3CasPut (act : IxAwsActuator)
    (orgPol projPol agentPol : PolicyLattice)
    (costPol : InfraCostPolicy) (storage : InfraStorageSpec)
    (keyOverride? : Option String) (payload : ByteArray)
    (precondition : S3Precondition) : IO (Except AwsActuatorError S3PutOutcome) := do
  match validateS3BucketName storage.bucketName with
  | .error e => return .error (.invalidInput e)
  | .ok () => pure ()
  match validateAwsRegion storage.region with
  | .error e => return .error (.invalidInput e)
  | .ok () => pure ()
  match checkStoragePolicy orgPol projPol agentPol costPol storage with
  | .error e => return .error (ofCostBoundError e)
  | .ok () => pure ()
  let addr := Address.b2m16Pure payload
  let rawKey := match keyOverride? with
    | some k => k
    | none => casObjectKey storage addr
  let key ← match validateS3ObjectKey rawKey with
    | .error e => return .error (.invalidInput e)
    | .ok k => pure k
  let checksumB64 := sha256Base64 payload
  let (scheme, host, port?, pathStyle) := act.s3Endpoint storage.bucketName storage.region
  let path := if pathStyle then s!"/{storage.bucketName}/{key}" else s!"/{key}"
  let now ← act.clock
  let mut req : HttpRequest := {
    method := .put, scheme, host, port?, path,
    headers := [
      ("content-type", "application/octet-stream"),
      ("x-amz-checksum-sha256", checksumB64),
      ("x-amz-server-side-encryption", "aws:kms")
    ],
    body := payload
  }
  req := match precondition with
    | .ifNoneMatchStar => req.setHeader "if-none-match" "*"
    | .ifMatch etag => req.setHeader "if-match" etag
  if storage.objectLockEnabled && !storage.isMutableGitRefPrefix then
    -- P2-9: Client-side enforce `v10/epochs/` prefix before emitting Object-Lock headers!
    if !key.startsWith "v10/epochs/" then
      return .error (.cedarDenied [s!"forbid-object-lock-outside-v10-epochs:{key}"])
    let retentionDays := max 1 storage.cacheTtlDays.toNat
    let retainUntil := (UtcTimestamp.fromUnixSecs (satAddUInt64 now (UInt64.ofNat (retentionDays * 86400)))).rfc3339
    req := req
      |>.setHeader "x-amz-object-lock-mode" "GOVERNANCE"
      |>.setHeader "x-amz-object-lock-retain-until-date" retainUntil
  let (signedReq, _) := signRequest req act.creds storage.region "s3" (UtcTimestamp.fromUnixSecs now)
  match ← act.transport.execute signedReq with
  | .error e => return .error (.transport e)
  | .ok resp =>
      if resp.status == 412 then
        return .ok (.preconditionFailed412 key (resp.header? "etag"))
      if !(resp.status >= 200 && resp.status < 300) then
        let (code, msg) := (parseAwsErrorXml resp.body).getD
          (s!"S3Http{resp.status}", (String.fromUTF8? resp.body).getD "<binary>")
        return .error (.awsApi resp.status code msg)
      let etag := (resp.header? "etag").getD s!"\"{(bytesToHexLower addr.hash).take 32}\""
      return .ok (.stored key addr etag checksumB64)

/-- Fail-closed `IxStore v10` S3 CAS read:
    Validates bucket/region/key and unconditionally recomputes `Address.b2m16Pure body == expectedAddr`,
    rejecting even a **1-bit corruption** in transit or at rest! -/
def s3CasGet (act : IxAwsActuator) (storage : InfraStorageSpec)
    (keyOverride? : Option String) (expectedAddr : Address) :
    IO (Except AwsActuatorError ByteArray) := do
  match validateS3BucketName storage.bucketName with
  | .error e => return .error (.invalidInput e)
  | .ok () => pure ()
  match validateAwsRegion storage.region with
  | .error e => return .error (.invalidInput e)
  | .ok () => pure ()
  let rawKey := match keyOverride? with
    | some k => k
    | none => casObjectKey storage expectedAddr
  let key ← match validateS3ObjectKey rawKey with
    | .error e => return .error (.invalidInput e)
    | .ok k => pure k
  let (scheme, host, port?, pathStyle) := act.s3Endpoint storage.bucketName storage.region
  let path := if pathStyle then s!"/{storage.bucketName}/{key}" else s!"/{key}"
  let req : HttpRequest := {
    method := .get, scheme, host, port?, path,
    headers := [("x-amz-checksum-mode", "ENABLED")]
  }
  let (signedReq, _) := signRequest req act.creds storage.region "s3" (UtcTimestamp.fromUnixSecs (← act.clock))
  match ← act.transport.execute signedReq with
  | .error e => return .error (.transport e)
  | .ok resp =>
      if !(resp.status >= 200 && resp.status < 300) then
        let (code, msg) := (parseAwsErrorXml resp.body).getD
          (s!"S3Http{resp.status}", (String.fromUTF8? resp.body).getD "<binary>")
        return .error (.awsApi resp.status code msg)
      let actual := Address.b2m16Pure resp.body
      if actual != expectedAddr then
        return .error (.s3IntegrityMismatch key
          (bytesToHexLower expectedAddr.hash) (bytesToHexLower actual.hash))
      return .ok resp.body

-- ---------------------------------------------------------------------------
-- 7. Cost Explorer Reconciliation (`ceGetCostAndUsage` → `E9 22` `InfraReceipt`)
-- ---------------------------------------------------------------------------

/-- Query AWS Cost Explorer `GetCostAndUsage`, decode via the zero-dep structural parser
    `CeDecode.decodeCostExplorerTotalCents`, and emit a canonical binary `E9 22` `InfraReceipt`
    flagging `> 5%` (`> 500` bps) drift vs `12-D Meter`! -/
def ceGetCostAndUsage (act : IxAwsActuator) (specAddr : Address)
    (leaseId startDate endDate : String) (estimatedCents : UInt64)
    (activeInstanceIds : List String) : IO (Except AwsActuatorError InfraReceipt) := do
  let reqBody ← match encodeCostExplorerRequestChecked leaseId startDate endDate with
    | .error e => return .error (.invalidInput e)
    | .ok b => pure b
  let (scheme, host, port?) := act.ceEndpoint
  let req : HttpRequest := {
    method := .post, scheme, host, port?, path := "/",
    headers := [
      ("content-type", "application/x-amz-json-1.1"),
      ("x-amz-target", "AWSInsightsIndexService.GetCostAndUsage")
    ],
    body := reqBody
  }
  let (signedReq, _) := signRequest req act.creds "us-east-1" "ce" (UtcTimestamp.fromUnixSecs (← act.clock))
  match ← act.transport.execute signedReq with
  | .error e => return .error (.transport e)
  | .ok resp =>
      if !(resp.status >= 200 && resp.status < 300) then
        return .error (.awsApi resp.status "CostExplorerError" ((String.fromUTF8? resp.body).getD "<binary>"))
      match decodeCostExplorerTotalCents resp.body with
      | .error e => return .error (.costExplorerDecode e)
      | .ok observedCents =>
          return .ok (InfraReceipt.compute specAddr leaseId estimatedCents observedCents activeInstanceIds)

end IxAwsActuator

end IxDE.Infra.Aws
