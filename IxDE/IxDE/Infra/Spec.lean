import Ix.Address
import Ix.Version
import IxDE.AgentM.Wire

/-!
# `IxDE.Infra.Spec` — Functional DevOps Specs (`E9 1F..23`), `RevertableSpec`, & Preflight IAM

Pure-data infrastructure specifications, cost policies, reconciliation receipts, and
write-ahead log entries for IxDE 0.7 §7.3 / Gate G5b (ZERO JSON!):

- **Canonical binary `E9 1F..23` codecs + `64 B` `B2M16` addressing:**
  - `E9 1F` (`infraFleetSpec`): `InfraFleetSpec`
  - `E9 20` (`infraStorageSpec`): `InfraStorageSpec`
  - `E9 21` (`infraCostPolicy`): `InfraCostPolicy` + pinned `SkuSnapshot`
  - `E9 22` (`infraReceipt`): `InfraReceipt` (CostExplorer / CUR 2.0 drift reconciliation)
  - `E9 23` (`infraWalEntry`): `InfraWalEntry` (`E0 PendingBoundary` WAL binding `ClientToken` & `LeaseId`)
- **`Crossplane`-style mandatory `DeletionPolicy` (`.delete | .orphan`).**
- **`Propellor`-style `RevertableSpec` (`setup` / `undo`, `requires` / `before`, reverse saga).**
- **`Winglang`-style `Preflight` / `Inflight` phase typing & least-privilege IAM synthesis
  (proved never to grant wildcard `"*"` admin).**
- **Live billing math:** EC2 60-second minimum billing + continuous EBS billing while stopped.

Zero `sorry`, zero Mathlib, standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

namespace IxDE.Infra

open IxDE.AgentM.Wire

/-! ## 0. Saturating `UInt64` Helpers (Zero Wraparound on Billing & Drift) -/

/-- Maximum representable `UInt64` value (`2^64 - 1`). -/
def UINT64_MAX : UInt64 := UInt64.ofNat (UInt64.size - 1)

/-- Saturating conversion from `Nat` to `UInt64` (NEVER wraps modulo `2^64`). -/
def satUInt64 (n : Nat) : UInt64 :=
  if n < UInt64.size then UInt64.ofNat n else UINT64_MAX

/-- Saturating `UInt64` addition (NEVER wraps modulo `2^64`). -/
def satAddUInt64 (a b : UInt64) : UInt64 :=
  satUInt64 (a.toNat + b.toNat)

theorem satUInt64_toNat (n : Nat) :
    (satUInt64 n).toNat = min n (UInt64.size - 1) := by
  unfold satUInt64 UINT64_MAX
  by_cases h : n < UInt64.size
  · simp only [h, ↓reduceIte]
    have hEq : (UInt64.ofNat n).toNat = n := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
    omega
  · simp only [h, ↓reduceIte]
    have hmax : UInt64.size - 1 < UInt64.size := by decide
    have hEq : (UInt64.ofNat (UInt64.size - 1)).toNat = UInt64.size - 1 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hmax]
    omega

theorem satUInt64_of_ge {n : Nat} (h : UInt64.size ≤ n) :
    satUInt64 n = UINT64_MAX := by
  unfold satUInt64
  have hnot : ¬ (n < UInt64.size) := by omega
  simp [hnot]

/-- Deterministically derive a region-scoped 64-character hex AWS `ClientToken` from
    `("IXIT-REG:" ‖ sessionAddr ‖ seq ‖ opIdx ‖ specAddr ‖ encString region)` via `64 B` `B2M16`,
    preventing cross-region `ClientToken` reuse/collision during multi-region sweeps. -/
def deriveRegionClientToken (sessionAddr : Address) (seq opIdx : UInt64)
    (specAddr : Address) (region : String) : String :=
  let preimage :=
    "IXIT-REG:".toUTF8.data.toList ++
    encAddr64 sessionAddr ++
    encU64LE seq ++
    encU64LE opIdx ++
    encAddr64 specAddr ++
    encString region
  hex64OfAddr (Address.b2m16Pure (ByteArray.mk preimage.toArray))

theorem deriveRegionClientToken_length (sessionAddr : Address) (seq opIdx : UInt64)
    (specAddr : Address) (region : String) :
    (deriveRegionClientToken sessionAddr seq opIdx specAddr region).length = 64 :=
  hex64OfAddr_length _

/-! ## 1. Core Pure-Data Specs (`DeletionPolicy`, `AccessMode`, `E9 1F..23`) -/

/-- `Crossplane`-style mandatory deletion policy. Default is `.delete` for compute/scratch;
    `.orphan` requires explicit approval (`orphanApproved = true`). -/
inductive DeletionPolicy where
  | delete
  | orphan
  deriving BEq, DecidableEq, Repr, Inhabited

def DeletionPolicy.toU8 : DeletionPolicy → UInt8
  | .delete => 0
  | .orphan => 1

def DeletionPolicy.ofU8? : UInt8 → Option DeletionPolicy
  | 0 => some .delete
  | 1 => some .orphan
  | _ => none

/-- Compute host access mode. Public port-22 SSH is explicitly modeled so Cedar policy
    can statically forbid it! -/
inductive AccessMode where
  | ssm
  | tailscale (deviceCertAddr : Address)
  | sshPublicPort22
  deriving BEq, DecidableEq, Repr, Inhabited

def AccessMode.encodeBytes : AccessMode → List UInt8
  | .ssm => [0]
  | .tailscale cert => 1 :: encAddr64 cert
  | .sshPublicPort22 => [2]

def AccessMode.decodeBytes : List UInt8 → Option (AccessMode × List UInt8)
  | 0 :: rest => some (.ssm, rest)
  | 1 :: rest => (decAddr64 rest).map fun (a, r) => (.tailscale a, r)
  | 2 :: rest => some (.sshPublicPort22, rest)
  | _ => none

structure EbsVolumeSpec where
  sizeGiB        : UInt64
  encrypted      : Bool := true
  kmsKeyId       : Option String := none
  hourlyCents    : UInt64 := 1
  deletionPolicy : DeletionPolicy := .delete
  deriving BEq, DecidableEq, Repr, Inhabited

namespace EbsVolumeSpec

def encodeBytes (v : EbsVolumeSpec) : List UInt8 :=
  encU64LE v.sizeGiB ++
  encBool v.encrypted ++
  encOpt encString v.kmsKeyId ++
  encU64LE v.hourlyCents ++
  [v.deletionPolicy.toU8]

def decodeBytes (bs : List UInt8) : Option (EbsVolumeSpec × List UInt8) := do
  let (sizeGiB, r1) ← decU64LE bs
  let (encrypted, r2) ← decBool r1
  let (kmsKeyId, r3) ← decOpt decString r2
  let (hourlyCents, r4) ← decU64LE r3
  let (dpB, r5) ← decU8 r4
  let deletionPolicy ← DeletionPolicy.ofU8? dpB
  return ({ sizeGiB, encrypted, kmsKeyId, hourlyCents, deletionPolicy }, r5)

end EbsVolumeSpec

/-- `E9 1F` (`infraFleetSpec`): canonical compute fleet specification. -/
structure InfraFleetSpec where
  name            : String
  region          : String
  instanceFamily  : String
  instanceCount   : UInt64 := 1
  isSpot          : Bool := false
  /-- Mandatory finite lease TTL in seconds (`0` = infinite, forbidden by Cedar policy!). -/
  leaseTtlSeconds : UInt64
  accessMode      : AccessMode := .ssm
  imdsV2Required  : Bool := true
  ebs             : EbsVolumeSpec
  deletionPolicy  : DeletionPolicy := .delete
  orphanApproved  : Bool := false
  leaseId         : String
  deriving BEq, DecidableEq, Repr, Inhabited

namespace InfraFleetSpec

def encodeBytes (s : InfraFleetSpec) (ver : Ix.IxVersion := Ix.IxVersion.current) : List UInt8 :=
  e9Header TAG_E9_INFRA_FLEET_SPEC ver ++
    encString s.name ++
    encString s.region ++
    encString s.instanceFamily ++
    encU64LE s.instanceCount ++
    encBool s.isSpot ++
    encU64LE s.leaseTtlSeconds ++
    s.accessMode.encodeBytes ++
    encBool s.imdsV2Required ++
    s.ebs.encodeBytes ++
    [s.deletionPolicy.toU8] ++
    encBool s.orphanApproved ++
    encString s.leaseId

def encode (s : InfraFleetSpec) (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  ByteArray.mk (s.encodeBytes ver).toArray

def decode (bytes : ByteArray) : Except String InfraFleetSpec := do
  let body ← stripE9Header TAG_E9_INFRA_FLEET_SPEC bytes
  requireNoTrailing "infraFleetSpec" (do
    let (name, r1) ← decString body
    let (region, r2) ← decString r1
    let (instanceFamily, r3) ← decString r2
    let (instanceCount, r4) ← decU64LE r3
    let (isSpot, r5) ← decBool r4
    let (leaseTtlSeconds, r6) ← decU64LE r5
    let (accessMode, r7) ← AccessMode.decodeBytes r6
    let (imdsV2Required, r8) ← decBool r7
    let (ebs, r9) ← EbsVolumeSpec.decodeBytes r8
    let (dpB, r10) ← decU8 r9
    let deletionPolicy ← DeletionPolicy.ofU8? dpB
    let (orphanApproved, r11) ← decBool r10
    let (leaseId, r12) ← decString r11
    return ({ name, region, instanceFamily, instanceCount, isSpot, leaseTtlSeconds,
              accessMode, imdsV2Required, ebs, deletionPolicy, orphanApproved, leaseId }, r12))

def address (s : InfraFleetSpec) : Address :=
  Address.b2m16Pure s.encode

end InfraFleetSpec

/-- `E9 20` (`infraStorageSpec`): S3 `IxStore v10` CAS & private SHA-256 Git storage spec. -/
structure InfraStorageSpec where
  bucketName               : String
  region                   : String
  prefixPath               : String
  objectLockEnabled        : Bool := false
  /-- True if prefix hosts mutable Git refs (Object Lock is forbidden here!). -/
  isMutableGitRefPrefix    : Bool := false
  cacheTtlDays             : UInt64 := 21
  encrypted                : Bool := true
  requireConditionalWrites : Bool := true
  deletionPolicy           : DeletionPolicy := .orphan
  orphanApproved           : Bool := true
  deriving BEq, DecidableEq, Repr, Inhabited

namespace InfraStorageSpec

def encodeBytes (s : InfraStorageSpec) (ver : Ix.IxVersion := Ix.IxVersion.current) : List UInt8 :=
  e9Header TAG_E9_INFRA_STORAGE_SPEC ver ++
    encString s.bucketName ++
    encString s.region ++
    encString s.prefixPath ++
    encBool s.objectLockEnabled ++
    encBool s.isMutableGitRefPrefix ++
    encU64LE s.cacheTtlDays ++
    encBool s.encrypted ++
    encBool s.requireConditionalWrites ++
    [s.deletionPolicy.toU8] ++
    encBool s.orphanApproved

def encode (s : InfraStorageSpec) (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  ByteArray.mk (s.encodeBytes ver).toArray

def decode (bytes : ByteArray) : Except String InfraStorageSpec := do
  let body ← stripE9Header TAG_E9_INFRA_STORAGE_SPEC bytes
  requireNoTrailing "infraStorageSpec" (do
    let (bucketName, r1) ← decString body
    let (region, r2) ← decString r1
    let (prefixPath, r3) ← decString r2
    let (objectLockEnabled, r4) ← decBool r3
    let (isMutableGitRefPrefix, r5) ← decBool r4
    let (cacheTtlDays, r6) ← decU64LE r5
    let (encrypted, r7) ← decBool r6
    let (requireConditionalWrites, r8) ← decBool r7
    let (dpB, r9) ← decU8 r8
    let deletionPolicy ← DeletionPolicy.ofU8? dpB
    let (orphanApproved, r10) ← decBool r9
    return ({ bucketName, region, prefixPath, objectLockEnabled, isMutableGitRefPrefix,
              cacheTtlDays, encrypted, requireConditionalWrites, deletionPolicy, orphanApproved }, r10))

def address (s : InfraStorageSpec) : Address :=
  Address.b2m16Pure s.encode

end InfraStorageSpec

/-- Pinned per-SKU price entry in integer cents/hour. -/
structure SkuPriceEntry where
  region             : String
  instanceFamily     : String
  onDemandCentsHour  : UInt64
  spotMaxCentsHour   : UInt64
  ebsCentsGiBMonth   : UInt64
  deriving BEq, DecidableEq, Repr, Inhabited

namespace SkuPriceEntry

def encodeBytes (e : SkuPriceEntry) : List UInt8 :=
  encString e.region ++
  encString e.instanceFamily ++
  encU64LE e.onDemandCentsHour ++
  encU64LE e.spotMaxCentsHour ++
  encU64LE e.ebsCentsGiBMonth

def decodeBytes (bs : List UInt8) : Option (SkuPriceEntry × List UInt8) := do
  let (region, r1) ← decString bs
  let (instanceFamily, r2) ← decString r1
  let (onDemandCentsHour, r3) ← decU64LE r2
  let (spotMaxCentsHour, r4) ← decU64LE r3
  let (ebsCentsGiBMonth, r5) ← decU64LE r4
  return ({ region, instanceFamily, onDemandCentsHour, spotMaxCentsHour, ebsCentsGiBMonth }, r5)

end SkuPriceEntry

/-- Signed AWS Price List SKU snapshot pinned into `InfraCostPolicy` (`E9 21`). -/
structure SkuSnapshot where
  snapshotId          : Address
  capturedEpochSec    : UInt64
  entries             : List SkuPriceEntry
  /-- Safety multiplier in basis points (`10000` = 1.00x, `10500` = 1.05x). -/
  safetyMultiplierBps : UInt64 := 10500
  deriving BEq, DecidableEq, Repr, Inhabited

namespace SkuSnapshot

def lookup (snap : SkuSnapshot) (region family : String) : Option SkuPriceEntry :=
  snap.entries.find? fun e => e.region == region && e.instanceFamily == family

def encodeBytes (s : SkuSnapshot) : List UInt8 :=
  encAddr64 s.snapshotId ++
  encU64LE s.capturedEpochSec ++
  encList SkuPriceEntry.encodeBytes s.entries ++
  encU64LE s.safetyMultiplierBps

def decodeBytes (bs : List UInt8) : Option (SkuSnapshot × List UInt8) := do
  let (snapshotId, r1) ← decAddr64 bs
  let (capturedEpochSec, r2) ← decU64LE r1
  let (entries, r3) ← decList SkuPriceEntry.decodeBytes r2
  let (safetyMultiplierBps, r4) ← decU64LE r3
  return ({ snapshotId, capturedEpochSec, entries, safetyMultiplierBps }, r4)

end SkuSnapshot

/-- `E9 21` (`infraCostPolicy`): hard cost cap, pinned SKU pricing, and security invariants. -/
structure InfraCostPolicy where
  skuSnapshot         : SkuSnapshot
  maxSpendCents       : UInt64
  maxLeaseSeconds     : UInt64
  allowedRegions      : List String
  allowedFamilies     : List String
  requireEncryptedEbs : Bool := true
  forbidPublicSsh     : Bool := true
  requireImdsV2       : Bool := true
  requireFiniteLease  : Bool := true
  idleReapMinutes     : UInt64 := 10
  deriving BEq, DecidableEq, Repr, Inhabited

namespace InfraCostPolicy

def encodeBytes (p : InfraCostPolicy) (ver : Ix.IxVersion := Ix.IxVersion.current) : List UInt8 :=
  e9Header TAG_E9_INFRA_COST_POLICY ver ++
    p.skuSnapshot.encodeBytes ++
    encU64LE p.maxSpendCents ++
    encU64LE p.maxLeaseSeconds ++
    encList encString p.allowedRegions ++
    encList encString p.allowedFamilies ++
    encBool p.requireEncryptedEbs ++
    encBool p.forbidPublicSsh ++
    encBool p.requireImdsV2 ++
    encBool p.requireFiniteLease ++
    encU64LE p.idleReapMinutes

def encode (p : InfraCostPolicy) (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  ByteArray.mk (p.encodeBytes ver).toArray

def decode (bytes : ByteArray) : Except String InfraCostPolicy := do
  let body ← stripE9Header TAG_E9_INFRA_COST_POLICY bytes
  requireNoTrailing "infraCostPolicy" (do
    let (skuSnapshot, r1) ← SkuSnapshot.decodeBytes body
    let (maxSpendCents, r2) ← decU64LE r1
    let (maxLeaseSeconds, r3) ← decU64LE r2
    let (allowedRegions, r4) ← decList decString r3
    let (allowedFamilies, r5) ← decList decString r4
    let (requireEncryptedEbs, r6) ← decBool r5
    let (forbidPublicSsh, r7) ← decBool r6
    let (requireImdsV2, r8) ← decBool r7
    let (requireFiniteLease, r9) ← decBool r8
    let (idleReapMinutes, r10) ← decU64LE r9
    return ({ skuSnapshot, maxSpendCents, maxLeaseSeconds, allowedRegions, allowedFamilies,
              requireEncryptedEbs, forbidPublicSsh, requireImdsV2, requireFiniteLease,
              idleReapMinutes }, r10))

def address (p : InfraCostPolicy) : Address :=
  Address.b2m16Pure p.encode

end InfraCostPolicy

/-- `E9 22` (`infraReceipt`): detached live-inventory & CostExplorer/CUR 2.0 drift receipt. -/
structure InfraReceipt where
  receiptId         : Address
  specAddr          : Address
  leaseId           : String
  estimatedCents    : UInt64
  observedCents     : UInt64
  driftBps          : UInt64
  driftFlagged      : Bool
  activeInstanceIds : List String
  deriving BEq, DecidableEq, Repr, Inhabited

namespace InfraReceipt

/-- Compute basis-point drift (`|observed - estimated| * 10000 / max 1 estimated`) and
    flag if drift exceeds 5% (`500` bps) per §7.3 Layer 3. -/
def compute (specAddr : Address) (leaseId : String)
    (estimatedCents observedCents : UInt64) (activeInstanceIds : List String) : InfraReceipt :=
  let diff : Nat :=
    if observedCents.toNat ≥ estimatedCents.toNat then
      observedCents.toNat - estimatedCents.toNat
    else
      estimatedCents.toNat - observedCents.toNat
  let denom : Nat := max 1 estimatedCents.toNat
  let bpsNat : Nat := (diff * 10000) / denom
  let bps : UInt64 := satUInt64 bpsNat
  let flagged : Bool := bps > 500
  let seed :=
    encAddr64 specAddr ++ encString leaseId ++ encU64LE estimatedCents ++
    encU64LE observedCents ++ encList encString activeInstanceIds
  { receiptId := Address.b2m16Pure (ByteArray.mk seed.toArray)
    specAddr, leaseId, estimatedCents, observedCents,
    driftBps := bps, driftFlagged := flagged, activeInstanceIds }

def encodeBytes (r : InfraReceipt) (ver : Ix.IxVersion := Ix.IxVersion.current) : List UInt8 :=
  e9Header TAG_E9_INFRA_RECEIPT ver ++
    encAddr64 r.receiptId ++
    encAddr64 r.specAddr ++
    encString r.leaseId ++
    encU64LE r.estimatedCents ++
    encU64LE r.observedCents ++
    encU64LE r.driftBps ++
    encBool r.driftFlagged ++
    encList encString r.activeInstanceIds

def encode (r : InfraReceipt) (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  ByteArray.mk (r.encodeBytes ver).toArray

def decode (bytes : ByteArray) : Except String InfraReceipt := do
  let body ← stripE9Header TAG_E9_INFRA_RECEIPT bytes
  requireNoTrailing "infraReceipt" (do
    let (receiptId, r1) ← decAddr64 body
    let (specAddr, r2) ← decAddr64 r1
    let (leaseId, r3) ← decString r2
    let (estimatedCents, r4) ← decU64LE r3
    let (observedCents, r5) ← decU64LE r4
    let (driftBps, r6) ← decU64LE r5
    let (driftFlagged, r7) ← decBool r6
    let (activeInstanceIds, r8) ← decList decString r7
    return ({ receiptId, specAddr, leaseId, estimatedCents, observedCents,
              driftBps, driftFlagged, activeInstanceIds }, r8))

def address (r : InfraReceipt) : Address :=
  Address.b2m16Pure r.encode

end InfraReceipt

inductive InfraWalPhase where
  | prepared
  | dispatched
  | adopted (instanceId : String)
  | outcomeUnknown
  | rolledBack
  | terminated
  deriving BEq, DecidableEq, Repr, Inhabited

def InfraWalPhase.encodeBytes : InfraWalPhase → List UInt8
  | .prepared => [0]
  | .dispatched => [1]
  | .adopted iid => 2 :: encString iid
  | .outcomeUnknown => [3]
  | .rolledBack => [4]
  | .terminated => [5]

def InfraWalPhase.decodeBytes : List UInt8 → Option (InfraWalPhase × List UInt8)
  | 0 :: rest => some (.prepared, rest)
  | 1 :: rest => some (.dispatched, rest)
  | 2 :: rest => (decString rest).map fun (iid, r) => (.adopted iid, r)
  | 3 :: rest => some (.outcomeUnknown, rest)
  | 4 :: rest => some (.rolledBack, rest)
  | 5 :: rest => some (.terminated, rest)
  | _ => none

/-- `E9 23` (`infraWalEntry`): crash-safe write-ahead record binding deterministic `ClientToken`,
    `tag:ixde:LeaseId`, creation timestamp (for AWS's 8-hour `ClientToken` expiry), & `InstanceId`. -/
structure InfraWalEntry where
  planAddr        : Address
  stepIdx         : UInt64
  clientToken     : String
  leaseId         : String
  specAddr        : Address
  instanceId?     : Option String := none
  createdEpochSec : UInt64
  phase           : InfraWalPhase := .prepared
  deriving BEq, DecidableEq, Repr, Inhabited

namespace InfraWalEntry

def encodeBytes (w : InfraWalEntry) (ver : Ix.IxVersion := Ix.IxVersion.current) : List UInt8 :=
  e9Header TAG_E9_INFRA_WAL_ENTRY ver ++
    encAddr64 w.planAddr ++
    encU64LE w.stepIdx ++
    encString w.clientToken ++
    encString w.leaseId ++
    encAddr64 w.specAddr ++
    encOpt encString w.instanceId? ++
    encU64LE w.createdEpochSec ++
    w.phase.encodeBytes

def encode (w : InfraWalEntry) (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  ByteArray.mk (w.encodeBytes ver).toArray

def decode (bytes : ByteArray) : Except String InfraWalEntry := do
  let body ← stripE9Header TAG_E9_INFRA_WAL_ENTRY bytes
  requireNoTrailing "infraWalEntry" (do
    let (planAddr, r1) ← decAddr64 body
    let (stepIdx, r2) ← decU64LE r1
    let (clientToken, r3) ← decString r2
    let (leaseId, r4) ← decString r3
    let (specAddr, r5) ← decAddr64 r4
    let (instanceId?, r6) ← decOpt decString r5
    let (createdEpochSec, r7) ← decU64LE r6
    let (phase, r8) ← InfraWalPhase.decodeBytes r7
    return ({ planAddr, stepIdx, clientToken, leaseId, specAddr,
              instanceId?, createdEpochSec, phase }, r8))

def address (w : InfraWalEntry) : Address :=
  Address.b2m16Pure w.encode

end InfraWalEntry

/-! ## 2. `Propellor`-Style `RevertableSpec` & Reverse `undo` Saga -/

/-- `Propellor`-style revertable infrastructure property pairing forward `setup` with its
    exact compensating `undo` action, dependency ordering (`requires`/`before`), and
    `Crossplane`-style `deletionPolicy`. -/
structure RevertableSpec (SetupOp UndoOp : Type) where
  specId         : String
  requires       : List String := []
  before         : List String := []
  deletionPolicy : DeletionPolicy := .delete
  setup          : SetupOp
  undo           : UndoOp
  deriving BEq, DecidableEq, Repr

/-- Compute the exact reverse compensating `undo` saga for completed `RevertableSpec`s,
    respecting `DeletionPolicy` (`.delete` runs `undo`; `.orphan` skips destruction!). -/
def rollbackSaga {SetupOp UndoOp : Type}
    (completed : List (RevertableSpec SetupOp UndoOp)) : List UndoOp :=
  completed.reverse.filterMap fun s =>
    match s.deletionPolicy with
    | .delete => some s.undo
    | .orphan => none

/-! ## 3. `Winglang`-Style `Preflight` / `Inflight` Phase Typing & Minimal IAM Synthesis -/

inductive InfraPhase where
  | preflight
  | inflight
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Typed minimal AWS IAM statement (never permits wildcard `"*"` admin!). -/
structure IamStatement where
  phase    : InfraPhase
  action   : String
  resource : String
  deriving BEq, DecidableEq, Repr, Inhabited

structure SynthesizedIamPolicy where
  statements : List IamStatement
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Statically synthesize least-privilege scoped IAM actions for a fleet + S3 CAS storage pair. -/
def synthesizeMinimalIam (fleet : InfraFleetSpec) (storage : InfraStorageSpec) :
    SynthesizedIamPolicy :=
  let bucketArn := s!"arn:aws:s3:::{storage.bucketName}/{storage.prefixPath}*"
  let leaseArn := s!"arn:aws:ec2:{fleet.region}:*:instance/*"
  { statements := [
      { phase := .preflight, action := "ec2:CreateFleet", resource := leaseArn },
      { phase := .preflight, action := "ec2:DescribeInstances", resource := leaseArn },
      { phase := .preflight, action := "ec2:TerminateInstances", resource := leaseArn },
      { phase := .inflight, action := "s3:GetObject", resource := bucketArn },
      { phase := .inflight, action := "s3:PutObject", resource := bucketArn }
    ] }

theorem synthesizeMinimalIam_no_wildcard_admin (fleet : InfraFleetSpec)
    (storage : InfraStorageSpec) :
    (synthesizeMinimalIam fleet storage).statements.all
      (fun st => st.action != "*" && st.action != "iam:*" && st.resource != "*") = true := by
  have hlenNe : ∀ (a b : String), a.length ≠ b.length → a ≠ b :=
    fun _ _ hne heq => hne (congrArg String.length heq)
  have h1 : s!"arn:aws:ec2:{fleet.region}:*:instance/*" ≠ "*" := by
    apply hlenNe
    simp only [toString, String.length_append]
    have hpre : ("arn:aws:ec2:" : String).length = 12 := rfl
    have hstar : ("*" : String).length = 1 := rfl
    omega
  have h2 : s!"arn:aws:s3:::{storage.bucketName}/{storage.prefixPath}*" ≠ "*" := by
    apply hlenNe
    simp only [toString, String.length_append]
    have hpre : ("arn:aws:s3:::" : String).length = 13 := rfl
    have hstar : ("*" : String).length = 1 := rfl
    omega
  simp [synthesizeMinimalIam, h1, h2]

/-! ## 4. Live Billing Model (EC2 60 s Minimum + Continuous Stopped EBS) -/

/-- AWS EC2 per-second billing enforces a strict **60-second minimum** per running interval,
    saturating cleanly at `UINT64_MAX` (zero wraparound modulo `2^64`). -/
def ec2RunningCents (hourlyCents elapsedSec : UInt64) : UInt64 :=
  if elapsedSec == 0 then 0
  else
    let billSec : Nat := max 60 elapsedSec.toNat
    satUInt64 ((hourlyCents.toNat * billSec + 3599) / 3600)

/-- EBS volumes continue billing continuously even while the attached EC2 box is `.stopped`,
    saturating cleanly at `UINT64_MAX` (zero wraparound modulo `2^64`). -/
def ebsStoppedCents (ebsHourlyCents elapsedSec : UInt64) : UInt64 :=
  if elapsedSec == 0 then 0
  else
    satUInt64 ((ebsHourlyCents.toNat * elapsedSec.toNat + 3599) / 3600)

/-- Worst-case fleet cost estimate (in checked `u64` cents) from a pinned `SkuSnapshot` (`E9 21`),
    including EC2 compute (60 s min), EBS storage, `instanceCount`, and `safetyMultiplierBps`.
    Fails closed (`none`) on ANY intermediate `u64` overflow (zero silent wraparound!). -/
def worstCaseFleetCents (sku : SkuSnapshot) (spec : InfraFleetSpec) : Option UInt64 := do
  if spec.leaseTtlSeconds == 0 || spec.instanceCount == 0 then none
  let entry ← sku.lookup spec.region spec.instanceFamily
  let ec2Rate := if spec.isSpot then entry.spotMaxCentsHour else entry.onDemandCentsHour
  let ec2PerBoxNat : Nat := (ec2Rate.toNat * max 60 spec.leaseTtlSeconds.toNat + 3599) / 3600
  let ebsPerBoxNat : Nat := (spec.ebs.hourlyCents.toNat * spec.leaseTtlSeconds.toNat + 3599) / 3600
  if ec2PerBoxNat ≥ UInt64.size || ebsPerBoxNat ≥ UInt64.size then none
  let rawTotal : Nat := spec.instanceCount.toNat * (ec2PerBoxNat + ebsPerBoxNat)
  if rawTotal ≥ UInt64.size then none
  let scaled : Nat := (rawTotal * sku.safetyMultiplierBps.toNat + 9999) / 10000
  if scaled < UInt64.size then some (UInt64.ofNat scaled) else none

end IxDE.Infra
