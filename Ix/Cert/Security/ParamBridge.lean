import Ix.Aiur.Parameters
import Cryptix.CertiFRI.MultiArity
import Cryptix.CertiFRI.TensorBatching
import Ix.Cert.Security.SecurityAudit

/-! # Release `0.5` Shipped-Parameter & Shape-Ceiling Bridge (`Ix.Cert.Security.ParamBridge`)

Closes the parameter-identity gap between Rust's shipped STARK configurations and `CertiFRI`'s
formally proved soundness theorems:

1. **Rust ↔ `Ix.Aiur.Parameters`**: enforced by `crates/aiur/src/trace/stark/tests/parameters.rs`
   (`lean_mirror_matches` for inner `v6` defaults and security floors) and
   `crates/stark-shrinker/tests/param_mirror.rs` (`ep1_lean_mirror_matches_all_shipped_profiles`
   for all three shipped Endpoint 1 `OuterFriParams` profiles + `STAGE_1_PINNING_V6 = 1`).
2. **`Ix.Aiur.Parameters` ↔ `Cryptix.CertiFRI.FriParams`**: proved by definitional equality (`rfl`) below
   via `toCertiFriParams` for:
   - Inner `v6` default (`defaultCommitmentParameters`, `defaultFriParameters`) → exact hypotheses
     of `CertiFri`'s `v6` binary pinned classical ROM and 64-bit QROM theorems;
   - Endpoint 1 `balanced` (`ep1Balanced*`) = `Cryptix.CertiFRI.FriParams.compact400KBBalanced` (`rfl`);
   - Endpoint 1 `compact` (`ep1Compact*`) = `Cryptix.CertiFRI.FriParams.ultraCompact400KBZk` (`rfl`);
   - Endpoint 1 `fast` (`ep1Fast*`) = `Cryptix.CertiFRI.FriParams.compact400KBFast` (`rfl`).
3. **Production-Key Shape-Ceiling Bridge (`IxVm2p23_*ShShape`, `IxVmC2p23_*ShShape`)**: ties
   `InnerV6ShapeCeiling` definitionally (`rfl`) to `IxVm2p23_{64,4096}ShShape` and
   `IxVmC2p23_{64,4096}ShShape` in `Ix.Cert.Security.SecurityAudit`, and provides the pure
   executable shape-ceiling checker `checkConcreteShapeCeiling` (evaluating `maxZ` and
   `cosetBound` at the full-cap decoded key degree `sysMaxLogDegree = max maxLogDegree (32 - logBlowup)`,
   e.g. `2^30` for inner `v6`, and checking `logFinalPolyLen == ceiling.logFinalPolyLen`)
   mirrored against `Tests/Fixtures/fri-security/ixvm-2p23.json` and `ixvm-c-2p23.json` in
   `Scripts/CheckFormal.lean`.

Every theorem below depends on zero custom axioms (pure `rfl` / kernel `decide`).
-/

namespace Ix.Cert.Security.ParamBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Ix.Cert.Security

/-! ## 1. Machine-Checked `Ix.Aiur.Parameters` ↔ `Cryptix.CertiFRI.FriParams` Conversion -/

/-- Canonical projection from Ix's mirrored `Aiur.CommitmentParameters` + `Aiur.FriParameters`
to `Cryptix.CertiFRI.FriParams`. `capHeight` is checked separately to be `0` (matching CertiFRI's
single-root Merkle commitment scheme). -/
def toCertiFriParams (cp : Aiur.CommitmentParameters) (fp : Aiur.FriParameters) :
    Cryptix.CertiFRI.FriParams where
  logBlowup := cp.logBlowup
  logFinalPolyLen := fp.logFinalPolyLen
  maxLogArity := fp.maxLogArity
  numQueries := fp.numQueries
  commitPowBits := fp.commitProofOfWorkBits
  queryPowBits := fp.queryProofOfWorkBits

/-- Exact `Cryptix.CertiFRI.FriParams` value of shipped inner `v6` defaults
(`logBlowup = 2, logFinalPolyLen = 0, maxLogArity = 1, numQueries = 128, commitPowBits = 0,
queryPowBits = 20`). -/
def innerDefaultCertiFriParams : Cryptix.CertiFRI.FriParams where
  logBlowup := 2
  logFinalPolyLen := 0
  maxLogArity := 1
  numQueries := 128
  commitPowBits := 0
  queryPowBits := 20

/-- Definitional equality (`rfl`): shipped inner `v6` default parameters in `Ix.Aiur.Parameters`
equal `innerDefaultCertiFriParams` field-for-field. -/
theorem innerDefault_toCertiFriParams_eq :
    toCertiFriParams Aiur.defaultCommitmentParameters Aiur.defaultFriParameters =
      innerDefaultCertiFriParams := rfl

/-- Definitional equality (`rfl`): shipped inner `v6` `capHeight = 0`. -/
theorem innerDefault_capHeight_eq :
    Aiur.defaultCommitmentParameters.capHeight = 0 := rfl

/-- Definitional equality (`rfl`): shipped inner `v6` default parameters match every FRI hypothesis
required by `CertiFri`'s inner `v6` classical ROM (`553 / 1024`, `133`-bit RBR) and `64`-bit QROM
theorems (`logBlowup = 2`, `numQueries = 128`, `queryPowBits = 20`, `commitPowBits = 0`,
`maxLogArity = 1`, `logFinalPolyLen = 0`). -/
theorem innerDefault_certiFri_hypotheses :
    let p := toCertiFriParams Aiur.defaultCommitmentParameters Aiur.defaultFriParameters
    p.logBlowup = 2 ∧
    128 ≤ p.numQueries ∧
    p.numQueries = 128 ∧
    p.queryPowBits = 20 ∧
    p.commitPowBits = 0 ∧
    p.maxLogArity = 1 ∧
    p.logFinalPolyLen = 0 :=
  ⟨rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl⟩

/-- Definitional equality (`rfl`): shipped inner `v6` defaults equal the canonical `v6` Johnson
128-bit parameters (`defaultV6CommitmentParameters`, `defaultV6JohnsonFriParameters`). -/
theorem innerDefault_eq_v6Johnson :
    Aiur.defaultCommitmentParameters = Aiur.defaultV6CommitmentParameters ∧
    Aiur.defaultFriParameters = Aiur.defaultV6JohnsonFriParameters :=
  ⟨rfl, rfl⟩

/-- Definitional equality (`rfl`): shipped Endpoint 1 `balanced` profile
(`OuterFriParams::COMPACT_400KB_BALANCED` / `AIUR_DEFAULT_PARAMS`) equals
`Cryptix.CertiFRI.FriParams.compact400KBBalanced`. -/
theorem ep1Balanced_toCertiFriParams_eq :
    toCertiFriParams Aiur.ep1BalancedCommitmentParameters Aiur.ep1BalancedFriParameters =
      Cryptix.CertiFRI.FriParams.compact400KBBalanced := rfl

/-- Definitional equality (`rfl`): shipped Endpoint 1 `balanced` `capHeight = 0`. -/
theorem ep1Balanced_capHeight_eq :
    Aiur.ep1BalancedCommitmentParameters.capHeight = 0 := rfl

/-- Definitional equality (`rfl`): shipped Endpoint 1 `compact` profile
(`OuterFriParams::ULTRA_COMPACT_400KB_ZK` / `AIUR_COMPACT_PARAMS`) equals
`Cryptix.CertiFRI.FriParams.ultraCompact400KBZk`. -/
theorem ep1Compact_toCertiFriParams_eq :
    toCertiFriParams Aiur.ep1CompactCommitmentParameters Aiur.ep1CompactFriParameters =
      Cryptix.CertiFRI.FriParams.ultraCompact400KBZk := rfl

/-- Definitional equality (`rfl`): shipped Endpoint 1 `compact` `capHeight = 0`. -/
theorem ep1Compact_capHeight_eq :
    Aiur.ep1CompactCommitmentParameters.capHeight = 0 := rfl

/-- Definitional equality (`rfl`): shipped Endpoint 1 `fast` profile
(`OuterFriParams::COMPACT_400KB_FAST` / `AIUR_FAST_PARAMS`) equals
`Cryptix.CertiFRI.FriParams.compact400KBFast` (`logBlowup = 4`, `logFinalPolyLen = 8`, `maxLogArity = 3`,
`numQueries = 62`, `commitPowBits = 0`, `queryPowBits = 24`). -/
theorem ep1Fast_toCertiFriParams_eq :
    toCertiFriParams Aiur.ep1FastCommitmentParameters Aiur.ep1FastFriParameters =
      Cryptix.CertiFRI.FriParams.compact400KBFast := rfl

/-- Definitional equality (`rfl`): shipped Endpoint 1 `fast` `capHeight = 0`. -/
theorem ep1Fast_capHeight_eq :
    Aiur.ep1FastCommitmentParameters.capHeight = 0 := rfl

/-- Definitional equality (`rfl`): shipped Endpoint 1 `balanced-lb5` profile
(`OuterFriParams::COMPACT_400KB_BALANCED_LB5` / `AIUR_LB5_DEFAULT_PARAMS`) equals
`Cryptix.CertiFRI.FriParams.compact400KBBalancedLb5`. -/
theorem ep1BalancedLb5_toCertiFriParams_eq :
    toCertiFriParams Aiur.ep1BalancedLb5CommitmentParameters Aiur.ep1BalancedLb5FriParameters =
      Cryptix.CertiFRI.FriParams.compact400KBBalancedLb5 := rfl

/-- Definitional equality (`rfl`): shipped Endpoint 1 `compact-lb5` profile
(`OuterFriParams::ULTRA_COMPACT_400KB_ZK_LB5` / `AIUR_LB5_COMPACT_PARAMS`) equals
`Cryptix.CertiFRI.FriParams.ultraCompact400KBZkLb5`. -/
theorem ep1CompactLb5_toCertiFriParams_eq :
    toCertiFriParams Aiur.ep1CompactLb5CommitmentParameters Aiur.ep1CompactLb5FriParameters =
      Cryptix.CertiFRI.FriParams.ultraCompact400KBZkLb5 := rfl

/-- Definitional equality (`rfl`): shipped Endpoint 1 `fast-lb5` profile
(`OuterFriParams::COMPACT_400KB_FAST_LB5` / `AIUR_LB5_FAST_PARAMS`) equals
`Cryptix.CertiFRI.FriParams.compact400KBFastLb5`. -/
theorem ep1FastLb5_toCertiFriParams_eq :
    toCertiFriParams Aiur.ep1FastLb5CommitmentParameters Aiur.ep1FastLb5FriParameters =
      Cryptix.CertiFRI.FriParams.compact400KBFastLb5 := rfl

/-- Definitional equality (`rfl`): shipped Endpoint 1 `balanced` parameters and
`ep1Stage1PinningV6` satisfy `Release05Ep1BalancedProfile` directly. -/
theorem release05_ep1_balanced_shipped_ok :
    Release05Ep1BalancedProfile Aiur.extensionDegreeV6 Aiur.protocolVersionV6
      digestBytesBlake3 Aiur.ep1Stage1PinningV6
      Aiur.ep1BalancedCommitmentParameters Aiur.ep1BalancedFriParameters :=
  release05_ep1_balanced_ok

/-! ## 2. Production-Key Concrete Shape Ceilings & Executable Verifier -/

/-- Exact concrete shape ceiling tuple corresponding to `InnerV6ShapeBounds` in
`Ix.Cert.Security.SecurityAudit`, together with its expected shipped FRI parameters and
tensor-challenge cap (`kCol + kOpen ≤ maxTensorChallenges`). -/
structure InnerV6ShapeCeiling where
  logBlowup : Nat
  capHeight : Nat
  logFinalPolyLen : Nat
  maxLogArity : Nat
  minNumQueries : Nat
  commitPowBits : Nat
  queryPowBits : Nat
  maxDeg : Nat
  maxCircs : Nat
  maxWidth : Nat
  maxC : Nat
  maxZ : Nat
  maxCoset : Nat
  maxRows : Nat
  maxItems : Nat
  maxLen : Nat
  maxTensorChallenges : Nat
  deriving Repr, DecidableEq

/-- Concrete shape ceiling for `ixvm-2p23` at `64` shards, pinned definitionally to
`Ix.Cert.Security.IxVm2p23_64ShShape` (with full-cap `sys.maxLogDegree = 30`-compatible `maxZ`
and `maxCoset` ceilings so real decoded Ix keys satisfy the shape without any `sys.maxLogDegree ≤ 23`
restriction). -/
def ixVm2p23_64ShCeiling : InnerV6ShapeCeiling where
  logBlowup := 2
  capHeight := 0
  logFinalPolyLen := 0
  maxLogArity := 1
  minNumQueries := 128
  commitPowBits := 0
  queryPowBits := 20
  maxDeg := 23
  maxCircs := 288
  maxWidth := 8192
  maxC := 5242
  maxZ := 26843545600
  maxCoset := 9895604649984
  maxRows := 160000000000
  maxItems := 4398046511104
  maxLen := 264
  maxTensorChallenges := 26

/-- Concrete shape ceiling for `ixvm-2p23` up to `4,096` shards, pinned definitionally to
`Ix.Cert.Security.IxVm2p23_4096ShShape`. -/
def ixVm2p23_4096ShCeiling : InnerV6ShapeCeiling :=
  { ixVm2p23_64ShCeiling with
    maxRows := 10240000000000
    maxItems := 281474976710656 }

/-- Definitional equality (`rfl`): `ixVm2p23_64ShCeiling` matches `IxVm2p23_64ShShape`
in `Ix.Cert.Security.SecurityAudit` on every single ceiling parameter. -/
theorem ixVm2p23_64ShCeiling_eq_shape (sys : System Goldilocks Digest) (B : BatchBounds) :
    InnerV6ShapeBounds sys B
      ixVm2p23_64ShCeiling.maxDeg ixVm2p23_64ShCeiling.maxCircs
      ixVm2p23_64ShCeiling.maxWidth ixVm2p23_64ShCeiling.maxC
      ixVm2p23_64ShCeiling.maxZ ixVm2p23_64ShCeiling.maxCoset
      ixVm2p23_64ShCeiling.maxRows ixVm2p23_64ShCeiling.maxItems
      ixVm2p23_64ShCeiling.maxLen =
    IxVm2p23_64ShShape sys B := rfl

/-- Definitional equality (`rfl`): `ixVm2p23_4096ShCeiling` matches `IxVm2p23_4096ShShape`
in `Ix.Cert.Security.SecurityAudit` on every single ceiling parameter. -/
theorem ixVm2p23_4096ShCeiling_eq_shape (sys : System Goldilocks Digest) (B : BatchBounds) :
    InnerV6ShapeBounds sys B
      ixVm2p23_4096ShCeiling.maxDeg ixVm2p23_4096ShCeiling.maxCircs
      ixVm2p23_4096ShCeiling.maxWidth ixVm2p23_4096ShCeiling.maxC
      ixVm2p23_4096ShCeiling.maxZ ixVm2p23_4096ShCeiling.maxCoset
      ixVm2p23_4096ShCeiling.maxRows ixVm2p23_4096ShCeiling.maxItems
      ixVm2p23_4096ShCeiling.maxLen =
    IxVm2p23_4096ShShape sys B := rfl

/-- Definitional equality (`rfl`): the FRI parameters of `ixVm2p23_4096ShCeiling` match
`Aiur.defaultCommitmentParameters` and `Aiur.defaultFriParameters`. -/
theorem ixVm2p23_ceiling_matches_default_params :
    ixVm2p23_4096ShCeiling.logBlowup = Aiur.defaultCommitmentParameters.logBlowup ∧
    ixVm2p23_4096ShCeiling.capHeight = Aiur.defaultCommitmentParameters.capHeight ∧
    ixVm2p23_4096ShCeiling.logFinalPolyLen = Aiur.defaultFriParameters.logFinalPolyLen ∧
    ixVm2p23_4096ShCeiling.maxLogArity = Aiur.defaultFriParameters.maxLogArity ∧
    ixVm2p23_4096ShCeiling.minNumQueries = Aiur.defaultFriParameters.numQueries ∧
    ixVm2p23_4096ShCeiling.commitPowBits = Aiur.defaultFriParameters.commitProofOfWorkBits ∧
    ixVm2p23_4096ShCeiling.queryPowBits = Aiur.defaultFriParameters.queryProofOfWorkBits :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Pure-kernel verification that `ixVm2p23_4096ShCeiling` clears `kCol + kOpen ≤ 26`. -/
theorem ixVm2p23_4096ShCeiling_tensor_ok :
    tensorNumChallenges ixVm2p23_4096ShCeiling.maxWidth +
      tensorNumChallenges (9 * ixVm2p23_4096ShCeiling.maxCircs) ≤
      ixVm2p23_4096ShCeiling.maxTensorChallenges := by
  decide

/-- Concrete shape ceiling for auto-grouped compiled `ixvm-c-2p23` at `64` shards, pinned
definitionally to `Ix.Cert.Security.IxVmC2p23_64ShShape` (with full-cap
`sys.maxLogDegree = 30`-compatible `maxZ` and `maxCoset` ceilings so real decoded compiled IxVM
keys satisfy the shape without any `sys.maxLogDegree ≤ 23` restriction). -/
def ixVmC2p23_64ShCeiling : InnerV6ShapeCeiling where
  logBlowup := 2
  capHeight := 0
  logFinalPolyLen := 0
  maxLogArity := 1
  minNumQueries := 128
  commitPowBits := 0
  queryPowBits := 20
  maxDeg := 23
  maxCircs := 910
  maxWidth := 4096
  maxC := 32768
  maxZ := 68719476736
  maxCoset := 31267361914880
  maxRows := 488552529920
  maxItems := 8796093022208
  maxLen := 256
  maxTensorChallenges := 26

/-- Concrete shape ceiling for auto-grouped compiled `ixvm-c-2p23` up to `4,096` shards, pinned
definitionally to `Ix.Cert.Security.IxVmC2p23_4096ShShape`. -/
def ixVmC2p23_4096ShCeiling : InnerV6ShapeCeiling :=
  { ixVmC2p23_64ShCeiling with
    maxRows := 31267361914880
    maxItems := 562949953421312 }

/-- Definitional equality (`rfl`): `ixVmC2p23_64ShCeiling` matches `IxVmC2p23_64ShShape`
in `Ix.Cert.Security.SecurityAudit` on every single ceiling parameter. -/
theorem ixVmC2p23_64ShCeiling_eq_shape (sys : System Goldilocks Digest) (B : BatchBounds) :
    InnerV6ShapeBounds sys B
      ixVmC2p23_64ShCeiling.maxDeg ixVmC2p23_64ShCeiling.maxCircs
      ixVmC2p23_64ShCeiling.maxWidth ixVmC2p23_64ShCeiling.maxC
      ixVmC2p23_64ShCeiling.maxZ ixVmC2p23_64ShCeiling.maxCoset
      ixVmC2p23_64ShCeiling.maxRows ixVmC2p23_64ShCeiling.maxItems
      ixVmC2p23_64ShCeiling.maxLen =
    IxVmC2p23_64ShShape sys B := rfl

/-- Definitional equality (`rfl`): `ixVmC2p23_4096ShCeiling` matches `IxVmC2p23_4096ShShape`
in `Ix.Cert.Security.SecurityAudit` on every single ceiling parameter. -/
theorem ixVmC2p23_4096ShCeiling_eq_shape (sys : System Goldilocks Digest) (B : BatchBounds) :
    InnerV6ShapeBounds sys B
      ixVmC2p23_4096ShCeiling.maxDeg ixVmC2p23_4096ShCeiling.maxCircs
      ixVmC2p23_4096ShCeiling.maxWidth ixVmC2p23_4096ShCeiling.maxC
      ixVmC2p23_4096ShCeiling.maxZ ixVmC2p23_4096ShCeiling.maxCoset
      ixVmC2p23_4096ShCeiling.maxRows ixVmC2p23_4096ShCeiling.maxItems
      ixVmC2p23_4096ShCeiling.maxLen =
    IxVmC2p23_4096ShShape sys B := rfl

/-- Definitional equality (`rfl`): the FRI parameters of `ixVmC2p23_4096ShCeiling` match
`Aiur.defaultCommitmentParameters` and `Aiur.defaultFriParameters`. -/
theorem ixVmC2p23_ceiling_matches_default_params :
    ixVmC2p23_4096ShCeiling.logBlowup = Aiur.defaultCommitmentParameters.logBlowup ∧
    ixVmC2p23_4096ShCeiling.capHeight = Aiur.defaultCommitmentParameters.capHeight ∧
    ixVmC2p23_4096ShCeiling.logFinalPolyLen = Aiur.defaultFriParameters.logFinalPolyLen ∧
    ixVmC2p23_4096ShCeiling.maxLogArity = Aiur.defaultFriParameters.maxLogArity ∧
    ixVmC2p23_4096ShCeiling.minNumQueries = Aiur.defaultFriParameters.numQueries ∧
    ixVmC2p23_4096ShCeiling.commitPowBits = Aiur.defaultFriParameters.commitProofOfWorkBits ∧
    ixVmC2p23_4096ShCeiling.queryPowBits = Aiur.defaultFriParameters.queryProofOfWorkBits :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Pure-kernel verification that `ixVmC2p23_4096ShCeiling` clears `kCol + kOpen = 25 ≤ 26`. -/
theorem ixVmC2p23_4096ShCeiling_tensor_ok :
    tensorNumChallenges ixVmC2p23_4096ShCeiling.maxWidth +
      tensorNumChallenges (9 * ixVmC2p23_4096ShCeiling.maxCircs) ≤
      ixVmC2p23_4096ShCeiling.maxTensorChallenges := by
  decide

/-- Concrete circuit statistics as emitted by `artifact_statistics` / `ixvm-2p23.json`. -/
structure ConcreteCircuitStats where
  main : Nat
  pre : Nat
  stage2 : Nat
  height : Nat
  lookups : Nat
  group : Nat
  maxDegree : Nat
  zeros : Nat
  maxLookupWidth : Nat
  deriving Repr, DecidableEq

/-- Concrete key statistics matching the JSON schema of `Tests/Fixtures/fri-security/*.json`. -/
structure ConcreteKeyStats where
  logBlowup : Nat
  capHeight : Nat
  logFinalPolyLen : Nat := 0
  maxLogArity : Nat
  numQueries : Nat
  commitPowBits : Nat
  queryPowBits : Nat
  circuits : Array ConcreteCircuitStats
  deriving Repr, DecidableEq

/-- Quotient chunk count `nextPow2(max(maxDegree, 2) - 1)` for a circuit. -/
def circuitQuotientChunks (maxDegree : Nat) : Nat :=
  let n := max maxDegree 2 - 2
  2 ^ (if n = 0 then 0 else n.log2 + 1)

/-- Number of LogUp constraint groups for `lookups` with `groupSize`, matching
`Cryptix.CertiFRI.Stark.lookupGroups`. -/
def circuitLookupGroups (lookups groupSize : Nat) : Nat :=
  let gs := max groupSize 1
  max ((lookups + (gs - 1)) / gs) 1

/-- Computed concrete `CertiFRI` shape metrics for a key at a given shard count and batch
claims/messages headroom (`rowItemBound B = shards * claimsPerShard + lookupRows + messages`).
`maxZ` and `cosetBound` are evaluated at the full-cap decoded system degree
`sysMaxLogDegree = max maxLogDegree (32 - key.logBlowup)` (e.g., `2^30` for inner `v6`),
matching `Cryptix.CertiFRI.Stark.zetaBound sys` and `cosetBound sys` on real decoded keys. -/
structure ConcreteShapeMetrics where
  maxLogDegree : Nat
  sysMaxLogDegree : Nat
  numCircuits : Nat
  maxWidth : Nat
  maxC : Nat
  maxZ : Nat
  cosetBound : Nat
  rows : Nat
  rowItems : Nat
  maxLen : Nat
  tensorChallenges : Nat
  deriving Repr, DecidableEq

/-- Compute conservative concrete `CertiFRI` shape metrics for `key` at `shards` shards
with `claimsPerShard` public claims per shard and `batchMessages` cross-shard messages,
under extension degree `extDeg` (default `3` for `Goldilocks^3`). Evaluates `maxZ` and
`cosetBound` at full-cap `sysMaxLogDegree = max maxLogDegree (32 - key.logBlowup)` so concrete
checks never under-count decoded keys (`sys.maxLogDegree = 30` inner / `28` EP1). -/
def computeConcreteMetrics (key : ConcreteKeyStats) (shards claimsPerShard batchMessages : Nat)
    (extDeg : Nat := 3) : ConcreteShapeMetrics :=
  let maxHeight := key.circuits.foldl (fun m c => max m c.height) 0
  let maxLogDegree := maxHeight.log2
  let sysMaxLogDegree := max maxLogDegree (32 - key.logBlowup)
  let numCircuits := key.circuits.size
  let maxWidth := key.circuits.foldl (fun m c =>
    let q := circuitQuotientChunks c.maxDegree
    max m (max (max c.main c.stage2) (max (q * extDeg) c.pre))) 0
  let maxC := key.circuits.foldl (fun m c =>
    max m (c.zeros + circuitLookupGroups c.lookups c.group * extDeg)) 0
  let maxZ := key.circuits.foldl (fun m c =>
    let q := circuitQuotientChunks c.maxDegree
    let d := 2 ^ sysMaxLogDegree
    let zDeg := max ((max c.group 1 + 1) * (c.maxDegree * d)) (d * q + d)
    max m zDeg) 0
  let cosetBound := 8 * numCircuits * 2 ^ (sysMaxLogDegree + key.logBlowup)
  let rows1 := key.circuits.foldl (fun s c => s + c.height) 0
  let lookupRows1 := key.circuits.foldl (fun s c => s + c.height * c.lookups) 0
  let rows := shards * rows1
  let rowItems := shards * claimsPerShard + shards * lookupRows1 + batchMessages
  let maxLen := key.circuits.foldl (fun m c => max m c.maxLookupWidth) 0
  let tensorChallenges :=
    tensorNumChallenges maxWidth + tensorNumChallenges (9 * numCircuits)
  { maxLogDegree, sysMaxLogDegree, numCircuits, maxWidth, maxC, maxZ, cosetBound,
    rows, rowItems, maxLen, tensorChallenges }

/-- Executable shape-ceiling gate verifying that `key` (at `shards`, `claimsPerShard`,
`batchMessages`) matches the shipped FRI parameters (including `logFinalPolyLen`) and satisfies
EVERY concrete ceiling of `ceiling` (with `maxZ` and `cosetBound` evaluated at full-cap
`sysMaxLogDegree = max maxLogDegree (32 - logBlowup)`). Returns `.ok metrics` on success or
`.error details` listing every violation. -/
def checkConcreteShapeCeiling (key : ConcreteKeyStats) (ceiling : InnerV6ShapeCeiling)
    (shards claimsPerShard batchMessages : Nat) : Except String ConcreteShapeMetrics :=
  let m := computeConcreteMetrics key shards claimsPerShard batchMessages
  let checks : List (String × Bool) := [
    (s!"logBlowup {key.logBlowup} == {ceiling.logBlowup}", key.logBlowup == ceiling.logBlowup),
    (s!"capHeight {key.capHeight} == {ceiling.capHeight}", key.capHeight == ceiling.capHeight),
    (s!"logFinalPolyLen {key.logFinalPolyLen} == {ceiling.logFinalPolyLen}",
      key.logFinalPolyLen == ceiling.logFinalPolyLen),
    (s!"maxLogArity {key.maxLogArity} == {ceiling.maxLogArity}", key.maxLogArity == ceiling.maxLogArity),
    (s!"numQueries {key.numQueries} >= {ceiling.minNumQueries}", ceiling.minNumQueries ≤ key.numQueries),
    (s!"commitPowBits {key.commitPowBits} == {ceiling.commitPowBits}", key.commitPowBits == ceiling.commitPowBits),
    (s!"queryPowBits {key.queryPowBits} == {ceiling.queryPowBits}", key.queryPowBits == ceiling.queryPowBits),
    (s!"maxLogDegree {m.maxLogDegree} <= {ceiling.maxDeg}", m.maxLogDegree ≤ ceiling.maxDeg),
    (s!"numCircuits {m.numCircuits} <= {ceiling.maxCircs}", m.numCircuits ≤ ceiling.maxCircs),
    (s!"maxWidth {m.maxWidth} <= {ceiling.maxWidth}", m.maxWidth ≤ ceiling.maxWidth),
    (s!"constraintBound {m.maxC} <= {ceiling.maxC}", m.maxC ≤ ceiling.maxC),
    (s!"zetaBound(2^{m.sysMaxLogDegree}) {m.maxZ} <= {ceiling.maxZ}", m.maxZ ≤ ceiling.maxZ),
    (s!"cosetBound(2^{m.sysMaxLogDegree}) {m.cosetBound} <= {ceiling.maxCoset}", m.cosetBound ≤ ceiling.maxCoset),
    (s!"rows({shards}sh) {m.rows} <= {ceiling.maxRows}", m.rows ≤ ceiling.maxRows),
    (s!"rowItems({shards}sh) {m.rowItems} <= {ceiling.maxItems}", m.rowItems ≤ ceiling.maxItems),
    (s!"maxLen {m.maxLen} <= {ceiling.maxLen}", m.maxLen ≤ ceiling.maxLen),
    (s!"kCol+kOpen {m.tensorChallenges} <= {ceiling.maxTensorChallenges}",
      m.tensorChallenges ≤ ceiling.maxTensorChallenges)
  ]
  let failed := checks.filterMap fun (msg, ok) => if ok then none else some msg
  if failed.isEmpty then .ok m
  else .error s!"shape ceiling violations: {", ".intercalate failed}"

/-- Negative control: exceeding `maxCircs` (`2 > 1`) is rejected by `checkConcreteShapeCeiling`. -/
theorem negControl_shapeCeiling_rejects_excess_circuits :
    let overKey : ConcreteKeyStats :=
      { logBlowup := 2, capHeight := 0, maxLogArity := 1, numQueries := 128
        commitPowBits := 0, queryPowBits := 20
        circuits := #[⟨1, 0, 3, 2, 1, 1, 2, 1, 4⟩, ⟨1, 0, 3, 2, 1, 1, 2, 1, 4⟩] }
    (checkConcreteShapeCeiling overKey { ixVm2p23_4096ShCeiling with maxCircs := 1 } 64 64 1024).isOk =
      false := by
  decide

/-- Negative control: weak FRI queries (`100 < 128`) are rejected by `checkConcreteShapeCeiling`. -/
theorem negControl_shapeCeiling_rejects_weak_queries :
    let weakKey : ConcreteKeyStats :=
      { logBlowup := 2, capHeight := 0, maxLogArity := 1, numQueries := 100
        commitPowBits := 0, queryPowBits := 20
        circuits := #[⟨10, 0, 6, 8, 2, 1, 3, 3, 10⟩] }
    (checkConcreteShapeCeiling weakKey ixVm2p23_4096ShCeiling 64 64 1024).isOk = false := by
  decide

/-- Negative control: non-zero `logFinalPolyLen` (`1 ≠ 0`) is rejected by `checkConcreteShapeCeiling`. -/
theorem negControl_shapeCeiling_rejects_nonzero_logFinalPolyLen :
    let badLfpKey : ConcreteKeyStats :=
      { logBlowup := 2, capHeight := 0, logFinalPolyLen := 1, maxLogArity := 1, numQueries := 128
        commitPowBits := 0, queryPowBits := 20
        circuits := #[⟨10, 0, 6, 8, 2, 1, 3, 3, 10⟩] }
    (checkConcreteShapeCeiling badLfpKey ixVm2p23_4096ShCeiling 64 64 1024).isOk = false := by
  decide

/-- Negative control: `computeConcreteMetrics` evaluates `maxZ` and `cosetBound` at full-cap
`sysMaxLogDegree = 30` (`2^30`), NOT at fixture height `2^23` — a `2^23`-scaled ceiling (`209M`)
is rejected even for a small `height = 8` circuit. -/
theorem negControl_shapeCeiling_evaluates_fullCap_maxZ :
    let key : ConcreteKeyStats :=
      { logBlowup := 2, capHeight := 0, maxLogArity := 1, numQueries := 128
        commitPowBits := 0, queryPowBits := 20
        circuits := #[⟨10, 0, 6, 8, 2, 4, 5, 3, 10⟩] }
    (checkConcreteShapeCeiling key { ixVm2p23_4096ShCeiling with maxZ := 210000000 } 1 64 1024).isOk =
      false := by
  decide

/-! ## 3. Machine-Checked Axiom Audit (`#guard_msgs #print axioms`) -/

section AxiomAudit

/-- info: 'Ix.Cert.Security.ParamBridge.innerDefault_toCertiFriParams_eq' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ParamBridge.innerDefault_toCertiFriParams_eq

/-- info: 'Ix.Cert.Security.ParamBridge.innerDefault_certiFri_hypotheses' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ParamBridge.innerDefault_certiFri_hypotheses

/-- info: 'Ix.Cert.Security.ParamBridge.ep1Balanced_toCertiFriParams_eq' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ParamBridge.ep1Balanced_toCertiFriParams_eq

/-- info: 'Ix.Cert.Security.ParamBridge.ep1Compact_toCertiFriParams_eq' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ParamBridge.ep1Compact_toCertiFriParams_eq

/-- info: 'Ix.Cert.Security.ParamBridge.ep1Fast_toCertiFriParams_eq' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ParamBridge.ep1Fast_toCertiFriParams_eq

/-- info: 'Ix.Cert.Security.ParamBridge.ep1BalancedLb5_toCertiFriParams_eq' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ParamBridge.ep1BalancedLb5_toCertiFriParams_eq

/-- info: 'Ix.Cert.Security.ParamBridge.ep1CompactLb5_toCertiFriParams_eq' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ParamBridge.ep1CompactLb5_toCertiFriParams_eq

/-- info: 'Ix.Cert.Security.ParamBridge.ep1FastLb5_toCertiFriParams_eq' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ParamBridge.ep1FastLb5_toCertiFriParams_eq

/-- info: 'Ix.Cert.Security.ParamBridge.release05_ep1_balanced_shipped_ok' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ParamBridge.release05_ep1_balanced_shipped_ok

/-- info: 'Ix.Cert.Security.ParamBridge.ixVm2p23_64ShCeiling_eq_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ParamBridge.ixVm2p23_64ShCeiling_eq_shape

/-- info: 'Ix.Cert.Security.ParamBridge.ixVm2p23_4096ShCeiling_eq_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ParamBridge.ixVm2p23_4096ShCeiling_eq_shape

/-- info: 'Ix.Cert.Security.ParamBridge.ixVm2p23_ceiling_matches_default_params' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ParamBridge.ixVm2p23_ceiling_matches_default_params

/-- info: 'Ix.Cert.Security.ParamBridge.ixVm2p23_4096ShCeiling_tensor_ok' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ParamBridge.ixVm2p23_4096ShCeiling_tensor_ok

/-- info: 'Ix.Cert.Security.ParamBridge.ixVmC2p23_64ShCeiling_eq_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ParamBridge.ixVmC2p23_64ShCeiling_eq_shape

/-- info: 'Ix.Cert.Security.ParamBridge.ixVmC2p23_4096ShCeiling_eq_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ParamBridge.ixVmC2p23_4096ShCeiling_eq_shape

/-- info: 'Ix.Cert.Security.ParamBridge.ixVmC2p23_ceiling_matches_default_params' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ParamBridge.ixVmC2p23_ceiling_matches_default_params

/-- info: 'Ix.Cert.Security.ParamBridge.ixVmC2p23_4096ShCeiling_tensor_ok' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ParamBridge.ixVmC2p23_4096ShCeiling_tensor_ok

/-- info: 'Ix.Cert.Security.ParamBridge.negControl_shapeCeiling_rejects_excess_circuits' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ParamBridge.negControl_shapeCeiling_rejects_excess_circuits

/-- info: 'Ix.Cert.Security.ParamBridge.negControl_shapeCeiling_rejects_weak_queries' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ParamBridge.negControl_shapeCeiling_rejects_weak_queries

/-- info: 'Ix.Cert.Security.ParamBridge.negControl_shapeCeiling_rejects_nonzero_logFinalPolyLen' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ParamBridge.negControl_shapeCeiling_rejects_nonzero_logFinalPolyLen

/-- info: 'Ix.Cert.Security.ParamBridge.negControl_shapeCeiling_evaluates_fullCap_maxZ' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ParamBridge.negControl_shapeCeiling_evaluates_fullCap_maxZ

end AxiomAudit

end Ix.Cert.Security.ParamBridge
