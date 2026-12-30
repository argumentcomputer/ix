module

/-!
The STARK parameters every Aiur proof uses. They mirror Rust's
`aiur::trace::stark::Parameters::DEFAULT` and `stark_key::security`; the Rust
test `lean_mirror_matches` reads the values from this file, so keep one
`name := value` per field. `docs/stark-parameters.md` explains them, and
`lake exe fri-security` computes their security.
-/

public section

namespace Aiur

structure CommitmentParameters where
  logBlowup : Nat
  capHeight : Nat

structure FriParameters where
  logFinalPolyLen : Nat
  maxLogArity : Nat
  numQueries : Nat
  commitProofOfWorkBits : Nat
  queryProofOfWorkBits : Nat

def defaultCommitmentParameters : CommitmentParameters :=
  { logBlowup := 2, capHeight := 0 }

def defaultFriParameters : FriParameters := {
  logFinalPolyLen := 0
  maxLogArity := 1
  numQueries := 128
  commitProofOfWorkBits := 0
  queryProofOfWorkBits := 20
}

/-- The floor on `logBlowup · numQueries + queryProofOfWorkBits` (the
ethSTARK conjecture's query-phase bits) that every key must meet. -/
def minConjecturedSecurityBits : Nat := 220

/-- Minimum provable unique-decoding (`CertiFRI`) query-phase soundness in bits.
Blocks high-blowup / low-query configurations such as `(4, 55, 0)` (50.2 bits UD)
that pass the conjectured floor while falling below provable unique-decoding soundness. -/
def minProvableUdBits : Nat := 80

/-- Minimum Johnson (list-decoding) query-phase soundness in bits (Protocol v6 Fp^3 128-bit floor). -/
def minJohnsonBits : Nat := 128

/-- The most proof-of-work bits either FRI grinding phase may require. -/
def maxProofOfWorkBits : Nat := 32

/-- Conservative integer per-query finite-`m` Johnson slack (`m = 16`):
`ceil(1000 · log2(1 + 1/(2m))) = ceil(1000 · log2(33/32)) = 45` milli-bits/query. -/
def johnsonSlackMillibitsPerQuery : Nat := 45

/-- Conservative integer lower bound on `-1000 · log2((1 + 2^{-logBlowup}) / 2)`
(milli-bits of unique-decoding query soundness per FRI query). -/
def udMillibitsPerQuery : Nat → Option Nat
  | 1 => some 415
  | 2 => some 678
  | 3 => some 830
  | 4 => some 912
  | 5 => some 955
  | _ => none

/-- Explicit per-`logBlowup` minimum FRI query count guaranteeing that both
`minJohnsonBits` (128) and `minProvableUdBits` (80) are attainable with at most
`maxProofOfWorkBits` (32) query grinding bits. -/
def minQueriesForLogBlowup : Nat → Option Nat
  | 1 => some 211
  | 2 => some 101
  | 3 => some 66
  | 4 => some 53
  | _ => none

/-- Provable unique-decoding query-phase soundness in milli-bits:
`udMillibitsPerQuery(logBlowup) · numQueries + 1000 · queryProofOfWorkBits`. -/
def provableUdMillibits (commitment : CommitmentParameters) (fri : FriParameters) : Option Nat :=
  (udMillibitsPerQuery commitment.logBlowup).map fun rate =>
    fri.numQueries * rate + fri.queryProofOfWorkBits * 1000

/-- Finite-`m` (`m = 16`) Johnson-bound query-phase soundness in milli-bits:
`(500 · logBlowup - johnsonSlackMillibitsPerQuery) · numQueries + 1000 · queryProofOfWorkBits`. -/
def johnsonMillibits (commitment : CommitmentParameters) (fri : FriParameters) : Nat :=
  (commitment.logBlowup * 500 - johnsonSlackMillibitsPerQuery) * fri.numQueries +
    fri.queryProofOfWorkBits * 1000

/-- The conjectured query-phase bits of `commitment` and `fri`. -/
def conjecturedSecurityBits (commitment : CommitmentParameters) (fri : FriParameters) : Nat :=
  commitment.logBlowup * fri.numQueries + fri.queryProofOfWorkBits

/-- Whether `commitment` and `fri` meet the structural and cryptographic floor Rust enforces
(`stark_key::security::check`): fixed structural parameters (`capHeight = 0`,
`logFinalPolyLen = 0`, `maxLogArity = 1`), `1 ≤ logBlowup ≤ 4`, per-`logBlowup` query floor,
proof-of-work ceiling, conjectured floor (`220` bits), provable UD floor (`80` bits),
and finite-`m` Johnson floor (`128` bits). -/
def meetsSecurityFloor (commitment : CommitmentParameters) (fri : FriParameters) : Bool :=
  commitment.capHeight == 0 &&
    fri.logFinalPolyLen == 0 &&
    fri.maxLogArity == 1 &&
    1 ≤ commitment.logBlowup && commitment.logBlowup ≤ 4 &&
    0 < fri.numQueries &&
    fri.commitProofOfWorkBits ≤ maxProofOfWorkBits &&
    fri.queryProofOfWorkBits ≤ maxProofOfWorkBits &&
    (match minQueriesForLogBlowup commitment.logBlowup with
      | some minQ => minQ ≤ fri.numQueries
      | none => false) &&
    minConjecturedSecurityBits ≤ conjecturedSecurityBits commitment fri &&
    (match provableUdMillibits commitment fri with
      | some udMb => minProvableUdBits * 1000 ≤ udMb
      | none => false) &&
    minJohnsonBits * 1000 ≤ johnsonMillibits commitment fri

theorem default_meets_security_floor :
    meetsSecurityFloor defaultCommitmentParameters defaultFriParameters = true := by
  decide

theorem rejects_high_blowup_low_ud :
    meetsSecurityFloor ⟨4, 0⟩ ⟨0, 1, 55, 0, 0⟩ = false := by
  decide

theorem rejects_below_query_floor :
    meetsSecurityFloor ⟨4, 0⟩ ⟨0, 1, 52, 0, 32⟩ = false := by
  decide

theorem rejects_blowup2_low_ud :
    meetsSecurityFloor ⟨2, 0⟩ ⟨0, 1, 110, 0, 0⟩ = false := by
  decide

theorem rejects_blowup3_low_ud :
    meetsSecurityFloor ⟨3, 0⟩ ⟨0, 1, 67, 0, 20⟩ = false := by
  decide

theorem rejects_nonzero_cap_height :
    meetsSecurityFloor ⟨2, 1⟩ defaultFriParameters = false := by
  decide

/-! ## `v6` 128-bit Security Profile (`Fp^3`, BLAKE3 `derive_key` / 48B XOF)

Mirrors `stark_key::security::{EXTENSION_DEGREE_V6, PROTOCOL_VERSION_V6,
MIN_PROVABLE_SECURITY_BITS_128, DIGEST_BYTES_XOF48, check_128_ud,
check_128_johnson}` alongside the live Protocol `v6` (`Fp^3`) defaults above. -/

/-- Extension field degree for the `v6` 128-bit profile (`Fp^3`, `p^3 > 2^191`). -/
def extensionDegreeV6 : Nat := 3

/-- Protocol version tag for the `v6` `Fp^3` + BLAKE3 `derive_key` profile. -/
def protocolVersionV6 : Nat := 6

/-- Stage-1 pinning flag required for production Release 0.5 Protocol `v6` keys
(`1` = enabled, pinning stage-1 & active preprocessed columns at `z0` before
sampling lookup challenges `beta`, `gamma`). -/
def stage1PinningV6 : Nat := 1

/-- Target provable security floor (in bits) for the `v6` 128-bit profile. -/
def minProvableSecurityBits128 : Nat := 128

/-- Legacy 48-byte XOF digest width constant (retired: BLAKE3's 256-bit internal
chaining value caps collision resistance at ~127.71b classical / 85.33b BHT quantum
regardless of XOF output length; strict 128-bit ROM collision profiles require a
64-byte `BLAKE2b-512` hash). -/
def digestBytesXof48 : Nat := 48

/-- Explicit per-`logBlowup` minimum FRI query count guaranteeing that
`minProvableSecurityBits128` UD query soundness is attainable with at most
`maxProofOfWorkBits` query grinding bits. -/
def minQueriesForLogBlowup128Ud : Nat → Option Nat
  | 1 => some 232
  | 2 => some 142
  | 3 => some 116
  | 4 => some 106
  | _ => none

/-- Explicit per-`logBlowup` minimum FRI query count guaranteeing that both
`minProvableSecurityBits128` finite-`m` (`m = 16`) Johnson soundness and
`minProvableUdBits` UD soundness are attainable with at most `maxProofOfWorkBits`
query grinding bits. -/
def minQueriesForLogBlowup128Johnson : Nat → Option Nat
  | 1 => some 211
  | 2 => some 101
  | 3 => some 66
  | 4 => some 53
  | _ => none

/-- Canonical `v6` 128-bit commitment parameters (`logBlowup = 2, capHeight = 0`). -/
def defaultV6CommitmentParameters : CommitmentParameters := ⟨2, 0⟩

/-- Canonical `v6` unconditional 128-bit unique-decoding FRI parameters
(`logBlowup = 2, numQueries = 160, queryPow = 20`: `128.48` UD bits). -/
def defaultV6UdFriParameters : FriParameters := ⟨0, 1, 160, 0, 20⟩

/-- Canonical `v6` 128-bit Johnson FRI parameters
(`logBlowup = 2, numQueries = 128, queryPow = 20`: `142.24` Johnson bits). -/
def defaultV6JohnsonFriParameters : FriParameters := ⟨0, 1, 128, 0, 20⟩

/-- Whether `(extensionDegree, protocolVersion, commitment, fri)` meets the
`v6` 128-bit provable unique-decoding security floor (`stark_key::security::check_128_ud`). -/
def meetsSecurityFloor128Ud (extensionDegree protocolVersion : Nat)
    (commitment : CommitmentParameters) (fri : FriParameters) : Bool :=
  extensionDegreeV6 ≤ extensionDegree &&
    protocolVersionV6 ≤ protocolVersion &&
    meetsSecurityFloor commitment fri &&
    (match minQueriesForLogBlowup128Ud commitment.logBlowup with
      | some minQ => minQ ≤ fri.numQueries
      | none => false) &&
    (match provableUdMillibits commitment fri with
      | some udMb => minProvableSecurityBits128 * 1000 ≤ udMb
      | none => false)

/-- Whether `(extensionDegree, protocolVersion, commitment, fri)` meets the
`v6` 128-bit finite-`m` Johnson list-decoding security floor
(`stark_key::security::check_128_johnson`). -/
def meetsSecurityFloor128Johnson (extensionDegree protocolVersion : Nat)
    (commitment : CommitmentParameters) (fri : FriParameters) : Bool :=
  extensionDegreeV6 ≤ extensionDegree &&
    protocolVersionV6 ≤ protocolVersion &&
    meetsSecurityFloor commitment fri &&
    (match minQueriesForLogBlowup128Johnson commitment.logBlowup with
      | some minQ => minQ ≤ fri.numQueries
      | none => false) &&
    minProvableSecurityBits128 * 1000 ≤ johnsonMillibits commitment fri

theorem v6_ud_160_meets_128_ud :
    meetsSecurityFloor128Ud extensionDegreeV6 protocolVersionV6
      defaultV6CommitmentParameters defaultV6UdFriParameters = true := by
  decide

theorem v6_johnson_118_meets_128_johnson :
    meetsSecurityFloor128Johnson extensionDegreeV6 protocolVersionV6
      defaultV6CommitmentParameters ⟨0, 1, 118, 0, 20⟩ = true := by
  decide

theorem v6_johnson_128_meets_128_johnson :
    meetsSecurityFloor128Johnson extensionDegreeV6 protocolVersionV6
      defaultV6CommitmentParameters defaultV6JohnsonFriParameters = true := by
  decide

theorem v6_128_rejects_fp2 :
    meetsSecurityFloor128Ud 2 protocolVersionV6
      defaultV6CommitmentParameters defaultV6UdFriParameters = false ∧
    meetsSecurityFloor128Johnson 2 protocolVersionV6
      defaultV6CommitmentParameters defaultV6JohnsonFriParameters = false := by
  decide

theorem v6_128_rejects_v5_protocol :
    meetsSecurityFloor128Ud extensionDegreeV6 5
      defaultV6CommitmentParameters defaultV6UdFriParameters = false ∧
    meetsSecurityFloor128Johnson extensionDegreeV6 5
      defaultV6CommitmentParameters defaultV6JohnsonFriParameters = false := by
  decide

theorem v6_128_rejects_v5_default_100_20 :
    meetsSecurityFloor128Ud extensionDegreeV6 protocolVersionV6
      ⟨2, 0⟩ ⟨0, 1, 100, 0, 20⟩ = false ∧
    meetsSecurityFloor128Johnson extensionDegreeV6 protocolVersionV6
      ⟨2, 0⟩ ⟨0, 1, 100, 0, 20⟩ = false := by
  decide

theorem v6_128_rejects_high_blowup_4_55_0 :
    meetsSecurityFloor128Ud extensionDegreeV6 protocolVersionV6
      ⟨4, 0⟩ ⟨0, 1, 55, 0, 0⟩ = false ∧
    meetsSecurityFloor128Johnson extensionDegreeV6 protocolVersionV6
      ⟨4, 0⟩ ⟨0, 1, 55, 0, 0⟩ = false := by
  decide

/-! ## Release `0.5` Endpoint 1 Outer FRI Profiles (`crates/stark-shrinker/src/params.rs`)

Mirrors ALL THREE shipped transparent Endpoint 1 (`--stark-128`, 8-ary `maxLogArity = 3`,
`logFinalPolyLen = 8`, `logBlowup = 4`, `capHeight = 0`) `OuterFriParams` profiles
(`stark_shrinker::params`, the Aiur v3 shrinker's `AIUR_*_PARAMS`) and the Stage-1 pinning
flag of the pinned Endpoint 1 outer form (`ep1Stage1PinningV6 = 1`). The shipped Aiur v3
shrinker writes its outer proof as one unpinned shard (verified by CertiFRI's compact
verifiers); the pinned form this flag describes is read only by
`Ix.Cert.MultiStark.Ep1PureVerifier`.
Verified against Rust by `crates/stark-shrinker/tests/param_mirror.rs` and bridged to
`Cryptix.CertiFRI.FriParams` by `rfl` in `Ix/Cert/Security/ParamBridge.lean`.
Anonymous constructor syntax `⟨...⟩` is used intentionally so `aiur`'s `lean_mirror_matches`
continues to see unique `field := value` assignments for `defaultCommitmentParameters` and
`defaultFriParameters`. -/

/-- Stage-1 pinning flag of the pinned transparent Endpoint 1 Protocol `v6` outer form
(`1` = enabled, matching `stark_key::security::STAGE_1_PINNING_V6`). The shipped Aiur v3
shrinker does not use this form yet: its outer proof is one unpinned shard. -/
def ep1Stage1PinningV6 : Nat := 1

/-- Shipped Endpoint 1 `balanced` (`OuterFriParams::COMPACT_400KB_BALANCED` /
`AIUR_DEFAULT_PARAMS`) commitment parameters (`logBlowup = 4, capHeight = 0`). -/
def ep1BalancedCommitmentParameters : CommitmentParameters := ⟨4, 0⟩

/-- Shipped Endpoint 1 `balanced` (`OuterFriParams::COMPACT_400KB_BALANCED` /
`AIUR_DEFAULT_PARAMS`) FRI parameters
(`logFinalPolyLen = 8, maxLogArity = 3, numQueries = 58, commitPow = 0, queryPow = 28`). -/
def ep1BalancedFriParameters : FriParameters := ⟨8, 3, 58, 0, 28⟩

/-- Shipped Endpoint 1 `fast` (`OuterFriParams::COMPACT_400KB_FAST` /
`AIUR_FAST_PARAMS`) commitment parameters (`logBlowup = 4, capHeight = 0`). -/
def ep1FastCommitmentParameters : CommitmentParameters := ⟨4, 0⟩

/-- Shipped Endpoint 1 `fast` (`OuterFriParams::COMPACT_400KB_FAST` /
`AIUR_FAST_PARAMS`) FRI parameters
(`logFinalPolyLen = 8, maxLogArity = 3, numQueries = 62, commitPow = 0, queryPow = 24`). -/
def ep1FastFriParameters : FriParameters := ⟨8, 3, 62, 0, 24⟩

/-- Shipped Endpoint 1 `compact` (`OuterFriParams::ULTRA_COMPACT_400KB_ZK` /
`AIUR_COMPACT_PARAMS`) commitment parameters (`logBlowup = 4, capHeight = 0`). -/
def ep1CompactCommitmentParameters : CommitmentParameters := ⟨4, 0⟩

/-- Shipped Endpoint 1 `compact` (`OuterFriParams::ULTRA_COMPACT_400KB_ZK` /
`AIUR_COMPACT_PARAMS`) FRI parameters
(`logFinalPolyLen = 8, maxLogArity = 3, numQueries = 55, commitPow = 0, queryPow = 30`). -/
def ep1CompactFriParameters : FriParameters := ⟨8, 3, 55, 0, 30⟩

/-- Shipped Endpoint 1 blowup-32 (`lb=5`) `balanced-lb5`
(`OuterFriParams::COMPACT_400KB_BALANCED_LB5` / `AIUR_LB5_DEFAULT_PARAMS`) commitment parameters
(`logBlowup = 5, capHeight = 0`). -/
def ep1BalancedLb5CommitmentParameters : CommitmentParameters := ⟨5, 0⟩

/-- Shipped Endpoint 1 blowup-32 (`lb=5`) `balanced-lb5`
(`OuterFriParams::COMPACT_400KB_BALANCED_LB5` / `AIUR_LB5_DEFAULT_PARAMS`) FRI parameters
(`logFinalPolyLen = 8, maxLogArity = 3, numQueries = 45, commitPow = 0, queryPow = 28`). -/
def ep1BalancedLb5FriParameters : FriParameters := ⟨8, 3, 45, 0, 28⟩

/-- Shipped Endpoint 1 blowup-32 (`lb=5`) `fast-lb5`
(`OuterFriParams::COMPACT_400KB_FAST_LB5` / `AIUR_LB5_FAST_PARAMS`) commitment parameters
(`logBlowup = 5, capHeight = 0`). -/
def ep1FastLb5CommitmentParameters : CommitmentParameters := ⟨5, 0⟩

/-- Shipped Endpoint 1 blowup-32 (`lb=5`) `fast-lb5`
(`OuterFriParams::COMPACT_400KB_FAST_LB5` / `AIUR_LB5_FAST_PARAMS`) FRI parameters
(`logFinalPolyLen = 8, maxLogArity = 3, numQueries = 47, commitPow = 0, queryPow = 24`). -/
def ep1FastLb5FriParameters : FriParameters := ⟨8, 3, 47, 0, 24⟩

/-- Shipped Endpoint 1 blowup-32 (`lb=5`) `compact-lb5`
(`OuterFriParams::ULTRA_COMPACT_400KB_ZK_LB5` / `AIUR_LB5_COMPACT_PARAMS`) commitment parameters
(`logBlowup = 5, capHeight = 0`). -/
def ep1CompactLb5CommitmentParameters : CommitmentParameters := ⟨5, 0⟩

/-- Shipped Endpoint 1 blowup-32 (`lb=5`) `compact-lb5`
(`OuterFriParams::ULTRA_COMPACT_400KB_ZK_LB5` / `AIUR_LB5_COMPACT_PARAMS`) FRI parameters
(`logFinalPolyLen = 8, maxLogArity = 3, numQueries = 44, commitPow = 0, queryPow = 30`). -/
def ep1CompactLb5FriParameters : FriParameters := ⟨8, 3, 44, 0, 30⟩

/-- Minimum provable unique-decoding query-phase soundness in bits for CertiFRI's proved
terminal unpinned `logBlowup = 5` Endpoint 1 8-ary presets (`stark_key::security::MIN_EP1_LB5_UD_BITS`). -/
def minEp1Lb5UdBits : Nat := 68

theorem ep1Stage1PinningV6_eq : ep1Stage1PinningV6 = stage1PinningV6 := by
  decide

/-- Whether an Endpoint 1 multi-arity outer FRI profile meets the Release `0.5`
query-phase security floors (`capHeight = 0`, `logFinalPolyLen = 8`, `maxLogArity = 3`,
`logBlowup = 4`, PoW ceiling `32`, `≥ 220` conjectured, `≥ 80` provable UD, `≥ 128` Johnson). -/
def meetsEp1SecurityFloor (commitment : CommitmentParameters) (fri : FriParameters) : Bool :=
  commitment.capHeight == 0 &&
    commitment.logBlowup == 4 &&
    fri.logFinalPolyLen == 8 &&
    fri.maxLogArity == 3 &&
    0 < fri.numQueries &&
    fri.commitProofOfWorkBits ≤ maxProofOfWorkBits &&
    fri.queryProofOfWorkBits ≤ maxProofOfWorkBits &&
    minConjecturedSecurityBits ≤ conjecturedSecurityBits commitment fri &&
    (match provableUdMillibits commitment fri with
      | some udMb => minProvableUdBits * 1000 ≤ udMb
      | none => false) &&
    minJohnsonBits * 1000 ≤ johnsonMillibits commitment fri

theorem ep1_profiles_meet_security_floor :
    meetsEp1SecurityFloor ep1BalancedCommitmentParameters ep1BalancedFriParameters = true ∧
    meetsEp1SecurityFloor ep1FastCommitmentParameters ep1FastFriParameters = true ∧
    meetsEp1SecurityFloor ep1CompactCommitmentParameters ep1CompactFriParameters = true := by
  decide

/-- Whether a terminal unpinned `logBlowup = 5` Endpoint 1 8-ary outer FRI profile meets the
`lb = 5` query-phase security floor (`capHeight = 0`, `logBlowup = 5`, `logFinalPolyLen = 8`,
`maxLogArity = 3`, PoW ceiling `32`, `≥ 220` conjectured, `≥ 68` provable UD, `≥ 128` Johnson). -/
def meetsEp1Lb5SecurityFloor (commitment : CommitmentParameters) (fri : FriParameters) : Bool :=
  commitment.capHeight == 0 &&
    commitment.logBlowup == 5 &&
    fri.logFinalPolyLen == 8 &&
    fri.maxLogArity == 3 &&
    0 < fri.numQueries &&
    fri.commitProofOfWorkBits ≤ maxProofOfWorkBits &&
    fri.queryProofOfWorkBits ≤ maxProofOfWorkBits &&
    minConjecturedSecurityBits ≤ conjecturedSecurityBits commitment fri &&
    (match provableUdMillibits commitment fri with
      | some udMb => minEp1Lb5UdBits * 1000 ≤ udMb
      | none => false) &&
    minJohnsonBits * 1000 ≤ johnsonMillibits commitment fri

theorem ep1_lb5_profiles_meet_security_floor :
    meetsEp1Lb5SecurityFloor ep1BalancedLb5CommitmentParameters ep1BalancedLb5FriParameters = true ∧
    meetsEp1Lb5SecurityFloor ep1FastLb5CommitmentParameters ep1FastLb5FriParameters = true ∧
    meetsEp1Lb5SecurityFloor ep1CompactLb5CommitmentParameters ep1CompactLb5FriParameters = true := by
  decide

/-! ## The proved presets

`meetsSecurityFloor` and `meetsEp1SecurityFloor` are heuristic floors: they admit parameter
sets no soundness theorem covers (for example `log_blowup = 2` with 114 queries, or
`log_blowup = 3` with 78). The presets below are the parameter sets the pinned soundness
theorems are stated for, and every runtime key floor requires one of them as well
(`stark_key::security::check_proved_preset`, the in-circuit `StarkVerifier::verify_shard`,
`Aggregation::aggr_assert_security_envelope`, `FixedIxvmKey::verify_shard_fixed`,
`Ix.Cert.MultiStark.Pinned.keyFloorOk`, `PinnedVerifier.checkParamsFloor`,
`StarkKey.checkSecurityFloor`).

* Inner binary keys: `log_blowup = 2`, at least `128` queries, query proof of work `20`
  (commit proof of work at most `32`), `cap_height = 0`, `log_final_poly_len = 0`,
  `max_log_arity = 1`: CertiFRI `friOk .binary` (`KeyChecks.lean`), the preset of
  `verifyBytesPinned_soundness_v6_569_keyed_checked` (Samuel's 124-bit statements,
  `Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_*`, hypotheses `hbl`, `hqn`,
  `hqpow`) and of `verifyBytesPinned_soundness_v6_553_keyed_133` (`Ix.Cert.Security`,
  `InnerV6ShapeBounds.{hlogBlowup, hnumQueries, hqueryPow}`).
* Endpoint 1 8-ary keys:
  - **Terminal unpinned one-shard hops (`meetsEp1UnpinnedProvedPreset` / `meetsEp1ProvedPreset`):**
    all three shipped profiles (`compact400KBBalanced` `L = 8`, `compact400KBFast` `L = 8`,
    `ultraCompact400KBZk` `L = 10`; `Ix.Cert.Security.ParamBridge.ep1*_toCertiFriParams_eq`).
  - **Stage-1 pinned keys (`meetsEp1PinnedProvedPreset`, `Cryptix.CertiFRI.Stark.Preset.pinned = true`):**
    ONLY `compact400KBBalanced` `(4, 8, 3, 58, 0, 28)` (`L = 8`, `C(8,2) = 28`) and
    `ultraCompact400KBZk` `(4, 8, 3, 55, 0, 30)` (`L = 10`, `C(10,2) = 45`). Explicitly
    excludes `compact400KBFast` `(4, 8, 3, 62, 0, 24)` (`Preset.pinned .fast = false`),
    matching Rust `stark_key::security::EP1_PINNED_PRESETS`. -/

/-- The inner binary preset of the pinned soundness theorems (`L = 5`, `C(5,2) = 10`). -/
def meetsInnerProvedPreset (commitment : CommitmentParameters) (fri : FriParameters) : Bool :=
  commitment.capHeight == 0 &&
    fri.logFinalPolyLen == 0 &&
    fri.maxLogArity == 1 &&
    commitment.logBlowup == 2 &&
    128 ≤ fri.numQueries &&
    fri.commitProofOfWorkBits ≤ maxProofOfWorkBits &&
    fri.queryProofOfWorkBits == 20

/-- One Endpoint 1 profile, exactly. -/
def isEp1Profile (pc : CommitmentParameters) (pf : FriParameters)
    (commitment : CommitmentParameters) (fri : FriParameters) : Bool :=
  commitment.logBlowup == pc.logBlowup && commitment.capHeight == pc.capHeight &&
    fri.logFinalPolyLen == pf.logFinalPolyLen && fri.maxLogArity == pf.maxLogArity &&
    fri.numQueries == pf.numQueries &&
    fri.commitProofOfWorkBits == pf.commitProofOfWorkBits &&
    fri.queryProofOfWorkBits == pf.queryProofOfWorkBits

/-- The Endpoint 1 presets for **terminal unpinned** one-shard outer hops: all six shipped
profiles (`balanced` `L=8`, `fast` `L=8`, `compact`/`ultraZk` `L=10` at `lb=4`, and
`balanced-lb5` `L=12`, `fast-lb5` `L=12`, `compact-lb5`/`ultraZkLb5` `L=13` at `lb=5`),
matching Rust `stark_key::security::EP1_UNPINNED_PRESETS`. -/
def meetsEp1UnpinnedProvedPreset (commitment : CommitmentParameters) (fri : FriParameters) : Bool :=
  isEp1Profile ep1BalancedCommitmentParameters ep1BalancedFriParameters commitment fri ||
    isEp1Profile ep1FastCommitmentParameters ep1FastFriParameters commitment fri ||
    isEp1Profile ep1CompactCommitmentParameters ep1CompactFriParameters commitment fri ||
    isEp1Profile ep1BalancedLb5CommitmentParameters ep1BalancedLb5FriParameters commitment fri ||
    isEp1Profile ep1FastLb5CommitmentParameters ep1FastLb5FriParameters commitment fri ||
    isEp1Profile ep1CompactLb5CommitmentParameters ep1CompactLb5FriParameters commitment fri

/-- The Endpoint 1 presets for **stage-1 pinned** keys (`Cryptix.CertiFRI.Stark.Preset.pinned = true`),
matching Rust `stark_key::security::EP1_PINNED_PRESETS`: ONLY `balanced` `(4, 8, 3, 58, 0, 28)`
(`L = 8`) and `compact`/`ultraZk` `(4, 8, 3, 55, 0, 30)` (`L = 10`). Explicitly rejects
`ep1Fast` `(4, 8, 3, 62, 0, 24)` (`Preset.pinned .fast = false`). -/
def meetsEp1PinnedProvedPreset (commitment : CommitmentParameters) (fri : FriParameters) : Bool :=
  isEp1Profile ep1BalancedCommitmentParameters ep1BalancedFriParameters commitment fri ||
    isEp1Profile ep1CompactCommitmentParameters ep1CompactFriParameters commitment fri

/-- The Endpoint 1 presets for unpinned terminal hops (alias of `meetsEp1UnpinnedProvedPreset`,
preserved for `OuterCompact` compatibility). For stage-1 pinned keys use
`meetsEp1PinnedProvedPreset`. -/
def meetsEp1ProvedPreset (commitment : CommitmentParameters) (fri : FriParameters) : Bool :=
  meetsEp1UnpinnedProvedPreset commitment fri

/-- A parameter set covered by a CertiFRI **stage-1 pinned** soundness theorem
(`Cryptix.CertiFRI.Stark.Preset.pinned = true`): inner binary (`L = 5`) or pinned Endpoint 1
(`balanced` `L = 8`, `compact`/`ultraZk` `L = 10`). Explicitly rejects pinned `ep1Fast`. -/
def meetsPinnedProvedPreset (commitment : CommitmentParameters) (fri : FriParameters) : Bool :=
  meetsInnerProvedPreset commitment fri || meetsEp1PinnedProvedPreset commitment fri

/-- Exact CertiFRI Johnson list bound `L` (`Cryptix.CertiFRI.Stark.Preset.listBound`) for a **stage-1
pinned** Protocol `v6` parameter set (`stage_1_pinning = 1`), matching Rust
`stark_key::admission::list_size_for_params(..., true)`:
- inner binary proved preset (`lb = 2, lfp = 0, mla = 1, q ≥ 128, cpow ≤ 32, qpow = 20`) → `some 5`;
- Endpoint 1 `balanced` `(4, 8, 3, 58, 0, 28)` → `some 8`;
- Endpoint 1 `compact`/`ultraZk` `(4, 8, 3, 55, 0, 30)` → `some 10`;
- everything else (including `ep1Fast` `(4, 8, 3, 62, 0, 24)`) → `none`. -/
def pinnedListSize? (commitment : CommitmentParameters) (fri : FriParameters) : Option Nat :=
  if meetsInnerProvedPreset commitment fri then some 5
  else if isEp1Profile ep1BalancedCommitmentParameters ep1BalancedFriParameters commitment fri then some 8
  else if isEp1Profile ep1CompactCommitmentParameters ep1CompactFriParameters commitment fri then some 10
  else none

/-- A parameter set some proved preset (inner pinned or unpinned Endpoint 1) covers. For
stage-1 pinned keys, use `meetsPinnedProvedPreset` (which rejects `ep1Fast`). -/
def meetsProvedPreset (commitment : CommitmentParameters) (fri : FriParameters) : Bool :=
  meetsInnerProvedPreset commitment fri || meetsEp1ProvedPreset commitment fri

theorem default_meets_inner_proved_preset :
    meetsInnerProvedPreset defaultCommitmentParameters defaultFriParameters = true := by
  decide

theorem ep1_profiles_meet_proved_preset :
    meetsEp1ProvedPreset ep1BalancedCommitmentParameters ep1BalancedFriParameters = true ∧
    meetsEp1ProvedPreset ep1FastCommitmentParameters ep1FastFriParameters = true ∧
    meetsEp1ProvedPreset ep1CompactCommitmentParameters ep1CompactFriParameters = true ∧
    meetsEp1ProvedPreset ep1BalancedLb5CommitmentParameters ep1BalancedLb5FriParameters = true ∧
    meetsEp1ProvedPreset ep1FastLb5CommitmentParameters ep1FastLb5FriParameters = true ∧
    meetsEp1ProvedPreset ep1CompactLb5CommitmentParameters ep1CompactLb5FriParameters = true := by
  decide

theorem ep1_pinned_preset_split :
    meetsEp1PinnedProvedPreset ep1BalancedCommitmentParameters ep1BalancedFriParameters = true ∧
    meetsEp1PinnedProvedPreset ep1CompactCommitmentParameters ep1CompactFriParameters = true ∧
    meetsEp1PinnedProvedPreset ep1FastCommitmentParameters ep1FastFriParameters = false ∧
    meetsEp1UnpinnedProvedPreset ep1FastCommitmentParameters ep1FastFriParameters = true ∧
    meetsEp1PinnedProvedPreset ep1BalancedLb5CommitmentParameters ep1BalancedLb5FriParameters = false ∧
    meetsEp1PinnedProvedPreset ep1FastLb5CommitmentParameters ep1FastLb5FriParameters = false ∧
    meetsEp1PinnedProvedPreset ep1CompactLb5CommitmentParameters ep1CompactLb5FriParameters = false := by
  decide

theorem pinned_list_size_presets :
    pinnedListSize? defaultCommitmentParameters defaultFriParameters = some 5 ∧
    pinnedListSize? ep1BalancedCommitmentParameters ep1BalancedFriParameters = some 8 ∧
    pinnedListSize? ep1CompactCommitmentParameters ep1CompactFriParameters = some 10 ∧
    pinnedListSize? ep1FastCommitmentParameters ep1FastFriParameters = none := by
  decide

/-- The review's example (M-2): `(2, 114, 0, 20)` passes the heuristic floor, not the preset. -/
theorem inner_floor_admits_114_preset_rejects :
    meetsSecurityFloor ⟨2, 0⟩ ⟨0, 1, 114, 0, 20⟩ = true ∧
      meetsInnerProvedPreset ⟨2, 0⟩ ⟨0, 1, 114, 0, 20⟩ = false := by
  decide

/-- `(3, 78, 0, 20)` and `(1, 282, 0, 0)` pass the heuristic floor, not the preset. -/
theorem inner_floor_admits_off_preset_rejects :
    meetsSecurityFloor ⟨3, 0⟩ ⟨0, 1, 78, 0, 20⟩ = true ∧
      meetsInnerProvedPreset ⟨3, 0⟩ ⟨0, 1, 78, 0, 20⟩ = false ∧
    meetsSecurityFloor ⟨1, 0⟩ ⟨0, 1, 282, 0, 0⟩ = true ∧
      meetsInnerProvedPreset ⟨1, 0⟩ ⟨0, 1, 282, 0, 0⟩ = false := by
  decide

/-- A different query proof of work, even a larger one, is outside the preset (the theorems
fix it at `20`). -/
theorem inner_preset_rejects_other_query_pow :
    meetsInnerProvedPreset ⟨2, 0⟩ ⟨0, 1, 128, 0, 28⟩ = false := by
  decide

/-- More queries than an Endpoint 1 profile fixes is outside the preset. -/
theorem ep1_preset_rejects_other_queries :
    meetsEp1ProvedPreset ⟨4, 0⟩ ⟨8, 3, 59, 0, 28⟩ = false := by
  decide

/-! ## Protocol `v7` / `v7-zk` 128-bit Post-Quantum QROM-Q1 Security Profile

Mirrors `stark_key::security::{EXTENSION_DEGREE_V7, PROTOCOL_VERSION_V7,
DIGEST_BYTES_BLAKE2B512, MIN_QROM_Q1_PQ_BITS, MIN_V7_RBR_BITS,
V7_INNER_*, V7_EP1_*, check_v7_pq_128}`:
- Base field: Goldilocks `p = 2^64 - 2^32 + 1`
- Extension field: `Goldilocks^5 = Fp[X] / (X^5 - 3)` (`≈ 320` bits)
- Hash / Merkle / Transcript: RFC 7693 `BLAKE2b-512` (512-bit state, 64B digests)
- Multi-shard LogUp: mandatory Stage-1 pinning (`stage1Pinning = true`)
- Target: 128-bit PQ in unbounded-depth QROM (Model Q1) even at conservative
  CMS19 constants `C1 = 32, C2 = 128` (`E_rbr ≥ 261` bits). -/

/-- Extension field degree for Protocol `v7` / `v7-zk` (`Goldilocks^5`, `p^5 ≈ 2^320`). -/
def extensionDegreeV7 : Nat := 5

/-- Protocol version tag for Protocol `v7` (`Goldilocks^5` + `BLAKE2b-512`). -/
def protocolVersionV7 : Nat := 7

/-- Digest width in bytes for RFC 7693 `BLAKE2b-512` (`64` bytes = 512 bits). -/
def digestBytesBlake2b512 : Nat := 64

/-- Target 128-bit Post-Quantum security level in unbounded-depth QROM (Model Q1). -/
def minQromQ1PqBits : Nat := 128

/-- Minimum round-by-round soundness exponent `E_rbr` (bits) clearing 128-bit QROM-Q1
even at conservative CMS19 constants `C1 = 32, C2 = 128`. -/
def minV7RbrBits : Nat := 261

/-- Canonical Protocol `v7` inner-layer commitment parameters (`logBlowup = 3, capHeight = 0`). -/
def defaultV7InnerCommitmentParameters : CommitmentParameters := ⟨3, 0⟩

/-- Canonical Protocol `v7` inner-layer FRI parameters (`lb=3, mla=4, lfp=8, q=187, qpow=28`, contractive 16-ary, `≤ 4,096` shards). -/
def defaultV7InnerFriParameters : FriParameters := ⟨8, 4, 187, 0, 28⟩

/-- Canonical Protocol `v7` inner-layer contractive 8-ary FRI parameters (`lb=3, mla=3, lfp=8, q=187, qpow=28`, `≤ 4,096` shards). -/
def defaultV7InnerHighArityFriParameters : FriParameters := ⟨8, 3, 187, 0, 28⟩

/-- Canonical Protocol `v7` inner-layer contractive 16-ary FRI parameters (`lb=3, mla=4, lfp=8, q=187, qpow=28`, `≤ 4,096` shards). -/
def defaultV7InnerArity16FriParameters : FriParameters := ⟨8, 4, 187, 0, 28⟩

/-- Canonical Protocol `v7` Endpoint 1 commitment parameters (`logBlowup = 4, capHeight = 0`). -/
def defaultV7Ep1CommitmentParameters : CommitmentParameters := ⟨4, 0⟩

/-- Canonical Protocol `v7` Endpoint 1 FRI parameters (`lb=4, q=136, qpow=28`, 8-ary, `lfp=8`, 1-shard). -/
def defaultV7Ep1FriParameters : FriParameters := ⟨8, 3, 136, 0, 28⟩

/-- Canonical Protocol `v7` inner-layer `lb=4` FRI parameters (`lb=4, mla=4, lfp=8, q=142, qpow=28`, contractive 16-ary, `≤ 4,096` shards). -/
def defaultV7InnerLb4FriParameters : FriParameters := ⟨8, 4, 142, 0, 28⟩

/-- Explicit per-`logBlowup` minimum FRI query count for CertiFRI's proved Protocol `v7` / `v7-zk`
128-bit QROM-Q1 `CDHZ25` presets (`stark_key::security::min_queries_for_log_blowup_v7_pq`):
- `logBlowup = 3` (inner contractive `mla ∈ {3, 4}, lfp = 8`, `qpow = 28`, `≤ 4,096` shards): `187` queries;
- `logBlowup = 4` (Endpoint 1 8-ary `mla = 3, lfp = 8`, `qpow = 28`, 1-shard): `136` queries (inner contractive `lb=4`, `mla ∈ {3, 4}, lfp = 8`, `≤ 4,096` shards: `142`). -/
def minQueriesForLogBlowupV7Pq : Nat → Option Nat
  | 3 => some 187
  | 4 => some 136
  | _ => none

/-- Accept exactly CertiFRI's proved contractive Protocol `v7` / `v7-zk` 128-bit QROM-Q1 `CDHZ25`
presets (`stark_key::security::check_v7_proved_preset` and `Ix.Cert.V7.meetsCdhz25Floor`, rejecting
retired non-contractive binary `maxLogArity = 1` fail-closed):
- **Inner (`logBlowup = 3`, `≤ 4,096` shards):** `capHeight = 0`, `logFinalPolyLen = 8`,
  `maxLogArity ∈ {3, 4}`, `numQueries ≥ 187`, `commitProofOfWorkBits = 0`, `queryProofOfWorkBits = 28`.
- **Inner (`logBlowup = 4`, `≤ 4,096` shards):** `capHeight = 0`, `logFinalPolyLen = 8`,
  `maxLogArity ∈ {3, 4}`, `numQueries ≥ 142`, `commitProofOfWorkBits = 0`, `queryProofOfWorkBits = 28`.
- **Endpoint 1 (`logBlowup = 4`, 1-shard):** `capHeight = 0`, `logFinalPolyLen = 8`,
  `maxLogArity = 3`, `numQueries = 136`, `commitProofOfWorkBits = 0`, `queryProofOfWorkBits = 28`. -/
def meetsV7ProvedPreset (commitment : CommitmentParameters) (fri : FriParameters) : Bool :=
  commitment.capHeight == 0 &&
    fri.commitProofOfWorkBits == 0 &&
    fri.queryProofOfWorkBits == 28 &&
    match commitment.logBlowup with
    | 3 =>
      fri.logFinalPolyLen == 8 &&
        (fri.maxLogArity == 3 || fri.maxLogArity == 4) &&
        187 ≤ fri.numQueries
    | 4 =>
      (fri.logFinalPolyLen == 8 &&
        (fri.maxLogArity == 3 || fri.maxLogArity == 4) &&
        142 ≤ fri.numQueries) ||
      (fri.logFinalPolyLen == 8 &&
        fri.maxLogArity == 3 &&
        fri.numQueries == 136)
    | _ => false

/-- Whether `(extensionDegree, protocolVersion, digestBytes, stage1Pinning, commitment, fri)`
meets the Protocol `v7` / `v7-zk` 128-bit QROM-Q1 floor (`stark_key::security::check_v7_pq_128`),
gated to `extensionDegree == 5` (`Goldilocks^5`) and CertiFRI's proved presets
(`meetsV7ProvedPreset`). -/
def meetsSecurityFloorV7Pq128 (extensionDegree protocolVersion digestBytes : Nat)
    (stage1Pinning : Bool) (maxLogArity maxLogFinalPolyLen : Nat)
    (commitment : CommitmentParameters) (fri : FriParameters) : Bool :=
  extensionDegree == extensionDegreeV7 &&
    protocolVersionV7 ≤ protocolVersion &&
    digestBytesBlake2b512 ≤ digestBytes &&
    stage1Pinning &&
    commitment.capHeight == 0 &&
    fri.logFinalPolyLen ≤ maxLogFinalPolyLen &&
    1 ≤ fri.maxLogArity && fri.maxLogArity ≤ maxLogArity &&
    fri.commitProofOfWorkBits == 0 &&
    fri.queryProofOfWorkBits ≤ maxProofOfWorkBits &&
    (match minQueriesForLogBlowupV7Pq commitment.logBlowup with
      | some minQ => minQ ≤ fri.numQueries
      | none => false) &&
    minV7RbrBits * 1000 ≤ johnsonMillibits commitment fri &&
    meetsV7ProvedPreset commitment fri

theorem v7_inner_meets_128_pq :
    meetsSecurityFloorV7Pq128 extensionDegreeV7 protocolVersionV7 digestBytesBlake2b512
      true 4 8 defaultV7InnerCommitmentParameters defaultV7InnerFriParameters = true := by
  decide

theorem v7_inner_high_arity_meets_128_pq :
    meetsSecurityFloorV7Pq128 extensionDegreeV7 protocolVersionV7 digestBytesBlake2b512
      true 3 8 defaultV7InnerCommitmentParameters defaultV7InnerHighArityFriParameters = true := by
  decide

theorem v7_inner_arity16_meets_128_pq :
    meetsSecurityFloorV7Pq128 extensionDegreeV7 protocolVersionV7 digestBytesBlake2b512
      true 4 8 defaultV7InnerCommitmentParameters defaultV7InnerArity16FriParameters = true := by
  decide

theorem v7_ep1_meets_128_pq :
    meetsSecurityFloorV7Pq128 extensionDegreeV7 protocolVersionV7 digestBytesBlake2b512
      true 3 8 defaultV7Ep1CommitmentParameters defaultV7Ep1FriParameters = true := by
  decide

theorem v7_pq_rejects_v6_fp3 :
    meetsSecurityFloorV7Pq128 extensionDegreeV6 protocolVersionV7 digestBytesBlake2b512
      true 4 8 defaultV7InnerCommitmentParameters defaultV7InnerFriParameters = false := by
  decide

theorem v7_pq_rejects_blake3_32b :
    meetsSecurityFloorV7Pq128 extensionDegreeV7 protocolVersionV7 32
      true 4 8 defaultV7InnerCommitmentParameters defaultV7InnerFriParameters = false := by
  decide

theorem v7_pq_rejects_unpinned :
    meetsSecurityFloorV7Pq128 extensionDegreeV7 protocolVersionV7 digestBytesBlake2b512
      false 4 8 defaultV7InnerCommitmentParameters defaultV7InnerFriParameters = false := by
  decide

theorem v7_inner_lb4_meets_128_pq :
    meetsSecurityFloorV7Pq128 extensionDegreeV7 protocolVersionV7 digestBytesBlake2b512
      true 4 8 defaultV7Ep1CommitmentParameters defaultV7InnerLb4FriParameters = true := by
  decide

/-- Retired binary `mla = 1, lfp = 0` presets are rejected fail-closed (matching `Ix.Cert.V7.meetsCdhz25Floor`). -/
theorem v7_pq_rejects_retired_mla1 :
    meetsSecurityFloorV7Pq128 extensionDegreeV7 protocolVersionV7 digestBytesBlake2b512
      true 4 8 ⟨3, 0⟩ ⟨0, 1, 187, 0, 28⟩ = false ∧
    meetsSecurityFloorV7Pq128 extensionDegreeV7 protocolVersionV7 digestBytesBlake2b512
      true 4 8 ⟨4, 0⟩ ⟨0, 1, 142, 0, 28⟩ = false ∧
    meetsV7ProvedPreset ⟨3, 0⟩ ⟨0, 1, 187, 0, 28⟩ = false ∧
    meetsV7ProvedPreset ⟨4, 0⟩ ⟨0, 1, 142, 0, 28⟩ = false := by
  decide

/-- Finding 15C & CDHZ25 negative controls: off-preset, pre-CDHZ25, and pre-union-bound
(`185`/`140`) tuples are rejected. -/
theorem v7_pq_rejects_off_preset_bypasses :
    meetsSecurityFloorV7Pq128 extensionDegreeV7 protocolVersionV7 digestBytesBlake2b512
      true 4 8 ⟨3, 0⟩ ⟨8, 4, 158, 0, 32⟩ = false ∧
    meetsSecurityFloorV7Pq128 extensionDegreeV7 protocolVersionV7 digestBytesBlake2b512
      true 3 8 ⟨4, 0⟩ ⟨8, 3, 118, 0, 32⟩ = false ∧
    meetsSecurityFloorV7Pq128 extensionDegreeV7 protocolVersionV7 digestBytesBlake2b512
      true 3 0 ⟨3, 0⟩ ⟨0, 3, 187, 0, 28⟩ = false ∧
    meetsSecurityFloorV7Pq128 extensionDegreeV7 protocolVersionV7 digestBytesBlake2b512
      true 3 8 ⟨4, 0⟩ ⟨0, 3, 136, 0, 28⟩ = false ∧
    meetsSecurityFloorV7Pq128 extensionDegreeV7 protocolVersionV7 digestBytesBlake2b512
      true 4 8 ⟨3, 0⟩ ⟨8, 4, 174, 0, 28⟩ = false ∧
    meetsSecurityFloorV7Pq128 extensionDegreeV7 protocolVersionV7 digestBytesBlake2b512
      true 4 8 ⟨3, 0⟩ ⟨8, 4, 185, 0, 28⟩ = false ∧
    meetsSecurityFloorV7Pq128 extensionDegreeV7 protocolVersionV7 digestBytesBlake2b512
      true 4 8 ⟨4, 0⟩ ⟨8, 4, 140, 0, 28⟩ = false ∧
    meetsSecurityFloorV7Pq128 extensionDegreeV7 protocolVersionV7 digestBytesBlake2b512
      true 3 8 ⟨4, 0⟩ ⟨8, 3, 130, 0, 28⟩ = false := by
  decide

/-- `P1-2.3` strict Lean↔Rust parity controls: rejects `extDegree = 6` (`Fp^6`),
nonzero `commitProofOfWorkBits` on inner `lb = 3`/`lb = 4`, and EP-1 `q ≠ 136`. -/
theorem v7_pq_rejects_cpow_and_fp6 :
    meetsSecurityFloorV7Pq128 6 protocolVersionV7 digestBytesBlake2b512
      true 4 8 defaultV7InnerCommitmentParameters defaultV7InnerFriParameters = false ∧
    meetsSecurityFloorV7Pq128 extensionDegreeV7 protocolVersionV7 digestBytesBlake2b512
      true 4 8 ⟨3, 0⟩ ⟨8, 4, 187, 1, 28⟩ = false ∧
    meetsSecurityFloorV7Pq128 extensionDegreeV7 protocolVersionV7 digestBytesBlake2b512
      true 4 8 ⟨3, 0⟩ ⟨8, 4, 190, 16, 28⟩ = false ∧
    meetsSecurityFloorV7Pq128 extensionDegreeV7 protocolVersionV7 digestBytesBlake2b512
      true 4 8 ⟨4, 0⟩ ⟨8, 4, 142, 1, 28⟩ = false ∧
    meetsSecurityFloorV7Pq128 extensionDegreeV7 protocolVersionV7 digestBytesBlake2b512
      true 3 8 ⟨4, 0⟩ ⟨8, 3, 137, 0, 28⟩ = false := by
  decide

end Aiur

end
