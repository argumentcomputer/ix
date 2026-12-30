import Ix.Aiur.Parameters
import CryptixProofs.CertiFRI.P3.GoldilocksExt5
import CryptixProofs.CertiFRI.P3.GoldilocksExt5Model
import CryptixProofs.CertiFRI.P3.V7TranscriptSound
import CryptixProofs.CertiFRI.Qrom.BcsLiftInterface
import CryptixProofs.CertiFRI.Qrom.CompressedOracle
import CryptixProofs.CertiFRI.P3.GoldilocksExt5JohnsonPinned
import CryptixProofs.CertiFRI.P3.GoldilocksExt5JohnsonPinnedMulti

/-! # 128-Bit Post-Quantum (QROM-Q1) Protocol `v7` / `v7-zk` Security Audit Surface (`Ix.Cert.Security.Security128PqAudit`)

Mechanically pins (via `#guard_msgs` on `#print axioms`) the end-to-end **128-bit Post-Quantum**
conditional QROM (Model Q1) security theorems for **Protocol `v7` / `v7-zk`**, and discharges
every concrete system-size hypothesis (`hC`, `hZ`, `hβ`, `hγ`, `hpin`, `hdeg`, and LogUp integer
balance `< p`) on Ix's concrete production shapes (`ixvm-2p23` at 64 and 4,096 shards,
`aggr-2p22` at 16 shards, `rec-2p22` at 1 shard, and Endpoint 1 `ep1-v7-hop4` at 1 shard).

### Experimental Protocol `v7` / `v7-zk` Cryptographic Specification
- **Base field:** Goldilocks `Fp`, `p = 2^64 - 2^32 + 1` (2-adicity `32`).
- **Extension field:** `Goldilocks^5 = Fp[X] / (X^5 - 3)` (`|Fp5Model| = p^5 ≈ 2^320`,
  kernel-certified irreducible via Kummer criterion `Fp5Model.quinticBinomial_irreducible`).
- **Hash / Merkle / Transcript:** Pure RFC 7693 `BLAKE2b-512` (512-bit internal state,
  64-byte `[u64; 8]` digests `Cryptix.CertiFRI.P3.Digest64` with `Fintype.card Digest64 = 2^512`,
  16-byte `personal` domain separation across 15 pairwise-distinct domains).
- **Fiat–Shamir mode:** Chained-absorb + counter-mode squeeze (`Cryptix.CertiFRI.P3.V7.V7Challenger`),
  with kernel-proved message and 40-byte field serialization injectivity.
- **Multi-shard LogUp:** Mandatory **Stage-1 pinning** (`stage1Pinning = true`), closing
  Johnson-regime multi-shard integer LogUp balance without `L^(#circuits * S)` blowup.
- **FRI parameters (`CDHZ25` `≤ 4,096`-shard `+2`-bit multi-target union bound):**
  - **Inner layers (IxVM, Recursion, Aggregation):** `(lb=3, q=187, cpow=0, qpow=28,
    maxLogArity=1, logFinalPolyLen=0, capHeight=0)` (and `lb=4, q=142`), `θ = 401/1024`,
    `L = 10`, `ε_rbr ≤ (3/4) / 2^261` (monotonically strengthening the underlying
    `CryptixProofs.CertiFRI` theorem floor `q ≥ 174` for up to `4,096` shards).
  - **Endpoint 1 (`--stark-128` / `--stark-128-zk`, 1-shard):** `(lb=4, q=136, cpow=0, qpow=28,
    maxLogArity=3, logFinalPolyLen=8, capHeight=0)`, `θ = 287/1024`, `L = 14`,
    `ε_rbr ≤ (3/4) / 2^261` (monotonically strengthening `q ≥ 130`).

### Both QROM Formalization Tiers (Zero Custom Axioms)
1. **Tier 1 (`CryptixProofs.CertiFRI.Qrom.BcsLiftInterface`):** Parametric `QromBcsLiftingModel Digest64`
   clearing 128-bit QROM-Q1 (`forgeProb ≤ ((Q + Nv) / 2^128)^2` and `< 1` at `Q + Nv = 2^128`)
   even under conservative CMS19 constants `C1 = 32, C2 = 128` (and tighter DFMS22 `C1 = 8, C2 = 32`).
2. **Tier 2 (`CryptixProofs.CertiFRI.Qrom.CompressedOracle`):** Full **unconditional** Lean 4
   mechanization of Zhandry's compressed-oracle framework (`compressedOracle`, exact `4 * √ε`
   transition-norm bound from `Cryptix.CertiFRI.Oracle.FractionLE`, and `compressed_oracle_bcs_lift`
   constructing an unconditional `QromBcsLiftingModel` with `C1 = 16, C2 = 16`), directly
   composed with `GoldilocksExt5` Stage-1-pinned `RbrSound` (`qrom_soundness_v7_inner_128`,
   `qrom_soundness_v7_ep1_128`).

### Scope

The numeric bounds below require the stated shapes and query budgets. Applying
the compressed-oracle bound to a forgery requires `hForge`, a reduction from
the specified forgery event to a flip. The model theorem takes a lifting
model as an argument. Protocol v7 is outside the 0.5 release suite.

- These theorems apply to `CertiFRI`'s Lean `GoldilocksExt5` + `Digest64` Stage-1-pinned STARK
  verifiers under Zhandry's compressed-oracle QROM (and any CMS19-bounded `QromBcsLiftingModel`),
  and apply exclusively to the transparent STARK layers (Endpoints 2 & 3 KZG/pairings have 0 bits
  post-quantum security).
- Rust `multi-stark` / `aiur` / `stark-shrinker` execution parity and `Ix.Aiur.Parameters` parity
  are validated by differential tests (`lean_mirror_matches`, `v7_hints`, `v7_cpu` test suites),
  not mechanically extracted from the Rust compiler.
- Every theorem pinned below depends strictly on `[propext, Classical.choice, Quot.sound]` —
  zero `sorry`, zero `native_decide`, zero `bv_decide`, and zero custom axioms.
-/

namespace Ix.Cert.Security.Pq128

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Oracle

/-! ## 1. Protocol `v7` / `v7-zk` Parameter Profile Predicate & Constructive Negative Controls -/

/-- Protocol `v7` / `v7-zk` 128-bit QROM-Q1 parameter profile predicate mirroring
`Aiur.meetsSecurityFloorV7Pq128` and `stark_key::security::check_v7_pq_128`. -/
def Security128PqProfile (extensionDegree protocolVersion digestBytes : Nat)
    (stage1Pinning : Bool) (maxLogArity maxLogFinalPolyLen : Nat)
    (commitment : Aiur.CommitmentParameters) (fri : Aiur.FriParameters) : Prop :=
  Aiur.meetsSecurityFloorV7Pq128 extensionDegree protocolVersion digestBytes
    stage1Pinning maxLogArity maxLogFinalPolyLen commitment fri = true

/-- Canonical Protocol `v7` inner-layer `CDHZ25` parameters (`lb=3, q=187, qpow=28, mla=1, lfp=0`,
`≤ 4,096` shards) satisfy the 128-bit QROM-Q1 security profile. -/
theorem v7_inner_profile_ok :
    Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 1 0
      Aiur.defaultV7InnerCommitmentParameters Aiur.defaultV7InnerFriParameters :=
  Aiur.v7_inner_meets_128_pq

/-- Canonical Protocol `v7` inner-layer `lb=4` `CDHZ25` parameters (`lb=4, q=142, qpow=28,
mla=1, lfp=0`, `≤ 4,096` shards) satisfy the 128-bit QROM-Q1 security profile. -/
theorem v7_inner_lb4_4096_cdhz25_profile_ok :
    Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 1 0
      Aiur.defaultV7Ep1CommitmentParameters Aiur.defaultV7InnerLb4FriParameters :=
  Aiur.v7_inner_lb4_meets_128_pq

/-- Canonical Protocol `v7` Endpoint 1 `CDHZ25` parameters (`lb=4, q=136, qpow=28, mla=3, lfp=8`,
1-shard) satisfy the 128-bit QROM-Q1 security profile. -/
theorem v7_ep1_profile_ok :
    Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 3 8
      Aiur.defaultV7Ep1CommitmentParameters Aiur.defaultV7Ep1FriParameters :=
  Aiur.v7_ep1_meets_128_pq

/-- `CDHZ25` `≤ 4,096`-shard (`+2`-bit multi-target union bound) profile check:
all three locked profiles clear `Security128PqProfile`, and pre-union-bound inner counts
`q = 185` (`lb=3`) / `q = 140` (`lb=4`) as well as pre-retune `174`/`130` are rejected. -/
theorem v7_cdhz25_4096_profiles_and_rejections :
    Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 1 0
      Aiur.defaultV7InnerCommitmentParameters ⟨0, 1, 187, 0, 28⟩ ∧
    Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 1 0
      Aiur.defaultV7Ep1CommitmentParameters ⟨0, 1, 142, 0, 28⟩ ∧
    Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 3 8
      Aiur.defaultV7Ep1CommitmentParameters ⟨8, 3, 136, 0, 28⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 1 0
      Aiur.defaultV7InnerCommitmentParameters ⟨0, 1, 185, 0, 28⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 1 0
      Aiur.defaultV7Ep1CommitmentParameters ⟨0, 1, 140, 0, 28⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 1 0
      Aiur.defaultV7InnerCommitmentParameters ⟨0, 1, 174, 0, 28⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 3 8
      Aiur.defaultV7Ep1CommitmentParameters ⟨8, 3, 130, 0, 28⟩ := by
  unfold Security128PqProfile; decide

/-- `CDHZ25` `+2`-bit multi-target union bound for `4,096 = 2^12` shards (`lb = 3`):
`4096 * (401/1024)^187 / 2^28 ≤ (3/4) / 2^261`, strictly strengthening the underlying
`174`-query theorem floor for `≤ 4,096`-shard batches. -/
theorem v7_cdhz25_4096_inner_lb3_union_bound {q : ℕ} (hq : 187 ≤ q) :
    (4096 : ℝ) * ((401 / 1024 : ℝ) ^ q / (2 : ℝ) ^ 28) ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
  have h174 := johnson_401_1024_ge_174_pow28_le_three_quarters_261 (q := 174) le_rfl
  have hmono : (401 / 1024 : ℝ) ^ q ≤ (401 / 1024 : ℝ) ^ 187 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
  have hsplit : (401 / 1024 : ℝ) ^ 187 = (401 / 1024 : ℝ) ^ 13 * (401 / 1024 : ℝ) ^ 174 := by
    rw [← pow_add]
  have hfac : (4096 : ℝ) * (401 / 1024 : ℝ) ^ 13 ≤ 1 := by norm_num
  calc (4096 : ℝ) * ((401 / 1024 : ℝ) ^ q / (2 : ℝ) ^ 28)
      ≤ (4096 : ℝ) * ((401 / 1024 : ℝ) ^ 187 / (2 : ℝ) ^ 28) := by
          gcongr
    _ = ((4096 : ℝ) * (401 / 1024 : ℝ) ^ 13) * ((401 / 1024 : ℝ) ^ 174 / (2 : ℝ) ^ 28) := by
          rw [hsplit]; ring
    _ ≤ 1 * ((401 / 1024 : ℝ) ^ 174 / (2 : ℝ) ^ 28) := by
          gcongr
    _ = (401 / 1024 : ℝ) ^ 174 / (2 : ℝ) ^ 28 := one_mul _
    _ ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := h174

/-- Negative control: rejects `v6` cubic extension `Fp^3` (`extensionDegree = 3`), which is
permanently capped below 96 bits in Model Q1. -/
theorem v7_profile_rejects_fp3 :
    ¬ Security128PqProfile Aiur.extensionDegreeV6 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 1 0
        Aiur.defaultV7InnerCommitmentParameters Aiur.defaultV7InnerFriParameters := by
  simp [Security128PqProfile, Aiur.v7_pq_rejects_v6_fp3]

/-- Negative control: rejects `v6` protocol version (`protocolVersion = 6`). -/
theorem v7_profile_rejects_v6_protocol :
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV6
        Aiur.digestBytesBlake2b512 true 1 0
        Aiur.defaultV7InnerCommitmentParameters Aiur.defaultV7InnerFriParameters := by
  unfold Security128PqProfile; decide

/-- Negative control: rejects 32-byte `BLAKE3-256` (`85.3b` BHT cap). -/
theorem v7_profile_rejects_blake3_32b :
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7 32
        true 1 0
        Aiur.defaultV7InnerCommitmentParameters Aiur.defaultV7InnerFriParameters := by
  simp [Security128PqProfile, Aiur.v7_pq_rejects_blake3_32b]

/-- Negative control: rejects retired 48-byte `BLAKE3-XOF48` (`85.3b` BHT cap from 256b `cv`). -/
theorem v7_profile_rejects_blake3_xof48 :
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7 48
        true 1 0
        Aiur.defaultV7InnerCommitmentParameters Aiur.defaultV7InnerFriParameters := by
  unfold Security128PqProfile; decide

/-- Negative control: rejects unpinned multi-shard batches (`stage1Pinning = false`). -/
theorem v7_profile_rejects_unpinned :
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 false 1 0
        Aiur.defaultV7InnerCommitmentParameters Aiur.defaultV7InnerFriParameters := by
  simp [Security128PqProfile, Aiur.v7_pq_rejects_unpinned]

/-- Negative control: rejects classical `v6` query counts `(lb=2, q=128, qpow=20)` and
`(lb=4, q=58, qpow=28)` under the 128-bit QROM-Q1 floor. -/
theorem v7_profile_rejects_classical_v6_queries :
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 1 0 ⟨2, 0⟩ ⟨0, 1, 128, 0, 20⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 3 8 ⟨4, 0⟩ ⟨8, 3, 58, 0, 28⟩ := by
  unfold Security128PqProfile; decide

/-- Negative control: rejects nonzero Merkle cap height (`capHeight = 1`). -/
theorem v7_profile_rejects_nonzero_cap :
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 1 0 ⟨3, 1⟩ Aiur.defaultV7InnerFriParameters := by
  unfold Security128PqProfile; decide

/-- Finding 15C negative controls: rejects off-preset heuristic PQ-128 parameter combinations
`(lb=3, q=158, qpow=32)`, `(lb=4, q=118, qpow=32)`, `(lb=3, mla=3)`, and `(lb=4, lfp=0)`. -/
theorem v7_profile_rejects_off_preset_bypasses :
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 1 0 ⟨3, 0⟩ ⟨0, 1, 158, 0, 32⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 3 8 ⟨4, 0⟩ ⟨8, 3, 118, 0, 32⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 3 0 ⟨3, 0⟩ ⟨0, 3, 187, 0, 28⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 3 8 ⟨4, 0⟩ ⟨0, 3, 136, 0, 28⟩ := by
  unfold Security128PqProfile; decide

-- Finding 15C executable `#guard` negative controls
#guard Aiur.meetsSecurityFloorV7Pq128 Aiur.extensionDegreeV7 Aiur.protocolVersionV7
    Aiur.digestBytesBlake2b512 true 1 0 ⟨3, 0⟩ ⟨0, 1, 158, 0, 32⟩ == false
#guard Aiur.meetsSecurityFloorV7Pq128 Aiur.extensionDegreeV7 Aiur.protocolVersionV7
    Aiur.digestBytesBlake2b512 true 3 8 ⟨4, 0⟩ ⟨8, 3, 118, 0, 32⟩ == false
#guard Aiur.meetsSecurityFloorV7Pq128 Aiur.extensionDegreeV7 Aiur.protocolVersionV7
    Aiur.digestBytesBlake2b512 true 3 0 ⟨3, 0⟩ ⟨0, 3, 187, 0, 28⟩ == false
#guard Aiur.meetsSecurityFloorV7Pq128 Aiur.extensionDegreeV7 Aiur.protocolVersionV7
    Aiur.digestBytesBlake2b512 true 3 8 ⟨4, 0⟩ ⟨0, 3, 136, 0, 28⟩ == false

/-- `P1-2.3` strict Lean↔Rust `CDHZ25` parity negative controls: rejects `extDegree = 6`,
nonzero `commitProofOfWorkBits` on inner `lb = 3`/`lb = 4`, and EP-1 `numQueries = 137`. -/
theorem v7_profile_rejects_p1_2_3_drifts :
    ¬ Security128PqProfile 6 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 1 0
        Aiur.defaultV7InnerCommitmentParameters Aiur.defaultV7InnerFriParameters ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 1 0 ⟨3, 0⟩ ⟨0, 1, 187, 1, 28⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 1 0 ⟨4, 0⟩ ⟨0, 1, 142, 16, 28⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 3 8 ⟨4, 0⟩ ⟨8, 3, 137, 0, 28⟩ := by
  unfold Security128PqProfile; decide

#guard Aiur.meetsSecurityFloorV7Pq128 6 Aiur.protocolVersionV7
    Aiur.digestBytesBlake2b512 true 1 0
    Aiur.defaultV7InnerCommitmentParameters Aiur.defaultV7InnerFriParameters == false
#guard Aiur.meetsSecurityFloorV7Pq128 Aiur.extensionDegreeV7 Aiur.protocolVersionV7
    Aiur.digestBytesBlake2b512 true 1 0 ⟨3, 0⟩ ⟨0, 1, 187, 16, 28⟩ == false
#guard Aiur.meetsSecurityFloorV7Pq128 Aiur.extensionDegreeV7 Aiur.protocolVersionV7
    Aiur.digestBytesBlake2b512 true 1 0 ⟨4, 0⟩ ⟨0, 1, 142, 1, 28⟩ == false
#guard Aiur.meetsSecurityFloorV7Pq128 Aiur.extensionDegreeV7 Aiur.protocolVersionV7
    Aiur.digestBytesBlake2b512 true 3 8 ⟨4, 0⟩ ⟨8, 3, 137, 0, 28⟩ == false

/-! ## 2. Concrete Ix Production Shape Ceilings & Discharged QROM-Q1 Theorems

Each structure below records the exact concrete upper bounds from Ix's production circuit shapes
(`Tests/Fixtures/fri-security/ixvm-2p23.json`, `docs/pq-experiments.md` Experiment E6):
- `IxVm2p23_64ShShape`: `ixvm-2p23` (247 circuits, `maxLogDegree ≤ 23`, 64 shards)
- `IxVm2p23_4096ShShape`: `ixvm-2p23` (247 circuits, `maxLogDegree ≤ 23`, up to 4,096 shards)
- `Aggr2p22_16ShShape`: `aggr-2p22` (60 circuits, `maxLogDegree ≤ 22`, 16 shards)
- `Rec2p22_1ShShape`: `rec-2p22` (53 circuits, `maxLogDegree ≤ 22`, 1 shard)
- `Ep1V7Hop4Shape`: Endpoint 1 `ep1-v7-hop4` (1 Plonkish circuit, `maxLogDegree ≤ 23`, 8-ary FRI)

For every shape, all five exact-integer `GoldilocksExt5` Johnson-pinned soundness inequalities
(`hC`, `hZ`, `hβ`, `hγ`, `hpin`), the degree bound (`hdeg`), and the LogUp integer-balance ceiling
(`rowItemBound B < Goldilocks.order`) are **discharged by pure Lean kernel arithmetic** (zero
`native_decide`), yielding concrete conditional Tier-2 Zhandry compressed-oracle 128-bit PQ
soundness theorems (`measProb Forge ≤ ((Q + Nv) / 2^128)^2` and `< 1` at `Q + Nv = 2^128`). -/

/-- Generic concrete inner-layer shape ceiling (Protocol `v7` binary FRI, `L = 10`, `C(10,2) = 45`).
A concrete `sys : System Goldilocks Digest64` and batch bound `B : Bounds` satisfy `InnerShapeBounds`
with ceilings `(maxDeg, maxC, maxZ, maxCoset, maxRows, maxItems, maxLen)` whenever every shape
quantity is bounded by the corresponding ceiling. -/
structure InnerShapeBounds (sys : System Goldilocks Digest64) (B : Bounds)
    (maxDeg maxC maxZ maxCoset maxRows maxItems maxLen : ℕ) : Prop where
  hlogBlowup : sys.fri.logBlowup = 3
  hnumQueries : 174 ≤ sys.fri.numQueries
  hqueryPow : sys.fri.queryPowBits = 28
  hmaxLogDegree : sys.maxLogDegree ≤ maxDeg
  hconstraint : constraintBound sys 5 ≤ maxC
  hzeta : zetaBound sys ≤ maxZ
  hcoset : cosetBound sys ≤ maxCoset
  hrows : B.rows ≤ maxRows
  hrowItem : rowItemBound B ≤ maxItems
  hlen : lenBound sys B ≤ maxLen

/-- Generic concrete Endpoint 1 shape ceiling (Protocol `v7` 8-ary FRI `v7Ep1FriParams`,
`L = 14`, `C(14,2) = 91`). -/
structure Ep1ShapeBounds (sys : System Goldilocks Digest64) (B : Bounds)
    (maxDeg maxC maxZ maxCoset maxRows maxItems maxLen : ℕ) : Prop where
  hfri : sys.fri = v7Ep1FriParams
  hmaxLogDegree : sys.maxLogDegree ≤ maxDeg
  hconstraint : constraintBound sys 5 ≤ maxC
  hzeta : zetaBound sys ≤ maxZ
  hcoset : cosetBound sys ≤ maxCoset
  hrows : B.rows ≤ maxRows
  hrowItem : rowItemBound B ≤ maxItems
  hlen : lenBound sys B ≤ maxLen

/-- Helper: monotonic lift from ceiling inequalities to the five `v7` inner-layer hypotheses
(`L = 10`, `C(10,2) = 45`). -/
theorem inner_hypotheses_of_ceilings {sys : System Goldilocks Digest64} {B : Bounds}
    {maxDeg maxC maxZ maxCoset maxRows maxItems maxLen : ℕ}
    (h : InnerShapeBounds sys B maxDeg maxC maxZ maxCoset maxRows maxItems maxLen)
    (hdeg_c : maxDeg ≤ 25)
    (hC_c : 4 * 2 ^ 261 * (10 * maxC) ≤ 3 * Goldilocks.order ^ 5)
    (hZ_c : 4 * 2 ^ 261 * (10 * maxZ + maxCoset) ≤ 3 * Goldilocks.order ^ 5)
    (hβ_c : 4 * 2 ^ 261 * (2 * maxItems) ≤ 3 * Goldilocks.order ^ 5)
    (hγ_c : 4 * 2 ^ 261 * (2 * maxItems * maxLen) ≤ 3 * Goldilocks.order ^ 5)
    (hpin_c : 4 * 2 ^ 261 * (45 * maxRows) ≤ 3 * Goldilocks.order ^ 5) :
    sys.maxLogDegree ≤ 25 ∧
    4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5 := by
  refine ⟨h.hmaxLogDegree.trans hdeg_c, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((Nat.sub_le _ 1).trans h.hconstraint))).trans hC_c
  · exact (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ h.hzeta) h.hcoset)).trans hZ_c
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.hrowItem)).trans hβ_c
  · exact (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ h.hrowItem) h.hlen)).trans hγ_c
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.hrows)).trans hpin_c

/-- Helper: monotonic lift from ceiling inequalities to the five `v7` Endpoint 1 hypotheses
(`L = 14`, `C(14,2) = 91`). -/
theorem ep1_hypotheses_of_ceilings {sys : System Goldilocks Digest64} {B : Bounds}
    {maxDeg maxC maxZ maxCoset maxRows maxItems maxLen : ℕ}
    (h : Ep1ShapeBounds sys B maxDeg maxC maxZ maxCoset maxRows maxItems maxLen)
    (hdeg_c : maxDeg ≤ 23)
    (hC_c : 4 * 2 ^ 261 * (14 * maxC) ≤ 3 * Goldilocks.order ^ 5)
    (hZ_c : 4 * 2 ^ 261 * (14 * maxZ + maxCoset) ≤ 3 * Goldilocks.order ^ 5)
    (hβ_c : 4 * 2 ^ 261 * (2 * maxItems) ≤ 3 * Goldilocks.order ^ 5)
    (hγ_c : 4 * 2 ^ 261 * (2 * maxItems * maxLen) ≤ 3 * Goldilocks.order ^ 5)
    (hpin_c : 4 * 2 ^ 261 * (91 * maxRows) ≤ 3 * Goldilocks.order ^ 5) :
    sys.maxLogDegree ≤ 23 ∧
    4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5 := by
  refine ⟨h.hmaxLogDegree.trans hdeg_c, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((Nat.sub_le _ 1).trans h.hconstraint))).trans hC_c
  · exact (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ h.hzeta) h.hcoset)).trans hZ_c
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.hrowItem)).trans hβ_c
  · exact (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ h.hrowItem) h.hlen)).trans hγ_c
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.hrows)).trans hpin_c

/-! ### 2.1 Concrete Shape Abbreviations (`ixvm-2p23`, `ixvm-c-2p23`, `aggr-2p22`, `rec-2p22`, `ep1-v7-hop4`) -/

/-- Concrete IxVM `2^23` shape (247 circuits, 64 shards) under Protocol `v7` inner FRI. -/
abbrev IxVm2p23_64ShShape (sys : System Goldilocks Digest64) (B : Bounds) : Prop :=
  InnerShapeBounds sys B 23 5242 209715200 132607115264 131000778752 2199023255552 140

/-- Concrete IxVM `2^23` shape (247 circuits, up to **4,096 shards**) under Protocol `v7` inner FRI. -/
abbrev IxVm2p23_4096ShShape (sys : System Goldilocks Digest64) (B : Bounds) : Prop :=
  InnerShapeBounds sys B 23 5242 209715200 132607115264 8384049840128 140737488355328 140

/-- Concrete auto-grouped compiled IxVM (`ixvm-c-2p23`) shape (up to 910 circuits, max lookup width
≤ 256, 64 shards) under Protocol `v7` inner FRI. -/
abbrev IxVmC2p23_64ShShape (sys : System Goldilocks Digest64) (B : Bounds) : Prop :=
  InnerShapeBounds sys B 23 32768 68719476736 31267361914880 488552529920 8796093022208 256

/-- Concrete auto-grouped compiled IxVM (`ixvm-c-2p23`) shape (up to 910 circuits, max lookup width
≤ 256, up to **4,096 shards**) under Protocol `v7` inner FRI. -/
abbrev IxVmC2p23_4096ShShape (sys : System Goldilocks Digest64) (B : Bounds) : Prop :=
  InnerShapeBounds sys B 23 32768 68719476736 31267361914880 31267361914880 562949953421312 256

/-- Concrete Aggregation `2^22` shape (60 circuits, 16 shards) under Protocol `v7` inner FRI. -/
abbrev Aggr2p22_16ShShape (sys : System Goldilocks Digest64) (B : Bounds) : Prop :=
  InnerShapeBounds sys B 22 6009 104857600 16106127360 3826274304 112147331072 140

/-- Concrete Recursion `2^22` shape (53 circuits, 1 shard) under Protocol `v7` inner FRI. -/
abbrev Rec2p22_1ShShape (sys : System Goldilocks Digest64) (B : Bounds) : Prop :=
  InnerShapeBounds sys B 22 6009 104857600 14227079168 209782016 6526864192 140

/-- Concrete Endpoint 1 `ep1-v7-hop4` shape (1 Plonkish circuit, `2^23` rows, 8-ary `v7Ep1FriParams`). -/
abbrev Ep1V7Hop4Shape (sys : System Goldilocks Digest64) (B : Bounds) : Prop :=
  Ep1ShapeBounds sys B 23 59 679477248 1073741824 8388608 503317568 8

/-! ### 2.2 Kernel-Checked Integer Discharges (`hC`, `hZ`, `hβ`, `hγ`, `hpin`, `balanceKeyOk < p`) -/

/-- LogUp integer-balance ceiling: even at **4,096 shards** of `ixvm-2p23`, `rowItemBound B`
stays strictly below the Goldilocks prime `p = 2^64 - 2^32 + 1` (by `> 17` bits), ensuring
injectivity of natural-number multiplicities in `Fp5Model`. -/
theorem ixVm2p23_4096sh_balance_lt_p {sys : System Goldilocks Digest64} {B : Bounds}
    (h : IxVm2p23_4096ShShape sys B) : rowItemBound B < Goldilocks.order := by
  have h1 : 140737488355328 < Goldilocks.order := by
    unfold Goldilocks.order; decide
  exact lt_of_le_of_lt h.hrowItem h1

/-- Monotonicity bridge from the `4,096`-shard `CDHZ25` query floor (`q ≥ 187`) to the
underlying `CryptixProofs.CertiFRI` theorem floor (`q ≥ 174`) and LogUp balance bound `< p`. -/
theorem v7_cdhz25_4096_inner_lb3_monotonic {sys : System Goldilocks Digest64} {B : Bounds}
    (h187 : 187 ≤ sys.fri.numQueries)
    (hshape : IxVm2p23_4096ShShape sys B) :
    174 ≤ sys.fri.numQueries ∧ B.rows ≤ 8384049840128 ∧ rowItemBound B < Goldilocks.order :=
  ⟨by omega, hshape.hrows, ixVm2p23_4096sh_balance_lt_p hshape⟩

/-- Pure-kernel master arithmetic inequality: `4 * 2 ^ 261 * x ≤ 3 * Goldilocks.order ^ 5`
for every `x ≤ 2 ^ 56` (avoiding `norm_num`'s 256 exponent threshold by factoring
`2 ^ 261 = 2 ^ 130 * 2 ^ 131`, zero `native_decide`). -/
theorem v7_nat_bound_of_le_pow56 {x : ℕ} (hx : x ≤ 2 ^ 56) :
    4 * 2 ^ 261 * x ≤ 3 * Goldilocks.order ^ 5 := by
  have h1 : 4 * 2 ^ 261 * x ≤ 4 * 2 ^ 261 * 2 ^ 56 := Nat.mul_le_mul_left _ hx
  have h2 : 4 * 2 ^ 261 * 2 ^ 56 = 4 * (2 ^ 130 * 2 ^ 131) * 2 ^ 56 := by
    rw [← pow_add]
  have h3 : 4 * (2 ^ 130 * 2 ^ 131) * 2 ^ 56 ≤ 3 * Goldilocks.order ^ 5 := by
    unfold Goldilocks.order; norm_num
  exact h1.trans (h2.le.trans h3)

/-- Pure-kernel master arithmetic inequality: `4 * 2 ^ 261 * x ≤ 3 * Goldilocks.order ^ 5`
for every `x ≤ 2 ^ 58` (`2 ^ 321 < 3 * (2^64 - 2^32 + 1)^5`, avoiding `norm_num`'s 256
exponent threshold by factoring `2 ^ 261 = 2 ^ 130 * 2 ^ 131`, zero `native_decide`). -/
theorem v7_nat_bound_of_le_pow58 {x : ℕ} (hx : x ≤ 2 ^ 58) :
    4 * 2 ^ 261 * x ≤ 3 * Goldilocks.order ^ 5 := by
  have h1 : 4 * 2 ^ 261 * x ≤ 4 * 2 ^ 261 * 2 ^ 58 := Nat.mul_le_mul_left _ hx
  have h2 : 4 * 2 ^ 261 * 2 ^ 58 = 4 * (2 ^ 130 * 2 ^ 131) * 2 ^ 58 := by
    rw [← pow_add]
  have h3 : 4 * (2 ^ 130 * 2 ^ 131) * 2 ^ 58 ≤ 3 * Goldilocks.order ^ 5 := by
    unfold Goldilocks.order; norm_num
  exact h1.trans (h2.le.trans h3)

/-- Pure-kernel discharge of all five `GoldilocksExt5` Johnson-pinned inequalities for
`ixvm-2p23` at **4,096 shards** (and therefore any shard count `≤ 4096`, including 64 shards). -/
theorem ixVm2p23_4096sh_hypotheses {sys : System Goldilocks Digest64} {B : Bounds}
    (h : IxVm2p23_4096ShShape sys B) :
    sys.maxLogDegree ≤ 25 ∧
    4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5 :=
  inner_hypotheses_of_ceilings h
    (by decide)
    (v7_nat_bound_of_le_pow56 (by decide))
    (v7_nat_bound_of_le_pow56 (by decide))
    (v7_nat_bound_of_le_pow56 (by decide))
    (v7_nat_bound_of_le_pow56 (by decide))
    (v7_nat_bound_of_le_pow56 (by decide))

/-- Pure-kernel discharge of all five inequalities for `ixvm-2p23` at 64 shards. -/
theorem ixVm2p23_64sh_hypotheses {sys : System Goldilocks Digest64} {B : Bounds}
    (h : IxVm2p23_64ShShape sys B) :
    sys.maxLogDegree ≤ 25 ∧
    4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5 :=
  ixVm2p23_4096sh_hypotheses
    { h with
      hrows := h.hrows.trans (by decide)
      hrowItem := h.hrowItem.trans (by decide) }

/-- LogUp integer-balance ceiling: even at **4,096 shards** of compiled `ixvm-c-2p23`,
`rowItemBound B` (`≤ 2^49`) stays strictly below the Goldilocks prime `p = 2^64 - 2^32 + 1`
(by `> 14` bits), ensuring injectivity of natural-number multiplicities in `Fp5Model`. -/
theorem ixVmC2p23_4096sh_balance_lt_p {sys : System Goldilocks Digest64} {B : Bounds}
    (h : IxVmC2p23_4096ShShape sys B) : rowItemBound B < Goldilocks.order := by
  have h1 : 562949953421312 < Goldilocks.order := by
    unfold Goldilocks.order; decide
  exact lt_of_le_of_lt h.hrowItem h1

/-- Pure-kernel discharge of all five `GoldilocksExt5` Johnson-pinned inequalities for
auto-grouped compiled `ixvm-c-2p23` at **4,096 shards** (and any shard count `≤ 4096`). -/
theorem ixVmC2p23_4096sh_hypotheses {sys : System Goldilocks Digest64} {B : Bounds}
    (h : IxVmC2p23_4096ShShape sys B) :
    sys.maxLogDegree ≤ 25 ∧
    4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5 :=
  inner_hypotheses_of_ceilings h
    (by decide)
    (v7_nat_bound_of_le_pow56 (by decide))
    (v7_nat_bound_of_le_pow56 (by decide))
    (v7_nat_bound_of_le_pow56 (by decide))
    (v7_nat_bound_of_le_pow58 (by decide))
    (v7_nat_bound_of_le_pow56 (by decide))

/-- Pure-kernel discharge of all five inequalities for auto-grouped compiled `ixvm-c-2p23`
at 64 shards. -/
theorem ixVmC2p23_64sh_hypotheses {sys : System Goldilocks Digest64} {B : Bounds}
    (h : IxVmC2p23_64ShShape sys B) :
    sys.maxLogDegree ≤ 25 ∧
    4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5 :=
  ixVmC2p23_4096sh_hypotheses
    { h with
      hrows := h.hrows.trans (by decide)
      hrowItem := h.hrowItem.trans (by decide) }

/-- Pure-kernel discharge of all five inequalities for `aggr-2p22` (16 shards). -/
theorem aggr2p22_16sh_hypotheses {sys : System Goldilocks Digest64} {B : Bounds}
    (h : Aggr2p22_16ShShape sys B) :
    sys.maxLogDegree ≤ 25 ∧
    4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5 :=
  inner_hypotheses_of_ceilings h
    (by decide)
    (v7_nat_bound_of_le_pow56 (by decide))
    (v7_nat_bound_of_le_pow56 (by decide))
    (v7_nat_bound_of_le_pow56 (by decide))
    (v7_nat_bound_of_le_pow56 (by decide))
    (v7_nat_bound_of_le_pow56 (by decide))

/-- Pure-kernel discharge of all five inequalities for `rec-2p22` (1 shard). -/
theorem rec2p22_1sh_hypotheses {sys : System Goldilocks Digest64} {B : Bounds}
    (h : Rec2p22_1ShShape sys B) :
    sys.maxLogDegree ≤ 25 ∧
    4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5 :=
  aggr2p22_16sh_hypotheses
    { h with
      hcoset := h.hcoset.trans (by decide)
      hrows := h.hrows.trans (by decide)
      hrowItem := h.hrowItem.trans (by decide) }

/-- Pure-kernel discharge of all five inequalities for Endpoint 1 `ep1-v7-hop4` (8-ary FRI). -/
theorem ep1V7Hop4_hypotheses {sys : System Goldilocks Digest64} {B : Bounds}
    (h : Ep1V7Hop4Shape sys B) :
    sys.maxLogDegree ≤ 23 ∧
    4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5 :=
  ep1_hypotheses_of_ceilings h
    (by decide)
    (v7_nat_bound_of_le_pow56 (by decide))
    (v7_nat_bound_of_le_pow56 (by decide))
    (v7_nat_bound_of_le_pow56 (by decide))
    (v7_nat_bound_of_le_pow56 (by decide))
    (v7_nat_bound_of_le_pow56 (by decide))

/-! ### 2.3 Concrete Conditional Tier-2 Zhandry Compressed-Oracle 128-Bit PQ Soundness on Ix Shapes -/

/-- **Conditional 128-Bit PQ QROM-Q1 Soundness for `ixvm-2p23` (64 shards, Protocol `v7` inner):**
zero remaining numeric/system-size hypotheses; directly instantiates `qrom_soundness_v7_inner_128`
over Zhandry's compressed oracle (`GoldilocksExt5` + `Digest64` + Stage-1 pinning). -/
theorem ixVm2p23_64sh_qrom_128_pq_of_forge_implies_flip
    {fslots slots width : ℕ}
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hshape : IxVm2p23_64ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (UTensorChal Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ i, Y → UTensorChal Fp5Model fslots slots width i)
    (hExtract : ∀ i (p : UTensorChal Fp5Model fslots slots width i → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r
        (sdoomedPinnedV7 (fslots := fslots) (slots := slots) (width := width) sys V_var B)
        decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  obtain ⟨hdeg, hC, hZ, hβ, hγ, hpin⟩ := ixVm2p23_64sh_hypotheses hshape
  exact qrom_soundness_v7_inner_128 sys V_var B r
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hdeg
    hC hZ hβ hγ hpin hfslots hslots hcommit hquery hwidth
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- Sub-unit corollary for `ixvm-2p23` (64 shards): `measProb Forge < 1` at `Q + Nv ≤ 2 ^ 128`. -/
theorem ixVm2p23_64sh_qrom_128_pq_sub_one_of_forge_implies_flip
    {fslots slots width : ℕ}
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hshape : IxVm2p23_64ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (UTensorChal Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ i, Y → UTensorChal Fp5Model fslots slots width i)
    (hExtract : ∀ i (p : UTensorChal Fp5Model fslots slots width i → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r
        (sdoomedPinnedV7 (fslots := fslots) (slots := slots) (width := width) sys V_var B)
        decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) < 1 := by
  obtain ⟨hdeg, hC, hZ, hβ, hγ, hpin⟩ := ixVm2p23_64sh_hypotheses hshape
  exact qrom_soundness_v7_inner_128_sub_one sys V_var B r
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hdeg
    hC hZ hβ hγ hpin hfslots hslots hcommit hquery hwidth
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- **Conditional 128-Bit PQ QROM-Q1 Soundness for `ixvm-2p23` up to 4,096 shards.** -/
theorem ixVm2p23_4096sh_qrom_128_pq_of_forge_implies_flip
    {fslots slots width : ℕ}
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (UTensorChal Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ i, Y → UTensorChal Fp5Model fslots slots width i)
    (hExtract : ∀ i (p : UTensorChal Fp5Model fslots slots width i → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r
        (sdoomedPinnedV7 (fslots := fslots) (slots := slots) (width := width) sys V_var B)
        decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  obtain ⟨hdeg, hC, hZ, hβ, hγ, hpin⟩ := ixVm2p23_4096sh_hypotheses hshape
  exact qrom_soundness_v7_inner_128 sys V_var B r
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hdeg
    hC hZ hβ hγ hpin hfslots hslots hcommit hquery hwidth
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- **Conditional 128-Bit PQ QROM-Q1 Soundness for compiled `ixvm-c-2p23` (64 shards, Protocol
`v7` inner):** zero remaining numeric/system-size hypotheses; directly instantiates
`qrom_soundness_v7_inner_128` over Zhandry's compressed oracle (`GoldilocksExt5` + `Digest64` +
Stage-1 pinning). -/
theorem ixVmC2p23_64sh_qrom_128_pq_of_forge_implies_flip
    {fslots slots width : ℕ}
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hshape : IxVmC2p23_64ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (UTensorChal Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ i, Y → UTensorChal Fp5Model fslots slots width i)
    (hExtract : ∀ i (p : UTensorChal Fp5Model fslots slots width i → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r
        (sdoomedPinnedV7 (fslots := fslots) (slots := slots) (width := width) sys V_var B)
        decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  obtain ⟨hdeg, hC, hZ, hβ, hγ, hpin⟩ := ixVmC2p23_64sh_hypotheses hshape
  exact qrom_soundness_v7_inner_128 sys V_var B r
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hdeg
    hC hZ hβ hγ hpin hfslots hslots hcommit hquery hwidth
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- Sub-unit corollary for compiled `ixvm-c-2p23` (64 shards): `measProb Forge < 1` at
`Q + Nv ≤ 2 ^ 128`. -/
theorem ixVmC2p23_64sh_qrom_128_pq_sub_one_of_forge_implies_flip
    {fslots slots width : ℕ}
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hshape : IxVmC2p23_64ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (UTensorChal Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ i, Y → UTensorChal Fp5Model fslots slots width i)
    (hExtract : ∀ i (p : UTensorChal Fp5Model fslots slots width i → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r
        (sdoomedPinnedV7 (fslots := fslots) (slots := slots) (width := width) sys V_var B)
        decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) < 1 := by
  obtain ⟨hdeg, hC, hZ, hβ, hγ, hpin⟩ := ixVmC2p23_64sh_hypotheses hshape
  exact qrom_soundness_v7_inner_128_sub_one sys V_var B r
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hdeg
    hC hZ hβ hγ hpin hfslots hslots hcommit hquery hwidth
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- **Conditional 128-Bit PQ QROM-Q1 Soundness for compiled `ixvm-c-2p23` up to 4,096 shards.** -/
theorem ixVmC2p23_4096sh_qrom_128_pq_of_forge_implies_flip
    {fslots slots width : ℕ}
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hshape : IxVmC2p23_4096ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (UTensorChal Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ i, Y → UTensorChal Fp5Model fslots slots width i)
    (hExtract : ∀ i (p : UTensorChal Fp5Model fslots slots width i → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r
        (sdoomedPinnedV7 (fslots := fslots) (slots := slots) (width := width) sys V_var B)
        decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  obtain ⟨hdeg, hC, hZ, hβ, hγ, hpin⟩ := ixVmC2p23_4096sh_hypotheses hshape
  exact qrom_soundness_v7_inner_128 sys V_var B r
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hdeg
    hC hZ hβ hγ hpin hfslots hslots hcommit hquery hwidth
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- Sub-unit corollary for compiled `ixvm-c-2p23` up to 4,096 shards: `measProb Forge < 1` at
`Q + Nv ≤ 2 ^ 128`. -/
theorem ixVmC2p23_4096sh_qrom_128_pq_sub_one_of_forge_implies_flip
    {fslots slots width : ℕ}
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hshape : IxVmC2p23_4096ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (UTensorChal Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ i, Y → UTensorChal Fp5Model fslots slots width i)
    (hExtract : ∀ i (p : UTensorChal Fp5Model fslots slots width i → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r
        (sdoomedPinnedV7 (fslots := fslots) (slots := slots) (width := width) sys V_var B)
        decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) < 1 := by
  obtain ⟨hdeg, hC, hZ, hβ, hγ, hpin⟩ := ixVmC2p23_4096sh_hypotheses hshape
  exact qrom_soundness_v7_inner_128_sub_one sys V_var B r
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hdeg
    hC hZ hβ hγ hpin hfslots hslots hcommit hquery hwidth
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- **Conditional 128-Bit PQ QROM-Q1 Soundness for `aggr-2p22` (16 shards, Protocol `v7` inner).** -/
theorem aggr2p22_16sh_qrom_128_pq_of_forge_implies_flip
    {fslots slots width : ℕ}
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hshape : Aggr2p22_16ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (UTensorChal Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ i, Y → UTensorChal Fp5Model fslots slots width i)
    (hExtract : ∀ i (p : UTensorChal Fp5Model fslots slots width i → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r
        (sdoomedPinnedV7 (fslots := fslots) (slots := slots) (width := width) sys V_var B)
        decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  obtain ⟨hdeg, hC, hZ, hβ, hγ, hpin⟩ := aggr2p22_16sh_hypotheses hshape
  exact qrom_soundness_v7_inner_128 sys V_var B r
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hdeg
    hC hZ hβ hγ hpin hfslots hslots hcommit hquery hwidth
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- **Conditional 128-Bit PQ QROM-Q1 Soundness for `rec-2p22` (1 shard, Protocol `v7` inner).** -/
theorem rec2p22_1sh_qrom_128_pq_of_forge_implies_flip
    {fslots slots width : ℕ}
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hshape : Rec2p22_1ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (UTensorChal Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ i, Y → UTensorChal Fp5Model fslots slots width i)
    (hExtract : ∀ i (p : UTensorChal Fp5Model fslots slots width i → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r
        (sdoomedPinnedV7 (fslots := fslots) (slots := slots) (width := width) sys V_var B)
        decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  obtain ⟨hdeg, hC, hZ, hβ, hγ, hpin⟩ := rec2p22_1sh_hypotheses hshape
  exact qrom_soundness_v7_inner_128 sys V_var B r
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hdeg
    hC hZ hβ hγ hpin hfslots hslots hcommit hquery hwidth
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- **Conditional 128-Bit PQ QROM-Q1 Soundness for Endpoint 1 `ep1-v7-hop4`**
(8-ary `v7Ep1FriParams`, `lb = 4`, `q = 130`, `qpow = 28`, `θ = 287/1024`, `L = 14`):
zero remaining numeric/system-size hypotheses; directly instantiates
`qrom_soundness_v7_ep1_128` over Zhandry's compressed oracle. -/
theorem ep1V7Hop4_qrom_128_pq_of_forge_implies_flip
    {fslots slots width : ℕ}
    (sys : System Goldilocks Digest64)
    (V : Variant Goldilocks GoldilocksExt5 Digest64) (B : Bounds)
    (hshape : Ep1V7Hop4Shape sys B)
    (hfslots : 32 ≤ fslots) (hslots : 131 ≤ slots) (hwidth : 32 ≤ width) (r : ℕ)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V_u : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_u x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_u)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r (sdoomedPinnedMultiV7Ep1 (fslots := fslots) (slots := slots) (width := width)
        sys V B) decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  obtain ⟨hdeg, hC, hZ, hβ, hγ, hpin⟩ := ep1V7Hop4_hypotheses hshape
  exact qrom_soundness_v7_ep1_128 sys V B hshape.hfri hdeg
    hC hZ hβ hγ hpin hfslots hslots hwidth r
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- Sub-unit corollary for Endpoint 1 `ep1-v7-hop4`: `measProb Forge < 1` at `Q + Nv ≤ 2 ^ 128`. -/
theorem ep1V7Hop4_qrom_128_pq_sub_one_of_forge_implies_flip
    {fslots slots width : ℕ}
    (sys : System Goldilocks Digest64)
    (V : Variant Goldilocks GoldilocksExt5 Digest64) (B : Bounds)
    (hshape : Ep1V7Hop4Shape sys B)
    (hfslots : 32 ≤ fslots) (hslots : 131 ≤ slots) (hwidth : 32 ≤ width) (r : ℕ)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {V_u : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V_u x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V_u)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r (sdoomedPinnedMultiV7Ep1 (fslots := fslots) (slots := slots) (width := width)
        sys V B) decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) < 1 := by
  obtain ⟨hdeg, hC, hZ, hβ, hγ, hpin⟩ := ep1V7Hop4_hypotheses hshape
  exact qrom_soundness_v7_ep1_128_sub_one sys V B hshape.hfri hdeg
    hC hZ hβ hγ hpin hfslots hslots hwidth r
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-! ### 2.4 Concrete Tier-1 Parametric CMS19 / DFMS22 QROM-Q1 Instantiations -/

/-- Tier-1 parametric CMS19 QROM-Q1 128-bit PQ soundness for `ixvm-2p23` (up to 4,096 shards). -/
theorem ixVm2p23_4096sh_qrom_128_of_model
    (sys : System Goldilocks Digest64) (B : Bounds)
    (hshape : IxVm2p23_4096ShShape sys B)
    (m : QromBcsLiftingModel Digest64)
    (hC1_le : m.C1 ≤ cms19Conservative.C1)
    (hC2_le : m.C2 ≤ cms19Conservative.C2)
    {i : ℕ} (hε : m.ε_rbr ≤ roundErrP GoldilocksExt5.starkModel sys B 10 ((3 / 4 : ℝ) / 2 ^ 261) i)
    (hN : m.Q + m.Nv ≤ 2 ^ 128) :
    m.forgeProb ≤ ((m.Q + m.Nv : ℝ) / 2 ^ 128) ^ 2 := by
  obtain ⟨_, hC, hZ, hβ, hγ, hpin⟩ := ixVm2p23_4096sh_hypotheses hshape
  exact qrom_soundness_v7_inner_128_of_model sys B hC hZ hβ hγ hpin m hC1_le hC2_le hε hN

/-- Tier-1 parametric CMS19 QROM-Q1 128-bit PQ soundness for compiled `ixvm-c-2p23`
(up to 4,096 shards). -/
theorem ixVmC2p23_4096sh_qrom_128_of_model
    (sys : System Goldilocks Digest64) (B : Bounds)
    (hshape : IxVmC2p23_4096ShShape sys B)
    (m : QromBcsLiftingModel Digest64)
    (hC1_le : m.C1 ≤ cms19Conservative.C1)
    (hC2_le : m.C2 ≤ cms19Conservative.C2)
    {i : ℕ} (hε : m.ε_rbr ≤ roundErrP GoldilocksExt5.starkModel sys B 10 ((3 / 4 : ℝ) / 2 ^ 261) i)
    (hN : m.Q + m.Nv ≤ 2 ^ 128) :
    m.forgeProb ≤ ((m.Q + m.Nv : ℝ) / 2 ^ 128) ^ 2 := by
  obtain ⟨_, hC, hZ, hβ, hγ, hpin⟩ := ixVmC2p23_4096sh_hypotheses hshape
  exact qrom_soundness_v7_inner_128_of_model sys B hC hZ hβ hγ hpin m hC1_le hC2_le hε hN

/-- Tier-1 parametric CMS19 QROM-Q1 128-bit PQ soundness for Endpoint 1 `ep1-v7-hop4`. -/
theorem ep1V7Hop4_qrom_128_of_model
    (sys : System Goldilocks Digest64) (B : Bounds)
    (hshape : Ep1V7Hop4Shape sys B)
    (m : QromBcsLiftingModel Digest64)
    (hC1_le : m.C1 ≤ cms19Conservative.C1)
    (hC2_le : m.C2 ≤ cms19Conservative.C2)
    {i : ℕ} (hε : m.ε_rbr ≤ roundErrP GoldilocksExt5.starkModel sys B 14 ((3 / 4 : ℝ) / 2 ^ 261) i)
    (hN : m.Q + m.Nv ≤ 2 ^ 128) :
    m.forgeProb ≤ ((m.Q + m.Nv : ℝ) / 2 ^ 128) ^ 2 := by
  obtain ⟨_, hC, hZ, hβ, hγ, hpin⟩ := ep1V7Hop4_hypotheses hshape
  exact qrom_soundness_v7_ep1_128_of_model sys B hC hZ hβ hγ hpin m hC1_le hC2_le hε hN

/-! ## 3. Mechanically Pinned Axiom Footprints (`[propext, Classical.choice, Quot.sound]`)

Every theorem across the entire Protocol `v7` / `v7-zk` post-quantum stack — field irreducibility,
`BLAKE2b-512` domain separation & transcript injectivity, Tier-1 QROM arithmetic, Tier-2 Zhandry
compressed-oracle lifting, unconditional `CurveListCA Fp5Model`, Stage-1-pinned binary & 8-ary
tensor STARK `RbrSound`, and all concrete Ix production-shape QROM-Q1 soundness theorems — is
mechanically verified here to use strictly Lean's standard axioms (zero `sorry`, zero `native_decide`,
zero `bv_decide`, zero custom axioms). -/

section AxiomAudit

/-- info: 'Cryptix.CertiFRI.P3.Fp5Model.quinticBinomial_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Fp5Model.quinticBinomial_irreducible

/-- info: 'Cryptix.CertiFRI.P3.Fp5Model.card_fp5Model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Fp5Model.card_fp5Model

/-- info: 'Cryptix.CertiFRI.P3.V7.blake2bDomain_initState_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.V7.blake2bDomain_initState_injective

/-- info: 'Cryptix.CertiFRI.P3.V7.v7_absorb_squeeze_domains_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.V7.v7_absorb_squeeze_domains_disjoint

/-- info: 'Cryptix.CertiFRI.P3.V7.v7_absorbMsg_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.V7.v7_absorbMsg_injective

/-- info: 'Cryptix.CertiFRI.P3.V7.v7_squeezeMsg_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.V7.v7_squeezeMsg_injective

/-- info: 'Cryptix.CertiFRI.Qrom.v7_qrom_q1_bound_cms19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Qrom.v7_qrom_q1_bound_cms19

/-- info: 'Cryptix.CertiFRI.Qrom.compressed_oracle_bcs_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Qrom.compressed_oracle_bcs_lift

/-- info: 'Cryptix.CertiFRI.Qrom.v7_compressed_oracle_128bit_pq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Qrom.v7_compressed_oracle_128bit_pq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.curveListCA_fp5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.curveListCA_fp5

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.rbrSound_v7_inner_261' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.rbrSound_v7_inner_261

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_inner_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_inner_128

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_ep1_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_ep1_128

/-- info: 'Ix.Cert.Security.Pq128.v7_cdhz25_4096_profiles_and_rejections' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.Pq128.v7_cdhz25_4096_profiles_and_rejections

/-- info: 'Ix.Cert.Security.Pq128.v7_cdhz25_4096_inner_lb3_union_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.Pq128.v7_cdhz25_4096_inner_lb3_union_bound

/-- info: 'Ix.Cert.Security.Pq128.v7_cdhz25_4096_inner_lb3_monotonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.Pq128.v7_cdhz25_4096_inner_lb3_monotonic

/-- info: 'Ix.Cert.Security.Pq128.ixVm2p23_4096sh_balance_lt_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.Security.Pq128.ixVm2p23_4096sh_balance_lt_p

/-- info: 'Ix.Cert.Security.Pq128.ixVm2p23_64sh_qrom_128_pq_of_forge_implies_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.Pq128.ixVm2p23_64sh_qrom_128_pq_of_forge_implies_flip

/-- info: 'Ix.Cert.Security.Pq128.ixVm2p23_64sh_qrom_128_pq_sub_one_of_forge_implies_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.Pq128.ixVm2p23_64sh_qrom_128_pq_sub_one_of_forge_implies_flip

/-- info: 'Ix.Cert.Security.Pq128.ixVm2p23_4096sh_qrom_128_pq_of_forge_implies_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.Pq128.ixVm2p23_4096sh_qrom_128_pq_of_forge_implies_flip

/-- info: 'Ix.Cert.Security.Pq128.ixVmC2p23_4096sh_balance_lt_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.Security.Pq128.ixVmC2p23_4096sh_balance_lt_p

/-- info: 'Ix.Cert.Security.Pq128.ixVmC2p23_64sh_qrom_128_pq_of_forge_implies_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.Pq128.ixVmC2p23_64sh_qrom_128_pq_of_forge_implies_flip

/-- info: 'Ix.Cert.Security.Pq128.ixVmC2p23_64sh_qrom_128_pq_sub_one_of_forge_implies_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.Pq128.ixVmC2p23_64sh_qrom_128_pq_sub_one_of_forge_implies_flip

/-- info: 'Ix.Cert.Security.Pq128.ixVmC2p23_4096sh_qrom_128_pq_of_forge_implies_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.Pq128.ixVmC2p23_4096sh_qrom_128_pq_of_forge_implies_flip

/-- info: 'Ix.Cert.Security.Pq128.ixVmC2p23_4096sh_qrom_128_pq_sub_one_of_forge_implies_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.Pq128.ixVmC2p23_4096sh_qrom_128_pq_sub_one_of_forge_implies_flip

/-- info: 'Ix.Cert.Security.Pq128.aggr2p22_16sh_qrom_128_pq_of_forge_implies_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.Pq128.aggr2p22_16sh_qrom_128_pq_of_forge_implies_flip

/-- info: 'Ix.Cert.Security.Pq128.rec2p22_1sh_qrom_128_pq_of_forge_implies_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.Pq128.rec2p22_1sh_qrom_128_pq_of_forge_implies_flip

/-- info: 'Ix.Cert.Security.Pq128.ep1V7Hop4_qrom_128_pq_of_forge_implies_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.Pq128.ep1V7Hop4_qrom_128_pq_of_forge_implies_flip

/-- info: 'Ix.Cert.Security.Pq128.ep1V7Hop4_qrom_128_pq_sub_one_of_forge_implies_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.Pq128.ep1V7Hop4_qrom_128_pq_sub_one_of_forge_implies_flip

/-- info: 'Ix.Cert.Security.Pq128.ixVm2p23_4096sh_qrom_128_of_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.Security.Pq128.ixVm2p23_4096sh_qrom_128_of_model

/-- info: 'Ix.Cert.Security.Pq128.ixVmC2p23_4096sh_qrom_128_of_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.Security.Pq128.ixVmC2p23_4096sh_qrom_128_of_model

/-- info: 'Ix.Cert.Security.Pq128.ep1V7Hop4_qrom_128_of_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.Security.Pq128.ep1V7Hop4_qrom_128_of_model

end AxiomAudit

end Ix.Cert.Security.Pq128
