import Ix.Aiur.Parameters
import CryptixProofs.CertiFRI.P3.GoldilocksExt5
import CryptixProofs.CertiFRI.P3.GoldilocksExt5Model
import CryptixProofs.CertiFRI.P3.V7TranscriptSound
import CryptixProofs.CertiFRI.Qrom.BcsLiftInterface
import CryptixProofs.CertiFRI.Qrom.CompressedOracle
import CryptixProofs.CertiFRI.P3.GoldilocksExt5JohnsonPinned
import CryptixProofs.CertiFRI.P3.GoldilocksExt5JohnsonPinnedMulti
import CryptixProofs.CertiFRI.P3.GoldilocksExt5JohnsonPinnedInnerMulti

/-! # 128-Bit Post-Quantum (QROM-Q1) Protocol `v7` / `v7-zk` Security Audit Surface (`Ix.Cert.Security.Security128PqAudit`)

Mechanically pins (via `#guard_msgs` on `#print axioms`) the **128-bit Post-Quantum**
conditional QROM (Model Q1) security theorems for **Pure Protocol `v7` / `v7-zk`**, and
discharges every concrete system-size hypothesis (`hC`, `hZ`, `hβ`, `hγ`, `hpin`, `hdeg`,
and LogUp integer balance `< p`) on Ix's concrete production shapes (`ixvm-2p23` at 64 and
4,096 shards, `ixvm-c-2p23` at 64 and 4,096 shards, `aggr-2p22` at 16 shards, `rec-2p22` at
1 shard, and Endpoint 1 `ep1-v7-hop4` at 1 shard).

### Pure Protocol `v7` / `v7-zk` Cryptographic Specification
- **Base field:** Goldilocks `Fp`, `p = 2^64 - 2^32 + 1` (2-adicity `32`).
- **Extension field:** `Goldilocks^5 = Fp[X] / (X^5 - 3)` (`|Fp5Model| = p^5 ≈ 2^320`,
  kernel-certified irreducible via Kummer criterion `Fp5Model.quinticBinomial_irreducible`).
- **Hash / Merkle / Transcript:** Pure RFC 7693 `BLAKE2b-512` (512-bit internal state,
  64-byte `[u64; 8]` digests `Cryptix.CertiFRI.P3.Digest64` with `Fintype.card Digest64 = 2^512`,
  16-byte `personal` domain separation across pairwise-distinct domains).
- **Multi-shard LogUp:** Mandatory **Stage-1 pinning** (`stage1Pinning = true`), closing
  Johnson-regime multi-shard integer LogUp balance without `L^(#circuits * S)` blowup.
- **Contractive Multi-Arity FRI parameters (`CDHZ25` `≤ 4,096`-shard `+2`-bit multi-target union
  bound; retired binary `maxLogArity = 1, logFinalPolyLen = 0` rejected fail-closed):**
  - **Inner layers `lb = 3` (IxVM, Recursion, Aggregation):** `(lb=3, q ≥ 187, cpow=0, qpow=28,
    maxLogArity ∈ {3, 4}, logFinalPolyLen = 8, capHeight = 0)`, `θ = 401/1024`, `L = 10`,
    `ε_rbr ≤ (3/4) / 2^261` (`rbrSound_sdoomedPinnedMulti_v7_inner_lb3`,
    `qrom_soundness_v7_inner_lb3_multi_128`).
  - **Inner layers `lb = 4` (IxVM, Recursion, Aggregation):** `(lb=4, q ≥ 142, cpow=0, qpow=28,
    maxLogArity ∈ {3, 4}, logFinalPolyLen = 8, capHeight = 0)`, `θ = 287/1024`, `L = 14`,
    `ε_rbr ≤ (3/4) / 2^261` (`rbrSound_sdoomedPinnedMulti_v7_inner_lb4`,
    `qrom_soundness_v7_inner_lb4_multi_128`).
  - **Endpoint 1 (`--stark-128` / `--stark-128-zk`, 1-shard):** `(lb=4, q=136, cpow=0, qpow=28,
    maxLogArity=3, logFinalPolyLen=8, capHeight=0)`, `θ = 287/1024`, `L = 14`,
    `ε_rbr ≤ (3/4) / 2^261` (`rbrSound_sdoomedPinnedMulti_v7_ep1_q136`,
    `qrom_soundness_v7_ep1_q136_128`).

### Both QROM Formalization Tiers (Zero Custom Axioms)
1. **Tier 1 (`CryptixProofs.CertiFRI.Qrom.BcsLiftInterface`):** Parametric `QromBcsLiftingModel Digest64`
   clearing 128-bit QROM-Q1 (`forgeProb ≤ ((Q + Nv) / 2^128)^2` and `< 1` at `Q + Nv = 2^128`)
   even under conservative CMS19 constants `C1 = 32, C2 = 128` (and tighter DFMS22 `C1 = 8, C2 = 32`).
2. **Tier 2 (`CryptixProofs.CertiFRI.Qrom.CompressedOracle`):** Full **unconditional** Lean 4
   mechanization of Zhandry's compressed-oracle framework (`compressedOracle`, exact `4 * √ε`
   transition-norm bound from `Cryptix.CertiFRI.Oracle.FractionLE`, and `compressed_oracle_bcs_lift`
   constructing an unconditional `QromBcsLiftingModel` with `C1 = 16, C2 = 16`), directly
   composed with contractive multi-arity `GoldilocksExt5` Stage-1-pinned `RbrSound`
   (`qrom_soundness_v7_inner_lb3_multi_128`, `qrom_soundness_v7_inner_lb4_multi_128`,
   `qrom_soundness_v7_ep1_q136_128`).

### Honest Scope Boundary

**Conditional QROM lifting (`*_of_forge_implies_flip`):** every `*_of_forge_implies_flip` theorem
below is a **conditional QROM lifting lemma parameterized by an explicit forgery-to-flip reduction
`hForge`** (connecting an abstract `Forge` event on Zhandry's compressed database to `DbHasFlip`
or `DbHasCollision`). These theorems are **NOT** standalone byte-level verifier extraction
theorems; instantiating `hForge` from a concrete byte verifier is a separate proof obligation.
Similarly, `*_of_model` theorems take an abstract `QromBcsLiftingModel Digest64` as an argument.

- These theorems apply to `CertiFRI`'s Lean `GoldilocksExt5` + `Digest64` Stage-1-pinned
  multi-arity STARK IOPs under Zhandry's compressed-oracle QROM (and any CMS19-bounded
  `QromBcsLiftingModel`), and apply exclusively to transparent/hiding hash-based STARK layers
  (Endpoints 2 & 3 KZG/pairings have 0 bits post-quantum security).
- Every theorem pinned below depends strictly on `[propext, Classical.choice, Quot.sound]` —
  zero `sorry`, zero `native_decide`, zero `bv_decide`, and zero custom axioms.
-/

namespace Ix.Cert.Security.Pq128

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Oracle

/-! ## 1. Protocol `v7` / `v7-zk` Parameter Profile Predicate & Constructive Negative Controls -/

/-- Protocol `v7` / `v7-zk` 128-bit QROM-Q1 parameter profile predicate mirroring
`Aiur.meetsSecurityFloorV7Pq128` (`Aiur.meetsV7ProvedPreset`) and `Ix.Cert.V7.meetsCdhz25Floor`
(contractive `mla ∈ {3, 4}, lfp = 8`, rejecting retired binary `mla = 1, lfp = 0` fail-closed). -/
def Security128PqProfile (extensionDegree protocolVersion digestBytes : Nat)
    (stage1Pinning : Bool) (maxLogArity maxLogFinalPolyLen : Nat)
    (commitment : Aiur.CommitmentParameters) (fri : Aiur.FriParameters) : Prop :=
  Aiur.meetsSecurityFloorV7Pq128 extensionDegree protocolVersion digestBytes
    stage1Pinning maxLogArity maxLogFinalPolyLen commitment fri = true

/-- Canonical Protocol `v7` inner-layer 16-ary contractive `CDHZ25` parameters
(`lb=3, q=187, cpow=0, qpow=28, mla=4, lfp=8`, `≤ 4,096` shards) satisfy the 128-bit QROM-Q1
security profile. -/
theorem v7_inner_profile_ok :
    Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 4 8
      Aiur.defaultV7InnerCommitmentParameters Aiur.defaultV7InnerFriParameters :=
  Aiur.v7_inner_meets_128_pq

/-- Canonical Protocol `v7` inner-layer 8-ary contractive `CDHZ25` parameters
(`lb=3, q=187, cpow=0, qpow=28, mla=3, lfp=8`, `≤ 4,096` shards) satisfy the 128-bit QROM-Q1
security profile. -/
theorem v7_inner_high_arity_profile_ok :
    Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 3 8
      Aiur.defaultV7InnerCommitmentParameters Aiur.defaultV7InnerHighArityFriParameters :=
  Aiur.v7_inner_high_arity_meets_128_pq

/-- Canonical Protocol `v7` inner-layer `lb=4` contractive `CDHZ25` parameters
(`lb=4, q=142, cpow=0, qpow=28, mla=4, lfp=8`, `≤ 4,096` shards) satisfy the 128-bit QROM-Q1
security profile. -/
theorem v7_inner_lb4_4096_cdhz25_profile_ok :
    Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 4 8
      Aiur.defaultV7Ep1CommitmentParameters Aiur.defaultV7InnerLb4FriParameters :=
  Aiur.v7_inner_lb4_meets_128_pq

/-- Canonical Protocol `v7` Endpoint 1 `CDHZ25` parameters (`lb=4, q=136, cpow=0, qpow=28,
mla=3, lfp=8`, 1-shard) satisfy the 128-bit QROM-Q1 security profile. -/
theorem v7_ep1_profile_ok :
    Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 3 8
      Aiur.defaultV7Ep1CommitmentParameters Aiur.defaultV7Ep1FriParameters :=
  Aiur.v7_ep1_meets_128_pq

/-- `CDHZ25` `≤ 4,096`-shard (`+2`-bit multi-target union bound) profile check:
all contractive `mla ∈ {3, 4}, lfp = 8` profiles clear `Security128PqProfile`; retired binary
`mla = 1, lfp = 0` profiles, pre-union-bound inner counts `q = 185` (`lb=3`) / `q = 140` (`lb=4`),
and pre-retune `174`/`130` are explicitly rejected fail-closed. -/
theorem v7_cdhz25_4096_profiles_and_rejections :
    Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 4 8
      Aiur.defaultV7InnerCommitmentParameters ⟨8, 4, 187, 0, 28⟩ ∧
    Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 3 8
      Aiur.defaultV7InnerCommitmentParameters ⟨8, 3, 187, 0, 28⟩ ∧
    Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 4 8
      Aiur.defaultV7Ep1CommitmentParameters ⟨8, 4, 142, 0, 28⟩ ∧
    Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 3 8
      Aiur.defaultV7Ep1CommitmentParameters ⟨8, 3, 142, 0, 28⟩ ∧
    Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 3 8
      Aiur.defaultV7Ep1CommitmentParameters ⟨8, 3, 136, 0, 28⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 4 8
      Aiur.defaultV7InnerCommitmentParameters ⟨0, 1, 187, 0, 28⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 1 0
      Aiur.defaultV7InnerCommitmentParameters ⟨0, 1, 187, 0, 28⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 4 8
      Aiur.defaultV7Ep1CommitmentParameters ⟨0, 1, 142, 0, 28⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 1 0
      Aiur.defaultV7Ep1CommitmentParameters ⟨0, 1, 142, 0, 28⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 4 8
      Aiur.defaultV7InnerCommitmentParameters ⟨8, 4, 185, 0, 28⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 4 8
      Aiur.defaultV7Ep1CommitmentParameters ⟨8, 4, 140, 0, 28⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 4 8
      Aiur.defaultV7InnerCommitmentParameters ⟨8, 4, 174, 0, 28⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
      Aiur.digestBytesBlake2b512 true 3 8
      Aiur.defaultV7Ep1CommitmentParameters ⟨8, 3, 130, 0, 28⟩ := by
  unfold Security128PqProfile; decide

/-- `CDHZ25` `+2`-bit multi-target union bound for `4,096 = 2^12` shards (`lb = 3`):
`4096 * (401/1024)^187 / 2^28 ≤ (3/4) / 2^261`, strictly strengthening the underlying
`174`-query theorem floor for `≤ 4,096`-shard batches. -/
theorem v7_cdhz25_4096_inner_lb3_union_bound {q : ℕ} (hq : 187 ≤ q) :
    (4096 : ℝ) * ((401 / 1024 : ℝ) ^ q / (2 : ℝ) ^ 28) ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 :=
  v7_inner_lb3_4096_union_bound hq

/-- `CDHZ25` `+2`-bit multi-target union bound for `4,096 = 2^12` shards (`lb = 4`):
`4096 * (287/1024)^142 / 2^28 ≤ (3/4) / 2^261`, strictly strengthening the underlying
`130`-query theorem floor for `≤ 4,096`-shard batches. -/
theorem v7_cdhz25_4096_inner_lb4_union_bound {q : ℕ} (hq : 142 ≤ q) :
    (4096 : ℝ) * ((287 / 1024 : ℝ) ^ q / (2 : ℝ) ^ 28) ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 :=
  v7_inner_lb4_4096_union_bound hq

/-- Negative control: explicitly rejects retired non-contractive binary `mla = 1, lfp = 0`
presets (matching `Aiur.v7_pq_rejects_retired_mla1` and `Ix.Cert.V7.meetsCdhz25Floor`). -/
theorem v7_profile_rejects_retired_mla1 :
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 4 8 ⟨3, 0⟩ ⟨0, 1, 187, 0, 28⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 4 8 ⟨4, 0⟩ ⟨0, 1, 142, 0, 28⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 4 8 ⟨3, 0⟩ ⟨8, 1, 187, 0, 28⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 4 8 ⟨4, 0⟩ ⟨8, 1, 142, 0, 28⟩ := by
  unfold Security128PqProfile; decide

#guard Aiur.meetsSecurityFloorV7Pq128 Aiur.extensionDegreeV7 Aiur.protocolVersionV7
    Aiur.digestBytesBlake2b512 true 4 8 ⟨3, 0⟩ ⟨0, 1, 187, 0, 28⟩ == false
#guard Aiur.meetsSecurityFloorV7Pq128 Aiur.extensionDegreeV7 Aiur.protocolVersionV7
    Aiur.digestBytesBlake2b512 true 4 8 ⟨4, 0⟩ ⟨0, 1, 142, 0, 28⟩ == false

/-- Negative control: rejects `v6` cubic extension `Fp^3` (`extensionDegree = 3`), which is
permanently capped below 96 bits in Model Q1. -/
theorem v7_profile_rejects_fp3 :
    ¬ Security128PqProfile Aiur.extensionDegreeV6 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 4 8
        Aiur.defaultV7InnerCommitmentParameters Aiur.defaultV7InnerFriParameters := by
  simp [Security128PqProfile, Aiur.v7_pq_rejects_v6_fp3]

/-- Negative control: rejects `v6` protocol version (`protocolVersion = 6`). -/
theorem v7_profile_rejects_v6_protocol :
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV6
        Aiur.digestBytesBlake2b512 true 4 8
        Aiur.defaultV7InnerCommitmentParameters Aiur.defaultV7InnerFriParameters := by
  unfold Security128PqProfile; decide

/-- Negative control: rejects 32-byte `BLAKE3-256` (`85.3b` BHT cap). -/
theorem v7_profile_rejects_blake3_32b :
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7 32
        true 4 8
        Aiur.defaultV7InnerCommitmentParameters Aiur.defaultV7InnerFriParameters := by
  simp [Security128PqProfile, Aiur.v7_pq_rejects_blake3_32b]

/-- Negative control: rejects retired 48-byte `BLAKE3-XOF48` (`85.3b` BHT cap from 256b `cv`). -/
theorem v7_profile_rejects_blake3_xof48 :
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7 48
        true 4 8
        Aiur.defaultV7InnerCommitmentParameters Aiur.defaultV7InnerFriParameters := by
  unfold Security128PqProfile; decide

/-- Negative control: rejects unpinned multi-shard batches (`stage1Pinning = false`). -/
theorem v7_profile_rejects_unpinned :
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 false 4 8
        Aiur.defaultV7InnerCommitmentParameters Aiur.defaultV7InnerFriParameters := by
  simp [Security128PqProfile, Aiur.v7_pq_rejects_unpinned]

/-- Negative control: rejects classical `v6` query counts `(lb=2, q=128, qpow=20)` and
`(lb=4, q=58, qpow=28)` under the 128-bit QROM-Q1 floor. -/
theorem v7_profile_rejects_classical_v6_queries :
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 4 8 ⟨2, 0⟩ ⟨8, 4, 128, 0, 20⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 3 8 ⟨4, 0⟩ ⟨8, 3, 58, 0, 28⟩ := by
  unfold Security128PqProfile; decide

/-- Negative control: rejects nonzero Merkle cap height (`capHeight = 1`). -/
theorem v7_profile_rejects_nonzero_cap :
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 4 8 ⟨3, 1⟩ Aiur.defaultV7InnerFriParameters := by
  unfold Security128PqProfile; decide

/-- Finding 15C negative controls: rejects off-preset heuristic PQ-128 parameter combinations
`(lb=3, q=158, qpow=32)`, `(lb=4, q=118, qpow=32)`, `(lb=3, mla=3, lfp=0)`, and `(lb=4, lfp=0)`. -/
theorem v7_profile_rejects_off_preset_bypasses :
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 4 8 ⟨3, 0⟩ ⟨8, 4, 158, 0, 32⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 3 8 ⟨4, 0⟩ ⟨8, 3, 118, 0, 32⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 3 0 ⟨3, 0⟩ ⟨0, 3, 187, 0, 28⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 3 8 ⟨4, 0⟩ ⟨0, 3, 136, 0, 28⟩ := by
  unfold Security128PqProfile; decide

-- Finding 15C executable `#guard` negative controls
#guard Aiur.meetsSecurityFloorV7Pq128 Aiur.extensionDegreeV7 Aiur.protocolVersionV7
    Aiur.digestBytesBlake2b512 true 4 8 ⟨3, 0⟩ ⟨8, 4, 158, 0, 32⟩ == false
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
        Aiur.digestBytesBlake2b512 true 4 8
        Aiur.defaultV7InnerCommitmentParameters Aiur.defaultV7InnerFriParameters ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 4 8 ⟨3, 0⟩ ⟨8, 4, 187, 1, 28⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 4 8 ⟨4, 0⟩ ⟨8, 4, 142, 16, 28⟩ ∧
    ¬ Security128PqProfile Aiur.extensionDegreeV7 Aiur.protocolVersionV7
        Aiur.digestBytesBlake2b512 true 3 8 ⟨4, 0⟩ ⟨8, 3, 137, 0, 28⟩ := by
  unfold Security128PqProfile; decide

#guard Aiur.meetsSecurityFloorV7Pq128 6 Aiur.protocolVersionV7
    Aiur.digestBytesBlake2b512 true 4 8
    Aiur.defaultV7InnerCommitmentParameters Aiur.defaultV7InnerFriParameters == false
#guard Aiur.meetsSecurityFloorV7Pq128 Aiur.extensionDegreeV7 Aiur.protocolVersionV7
    Aiur.digestBytesBlake2b512 true 4 8 ⟨3, 0⟩ ⟨8, 4, 187, 16, 28⟩ == false
#guard Aiur.meetsSecurityFloorV7Pq128 Aiur.extensionDegreeV7 Aiur.protocolVersionV7
    Aiur.digestBytesBlake2b512 true 4 8 ⟨4, 0⟩ ⟨8, 4, 142, 1, 28⟩ == false
#guard Aiur.meetsSecurityFloorV7Pq128 Aiur.extensionDegreeV7 Aiur.protocolVersionV7
    Aiur.digestBytesBlake2b512 true 3 8 ⟨4, 0⟩ ⟨8, 3, 137, 0, 28⟩ == false

/-! ## 2. Concrete Ix Production Shape Ceilings & Conditional QROM-Q1 Lifting Theorems

Each structure below records the exact concrete upper bounds from Ix's production circuit shapes
(`Tests/Fixtures/fri-security/ixvm-2p23.json`):
- `IxVm2p23_64ShShape`: `ixvm-2p23` (247 circuits, `maxLogDegree ≤ 23`, 64 shards)
- `IxVm2p23_4096ShShape`: `ixvm-2p23` (247 circuits, `maxLogDegree ≤ 23`, up to 4,096 shards)
- `IxVmC2p23_64ShShape` / `IxVmC2p23_4096ShShape`: compiled `ixvm-c-2p23` (64 / 4,096 shards)
- `Aggr2p22_16ShShape`: `aggr-2p22` (60 circuits, `maxLogDegree ≤ 22`, 16 shards)
- `Rec2p22_1ShShape`: `rec-2p22` (53 circuits, `maxLogDegree ≤ 22`, 1 shard)
- `Ep1V7Hop4Shape`: Endpoint 1 `ep1-v7-hop4` (1 Plonkish circuit, `maxLogDegree ≤ 23`, 8-ary
  `v7Ep1Q136MultiFriParams`)

For every shape, all five exact-integer `GoldilocksExt5` Johnson-pinned soundness inequalities
(`hC`, `hZ`, `hβ`, `hγ`, `hpin`), the degree bound (`hdeg`), and the LogUp integer-balance ceiling
(`rowItemBound B < Goldilocks.order`) are **discharged by pure Lean kernel arithmetic** (zero
`native_decide`), yielding concrete **conditional** Tier-2 Zhandry compressed-oracle 128-bit PQ
QROM lifting theorems parameterized by `hForge` (NOT standalone byte-verifier extraction). -/

/-- Generic concrete inner-layer `lb = 3` shape ceiling for contractive Pure Protocol `v7`
multi-arity FRI (`logBlowup = 3`, `maxLogArity ∈ {3, 4}`, `logFinalPolyLen = 8`, `numQueries ≥ 187`,
`commitPowBits = 0`, `queryPowBits = 28`, `L = 10`, `C(10,2) = 45`). Explicitly rejects retired
binary `maxLogArity = 1, logFinalPolyLen = 0`. -/
structure InnerShapeBounds (sys : System Goldilocks Digest64) (B : Bounds)
    (maxDeg maxC maxZ maxCoset maxRows maxItems maxLen : ℕ) : Prop where
  hlogBlowup : sys.fri.logBlowup = 3
  hmaxLogArity : sys.fri.maxLogArity = 3 ∨ sys.fri.maxLogArity = 4
  hlogFinalPolyLen : sys.fri.logFinalPolyLen = 8
  hnumQueries : 187 ≤ sys.fri.numQueries
  hcommitPow : sys.fri.commitPowBits = 0
  hqueryPow : sys.fri.queryPowBits = 28
  hmaxLogDegree : sys.maxLogDegree ≤ maxDeg
  hconstraint : constraintBound sys 5 ≤ maxC
  hzeta : zetaBound sys ≤ maxZ
  hcoset : cosetBound sys ≤ maxCoset
  hrows : B.rows ≤ maxRows
  hrowItem : rowItemBound B ≤ maxItems
  hlen : lenBound sys B ≤ maxLen

/-- Generic concrete inner-layer `lb = 4` shape ceiling for contractive Pure Protocol `v7`
multi-arity FRI (`logBlowup = 4`, `maxLogArity ∈ {3, 4}`, `logFinalPolyLen = 8`, `numQueries ≥ 142`,
`commitPowBits = 0`, `queryPowBits = 28`, `L = 14`, `C(14,2) = 91`). -/
structure InnerLb4ShapeBounds (sys : System Goldilocks Digest64) (B : Bounds)
    (maxDeg maxC maxZ maxCoset maxRows maxItems maxLen : ℕ) : Prop where
  hlogBlowup : sys.fri.logBlowup = 4
  hmaxLogArity : sys.fri.maxLogArity = 3 ∨ sys.fri.maxLogArity = 4
  hlogFinalPolyLen : sys.fri.logFinalPolyLen = 8
  hnumQueries : 142 ≤ sys.fri.numQueries
  hcommitPow : sys.fri.commitPowBits = 0
  hqueryPow : sys.fri.queryPowBits = 28
  hmaxLogDegree : sys.maxLogDegree ≤ maxDeg
  hconstraint : constraintBound sys 5 ≤ maxC
  hzeta : zetaBound sys ≤ maxZ
  hcoset : cosetBound sys ≤ maxCoset
  hrows : B.rows ≤ maxRows
  hrowItem : rowItemBound B ≤ maxItems
  hlen : lenBound sys B ≤ maxLen

/-- Generic concrete Endpoint 1 shape ceiling (Protocol `v7` 8-ary `CDHZ25` `q = 136` FRI
`v7Ep1Q136MultiFriParams`: `lb = 4, lfp = 8, mla = 3, q = 136, cpow = 0, qpow = 28`,
`L = 14`, `C(14,2) = 91`). -/
structure Ep1ShapeBounds (sys : System Goldilocks Digest64) (B : Bounds)
    (maxDeg maxC maxZ maxCoset maxRows maxItems maxLen : ℕ) : Prop where
  hfri : sys.fri = v7Ep1Q136MultiFriParams
  hmaxLogDegree : sys.maxLogDegree ≤ maxDeg
  hconstraint : constraintBound sys 5 ≤ maxC
  hzeta : zetaBound sys ≤ maxZ
  hcoset : cosetBound sys ≤ maxCoset
  hrows : B.rows ≤ maxRows
  hrowItem : rowItemBound B ≤ maxItems
  hlen : lenBound sys B ≤ maxLen

/-- Helper: monotonic lift from ceiling inequalities to the five `v7` inner-layer `lb = 3`
hypotheses (`L = 10`, `C(10,2) = 45`). -/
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

/-- Helper: monotonic lift from ceiling inequalities to the five `v7` `lb = 4` inner-layer
hypotheses (`L = 14`, `C(14,2) = 91`). -/
theorem inner_lb4_hypotheses_of_ceilings {sys : System Goldilocks Digest64} {B : Bounds}
    {maxDeg maxC maxZ maxCoset maxRows maxItems maxLen : ℕ}
    (h : InnerLb4ShapeBounds sys B maxDeg maxC maxZ maxCoset maxRows maxItems maxLen)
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

/-- Concrete IxVM `2^23` shape (up to 288 circuits, max lookup width ≤ 264, 64 shards) under contractive Protocol `v7` inner `lb=3` FRI. -/
abbrev IxVm2p23_64ShShape (sys : System Goldilocks Digest64) (B : Bounds) : Prop :=
  InnerShapeBounds sys B 23 5242 209715200 309237645312 160000000000 4398046511104 264

/-- Concrete IxVM `2^23` shape (up to 288 circuits, max lookup width ≤ 264, up to **4,096 shards**) under contractive Protocol `v7` inner `lb=3` FRI. -/
abbrev IxVm2p23_4096ShShape (sys : System Goldilocks Digest64) (B : Bounds) : Prop :=
  InnerShapeBounds sys B 23 5242 209715200 309237645312 10240000000000 281474976710656 264

/-- Concrete IxVM `2^23` shape (up to 288 circuits, max lookup width ≤ 264, up to **4,096 shards**) under contractive Protocol `v7` inner `lb=4` FRI. -/
abbrev IxVm2p23_4096ShLb4Shape (sys : System Goldilocks Digest64) (B : Bounds) : Prop :=
  InnerLb4ShapeBounds sys B 23 5242 209715200 309237645312 10240000000000 281474976710656 264

/-- Concrete auto-grouped compiled IxVM (`ixvm-c-2p23`) shape (up to 910 circuits, max lookup width
≤ 256, 64 shards) under contractive Protocol `v7` inner `lb=3` FRI. -/
abbrev IxVmC2p23_64ShShape (sys : System Goldilocks Digest64) (B : Bounds) : Prop :=
  InnerShapeBounds sys B 23 32768 68719476736 31267361914880 488552529920 8796093022208 256

/-- Concrete auto-grouped compiled IxVM (`ixvm-c-2p23`) shape (up to 910 circuits, max lookup width
≤ 256, up to **4,096 shards**) under contractive Protocol `v7` inner `lb=3` FRI. -/
abbrev IxVmC2p23_4096ShShape (sys : System Goldilocks Digest64) (B : Bounds) : Prop :=
  InnerShapeBounds sys B 23 32768 68719476736 31267361914880 31267361914880 562949953421312 256

/-- Concrete auto-grouped compiled IxVM (`ixvm-c-2p23`) shape (up to 910 circuits, max lookup width
≤ 256, up to **4,096 shards**) under contractive Protocol `v7` inner `lb=4` FRI. -/
abbrev IxVmC2p23_4096ShLb4Shape (sys : System Goldilocks Digest64) (B : Bounds) : Prop :=
  InnerLb4ShapeBounds sys B 23 32768 68719476736 31267361914880 31267361914880 562949953421312 256

/-- Concrete Aggregation `2^22` shape (60 circuits, 16 shards) under contractive Protocol `v7` inner `lb=3` FRI. -/
abbrev Aggr2p22_16ShShape (sys : System Goldilocks Digest64) (B : Bounds) : Prop :=
  InnerShapeBounds sys B 22 6009 104857600 16106127360 3826274304 112147331072 140

/-- Concrete Aggregation `2^22` shape (60 circuits, 16 shards) under contractive Protocol `v7` inner `lb=4` FRI. -/
abbrev Aggr2p22_16ShLb4Shape (sys : System Goldilocks Digest64) (B : Bounds) : Prop :=
  InnerLb4ShapeBounds sys B 22 6009 104857600 16106127360 3826274304 112147331072 140

/-- Concrete Recursion `2^22` shape (53 circuits, 1 shard) under contractive Protocol `v7` inner `lb=3` FRI. -/
abbrev Rec2p22_1ShShape (sys : System Goldilocks Digest64) (B : Bounds) : Prop :=
  InnerShapeBounds sys B 22 6009 104857600 14227079168 209782016 6526864192 140

/-- Concrete Recursion `2^22` shape (53 circuits, 1 shard) under contractive Protocol `v7` inner `lb=4` FRI. -/
abbrev Rec2p22_1ShLb4Shape (sys : System Goldilocks Digest64) (B : Bounds) : Prop :=
  InnerLb4ShapeBounds sys B 22 6009 104857600 14227079168 209782016 6526864192 140

/-- Concrete Endpoint 1 `ep1-v7-hop4` shape (1 Plonkish circuit, `2^23` rows, 8-ary `q=136`
`v7Ep1Q136MultiFriParams`). -/
abbrev Ep1V7Hop4Shape (sys : System Goldilocks Digest64) (B : Bounds) : Prop :=
  Ep1ShapeBounds sys B 23 59 679477248 1073741824 8388608 503317568 8

/-! ### 2.2 Kernel-Checked Integer Discharges (`hC`, `hZ`, `hβ`, `hγ`, `hpin`, `balanceKeyOk < p`) -/

/-- LogUp integer-balance ceiling: even at **4,096 shards** of `ixvm-2p23`, `rowItemBound B` (`≤ 2^48`)
stays strictly below the Goldilocks prime `p = 2^64 - 2^32 + 1` (by `> 15` bits), ensuring
injectivity of natural-number multiplicities in `Fp5Model`. -/
theorem ixVm2p23_4096sh_balance_lt_p {sys : System Goldilocks Digest64} {B : Bounds}
    (h : IxVm2p23_4096ShShape sys B) : rowItemBound B < Goldilocks.order := by
  have h1 : 281474976710656 < Goldilocks.order := by
    unfold Goldilocks.order; decide
  exact lt_of_le_of_lt h.hrowItem h1

/-- Monotonicity bridge from the `4,096`-shard `CDHZ25` query floor (`q ≥ 187`, contractive
`mla ∈ {3, 4}, lfp = 8`) to the underlying `CryptixProofs.CertiFRI` theorem floor (`q ≥ 174`)
and LogUp balance bound `< p`. -/
theorem v7_cdhz25_4096_inner_lb3_monotonic {sys : System Goldilocks Digest64} {B : Bounds}
    (hshape : IxVm2p23_4096ShShape sys B) :
    174 ≤ sys.fri.numQueries ∧ 0 < sys.fri.maxLogArity ∧
      B.rows ≤ 10240000000000 ∧ rowItemBound B < Goldilocks.order :=
  ⟨by have := hshape.hnumQueries; omega,
   by rcases hshape.hmaxLogArity with h3 | h4 <;> omega,
   hshape.hrows,
   ixVm2p23_4096sh_balance_lt_p hshape⟩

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
`ixvm-2p23` at **4,096 shards** (`lb = 3`, `L = 10`). -/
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
    (v7_nat_bound_of_le_pow58 (by decide))
    (v7_nat_bound_of_le_pow56 (by decide))

/-- Pure-kernel discharge of all five `GoldilocksExt5` Johnson-pinned inequalities for
`ixvm-2p23` at **4,096 shards** (`lb = 4`, `L = 14`). -/
theorem ixVm2p23_4096sh_lb4_hypotheses {sys : System Goldilocks Digest64} {B : Bounds}
    (h : IxVm2p23_4096ShLb4Shape sys B) :
    sys.maxLogDegree ≤ 23 ∧
    4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5 :=
  inner_lb4_hypotheses_of_ceilings h
    (by decide)
    (v7_nat_bound_of_le_pow56 (by decide))
    (v7_nat_bound_of_le_pow56 (by decide))
    (v7_nat_bound_of_le_pow56 (by decide))
    (v7_nat_bound_of_le_pow58 (by decide))
    (v7_nat_bound_of_le_pow56 (by decide))

/-- Pure-kernel discharge of all five inequalities for `ixvm-2p23` at 64 shards (`lb = 3`). -/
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
auto-grouped compiled `ixvm-c-2p23` at **4,096 shards** (`lb = 3`, `L = 10`). -/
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

/-- Pure-kernel discharge of all five `GoldilocksExt5` Johnson-pinned inequalities for
auto-grouped compiled `ixvm-c-2p23` at **4,096 shards** (`lb = 4`, `L = 14`). -/
theorem ixVmC2p23_4096sh_lb4_hypotheses {sys : System Goldilocks Digest64} {B : Bounds}
    (h : IxVmC2p23_4096ShLb4Shape sys B) :
    sys.maxLogDegree ≤ 23 ∧
    4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5 :=
  inner_lb4_hypotheses_of_ceilings h
    (by decide)
    (v7_nat_bound_of_le_pow56 (by decide))
    (v7_nat_bound_of_le_pow56 (by decide))
    (v7_nat_bound_of_le_pow56 (by decide))
    (v7_nat_bound_of_le_pow58 (by decide))
    (v7_nat_bound_of_le_pow56 (by decide))

/-- Pure-kernel discharge of all five inequalities for auto-grouped compiled `ixvm-c-2p23`
at 64 shards (`lb = 3`). -/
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

/-- Pure-kernel discharge of all five inequalities for `aggr-2p22` (16 shards, `lb = 3`). -/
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

/-- Pure-kernel discharge of all five inequalities for `aggr-2p22` (16 shards, `lb = 4`). -/
theorem aggr2p22_16sh_lb4_hypotheses {sys : System Goldilocks Digest64} {B : Bounds}
    (h : Aggr2p22_16ShLb4Shape sys B) :
    sys.maxLogDegree ≤ 23 ∧
    4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5 :=
  inner_lb4_hypotheses_of_ceilings h
    (by decide)
    (v7_nat_bound_of_le_pow56 (by decide))
    (v7_nat_bound_of_le_pow56 (by decide))
    (v7_nat_bound_of_le_pow56 (by decide))
    (v7_nat_bound_of_le_pow56 (by decide))
    (v7_nat_bound_of_le_pow56 (by decide))

/-- Pure-kernel discharge of all five inequalities for `rec-2p22` (1 shard, `lb = 3`). -/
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

/-- Pure-kernel discharge of all five inequalities for `rec-2p22` (1 shard, `lb = 4`). -/
theorem rec2p22_1sh_lb4_hypotheses {sys : System Goldilocks Digest64} {B : Bounds}
    (h : Rec2p22_1ShLb4Shape sys B) :
    sys.maxLogDegree ≤ 23 ∧
    4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5 ∧
    4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Goldilocks.order ^ 5 :=
  aggr2p22_16sh_lb4_hypotheses
    { h with
      hcoset := h.hcoset.trans (by decide)
      hrows := h.hrows.trans (by decide)
      hrowItem := h.hrowItem.trans (by decide) }

/-- Pure-kernel discharge of all five inequalities for Endpoint 1 `ep1-v7-hop4` (8-ary `q=136` FRI). -/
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

/-! ### 2.3 Conditional Tier-2 Zhandry Compressed-Oracle 128-Bit PQ QROM Lifting on Ix Shapes

**Honest scope:** every `*_of_forge_implies_flip` theorem below is a **conditional QROM lifting
lemma parameterized by `hForge`** (an abstract assumption that `Forge` implies a `DbHasFlip` on
the Stage-1-pinned multi-arity IOP or a `Digest64` collision). They are NOT standalone byte-level
verifier extraction theorems. -/

/-- **Conditional 128-Bit PQ QROM-Q1 Lifting Lemma for `ixvm-2p23` (64 shards, contractive
Protocol `v7` inner `lb = 3`, `mla ∈ {3, 4}, lfp = 8`):** parameterized by `hForge` (not
standalone byte-verifier extraction); instantiates `qrom_soundness_v7_inner_lb3_multi_128`. -/
theorem ixVm2p23_64sh_qrom_128_pq_of_forge_implies_flip
    {fslots slots width : ℕ}
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hshape : IxVm2p23_64ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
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
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r
        (sdoomedPinnedMultiV7InnerLb3 (fslots := fslots) (slots := slots) (width := width)
          sys V_var B)
        decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  obtain ⟨hdeg, hC, hZ, hβ, hγ, hpin⟩ := ixVm2p23_64sh_hypotheses hshape
  exact qrom_soundness_v7_inner_lb3_multi_128 sys V_var B
    hshape.hlogBlowup (by have := hshape.hnumQueries; omega) hshape.hqueryPow hdeg
    (by rcases hshape.hmaxLogArity with h3 | h4 <;> omega)
    hC hZ hβ hγ hpin hfslots hslots
    (by rw [hshape.hcommitPow]; omega) (by rw [hshape.hqueryPow]; omega) hwidth r
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- Conditional sub-unit QROM lifting corollary for `ixvm-2p23` (64 shards, contractive
`lb = 3`, parameterized by `hForge`): `measProb Forge < 1` at `Q + Nv ≤ 2 ^ 128`. -/
theorem ixVm2p23_64sh_qrom_128_pq_sub_one_of_forge_implies_flip
    {fslots slots width : ℕ}
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hshape : IxVm2p23_64ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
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
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r
        (sdoomedPinnedMultiV7InnerLb3 (fslots := fslots) (slots := slots) (width := width)
          sys V_var B)
        decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) < 1 := by
  obtain ⟨hdeg, hC, hZ, hβ, hγ, hpin⟩ := ixVm2p23_64sh_hypotheses hshape
  exact qrom_soundness_v7_inner_lb3_multi_128_sub_one sys V_var B
    hshape.hlogBlowup (by have := hshape.hnumQueries; omega) hshape.hqueryPow hdeg
    (by rcases hshape.hmaxLogArity with h3 | h4 <;> omega)
    hC hZ hβ hγ hpin hfslots hslots
    (by rw [hshape.hcommitPow]; omega) (by rw [hshape.hqueryPow]; omega) hwidth r
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- **Conditional 128-Bit PQ QROM-Q1 Lifting Lemma for `ixvm-2p23` up to 4,096 shards
(contractive `lb = 3`, `mla ∈ {3, 4}, lfp = 8`, parameterized by `hForge`).** -/
theorem ixVm2p23_4096sh_qrom_128_pq_of_forge_implies_flip
    {fslots slots width : ℕ}
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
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
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r
        (sdoomedPinnedMultiV7InnerLb3 (fslots := fslots) (slots := slots) (width := width)
          sys V_var B)
        decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  obtain ⟨hdeg, hC, hZ, hβ, hγ, hpin⟩ := ixVm2p23_4096sh_hypotheses hshape
  exact qrom_soundness_v7_inner_lb3_multi_128 sys V_var B
    hshape.hlogBlowup (by have := hshape.hnumQueries; omega) hshape.hqueryPow hdeg
    (by rcases hshape.hmaxLogArity with h3 | h4 <;> omega)
    hC hZ hβ hγ hpin hfslots hslots
    (by rw [hshape.hcommitPow]; omega) (by rw [hshape.hqueryPow]; omega) hwidth r
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- **Conditional 128-Bit PQ QROM-Q1 Lifting Lemma for `ixvm-2p23` up to 4,096 shards
(contractive `lb = 4`, `mla ∈ {3, 4}, lfp = 8, q ≥ 142`, parameterized by `hForge`).** -/
theorem ixVm2p23_4096sh_lb4_qrom_128_pq_of_forge_implies_flip
    {fslots slots width : ℕ}
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hshape : IxVm2p23_4096ShLb4Shape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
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
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r
        (sdoomedPinnedMultiV7Lb4 (fslots := fslots) (slots := slots) (width := width)
          sys V_var B)
        decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  obtain ⟨hdeg, hC, hZ, hβ, hγ, hpin⟩ := ixVm2p23_4096sh_lb4_hypotheses hshape
  exact qrom_soundness_v7_inner_lb4_multi_128 sys V_var B
    hshape.hlogBlowup (by rw [hshape.hlogFinalPolyLen]) (by have := hshape.hnumQueries; omega)
    hshape.hqueryPow hdeg (by rcases hshape.hmaxLogArity with h3 | h4 <;> omega)
    hC hZ hβ hγ hpin hfslots hslots
    (by rw [hshape.hcommitPow]; omega) (by rw [hshape.hqueryPow]; omega) hwidth r
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- **Conditional 128-Bit PQ QROM-Q1 Lifting Lemma for compiled `ixvm-c-2p23` (64 shards,
contractive Protocol `v7` inner `lb = 3`, `mla ∈ {3, 4}, lfp = 8`, parameterized by `hForge`).** -/
theorem ixVmC2p23_64sh_qrom_128_pq_of_forge_implies_flip
    {fslots slots width : ℕ}
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hshape : IxVmC2p23_64ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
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
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r
        (sdoomedPinnedMultiV7InnerLb3 (fslots := fslots) (slots := slots) (width := width)
          sys V_var B)
        decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  obtain ⟨hdeg, hC, hZ, hβ, hγ, hpin⟩ := ixVmC2p23_64sh_hypotheses hshape
  exact qrom_soundness_v7_inner_lb3_multi_128 sys V_var B
    hshape.hlogBlowup (by have := hshape.hnumQueries; omega) hshape.hqueryPow hdeg
    (by rcases hshape.hmaxLogArity with h3 | h4 <;> omega)
    hC hZ hβ hγ hpin hfslots hslots
    (by rw [hshape.hcommitPow]; omega) (by rw [hshape.hqueryPow]; omega) hwidth r
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- Conditional sub-unit QROM lifting corollary for compiled `ixvm-c-2p23` (64 shards,
contractive `lb = 3`, parameterized by `hForge`): `measProb Forge < 1` at `Q + Nv ≤ 2 ^ 128`. -/
theorem ixVmC2p23_64sh_qrom_128_pq_sub_one_of_forge_implies_flip
    {fslots slots width : ℕ}
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hshape : IxVmC2p23_64ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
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
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r
        (sdoomedPinnedMultiV7InnerLb3 (fslots := fslots) (slots := slots) (width := width)
          sys V_var B)
        decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) < 1 := by
  obtain ⟨hdeg, hC, hZ, hβ, hγ, hpin⟩ := ixVmC2p23_64sh_hypotheses hshape
  exact qrom_soundness_v7_inner_lb3_multi_128_sub_one sys V_var B
    hshape.hlogBlowup (by have := hshape.hnumQueries; omega) hshape.hqueryPow hdeg
    (by rcases hshape.hmaxLogArity with h3 | h4 <;> omega)
    hC hZ hβ hγ hpin hfslots hslots
    (by rw [hshape.hcommitPow]; omega) (by rw [hshape.hqueryPow]; omega) hwidth r
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- **Conditional 128-Bit PQ QROM-Q1 Lifting Lemma for compiled `ixvm-c-2p23` up to 4,096 shards
(contractive `lb = 3`, `mla ∈ {3, 4}, lfp = 8`, parameterized by `hForge`).** -/
theorem ixVmC2p23_4096sh_qrom_128_pq_of_forge_implies_flip
    {fslots slots width : ℕ}
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hshape : IxVmC2p23_4096ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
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
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r
        (sdoomedPinnedMultiV7InnerLb3 (fslots := fslots) (slots := slots) (width := width)
          sys V_var B)
        decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  obtain ⟨hdeg, hC, hZ, hβ, hγ, hpin⟩ := ixVmC2p23_4096sh_hypotheses hshape
  exact qrom_soundness_v7_inner_lb3_multi_128 sys V_var B
    hshape.hlogBlowup (by have := hshape.hnumQueries; omega) hshape.hqueryPow hdeg
    (by rcases hshape.hmaxLogArity with h3 | h4 <;> omega)
    hC hZ hβ hγ hpin hfslots hslots
    (by rw [hshape.hcommitPow]; omega) (by rw [hshape.hqueryPow]; omega) hwidth r
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- Conditional sub-unit QROM lifting corollary for compiled `ixvm-c-2p23` up to 4,096 shards
(contractive `lb = 3`, parameterized by `hForge`): `measProb Forge < 1` at `Q + Nv ≤ 2 ^ 128`. -/
theorem ixVmC2p23_4096sh_qrom_128_pq_sub_one_of_forge_implies_flip
    {fslots slots width : ℕ}
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hshape : IxVmC2p23_4096ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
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
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r
        (sdoomedPinnedMultiV7InnerLb3 (fslots := fslots) (slots := slots) (width := width)
          sys V_var B)
        decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) < 1 := by
  obtain ⟨hdeg, hC, hZ, hβ, hγ, hpin⟩ := ixVmC2p23_4096sh_hypotheses hshape
  exact qrom_soundness_v7_inner_lb3_multi_128_sub_one sys V_var B
    hshape.hlogBlowup (by have := hshape.hnumQueries; omega) hshape.hqueryPow hdeg
    (by rcases hshape.hmaxLogArity with h3 | h4 <;> omega)
    hC hZ hβ hγ hpin hfslots hslots
    (by rw [hshape.hcommitPow]; omega) (by rw [hshape.hqueryPow]; omega) hwidth r
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- **Conditional 128-Bit PQ QROM-Q1 Lifting Lemma for compiled `ixvm-c-2p23` up to 4,096 shards
(contractive `lb = 4`, `mla ∈ {3, 4}, lfp = 8, q ≥ 142`, parameterized by `hForge`).** -/
theorem ixVmC2p23_4096sh_lb4_qrom_128_pq_of_forge_implies_flip
    {fslots slots width : ℕ}
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hshape : IxVmC2p23_4096ShLb4Shape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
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
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r
        (sdoomedPinnedMultiV7Lb4 (fslots := fslots) (slots := slots) (width := width)
          sys V_var B)
        decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  obtain ⟨hdeg, hC, hZ, hβ, hγ, hpin⟩ := ixVmC2p23_4096sh_lb4_hypotheses hshape
  exact qrom_soundness_v7_inner_lb4_multi_128 sys V_var B
    hshape.hlogBlowup (by rw [hshape.hlogFinalPolyLen]) (by have := hshape.hnumQueries; omega)
    hshape.hqueryPow hdeg (by rcases hshape.hmaxLogArity with h3 | h4 <;> omega)
    hC hZ hβ hγ hpin hfslots hslots
    (by rw [hshape.hcommitPow]; omega) (by rw [hshape.hqueryPow]; omega) hwidth r
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- **Conditional 128-Bit PQ QROM-Q1 Lifting Lemma for `aggr-2p22` (16 shards, contractive
Protocol `v7` inner `lb = 3`, `mla ∈ {3, 4}, lfp = 8`, parameterized by `hForge`).** -/
theorem aggr2p22_16sh_qrom_128_pq_of_forge_implies_flip
    {fslots slots width : ℕ}
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hshape : Aggr2p22_16ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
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
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r
        (sdoomedPinnedMultiV7InnerLb3 (fslots := fslots) (slots := slots) (width := width)
          sys V_var B)
        decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  obtain ⟨hdeg, hC, hZ, hβ, hγ, hpin⟩ := aggr2p22_16sh_hypotheses hshape
  exact qrom_soundness_v7_inner_lb3_multi_128 sys V_var B
    hshape.hlogBlowup (by have := hshape.hnumQueries; omega) hshape.hqueryPow hdeg
    (by rcases hshape.hmaxLogArity with h3 | h4 <;> omega)
    hC hZ hβ hγ hpin hfslots hslots
    (by rw [hshape.hcommitPow]; omega) (by rw [hshape.hqueryPow]; omega) hwidth r
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- **Conditional 128-Bit PQ QROM-Q1 Lifting Lemma for `aggr-2p22` (16 shards, contractive
Protocol `v7` inner `lb = 4`, `mla ∈ {3, 4}, lfp = 8`, parameterized by `hForge`).** -/
theorem aggr2p22_16sh_lb4_qrom_128_pq_of_forge_implies_flip
    {fslots slots width : ℕ}
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hshape : Aggr2p22_16ShLb4Shape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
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
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r
        (sdoomedPinnedMultiV7Lb4 (fslots := fslots) (slots := slots) (width := width)
          sys V_var B)
        decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  obtain ⟨hdeg, hC, hZ, hβ, hγ, hpin⟩ := aggr2p22_16sh_lb4_hypotheses hshape
  exact qrom_soundness_v7_inner_lb4_multi_128 sys V_var B
    hshape.hlogBlowup (by rw [hshape.hlogFinalPolyLen]) (by have := hshape.hnumQueries; omega)
    hshape.hqueryPow hdeg (by rcases hshape.hmaxLogArity with h3 | h4 <;> omega)
    hC hZ hβ hγ hpin hfslots hslots
    (by rw [hshape.hcommitPow]; omega) (by rw [hshape.hqueryPow]; omega) hwidth r
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- **Conditional 128-Bit PQ QROM-Q1 Lifting Lemma for `rec-2p22` (1 shard, contractive
Protocol `v7` inner `lb = 3`, `mla ∈ {3, 4}, lfp = 8`, parameterized by `hForge`).** -/
theorem rec2p22_1sh_qrom_128_pq_of_forge_implies_flip
    {fslots slots width : ℕ}
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hshape : Rec2p22_1ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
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
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r
        (sdoomedPinnedMultiV7InnerLb3 (fslots := fslots) (slots := slots) (width := width)
          sys V_var B)
        decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  obtain ⟨hdeg, hC, hZ, hβ, hγ, hpin⟩ := rec2p22_1sh_hypotheses hshape
  exact qrom_soundness_v7_inner_lb3_multi_128 sys V_var B
    hshape.hlogBlowup (by have := hshape.hnumQueries; omega) hshape.hqueryPow hdeg
    (by rcases hshape.hmaxLogArity with h3 | h4 <;> omega)
    hC hZ hβ hγ hpin hfslots hslots
    (by rw [hshape.hcommitPow]; omega) (by rw [hshape.hqueryPow]; omega) hwidth r
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- **Conditional 128-Bit PQ QROM-Q1 Lifting Lemma for `rec-2p22` (1 shard, contractive
Protocol `v7` inner `lb = 4`, `mla ∈ {3, 4}, lfp = 8`, parameterized by `hForge`).** -/
theorem rec2p22_1sh_lb4_qrom_128_pq_of_forge_implies_flip
    {fslots slots width : ℕ}
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Goldilocks Digest64) (V_var : Variant Goldilocks GoldilocksExt5 Digest64)
    (B : Bounds) (r : ℕ)
    (hshape : Rec2p22_1ShLb4Shape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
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
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasFlip r
        (sdoomedPinnedMultiV7Lb4 (fslots := fslots) (slots := slots) (width := width)
          sys V_var B)
        decodeChal extractChal s.2 ∨
      DbHasCollision obs s.2) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  obtain ⟨hdeg, hC, hZ, hβ, hγ, hpin⟩ := rec2p22_1sh_lb4_hypotheses hshape
  exact qrom_soundness_v7_inner_lb4_multi_128 sys V_var B
    hshape.hlogBlowup (by rw [hshape.hlogFinalPolyLen]) (by have := hshape.hnumQueries; omega)
    hshape.hqueryPow hdeg (by rcases hshape.hmaxLogArity with h3 | h4 <;> omega)
    hC hZ hβ hγ hpin hfslots hslots
    (by rw [hshape.hcommitPow]; omega) (by rw [hshape.hqueryPow]; omega) hwidth r
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- **Conditional 128-Bit PQ QROM-Q1 Lifting Lemma for Endpoint 1 `ep1-v7-hop4`**
(8-ary `v7Ep1Q136MultiFriParams`, `lb = 4`, `lfp = 8`, `mla = 3`, `q = 136`, `qpow = 28`,
`θ = 287/1024`, `L = 14`): parameterized by `hForge` (not standalone byte-verifier extraction);
directly instantiates `qrom_soundness_v7_ep1_q136_128` over Zhandry's compressed oracle. -/
theorem ep1V7Hop4_qrom_128_pq_of_forge_implies_flip
    {fslots slots width : ℕ}
    (sys : System Goldilocks Digest64)
    (V : Variant Goldilocks GoldilocksExt5 Digest64) (B : Bounds)
    (hshape : Ep1V7Hop4Shape sys B)
    (hfslots : 32 ≤ fslots) (hslots : 137 ≤ slots) (hwidth : 32 ≤ width) (r : ℕ)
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
  exact qrom_soundness_v7_ep1_q136_128 sys V B hshape.hfri hdeg
    hC hZ hβ hγ hpin hfslots hslots hwidth r
    decodeChal extractChal hExtract obs hObs hV alg hO hN Forge hForge

/-- Conditional sub-unit QROM lifting corollary for Endpoint 1 `ep1-v7-hop4` (`q = 136`,
parameterized by `hForge`): `measProb Forge < 1` at `Q + Nv ≤ 2 ^ 128`. -/
theorem ep1V7Hop4_qrom_128_pq_sub_one_of_forge_implies_flip
    {fslots slots width : ℕ}
    (sys : System Goldilocks Digest64)
    (V : Variant Goldilocks GoldilocksExt5 Digest64) (B : Bounds)
    (hshape : Ep1V7Hop4Shape sys B)
    (hfslots : 32 ≤ fslots) (hslots : 137 ≤ slots) (hwidth : 32 ≤ width) (r : ℕ)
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
  exact qrom_soundness_v7_ep1_q136_128_sub_one sys V B hshape.hfri hdeg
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

Every theorem across the Pure Protocol `v7` / `v7-zk` post-quantum stack — field irreducibility,
`BLAKE2b-512` domain separation & transcript injectivity, Tier-1 QROM arithmetic, Tier-2 Zhandry
compressed-oracle lifting, unconditional `CurveListCA Fp5Model`, Stage-1-pinned contractive
multi-arity (`mla ∈ {3, 4}, lfp = 8`) tensor STARK `RbrSound`, and all concrete Ix
production-shape conditional QROM-Q1 lifting theorems — is mechanically verified here to use
strictly Lean's standard axioms (zero `sorry`, zero `native_decide`, zero `bv_decide`, zero
custom axioms). -/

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

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.rbrSound_sdoomedPinnedMulti_v7_inner_lb3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.rbrSound_sdoomedPinnedMulti_v7_inner_lb3

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.rbrSound_sdoomedPinnedMulti_v7_inner_lb4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.rbrSound_sdoomedPinnedMulti_v7_inner_lb4

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.rbrSound_sdoomedPinnedMulti_v7_ep1_q136' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.rbrSound_sdoomedPinnedMulti_v7_ep1_q136

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_inner_lb3_multi_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_inner_lb3_multi_128

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_inner_lb4_multi_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_inner_lb4_multi_128

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_ep1_q136_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt5.qrom_soundness_v7_ep1_q136_128

/-- info: 'Ix.Cert.Security.Pq128.v7_cdhz25_4096_profiles_and_rejections' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.Pq128.v7_cdhz25_4096_profiles_and_rejections

/-- info: 'Ix.Cert.Security.Pq128.v7_profile_rejects_retired_mla1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.Pq128.v7_profile_rejects_retired_mla1

/-- info: 'Ix.Cert.Security.Pq128.v7_cdhz25_4096_inner_lb3_union_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.Pq128.v7_cdhz25_4096_inner_lb3_union_bound

/-- info: 'Ix.Cert.Security.Pq128.v7_cdhz25_4096_inner_lb4_union_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.Pq128.v7_cdhz25_4096_inner_lb4_union_bound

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

/-- info: 'Ix.Cert.Security.Pq128.ixVm2p23_4096sh_lb4_qrom_128_pq_of_forge_implies_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.Pq128.ixVm2p23_4096sh_lb4_qrom_128_pq_of_forge_implies_flip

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

/-- info: 'Ix.Cert.Security.Pq128.ixVmC2p23_4096sh_lb4_qrom_128_pq_of_forge_implies_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.Pq128.ixVmC2p23_4096sh_lb4_qrom_128_pq_of_forge_implies_flip

/-- info: 'Ix.Cert.Security.Pq128.aggr2p22_16sh_qrom_128_pq_of_forge_implies_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.Pq128.aggr2p22_16sh_qrom_128_pq_of_forge_implies_flip

/-- info: 'Ix.Cert.Security.Pq128.aggr2p22_16sh_lb4_qrom_128_pq_of_forge_implies_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.Pq128.aggr2p22_16sh_lb4_qrom_128_pq_of_forge_implies_flip

/-- info: 'Ix.Cert.Security.Pq128.rec2p22_1sh_qrom_128_pq_of_forge_implies_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.Pq128.rec2p22_1sh_qrom_128_pq_of_forge_implies_flip

/-- info: 'Ix.Cert.Security.Pq128.rec2p22_1sh_lb4_qrom_128_pq_of_forge_implies_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Security.Pq128.rec2p22_1sh_lb4_qrom_128_pq_of_forge_implies_flip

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
