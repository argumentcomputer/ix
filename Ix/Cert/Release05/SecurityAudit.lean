import Ix.Aiur.Parameters
import CertiFriProofs.P3.GoldilocksExt3Qrom64
import CertiFriProofs.P3.VerifyBytesPinnedMultiKeyed
import CertiFriProofs.Audit05Qrom64

/-! # Ix Release `0.5` Security Audit (`Ix.Cert.Release05.SecurityAudit`)

Mechanically pins (via `#guard_msgs` on `#print axioms`) the Ix Release `0.5` classical and
post-quantum security stack for **shipped Protocol `v6` + Stage-1 Pinning** (`Goldilocks^3` +
32-byte `BLAKE3-256` + `FriBatching::Tensor` + `stage_1_pinning = 1`), and discharges every
concrete system-size, degree, tensor-challenge-cap, and LogUp integer-balance hypothesis
(`hC`, `hZ`, `hβ`, `hγ`, `hpin`, `hdeg`, `hk`, and `rowItemBound B < Goldilocks.order`) by pure
Lean kernel arithmetic (zero `native_decide`, zero `bv_decide`, zero `sorry`) across all five
concrete Ix production shapes:
- `ixvm-2p23` (247 circuits, `maxLogDegree ≤ 23`, 64 shards and up to **4,096 shards**)
- `aggr-2p22` (60 circuits, `maxLogDegree ≤ 22`, 16 shards)
- `rec-2p22` (53 circuits, `maxLogDegree ≤ 22`, 1 shard)
- `ep1-v6-hop4` (1 Plonkish circuit, `maxLogDegree ≤ 23`, 8-ary `compact400KBBalanced`): the
  outer shape of the Plonkish shrinker, which was removed (`ab8827bcc0`); the shipped Aiur v3
  shrinker's outer system is not this shape and its outer proof is unpinned (one shard)

### Shipped Release `0.5` Cryptographic Specification
- **Base field:** Goldilocks `Fp`, `p = 2^64 - 2^32 + 1` (2-adicity `32`).
- **Extension field:** `Goldilocks^3 = Fp[X] / (X^3 - X - 1)` (`|Fp3Model| = p^3 ≈ 2^192.00`).
- **Hash / Merkle / Transcript:** 32-byte `BLAKE3-256` with native `derive_key` domain separation
  (`Fintype.card CertiFri.P3.Digest = 2^256`).
- **FRI batching:** `FriBatching::Tensor` (multilinear tensor batching).
- **Multi-shard LogUp:** Mandatory **Stage-1 pinning** (`stage_1_pinning = 1`), closing
  Johnson-regime multi-shard integer LogUp balance without `L^(#circuits * S)` blowup.
- **Shipped FRI parameters (zero query-count churn):**
  - **Inner layers (IxVM, Recursion, Aggregation):** `(lb=2, q=128, cpow=0, qpow=20,
    maxLogArity=1, logFinalPolyLen=0, capHeight=0)`, tightened in `CertiFRI` to
    `θ = 553 / 1024`, `L = 7`, `C(7,2) = 21`, `ε_rbr ≤ (3/4) / 2^133`.
  - **Transparent Endpoint 1 (`--stark-128`, `compact400KBBalanced`):** `(lb=4, q=58, cpow=0,
    qpow=28, maxLogArity=3, logFinalPolyLen=8, capHeight=0)`, tightened in `CertiFRI` to
    `θ = 289 / 1024`, `L = 13`, `C(13,2) = 78`, `ε_rbr ≤ (3/4) / 2^133`.

### Security Guarantees Established (Zero Custom Axioms)
1. **Classical ROM (`≥ 127.71` bits ideal sponge; keyed byte-level at `ε_rbr ≤ (3/4) / 2^133`):**
   - Ideal sponge (`c = 3/2`): `127.71` bits (hash-limited by 32-byte `BLAKE3-256`; literal
     `≤ N / 2^128` for `6 N ≤ 2^128` via `soundness_verifyBatchPinnedPrunedSpongeJ_v6_553_133_digest32`
     and `soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ep1_289_133_digest32`).
   - Keyed byte-level verifier (`Profile.verifyBytesPinned`, directly executed by `ix verify` and
     `verify-multistark`): `verifyBytesPinned_soundness_v6_553_keyed_133` /
     `verifyBytesPinned_soundness_v6_553_keyed_133_bounded` (RBR term `(5 M₀ + S · shardQ) / 2^133`)
     and `verifyBytesPinned_soundness_ep1Balanced_keyed_checked`.
2. **Post-Quantum QROM (`≥ 64` bits unconditional QROM-Q1, matching/beating Ethereum LeanVM's
   `125b / 62b`):**
   - Compressed-oracle `ForgePinned` soundness: `measProb ForgePinned ≤ ((Q + Nv) / 2^64)^2`
     (and `< 1` at `Q + Nv ≤ 2^64`) directly for `verifyBatchTensorPinned` (inner `v6`) and
     `verifyBatchTensorMultiArityPinned` (EP1 `compact400KBBalanced`).
   - Standard-QRO corollary via Zhandry's Lemma 5 (`stdQro64_verifyBatchTensorPinned_v6`,
     `stdQro64_verifyBatchTensorMultiArityPinned_ep1`), bounding uniform average acceptance over
     all classical random oracles `H : X → Y`.

### Honest Scope Boundaries
- 32-byte `BLAKE3-256` does **not** clear `128.0` bits classical (`3 * (2^128)^2 / 2^257 = 3/2 > 1`;
  exact ceiling is `127.71` bits) and does **not** clear `128` bits QROM (`84.00b` BHT / `83.00b`
  CMS19). `Goldilocks^3` (`p^3 < 2^192`) cannot clear `100` bits QROM. These negative controls
  are proved explicitly below.
- Scope covers **transparent STARK layers only** (IxVM, Recursion, Aggregation, and transparent
  Endpoint 1 `--stark-128`). Hiding Endpoint 1 (`--stark-128-zk`, `v6-zk`) and pairing Endpoints
  2 & 3 (BLS12-381 / BN254 KZG+PLONK/Groth16, 0 bits PQ) are outside Release 0.5 PQ scope.
- Every theorem pinned below depends strictly on `[propext, Classical.choice, Quot.sound]` —
  zero `sorry`, zero `native_decide`, zero `bv_decide`, and zero custom axioms.
-/

namespace Ix.Cert.Release05

open CertiFri CertiFri.P3 CertiFri.P3.GoldilocksExt3 CertiFri.P3.VerifyBytesPinnedMultiKeyed
  CertiFri.Qrom CertiFri.Stark CertiFri.Stark.Model CertiFri.Exec.Stark CertiFri.Oracle
  CertiFri.Oracle.OracleComp CertiFri.Fri CertiFri.Audit05Qrom64

/-! ## 1. Release `0.5` Parameter Profile Predicates & Honest Negative Controls -/

/-- Digest width in bytes of shipped 32-byte `BLAKE3-256`. -/
def digestBytesBlake3 : ℕ := 32

/-- Release `0.5` inner binary `v6` parameter profile predicate (`Goldilocks^3`, Protocol `v6`,
32-byte `BLAKE3-256`, mandatory `stage_1_pinning = 1`, `Aiur.meetsSecurityFloor`). -/
def Release05InnerProfile (extDeg protoVer digestBytes stage1Pinning : ℕ)
    (cp : Aiur.CommitmentParameters) (fp : Aiur.FriParameters) : Prop :=
  extDeg = Aiur.extensionDegreeV6 ∧
  protoVer = Aiur.protocolVersionV6 ∧
  digestBytes = digestBytesBlake3 ∧
  stage1Pinning = Aiur.stage1PinningV6 ∧
  Aiur.meetsSecurityFloor cp fp = true

/-- Release `0.5` transparent Endpoint 1 (`compact400KBBalanced`) parameter profile predicate
(`Goldilocks^3`, Protocol `v6`, 32-byte `BLAKE3-256`, mandatory `stage_1_pinning = 1`,
`lb = 4, cap = 0, lfp = 8, mla = 3, q = 58, cpow = 0, qpow = 28`). -/
def Release05Ep1BalancedProfile (extDeg protoVer digestBytes stage1Pinning : ℕ)
    (cp : Aiur.CommitmentParameters) (fp : Aiur.FriParameters) : Prop :=
  extDeg = Aiur.extensionDegreeV6 ∧
  protoVer = Aiur.protocolVersionV6 ∧
  digestBytes = digestBytesBlake3 ∧
  stage1Pinning = Aiur.stage1PinningV6 ∧
  cp = ⟨4, 0⟩ ∧
  fp = ⟨8, 3, 58, 0, 28⟩

/-- Positive control: shipped `Aiur.defaultCommitmentParameters` + `Aiur.defaultFriParameters`
`(lb=2, q=128, cpow=0, qpow=20)` with `stage_1_pinning = 1` satisfies `Release05InnerProfile`. -/
theorem release05_inner_default_ok :
    Release05InnerProfile Aiur.extensionDegreeV6 Aiur.protocolVersionV6 digestBytesBlake3
      Aiur.stage1PinningV6 Aiur.defaultCommitmentParameters Aiur.defaultFriParameters := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  decide

/-- Positive control: shipped transparent Endpoint 1 `compact400KBBalanced` `(lb=4, q=58, qpow=28)`
with `stage_1_pinning = 1` satisfies `Release05Ep1BalancedProfile`. -/
theorem release05_ep1_balanced_ok :
    Release05Ep1BalancedProfile Aiur.extensionDegreeV6 Aiur.protocolVersionV6 digestBytesBlake3
      Aiur.stage1PinningV6 ⟨4, 0⟩ ⟨8, 3, 58, 0, 28⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Negative control: unpinned (`stage_1_pinning = 0`) is rejected by Release `0.5` profiles. -/
theorem negControl_release05_rejects_unpinned :
    ¬ Release05InnerProfile Aiur.extensionDegreeV6 Aiur.protocolVersionV6 digestBytesBlake3 0
        Aiur.defaultCommitmentParameters Aiur.defaultFriParameters ∧
    ¬ Release05Ep1BalancedProfile Aiur.extensionDegreeV6 Aiur.protocolVersionV6
        digestBytesBlake3 0 ⟨4, 0⟩ ⟨8, 3, 58, 0, 28⟩ := by
  constructor <;> intro ⟨_, _, _, hpin, _⟩ <;> simp [Aiur.stage1PinningV6] at hpin

/-- Negative control: retired `Fp^2` (`extension_degree = 2`) is rejected. -/
theorem negControl_release05_rejects_fp2 :
    ¬ Release05InnerProfile 2 Aiur.protocolVersionV6 digestBytesBlake3 Aiur.stage1PinningV6
        Aiur.defaultCommitmentParameters Aiur.defaultFriParameters := by
  intro ⟨hext, _⟩; simp [Aiur.extensionDegreeV6] at hext

/-- Negative control: retired `v5` default `(2, 100, 0, 20)` fails the security floor. -/
theorem negControl_release05_rejects_v5_default :
    ¬ Release05InnerProfile Aiur.extensionDegreeV6 Aiur.protocolVersionV6 digestBytesBlake3
        Aiur.stage1PinningV6 ⟨2, 0⟩ ⟨0, 1, 100, 0, 20⟩ := by
  intro ⟨_, _, _, _, hfl⟩; revert hfl; decide

/-- Negative control: deceptive `(4, 55, 0, 0)` (220 conjectured, 50.2 UD) fails the floor. -/
theorem negControl_release05_rejects_deceptive_4_55_0 :
    ¬ Release05InnerProfile Aiur.extensionDegreeV6 Aiur.protocolVersionV6 digestBytesBlake3
        Aiur.stage1PinningV6 ⟨4, 0⟩ ⟨0, 1, 55, 0, 0⟩ := by
  intro ⟨_, _, _, _, hfl⟩; revert hfl; decide

/-- Positive boundary: 32-byte `BLAKE3-256` clears `127.0` bits classical ideal sponge
(`3 * (2^127)^2 / (2 * 2^256) = 3 / 8 < 1`, exact ceiling `127.71` bits). -/
theorem posControl_release05_blake3_256_classical_127 :
    3 * ((2 : ℝ) ^ 127) ^ 2 / (2 * (2 : ℝ) ^ 256) = 3 / 8 := by
  norm_num

/-- Honest negative control: 32-byte `BLAKE3-256` does NOT clear `128.0` bits classical ideal
sponge (`3 * (2^128)^2 / 2^257 = 3 / 2 > 1`). -/
theorem negControl_release05_blake3_256_below_128_classical :
    (1 : ℝ) < 3 * ((2 : ℝ) ^ 128) ^ 2 / (2 * (2 : ℝ) ^ 256) :=
  negControl_blake3_256_below_128_classical

/-- Honest negative control: 32-byte `BLAKE3-256` does NOT clear `128` bits QROM BHT. -/
theorem negControl_release05_blake3_256_below_128_qrom :
    (1 : ℝ) < 16 * ((2 : ℝ) ^ 85) ^ 3 / (2 : ℝ) ^ 256 :=
  negControl_blake3_256_below_128_qrom

/-- Honest negative control: `Goldilocks^3` (`p^3 < 2^192`) cannot clear `100` bits QROM. -/
theorem negControl_release05_fp3_below_100_qrom :
    (Goldilocks.order : ℕ) ^ 3 < (2 ^ 100) ^ 2 :=
  negControl_fp3_below_100_qrom

/-- Positive boundary: 32-byte `BLAKE3-256` has `+19` bits of QROM collision headroom above
64 bits even under conservative CMS19 constant `C₂ = 128` (`128 * (2^64)^3 / 2^256 = 2^(-57)`). -/
theorem posControl_release05_blake3_256_qrom64_headroom :
    128 * ((2 : ℝ) ^ 64) ^ 3 / (2 : ℝ) ^ 256 = 1 / (2 : ℝ) ^ 57 :=
  posControl_blake3_256_headroom_at_64

/-! ## 2. Concrete Ix Production Shape Ceilings & Pure-Kernel Discharges (`(3 / 4) / 2 ^ 133`) -/

/-- Generic concrete inner-layer shape ceiling for shipped Protocol `v6` binary pinned FRI
(`lb = 2, q ≥ 128, qpow = 20`, `θ = 553 / 1024`, `L = 7`, `C(7, 2) = 21`, `Kmax = 26`). -/
structure InnerV6ShapeBounds (sys : System Goldilocks Digest) (B : Bounds)
    (maxDeg maxCircs maxWidth maxC maxZ maxCoset maxRows maxItems maxLen : ℕ) : Prop where
  hlogBlowup : sys.fri.logBlowup = 2
  hnumQueries : 128 ≤ sys.fri.numQueries
  hqueryPow : sys.fri.queryPowBits = 20
  hmaxLogDegree : sys.maxLogDegree ≤ maxDeg
  hcircs : sys.circuits.size ≤ maxCircs
  hmaxWidth : maxWidthBound sys 3 ≤ maxWidth
  hconstraint : constraintBound sys 3 ≤ maxC
  hzeta : zetaBound sys ≤ maxZ
  hcoset : cosetBound sys ≤ maxCoset
  hrows : B.rows ≤ maxRows
  hrowItem : rowItemBound B ≤ maxItems
  hlen : lenBound sys B ≤ maxLen

/-- Generic concrete Endpoint 1 shape ceiling for shipped transparent 8-ary pinned FRI
(`FriParams.compact400KBBalanced`, `θ = 289 / 1024`, `L = 13`, `C(13, 2) = 78`, `Kmax = 14`). -/
structure Ep1V6ShapeBounds (sys : System Goldilocks Digest) (B : Bounds)
    (maxDeg maxCircs maxWidth maxC maxZ maxCoset maxRows maxItems maxLen : ℕ) : Prop where
  hfri : sys.fri = FriParams.compact400KBBalanced
  hmaxLogDegree : sys.maxLogDegree ≤ maxDeg
  hcircs : sys.circuits.size ≤ maxCircs
  hmaxWidth : maxWidthBound sys 3 ≤ maxWidth
  hconstraint : constraintBound sys 3 ≤ maxC
  hzeta : zetaBound sys ≤ maxZ
  hcoset : cosetBound sys ≤ maxCoset
  hrows : B.rows ≤ maxRows
  hrowItem : rowItemBound B ≤ maxItems
  hlen : lenBound sys B ≤ maxLen

/-- Pure-kernel master arithmetic inequality for Release `0.5` (`(3 / 4) / 2 ^ 133` over
`Goldilocks^3`): `4 * 2 ^ 133 * x ≤ 3 * Goldilocks.order ^ 3` for every `x ≤ 2 ^ 56`
(over `2.5` bits below the `3 * p^3 / 2^135 ≈ 2^58.58` ceiling; zero `native_decide`). -/
theorem v6_133_nat_bound_of_le_pow56 {x : ℕ} (hx : x ≤ 2 ^ 56) :
    4 * 2 ^ 133 * x ≤ 3 * Goldilocks.order ^ 3 := by
  have h1 : 4 * 2 ^ 133 * x ≤ 4 * 2 ^ 133 * 2 ^ 56 := Nat.mul_le_mul_left _ hx
  have h2 : 4 * 2 ^ 133 * 2 ^ 56 ≤ 3 * Goldilocks.order ^ 3 := by
    unfold Goldilocks.order; norm_num
  exact h1.trans h2

/-- Monotonic lift from ceiling inequalities to all inner `v6` 133-bit hypotheses (`L = 7`,
`C(7, 2) = 21`, `kCol + kOpen ≤ 26`). -/
theorem inner_v6_hypotheses_of_ceilings {sys : System Goldilocks Digest} {B : Bounds}
    {maxDeg maxCircs maxWidth maxC maxZ maxCoset maxRows maxItems maxLen : ℕ}
    (h : InnerV6ShapeBounds sys B maxDeg maxCircs maxWidth maxC maxZ maxCoset maxRows maxItems maxLen)
    (hdeg_c : maxDeg ≤ 23)
    (hk_c : tensorNumChallenges maxWidth + tensorNumChallenges (9 * maxCircs) ≤ 26)
    (hC_c : 4 * 2 ^ 133 * (7 * maxC) ≤ 3 * Goldilocks.order ^ 3)
    (hZ_c : 4 * 2 ^ 133 * (7 * maxZ + maxCoset) ≤ 3 * Goldilocks.order ^ 3)
    (hβ_c : 4 * 2 ^ 133 * (2 * maxItems) ≤ 3 * Goldilocks.order ^ 3)
    (hγ_c : 4 * 2 ^ 133 * (2 * maxItems * maxLen) ≤ 3 * Goldilocks.order ^ 3)
    (hpin_c : 4 * 2 ^ 133 * (21 * maxRows) ≤ 3 * Goldilocks.order ^ 3) :
    sys.maxLogDegree ≤ 23 ∧
    (tensorNumChallenges (maxWidthBound sys 3) +
      tensorNumChallenges (9 * sys.circuits.size) ≤ 26) ∧
    4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (21 * B.rows) ≤ 3 * Goldilocks.order ^ 3 := by
  have hkW : tensorNumChallenges (maxWidthBound sys 3) ≤ tensorNumChallenges maxWidth :=
    tensorNumChallenges_mono h.hmaxWidth
  have hkO : tensorNumChallenges (9 * sys.circuits.size) ≤ tensorNumChallenges (9 * maxCircs) :=
    tensorNumChallenges_mono (Nat.mul_le_mul_left 9 h.hcircs)
  refine ⟨h.hmaxLogDegree.trans hdeg_c, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((Nat.sub_le _ 1).trans h.hconstraint))).trans hC_c
  · exact (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ h.hzeta) h.hcoset)).trans hZ_c
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.hrowItem)).trans hβ_c
  · exact (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ h.hrowItem) h.hlen)).trans hγ_c
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.hrows)).trans hpin_c

/-- Monotonic lift from ceiling inequalities to all Endpoint 1 `compact400KBBalanced` 133-bit
hypotheses (`L = 13`, `C(13, 2) = 78`, `kCol + kOpen ≤ 14`). -/
theorem ep1_v6_hypotheses_of_ceilings {sys : System Goldilocks Digest} {B : Bounds}
    {maxDeg maxCircs maxWidth maxC maxZ maxCoset maxRows maxItems maxLen : ℕ}
    (h : Ep1V6ShapeBounds sys B maxDeg maxCircs maxWidth maxC maxZ maxCoset maxRows maxItems maxLen)
    (hdeg_c : maxDeg ≤ 23)
    (hk_c : tensorNumChallenges maxWidth + tensorNumChallenges (9 * maxCircs) ≤ 14)
    (hC_c : 4 * 2 ^ 133 * (13 * maxC) ≤ 3 * Goldilocks.order ^ 3)
    (hZ_c : 4 * 2 ^ 133 * (13 * maxZ + maxCoset) ≤ 3 * Goldilocks.order ^ 3)
    (hβ_c : 4 * 2 ^ 133 * (2 * maxItems) ≤ 3 * Goldilocks.order ^ 3)
    (hγ_c : 4 * 2 ^ 133 * (2 * maxItems * maxLen) ≤ 3 * Goldilocks.order ^ 3)
    (hpin_c : 4 * 2 ^ 133 * (78 * maxRows) ≤ 3 * Goldilocks.order ^ 3) :
    sys.maxLogDegree ≤ 23 ∧
    (tensorNumChallenges (maxWidthBound sys 3) +
      tensorNumChallenges (9 * sys.circuits.size) ≤ 14) ∧
    4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (78 * B.rows) ≤ 3 * Goldilocks.order ^ 3 := by
  have hkW : tensorNumChallenges (maxWidthBound sys 3) ≤ tensorNumChallenges maxWidth :=
    tensorNumChallenges_mono h.hmaxWidth
  have hkO : tensorNumChallenges (9 * sys.circuits.size) ≤ tensorNumChallenges (9 * maxCircs) :=
    tensorNumChallenges_mono (Nat.mul_le_mul_left 9 h.hcircs)
  refine ⟨h.hmaxLogDegree.trans hdeg_c, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((Nat.sub_le _ 1).trans h.hconstraint))).trans hC_c
  · exact (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ h.hzeta) h.hcoset)).trans hZ_c
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.hrowItem)).trans hβ_c
  · exact (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ h.hrowItem) h.hlen)).trans hγ_c
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.hrows)).trans hpin_c

/-! ### 2.1 Concrete Shape Abbreviations (`ixvm-2p23`, `aggr-2p22`, `rec-2p22`, `ep1-v6-hop4`) -/

/-- Concrete IxVM `2^23` shape (247 circuits, max width 2382, 64 shards) under shipped `v6`. -/
abbrev IxVm2p23_64ShShape (sys : System Goldilocks Digest) (B : Bounds) : Prop :=
  InnerV6ShapeBounds sys B 23 247 2382 5242 209715200 66303557632 131000778752 2071818523648 140

/-- Concrete IxVM `2^23` shape (247 circuits, max width 2382, up to **4,096 shards**) under shipped `v6`. -/
abbrev IxVm2p23_4096ShShape (sys : System Goldilocks Digest) (B : Bounds) : Prop :=
  InnerV6ShapeBounds sys B 23 247 2382 5242 209715200 66303557632 8384049840128 132596385448960 140

/-- Concrete Aggregation `2^22` shape (60 circuits, max width ≤ 4096, 16 shards) under shipped `v6`. -/
abbrev Aggr2p22_16ShShape (sys : System Goldilocks Digest) (B : Bounds) : Prop :=
  InnerV6ShapeBounds sys B 22 60 4096 6009 104857600 8053063680 3826274304 112147331072 140

/-- Concrete Recursion `2^22` shape (53 circuits, max width ≤ 4096, 1 shard) under shipped `v6`. -/
abbrev Rec2p22_1ShShape (sys : System Goldilocks Digest) (B : Bounds) : Prop :=
  InnerV6ShapeBounds sys B 22 53 4096 6009 104857600 7113539584 209782016 6526864192 140

/-- Concrete Transparent Endpoint 1 `ep1-v6-hop4` shape (1 Plonkish circuit, max width 79,
`2^23` rows, 8-ary `FriParams.compact400KBBalanced`): the removed Plonkish shrinker's outer
shape, not the shipped Aiur v3 shrinker's. -/
abbrev Ep1V6Hop4Shape (sys : System Goldilocks Digest) (B : Bounds) : Prop :=
  Ep1V6ShapeBounds sys B 23 1 79 59 679477248 1073741824 8388608 503317568 8

/-! ### 2.2 Pure-Kernel Integer Discharges (`hdeg`, `hk`, `hC`, `hZ`, `hβ`, `hγ`, `hpin`, `< p`) -/

/-- LogUp integer-balance ceiling: even at **4,096 shards** of `ixvm-2p23`, `rowItemBound B`
stays strictly below Goldilocks `p = 2^64 - 2^32 + 1` (by `> 17` bits). -/
theorem ixVm2p23_4096sh_balance_lt_p {sys : System Goldilocks Digest} {B : Bounds}
    (h : IxVm2p23_4096ShShape sys B) : rowItemBound B < Goldilocks.order := by
  have h1 : 132596385448960 < Goldilocks.order := by
    unfold Goldilocks.order; decide
  exact lt_of_le_of_lt h.hrowItem h1

/-- Pure-kernel discharge of `hdeg`, `hk (≤ 26)`, and all five 133-bit inequalities for
`ixvm-2p23` at **4,096 shards** (and hence any shard count `≤ 4,096`). -/
theorem ixVm2p23_4096sh_hypotheses {sys : System Goldilocks Digest} {B : Bounds}
    (h : IxVm2p23_4096ShShape sys B) :
    sys.maxLogDegree ≤ 23 ∧
    (tensorNumChallenges (maxWidthBound sys 3) +
      tensorNumChallenges (9 * sys.circuits.size) ≤ 26) ∧
    4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (21 * B.rows) ≤ 3 * Goldilocks.order ^ 3 :=
  inner_v6_hypotheses_of_ceilings h
    (by decide)
    (by decide)
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))

/-- Pure-kernel discharge for `ixvm-2p23` at 64 shards. -/
theorem ixVm2p23_64sh_hypotheses {sys : System Goldilocks Digest} {B : Bounds}
    (h : IxVm2p23_64ShShape sys B) :
    sys.maxLogDegree ≤ 23 ∧
    (tensorNumChallenges (maxWidthBound sys 3) +
      tensorNumChallenges (9 * sys.circuits.size) ≤ 26) ∧
    4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (21 * B.rows) ≤ 3 * Goldilocks.order ^ 3 :=
  ixVm2p23_4096sh_hypotheses
    { h with
      hrows := h.hrows.trans (by decide)
      hrowItem := h.hrowItem.trans (by decide) }

/-- Pure-kernel discharge for `aggr-2p22` (16 shards). -/
theorem aggr2p22_16sh_hypotheses {sys : System Goldilocks Digest} {B : Bounds}
    (h : Aggr2p22_16ShShape sys B) :
    sys.maxLogDegree ≤ 23 ∧
    (tensorNumChallenges (maxWidthBound sys 3) +
      tensorNumChallenges (9 * sys.circuits.size) ≤ 26) ∧
    4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (21 * B.rows) ≤ 3 * Goldilocks.order ^ 3 :=
  inner_v6_hypotheses_of_ceilings h
    (by decide)
    (by decide)
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))

/-- Pure-kernel discharge for `rec-2p22` (1 shard). -/
theorem rec2p22_1sh_hypotheses {sys : System Goldilocks Digest} {B : Bounds}
    (h : Rec2p22_1ShShape sys B) :
    sys.maxLogDegree ≤ 23 ∧
    (tensorNumChallenges (maxWidthBound sys 3) +
      tensorNumChallenges (9 * sys.circuits.size) ≤ 26) ∧
    4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (21 * B.rows) ≤ 3 * Goldilocks.order ^ 3 :=
  aggr2p22_16sh_hypotheses
    { h with
      hcircs := h.hcircs.trans (by decide)
      hcoset := h.hcoset.trans (by decide)
      hrows := h.hrows.trans (by decide)
      hrowItem := h.hrowItem.trans (by decide) }

/-- Pure-kernel discharge for transparent Endpoint 1 `ep1-v6-hop4` (8-ary `compact400KBBalanced`). -/
theorem ep1V6Hop4_hypotheses {sys : System Goldilocks Digest} {B : Bounds}
    (h : Ep1V6Hop4Shape sys B) :
    sys.maxLogDegree ≤ 23 ∧
    (tensorNumChallenges (maxWidthBound sys 3) +
      tensorNumChallenges (9 * sys.circuits.size) ≤ 14) ∧
    4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (78 * B.rows) ≤ 3 * Goldilocks.order ^ 3 :=
  ep1_v6_hypotheses_of_ceilings h
    (by decide)
    (by decide)
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))

/-! ## 3. Discharged End-to-End 64-Bit QROM & Classical ROM Theorems on Concrete Ix Shapes -/

section ConcreteSoundness

variable {fslots slots width : ℕ}
  {W X Y : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]

/-- **Unconditional 64-bit QROM soundness for `ixvm-2p23` (64 shards, shipped `v6` + Stage-1 pinning):**
zero remaining numeric, degree, or tensor-challenge-cap hypotheses. -/
theorem ixVm2p23_64sh_qrom64
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hshape : IxVm2p23_64ShShape sys B)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinned bridge s₀ starkModel sys (553 / 1024) B false attempt)] :
    measProb (ForgePinned bridge s₀ starkModel sys (553 / 1024) B false attempt)
        (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  obtain ⟨hdeg, hk, hC, hZ, hβ, hγ, hpin⟩ := ixVm2p23_64sh_hypotheses hshape
  refine qrom64_verifyBatchTensorPinned_v6 bridge hObs hExtract s₀ sys B
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hdeg
    (fun v hv => by
      rw [← hshape.hlogBlowup]
      exact tensorChallenges_pshape_le_of_bounds sys hk v hv)
    hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin
    hfslots hslots hcommit hquery hwidth hV alg hO hQ attempt

/-- Strict sub-unit 64-bit QROM corollary for `ixvm-2p23` (64 shards): `< 1` at `Q + Nv ≤ 2^64`. -/
theorem ixVm2p23_64sh_qrom64_sub_one
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hshape : IxVm2p23_64ShShape sys B)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinned bridge s₀ starkModel sys (553 / 1024) B false attempt)] :
    measProb (ForgePinned bridge s₀ starkModel sys (553 / 1024) B false attempt)
      (runAlg alg (Q + Nv)) < 1 := by
  obtain ⟨hdeg, hk, hC, hZ, hβ, hγ, hpin⟩ := ixVm2p23_64sh_hypotheses hshape
  refine qrom64_verifyBatchTensorPinned_v6_sub_one bridge hObs hExtract s₀ sys B
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hdeg
    (fun v hv => by
      rw [← hshape.hlogBlowup]
      exact tensorChallenges_pshape_le_of_bounds sys hk v hv)
    hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin
    hfslots hslots hcommit hquery hwidth hV alg hO hQ attempt

/-- **Unconditional 64-bit QROM soundness for `ixvm-2p23` up to 4,096 shards.** -/
theorem ixVm2p23_4096sh_qrom64
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinned bridge s₀ starkModel sys (553 / 1024) B false attempt)] :
    measProb (ForgePinned bridge s₀ starkModel sys (553 / 1024) B false attempt)
        (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  obtain ⟨hdeg, hk, hC, hZ, hβ, hγ, hpin⟩ := ixVm2p23_4096sh_hypotheses hshape
  refine qrom64_verifyBatchTensorPinned_v6 bridge hObs hExtract s₀ sys B
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hdeg
    (fun v hv => by
      rw [← hshape.hlogBlowup]
      exact tensorChallenges_pshape_le_of_bounds sys hk v hv)
    hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin
    hfslots hslots hcommit hquery hwidth hV alg hO hQ attempt

/-- **Standard-QRO (Zhandry Lemma 5) 64-bit QROM soundness for `ixvm-2p23` up to 4,096 shards.** -/
theorem ixVm2p23_4096sh_stdQro64
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    {advU verU : ℕ → QState (X × W) → QState (X × W)}
    (hAdvU : ∀ k, IsUnitary (advU k)) (hVerU : ∀ k, IsUnitary (verU k))
    {ψ0 : QState (X × W)} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    (Accept : X × W → Prop) [DecidablePred Accept]
    [DecidablePred (ForgePinned bridge s₀ starkModel sys (553 / 1024) B false attempt)]
    (hAcc : ∀ s,
      runAlg (mkCOAlg hV (isUnitary_combinedSteps Q hAdvU hVerU) hψ0) (Q + Nv) s ≠ 0 →
      Accept s.1 → ForgePinned bridge s₀ starkModel sys (553 / 1024) B false attempt s) :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y, measProb Accept
        (runWithOracle H verU V (runWithOracle H advU V ψ0 Q) Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  obtain ⟨hdeg, hk, hC, hZ, hβ, hγ, hpin⟩ := ixVm2p23_4096sh_hypotheses hshape
  refine stdQro64_verifyBatchTensorPinned_v6 bridge hObs hExtract s₀ sys B
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hdeg
    (fun v hv => by
      rw [← hshape.hlogBlowup]
      exact tensorChallenges_pshape_le_of_bounds sys hk v hv)
    hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin
    hfslots hslots hcommit hquery hwidth hV hAdvU hVerU hψ0 hQ attempt Accept hAcc

/-- **Unconditional 64-bit QROM soundness for `aggr-2p22` (16 shards, shipped `v6`).** -/
theorem aggr2p22_16sh_qrom64
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hshape : Aggr2p22_16ShShape sys B)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinned bridge s₀ starkModel sys (553 / 1024) B false attempt)] :
    measProb (ForgePinned bridge s₀ starkModel sys (553 / 1024) B false attempt)
        (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  obtain ⟨hdeg, hk, hC, hZ, hβ, hγ, hpin⟩ := aggr2p22_16sh_hypotheses hshape
  refine qrom64_verifyBatchTensorPinned_v6 bridge hObs hExtract s₀ sys B
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hdeg
    (fun v hv => by
      rw [← hshape.hlogBlowup]
      exact tensorChallenges_pshape_le_of_bounds sys hk v hv)
    hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin
    hfslots hslots hcommit hquery hwidth hV alg hO hQ attempt

/-- **Unconditional 64-bit QROM soundness for `rec-2p22` (1 shard, shipped `v6`).** -/
theorem rec2p22_1sh_qrom64
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hshape : Rec2p22_1ShShape sys B)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinned bridge s₀ starkModel sys (553 / 1024) B false attempt)] :
    measProb (ForgePinned bridge s₀ starkModel sys (553 / 1024) B false attempt)
        (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  obtain ⟨hdeg, hk, hC, hZ, hβ, hγ, hpin⟩ := rec2p22_1sh_hypotheses hshape
  refine qrom64_verifyBatchTensorPinned_v6 bridge hObs hExtract s₀ sys B
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hdeg
    (fun v hv => by
      rw [← hshape.hlogBlowup]
      exact tensorChallenges_pshape_le_of_bounds sys hk v hv)
    hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin
    hfslots hslots hcommit hquery hwidth hV alg hO hQ attempt

/-- **Unconditional 64-bit QROM soundness for transparent Endpoint 1 `ep1-v6-hop4`**
(1 Plonkish circuit, `2^23` rows, 8-ary `FriParams.compact400KBBalanced`; the removed Plonkish
shrinker's outer shape, not the shipped Aiur v3 shrinker's). -/
theorem ep1V6Hop4_qrom64
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hshape : Ep1V6Hop4Shape sys B)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinned bridge s₀ starkModel sys (289 / 1024) B true attempt)] :
    measProb (ForgePinned bridge s₀ starkModel sys (289 / 1024) B true attempt)
        (runAlg alg (Q + Nv)) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  obtain ⟨hdeg, hk, hC, hZ, hβ, hγ, hpin⟩ := ep1V6Hop4_hypotheses hshape
  have hlb : sys.fri.logBlowup = 4 := by rw [hshape.hfri]; rfl
  refine qrom64_verifyBatchTensorMultiArityPinned_ep1 bridge hObs hExtract s₀ sys B
    hshape.hfri hdeg
    (fun v hv => by
      rw [← hlb]
      exact tensorChallenges_pshape_le_of_bounds sys hk v hv)
    hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin
    hfslots hslots hwidth hV alg hO hQ attempt

/-- Strict sub-unit 64-bit QROM corollary for transparent Endpoint 1 `ep1-v6-hop4`. -/
theorem ep1V6Hop4_qrom64_sub_one
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hshape : Ep1V6Hop4Shape sys B)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [DecidablePred (ForgePinned bridge s₀ starkModel sys (289 / 1024) B true attempt)] :
    measProb (ForgePinned bridge s₀ starkModel sys (289 / 1024) B true attempt)
      (runAlg alg (Q + Nv)) < 1 := by
  obtain ⟨hdeg, hk, hC, hZ, hβ, hγ, hpin⟩ := ep1V6Hop4_hypotheses hshape
  have hlb : sys.fri.logBlowup = 4 := by rw [hshape.hfri]; rfl
  refine qrom64_verifyBatchTensorMultiArityPinned_ep1_sub_one bridge hObs hExtract s₀ sys B
    hshape.hfri hdeg
    (fun v hv => by
      rw [← hlb]
      exact tensorChallenges_pshape_le_of_bounds sys hk v hv)
    hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin
    hfslots hslots hwidth hV alg hO hQ attempt

/-- **Standard-QRO (Zhandry Lemma 5) 64-bit QROM soundness for transparent Endpoint 1 `ep1-v6-hop4`.** -/
theorem ep1V6Hop4_stdQro64
    (bridge : SpongeDbBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width X Y)
    (hObs : ∀ (x : X) (z : Digest),
      FractionLE (fun y : Y => bridge.obs x y = some z) (1 / (Fintype.card Digest : ℝ)))
    (hExtract : ∀ (p : UTensorAns Fp3Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y : Y => p (bridge.extractChal y)) e)
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hshape : Ep1V6Hop4Shape sys B)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    {advU verU : ℕ → QState (X × W) → QState (X × W)}
    (hAdvU : ∀ k, IsUnitary (advU k)) (hVerU : ∀ k, IsUnitary (verU k))
    {ψ0 : QState (X × W)} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (attempt : X × W → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    (Accept : X × W → Prop) [DecidablePred Accept]
    [DecidablePred (ForgePinned bridge s₀ starkModel sys (289 / 1024) B true attempt)]
    (hAcc : ∀ s,
      runAlg (mkCOAlg hV (isUnitary_combinedSteps Q hAdvU hVerU) hψ0) (Q + Nv) s ≠ 0 →
      Accept s.1 → ForgePinned bridge s₀ starkModel sys (289 / 1024) B true attempt s) :
    (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H : X → Y, measProb Accept
        (runWithOracle H verU V (runWithOracle H advU V ψ0 Q) Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  obtain ⟨hdeg, hk, hC, hZ, hβ, hγ, hpin⟩ := ep1V6Hop4_hypotheses hshape
  have hlb : sys.fri.logBlowup = 4 := by rw [hshape.hfri]; rfl
  refine stdQro64_verifyBatchTensorMultiArityPinned_ep1 bridge hObs hExtract s₀ sys B
    hshape.hfri hdeg
    (fun v hv => by
      rw [← hlb]
      exact tensorChallenges_pshape_le_of_bounds sys hk v hv)
    hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin
    hfslots hslots hwidth hV hAdvU hVerU hψ0 hQ attempt Accept hAcc

/-- **Classical ROM soundness (`≤ N / 2 ^ 128` for `6 N ≤ 2 ^ 128`, `127.71b` ideal sponge) for
`ixvm-2p23` up to 4,096 shards.** -/
theorem ixVm2p23_4096sh_classical_rom_133
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + B.shards * shardQueriesPinnedSponge sys B 32) ≤ 2 ^ 128)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys false f (attempt out.1) = true ∧
            BatchCoveredPinned sys B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (553 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B false adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by
  obtain ⟨hdeg, hk, hC, hZ, hβ, hγ, hpin⟩ := ixVm2p23_4096sh_hypotheses hshape
  refine soundness_verifyBatchPinnedPrunedSpongeJ_v6_553_133_digest32 B s₀ sys
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hdeg
    (fun v hv => by
      rw [← hshape.hlogBlowup]
      exact tensorChallenges_pshape_le_of_bounds sys hk v hv)
    hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin
    hfslots hslots hcommit hquery hwidth hadv hQ attempt

/-- **Classical ROM soundness (`≤ N / 2 ^ 128` for `6 N ≤ 2 ^ 128`, `127.71b` ideal sponge) for
transparent Endpoint 1 `ep1-v6-hop4` (8-ary `compact400KBBalanced`).** -/
theorem ep1V6Hop4_classical_rom_133
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : Bounds)
    (hshape : Ep1V6Hop4Shape sys B)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + B.shards * shardQueriesPinnedSponge sys B 32) ≤ 2 ^ 128)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned sys B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (289 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B true adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by
  obtain ⟨hdeg, hk, hC, hZ, hβ, hγ, hpin⟩ := ep1V6Hop4_hypotheses hshape
  have hlb : sys.fri.logBlowup = 4 := by rw [hshape.hfri]; rfl
  refine soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ep1_289_133_digest32 B s₀ sys
    hshape.hfri hdeg
    (fun v hv => by
      rw [← hlb]
      exact tensorChallenges_pshape_le_of_bounds sys hk v hv)
    hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin
    hfslots hslots hwidth hadv hQ attempt

end ConcreteSoundness

/-! ## 4. Machine-Checked Axiom Audit (`#guard_msgs #print axioms`) -/

section AxiomAudit

/-- info: 'Ix.Cert.Release05.release05_inner_default_ok' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.release05_inner_default_ok

/-- info: 'Ix.Cert.Release05.release05_ep1_balanced_ok' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.release05_ep1_balanced_ok

/-- info: 'Ix.Cert.Release05.negControl_release05_rejects_unpinned' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.negControl_release05_rejects_unpinned

/-- info: 'Ix.Cert.Release05.negControl_release05_blake3_256_below_128_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.negControl_release05_blake3_256_below_128_classical

/-- info: 'Ix.Cert.Release05.negControl_release05_blake3_256_below_128_qrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.negControl_release05_blake3_256_below_128_qrom

/-- info: 'Ix.Cert.Release05.negControl_release05_fp3_below_100_qrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.negControl_release05_fp3_below_100_qrom

/-- info: 'Ix.Cert.Release05.posControl_release05_blake3_256_qrom64_headroom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.posControl_release05_blake3_256_qrom64_headroom

/-- info: 'Ix.Cert.Release05.ixVm2p23_4096sh_balance_lt_p' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ixVm2p23_4096sh_balance_lt_p

/-- info: 'Ix.Cert.Release05.ixVm2p23_64sh_qrom64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ixVm2p23_64sh_qrom64

/-- info: 'Ix.Cert.Release05.ixVm2p23_64sh_qrom64_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ixVm2p23_64sh_qrom64_sub_one

/-- info: 'Ix.Cert.Release05.ixVm2p23_4096sh_qrom64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ixVm2p23_4096sh_qrom64

/-- info: 'Ix.Cert.Release05.ixVm2p23_4096sh_stdQro64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ixVm2p23_4096sh_stdQro64

/-- info: 'Ix.Cert.Release05.aggr2p22_16sh_qrom64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.aggr2p22_16sh_qrom64

/-- info: 'Ix.Cert.Release05.rec2p22_1sh_qrom64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.rec2p22_1sh_qrom64

/-- info: 'Ix.Cert.Release05.ep1V6Hop4_qrom64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ep1V6Hop4_qrom64

/-- info: 'Ix.Cert.Release05.ep1V6Hop4_qrom64_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ep1V6Hop4_qrom64_sub_one

/-- info: 'Ix.Cert.Release05.ep1V6Hop4_stdQro64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ep1V6Hop4_stdQro64

/-- info: 'Ix.Cert.Release05.ixVm2p23_4096sh_classical_rom_133' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ixVm2p23_4096sh_classical_rom_133

/-- info: 'Ix.Cert.Release05.ep1V6Hop4_classical_rom_133' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ep1V6Hop4_classical_rom_133

/-- info: 'CertiFri.P3.GoldilocksExt3.verifyBytesPinned_soundness_v6_553_keyed_133' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.verifyBytesPinned_soundness_v6_553_keyed_133

/-- info: 'CertiFri.P3.GoldilocksExt3.verifyBytesPinned_soundness_v6_553_keyed_133_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.verifyBytesPinned_soundness_v6_553_keyed_133_bounded

/-- info: 'CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked

/-- info: 'CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_133_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_133_bounded

/-- info: 'CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Fast_keyed_133_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Fast_keyed_133_bounded

/-- info: 'CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Compact_keyed_133_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Compact_keyed_133_bounded

/-- info: 'CertiFri.Qrom.stdQro_classicalVerifier_recording_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.Qrom.stdQro_classicalVerifier_recording_bound

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_uncond

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_uncond_checked

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_uncond

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_uncond_checked

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Fast_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Fast_uncond

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Fast_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Fast_uncond_checked

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Compact_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Compact_uncond

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Compact_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Compact_uncond_checked

end AxiomAudit

end Ix.Cert.Release05
