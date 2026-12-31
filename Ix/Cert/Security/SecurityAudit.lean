import Ix.Aiur.Parameters
import Ix.Cert.MultiStark.PinnedVerifier
import Ix.Cert.MultiStark.OuterCompact
import Ix.Cert.MultiStark.OuterZkCompact
import CryptixProofs.CertiFRI.P3.GoldilocksExt3QromFull
import CryptixProofs.CertiFRI.P3.GoldilocksExt3Qrom64
import CryptixProofs.CertiFRI.P3.GoldilocksExt3QromFixed
import CryptixProofs.CertiFRI.P3.GoldilocksExt3QromCompact
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedMultiKeyed
import CryptixProofs.CertiFRI.Audit05Qrom64

set_option maxRecDepth 2000

/-! # Ix Release `0.5` Security Audit (`Ix.Cert.Security.SecurityAudit`)

Mechanically pins (via `#guard_msgs` on `#print axioms`) the Ix Release `0.5` classical and
post-quantum security stack for **shipped Protocol `v6` + Stage-1 Pinning** (`Goldilocks^3` +
32-byte `BLAKE3-256` + `FriBatching::Tensor` + `stage_1_pinning = 1`), separating **unconditional
full-cap (`~61.7`-bit)** guarantees discharged directly from the shipped runtime verifier checks
from **tightened `≤ 2^23` batch-degree (`64.0`-bit)** guarantees on concrete Ix production shapes.

### Shipped Release `0.5` Cryptographic Specification
- **Base field:** Goldilocks `Fp`, `p = 2^64 - 2^32 + 1` (2-adicity `32`).
- **Extension field:** `Goldilocks^3 = Fp[X] / (X^3 - X - 1)` (`|Fp3Model| = p^3 ≈ 2^192.00`).
- **Hash / Merkle / Transcript:** 32-byte `BLAKE3-256` with native `derive_key` domain separation
  (`Fintype.card Cryptix.CertiFRI.P3.Digest = 2^256`).
- **FRI batching:** `FriBatching::Tensor` (multilinear tensor batching).
- **Multi-shard LogUp:** Mandatory **Stage-1 pinning** (`stage_1_pinning = 1`), closing
  Johnson-regime lookup balance in the extension field. Ix derives integer memo counts
  separately using the checked lookup-row budget and the linked Aiur circuits.
- **Shipped FRI parameters:**
  - **Inner layers (IxVM, Recursion, Aggregation):** `(lb=2, q=128, cpow=0, qpow=20,
    maxLogArity=1, logFinalPolyLen=0, capHeight=0)`:
    - Full-cap (`logMaxHeight ≤ 32`, `sys.maxLogDegree ≤ 30`): `θ = 569 / 1024`, `L = 5`,
      `ε_rbr ≤ (3/4) / 2^128` (exact match to `Pinned.keyOk` / `Pinned.keyAdmissionOk`).
    - Tightened `≤ 2^23` batch trace degree (full `IxVmC2p23_4096ShShape` and batch gate): `θ = 553 / 1024`,
      `L = 7`, `C(7, 2) = 21`, `ε_rbr ≤ (3/4) / 2^133`.
  - **Transparent Endpoint 1 (`--stark`, default `ultraCompact400KBZk`):**
    - `compact400KBBalanced` `(lb=4, q=58, cpow=0, qpow=28, maxLogArity=3, lfp=8)`:
      full-cap `θ = 77 / 256`, `L = 8`, `ε_rbr ≤ (3/4) / 2^128`.
    - `compact400KBFast` `(lb=4, q=62, cpow=0, qpow=24, maxLogArity=3, lfp=8)`:
      full-cap `θ = 79 / 256`, `L = 7`, `ε_rbr ≤ (3/4) / 2^128`.
    - `ultraCompact400KBZk` `(lb=4, q=55, cpow=0, qpow=30, maxLogArity=3, lfp=8)`:
      full-cap `θ = 37 / 128`, `L = 10`, `ε_rbr ≤ (3/4) / 2^128`.

### Security Guarantees Established (Zero Custom Axioms, Zero `hAcc`, Concrete Bridge)
1. **Unconditional Full-Cap Post-Quantum Standard-QRO (`~61.7` bits; `≤ (7/8) * M^2 / 2^123`
   and `< 1` for `M^2 ≤ 2^123`; `≤ (M / 2^61)^2` for `M ≤ 2^61`):**
   - Instantiated over CertiFRI's concrete finite ideal-sponge + Merkle oracle
     (`PinnedSpongeQuery → PinnedSpongeAns` for pinned batches; `SingleSpongeQuery → PinnedSpongeAns`
     and `SingleZkSpongeQuery → PinnedSpongeAns` for 1-shard outer compact verifiers) with reversible
     XOR/additive oracle permutation `pinnedOpY` (`ConcreteBridge.lean`) — **zero abstract
     `SpongeDbBridge`, zero abstract `encQuery`, zero `CompInDomain`, and zero `hAcc`**.
   - **Inner `v6` unkeyed (`innerV6_keyOk_stdQroFull`, `_stdQro61_5`, `_stdQro61`,
     `_stdQro61_5_sub_one`):** every FRI, admissibility, main-width, and numeric pinning hypothesis
     is discharged **directly from `Ix.Cert.MultiStark.Pinned.keyOk key = true`**, with **zero
     `BatchLogDegLE 23` restriction, zero `hk` restriction, and zero `hpreH` restriction** up to
     full Goldilocks capacity (`2^30`).
   - **Inner `v6` pre-adversary honest classical keygen (`innerV6_keyOk_fixedKeygenBase_stdQroFull`,
     `_stdQro61_5`, `_stdQro61_5_sub_one`, and `stdQro61_5_verifyBatchTensorPinned_v6_fixedKeygenBase_keyChecksPinnedImported`):**
     under the additional `balanceKeyOk` check, honest classical keygen computes `d_H = pinnedFixedRootH s₀ sys T B H` (`≤ NT` classical hash
     queries) BEFORE adversary query 0, binding **`BatchStatementHoldsBase starkModel sys T B`**
     (full fixed-trace agreement `w = fixedInterp starkModel T ci i`, integer `IntBalancedBy`,
     AND base-field `TuplesBase` coefficients!).
   - **Transparent & Hiding 1-Shard Outer Compact EP1 (`outerCompact_outerKeyCheck_stdQro61_5`,
     `outerCompact_imported_stdQroFull`, `outerCompact_noFixed_stdQroFull`,
     `outerCompactZk_outerZkKeyCheck_stdQro61_5`, `outerCompactZk_imported_stdQroFull`, and
     pinned-VK `outerCompact_outerKeyCheckPinnedVk_stdQro{Full,61_5}`,
     `outerCompactZk_outerZkKeyCheckPinnedVk_stdQro{Full,61_5}`):**
     discharged directly from `OuterCompact.outerKeyCheck` / `OuterCompact.outerZkKeyCheck` (live
     `fixed`) or `OuterCompact.outerKeyCheckPinnedVk` / `OuterCompact.outerZkKeyCheckPinnedVk` +
     offline `(hT, hRoot)` (for arbitrary `Profile`, covering `claims = 4` in both
     `OuterCompact.outerProfile` and the compiled outer verifier `OuterCompiled`) across all three
     outer presets (`balanced`, `fast`, `compact`), yielding `OneShardStatementHoldsFieldPlain`
     (transparent, pre-adversary fixed-keygen & no-fixed) and
     `OneShardStatementHoldsFieldPlainFixedZk` (hiding, pre-adversary fixed-keygen).
   - **Separate pinned multi-shard EP1 model (`ep1Balanced_checked_stdQro*`, `ep1Fast_checked_stdQro*`,
     `ep1Compact_checked_stdQro*`):** full-cap (`2^28`) unconditional standard-QRO theorems
     discharged directly from `sys.admissible`, `Admissible.pinningOk`, and `Admissible.mainWidthOk`.
2. **Tightened `≤ 2^23` Batch-Degree Post-Quantum Standard-QRO (`64.0` bits;
   `≤ (M / 2^64)^2` and `< 1` for `M ≤ 2^64`):**
   - Same concrete finite ideal-sponge oracle (zero abstract bridge, zero `CompInDomain`, zero
     `hAcc`) for batches satisfying `BatchLogDegLE 23` and keys whose preprocessed heights satisfy
     `hpreH` (`Nat.log2 preprocessedHeight ≤ 23`) — with **NO false `sys.maxLogDegree ≤ 23`
     assumption** so real decoded keys (`sys.maxLogDegree = 30` inner / `28` EP1) satisfy the
     concrete shape ceilings (`ixvm-2p23` 64sh/4096sh, `aggr-2p22`, `rec-2p22`, `ep1-v6-hop4`) by
     pure Lean kernel arithmetic.
   - Includes both unkeyed (`ixVm2p23_*_stdQro64_uncond`) and pre-adversary honest classical keygen
     binding `BatchStatementHoldsBase` under `balanceKeyOk` (`ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond`), PLUS
     1-shard outer compact `64.0`-bit theorems (`stdQro64_verifySingleMulti_*` for `sys.maxLogDegree
     ≤ 22/24/19` transparent and `stdQro64_verifySingleMultiZk_*` for `≤ 21/23/18` hiding, zero `hk`).
3. **Classical ROM (`127.71` bits ideal sponge; keyed byte-level verifier):**
   - Full-cap inner `v6` ideal sponge (`innerV6_keyOk_classical_rom_569`, `≤ N / 2^128` for
     `6 N ≤ 2^128`, discharged directly from `Pinned.keyOk key = true`).
   - The full-cap keyed byte verifier uses
     `Pinned.soundness_verifyBatchBytes_pinned_keyed_field_tight` at 128 bits per round.
     The downstream audit `Ix.Cert.Security.GuardedField` proves the 133-bit round term
     for fixed-trace inner keys under the executable shape, shard, row and degree guards.
     `guardedMemo_soundness_133` lifts that statement to the linked program's integer memo check.
   - The pinned `*_keyed_133_bounded` integer theorems below are conditional references.
     The full Aiur profile has `statementChecks = false` and violates the 133-bit pin bound.
     The single-shard compact EP1 verifier disables stage-1 pinning.

### Honest Scope Boundaries
- **Exact predicate scope (`BatchHasWitness` vs keyed `BatchStatementHoldsBase`):**
  - Unkeyed theorems (`innerV6_keyOk_stdQro*`, `ixVm2p23_*_stdQro64_uncond`, `ep1*_stdQro*`) prove
    `BatchHasWitness`: an existential witness over `K[X]` (without `TuplesBase`), unconstrained
    existential `pre` columns (arbitrary `preprocessedCommit`, without `FixedTrace` `T`), and
    field-level `Balanced` in `K` (without integer `IntBalancedBy`).
  - Pre-adversary honest classical keygen theorems (`innerV6_keyOk_fixedKeygenBase_stdQro*`,
    `ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond`, `stdQro61_5_*_keyChecksPinnedImported`)
    require `hbal : balanceKeyOk … = true` in addition to honest key generation.
    Grouped Aiur keys fail this channel check. Where the check holds, these theorems prove **`BatchStatementHoldsBase starkModel sys T B`** (fixed-trace
    agreement `w = fixedInterp starkModel T ci i`, integer `IntBalancedBy`, and base-field
    `TuplesBase`), under the explicit classical pre-adversary keygen assumption that `d_H` is
    computed honestly before adversary query 0.
- **`BatchLogDegLE 23` scope for `64.0` bits vs full-cap `~61.7` bits:**
  - `ixVm2p23_*_stdQro64_uncond` and `ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond` (`64.0` bits)
    restrict forgery attempts to `BatchLogDegLE 23` together with the concrete `B` ceiling, whereas
    the runtime verifier `verifyBatchBytesPinned` accepts traces up to `logDegree ≤ 30` (covered
    unconditionally at `~61.7` / `61.5` bits by `innerV6_keyOk_*_stdQroFull` / `_stdQro61_5` with
    zero `BatchLogDegLE` restriction).
- **Ideal-sponge + Merkle QRO vs byte-level BLAKE3:**
  - The QROM theorems hold in the **concrete finite ideal-sponge + Merkle standard QRO**. The
    byte-level BLAKE3-256 reductions (`verifyBytesPinned`, `verifyCompactSingleBytes`,
    `verifyCompactZkBytes`) are proved in the classical ROM, not yet lifted to a byte-level QROM.
- **Negative controls & non-PQ endpoints:**
  - 32-byte `BLAKE3-256` does **not** clear `128.0` bits classical (`3 * (2^128)^2 / 2^257 = 3/2 > 1`;
    exact ceiling is `127.71` bits) and does **not** clear `128` bits QROM (`84.00b` BHT / `83.00b`
    CMS19). `Goldilocks^3` (`p^3 < 2^192`) cannot clear `100` bits QROM.
  - `ep1-v6-hop4` is the outer shape of the removed Plonkish shrinker (`ab8827bcc0`), kept as a
    concrete multi-shard EP1 shape reference alongside the shipped 1-shard outer compact verifiers
    (`OuterCompact.outerAccepts{,Strict}` / `outerKeyCheck{,PinnedVk}` /
    `outerZkKeyCheck{,PinnedVk}`).
  - Pairing Endpoint 2 (BLS12-381 KZG+PLONK/Groth16, 0 bits PQ) is quarantined under `ix legacy`
    outside post-quantum scope (legacy BN254 / EP3 was removed in Ix 0.6.0).
- Every theorem pinned below depends strictly on `[propext, Classical.choice, Quot.sound]` —
  zero `sorry`, zero `native_decide`, zero `bv_decide`, and zero custom axioms.
-/

namespace Ix.Cert.Security

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed
  Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Audit05Qrom64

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

/-- Real negative control (`IX-71`): ANY unpinned verifying key (`stage1Pinning = false`) is
rejected fail-closed by the shipped runtime key check (`Pinned.keyOk`), system builder
(`Key.toPinnedSystem`), and byte-level verifier (`Pinned.verifyBatchBytesPinned`). -/
theorem negControl_release05_rejects_unpinned
    (k : Cryptix.CertiFRI.P3.Wire.Key) (hpin : k.params.stage1Pinning = false) :
    Ix.Cert.MultiStark.Pinned.keyOk k = false ∧
    k.toPinnedSystem = none ∧
    ∀ (vkBytes claimsBytes proofBytes : ByteArray),
      Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some k →
      Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned vkBytes claimsBytes proofBytes = false := by
  have hk : Ix.Cert.MultiStark.Pinned.keyOk k = false := by
    simp [Ix.Cert.MultiStark.Pinned.keyOk, hpin]
  have hs : k.toPinnedSystem = none := by
    simp [Cryptix.CertiFRI.P3.Wire.Key.toPinnedSystem, hpin]
  refine ⟨hk, hs, fun vkBytes claimsBytes proofBytes hdec => ?_⟩
  simp [Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned,
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWith, hdec, hk]

/-- Real negative control (`IX-71`): retired quadratic extension `Fp^2` (`extension_degree = 2`)
mathematically FAILS CertiFRI's `128`-bit Schwartz-Zippel round check (`Admissible.securityOk`)
for EVERY non-trivial round (`x ≥ 1`, because `3 * p^2 < 4 * 2^128`), whereas `Fp^3` clears it. -/
theorem negControl_release05_rejects_fp2 :
    (∀ x : ℕ, 1 ≤ x → Cryptix.CertiFRI.Stark.Admissible.securityOk Goldilocks.order 2 x = false) ∧
    Cryptix.CertiFRI.Stark.Admissible.securityOk Goldilocks.order 3 1 = true := by
  refine ⟨fun x hx => ?_, by decide⟩
  simp only [Cryptix.CertiFRI.Stark.Admissible.securityOk, decide_eq_false_iff_not]
  have h1 : 3 * Goldilocks.order ^ 2 < 4 * 2 ^ 128 := by
    unfold Goldilocks.order; decide
  have hmul : 4 * 2 ^ 128 ≤ 4 * 2 ^ 128 * x := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- Real negative control (`IX-71`): ANY key carrying retired `v5` default `(2, 100, 0, 20)`
fails BOTH `Aiur.meetsSecurityFloor` AND the shipped runtime key checks (`Pinned.keyFloorOk`
and `Pinned.keyOk`). -/
theorem negControl_release05_rejects_v5_default
    (k : Cryptix.CertiFRI.P3.Wire.Key)
    (hp : k.params = ⟨2, 0, 0, 1, 100, 0, 20, true⟩) :
    Aiur.meetsSecurityFloor ⟨2, 0⟩ ⟨0, 1, 100, 0, 20⟩ = false ∧
    Ix.Cert.MultiStark.Pinned.keyFloorOk k.params = false ∧
    Ix.Cert.MultiStark.Pinned.keyOk k = false := by
  have hfl : Aiur.meetsSecurityFloor ⟨2, 0⟩ ⟨0, 1, 100, 0, 20⟩ = false := by decide
  have hkfl : Ix.Cert.MultiStark.Pinned.keyFloorOk k.params = false := by
    rw [hp]; decide
  refine ⟨hfl, hkfl, ?_⟩
  simp [Ix.Cert.MultiStark.Pinned.keyOk, hkfl]

/-- Real negative control (`IX-71`): ANY key carrying deceptive `(4, 55, 0, 0)` (220 conjectured,
50.2 UD) fails BOTH `Aiur.meetsSecurityFloor` AND the shipped runtime key checks
(`Pinned.keyFloorOk` and `Pinned.keyOk`). -/
theorem negControl_release05_rejects_deceptive_4_55_0
    (k : Cryptix.CertiFRI.P3.Wire.Key)
    (hp : k.params = ⟨4, 0, 0, 1, 55, 0, 0, true⟩) :
    Aiur.meetsSecurityFloor ⟨4, 0⟩ ⟨0, 1, 55, 0, 0⟩ = false ∧
    Ix.Cert.MultiStark.Pinned.keyFloorOk k.params = false ∧
    Ix.Cert.MultiStark.Pinned.keyOk k = false := by
  have hfl : Aiur.meetsSecurityFloor ⟨4, 0⟩ ⟨0, 1, 55, 0, 0⟩ = false := by decide
  have hkfl : Ix.Cert.MultiStark.Pinned.keyFloorOk k.params = false := by
    rw [hp]; decide
  refine ⟨hfl, hkfl, ?_⟩
  simp [Ix.Cert.MultiStark.Pinned.keyOk, hkfl]

/-- Real negative control (`IX-71` / `IX-21`): the unguarded full-cap `Pinned.rowsBudget`
(`1383505804561848730`, sized for `L = 5, 2^128`) strictly VIOLATES the tightened `64.0`-bit
QROM (`L = 7, C(7, 2) = 21, 2^133`) pinning round inequality, demonstrating why
`verifyBatchBytesPinnedLogDeg23` must enforce tightened `IxVmC2p23_4096ShShape` bounds. -/
theorem negControl_release05_fullCap_rowsBudget_exceeds_qrom64 :
    ¬ (4 * 2 ^ 133 * (21 * Ix.Cert.MultiStark.Pinned.rowsBudget) ≤ 3 * Goldilocks.order ^ 3) := by
  unfold Ix.Cert.MultiStark.Pinned.rowsBudget Ix.Cert.MultiStark.Pinned.roundBudget
    Ix.Cert.MultiStark.Pinned.PINNED_PAIRS Goldilocks.order
  decide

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

/-! ## 2. Full-Cap (`~61.7b` / `61.5b` / `61b`) Unconditional Concrete-Bridge Standard-QRO
    Discharged Directly from `Pinned.keyOk` (Zero `BatchLogDegLE`, Zero `hk`, Zero `hAcc`) -/

section FullCapUncond

variable {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]

/-- Extract EVERY FRI, admissibility, numeric-pinning (`L = 5`, `2^128`), and main-width
hypothesis of CertiFRI's full-cap inner `v6` QROM and classical ROM theorems directly from
`Ix.Cert.MultiStark.Pinned.keyOk key = true` (the runnable key check executed by Ix's verifier). -/
theorem keyOk_to_innerV6_checked {key : Cryptix.CertiFRI.P3.Wire.Key} {sys : System Goldilocks Digest}
    (hkey : Ix.Cert.MultiStark.Pinned.keyOk key = true)
    (hsys : key.toPinnedSystem = some sys) :
    sys.fri.logBlowup = 2 ∧
    128 ≤ sys.fri.numQueries ∧
    sys.fri.queryPowBits = 20 ∧
    sys.fri.commitPowBits ≤ 32 ∧
    sys.admissible = true ∧
    Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 5
      (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds sys = true ∧
    Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true := by
  obtain ⟨_, hfloor, sys', hsys', _, hfri, hadm, hpinOk, hmainOk⟩ :=
    Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  rw [hsys] at hsys'
  cases hsys'
  simp only [Ix.Cert.MultiStark.Pinned.keyFloorOk, Aiur.meetsInnerProvedPreset,
    Aiur.maxProofOfWorkBits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfloor
  have hpre := hfloor.2
  rw [hfri]
  simp only [Cryptix.CertiFRI.P3.Wire.KeyParams.toFriParams]
  exact ⟨hpre.1.1.1.2, hpre.1.1.2, hpre.2, of_decide_eq_true hpre.1.2, hadm, hpinOk, hmainOk⟩

/-- **Unconditional full-cap (`~61.7`-bit) concrete-bridge standard-QRO soundness for ANY inner
`v6` key passing `Ix.Cert.MultiStark.Pinned.keyOk`** (up to `2^30` trace rows, ZERO
`BatchLogDegLE 23`, ZERO `hk`, ZERO `hpreH`, ZERO `hAcc`, ZERO `CompInDomain`). -/
theorem innerV6_keyOk_stdQroFull
    (s₀ : Digest) (key : Cryptix.CertiFRI.P3.Wire.Key) (sys : System Goldilocks Digest)
    (hkey : Ix.Cert.MultiStark.Pinned.keyOk key = true)
    (hsys : key.toPinnedSystem = some sys)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds.shards *
      shardQueriesPinnedSponge sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
      (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
        PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
          (pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H)
          (attempt a) = true ∧
        BatchCoveredPinned sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds
          (attempt a) ∧
        ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card
        (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
          PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
            (pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H)
            (attempt a) = true ∧
          BatchCoveredPinned sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds
            (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      24 * ((Q + Nv : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
        96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * (Nv : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  obtain ⟨hbl, hqn, hqpow, hcpow, hadm, hpinOk, hmainOk⟩ := keyOk_to_innerV6_checked hkey hsys
  exact stdQroFull_verifyBatchTensorPinned_v6_uncond_checked s₀ sys
    (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds hbl hqn hqpow hadm hpinOk hmainOk
    hfslots hslots (hcpow.trans hwidth) (by omega) hwidth hAdvU hψ0 Q Nv hNv attempt

/-- **Clean `61.5`-bit corollary (`≤ (7 / 8) * ((Q + Nv)^2 / 2^123)`) for ANY inner `v6` key
passing `Ix.Cert.MultiStark.Pinned.keyOk`** whenever `(Q + Nv)^2 ≤ 2^123`. -/
theorem innerV6_keyOk_stdQro61_5
    (s₀ : Digest) (key : Cryptix.CertiFRI.P3.Wire.Key) (sys : System Goldilocks Digest)
    (hkey : Ix.Cert.MultiStark.Pinned.keyOk key = true)
    (hsys : key.toPinnedSystem = some sys)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : (Q + Nv) ^ 2 ≤ 2 ^ 123)
    (hNv : (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds.shards *
      shardQueriesPinnedSponge sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
      (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
        PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
          (pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H)
          (attempt a) = true ∧
        BatchCoveredPinned sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds
          (attempt a) ∧
        ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card
        (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
          PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
            (pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H)
            (attempt a) = true ∧
          BatchCoveredPinned sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds
            (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  obtain ⟨hbl, hqn, hqpow, hcpow, hadm, hpinOk, hmainOk⟩ := keyOk_to_innerV6_checked hkey hsys
  exact stdQro61_5_verifyBatchTensorPinned_v6_uncond_checked s₀ sys
    (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds hbl hqn hqpow hadm hpinOk hmainOk
    hfslots hslots (hcpow.trans hwidth) (by omega) hwidth hAdvU hψ0 hQ hNv attempt

/-- **Clean `61`-bit corollary (`≤ ((Q + Nv) / 2^61)^2`) for ANY inner `v6` key passing
`Ix.Cert.MultiStark.Pinned.keyOk`** whenever `Q + Nv ≤ 2^61`. -/
theorem innerV6_keyOk_stdQro61
    (s₀ : Digest) (key : Cryptix.CertiFRI.P3.Wire.Key) (sys : System Goldilocks Digest)
    (hkey : Ix.Cert.MultiStark.Pinned.keyOk key = true)
    (hsys : key.toPinnedSystem = some sys)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 61)
    (hNv : (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds.shards *
      shardQueriesPinnedSponge sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
      (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
        PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
          (pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H)
          (attempt a) = true ∧
        BatchCoveredPinned sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds
          (attempt a) ∧
        ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card
        (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
          PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
            (pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H)
            (attempt a) = true ∧
          BatchCoveredPinned sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds
            (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 61) ^ 2 := by
  obtain ⟨hbl, hqn, hqpow, hcpow, hadm, hpinOk, hmainOk⟩ := keyOk_to_innerV6_checked hkey hsys
  exact stdQro61_verifyBatchTensorPinned_v6_uncond_checked s₀ sys
    (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds hbl hqn hqpow hadm hpinOk hmainOk
    hfslots hslots (hcpow.trans hwidth) (by omega) hwidth hAdvU hψ0 hQ hNv attempt

/-- **Strict sub-unit (`< 1`) `61.5`-bit corollary for ANY inner `v6` key passing
`Ix.Cert.MultiStark.Pinned.keyOk`** whenever `(Q + Nv)^2 ≤ 2^123`. -/
theorem innerV6_keyOk_stdQro61_5_sub_one
    (s₀ : Digest) (key : Cryptix.CertiFRI.P3.Wire.Key) (sys : System Goldilocks Digest)
    (hkey : Ix.Cert.MultiStark.Pinned.keyOk key = true)
    (hsys : key.toPinnedSystem = some sys)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : (Q + Nv) ^ 2 ≤ 2 ^ 123)
    (hNv : (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds.shards *
      shardQueriesPinnedSponge sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
      (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
        PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
          (pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H)
          (attempt a) = true ∧
        BatchCoveredPinned sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds
          (attempt a) ∧
        ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card
        (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
          PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
            (pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H)
            (attempt a) = true ∧
          BatchCoveredPinned sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds
            (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) < 1 := by
  obtain ⟨hbl, hqn, hqpow, hcpow, hadm, hpinOk, hmainOk⟩ := keyOk_to_innerV6_checked hkey hsys
  exact stdQro61_5_verifyBatchTensorPinned_v6_uncond_checked_sub_one s₀ sys
    (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds hbl hqn hqpow hadm hpinOk hmainOk
    hfslots hslots (hcpow.trans hwidth) (by omega) hwidth hAdvU hψ0 hQ hNv attempt

/-- **Full-cap classical ideal-sponge ROM soundness (`≤ N / 2^128` for `6 N ≤ 2^128`, `127.71b`
ideal sponge) for ANY inner `v6` key passing `Ix.Cert.MultiStark.Pinned.keyOk`** (zero
`sys.maxLogDegree ≤ 23` restriction). -/
theorem innerV6_keyOk_classical_rom_569
    (s₀ : Digest) (key : Cryptix.CertiFRI.P3.Wire.Key) (sys : System Goldilocks Digest)
    (hkey : Ix.Cert.MultiStark.Pinned.keyOk key = true)
    (hsys : key.toPinnedSystem = some sys)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots) (hwidth : 32 ≤ width)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.shards *
      shardQueriesPinnedSponge sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds 32) ≤
      2 ^ 128)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys false f (attempt out.1) = true ∧
            BatchCoveredPinned sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds
              (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys
        (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds false adv attempt) [] ≤
      ((Q + (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.shards *
        shardQueriesPinnedSponge sys
          (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds 32 : ℕ) : ℝ) / 2 ^ 128 := by
  obtain ⟨hbl, hqn, hqpow, hcpow, hadm, hpinOk, hmainOk⟩ := keyOk_to_innerV6_checked hkey hsys
  exact soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_digest32_checked
    (B := (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds) s₀ sys hbl hqn hqpow hadm hpinOk
    hmainOk hfslots hslots (hcpow.trans hwidth) (by omega) hwidth hadv hQ attempt

/-- **Unconditional full-cap (`~61.7`-bit) concrete-bridge standard-QRO soundness for transparent
Endpoint 1 `compact400KBBalanced`** (up to `2^28` trace rows, `L = 8`, ZERO `BatchLogDegLE`,
ZERO `hk`, ZERO `hpreH`, ZERO `hAcc`, ZERO `CompInDomain`). -/
theorem ep1Balanced_checked_stdQroFull
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 B sys = true)
    (hmainOk : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
          (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
        BatchCoveredPinned sys B.toBounds (attempt a) ∧
        ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      24 * ((Q + Nv : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
        96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * (Nv : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) :=
  stdQroFull_verifyBatchTensorMultiArityPinned_ep1_uncond_checked s₀ sys B hfri hadm hpinOk
    hmainOk hfslots hslots hwidth hAdvU hψ0 Q Nv hNv attempt

/-- **Clean `61.5`-bit corollary (`≤ (7 / 8) * ((Q + Nv)^2 / 2^123)`) for full-cap transparent
Endpoint 1 `compact400KBBalanced`**. -/
theorem ep1Balanced_checked_stdQro61_5
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 B sys = true)
    (hmainOk : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : (Q + Nv) ^ 2 ≤ 2 ^ 123)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
          (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
        BatchCoveredPinned sys B.toBounds (attempt a) ∧
        ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv : ℝ) ^ 2) / (2 : ℝ) ^ 123) :=
  stdQro61_5_verifyBatchTensorMultiArityPinned_ep1_uncond_checked s₀ sys B hfri hadm hpinOk
    hmainOk hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt

/-- **Strict sub-unit (`< 1`) `61.5`-bit corollary for full-cap transparent Endpoint 1
`compact400KBBalanced`**. -/
theorem ep1Balanced_checked_stdQro61_5_sub_one
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 B sys = true)
    (hmainOk : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : (Q + Nv) ^ 2 ≤ 2 ^ 123)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
          (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
        BatchCoveredPinned sys B.toBounds (attempt a) ∧
        ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) < 1 :=
  stdQro61_5_verifyBatchTensorMultiArityPinned_ep1_uncond_checked_sub_one s₀ sys B hfri hadm
    hpinOk hmainOk hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt

/-- **Clean `61`-bit corollary (`≤ ((Q + Nv) / 2^61)^2`) for full-cap transparent Endpoint 1
`compact400KBFast`** (`L = 7`). -/
theorem ep1Fast_checked_stdQro61
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hpinOk : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 7 B sys = true)
    (hmainOk : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : 63 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 61)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
          (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
        BatchCoveredPinned sys B.toBounds (attempt a) ∧
        ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 61) ^ 2 :=
  stdQro61_verifyBatchTensorMultiArityPinned_ep1Fast_uncond_checked s₀ sys B hfri hadm hpinOk
    hmainOk hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt

/-- **Clean `61`-bit corollary (`≤ ((Q + Nv) / 2^61)^2`) for full-cap transparent Endpoint 1
`ultraCompact400KBZk`** (`L = 10`, non-hiding shape). -/
theorem ep1Compact_checked_stdQro61
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 10 B sys = true)
    (hmainOk : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 61)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
          (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
        BatchCoveredPinned sys B.toBounds (attempt a) ∧
        ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 61) ^ 2 :=
  stdQro61_verifyBatchTensorMultiArityPinned_ep1Compact_uncond_checked s₀ sys B hfri hadm hpinOk
    hmainOk hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt

end FullCapUncond

/-! ## 3. Concrete Ix Production Shape Ceilings & Pure-Kernel Discharges (`(3 / 4) / 2 ^ 133`) -/

/-- Honest concrete inner-layer shape ceiling for shipped Protocol `v6` binary pinned FRI
(`lb = 2, q ≥ 128, qpow = 20`, `θ = 553 / 1024`, `L = 7`, `C(7, 2) = 21`, `Kmax = 26`),
compatible with real decoded Ix keys whose `sys.maxLogDegree` is full-cap (`30`): constrains
preprocessed trace log-heights (`hpreH`), circuit count, widths, and the numeric ceilings for
`BatchBounds`, with **NO false `sys.maxLogDegree ≤ 23` hypothesis**. -/
structure InnerV6ShapeBounds (sys : System Goldilocks Digest) (B : BatchBounds)
    (maxPreDeg maxCircs maxWidth maxC maxZ maxCoset maxRows maxItems maxLen : ℕ) : Prop where
  hlogBlowup : sys.fri.logBlowup = 2
  hnumQueries : 128 ≤ sys.fri.numQueries
  hqueryPow : sys.fri.queryPowBits = 20
  hadm : sys.admissible = true
  hmainOk : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true
  hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ maxPreDeg
  hcircs : sys.circuits.size ≤ maxCircs
  hmaxWidth : maxWidthBound sys 3 ≤ maxWidth
  hconstraint : constraintBound sys 3 ≤ maxC
  hzeta : zetaBound sys ≤ maxZ
  hcoset : cosetBound sys ≤ maxCoset
  hrows : B.toBounds.rows ≤ maxRows
  hrowItem : rowItemBound B.toBounds ≤ maxItems
  hlen : lenBound sys B.toBounds ≤ maxLen
  hNp : Cryptix.CertiFRI.Stark.Admissible.boundsMax sys B < Goldilocks.order

/-- Honest concrete Endpoint 1 shape ceiling for shipped transparent 8-ary pinned FRI
(`FriParams.compact400KBBalanced`, `θ = 289 / 1024`, `L = 13`, `C(13, 2) = 78`), compatible with
real decoded keys whose `sys.maxLogDegree` is full-cap (`28`), with **NO false
`sys.maxLogDegree ≤ 23` hypothesis**. -/
structure Ep1V6ShapeBounds (sys : System Goldilocks Digest) (B : BatchBounds)
    (maxPreDeg maxCircs maxWidth maxC maxZ maxCoset maxRows maxItems maxLen : ℕ) : Prop where
  hfri : sys.fri = FriParams.compact400KBBalanced
  hadm : sys.admissible = true
  hmainOk : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true
  hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ maxPreDeg
  hcircs : sys.circuits.size ≤ maxCircs
  hmaxWidth : maxWidthBound sys 3 ≤ maxWidth
  hconstraint : constraintBound sys 3 ≤ maxC
  hzeta : zetaBound sys ≤ maxZ
  hcoset : cosetBound sys ≤ maxCoset
  hrows : B.toBounds.rows ≤ maxRows
  hrowItem : rowItemBound B.toBounds ≤ maxItems
  hlen : lenBound sys B.toBounds ≤ maxLen
  hNp : Cryptix.CertiFRI.Stark.Admissible.boundsMax sys B < Goldilocks.order

/-- Pure-kernel master arithmetic inequality for Release `0.5` (`(3 / 4) / 2 ^ 133` over
`Goldilocks^3`): `4 * 2 ^ 133 * x ≤ 3 * Goldilocks.order ^ 3` for every `x ≤ 2 ^ 56`
(over `2.5` bits below the `3 * p^3 / 2^135 ≈ 2^58.58` ceiling; zero `native_decide`). -/
theorem v6_133_nat_bound_of_le_pow56 {x : ℕ} (hx : x ≤ 2 ^ 56) :
    4 * 2 ^ 133 * x ≤ 3 * Goldilocks.order ^ 3 := by
  have h1 : 4 * 2 ^ 133 * x ≤ 4 * 2 ^ 133 * 2 ^ 56 := Nat.mul_le_mul_left _ hx
  have h2 : 4 * 2 ^ 133 * 2 ^ 56 ≤ 3 * Goldilocks.order ^ 3 := by
    unfold Goldilocks.order; norm_num
  exact h1.trans h2

/-- Pure-kernel master arithmetic inequality for Release `0.5` (`(3 / 4) / 2 ^ 133` over
`Goldilocks^3`): `4 * 2 ^ 133 * x ≤ 3 * Goldilocks.order ^ 3` for every `x ≤ 2 ^ 58`
(`2 ^ 193 < 3 * (2^64 - 2^32 + 1)^3`, `~0.58` bits headroom; zero `native_decide`). -/
theorem v6_133_nat_bound_of_le_pow58 {x : ℕ} (hx : x ≤ 2 ^ 58) :
    4 * 2 ^ 133 * x ≤ 3 * Goldilocks.order ^ 3 := by
  have h1 : 4 * 2 ^ 133 * x ≤ 4 * 2 ^ 133 * 2 ^ 58 := Nat.mul_le_mul_left _ hx
  have h2 : 4 * 2 ^ 133 * 2 ^ 58 ≤ 3 * Goldilocks.order ^ 3 := by
    unfold Goldilocks.order; norm_num
  exact h1.trans h2

/-- Monotonic lift from ceiling inequalities to all inner `v6` 133-bit hypotheses (`L = 7`,
`C(7, 2) = 21`, `kCol + kOpen ≤ 26`, `hpreH ≤ 23`, arbitrary `sys.maxLogDegree`). -/
theorem inner_v6_hypotheses_of_ceilings {sys : System Goldilocks Digest} {B : BatchBounds}
    {maxPreDeg maxCircs maxWidth maxC maxZ maxCoset maxRows maxItems maxLen : ℕ}
    (h : InnerV6ShapeBounds sys B maxPreDeg maxCircs maxWidth maxC maxZ maxCoset maxRows maxItems
      maxLen)
    (hpre_c : maxPreDeg ≤ 23)
    (hk_c : tensorNumChallenges maxWidth + tensorNumChallenges (9 * maxCircs) ≤ 26)
    (hC_c : 4 * 2 ^ 133 * (7 * maxC) ≤ 3 * Goldilocks.order ^ 3)
    (hZ_c : 4 * 2 ^ 133 * (7 * maxZ + maxCoset) ≤ 3 * Goldilocks.order ^ 3)
    (hβ_c : 4 * 2 ^ 133 * (2 * maxItems) ≤ 3 * Goldilocks.order ^ 3)
    (hγ_c : 4 * 2 ^ 133 * (2 * maxItems * maxLen) ≤ 3 * Goldilocks.order ^ 3)
    (hpin_c : 4 * 2 ^ 133 * (21 * maxRows) ≤ 3 * Goldilocks.order ^ 3) :
    (∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23) ∧
    (tensorNumChallenges (maxWidthBound sys 3) +
      tensorNumChallenges (9 * sys.circuits.size) ≤ 26) ∧
    4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (21 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3 := by
  have hkW : tensorNumChallenges (maxWidthBound sys 3) ≤ tensorNumChallenges maxWidth :=
    tensorNumChallenges_mono h.hmaxWidth
  have hkO : tensorNumChallenges (9 * sys.circuits.size) ≤ tensorNumChallenges (9 * maxCircs) :=
    tensorNumChallenges_mono (Nat.mul_le_mul_left 9 h.hcircs)
  refine ⟨fun ci => (h.hpreH ci).trans hpre_c, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((Nat.sub_le _ 1).trans h.hconstraint))).trans hC_c
  · exact (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ h.hzeta) h.hcoset)).trans hZ_c
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.hrowItem)).trans hβ_c
  · exact (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ h.hrowItem) h.hlen)).trans hγ_c
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.hrows)).trans hpin_c

/-- Monotonic lift from ceiling inequalities to all Endpoint 1 `compact400KBBalanced` 133-bit
hypotheses (`L = 13`, `C(13, 2) = 78`, `hpreH ≤ 23`, arbitrary `sys.maxLogDegree`). -/
theorem ep1_v6_hypotheses_of_ceilings {sys : System Goldilocks Digest} {B : BatchBounds}
    {maxPreDeg maxCircs maxWidth maxC maxZ maxCoset maxRows maxItems maxLen : ℕ}
    (h : Ep1V6ShapeBounds sys B maxPreDeg maxCircs maxWidth maxC maxZ maxCoset maxRows maxItems
      maxLen)
    (hpre_c : maxPreDeg ≤ 23)
    (hC_c : 4 * 2 ^ 133 * (13 * maxC) ≤ 3 * Goldilocks.order ^ 3)
    (hZ_c : 4 * 2 ^ 133 * (13 * maxZ + maxCoset) ≤ 3 * Goldilocks.order ^ 3)
    (hβ_c : 4 * 2 ^ 133 * (2 * maxItems) ≤ 3 * Goldilocks.order ^ 3)
    (hγ_c : 4 * 2 ^ 133 * (2 * maxItems * maxLen) ≤ 3 * Goldilocks.order ^ 3)
    (hpin_c : 4 * 2 ^ 133 * (78 * maxRows) ≤ 3 * Goldilocks.order ^ 3) :
    (∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23) ∧
    4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (78 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3 := by
  refine ⟨fun ci => (h.hpreH ci).trans hpre_c, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((Nat.sub_le _ 1).trans h.hconstraint))).trans hC_c
  · exact (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ h.hzeta) h.hcoset)).trans hZ_c
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.hrowItem)).trans hβ_c
  · exact (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ h.hrowItem) h.hlen)).trans hγ_c
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.hrows)).trans hpin_c

/-! ### 3.1 Concrete Shape Abbreviations (`ixvm-2p23`, `ixvm-c-2p23`, `aggr-2p22`, `rec-2p22`, `ep1-v6-hop4`)

All `maxZ` and `maxCoset` ceilings are sized for **full-cap decoded keys** (`sys.maxLogDegree = 30`
inner / `28` EP1), so real decoded Ix keys satisfy these shapes directly while still clearing the
`(3 / 4) / 2 ^ 133` numeric budget! -/

/-- Concrete IxVM `2^23` shape (up to 288 circuits, max width ≤ 8192, `kCol + kOpen = 13 + 12 = 25 ≤ 26`,
max lookup width ≤ 264, 64 shards, full-cap `maxLogDegree = 30` compatible `maxZ`/`maxCoset`) under shipped `v6`. -/
abbrev IxVm2p23_64ShShape (sys : System Goldilocks Digest) (B : BatchBounds) : Prop :=
  InnerV6ShapeBounds sys B 23 288 8192 5242 26843545600 9895604649984 160000000000 4398046511104 264

/-- Concrete IxVM `2^23` shape (up to 288 circuits, max width ≤ 8192, `kCol + kOpen = 13 + 12 = 25 ≤ 26`,
max lookup width ≤ 264, up to **4,096 shards**, full-cap `maxLogDegree = 30` compatible `maxZ`/`maxCoset`)
under shipped `v6`. -/
abbrev IxVm2p23_4096ShShape (sys : System Goldilocks Digest) (B : BatchBounds) : Prop :=
  InnerV6ShapeBounds sys B 23 288 8192 5242 26843545600 9895604649984 10240000000000 281474976710656 264

/-- Concrete auto-grouped compiled IxVM (`ixvm-c-2p23`) shape (up to 910 circuits, max width ≤ 4096,
`kCol + kOpen = 12 + 13 = 25 ≤ 26`, max lookup width ≤ 256, 64 shards, full-cap `maxLogDegree = 30`
compatible `maxZ`/`maxCoset`) under shipped `v6`. -/
abbrev IxVmC2p23_64ShShape (sys : System Goldilocks Digest) (B : BatchBounds) : Prop :=
  InnerV6ShapeBounds sys B 23 910 4096 32768 68719476736 31267361914880 488552529920 8796093022208 256

/-- Concrete auto-grouped compiled IxVM (`ixvm-c-2p23`) shape (up to 910 circuits, max width ≤ 4096,
`kCol + kOpen = 12 + 13 = 25 ≤ 26`, max lookup width ≤ 256, up to **4,096 shards**, full-cap
`maxLogDegree = 30` compatible `maxZ`/`maxCoset`) under shipped `v6`. -/
abbrev IxVmC2p23_4096ShShape (sys : System Goldilocks Digest) (B : BatchBounds) : Prop :=
  InnerV6ShapeBounds sys B 23 910 4096 32768 68719476736 31267361914880 31267361914880 562949953421312 256

/-- Concrete Aggregation `2^22` shape (60 circuits, max width ≤ 4096, 16 shards, full-cap
`maxLogDegree = 30` compatible) under shipped `v6`. -/
abbrev Aggr2p22_16ShShape (sys : System Goldilocks Digest) (B : BatchBounds) : Prop :=
  InnerV6ShapeBounds sys B 22 60 4096 6009 26843545600 2061584302080 3826274304 112147331072 140

/-- Concrete Recursion `2^22` shape (53 circuits, max width ≤ 4096, 1 shard, full-cap
`maxLogDegree = 30` compatible) under shipped `v6`. -/
abbrev Rec2p22_1ShShape (sys : System Goldilocks Digest) (B : BatchBounds) : Prop :=
  InnerV6ShapeBounds sys B 22 53 4096 6009 26843545600 1821066133504 209782016 6526864192 140

/-- Concrete Transparent Endpoint 1 `ep1-v6-hop4` shape (1 Plonkish circuit, max width 79,
full-cap `maxLogDegree = 28` compatible `maxZ`/`maxCoset`, 8-ary `FriParams.compact400KBBalanced`):
the removed Plonkish shrinker's outer shape, not the shipped Aiur v3 shrinker's. -/
abbrev Ep1V6Hop4Shape (sys : System Goldilocks Digest) (B : BatchBounds) : Prop :=
  Ep1V6ShapeBounds sys B 23 1 79 59 21743271936 34359738368 8388608 503317568 8

/-! ### 3.2 Pure-Kernel Integer Discharges (`hpreH`, `hk`, `hC`, `hZ`, `hβ`, `hγ`, `hpin`, `< p`) -/

/-- LogUp row-item ceiling: even at **4,096 shards** of `ixvm-2p23`, `rowItemBound B` (`≤ 2^48`)
stays strictly below Goldilocks `p = 2^64 - 2^32 + 1` (by `> 15` bits). -/
theorem ixVm2p23_4096sh_balance_lt_p {sys : System Goldilocks Digest} {B : BatchBounds}
    (h : IxVm2p23_4096ShShape sys B) : rowItemBound B.toBounds < Goldilocks.order := by
  have h1 : 281474976710656 < Goldilocks.order := by
    unfold Goldilocks.order; decide
  exact lt_of_le_of_lt h.hrowItem h1

/-- Pure-kernel discharge of `hpreH`, `hk (≤ 26)`, and all five 133-bit inequalities for
`ixvm-2p23` at **4,096 shards** (full-cap `sys.maxLogDegree = 30` compatible). -/
theorem ixVm2p23_4096sh_hypotheses {sys : System Goldilocks Digest} {B : BatchBounds}
    (h : IxVm2p23_4096ShShape sys B) :
    (∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23) ∧
    (tensorNumChallenges (maxWidthBound sys 3) +
      tensorNumChallenges (9 * sys.circuits.size) ≤ 26) ∧
    4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (21 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3 :=
  inner_v6_hypotheses_of_ceilings h
    (by decide)
    (by decide)
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow58 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))

/-- Pure-kernel discharge for `ixvm-2p23` at 64 shards. -/
theorem ixVm2p23_64sh_hypotheses {sys : System Goldilocks Digest} {B : BatchBounds}
    (h : IxVm2p23_64ShShape sys B) :
    (∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23) ∧
    (tensorNumChallenges (maxWidthBound sys 3) +
      tensorNumChallenges (9 * sys.circuits.size) ≤ 26) ∧
    4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (21 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3 :=
  ixVm2p23_4096sh_hypotheses
    { h with
      hrows := h.hrows.trans (by decide)
      hrowItem := h.hrowItem.trans (by decide) }

/-- LogUp row-item ceiling: even at **4,096 shards** of compiled `ixvm-c-2p23`,
`rowItemBound B` (`≤ 2^49`) stays strictly below Goldilocks `p = 2^64 - 2^32 + 1` (by `> 14` bits). -/
theorem ixVmC2p23_4096sh_balance_lt_p {sys : System Goldilocks Digest} {B : BatchBounds}
    (h : IxVmC2p23_4096ShShape sys B) : rowItemBound B.toBounds < Goldilocks.order := by
  have h1 : 562949953421312 < Goldilocks.order := by
    unfold Goldilocks.order; decide
  exact lt_of_le_of_lt h.hrowItem h1

/-- Pure-kernel discharge of `hpreH`, `hk (≤ 26)`, and all five 133-bit inequalities for
auto-grouped compiled `ixvm-c-2p23` at **4,096 shards** (full-cap `sys.maxLogDegree = 30`
compatible). -/
theorem ixVmC2p23_4096sh_hypotheses {sys : System Goldilocks Digest} {B : BatchBounds}
    (h : IxVmC2p23_4096ShShape sys B) :
    (∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23) ∧
    (tensorNumChallenges (maxWidthBound sys 3) +
      tensorNumChallenges (9 * sys.circuits.size) ≤ 26) ∧
    4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (21 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3 :=
  inner_v6_hypotheses_of_ceilings h
    (by decide)
    (by decide)
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow58 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))

/-- Pure-kernel discharge for auto-grouped compiled `ixvm-c-2p23` at 64 shards. -/
theorem ixVmC2p23_64sh_hypotheses {sys : System Goldilocks Digest} {B : BatchBounds}
    (h : IxVmC2p23_64ShShape sys B) :
    (∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23) ∧
    (tensorNumChallenges (maxWidthBound sys 3) +
      tensorNumChallenges (9 * sys.circuits.size) ≤ 26) ∧
    4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (21 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3 :=
  ixVmC2p23_4096sh_hypotheses
    { h with
      hrows := h.hrows.trans (by decide)
      hrowItem := h.hrowItem.trans (by decide) }

/-- Pure-kernel discharge for `aggr-2p22` (16 shards). -/
theorem aggr2p22_16sh_hypotheses {sys : System Goldilocks Digest} {B : BatchBounds}
    (h : Aggr2p22_16ShShape sys B) :
    (∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23) ∧
    (tensorNumChallenges (maxWidthBound sys 3) +
      tensorNumChallenges (9 * sys.circuits.size) ≤ 26) ∧
    4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (21 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3 :=
  inner_v6_hypotheses_of_ceilings h
    (by decide)
    (by decide)
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))

/-- Pure-kernel discharge for `rec-2p22` (1 shard). -/
theorem rec2p22_1sh_hypotheses {sys : System Goldilocks Digest} {B : BatchBounds}
    (h : Rec2p22_1ShShape sys B) :
    (∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23) ∧
    (tensorNumChallenges (maxWidthBound sys 3) +
      tensorNumChallenges (9 * sys.circuits.size) ≤ 26) ∧
    4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (21 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3 :=
  aggr2p22_16sh_hypotheses
    { h with
      hcircs := h.hcircs.trans (by decide)
      hcoset := h.hcoset.trans (by decide)
      hrows := h.hrows.trans (by decide)
      hrowItem := h.hrowItem.trans (by decide) }

/-- Pure-kernel discharge for transparent Endpoint 1 `ep1-v6-hop4` (8-ary `compact400KBBalanced`,
full-cap `sys.maxLogDegree = 28` compatible). -/
theorem ep1V6Hop4_hypotheses {sys : System Goldilocks Digest} {B : BatchBounds}
    (h : Ep1V6Hop4Shape sys B) :
    (∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23) ∧
    4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (78 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3 :=
  ep1_v6_hypotheses_of_ceilings h
    (by decide)
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))
    (v6_133_nat_bound_of_le_pow56 (by decide))

/-! ## 4. Discharged Concrete-Bridge Unconditional `64.0`-Bit Standard-QRO Theorems
    on All Five Concrete Ix Production Shapes (`BatchLogDegLE 23`, Zero `hAcc`) -/

section ConcreteSoundness64

variable {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]

/-- **Concrete-bridge unconditional `64.0`-bit standard-QRO soundness for `ixvm-2p23` (64 shards,
`BatchLogDegLE 23`, zero `hAcc`, zero `CompInDomain`, zero `sys.maxLogDegree ≤ 23` restriction).** -/
theorem ixVm2p23_64sh_stdQro64_uncond
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hshape : IxVm2p23_64ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
          (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
        BatchCoveredPinned sys B.toBounds (attempt a) ∧
        BatchLogDegLE 23 (attempt a) ∧
        ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  obtain ⟨hpreH, hk, hC, hZ, hβ, hγ, hpin⟩ := ixVm2p23_64sh_hypotheses hshape
  exact stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked s₀ sys B
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hshape.hadm hshape.hmainOk
    hpreH hk hC hZ hβ hγ hpin hshape.hNp hfslots hslots hcommit hquery hwidth
    hAdvU hψ0 hQ hNv attempt

/-- Strict sub-unit (`< 1`) concrete-bridge unconditional `64.0`-bit standard-QRO corollary for
`ixvm-2p23` (64 shards, `BatchLogDegLE 23`). -/
theorem ixVm2p23_64sh_stdQro64_uncond_sub_one
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hshape : IxVm2p23_64ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
          (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
        BatchCoveredPinned sys B.toBounds (attempt a) ∧
        BatchLogDegLE 23 (attempt a) ∧
        ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) < 1 := by
  obtain ⟨hpreH, hk, hC, hZ, hβ, hγ, hpin⟩ := ixVm2p23_64sh_hypotheses hshape
  exact stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked_sub_one s₀ sys B
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hshape.hadm hshape.hmainOk
    hpreH hk hC hZ hβ hγ hpin hshape.hNp hfslots hslots hcommit hquery hwidth
    hAdvU hψ0 hQ hNv attempt

/-- **Concrete-bridge unconditional `64.0`-bit standard-QRO soundness for `ixvm-2p23` up to
4,096 shards (`BatchLogDegLE 23`, zero `hAcc`, zero `CompInDomain`).** -/
theorem ixVm2p23_4096sh_stdQro64_uncond
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
          (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
        BatchCoveredPinned sys B.toBounds (attempt a) ∧
        BatchLogDegLE 23 (attempt a) ∧
        ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  obtain ⟨hpreH, hk, hC, hZ, hβ, hγ, hpin⟩ := ixVm2p23_4096sh_hypotheses hshape
  exact stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked s₀ sys B
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hshape.hadm hshape.hmainOk
    hpreH hk hC hZ hβ hγ hpin hshape.hNp hfslots hslots hcommit hquery hwidth
    hAdvU hψ0 hQ hNv attempt

/-- Strict sub-unit (`< 1`) concrete-bridge unconditional `64.0`-bit standard-QRO corollary for
`ixvm-2p23` up to 4,096 shards (`BatchLogDegLE 23`). -/
theorem ixVm2p23_4096sh_stdQro64_uncond_sub_one
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
          (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
        BatchCoveredPinned sys B.toBounds (attempt a) ∧
        BatchLogDegLE 23 (attempt a) ∧
        ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) < 1 := by
  obtain ⟨hpreH, hk, hC, hZ, hβ, hγ, hpin⟩ := ixVm2p23_4096sh_hypotheses hshape
  exact stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked_sub_one s₀ sys B
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hshape.hadm hshape.hmainOk
    hpreH hk hC hZ hβ hγ hpin hshape.hNp hfslots hslots hcommit hquery hwidth
    hAdvU hψ0 hQ hNv attempt

/-- **Concrete-bridge unconditional `64.0`-bit standard-QRO soundness for compiled `ixvm-c-2p23`
(64 shards, `BatchLogDegLE 23`, zero `hAcc`, zero `CompInDomain`, zero `sys.maxLogDegree ≤ 23`
restriction).** -/
theorem ixVmC2p23_64sh_stdQro64_uncond
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hshape : IxVmC2p23_64ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
          (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
        BatchCoveredPinned sys B.toBounds (attempt a) ∧
        BatchLogDegLE 23 (attempt a) ∧
        ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  obtain ⟨hpreH, hk, hC, hZ, hβ, hγ, hpin⟩ := ixVmC2p23_64sh_hypotheses hshape
  exact stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked s₀ sys B
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hshape.hadm hshape.hmainOk
    hpreH hk hC hZ hβ hγ hpin hshape.hNp hfslots hslots hcommit hquery hwidth
    hAdvU hψ0 hQ hNv attempt

/-- Strict sub-unit (`< 1`) concrete-bridge unconditional `64.0`-bit standard-QRO corollary for
compiled `ixvm-c-2p23` (64 shards, `BatchLogDegLE 23`). -/
theorem ixVmC2p23_64sh_stdQro64_uncond_sub_one
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hshape : IxVmC2p23_64ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
          (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
        BatchCoveredPinned sys B.toBounds (attempt a) ∧
        BatchLogDegLE 23 (attempt a) ∧
        ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) < 1 := by
  obtain ⟨hpreH, hk, hC, hZ, hβ, hγ, hpin⟩ := ixVmC2p23_64sh_hypotheses hshape
  exact stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked_sub_one s₀ sys B
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hshape.hadm hshape.hmainOk
    hpreH hk hC hZ hβ hγ hpin hshape.hNp hfslots hslots hcommit hquery hwidth
    hAdvU hψ0 hQ hNv attempt

/-- **Concrete-bridge unconditional `64.0`-bit standard-QRO soundness for compiled `ixvm-c-2p23`
up to 4,096 shards (`BatchLogDegLE 23`, zero `hAcc`, zero `CompInDomain`).** -/
theorem ixVmC2p23_4096sh_stdQro64_uncond
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hshape : IxVmC2p23_4096ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
          (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
        BatchCoveredPinned sys B.toBounds (attempt a) ∧
        BatchLogDegLE 23 (attempt a) ∧
        ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  obtain ⟨hpreH, hk, hC, hZ, hβ, hγ, hpin⟩ := ixVmC2p23_4096sh_hypotheses hshape
  exact stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked s₀ sys B
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hshape.hadm hshape.hmainOk
    hpreH hk hC hZ hβ hγ hpin hshape.hNp hfslots hslots hcommit hquery hwidth
    hAdvU hψ0 hQ hNv attempt

/-- Strict sub-unit (`< 1`) concrete-bridge unconditional `64.0`-bit standard-QRO corollary for
compiled `ixvm-c-2p23` up to 4,096 shards (`BatchLogDegLE 23`). -/
theorem ixVmC2p23_4096sh_stdQro64_uncond_sub_one
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hshape : IxVmC2p23_4096ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
          (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
        BatchCoveredPinned sys B.toBounds (attempt a) ∧
        BatchLogDegLE 23 (attempt a) ∧
        ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) < 1 := by
  obtain ⟨hpreH, hk, hC, hZ, hβ, hγ, hpin⟩ := ixVmC2p23_4096sh_hypotheses hshape
  exact stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked_sub_one s₀ sys B
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hshape.hadm hshape.hmainOk
    hpreH hk hC hZ hβ hγ hpin hshape.hNp hfslots hslots hcommit hquery hwidth
    hAdvU hψ0 hQ hNv attempt

/-- **Concrete-bridge unconditional `64.0`-bit standard-QRO soundness for `aggr-2p22` (16 shards,
`BatchLogDegLE 23`).** -/
theorem aggr2p22_16sh_stdQro64_uncond
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hshape : Aggr2p22_16ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
          (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
        BatchCoveredPinned sys B.toBounds (attempt a) ∧
        BatchLogDegLE 23 (attempt a) ∧
        ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  obtain ⟨hpreH, hk, hC, hZ, hβ, hγ, hpin⟩ := aggr2p22_16sh_hypotheses hshape
  exact stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked s₀ sys B
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hshape.hadm hshape.hmainOk
    hpreH hk hC hZ hβ hγ hpin hshape.hNp hfslots hslots hcommit hquery hwidth
    hAdvU hψ0 hQ hNv attempt

/-- **Concrete-bridge unconditional `64.0`-bit standard-QRO soundness for `rec-2p22` (1 shard,
`BatchLogDegLE 23`).** -/
theorem rec2p22_1sh_stdQro64_uncond
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hshape : Rec2p22_1ShShape sys B)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
          (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
        BatchCoveredPinned sys B.toBounds (attempt a) ∧
        BatchLogDegLE 23 (attempt a) ∧
        ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys false
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  obtain ⟨hpreH, hk, hC, hZ, hβ, hγ, hpin⟩ := rec2p22_1sh_hypotheses hshape
  exact stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked s₀ sys B
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hshape.hadm hshape.hmainOk
    hpreH hk hC hZ hβ hγ hpin hshape.hNp hfslots hslots hcommit hquery hwidth
    hAdvU hψ0 hQ hNv attempt

/-- **Concrete-bridge unconditional `64.0`-bit standard-QRO soundness for transparent Endpoint 1
`ep1-v6-hop4`** (8-ary `FriParams.compact400KBBalanced`, `BatchLogDegLE 23`, zero `hAcc`, zero
`CompInDomain`, zero `sys.maxLogDegree ≤ 23` restriction). -/
theorem ep1V6Hop4_stdQro64_uncond
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hshape : Ep1V6Hop4Shape sys B)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
          (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
        BatchCoveredPinned sys B.toBounds (attempt a) ∧
        BatchLogDegLE 23 (attempt a) ∧
        ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      ((Q + Nv : ℝ) / 2 ^ 64) ^ 2 := by
  obtain ⟨hpreH, hC, hZ, hβ, hγ, hpin⟩ := ep1V6Hop4_hypotheses hshape
  exact stdQro64_verifyBatchTensorMultiArityPinned_ep1_concrete_uncond_checked s₀ sys B
    hshape.hfri hshape.hadm hshape.hmainOk hpreH hC hZ hβ hγ hpin hshape.hNp
    hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt

/-- Strict sub-unit (`< 1`) concrete-bridge unconditional `64.0`-bit standard-QRO corollary for
transparent Endpoint 1 `ep1-v6-hop4` (`BatchLogDegLE 23`). -/
theorem ep1V6Hop4_stdQro64_uncond_sub_one
    (s₀ : Digest) (sys : System Goldilocks Digest) (B : BatchBounds)
    (hshape : Ep1V6Hop4Shape sys B)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
          (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
        BatchCoveredPinned sys B.toBounds (attempt a) ∧
        BatchLogDegLE 23 (attempt a) ∧
        ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys true
            (pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧
          BatchCoveredPinned sys B.toBounds (attempt a) ∧
          BatchLogDegLE 23 (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) < 1 := by
  obtain ⟨hpreH, hC, hZ, hβ, hγ, hpin⟩ := ep1V6Hop4_hypotheses hshape
  exact stdQro64_verifyBatchTensorMultiArityPinned_ep1_concrete_uncond_checked_sub_one s₀ sys B
    hshape.hfri hshape.hadm hshape.hmainOk hpreH hC hZ hβ hγ hpin hshape.hNp
    hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt

end ConcreteSoundness64

/-! ## 5. P1 Pre-Adversary Honest Classical Keygen (`BatchStatementHoldsBase`) &
    1-Shard Outer Compact QROM (Transparent & Hiding, Arbitrary `Profile`) -/

section PreKeygenAndOuterCompact

variable {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]

/-- **Full-cap (`~61.7`-bit) pre-adversary honest classical keygen standard-QRO
soundness for keys passing both `Pinned.keyOk` and `balanceKeyOk`** (up to `2^30` trace rows, ZERO
`BatchLogDegLE`, ZERO `hk`, ZERO `hpreH`, ZERO `hAcc`): yields **`BatchStatementHoldsBase
starkModel sys T B`** (full fixed-trace agreement `T` + integer `IntBalancedBy` + base-field
`TuplesBase`!). -/
theorem innerV6_keyOk_fixedKeygenBase_stdQroFull
    (s₀ : Digest) (key : Cryptix.CertiFRI.P3.Wire.Key) (sys : System Goldilocks Digest)
    (T : FixedKeygen.FixedTrace Goldilocks)
    (hkey : Ix.Cert.MultiStark.Pinned.keyOk key = true)
    (hsys : key.toPinnedSystem = some sys)
    (hbal : balanceKeyOk Goldilocks.order (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds sys = true)
    (hT : fixedTraceOk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots) (hwidth : 32 ≤ width)
    {advU : Digest → ℕ →
      QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d k, IsUnitary (advU d k))
    {ψ0 : QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds.shards *
      shardQueriesPinnedSponge sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds 32 ≤ Nv)
    (attempt : Digest →
      PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
        PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := pinnedFixedRootH s₀ sys T
          (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
          (pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H)
          (attempt d a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d)
          (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds (attempt d a) ∧
        statementOk sys (preambleClaims (attempt d a).batch.preamble)
          (attempt d a).batch.preamble.messages = true ∧
        ¬ BatchStatementHoldsBase starkModel sys T
            (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds (attempt d a).batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card
        (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
          PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T
            (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H)
            (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d)
            (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds (attempt d a) ∧
          statementOk sys (preambleClaims (attempt d a).batch.preamble)
            (attempt d a).batch.preamble.messages = true ∧
          ¬ BatchStatementHoldsBase starkModel sys T
              (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds (attempt d a).batch.preamble)
          (runWithOracle H
            (advU (pinnedFixedRootH s₀ sys T
              (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      24 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
        96 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  obtain ⟨hbl, hqn, hqpow, hcpow, hadm, hpinOk, hmainOk⟩ := keyOk_to_innerV6_checked hkey hsys
  exact stdQroFull_verifyBatchTensorPinned_v6_fixedKeygenBase_uncond_checked s₀ sys T
    (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds hbl hqn hqpow hadm hpinOk hmainOk
    hbal hT hfslots hslots (hcpow.trans hwidth) (by omega) hwidth hAdvU hψ0 Q Nv hNv attempt

/-- **Clean `61.5`-bit corollary (`≤ (7 / 8) * ((Q + Nv + 2 * NT)^2 / 2^123)`) for ANY inner
`v6` key passing `Pinned.keyOk` and `balanceKeyOk`** binding `BatchStatementHoldsBase` (fixed-trace `T` +
integer `IntBalancedBy` + base-field `TuplesBase`). -/
theorem innerV6_keyOk_fixedKeygenBase_stdQro61_5
    (s₀ : Digest) (key : Cryptix.CertiFRI.P3.Wire.Key) (sys : System Goldilocks Digest)
    (T : FixedKeygen.FixedTrace Goldilocks)
    (hkey : Ix.Cert.MultiStark.Pinned.keyOk key = true)
    (hsys : key.toPinnedSystem = some sys)
    (hbal : balanceKeyOk Goldilocks.order (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds sys = true)
    (hT : fixedTraceOk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots) (hwidth : 32 ≤ width)
    {advU : Digest → ℕ →
      QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d k, IsUnitary (advU d k))
    {ψ0 : QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : (Q + Nv + 2 * fixedRootQueries starkModel sys T) ^ 2 ≤ 2 ^ 123)
    (hNv : (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds.shards *
      shardQueriesPinnedSponge sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds 32 ≤ Nv)
    (attempt : Digest →
      PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
        PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := pinnedFixedRootH s₀ sys T
          (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
          (pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H)
          (attempt d a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d)
          (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds (attempt d a) ∧
        statementOk sys (preambleClaims (attempt d a).batch.preamble)
          (attempt d a).batch.preamble.messages = true ∧
        ¬ BatchStatementHoldsBase starkModel sys T
            (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds (attempt d a).batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card
        (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
          PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T
            (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H)
            (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d)
            (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds (attempt d a) ∧
          statementOk sys (preambleClaims (attempt d a).batch.preamble)
            (attempt d a).batch.preamble.messages = true ∧
          ¬ BatchStatementHoldsBase starkModel sys T
              (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds (attempt d a).batch.preamble)
          (runWithOracle H
            (advU (pinnedFixedRootH s₀ sys T
              (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  obtain ⟨hbl, hqn, hqpow, hcpow, hadm, hpinOk, hmainOk⟩ := keyOk_to_innerV6_checked hkey hsys
  exact stdQro61_5_verifyBatchTensorPinned_v6_fixedKeygenBase_uncond_checked s₀ sys T
    (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds hbl hqn hqpow hadm hpinOk hmainOk
    hbal hT hfslots hslots (hcpow.trans hwidth) (by omega) hwidth hAdvU hψ0 hQ hNv attempt

/-- Strict sub-unit (`< 1`) full-cap pre-adversary honest classical keygen corollary for ANY
inner `v6` key passing `Pinned.keyOk` and `balanceKeyOk` binding `BatchStatementHoldsBase`. -/
theorem innerV6_keyOk_fixedKeygenBase_stdQro61_5_sub_one
    (s₀ : Digest) (key : Cryptix.CertiFRI.P3.Wire.Key) (sys : System Goldilocks Digest)
    (T : FixedKeygen.FixedTrace Goldilocks)
    (hkey : Ix.Cert.MultiStark.Pinned.keyOk key = true)
    (hsys : key.toPinnedSystem = some sys)
    (hbal : balanceKeyOk Goldilocks.order (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds sys = true)
    (hT : fixedTraceOk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots) (hwidth : 32 ≤ width)
    {advU : Digest → ℕ →
      QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d k, IsUnitary (advU d k))
    {ψ0 : QState (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : (Q + Nv + 2 * fixedRootQueries starkModel sys T) ^ 2 ≤ 2 ^ 123)
    (hNv : (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds.shards *
      shardQueriesPinnedSponge sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds 32 ≤ Nv)
    (attempt : Digest →
      PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
        PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := pinnedFixedRootH s₀ sys T
          (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
          (pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H)
          (attempt d a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d)
          (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds (attempt d a) ∧
        statementOk sys (preambleClaims (attempt d a).batch.preamble)
          (attempt d a).batch.preamble.messages = true ∧
        ¬ BatchStatementHoldsBase starkModel sys T
            (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds (attempt d a).batch.preamble)] :
    (1 / (Fintype.card
        (PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds →
          PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T
            (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H)
            (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d)
            (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds (attempt d a) ∧
          statementOk sys (preambleClaims (attempt d a).batch.preamble)
            (attempt d a).batch.preamble.messages = true ∧
          ¬ BatchStatementHoldsBase starkModel sys T
              (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds (attempt d a).batch.preamble)
          (runWithOracle H
            (advU (pinnedFixedRootH s₀ sys T
              (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) < 1 :=
  lt_of_le_of_lt
    (innerV6_keyOk_fixedKeygenBase_stdQro61_5 s₀ key sys T hkey hsys hbal hT
      hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt)
    (sub_one_of_61_5_fixed hQ)

/-- **Concrete `ixvm-2p23` (4,096 shards, `BatchLogDegLE 23`) `64.0`-bit pre-adversary honest
classical keygen standard-QRO soundness under `balanceKeyOk` binding `BatchStatementHoldsBase`** (fixed-trace `T` +
integer `IntBalancedBy` + base-field `TuplesBase`, `Q + Nv + 2 * NT ≤ 2^64`). -/
theorem ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedKeygen.FixedTrace Goldilocks)
    (B : BatchBounds)
    (hshape : IxVm2p23_4096ShShape sys B)
    (hbal : balanceKeyOk Goldilocks.order B sys = true)
    (hT : fixedTraceOk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : Digest → ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d k, IsUnitary (advU d k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : Digest →
      PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := pinnedFixedRootH s₀ sys T B.toBounds H
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
          (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
        BatchLogDegLE 23 (attempt d a) ∧
        statementOk sys (preambleClaims (attempt d a).batch.preamble)
          (attempt d a).batch.preamble.messages = true ∧
        ¬ BatchStatementHoldsBase starkModel sys T B (attempt d a).batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          BatchLogDegLE 23 (attempt d a) ∧
          statementOk sys (preambleClaims (attempt d a).batch.preamble)
            (attempt d a).batch.preamble.messages = true ∧
          ¬ BatchStatementHoldsBase starkModel sys T B (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  obtain ⟨hpreH, hk, hC, hZ, hβ, hγ, hpin⟩ := ixVm2p23_4096sh_hypotheses hshape
  exact stdQro64_verifyBatchTensorPinned_v6_fixedKeygenBase_uncond_checked s₀ sys T B
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hshape.hadm hshape.hmainOk
    hbal hT hpreH hk hC hZ hβ hγ hpin hshape.hNp hfslots hslots hcommit hquery hwidth
    hAdvU hψ0 hQ hNv attempt

/-- **Concrete compiled `ixvm-c-2p23` (4,096 shards, `BatchLogDegLE 23`) `64.0`-bit pre-adversary
honest classical keygen standard-QRO soundness under `balanceKeyOk` binding `BatchStatementHoldsBase`** (fixed-trace `T`
+ integer `IntBalancedBy` + base-field `TuplesBase`, `Q + Nv + 2 * NT ≤ 2^64`). -/
theorem ixVmC2p23_4096sh_fixedKeygenBase_stdQro64_uncond
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedKeygen.FixedTrace Goldilocks)
    (B : BatchBounds)
    (hshape : IxVmC2p23_4096ShShape sys B)
    (hbal : balanceKeyOk Goldilocks.order B sys = true)
    (hT : fixedTraceOk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : Digest → ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d k, IsUnitary (advU d k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : Digest →
      PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := pinnedFixedRootH s₀ sys T B.toBounds H
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
          (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
        BatchLogDegLE 23 (attempt d a) ∧
        statementOk sys (preambleClaims (attempt d a).batch.preamble)
          (attempt d a).batch.preamble.messages = true ∧
        ¬ BatchStatementHoldsBase starkModel sys T B (attempt d a).batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          BatchLogDegLE 23 (attempt d a) ∧
          statementOk sys (preambleClaims (attempt d a).batch.preamble)
            (attempt d a).batch.preamble.messages = true ∧
          ¬ BatchStatementHoldsBase starkModel sys T B (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  obtain ⟨hpreH, hk, hC, hZ, hβ, hγ, hpin⟩ := ixVmC2p23_4096sh_hypotheses hshape
  exact stdQro64_verifyBatchTensorPinned_v6_fixedKeygenBase_uncond_checked s₀ sys T B
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hshape.hadm hshape.hmainOk
    hbal hT hpreH hk hC hZ hβ hγ hpin hshape.hNp hfslots hslots hcommit hquery hwidth
    hAdvU hψ0 hQ hNv attempt

/-- **Pre-adversary honest classical keygen concrete-bridge standard-QRO soundness yielding
`BatchStatementHoldsFieldPlainBase`** (fixed-trace agreement `T`, plain row constraints on
base-field tables, AND field-level lookup balance — ZERO `balanceKeyOk` and ZERO `statementOk`,
matching real Aiur/IxVM-C keys whose `CALL`/`ROM` channels have multiple arities and dynamic
function-group tags). -/
theorem stdQro_verifyBatchPinned_fixedKeygenFieldPlainBase_concrete_uncond
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedKeygen.FixedTrace Goldilocks)
    (θ : ℝ) (B : BatchBounds) (multiArity : Bool)
    (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (doomedFam : Digest → List (IMsg Goldilocks GoldilocksExt3 Digest Fp3Model) →
      List (UTensorAns Fp3Model fslots slots width) → Prop)
    (hkeyed : KeyedFamily doomedFam (fixedKeyOf (EF := GoldilocksExt3) sys))
    (V : Digest → Variant Goldilocks GoldilocksExt3 Digest)
    (Pd : (d : Digest) → PinPcsState starkModel (sys.withFixedCommit d) fslots slots width)
    (hPd : ∀ d msgs chals,
      sdoomedPinnedL starkModel (sys.withFixedCommit d) (V d) θ B.toBounds (Pd d) msgs chals →
      sdoomedPinnedL starkModel (sys.withFixedCommit d) (V d) θ B.toBounds
        (pinPcs multiArity starkModel (sys.withFixedCommit d) θ) msgs chals)
    (hDom : ∀ d msgs chals, doomedFam d msgs chals ↔
      sdoomedPinnedL starkModel (sys.withFixedCommit d) (V d) θ B.toBounds (Pd d) msgs chals)
    (P_att : PAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop)
    (hdecV : ∀ d a, BatchCoveredPinned (sys.withFixedCommit d) B.toBounds a → P_att a →
      PreOk (sys.withFixedCommit d) B.toBounds a.batch.preamble →
      (V d).dec0 (batchFirstMessage (sys.withFixedCommit d) a.batch.preamble) =
        some a.batch.preamble)
    (hshardV : ∀ d (γ : GoldilocksExt3) (i : ℕ)
      (proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)),
      i < B.toBounds.shards →
      (V d).shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hplainC : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    {εmax : ℝ} (h0 : 0 ≤ εmax)
    (hstepFam : ∀ d msgs chals, chals.length = msgs.length → doomedFam d msgs chals →
      ∀ m : IMsg Goldilocks GoldilocksExt3 Digest Fp3Model,
        Cryptix.CertiFRI.Oracle.FractionLE (fun u : UTensorAns Fp3Model fslots slots width =>
          ¬ doomedFam d (msgs ++ [m]) (chals ++ [u])) εmax)
    (hT : fixedTraceOk sys T = true)
    {advU : Digest → ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d k, IsUnitary (advU d k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : Digest →
      PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := pinnedFixedRootH s₀ sys T B.toBounds H
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
          (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
        P_att (attempt d a) ∧
        ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B
            (attempt d a).batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          P_att (attempt d a) ∧
          ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B
              (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      32 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  intro NT
  set stepMax := pinnedSpongeMaxSteps B.toBounds 32
  set chunkMax := pinnedSpongeChunkMax sys B.toBounds 3 32
  set rowMax := pinnedSpongeRowMax sys 3 3
  let bridge := concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
    stepMax chunkMax rowMax
  let encQuery := concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
    stepMax chunkMax rowMax
  let rootCompSponge : OracleComp
      (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Digest :=
    merkleRootComp spongeIface (fixedMats starkModel sys T)
  let keygenComp : OracleComp (fun _ : PinnedSpongeQuery sys B.toBounds =>
      PinnedSpongeAns fslots slots width) Digest :=
    bridge.compileComp encQuery rootCompSponge
  have hNT_qb : keygenComp.QueryBound NT :=
    queryBound_compileComp bridge encQuery (queryBound_merkleRootComp spongeIface _)
  have hkg_run : ∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      keygenComp.run H = pinnedFixedRootH s₀ sys T B.toBounds H := fun H => by
    dsimp only [keygenComp, rootCompSponge, pinnedFixedRootH]
    rw [run_compileComp_eq bridge encQuery H, run_merkleRootComp_eq,
      ← root_inputHasher_fixedMatsF s₀ starkModel sys T (pinnedSpongeOracle sys B.toBounds H)]
  let verCompSponge : Digest →
      (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Bool :=
    fun d a =>
      rootCompSponge.bind fun _ =>
        batchComp s₀ starkModel (sys.withFixedCommit d) B.toBounds multiArity (attempt d a)
  let verComp : Digest →
      (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (fun _ : PinnedSpongeQuery sys B.toBounds =>
        PinnedSpongeAns fslots slots width) Bool :=
    fun d a => bridge.compileComp encQuery (verCompSponge d a)
  have hVerQb : ∀ d a, (verComp d a).QueryBound (Nv + NT) := fun d a => by
    have h1 : rootCompSponge.QueryBound NT := queryBound_merkleRootComp spongeIface _
    have h2 : (batchComp (fslots := fslots) (slots := slots) (width := width)
        s₀ starkModel (sys.withFixedCommit d) B.toBounds multiArity (attempt d a)).QueryBound Nv :=
      (queryBound_batchComp s₀ starkModel (sys.withFixedCommit d) B.toBounds multiArity
        (attempt d a)).mono hNv
    exact queryBound_compileComp bridge encQuery ((h1.bind fun _ => h2).mono (by omega))
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  have hNonemptyX : Nonempty (PinnedSpongeQuery sys B.toBounds) := by
    by_contra h
    have hemp : (Finset.univ : Finset (PinnedSpongeQuery sys B.toBounds ×
        (PinnedSpongeAns fslots slots width × W_aux))) = ∅ := by
      ext ⟨x, _⟩; exact False.elim (h ⟨x⟩)
    unfold IsUnitState sqNorm at hψ0
    rw [hemp, Finset.sum_empty] at hψ0
    norm_num at hψ0
  let x0 : PinnedSpongeQuery sys B.toBounds := Classical.arbitrary _
  let BadDB : (PinnedSpongeQuery sys B.toBounds → Option (PinnedSpongeAns fslots slots width)) →
      Prop :=
    DbHasSpongeBad bridge s₀ stepMax (collapseDoomed (doomedAll doomedFam))
  have hrbr : RbrSound stepMax (collapseDoomed (doomedAll doomedFam)) (fun _ => εmax) :=
    rbrSound_collapseDoomed h0 (hstep_doomedAll hkeyed h0 hstepFam) stepMax
  have hcardD : (Fintype.card Digest : ℝ) = (2 : ℝ) ^ 256 := by
    rw [Cryptix.CertiFRI.P3.card_digest]; norm_num
  have hBad : ∀ (W_co : Type) [Fintype W_co]
      (alg : QQueryAlgorithm
        (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_co))
        (PinnedSpongeQuery sys B.toBounds) (PinnedSpongeAns fslots slots width)),
      (∀ k, alg.oracleU k = compressedOracle (permOracleV pinnedOpY)) →
      measProb (fun s => BadDB s.2) (runAlg alg (NT + Q + (Nv + NT))) ≤
        32 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 2 * εmax +
          96 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 := by
    intro W_co _ alg halg
    have hco := compressed_oracle_sponge_bad_bound bridge
      (concreteSpongeBridge_hObs Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
        stepMax chunkMax rowMax)
      (concreteSpongeBridge_hExtract Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
        stepMax chunkMax rowMax)
      (s₀ := s₀) hrbr (fun _ _ => le_rfl) h0 (isUnitary_permOracleV pinnedOpY) alg halg
      (NT + Q + (Nv + NT))
    rw [hcardD] at hco
    have hq_eq : NT + Q + (Nv + NT) = Q + Nv + 2 * NT := by omega
    rw [← hq_eq]
    exact hco
  have hImp : ∀ (d : Digest)
      (a : PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))
      (H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width)
      (D : PinnedSpongeQuery sys B.toBounds → Option (PinnedSpongeAns fslots slots width))
      (trX : Fin (Nv + NT) → Option (PinnedSpongeQuery sys B.toBounds))
      (trY : Fin (Nv + NT) → PinnedSpongeAns fslots slots width),
      d = keygenComp.run H →
      (batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
          (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
        P_att (attempt d a) ∧
        ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B
            (attempt d a).batch.preamble) →
      (∀ k : Fin (Nv + NT), trX k = nextQueryAt (trYFun pinnedY0 trY) k.val (verComp d a)) →
      (∀ (k : Fin (Nv + NT)) (x : PinnedSpongeQuery sys B.toBounds), trX k = some x → H x = trY k) →
      (∀ (k : Fin (Nv + NT)) (x : PinnedSpongeQuery sys B.toBounds), trX k = some x → D x = some (trY k)) →
      BadDB D := by
    intro d a H D trX trY hd_eq ⟨haccH, hcov, hPatt, hnot⟩ hTrNext hTrH hRec
    by_contra hnoBad
    set pa := attempt d a
    set sys' := sys.withFixedCommit d
    have hStep : ∀ k < Nv + NT, ∀ x,
        nextQueryAt (trYFun pinnedY0 trY) k (verComp d a) = some x →
        trYFun pinnedY0 trY k = H x := by
      intro k hk x hq
      simp only [trYFun, hk, ↓reduceDIte]
      exact (hTrH ⟨k, hk⟩ x (by rw [hTrNext ⟨k, hk⟩]; exact hq)).symm
    obtain ⟨lX, houtX, hXH, hXTr⟩ :=
      exists_outcome_of_verTrace (hVerQb d a) H (trYFun pinnedY0 trY) hStep
    have hXD : ∀ x y, lX.dlookup x = some y → D x = some y := by
      intro x y hxy
      obtain ⟨k, hk, hqk, hyk⟩ := hXTr x y hxy
      have htx : trX ⟨k, hk⟩ = some x := by rw [hTrNext ⟨k, hk⟩]; exact hqk
      have hy : trY ⟨k, hk⟩ = y := by simpa [trYFun, hk] using hyk
      rw [← hy]
      exact hRec ⟨k, hk⟩ x htx
    have hdomH : CompInDomain encQuery (verCompSponge d a) (pinnedSpongeOracle sys B.toBounds H) := by
      rw [compInDomain_bind]
      refine ⟨compInDomain_merkleRootComp_fixedMats starkModel sys T 3 (Nat.le_max_left ..) _, ?_⟩
      exact compInDomain_batchComp_of_accepts s₀ starkModel sys' B.toBounds multiArity hcap hfixed
        (pinnedSpongeOracle sys B.toBounds H) pa haccH hcov
    obtain ⟨l_ver, hout_ver, hlH, hlD⟩ :=
      outcome_of_compileComp_recorded bridge encQuery
        (concreteSpongeBridge_hEnc Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
          stepMax chunkMax rowMax)
        (concreteSpongeBridge_hObsSome Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
          stepMax chunkMax rowMax)
        houtX hXH hXD hdomH
    obtain ⟨l', _, hlu, _, hgood⟩ := goodLogSponge_of_not_dbBad bridge (doomedAll doomedFam)
      s₀ stepMax D hnoBad
    let f_D : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q :=
      fun q => ((bridge.dbLog D).dlookup q).getD (pinnedSpongeOracle sys B.toBounds H q)
    have hfD : ∀ q v, l'.dlookup q = some v → f_D q = v := fun q v hqv => by
      simp [f_D, ← hlu q, hqv]
    have hlfD : ∀ q v, l_ver.dlookup q = some v → f_D q = v := fun q v hqv =>
      hfD q v (by rw [hlu q]; exact hlD q v hqv)
    obtain ⟨r_out, l₁, hroot_ver, hbatch_ver⟩ := outcome_bind.mp hout_ver
    have hl₁_H : ∀ q v, l₁.dlookup q = some v → pinnedSpongeOracle sys B.toBounds H q = v :=
      fun q v hqv => hlH q v (dlookup_of_prefix hqv hbatch_ver.prefix)
    have hr_eq_d : r_out = d := by
      have hr1 := outcome_merkleRootComp_fun hroot_ver hl₁_H
      rw [hd_eq, hkg_run H, pinnedFixedRootH, root_inputHasher_fixedMatsF]
      exact hr1.symm
    have haccD : batchPinnedPrunedSpongeAccepts s₀ starkModel sys' multiArity f_D pa = true :=
      batchPinnedPrunedSpongeAccepts_congr_of_outcome s₀ starkModel sys' B.toBounds multiArity
        hcap hfixed hmainW hbatch_ver hlH hlfD hcov haccH
    have hrootD : Outcome rootCompSponge l' r_out l' :=
      outcome_of_dlookup_subset hroot_ver (fun q v hqv => by
        rw [hlu q]; exact hlD q v (dlookup_of_prefix hqv hbatch_ver.prefix))
    have hbatchD : Outcome (batchComp s₀ starkModel sys' B.toBounds multiArity pa)
        l' ((verComp d a).run H) l' :=
      outcome_of_dlookup_subset hbatch_ver (fun q v hqv => by rw [hlu q]; exact hlD q v hqv)
    have hknown : TreeKnown l' d (fixedMats starkModel sys' T) :=
      hr_eq_d ▸ outcome_spongeMerkleRoot hrootD
    have hgood_d : GoodLogSponge (doomedFam d) s₀ stepMax l' :=
      goodLogSponge_of_doomedAll hkeyed hgood d
    have hgood_pin : GoodLogSponge
        (sdoomedPinnedL starkModel sys' (V d) θ B.toBounds (Pd d)) s₀ stepMax l' := by
      have heqFam : doomedFam d =
          sdoomedPinnedL starkModel sys' (V d) θ B.toBounds (Pd d) :=
        funext fun msgs => funext fun chals => propext (hDom d msgs chals)
      exact heqFam ▸ hgood_d
    have hl_nocol : ¬ LogCollision spongeHashObs l' :=
      not_logCollision_sponge_of_not_jointHit hgood.2
    have hpre' : PreOk sys' B.toBounds pa.batch.preamble := preOk_of_accepts haccD hcov
    have hpre : PreOk sys B.toBounds pa.batch.preamble :=
      ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
        (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
        (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
    have hviol := verifyBatchPinnedPrunedSpongeJ_good_of_variant s₀ starkModel sys' θ B.toBounds
      multiArity hcap (V d) (Pd d) (hPd d) hplain Fp3Model.two_ne_zero
      hfixed hheightOk hmainW hθρ hθ1 hgood_pin hfD pa hbatchD haccD hcov
      (fun hpr => hdecV d pa hcov hPatt hpr) (hshardV d)
    refine hviol fun ⟨w, hpairs, _, hbal⟩ => hnot ?_
    have htwo := twoAdic_of_verifyBatchPinned (sys := sys') hfixed
      (by rw [batchPinnedPrunedSpongeAccepts] at haccD; exact haccD)
    have hFB : BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble :=
      ⟨w,
       ⟨fun q hq i => Polynomial.natDegree_le_iff_degree_le.mpr
          (Order.le_of_lt_succ (by exact_mod_cast (hpairs q hq).1.1 i)),
        fun q hq hfix i hi => by
          obtain ⟨hhdr, hp⟩ := header_mem_of_mem_shardPairs hq
          exact inBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl_nocol
            (heights_of_accepts haccD hhdr) hθ hp hfix (hpairs q hq).1 i hi,
        ⟨_, _, _, _, fun q hq => (hpairs q hq).2⟩,
        senderBound_of_not_circCFail hpre ⟨hcov.rows.rows, hcov.rows.lookupRows⟩
          (fun q hq => (hpairs q hq).2),
        hbal⟩,
       fun q hq i n => inBall_coeff_mem_base (hpairs q hq).1 hθ (htwo q hq) i n⟩
    have hheights : ∀ q ∈ shardPairs pa.batch.preamble,
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
          2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
            (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
      intro q hq
      obtain ⟨hhdr, hp⟩ := header_mem_of_mem_shardPairs hq
      exact heights_of_accepts haccD hhdr q.2.2 hp
    exact hFB.plainBase (φ := Fp3Model.embedHom) Fp3Model.embedHom_injective (fun _ => rfl)
      hplainC hT hheights (fun q hq => Nat.le_trans (Nat.le_add_right _ _) (htwo q hq))
  have hmain := stdQro_preKeygen_compressedOracle_bound keygenComp default NT hNT_qb verComp
    pinnedOpY x0 pinnedY0 concreteOpY_y0 hAdvU hψ0 Q (Nv + NT)
    (fun d a H =>
      batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
        (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
      BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
      P_att (attempt d a) ∧
      ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B
          (attempt d a).batch.preamble)
    BadDB hImp hBad
  have hEqSum :
      (∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) multiArity
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          P_att (attempt d a) ∧
          ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B
              (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q)) =
      (∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit (keygenComp.run H))
            multiArity (pinnedSpongeOracle sys B.toBounds H) (attempt (keygenComp.run H) a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit (keygenComp.run H)) B.toBounds
            (attempt (keygenComp.run H) a) ∧
          P_att (attempt (keygenComp.run H) a) ∧
          ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B
              (attempt (keygenComp.run H) a).batch.preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q)) := by
    refine Finset.sum_congr rfl fun H _ => ?_
    simp only [hkg_run H]
  rw [hEqSum]
  exact hmain

/-- **Tightened `64.0`-bit unconditional pre-adversary honest classical keygen standard-QRO
soundness for inner `v6` binary-arity yielding `BatchStatementHoldsFieldPlainBase`**
(`BatchLogDegLE 23`, `θ = 553/1024`, `L = 7`, `Q + Nv + 2 * NT ≤ 2^64`, ZERO `balanceKeyOk`,
ZERO `statementOk`). -/
theorem stdQro64_verifyBatchTensorPinned_v6_fixedKeygenFieldPlainBase_uncond_checked
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedKeygen.FixedTrace Goldilocks)
    (B : BatchBounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20)
    (hadm : sys.admissible = true) (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true)
    (hT : fixedTraceOk sys T = true)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ 26)
    (hC : 4 * 2 ^ 133 * (7 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (7 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (21 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hNp : Admissible.boundsMax sys B < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {advU : Digest → ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d k, IsUnitary (advU d k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : Digest →
      PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := pinnedFixedRootH s₀ sys T B.toBounds H
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
          (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
        BatchLogDegLE 23 (attempt d a) ∧
        ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B
            (attempt d a).batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          BatchLogDegLE 23 (attempt d a) ∧
          ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B
              (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  obtain ⟨hfixed, hheightOk, hplain⟩ := System.admissible_sound hadm
  have hmainW := Admissible.mainWidthOk_sound hmainOk
  have hN : BoundsLE sys B.toBounds (Admissible.boundsMax sys B) :=
    ⟨by dsimp [Admissible.boundsMax]; omega,
     by dsimp [Admissible.boundsMax]; omega,
     by dsimp [Admissible.boundsMax, BatchBounds.toBounds]; omega,
     by dsimp [Admissible.boundsMax, BatchBounds.toBounds]; omega,
     by dsimp [Admissible.boundsMax, BatchBounds.toBounds]; omega,
     by dsimp [Admissible.boundsMax, BatchBounds.toBounds]; omega⟩
  have hL7 : ((553 / 1024 : ℝ) - (1 / 2 : ℝ) ^ sys.fri.logBlowup) /
      ((553 / 1024 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < (7 : ℕ) + 1 := by
    rw [hbl]; norm_num
  have hmain := stdQro_verifyBatchPinned_fixedKeygenFieldPlainBase_concrete_uncond
    s₀ sys T (553 / 1024) B false (fun h => absurd h Bool.false_ne_true)
    (sdoomedPinnedFamH sys (553 / 1024) B.toBounds (Admissible.boundsMax sys B))
    (keyedFamily_sdoomedPinnedFamH sys (553 / 1024) B.toBounds (Admissible.boundsMax sys B))
    (fun d => maxLogDegVariant (sys.withFixedCommit d) B.toBounds (Admissible.boundsMax sys B) 23)
    (fun d => pinPcsBinH (sys.withFixedCommit d) 25 26 (553 / 1024))
    (fun d msgs chals h => sdoomedPinnedL_pinPcsBin_of_pinPcsBinH (sys.withFixedCommit d)
      B.toBounds (Admissible.boundsMax sys B) (553 / 1024) hbl hpreH hk msgs chals h)
    (fun _ _ _ => Iff.rfl)
    (BatchLogDegLE 23)
    (fun d a _ hdeg hpre => by
      have hbv := batchVariant_dec0 (EF := GoldilocksExt3) starkModel.base
        (sys := sys.withFixedCommit d)
        ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
        (Fp3Model.natCast_inj_le hNp) hpre
      unfold maxLogDegVariant
      simp only [hbv]
      exact ite_eq_left_iff.mpr (fun h => absurd hdeg h))
    (fun d γ i proof hi => by
      dsimp only [maxLogDegVariant]
      exact batchVariant_shard starkModel.base (sys.withFixedCommit d) B.toBounds
        (Fp3Model.natCast_inj_le hNp) γ (hi.le.trans hN.shards) (secondMessage proof))
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) hplainC hmainW hfixed hheightOk
    (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (by positivity)
    (fun d msgs chals hlen hd m =>
      (fractionLE_sdoomedPinnedL
        (Pd := pinPcsBinH (sys.withFixedCommit d) 25 26 (553 / 1024))
        (L := 7) (εpcs := (3 / 4 : ℝ) / 2 ^ 133)
        (by positivity) (by norm_num) (by norm_num)
        (show (1 / 2 : ℝ) ^ (sys.withFixedCommit d).fri.logBlowup < (553 / 1024) ^ 2 by
          change (1 / 2 : ℝ) ^ sys.fri.logBlowup < _; rw [hbl]; norm_num) hL7 hfslots
        (pinPcsStep_binH_v6_553_133 (sys.withFixedCommit d) hbl hqn hqpow hfslots hslots hwidth
          hcommit hquery) hlen m hd).mono_right
        (roundErrP_le_133 (sys.withFixedCommit d) B.toBounds 7 hC hZ hβ hγ
          (by rw [show Nat.choose 7 2 = 21 by decide]; exact hpin) msgs.length))
    hT hAdvU hψ0 Q Nv hNv attempt
  exact hmain.trans (qrom64_bound_7_8_fixed le_rfl hQ (card_pinnedSpongeAns_ge fslots slots width))

/-- **Concrete compiled `IxVM-C` (`IxVmC2p23_4096ShShape`, 4,096 shards, `BatchLogDegLE 23`,
`Pinned.keyOk key = true`) keyed field-plain-base `64.0`-bit QROM soundness (`IX-21`)**:
discharges `constraintsPlainOk`, `commitPowBits ≤ 32`, `queryPowBits = 20`, and all five `2^133`
shape inequalities directly from `Pinned.keyOk key = true` and `IxVmC2p23_4096ShShape sys B`,
binding `BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B` under
pre-adversary honest classical keygen with **ZERO `balanceKeyOk`** and **ZERO `statementOk`**
(matching real compiled `IxVM-C` keys). -/
theorem ixVmC2p23_4096sh_keyedFieldPlainBase_stdQro64_uncond
    (s₀ : Digest) (key : Cryptix.CertiFRI.P3.Wire.Key) (sys : System Goldilocks Digest)
    (T : FixedKeygen.FixedTrace Goldilocks) (B : BatchBounds)
    (hkey : Ix.Cert.MultiStark.Pinned.keyOk key = true)
    (hsys : key.toPinnedSystem = some sys)
    (hshape : IxVmC2p23_4096ShShape sys B)
    (hT : fixedTraceOk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
    {advU : Digest → ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d k, IsUnitary (advU d k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : Digest →
      PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := pinnedFixedRootH s₀ sys T B.toBounds H
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
          (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
        BatchLogDegLE 23 (attempt d a) ∧
        ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B
            (attempt d a).batch.preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          BatchLogDegLE 23 (attempt d a) ∧
          ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B
              (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) / 2 ^ 64) ^ 2) := by
  obtain ⟨_, _, hqpow, hcpow, _, _, _⟩ := keyOk_to_innerV6_checked hkey hsys
  obtain ⟨_, _, sys', hsys', hbuild', _, _, _, _⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  rw [hsys] at hsys'; cases hsys'
  have hplainC := Ix.Cert.MultiStark.Pinned.keyOk_constraintsPlainOk hbuild' hkey
  obtain ⟨hpreH, hk, hC, hZ, hβ, hγ, hpin⟩ := ixVmC2p23_4096sh_hypotheses hshape
  exact stdQro64_verifyBatchTensorPinned_v6_fixedKeygenFieldPlainBase_uncond_checked s₀ sys T B
    hshape.hlogBlowup hshape.hnumQueries hshape.hqueryPow hshape.hadm hshape.hmainOk
    hplainC hT hpreH hk hC hZ hβ hγ hpin hshape.hNp hfslots hslots
    (hcpow.trans hwidth) (by omega) hwidth hAdvU hψ0 hQ hNv attempt

/-- Strict sub-unit (`< 1`) keyed field-plain-base `64.0`-bit QROM corollary for compiled
`IxVM-C` (`IxVmC2p23_4096ShShape`, `Pinned.keyOk key = true`, `Q + Nv + 2 * NT ≤ 2^64`). -/
theorem ixVmC2p23_4096sh_keyedFieldPlainBase_stdQro64_uncond_sub_one
    (s₀ : Digest) (key : Cryptix.CertiFRI.P3.Wire.Key) (sys : System Goldilocks Digest)
    (T : FixedKeygen.FixedTrace Goldilocks) (B : BatchBounds)
    (hkey : Ix.Cert.MultiStark.Pinned.keyOk key = true)
    (hsys : key.toPinnedSystem = some sys)
    (hshape : IxVmC2p23_4096ShShape sys B)
    (hT : fixedTraceOk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
    {advU : Digest → ℕ →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ d k, IsUnitary (advU d k))
    {ψ0 : QState (PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T ≤ 2 ^ 64)
    (hNv : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : Digest →
      PinnedSpongeQuery sys B.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let d := pinnedFixedRootH s₀ sys T B.toBounds H
        batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
          (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
        BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
        BatchLogDegLE 23 (attempt d a) ∧
        ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B
            (attempt d a).batch.preamble)] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B.toBounds →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B.toBounds → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let d := pinnedFixedRootH s₀ sys T B.toBounds H
          batchPinnedPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) false
            (pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧
          BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧
          BatchLogDegLE 23 (attempt d a) ∧
          ¬ BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B
              (attempt d a).batch.preamble)
          (runWithOracle H (advU (pinnedFixedRootH s₀ sys T B.toBounds H))
            (permOracleV pinnedOpY) ψ0 Q) < 1 :=
  lt_of_le_of_lt
    (ixVmC2p23_4096sh_keyedFieldPlainBase_stdQro64_uncond s₀ key sys T B hkey hsys hshape hT
      hfslots hslots hwidth hAdvU hψ0 hQ hNv attempt)
    (sub_one_of_64_fixed hQ)

/-- **Transparent 1-shard outer compact full-cap (`~61.7`-bit) pre-adversary honest classical
keygen standard-QRO soundness** for ANY profile `P` (covering arbitrary claim bounds, including
`claims = 4` in both `OuterCompact.outerProfile` and the compiled outer verifier `OuterCompiled`)
across all three outer presets (`balanced`, `fast`, `ultraZk`). -/
theorem outerCompact_imported_stdQroFull
    {P : Profile} (pre : Preset)
    (hpre : pre = .balanced ∨ pre = .fast ∨ pre = .ultraZk)
    {vkBytes : ByteArray} {T : FixedKeygen.FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported pre vkBytes T false true = true) :
    ∃ k sys, Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
      Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
      ∀ (s₀ : Digest) (fslots slots width : ℕ)
        (_hfslots : fslotsBound sys 3 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots)
        (_hwidth : 32 ≤ width)
        {W_aux : Type} [Fintype W_aux]
        {advU : Digest → ℕ →
          QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
          QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
        (_hAdvU : ∀ d j, IsUnitary (advU d j))
        {ψ0 : QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
        (_hψ0 : IsUnitState ψ0)
        (Q Nv : ℕ)
        (_hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
        (output : Digest →
          SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
          ByteArray × ByteArray)
        [∀ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
          DecidablePred (fun a =>
            let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
            verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
              (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
              (output d a).1 (output d a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (Cryptix.CertiFRI.P3.Wire.compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                  (output d a).1 (output d a).2).preamble)],
        let NT := fixedRootQueries starkModel sys T
        (1 / (Fintype.card (SingleSpongeQuery sys P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
              verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
                (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
                (output d a).1 (output d a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                  (Cryptix.CertiFRI.P3.Wire.compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                    (output d a).1 (output d a).2).preamble)
              (runWithOracle H (advU (singleFixedRootH s₀ sys T P.bounds.toBounds H))
                (permOracleV pinnedOpY) ψ0 Q) ≤
          24 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
            96 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
            2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) :=
  stdQroFull_verifyCompactSingle_imported_checked pre hpre hchk

/-- **Transparent 1-shard outer compact full-cap (`~61.7`-bit) no-fixed standard-QRO soundness**
for ANY profile `P` (covering `claims = 1` and `claims = 4`). -/
theorem outerCompact_noFixed_stdQroFull
    {P : Profile} (pre : Preset)
    (hpre : pre = .balanced ∨ pre = .fast ∨ pre = .ultraZk)
    {vkBytes : ByteArray} {k : Cryptix.CertiFRI.P3.Wire.Key}
    (hdec : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some k)
    (hchk : P.keyChecksOneShardNoFixed pre k true = true) :
    ∃ sys, k.toSystem = some sys ∧
      ∀ (s₀ : Digest) (fslots slots width : ℕ)
        (_hfslots : fslotsBound sys 3 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots)
        (_hwidth : 32 ≤ width)
        {W_aux : Type} [Fintype W_aux]
        {advU : ℕ →
          QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
          QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
        (_hAdvU : ∀ j, IsUnitary (advU j))
        {ψ0 : QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
        (_hψ0 : IsUnitState ψ0)
        (Q Nv : ℕ)
        (_hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
        (output : SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
          ByteArray × ByteArray)
        [∀ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
          DecidablePred (fun a =>
            verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
              vkBytes (output a).1 (output a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlain starkModel sys
                (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                (Cryptix.CertiFRI.P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2).preamble)],
        (1 / (Fintype.card (SingleSpongeQuery sys P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
                vkBytes (output a).1 (output a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys
                  (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                  (Cryptix.CertiFRI.P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2).preamble)
              (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
          24 * ((Q + Nv : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
            96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
            2 * (Nv : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) :=
  stdQroFull_verifyCompactSingle_noFixed_checked pre hpre hdec hchk

/-- **Shipped `OuterCompact.outerKeyCheck` dispatch (`61.5`-bit full-cap standard-QRO)**:
directly from `Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile key fixed = true`
(the exact transparent outer key check executed by `ix verify`), discharges BOTH branches
(no-fixed and imported pre-adversary honest classical keygen) into `stdQro61_5_verifyCompactSingle_*`. -/
theorem outerCompact_outerKeyCheck_stdQro61_5
    {profile : String} {key fixed : ByteArray}
    (hk : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile key fixed = true) :
    ∃ P pre k,
      Ix.Cert.MultiStark.OuterCompact.outerProfile false profile = some P ∧
      Ix.Cert.MultiStark.OuterCompact.outerPreset profile = some pre ∧
      ((pre = .balanced ∨ pre = .fast ∨ pre = .ultraZk) ∨
        (pre = .balancedLb5 ∨ pre = .fastLb5 ∨ pre = .ultraZkLb5)) ∧
      Cryptix.CertiFRI.P3.Wire.decodeKey key = some k ∧
      (P.keyChecksOneShardNoFixed pre k true = true ∨
        ∃ T, Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some T ∧
          P.keyChecksOneShardImported pre key T false true = true) := by
  unfold Ix.Cert.MultiStark.OuterCompact.outerKeyCheck at hk
  simp only [Bool.not_false, Bool.true_and] at hk
  cases hP : Ix.Cert.MultiStark.OuterCompact.outerProfile false profile with
  | none => simp [hP] at hk
  | some P =>
    cases hpre : Ix.Cert.MultiStark.OuterCompact.outerPreset profile with
    | none => simp [hP, hpre] at hk
    | some pre =>
      have hpre_mem :
          (pre = .balanced ∨ pre = .fast ∨ pre = .ultraZk) ∨
            (pre = .balancedLb5 ∨ pre = .fastLb5 ∨ pre = .ultraZkLb5) := by
        unfold Ix.Cert.MultiStark.OuterCompact.outerPreset at hpre
        split at hpre <;> cases hpre <;> simp
      cases hd : Cryptix.CertiFRI.P3.Wire.decodeKey key with
      | none => simp [hP, hpre, hd] at hk
      | some k =>
        simp only [hP, hpre, hd] at hk
        refine ⟨P, pre, k, rfl, rfl, hpre_mem, rfl, ?_⟩
        split at hk
        · exact Or.inl hk
        · cases hT : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed with
          | none => simp [hT] at hk
          | some T =>
            simp only [hT] at hk
            exact Or.inr ⟨T, rfl, hk⟩

/-- **Hiding 1-shard outer compact full-cap (`~61.7`-bit) pre-adversary honest classical hiding
keygen standard-QRO soundness** for ANY profile `P` (covering arbitrary claim bounds, including
`claims = 4` in `OuterCompact.outerProfile`) and ANY `pre : HidingPreset` (`balanced`, `fast`,
`ultra`). -/
theorem outerCompactZk_imported_stdQroFull
    {P : Profile} (pre : HidingPreset)
    {vkBytes : ByteArray} {T : FixedKeygen.FixedTrace Goldilocks}
    (hchk : P.zkKeyChecksSingleImported pre vkBytes T false true = true) :
    ∃ k sys, Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytes = some k ∧ k.toSystem = some sys ∧
      Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k (Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sys T) = k ∧
      ∀ (s₀ : Digest) (fslots slots width : ℕ)
        (_hfslots : defaultTensorChallengeCap ≤ fslots)
        (_hslots : sys.fri.numQueries + 1 ≤ slots)
        (_hwidth : 32 ≤ width)
        {W_aux : Type} [Fintype W_aux]
        {advU : Digest → ℕ →
          QState (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux)) →
          QState (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux))}
        (_hAdvU : ∀ d j, IsUnitary (advU d j))
        {ψ0 : QState (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
        (_hψ0 : IsUnitState ψ0)
        (Q Nv : ℕ)
        (_hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
        (output : Digest →
          SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux) →
          ByteArray × ByteArray)
        [∀ H : SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds →
            PinnedSpongeAns fslots slots width,
          DecidablePred (fun a =>
            let d := singleFixedRootZkH sys T k.hidingParams
              Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H
            verifyCompactZkSpongeAccepts P s₀
              (singleZkSpongeOracle sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds H)
              (Cryptix.CertiFRI.P3.Wire.encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
              (output d a).1 (output d a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                  (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
                  (output d a).1 (output d a).2).preamble)],
        let NT := fixedRootQueriesZk starkModel sys T
        (1 / (Fintype.card (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let d := singleFixedRootZkH sys T k.hidingParams
                Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H
              verifyCompactZkSpongeAccepts P s₀
                (singleZkSpongeOracle sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds H)
                (Cryptix.CertiFRI.P3.Wire.encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
                (output d a).1 (output d a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                  (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                    (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
                    (output d a).1 (output d a).2).preamble)
              (runWithOracle H (advU (singleFixedRootZkH sys T k.hidingParams
                  Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H))
                (permOracleV pinnedOpY) ψ0 Q) ≤
          24 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
            96 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
            2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) :=
  stdQroFull_verifyCompactZk_imported_checked pre hchk

/-- **Shipped `OuterCompact.outerZkKeyCheck` end-to-end `61.5`-bit full-cap standard-QRO theorem**:
directly from `Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheck profile key fixed = true`
(the exact hiding outer key check executed by `ix verify`), discharges the hiding outer compact
pre-adversary honest classical keygen standard-QRO theorem (`≤ (7 / 8) * ((Q + Nv + 2 * NT)^2 / 2^123)`)
binding `OneShardStatementHoldsFieldPlainFixedZk starkModel sys T`. -/
theorem outerCompactZk_outerZkKeyCheck_stdQro61_5
    {profile : String} {key fixed : ByteArray}
    (hk : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheck profile key fixed = true) :
    ∃ P pre T k sys,
      Ix.Cert.MultiStark.OuterCompact.outerProfile true profile = some P ∧
      Ix.Cert.MultiStark.OuterCompact.outerHidingPreset profile = some pre ∧
      Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some T ∧
      Cryptix.CertiFRI.P3.Wire.decodeZkKey key = some k ∧
      k.toSystem = some sys ∧
      Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k (Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sys T) = k ∧
      ∀ (s₀ : Digest) (fslots slots width : ℕ)
        (_hfslots : defaultTensorChallengeCap ≤ fslots)
        (_hslots : sys.fri.numQueries + 1 ≤ slots)
        (_hwidth : 32 ≤ width)
        {W_aux : Type} [Fintype W_aux]
        {advU : Digest → ℕ →
          QState (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux)) →
          QState (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux))}
        (_hAdvU : ∀ d j, IsUnitary (advU d j))
        {ψ0 : QState (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
        (_hψ0 : IsUnitState ψ0)
        {Q Nv : ℕ}
        (_hQ : (Q + Nv + 2 * fixedRootQueriesZk starkModel sys T) ^ 2 ≤ 2 ^ 123)
        (_hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
        (output : Digest →
          SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux) →
          ByteArray × ByteArray)
        [∀ H : SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds →
            PinnedSpongeAns fslots slots width,
          DecidablePred (fun a =>
            let d := singleFixedRootZkH sys T k.hidingParams
              Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H
            verifyCompactZkSpongeAccepts P s₀
              (singleZkSpongeOracle sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds H)
              (Cryptix.CertiFRI.P3.Wire.encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
              (output d a).1 (output d a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                  (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
                  (output d a).1 (output d a).2).preamble)],
        let NT := fixedRootQueriesZk starkModel sys T
        (1 / (Fintype.card (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let d := singleFixedRootZkH sys T k.hidingParams
                Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H
              verifyCompactZkSpongeAccepts P s₀
                (singleZkSpongeOracle sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds H)
                (Cryptix.CertiFRI.P3.Wire.encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
                (output d a).1 (output d a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                  (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                    (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
                    (output d a).1 (output d a).2).preamble)
              (runWithOracle H (advU (singleFixedRootZkH sys T k.hidingParams
                  Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H))
                (permOracleV pinnedOpY) ψ0 Q) ≤
          (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  unfold Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheck at hk
  cases hP : Ix.Cert.MultiStark.OuterCompact.outerProfile true profile with
  | none => simp [hP] at hk
  | some P =>
    cases hpre : Ix.Cert.MultiStark.OuterCompact.outerHidingPreset profile with
    | none => simp [hP, hpre] at hk
    | some pre =>
      cases hT : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed with
      | none => simp [hP, hpre, hT] at hk
      | some T =>
        simp only [hP, hpre, hT] at hk
        obtain ⟨k, sys, hdec, hks, hkw, hbound⟩ :=
          stdQro61_5_verifyCompactZk_imported_checked pre hk
        exact ⟨P, pre, T, k, sys, rfl, rfl, rfl, hdec, hks, hkw, hbound⟩

/-! ### Decision #7 Pinned-VK Standard-QRO Theorems (Transparent & Hiding)

For large (`~2^23`-row) `LeanTiling2V1` outer systems where live pure-Lean `FixedKeygen.fixedRoot` /
`KeygenZk.fixedRootZk` recomputation is infeasible at verify time, the runtime verifier runs the
fast structural pinned-VK checks `OuterCompact.outerKeyCheckPinnedVk` (transparent) and
`OuterCompact.outerZkKeyCheckPinnedVk` (hiding). Paired with the offline-certified fixed-trace
shape (`hT`) and root equality (`hRoot`), these discharge CertiFRI's bundled imported key checkers
directly into the full-cap (`~61.7`-bit) and `61.5`-bit standard-QRO soundness theorems. -/

private theorem keyChecksOneShardImported_of_outerKeyCheckPinnedVk_local
    {profile : String} {key : ByteArray}
    {k : Cryptix.CertiFRI.P3.Wire.Key} {sys : System Goldilocks Digest}
    {T : FixedKeygen.FixedTrace Goldilocks}
    (hk : Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk profile key = true)
    (hdec : Cryptix.CertiFRI.P3.Wire.decodeKey key = some k)
    (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    ∃ P pre,
      Ix.Cert.MultiStark.OuterCompact.outerProfile false profile = some P ∧
      Ix.Cert.MultiStark.OuterCompact.outerPreset profile = some pre ∧
      ((pre = .balanced ∨ pre = .fast ∨ pre = .ultraZk) ∨
        (pre = .balancedLb5 ∨ pre = .fastLb5 ∨ pre = .ultraZkLb5)) ∧
      P.keyChecksOneShardImported pre key T false true = true := by
  obtain ⟨P, pre, k', sys', hP, hpre, hdec', hsys', hw, hck, -, hsysOk, hgate⟩ :=
    Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk_spec hk
  rw [hdec] at hdec'; cases hdec'
  rw [hsys] at hsys'; cases hsys'
  have hpre_mem :
      (pre = .balanced ∨ pre = .fast ∨ pre = .ultraZk) ∨
        (pre = .balancedLb5 ∨ pre = .fastLb5 ∨ pre = .ultraZkLb5) := by
    unfold Ix.Cert.MultiStark.OuterCompact.outerPreset at hpre
    split at hpre <;> cases hpre <;> simp
  refine ⟨P, pre, hP, hpre, hpre_mem, ?_⟩
  unfold Profile.keyChecksOneShardImported
  simp only [hdec, hsys, hw, hck, hT, hRoot, decide_true, hsysOk, hgate, Bool.and_true]

private theorem zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk_local
    {profile : String} {key : ByteArray}
    {k : Cryptix.CertiFRI.P3.Wire.ZkKey} {sys : System Goldilocks Digest}
    {T : FixedKeygen.FixedTrace Goldilocks}
    (hk : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile key = true)
    (hdec : Cryptix.CertiFRI.P3.Wire.decodeZkKey key = some k)
    (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk (ZkKeyChecks.zkFixedView sys) T = true)
    (hRoot : k.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sys T]) :
    ∃ P pre,
      Ix.Cert.MultiStark.OuterCompact.outerProfile true profile = some P ∧
      Ix.Cert.MultiStark.OuterCompact.outerHidingPreset profile = some pre ∧
      P.zkKeyChecksSingleImported pre key T false true = true := by
  obtain ⟨P, pre, k', sys', hP, hdec', hsys', hw, hrw, hmld, hck, hfix, -, hsysOk, hgate⟩ :=
    Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk_spec hk
  rw [hdec] at hdec'; cases hdec'
  rw [hsys] at hsys'; cases hsys'
  have hpre : Ix.Cert.MultiStark.OuterCompact.outerHidingPreset profile = some pre := by
    have hfri : P.fri = pre.fri := by
      unfold ZkKeyChecks.sysOk at hsysOk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsysOk
      exact hsysOk.1.1.1.1.1.1.1.1
    unfold Ix.Cert.MultiStark.OuterCompact.outerProfile at hP
    split at hP <;> cases hP <;> cases pre <;>
      first | rfl | (exfalso; revert hfri; decide)
  refine ⟨P, pre, hP, hpre, ?_⟩
  unfold Profile.zkKeyChecksSingleImported ZkKeyChecks.keyOk
  simp only [hdec, hsys, hw, hrw, hmld, hck, hT, hfix, hRoot, hsysOk, hgate,
    decide_true, beq_self_eq_true, Bool.and_true]

/-- **Decision #7 Pinned-VK transparent outer compact full-cap (`~61.7`-bit) standard-QRO theorem**:
discharged directly from `OuterCompact.outerKeyCheckPinnedVk` + offline-certified fixed traces
`(hT, hRoot)`, binding `OneShardStatementHoldsFieldPlain starkModel sys T P.bounds` under
pre-adversary honest classical keygen. -/
theorem outerCompact_outerKeyCheckPinnedVk_stdQroFull
    {profile : String} {key : ByteArray}
    {k : Cryptix.CertiFRI.P3.Wire.Key} {sys : System Goldilocks Digest}
    {T : FixedKeygen.FixedTrace Goldilocks}
    (hk : Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk profile key = true)
    (hdec : Cryptix.CertiFRI.P3.Wire.decodeKey key = some k)
    (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    ∃ P pre,
      Ix.Cert.MultiStark.OuterCompact.outerProfile false profile = some P ∧
      Ix.Cert.MultiStark.OuterCompact.outerPreset profile = some pre ∧
      Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
      ∀ (s₀ : Digest) (fslots slots width : ℕ)
        (_hfslots : fslotsBound sys 3 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots)
        (_hwidth : 32 ≤ width)
        {W_aux : Type} [Fintype W_aux]
        {advU : Digest → ℕ →
          QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
          QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
        (_hAdvU : ∀ d j, IsUnitary (advU d j))
        {ψ0 : QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
        (_hψ0 : IsUnitState ψ0)
        (Q Nv : ℕ)
        (_hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
        (output : Digest →
          SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
          ByteArray × ByteArray)
        [∀ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
          DecidablePred (fun a =>
            let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
            verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
              (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
              (output d a).1 (output d a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (Cryptix.CertiFRI.P3.Wire.compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                  (output d a).1 (output d a).2).preamble)],
        let NT := fixedRootQueries starkModel sys T
        (1 / (Fintype.card (SingleSpongeQuery sys P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
              verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
                (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
                (output d a).1 (output d a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                  (Cryptix.CertiFRI.P3.Wire.compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                    (output d a).1 (output d a).2).preamble)
              (runWithOracle H (advU (singleFixedRootH s₀ sys T P.bounds.toBounds H))
                (permOracleV pinnedOpY) ψ0 Q) ≤
          24 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
            96 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
            2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  obtain ⟨P, pre, hP, hpre, hpre_mem, hchk⟩ :=
    keyChecksOneShardImported_of_outerKeyCheckPinnedVk_local hk hdec hsys hT hRoot
  rcases hpre_mem with hlb4 | hlb5
  · obtain ⟨k', sys', hdec', hsys', hkw, hbound⟩ :=
      stdQroFull_verifyCompactSingle_imported_checked pre hlb4 hchk
    rw [hdec] at hdec'; cases hdec'
    rw [hsys] at hsys'; cases hsys'
    exact ⟨P, pre, hP, hpre, hkw, hbound⟩
  · obtain ⟨k', sys', hdec', hsys', hkw, hbound⟩ :=
      stdQroFull_verifyCompactSingle_lb5_imported_checked pre hlb5 hchk
    rw [hdec] at hdec'; cases hdec'
    rw [hsys] at hsys'; cases hsys'
    exact ⟨P, pre, hP, hpre, hkw, hbound⟩

/-- **Decision #7 Pinned-VK transparent outer compact `61.5`-bit standard-QRO theorem**:
discharged directly from `OuterCompact.outerKeyCheckPinnedVk` + offline-certified fixed traces
`(hT, hRoot)`, yielding `≤ (7 / 8) * ((Q + Nv + 2 * NT)^2 / 2^123)` whenever
`(Q + Nv + 2 * NT)^2 ≤ 2^123`. -/
theorem outerCompact_outerKeyCheckPinnedVk_stdQro61_5
    {profile : String} {key : ByteArray}
    {k : Cryptix.CertiFRI.P3.Wire.Key} {sys : System Goldilocks Digest}
    {T : FixedKeygen.FixedTrace Goldilocks}
    (hk : Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk profile key = true)
    (hdec : Cryptix.CertiFRI.P3.Wire.decodeKey key = some k)
    (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    ∃ P pre,
      Ix.Cert.MultiStark.OuterCompact.outerProfile false profile = some P ∧
      Ix.Cert.MultiStark.OuterCompact.outerPreset profile = some pre ∧
      Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
      ∀ (s₀ : Digest) (fslots slots width : ℕ)
        (_hfslots : fslotsBound sys 3 ≤ fslots) (_hslots : sys.fri.numQueries + 1 ≤ slots)
        (_hwidth : 32 ≤ width)
        {W_aux : Type} [Fintype W_aux]
        {advU : Digest → ℕ →
          QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux)) →
          QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
        (_hAdvU : ∀ d j, IsUnitary (advU d j))
        {ψ0 : QState (SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux))}
        (_hψ0 : IsUnitState ψ0)
        {Q Nv : ℕ}
        (_hQ : (Q + Nv + 2 * fixedRootQueries starkModel sys T) ^ 2 ≤ 2 ^ 123)
        (_hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
        (output : Digest →
          SingleSpongeQuery sys P.bounds.toBounds × (PinnedSpongeAns fslots slots width × W_aux) →
          ByteArray × ByteArray)
        [∀ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
          DecidablePred (fun a =>
            let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
            verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
              (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
              (output d a).1 (output d a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (Cryptix.CertiFRI.P3.Wire.compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                  (output d a).1 (output d a).2).preamble)],
        let NT := fixedRootQueries starkModel sys T
        (1 / (Fintype.card (SingleSpongeQuery sys P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
              verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
                (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
                (output d a).1 (output d a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                  (Cryptix.CertiFRI.P3.Wire.compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                    (output d a).1 (output d a).2).preamble)
              (runWithOracle H (advU (singleFixedRootH s₀ sys T P.bounds.toBounds H))
                (permOracleV pinnedOpY) ψ0 Q) ≤
          (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  obtain ⟨P, pre, hP, hpre, hpre_mem, hchk⟩ :=
    keyChecksOneShardImported_of_outerKeyCheckPinnedVk_local hk hdec hsys hT hRoot
  rcases hpre_mem with hlb4 | hlb5
  · obtain ⟨k', sys', hdec', hsys', hkw, hbound⟩ :=
      stdQro61_5_verifyCompactSingle_imported_checked pre hlb4 hchk
    rw [hdec] at hdec'; cases hdec'
    rw [hsys] at hsys'; cases hsys'
    exact ⟨P, pre, hP, hpre, hkw, hbound⟩
  · obtain ⟨k', sys', hdec', hsys', hkw, hbound⟩ :=
      stdQro61_5_verifyCompactSingle_lb5_imported_checked pre hlb5 hchk
    rw [hdec] at hdec'; cases hdec'
    rw [hsys] at hsys'; cases hsys'
    exact ⟨P, pre, hP, hpre, hkw, hbound⟩

/-- **Decision #7 Pinned-VK hiding (`--stark-zk`) outer compact full-cap (`~61.7`-bit) standard-QRO
theorem**: discharged directly from `OuterCompact.outerZkKeyCheckPinnedVk` + offline-certified
hiding fixed traces `(hT, hRoot)`, binding `OneShardStatementHoldsFieldPlainFixedZk starkModel sys T`
under pre-adversary honest classical hiding keygen. -/
theorem outerCompactZk_outerZkKeyCheckPinnedVk_stdQroFull
    {profile : String} {key : ByteArray}
    {k : Cryptix.CertiFRI.P3.Wire.ZkKey} {sys : System Goldilocks Digest}
    {T : FixedKeygen.FixedTrace Goldilocks}
    (hk : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile key = true)
    (hdec : Cryptix.CertiFRI.P3.Wire.decodeZkKey key = some k)
    (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk (ZkKeyChecks.zkFixedView sys) T = true)
    (hRoot : k.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sys T]) :
    ∃ P pre,
      Ix.Cert.MultiStark.OuterCompact.outerProfile true profile = some P ∧
      Ix.Cert.MultiStark.OuterCompact.outerHidingPreset profile = some pre ∧
      Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k (Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sys T) = k ∧
      ∀ (s₀ : Digest) (fslots slots width : ℕ)
        (_hfslots : defaultTensorChallengeCap ≤ fslots)
        (_hslots : sys.fri.numQueries + 1 ≤ slots)
        (_hwidth : 32 ≤ width)
        {W_aux : Type} [Fintype W_aux]
        {advU : Digest → ℕ →
          QState (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux)) →
          QState (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux))}
        (_hAdvU : ∀ d j, IsUnitary (advU d j))
        {ψ0 : QState (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
        (_hψ0 : IsUnitState ψ0)
        (Q Nv : ℕ)
        (_hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
        (output : Digest →
          SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux) →
          ByteArray × ByteArray)
        [∀ H : SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds →
            PinnedSpongeAns fslots slots width,
          DecidablePred (fun a =>
            let d := singleFixedRootZkH sys T k.hidingParams
              Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H
            verifyCompactZkSpongeAccepts P s₀
              (singleZkSpongeOracle sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds H)
              (Cryptix.CertiFRI.P3.Wire.encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
              (output d a).1 (output d a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                  (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
                  (output d a).1 (output d a).2).preamble)],
        let NT := fixedRootQueriesZk starkModel sys T
        (1 / (Fintype.card (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let d := singleFixedRootZkH sys T k.hidingParams
                Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H
              verifyCompactZkSpongeAccepts P s₀
                (singleZkSpongeOracle sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds H)
                (Cryptix.CertiFRI.P3.Wire.encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
                (output d a).1 (output d a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                  (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                    (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
                    (output d a).1 (output d a).2).preamble)
              (runWithOracle H (advU (singleFixedRootZkH sys T k.hidingParams
                  Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H))
                (permOracleV pinnedOpY) ψ0 Q) ≤
          24 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
            96 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
            2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  obtain ⟨P, pre, hP, hpre, hchk⟩ :=
    zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk_local hk hdec hsys hT hRoot
  obtain ⟨k', sys', hdec', hsys', hkw, hbound⟩ :=
    stdQroFull_verifyCompactZk_imported_checked pre hchk
  rw [hdec] at hdec'; cases hdec'
  rw [hsys] at hsys'; cases hsys'
  exact ⟨P, pre, hP, hpre, hkw, hbound⟩

/-- **Decision #7 Pinned-VK hiding (`--stark-zk`) outer compact `61.5`-bit standard-QRO theorem**:
discharged directly from `OuterCompact.outerZkKeyCheckPinnedVk` + offline-certified hiding fixed
traces `(hT, hRoot)`, yielding `≤ (7 / 8) * ((Q + Nv + 2 * NT)^2 / 2^123)` whenever
`(Q + Nv + 2 * NT)^2 ≤ 2^123`. -/
theorem outerCompactZk_outerZkKeyCheckPinnedVk_stdQro61_5
    {profile : String} {key : ByteArray}
    {k : Cryptix.CertiFRI.P3.Wire.ZkKey} {sys : System Goldilocks Digest}
    {T : FixedKeygen.FixedTrace Goldilocks}
    (hk : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile key = true)
    (hdec : Cryptix.CertiFRI.P3.Wire.decodeZkKey key = some k)
    (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk (ZkKeyChecks.zkFixedView sys) T = true)
    (hRoot : k.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sys T]) :
    ∃ P pre,
      Ix.Cert.MultiStark.OuterCompact.outerProfile true profile = some P ∧
      Ix.Cert.MultiStark.OuterCompact.outerHidingPreset profile = some pre ∧
      Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k (Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sys T) = k ∧
      ∀ (s₀ : Digest) (fslots slots width : ℕ)
        (_hfslots : defaultTensorChallengeCap ≤ fslots)
        (_hslots : sys.fri.numQueries + 1 ≤ slots)
        (_hwidth : 32 ≤ width)
        {W_aux : Type} [Fintype W_aux]
        {advU : Digest → ℕ →
          QState (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux)) →
          QState (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux))}
        (_hAdvU : ∀ d j, IsUnitary (advU d j))
        {ψ0 : QState (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
        (_hψ0 : IsUnitState ψ0)
        {Q Nv : ℕ}
        (_hQ : (Q + Nv + 2 * fixedRootQueriesZk starkModel sys T) ^ 2 ≤ 2 ^ 123)
        (_hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
        (output : Digest →
          SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux) →
          ByteArray × ByteArray)
        [∀ H : SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds →
            PinnedSpongeAns fslots slots width,
          DecidablePred (fun a =>
            let d := singleFixedRootZkH sys T k.hidingParams
              Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H
            verifyCompactZkSpongeAccepts P s₀
              (singleZkSpongeOracle sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds H)
              (Cryptix.CertiFRI.P3.Wire.encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
              (output d a).1 (output d a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                  (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
                  (output d a).1 (output d a).2).preamble)],
        let NT := fixedRootQueriesZk starkModel sys T
        (1 / (Fintype.card (SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleZkSpongeQuery sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let d := singleFixedRootZkH sys T k.hidingParams
                Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H
              verifyCompactZkSpongeAccepts P s₀
                (singleZkSpongeOracle sys k.hidingParams Cryptix.CertiFRI.P3.DomainSep.saltLen P.bounds.toBounds H)
                (Cryptix.CertiFRI.P3.Wire.encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
                (output d a).1 (output d a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                  (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                    (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
                    (output d a).1 (output d a).2).preamble)
              (runWithOracle H (advU (singleFixedRootZkH sys T k.hidingParams
                  Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H))
                (permOracleV pinnedOpY) ψ0 Q) ≤
          (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  obtain ⟨P, pre, hP, hpre, hchk⟩ :=
    zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk_local hk hdec hsys hT hRoot
  obtain ⟨k', sys', hdec', hsys', hkw, hbound⟩ :=
    stdQro61_5_verifyCompactZk_imported_checked pre hchk
  rw [hdec] at hdec'; cases hdec'
  rw [hsys] at hsys'; cases hsys'
  exact ⟨P, pre, hP, hpre, hkw, hbound⟩

end PreKeygenAndOuterCompact

/-! ## 6. Machine-Checked Axiom Audit (`#guard_msgs #print axioms`) -/

section AxiomAudit

/-- info: 'Ix.Cert.Security.release05_inner_default_ok' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.release05_inner_default_ok

/-- info: 'Ix.Cert.Security.release05_ep1_balanced_ok' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.release05_ep1_balanced_ok

/-- info: 'Ix.Cert.Security.negControl_release05_rejects_unpinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.negControl_release05_rejects_unpinned

/-- info: 'Ix.Cert.Security.negControl_release05_rejects_fp2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.negControl_release05_rejects_fp2

/-- info: 'Ix.Cert.Security.negControl_release05_fullCap_rowsBudget_exceeds_qrom64' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.negControl_release05_fullCap_rowsBudget_exceeds_qrom64

/-- info: 'Ix.Cert.Security.negControl_release05_blake3_256_below_128_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.negControl_release05_blake3_256_below_128_classical

/-- info: 'Ix.Cert.Security.negControl_release05_blake3_256_below_128_qrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.negControl_release05_blake3_256_below_128_qrom

/-- info: 'Ix.Cert.Security.negControl_release05_fp3_below_100_qrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.negControl_release05_fp3_below_100_qrom

/-- info: 'Ix.Cert.Security.posControl_release05_blake3_256_qrom64_headroom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.posControl_release05_blake3_256_qrom64_headroom

/-- info: 'Ix.Cert.Security.keyOk_to_innerV6_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.keyOk_to_innerV6_checked

/-- info: 'Ix.Cert.Security.innerV6_keyOk_stdQroFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.innerV6_keyOk_stdQroFull

/-- info: 'Ix.Cert.Security.innerV6_keyOk_stdQro61_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.innerV6_keyOk_stdQro61_5

/-- info: 'Ix.Cert.Security.innerV6_keyOk_stdQro61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.innerV6_keyOk_stdQro61

/-- info: 'Ix.Cert.Security.innerV6_keyOk_stdQro61_5_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.innerV6_keyOk_stdQro61_5_sub_one

/-- info: 'Ix.Cert.Security.innerV6_keyOk_classical_rom_569' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.innerV6_keyOk_classical_rom_569

/-- info: 'Ix.Cert.Security.ep1Balanced_checked_stdQroFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ep1Balanced_checked_stdQroFull

/-- info: 'Ix.Cert.Security.ep1Balanced_checked_stdQro61_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ep1Balanced_checked_stdQro61_5

/-- info: 'Ix.Cert.Security.ep1Balanced_checked_stdQro61_5_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ep1Balanced_checked_stdQro61_5_sub_one

/-- info: 'Ix.Cert.Security.ep1Fast_checked_stdQro61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ep1Fast_checked_stdQro61

/-- info: 'Ix.Cert.Security.ep1Compact_checked_stdQro61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ep1Compact_checked_stdQro61

/-- info: 'Ix.Cert.Security.ixVm2p23_4096sh_balance_lt_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ixVm2p23_4096sh_balance_lt_p

/-- info: 'Ix.Cert.Security.ixVm2p23_64sh_stdQro64_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ixVm2p23_64sh_stdQro64_uncond

/-- info: 'Ix.Cert.Security.ixVm2p23_64sh_stdQro64_uncond_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ixVm2p23_64sh_stdQro64_uncond_sub_one

/-- info: 'Ix.Cert.Security.ixVm2p23_4096sh_stdQro64_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ixVm2p23_4096sh_stdQro64_uncond

/-- info: 'Ix.Cert.Security.ixVm2p23_4096sh_stdQro64_uncond_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ixVm2p23_4096sh_stdQro64_uncond_sub_one

/-- info: 'Ix.Cert.Security.ixVmC2p23_4096sh_balance_lt_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ixVmC2p23_4096sh_balance_lt_p

/-- info: 'Ix.Cert.Security.ixVmC2p23_64sh_stdQro64_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ixVmC2p23_64sh_stdQro64_uncond

/-- info: 'Ix.Cert.Security.ixVmC2p23_64sh_stdQro64_uncond_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ixVmC2p23_64sh_stdQro64_uncond_sub_one

/-- info: 'Ix.Cert.Security.ixVmC2p23_4096sh_stdQro64_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ixVmC2p23_4096sh_stdQro64_uncond

/-- info: 'Ix.Cert.Security.ixVmC2p23_4096sh_stdQro64_uncond_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ixVmC2p23_4096sh_stdQro64_uncond_sub_one

/-- info: 'Ix.Cert.Security.aggr2p22_16sh_stdQro64_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.aggr2p22_16sh_stdQro64_uncond

/-- info: 'Ix.Cert.Security.rec2p22_1sh_stdQro64_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.rec2p22_1sh_stdQro64_uncond

/-- info: 'Ix.Cert.Security.ep1V6Hop4_stdQro64_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ep1V6Hop4_stdQro64_uncond

/-- info: 'Ix.Cert.Security.ep1V6Hop4_stdQro64_uncond_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ep1V6Hop4_stdQro64_uncond_sub_one

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.verifyBytesPinned_soundness_v6_553_keyed_133_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.verifyBytesPinned_soundness_v6_553_keyed_133_bounded

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_133_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_133_bounded

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Fast_keyed_133_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Fast_keyed_133_bounded

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Compact_keyed_133_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Compact_keyed_133_bounded

/-- info: 'Cryptix.CertiFRI.Qrom.compInDomain_batchComp_of_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.Qrom.compInDomain_batchComp_of_accepts

/-- info: 'Cryptix.CertiFRI.Qrom.stdQro_verifyBatchPinned_concrete_uncond_of_pinPcsStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.Qrom.stdQro_verifyBatchPinned_concrete_uncond_of_pinPcsStep

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorPinned_v6_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorPinned_v6_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyBatchTensorPinned_v6_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyBatchTensorPinned_v6_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_verifyBatchTensorPinned_v6_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_verifyBatchTensorPinned_v6_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorMultiArityPinned_ep1_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorMultiArityPinned_ep1_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorMultiArityPinned_ep1Fast_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorMultiArityPinned_ep1Fast_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorMultiArityPinned_ep1Compact_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorMultiArityPinned_ep1Compact_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_concrete_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_concrete_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Fast_concrete_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Fast_concrete_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Compact_concrete_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Compact_concrete_uncond_checked

/-- info: 'Ix.Cert.Security.innerV6_keyOk_fixedKeygenBase_stdQroFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.innerV6_keyOk_fixedKeygenBase_stdQroFull

/-- info: 'Ix.Cert.Security.innerV6_keyOk_fixedKeygenBase_stdQro61_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.innerV6_keyOk_fixedKeygenBase_stdQro61_5

/-- info: 'Ix.Cert.Security.innerV6_keyOk_fixedKeygenBase_stdQro61_5_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.innerV6_keyOk_fixedKeygenBase_stdQro61_5_sub_one

/-- info: 'Ix.Cert.Security.ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond

/-- info: 'Ix.Cert.Security.ixVmC2p23_4096sh_fixedKeygenBase_stdQro64_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ixVmC2p23_4096sh_fixedKeygenBase_stdQro64_uncond

/-- info: 'Ix.Cert.Security.ixVmC2p23_4096sh_keyedFieldPlainBase_stdQro64_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ixVmC2p23_4096sh_keyedFieldPlainBase_stdQro64_uncond

/-- info: 'Ix.Cert.Security.ixVmC2p23_4096sh_keyedFieldPlainBase_stdQro64_uncond_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.ixVmC2p23_4096sh_keyedFieldPlainBase_stdQro64_uncond_sub_one

/-- info: 'Ix.Cert.Security.outerCompact_imported_stdQroFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.outerCompact_imported_stdQroFull

/-- info: 'Ix.Cert.Security.outerCompact_noFixed_stdQroFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.outerCompact_noFixed_stdQroFull

/-- info: 'Ix.Cert.Security.outerCompact_outerKeyCheck_stdQro61_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.outerCompact_outerKeyCheck_stdQro61_5

/-- info: 'Ix.Cert.Security.outerCompactZk_imported_stdQroFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.outerCompactZk_imported_stdQroFull

/-- info: 'Ix.Cert.Security.outerCompactZk_outerZkKeyCheck_stdQro61_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.outerCompactZk_outerZkKeyCheck_stdQro61_5

/-- info: 'Ix.Cert.Security.outerCompact_outerKeyCheckPinnedVk_stdQroFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.outerCompact_outerKeyCheckPinnedVk_stdQroFull

/-- info: 'Ix.Cert.Security.outerCompact_outerKeyCheckPinnedVk_stdQro61_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.outerCompact_outerKeyCheckPinnedVk_stdQro61_5

/-- info: 'Ix.Cert.Security.outerCompactZk_outerZkKeyCheckPinnedVk_stdQroFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.outerCompactZk_outerZkKeyCheckPinnedVk_stdQroFull

/-- info: 'Ix.Cert.Security.outerCompactZk_outerZkKeyCheckPinnedVk_stdQro61_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Security.outerCompactZk_outerZkKeyCheckPinnedVk_stdQro61_5

/-- info: 'Cryptix.CertiFRI.Qrom.stdQro_verifyBatchPinned_fixedKeygenBase_concrete_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.Qrom.stdQro_verifyBatchPinned_fixedKeygenBase_concrete_uncond

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyBatchTensorPinned_v6_fixedKeygenBase_keyChecksPinnedImported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyBatchTensorPinned_v6_fixedKeygenBase_keyChecksPinnedImported

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_fixedKeygen_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_fixedKeygen_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyCompactSingle_imported_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyCompactSingle_imported_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyCompactSingle_noFixed_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyCompactSingle_noFixed_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMulti_compact400KBBalanced_fixedKeygen_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMulti_compact400KBBalanced_fixedKeygen_uncond

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMulti_compact400KBFast_fixedKeygen_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMulti_compact400KBFast_fixedKeygen_uncond

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMulti_ultraCompact400KBZk_fixedKeygen_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMulti_ultraCompact400KBZk_fixedKeygen_uncond

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyCompactZk_imported_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyCompactZk_imported_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMultiZk_compact400KBBalanced_fixedKeygen_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMultiZk_compact400KBBalanced_fixedKeygen_uncond

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMultiZk_compact400KBFast_fixedKeygen_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMultiZk_compact400KBFast_fixedKeygen_uncond

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMultiZk_ultraCompact400KBZk_fixedKeygen_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMultiZk_ultraCompact400KBZk_fixedKeygen_uncond

end AxiomAudit

end Ix.Cert.Security
