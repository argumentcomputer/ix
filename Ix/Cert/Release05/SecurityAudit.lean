import Ix.Aiur.Parameters
import Ix.Cert.MultiStark.PinnedVerifier
import Ix.Cert.MultiStark.OuterCompact
import Ix.Cert.MultiStark.OuterZkCompact
import CertiFriProofs.P3.GoldilocksExt3QromFull
import CertiFriProofs.P3.GoldilocksExt3Qrom64
import CertiFriProofs.P3.GoldilocksExt3QromFixed
import CertiFriProofs.P3.GoldilocksExt3QromCompact
import CertiFriProofs.P3.VerifyBytesPinnedMultiKeyed
import CertiFriProofs.Audit05Qrom64

/-! # Ix Release `0.5` Security Audit (`Ix.Cert.Release05.SecurityAudit`)

Mechanically pins (via `#guard_msgs` on `#print axioms`) the Ix Release `0.5` classical and
post-quantum security stack for **shipped Protocol `v6` + Stage-1 Pinning** (`Goldilocks^3` +
32-byte `BLAKE3-256` + `FriBatching::Tensor` + `stage_1_pinning = 1`), separating **unconditional
full-cap (`~61.7`-bit)** guarantees discharged directly from the shipped runtime verifier checks
from **tightened `≤ 2^23` batch-degree (`64.0`-bit)** guarantees on concrete Ix production shapes.

### Shipped Release `0.5` Cryptographic Specification
- **Base field:** Goldilocks `Fp`, `p = 2^64 - 2^32 + 1` (2-adicity `32`).
- **Extension field:** `Goldilocks^3 = Fp[X] / (X^3 - X - 1)` (`|Fp3Model| = p^3 ≈ 2^192.00`).
- **Hash / Merkle / Transcript:** 32-byte `BLAKE3-256` with native `derive_key` domain separation
  (`Fintype.card CertiFri.P3.Digest = 2^256`).
- **FRI batching:** `FriBatching::Tensor` (multilinear tensor batching).
- **Multi-shard LogUp:** Mandatory **Stage-1 pinning** (`stage_1_pinning = 1`), closing
  Johnson-regime multi-shard integer LogUp balance without `L^(#circuits * S)` blowup.
- **Shipped FRI parameters:**
  - **Inner layers (IxVM, Recursion, Aggregation):** `(lb=2, q=128, cpow=0, qpow=20,
    maxLogArity=1, logFinalPolyLen=0, capHeight=0)`:
    - Full-cap (`logMaxHeight ≤ 32`, `sys.maxLogDegree ≤ 30`): `θ = 569 / 1024`, `L = 5`,
      `ε_rbr ≤ (3/4) / 2^128` (exact match to `Pinned.keyOk` / `Pinned.keyAdmissionOk`).
    - Tightened `≤ 2^23` batch trace degree (`BatchLogDegLE 23` + `hpreH`): `θ = 553 / 1024`,
      `L = 7`, `C(7, 2) = 21`, `ε_rbr ≤ (3/4) / 2^133`.
  - **Transparent Endpoint 1 (`--stark-128`):**
    - `compact400KBBalanced` `(lb=4, q=58, cpow=0, qpow=28, maxLogArity=3, lfp=8)`:
      full-cap `θ = 77 / 256`, `L = 8`, `ε_rbr ≤ (3/4) / 2^128`; tightened `BatchLogDegLE 23`
      `θ = 289 / 1024`, `L = 13`, `C(13, 2) = 78`, `ε_rbr ≤ (3/4) / 2^133`.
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
     honest classical keygen computes `d_H = pinnedFixedRootH s₀ sys T B H` (`≤ NT` classical hash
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
   - **Transparent Multi-Shard EP1 (`ep1Balanced_checked_stdQro*`, `ep1Fast_checked_stdQro*`,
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
     binding `BatchStatementHoldsBase` (`ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond`), PLUS
     1-shard outer compact `64.0`-bit theorems (`stdQro64_verifySingleMulti_*` for `sys.maxLogDegree
     ≤ 22/24/19` transparent and `stdQro64_verifySingleMultiZk_*` for `≤ 21/23/18` hiding, zero `hk`).
3. **Classical ROM (`127.71` bits ideal sponge; keyed byte-level verifier):**
   - Full-cap inner `v6` ideal sponge (`innerV6_keyOk_classical_rom_569`, `≤ N / 2^128` for
     `6 N ≤ 2^128`, discharged directly from `Pinned.keyOk key = true`).
   - Keyed byte-level verifier (`Profile.verifyBytesPinned`, directly executed by `ix verify` and
     `verify-multistark`): `verifyBytesPinned_soundness_v6_553_keyed_133_bounded`,
     `verifyBytesPinned_soundness_ep1Balanced_keyed_checked`,
     `verifyBytesPinned_soundness_ep1{Balanced,Fast,Compact}_keyed_133_bounded`.

### Honest Scope Boundaries
- **Exact predicate scope (`BatchHasWitness` vs keyed `BatchStatementHoldsBase`):**
  - Unkeyed theorems (`innerV6_keyOk_stdQro*`, `ixVm2p23_*_stdQro64_uncond`, `ep1*_stdQro*`) prove
    `BatchHasWitness`: an existential witness over `K[X]` (without `TuplesBase`), unconstrained
    existential `pre` columns (arbitrary `preprocessedCommit`, without `FixedTrace` `T`), and
    field-level `Balanced` in `K` (without integer `IntBalancedBy`).
  - Pre-adversary honest classical keygen theorems (`innerV6_keyOk_fixedKeygenBase_stdQro*`,
    `ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond`, `stdQro61_5_*_keyChecksPinnedImported`)
    close all three gaps by proving **`BatchStatementHoldsBase starkModel sys T B`** (fixed-trace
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
  - Pairing Endpoints 2 & 3 (BLS12-381 / BN254 KZG+PLONK/Groth16, 0 bits PQ) are outside Release
    0.5 post-quantum scope.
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

/-! ## 2. Full-Cap (`~61.7b` / `61.5b` / `61b`) Unconditional Concrete-Bridge Standard-QRO
    Discharged Directly from `Pinned.keyOk` (Zero `BatchLogDegLE`, Zero `hk`, Zero `hAcc`) -/

section FullCapUncond

variable {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]

/-- Extract EVERY FRI, admissibility, numeric-pinning (`L = 5`, `2^128`), and main-width
hypothesis of CertiFRI's full-cap inner `v6` QROM and classical ROM theorems directly from
`Ix.Cert.MultiStark.Pinned.keyOk key = true` (the runnable key check executed by Ix's verifier). -/
theorem keyOk_to_innerV6_checked {key : CertiFri.P3.Wire.Key} {sys : System Goldilocks Digest}
    (hkey : Ix.Cert.MultiStark.Pinned.keyOk key = true)
    (hsys : key.toPinnedSystem = some sys) :
    sys.fri.logBlowup = 2 ∧
    128 ≤ sys.fri.numQueries ∧
    sys.fri.queryPowBits = 20 ∧
    sys.fri.commitPowBits ≤ 32 ∧
    sys.admissible = true ∧
    CertiFri.Stark.Admissible.pinningOk Goldilocks.order 3 5
      (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds sys = true ∧
    CertiFri.Stark.Admissible.mainWidthOk sys = true := by
  obtain ⟨_, hfloor, sys', hsys', _, hfri, hadm, hpinOk, hmainOk⟩ :=
    Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  rw [hsys] at hsys'
  cases hsys'
  simp only [Ix.Cert.MultiStark.Pinned.keyFloorOk, Aiur.meetsInnerProvedPreset,
    Aiur.maxProofOfWorkBits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfloor
  have hpre := hfloor.2
  rw [hfri]
  simp only [CertiFri.P3.Wire.KeyParams.toFriParams]
  exact ⟨hpre.1.1.1.2, hpre.1.1.2, hpre.2, of_decide_eq_true hpre.1.2, hadm, hpinOk, hmainOk⟩

/-- **Unconditional full-cap (`~61.7`-bit) concrete-bridge standard-QRO soundness for ANY inner
`v6` key passing `Ix.Cert.MultiStark.Pinned.keyOk`** (up to `2^30` trace rows, ZERO
`BatchLogDegLE 23`, ZERO `hk`, ZERO `hpreH`, ZERO `hAcc`, ZERO `CompInDomain`). -/
theorem innerV6_keyOk_stdQroFull
    (s₀ : Digest) (key : CertiFri.P3.Wire.Key) (sys : System Goldilocks Digest)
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
    (s₀ : Digest) (key : CertiFri.P3.Wire.Key) (sys : System Goldilocks Digest)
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
    (s₀ : Digest) (key : CertiFri.P3.Wire.Key) (sys : System Goldilocks Digest)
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
    (s₀ : Digest) (key : CertiFri.P3.Wire.Key) (sys : System Goldilocks Digest)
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
    (s₀ : Digest) (key : CertiFri.P3.Wire.Key) (sys : System Goldilocks Digest)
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
    (hpinOk : CertiFri.Stark.Admissible.pinningOk Goldilocks.order 3 8 B sys = true)
    (hmainOk : CertiFri.Stark.Admissible.mainWidthOk sys = true)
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
    (hpinOk : CertiFri.Stark.Admissible.pinningOk Goldilocks.order 3 8 B sys = true)
    (hmainOk : CertiFri.Stark.Admissible.mainWidthOk sys = true)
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
    (hpinOk : CertiFri.Stark.Admissible.pinningOk Goldilocks.order 3 8 B sys = true)
    (hmainOk : CertiFri.Stark.Admissible.mainWidthOk sys = true)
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
    (hpinOk : CertiFri.Stark.Admissible.pinningOk Goldilocks.order 3 7 B sys = true)
    (hmainOk : CertiFri.Stark.Admissible.mainWidthOk sys = true)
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
    (hpinOk : CertiFri.Stark.Admissible.pinningOk Goldilocks.order 3 10 B sys = true)
    (hmainOk : CertiFri.Stark.Admissible.mainWidthOk sys = true)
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
  hmainOk : CertiFri.Stark.Admissible.mainWidthOk sys = true
  hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ maxPreDeg
  hcircs : sys.circuits.size ≤ maxCircs
  hmaxWidth : maxWidthBound sys 3 ≤ maxWidth
  hconstraint : constraintBound sys 3 ≤ maxC
  hzeta : zetaBound sys ≤ maxZ
  hcoset : cosetBound sys ≤ maxCoset
  hrows : B.toBounds.rows ≤ maxRows
  hrowItem : rowItemBound B.toBounds ≤ maxItems
  hlen : lenBound sys B.toBounds ≤ maxLen
  hNp : CertiFri.Stark.Admissible.boundsMax sys B < Goldilocks.order

/-- Honest concrete Endpoint 1 shape ceiling for shipped transparent 8-ary pinned FRI
(`FriParams.compact400KBBalanced`, `θ = 289 / 1024`, `L = 13`, `C(13, 2) = 78`), compatible with
real decoded keys whose `sys.maxLogDegree` is full-cap (`28`), with **NO false
`sys.maxLogDegree ≤ 23` hypothesis**. -/
structure Ep1V6ShapeBounds (sys : System Goldilocks Digest) (B : BatchBounds)
    (maxPreDeg maxCircs maxWidth maxC maxZ maxCoset maxRows maxItems maxLen : ℕ) : Prop where
  hfri : sys.fri = FriParams.compact400KBBalanced
  hadm : sys.admissible = true
  hmainOk : CertiFri.Stark.Admissible.mainWidthOk sys = true
  hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ maxPreDeg
  hcircs : sys.circuits.size ≤ maxCircs
  hmaxWidth : maxWidthBound sys 3 ≤ maxWidth
  hconstraint : constraintBound sys 3 ≤ maxC
  hzeta : zetaBound sys ≤ maxZ
  hcoset : cosetBound sys ≤ maxCoset
  hrows : B.toBounds.rows ≤ maxRows
  hrowItem : rowItemBound B.toBounds ≤ maxItems
  hlen : lenBound sys B.toBounds ≤ maxLen
  hNp : CertiFri.Stark.Admissible.boundsMax sys B < Goldilocks.order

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

/-- Concrete IxVM `2^23` shape (247 circuits, max width 2382, 64 shards, full-cap `maxLogDegree = 30`
compatible `maxZ`/`maxCoset`) under shipped `v6`. -/
abbrev IxVm2p23_64ShShape (sys : System Goldilocks Digest) (B : BatchBounds) : Prop :=
  InnerV6ShapeBounds sys B 23 247 2382 5242 26843545600 8486855376896 131000778752 2071818523648 140

/-- Concrete IxVM `2^23` shape (247 circuits, max width 2382, up to **4,096 shards**, full-cap
`maxLogDegree = 30` compatible `maxZ`/`maxCoset`) under shipped `v6`. -/
abbrev IxVm2p23_4096ShShape (sys : System Goldilocks Digest) (B : BatchBounds) : Prop :=
  InnerV6ShapeBounds sys B 23 247 2382 5242 26843545600 8486855376896 8384049840128 132596385448960 140

/-- Concrete auto-grouped compiled IxVM (`ixvm-c-2p23`) shape (up to 910 circuits, max width ≤ 4096,
`kCol + kOpen = 12 + 13 = 25 ≤ 26`, max lookup width ≤ 256, 64 shards, full-cap `maxLogDegree = 30`
compatible `maxZ`/`maxCoset`) under shipped `v6`. -/
abbrev IxVmC2p23_64ShShape (sys : System Goldilocks Digest) (B : BatchBounds) : Prop :=
  InnerV6ShapeBounds sys B 23 910 4096 32768 42949672960 31267361914880 488552529920 8796093022208 256

/-- Concrete auto-grouped compiled IxVM (`ixvm-c-2p23`) shape (up to 910 circuits, max width ≤ 4096,
`kCol + kOpen = 12 + 13 = 25 ≤ 26`, max lookup width ≤ 256, up to **4,096 shards**, full-cap
`maxLogDegree = 30` compatible `maxZ`/`maxCoset`) under shipped `v6`. -/
abbrev IxVmC2p23_4096ShShape (sys : System Goldilocks Digest) (B : BatchBounds) : Prop :=
  InnerV6ShapeBounds sys B 23 910 4096 32768 42949672960 31267361914880 31267361914880 562949953421312 256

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

/-- LogUp integer-balance ceiling: even at **4,096 shards** of `ixvm-2p23`, `rowItemBound B`
stays strictly below Goldilocks `p = 2^64 - 2^32 + 1` (by `> 17` bits). -/
theorem ixVm2p23_4096sh_balance_lt_p {sys : System Goldilocks Digest} {B : BatchBounds}
    (h : IxVm2p23_4096ShShape sys B) : rowItemBound B.toBounds < Goldilocks.order := by
  have h1 : 132596385448960 < Goldilocks.order := by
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
    (v6_133_nat_bound_of_le_pow56 (by decide))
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

/-- LogUp integer-balance ceiling: even at **4,096 shards** of compiled `ixvm-c-2p23`,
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

/-- **Unconditional full-cap (`~61.7`-bit) pre-adversary honest classical keygen standard-QRO
soundness for ANY inner `v6` key passing `Pinned.keyOk`** (up to `2^30` trace rows, ZERO
`BatchLogDegLE`, ZERO `hk`, ZERO `hpreH`, ZERO `hAcc`): yields **`BatchStatementHoldsBase
starkModel sys T B`** (full fixed-trace agreement `T` + integer `IntBalancedBy` + base-field
`TuplesBase`!). -/
theorem innerV6_keyOk_fixedKeygenBase_stdQroFull
    (s₀ : Digest) (key : CertiFri.P3.Wire.Key) (sys : System Goldilocks Digest)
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
`v6` key passing `Pinned.keyOk`** binding `BatchStatementHoldsBase` (fixed-trace `T` +
integer `IntBalancedBy` + base-field `TuplesBase`). -/
theorem innerV6_keyOk_fixedKeygenBase_stdQro61_5
    (s₀ : Digest) (key : CertiFri.P3.Wire.Key) (sys : System Goldilocks Digest)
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
inner `v6` key passing `Pinned.keyOk` binding `BatchStatementHoldsBase`. -/
theorem innerV6_keyOk_fixedKeygenBase_stdQro61_5_sub_one
    (s₀ : Digest) (key : CertiFri.P3.Wire.Key) (sys : System Goldilocks Digest)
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
classical keygen standard-QRO soundness binding `BatchStatementHoldsBase`** (fixed-trace `T` +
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
honest classical keygen standard-QRO soundness binding `BatchStatementHoldsBase`** (fixed-trace `T`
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

/-- **Transparent 1-shard outer compact full-cap (`~61.7`-bit) pre-adversary honest classical
keygen standard-QRO soundness** for ANY profile `P` (covering arbitrary claim bounds, including
`claims = 4` in both `OuterCompact.outerProfile` and the compiled outer verifier `OuterCompiled`)
across all three outer presets (`balanced`, `fast`, `ultraZk`). -/
theorem outerCompact_imported_stdQroFull
    {P : Profile} (pre : Preset)
    (hpre : pre = .balanced ∨ pre = .fast ∨ pre = .ultraZk)
    {vkBytes : ByteArray} {T : FixedKeygen.FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported pre vkBytes T false true = true) :
    ∃ k sys, CertiFri.P3.Wire.decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
      CertiFri.P3.ByteLinkPinnedFixed.keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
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
              (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d))
              (output d a).1 (output d a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (CertiFri.P3.Wire.compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                  (output d a).1 (output d a).2).preamble)],
        let NT := fixedRootQueries starkModel sys T
        (1 / (Fintype.card (SingleSpongeQuery sys P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
              verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
                (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d))
                (output d a).1 (output d a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                  (CertiFri.P3.Wire.compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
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
    {vkBytes : ByteArray} {k : CertiFri.P3.Wire.Key}
    (hdec : CertiFri.P3.Wire.decodeKey vkBytes = some k)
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
                (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                (CertiFri.P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2).preamble)],
        (1 / (Fintype.card (SingleSpongeQuery sys P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
                vkBytes (output a).1 (output a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys
                  (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                  (CertiFri.P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2).preamble)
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
      (pre = .balanced ∨ pre = .fast ∨ pre = .ultraZk) ∧
      CertiFri.P3.Wire.decodeKey key = some k ∧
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
      have hpre_mem : pre = .balanced ∨ pre = .fast ∨ pre = .ultraZk := by
        unfold Ix.Cert.MultiStark.OuterCompact.outerPreset at hpre
        split at hpre <;> cases hpre <;> simp
      cases hd : CertiFri.P3.Wire.decodeKey key with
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
    ∃ k sys, CertiFri.P3.Wire.decodeZkKey vkBytes = some k ∧ k.toSystem = some sys ∧
      CertiFri.P3.KeygenZk.zkKeyWith k (CertiFri.P3.KeygenZk.fixedRootZk sys T) = k ∧
      ∀ (s₀ : Digest) (fslots slots width : ℕ)
        (_hfslots : defaultTensorChallengeCap ≤ fslots)
        (_hslots : sys.fri.numQueries + 1 ≤ slots)
        (_hwidth : 32 ≤ width)
        {W_aux : Type} [Fintype W_aux]
        {advU : Digest → ℕ →
          QState (SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux)) →
          QState (SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux))}
        (_hAdvU : ∀ d j, IsUnitary (advU d j))
        {ψ0 : QState (SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
        (_hψ0 : IsUnitState ψ0)
        (Q Nv : ℕ)
        (_hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
        (output : Digest →
          SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux) →
          ByteArray × ByteArray)
        [∀ H : SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds →
            PinnedSpongeAns fslots slots width,
          DecidablePred (fun a =>
            let d := singleFixedRootZkH sys T k.hidingParams
              CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H
            verifyCompactZkSpongeAccepts P s₀
              (singleZkSpongeOracle sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds H)
              (CertiFri.P3.Wire.encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d))
              (output d a).1 (output d a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                  (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape
                  (output d a).1 (output d a).2).preamble)],
        let NT := fixedRootQueriesZk starkModel sys T
        (1 / (Fintype.card (SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let d := singleFixedRootZkH sys T k.hidingParams
                CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H
              verifyCompactZkSpongeAccepts P s₀
                (singleZkSpongeOracle sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds H)
                (CertiFri.P3.Wire.encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d))
                (output d a).1 (output d a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                  (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                    (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape
                    (output d a).1 (output d a).2).preamble)
              (runWithOracle H (advU (singleFixedRootZkH sys T k.hidingParams
                  CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H))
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
      CertiFri.P3.Wire.decodeZkKey key = some k ∧
      k.toSystem = some sys ∧
      CertiFri.P3.KeygenZk.zkKeyWith k (CertiFri.P3.KeygenZk.fixedRootZk sys T) = k ∧
      ∀ (s₀ : Digest) (fslots slots width : ℕ)
        (_hfslots : defaultTensorChallengeCap ≤ fslots)
        (_hslots : sys.fri.numQueries + 1 ≤ slots)
        (_hwidth : 32 ≤ width)
        {W_aux : Type} [Fintype W_aux]
        {advU : Digest → ℕ →
          QState (SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux)) →
          QState (SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux))}
        (_hAdvU : ∀ d j, IsUnitary (advU d j))
        {ψ0 : QState (SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
        (_hψ0 : IsUnitState ψ0)
        {Q Nv : ℕ}
        (_hQ : (Q + Nv + 2 * fixedRootQueriesZk starkModel sys T) ^ 2 ≤ 2 ^ 123)
        (_hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
        (output : Digest →
          SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux) →
          ByteArray × ByteArray)
        [∀ H : SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds →
            PinnedSpongeAns fslots slots width,
          DecidablePred (fun a =>
            let d := singleFixedRootZkH sys T k.hidingParams
              CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H
            verifyCompactZkSpongeAccepts P s₀
              (singleZkSpongeOracle sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds H)
              (CertiFri.P3.Wire.encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d))
              (output d a).1 (output d a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                  (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape
                  (output d a).1 (output d a).2).preamble)],
        let NT := fixedRootQueriesZk starkModel sys T
        (1 / (Fintype.card (SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let d := singleFixedRootZkH sys T k.hidingParams
                CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H
              verifyCompactZkSpongeAccepts P s₀
                (singleZkSpongeOracle sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds H)
                (CertiFri.P3.Wire.encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d))
                (output d a).1 (output d a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                  (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                    (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape
                    (output d a).1 (output d a).2).preamble)
              (runWithOracle H (advU (singleFixedRootZkH sys T k.hidingParams
                  CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H))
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
    {k : CertiFri.P3.Wire.Key} {sys : System Goldilocks Digest}
    {T : FixedKeygen.FixedTrace Goldilocks}
    (hk : Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk profile key = true)
    (hdec : CertiFri.P3.Wire.decodeKey key = some k)
    (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    ∃ P pre,
      Ix.Cert.MultiStark.OuterCompact.outerProfile false profile = some P ∧
      Ix.Cert.MultiStark.OuterCompact.outerPreset profile = some pre ∧
      (pre = .balanced ∨ pre = .fast ∨ pre = .ultraZk) ∧
      P.keyChecksOneShardImported pre key T false true = true := by
  obtain ⟨P, pre, k', sys', hP, hpre, hdec', hsys', hw, hck, -, hsysOk, hgate⟩ :=
    Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk_spec hk
  rw [hdec] at hdec'; cases hdec'
  rw [hsys] at hsys'; cases hsys'
  have hpre_mem : pre = .balanced ∨ pre = .fast ∨ pre = .ultraZk := by
    unfold Ix.Cert.MultiStark.OuterCompact.outerPreset at hpre
    split at hpre <;> cases hpre <;> simp
  refine ⟨P, pre, hP, hpre, hpre_mem, ?_⟩
  unfold Profile.keyChecksOneShardImported
  simp only [hdec, hsys, hw, hck, hT, hRoot, decide_true, hsysOk, hgate, Bool.and_true]

private theorem zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk_local
    {profile : String} {key : ByteArray}
    {k : CertiFri.P3.Wire.ZkKey} {sys : System Goldilocks Digest}
    {T : FixedKeygen.FixedTrace Goldilocks}
    (hk : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile key = true)
    (hdec : CertiFri.P3.Wire.decodeZkKey key = some k)
    (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk (ZkKeyChecks.zkFixedView sys) T = true)
    (hRoot : k.key.preprocessedCommit = some #[CertiFri.P3.KeygenZk.fixedRootZk sys T]) :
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
    {k : CertiFri.P3.Wire.Key} {sys : System Goldilocks Digest}
    {T : FixedKeygen.FixedTrace Goldilocks}
    (hk : Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk profile key = true)
    (hdec : CertiFri.P3.Wire.decodeKey key = some k)
    (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    ∃ P pre,
      Ix.Cert.MultiStark.OuterCompact.outerProfile false profile = some P ∧
      Ix.Cert.MultiStark.OuterCompact.outerPreset profile = some pre ∧
      CertiFri.P3.ByteLinkPinnedFixed.keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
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
              (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d))
              (output d a).1 (output d a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (CertiFri.P3.Wire.compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                  (output d a).1 (output d a).2).preamble)],
        let NT := fixedRootQueries starkModel sys T
        (1 / (Fintype.card (SingleSpongeQuery sys P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
              verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
                (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d))
                (output d a).1 (output d a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                  (CertiFri.P3.Wire.compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                    (output d a).1 (output d a).2).preamble)
              (runWithOracle H (advU (singleFixedRootH s₀ sys T P.bounds.toBounds H))
                (permOracleV pinnedOpY) ψ0 Q) ≤
          24 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
            96 * ((Q + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
            2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  obtain ⟨P, pre, hP, hpre, hpre_mem, hchk⟩ :=
    keyChecksOneShardImported_of_outerKeyCheckPinnedVk_local hk hdec hsys hT hRoot
  obtain ⟨k', sys', hdec', hsys', hkw, hbound⟩ :=
    stdQroFull_verifyCompactSingle_imported_checked pre hpre_mem hchk
  rw [hdec] at hdec'; cases hdec'
  rw [hsys] at hsys'; cases hsys'
  exact ⟨P, pre, hP, hpre, hkw, hbound⟩

/-- **Decision #7 Pinned-VK transparent outer compact `61.5`-bit standard-QRO theorem**:
discharged directly from `OuterCompact.outerKeyCheckPinnedVk` + offline-certified fixed traces
`(hT, hRoot)`, yielding `≤ (7 / 8) * ((Q + Nv + 2 * NT)^2 / 2^123)` whenever
`(Q + Nv + 2 * NT)^2 ≤ 2^123`. -/
theorem outerCompact_outerKeyCheckPinnedVk_stdQro61_5
    {profile : String} {key : ByteArray}
    {k : CertiFri.P3.Wire.Key} {sys : System Goldilocks Digest}
    {T : FixedKeygen.FixedTrace Goldilocks}
    (hk : Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk profile key = true)
    (hdec : CertiFri.P3.Wire.decodeKey key = some k)
    (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    ∃ P pre,
      Ix.Cert.MultiStark.OuterCompact.outerProfile false profile = some P ∧
      Ix.Cert.MultiStark.OuterCompact.outerPreset profile = some pre ∧
      CertiFri.P3.ByteLinkPinnedFixed.keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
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
              (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d))
              (output d a).1 (output d a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                (CertiFri.P3.Wire.compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                  (output d a).1 (output d a).2).preamble)],
        let NT := fixedRootQueries starkModel sys T
        (1 / (Fintype.card (SingleSpongeQuery sys P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleSpongeQuery sys P.bounds.toBounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let d := singleFixedRootH s₀ sys T P.bounds.toBounds H
              verifyCompactSingleSpongeAccepts P s₀ (singleSpongeOracle sys P.bounds.toBounds H)
                (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d))
                (output d a).1 (output d a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys T P.bounds
                  (CertiFri.P3.Wire.compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                    (output d a).1 (output d a).2).preamble)
              (runWithOracle H (advU (singleFixedRootH s₀ sys T P.bounds.toBounds H))
                (permOracleV pinnedOpY) ψ0 Q) ≤
          (7 / 8 : ℝ) * (((Q + Nv + 2 * NT : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  obtain ⟨P, pre, hP, hpre, hpre_mem, hchk⟩ :=
    keyChecksOneShardImported_of_outerKeyCheckPinnedVk_local hk hdec hsys hT hRoot
  obtain ⟨k', sys', hdec', hsys', hkw, hbound⟩ :=
    stdQro61_5_verifyCompactSingle_imported_checked pre hpre_mem hchk
  rw [hdec] at hdec'; cases hdec'
  rw [hsys] at hsys'; cases hsys'
  exact ⟨P, pre, hP, hpre, hkw, hbound⟩

/-- **Decision #7 Pinned-VK hiding (`--stark-zk`) outer compact full-cap (`~61.7`-bit) standard-QRO
theorem**: discharged directly from `OuterCompact.outerZkKeyCheckPinnedVk` + offline-certified
hiding fixed traces `(hT, hRoot)`, binding `OneShardStatementHoldsFieldPlainFixedZk starkModel sys T`
under pre-adversary honest classical hiding keygen. -/
theorem outerCompactZk_outerZkKeyCheckPinnedVk_stdQroFull
    {profile : String} {key : ByteArray}
    {k : CertiFri.P3.Wire.ZkKey} {sys : System Goldilocks Digest}
    {T : FixedKeygen.FixedTrace Goldilocks}
    (hk : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile key = true)
    (hdec : CertiFri.P3.Wire.decodeZkKey key = some k)
    (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk (ZkKeyChecks.zkFixedView sys) T = true)
    (hRoot : k.key.preprocessedCommit = some #[CertiFri.P3.KeygenZk.fixedRootZk sys T]) :
    ∃ P pre,
      Ix.Cert.MultiStark.OuterCompact.outerProfile true profile = some P ∧
      Ix.Cert.MultiStark.OuterCompact.outerHidingPreset profile = some pre ∧
      CertiFri.P3.KeygenZk.zkKeyWith k (CertiFri.P3.KeygenZk.fixedRootZk sys T) = k ∧
      ∀ (s₀ : Digest) (fslots slots width : ℕ)
        (_hfslots : defaultTensorChallengeCap ≤ fslots)
        (_hslots : sys.fri.numQueries + 1 ≤ slots)
        (_hwidth : 32 ≤ width)
        {W_aux : Type} [Fintype W_aux]
        {advU : Digest → ℕ →
          QState (SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux)) →
          QState (SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux))}
        (_hAdvU : ∀ d j, IsUnitary (advU d j))
        {ψ0 : QState (SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
        (_hψ0 : IsUnitState ψ0)
        (Q Nv : ℕ)
        (_hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
        (output : Digest →
          SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux) →
          ByteArray × ByteArray)
        [∀ H : SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds →
            PinnedSpongeAns fslots slots width,
          DecidablePred (fun a =>
            let d := singleFixedRootZkH sys T k.hidingParams
              CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H
            verifyCompactZkSpongeAccepts P s₀
              (singleZkSpongeOracle sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds H)
              (CertiFri.P3.Wire.encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d))
              (output d a).1 (output d a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                  (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape
                  (output d a).1 (output d a).2).preamble)],
        let NT := fixedRootQueriesZk starkModel sys T
        (1 / (Fintype.card (SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let d := singleFixedRootZkH sys T k.hidingParams
                CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H
              verifyCompactZkSpongeAccepts P s₀
                (singleZkSpongeOracle sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds H)
                (CertiFri.P3.Wire.encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d))
                (output d a).1 (output d a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                  (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                    (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape
                    (output d a).1 (output d a).2).preamble)
              (runWithOracle H (advU (singleFixedRootZkH sys T k.hidingParams
                  CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H))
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
    {k : CertiFri.P3.Wire.ZkKey} {sys : System Goldilocks Digest}
    {T : FixedKeygen.FixedTrace Goldilocks}
    (hk : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile key = true)
    (hdec : CertiFri.P3.Wire.decodeZkKey key = some k)
    (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk (ZkKeyChecks.zkFixedView sys) T = true)
    (hRoot : k.key.preprocessedCommit = some #[CertiFri.P3.KeygenZk.fixedRootZk sys T]) :
    ∃ P pre,
      Ix.Cert.MultiStark.OuterCompact.outerProfile true profile = some P ∧
      Ix.Cert.MultiStark.OuterCompact.outerHidingPreset profile = some pre ∧
      CertiFri.P3.KeygenZk.zkKeyWith k (CertiFri.P3.KeygenZk.fixedRootZk sys T) = k ∧
      ∀ (s₀ : Digest) (fslots slots width : ℕ)
        (_hfslots : defaultTensorChallengeCap ≤ fslots)
        (_hslots : sys.fri.numQueries + 1 ≤ slots)
        (_hwidth : 32 ≤ width)
        {W_aux : Type} [Fintype W_aux]
        {advU : Digest → ℕ →
          QState (SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux)) →
          QState (SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux))}
        (_hAdvU : ∀ d j, IsUnitary (advU d j))
        {ψ0 : QState (SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
        (_hψ0 : IsUnitState ψ0)
        {Q Nv : ℕ}
        (_hQ : (Q + Nv + 2 * fixedRootQueriesZk starkModel sys T) ^ 2 ≤ 2 ^ 123)
        (_hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
        (output : Digest →
          SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds ×
            (PinnedSpongeAns fslots slots width × W_aux) →
          ByteArray × ByteArray)
        [∀ H : SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds →
            PinnedSpongeAns fslots slots width,
          DecidablePred (fun a =>
            let d := singleFixedRootZkH sys T k.hidingParams
              CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H
            verifyCompactZkSpongeAccepts P s₀
              (singleZkSpongeOracle sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds H)
              (CertiFri.P3.Wire.encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d))
              (output d a).1 (output d a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                  (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape
                  (output d a).1 (output d a).2).preamble)],
        let NT := fixedRootQueriesZk starkModel sys T
        (1 / (Fintype.card (SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SingleZkSpongeQuery sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let d := singleFixedRootZkH sys T k.hidingParams
                CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H
              verifyCompactZkSpongeAccepts P s₀
                (singleZkSpongeOracle sys k.hidingParams CertiFri.P3.DomainSep.saltLen P.bounds.toBounds H)
                (CertiFri.P3.Wire.encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d))
                (output d a).1 (output d a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlainFixedZk starkModel sys T
                  (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                    (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape
                    (output d a).1 (output d a).2).preamble)
              (runWithOracle H (advU (singleFixedRootZkH sys T k.hidingParams
                  CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk P.bounds.toBounds H))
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

/-- info: 'Ix.Cert.Release05.keyOk_to_innerV6_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.keyOk_to_innerV6_checked

/-- info: 'Ix.Cert.Release05.innerV6_keyOk_stdQroFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.innerV6_keyOk_stdQroFull

/-- info: 'Ix.Cert.Release05.innerV6_keyOk_stdQro61_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.innerV6_keyOk_stdQro61_5

/-- info: 'Ix.Cert.Release05.innerV6_keyOk_stdQro61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.innerV6_keyOk_stdQro61

/-- info: 'Ix.Cert.Release05.innerV6_keyOk_stdQro61_5_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.innerV6_keyOk_stdQro61_5_sub_one

/-- info: 'Ix.Cert.Release05.innerV6_keyOk_classical_rom_569' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.innerV6_keyOk_classical_rom_569

/-- info: 'Ix.Cert.Release05.ep1Balanced_checked_stdQroFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ep1Balanced_checked_stdQroFull

/-- info: 'Ix.Cert.Release05.ep1Balanced_checked_stdQro61_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ep1Balanced_checked_stdQro61_5

/-- info: 'Ix.Cert.Release05.ep1Balanced_checked_stdQro61_5_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ep1Balanced_checked_stdQro61_5_sub_one

/-- info: 'Ix.Cert.Release05.ep1Fast_checked_stdQro61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ep1Fast_checked_stdQro61

/-- info: 'Ix.Cert.Release05.ep1Compact_checked_stdQro61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ep1Compact_checked_stdQro61

/-- info: 'Ix.Cert.Release05.ixVm2p23_4096sh_balance_lt_p' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ixVm2p23_4096sh_balance_lt_p

/-- info: 'Ix.Cert.Release05.ixVm2p23_64sh_stdQro64_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ixVm2p23_64sh_stdQro64_uncond

/-- info: 'Ix.Cert.Release05.ixVm2p23_64sh_stdQro64_uncond_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ixVm2p23_64sh_stdQro64_uncond_sub_one

/-- info: 'Ix.Cert.Release05.ixVm2p23_4096sh_stdQro64_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ixVm2p23_4096sh_stdQro64_uncond

/-- info: 'Ix.Cert.Release05.ixVm2p23_4096sh_stdQro64_uncond_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ixVm2p23_4096sh_stdQro64_uncond_sub_one

/-- info: 'Ix.Cert.Release05.ixVmC2p23_4096sh_balance_lt_p' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ixVmC2p23_4096sh_balance_lt_p

/-- info: 'Ix.Cert.Release05.ixVmC2p23_64sh_stdQro64_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ixVmC2p23_64sh_stdQro64_uncond

/-- info: 'Ix.Cert.Release05.ixVmC2p23_64sh_stdQro64_uncond_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ixVmC2p23_64sh_stdQro64_uncond_sub_one

/-- info: 'Ix.Cert.Release05.ixVmC2p23_4096sh_stdQro64_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ixVmC2p23_4096sh_stdQro64_uncond

/-- info: 'Ix.Cert.Release05.ixVmC2p23_4096sh_stdQro64_uncond_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ixVmC2p23_4096sh_stdQro64_uncond_sub_one

/-- info: 'Ix.Cert.Release05.aggr2p22_16sh_stdQro64_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.aggr2p22_16sh_stdQro64_uncond

/-- info: 'Ix.Cert.Release05.rec2p22_1sh_stdQro64_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.rec2p22_1sh_stdQro64_uncond

/-- info: 'Ix.Cert.Release05.ep1V6Hop4_stdQro64_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ep1V6Hop4_stdQro64_uncond

/-- info: 'Ix.Cert.Release05.ep1V6Hop4_stdQro64_uncond_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ep1V6Hop4_stdQro64_uncond_sub_one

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

/-- info: 'CertiFri.Qrom.compInDomain_batchComp_of_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.Qrom.compInDomain_batchComp_of_accepts

/-- info: 'CertiFri.Qrom.stdQro_verifyBatchPinned_concrete_uncond_of_pinPcsStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.Qrom.stdQro_verifyBatchPinned_concrete_uncond_of_pinPcsStep

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorPinned_v6_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorPinned_v6_uncond_checked

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQro61_5_verifyBatchTensorPinned_v6_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQro61_5_verifyBatchTensorPinned_v6_uncond_checked

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQro61_verifyBatchTensorPinned_v6_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQro61_verifyBatchTensorPinned_v6_uncond_checked

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorMultiArityPinned_ep1_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorMultiArityPinned_ep1_uncond_checked

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorMultiArityPinned_ep1Fast_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorMultiArityPinned_ep1Fast_uncond_checked

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorMultiArityPinned_ep1Compact_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorMultiArityPinned_ep1Compact_uncond_checked

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_concrete_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_concrete_uncond_checked

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Fast_concrete_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Fast_concrete_uncond_checked

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Compact_concrete_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Compact_concrete_uncond_checked

/-- info: 'Ix.Cert.Release05.innerV6_keyOk_fixedKeygenBase_stdQroFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.innerV6_keyOk_fixedKeygenBase_stdQroFull

/-- info: 'Ix.Cert.Release05.innerV6_keyOk_fixedKeygenBase_stdQro61_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.innerV6_keyOk_fixedKeygenBase_stdQro61_5

/-- info: 'Ix.Cert.Release05.innerV6_keyOk_fixedKeygenBase_stdQro61_5_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.innerV6_keyOk_fixedKeygenBase_stdQro61_5_sub_one

/-- info: 'Ix.Cert.Release05.ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond

/-- info: 'Ix.Cert.Release05.ixVmC2p23_4096sh_fixedKeygenBase_stdQro64_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.ixVmC2p23_4096sh_fixedKeygenBase_stdQro64_uncond

/-- info: 'Ix.Cert.Release05.outerCompact_imported_stdQroFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.outerCompact_imported_stdQroFull

/-- info: 'Ix.Cert.Release05.outerCompact_noFixed_stdQroFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.outerCompact_noFixed_stdQroFull

/-- info: 'Ix.Cert.Release05.outerCompact_outerKeyCheck_stdQro61_5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.outerCompact_outerKeyCheck_stdQro61_5

/-- info: 'Ix.Cert.Release05.outerCompactZk_imported_stdQroFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.outerCompactZk_imported_stdQroFull

/-- info: 'Ix.Cert.Release05.outerCompactZk_outerZkKeyCheck_stdQro61_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.outerCompactZk_outerZkKeyCheck_stdQro61_5

/-- info: 'Ix.Cert.Release05.outerCompact_outerKeyCheckPinnedVk_stdQroFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.outerCompact_outerKeyCheckPinnedVk_stdQroFull

/-- info: 'Ix.Cert.Release05.outerCompact_outerKeyCheckPinnedVk_stdQro61_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.outerCompact_outerKeyCheckPinnedVk_stdQro61_5

/-- info: 'Ix.Cert.Release05.outerCompactZk_outerZkKeyCheckPinnedVk_stdQroFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.outerCompactZk_outerZkKeyCheckPinnedVk_stdQroFull

/-- info: 'Ix.Cert.Release05.outerCompactZk_outerZkKeyCheckPinnedVk_stdQro61_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Ix.Cert.Release05.outerCompactZk_outerZkKeyCheckPinnedVk_stdQro61_5

/-- info: 'CertiFri.Qrom.stdQro_verifyBatchPinned_fixedKeygenBase_concrete_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.Qrom.stdQro_verifyBatchPinned_fixedKeygenBase_concrete_uncond

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQro61_5_verifyBatchTensorPinned_v6_fixedKeygenBase_keyChecksPinnedImported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQro61_5_verifyBatchTensorPinned_v6_fixedKeygenBase_keyChecksPinnedImported

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_fixedKeygen_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_fixedKeygen_uncond_checked

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQro61_5_verifyCompactSingle_imported_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQro61_5_verifyCompactSingle_imported_checked

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQro61_5_verifyCompactSingle_noFixed_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQro61_5_verifyCompactSingle_noFixed_checked

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQro64_verifySingleMulti_compact400KBBalanced_fixedKeygen_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQro64_verifySingleMulti_compact400KBBalanced_fixedKeygen_uncond

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQro64_verifySingleMulti_compact400KBFast_fixedKeygen_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQro64_verifySingleMulti_compact400KBFast_fixedKeygen_uncond

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQro64_verifySingleMulti_ultraCompact400KBZk_fixedKeygen_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQro64_verifySingleMulti_ultraCompact400KBZk_fixedKeygen_uncond

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQro61_5_verifyCompactZk_imported_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQro61_5_verifyCompactZk_imported_checked

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQro64_verifySingleMultiZk_compact400KBBalanced_fixedKeygen_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQro64_verifySingleMultiZk_compact400KBBalanced_fixedKeygen_uncond

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQro64_verifySingleMultiZk_compact400KBFast_fixedKeygen_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQro64_verifySingleMultiZk_compact400KBFast_fixedKeygen_uncond

/-- info: 'CertiFri.P3.GoldilocksExt3.stdQro64_verifySingleMultiZk_ultraCompact400KBZk_fixedKeygen_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms CertiFri.P3.GoldilocksExt3.stdQro64_verifySingleMultiZk_ultraCompact400KBZk_fixedKeygen_uncond

end AxiomAudit

end Ix.Cert.Release05
