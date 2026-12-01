import Ix.Cert.Compression.EndToEnd
import Ix.Cert.Compression.Bls12381.Audit
import Ix.Cert.Compression.StarkShrinkerAudit
import Ix.Cert.MultiStark.Security128Audit
import CertiFriProofs.Audit128

/-! # 128-Bit Proof-Compression Security Audit (`Ix.Cert.Compression.Security128Audit`)

Mechanically pins (via `#guard_msgs` on `#check` and `#print axioms`) the 128-bit
compression endpoint security profile across the three-endpoint architecture:

1. **Endpoint 1 (`stark128Blake2b512` — Native `Fp^3` `multi-stark` `v6` STARK Shrinker):**
   A profile predicate on literals (`p^3 ≥ 2^191`, 64-byte RFC 7693 `BLAKE2b-512` with true
   512-bit internal state — `255.7b` classical BCS / `170.7b` BHT / `204.8b` CNS / `256b` Grover
   as inequalities about `2 ^ 512`), with zero pairing/SRS assumptions. It is not a soundness
   theorem about the shipped shrinker, post-quantum soundness is not established (no theorem
   considers a quantum adversary), and `FriVerifier.friVerifierCircuit_sound` is a gadget
   lemma over an arbitrary `base` circuit, not a proof about Endpoint 1. Production retains
   32-byte `BLAKE3-256` (`127.71b` classical BCS); retired 48-byte `BLAKE3-XOF48` is excluded
   from the 64-byte profile due to BLAKE3's 256-bit `cv`.
2. **Endpoint 2 (`bls12381Plonk` — BLS12-381 Curve-Only Floor vs. Filecoin `challenge_19` SRS):**
   Exact IETF/EIP-2537 BLS12-381 curve parameters (`|Fq| ≥ 2^380`, `|Fr| ≥ 2^254`,
   non-trivial `G1` cofactor `h1 > 1` and `G2` cofactor `h2 > 1` with **mandatory `G1` and
   `G2` prime-order subgroup checks**). `bls12381Plonk` checks the **curve-only**
   exTNFS/Pollard-`ρ`/subgroup floor (~126–128 bits classical security without a
   large-degree SRS). By contrast, instantiating BLS12-381 KZG/PLONK with the deployed
   Filecoin Phase-1 `challenge_19` SRS (public G1 degree `2^28 - 2`) exposes the exact
   maximal divisor `d_max = 2^6 · 3 · 11 · 125527 = 265113024 ∣ (r - 1)` with
   `r / d_max < 2^227` (~113.44-bit Cheon `q`-SDH security), which is constructively
   **rejected** at 128 bits (`negControl_filecoin_bls12381_cheon_below_128`,
   `negControl_filecoin_bls12381_srs_rejected_128`).
3. **Endpoint 3 (`bn254Plonk` — Retained Pre-Pectra BN254):**
   Constructively **rejected** on the 128-bit profile (`|Fq| < 2^255 < 2^380`,
   ~100-bit classical exTNFS security).

Every theorem pinned here depends strictly on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) — zero `sorry`, zero custom
axioms, zero `native_decide`, zero `bv_decide`.
-/

namespace Ix.Cert.Compression.Security128

open Ix.Cert.Compression
open Ix.Cert.Compression.Foreign
open Ix.Cert.Compression.NativeField
open Ix.Cert.MultiStark.Security128

/-! ## 1. BLS12-381 Curve Constants & Pairing-Curve 128-Bit Floor -/

/-- Absolute value of the BLS12-381 Barreto–Lynn–Scott seed `|u| = 0xd201000000010000`
(`u = -0xd201000000010000`). -/
def bls12381SeedAbs : Nat := 0xd201000000010000

/-- BLS12-381 scalar field prime modulus `r = u^4 - u^2 + 1` (255 bits). -/
def bls12381FrModulus : Nat :=
  0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

/-- BLS12-381 base field prime modulus `q = (u - 1)^2 · r / 3 + u` (381 bits). -/
def bls12381FqModulus : Nat :=
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab

/-- BLS12-381 `G1` cofactor `h1 = (u - 1)^2 / 3` (non-trivial: requires prime-order subgroup check). -/
def bls12381G1Cofactor : Nat :=
  0x396c8c005555e1568c00aaab0000aaab

/-- Exact BLS12-381 `G2` sextic-twist cofactor
`h2 = (u^8 - 4u^7 + 5u^6 - 4u^4 + 6u^3 - 4u^2 - 4u + 13) / 9`
(`#E'(Fq^2) = h2 · r`, IETF `draft-irtf-cfrg-pairing-friendly-curves` / EIP-2537;
non-trivial `h2 > 1`: requires prime-order `G2` subgroup check). -/
def bls12381G2Cofactor : Nat :=
  0x5d543a95414e7f1091d50792876a202cd91de4547085abaa68a205b2e5a7ddfa628f1cb4d9e82ef21537e293a6691ae1616ec6e786f0c70cf1c38e31c7238e5

/-- Algebraic certification of the BLS12-381 constants from the BLS seed `u = -bls12381SeedAbs`:
`r + |u|^2 = |u|^4 + 1`, `3 · h1 = (|u| + 1)^2`, and `q + |u| = h1 · r`. -/
theorem bls12381_curve_identities :
    bls12381FrModulus + bls12381SeedAbs ^ 2 = bls12381SeedAbs ^ 4 + 1 ∧
    3 * bls12381G1Cofactor = (bls12381SeedAbs + 1) ^ 2 ∧
    bls12381FqModulus + bls12381SeedAbs = bls12381G1Cofactor * bls12381FrModulus := by
  unfold bls12381FrModulus bls12381FqModulus bls12381G1Cofactor bls12381SeedAbs
  norm_num

/-- Algebraic certification of the BLS12-381 `G2` cofactor `h2` from the BLS seed
`u = -bls12381SeedAbs`:
`9 · h2 + 4|u|^4 + 6|u|^3 + 4|u|^2 = |u|^8 + 4|u|^7 + 5|u|^6 + 4|u| + 13`
(equivalently `h2 = (u^8 - 4u^7 + 5u^6 - 4u^4 + 6u^3 - 4u^2 - 4u + 13) / 9`),
together with `1 < bls12381G2Cofactor`. -/
theorem bls12381_g2_cofactor_identity :
    9 * bls12381G2Cofactor + 4 * bls12381SeedAbs ^ 4 +
        6 * bls12381SeedAbs ^ 3 + 4 * bls12381SeedAbs ^ 2 =
      bls12381SeedAbs ^ 8 + 4 * bls12381SeedAbs ^ 7 +
        5 * bls12381SeedAbs ^ 6 + 4 * bls12381SeedAbs + 13 ∧
    1 < bls12381G2Cofactor := by
  unfold bls12381G2Cofactor bls12381SeedAbs
  norm_num

/-- Minimum pairing base-field bit floor against exTNFS (`|Fq| ≥ 2^380`), scalar-field
Pollard-`ρ` floor (`|Fr| ≥ 2^254`), and mandatory `G1` / `G2` subgroup membership checks
whenever the corresponding group has non-trivial cofactor (`h1 > 1` or `h2 > 1`).

Note: `PairingCurve128Ok` captures only the **curve-only** exTNFS / Pollard-`ρ` / subgroup
floor (~126–128 bits classical security without a large-degree SRS). Any KZG/PLONK
instantiation with a public Powers-of-Tau SRS must additionally satisfy `SrsCheon128Ok`. -/
structure PairingCurveSpec where
  fqModulus : Nat
  frModulus : Nat
  g1Cofactor : Nat
  enforcesG1SubgroupCheck : Bool
  g2Cofactor : Nat
  enforcesG2SubgroupCheck : Bool
  deriving DecidableEq, Repr

/-- Curve-only 128-bit pairing-curve security envelope predicate (exTNFS base-field floor,
Pollard-`ρ` scalar-field floor, and mandatory `G1` + `G2` prime-order subgroup checks). -/
def PairingCurve128Ok (c : PairingCurveSpec) : Prop :=
  2 ^ 380 ≤ c.fqModulus ∧
  2 ^ 254 ≤ c.frModulus ∧
  (1 < c.g1Cofactor → c.enforcesG1SubgroupCheck = true) ∧
  (1 < c.g2Cofactor → c.enforcesG2SubgroupCheck = true)

/-- Exact maximal divisor `d_max ∣ (bls12381FrModulus - 1)` bounded by the Filecoin
Phase-1 `challenge_19` public maximum `G1` degree `2^28 - 2 = 268_435_454`:
`d_max = 2^6 · 3 · 11 · 125_527 = 265_113_024 ≈ 2^27.982`
(matches `FILECOIN_CHEON_MAX_DIVISOR` in `crates/proof-compression/src/kzg/srs/filecoin.rs`). -/
def filecoinChallenge19MaxDiv : Nat := 265113024

/-- 128-bit Cheon strong-DLP / `q`-SDH floor for a KZG/PLONK Powers-of-Tau SRS over a
scalar field of prime order `frModulus` exposing a divisor `maxDiv ∣ (frModulus - 1)`
bounded by the public SRS degree: Cheon's algorithm recovers the trapdoor `τ` in
`O(√(r / maxDiv) + √maxDiv)` group operations, so 128-bit security requires at least
`√(r / maxDiv) ≥ 2^128`, i.e., `2^256 ≤ frModulus / maxDiv`. -/
def SrsCheon128Ok (frModulus maxDiv : Nat) : Prop :=
  2 ^ 256 ≤ frModulus / maxDiv

/-- Pairing curve + public Powers-of-Tau SRS specification for end-to-end KZG/PLONK
128-bit curve + Cheon `q`-SDH auditing. -/
structure PairingSrsSpec where
  curve : PairingCurveSpec
  srsPublicMaxDeg : Nat
  cheonMaxDiv : Nat
  deriving DecidableEq, Repr

/-- Combined 128-bit pairing-curve + SRS Cheon `q`-SDH security envelope predicate. -/
def PairingSrs128Ok (s : PairingSrsSpec) : Prop :=
  PairingCurve128Ok s.curve ∧ SrsCheon128Ok s.curve.frModulus s.cheonMaxDiv

/-- BLS12-381 curve specification with mandatory `G1` and `G2` prime-order subgroup checks enabled. -/
def bls12381CurveSpec : PairingCurveSpec :=
  { fqModulus := bls12381FqModulus
    frModulus := bls12381FrModulus
    g1Cofactor := bls12381G1Cofactor
    enforcesG1SubgroupCheck := true
    g2Cofactor := bls12381G2Cofactor
    enforcesG2SubgroupCheck := true }

/-- Misconfigured BLS12-381 curve specification omitting the mandatory `G1` subgroup check. -/
def bls12381UncheckedSpec : PairingCurveSpec :=
  { fqModulus := bls12381FqModulus
    frModulus := bls12381FrModulus
    g1Cofactor := bls12381G1Cofactor
    enforcesG1SubgroupCheck := false
    g2Cofactor := bls12381G2Cofactor
    enforcesG2SubgroupCheck := true }

/-- Misconfigured BLS12-381 curve specification omitting the mandatory `G2` subgroup check. -/
def bls12381UncheckedG2Spec : PairingCurveSpec :=
  { fqModulus := bls12381FqModulus
    frModulus := bls12381FrModulus
    g1Cofactor := bls12381G1Cofactor
    enforcesG1SubgroupCheck := true
    g2Cofactor := bls12381G2Cofactor
    enforcesG2SubgroupCheck := false }

/-- Deployed BLS12-381 KZG/PLONK specification with the Filecoin Phase-1 `challenge_19`
Powers-of-Tau SRS (public `G1` degree `2^28 - 2`, Cheon divisor `265113024`). -/
def filecoinBls12381SrsSpec : PairingSrsSpec :=
  { curve := bls12381CurveSpec
    srsPublicMaxDeg := 2 ^ 28 - 2
    cheonMaxDiv := filecoinChallenge19MaxDiv }

/-- Legacy BN254 curve specification (`NativeField.bn254FqModulus`, `Foreign.bn254FrModulus`,
`G1` cofactor `1`, `G2` cofactor `2 · q - r`). -/
def bn254CurveSpec : PairingCurveSpec :=
  { fqModulus := bn254FqModulus
    frModulus := bn254FrModulus
    g1Cofactor := 1
    enforcesG1SubgroupCheck := true
    g2Cofactor := 2 * bn254FqModulus - bn254FrModulus
    enforcesG2SubgroupCheck := true }

/-- Compression endpoints in the three-endpoint architecture. -/
inductive CompressionEndpoint where
  | stark128Blake2b512
  | bls12381Plonk
  | bn254Plonk
  deriving DecidableEq, Repr

/-- 128-bit compression profile predicate across endpoints. -/
def CompressionProfile128Ok : CompressionEndpoint → Prop
  | .stark128Blake2b512 => Security128Profile 3 6 64 v6Ud160Params true
  | .bls12381Plonk => PairingCurve128Ok bls12381CurveSpec
  | .bn254Plonk => PairingCurve128Ok bn254CurveSpec

/-! ## 2. Positive 128-Bit Compression Theorems -/

/-- BLS12-381 clears the 380-bit exTNFS base-field floor (`2^380 ≤ q`), the 254-bit
scalar-field floor (`2^254 ≤ r`), and has non-trivial `G1` cofactor `h1 > 1`. -/
theorem bls12381_field_bounds :
    2 ^ 380 ≤ bls12381FqModulus ∧
    2 ^ 254 ≤ bls12381FrModulus ∧
    1 < bls12381G1Cofactor := by
  refine ⟨?_, ?_, ?_⟩
  · have h380 : (2 : ℕ) ^ 380 = (2 : ℕ) ^ 190 * (2 : ℕ) ^ 190 := by rw [← pow_add]
    have h190 : (2 : ℕ) ^ 190 = 1569275433846670190958947355801916604025588861116008628224 := by
      norm_num
    rw [h380, h190]
    unfold bls12381FqModulus
    norm_num
  · unfold bls12381FrModulus
    norm_num
  · unfold bls12381G1Cofactor
    norm_num

/-- Endpoint 1 (`stark128Blake2b512`) satisfies the 64-byte 128-bit classical compression profile
predicate (not a post-quantum soundness theorem: under Grover search on Fiat–Shamir grinding and
queries, the query-phase bound halves to `(q · (-log₂ θ) + w) / 2`, and no theorem here models a
quantum adversary). -/
theorem stark128Blake2b512_profile_ok :
    CompressionProfile128Ok .stark128Blake2b512 :=
  v6_positive_128_profiles.1

/-- Endpoint 2 (`bls12381Plonk`) satisfies the **curve-only** 128-bit pairing-curve profile
(exTNFS base-field floor `|Fq| ≥ 2^380`, Pollard-`ρ` scalar-field floor `|Fr| ≥ 2^254`,
and mandatory `G1` + `G2` prime-order subgroup checks — ~126–128 bits classical security
without a large-degree SRS).

**SRS caveat:** Instantiating BLS12-381 KZG/PLONK with the Filecoin Phase-1 `challenge_19`
(`2^28 - 2`) SRS drops Cheon `q`-SDH security to ~113.44 bits and is constructively
rejected at 128 bits by `negControl_filecoin_bls12381_cheon_below_128` and
`negControl_filecoin_bls12381_srs_rejected_128`. -/
theorem bls12381Plonk_profile_ok :
    CompressionProfile128Ok .bls12381Plonk := by
  obtain ⟨hfq, hfr, _⟩ := bls12381_field_bounds
  exact ⟨hfq, hfr, fun _ => rfl, fun _ => rfl⟩

/-! ## 3. Constructive Negative Controls (BN254, Unchecked G1/G2 Cofactors & Filecoin Cheon `q`-SDH) -/

/-- Negative control 1: BN254's base field prime `bn254FqModulus` is strictly below `2^255`
and strictly below the `2^380` exTNFS base-field floor (~100-bit classical security). -/
theorem negControl_bn254_fq_below_380 :
    bn254FqModulus < 2 ^ 255 ∧ bn254FqModulus < 2 ^ 380 := by
  have h255 : bn254FqModulus < 2 ^ 255 := by
    unfold bn254FqModulus
    norm_num
  have hpow : (2 : ℕ) ^ 255 ≤ (2 : ℕ) ^ 380 := by
    have hstep : ∀ (a n m : ℕ), 0 < a → n ≤ m → a ^ n ≤ a ^ m :=
      fun _ _ _ ha hnm => Nat.pow_le_pow_right ha hnm
    exact hstep 2 255 380 (by decide) (by decide)
  exact ⟨h255, lt_of_lt_of_le h255 hpow⟩

/-- Negative control 2: BN254 (`bn254Plonk`) is constructively REJECTED on the 128-bit
compression profile (`¬ CompressionProfile128Ok .bn254Plonk`). -/
theorem negControl_bn254_rejected_128 :
    ¬ CompressionProfile128Ok .bn254Plonk := by
  intro h
  exact not_le_of_gt negControl_bn254_fq_below_380.2 h.1

/-- Negative control 3: BLS12-381 WITHOUT the mandatory `G1` prime-order subgroup check
is constructively REJECTED by `PairingCurve128Ok` because `h1 > 1`. -/
theorem negControl_bls12381_missing_subgroup_check_rejected :
    ¬ PairingCurve128Ok bls12381UncheckedSpec := by
  intro h
  have hsub := h.2.2.1 bls12381_field_bounds.2.2
  exact Bool.false_ne_true hsub

/-- Negative control 4: BLS12-381 WITHOUT the mandatory `G2` prime-order subgroup check
is constructively REJECTED by `PairingCurve128Ok` because `h2 > 1`. -/
theorem negControl_bls12381_missing_g2_subgroup_check_rejected :
    ¬ PairingCurve128Ok bls12381UncheckedG2Spec := by
  intro h
  have hsub := h.2.2.2 bls12381_g2_cofactor_identity.2
  exact Bool.false_ne_true hsub

/-- Exact kernel-checked Filecoin Phase-1 `challenge_19` (`2^28 - 2`) Cheon `q`-SDH
divisor facts for BLS12-381:
1. `filecoinChallenge19MaxDiv = 2^6 · 3 · 11 · 125527 = 265113024`,
2. `filecoinChallenge19MaxDiv ≤ 2^28 - 2`,
3. `filecoinChallenge19MaxDiv ∣ (bls12381FrModulus - 1)`, and
4. `bls12381FrModulus / filecoinChallenge19MaxDiv < 2^227`,
   showing `√(r / d_max) < 2^113.5 < 2^128` (~113.44-bit Cheon `q`-SDH security,
   strictly below 128 bits). -/
theorem filecoin_challenge19_cheon_divisor :
    filecoinChallenge19MaxDiv = 2 ^ 6 * 3 * 11 * 125527 ∧
    filecoinChallenge19MaxDiv ≤ 2 ^ 28 - 2 ∧
    filecoinChallenge19MaxDiv ∣ (bls12381FrModulus - 1) ∧
    bls12381FrModulus / filecoinChallenge19MaxDiv < 2 ^ 227 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold filecoinChallenge19MaxDiv
    norm_num
  · unfold filecoinChallenge19MaxDiv
    norm_num
  · refine ⟨197786869856405811581130546450203690625514318378140629645579610226688, ?_⟩
    unfold bls12381FrModulus filecoinChallenge19MaxDiv
    norm_num
  · apply Nat.div_lt_of_lt_mul
    unfold bls12381FrModulus filecoinChallenge19MaxDiv
    norm_num

/-- Negative control 5: BLS12-381 instantiated with the Filecoin `challenge_19` (`2^28 - 2`)
Powers-of-Tau SRS is constructively REJECTED by `SrsCheon128Ok` because
`r / d_max < 2^227 < 2^256` (~113.44-bit Cheon `q`-SDH security, strictly below 128 bits). -/
theorem negControl_filecoin_bls12381_cheon_below_128 :
    ¬ SrsCheon128Ok bls12381FrModulus filecoinChallenge19MaxDiv := by
  intro h
  have hlt : bls12381FrModulus / filecoinChallenge19MaxDiv < 2 ^ 227 :=
    filecoin_challenge19_cheon_divisor.2.2.2
  have hpow : (2 : ℕ) ^ 227 ≤ (2 : ℕ) ^ 256 :=
    Nat.pow_le_pow_right (by decide) (by decide)
  exact not_le_of_gt (lt_of_lt_of_le hlt hpow) h

/-- Negative control 6: The deployed Filecoin `challenge_19` BLS12-381 KZG/PLONK SRS
profile (`filecoinBls12381SrsSpec`) is constructively REJECTED at 128 bits by
`PairingSrs128Ok` (passes the curve-only floor, fails `SrsCheon128Ok` at ~113.44 bits). -/
theorem negControl_filecoin_bls12381_srs_rejected_128 :
    ¬ PairingSrs128Ok filecoinBls12381SrsSpec := by
  intro h
  exact negControl_filecoin_bls12381_cheon_below_128 h.2

end Ix.Cert.Compression.Security128

/-! ## 4. Mechanical `#guard_msgs` Statement & Axiom Pins -/

/-- info: Ix.Cert.Compression.Security128.bls12381_curve_identities : Ix.Cert.Compression.Security128.bls12381FrModulus + Ix.Cert.Compression.Security128.bls12381SeedAbs ^ 2 = Ix.Cert.Compression.Security128.bls12381SeedAbs ^ 4 + 1 ∧ 3 * Ix.Cert.Compression.Security128.bls12381G1Cofactor = (Ix.Cert.Compression.Security128.bls12381SeedAbs + 1) ^ 2 ∧ Ix.Cert.Compression.Security128.bls12381FqModulus + Ix.Cert.Compression.Security128.bls12381SeedAbs = Ix.Cert.Compression.Security128.bls12381G1Cofactor * Ix.Cert.Compression.Security128.bls12381FrModulus -/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Compression.Security128.bls12381_curve_identities

/-- info: Ix.Cert.Compression.Security128.bls12381_field_bounds : 2 ^ 380 ≤ Ix.Cert.Compression.Security128.bls12381FqModulus ∧ 2 ^ 254 ≤ Ix.Cert.Compression.Security128.bls12381FrModulus ∧ 1 < Ix.Cert.Compression.Security128.bls12381G1Cofactor -/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Compression.Security128.bls12381_field_bounds

/-- info: Ix.Cert.Compression.Security128.stark128Blake2b512_profile_ok : Ix.Cert.Compression.Security128.CompressionProfile128Ok Ix.Cert.Compression.Security128.CompressionEndpoint.stark128Blake2b512 -/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Compression.Security128.stark128Blake2b512_profile_ok

/-- info: Ix.Cert.Compression.Security128.bls12381Plonk_profile_ok : Ix.Cert.Compression.Security128.CompressionProfile128Ok Ix.Cert.Compression.Security128.CompressionEndpoint.bls12381Plonk -/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Compression.Security128.bls12381Plonk_profile_ok

/-- info: Ix.Cert.Compression.Security128.negControl_bn254_fq_below_380 : Ix.Cert.Compression.NativeField.bn254FqModulus < 2 ^ 255 ∧ Ix.Cert.Compression.NativeField.bn254FqModulus < 2 ^ 380 -/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Compression.Security128.negControl_bn254_fq_below_380

/-- info: Ix.Cert.Compression.Security128.negControl_bn254_rejected_128 : ¬Ix.Cert.Compression.Security128.CompressionProfile128Ok Ix.Cert.Compression.Security128.CompressionEndpoint.bn254Plonk -/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Compression.Security128.negControl_bn254_rejected_128

/-- info: Ix.Cert.Compression.Security128.negControl_bls12381_missing_subgroup_check_rejected : ¬Ix.Cert.Compression.Security128.PairingCurve128Ok Ix.Cert.Compression.Security128.bls12381UncheckedSpec -/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Compression.Security128.negControl_bls12381_missing_subgroup_check_rejected

/-- info: Ix.Cert.Compression.Security128.bls12381_g2_cofactor_identity : 9 * Ix.Cert.Compression.Security128.bls12381G2Cofactor + 4 * Ix.Cert.Compression.Security128.bls12381SeedAbs ^ 4 + 6 * Ix.Cert.Compression.Security128.bls12381SeedAbs ^ 3 + 4 * Ix.Cert.Compression.Security128.bls12381SeedAbs ^ 2 = Ix.Cert.Compression.Security128.bls12381SeedAbs ^ 8 + 4 * Ix.Cert.Compression.Security128.bls12381SeedAbs ^ 7 + 5 * Ix.Cert.Compression.Security128.bls12381SeedAbs ^ 6 + 4 * Ix.Cert.Compression.Security128.bls12381SeedAbs + 13 ∧ 1 < Ix.Cert.Compression.Security128.bls12381G2Cofactor -/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Compression.Security128.bls12381_g2_cofactor_identity

/-- info: Ix.Cert.Compression.Security128.negControl_bls12381_missing_g2_subgroup_check_rejected : ¬Ix.Cert.Compression.Security128.PairingCurve128Ok Ix.Cert.Compression.Security128.bls12381UncheckedG2Spec -/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Compression.Security128.negControl_bls12381_missing_g2_subgroup_check_rejected

/-- info: Ix.Cert.Compression.Security128.filecoin_challenge19_cheon_divisor : Ix.Cert.Compression.Security128.filecoinChallenge19MaxDiv = 2 ^ 6 * 3 * 11 * 125527 ∧ Ix.Cert.Compression.Security128.filecoinChallenge19MaxDiv ≤ 2 ^ 28 - 2 ∧ Ix.Cert.Compression.Security128.filecoinChallenge19MaxDiv ∣ Ix.Cert.Compression.Security128.bls12381FrModulus - 1 ∧ Ix.Cert.Compression.Security128.bls12381FrModulus / Ix.Cert.Compression.Security128.filecoinChallenge19MaxDiv < 2 ^ 227 -/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Compression.Security128.filecoin_challenge19_cheon_divisor

/-- info: Ix.Cert.Compression.Security128.negControl_filecoin_bls12381_cheon_below_128 : ¬Ix.Cert.Compression.Security128.SrsCheon128Ok Ix.Cert.Compression.Security128.bls12381FrModulus Ix.Cert.Compression.Security128.filecoinChallenge19MaxDiv -/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Compression.Security128.negControl_filecoin_bls12381_cheon_below_128

/-- info: Ix.Cert.Compression.Security128.negControl_filecoin_bls12381_srs_rejected_128 : ¬Ix.Cert.Compression.Security128.PairingSrs128Ok Ix.Cert.Compression.Security128.filecoinBls12381SrsSpec -/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Compression.Security128.negControl_filecoin_bls12381_srs_rejected_128

/-- info: 'Ix.Cert.Compression.Security128.bls12381_curve_identities' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Compression.Security128.bls12381_curve_identities

/-- info: 'Ix.Cert.Compression.Security128.bls12381_field_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Compression.Security128.bls12381_field_bounds

/-- info: 'Ix.Cert.Compression.Security128.stark128Blake2b512_profile_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Compression.Security128.stark128Blake2b512_profile_ok

/-- info: 'Ix.Cert.Compression.Security128.bls12381Plonk_profile_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Compression.Security128.bls12381Plonk_profile_ok

/-- info: 'Ix.Cert.Compression.Security128.negControl_bn254_fq_below_380' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Compression.Security128.negControl_bn254_fq_below_380

/-- info: 'Ix.Cert.Compression.Security128.negControl_bn254_rejected_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Compression.Security128.negControl_bn254_rejected_128

/-- info: 'Ix.Cert.Compression.Security128.negControl_bls12381_missing_subgroup_check_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Compression.Security128.negControl_bls12381_missing_subgroup_check_rejected

/-- info: 'Ix.Cert.Compression.Security128.bls12381_g2_cofactor_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Compression.Security128.bls12381_g2_cofactor_identity

/-- info: 'Ix.Cert.Compression.Security128.negControl_bls12381_missing_g2_subgroup_check_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Compression.Security128.negControl_bls12381_missing_g2_subgroup_check_rejected

/-- info: 'Ix.Cert.Compression.Security128.filecoin_challenge19_cheon_divisor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Compression.Security128.filecoin_challenge19_cheon_divisor

/-- info: 'Ix.Cert.Compression.Security128.negControl_filecoin_bls12381_cheon_below_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Compression.Security128.negControl_filecoin_bls12381_cheon_below_128

/-- info: 'Ix.Cert.Compression.Security128.negControl_filecoin_bls12381_srs_rejected_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Compression.Security128.negControl_filecoin_bls12381_srs_rejected_128

/-- info: 'Ix.Cert.Compression.FriVerifier.friVerifierCircuit_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Compression.FriVerifier.friVerifierCircuit_sound

/-- info: 'Ix.Cert.Compression.OuterRelation.gnark_folded_pairing_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Compression.OuterRelation.gnark_folded_pairing_sound

/-! ## 5. Direct Wiring to Native STARK Shrinker (`v6` / `v6-zk`), BLS12-381 Pipeline & Unconditional `CertiFRI` -/

/-- info: @Ix.Cert.Compression.Bls12381.CurveMsm.bls12381_endoSubgroupCheck_sound : ∀ {P : Ix.Cert.Compression.Bls12381.CurveMsm.bls12381Curve.Point}, Ix.Cert.Compression.Bls12381.CurveMsm.EndoSubgroupChecked P → Ix.Cert.Compression.Bls12381.CurveMsm.InPrimeSubgroup P -/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Compression.Bls12381.CurveMsm.bls12381_endoSubgroupCheck_sound

/-- info: Ix.Cert.Compression.Bls12381.CurveMsm.bls12381_torsionPoint_not_inPrimeSubgroup : ¬Ix.Cert.Compression.Bls12381.CurveMsm.InPrimeSubgroup Ix.Cert.Compression.Bls12381.CurveMsm.bls12381TorsionPoint -/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Compression.Bls12381.CurveMsm.bls12381_torsionPoint_not_inPrimeSubgroup

/-- info: 'Ix.Cert.Compression.StarkShrinker.starkShrinker_v6_sound_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Compression.StarkShrinker.starkShrinker_v6_sound_128

/-- info: 'Ix.Cert.Compression.StarkShrinker.starkShrinker_v6_concrete_prob_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Compression.StarkShrinker.starkShrinker_v6_concrete_prob_128

/-- info: 'Ix.Cert.Compression.StarkShrinkerZk.starkShrinker_v6zk_sound_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Compression.StarkShrinkerZk.starkShrinker_v6zk_sound_128

/-- info: 'Ix.Cert.Compression.Bls12381.EndToEnd.bls12381_compression_pipeline_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Compression.Bls12381.EndToEnd.bls12381_compression_pipeline_sound

/-- info: 'Ix.Cert.Compression.Bls12381.CurveMsm.bls12381_endoSubgroupCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Compression.Bls12381.CurveMsm.bls12381_endoSubgroupCheck_sound

/-- info: 'Ix.Cert.Compression.Bls12381.CurveMsm.bls12381_torsionPoint_not_inPrimeSubgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Compression.Bls12381.CurveMsm.bls12381_torsionPoint_not_inPrimeSubgroup

/-- info: 'Ix.Cert.Compression.Bls12381.OuterRelation.bls12381_gnark_folded_pairing_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Compression.Bls12381.OuterRelation.bls12381_gnark_folded_pairing_sound

/-- info: 'CertiFri.P3.Exec.goldilocksExt3_soundness_sponge_blake2b512_johnson_lb3_78_128_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.Exec.goldilocksExt3_soundness_sponge_blake2b512_johnson_lb3_78_128_unconditional

/-- info: 'CertiFri.P3.Exec.goldilocksExt3_soundness_sponge_blake2b512_johnson_lb4_58_128_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.Exec.goldilocksExt3_soundness_sponge_blake2b512_johnson_lb4_58_128_unconditional

/-- info: 'CertiFri.P3.Exec.goldilocksExt3_v6Zk_soundness_blake2b512_johnson_128_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.Exec.goldilocksExt3_v6Zk_soundness_blake2b512_johnson_128_unconditional
