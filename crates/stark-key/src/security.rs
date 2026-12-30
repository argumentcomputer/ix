//! The query-phase security floor every Aiur verifying key must meet (Protocol v6, Fp^3).
//!
//! Every production key must simultaneously satisfy:
//! - Conjectured ethSTARK query soundness >= `MIN_CONJECTURED_BITS` (220 bits),
//! - Provable unique-decoding (`CertiFRI`) query soundness >= `MIN_PROVABLE_UD_BITS` (80 bits),
//! - Finite-`m` (`m = JOHNSON_M = 16`) Johnson list-decoding query soundness >=
//!   `MIN_JOHNSON_BITS` (128 bits), enabled by the degree-3 cubic trinomial
//!   Goldilocks extension Fp^3 = Fp[X]/(X^3 - X - 1) (~192-bit field),
//! - Explicit per-`log_blowup` minimum query count and PoW cap <= 32 bits.
//!
//! The default Protocol v6 parameters (`log_blowup = 2, num_queries = 128,
//! query_proof_of_work_bits = 20`) give FRI query terms of 142.24 bits
//! finite-`m` Johnson, 106.78 bits UD, and 276 bits conjectured. These are
//! query terms only, not soundness levels (the weakest term decides; the
//! 32-byte digest alone caps the level at about 128 bits), and no
//! machine-checked theorem covers the shipped Rust tensor-batched v6 verifier
//! (`CertiFRI` proves Lean-model FRI/STARK soundness separately).
//!
//! The Lean mirror lives in `Ix/Aiur/Parameters.lean`; a test in the `aiur`
//! crate checks that they agree.

use multi_stark::{
  config::ProofConfig,
  expr::Source,
  system::{System, extension_params},
  types::{CommitmentParameters, FriParameters},
};

/// The least `log_blowup · num_queries + query_proof_of_work_bits` a key may
/// carry.
pub const MIN_CONJECTURED_BITS: usize = 220;

/// Minimum provable unique-decoding (`CertiFRI`) query-phase soundness in bits.
/// Blocks high-blowup / low-query configurations such as `(4, 55, 0)` (50.2
/// bits UD) that pass the conjectured floor while falling well below provable
/// unique-decoding soundness.
pub const MIN_PROVABLE_UD_BITS: usize = 80;

/// Minimum provable unique-decoding query-phase soundness in bits for CertiFRI's
/// proved terminal unpinned `log_blowup = 5` (blowup 32) Endpoint 1 8-ary
/// presets (`68.885b` UD for `fastLb5`, `70.975b` UD for `balancedLb5`,
/// `72.020b` UD for `ultraZkLb5`, all with `>= 138b` finite-`m` Johnson and
/// full `124b` transparent / `123.7b` hiding CertiFRI soundness theorems).
pub const MIN_EP1_LB5_UD_BITS: usize = 68;

/// Minimum Johnson (list-decoding) query-phase soundness in bits, evaluated
/// with finite-`m` (`m = JOHNSON_M`) proximity slack (128-bit Protocol v6 Fp^3 floor).
pub const MIN_JOHNSON_BITS: usize = 128;

/// Finite Johnson list-decoding parameter `m` used to account for the
/// per-query proximity slack `-log2(1 + 1/(2m))` (`Ix/Aiur/FriSecurity.lean`).
pub const JOHNSON_M: usize = 16;

/// Conservative integer upper bound on `1000 · log2(1 + 1/(2 · JOHNSON_M))`
/// (milli-bits lost per FRI query relative to the asymptotic `m -> inf` rate).
pub const JOHNSON_SLACK_MILLIBITS_PER_QUERY: usize = 45; // 1000 * log2(33/32) ≈ 44.394

/// The most proof-of-work bits either grinding phase may require. Beyond
/// this a grind is impractical, so it must not stand in for queries.
pub const MAX_PROOF_OF_WORK_BITS: usize = 32;

/// The rates the Aiur adapter supports: a blowup of 2 to 16.
pub const LOG_BLOWUP_RANGE: std::ops::RangeInclusive<usize> = 1..=4;

/// Extension field degree for the `v6` 128-bit security profile
/// (Goldilocks cubic extension `Fp^3`, `p^3 > 2^191`).
pub const EXTENSION_DEGREE_V6: usize = 3;

/// Protocol version tag for the `v6` `Fp^3` + BLAKE3 `derive_key` profile.
pub const PROTOCOL_VERSION_V6: usize = 6;

/// Stage-1 pinning flag required for production Release 0.5 Protocol `v6` keys
/// (`1` = enabled, pinning stage-1 & active preprocessed columns at `z0` before
/// sampling lookup challenges `beta`, `gamma`).
pub const STAGE_1_PINNING_V6: usize = 1;

/// Extension field degree for the Protocol `v7` / `v7-zk` 128-bit QROM-Q1
/// post-quantum profile (`Goldilocks^5 = Fp[X]/(X^5 - 3)`, `p^5 ≈ 2^320`).
pub const EXTENSION_DEGREE_V7: usize = 5;

/// Minimum caller-supplied entropy seed length in bytes for Protocol `v7-zk`
/// (`F9 02`) and `CertiWHIR` ZK (`F9 05`) leaf-salt / masking derivation
/// (256-bit security floor).
pub const V7_ZK_MIN_SEED_BYTES: usize = 32;

/// Minimum distinct byte values required in the leading 32 bytes of a caller-supplied
/// `zk_seed` to reject degenerate / constant / low-entropy placeholders (e.g. `[0u8; 32]`,
/// `[0x42u8; 32]`, or 2-byte alternating patterns). For a real 32-byte OS CSPRNG draw,
/// having fewer than 4 distinct byte values occurs with probability `< 2^-180`.
pub const V7_ZK_MIN_SEED_DISTINCT_BYTES: usize = 4;

/// Validate a caller-supplied zero-knowledge entropy seed for Protocol `v7-zk`
/// (`F9 02`) or `CertiWHIR` ZK (`F9 05`), rejecting fail-closed:
/// 1. seeds shorter than [`V7_ZK_MIN_SEED_BYTES`] (`32` bytes / 256 bits),
/// 2. all-zero seeds (`[0u8; 32]`),
/// 3. constant/repeated-byte seeds (`[b; 32]`), and
/// 4. degenerate low-diversity seeds with fewer than [`V7_ZK_MIN_SEED_DISTINCT_BYTES`]
///    (`4`) distinct byte values in the leading 32 bytes.
pub fn check_v7_zk_seed(zk_seed: &[u8]) -> Result<(), String> {
  if zk_seed.len() < V7_ZK_MIN_SEED_BYTES {
    return Err(format!(
      "v7-zk seed too short: {} bytes < required minimum {V7_ZK_MIN_SEED_BYTES} bytes (256-bit floor)",
      zk_seed.len()
    ));
  }
  let head = &zk_seed[..V7_ZK_MIN_SEED_BYTES];
  if zk_seed.iter().all(|&b| b == 0) || head.iter().all(|&b| b == 0) {
    return Err(
      "v7-zk seed rejected: all-zero seed is forbidden; supply fresh OS CSPRNG entropy"
        .into(),
    );
  }
  if head.iter().all(|&b| b == head[0]) {
    return Err(format!(
      "v7-zk seed rejected: constant repeated byte 0x{:02x} is forbidden; supply fresh OS CSPRNG entropy",
      head[0]
    ));
  }
  let mut seen = [false; 256];
  let mut distinct = 0usize;
  for &b in head {
    if !seen[usize::from(b)] {
      seen[usize::from(b)] = true;
      distinct += 1;
    }
  }
  if distinct < V7_ZK_MIN_SEED_DISTINCT_BYTES {
    return Err(format!(
      "v7-zk seed rejected: low-diversity seed ({distinct} distinct byte values < minimum {V7_ZK_MIN_SEED_DISTINCT_BYTES}); supply fresh OS CSPRNG entropy"
    ));
  }
  Ok(())
}

/// Protocol version tag for Protocol `v7` (`Goldilocks^5` + RFC 7693
/// `BLAKE2b-512` + chained-absorb/counter-squeeze transcript + Stage-1 pinning).
pub const PROTOCOL_VERSION_V7: usize = 7;

/// Target 128-bit Post-Quantum security floor in unbounded-depth QROM (Model Q1).
pub const MIN_QROM_Q1_PQ_BITS: usize = 128;

/// Minimum round-by-round (RBR) soundness exponent `E_rbr` (bits) required for
/// 128-bit QROM-Q1 security even at conservative CMS19 constants (`C1 = 32, C2 = 128`):
/// `32 * (2^128)^2 * 2^(-261) = 1`, with `(3/4)/2^261` clearing `< 1` strictly.
pub const MIN_V7_RBR_BITS: usize = 261;

/// Canonical Protocol `v7` inner-layer FRI parameters (IxVM, Recursion, Aggregation):
/// `log_blowup = 3`, `num_queries = 187`, `query_proof_of_work_bits = 28`,
/// contractive folding (`max_log_arity ∈ {3, 4}`, default `4`), `log_final_poly_len = 8`,
/// harmonized for `<= 4,096` shards (`+2`-bit multi-target union bound).
pub const V7_INNER_LOG_BLOWUP: usize = 3;
pub const V7_INNER_NUM_QUERIES: usize = 187;
pub const V7_INNER_QUERY_POW_BITS: usize = 28;

/// Canonical Protocol `v7` inner-layer `log_blowup = 4` `CDHZ25` FRI parameters:
/// `log_blowup = 4`, `num_queries = 142`, `query_proof_of_work_bits = 28`,
/// contractive folding (`max_log_arity ∈ {3, 4}`, default `4`), `log_final_poly_len = 8`,
/// harmonized for `<= 4,096` shards (`+2`-bit multi-target union bound).
pub const V7_INNER_LB4_NUM_QUERIES: usize = 142;

/// Canonical Protocol `v7` Endpoint 1 FRI parameters (`--stark-128` / `--stark-128-zk`):
/// `log_blowup = 4`, `num_queries = 136`, `query_proof_of_work_bits = 28`,
/// 8-ary folding (`max_log_arity = 3`), `log_final_poly_len = 8`.
pub const V7_EP1_LOG_BLOWUP: usize = 4;
pub const V7_EP1_NUM_QUERIES: usize = 136;
pub const V7_EP1_QUERY_POW_BITS: usize = 28;
pub const V7_EP1_MAX_LOG_ARITY: usize = 3;
pub const V7_EP1_LOG_FINAL_POLY_LEN: usize = 8;

/// Target provable security floor (in bits) for the `v6` 128-bit profile
/// (both unique-decoding and finite-`m` Johnson list-decoding regimes).
pub const MIN_PROVABLE_SECURITY_BITS_128: usize = 128;

/// Digest width in bytes for the production 128-bit classical `BLAKE3-256`
/// profile (`32` bytes = 256 bits; `127.7` classical BCS collision bits,
/// `85.3` BHT quantum bits).
pub const DIGEST_BYTES_BLAKE3_256: usize = 32;

/// Digest width in bytes for the optional 64-byte RFC 7693 `BLAKE2b-512`
/// hash parameter constant (`64` bytes = 512 bits, 512-bit internal state,
/// 128-byte block; ~256 classical / ~170.7 BHT quantum collision bits on the
/// hash alone — not wired into the shipped BLAKE3-256 prover/verifier, and
/// post-quantum STARK soundness also requires Grover-halved query-phase bounds).
pub const DIGEST_BYTES_BLAKE2B512: usize = 64;

/// Legacy 48-byte (384-bit) BLAKE3 XOF digest width constant, retained solely
/// for `Ix/Aiur/Parameters.lean` mirror test compatibility.
///
/// **Retired for concrete 128-bit post-quantum security:** BLAKE3's 256-bit
/// internal chaining value (`cv`) caps concrete collision resistance at `128`
/// classical / `85.3` BHT quantum bits on every `> 64`-byte input regardless
/// of XOF output length. Use `DIGEST_BYTES_BLAKE2B512` (64 bytes, RFC 7693
/// `BLAKE2b-512`) for concrete 128-bit post-quantum security.
pub const DIGEST_BYTES_XOF48: usize = 48;

/// Conservative integer lower bound on `-1000 · log2((1 + 2^{-log_blowup}) / 2)`
/// (milli-bits of unique-decoding query soundness per FRI query).
/// Note: this is the large-domain rate; per-instance finite-domain CertiFRI
/// `+1` degree-slack (`2δ + ρ + 1/|D| <= 1`) is tracked in `Ix/Aiur/FriSecurity.lean`.
pub const fn ud_millibits_per_query(log_blowup: usize) -> Option<usize> {
  match log_blowup {
    1 => Some(415), // -log2(3/4)   ≈ 0.415037
    2 => Some(678), // -log2(5/8)   ≈ 0.678072
    3 => Some(830), // -log2(9/16)  ≈ 0.830075
    4 => Some(912), // -log2(17/32) ≈ 0.912537
    5 => Some(955), // -log2(33/64) ≈ 0.955606
    _ => None,
  }
}

/// Conservative integer lower bound on
/// `-1000 · log2((1 + 1/(2 · JOHNSON_M)) · 2^{-log_blowup / 2})`
/// (milli-bits of finite-`m` Johnson query soundness per FRI query).
pub const fn johnson_millibits_per_query(log_blowup: usize) -> Option<usize> {
  match log_blowup {
    1 => Some(455), // 500 - 45  (-log2((33/32) * 2^{-1/2}) ≈ 0.455606)
    2 => Some(955), // 1000 - 45 (-log2((33/32) * 2^{-1})   ≈ 0.955606)
    3 => Some(1455), // 1500 - 45 (-log2((33/32) * 2^{-3/2}) ≈ 1.455606)
    4 => Some(1955), // 2000 - 45 (-log2((33/32) * 2^{-2})   ≈ 1.955606)
    5 => Some(2455), // 2500 - 45 (-log2((33/32) * 2^{-5/2}) ≈ 2.455606)
    _ => None,
  }
}

/// Explicit per-`log_blowup` minimum FRI query count guaranteeing that both
/// `MIN_JOHNSON_BITS` (128) and `MIN_PROVABLE_UD_BITS` (80) are attainable
/// with at most `MAX_PROOF_OF_WORK_BITS` (32) query grinding bits.
pub const fn min_queries_for_log_blowup(log_blowup: usize) -> Option<usize> {
  match log_blowup {
    1 => Some(211), // ceil((128 - 32) / 0.455) = 211
    2 => Some(101), // ceil((128 - 32) / 0.955) = 101
    3 => Some(66),  // ceil((128 - 32) / 1.455) = 66
    4 => Some(53),  // ceil((80 - 32) / 0.912) = 53 (Johnson needs 50)
    _ => None,
  }
}

/// Explicit per-`log_blowup` minimum FRI query count guaranteeing that
/// `MIN_PROVABLE_SECURITY_BITS_128` unique-decoding query soundness is
/// attainable with at most `MAX_PROOF_OF_WORK_BITS` query grinding bits
/// (`ceil((128 - 32) * 1000 / ud_millibits_per_query(log_blowup))`).
pub const fn min_queries_for_log_blowup_128_ud(
  log_blowup: usize,
) -> Option<usize> {
  match log_blowup {
    1 => Some(232),
    2 => Some(142),
    3 => Some(116),
    4 => Some(106),
    _ => None,
  }
}

/// Explicit per-`log_blowup` minimum FRI query count guaranteeing that both
/// `MIN_PROVABLE_SECURITY_BITS_128` finite-`m` (`m = 16`) Johnson soundness
/// and `MIN_PROVABLE_UD_BITS` unique-decoding soundness are attainable with at
/// most `MAX_PROOF_OF_WORK_BITS` query grinding bits.
pub const fn min_queries_for_log_blowup_128_johnson(
  log_blowup: usize,
) -> Option<usize> {
  match log_blowup {
    1 => Some(211),
    2 => Some(101),
    3 => Some(66),
    4 => Some(53),
    _ => None,
  }
}

/// Provable unique-decoding query-phase soundness in milli-bits:
/// `1000 · query_pow + ud_millibits_per_query(log_blowup) · num_queries`.
pub const fn provable_ud_millibits(
  commitment: &CommitmentParameters,
  fri: &FriParameters,
) -> Option<usize> {
  let Some(rate) = ud_millibits_per_query(commitment.log_blowup) else {
    return None;
  };
  Some(
    fri
      .num_queries
      .saturating_mul(rate)
      .saturating_add(fri.query_proof_of_work_bits.saturating_mul(1000)),
  )
}

/// Finite-`m` (`m = JOHNSON_M`) Johnson-bound query-phase soundness in milli-bits:
/// `1000 · query_pow + (500 · log_blowup - JOHNSON_SLACK_MILLIBITS_PER_QUERY) · num_queries`.
pub const fn johnson_millibits(
  commitment: &CommitmentParameters,
  fri: &FriParameters,
) -> usize {
  let rate = commitment
    .log_blowup
    .saturating_mul(500)
    .saturating_sub(JOHNSON_SLACK_MILLIBITS_PER_QUERY);
  fri
    .num_queries
    .saturating_mul(rate)
    .saturating_add(fri.query_proof_of_work_bits.saturating_mul(1000))
}

/// Conjectured query-phase soundness in bits (the ethSTARK conjecture).
pub const fn conjectured_bits(
  commitment: &CommitmentParameters,
  fri: &FriParameters,
) -> usize {
  commitment
    .log_blowup
    .saturating_mul(fri.num_queries)
    .saturating_add(fri.query_proof_of_work_bits)
}

/// The FRI shapes a floor check admits besides the query-phase numbers:
/// folding arity up to `2^max_log_arity` and a final polynomial of up to
/// `2^max_log_final_poly_len` coefficients. Every shape requires
/// `cap_height = 0` (single-root commitments), whatever the limits.
///
/// The numeric floors of [`check_with_shape`] count FRI query-phase bits
/// only; they read `log_blowup`, `num_queries` and `query_proof_of_work_bits`
/// and do not depend on the arity or the final-polynomial length. No term
/// for the commit-phase cost of folding by more than two is counted in this
/// check, and no machine-checked theorem covers the shipped Rust verifier
/// binary (`CertiFRI` proves Lean-model binary and multi-arity 2/4/8 FRI/STARK
/// soundness separately).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShapeLimits {
  pub max_log_arity: usize,
  pub max_log_final_poly_len: usize,
}

impl ShapeLimits {
  /// Binary folding, constant final polynomial: the only shape [`check`]
  /// admits (higher-arity shapes require [`check_with_shape`]).
  pub const BINARY: Self = Self { max_log_arity: 1, max_log_final_poly_len: 0 };
}

/// Reject parameters below the floor. Builders call this before they create
/// a key, and the codec calls it before it accepts one. Admits only
/// [`ShapeLimits::BINARY`] with `cap_height = 0`, at the proved inner preset
/// ([`check_proved_preset`]).
pub fn check(
  commitment: &CommitmentParameters,
  fri: &FriParameters,
) -> Result<(), String> {
  check_with_shape(commitment, fri, ShapeLimits::BINARY)
}

/// The inner preset of the pinned soundness theorems: `log_blowup = 2`.
pub const INNER_PRESET_LOG_BLOWUP: usize = 2;
/// The inner preset of the pinned soundness theorems: at least `128` queries.
pub const INNER_PRESET_MIN_QUERIES: usize = 128;
/// The inner preset of the pinned soundness theorems: query proof of work `20`.
pub const INNER_PRESET_QUERY_POW_BITS: usize = 20;

/// Endpoint 1 `balanced` multi-arity FRI preset
/// (`CertiFri.FriParams.compact400KBBalanced`, `L = 8`, `C(8,2) = 28`,
/// `Preset.pinned = true`): `(lb=4, lfp=8, mla=3, q=58, cpow=0, qpow=28)`.
pub const EP1_BALANCED_PRESET: (usize, usize, usize, usize, usize, usize) =
  (4, 8, 3, 58, 0, 28);

/// Endpoint 1 `fast` multi-arity FRI preset
/// (`CertiFri.FriParams.compact400KBFast`, `L = 8`, `Preset.pinned = false`):
/// `(lb=4, lfp=8, mla=3, q=62, cpow=0, qpow=24)`. Proved ONLY for terminal
/// unpinned one-shard hops, never with `stage_1_pinning = true`.
pub const EP1_FAST_PRESET: (usize, usize, usize, usize, usize, usize) =
  (4, 8, 3, 62, 0, 24);

/// Endpoint 1 `ultraZk` multi-arity FRI preset
/// (`CertiFri.FriParams.ultraCompact400KBZk`, `L = 10`, `C(10,2) = 45`,
/// `Preset.pinned = true`): `(lb=4, lfp=8, mla=3, q=55, cpow=0, qpow=30)`.
pub const EP1_ULTRA_ZK_PRESET: (usize, usize, usize, usize, usize, usize) =
  (4, 8, 3, 55, 0, 30);

/// Endpoint 1 `balanced-lb5` multi-arity FRI preset
/// (`CertiFri.FriParams.compact400KBBalancedLb5`, `L = 12`, `Preset.pinned = false`):
/// `(lb=5, lfp=8, mla=3, q=45, cpow=0, qpow=28)`. Terminal unpinned one-shard hops only.
pub const EP1_BALANCED_LB5_PRESET: (usize, usize, usize, usize, usize, usize) =
  (5, 8, 3, 45, 0, 28);

/// Endpoint 1 `fast-lb5` multi-arity FRI preset
/// (`CertiFri.FriParams.compact400KBFastLb5`, `L = 12`, `Preset.pinned = false`):
/// `(lb=5, lfp=8, mla=3, q=47, cpow=0, qpow=24)`. Terminal unpinned one-shard hops only.
pub const EP1_FAST_LB5_PRESET: (usize, usize, usize, usize, usize, usize) =
  (5, 8, 3, 47, 0, 24);

/// Endpoint 1 `compact-lb5` (`ultraZkLb5`) multi-arity FRI preset
/// (`CertiFri.FriParams.ultraCompact400KBZkLb5`, `L = 13`, `Preset.pinned = false`):
/// `(lb=5, lfp=8, mla=3, q=44, cpow=0, qpow=30)`. Terminal unpinned one-shard hops only.
pub const EP1_ULTRA_ZK_LB5_PRESET: (usize, usize, usize, usize, usize, usize) =
  (5, 8, 3, 44, 0, 30);

/// Endpoint 1 presets covered by CertiFRI's **pinned** multi-arity soundness
/// theorems (`CertiFriP3/KeyChecks.lean`, `Preset.pinned = true`), as
/// `(log_blowup, log_final_poly_len, max_log_arity, num_queries,
/// commit_proof_of_work_bits, query_proof_of_work_bits)` with `cap_height = 0`:
/// `compact400KBBalanced` (`L = 8`) and `ultraCompact400KBZk` (`L = 10`).
///
/// Explicitly excludes `compact400KBFast` and all `log_blowup = 5` presets
/// (`Preset.pinned = false`).
pub const EP1_PINNED_PRESETS: [(usize, usize, usize, usize, usize, usize); 2] =
  [EP1_BALANCED_PRESET, EP1_ULTRA_ZK_PRESET];

/// Endpoint 1 presets covered by CertiFRI's **terminal unpinned** one-shard
/// multi-arity soundness theorems (`Aiur.ep1{Balanced,Fast,Compact}{,Lb5}FriParameters`),
/// as `(log_blowup, log_final_poly_len, max_log_arity, num_queries,
/// commit_proof_of_work_bits, query_proof_of_work_bits)` with `cap_height = 0`:
/// `compact400KBBalanced`, `compact400KBFast`, `ultraCompact400KBZk` (`lb = 4`),
/// and `compact400KBBalancedLb5`, `compact400KBFastLb5`, `ultraCompact400KBZkLb5`
/// (`lb = 5`).
pub const EP1_UNPINNED_PRESETS: [(usize, usize, usize, usize, usize, usize);
  6] = [
  EP1_BALANCED_PRESET,
  EP1_FAST_PRESET,
  EP1_ULTRA_ZK_PRESET,
  EP1_BALANCED_LB5_PRESET,
  EP1_FAST_LB5_PRESET,
  EP1_ULTRA_ZK_LB5_PRESET,
];

/// CertiFRI proved Protocol `v6` parameter preset (`CertiFri.Stark.Preset`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProvedPreset {
  /// Binary folding inner preset (`lb=2, lfp=0, mla=1, q>=128, cpow<=32, qpow=20`),
  /// `L = 5`, `Preset.pinned = true`.
  Binary,
  /// Endpoint 1 `balanced` (`4, 8, 3, 58, 0, 28`), `L = 8`, `Preset.pinned = true`.
  Ep1Balanced,
  /// Endpoint 1 `ultraZk` (`4, 8, 3, 55, 0, 30`), `L = 10`, `Preset.pinned = true`.
  Ep1UltraZk,
  /// Endpoint 1 `fast` (`4, 8, 3, 62, 0, 24`), `L = 8`, `Preset.pinned = false`
  /// (terminal unpinned hops only).
  Ep1Fast,
  /// Endpoint 1 `balanced-lb5` (`5, 8, 3, 45, 0, 28`), `L = 12`,
  /// `Preset.pinned = false` (terminal unpinned hops only).
  Ep1BalancedLb5,
  /// Endpoint 1 `ultraZk-lb5` (`5, 8, 3, 44, 0, 30`), `L = 13`,
  /// `Preset.pinned = false` (terminal unpinned hops only).
  Ep1UltraZkLb5,
  /// Endpoint 1 `fast-lb5` (`5, 8, 3, 47, 0, 24`), `L = 12`,
  /// `Preset.pinned = false` (terminal unpinned hops only).
  Ep1FastLb5,
}

impl ProvedPreset {
  /// Johnson list size `L` proved in CertiFRI (`CertiFri.Stark.Preset.listBound`).
  pub const fn list_size(self) -> u128 {
    match self {
      Self::Binary => 5,
      Self::Ep1Balanced | Self::Ep1Fast => 8,
      Self::Ep1UltraZk => 10,
      Self::Ep1BalancedLb5 | Self::Ep1FastLb5 => 12,
      Self::Ep1UltraZkLb5 => 13,
    }
  }

  /// Whether CertiFRI proves pinned soundness for this preset
  /// (`CertiFri.Stark.Preset.pinned`).
  pub const fn supports_pinning(self) -> bool {
    matches!(self, Self::Binary | Self::Ep1Balanced | Self::Ep1UltraZk)
  }
}

/// Match `(commitment, fri)` against CertiFRI's proved Protocol `v6` presets
/// (`CertiFri.Stark.Preset.friOk`, requiring `cap_height = 0`).
pub const fn match_proved_preset(
  commitment: &CommitmentParameters,
  fri: &FriParameters,
) -> Option<ProvedPreset> {
  if commitment.cap_height != 0 {
    return None;
  }
  if fri.max_log_arity == 1 && fri.log_final_poly_len == 0 {
    if commitment.log_blowup == INNER_PRESET_LOG_BLOWUP
      && fri.num_queries >= INNER_PRESET_MIN_QUERIES
      && fri.query_proof_of_work_bits == INNER_PRESET_QUERY_POW_BITS
      && fri.commit_proof_of_work_bits <= MAX_PROOF_OF_WORK_BITS
    {
      return Some(ProvedPreset::Binary);
    }
    return None;
  }
  match (
    commitment.log_blowup,
    fri.log_final_poly_len,
    fri.max_log_arity,
    fri.num_queries,
    fri.commit_proof_of_work_bits,
    fri.query_proof_of_work_bits,
  ) {
    EP1_BALANCED_PRESET => Some(ProvedPreset::Ep1Balanced),
    EP1_ULTRA_ZK_PRESET => Some(ProvedPreset::Ep1UltraZk),
    EP1_FAST_PRESET => Some(ProvedPreset::Ep1Fast),
    EP1_BALANCED_LB5_PRESET => Some(ProvedPreset::Ep1BalancedLb5),
    EP1_ULTRA_ZK_LB5_PRESET => Some(ProvedPreset::Ep1UltraZkLb5),
    EP1_FAST_LB5_PRESET => Some(ProvedPreset::Ep1FastLb5),
    _ => None,
  }
}

/// Accept exactly the parameter sets a soundness theorem covers for the given
/// `stage_1_pinning` mode:
/// - Binary folding inner preset (`log_blowup = 2`, at least 128 queries,
///   query proof of work 20, commit proof of work <= 32; CertiFRI `friOk .binary`,
///   `L = 5`, pinned and unpinned).
/// - When `stage_1_pinning == true`: ONLY [`EP1_PINNED_PRESETS`]
///   (`balanced` `L = 8` and `ultraZk` `L = 10`; rejects `compact400KBFast`
///   because CertiFRI sets `Preset.pinned .fast = false`).
/// - When `stage_1_pinning == false`: [`EP1_UNPINNED_PRESETS`]
///   (`balanced`, `fast`, `ultraZk`, for terminal unpinned one-shard hops).
pub fn check_proved_preset_for_pinning(
  commitment: &CommitmentParameters,
  fri: &FriParameters,
  stage_1_pinning: bool,
) -> Result<(), String> {
  if commitment.cap_height != 0 {
    return Err(format!(
      "unsupported cap_height {}: expected 0",
      commitment.cap_height
    ));
  }
  if fri.max_log_arity == 1 && fri.log_final_poly_len == 0 {
    if commitment.log_blowup == INNER_PRESET_LOG_BLOWUP
      && fri.num_queries >= INNER_PRESET_MIN_QUERIES
      && fri.query_proof_of_work_bits == INNER_PRESET_QUERY_POW_BITS
      && fri.commit_proof_of_work_bits <= MAX_PROOF_OF_WORK_BITS
    {
      return Ok(());
    }
    return Err(format!(
      "parameters below the proved floor, outside the proved preset: \
       log_blowup {}, {} queries, \
       query proof of work {} (the soundness theorems need log_blowup \
       {INNER_PRESET_LOG_BLOWUP}, at least {INNER_PRESET_MIN_QUERIES} queries \
       and query proof of work {INNER_PRESET_QUERY_POW_BITS})",
      commitment.log_blowup, fri.num_queries, fri.query_proof_of_work_bits
    ));
  }
  let actual = (
    commitment.log_blowup,
    fri.log_final_poly_len,
    fri.max_log_arity,
    fri.num_queries,
    fri.commit_proof_of_work_bits,
    fri.query_proof_of_work_bits,
  );
  if stage_1_pinning {
    if EP1_PINNED_PRESETS.contains(&actual) {
      return Ok(());
    }
    return Err(format!(
      "parameters below the proved floor, outside the proved pinned Endpoint 1 \
       presets (stage_1_pinning = true rejects compact400KBFast): {actual:?} \
       is none of {EP1_PINNED_PRESETS:?}"
    ));
  }
  if EP1_UNPINNED_PRESETS.contains(&actual) {
    return Ok(());
  }
  Err(format!(
    "parameters below the proved floor, outside the proved Endpoint 1 \
     presets: {actual:?} is none of \
     {EP1_UNPINNED_PRESETS:?}"
  ))
}

/// Accept parameter sets covered by CertiFRI's **pinned** soundness theorems
/// (`stage_1_pinning = true`: binary inner preset or [`EP1_PINNED_PRESETS`],
/// rejecting `compact400KBFast`).
pub fn check_proved_preset_pinned(
  commitment: &CommitmentParameters,
  fri: &FriParameters,
) -> Result<(), String> {
  check_proved_preset_for_pinning(commitment, fri, true)
}

/// Accept parameter sets covered by CertiFRI's **unpinned** soundness theorems
/// (`stage_1_pinning = false`: binary inner preset or [`EP1_UNPINNED_PRESETS`],
/// for terminal unpinned one-shard hops). Callers with `stage_1_pinning = true`
/// MUST use [`check_proved_preset_pinned`] or [`check_proved_preset_for_pinning`].
pub fn check_proved_preset(
  commitment: &CommitmentParameters,
  fri: &FriParameters,
) -> Result<(), String> {
  check_proved_preset_for_pinning(commitment, fri, false)
}

/// [`check`] for a caller that admits the FRI shapes of `shape` under explicit
/// `stage_1_pinning`: the heuristic floor ([`check_floor_with_shape`]) and the
/// proved presets for that pinning mode ([`check_proved_preset_for_pinning`]).
pub fn check_with_shape_for_pinning(
  commitment: &CommitmentParameters,
  fri: &FriParameters,
  shape: ShapeLimits,
  stage_1_pinning: bool,
) -> Result<(), String> {
  if !stage_1_pinning
    && commitment.log_blowup == 5
    && matches!(
      match_proved_preset(commitment, fri),
      Some(
        ProvedPreset::Ep1BalancedLb5
          | ProvedPreset::Ep1UltraZkLb5
          | ProvedPreset::Ep1FastLb5
      )
    )
  {
    if fri.log_final_poly_len > shape.max_log_final_poly_len {
      return Err(format!(
        "unsupported log_final_poly_len {}: expected at most {}",
        fri.log_final_poly_len, shape.max_log_final_poly_len
      ));
    }
    if !(1..=shape.max_log_arity).contains(&fri.max_log_arity) {
      return Err(format!(
        "unsupported max_log_arity {}: expected 1..={}",
        fri.max_log_arity, shape.max_log_arity
      ));
    }
    let bits = conjectured_bits(commitment, fri);
    if bits < MIN_CONJECTURED_BITS {
      return Err(format!(
        "FRI parameters below the security floor: {bits} conjectured bits < {MIN_CONJECTURED_BITS}"
      ));
    }
    let ud_mb = provable_ud_millibits(commitment, fri).ok_or_else(|| {
      format!("unsupported log_blowup {}", commitment.log_blowup)
    })?;
    if ud_mb < MIN_EP1_LB5_UD_BITS * 1000 {
      return Err(format!(
        "FRI parameters below the lb=5 UD floor: {}.{:03} < {MIN_EP1_LB5_UD_BITS}.000",
        ud_mb / 1000,
        ud_mb % 1000
      ));
    }
    let johnson_mb = johnson_millibits(commitment, fri);
    if johnson_mb < MIN_JOHNSON_BITS * 1000 {
      return Err(format!(
        "FRI parameters below the Johnson floor: {}.{:03} < {MIN_JOHNSON_BITS}.000",
        johnson_mb / 1000,
        johnson_mb % 1000
      ));
    }
    return Ok(());
  }
  check_floor_with_shape(commitment, fri, shape)?;
  check_proved_preset_for_pinning(commitment, fri, stage_1_pinning)
}

/// [`check_with_shape_for_pinning`] with `stage_1_pinning = true`
/// (rejecting `compact400KBFast` and admitting only [`EP1_PINNED_PRESETS`] for
/// multi-arity keys).
pub fn check_with_shape_pinned(
  commitment: &CommitmentParameters,
  fri: &FriParameters,
  shape: ShapeLimits,
) -> Result<(), String> {
  check_with_shape_for_pinning(commitment, fri, shape, true)
}

/// [`check`] for a terminal **unpinned** caller (`stage_1_pinning = false`)
/// that admits the FRI shapes of `shape`: the heuristic floor
/// ([`check_floor_with_shape`]) and the unpinned proved presets
/// ([`check_proved_preset`]). Callers with `stage_1_pinning = true` MUST use
/// [`check_with_shape_pinned`] or [`check_with_shape_for_pinning`].
pub fn check_with_shape(
  commitment: &CommitmentParameters,
  fri: &FriParameters,
  shape: ShapeLimits,
) -> Result<(), String> {
  check_with_shape_for_pinning(commitment, fri, shape, false)
}

/// The heuristic floor of [`check`] alone, the mirror of Lean's
/// `Aiur.meetsSecurityFloor` (`aiur`'s `lean_mirror_matches` compares the two);
/// it admits parameter sets no soundness theorem covers.
pub fn check_floor(
  commitment: &CommitmentParameters,
  fri: &FriParameters,
) -> Result<(), String> {
  check_floor_with_shape(commitment, fri, ShapeLimits::BINARY)
}

/// The heuristic floor for a caller that admits the FRI shapes of `shape`: the
/// structural limits and the numeric floors are evaluated on the real
/// parameter values, never on substitutes. `cap_height` must be 0.
pub fn check_floor_with_shape(
  commitment: &CommitmentParameters,
  fri: &FriParameters,
  shape: ShapeLimits,
) -> Result<(), String> {
  if commitment.cap_height != 0 {
    return Err(format!(
      "unsupported cap_height {}: expected 0",
      commitment.cap_height
    ));
  }
  if fri.log_final_poly_len > shape.max_log_final_poly_len {
    return Err(if shape.max_log_final_poly_len == 0 {
      format!(
        "unsupported log_final_poly_len {}: expected 0",
        fri.log_final_poly_len
      )
    } else {
      format!(
        "unsupported log_final_poly_len {}: expected at most {}",
        fri.log_final_poly_len, shape.max_log_final_poly_len
      )
    });
  }
  if !(1..=shape.max_log_arity).contains(&fri.max_log_arity) {
    return Err(if shape.max_log_arity == 1 {
      format!("unsupported max_log_arity {}: expected 1", fri.max_log_arity)
    } else {
      format!(
        "unsupported max_log_arity {}: expected 1..={}",
        fri.max_log_arity, shape.max_log_arity
      )
    });
  }
  if !LOG_BLOWUP_RANGE.contains(&commitment.log_blowup) {
    return Err(format!(
      "log_blowup {} is outside {LOG_BLOWUP_RANGE:?}",
      commitment.log_blowup
    ));
  }
  if fri.num_queries == 0 {
    return Err("FRI needs at least one query".into());
  }
  for (phase, bits) in [
    ("commit", fri.commit_proof_of_work_bits),
    ("query", fri.query_proof_of_work_bits),
  ] {
    if bits > MAX_PROOF_OF_WORK_BITS {
      return Err(format!(
        "{phase} proof of work of {bits} bits exceeds {MAX_PROOF_OF_WORK_BITS}"
      ));
    }
  }
  let min_q =
    min_queries_for_log_blowup(commitment.log_blowup).ok_or_else(|| {
      format!("unsupported log_blowup {}", commitment.log_blowup)
    })?;
  if fri.num_queries < min_q {
    return Err(format!(
      "FRI parameters below the query floor for log_blowup {}: {} queries < minimum {min_q}",
      commitment.log_blowup, fri.num_queries
    ));
  }
  let bits = conjectured_bits(commitment, fri);
  if bits < MIN_CONJECTURED_BITS {
    return Err(format!(
      "FRI parameters below the security floor: log_blowup {} x {} queries + \
       {} query proof-of-work bits = {bits} conjectured bits, at least \
       {MIN_CONJECTURED_BITS} required",
      commitment.log_blowup, fri.num_queries, fri.query_proof_of_work_bits
    ));
  }
  let ud_mb = provable_ud_millibits(commitment, fri).ok_or_else(|| {
    format!("unsupported log_blowup {}", commitment.log_blowup)
  })?;
  if ud_mb < MIN_PROVABLE_UD_BITS * 1000 {
    return Err(format!(
      "FRI parameters below the provable unique-decoding security floor: \
       log_blowup {}, {} queries, {} query PoW gives {}.{:03} UD bits, \
       at least {MIN_PROVABLE_UD_BITS}.000 required",
      commitment.log_blowup,
      fri.num_queries,
      fri.query_proof_of_work_bits,
      ud_mb / 1000,
      ud_mb % 1000
    ));
  }
  let johnson_mb = johnson_millibits(commitment, fri);
  if johnson_mb < MIN_JOHNSON_BITS * 1000 {
    return Err(format!(
      "FRI parameters below the Johnson query-phase security floor: \
       log_blowup {}, {} queries, {} query PoW gives {}.{:03} Johnson bits, \
       at least {MIN_JOHNSON_BITS}.000 required",
      commitment.log_blowup,
      fri.num_queries,
      fri.query_proof_of_work_bits,
      johnson_mb / 1000,
      johnson_mb % 1000
    ));
  }
  Ok(())
}

/// The rule for a batch of `shards` shards under a key **without** stage-1
/// pinning (`ProofConfig::stage_1_pinning`) with these `circuits`: exactly one
/// shard, unless the parameters reach `MIN_PROVABLE_SECURITY_BITS_128`
/// unique-decoding query bits and the key's two lookup rounds hold at
/// `MAX_BATCH_SHARDS` shards with list size `1`
/// ([`crate::admission::unpinned_lookup_rounds_ok`]).
///
/// Beyond the unique-decoding radius a committed stage-1 matrix may lie close
/// to several codewords, and the shards of a batch fork after the lookup
/// challenges `β`, `γ`. Without pinning a prover can choose, shard by shard
/// and after `β`, `γ`, which codeword each shard follows and solve the one
/// balance equation of the batch as a subset sum (CertiFRI
/// `docs/multi-circuit-johnson-balance.md`). With one shard the stage-1
/// Johnson ball of the whole batch is one list, and CertiFRI proves the
/// unpinned batch sound (`soundness_verifyBatchTensorPrunedSpongeJ1_v6_569`,
/// `B.shards = 1`). Within the unique-decoding radius the codeword is unique,
/// so the list size is `1`, and the `β`, `γ` rounds of `Admissible.numericOk`
/// at that list size and the full Aiur bounds cover any number of shards. A
/// pinned key needs no such rule: its batches are bounded by the row budgets
/// instead ([`crate::admission::check_row_budget`]).
///
/// The in-circuit verifier (`StarkVerifier::assert_unpinned_shards`) and the
/// Lean verifier (`Ix.Cert.MultiStark.unpinnedShardsOk`) enforce the same
/// rule.
pub fn check_unpinned_batch<F: multi_stark::traits::Field>(
  circuits: &[multi_stark::system::Circuit<F>],
  commitment: &CommitmentParameters,
  fri: &FriParameters,
  shards: usize,
) -> Result<(), String> {
  if shards <= 1 {
    return Ok(());
  }
  let ud_mb = provable_ud_millibits(commitment, fri).ok_or_else(|| {
    format!("unsupported log_blowup {}", commitment.log_blowup)
  })?;
  if ud_mb < MIN_PROVABLE_SECURITY_BITS_128 * 1000 {
    return Err(format!(
      "batch of {shards} shards under a key without stage-1 pinning: \
       log_blowup {}, {} queries, {} query PoW gives {}.{:03} UD bits, below \
       the {MIN_PROVABLE_SECURITY_BITS_128}-bit floor that admits more than \
       one unpinned shard",
      commitment.log_blowup,
      fri.num_queries,
      fri.query_proof_of_work_bits,
      ud_mb / 1000,
      ud_mb % 1000
    ));
  }
  if !crate::admission::unpinned_lookup_rounds_ok(
    circuits,
    commitment.log_blowup,
  ) {
    return Err(format!(
      "batch of {shards} shards under a key without stage-1 pinning: the \
       key's lookup rounds exceed the round budget at {} shards",
      crate::admission::MAX_BATCH_SHARDS
    ));
  }
  Ok(())
}

/// Reject parameters below the `v6` 128-bit provable unique-decoding security
/// profile (`Fp^3`, protocol version `>= 6`, `>= 128.000` UD query bits).
pub fn check_128_ud(
  extension_degree: usize,
  protocol_version: usize,
  commitment: &CommitmentParameters,
  fri: &FriParameters,
) -> Result<(), String> {
  if extension_degree < EXTENSION_DEGREE_V6 {
    return Err(format!(
      "extension_degree {extension_degree} below 128-bit v6 floor \
       {EXTENSION_DEGREE_V6} (Goldilocks Fp^2 has < 128 bits of field entropy)"
    ));
  }
  if protocol_version < PROTOCOL_VERSION_V6 {
    return Err(format!(
      "protocol_version {protocol_version} below 128-bit v6 floor \
       {PROTOCOL_VERSION_V6}"
    ));
  }
  check_floor(commitment, fri)?;
  let min_q = min_queries_for_log_blowup_128_ud(commitment.log_blowup)
    .ok_or_else(|| {
      format!("unsupported log_blowup {}", commitment.log_blowup)
    })?;
  if fri.num_queries < min_q {
    return Err(format!(
      "FRI parameters below the 128-bit UD query floor for log_blowup {}: \
       {} queries < minimum {min_q}",
      commitment.log_blowup, fri.num_queries
    ));
  }
  let ud_mb = provable_ud_millibits(commitment, fri).ok_or_else(|| {
    format!("unsupported log_blowup {}", commitment.log_blowup)
  })?;
  if ud_mb < MIN_PROVABLE_SECURITY_BITS_128 * 1000 {
    return Err(format!(
      "FRI parameters below the 128-bit provable unique-decoding floor: \
       log_blowup {}, {} queries, {} query PoW gives {}.{:03} UD bits, \
       at least {MIN_PROVABLE_SECURITY_BITS_128}.000 required",
      commitment.log_blowup,
      fri.num_queries,
      fri.query_proof_of_work_bits,
      ud_mb / 1000,
      ud_mb % 1000
    ));
  }
  Ok(())
}

/// Reject parameters below the `v6` 128-bit finite-`m` Johnson list-decoding
/// security profile (`Fp^3`, protocol version `>= 6`, `>= 128.000` Johnson
/// query bits and `>= 80.000` UD query bits).
pub fn check_128_johnson(
  extension_degree: usize,
  protocol_version: usize,
  commitment: &CommitmentParameters,
  fri: &FriParameters,
) -> Result<(), String> {
  if extension_degree < EXTENSION_DEGREE_V6 {
    return Err(format!(
      "extension_degree {extension_degree} below 128-bit v6 floor \
       {EXTENSION_DEGREE_V6} (Goldilocks Fp^2 has < 128 bits of field entropy)"
    ));
  }
  if protocol_version < PROTOCOL_VERSION_V6 {
    return Err(format!(
      "protocol_version {protocol_version} below 128-bit v6 floor \
       {PROTOCOL_VERSION_V6}"
    ));
  }
  check_floor(commitment, fri)?;
  let min_q = min_queries_for_log_blowup_128_johnson(commitment.log_blowup)
    .ok_or_else(|| {
      format!("unsupported log_blowup {}", commitment.log_blowup)
    })?;
  if fri.num_queries < min_q {
    return Err(format!(
      "FRI parameters below the 128-bit Johnson query floor for \
       log_blowup {}: {} queries < minimum {min_q}",
      commitment.log_blowup, fri.num_queries
    ));
  }
  let johnson_mb = johnson_millibits(commitment, fri);
  if johnson_mb < MIN_PROVABLE_SECURITY_BITS_128 * 1000 {
    return Err(format!(
      "FRI parameters below the 128-bit Johnson query-phase security floor: \
       log_blowup {}, {} queries, {} query PoW gives {}.{:03} Johnson bits, \
       at least {MIN_PROVABLE_SECURITY_BITS_128}.000 required",
      commitment.log_blowup,
      fri.num_queries,
      fri.query_proof_of_work_bits,
      johnson_mb / 1000,
      johnson_mb % 1000
    ));
  }
  Ok(())
}

/// Explicit per-`log_blowup` minimum FRI query count for CertiFRI's proved
/// Protocol `v7` / `v7-zk` 128-bit QROM-Q1 `CDHZ25` presets (`query_pow = 28`):
/// - `log_blowup = 3` (inner binary, `<= 4,096` shards): `187` queries,
/// - `log_blowup = 4` (Endpoint 1 8-ary, 1-shard): `136` queries (inner binary `lb = 4`, `<= 4,096` shards: `142`).
pub const fn min_queries_for_log_blowup_v7_pq(
  log_blowup: usize,
) -> Option<usize> {
  match log_blowup {
    V7_INNER_LOG_BLOWUP => Some(V7_INNER_NUM_QUERIES),
    V7_EP1_LOG_BLOWUP => Some(V7_EP1_NUM_QUERIES),
    _ => None,
  }
}

/// Proved QROM-Q1 linear tensor-PCS budget `(kCol + kOpen) * 2^logMaxHeight`
/// for Protocol `v7` / `v7-zk` inner (`log_blowup = 3`, `<= 2^33`), matching
/// `CertiFri.P3.GoldilocksExt5.rbrSound_pcsTensor_johnson_v7_inner_full`.
pub const V7_INNER_LINEAR_TENSOR_CAP: u128 = 1u128 << 33;

/// Proved QROM-Q1 linear tensor-PCS budget `(kCol + kOpen) * 2^logMaxHeight`
/// for Protocol `v7` / `v7-zk` Endpoint 1 (`log_blowup = 4`, `<= 2^32`),
/// matching `CertiFri.P3.GoldilocksExt5.rbrSound_pcsTensorMulti_v7_ep1_of_budget`.
pub const V7_EP1_LINEAR_TENSOR_CAP: u128 = 1u128 << 32;

/// Sharp QROM-Q1 `max_log_degree` cap for Protocol `v7` / `v7-zk` at full
/// tensor challenge cap `kCol + kOpen <= 32`:
/// - `log_blowup == 3` (inner): `25` transparent, `24` ZK (`logMaxHeight <= 28`),
/// - `log_blowup == 4` (EP1): `23` transparent, `22` ZK (`logMaxHeight <= 27`).
#[inline]
pub const fn v7_max_log_degree(
  log_blowup: usize,
  is_zk: bool,
) -> Option<usize> {
  match (log_blowup, is_zk) {
    (V7_INNER_LOG_BLOWUP, false) => Some(25),
    (V7_INNER_LOG_BLOWUP, true) => Some(24),
    (V7_EP1_LOG_BLOWUP, false) => Some(23),
    (V7_EP1_LOG_BLOWUP, true) => Some(22),
    _ => None,
  }
}

/// Sharp QROM-Q1 linear tensor-PCS budget `(kCol + kOpen) * 2^logMaxHeight`
/// for Protocol `v7` / `v7-zk` (`2^33` inner `lb=3`, `2^32` EP1 `lb=4`).
#[inline]
pub const fn v7_linear_tensor_cap(log_blowup: usize) -> Option<u128> {
  match log_blowup {
    V7_INNER_LOG_BLOWUP => Some(V7_INNER_LINEAR_TENSOR_CAP),
    V7_EP1_LOG_BLOWUP => Some(V7_EP1_LINEAR_TENSOR_CAP),
    _ => None,
  }
}

/// Accept exactly CertiFRI's proved contractive Protocol `v7` / `v7-zk` 128-bit
/// QROM-Q1 `CDHZ25` parameter presets (matching `Ix.Cert.V7.meetsCdhz25Floor`
/// 1:1 and rejecting retired non-contractive binary `max_log_arity = 1` fail-closed):
/// - **Inner (`log_blowup = 3`, `<= 4,096` shards):** `cap_height = 0`,
///   `log_final_poly_len = 8`, `max_log_arity in {3, 4}`, `num_queries >= 187`,
///   `commit_proof_of_work_bits = 0`, `query_proof_of_work_bits = 28`.
/// - **Inner (`log_blowup = 4`, `<= 4,096` shards):** `cap_height = 0`,
///   `log_final_poly_len = 8`, `max_log_arity in {3, 4}`, `num_queries >= 142`,
///   `commit_proof_of_work_bits = 0`, `query_proof_of_work_bits = 28`.
/// - **Endpoint 1 (`log_blowup = 4`, 1-shard):** `cap_height = 0`,
///   `log_final_poly_len = 8`, `max_log_arity = 3`, `num_queries = 136`,
///   `commit_proof_of_work_bits = 0`, `query_proof_of_work_bits = 28`.
pub fn check_v7_proved_preset(
  commitment: &CommitmentParameters,
  fri: &FriParameters,
) -> Result<(), String> {
  if commitment.cap_height != 0 {
    return Err(format!(
      "unsupported v7 cap_height {}: expected 0",
      commitment.cap_height
    ));
  }
  match commitment.log_blowup {
    V7_INNER_LOG_BLOWUP => {
      let valid_shape = matches!(fri.max_log_arity, 3 | 4)
        && fri.log_final_poly_len == V7_EP1_LOG_FINAL_POLY_LEN;
      if valid_shape
        && fri.num_queries >= V7_INNER_NUM_QUERIES
        && fri.commit_proof_of_work_bits == 0
        && fri.query_proof_of_work_bits == V7_INNER_QUERY_POW_BITS
      {
        return Ok(());
      }
      Err(format!(
        "Protocol v7 inner parameters outside proved preset (lb={V7_INNER_LOG_BLOWUP}; legacy binary mla=1 retired): \
         got (lfp={}, mla={}, q={}, cpow={}, qpow={}), expected \
         (lfp={V7_EP1_LOG_FINAL_POLY_LEN}, mla in 3..=4, q>={V7_INNER_NUM_QUERIES}, cpow=0, qpow={V7_INNER_QUERY_POW_BITS})",
        fri.log_final_poly_len,
        fri.max_log_arity,
        fri.num_queries,
        fri.commit_proof_of_work_bits,
        fri.query_proof_of_work_bits
      ))
    },
    V7_EP1_LOG_BLOWUP => {
      let valid_lb4_inner = matches!(fri.max_log_arity, 3 | 4)
        && fri.log_final_poly_len == V7_EP1_LOG_FINAL_POLY_LEN;
      if valid_lb4_inner
        && fri.num_queries >= V7_INNER_LB4_NUM_QUERIES
        && fri.commit_proof_of_work_bits == 0
        && fri.query_proof_of_work_bits == V7_INNER_QUERY_POW_BITS
      {
        return Ok(());
      }
      if fri.max_log_arity == V7_EP1_MAX_LOG_ARITY
        && fri.log_final_poly_len == V7_EP1_LOG_FINAL_POLY_LEN
        && fri.num_queries == V7_EP1_NUM_QUERIES
        && fri.commit_proof_of_work_bits == 0
        && fri.query_proof_of_work_bits == V7_EP1_QUERY_POW_BITS
      {
        return Ok(());
      }
      Err(format!(
        "Protocol v7 lb={V7_EP1_LOG_BLOWUP} parameters outside proved CDHZ25 presets (legacy binary mla=1 retired): \
         got (lfp={}, mla={}, q={}, cpow={}, qpow={}), expected inner \
         (lfp={V7_EP1_LOG_FINAL_POLY_LEN}, mla in 3..=4, q>={V7_INNER_LB4_NUM_QUERIES}, cpow=0, qpow={V7_INNER_QUERY_POW_BITS}) \
         or EP1 (lfp={V7_EP1_LOG_FINAL_POLY_LEN}, mla={V7_EP1_MAX_LOG_ARITY}, q={V7_EP1_NUM_QUERIES}, cpow=0, qpow={V7_EP1_QUERY_POW_BITS})",
        fri.log_final_poly_len,
        fri.max_log_arity,
        fri.num_queries,
        fri.commit_proof_of_work_bits,
        fri.query_proof_of_work_bits
      ))
    },
    other => Err(format!(
      "unsupported v7 PQ log_blowup {other}: expected {V7_INNER_LOG_BLOWUP} (inner) or {V7_EP1_LOG_BLOWUP} (inner/EP1)"
    )),
  }
}

/// Reject parameters outside the Protocol `v7` / `v7-zk` 128-bit QROM-Q1
/// post-quantum security floor:
/// - `extension_degree == 5` (`Goldilocks^5`, ~320-bit field; strict `P1-2.3` parity),
/// - `protocol_version >= 7`,
/// - `digest_bytes >= 64` (512-bit RFC 7693 `BLAKE2b-512` state),
/// - `stage_1_pinning == true` (multi-shard Johnson-regime LogUp balance),
/// - caller [`ShapeLimits`] and [`check_v7_proved_preset`] (CertiFRI's exact
///   proved `v7` inner / EP1 presets clearing `(3/4)/2^261` RBR soundness).
pub fn check_v7_pq_128(
  extension_degree: usize,
  protocol_version: usize,
  digest_bytes: usize,
  stage_1_pinning: bool,
  commitment: &CommitmentParameters,
  fri: &FriParameters,
  shape: ShapeLimits,
) -> Result<(), String> {
  if extension_degree != EXTENSION_DEGREE_V7 {
    return Err(format!(
      "unsupported Protocol v7 extension_degree {extension_degree}: expected exact \
       {EXTENSION_DEGREE_V7} (Goldilocks^5)"
    ));
  }
  if protocol_version < PROTOCOL_VERSION_V7 {
    return Err(format!(
      "protocol_version {protocol_version} below Protocol v7 floor \
       {PROTOCOL_VERSION_V7}"
    ));
  }
  if digest_bytes < DIGEST_BYTES_BLAKE2B512 {
    return Err(format!(
      "digest_bytes {digest_bytes} below Protocol v7 512-bit BLAKE2b floor \
       {DIGEST_BYTES_BLAKE2B512}"
    ));
  }
  if !stage_1_pinning {
    return Err(
      "Protocol v7 128-bit PQ profile requires stage_1_pinning = true".into(),
    );
  }
  // Enforce caller shape limits, cap_height = 0, and base structural/numeric floors.
  check_floor_with_shape(commitment, fri, shape)?;
  // Gate to CertiFRI's proved Protocol v7 QROM-Q1 presets (rejecting heuristic
  // off-preset query/arity/final-poly combinations).
  check_v7_proved_preset(commitment, fri)
}

/// Minimum admissible `log2(trace_height)` for Protocol `v6-zk` under
/// `2^max_log_arity`-ary FRI folding.
///
/// In 2x odd-coset blinding (`T(X) = T_0(X) + Z_H(X) b(X)` with `deg(b) < N`),
/// each of the `num_queries` FRI queries opens a `2^max_log_arity`-element
/// folding coset while OOD openings at `(zeta, zeta * g)` impose `2 * ext_degree`
/// base-field equations on `b`. Enforcing
/// `N >= ((num_queries << max_log_arity) + 2 * ext_degree).next_power_of_two()`
/// guarantees `logN >= 9` for 8-ary `ultraCompact400KBZk` (`Q = 55, d = 3`,
/// matching CertiFRI's `goldilocksExt3_ultraCompact400KBZk_hvzk_logN9`).
#[inline]
pub const fn min_zk_log_degree_for_arity(
  num_queries: usize,
  ext_degree: usize,
  max_log_arity: usize,
) -> usize {
  let min_rows =
    ((num_queries << max_log_arity) + 2 * ext_degree).next_power_of_two();
  min_rows.trailing_zeros() as usize
}

/// Number of independent extension-field challenges sampled for tensor batching
/// over `count` items: `0` if `count <= 1`, else `ceil(log2(count))`.
/// Matches `CertiFri.Fri.tensorNumChallenges` and `multi-stark`'s
/// `tensor_num_challenges`.
#[inline]
pub const fn tensor_num_challenges(count: usize) -> usize {
  if count <= 1 { 0 } else { (count - 1).ilog2() as usize + 1 }
}

/// Proved Tier-2 tensor-challenge cap: `kCol + kOpen <= 32`.
///
/// CertiFRI proves `BatchedLineListCA` from `CurveListCA` with no extra
/// assumption (`TensorMCA.lean`, `batchedLineListCA_of_curveListCA`). That gives
/// tensor Johnson soundness that is linear in `kCol + kOpen`, so the old
/// exponential `2^(kCol + kOpen)` volume hypothesis is gone. The full-Goldilocks
/// theorems (`*_full`) hold for every shape with `kCol + kOpen <= 32` and
/// `logMaxHeight <= 32`. This matches CertiFRI's `tensorCapOk` and
/// `multi-stark`'s `tensor_shape_within_tier2_cap`.
pub const PROVED_TENSOR_CHALLENGE_CAP: usize = 32;

/// Proved Tier-2 committed log-height cap: `logMaxHeight <= 32` (the Goldilocks
/// two-adicity).
pub const PROVED_TENSOR_LOG_MAX_HEIGHT_CAP: usize = 32;

/// `htensor` exponent cap implied by the Tier-2 shape cap:
/// `kCol + kOpen + logMaxHeight <= 32 + 32`.
pub const PROVED_HTENSOR_LOG_CAP_TIER2: usize =
  PROVED_TENSOR_CHALLENGE_CAP + PROVED_TENSOR_LOG_MAX_HEIGHT_CAP;

/// Proved `htensor` exponent cap for Protocol `v6` (`lb=2, q=128, pow=20`).
/// Tier-2: `rbrSound_pcsTensor_johnson_v6_full`.
pub const PROVED_HTENSOR_LOG_CAP_V6: usize = PROVED_HTENSOR_LOG_CAP_TIER2;

/// Proved `htensor` exponent cap for Endpoint 1 8-ary `ultraCompact`
/// (`lb=4, q=55, pow=30`). Tier-2:
/// `rbrSound_pcsTensorMulti_ultraCompact400KBZk_full`.
pub const PROVED_HTENSOR_LOG_CAP_EP1_ULTRA: usize =
  PROVED_HTENSOR_LOG_CAP_TIER2;

/// Proved `htensor` exponent cap for Endpoint 1 8-ary `balanced`
/// (`lb=4, q=58, pow=28`). Tier-2:
/// `rbrSound_pcsTensorMulti_compact400KBBalanced_full`.
pub const PROVED_HTENSOR_LOG_CAP_EP1_BALANCED: usize =
  PROVED_HTENSOR_LOG_CAP_TIER2;

/// Default `htensor` volume cap (`2^64`). The volume alone does not imply the
/// proved hypothesis, so `check_htensor_cap` also always checks the Tier-2
/// shape (`kCol + kOpen <= 32` and `logMaxHeight <= 32`).
pub const DEFAULT_HTENSOR_CAP: u128 = 1u128 << PROVED_HTENSOR_LOG_CAP_V6;

/// Proved `htensor` volume cap (`2^(kCol + kOpen) * 2^logMaxHeight`) for a
/// `(log_blowup, num_queries, max_log_arity)` profile.
#[inline]
pub const fn proved_htensor_cap_for_profile(
  log_blowup: usize,
  num_queries: usize,
  max_log_arity: usize,
) -> u128 {
  let log_cap = if log_blowup == 4 && max_log_arity >= 3 && num_queries >= 58 {
    PROVED_HTENSOR_LOG_CAP_EP1_BALANCED
  } else if log_blowup == 4 && max_log_arity >= 3 {
    PROVED_HTENSOR_LOG_CAP_EP1_ULTRA
  } else {
    PROVED_HTENSOR_LOG_CAP_V6
  };
  1u128 << log_cap
}

/// Round-0 tensor-batching volume parameters for one STARK shard, matching
/// CertiFRI's `htensor` hypothesis:
/// `2^(k_col + k_open) * 2^log_max_height <= cap`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShardTensorMetrics {
  pub max_width: usize,
  pub max_openings_per_height: usize,
  pub log_max_height: usize,
  pub k_col: usize,
  pub k_open: usize,
  pub log_volume: usize,
}

impl ShardTensorMetrics {
  /// Exact tensor-batching volume `2^(k_col + k_open + log_max_height)`, or
  /// `None` if the exponent overflows `u128`.
  #[inline]
  pub const fn volume(&self) -> Option<u128> {
    if self.log_volume >= 128 { None } else { Some(1u128 << self.log_volume) }
  }

  /// Exact Protocol `v7` / `v7-zk` QROM-Q1 linear tensor-PCS product
  /// `(k_col + k_open) * 2^log_max_height`, or `None` on overflow.
  #[inline]
  pub const fn linear_product(&self) -> Option<u128> {
    let Some(k) = self.k_col.checked_add(self.k_open) else {
      return None;
    };
    if self.log_max_height >= 128 {
      return None;
    }
    (k as u128).checked_mul(1u128 << self.log_max_height)
  }
}

/// Compute `ShardTensorMetrics` for one shard `(active, log_degrees)` against
/// `system` at `log_blowup`, matching `multi-stark/src/verifier.rs` and
/// `CertiFri.Fri.{maxWidth, maxOpeningsPerHeight, logMaxHeight}`.
///
/// Under stage-1 pinning (`ProofConfig::stage_1_pinning`) a batch shard opens
/// every active main matrix and every active fixed matrix at `z₀` as well
/// (`CertiFri.Stark.openingClaimsPinned`), one more point each; the count
/// includes it.
pub fn compute_shard_tensor_metrics<SC: ProofConfig>(
  system: &System<SC>,
  active: &[bool],
  log_degrees: &[u8],
  log_blowup: usize,
) -> Result<ShardTensorMetrics, String> {
  if active.len() != system.circuits.len()
    || system.preprocessed_indices.len() != system.circuits.len()
  {
    return Err(
      "htensor check: active bitmap or preprocessed index map length mismatch"
        .into(),
    );
  }
  let mut active_indices = Vec::new();
  let mut active_pos = vec![None; system.circuits.len()];
  for (ci, &on) in active.iter().enumerate() {
    if on {
      active_pos[ci] = Some(active_indices.len());
      active_indices.push(ci);
    }
  }
  let num_active = active_indices.len();
  if num_active == 0 || log_degrees.len() != num_active {
    return Err(
      "htensor check: empty shard or log_degrees length mismatch".into(),
    );
  }

  let is_zk = system.config.is_zk();
  let extra_blowup = usize::from(is_zk);
  let ext_d = extension_params::<SC>().degree;
  let use_zk_acc_mask = is_zk && num_active > 1;
  let q_col_mult = if is_zk { 2 * ext_d } else { ext_d };
  let pin_pts = usize::from(system.config.stage_1_pinning());

  let mut max_width = 0usize;
  let mut log_max_height = 0usize;
  let mut openings_by_height = [0usize; 64];

  let mut record =
    |width: usize, lh: usize, num_points: usize| -> Result<(), String> {
      if lh >= openings_by_height.len() {
        return Err(format!(
          "htensor check: committed log height {lh} exceeds 63"
        ));
      }
      max_width = max_width.max(width);
      log_max_height = log_max_height.max(lh);
      openings_by_height[lh] =
        openings_by_height[lh]
          .checked_add(num_points)
          .ok_or("htensor check: opening count overflow")?;
      Ok(())
    };

  let mut min_ld = usize::MAX;
  let mut max_ld = 0usize;
  for (pos, &ci) in active_indices.iter().enumerate() {
    let c = &system.circuits[ci];
    let ld = usize::from(log_degrees[pos]);
    min_ld = min_ld.min(ld);
    max_ld = max_ld.max(ld);
    let lh = ld
      .checked_add(extra_blowup)
      .and_then(|v| v.checked_add(log_blowup))
      .ok_or("htensor check: log height overflow")?;

    let s1_pts =
      if system.opens_next_row(ci, Source::Main) { 2 } else { 1 } + pin_pts;
    record(c.main_width, lh, s1_pts)?;
    record(c.stage_2_width, lh, 2)?;
    let q_width = c
      .quotient_degree_for(is_zk)
      .checked_mul(q_col_mult)
      .ok_or("htensor check: quotient width overflow")?;
    record(q_width, lh, 1)?;
  }

  if use_zk_acc_mask {
    let lh = min_ld
      .checked_add(extra_blowup)
      .and_then(|v| v.checked_add(log_blowup))
      .ok_or("htensor check: mask log height overflow")?;
    let mask_width = (num_active - 1)
      .checked_mul(ext_d)
      .ok_or("htensor check: mask width overflow")?;
    record(mask_width, lh, 1)?;
  }
  if is_zk {
    let lh = max_ld
      .checked_add(extra_blowup)
      .and_then(|v| v.checked_add(log_blowup))
      .ok_or("htensor check: randomizer log height overflow")?;
    record(system.config.zk_randomizer_width(), lh, 1)?;
  }

  if system.preprocessed_commit.is_some() {
    let omit_inactive = system.config.omit_inactive_preprocessed_openings();
    for (ci, slot) in system.preprocessed_indices.iter().enumerate() {
      if slot.is_some() {
        let c = &system.circuits[ci];
        if c.preprocessed_height == 0
          || !c.preprocessed_height.is_power_of_two()
        {
          return Err(format!(
            "htensor check: circuit {ci} has invalid preprocessed_height {}",
            c.preprocessed_height
          ));
        }
        let prep_ld = c.preprocessed_height.ilog2() as usize;
        let prep_lh = prep_ld
          .checked_add(extra_blowup)
          .and_then(|v| v.checked_add(log_blowup))
          .ok_or("htensor check: preprocessed log height overflow")?;
        match active_pos[ci] {
          Some(pos) => {
            let ld = usize::from(log_degrees[pos]);
            let lh = ld
              .checked_add(extra_blowup)
              .and_then(|v| v.checked_add(log_blowup))
              .ok_or(
                "htensor check: active preprocessed log height overflow",
              )?;
            let pts = if system.opens_next_row(ci, Source::Preprocessed) {
              2
            } else {
              1
            } + pin_pts;
            record(c.preprocessed_width, lh, pts)?;
          },
          None => {
            if !omit_inactive {
              record(c.preprocessed_width, prep_lh, 1)?;
            }
          },
        }
      }
    }
  }

  let max_openings_per_height =
    openings_by_height.into_iter().max().unwrap_or(0);
  let k_col = tensor_num_challenges(max_width);
  let k_open = tensor_num_challenges(max_openings_per_height);
  let log_volume = k_col
    .checked_add(k_open)
    .and_then(|v| v.checked_add(log_max_height))
    .ok_or("htensor check: log volume overflow")?;

  Ok(ShardTensorMetrics {
    max_width,
    max_openings_per_height,
    log_max_height,
    k_col,
    k_open,
    log_volume,
  })
}

/// The proved Tier-2 tensor shape hypothesis:
/// `k_col + k_open <= 32` and `log_max_height <= 32`.
#[inline]
pub const fn tensor_shape_within_tier2_cap(
  metrics: &ShardTensorMetrics,
) -> bool {
  match metrics.k_col.checked_add(metrics.k_open) {
    Some(k) => {
      k <= PROVED_TENSOR_CHALLENGE_CAP
        && metrics.log_max_height <= PROVED_TENSOR_LOG_MAX_HEIGHT_CAP
    },
    None => false,
  }
}

/// Fail-closed check of the proved Tier-2 shape hypothesis
/// (`tensor_shape_within_tier2_cap`) and of
/// `2^(k_col + k_open) * 2^log_max_height <= max_volume`. The volume cap is an
/// extra limit the caller can tighten; it never replaces the shape check.
pub fn check_htensor_cap(
  metrics: &ShardTensorMetrics,
  max_volume: u128,
) -> Result<(), String> {
  if !tensor_shape_within_tier2_cap(metrics) {
    return Err(format!(
      "proof exceeds proved htensor cap (Tier-2 shape): kCol={} + kOpen={} must be <= {} and logMaxHeight={} must be <= {} (max_width={}, max_openings_per_height={})",
      metrics.k_col,
      metrics.k_open,
      PROVED_TENSOR_CHALLENGE_CAP,
      metrics.log_max_height,
      PROVED_TENSOR_LOG_MAX_HEIGHT_CAP,
      metrics.max_width,
      metrics.max_openings_per_height,
    ));
  }
  match metrics.volume() {
    Some(vol) if vol <= max_volume => Ok(()),
    Some(vol) => Err(format!(
      "proof exceeds proved htensor cap: 2^(kCol={} + kOpen={}) * 2^(logMaxHeight={}) = 2^{} ({vol}) > cap {max_volume} (max_width={}, max_openings_per_height={})",
      metrics.k_col,
      metrics.k_open,
      metrics.log_max_height,
      metrics.log_volume,
      metrics.max_width,
      metrics.max_openings_per_height,
    )),
    None => Err(format!(
      "proof exceeds proved htensor cap: 2^(kCol={} + kOpen={} + logMaxHeight={}) = 2^{} overflows u128 (cap {max_volume})",
      metrics.k_col, metrics.k_open, metrics.log_max_height, metrics.log_volume,
    )),
  }
}

/// Compute `ShardTensorMetrics` and enforce `htensor <= max_volume` in one call.
pub fn check_shard_htensor_cap<SC: ProofConfig>(
  system: &System<SC>,
  active: &[bool],
  log_degrees: &[u8],
  log_blowup: usize,
  max_volume: u128,
) -> Result<ShardTensorMetrics, String> {
  let metrics =
    compute_shard_tensor_metrics(system, active, log_degrees, log_blowup)?;
  check_htensor_cap(&metrics, max_volume)?;
  Ok(metrics)
}

/// Fail-closed check of CertiFRI's Protocol `v7` / `v7-zk` QROM-Q1 linear
/// tensor-PCS budget:
/// - Tier-2 shape: `k_col + k_open <= 32` and `log_max_height <= 32`,
/// - Sharp linear QROM-Q1 product:
///   `(k_col + k_open) * 2^log_max_height <= max_linear_product`
///   (`2^33` for v7 inner `lb=3`, `2^32` for v7 EP1 `lb=4`).
pub fn check_v7_linear_tensor_cap(
  metrics: &ShardTensorMetrics,
  max_linear_product: u128,
) -> Result<(), String> {
  if !tensor_shape_within_tier2_cap(metrics) {
    return Err(format!(
      "proof exceeds v7 linear tensor-PCS cap (Tier-2 shape): kCol={} + kOpen={} must be <= {} and logMaxHeight={} must be <= {} (max_width={}, max_openings_per_height={})",
      metrics.k_col,
      metrics.k_open,
      PROVED_TENSOR_CHALLENGE_CAP,
      metrics.log_max_height,
      PROVED_TENSOR_LOG_MAX_HEIGHT_CAP,
      metrics.max_width,
      metrics.max_openings_per_height,
    ));
  }
  match metrics.linear_product() {
    Some(prod) if prod <= max_linear_product => Ok(()),
    Some(prod) => Err(format!(
      "proof exceeds v7 linear tensor-PCS cap: (kCol={} + kOpen={}) * 2^(logMaxHeight={}) = {prod} > cap {max_linear_product} (max_width={}, max_openings_per_height={})",
      metrics.k_col,
      metrics.k_open,
      metrics.log_max_height,
      metrics.max_width,
      metrics.max_openings_per_height,
    )),
    None => Err(format!(
      "proof exceeds v7 linear tensor-PCS cap: (kCol={} + kOpen={}) * 2^(logMaxHeight={}) overflows u128 (cap {max_linear_product})",
      metrics.k_col, metrics.k_open, metrics.log_max_height,
    )),
  }
}

/// Compute `ShardTensorMetrics` and enforce the Protocol `v7` / `v7-zk`
/// linear tensor-PCS budget `(k_col + k_open) * 2^log_max_height <= max_linear_product`.
pub fn check_v7_shard_linear_tensor_cap<SC: ProofConfig>(
  system: &System<SC>,
  active: &[bool],
  log_degrees: &[u8],
  log_blowup: usize,
  max_linear_product: u128,
) -> Result<ShardTensorMetrics, String> {
  let metrics =
    compute_shard_tensor_metrics(system, active, log_degrees, log_blowup)?;
  check_v7_linear_tensor_cap(&metrics, max_linear_product)?;
  Ok(metrics)
}

#[cfg(test)]
mod tests {
  use super::*;

  fn parameters(
    log_blowup: usize,
    num_queries: usize,
    commit_pow: usize,
    query_pow: usize,
  ) -> (CommitmentParameters, FriParameters) {
    (
      CommitmentParameters { log_blowup, cap_height: 0 },
      FriParameters {
        log_final_poly_len: 0,
        max_log_arity: 1,
        num_queries,
        commit_proof_of_work_bits: commit_pow,
        query_proof_of_work_bits: query_pow,
      },
    )
  }

  #[test]
  fn floor_admits_main_and_equivalent_parameters() {
    for (b, q, c, p) in [
      (2, 128, 0, 20), // Protocol v6 default: 106.8 UD, 142.2 Johnson (m=16), 276 conj
      (1, 282, 0, 0),  // 117.0 UD, 128.3 Johnson (m=16), 282 conj
      (1, 238, 0, 20), // 118.8 UD, 128.3 Johnson (m=16), 258 conj
      (2, 135, 0, 0),  // 91.5 UD, 128.9 Johnson (m=16), 270 conj
      (2, 114, 0, 20), // 97.3 UD, 128.9 Johnson (m=16), 248 conj
      (3, 78, 0, 20), // 84.7 UD, 133.5 Johnson (m=16), 254 conj (shrinker --stark-128)
      (4, 66, 0, 20), // 80.2 UD, 149.0 Johnson (m=16), 284 conj
      (4, 88, 0, 0),  // 80.3 UD, 172.0 Johnson (m=16), 352 conj
    ] {
      let (cp, fp) = parameters(b, q, c, p);
      assert!(conjectured_bits(&cp, &fp) >= MIN_CONJECTURED_BITS);
      check_floor(&cp, &fp).unwrap();
      // Only the proved inner preset passes the full floor.
      if (b, q, c, p) == (2, 128, 0, 20) {
        check(&cp, &fp).unwrap();
      } else {
        let err =
          check(&cp, &fp).expect_err("accepted parameters off the preset");
        assert!(err.contains("proved preset"), "{err}");
      }
    }
  }

  /// The full floor admits exactly the proved presets: the inner preset at any
  /// number of queries from 128 and any commit proof of work up to 32, and
  /// each Endpoint 1 profile, exactly.
  #[test]
  fn floor_admits_exactly_the_proved_presets() {
    for (b, q, c, p) in [(2, 128, 0, 20), (2, 160, 0, 20), (2, 128, 32, 20)] {
      let (cp, fp) = parameters(b, q, c, p);
      check(&cp, &fp).unwrap();
    }
    for (b, q, c, p) in [
      (2, 127, 0, 20),
      (2, 128, 0, 19),
      (2, 128, 0, 21),
      (2, 128, 0, 28),
      (3, 128, 0, 20),
      (2, 114, 0, 20),
      (3, 78, 0, 20),
      (1, 282, 0, 0),
    ] {
      let (cp, fp) = parameters(b, q, c, p);
      assert!(check(&cp, &fp).is_err(), "accepted {b} {q} {c} {p}");
    }
    let wide = ShapeLimits { max_log_arity: 3, max_log_final_poly_len: 8 };
    for &(b, lfp, mla, q, c, p) in &EP1_UNPINNED_PRESETS {
      let (cp, fp) = parameters(b, q, c, p);
      let shaped =
        FriParameters { max_log_arity: mla, log_final_poly_len: lfp, ..fp };
      check_with_shape(&cp, &shaped, wide).unwrap();
      if EP1_PINNED_PRESETS.contains(&(b, lfp, mla, q, c, p)) {
        check_with_shape_pinned(&cp, &shaped, wide).unwrap();
      } else {
        let err = check_with_shape_pinned(&cp, &shaped, wide)
          .expect_err("pinned preset check must reject unpinned-only presets");
        assert!(
          err.contains("pinned Endpoint 1 presets")
            || err.contains("log_blowup 5"),
          "{err}"
        );
      }
      for (dq, dp) in [(1, 0), (0, 1)] {
        let (cp, fp) = parameters(b, q + dq, c, p + dp);
        let off =
          FriParameters { max_log_arity: mla, log_final_poly_len: lfp, ..fp };
        let err = check_with_shape(&cp, &off, wide).unwrap_err();
        assert!(
          err.contains("Endpoint 1 presets") || err.contains("log_blowup 5"),
          "{err}"
        );
        let err_pinned = check_with_shape_pinned(&cp, &off, wide).unwrap_err();
        assert!(
          err_pinned.contains("pinned Endpoint 1 presets")
            || err_pinned.contains("log_blowup 5"),
          "{err_pinned}"
        );
      }
    }
  }

  /// Finding 18A regression: CertiFRI sets `Preset.pinned .fast = false`, so
  /// `(4, 8, 3, 62, 0, 24)` (`compact400KBFast`) must be ACCEPTED for terminal
  /// unpinned hops (`stage_1_pinning = false`) and REJECTED whenever
  /// `stage_1_pinning = true`, while `balanced` (`L = 8`) and `ultraZk`
  /// (`L = 10`) are accepted in both modes.
  #[test]
  fn ep1_pinned_vs_unpinned_preset_split() {
    let wide = ShapeLimits { max_log_arity: 3, max_log_final_poly_len: 8 };
    let mk = |(b, lfp, mla, q, c, p)| {
      (
        CommitmentParameters { log_blowup: b, cap_height: 0 },
        FriParameters {
          log_final_poly_len: lfp,
          max_log_arity: mla,
          num_queries: q,
          commit_proof_of_work_bits: c,
          query_proof_of_work_bits: p,
        },
      )
    };

    let (fast_cp, fast_fp) = mk(EP1_FAST_PRESET);
    assert_eq!(
      match_proved_preset(&fast_cp, &fast_fp),
      Some(ProvedPreset::Ep1Fast)
    );
    assert_eq!(ProvedPreset::Ep1Fast.list_size(), 8);
    assert!(!ProvedPreset::Ep1Fast.supports_pinning());
    // Unpinned terminal hop: ACCEPTED.
    check_proved_preset(&fast_cp, &fast_fp).unwrap();
    check_with_shape(&fast_cp, &fast_fp, wide).unwrap();
    check_with_shape_for_pinning(&fast_cp, &fast_fp, wide, false).unwrap();
    // Pinned intermediate/batch hop: REJECTED.
    let err = check_proved_preset_pinned(&fast_cp, &fast_fp)
      .expect_err("pinned fast preset must be rejected");
    assert!(err.contains("compact400KBFast"), "{err}");
    assert!(
      check_with_shape_pinned(&fast_cp, &fast_fp, wide).is_err(),
      "check_with_shape_pinned accepted fast preset"
    );
    assert!(
      check_with_shape_for_pinning(&fast_cp, &fast_fp, wide, true).is_err(),
      "check_with_shape_for_pinning(..., true) accepted fast preset"
    );

    // Balanced (L=8) and UltraZk (L=10): ACCEPTED both pinned and unpinned.
    for (tuple, expected_preset, expected_l) in [
      (EP1_BALANCED_PRESET, ProvedPreset::Ep1Balanced, 8u128),
      (EP1_ULTRA_ZK_PRESET, ProvedPreset::Ep1UltraZk, 10u128),
    ] {
      let (cp, fp) = mk(tuple);
      assert_eq!(match_proved_preset(&cp, &fp), Some(expected_preset));
      assert_eq!(expected_preset.list_size(), expected_l);
      assert!(expected_preset.supports_pinning());
      check_with_shape_for_pinning(&cp, &fp, wide, false).unwrap();
      check_with_shape_for_pinning(&cp, &fp, wide, true).unwrap();
    }

    // Off-preset lb=4 shapes (lfp=0, mla=1/2, cpow>0) rejected in both modes.
    for bad in [
      (4, 0, 3, 58, 0, 28),
      (4, 8, 2, 58, 0, 28),
      (4, 8, 1, 58, 0, 28),
      (4, 8, 3, 58, 1, 28),
      (4, 8, 3, 59, 0, 28),
    ] {
      let (cp, fp) = mk(bad);
      assert_eq!(match_proved_preset(&cp, &fp), None);
      assert!(check_with_shape_for_pinning(&cp, &fp, wide, false).is_err());
      assert!(check_with_shape_for_pinning(&cp, &fp, wide, true).is_err());
    }
  }

  #[test]
  fn floor_rejects_weaker_or_degenerate_parameters() {
    for (b, q, c, p) in [
      (1, 64, 0, 0),   // #678's original default
      (2, 100, 0, 20), // retired v5 default: only 115.5 Johnson (< 128)
      (2, 113, 0, 20), // 127.9 Johnson (< 128)
      (2, 118, 0, 0),  // 112.7 Johnson (< 128)
      (3, 74, 0, 20),  // 127.7 Johnson (< 128)
      (4, 58, 0, 20),  // 133.4 Johnson, but only 72.9 UD (< 80)
      (4, 55, 0, 0),   // 220 conjectured, but only 50.2 UD bits
      (4, 87, 0, 0),   // 79.3 UD bits (< 80)
      (4, 52, 0, 32),  // below per-log_blowup query floor 53
      (0, 300, 0, 0),
      (5, 50, 0, 0),
      (2, 0, 0, 0),
      (4, 47, 0, 33), // proof of work standing in for queries
      (2, 128, 33, 20),
    ] {
      let (cp, fp) = parameters(b, q, c, p);
      assert!(check(&cp, &fp).is_err(), "accepted {b} {q} {c} {p}");
    }
  }

  #[test]
  fn floor_rejects_unsupported_structural_parameters() {
    let (base_cp, base_fp) = parameters(2, 128, 0, 20);
    for cap_height in [1, 4, u16::MAX as usize] {
      let cp = CommitmentParameters { cap_height, ..base_cp };
      let err = check(&cp, &base_fp).expect_err("accepted nonzero cap_height");
      assert!(err.contains("cap_height"), "{err}");
    }
    for log_final_poly_len in [1, 4, u16::MAX as usize] {
      let fp = FriParameters { log_final_poly_len, ..base_fp };
      let err =
        check(&base_cp, &fp).expect_err("accepted nonzero log_final_poly_len");
      assert!(err.contains("log_final_poly_len"), "{err}");
    }
    for max_log_arity in [0, 2, 4, u16::MAX as usize] {
      let fp = FriParameters { max_log_arity, ..base_fp };
      let err =
        check(&base_cp, &fp).expect_err("accepted non-binary max_log_arity");
      assert!(err.contains("max_log_arity"), "{err}");
    }
  }

  /// `check_with_shape` evaluates the shape on the real values: it admits the
  /// declared arity and final-polynomial limits, still requires a single
  /// root, and applies the same numeric floors as `check`.
  #[test]
  fn shape_limits_are_checked_on_real_values() {
    let wide = ShapeLimits { max_log_arity: 3, max_log_final_poly_len: 8 };
    let (cp, fp) = parameters(4, 58, 0, 28);
    let shaped =
      FriParameters { max_log_arity: 3, log_final_poly_len: 8, ..fp };
    check_with_shape(&cp, &shaped, wide).unwrap();
    // `check` is `check_with_shape(.., BINARY)` and still refuses the shape.
    assert!(check(&cp, &shaped).is_err());
    // The heuristic floor admits the binary shape at these values; the proved
    // presets do not (log_blowup 4 binary is no theorem's preset).
    check_floor_with_shape(&cp, &fp, ShapeLimits::BINARY).unwrap();
    assert!(check_with_shape(&cp, &fp, ShapeLimits::BINARY).is_err());
    // A single root is required at every shape.
    for cap_height in [1, 4, 12] {
      let capped = CommitmentParameters { cap_height, ..cp };
      let err = check_with_shape(&capped, &shaped, wide).unwrap_err();
      assert!(err.contains("cap_height"), "{err}");
    }
    // Arity and final length beyond the limits, and arity 0, are refused.
    for (mla, lfp, needle) in [
      (4, 8, "max_log_arity"),
      (0, 8, "max_log_arity"),
      (3, 9, "log_final_poly_len"),
      (3, 12, "log_final_poly_len"),
    ] {
      let bad =
        FriParameters { max_log_arity: mla, log_final_poly_len: lfp, ..fp };
      let err = check_with_shape(&cp, &bad, wide).unwrap_err();
      assert!(err.contains(needle), "{err}");
    }
    // The numeric floors are unchanged by the shape.
    for (b, q, c, p) in [(4, 58, 0, 20), (4, 52, 0, 32), (3, 74, 0, 20)] {
      let (cp, fp) = parameters(b, q, c, p);
      let shaped =
        FriParameters { max_log_arity: 3, log_final_poly_len: 8, ..fp };
      assert!(
        check_with_shape(&cp, &shaped, wide).is_err(),
        "accepted {b} {q} {c} {p}"
      );
    }
  }

  #[test]
  fn finite_m_johnson_accounts_for_proximity_slack() {
    let johnson_m = f64::from(u32::try_from(JOHNSON_M).unwrap());
    let slack_const =
      f64::from(u32::try_from(JOHNSON_SLACK_MILLIBITS_PER_QUERY).unwrap());
    let slack = (1.0 + 0.5 / johnson_m).log2() * 1000.0;
    assert!(
      slack_const >= slack,
      "slack constant {JOHNSON_SLACK_MILLIBITS_PER_QUERY} must upper-bound {slack}"
    );
    for b in 1..=5usize {
      let b_i32 = i32::try_from(b).unwrap();
      let exact_ud = -((1.0 + 2f64.powi(-b_i32)) / 2.0).log2() * 1000.0;
      let ud_rate =
        f64::from(u32::try_from(ud_millibits_per_query(b).unwrap()).unwrap());
      assert!(ud_rate <= exact_ud && ud_rate + 1.0 >= exact_ud);

      let exact_j =
        -((1.0 + 0.5 / johnson_m) * 2f64.powf(-f64::from(b_i32) / 2.0)).log2()
          * 1000.0;
      let j_rate = f64::from(
        u32::try_from(johnson_millibits_per_query(b).unwrap()).unwrap(),
      );
      assert!(j_rate <= exact_j && j_rate + 1.0 >= exact_j);
    }
    assert_eq!(johnson_millibits_per_query(0), None);
    assert_eq!(johnson_millibits_per_query(6), None);

    // (2, 114, 0, 20) clears 128b (128.870b); (2, 113, 0, 20) drops below 128b (127.915b).
    let (cp, fp) = parameters(2, 114, 0, 20);
    assert_eq!(johnson_millibits(&cp, &fp), 128_870);
    let (cp, fp) = parameters(2, 113, 0, 20);
    assert_eq!(johnson_millibits(&cp, &fp), 127_915);
    assert!(johnson_millibits(&cp, &fp) < MIN_JOHNSON_BITS * 1000);

    // Protocol v6 default (2, 128, 0, 20): 142.240b finite-m Johnson query-phase
    // term (not an overall soundness level; 32-byte BLAKE3 caps collision
    // resistance around ~128b classical).
    let (cp, fp) = parameters(2, 128, 0, 20);
    assert_eq!(johnson_millibits(&cp, &fp), 142_240);
  }

  #[test]
  fn v6_128bit_profile_admits_valid_and_rejects_weak_params() {
    // Valid 128-bit UD profiles (also satisfy 128-bit Johnson).
    for (b, q, c, p) in [
      (2, 160, 0, 20), // 128.480 UD, 172.800 Johnson
      (1, 261, 0, 20), // 128.315 UD, 138.755 Johnson
      (3, 131, 0, 20), // 128.730 UD, 210.605 Johnson
      (4, 119, 0, 20), // 128.528 UD, 252.645 Johnson
    ] {
      let (cp, fp) = parameters(b, q, c, p);
      check_128_ud(EXTENSION_DEGREE_V6, PROTOCOL_VERSION_V6, &cp, &fp).unwrap();
      check_128_johnson(EXTENSION_DEGREE_V6, PROTOCOL_VERSION_V6, &cp, &fp)
        .unwrap();
    }

    // Valid 128-bit Johnson profiles below 128-bit UD.
    for (b, q, c, p) in [
      (2, 118, 0, 20), // 100.004 UD, 132.690 Johnson
      (2, 128, 0, 20), // 106.784 UD, 142.240 Johnson
      (3, 78, 0, 20),  // 84.740 UD, 133.490 Johnson
      (4, 66, 0, 20),  // 80.192 UD, 149.030 Johnson
    ] {
      let (cp, fp) = parameters(b, q, c, p);
      assert!(
        check_128_ud(EXTENSION_DEGREE_V6, PROTOCOL_VERSION_V6, &cp, &fp)
          .is_err(),
        "expected UD rejection for ({b}, {q}, {c}, {p})"
      );
      check_128_johnson(EXTENSION_DEGREE_V6, PROTOCOL_VERSION_V6, &cp, &fp)
        .unwrap();
    }

    // Rejects Fp2 and v5 protocol version even with strong FRI params.
    let (cp_strong, fp_strong) = parameters(2, 160, 0, 20);
    assert!(
      check_128_ud(2, PROTOCOL_VERSION_V6, &cp_strong, &fp_strong)
        .unwrap_err()
        .contains("extension_degree")
    );
    assert!(
      check_128_johnson(2, PROTOCOL_VERSION_V6, &cp_strong, &fp_strong)
        .unwrap_err()
        .contains("extension_degree")
    );
    assert!(
      check_128_ud(EXTENSION_DEGREE_V6, 5, &cp_strong, &fp_strong)
        .unwrap_err()
        .contains("protocol_version")
    );
    assert!(
      check_128_johnson(EXTENSION_DEGREE_V6, 5, &cp_strong, &fp_strong)
        .unwrap_err()
        .contains("protocol_version")
    );

    // Rejects v5 default (2, 100, 0, 20) and deceptive (4, 55, 0, 0).
    for (b, q, c, p) in [
      (2, 100, 0, 20),
      (2, 113, 0, 20), // 127.915 Johnson (< 128)
      (4, 55, 0, 0),   // 50.160 UD, 107.525 Johnson
      (4, 65, 0, 20),  // 79.280 UD (< 80)
      (2, 159, 0, 20), // 127.802 UD (rejected by UD, admitted by Johnson)
    ] {
      let (cp, fp) = parameters(b, q, c, p);
      assert!(
        check_128_ud(EXTENSION_DEGREE_V6, PROTOCOL_VERSION_V6, &cp, &fp)
          .is_err(),
        "UD accepted ({b}, {q}, {c}, {p})"
      );
      if (b, q, c, p) != (2, 159, 0, 20) {
        assert!(
          check_128_johnson(EXTENSION_DEGREE_V6, PROTOCOL_VERSION_V6, &cp, &fp)
            .is_err(),
          "Johnson accepted ({b}, {q}, {c}, {p})"
        );
      }
    }
  }

  #[test]
  fn digest_width_constants_match_classical_and_pq_profiles() {
    assert_eq!(DIGEST_BYTES_BLAKE3_256, 32);
    assert_eq!(DIGEST_BYTES_BLAKE2B512, 64);
    const {
      assert!(DIGEST_BYTES_BLAKE2B512 > DIGEST_BYTES_XOF48);
      assert!(DIGEST_BYTES_XOF48 > DIGEST_BYTES_BLAKE3_256);
    }
  }

  #[test]
  fn min_zk_log_degree_for_arity_regression_all_arities() {
    // 8-ary ultraCompact400KBZk (Q = 55, d = 3, max_log_arity = 3):
    // 55 * 8 + 6 = 446 -> next_power_of_two = 512 = 2^9 (matches
    // CertiFRI's goldilocksExt3_ultraCompact400KBZk_hvzk_logN9).
    assert_eq!(min_zk_log_degree_for_arity(55, EXTENSION_DEGREE_V6, 3), 9);
    assert!(min_zk_log_degree_for_arity(55, EXTENSION_DEGREE_V6, 3) >= 9);
    // 8-ary compact400KBBalanced (Q = 58) & fast (Q = 62):
    assert_eq!(min_zk_log_degree_for_arity(58, EXTENSION_DEGREE_V6, 3), 9);
    assert_eq!(min_zk_log_degree_for_arity(62, EXTENSION_DEGREE_V6, 3), 9);
    // 8-ary lb=5 presets (Q = 44, 45, 47): 47 * 8 + 6 = 382 -> 512 = 2^9.
    assert_eq!(min_zk_log_degree_for_arity(44, EXTENSION_DEGREE_V6, 3), 9);
    assert_eq!(min_zk_log_degree_for_arity(45, EXTENSION_DEGREE_V6, 3), 9);
    assert_eq!(min_zk_log_degree_for_arity(47, EXTENSION_DEGREE_V6, 3), 9);
    // 4-ary (max_log_arity = 2):
    assert_eq!(min_zk_log_degree_for_arity(55, EXTENSION_DEGREE_V6, 2), 8);
    assert_eq!(min_zk_log_degree_for_arity(78, EXTENSION_DEGREE_V6, 2), 9);
    // Exact parity with `multi_stark::p3_adapter::zk::min_zk_log_degree` across all arities:
    for max_log_arity in [1usize, 2, 3] {
      for q in [55usize, 58, 62, 66, 78, 128] {
        assert_eq!(
          min_zk_log_degree_for_arity(q, EXTENSION_DEGREE_V6, max_log_arity),
          multi_stark::p3_adapter::zk::min_zk_log_degree(
            q,
            EXTENSION_DEGREE_V6,
            max_log_arity,
          ),
          "parity mismatch at Q={q}, max_log_arity={max_log_arity}"
        );
      }
    }
    assert_eq!(min_zk_log_degree_for_arity(55, EXTENSION_DEGREE_V6, 1), 7);
    assert_eq!(min_zk_log_degree_for_arity(66, EXTENSION_DEGREE_V6, 1), 8);
    assert_eq!(min_zk_log_degree_for_arity(78, EXTENSION_DEGREE_V6, 1), 8);
    assert_eq!(min_zk_log_degree_for_arity(128, EXTENSION_DEGREE_V6, 1), 9);
    // Monotone in max_log_arity across {1, 2, 3}.
    for q in [55usize, 58, 66, 78, 128] {
      let a1 = min_zk_log_degree_for_arity(q, EXTENSION_DEGREE_V6, 1);
      let a2 = min_zk_log_degree_for_arity(q, EXTENSION_DEGREE_V6, 2);
      let a3 = min_zk_log_degree_for_arity(q, EXTENSION_DEGREE_V6, 3);
      assert!(a1 <= a2 && a2 <= a3, "arity monotonicity failed at Q={q}");
    }
  }

  #[test]
  fn htensor_guard_accepts_within_cap_and_rejects_oversized() {
    assert_eq!(tensor_num_challenges(0), 0);
    assert_eq!(tensor_num_challenges(1), 0);
    assert_eq!(tensor_num_challenges(2), 1);
    assert_eq!(tensor_num_challenges(3), 2);
    assert_eq!(tensor_num_challenges(4), 2);
    assert_eq!(tensor_num_challenges(5), 3);
    assert_eq!(tensor_num_challenges(256), 8);
    assert_eq!(tensor_num_challenges(257), 9);

    // A typical shard, well inside the cap.
    let small = ShardTensorMetrics {
      max_width: 256,
      max_openings_per_height: 16,
      log_max_height: 25,
      k_col: 8,
      k_open: 4,
      log_volume: 37,
    };
    assert_eq!(small.volume(), Some(1u128 << 37));
    check_htensor_cap(&small, DEFAULT_HTENSOR_CAP).unwrap();

    // Tier-2 admits shapes far past the old Tier-0 2^37 cap: here the full
    // Tier-2 corner, kCol + kOpen = 32 and logMaxHeight = 32 (IxVM-scale).
    let tier2_corner = ShardTensorMetrics {
      max_width: 1 << 16,
      max_openings_per_height: 1 << 16,
      log_max_height: 32,
      k_col: 16,
      k_open: 16,
      log_volume: 64,
    };
    assert!(tensor_shape_within_tier2_cap(&tier2_corner));
    check_htensor_cap(&tier2_corner, DEFAULT_HTENSOR_CAP).unwrap();
    let old_tier0 = ShardTensorMetrics { log_volume: 38, ..small };
    check_htensor_cap(&old_tier0, DEFAULT_HTENSOR_CAP).unwrap();

    // kCol + kOpen = 33 is rejected even though the volume (2^53) is below the
    // default 2^64 volume cap: the shape check is what the proof needs.
    let too_many_challenges = ShardTensorMetrics {
      max_width: 1 << 17,
      max_openings_per_height: 1 << 16,
      log_max_height: 20,
      k_col: 17,
      k_open: 16,
      log_volume: 53,
    };
    assert!(!tensor_shape_within_tier2_cap(&too_many_challenges));
    let err =
      check_htensor_cap(&too_many_challenges, DEFAULT_HTENSOR_CAP).unwrap_err();
    assert!(err.contains("htensor cap") && err.contains("Tier-2"), "{err}");

    // logMaxHeight = 33 is rejected.
    let too_tall = ShardTensorMetrics {
      max_width: 1,
      max_openings_per_height: 1,
      log_max_height: 33,
      k_col: 0,
      k_open: 0,
      log_volume: 33,
    };
    let err = check_htensor_cap(&too_tall, DEFAULT_HTENSOR_CAP).unwrap_err();
    assert!(err.contains("Tier-2"), "{err}");

    // An explicit, tighter volume cap is still enforced.
    let err = check_htensor_cap(&small, 1u128 << 36).unwrap_err();
    assert!(err.contains("htensor cap"), "{err}");

    let overflow = ShardTensorMetrics { log_volume: 128, ..small };
    let err = check_htensor_cap(&overflow, DEFAULT_HTENSOR_CAP).unwrap_err();
    assert!(err.contains("overflows u128"), "{err}");

    assert_eq!(PROVED_TENSOR_CHALLENGE_CAP, 32);
    assert_eq!(PROVED_TENSOR_LOG_MAX_HEIGHT_CAP, 32);
    assert_eq!(DEFAULT_HTENSOR_CAP, 1u128 << 64);
    assert_eq!(proved_htensor_cap_for_profile(2, 128, 1), 1u128 << 64);
    assert_eq!(proved_htensor_cap_for_profile(4, 55, 3), 1u128 << 64);
    assert_eq!(proved_htensor_cap_for_profile(4, 58, 3), 1u128 << 64);
  }

  #[test]
  fn v7_pq_128_admits_proved_presets_and_rejects_off_preset_bypasses() {
    let wide = ShapeLimits { max_log_arity: 3, max_log_final_poly_len: 8 };
    let wide4 = ShapeLimits { max_log_arity: 4, max_log_final_poly_len: 8 };
    let inner_cp =
      CommitmentParameters { log_blowup: V7_INNER_LOG_BLOWUP, cap_height: 0 };
    let inner_fp = FriParameters {
      log_final_poly_len: 8,
      max_log_arity: 4,
      num_queries: V7_INNER_NUM_QUERIES,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: V7_INNER_QUERY_POW_BITS,
    };
    let ep1_cp =
      CommitmentParameters { log_blowup: V7_EP1_LOG_BLOWUP, cap_height: 0 };
    let ep1_fp = FriParameters {
      log_final_poly_len: V7_EP1_LOG_FINAL_POLY_LEN,
      max_log_arity: V7_EP1_MAX_LOG_ARITY,
      num_queries: V7_EP1_NUM_QUERIES,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: V7_EP1_QUERY_POW_BITS,
    };

    // Proved contractive CDHZ25 presets pass (inner lb=3 mla in {3,4} q>=187,
    // inner lb=4 mla in {3,4} q>=142, EP1 lb=4 mla=3 q=136).
    check_v7_pq_128(
      EXTENSION_DEGREE_V7,
      PROTOCOL_VERSION_V7,
      DIGEST_BYTES_BLAKE2B512,
      true,
      &inner_cp,
      &inner_fp,
      wide4,
    )
    .unwrap();
    check_v7_pq_128(
      EXTENSION_DEGREE_V7,
      PROTOCOL_VERSION_V7,
      DIGEST_BYTES_BLAKE2B512,
      true,
      &inner_cp,
      &FriParameters {
        num_queries: 190,
        commit_proof_of_work_bits: 0,
        ..inner_fp
      },
      wide4,
    )
    .unwrap();
    check_v7_pq_128(
      EXTENSION_DEGREE_V7,
      PROTOCOL_VERSION_V7,
      DIGEST_BYTES_BLAKE2B512,
      true,
      &ep1_cp,
      &FriParameters { num_queries: V7_INNER_LB4_NUM_QUERIES, ..inner_fp },
      wide4,
    )
    .unwrap();
    check_v7_pq_128(
      EXTENSION_DEGREE_V7,
      PROTOCOL_VERSION_V7,
      DIGEST_BYTES_BLAKE2B512,
      true,
      &ep1_cp,
      &FriParameters {
        max_log_arity: 3,
        num_queries: V7_INNER_LB4_NUM_QUERIES,
        ..inner_fp
      },
      wide,
    )
    .unwrap();
    check_v7_pq_128(
      EXTENSION_DEGREE_V7,
      PROTOCOL_VERSION_V7,
      DIGEST_BYTES_BLAKE2B512,
      true,
      &ep1_cp,
      &ep1_fp,
      wide,
    )
    .unwrap();
    check_v7_pq_128(
      EXTENSION_DEGREE_V7,
      PROTOCOL_VERSION_V7,
      DIGEST_BYTES_BLAKE2B512,
      true,
      &inner_cp,
      &FriParameters { max_log_arity: 3, ..inner_fp },
      wide,
    )
    .unwrap();
    assert_eq!(min_queries_for_log_blowup_v7_pq(3), Some(187));
    assert_eq!(min_queries_for_log_blowup_v7_pq(4), Some(136));
    assert_eq!(min_queries_for_log_blowup_v7_pq(2), None);

    // Retired non-contractive binary mla=1, lfp=0 presets are rejected fail-closed.
    let retired_mla1_lb3 = FriParameters {
      log_final_poly_len: 0,
      max_log_arity: 1,
      ..inner_fp
    };
    let retired_mla1_lb4 = FriParameters {
      log_final_poly_len: 0,
      max_log_arity: 1,
      num_queries: V7_INNER_LB4_NUM_QUERIES,
      ..inner_fp
    };
    assert!(
      check_v7_pq_128(
        EXTENSION_DEGREE_V7,
        PROTOCOL_VERSION_V7,
        DIGEST_BYTES_BLAKE2B512,
        true,
        &inner_cp,
        &retired_mla1_lb3,
        ShapeLimits::BINARY,
      )
      .is_err()
    );
    assert!(
      check_v7_pq_128(
        EXTENSION_DEGREE_V7,
        PROTOCOL_VERSION_V7,
        DIGEST_BYTES_BLAKE2B512,
        true,
        &ep1_cp,
        &retired_mla1_lb4,
        ShapeLimits::BINARY,
      )
      .is_err()
    );

    // Finding 15C & P1-2.3 regression: all off-preset, pre-CDHZ25, retired mla=1, and nonzero-cpow bypasses must be REJECTED.
    let off_preset_cases: [(&str, CommitmentParameters, FriParameters); 20] = [
      ("(lb=3, retired mla=1, lfp=0)", inner_cp, retired_mla1_lb3),
      ("(lb=4, retired mla=1, lfp=0)", ep1_cp, retired_mla1_lb4),
      (
        "(lb=3, q=187, cpow=1)",
        inner_cp,
        FriParameters { commit_proof_of_work_bits: 1, ..inner_fp },
      ),
      (
        "(lb=3, q=190, cpow=16)",
        inner_cp,
        FriParameters {
          num_queries: 190,
          commit_proof_of_work_bits: 16,
          ..inner_fp
        },
      ),
      (
        "(lb=4, inner q=142, cpow=1)",
        ep1_cp,
        FriParameters {
          num_queries: V7_INNER_LB4_NUM_QUERIES,
          commit_proof_of_work_bits: 1,
          ..inner_fp
        },
      ),
      (
        "(lb=3, q=158, qpow=32)",
        inner_cp,
        FriParameters {
          num_queries: 158,
          query_proof_of_work_bits: 32,
          ..inner_fp
        },
      ),
      (
        "(lb=4, q=118, qpow=32)",
        ep1_cp,
        FriParameters {
          num_queries: 118,
          query_proof_of_work_bits: 32,
          ..ep1_fp
        },
      ),
      (
        "(lb=3, max_log_arity=3, lfp=0)",
        inner_cp,
        FriParameters {
          max_log_arity: 3,
          log_final_poly_len: 0,
          ..inner_fp
        },
      ),
      (
        "(lb=4, log_final_poly_len=0)",
        ep1_cp,
        FriParameters { log_final_poly_len: 0, ..ep1_fp },
      ),
      (
        "(lb=3, q=185, qpow=28)",
        inner_cp,
        FriParameters { num_queries: 185, ..inner_fp },
      ),
      (
        "(lb=3, q=186, qpow=28)",
        inner_cp,
        FriParameters { num_queries: 186, ..inner_fp },
      ),
      (
        "(lb=3, q=187, qpow=32)",
        inner_cp,
        FriParameters { query_proof_of_work_bits: 32, ..inner_fp },
      ),
      (
        "(lb=3, log_final_poly_len=5)",
        inner_cp,
        FriParameters { log_final_poly_len: 5, ..inner_fp },
      ),
      (
        "(lb=4, inner q=140, qpow=28)",
        ep1_cp,
        FriParameters { num_queries: 140, ..inner_fp },
      ),
      (
        "(lb=4, inner q=141, qpow=28)",
        ep1_cp,
        FriParameters { num_queries: 141, ..inner_fp },
      ),
      (
        "(lb=4, q=130, qpow=28)",
        ep1_cp,
        FriParameters { num_queries: 130, ..ep1_fp },
      ),
      (
        "(lb=4, q=135, qpow=28)",
        ep1_cp,
        FriParameters { num_queries: 135, ..ep1_fp },
      ),
      (
        "(lb=4, q=137, qpow=28)",
        ep1_cp,
        FriParameters { num_queries: 137, ..ep1_fp },
      ),
      (
        "(lb=4, q=136, qpow=32)",
        ep1_cp,
        FriParameters { query_proof_of_work_bits: 32, ..ep1_fp },
      ),
      (
        "(lb=4, cpow=1)",
        ep1_cp,
        FriParameters { commit_proof_of_work_bits: 1, ..ep1_fp },
      ),
    ];
    for (label, cp, fp) in off_preset_cases {
      let err = match check_v7_pq_128(
        EXTENSION_DEGREE_V7,
        PROTOCOL_VERSION_V7,
        DIGEST_BYTES_BLAKE2B512,
        true,
        &cp,
        &fp,
        wide4,
      ) {
        Err(err) => err,
        Ok(()) => panic!("off-preset {label} must be rejected"),
      };
      assert!(
        err.contains("outside proved preset")
          || err.contains("outside proved CDHZ25 presets"),
        "{label}: unexpected err: {err}"
      );
    }

    // Structural / profile-floor negative controls.
    assert!(
      check_v7_pq_128(
        EXTENSION_DEGREE_V7,
        PROTOCOL_VERSION_V7,
        DIGEST_BYTES_BLAKE2B512,
        true,
        &ep1_cp,
        &ep1_fp,
        ShapeLimits::BINARY,
      )
      .is_err()
    );
    assert!(
      check_v7_pq_128(
        EXTENSION_DEGREE_V6,
        PROTOCOL_VERSION_V7,
        DIGEST_BYTES_BLAKE2B512,
        true,
        &inner_cp,
        &inner_fp,
        wide4,
      )
      .is_err()
    );
    // Strict P1-2.3 parity: `extDegree = 6` (`Fp^6`) is rejected until implemented end-to-end.
    assert!(
      check_v7_pq_128(
        6,
        PROTOCOL_VERSION_V7,
        DIGEST_BYTES_BLAKE2B512,
        true,
        &inner_cp,
        &inner_fp,
        wide4,
      )
      .is_err()
    );
    assert!(
      check_v7_pq_128(
        EXTENSION_DEGREE_V7,
        PROTOCOL_VERSION_V6,
        DIGEST_BYTES_BLAKE2B512,
        true,
        &inner_cp,
        &inner_fp,
        wide4,
      )
      .is_err()
    );
    assert!(
      check_v7_pq_128(
        EXTENSION_DEGREE_V7,
        PROTOCOL_VERSION_V7,
        DIGEST_BYTES_BLAKE3_256,
        true,
        &inner_cp,
        &inner_fp,
        wide4,
      )
      .is_err()
    );
    assert!(
      check_v7_pq_128(
        EXTENSION_DEGREE_V7,
        PROTOCOL_VERSION_V7,
        DIGEST_BYTES_BLAKE2B512,
        false,
        &inner_cp,
        &inner_fp,
        wide4,
      )
      .is_err()
    );
  }

  #[test]
  fn v7_linear_tensor_cap_enforces_sharp_qrom_q1_budget() {
    assert_eq!(v7_linear_tensor_cap(3), Some(V7_INNER_LINEAR_TENSOR_CAP));
    assert_eq!(v7_linear_tensor_cap(4), Some(V7_EP1_LINEAR_TENSOR_CAP));
    assert_eq!(v7_linear_tensor_cap(2), None);
    assert_eq!(v7_max_log_degree(3, false), Some(25));
    assert_eq!(v7_max_log_degree(3, true), Some(24));
    assert_eq!(v7_max_log_degree(4, false), Some(23));
    assert_eq!(v7_max_log_degree(4, true), Some(22));
    assert_eq!(v7_max_log_degree(2, false), None);

    let mk =
      |k_col: usize, k_open: usize, log_max_height: usize| ShardTensorMetrics {
        max_width: u32::try_from(k_col)
          .ok()
          .and_then(|s| 1usize.checked_shl(s))
          .unwrap_or(usize::MAX),
        max_openings_per_height: u32::try_from(k_open)
          .ok()
          .and_then(|s| 1usize.checked_shl(s))
          .unwrap_or(usize::MAX),
        log_max_height,
        k_col,
        k_open,
        log_volume: k_col + k_open + log_max_height,
      };

    // Inner (lb=3, cap 2^33): K=32, H=28 (32 * 2^28 = 2^33) passes;
    // K=16, H=29 (16 * 2^29 = 2^33) passes; K=17, H=29 (> 2^33) rejected.
    check_v7_linear_tensor_cap(&mk(16, 16, 28), V7_INNER_LINEAR_TENSOR_CAP)
      .unwrap();
    check_v7_linear_tensor_cap(&mk(8, 8, 29), V7_INNER_LINEAR_TENSOR_CAP)
      .unwrap();
    let err =
      check_v7_linear_tensor_cap(&mk(9, 8, 29), V7_INNER_LINEAR_TENSOR_CAP)
        .expect_err("17 * 2^29 > 2^33 must be rejected");
    assert!(err.contains("v7 linear tensor-PCS cap"), "{err}");

    // EP1 (lb=4, cap 2^32): K=32, H=27 (32 * 2^27 = 2^32) passes;
    // K=17, H=28 (> 2^32) and K=32, H=32 (2^37 > 2^32) rejected.
    check_v7_linear_tensor_cap(&mk(16, 16, 27), V7_EP1_LINEAR_TENSOR_CAP)
      .unwrap();
    let err =
      check_v7_linear_tensor_cap(&mk(9, 8, 28), V7_EP1_LINEAR_TENSOR_CAP)
        .expect_err("17 * 2^28 > 2^32 must be rejected");
    assert!(err.contains("v7 linear tensor-PCS cap"), "{err}");
    let err =
      check_v7_linear_tensor_cap(&mk(16, 16, 32), V7_EP1_LINEAR_TENSOR_CAP)
        .expect_err("32 * 2^32 = 2^37 > 2^32 must be rejected");
    assert!(err.contains("v7 linear tensor-PCS cap"), "{err}");

    // Tier-2 shape fail-closed (K > 32, H > 32, or overflow).
    assert!(
      check_v7_linear_tensor_cap(&mk(17, 16, 10), V7_INNER_LINEAR_TENSOR_CAP)
        .unwrap_err()
        .contains("Tier-2")
    );
    assert!(
      check_v7_linear_tensor_cap(&mk(1, 0, 33), V7_INNER_LINEAR_TENSOR_CAP)
        .unwrap_err()
        .contains("Tier-2")
    );
    assert_eq!(mk(1, 0, 128).linear_product(), None);
    assert!(
      check_v7_linear_tensor_cap(&mk(1, 0, 128), V7_INNER_LINEAR_TENSOR_CAP)
        .is_err()
    );
  }

  #[test]
  fn v7_zk_seed_enforces_32_byte_floor() {
    assert!(check_v7_zk_seed(&[]).is_err());
    assert!(check_v7_zk_seed(&[0x42; 16]).is_err());
    assert!(check_v7_zk_seed(&[0x42; 31]).is_err());
    // Degenerate / zero / constant / low-diversity seeds must fail closed (P1-1).
    let zero_err = check_v7_zk_seed(&[0x00; 32]).unwrap_err();
    assert!(zero_err.contains("all-zero"), "{zero_err}");
    assert!(check_v7_zk_seed(&[0x42; 32]).is_err());
    assert!(check_v7_zk_seed(&[0xFF; 64]).is_err());
    let alt_2: Vec<u8> = (0..32).map(|i| if i % 2 == 0 { 0x00 } else { 0xFF }).collect();
    assert!(check_v7_zk_seed(&alt_2).is_err());
    let alt_3: Vec<u8> = (0..32).map(|i| u8::try_from(i % 3).unwrap()).collect();
    assert!(check_v7_zk_seed(&alt_3).is_err());
    // Non-degenerate 32-byte and 64-byte seeds accepted.
    let ok32: [u8; 32] = core::array::from_fn(|i| u8::try_from((i * 37 + 11) & 0xFF).unwrap());
    let ok64: [u8; 64] = core::array::from_fn(|i| u8::try_from((i * 53 + 7) & 0xFF).unwrap());
    check_v7_zk_seed(&ok32).unwrap();
    check_v7_zk_seed(&ok64).unwrap();
  }
}
