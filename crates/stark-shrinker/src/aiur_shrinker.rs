//! Endpoint 1: 100% Lean-Compiled Aiur Native `Fp^3` STARK Shrinker
//! (`IXSTARK6\0` v3 envelope) — zero hand-written Rust circuits.
//!
//! An opt-in alternative to the default hand-written Plonkish FRI shrinker
//! (`plonkish.rs`, `IXSTARK6\0` v2) built as an all-Aiur Goldilocks `Fp^3`
//! FRI pipeline:
//!
//! - **100% Lean-compiled verifier circuits**: executes Lean-verified Aiur
//!   programs (`CompressWrap::verify_root` / `MultiStark::verify_multi_stark_proof`),
//!   preferring Lean's `WideExport` (`lean-wide-v1`) with FRI-tailored aggressive
//!   function grouping (`MultiStark/StarkShrink.lean`: 6 balanced-width groups +
//!   2 isolated singletons + shared map tables + fixed scalar ROM tables with
//!   **zero `MEMSEG` boundary leakage**).
//! - **2-hop pipeline for full-scale (`CheckEnv`) `IXAGGR2` roots**:
//!   - **Hop 1 (Normalize/Compress, transparent `v6`, `lb=2, q=128, qpow=20, mla=1, lfp=0`)**:
//!     Runs Lean `WideExport` `CompressWrap` to verify
//!     any arbitrary 59-circuit `IXAGGR2` root into a compact, single-shard,
//!     33-circuit `BatchProof` with pinned `Hop1Pin`.
//!   - **Hop 2 (Final Outer Shrink, `v6` or `v6-zk`, `OuterFriParams` `lb=4, mla=3, lfp=8`)**:
//!     Runs Lean `WideExport` `StarkShrink` (`WideOuterBackend`) with FRI-arity
//!     height alignment (`(max_log - log_h) % max_log_arity == 0`), `compact-v1`
//!     canonical encoding, zero `MEMSEG` fixed ROM tables, and the unified
//!     streaming / CUDA spilled prover path.
//! - **1-hop pipeline for compact / single-shard roots (`Catalog`, small tests)**:
//!   Verifies the inner `v6` proof directly in Hop 2 (`hops = 1`) without an
//!   intermediate normalization hop.
//! - **Fail-closed verifier (`AiurStarkShrinkerVerifier`)**: independently pins
//!   `shrinker_vk_digest` (covering mode, `OuterFriParams`, codec, hops,
//!   lowering, entrypoint, optional `Hop1Pin`, outer `system.vk_digest`, and
//!   preprocessed roots), enforces Protocol `v6`/`v6-zk`, `Fp^3`,
//!   `FriBatching::Tensor`, 128-bit finite-`m` Johnson + 80-bit UD + 220-bit
//!   conjectured floor, and rejects wrong claims, downgrades, cross-mode
//!   replays, non-canonical payloads, and trailing bytes.

use crate::{
  breakdown::{self, ProofBreakdown},
  compact_codec,
  envelope::{
    AIUR_WIDE_ENVELOPE_VERSION, AiurLowering, COMPRESS_WRAP_ENTRYPOINT,
    ENTRYPOINT, ENVELOPE_MAGIC, EXTENSION_DEGREE, FRI_BATCHING_TENSOR,
    PROTOCOL_VERSION, ShrinkMode, is_shrunk,
  },
  plonkish::OuterFriParams,
  public_args,
};
use aiur::{
  artifact::Package,
  bytecode::CheckedProgram,
  field::NativeField,
  trace::{
    TracePlan,
    stark::{
      Backend, BatchProof, CircuitStatistics, Parameters, Proof, RomLayout,
      VerifyingKey, ZkProof,
      wide::{Export, WideOuterBackend, WideOuterConfig, WideOuterProof},
    },
  },
};
use multi_stark::{
  p3_adapter::zk::ZK_RANDOMIZER_WIDTH,
  p3_field::{PrimeCharacteristicRing, PrimeField64},
  types::Val,
};
use stark_key::security::min_zk_log_degree_for_arity;
use stark_verifier::compress_wrap::{
  self, Capacities, Layout, Statement, WideExporter, Wrapper,
};
use std::{path::Path, sync::Arc, time::Instant};

pub use stark_verifier::compress_wrap::{
  Exporter as WideExportTool, Layout as Hop1Layout,
};

type Field = NativeField<Val>;
type Program = CheckedProgram<Field>;

/// Wire tag for standard `bincode` `Proof::to_bytes()` payload encoding.
pub const AIUR_CODEC_BINCODE: u8 = 0;

/// Wire tag for canonical fixed-shape `compact_codec` payload encoding.
pub const AIUR_CODEC_COMPACT_V1: u8 = 1;

/// Domain-separation context for independent v3 Aiur shrinker VK pinning.
const AIUR_SHRINKER_VK_CONTEXT: &str = "ix/stark-shrinker/aiur-wide/v3/vk";

/// Maximum supported recursion hops for the v3 Aiur STARK shrinker.
pub const MAX_AIUR_HOPS: u8 = 2;

/// Default outer FRI parameters for `ix compress --stark-128` / `--stark-128-zk`
/// (`lb=4, q=58, qpow=28, mla=3, lfp=8`: 141.39b Johnson, 80.90b UD, 260b conj).
pub const AIUR_DEFAULT_PARAMS: OuterFriParams =
  OuterFriParams::COMPACT_400KB_BALANCED;

/// Fast-PoW outer FRI parameters avoiding `qpow=28` CPU geometric-tail variance
/// (`lb=4, q=62, qpow=24, mla=3, lfp=8`: 145.21b Johnson, 80.54b UD, 272b conj;
/// 16x less expected grinding than `qpow=28` for 4 more queries).
pub const AIUR_FAST_PARAMS: OuterFriParams = OuterFriParams::COMPACT_400KB_FAST;

/// Ultra-compact outer FRI parameters for `--compact`
/// (`lb=4, q=55, qpow=30, mla=3, lfp=8`: 137.53b Johnson, 80.16b UD, 250b conj).
pub const AIUR_COMPACT_PARAMS: OuterFriParams =
  OuterFriParams::ULTRA_COMPACT_400KB_ZK;

/// `(mode, params)` pairs a v3 verifier admits. The verifier is built from
/// the matching constant, never from parameters read out of the envelope.
pub const AIUR_PROFILES: [(ShrinkMode, OuterFriParams); 6] = [
  (ShrinkMode::Stark128, AIUR_DEFAULT_PARAMS),
  (ShrinkMode::Stark128, AIUR_FAST_PARAMS),
  (ShrinkMode::Stark128, AIUR_COMPACT_PARAMS),
  (ShrinkMode::Stark128Zk, AIUR_DEFAULT_PARAMS),
  (ShrinkMode::Stark128Zk, AIUR_FAST_PARAMS),
  (ShrinkMode::Stark128Zk, AIUR_COMPACT_PARAMS),
];

/// The admitted profile in `admitted` equal to the header's `(mode, params)`.
pub fn admitted_aiur_profile(
  header: &AiurShrinkHeader,
  admitted: &[(ShrinkMode, OuterFriParams)],
) -> Result<(ShrinkMode, OuterFriParams), String> {
  admitted
    .iter()
    .copied()
    .find(|&(mode, params)| mode == header.mode && params == header.params)
    .ok_or_else(|| {
      format!(
        "{} v3 envelope under outer FRI parameters {:?} is not an admitted Aiur shrinker profile (admitted: {admitted:?})",
        header.mode.cli_flag(),
        header.params
      )
    })
}

/// Fixed binary header size in bytes for `IXSTARK6\0` v3 envelopes.
pub const AIUR_WIDE_HEADER_LEN: usize = 9 // magic "IXSTARK6\0"
  + 2 // envelope_version = 3
  + 2 // protocol_version = 6
  + 2 // extension_degree = 3
  + 1 // mode_tag (1=v6, 2=v6-zk)
  + 1 // fri_batching = 1 (Tensor)
  + 1 // payload_codec (0=bincode, 1=compact-v1)
  + 1 // hops (1 or 2)
  + 1 // lowering (1=lean-wide-v1, 2=compiled-trace-v1, 3=lean-tiling2-v1)
  + 2 * 9 // lb, cap, lfp, mla, q, cpow, qpow, zk_randomizer_width, min_log_degree
  + 32 * 3 // shrinker_vk_digest, inner_vk_digest, claim_digest
  + 8; // proof_len

/// Which Lean Aiur recursive verifier entrypoint the outer circuit invokes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AiurEntrypoint {
  /// `CompressWrap::verify_root(0^8, statement_digest)` (preferred; binds
  /// `BLAKE3("ix/compress-wrap/v1\0" || inner_vk_digest || claims_digest)`).
  CompressWrapVerifyRoot,
  /// `MultiStark::verify_multi_stark_proof(inner_vk_words, claim_digest_words)`.
  VerifyMultiStarkProof,
}

impl AiurEntrypoint {
  pub const fn name(self) -> &'static str {
    match self {
      Self::CompressWrapVerifyRoot => COMPRESS_WRAP_ENTRYPOINT,
      Self::VerifyMultiStarkProof => ENTRYPOINT,
    }
  }

  /// Detect the preferred entrypoint exposed by `program`.
  pub fn detect(program: &Program) -> Result<Self, String> {
    if program.entry(COMPRESS_WRAP_ENTRYPOINT).is_ok() {
      Ok(Self::CompressWrapVerifyRoot)
    } else if program.entry(ENTRYPOINT).is_ok() {
      Ok(Self::VerifyMultiStarkProof)
    } else {
      Err(format!(
        "Aiur package exposes neither `{COMPRESS_WRAP_ENTRYPOINT}` nor `{ENTRYPOINT}`"
      ))
    }
  }

  /// Build the 16 public field arguments expected by this entrypoint.
  pub fn args(
    self,
    inner_vk_digest: &[u8; 32],
    claim_digest: &[u8; 32],
  ) -> Vec<Val> {
    match self {
      Self::CompressWrapVerifyRoot => {
        let stmt = Statement {
          key_digest: *inner_vk_digest,
          claims_digest: *claim_digest,
        };
        stmt.arguments().into_iter().map(Val::from_u64).collect()
      },
      Self::VerifyMultiStarkProof => public_args(inner_vk_digest, claim_digest),
    }
  }
}

/// Independently pinned identity of the Hop-1 `CompressWrap` normalizer in
/// 2-hop mode. Bound into `shrinker_vk_digest` so the verifier can reconstruct
/// `hop1_claim -> hop2_stmt -> outer_claim` in microseconds without loading
/// Hop 1's prover key.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Hop1Pin {
  /// `BLAKE3(hop1_verifying_key_bytes)`.
  pub vk_digest: [u8; 32],
  /// `CALL` channel tag (word 0 of Hop 1's 18-word claim).
  pub entry_call_channel: u64,
  /// Callable index of `CompressWrap::verify_root` in Hop 1 (word 1 of claim).
  pub entry_fn_index: u64,
}

impl Hop1Pin {
  /// Extract the canonical [`Hop1Pin`] from a constructed [`Wrapper`].
  pub fn from_wrapper(wrapper: &Wrapper) -> Result<Self, String> {
    let dummy = Statement { key_digest: [0; 32], claims_digest: [0; 32] };
    let claim = wrapper.claim_for(&dummy)?;
    if claim.len() != 18 {
      return Err(format!(
        "Hop-1 CompressWrap must expose an 18-word claim (got {})",
        claim.len()
      ));
    }
    Ok(Self {
      vk_digest: *wrapper.key_digest(),
      entry_call_channel: claim[0].as_canonical_u64(),
      entry_fn_index: claim[1].as_canonical_u64(),
    })
  }

  /// Deterministically reconstruct Hop 1's 18-word public claim for `root_stmt`.
  pub fn claim_for(&self, root_stmt: &Statement) -> Vec<Val> {
    let mut claim = Vec::with_capacity(18);
    claim.push(Val::from_u64(self.entry_call_channel));
    claim.push(Val::from_u64(self.entry_fn_index));
    claim.extend(root_stmt.arguments().into_iter().map(Val::from_u64));
    claim
  }

  /// Deterministically compute the Hop-2 statement binding `(root_vk_digest,
  /// root_claims_digest)` through this pinned Hop-1 normalizer.
  pub fn hop2_statement(
    &self,
    root_vk_digest: [u8; 32],
    root_claims_digest: [u8; 32],
  ) -> Statement {
    let root_stmt = Statement {
      key_digest: root_vk_digest,
      claims_digest: root_claims_digest,
    };
    let hop1_claim = self.claim_for(&root_stmt);
    let hop1_claims_bytes = stark_verifier::claims_bytes(&[hop1_claim]);
    let hop1_claims_digest = *blake3::hash(&hop1_claims_bytes).as_bytes();
    Statement { key_digest: self.vk_digest, claims_digest: hop1_claims_digest }
  }
}

/// Tuning options for [`AiurStarkShrinker`] and [`AiurStarkShrinkerVerifier`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AiurShrinkerOptions {
  /// Use lossless canonical `compact_codec` wire encoding (`true`, recommended)
  /// instead of verbose `bincode` Fixint (`false`).
  pub compact_encoding: bool,
  /// Align active trace and fixed-table heights to
  /// `max_log - k * params.max_log_arity` to eliminate forced low-arity FRI
  /// commit rounds.
  pub align_heights_to_fri_arity: bool,
  /// Optional explicit FRI-arity alignment anchor (`max_log`). When `None`,
  /// derived deterministically from the `WideExport` table capacities (default
  /// `20` for 2-hop / `21` for 1-hop) or the dynamic peak in standalone mode.
  pub align_max_log: Option<usize>,
  /// Optional cell cap (`width * height`) above which dynamic circuits skip
  /// arity padding (while still obeying `min_outer_log_height`), preventing
  /// ultra-wide circuits like `Blake3::compress` from doubling LDE RAM.
  pub max_align_cells: Option<usize>,
  /// Prove every circuit active at its exact aligned export capacity so outer
  /// `active`/`log_degrees` are 100% witness-independent.
  pub fixed_outer_shape: bool,
  /// Hop-1 `CompressWrap` STARK parameters for 2-hop mode (default:
  /// `Parameters::DEFAULT = (lb=2, q=128, qpow=20, mla=1, lfp=0)`).
  pub hop1_params: Parameters,
  /// Optional explicit per-circuit `log_heights` (in Lean `wide_order`) for
  /// `WideExport` ROM capacities. When `None`, derived deterministically from
  /// the program's ROM widths via [`default_wide_capacities_log`].
  pub wide_capacities_log: Option<Vec<u8>>,
  /// Enforce the full 128-bit production security floor (`true` in production).
  pub enforce_security_floor: bool,
}

impl Default for AiurShrinkerOptions {
  fn default() -> Self {
    Self {
      compact_encoding: true,
      align_heights_to_fri_arity: true,
      align_max_log: None,
      max_align_cells: Some(1usize << 28),
      fixed_outer_shape: false,
      hop1_params: Parameters::DEFAULT,
      wide_capacities_log: None,
      enforce_security_floor: true,
    }
  }
}

/// Validated metadata header of an `IXSTARK6\0` v3 Aiur shrunk proof envelope.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AiurShrinkHeader {
  pub mode: ShrinkMode,
  pub params: OuterFriParams,
  pub compact_encoding: bool,
  pub hops: u8,
  pub lowering: AiurLowering,
  pub zk_randomizer_width: u16,
  pub min_log_degree: u16,
  pub shrinker_vk_digest: [u8; 32],
  pub inner_vk_digest: [u8; 32],
  pub claim_digest: [u8; 32],
  pub proof_len: u64,
}

/// Complete decoded `IXSTARK6\0` v3 Aiur shrunk proof envelope.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AiurShrinkEnvelope {
  pub header: AiurShrinkHeader,
  pub proof_bytes: Vec<u8>,
}

/// Independently derive the canonical v3 Aiur shrinker verifying-key pin
/// committing to mode, `OuterFriParams`, codec, hops, lowering, ZK parameters,
/// entrypoint identity, optional `Hop1Pin`, outer `system.vk_digest`, and
/// preprocessed Merkle cap roots.
#[allow(clippy::too_many_arguments)]
pub fn compute_aiur_shrinker_vk_digest(
  mode: ShrinkMode,
  params: OuterFriParams,
  compact_encoding: bool,
  hops: u8,
  lowering: AiurLowering,
  zk_randomizer_width: usize,
  min_log_degree: usize,
  entry_call_channel: u64,
  entry_function_index: u64,
  hop1_pin: Option<&Hop1Pin>,
  system_vk_digest: &[u8; 32],
  preprocessed_roots: Option<&[[u8; 32]]>,
) -> Result<[u8; 32], String> {
  if hops == 0 || hops > MAX_AIUR_HOPS {
    return Err(format!(
      "invalid v3 Aiur hop count {hops} (expected 1..={MAX_AIUR_HOPS})"
    ));
  }
  if (hops == 2) != hop1_pin.is_some() {
    return Err(format!(
      "hop1_pin presence ({}) must match hops == 2 (got hops={hops})",
      hop1_pin.is_some()
    ));
  }
  let cp = params.commitment();
  let fp = params.fri();
  let mut hasher = blake3::Hasher::new_derive_key(AIUR_SHRINKER_VK_CONTEXT);
  hasher.update(&AIUR_WIDE_ENVELOPE_VERSION.to_le_bytes());
  hasher.update(&mode.tag().to_le_bytes());
  hasher.update(&PROTOCOL_VERSION.to_le_bytes());
  hasher.update(&EXTENSION_DEGREE.to_le_bytes());
  hasher.update(&[FRI_BATCHING_TENSOR]);
  hasher.update(&[if compact_encoding {
    AIUR_CODEC_COMPACT_V1
  } else {
    AIUR_CODEC_BINCODE
  }]);
  hasher.update(&[hops]);
  hasher.update(&[lowering.tag()]);
  for value in [
    cp.log_blowup,
    cp.cap_height,
    fp.log_final_poly_len,
    fp.max_log_arity,
    fp.num_queries,
    fp.commit_proof_of_work_bits,
    fp.query_proof_of_work_bits,
    zk_randomizer_width,
    min_log_degree,
  ] {
    let word = u16::try_from(value).map_err(|err| {
      format!("v3 Aiur shrinker VK parameter {value} exceeds u16: {err}")
    })?;
    hasher.update(&word.to_le_bytes());
  }
  hasher.update(&entry_call_channel.to_le_bytes());
  hasher.update(&entry_function_index.to_le_bytes());
  match hop1_pin {
    None => {
      hasher.update(&[0u8]);
    },
    Some(pin) => {
      hasher.update(&[1u8]);
      hasher.update(&pin.vk_digest);
      hasher.update(&pin.entry_call_channel.to_le_bytes());
      hasher.update(&pin.entry_fn_index.to_le_bytes());
    },
  }
  hasher.update(system_vk_digest);
  match preprocessed_roots {
    None => {
      hasher.update(&[0u8]);
    },
    Some(roots) => {
      let count = u16::try_from(roots.len()).map_err(|err| {
        format!("preprocessed root count {} exceeds u16: {err}", roots.len())
      })?;
      hasher.update(&[1u8]);
      hasher.update(&count.to_le_bytes());
      for root in roots {
        hasher.update(root);
      }
    },
  }
  Ok(*hasher.finalize().as_bytes())
}

fn read_u16_le(bytes: &[u8], pos: &mut usize) -> Result<u16, String> {
  let end = pos.checked_add(2).ok_or("v3 header offset overflow")?;
  let slice =
    bytes.get(*pos..end).ok_or("truncated IXSTARK6 v3 envelope header")?;
  *pos = end;
  Ok(u16::from_le_bytes([slice[0], slice[1]]))
}

fn read_u64_le(bytes: &[u8], pos: &mut usize) -> Result<u64, String> {
  let end = pos.checked_add(8).ok_or("v3 header offset overflow")?;
  let slice =
    bytes.get(*pos..end).ok_or("truncated IXSTARK6 v3 envelope header")?;
  *pos = end;
  Ok(u64::from_le_bytes(slice.try_into().expect("8-byte slice")))
}

fn read_array32(bytes: &[u8], pos: &mut usize) -> Result<[u8; 32], String> {
  let end = pos.checked_add(32).ok_or("v3 header offset overflow")?;
  let slice =
    bytes.get(*pos..end).ok_or("truncated IXSTARK6 v3 envelope header")?;
  *pos = end;
  Ok(slice.try_into().expect("32-byte slice"))
}

/// Parse and strictly validate the header of an `IXSTARK6\0` v3 Aiur envelope
/// without allocating the proof payload.
pub fn peek_aiur_header(bytes: &[u8]) -> Result<AiurShrinkHeader, String> {
  if bytes.len() < AIUR_WIDE_HEADER_LEN {
    return Err(format!(
      "IXSTARK6 v3 envelope too short ({} bytes, minimum {AIUR_WIDE_HEADER_LEN})",
      bytes.len()
    ));
  }
  if !is_shrunk(bytes) {
    return Err("invalid magic: expected IXSTARK6\\0 envelope".into());
  }
  let mut pos = ENVELOPE_MAGIC.len();
  let envelope_version = read_u16_le(bytes, &mut pos)?;
  if envelope_version != AIUR_WIDE_ENVELOPE_VERSION {
    return Err(format!(
      "unsupported IXSTARK6 envelope version {envelope_version} (expected {AIUR_WIDE_ENVELOPE_VERSION} for v3 Aiur shrinker)"
    ));
  }
  let protocol_version = read_u16_le(bytes, &mut pos)?;
  if protocol_version != PROTOCOL_VERSION {
    return Err(format!(
      "unsupported STARK protocol version {protocol_version}: Protocol v5 is retired; only Protocol v6 ({PROTOCOL_VERSION}) is accepted"
    ));
  }
  let extension_degree = read_u16_le(bytes, &mut pos)?;
  if extension_degree != EXTENSION_DEGREE {
    return Err(format!(
      "unsupported extension degree {extension_degree}: Fp^2 is retired; only Fp^3 ({EXTENSION_DEGREE}) is accepted"
    ));
  }
  let mode = ShrinkMode::from_tag(bytes[pos])?;
  pos += 1;
  let fri_batching = bytes[pos];
  pos += 1;
  if fri_batching != FRI_BATCHING_TENSOR {
    return Err(format!(
      "unsupported FRI batching tag {fri_batching}: only FriBatching::Tensor ({FRI_BATCHING_TENSOR}) is accepted"
    ));
  }
  let codec_tag = bytes[pos];
  pos += 1;
  let compact_encoding = match codec_tag {
    AIUR_CODEC_BINCODE => false,
    AIUR_CODEC_COMPACT_V1 => true,
    other => {
      return Err(format!(
        "unsupported IXSTARK6 v3 payload codec tag {other} (expected 0=bincode or 1=compact-v1)"
      ));
    },
  };
  let hops = bytes[pos];
  pos += 1;
  if hops == 0 || hops > MAX_AIUR_HOPS {
    return Err(format!(
      "unsupported IXSTARK6 v3 hop count {hops} (expected 1..={MAX_AIUR_HOPS})"
    ));
  }
  let lowering = AiurLowering::from_tag(bytes[pos])?;
  pos += 1;
  if lowering == AiurLowering::LeanTiling2V1 {
    return Err(
      "IXSTARK6 v3 lowering lean-tiling2-v1 is reserved for future Goldilocks TilingExport2 benchmarking and is not enabled yet"
        .into(),
    );
  }
  let log_blowup = usize::from(read_u16_le(bytes, &mut pos)?);
  let cap_height = usize::from(read_u16_le(bytes, &mut pos)?);
  let log_final_poly_len = usize::from(read_u16_le(bytes, &mut pos)?);
  let max_log_arity = usize::from(read_u16_le(bytes, &mut pos)?);
  let num_queries = usize::from(read_u16_le(bytes, &mut pos)?);
  let commit_pow_bits = usize::from(read_u16_le(bytes, &mut pos)?);
  let query_pow_bits = usize::from(read_u16_le(bytes, &mut pos)?);
  let zk_randomizer_width = read_u16_le(bytes, &mut pos)?;
  let min_log_degree = read_u16_le(bytes, &mut pos)?;
  let shrinker_vk_digest = read_array32(bytes, &mut pos)?;
  let inner_vk_digest = read_array32(bytes, &mut pos)?;
  let claim_digest = read_array32(bytes, &mut pos)?;
  let proof_len = read_u64_le(bytes, &mut pos)?;
  debug_assert_eq!(pos, AIUR_WIDE_HEADER_LEN);

  let params = OuterFriParams {
    log_blowup,
    num_queries,
    commit_proof_of_work_bits: commit_pow_bits,
    query_proof_of_work_bits: query_pow_bits,
    cap_height,
    max_log_arity,
    log_final_poly_len,
  };
  params.check().map_err(|e| {
    format!("IXSTARK6 v3 parameters below 128-bit security floor: {e}")
  })?;

  match mode {
    ShrinkMode::Stark128 => {
      if zk_randomizer_width != 0 || min_log_degree != 0 {
        return Err(format!(
          "transparent --stark-128 v3 envelope must have zk_randomizer_width=0 and min_log_degree=0 (got {zk_randomizer_width}, {min_log_degree})"
        ));
      }
    },
    ShrinkMode::Stark128Zk => {
      if usize::from(zk_randomizer_width) < ZK_RANDOMIZER_WIDTH {
        return Err(format!(
          "v6-zk v3 envelope randomizer width {zk_randomizer_width} is below minimum {ZK_RANDOMIZER_WIDTH}"
        ));
      }
      if usize::from(zk_randomizer_width) != ZK_RANDOMIZER_WIDTH {
        return Err(format!(
          "unsupported v6-zk v3 randomizer width {zk_randomizer_width} (expected {ZK_RANDOMIZER_WIDTH})"
        ));
      }
      let expected_min = min_zk_log_degree_for_arity(
        num_queries,
        EXTENSION_DEGREE as usize,
        max_log_arity,
      );
      if usize::from(min_log_degree) != expected_min {
        return Err(format!(
          "v6-zk v3 envelope min_log_degree {min_log_degree} does not match required arity-aware floor {expected_min} for num_queries={num_queries}, max_log_arity={max_log_arity}"
        ));
      }
      if log_blowup < 3 {
        return Err(format!(
          "v6-zk v3 shrinker requires log_blowup >= 3 (got {log_blowup})"
        ));
      }
    },
  }

  let proof_len_usize = usize::try_from(proof_len).map_err(|err| {
    format!("IXSTARK6 v3 proof_len overflows platform usize: {err}")
  })?;
  if proof_len_usize == 0 {
    return Err("IXSTARK6 v3 envelope contains empty proof payload".into());
  }
  let expected_total = AIUR_WIDE_HEADER_LEN
    .checked_add(proof_len_usize)
    .ok_or("IXSTARK6 v3 envelope length overflow")?;
  if bytes.len() != expected_total {
    return Err(format!(
      "IXSTARK6 v3 envelope length mismatch: header declares {expected_total} bytes (header {AIUR_WIDE_HEADER_LEN} + proof {proof_len_usize}), got {} bytes",
      bytes.len()
    ));
  }

  Ok(AiurShrinkHeader {
    mode,
    params,
    compact_encoding,
    hops,
    lowering,
    zk_randomizer_width,
    min_log_degree,
    shrinker_vk_digest,
    inner_vk_digest,
    claim_digest,
    proof_len,
  })
}

impl AiurShrinkEnvelope {
  pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
    let header = peek_aiur_header(bytes)?;
    let proof_bytes = bytes[AIUR_WIDE_HEADER_LEN..].to_vec();
    Ok(Self { header, proof_bytes })
  }

  pub fn to_bytes(&self) -> Result<Vec<u8>, String> {
    let proof_len = u64::try_from(self.proof_bytes.len())
      .map_err(|err| format!("proof length exceeds u64: {err}"))?;
    if proof_len != self.header.proof_len {
      return Err(
        "v3 envelope header proof_len disagrees with proof_bytes length".into(),
      );
    }
    let cp = self.header.params.commitment();
    let fp = self.header.params.fri();
    let mut out =
      Vec::with_capacity(AIUR_WIDE_HEADER_LEN + self.proof_bytes.len());
    out.extend_from_slice(ENVELOPE_MAGIC);
    out.extend_from_slice(&AIUR_WIDE_ENVELOPE_VERSION.to_le_bytes());
    out.extend_from_slice(&PROTOCOL_VERSION.to_le_bytes());
    out.extend_from_slice(&EXTENSION_DEGREE.to_le_bytes());
    out.push(self.header.mode.tag());
    out.push(FRI_BATCHING_TENSOR);
    out.push(if self.header.compact_encoding {
      AIUR_CODEC_COMPACT_V1
    } else {
      AIUR_CODEC_BINCODE
    });
    out.push(self.header.hops);
    out.push(self.header.lowering.tag());
    for value in [
      cp.log_blowup,
      cp.cap_height,
      fp.log_final_poly_len,
      fp.max_log_arity,
      fp.num_queries,
      fp.commit_proof_of_work_bits,
      fp.query_proof_of_work_bits,
    ] {
      let word = u16::try_from(value)
        .map_err(|err| format!("parameter {value} exceeds u16: {err}"))?;
      out.extend_from_slice(&word.to_le_bytes());
    }
    out.extend_from_slice(&self.header.zk_randomizer_width.to_le_bytes());
    out.extend_from_slice(&self.header.min_log_degree.to_le_bytes());
    out.extend_from_slice(&self.header.shrinker_vk_digest);
    out.extend_from_slice(&self.header.inner_vk_digest);
    out.extend_from_slice(&self.header.claim_digest);
    out.extend_from_slice(&proof_len.to_le_bytes());
    debug_assert_eq!(out.len(), AIUR_WIDE_HEADER_LEN);
    out.extend_from_slice(&self.proof_bytes);
    Ok(out)
  }
}

fn hex_digest(digest: &[u8; 32]) -> String {
  blake3::Hash::from_bytes(*digest).to_hex().to_string()
}

/// Verified metadata and honest trust/ZK posture returned by v3 Aiur
/// verification.
#[derive(Clone, Debug)]
pub struct AiurShrinkVerifyReport {
  pub mode: ShrinkMode,
  pub params: OuterFriParams,
  pub compact_encoding: bool,
  pub hops: u8,
  pub lowering: AiurLowering,
  pub shrinker_vk_digest: [u8; 32],
  pub inner_vk_digest: [u8; 32],
  pub claim_digest: [u8; 32],
  pub envelope_bytes: usize,
  pub proof_bytes: usize,
  pub verify_ms: f64,
  pub johnson_millibits: usize,
  pub provable_ud_millibits: usize,
  pub conjectured_bits: usize,
  pub zk_randomizer_width: usize,
  pub min_log_degree: usize,
  pub active_circuits: usize,
  pub total_circuits: usize,
}

impl AiurShrinkVerifyReport {
  fn build(
    header: &AiurShrinkHeader,
    envelope_bytes: usize,
    verify_ms: f64,
    active_circuits: usize,
    total_circuits: usize,
  ) -> Self {
    Self {
      mode: header.mode,
      params: header.params,
      compact_encoding: header.compact_encoding,
      hops: header.hops,
      lowering: header.lowering,
      shrinker_vk_digest: header.shrinker_vk_digest,
      inner_vk_digest: header.inner_vk_digest,
      claim_digest: header.claim_digest,
      envelope_bytes,
      proof_bytes: envelope_bytes.saturating_sub(AIUR_WIDE_HEADER_LEN),
      verify_ms,
      johnson_millibits: header.params.johnson_millibits(),
      provable_ud_millibits: header.params.provable_ud_millibits().unwrap_or(0),
      conjectured_bits: header.params.conjectured_bits(),
      zk_randomizer_width: usize::from(header.zk_randomizer_width),
      min_log_degree: usize::from(header.min_log_degree),
      active_circuits,
      total_circuits,
    }
  }

  /// Format a concise, honest trust and zero-knowledge banner for CLI output.
  #[allow(clippy::cast_precision_loss)]
  pub fn banner(&self) -> String {
    let johnson_whole = self.johnson_millibits / 1000;
    let johnson_frac = (self.johnson_millibits % 1000) / 10;
    let ud_whole = self.provable_ud_millibits / 1000;
    let ud_frac = (self.provable_ud_millibits % 1000) / 10;
    let zk_line = match self.mode {
      ShrinkMode::Stark128 => {
        "NON-ZK (transparent witness — no hiding PCS or leaf salting)"
          .to_owned()
      },
      ShrinkMode::Stark128Zk => format!(
        "ZERO-KNOWLEDGE (128-bit statistical+ROM ZK: 2x odd-coset hiding PCS, W_R={} randomizer, 128-bit BLAKE3-CTR leaf salts, telescoping quotient blinding, blinded accumulators, min_log_degree={}, zero MEMSEG)",
        self.zk_randomizer_width, self.min_log_degree
      ),
    };
    let codec = if self.compact_encoding { "compact-v1" } else { "bincode" };
    format!(
      "Endpoint 1 Native Fp^3 Aiur STARK Shrinker ({flag} / {proto}, {hops}-hop, {lowering}, {codec})\n\
       \x20 Circuits  : 100% Lean-compiled Aiur ({active}/{total} circuits, zero hand-written Rust circuits)\n\
       \x20 Field/PCS : Fp^3 = Fp[X]/(X^3 - X - 1) | BLAKE3 derive_key | FriBatching::Tensor\n\
       \x20 Soundness : {johnson_whole}.{johnson_frac:02}b finite-m Johnson (m=16) | {ud_whole}.{ud_frac:02}b provable UD | {conj}b conjectured (lb={lb}, q={q}, mla={mla}, lfp={lfp}, cpow={cpow}, qpow={qpow})\n\
       \x20 Trust     : Post-quantum ready | Transparent (zero trusted setup)\n\
       \x20 Privacy   : {zk_line}\n\
       \x20 Pinned VK : {svk}\n\
       \x20 Inner VK  : {ivk}\n\
       \x20 Claim     : {claim}\n\
       \x20 Proof     : {env} bytes ({kb:.1} KiB; {raw} B payload) | Verified in {ms:.2} ms",
      flag = self.mode.cli_flag(),
      proto = self.mode.protocol_name(),
      hops = self.hops,
      lowering = self.lowering.as_str(),
      active = self.active_circuits,
      total = self.total_circuits,
      conj = self.conjectured_bits,
      lb = self.params.log_blowup,
      q = self.params.num_queries,
      mla = self.params.max_log_arity,
      lfp = self.params.log_final_poly_len,
      cpow = self.params.commit_proof_of_work_bits,
      qpow = self.params.query_proof_of_work_bits,
      svk = hex_digest(&self.shrinker_vk_digest),
      ivk = hex_digest(&self.inner_vk_digest),
      claim = hex_digest(&self.claim_digest),
      env = self.envelope_bytes,
      kb = self.envelope_bytes as f64 / 1024.0,
      raw = self.proof_bytes,
      ms = self.verify_ms,
    )
  }
}

/// Output produced by [`AiurStarkShrinker`], including the self-verified
/// `IXSTARK6\0` v3 envelope, proof-size breakdown, and per-circuit trace
/// dimensions.
#[derive(Clone, Debug)]
pub struct AiurShrinkOutput {
  pub envelope_bytes: Vec<u8>,
  pub report: AiurShrinkVerifyReport,
  pub breakdown: ProofBreakdown,
  pub circuit_dims: Vec<(String, usize, usize)>,
  pub hop1_ms: f64,
  pub outer_prove_ms: f64,
  pub total_prove_ms: f64,
}

/// Deterministic canonical `wide_export` table capacities (log2 heights in
/// `Backend::wide_order`) derived purely from a trusted package's circuit
/// metadata, with generous headroom matching `m16384w64-v3` ROM profiles.
///
/// Both prover and verifier call this identically when no external layout JSON
/// pins custom capacities, ensuring identical `WideExport` preprocessed ROM
/// heights and identical `shrinker_vk_digest`.
pub fn default_wide_capacities_log(
  rows_backend: &Backend<'_, '_, Field>,
  max_log: u8,
) -> Result<Vec<u8>, String> {
  let order = rows_backend.wide_order()?;
  let stats = rows_backend.statistics();
  let mem_by_ci: std::collections::HashMap<usize, usize> = rows_backend
    .memory_circuits()
    .into_iter()
    .map(|(w, ci)| (ci, w))
    .collect();
  let mut out = Vec::with_capacity(order.len());
  for &ci in &order {
    if let Some(&rom_width) = mem_by_ci.get(&ci) {
      // Sized from `m16384w64-v3.layout.json` measurements of CompressWrap on
      // full Init+Std/Mathlib roots (plus headroom for Hop-1 & Hop-2).
      let rom_log: u8 = match rom_width {
        3 => 21,
        10 => 20,
        7 => 19,
        6 | 32 => 17,
        4 => 15,
        34 => 14,
        _ => 11,
      };
      out.push(rom_log.min(max_log));
    } else if stats[ci].preprocessed_height != 0 {
      let log = u8::try_from(stats[ci].preprocessed_height.ilog2())
        .map_err(|e| format!("map table log height overflow: {e}"))?;
      out.push(log);
    } else {
      // Dynamic function circuit capacity bound for `wide_export` lookup bound.
      out.push(max_log);
    }
  }
  Ok(out)
}

fn load_program_and_plan(
  package: Package,
) -> Result<(Vec<u8>, [u8; 32], Arc<Program>, Arc<TracePlan<'static, Field>>), String>
{
  let bytes = package.encode();
  let digest = *blake3::hash(&bytes).as_bytes();
  let (program, trace) = package.traced()?;
  let mut program = program.check_field::<Val>()?;
  program.track_depth(&trace)?;
  let program = Arc::new(program);
  let plan = Arc::new(TracePlan::new(Arc::clone(&program), trace)?);
  Ok((bytes, digest, program, plan))
}

fn export_wide_for_plan(
  package_bytes: &[u8],
  artifact_digest: &[u8; 32],
  plan: &Arc<TracePlan<'static, Field>>,
  entry_name: &str,
  capacities_log: Option<&[u8]>,
  default_max_log: u8,
  exporter: &dyn WideExporter,
) -> Result<Export, String> {
  let rows = Backend::for_batch_on_device_with_rom_layout(
    Arc::clone(plan),
    Parameters::DEFAULT,
    RomLayout::Scalar,
    None,
  )?;
  let heights: Vec<u8> = match capacities_log {
    Some(caps) => caps.to_vec(),
    None => default_wide_capacities_log(&rows, default_max_log)?,
  };
  let capacities: Vec<usize> = heights
    .iter()
    .map(|&log| 1usize.checked_shl(u32::from(log)).filter(|_| log <= 26))
    .collect::<Option<Vec<_>>>()
    .ok_or("wide_export capacity exceeds 2^26")?;
  let digest_hex = blake3::Hash::from(*artifact_digest).to_hex();
  let artifact_path = exporter.artifact(package_bytes, digest_hex.as_str())?;
  let input =
    rows.wide_input(&artifact_path, digest_hex.as_str(), entry_name, &capacities)?;
  let (layout_bytes, fixed_bytes) = exporter.export(&input)?;
  Export::parse(&layout_bytes, &fixed_bytes)
}

#[allow(clippy::too_many_arguments)]
fn build_outer_backend(
  package_bytes: &[u8],
  artifact_digest: &[u8; 32],
  plan: &Arc<TracePlan<'static, Field>>,
  entrypoint: AiurEntrypoint,
  mode: ShrinkMode,
  params: OuterFriParams,
  options: &AiurShrinkerOptions,
  device: Option<i32>,
  keep_prover_key: bool,
  hops: u8,
  exporter: Option<&dyn WideExporter>,
) -> Result<(WideOuterBackend<'static, 'static, Field>, AiurLowering), String> {
  let config = WideOuterConfig {
    commitment: params.commitment(),
    fri: params.fri(),
    is_zk: mode.is_zk(),
    align_heights_to_fri_arity: options.align_heights_to_fri_arity,
    align_max_log: options.align_max_log,
    max_align_cells: options.max_align_cells,
    fixed_outer_shape: options.fixed_outer_shape,
    device,
    keep_prover_key,
    enforce_security_floor: options.enforce_security_floor,
  };
  if let Some(exporter) = exporter {
    let default_max_log: u8 = if hops == 2 { 20 } else { 21 };
    let export = export_wide_for_plan(
      package_bytes,
      artifact_digest,
      plan,
      entrypoint.name(),
      options.wide_capacities_log.as_deref(),
      default_max_log,
      exporter,
    )?;
    let backend =
      WideOuterBackend::from_export(Arc::clone(plan), export, config)?;
    Ok((backend, AiurLowering::LeanWideV1))
  } else {
    let backend =
      WideOuterBackend::from_plan_standalone(Arc::clone(plan), config)?;
    Ok((backend, AiurLowering::CompiledTraceV1))
  }
}

fn extract_entry_ids(
  backend: &WideOuterBackend<'_, '_, Field>,
  entrypoint: AiurEntrypoint,
) -> Result<(u64, u64), String> {
  let dummy_claim = backend.claim(entrypoint.name(), &[Val::ZERO; 16], &[])?;
  if dummy_claim.len() != 18 {
    return Err(format!(
      "outer Aiur entrypoint `{}` must expose an 18-word claim (got {})",
      entrypoint.name(),
      dummy_claim.len()
    ));
  }
  Ok((
    dummy_claim[0].as_canonical_u64(),
    dummy_claim[1].as_canonical_u64(),
  ))
}

/// Fail-closed pre-check of the inner Protocol `v6` proof before executing
/// inside Aiur, rejecting retired `v5`/`Fp^2` keys, malformed claims, or
/// non-canonical/trailing proof bytes up front.
fn validate_inner_v6_proof(
  inner_key_bytes: &[u8],
  inner_claims_bytes: &[u8],
  inner_proof_bytes: &[u8],
) -> Result<([u8; 32], [u8; 32]), String> {
  let vk = VerifyingKey::from_bytes(inner_key_bytes)
    .map_err(|e| format!("invalid inner v6 verifying key: {e}"))?;
  let claims = compress_wrap::decode_claims(inner_claims_bytes)?;
  if claims.is_empty() {
    return Err("inner claims list is empty".into());
  }
  let proof = BatchProof::from_bytes(inner_proof_bytes)
    .map_err(|e| format!("invalid inner v6 batch proof: {e}"))?;
  if proof
    .to_bytes()
    .map_err(|e| format!("inner proof re-encode failed: {e}"))?
    != inner_proof_bytes
  {
    return Err("noncanonical or trailing inner proof bytes".into());
  }
  vk.verify(&claims, &proof)
    .map_err(|e| format!("inner v6 proof failed native verification: {e}"))?;
  Ok((
    *blake3::hash(inner_key_bytes).as_bytes(),
    *blake3::hash(inner_claims_bytes).as_bytes(),
  ))
}

fn encode_outer_proof(
  backend: &WideOuterBackend<'_, '_, Field>,
  proof: &WideOuterProof,
  compact_encoding: bool,
) -> Result<(Vec<u8>, ProofBreakdown), String> {
  match proof {
    WideOuterProof::Transparent(p) => {
      let system = backend
        .system_v6()
        .ok_or("internal error: transparent proof on ZK backend")?;
      let compact_bytes = compact_codec::encode_v6(system, p)?;
      let breakdown = breakdown::analyze_v6(p, compact_bytes.len())?;
      let wire = if compact_encoding {
        compact_bytes
      } else {
        p.to_bytes().map_err(|e| format!("v6 bincode encode failed: {e}"))?
      };
      Ok((wire, breakdown))
    },
    WideOuterProof::Zk(p) => {
      let system = backend
        .system_zk()
        .ok_or("internal error: ZK proof on transparent backend")?;
      let compact_bytes = compact_codec::encode_v6_zk(system, p)?;
      let breakdown = breakdown::analyze_v6_zk(p, compact_bytes.len())?;
      let wire = if compact_encoding {
        compact_bytes
      } else {
        p.to_bytes()
          .map_err(|e| format!("v6-zk bincode encode failed: {e}"))?
      };
      Ok((wire, breakdown))
    },
  }
}

fn decode_outer_proof(
  backend: &WideOuterBackend<'_, '_, Field>,
  mode: ShrinkMode,
  compact_encoding: bool,
  bytes: &[u8],
) -> Result<(WideOuterProof, usize), String> {
  match mode {
    ShrinkMode::Stark128 => {
      let system = backend
        .system_v6()
        .ok_or("cross-mode replay: transparent proof on ZK verifier")?;
      let proof = if compact_encoding {
        let p = compact_codec::decode_v6(system, bytes)?;
        let canonical = compact_codec::encode_v6(system, &p)?;
        if canonical != bytes {
          return Err(
            "noncanonical compact-v1 encoding in v6 outer proof".into(),
          );
        }
        p
      } else {
        let p = Proof::from_bytes(bytes)
          .map_err(|e| format!("v6 outer proof decode failed: {e}"))?;
        let canonical = p
          .to_bytes()
          .map_err(|e| format!("v6 outer proof re-encode failed: {e}"))?;
        if canonical != bytes {
          return Err("noncanonical bincode encoding in v6 outer proof".into());
        }
        p
      };
      let active = proof.active.iter().filter(|&&a| a).count();
      Ok((WideOuterProof::Transparent(proof), active))
    },
    ShrinkMode::Stark128Zk => {
      let system = backend
        .system_zk()
        .ok_or("cross-mode replay: ZK proof on transparent verifier")?;
      let proof = if compact_encoding {
        let p = compact_codec::decode_v6_zk(system, bytes)?;
        let canonical = compact_codec::encode_v6_zk(system, &p)?;
        if canonical != bytes {
          return Err(
            "noncanonical compact-v1 encoding in v6-zk outer proof".into(),
          );
        }
        p
      } else {
        let p = ZkProof::from_bytes(bytes)
          .map_err(|e| format!("v6-zk outer proof decode failed: {e}"))?;
        let canonical = p
          .to_bytes()
          .map_err(|e| format!("v6-zk outer proof re-encode failed: {e}"))?;
        if canonical != bytes {
          return Err(
            "noncanonical bincode encoding in v6-zk outer proof".into(),
          );
        }
        p
      };
      let active = proof.active.iter().filter(|&&a| a).count();
      Ok((WideOuterProof::Zk(proof), active))
    },
  }
}

/// 100% Lean-compiled Aiur Endpoint 1 STARK shrinker (`IXSTARK6\0` v3).
///
/// Wraps a Protocol `v6` (`Fp^3`) inner proof in either 1 hop (direct outer
/// `StarkShrink`) or 2 hops (`CompressWrap` Hop-1 -> `StarkShrink` Hop-2) using
/// zero hand-written Rust circuits.
pub struct AiurStarkShrinker {
  program: Arc<Program>,
  entrypoint: AiurEntrypoint,
  backend: WideOuterBackend<'static, 'static, Field>,
  mode: ShrinkMode,
  params: OuterFriParams,
  options: AiurShrinkerOptions,
  hops: u8,
  lowering: AiurLowering,
  hop1_pin: Option<Hop1Pin>,
  vk_digest: [u8; 32],
}

impl AiurStarkShrinker {
  /// Construct an outer Aiur shrinker (1-hop when `hop1_pin` is `None`, 2-hop
  /// when `hop1_pin` is `Some`).
  #[allow(clippy::too_many_arguments)]
  pub fn new(
    package: Package,
    mode: ShrinkMode,
    params: OuterFriParams,
    options: AiurShrinkerOptions,
    hop1_pin: Option<Hop1Pin>,
    device: Option<i32>,
    exporter: Option<&dyn WideExporter>,
  ) -> Result<Self, String> {
    if options.enforce_security_floor {
      params.check()?;
    }
    if mode.is_zk() && params.log_blowup < 3 {
      return Err(format!(
        "v6-zk Aiur shrinker requires log_blowup >= 3 (got {})",
        params.log_blowup
      ));
    }
    let hops: u8 = if hop1_pin.is_some() { 2 } else { 1 };
    let (pkg_bytes, artifact_digest, program, plan) =
      load_program_and_plan(package)?;
    let entrypoint = AiurEntrypoint::detect(&program)?;
    if hops == 2 && entrypoint != AiurEntrypoint::CompressWrapVerifyRoot {
      return Err(format!(
        "2-hop Aiur shrinker requires `{COMPRESS_WRAP_ENTRYPOINT}` entrypoint (got `{}`)",
        entrypoint.name()
      ));
    }
    let (backend, lowering) = build_outer_backend(
      &pkg_bytes,
      &artifact_digest,
      &plan,
      entrypoint,
      mode,
      params,
      &options,
      device,
      true,
      hops,
      exporter,
    )?;
    let (entry_call_channel, entry_fn_index) =
      extract_entry_ids(&backend, entrypoint)?;
    let prep_roots = backend.preprocessed_roots();
    let vk_digest = compute_aiur_shrinker_vk_digest(
      mode,
      params,
      options.compact_encoding,
      hops,
      lowering,
      backend.zk_randomizer_width(),
      backend.min_log_degree(),
      entry_call_channel,
      entry_fn_index,
      hop1_pin.as_ref(),
      &backend.vk_digest(),
      prep_roots.as_deref(),
    )?;
    Ok(Self {
      program,
      entrypoint,
      backend,
      mode,
      params,
      options,
      hops,
      lowering,
      hop1_pin,
      vk_digest,
    })
  }

  pub const fn vk_digest(&self) -> &[u8; 32] {
    &self.vk_digest
  }

  pub const fn mode(&self) -> ShrinkMode {
    self.mode
  }

  pub const fn params(&self) -> OuterFriParams {
    self.params
  }

  pub const fn hops(&self) -> u8 {
    self.hops
  }

  pub const fn lowering(&self) -> AiurLowering {
    self.lowering
  }

  pub fn statistics(&self) -> Vec<CircuitStatistics> {
    self.backend.statistics()
  }

  /// Prove a 1-hop outer `v6` / `v6-zk` proof directly wrapping `(inner_key,
  /// inner_claims, inner_proof)` and emit a self-verified `IXSTARK6\0` v3
  /// envelope.
  pub fn shrink_1hop(
    &mut self,
    inner_key_bytes: &[u8],
    inner_claims_bytes: &[u8],
    inner_proof_bytes: &[u8],
    drop_key_after_prove: bool,
  ) -> Result<AiurShrinkOutput, String> {
    if self.hops != 1 {
      return Err(
        "shrink_1hop called on a 2-hop AiurStarkShrinker; use shrink_hop2_from_hop1"
          .into(),
      );
    }
    let (inner_vk_digest, claim_digest) = validate_inner_v6_proof(
      inner_key_bytes,
      inner_claims_bytes,
      inner_proof_bytes,
    )?;
    self.prove_outer(
      inner_key_bytes,
      inner_claims_bytes,
      inner_proof_bytes,
      inner_vk_digest,
      claim_digest,
      inner_vk_digest,
      claim_digest,
      0.0,
      drop_key_after_prove,
    )
  }

  /// Prove Hop 2 of a 2-hop shrink from an already-produced Hop-1
  /// `CompressWrap` proof (`hop1_key_bytes`, `hop1_claims_bytes`,
  /// `hop1_proof_bytes`), binding the original `(root_vk_digest,
  /// root_claims_digest)` in the `IXSTARK6\0` v3 envelope header.
  #[allow(clippy::too_many_arguments)]
  pub fn shrink_hop2_from_hop1(
    &mut self,
    root_vk_digest: [u8; 32],
    root_claims_digest: [u8; 32],
    hop1_key_bytes: &[u8],
    hop1_claims_bytes: &[u8],
    hop1_proof_bytes: &[u8],
    hop1_ms: f64,
    drop_key_after_prove: bool,
  ) -> Result<AiurShrinkOutput, String> {
    let pin = self
      .hop1_pin
      .ok_or("shrink_hop2_from_hop1 requires a 2-hop AiurStarkShrinker")?;
    let (hop1_vk_digest, hop1_claims_digest) = validate_inner_v6_proof(
      hop1_key_bytes,
      hop1_claims_bytes,
      hop1_proof_bytes,
    )?;
    if hop1_vk_digest != pin.vk_digest {
      return Err(
        "Hop-1 verifying key digest does not match pinned Hop1Pin".into(),
      );
    }
    let expected_hop2_stmt =
      pin.hop2_statement(root_vk_digest, root_claims_digest);
    if hop1_claims_digest != expected_hop2_stmt.claims_digest {
      return Err(
        "Hop-1 claims digest does not match deterministic (root_vk, root_claims) binding"
          .into(),
      );
    }
    self.prove_outer(
      hop1_key_bytes,
      hop1_claims_bytes,
      hop1_proof_bytes,
      hop1_vk_digest,
      hop1_claims_digest,
      root_vk_digest,
      root_claims_digest,
      hop1_ms,
      drop_key_after_prove,
    )
  }

  #[allow(clippy::too_many_arguments)]
  fn prove_outer(
    &mut self,
    verified_key_bytes: &[u8],
    verified_claims_bytes: &[u8],
    verified_proof_bytes: &[u8],
    verified_vk_digest: [u8; 32],
    verified_claims_digest: [u8; 32],
    header_inner_vk_digest: [u8; 32],
    header_claim_digest: [u8; 32],
    hop1_ms: f64,
    drop_key_after_prove: bool,
  ) -> Result<AiurShrinkOutput, String> {
    let t_outer = Instant::now();
    let args = self.entrypoint.args(&verified_vk_digest, &verified_claims_digest);
    let advice = stark_verifier::advice(
      self.program.field(),
      verified_key_bytes,
      verified_claims_bytes,
      verified_proof_bytes,
    )?;
    let record = stark_verifier::prepare_advice(&self.program, &advice)?
      .execute(self.entrypoint.name(), args.clone())
      .map_err(|e| {
        format!(
          "outer Aiur verifier execution (`{}`) failed: {e}",
          self.entrypoint.name()
        )
      })?;
    if !record.output.is_empty() {
      return Err("outer Aiur verifier returned a non-unit value".into());
    }
    let (_claim, proof, dims) = if drop_key_after_prove {
      self.backend.prove_and_drop_key(self.entrypoint.name(), &args, &[], record)?
    } else {
      self.backend.prove(self.entrypoint.name(), &args, &[], record)?
    };
    let outer_prove_ms = t_outer.elapsed().as_secs_f64() * 1000.0;

    let (proof_bytes, breakdown) =
      encode_outer_proof(&self.backend, &proof, self.options.compact_encoding)?;
    let proof_len = u64::try_from(proof_bytes.len())
      .map_err(|err| format!("outer proof length exceeds u64: {err}"))?;
    let zk_randomizer_width =
      u16::try_from(self.backend.zk_randomizer_width())
        .map_err(|err| format!("zk_randomizer_width exceeds u16: {err}"))?;
    let min_log_degree = u16::try_from(self.backend.min_log_degree())
      .map_err(|err| format!("min_log_degree exceeds u16: {err}"))?;

    let header = AiurShrinkHeader {
      mode: self.mode,
      params: self.params,
      compact_encoding: self.options.compact_encoding,
      hops: self.hops,
      lowering: self.lowering,
      zk_randomizer_width,
      min_log_degree,
      shrinker_vk_digest: self.vk_digest,
      inner_vk_digest: header_inner_vk_digest,
      claim_digest: header_claim_digest,
      proof_len,
    };
    let envelope_bytes = AiurShrinkEnvelope { header, proof_bytes }.to_bytes()?;

    // Fail-closed self-verification of the serialized wire envelope before
    // returning it to any caller.
    let t_verify = Instant::now();
    let (decoded_proof, active_circuits) = decode_outer_proof(
      &self.backend,
      self.mode,
      self.options.compact_encoding,
      &envelope_bytes[AIUR_WIDE_HEADER_LEN..],
    )?;
    let expected_claim = self.backend.claim(self.entrypoint.name(), &args, &[])?;
    self.backend.verify_claim(&expected_claim, &decoded_proof)?;
    let verify_ms = t_verify.elapsed().as_secs_f64() * 1000.0;

    let stats = self.backend.statistics();
    let circuit_dims = stats
      .into_iter()
      .zip(dims)
      .map(|(s, (h, w))| (s.name, h, w))
      .collect();
    let report = AiurShrinkVerifyReport::build(
      &header,
      envelope_bytes.len(),
      verify_ms,
      active_circuits,
      self.backend.num_circuits(),
    );
    Ok(AiurShrinkOutput {
      envelope_bytes,
      report,
      breakdown,
      circuit_dims,
      hop1_ms,
      outer_prove_ms,
      total_prove_ms: hop1_ms + outer_prove_ms,
    })
  }
}

/// Fail-closed, verifier-only checker for `IXSTARK6\0` v3 Aiur envelopes.
///
/// Independently derives `shrinker_vk_digest` from trusted local artifacts
/// (never trusting any VK from the envelope) and runs CPU-only verification
/// with `keep_prover_key = false`.
pub struct AiurStarkShrinkerVerifier {
  entrypoint: AiurEntrypoint,
  backend: WideOuterBackend<'static, 'static, Field>,
  mode: ShrinkMode,
  params: OuterFriParams,
  compact_encoding: bool,
  hops: u8,
  lowering: AiurLowering,
  hop1_pin: Option<Hop1Pin>,
  vk_digest: [u8; 32],
}

impl AiurStarkShrinkerVerifier {
  /// Construct an independent CPU-only verifier for `IXSTARK6\0` v3 envelopes.
  pub fn new(
    package: Package,
    mode: ShrinkMode,
    params: OuterFriParams,
    options: &AiurShrinkerOptions,
    hop1_pin: Option<Hop1Pin>,
    exporter: Option<&dyn WideExporter>,
  ) -> Result<Self, String> {
    if options.enforce_security_floor {
      params.check()?;
    }
    if mode.is_zk() && params.log_blowup < 3 {
      return Err(format!(
        "v6-zk Aiur verifier requires log_blowup >= 3 (got {})",
        params.log_blowup
      ));
    }
    let hops: u8 = if hop1_pin.is_some() { 2 } else { 1 };
    let (pkg_bytes, artifact_digest, program, plan) =
      load_program_and_plan(package)?;
    let entrypoint = AiurEntrypoint::detect(&program)?;
    if hops == 2 && entrypoint != AiurEntrypoint::CompressWrapVerifyRoot {
      return Err(format!(
        "2-hop Aiur verifier requires `{COMPRESS_WRAP_ENTRYPOINT}` entrypoint (got `{}`)",
        entrypoint.name()
      ));
    }
    let (backend, lowering) = build_outer_backend(
      &pkg_bytes,
      &artifact_digest,
      &plan,
      entrypoint,
      mode,
      params,
      options,
      None,
      false,
      hops,
      exporter,
    )?;
    let (entry_call_channel, entry_fn_index) =
      extract_entry_ids(&backend, entrypoint)?;
    let prep_roots = backend.preprocessed_roots();
    let vk_digest = compute_aiur_shrinker_vk_digest(
      mode,
      params,
      options.compact_encoding,
      hops,
      lowering,
      backend.zk_randomizer_width(),
      backend.min_log_degree(),
      entry_call_channel,
      entry_fn_index,
      hop1_pin.as_ref(),
      &backend.vk_digest(),
      prep_roots.as_deref(),
    )?;
    Ok(Self {
      entrypoint,
      backend,
      mode,
      params,
      compact_encoding: options.compact_encoding,
      hops,
      lowering,
      hop1_pin,
      vk_digest,
    })
  }

  pub const fn vk_digest(&self) -> &[u8; 32] {
    &self.vk_digest
  }

  pub const fn mode(&self) -> ShrinkMode {
    self.mode
  }

  pub const fn params(&self) -> OuterFriParams {
    self.params
  }

  pub const fn hops(&self) -> u8 {
    self.hops
  }

  pub const fn lowering(&self) -> AiurLowering {
    self.lowering
  }

  /// Verify an `IXSTARK6\0` v3 envelope fail-closed against the pinned
  /// shrinker VK digest and optional independently authorized `(inner_vk_digest,
  /// claim_digest)`.
  pub fn verify(
    &self,
    envelope_bytes: &[u8],
    expected_inner_vk_digest: Option<&[u8; 32]>,
    expected_claim_digest: Option<&[u8; 32]>,
  ) -> Result<AiurShrinkVerifyReport, String> {
    let t0 = Instant::now();
    let envelope = AiurShrinkEnvelope::from_bytes(envelope_bytes)?;
    let h = &envelope.header;

    if h.mode != self.mode {
      return Err(format!(
        "cross-mode replay rejected: verifier expects {}, envelope claims {}",
        self.mode.cli_flag(),
        h.mode.cli_flag()
      ));
    }
    if h.params != self.params {
      return Err(format!(
        "outer FRI parameter mismatch: verifier expects {:?}, envelope claims {:?}",
        self.params, h.params
      ));
    }
    if h.compact_encoding != self.compact_encoding {
      return Err(format!(
        "payload codec mismatch: verifier expects compact={}, envelope claims compact={}",
        self.compact_encoding, h.compact_encoding
      ));
    }
    if h.hops != self.hops {
      return Err(format!(
        "hop count mismatch: verifier expects {} hop(s), envelope claims {}",
        self.hops, h.hops
      ));
    }
    if h.lowering != self.lowering {
      return Err(format!(
        "Aiur lowering mismatch: verifier expects {}, envelope claims {}",
        self.lowering.as_str(),
        h.lowering.as_str()
      ));
    }
    if h.shrinker_vk_digest != self.vk_digest {
      return Err(format!(
        "pinned shrinker VK digest mismatch: expected {}, envelope claims {}",
        hex_digest(&self.vk_digest),
        hex_digest(&h.shrinker_vk_digest)
      ));
    }
    if let Some(expected_ivk) = expected_inner_vk_digest
      && &h.inner_vk_digest != expected_ivk
    {
      return Err(format!(
        "inner VK digest mismatch: expected {}, envelope claims {}",
        hex_digest(expected_ivk),
        hex_digest(&h.inner_vk_digest)
      ));
    }
    if let Some(expected_claim) = expected_claim_digest
      && &h.claim_digest != expected_claim
    {
      return Err(format!(
        "claim digest mismatch: expected {}, envelope claims {}",
        hex_digest(expected_claim),
        hex_digest(&h.claim_digest)
      ));
    }

    let (verified_vk, verified_claims) = match self.hop1_pin {
      None => (h.inner_vk_digest, h.claim_digest),
      Some(pin) => {
        let hop2_stmt = pin.hop2_statement(h.inner_vk_digest, h.claim_digest);
        (hop2_stmt.key_digest, hop2_stmt.claims_digest)
      },
    };
    let args = self.entrypoint.args(&verified_vk, &verified_claims);
    let expected_claim = self.backend.claim(self.entrypoint.name(), &args, &[])?;
    let (proof, active_circuits) = decode_outer_proof(
      &self.backend,
      self.mode,
      self.compact_encoding,
      &envelope.proof_bytes,
    )?;
    self.backend.verify_claim(&expected_claim, &proof)?;
    let verify_ms = t0.elapsed().as_secs_f64() * 1000.0;
    Ok(AiurShrinkVerifyReport::build(
      h,
      envelope_bytes.len(),
      verify_ms,
      active_circuits,
      self.backend.num_circuits(),
    ))
  }
}

/// Build the Hop-1 `CompressWrap` [`Wrapper`] using Lean `WideExport` when
/// `exporter` is supplied (or standalone Rust lowering otherwise).
fn build_hop1_wrapper(
  hop1_package: Package,
  hop1_params: Parameters,
  hop1_layout: Option<&Layout>,
  device: Option<i32>,
  exporter: Option<&dyn WideExporter>,
) -> Result<Wrapper, String> {
  match (hop1_layout, exporter) {
    (Some(layout), Some(exp)) => {
      Wrapper::for_layout_with(hop1_package, hop1_params, device, layout, exp)
    },
    (Some(layout), None) => {
      Wrapper::for_layout(hop1_package, hop1_params, device, layout)
    },
    (None, Some(exp)) => {
      // Derive deterministic capacities from the package's ROM widths.
      let (_, _, _, plan) = load_program_and_plan(hop1_package.clone())?;
      let helper = Backend::for_batch_on_device_with_rom_layout(
        plan,
        hop1_params,
        RomLayout::Scalar,
        None,
      )?;
      let caps = default_wide_capacities_log(&helper, 21)?;
      drop(helper);
      Wrapper::lean_with(
        hop1_package,
        hop1_params,
        device,
        Capacities::Lean(&caps),
        exp,
      )
    },
    (None, None) => Wrapper::new(hop1_package, hop1_params, device),
  }
}

/// Independently derive [`Hop1Pin`] from a trusted Hop-1 `CompressWrap`
/// `.ixa` package (CPU-only, no proving).
pub fn derive_hop1_pin(
  hop1_package: Package,
  hop1_params: Parameters,
  hop1_layout: Option<&Layout>,
  exporter: Option<&dyn WideExporter>,
) -> Result<Hop1Pin, String> {
  let wrapper =
    build_hop1_wrapper(hop1_package, hop1_params, hop1_layout, None, exporter)?;
  Hop1Pin::from_wrapper(&wrapper)
}

/// End-to-end 1-hop Aiur Endpoint 1 shrink (`Catalog` / small roots) from a
/// trusted `.ixa` package path.
#[allow(clippy::too_many_arguments)]
pub fn shrink_aiur_1hop_with_package(
  package_path: &Path,
  inner_key_bytes: &[u8],
  inner_claims_bytes: &[u8],
  inner_proof_bytes: &[u8],
  mode: ShrinkMode,
  params: OuterFriParams,
  options: AiurShrinkerOptions,
  device: Option<i32>,
  exporter: Option<&dyn WideExporter>,
) -> Result<AiurShrinkOutput, String> {
  let bytes = std::fs::read(package_path)
    .map_err(|e| format!("reading {}: {e}", package_path.display()))?;
  let package = Package::decode(&bytes)?;
  let mut shrinker = AiurStarkShrinker::new(
    package,
    mode,
    params,
    options,
    None,
    device,
    exporter,
  )?;
  shrinker.shrink_1hop(
    inner_key_bytes,
    inner_claims_bytes,
    inner_proof_bytes,
    true,
  )
}

/// End-to-end 2-hop Aiur Endpoint 1 shrink for full-scale `CheckEnv` `IXAGGR2`
/// roots:
/// 1. Hop 1: Lean `WideExport` `CompressWrap` (`lb=2, q=128, qpow=20, mla=1`)
///    normalizes the arbitrary 59-circuit root into a compact single-shard
///    proof, then immediately drops Hop 1 and releases GPU RAM.
/// 2. Hop 2: Lean `WideExport` `StarkShrink` (`OuterFriParams`, `mla=3, lfp=8`,
///    FRI-arity aligned, `compact-v1`, `v6` or `v6-zk`, zero `MEMSEG`) proves
///    the compact outer STARK and self-verifies the `IXSTARK6\0` v3 envelope.
#[allow(clippy::too_many_arguments)]
pub fn shrink_aiur_2hop_with_packages(
  hop1_package_path: &Path,
  hop1_layout: Option<&Layout>,
  outer_package_path: &Path,
  root_key_bytes: &[u8],
  root_claims_bytes: &[u8],
  root_proof_bytes: &[u8],
  mode: ShrinkMode,
  params: OuterFriParams,
  options: AiurShrinkerOptions,
  device: Option<i32>,
  exporter: Option<&dyn WideExporter>,
) -> Result<AiurShrinkOutput, String> {
  let (root_vk_digest, root_claims_digest) = validate_inner_v6_proof(
    root_key_bytes,
    root_claims_bytes,
    root_proof_bytes,
  )?;

  // Stage 1: Hop-1 CompressWrap normalization.
  let t_hop1 = Instant::now();
  let hop1_bytes = std::fs::read(hop1_package_path)
    .map_err(|e| format!("reading {}: {e}", hop1_package_path.display()))?;
  let hop1_package = Package::decode(&hop1_bytes)?;
  let wrapper = build_hop1_wrapper(
    hop1_package,
    options.hop1_params,
    hop1_layout,
    device,
    exporter,
  )?;
  let hop1_pin = Hop1Pin::from_wrapper(&wrapper)?;
  let root_input = compress_wrap::Input::from_bytes(
    root_key_bytes,
    root_vk_digest,
    root_claims_bytes,
    root_proof_bytes,
  )?;
  let executed = wrapper.execute(&root_input)?;
  let chosen_layout = match hop1_layout {
    Some(l) => l.clone(),
    None => wrapper.plan_layout(&executed, 0)?,
  };
  let proven = wrapper.prove_normalized(executed, &chosen_layout)?;
  let hop1_ms = t_hop1.elapsed().as_secs_f64() * 1000.0;

  // Release Hop-1 prover key & GPU buffers before allocating Hop 2.
  drop(wrapper);
  #[cfg(feature = "cuda")]
  multi_stark::cuda::release_device_memory();

  // Stage 2: Hop-2 outer StarkShrink (`WideOuterBackend`, `v6` or `v6-zk`).
  let outer_bytes = std::fs::read(outer_package_path)
    .map_err(|e| format!("reading {}: {e}", outer_package_path.display()))?;
  let outer_package = Package::decode(&outer_bytes)?;
  let mut shrinker = AiurStarkShrinker::new(
    outer_package,
    mode,
    params,
    options,
    Some(hop1_pin),
    device,
    exporter,
  )?;
  shrinker.shrink_hop2_from_hop1(
    root_vk_digest,
    root_claims_digest,
    &proven.key,
    &proven.claims,
    &proven.proof,
    hop1_ms,
    true,
  )
}

/// Fail-closed verification of an `IXSTARK6\0` v3 envelope from trusted local
/// `.ixa` packages (1-hop or 2-hop, automatically matched against the header's
/// `hops`, `mode`, `params`, `lowering`, and `compact_encoding`).
#[allow(clippy::too_many_arguments)]
pub fn verify_aiur_with_package(
  outer_package_path: &Path,
  hop1_package_path: Option<&Path>,
  hop1_layout: Option<&Layout>,
  envelope_bytes: &[u8],
  expected_mode: Option<ShrinkMode>,
  expected_inner_vk_digest: Option<&[u8; 32]>,
  expected_claim_digest: Option<&[u8; 32]>,
  options: &AiurShrinkerOptions,
  exporter: Option<&dyn WideExporter>,
) -> Result<AiurShrinkVerifyReport, String> {
  let header = peek_aiur_header(envelope_bytes)?;
  if let Some(mode) = expected_mode
    && header.mode != mode
  {
    return Err(format!(
      "cross-mode replay rejected: expected {}, envelope claims {}",
      mode.cli_flag(),
      header.mode.cli_flag()
    ));
  }
  let (mode, params) = admitted_aiur_profile(&header, &AIUR_PROFILES)?;
  let effective_exporter = match header.lowering {
    AiurLowering::LeanWideV1 => Some(exporter.ok_or(
      "IXSTARK6 v3 envelope uses lean-wide-v1 lowering, which requires wide_export (set IX_WIDE_EXPORT and IX_WIDE_EXPORT_CACHE)",
    )?),
    AiurLowering::CompiledTraceV1 => None,
    AiurLowering::LeanTiling2V1 => {
      return Err("lean-tiling2-v1 lowering is not enabled yet".into());
    },
  };
  let mut verify_opts = options.clone();
  verify_opts.compact_encoding = header.compact_encoding;

  let hop1_pin = if header.hops == 2 {
    let hop1_path = hop1_package_path.unwrap_or(outer_package_path);
    let hop1_bytes = std::fs::read(hop1_path)
      .map_err(|e| format!("reading {}: {e}", hop1_path.display()))?;
    let hop1_pkg = Package::decode(&hop1_bytes)?;
    Some(derive_hop1_pin(
      hop1_pkg,
      verify_opts.hop1_params,
      hop1_layout,
      effective_exporter,
    )?)
  } else {
    None
  };

  let outer_bytes = std::fs::read(outer_package_path)
    .map_err(|e| format!("reading {}: {e}", outer_package_path.display()))?;
  let outer_pkg = Package::decode(&outer_bytes)?;
  let verifier = AiurStarkShrinkerVerifier::new(
    outer_pkg,
    mode,
    params,
    &verify_opts,
    hop1_pin,
    effective_exporter,
  )?;
  verifier.verify(
    envelope_bytes,
    expected_inner_vk_digest,
    expected_claim_digest,
  )
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::envelope::envelope_version;
  use aiur::trace::stark::wide::{align_log_height, min_outer_log_height};
  use multi_stark::{
    batch::ShardInput,
    expr::Expr,
    lookup::Lookup,
    p3_matrix::dense::RowMajorMatrix,
    system::{CircuitInputs, System, SystemWitness},
    types::{
      FriBatching, GoldilocksBlake3V6Config, GoldilocksBlake3V6ZkConfig,
    },
  };
  use std::path::PathBuf;

  fn dummy_v3_envelope(
    mode: ShrinkMode,
    params: OuterFriParams,
    compact_encoding: bool,
    hops: u8,
    lowering: AiurLowering,
  ) -> Vec<u8> {
    let rw = u16::try_from(mode.expected_randomizer_width()).unwrap();
    let mld = u16::try_from(
      mode.expected_min_log_degree(params.num_queries, params.max_log_arity),
    )
    .unwrap();
    AiurShrinkEnvelope {
      header: AiurShrinkHeader {
        mode,
        params,
        compact_encoding,
        hops,
        lowering,
        zk_randomizer_width: rw,
        min_log_degree: mld,
        shrinker_vk_digest: [0x11; 32],
        inner_vk_digest: [0x22; 32],
        claim_digest: [0x33; 32],
        proof_len: 4,
      },
      proof_bytes: vec![1, 2, 3, 4],
    }
    .to_bytes()
    .unwrap()
  }

  #[test]
  fn v3_envelope_fail_closed_security_controls() {
    for mode in [ShrinkMode::Stark128, ShrinkMode::Stark128Zk] {
      for params in [AIUR_FAST_PARAMS, AIUR_DEFAULT_PARAMS, AIUR_COMPACT_PARAMS]
      {
        let good =
          dummy_v3_envelope(mode, params, true, 2, AiurLowering::LeanWideV1);
        assert_eq!(envelope_version(&good).unwrap(), AIUR_WIDE_ENVELOPE_VERSION);
        let parsed = AiurShrinkEnvelope::from_bytes(&good).unwrap();
        assert_eq!(parsed.header.mode, mode);
        assert_eq!(parsed.header.params, params);
        assert!(parsed.header.compact_encoding);
        assert_eq!(parsed.header.hops, 2);
        assert_eq!(parsed.header.lowering, AiurLowering::LeanWideV1);
        assert_eq!(parsed.to_bytes().unwrap(), good);

        // Bad magic
        let mut bad = good.clone();
        bad[7] = b'5';
        assert!(peek_aiur_header(&bad).is_err());

        // Wrong envelope version (v1 or v2)
        let mut bad = good.clone();
        bad[9..11].copy_from_slice(&2u16.to_le_bytes());
        assert!(peek_aiur_header(&bad).is_err());

        // Retired Protocol v5 rejected fail-closed
        let mut bad = good.clone();
        bad[11..13].copy_from_slice(&5u16.to_le_bytes());
        assert!(peek_aiur_header(&bad).unwrap_err().contains("retired"));

        // Retired Fp^2 extension degree rejected fail-closed
        let mut bad = good.clone();
        bad[13..15].copy_from_slice(&2u16.to_le_bytes());
        assert!(peek_aiur_header(&bad).unwrap_err().contains("Fp^2"));

        // Unknown mode rejected
        let mut bad = good.clone();
        bad[15] = 7;
        assert!(peek_aiur_header(&bad).is_err());

        // Horner FRI batching rejected fail-closed
        let mut bad = good.clone();
        bad[16] = 0;
        assert!(peek_aiur_header(&bad).unwrap_err().contains("Tensor"));

        // Unknown codec rejected
        let mut bad = good.clone();
        bad[17] = 9;
        assert!(peek_aiur_header(&bad).unwrap_err().contains("codec"));

        // Invalid hops (0 or 3) rejected
        for bad_hops in [0u8, 3u8] {
          let mut bad = good.clone();
          bad[18] = bad_hops;
          assert!(peek_aiur_header(&bad).unwrap_err().contains("hop"));
        }

        // Unknown / unenabled lowering rejected
        for bad_lowering in [0u8, 3u8, 9u8] {
          let mut bad = good.clone();
          bad[19] = bad_lowering;
          assert!(peek_aiur_header(&bad).is_err());
        }

        // Sub-128-bit FRI query count rejected fail-closed (q at offset 28..30)
        let mut bad = good.clone();
        bad[28..30].copy_from_slice(&30u16.to_le_bytes());
        assert!(peek_aiur_header(&bad).unwrap_err().contains("security floor"));

        // Trailing byte rejected fail-closed
        let mut bad = good.clone();
        bad.push(0x99);
        assert!(peek_aiur_header(&bad).unwrap_err().contains("length mismatch"));

        // Truncated payload rejected
        let mut bad = good.clone();
        bad.pop();
        assert!(peek_aiur_header(&bad).is_err());
      }
    }

    // Mode-specific ZK invariants (W_R at 34..36, min_log_degree at 36..38):
    let mut bad = dummy_v3_envelope(
      ShrinkMode::Stark128,
      AIUR_DEFAULT_PARAMS,
      true,
      1,
      AiurLowering::LeanWideV1,
    );
    bad[34..36].copy_from_slice(&4u16.to_le_bytes());
    assert!(peek_aiur_header(&bad).is_err());

    let mut bad = dummy_v3_envelope(
      ShrinkMode::Stark128Zk,
      AIUR_DEFAULT_PARAMS,
      true,
      1,
      AiurLowering::LeanWideV1,
    );
    bad[34..36].copy_from_slice(&3u16.to_le_bytes());
    assert!(peek_aiur_header(&bad).unwrap_err().contains("randomizer width"));

    let mut bad = dummy_v3_envelope(
      ShrinkMode::Stark128Zk,
      AIUR_DEFAULT_PARAMS,
      true,
      1,
      AiurLowering::LeanWideV1,
    );
    bad[36..38].copy_from_slice(&6u16.to_le_bytes());
    assert!(peek_aiur_header(&bad).unwrap_err().contains("min_log_degree"));

    // v6-zk rejects log_blowup = 2 even with q=128 (offset 20..22)
    let mut bad = dummy_v3_envelope(
      ShrinkMode::Stark128Zk,
      AIUR_DEFAULT_PARAMS,
      true,
      1,
      AiurLowering::LeanWideV1,
    );
    bad[20..22].copy_from_slice(&2u16.to_le_bytes());
    bad[28..30].copy_from_slice(&128u16.to_le_bytes());
    let mld_q128 = min_zk_log_degree_for_arity(
      128,
      EXTENSION_DEGREE as usize,
      AIUR_DEFAULT_PARAMS.max_log_arity,
    );
    bad[36..38].copy_from_slice(&u16::try_from(mld_q128).unwrap().to_le_bytes());
    assert!(peek_aiur_header(&bad).unwrap_err().contains("log_blowup >= 3"));
  }

  #[test]
  fn aiur_outer_params_and_hop1_statement_chaining_invariants() {
    for (name, params) in [
      ("FAST", AIUR_FAST_PARAMS),
      ("BALANCED", AIUR_DEFAULT_PARAMS),
      ("ULTRA_COMPACT", AIUR_COMPACT_PARAMS),
      ("CUDA_COMPACT_128", OuterFriParams::CUDA_COMPACT_128),
    ] {
      params.check().unwrap_or_else(|e| panic!("{name} failed floor: {e}"));
      assert!(params.johnson_millibits() >= 128_000, "{name} Johnson < 128b");
      assert!(
        params.provable_ud_millibits().unwrap() >= 80_000,
        "{name} UD < 80b"
      );
      assert!(params.conjectured_bits() >= 220, "{name} conj < 220b");
      assert!(params.is_cuda_compatible(), "{name} must be CUDA compatible");
      assert_eq!(min_outer_log_height(params.fri(), false), 9);
      let zk_floor = min_zk_log_degree_for_arity(
        params.num_queries,
        EXTENSION_DEGREE as usize,
        params.max_log_arity,
      )
      .max(params.log_final_poly_len);
      assert_eq!(min_outer_log_height(params.fri(), true), zk_floor);
      if params.max_log_arity == 3 {
        assert_eq!(zk_floor, 9, "{name}: 8-ary v6-zk floor");
      }
    }

    // 2-hop Hop1Pin statement chaining binds every bit of root VK, root claims,
    // and Hop-1 pin deterministically.
    let pin =
      Hop1Pin { vk_digest: [0xA5; 32], entry_call_channel: 1, entry_fn_index: 42 };
    let root_vk = [0x12; 32];
    let root_claims = [0x34; 32];
    let s1 = pin.hop2_statement(root_vk, root_claims);
    assert_eq!(s1, pin.hop2_statement(root_vk, root_claims));
    assert_eq!(s1.key_digest, pin.vk_digest);

    let mut flipped_vk = root_vk;
    flipped_vk[0] ^= 1;
    assert_ne!(s1, pin.hop2_statement(flipped_vk, root_claims));

    let mut flipped_claims = root_claims;
    flipped_claims[31] ^= 0x80;
    assert_ne!(s1, pin.hop2_statement(root_vk, flipped_claims));

    let mut flipped_pin = pin;
    flipped_pin.vk_digest[15] ^= 1;
    assert_ne!(s1, flipped_pin.hop2_statement(root_vk, root_claims));

    let mut flipped_fn = pin;
    flipped_fn.entry_fn_index += 1;
    assert_ne!(s1, flipped_fn.hop2_statement(root_vk, root_claims));

    // Distinct VK digests across mode, hops, codec, lowering, and params.
    let vk = |mode: ShrinkMode,
              params: OuterFriParams,
              compact: bool,
              hops: u8,
              lowering: AiurLowering,
              hp: Option<&Hop1Pin>| {
      compute_aiur_shrinker_vk_digest(
        mode,
        params,
        compact,
        hops,
        lowering,
        mode.expected_randomizer_width(),
        mode.expected_min_log_degree(params.num_queries, params.max_log_arity),
        1,
        7,
        hp,
        &[0x55; 32],
        Some(&[[0x66; 32]]),
      )
      .unwrap()
    };
    let base = vk(
      ShrinkMode::Stark128,
      AIUR_DEFAULT_PARAMS,
      true,
      2,
      AiurLowering::LeanWideV1,
      Some(&pin),
    );
    assert_ne!(
      base,
      vk(
        ShrinkMode::Stark128Zk,
        AIUR_DEFAULT_PARAMS,
        true,
        2,
        AiurLowering::LeanWideV1,
        Some(&pin)
      )
    );
    assert_ne!(
      base,
      vk(
        ShrinkMode::Stark128,
        AIUR_FAST_PARAMS,
        true,
        2,
        AiurLowering::LeanWideV1,
        Some(&pin)
      )
    );
    assert_ne!(
      base,
      vk(
        ShrinkMode::Stark128,
        AIUR_DEFAULT_PARAMS,
        false,
        2,
        AiurLowering::LeanWideV1,
        Some(&pin)
      )
    );
    assert_ne!(
      base,
      vk(
        ShrinkMode::Stark128,
        AIUR_DEFAULT_PARAMS,
        true,
        1,
        AiurLowering::LeanWideV1,
        None
      )
    );
    assert_ne!(
      base,
      vk(
        ShrinkMode::Stark128,
        AIUR_DEFAULT_PARAMS,
        true,
        2,
        AiurLowering::CompiledTraceV1,
        Some(&pin)
      )
    );
  }

  /// Fast CPU round-trip exercising Protocol `v6` and `v6-zk` with
  /// `OuterFriParams` (`lb=4, mla=3, lfp=8`), FRI-arity height alignment
  /// (`(max_log - log_h) % 3 == 0`), `compact-v1` codec, exact `ProofBreakdown`,
  /// `IXSTARK6\0` v3 envelope encoding, and cross-mode / tamper negative
  /// controls.
  #[test]
  fn synthetic_v6_and_v6_zk_mla3_lfp8_compact_and_alignment_roundtrip() {
    // 128-bit parameters with a cheap CPU proof of work (`qpow=20, lb=4, q=66,
    // mla=3, lfp=8`: 149.03b Johnson, 80.19b UD).
    let fast_cpu_128 = OuterFriParams {
      log_blowup: 4,
      num_queries: 66,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 20,
      cap_height: 0,
      max_log_arity: 3,
      log_final_poly_len: 8,
    };
    fast_cpu_128.check().expect("128-bit floor");

    // Two circuits with deliberately mismatched raw heights (2^11 vs 2^14) so
    // FRI-arity alignment puts them on exact 8-ary multiples (14 - 11 = 3).
    let max_log = 14usize;
    let c0_log = align_log_height(9, min_outer_log_height(fast_cpu_128.fri(), false), max_log, 3);
    assert_eq!(c0_log, 11);
    assert_eq!((max_log - c0_log) % 3, 0);

    let make_inputs = || {
      let x = Expr::main(0);
      let y = Expr::main(1);
      let one = Expr::constant(Val::ONE);
      // Circuit 0: square check pushing to circuit 1
      let c0 = CircuitInputs {
        main_width: 3, // [x, y, mult]
        constraints: vec![x.clone() * x.clone() - y.clone()],
        lookups: vec![Lookup::pull(
          Expr::main(2),
          vec![one.clone(), Expr::constant(Val::ZERO), x.clone(), y.clone()],
        )],
        ..Default::default()
      };
      // Circuit 1: simple fixed-like identity check with a zero-multiplicity
      // lookup (matching real Aiur circuits where `num_lookups >= 1`).
      let c1 = CircuitInputs {
        main_width: 2,
        constraints: vec![Expr::main(0) - Expr::main(1)],
        lookups: vec![Lookup::push(
          Expr::constant(Val::ZERO),
          vec![one, Expr::constant(Val::ZERO), Expr::main(0), Expr::main(1)],
        )],
        ..Default::default()
      };
      vec![c0, c1]
    };

    let build_traces = |c0_rows: usize, c1_rows: usize| {
      let mut t0 = Val::zero_vec(c0_rows * 3);
      t0[0] = Val::from_u64(5);
      t0[1] = Val::from_u64(25);
      t0[2] = Val::ONE;
      let mut t1 = Val::zero_vec(c1_rows * 2);
      t1[0] = Val::from_u64(7);
      t1[1] = Val::from_u64(7);
      vec![RowMajorMatrix::new(t0, 3), RowMajorMatrix::new(t1, 2)]
    };

    let claim = vec![Val::ONE, Val::ZERO, Val::from_u64(5), Val::from_u64(25)];
    let bad_claim =
      vec![Val::ONE, Val::ZERO, Val::from_u64(5), Val::from_u64(26)];

    // 1. Transparent v6 with mla=3, lfp=8, compact-v1
    let (sys_v6, pk_v6) = System::new_without_preprocessed(
      GoldilocksBlake3V6Config::with_device(
        fast_cpu_128.commitment(),
        fast_cpu_128.fri(),
        FriBatching::Tensor,
        None,
      ),
      make_inputs(),
    );
    let stage1_v6 =
      sys_v6.prove_stage_1_streaming(build_traces(1 << c0_log, 1 << max_log));
    let proof_v6 = sys_v6.prove_committed(&pk_v6, &[claim.as_slice()], stage1_v6);
    sys_v6.verify(&claim, &proof_v6).expect("v6 native verify");
    assert!(sys_v6.verify(&bad_claim, &proof_v6).is_err());
    // Every FRI step must fold by 8-ary (no forced binary steps!).
    assert!(
      proof_v6
        .opening_proof
        .commit_phase_openings
        .iter()
        .all(|s| s.log_arity == 3),
      "aligned heights must eliminate forced low-arity FRI rounds"
    );
    let compact_v6 = compact_codec::encode_v6(&sys_v6, &proof_v6).unwrap();
    let decoded_v6 = compact_codec::decode_v6(&sys_v6, &compact_v6).unwrap();
    sys_v6.verify(&claim, &decoded_v6).expect("v6 compact verify");
    let bd_v6 = breakdown::analyze_v6(&proof_v6, compact_v6.len()).unwrap();
    assert!(bd_v6.total_compact_bytes < bd_v6.total_bincode_bytes);

    // 2. Hiding v6-zk with mla=3, lfp=8, compact-v1
    // Arity-aware v6-zk floor at q=66, mla=3 is 2^10 ((66 << 3) + 6 -> 1024),
    // which aligns up to 2^11 on the 8-ary grid anchored at 2^14.
    let zk_min_log = min_outer_log_height(fast_cpu_128.fri(), true);
    assert_eq!(zk_min_log, 10);
    let zk_c0_log = align_log_height(8, zk_min_log, max_log, 3);
    assert_eq!(zk_c0_log, 11);
    assert_eq!((max_log - zk_c0_log) % 3, 0);

    let (sys_zk, pk_zk) = System::new_without_preprocessed(
      GoldilocksBlake3V6ZkConfig::with_options(
        fast_cpu_128.commitment(),
        fast_cpu_128.fri(),
        FriBatching::Tensor,
        ZK_RANDOMIZER_WIDTH,
        None,
      ),
      make_inputs(),
    );
    let stage1_zk = sys_zk
      .prove_stage_1_streaming(build_traces(1 << zk_c0_log, 1 << max_log));
    let proof_zk = sys_zk.prove_committed(&pk_zk, &[claim.as_slice()], stage1_zk);
    sys_zk.verify(&claim, &proof_zk).expect("v6-zk native verify");
    assert!(sys_zk.verify(&bad_claim, &proof_zk).is_err());
    let compact_zk = compact_codec::encode_v6_zk(&sys_zk, &proof_zk).unwrap();
    let decoded_zk = compact_codec::decode_v6_zk(&sys_zk, &compact_zk).unwrap();
    sys_zk.verify(&claim, &decoded_zk).expect("v6-zk compact verify");
    let bd_zk = breakdown::analyze_v6_zk(&proof_zk, compact_zk.len()).unwrap();
    assert!(bd_zk.total_compact_bytes < bd_zk.total_bincode_bytes);

    // 3. Cross-mode decode rejection & bit-flip rejection
    assert!(compact_codec::decode_v6_zk(&sys_zk, &compact_v6).is_err());
    assert!(compact_codec::decode_v6(&sys_v6, &compact_zk).is_err());
    let mut corrupted = compact_zk.clone();
    let mid = corrupted.len() / 2;
    corrupted[mid] ^= 0x01;
    if let Ok(p) = compact_codec::decode_v6_zk(&sys_zk, &corrupted) {
      assert!(sys_zk.verify(&claim, &p).is_err());
    }

    eprintln!(
      "[aiur-shrinker synthetic mla=3 lfp=8] v6: {}\n[aiur-shrinker synthetic mla=3 lfp=8] v6-zk: {}",
      bd_v6.summary_line(),
      bd_zk.summary_line()
    );
  }

  fn build_tiny_inner_v6_proof() -> (Vec<u8>, Vec<u8>, Vec<u8>) {
    let params = Parameters::DEFAULT;
    let (cp, fp) = (params.commitment(), params.fri());
    let x = Expr::main(0);
    let y = Expr::main(1);
    let one = Expr::constant(Val::ONE);
    let inputs = vec![CircuitInputs {
      main_width: 2,
      constraints: vec![x.clone() * x.clone() - y.clone()],
      lookups: vec![Lookup::pull(
        one.clone(),
        vec![one, Expr::constant(Val::ZERO), x, y],
      )],
      ..Default::default()
    }];
    let (system, pk) =
      System::new(GoldilocksBlake3V6Config::new(cp, fp), inputs);
    let claims =
      vec![vec![Val::ONE, Val::ZERO, Val::from_u64(3), Val::from_u64(9)]];
    let witness = SystemWitness::from_stage_1(
      vec![RowMajorMatrix::new(vec![Val::from_u64(3), Val::from_u64(9)], 2)],
      &system,
    );
    let proof = system.prove_batch(
      &pk,
      vec![ShardInput { claims: claims.clone(), witness }],
      vec![],
    );
    (
      stark_key::to_bytes(&system, cp, fp),
      stark_verifier::claims_bytes(&claims),
      proof.to_bytes().unwrap(),
    )
  }

  fn find_cached_verifier_package() -> Option<PathBuf> {
    for var in ["IX_STARK_SHRINK_ARTIFACT", "IX_VERIFIER_ARTIFACT"] {
      if let Ok(p) = std::env::var(var) {
        let pb = PathBuf::from(p);
        if pb.is_file() {
          return Some(pb);
        }
      }
    }
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).parent()?.parent()?;
    let cache_dir = repo_root.join(".lake/aiur");
    for entry in std::fs::read_dir(&cache_dir).ok()?.flatten() {
      let path = entry.path();
      if path.extension().and_then(|s| s.to_str()) != Some("ixa") {
        continue;
      }
      let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
      if name.starts_with("stark-shrink-") || name.starts_with("stark-export-")
      {
        return Some(path);
      }
    }
    None
  }

  /// End-to-end CPU integration test when a compiled `StarkShrink` /
  /// `CompressWrap` / `MultiStark` `.ixa` package is present in `.lake/aiur`.
  #[test]
  fn end_to_end_aiur_v3_roundtrip_if_package_present() {
    let Some(pkg_path) = find_cached_verifier_package() else {
      eprintln!(
        "skipping full Aiur v3 .ixa integration test: no cached stark-shrink-*.ixa or stark-export-*.ixa found"
      );
      return;
    };
    let (inner_key, inner_claims, inner_proof) = build_tiny_inner_v6_proof();
    let inner_vk_digest = *blake3::hash(&inner_key).as_bytes();
    let claim_digest = *blake3::hash(&inner_claims).as_bytes();
    let opts = AiurShrinkerOptions::default();

    for mode in [ShrinkMode::Stark128, ShrinkMode::Stark128Zk] {
      let out = shrink_aiur_1hop_with_package(
        &pkg_path,
        &inner_key,
        &inner_claims,
        &inner_proof,
        mode,
        AIUR_FAST_PARAMS,
        opts.clone(),
        None,
        None,
      )
      .unwrap();
      let rep = verify_aiur_with_package(
        &pkg_path,
        None,
        None,
        &out.envelope_bytes,
        Some(mode),
        Some(&inner_vk_digest),
        Some(&claim_digest),
        &opts,
        None,
      )
      .unwrap();
      assert_eq!(rep.mode, mode);
      assert_eq!(rep.hops, 1);

      // Cross-mode rejection
      let other_mode = match mode {
        ShrinkMode::Stark128 => ShrinkMode::Stark128Zk,
        ShrinkMode::Stark128Zk => ShrinkMode::Stark128,
      };
      assert!(
        verify_aiur_with_package(
          &pkg_path,
          None,
          None,
          &out.envelope_bytes,
          Some(other_mode),
          Some(&inner_vk_digest),
          Some(&claim_digest),
          &opts,
          None,
        )
        .is_err()
      );

      // Tampered claim digest rejection
      let mut wrong_claim = claim_digest;
      wrong_claim[0] ^= 1;
      assert!(
        verify_aiur_with_package(
          &pkg_path,
          None,
          None,
          &out.envelope_bytes,
          Some(mode),
          Some(&inner_vk_digest),
          Some(&wrong_claim),
          &opts,
          None,
        )
        .is_err()
      );

      eprintln!(
        "[AIUR v3 {}] prove={:.1}ms verify={:.2}ms {}\n{}",
        mode.cli_flag(),
        out.total_prove_ms,
        rep.verify_ms,
        out.breakdown.summary_line(),
        rep.banner()
      );
    }
  }
}
