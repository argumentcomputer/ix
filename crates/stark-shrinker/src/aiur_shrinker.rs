//! Endpoint 1 Lean-compiled Aiur native `Fp^3` STARK shrinker (`IXSTARK6\0`
//! v3 envelope).
//!
//! The outer circuits are lowered from Lean-compiled Aiur programs; no circuit
//! is written by hand in Rust:
//!
//! - **Lean-compiled verifier programs**: executes the Aiur programs
//!   `CompressWrap::verify_root` / `MultiStark::verify_multi_stark_proof`,
//!   preferring Lean's `WideExport` (`lean-wide-v1`) with FRI-tailored
//!   function grouping (`MultiStark/StarkShrink.lean`: balanced-width groups,
//!   isolated singletons, shared map tables and fixed scalar ROM tables).
//! - **2-hop pipeline for full-scale (`CheckEnv`) `IXAGGR2` roots**:
//!   - **Hop 1 (Normalize/Compress, transparent `v6`, `lb=2, q=128, qpow=20, mla=1, lfp=0`)**:
//!     Runs Lean `WideExport` `CompressWrap` to verify
//!     any arbitrary 59-circuit `IXAGGR2` root into a compact, single-shard,
//!     33-circuit `BatchProof` with pinned `Hop1Pin`.
//!   - **Hop 2 (Final Outer Shrink, `v6` or `v6-zk`, `OuterFriParams` `lb=4, mla=3, lfp=8`)**:
//!     Runs Lean `WideExport` `StarkShrink` (`WideOuterBackend`) with FRI-arity
//!     height alignment (`(max_log - log_h) % max_log_arity == 0`), `compact-v1`
//!     canonical encoding, fixed ROM tables, and the unified streaming / CUDA
//!     spilled prover path.
//! - **1-hop pipeline for compact / single-shard roots (`Catalog`, small tests)**:
//!   Verifies the inner `v6` proof directly in Hop 2 (`hops = 1`) without an
//!   intermediate normalization hop.
//! - **Pinned keys (`AiurKeys`, `AiurPins`)**: `tools/formal-aiur.keys` pins
//!   one `shrinker_vk_digest` per admitted profile for a single configuration
//!   (`PINNED_HOPS`, `PINNED_LOWERING` over the pinned recursive verifier
//!   package). With pinned keys the prover and verifier refuse other
//!   configurations and any derived key that differs from its pin.
//!   Development keys (`--dev-keys`) skip the pins; their envelopes carry
//!   `AiurKeyPolicy::Development`, which the digest commits to and which a
//!   pinned verifier rejects.
//! - **Fail-closed verifier (`AiurStarkShrinkerVerifier`)**: independently
//!   derives `shrinker_vk_digest` (covering mode, `OuterFriParams`, codec,
//!   hops, lowering, key policy, entrypoint, optional `Hop1Pin`, outer
//!   `system.vk_digest`, and preprocessed roots), enforces Protocol `v6`/`v6-zk`, `Fp^3`,
//!   `FriBatching::Tensor`, the `OuterFriParams::check` query-phase floors
//!   (128-bit finite-`m` Johnson, 80-bit UD, 220-bit conjectured), the caller's
//!   inner-VK and claim digests, and admits only `compact-v1` payloads; it
//!   rejects downgrades, cross-mode replays, non-canonical payloads and
//!   trailing bytes.
//! - **Shape disclosure**: unless `AiurShrinkerOptions::fixed_outer_shape` is
//!   set (it is off by default), the outer proof's active-circuit set and
//!   per-circuit heights depend on the witness and are visible in the proof,
//!   including under `--stark-zk`. The verifier does not require a fixed
//!   shape.

use crate::{
  breakdown::{self, ProofBreakdown},
  compact_codec,
  envelope::{
    AIUR_WIDE_ENVELOPE_VERSION, AiurLowering, COMPRESS_WRAP_ENTRYPOINT,
    ENTRYPOINT, ENVELOPE_MAGIC, EXTENSION_DEGREE, FRI_BATCHING_TENSOR,
    PROTOCOL_VERSION, ShrinkMode, is_shrunk,
  },
  params::OuterFriParams,
  public_args,
};
use aiur::{
  artifact::Package,
  bytecode::CheckedProgram,
  field::NativeField,
  trace::{
    TracePlan,
    stark::{
      Backend, BatchProof, CircuitStatistics, Parameters, RomLayout,
      VerifyingKey,
      wide::{Export, WideOuterBackend, WideOuterConfig, WideOuterProof},
    },
  },
};
use multi_stark::{
  p3_adapter::zk::{ZK_LEAF_SALT_BYTES, ZK_RANDOMIZER_WIDTH},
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

/// Wire tag for canonical fixed-shape `compact_codec` payload encoding, the
/// only payload codec a v3 envelope may carry. Tag `0` (`bincode`) is
/// rejected.
pub const AIUR_CODEC_COMPACT_V1: u8 = 1;

/// Domain-separation context for independent v3 Aiur shrinker VK pinning.
const AIUR_SHRINKER_VK_CONTEXT: &str = "ix/stark-shrinker/aiur-wide/v3/vk";

/// Maximum supported recursion hops for the v3 Aiur STARK shrinker.
pub const MAX_AIUR_HOPS: u8 = 2;

/// Default outer FRI parameters for `ix compress --stark` / `--stark-zk`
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

/// Short name of each admitted outer FRI profile, as `tools/formal-aiur.keys`
/// spells it.
pub const AIUR_PROFILE_NAMES: [(&str, OuterFriParams); 3] = [
  ("balanced", AIUR_DEFAULT_PARAMS),
  ("fast", AIUR_FAST_PARAMS),
  ("compact", AIUR_COMPACT_PARAMS),
];

/// The short name of an admitted outer FRI profile.
pub fn aiur_profile_name(params: OuterFriParams) -> Option<&'static str> {
  AIUR_PROFILE_NAMES.iter().find(|(_, p)| *p == params).map(|&(name, _)| name)
}

/// Hop count of the one shrinker configuration whose verifying keys are
/// pinned: the outer circuit verifies the inner proof directly.
pub const PINNED_HOPS: u8 = 1;

/// Lowering of the one shrinker configuration whose verifying keys are
/// pinned. `compiled-trace-v1` is a function of the outer package and this
/// crate alone; `lean-wide-v1` would also depend on a separately built Lean
/// exporter and its on-disk cache.
pub const PINNED_LOWERING: AiurLowering = AiurLowering::CompiledTraceV1;

/// Command that regenerates (and, without `--update`, checks) the pins in
/// `tools/formal-aiur.keys`.
pub const PIN_UPDATE_COMMAND: &str =
  "lake env lean --run Scripts/CheckFormalKeys.lean --update";

/// Where a v3 envelope's outer verifying key came from. Stored in the header
/// and hashed into `shrinker_vk_digest`, so a development key never equals a
/// pinned key for the same circuits and the marker cannot be changed without
/// changing the key the verifier derives.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AiurKeyPolicy {
  /// The key must equal the pin committed in `tools/formal-aiur.keys`.
  Pinned,
  /// Unpinned development key (`--dev-keys`), accepted only by a verifier in
  /// development mode.
  Development,
}

impl AiurKeyPolicy {
  pub const fn tag(self) -> u8 {
    match self {
      Self::Pinned => 0,
      Self::Development => 1,
    }
  }

  pub fn from_tag(tag: u8) -> Result<Self, String> {
    match tag {
      0 => Ok(Self::Pinned),
      1 => Ok(Self::Development),
      other => Err(format!(
        "unknown IXSTARK6 v3 key policy tag {other} (expected 0 = pinned or 1 = development); envelopes made before shrinker keys were pinned are not accepted, shrink the root again"
      )),
    }
  }
}

/// One committed shrinker verifying-key pin: the v3 `shrinker_vk_digest` of
/// the pinned configuration under `(mode, params)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AiurPin {
  pub mode: ShrinkMode,
  pub params: OuterFriParams,
  pub digest: [u8; 32],
}

/// The shrinker pins of `tools/formal-aiur.keys` (its `shrinker` lines).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AiurPins {
  pins: Vec<AiurPin>,
}

/// Leading word of a shrinker pin line.
const PIN_LINE_KIND: &str = "shrinker";

/// `--stark balanced, 1-hop compiled-trace-v1`.
fn configuration_label(mode: ShrinkMode, params: OuterFriParams) -> String {
  format!(
    "{} {}, {PINNED_HOPS}-hop {}",
    mode.cli_flag(),
    aiur_profile_name(params).unwrap_or("(unadmitted profile)"),
    PINNED_LOWERING.as_str()
  )
}

fn parse_hex32(hex: &str) -> Option<[u8; 32]> {
  if hex.len() != 64
    || !hex.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
  {
    return None;
  }
  let mut out = [0u8; 32];
  for (byte, pair) in out.iter_mut().zip(hex.as_bytes().chunks(2)) {
    *byte = u8::from_str_radix(std::str::from_utf8(pair).ok()?, 16).ok()?;
  }
  Some(out)
}

impl AiurPins {
  pub fn new(pins: Vec<AiurPin>) -> Result<Self, String> {
    let mut out = Self::default();
    for pin in pins {
      out.insert(pin)?;
    }
    Ok(out)
  }

  fn insert(&mut self, pin: AiurPin) -> Result<(), String> {
    if aiur_profile_name(pin.params).is_none() {
      return Err(format!(
        "shrinker pin for unadmitted outer FRI parameters {:?}",
        pin.params
      ));
    }
    if self.get(pin.mode, pin.params).is_some() {
      return Err(format!(
        "shrinker configuration {} is pinned twice",
        configuration_label(pin.mode, pin.params)
      ));
    }
    self.pins.push(pin);
    Ok(())
  }

  /// The pinned digest of the pinned configuration under `(mode, params)`.
  pub fn get(
    &self,
    mode: ShrinkMode,
    params: OuterFriParams,
  ) -> Option<&[u8; 32]> {
    self
      .pins
      .iter()
      .find(|p| p.mode == mode && p.params == params)
      .map(|p| &p.digest)
  }

  pub fn is_empty(&self) -> bool {
    self.pins.is_empty()
  }

  /// The `shrinker` lines of a pin file; every other line is skipped.
  /// A line is `shrinker <mode> <profile> <hops> <lowering> <digest>`, and
  /// must state the pinned hop count and lowering.
  pub fn parse(text: &str) -> Result<Self, String> {
    let mut out = Self::default();
    for raw in text.lines() {
      let line = raw.trim();
      let mut words = line.split_ascii_whitespace();
      if words.next() != Some(PIN_LINE_KIND) {
        continue;
      }
      let words: Vec<&str> = words.collect();
      let [mode, profile, hops, lowering, digest] = words[..] else {
        return Err(format!("malformed shrinker pin line `{line}`"));
      };
      let mode = match mode {
        "stark" | "stark-128" => ShrinkMode::Stark128,
        "stark-zk" | "stark-128-zk" => ShrinkMode::Stark128Zk,
        other => {
          return Err(format!("unknown shrinker mode `{other}` in `{line}`"));
        },
      };
      let Some(&(_, params)) =
        AIUR_PROFILE_NAMES.iter().find(|(name, _)| *name == profile)
      else {
        return Err(format!(
          "unknown shrinker profile `{profile}` in `{line}`"
        ));
      };
      if hops != PINNED_HOPS.to_string() || lowering != PINNED_LOWERING.as_str()
      {
        return Err(format!(
          "`{line}` pins a {hops}-hop {lowering} shrinker; only {PINNED_HOPS}-hop {} keys are pinned",
          PINNED_LOWERING.as_str()
        ));
      }
      let Some(digest) = parse_hex32(digest) else {
        return Err(format!("malformed shrinker key digest in `{line}`"));
      };
      out.insert(AiurPin { mode, params, digest })?;
    }
    Ok(out)
  }

  /// The `shrinker` lines stating these pins, in [`AIUR_PROFILES`] order.
  pub fn render(&self) -> String {
    let mut out = String::new();
    for (mode, params) in AIUR_PROFILES {
      if let (Some(digest), Some(profile)) =
        (self.get(mode, params), aiur_profile_name(params))
      {
        out.push_str(&format!(
          "{PIN_LINE_KIND} {} {profile} {PINNED_HOPS} {} {}\n",
          mode.cli_flag().trim_start_matches("--"),
          PINNED_LOWERING.as_str(),
          hex_digest(digest)
        ));
      }
    }
    out
  }
}

/// Which shrinker verifying keys a prover or verifier accepts.
#[derive(Clone, Copy, Debug)]
pub enum AiurKeys<'a> {
  /// Only the pinned configuration, and only keys equal to its pins.
  Pinned(&'a AiurPins),
  /// Development mode (`--dev-keys`): any configuration, keys unchecked;
  /// proofs are marked [`AiurKeyPolicy::Development`].
  Development,
}

impl AiurKeys<'_> {
  /// The policy proofs made under these keys carry.
  pub const fn policy(self) -> AiurKeyPolicy {
    match self {
      Self::Pinned(_) => AiurKeyPolicy::Pinned,
      Self::Development => AiurKeyPolicy::Development,
    }
  }

  /// Require `(hops, lowering)` to be the pinned configuration when keys are
  /// pinned.
  pub fn require_configuration(
    self,
    hops: u8,
    lowering: AiurLowering,
  ) -> Result<(), String> {
    if matches!(self, Self::Pinned(_))
      && (hops != PINNED_HOPS || lowering != PINNED_LOWERING)
    {
      return Err(format!(
        "a {hops}-hop {} shrinker has no pinned verifying key: only {PINNED_HOPS}-hop {} keys are pinned in tools/formal-aiur.keys. Pass --dev-keys to use unpinned development keys",
        lowering.as_str(),
        PINNED_LOWERING.as_str()
      ));
    }
    Ok(())
  }

  /// The pinned digest for `(mode, params)`; `None` in development mode.
  /// Fails when keys are pinned and the configuration has no pin.
  pub fn pinned_digest(
    self,
    mode: ShrinkMode,
    params: OuterFriParams,
  ) -> Result<Option<[u8; 32]>, String> {
    match self {
      Self::Development => Ok(None),
      Self::Pinned(pins) => pins.get(mode, params).copied().map(Some).ok_or_else(
        || {
          format!(
            "tools/formal-aiur.keys pins no shrinker verifying key for {}: the file has no `shrinker` line for this configuration. To pin the keys, run `{PIN_UPDATE_COMMAND}` (it rebuilds the formal programs; see \"Regenerating the pins\" in docs/aiur-stark-shrinker-migration.md), review the diff of tools/formal-aiur.keys and commit it. To verify without pins, pass --dev-keys (unpinned development keys)",
            configuration_label(mode, params)
          )
        },
      ),
    }
  }

  /// Require `derived`, the key derived from the local artifacts for
  /// `(mode, params)`, to be the pinned one when keys are pinned.
  pub fn check_derived(
    self,
    mode: ShrinkMode,
    params: OuterFriParams,
    derived: &[u8; 32],
  ) -> Result<(), String> {
    if let Some(pin) = self.pinned_digest(mode, params)?
      && &pin != derived
    {
      return Err(format!(
        "the shrinker verifying key for {} is not the pinned one: tools/formal-aiur.keys pins {}, the local artifacts derive {}. If the circuits changed on purpose, regenerate the pins with `{PIN_UPDATE_COMMAND}`; pass --dev-keys to use unpinned development keys",
        configuration_label(mode, params),
        hex_digest(&pin),
        hex_digest(derived)
      ));
    }
    Ok(())
  }

  /// Admit an envelope header before any outer system is built: with pinned
  /// keys, the envelope must not be a development proof, must use the
  /// pinned configuration, and must carry the pinned key.
  pub fn admit_header(self, header: &AiurShrinkHeader) -> Result<(), String> {
    if matches!(self, Self::Development) {
      return Ok(());
    }
    if header.key_policy == AiurKeyPolicy::Development {
      return Err(
        "the proof was produced with unpinned development keys (`ix compress --dev-keys`); it is accepted only by `ix verify --dev-keys`"
          .into(),
      );
    }
    self.require_configuration(header.hops, header.lowering)?;
    if let Some(pin) = self.pinned_digest(header.mode, header.params)?
      && pin != header.shrinker_vk_digest
    {
      return Err(format!(
        "the envelope's shrinker verifying key {} is not the one tools/formal-aiur.keys pins for {} ({})",
        hex_digest(&header.shrinker_vk_digest),
        configuration_label(header.mode, header.params),
        hex_digest(&pin)
      ));
    }
    Ok(())
  }
}

/// Fixed binary header size in bytes for `IXSTARK6\0` v3 envelopes.
pub const AIUR_WIDE_HEADER_LEN: usize = 9 // magic "IXSTARK6\0"
  + 2 // envelope_version = 3
  + 2 // protocol_version = 6
  + 2 // extension_degree = 3
  + 1 // mode_tag (1=v6, 2=v6-zk)
  + 1 // fri_batching = 1 (Tensor)
  + 1 // payload_codec (1=compact-v1; any other tag is rejected)
  + 1 // hops (1 or 2)
  + 1 // lowering (1=lean-wide-v1, 2=compiled-trace-v1, 3=lean-tiling2-v1)
  + 2 * 9 // lb, cap, lfp, mla, q, cpow, qpow, zk_randomizer_width, min_log_degree
  + 32 * 3 // shrinker_vk_digest, inner_vk_digest, claim_digest
  + 1 // key_policy (0=pinned, 1=development)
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
  /// Prove every circuit active at its exact aligned export capacity so the
  /// outer proof's `active` set and `log_degrees` do not depend on the
  /// witness. Off by default; it is a prover-side choice that the verifier
  /// neither pins nor checks.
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
/// The payload codec byte is always [`AIUR_CODEC_COMPACT_V1`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AiurShrinkHeader {
  pub mode: ShrinkMode,
  pub params: OuterFriParams,
  pub hops: u8,
  pub lowering: AiurLowering,
  pub zk_randomizer_width: u16,
  pub min_log_degree: u16,
  pub shrinker_vk_digest: [u8; 32],
  pub inner_vk_digest: [u8; 32],
  pub claim_digest: [u8; 32],
  pub key_policy: AiurKeyPolicy,
  pub proof_len: u64,
}

/// Complete decoded `IXSTARK6\0` v3 Aiur shrunk proof envelope.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AiurShrinkEnvelope {
  pub header: AiurShrinkHeader,
  pub proof_bytes: Vec<u8>,
}

/// Everything the v3 Aiur shrinker verifying-key pin commits to.
#[derive(Clone, Copy, Debug)]
pub struct AiurVkPreimage<'a> {
  pub mode: ShrinkMode,
  pub params: OuterFriParams,
  pub hops: u8,
  pub lowering: AiurLowering,
  pub key_policy: AiurKeyPolicy,
  pub zk_randomizer_width: usize,
  pub min_log_degree: usize,
  /// `CALL` channel tag (word 0 of the outer entrypoint's claim).
  pub entry_call_channel: u64,
  /// Callable index of the outer entrypoint (word 1 of its claim).
  pub entry_function_index: u64,
  /// Present exactly when `hops == 2`.
  pub hop1_pin: Option<&'a Hop1Pin>,
  pub system_vk_digest: &'a [u8; 32],
  pub preprocessed_roots: Option<&'a [[u8; 32]]>,
}

/// Independently derive the canonical v3 Aiur shrinker verifying-key pin
/// committing to mode, `OuterFriParams`, the `compact-v1` codec tag, hops,
/// lowering, key policy, ZK parameters, entrypoint identity, optional `Hop1Pin`, outer
/// `system.vk_digest`, and preprocessed Merkle cap roots.
pub fn compute_aiur_shrinker_vk_digest(
  preimage: &AiurVkPreimage<'_>,
) -> Result<[u8; 32], String> {
  let AiurVkPreimage {
    mode,
    params,
    hops,
    lowering,
    key_policy,
    zk_randomizer_width,
    min_log_degree,
    entry_call_channel,
    entry_function_index,
    hop1_pin,
    system_vk_digest,
    preprocessed_roots,
  } = *preimage;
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
  hasher.update(&[AIUR_CODEC_COMPACT_V1]);
  hasher.update(&[hops]);
  hasher.update(&[lowering.tag()]);
  hasher.update(&[key_policy.tag()]);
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
  if codec_tag != AIUR_CODEC_COMPACT_V1 {
    return Err(format!(
      "unsupported IXSTARK6 v3 payload codec tag {codec_tag}: only compact-v1 ({AIUR_CODEC_COMPACT_V1}) is admitted"
    ));
  }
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
  let key_policy = AiurKeyPolicy::from_tag(bytes[pos])?;
  pos += 1;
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
          "transparent --stark v3 envelope must have zk_randomizer_width=0 and min_log_degree=0 (got {zk_randomizer_width}, {min_log_degree})"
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
    hops,
    lowering,
    zk_randomizer_width,
    min_log_degree,
    shrinker_vk_digest,
    inner_vk_digest,
    claim_digest,
    key_policy,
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
    out.push(AIUR_CODEC_COMPACT_V1);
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
    out.push(self.header.key_policy.tag());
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
  pub hops: u8,
  pub lowering: AiurLowering,
  pub key_policy: AiurKeyPolicy,
  /// Whether the outer verifying key was actually compared against a committed
  /// `tools/formal-aiur.keys` pin during verification (`false` under
  /// `--dev-keys` or direct unpinned verifier calls, closing `D2b-9`).
  pub pin_verified: bool,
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
    pin_verified: bool,
  ) -> Self {
    Self {
      mode: header.mode,
      params: header.params,
      hops: header.hops,
      lowering: header.lowering,
      key_policy: header.key_policy,
      pin_verified,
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

  /// Format a concise trust and zero-knowledge banner for CLI output.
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
        "BLINDED (v6-zk hiding-PCS construction: 2x odd-coset blinding, W_R={} randomizer, {ZK_LEAF_SALT_BYTES}-byte BLAKE3-CTR leaf salts, telescoping quotient blinding, blinded accumulators, min_log_degree={}; the outer active-circuit set and heights are not fixed by the verifier and may reveal witness-dependent sizes; no hiding property is proved for the shipped Rust prover)",
        self.zk_randomizer_width, self.min_log_degree
      ),
    };
    let (kib_whole, kib_tenth) = breakdown::kib_tenths(self.envelope_bytes);
    let key_label = match (self.key_policy, self.pin_verified) {
      (AiurKeyPolicy::Pinned, true) => "Pinned VK : ",
      (AiurKeyPolicy::Pinned, false) => {
        "Unchecked : UNVERIFIED pin (--dev-keys / no pin checked) "
      },
      (AiurKeyPolicy::Development, _) => {
        "Dev VK    : UNPINNED development key (--dev-keys) "
      },
    };
    format!(
      "Endpoint 1 Native Fp^3 Aiur STARK Shrinker ({flag} / {proto}, {hops}-hop, {lowering}, compact-v1)\n\
       \x20 Circuits  : Lean-compiled Aiur ({active}/{total} circuits active)\n\
       \x20 Field/PCS : Fp^3 = Fp[X]/(X^3 - X - 1) | BLAKE3 derive_key | FriBatching::Tensor\n\
       \x20 FRI query : {johnson_whole}.{johnson_frac:02}b finite-m Johnson (m=16) | {ud_whole}.{ud_frac:02}b provable UD | {conj}b conjectured; query-phase floor terms (lb={lb}, q={q}, mla={mla}, lfp={lfp}, cpow={cpow}, qpow={qpow})\n\
       \x20 Trust     : Transparent (zero trusted setup) | 32-byte BLAKE3: ~128-bit classical, ~85-bit quantum collision resistance\n\
       \x20 Privacy   : {zk_line}\n\
       \x20 {key_label}{svk}\n\
       \x20 Inner VK  : {ivk}\n\
       \x20 Claim     : {claim}\n\
       \x20 Proof     : {env} bytes ({kib_whole}.{kib_tenth} KiB; {raw} B payload) | Verified in {ms:.2} ms",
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
  let mem_by_ci: std::collections::HashMap<usize, usize> =
    rows_backend.memory_circuits().into_iter().map(|(w, ci)| (ci, w)).collect();
  let mut out = Vec::with_capacity(order.len());
  for &ci in &order {
    if let Some(&rom_width) = mem_by_ci.get(&ci) {
      // Sized from `m16384w64-v5.layout.json` and Blackwell Init+Std/Mathlib
      // `CompressWrap` / `StarkShrink` measurements (with headroom so neither
      // `ROM:5`/`ROM:32`/`ROM:34` nor unlisted ROM widths fall back to 2^11
      // and overflow on full roots).
      let rom_log: u8 = match rom_width {
        3 => 21,
        10 | 32 => 20,
        6 => 18,
        4 | 5 | 34 => 17,
        26 => 14,
        // Covers `ROM:7` and any unlisted ROM widths (`<= 524,288` rows).
        _ => 19,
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
) -> Result<
  (Vec<u8>, [u8; 32], Arc<Program>, Arc<TracePlan<'static, Field>>),
  String,
> {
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
  let input = rows.wide_input(
    &artifact_path,
    digest_hex.as_str(),
    entry_name,
    &capacities,
  )?;
  let (layout_bytes, fixed_bytes) = exporter.export(&input)?;
  Export::parse(&layout_bytes, &fixed_bytes)
}

/// Whether an outer backend is built to prove (on `device`, keeping the prover
/// key) or only to verify (CPU, no prover key).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OuterRole {
  Prover { device: Option<i32> },
  Verifier,
}

impl OuterRole {
  const fn label(self) -> &'static str {
    match self {
      Self::Prover { .. } => "shrinker",
      Self::Verifier => "verifier",
    }
  }
}

/// A constructed outer `WideOuterBackend` together with its entrypoint,
/// lowering and independently derived shrinker VK digest.
struct OuterCircuit {
  program: Arc<Program>,
  entrypoint: AiurEntrypoint,
  backend: WideOuterBackend<'static, 'static, Field>,
  lowering: AiurLowering,
  key_policy: AiurKeyPolicy,
  vk_digest: [u8; 32],
}

/// What an outer circuit is built for: its admitted profile, the Hop-1 pin
/// in 2-hop mode, and the key policy its digest commits to.
#[derive(Clone, Copy)]
struct OuterTarget<'a> {
  mode: ShrinkMode,
  params: OuterFriParams,
  hop1_pin: Option<&'a Hop1Pin>,
  key_policy: AiurKeyPolicy,
}

impl OuterCircuit {
  /// Build the outer circuit for `package` (1-hop when `hop1_pin` is `None`,
  /// 2-hop otherwise) and derive its shrinker VK digest.
  fn build(
    package: Package,
    target: OuterTarget<'_>,
    options: &AiurShrinkerOptions,
    role: OuterRole,
    exporter: Option<&dyn WideExporter>,
  ) -> Result<Self, String> {
    let OuterTarget { mode, params, hop1_pin, key_policy } = target;
    if options.enforce_security_floor {
      params.check()?;
    }
    if mode.is_zk() && params.log_blowup < 3 {
      return Err(format!(
        "v6-zk Aiur {} requires log_blowup >= 3 (got {})",
        role.label(),
        params.log_blowup
      ));
    }
    let hops: u8 = if hop1_pin.is_some() { 2 } else { 1 };
    let (pkg_bytes, artifact_digest, program, plan) =
      load_program_and_plan(package)?;
    let entrypoint = AiurEntrypoint::detect(&program)?;
    if hops == 2 && entrypoint != AiurEntrypoint::CompressWrapVerifyRoot {
      return Err(format!(
        "2-hop Aiur {} requires `{COMPRESS_WRAP_ENTRYPOINT}` entrypoint (got `{}`)",
        role.label(),
        entrypoint.name()
      ));
    }
    let (device, keep_prover_key) = match role {
      OuterRole::Prover { device } => (device, true),
      OuterRole::Verifier => (None, false),
    };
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
    let (backend, lowering) = if let Some(exporter) = exporter {
      let default_max_log: u8 = if hops == 2 { 20 } else { 21 };
      let export = export_wide_for_plan(
        &pkg_bytes,
        &artifact_digest,
        &plan,
        entrypoint.name(),
        options.wide_capacities_log.as_deref(),
        default_max_log,
        exporter,
      )?;
      let backend =
        WideOuterBackend::from_export(Arc::clone(&plan), export, config)?;
      (backend, AiurLowering::LeanWideV1)
    } else {
      let backend =
        WideOuterBackend::from_plan_standalone(Arc::clone(&plan), config)?;
      (backend, AiurLowering::CompiledTraceV1)
    };
    let (entry_call_channel, entry_function_index) =
      extract_entry_ids(&backend, entrypoint)?;
    let prep_roots = backend.preprocessed_roots();
    let vk_digest = compute_aiur_shrinker_vk_digest(&AiurVkPreimage {
      mode,
      params,
      hops,
      lowering,
      key_policy,
      zk_randomizer_width: backend.zk_randomizer_width(),
      min_log_degree: backend.min_log_degree(),
      entry_call_channel,
      entry_function_index,
      hop1_pin,
      system_vk_digest: &backend.vk_digest(),
      preprocessed_roots: prep_roots.as_deref(),
    })?;
    Ok(Self { program, entrypoint, backend, lowering, key_policy, vk_digest })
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
  Ok((dummy_claim[0].as_canonical_u64(), dummy_claim[1].as_canonical_u64()))
}

/// An encoded Protocol `v6` proof: verifying key, claims and batch proof
/// bytes.
#[derive(Clone, Copy, Debug)]
pub struct InnerProof<'a> {
  pub key: &'a [u8],
  pub claims: &'a [u8],
  pub proof: &'a [u8],
}

/// Fail-closed pre-check of the inner Protocol `v6` proof before executing
/// inside Aiur, rejecting retired `v5`/`Fp^2` keys, malformed claims, or
/// non-canonical/trailing proof bytes up front. Returns the statement
/// `(BLAKE3(key), BLAKE3(claims))`.
fn validate_inner_v6_proof(inner: InnerProof<'_>) -> Result<Statement, String> {
  let vk = VerifyingKey::from_bytes(inner.key)
    .map_err(|e| format!("invalid inner v6 verifying key: {e}"))?;
  let claims = compress_wrap::decode_claims(inner.claims)?;
  if claims.is_empty() {
    return Err("inner claims list is empty".into());
  }
  let proof = BatchProof::from_bytes(inner.proof)
    .map_err(|e| format!("invalid inner v6 batch proof: {e}"))?;
  if proof
    .to_bytes()
    .map_err(|e| format!("inner proof re-encode failed: {e}"))?
    != inner.proof
  {
    return Err("noncanonical or trailing inner proof bytes".into());
  }
  vk.verify(&claims, &proof)
    .map_err(|e| format!("inner v6 proof failed native verification: {e}"))?;
  Ok(Statement {
    key_digest: *blake3::hash(inner.key).as_bytes(),
    claims_digest: *blake3::hash(inner.claims).as_bytes(),
  })
}

fn encode_outer_proof(
  backend: &WideOuterBackend<'_, '_, Field>,
  proof: &WideOuterProof,
) -> Result<(Vec<u8>, ProofBreakdown), String> {
  match proof {
    WideOuterProof::Transparent(p) => {
      let system = backend
        .system_v6()
        .ok_or("internal error: transparent proof on ZK backend")?;
      let wire = compact_codec::encode_v6(system, p)?;
      let breakdown = breakdown::analyze_v6(p, wire.len())?;
      Ok((wire, breakdown))
    },
    WideOuterProof::Zk(p) => {
      let system = backend
        .system_zk()
        .ok_or("internal error: ZK proof on transparent backend")?;
      let wire = compact_codec::encode_v6_zk(system, p)?;
      let breakdown = breakdown::analyze_v6_zk(p, wire.len())?;
      Ok((wire, breakdown))
    },
  }
}

/// Decode a canonical `compact-v1` outer proof, returning it with its number
/// of active circuits.
fn decode_outer_proof(
  backend: &WideOuterBackend<'_, '_, Field>,
  mode: ShrinkMode,
  bytes: &[u8],
) -> Result<(WideOuterProof, usize), String> {
  match mode {
    ShrinkMode::Stark128 => {
      let system = backend
        .system_v6()
        .ok_or("cross-mode replay: transparent proof on ZK verifier")?;
      let proof = compact_codec::decode_v6(system, bytes)?;
      if compact_codec::encode_v6(system, &proof)? != bytes {
        return Err(
          "noncanonical compact-v1 encoding in v6 outer proof".into(),
        );
      }
      let active = proof.active.iter().filter(|&&a| a).count();
      Ok((WideOuterProof::Transparent(proof), active))
    },
    ShrinkMode::Stark128Zk => {
      let system = backend
        .system_zk()
        .ok_or("cross-mode replay: ZK proof on transparent verifier")?;
      let proof = compact_codec::decode_v6_zk(system, bytes)?;
      if compact_codec::encode_v6_zk(system, &proof)? != bytes {
        return Err(
          "noncanonical compact-v1 encoding in v6-zk outer proof".into(),
        );
      }
      let active = proof.active.iter().filter(|&&a| a).count();
      Ok((WideOuterProof::Zk(proof), active))
    },
  }
}

/// Lean-compiled Aiur Endpoint 1 STARK shrinker (`IXSTARK6\0` v3).
///
/// Wraps a Protocol `v6` (`Fp^3`) inner proof in either 1 hop (direct outer
/// `StarkShrink`) or 2 hops (`CompressWrap` Hop-1 -> `StarkShrink` Hop-2).
pub struct AiurStarkShrinker {
  outer: OuterCircuit,
  mode: ShrinkMode,
  params: OuterFriParams,
  hops: u8,
  hop1_pin: Option<Hop1Pin>,
}

impl AiurStarkShrinker {
  /// Construct an outer Aiur shrinker for the admitted `(mode, params)`
  /// profile (1-hop when `hop1_pin` is `None`, 2-hop when `hop1_pin` is
  /// `Some`). With pinned `keys` the configuration must be the pinned one and
  /// the derived key must equal its pin, checked before anything is proved.
  pub fn new(
    package: Package,
    (mode, params): (ShrinkMode, OuterFriParams),
    options: &AiurShrinkerOptions,
    hop1_pin: Option<Hop1Pin>,
    device: Option<i32>,
    exporter: Option<&dyn WideExporter>,
    keys: AiurKeys<'_>,
  ) -> Result<Self, String> {
    let hops = if hop1_pin.is_some() { 2 } else { 1 };
    let lowering = if exporter.is_some() {
      AiurLowering::LeanWideV1
    } else {
      AiurLowering::CompiledTraceV1
    };
    keys.require_configuration(hops, lowering)?;
    keys.pinned_digest(mode, params)?;
    let outer = OuterCircuit::build(
      package,
      OuterTarget {
        mode,
        params,
        hop1_pin: hop1_pin.as_ref(),
        key_policy: keys.policy(),
      },
      options,
      OuterRole::Prover { device },
      exporter,
    )?;
    keys.check_derived(mode, params, &outer.vk_digest)?;
    Ok(Self { outer, mode, params, hops, hop1_pin })
  }

  pub const fn key_policy(&self) -> AiurKeyPolicy {
    self.outer.key_policy
  }

  pub const fn vk_digest(&self) -> &[u8; 32] {
    &self.outer.vk_digest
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
    self.outer.lowering
  }

  pub fn statistics(&self) -> Vec<CircuitStatistics> {
    self.outer.backend.statistics()
  }

  /// Prove a 1-hop outer `v6` / `v6-zk` proof directly wrapping `inner` and
  /// emit a self-verified `IXSTARK6\0` v3 envelope.
  pub fn shrink_1hop(
    &mut self,
    inner: InnerProof<'_>,
    drop_key_after_prove: bool,
  ) -> Result<AiurShrinkOutput, String> {
    if self.hops != 1 {
      return Err(
                "shrink_1hop called on a 2-hop AiurStarkShrinker; use shrink_hop2_from_hop1".into(),
            );
    }
    let statement = validate_inner_v6_proof(inner)?;
    self.prove_outer(inner, &statement, &statement, 0.0, drop_key_after_prove)
  }

  /// Prove Hop 2 of a 2-hop shrink from an already-produced Hop-1
  /// `CompressWrap` proof `hop1`, binding the original root statement
  /// `(root_vk_digest, root_claims_digest)` in the `IXSTARK6\0` v3 envelope
  /// header.
  pub fn shrink_hop2_from_hop1(
    &mut self,
    root: &Statement,
    hop1: InnerProof<'_>,
    hop1_ms: f64,
    drop_key_after_prove: bool,
  ) -> Result<AiurShrinkOutput, String> {
    let pin = self
      .hop1_pin
      .ok_or("shrink_hop2_from_hop1 requires a 2-hop AiurStarkShrinker")?;
    let hop1_statement = validate_inner_v6_proof(hop1)?;
    if hop1_statement.key_digest != pin.vk_digest {
      return Err(
        "Hop-1 verifying key digest does not match pinned Hop1Pin".into(),
      );
    }
    let expected_hop2_stmt =
      pin.hop2_statement(root.key_digest, root.claims_digest);
    if hop1_statement.claims_digest != expected_hop2_stmt.claims_digest {
      return Err(
                "Hop-1 claims digest does not match deterministic (root_vk, root_claims) binding"
                    .into(),
            );
    }
    self.prove_outer(hop1, &hop1_statement, root, hop1_ms, drop_key_after_prove)
  }

  /// Prove the outer circuit over `verified` (whose statement is
  /// `verified_statement`) and emit an envelope whose header binds
  /// `header_statement`.
  fn prove_outer(
    &mut self,
    verified: InnerProof<'_>,
    verified_statement: &Statement,
    header_statement: &Statement,
    hop1_ms: f64,
    drop_key_after_prove: bool,
  ) -> Result<AiurShrinkOutput, String> {
    let entrypoint = self.outer.entrypoint;
    let t_outer = Instant::now();
    let args = entrypoint
      .args(&verified_statement.key_digest, &verified_statement.claims_digest);
    let advice = stark_verifier::advice(
      self.outer.program.field(),
      verified.key,
      verified.claims,
      verified.proof,
    )?;
    let record = stark_verifier::prepare_advice(&self.outer.program, &advice)?
      .execute(entrypoint.name(), args.clone())
      .map_err(|e| {
        format!(
          "outer Aiur verifier execution (`{}`) failed: {e}",
          entrypoint.name()
        )
      })?;
    if !record.output.is_empty() {
      return Err("outer Aiur verifier returned a non-unit value".into());
    }
    let backend = &mut self.outer.backend;
    let (_claim, proof, dims) = if drop_key_after_prove {
      backend.prove_and_drop_key(entrypoint.name(), &args, &[], record)?
    } else {
      backend.prove(entrypoint.name(), &args, &[], record)?
    };
    let outer_prove_ms = t_outer.elapsed().as_secs_f64() * 1000.0;

    let backend = &self.outer.backend;
    let (proof_bytes, breakdown) = encode_outer_proof(backend, &proof)?;
    let proof_len = u64::try_from(proof_bytes.len())
      .map_err(|err| format!("outer proof length exceeds u64: {err}"))?;
    let zk_randomizer_width = u16::try_from(backend.zk_randomizer_width())
      .map_err(|err| format!("zk_randomizer_width exceeds u16: {err}"))?;
    let min_log_degree = u16::try_from(backend.min_log_degree())
      .map_err(|err| format!("min_log_degree exceeds u16: {err}"))?;

    let header = AiurShrinkHeader {
      mode: self.mode,
      params: self.params,
      hops: self.hops,
      lowering: self.outer.lowering,
      zk_randomizer_width,
      min_log_degree,
      shrinker_vk_digest: self.outer.vk_digest,
      inner_vk_digest: header_statement.key_digest,
      claim_digest: header_statement.claims_digest,
      key_policy: self.outer.key_policy,
      proof_len,
    };
    let envelope_bytes =
      AiurShrinkEnvelope { header, proof_bytes }.to_bytes()?;

    // Fail-closed self-verification of the serialized wire envelope before
    // returning it to any caller.
    let t_verify = Instant::now();
    let (decoded_proof, active_circuits) = decode_outer_proof(
      backend,
      self.mode,
      &envelope_bytes[AIUR_WIDE_HEADER_LEN..],
    )?;
    let expected_claim = backend.claim(entrypoint.name(), &args, &[])?;
    backend.verify_claim(&expected_claim, &decoded_proof)?;
    let verify_ms = t_verify.elapsed().as_secs_f64() * 1000.0;

    let circuit_dims = backend
      .statistics()
      .into_iter()
      .zip(dims)
      .map(|(s, (h, w))| (s.name, h, w))
      .collect();
    let report = AiurShrinkVerifyReport::build(
      &header,
      envelope_bytes.len(),
      verify_ms,
      active_circuits,
      backend.num_circuits(),
      self.outer.key_policy == AiurKeyPolicy::Pinned,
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
/// without a prover key. It does not consult the committed pins:
/// [`verify_aiur_with_package`] compares its digest with them.
pub struct AiurStarkShrinkerVerifier {
  outer: OuterCircuit,
  mode: ShrinkMode,
  params: OuterFriParams,
  hops: u8,
  hop1_pin: Option<Hop1Pin>,
}

impl AiurStarkShrinkerVerifier {
  /// Construct an independent CPU-only verifier for `IXSTARK6\0` v3 envelopes
  /// of the admitted `(mode, params)` profile carrying `key_policy`.
  pub fn new(
    package: Package,
    (mode, params): (ShrinkMode, OuterFriParams),
    options: &AiurShrinkerOptions,
    hop1_pin: Option<Hop1Pin>,
    exporter: Option<&dyn WideExporter>,
    key_policy: AiurKeyPolicy,
  ) -> Result<Self, String> {
    let outer = OuterCircuit::build(
      package,
      OuterTarget { mode, params, hop1_pin: hop1_pin.as_ref(), key_policy },
      options,
      OuterRole::Verifier,
      exporter,
    )?;
    let hops = if hop1_pin.is_some() { 2 } else { 1 };
    Ok(Self { outer, mode, params, hops, hop1_pin })
  }

  pub const fn key_policy(&self) -> AiurKeyPolicy {
    self.outer.key_policy
  }

  pub const fn vk_digest(&self) -> &[u8; 32] {
    &self.outer.vk_digest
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
    self.outer.lowering
  }

  /// Verify an `IXSTARK6\0` v3 envelope fail-closed against the pinned
  /// shrinker VK digest and the caller's independently authorized
  /// `expected_inner_vk_digest` and `expected_claim_digest`, both of which the
  /// envelope header must equal.
  pub fn verify(
    &self,
    envelope_bytes: &[u8],
    expected_inner_vk_digest: &[u8; 32],
    expected_claim_digest: &[u8; 32],
  ) -> Result<AiurShrinkVerifyReport, String> {
    self
      .verify_with_inputs(
        envelope_bytes,
        expected_inner_vk_digest,
        expected_claim_digest,
      )
      .map(|(report, _)| report)
  }

  /// [`Self::verify`], also returning what an independent verifier of the
  /// outer proof reads: the outer key in CertiFRI's byte layout, the expected
  /// claim, the compact proof bytes and the profile.
  pub fn verify_with_inputs(
    &self,
    envelope_bytes: &[u8],
    expected_inner_vk_digest: &[u8; 32],
    expected_claim_digest: &[u8; 32],
  ) -> Result<(AiurShrinkVerifyReport, OuterProofInputs), String> {
    let t0 = Instant::now();
    let envelope = AiurShrinkEnvelope::from_bytes(envelope_bytes)?;
    let h = &envelope.header;
    check_header_against(
      h,
      &ExpectedHeader {
        mode: self.mode,
        params: self.params,
        hops: self.hops,
        lowering: self.outer.lowering,
        key_policy: self.outer.key_policy,
        shrinker_vk_digest: &self.outer.vk_digest,
        inner_vk_digest: expected_inner_vk_digest,
        claim_digest: expected_claim_digest,
      },
    )?;

    let verified = match self.hop1_pin {
      None => Statement {
        key_digest: h.inner_vk_digest,
        claims_digest: h.claim_digest,
      },
      Some(pin) => pin.hop2_statement(h.inner_vk_digest, h.claim_digest),
    };
    let entrypoint = self.outer.entrypoint;
    let backend = &self.outer.backend;
    let args = entrypoint.args(&verified.key_digest, &verified.claims_digest);
    let expected_claim = backend.claim(entrypoint.name(), &args, &[])?;
    let (proof, active_circuits) =
      decode_outer_proof(backend, self.mode, &envelope.proof_bytes)?;
    backend.verify_claim(&expected_claim, &proof)?;
    let verify_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let report = AiurShrinkVerifyReport::build(
      h,
      envelope_bytes.len(),
      verify_ms,
      active_circuits,
      backend.num_circuits(),
      false,
    );
    let inputs = OuterProofInputs {
      zk: self.mode.is_zk(),
      profile: aiur_profile_name(self.params).unwrap_or("").to_owned(),
      key_bytes: backend.verifying_key_bytes()?,
      claims_bytes: stark_verifier::claims_bytes(&[expected_claim]),
      proof_bytes: envelope.proof_bytes.clone(),
      fixed_bytes: fixed_trace_bytes(
        backend.num_circuits(),
        backend.fixed_traces(),
      )?,
    };
    Ok((report, inputs))
  }
}

/// What an independent verifier of a v3 outer proof reads, after the Rust
/// verifier accepted it: whether it is hiding, the outer FRI profile's name
/// ([`AIUR_PROFILE_NAMES`]), the outer verifying key in CertiFRI's byte layout
/// (derived from the pinned package), the expected claim
/// (`stark_verifier::claims_bytes`) and the compact proof bytes of the envelope.
pub struct OuterProofInputs {
  pub zk: bool,
  pub profile: String,
  pub key_bytes: Vec<u8>,
  pub claims_bytes: Vec<u8>,
  pub proof_bytes: Vec<u8>,
  /// The outer system's fixed traces ([`fixed_trace_bytes`]).
  pub fixed_bytes: Vec<u8>,
}

/// The fixed traces of a system of `circuits` circuits, one per circuit: the
/// circuit count, then per circuit its row count and width (both `0` for a
/// circuit without a fixed trace) and its rows of canonical values, all
/// little-endian (`u32` counts, `u64` values).
pub fn fixed_trace_bytes(
  circuits: usize,
  fixed: &[(usize, multi_stark::p3_matrix::dense::RowMajorMatrix<Val>)],
) -> Result<Vec<u8>, String> {
  let count = |n: usize| {
    u32::try_from(n).map_err(|e| format!("fixed trace size {n}: {e}"))
  };
  let mut out = count(circuits)?.to_le_bytes().to_vec();
  for ci in 0..circuits {
    match fixed.iter().find(|(i, _)| *i == ci) {
      None => out.extend_from_slice(&[0; 8]),
      Some((_, t)) => {
        let rows = t.values.len().checked_div(t.width).unwrap_or(0);
        out.extend_from_slice(&count(rows)?.to_le_bytes());
        out.extend_from_slice(&count(t.width)?.to_le_bytes());
        for v in &t.values {
          out.extend_from_slice(&v.as_canonical_u64().to_le_bytes());
        }
      },
    }
  }
  Ok(out)
}

impl OuterProofInputs {
  /// The inputs as one byte string: the hiding flag (one byte), then the
  /// profile name, the key, the claims, the proof and the fixed traces, each
  /// after its length as a little-endian `u32`.
  pub fn to_bytes(&self) -> Result<Vec<u8>, String> {
    let mut out = vec![u8::from(self.zk)];
    for part in [
      self.profile.as_bytes(),
      &self.key_bytes,
      &self.claims_bytes,
      &self.proof_bytes,
      &self.fixed_bytes,
    ] {
      let len = u32::try_from(part.len())
        .map_err(|e| format!("outer proof input too long: {e}"))?;
      out.extend_from_slice(&len.to_le_bytes());
      out.extend_from_slice(part);
    }
    Ok(out)
  }
}

/// The header fields a v3 verifier requires, taken from its own constants and
/// the caller's digests.
#[derive(Clone, Copy)]
struct ExpectedHeader<'a> {
  mode: ShrinkMode,
  params: OuterFriParams,
  hops: u8,
  lowering: AiurLowering,
  key_policy: AiurKeyPolicy,
  shrinker_vk_digest: &'a [u8; 32],
  inner_vk_digest: &'a [u8; 32],
  claim_digest: &'a [u8; 32],
}

fn check_header_against(
  h: &AiurShrinkHeader,
  expected: &ExpectedHeader<'_>,
) -> Result<(), String> {
  if h.mode != expected.mode {
    return Err(format!(
      "cross-mode replay rejected: verifier expects {}, envelope claims {}",
      expected.mode.cli_flag(),
      h.mode.cli_flag()
    ));
  }
  if h.params != expected.params {
    return Err(format!(
      "outer FRI parameter mismatch: verifier expects {:?}, envelope claims {:?}",
      expected.params, h.params
    ));
  }
  if h.hops != expected.hops {
    return Err(format!(
      "hop count mismatch: verifier expects {} hop(s), envelope claims {}",
      expected.hops, h.hops
    ));
  }
  if h.lowering != expected.lowering {
    return Err(format!(
      "Aiur lowering mismatch: verifier expects {}, envelope claims {}",
      expected.lowering.as_str(),
      h.lowering.as_str()
    ));
  }
  if h.key_policy != expected.key_policy {
    return Err(format!(
      "key policy mismatch: verifier expects {:?} keys, envelope claims {:?}",
      expected.key_policy, h.key_policy
    ));
  }
  if &h.shrinker_vk_digest != expected.shrinker_vk_digest {
    return Err(format!(
      "shrinker VK digest mismatch: expected {}, envelope claims {}",
      hex_digest(expected.shrinker_vk_digest),
      hex_digest(&h.shrinker_vk_digest)
    ));
  }
  if &h.inner_vk_digest != expected.inner_vk_digest {
    return Err(format!(
      "inner VK digest mismatch: expected {}, envelope claims {}",
      hex_digest(expected.inner_vk_digest),
      hex_digest(&h.inner_vk_digest)
    ));
  }
  if &h.claim_digest != expected.claim_digest {
    return Err(format!(
      "claim digest mismatch: expected {}, envelope claims {}",
      hex_digest(expected.claim_digest),
      hex_digest(&h.claim_digest)
    ));
  }
  Ok(())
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

/// Read a `.ixa` package file once and return its bytes, after checking that
/// they hash to `expected_digest` when one is given. Pass the returned bytes
/// to the shrink/verify entry points so the pinned bytes are the ones used.
pub fn read_package(
  path: &Path,
  expected_digest: Option<&[u8; 32]>,
) -> Result<Vec<u8>, String> {
  let bytes = std::fs::read(path)
    .map_err(|e| format!("reading {}: {e}", path.display()))?;
  if let Some(expected) = expected_digest {
    let actual = *blake3::hash(&bytes).as_bytes();
    if &actual != expected {
      return Err(format!(
        "package digest mismatch for {}: pinned {} != loaded {}. If the program changed on purpose, regenerate tools/formal-aiur.keys with `{PIN_UPDATE_COMMAND}` (see \"Regenerating the pins\" in docs/aiur-stark-shrinker-migration.md)",
        path.display(),
        hex_digest(expected),
        hex_digest(&actual)
      ));
    }
  }
  Ok(bytes)
}

/// Outer-proof settings shared by the 1-hop and 2-hop shrink entry points.
pub struct AiurProveConfig<'a> {
  pub mode: ShrinkMode,
  pub params: OuterFriParams,
  pub options: AiurShrinkerOptions,
  pub device: Option<i32>,
  /// Lean `WideExport` tool (`lean-wide-v1` lowering); `None` selects the
  /// standalone `compiled-trace-v1` lowering.
  pub exporter: Option<&'a dyn WideExporter>,
  /// The committed pins the derived key must equal, or development keys.
  pub keys: AiurKeys<'a>,
}

impl AiurProveConfig<'_> {
  fn lowering(&self) -> AiurLowering {
    if self.exporter.is_some() {
      AiurLowering::LeanWideV1
    } else {
      AiurLowering::CompiledTraceV1
    }
  }
}

/// End-to-end 1-hop Aiur Endpoint 1 shrink (`Catalog` / small roots) from the
/// encoded outer `.ixa` package `outer_package`.
pub fn shrink_aiur_1hop_with_package(
  outer_package: &[u8],
  inner: InnerProof<'_>,
  config: &AiurProveConfig<'_>,
) -> Result<AiurShrinkOutput, String> {
  let package = Package::decode(outer_package)?;
  let mut shrinker = AiurStarkShrinker::new(
    package,
    (config.mode, config.params),
    &config.options,
    None,
    config.device,
    config.exporter,
    config.keys,
  )?;
  shrinker.shrink_1hop(inner, true)
}

/// End-to-end 2-hop Aiur Endpoint 1 shrink for full-scale `CheckEnv` `IXAGGR2`
/// roots, from encoded `.ixa` packages:
/// 1. Hop 1: Lean `WideExport` `CompressWrap` (`config.options.hop1_params`)
///    normalizes the arbitrary 59-circuit root into a compact single-shard
///    proof, then immediately drops Hop 1 and releases GPU RAM.
/// 2. Hop 2: Lean `WideExport` `StarkShrink` (`OuterFriParams`, FRI-arity
///    aligned, `compact-v1`, `v6` or `v6-zk`) proves the compact outer STARK
///    and self-verifies the `IXSTARK6\0` v3 envelope.
pub fn shrink_aiur_2hop_with_packages(
  hop1_package: &[u8],
  hop1_layout: Option<&Layout>,
  outer_package: &[u8],
  root: InnerProof<'_>,
  config: &AiurProveConfig<'_>,
) -> Result<AiurShrinkOutput, String> {
  config.keys.require_configuration(2, config.lowering())?;
  let root_statement = validate_inner_v6_proof(root)?;

  // Stage 1: Hop-1 CompressWrap normalization.
  let t_hop1 = Instant::now();
  let wrapper = build_hop1_wrapper(
    Package::decode(hop1_package)?,
    config.options.hop1_params,
    hop1_layout,
    config.device,
    config.exporter,
  )?;
  let hop1_pin = Hop1Pin::from_wrapper(&wrapper)?;
  let root_input = compress_wrap::Input::from_bytes(
    root.key,
    root_statement.key_digest,
    root.claims,
    root.proof,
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
  let mut shrinker = AiurStarkShrinker::new(
    Package::decode(outer_package)?,
    (config.mode, config.params),
    &config.options,
    Some(hop1_pin),
    config.device,
    config.exporter,
    config.keys,
  )?;
  shrinker.shrink_hop2_from_hop1(
    &root_statement,
    InnerProof {
      key: &proven.key,
      claims: &proven.claims,
      proof: &proven.proof,
    },
    hop1_ms,
    true,
  )
}

/// Encoded trusted `.ixa` packages a v3 envelope is verified against.
#[derive(Clone, Copy, Debug)]
pub struct AiurPackages<'a> {
  /// Outer `StarkShrink` / `CompressWrap` / `MultiStark` package.
  pub outer: &'a [u8],
  /// Hop-1 `CompressWrap` package for 2-hop envelopes; `outer` is used when
  /// `None`.
  pub hop1: Option<&'a [u8]>,
  /// Hop-1 layout for 2-hop envelopes.
  pub hop1_layout: Option<&'a Layout>,
}

/// Fail-closed verification of an `IXSTARK6\0` v3 envelope against trusted
/// encoded `.ixa` packages (1-hop or 2-hop, matched against the header's
/// `hops`, `mode`, `params` and `lowering`) and the caller's `expected`
/// statement (inner verifying-key digest and claim digest).
///
/// The mode and parameters must be an admitted profile ([`AIUR_PROFILES`]);
/// the verifier is built from that constant. With pinned `keys` the envelope
/// must be a pinned-key proof of the pinned configuration, and both the
/// header's key and the key derived from `packages` must equal the pin;
/// `exporter` and `packages.hop1` then go unused. In development mode the
/// verifier is built for the header's configuration and key policy and no pin
/// is consulted.
pub fn verify_aiur_with_package(
  packages: AiurPackages<'_>,
  envelope_bytes: &[u8],
  expected_mode: Option<ShrinkMode>,
  expected: &Statement,
  options: &AiurShrinkerOptions,
  exporter: Option<&dyn WideExporter>,
  keys: AiurKeys<'_>,
) -> Result<AiurShrinkVerifyReport, String> {
  verify_aiur_with_package_inputs(
    packages,
    envelope_bytes,
    expected_mode,
    expected,
    options,
    exporter,
    keys,
  )
  .map(|(report, _)| report)
}

/// [`verify_aiur_with_package`], also returning the inputs of an independent
/// verifier of the outer proof ([`AiurStarkShrinkerVerifier::verify_with_inputs`]).
pub fn verify_aiur_with_package_inputs(
  packages: AiurPackages<'_>,
  envelope_bytes: &[u8],
  expected_mode: Option<ShrinkMode>,
  expected: &Statement,
  options: &AiurShrinkerOptions,
  exporter: Option<&dyn WideExporter>,
  keys: AiurKeys<'_>,
) -> Result<(AiurShrinkVerifyReport, OuterProofInputs), String> {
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
  keys.admit_header(&header)?;
  let effective_exporter = match header.lowering {
    AiurLowering::LeanWideV1 => Some(exporter.ok_or(
      "IXSTARK6 v3 envelope uses lean-wide-v1 lowering, which requires wide_export (set IX_WIDE_EXPORT and IX_WIDE_EXPORT_CACHE)",
    )?),
    AiurLowering::CompiledTraceV1 => None,
    AiurLowering::LeanTiling2V1 => {
      return Err("lean-tiling2-v1 lowering is not enabled yet".into());
    },
  };

  let hop1_pin = if header.hops == 2 {
    let hop1_bytes = packages.hop1.unwrap_or(packages.outer);
    Some(derive_hop1_pin(
      Package::decode(hop1_bytes)?,
      options.hop1_params,
      packages.hop1_layout,
      effective_exporter,
    )?)
  } else {
    None
  };

  let verifier = AiurStarkShrinkerVerifier::new(
    Package::decode(packages.outer)?,
    (mode, params),
    options,
    hop1_pin,
    effective_exporter,
    header.key_policy,
  )?;
  keys.check_derived(mode, params, verifier.vk_digest())?;
  let (mut report, inputs) = verifier.verify_with_inputs(
    envelope_bytes,
    &expected.key_digest,
    &expected.claims_digest,
  )?;
  report.pin_verified = matches!(keys, AiurKeys::Pinned(_));
  Ok((report, inputs))
}

/// The pins of the pinned configuration for every admitted profile, derived
/// from the encoded outer package `outer_package` (CPU-only, no proving).
/// Each profile builds its outer system, including the preprocessed
/// commitments of its fixed tables.
pub fn derive_aiur_pins(
  outer_package: &[u8],
  options: &AiurShrinkerOptions,
) -> Result<AiurPins, String> {
  let mut pins = Vec::with_capacity(AIUR_PROFILES.len());
  for (mode, params) in AIUR_PROFILES {
    let verifier = AiurStarkShrinkerVerifier::new(
      Package::decode(outer_package)?,
      (mode, params),
      options,
      None,
      None,
      AiurKeyPolicy::Pinned,
    )?;
    pins.push(AiurPin { mode, params, digest: *verifier.vk_digest() });
  }
  AiurPins::new(pins)
}

/// The outer system of one admitted profile, for consumers that check its key
/// outside Ix: the verifying key in CertiFRI's byte layout
/// ([`aiur::trace::stark::wide::WideOuterBackend::verifying_key_bytes`]), its
/// fixed traces by circuit index, and its shape.
pub struct OuterKeyExport {
  pub mode: ShrinkMode,
  pub params: OuterFriParams,
  pub shrinker_vk_digest: [u8; 32],
  pub key_bytes: Vec<u8>,
  pub circuits: usize,
  pub fixed: Vec<(usize, multi_stark::p3_matrix::dense::RowMajorMatrix<Val>)>,
  pub shape: String,
}

/// The outer systems of every admitted profile ([`AIUR_PROFILES`]) in the
/// pinned configuration (one hop, compiled-trace lowering) over the outer
/// package. Builds each system on the CPU without proving; the fixed traces
/// are kept, as a prover keeps them.
pub fn export_outer_keys(
  outer_package: &[u8],
  options: &AiurShrinkerOptions,
) -> Result<Vec<OuterKeyExport>, String> {
  AIUR_PROFILES
    .iter()
    .map(|&(mode, params)| {
      let outer = OuterCircuit::build(
        Package::decode(outer_package)?,
        OuterTarget {
          mode,
          params,
          hop1_pin: None,
          key_policy: AiurKeyPolicy::Pinned,
        },
        options,
        OuterRole::Prover { device: None },
        None,
      )?;
      Ok(OuterKeyExport {
        mode,
        params,
        shrinker_vk_digest: outer.vk_digest,
        key_bytes: outer.backend.verifying_key_bytes()?,
        circuits: outer.backend.num_circuits(),
        fixed: outer.backend.fixed_traces().to_vec(),
        shape: outer.backend.shape_report()?,
      })
    })
    .collect()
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
        hops,
        lowering,
        zk_randomizer_width: rw,
        min_log_degree: mld,
        shrinker_vk_digest: [0x11; 32],
        inner_vk_digest: [0x22; 32],
        claim_digest: [0x33; 32],
        key_policy: AiurKeyPolicy::Pinned,
        proof_len: 4,
      },
      proof_bytes: vec![1, 2, 3, 4],
    }
    .to_bytes()
    .unwrap()
  }

  /// Offset of the key policy byte in a v3 header.
  const KEY_POLICY_OFFSET: usize = AIUR_WIDE_HEADER_LEN - 8 - 1;

  /// The digest the pinned configuration derives for `(mode, params)` from a
  /// synthetic outer system, under `key_policy`.
  fn synthetic_key(
    mode: ShrinkMode,
    params: OuterFriParams,
    key_policy: AiurKeyPolicy,
    system_vk_digest: &[u8; 32],
  ) -> [u8; 32] {
    compute_aiur_shrinker_vk_digest(&AiurVkPreimage {
      mode,
      params,
      hops: PINNED_HOPS,
      lowering: PINNED_LOWERING,
      key_policy,
      zk_randomizer_width: mode.expected_randomizer_width(),
      min_log_degree: mode
        .expected_min_log_degree(params.num_queries, params.max_log_arity),
      entry_call_channel: 1,
      entry_function_index: 7,
      hop1_pin: None,
      system_vk_digest,
      preprocessed_roots: Some(&[[0x66; 32]]),
    })
    .unwrap()
  }

  /// A header of the pinned configuration carrying `key`.
  fn synthetic_header(
    mode: ShrinkMode,
    params: OuterFriParams,
    key_policy: AiurKeyPolicy,
    key: [u8; 32],
  ) -> AiurShrinkHeader {
    let bytes = AiurShrinkEnvelope {
      header: AiurShrinkHeader {
        mode,
        params,
        hops: PINNED_HOPS,
        lowering: PINNED_LOWERING,
        zk_randomizer_width: u16::try_from(mode.expected_randomizer_width())
          .unwrap(),
        min_log_degree: u16::try_from(
          mode
            .expected_min_log_degree(params.num_queries, params.max_log_arity),
        )
        .unwrap(),
        shrinker_vk_digest: key,
        inner_vk_digest: [0x22; 32],
        claim_digest: [0x33; 32],
        key_policy,
        proof_len: 4,
      },
      proof_bytes: vec![1, 2, 3, 4],
    }
    .to_bytes()
    .unwrap();
    peek_aiur_header(&bytes).unwrap()
  }

  /// The header checks [`verify_aiur_with_package`] runs around the outer
  /// verification, with `derived` standing for the key the local artifacts
  /// derive under the header's key policy.
  fn admit(
    keys: AiurKeys<'_>,
    header: &AiurShrinkHeader,
    derived: &[u8; 32],
  ) -> Result<(), String> {
    keys.admit_header(header)?;
    keys.check_derived(header.mode, header.params, derived)?;
    check_header_against(
      header,
      &ExpectedHeader {
        mode: header.mode,
        params: header.params,
        hops: PINNED_HOPS,
        lowering: PINNED_LOWERING,
        key_policy: header.key_policy,
        shrinker_vk_digest: derived,
        inner_vk_digest: &[0x22; 32],
        claim_digest: &[0x33; 32],
      },
    )
  }

  #[test]
  fn pin_file_lines_parse_render_and_fail_closed() {
    let system = [0x55; 32];
    let pins = AiurPins::new(
      AIUR_PROFILES
        .iter()
        .map(|&(mode, params)| AiurPin {
          mode,
          params,
          digest: synthetic_key(mode, params, AiurKeyPolicy::Pinned, &system),
        })
        .collect(),
    )
    .unwrap();
    let lines = pins.render();
    assert_eq!(lines.lines().count(), AIUR_PROFILES.len());
    assert!(
      lines.starts_with("shrinker stark balanced 1 compiled-trace-v1 "),
      "{lines}"
    );
    let file = format!(
      "# comment\nparameters log_blowup 2 num_queries 128\nverifier {} {}\n{lines}",
      "0".repeat(64),
      "1".repeat(64)
    );
    assert_eq!(AiurPins::parse(&file).unwrap(), pins);
    let legacy = lines
      .replace("shrinker stark-zk ", "shrinker stark-128-zk ")
      .replace("shrinker stark ", "shrinker stark-128 ");
    assert_eq!(AiurPins::parse(&legacy).unwrap(), pins);
    assert!(AiurPins::parse(&format!("{lines}{legacy}")).is_err());
    assert!(AiurPins::parse("# no shrinker lines\n").unwrap().is_empty());

    let digest = "ab".repeat(32);
    for bad in [
      format!("shrinker stark-128 balanced 1 compiled-trace-v1 {digest} x"),
      "shrinker stark-128 balanced 1 compiled-trace-v1".to_owned(),
      format!("shrinker stark-64 balanced 1 compiled-trace-v1 {digest}"),
      format!("shrinker stark-128 turbo 1 compiled-trace-v1 {digest}"),
      format!("shrinker stark-128 balanced 2 compiled-trace-v1 {digest}"),
      format!("shrinker stark-128 balanced 1 lean-wide-v1 {digest}"),
      format!(
        "shrinker stark-128 balanced 1 compiled-trace-v1 {}",
        "AB".repeat(32)
      ),
      format!(
        "shrinker stark-128 balanced 1 compiled-trace-v1 {}",
        "ab".repeat(31)
      ),
      format!(
        "shrinker stark-128 fast 1 compiled-trace-v1 {digest}\nshrinker stark-128 fast 1 compiled-trace-v1 {digest}"
      ),
    ] {
      assert!(AiurPins::parse(&bad).is_err(), "{bad}");
    }
  }

  #[test]
  fn pinned_keys_accept_only_the_pinned_key() {
    let (mode, params) = (ShrinkMode::Stark128Zk, AIUR_DEFAULT_PARAMS);
    let system = [0x55; 32];
    let key = synthetic_key(mode, params, AiurKeyPolicy::Pinned, &system);
    let pins =
      AiurPins::new(vec![AiurPin { mode, params, digest: key }]).unwrap();
    let keys = AiurKeys::Pinned(&pins);
    let header = synthetic_header(mode, params, AiurKeyPolicy::Pinned, key);

    // Pinned accept.
    admit(keys, &header, &key).unwrap();
    // A pinned proof is also accepted in development mode.
    admit(AiurKeys::Development, &header, &key).unwrap();

    // Local artifacts deriving another key are refused, naming the
    // configuration, both digests and the regeneration command.
    let other = synthetic_key(mode, params, AiurKeyPolicy::Pinned, &[0x56; 32]);
    let err = admit(keys, &header, &other).unwrap_err();
    for needle in [
      "--stark-zk balanced, 1-hop compiled-trace-v1",
      &hex_digest(&key),
      &hex_digest(&other),
      PIN_UPDATE_COMMAND,
      "--dev-keys",
    ] {
      assert!(err.contains(needle), "{needle}: {err}");
    }

    // Wrong pin: the committed pin differs from the key the envelope carries
    // and the artifacts derive.
    let wrong =
      AiurPins::new(vec![AiurPin { mode, params, digest: other }]).unwrap();
    let err = admit(AiurKeys::Pinned(&wrong), &header, &key).unwrap_err();
    assert!(err.contains("not the one tools/formal-aiur.keys pins"), "{err}");

    // A configuration without a pin fails closed and names the command.
    let empty = AiurPins::default();
    let err = admit(AiurKeys::Pinned(&empty), &header, &key).unwrap_err();
    assert!(err.contains("pins no shrinker verifying key"), "{err}");
    assert!(err.contains(PIN_UPDATE_COMMAND), "{err}");

    // Configurations other than the pinned one are refused with pinned
    // keys, before any system is built, and allowed in development mode.
    for (hops, lowering) in [
      (2, AiurLowering::LeanWideV1),
      (1, AiurLowering::LeanWideV1),
      (2, AiurLowering::CompiledTraceV1),
    ] {
      assert!(keys.require_configuration(hops, lowering).is_err());
      AiurKeys::Development.require_configuration(hops, lowering).unwrap();
    }
  }

  #[test]
  fn development_proofs_are_marked_and_rejected_without_dev_keys() {
    let (mode, params) = (ShrinkMode::Stark128, AIUR_FAST_PARAMS);
    let system = [0x55; 32];
    let pinned = synthetic_key(mode, params, AiurKeyPolicy::Pinned, &system);
    let dev = synthetic_key(mode, params, AiurKeyPolicy::Development, &system);
    // The same circuits give a different key under each policy.
    assert_ne!(pinned, dev);
    let pins =
      AiurPins::new(vec![AiurPin { mode, params, digest: pinned }]).unwrap();
    let keys = AiurKeys::Pinned(&pins);
    let header =
      synthetic_header(mode, params, AiurKeyPolicy::Development, dev);

    // Dev proof rejected without the flag, even though the artifacts derive
    // the pinned key.
    let err = admit(keys, &header, &pinned).unwrap_err();
    assert!(err.contains("unpinned development keys"), "{err}");
    assert!(err.contains("--dev-keys"), "{err}");

    // Dev proof accepted with the flag.
    admit(AiurKeys::Development, &header, &dev).unwrap();

    // Marker tamper: clearing the marker leaves the development key, which is
    // neither the pin nor what a verifier derives under the pinned policy.
    let mut bytes =
      AiurShrinkEnvelope { header, proof_bytes: vec![1, 2, 3, 4] }
        .to_bytes()
        .unwrap();
    assert_eq!(bytes[KEY_POLICY_OFFSET], AiurKeyPolicy::Development.tag());
    bytes[KEY_POLICY_OFFSET] = AiurKeyPolicy::Pinned.tag();
    let stripped = peek_aiur_header(&bytes).unwrap();
    assert!(admit(keys, &stripped, &pinned).is_err());
    assert!(admit(AiurKeys::Development, &stripped, &pinned).is_err());
    // Setting the marker on a pinned proof fails the same way in development
    // mode, where the verifier derives the development key.
    let pinned_header =
      synthetic_header(mode, params, AiurKeyPolicy::Pinned, pinned);
    let mut bytes = AiurShrinkEnvelope {
      header: pinned_header,
      proof_bytes: vec![1, 2, 3, 4],
    }
    .to_bytes()
    .unwrap();
    bytes[KEY_POLICY_OFFSET] = AiurKeyPolicy::Development.tag();
    let marked = peek_aiur_header(&bytes).unwrap();
    assert!(admit(AiurKeys::Development, &marked, &dev).is_err());
    assert!(admit(keys, &marked, &pinned).is_err());
    // Unknown marker values, including the first byte of a pre-pinning
    // envelope's `proof_len`, are rejected when the header is parsed.
    for tag in [2u8, 4, 0xff] {
      bytes[KEY_POLICY_OFFSET] = tag;
      assert!(peek_aiur_header(&bytes).unwrap_err().contains("key policy"));
    }
  }

  #[test]
  fn v3_envelope_fail_closed_security_controls() {
    for mode in [ShrinkMode::Stark128, ShrinkMode::Stark128Zk] {
      for params in [AIUR_FAST_PARAMS, AIUR_DEFAULT_PARAMS, AIUR_COMPACT_PARAMS]
      {
        let good = dummy_v3_envelope(mode, params, 2, AiurLowering::LeanWideV1);
        assert_eq!(
          envelope_version(&good).unwrap(),
          AIUR_WIDE_ENVELOPE_VERSION
        );
        let parsed = AiurShrinkEnvelope::from_bytes(&good).unwrap();
        assert_eq!(parsed.header.mode, mode);
        assert_eq!(parsed.header.params, params);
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

        // Any payload codec other than compact-v1 (including bincode, tag 0)
        // rejected
        for bad_codec in [0u8, 2u8, 9u8] {
          let mut bad = good.clone();
          bad[17] = bad_codec;
          assert!(peek_aiur_header(&bad).unwrap_err().contains("codec"));
        }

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
        assert!(
          peek_aiur_header(&bad).unwrap_err().contains("length mismatch")
        );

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
      1,
      AiurLowering::LeanWideV1,
    );
    bad[34..36].copy_from_slice(&4u16.to_le_bytes());
    assert!(peek_aiur_header(&bad).is_err());

    let mut bad = dummy_v3_envelope(
      ShrinkMode::Stark128Zk,
      AIUR_DEFAULT_PARAMS,
      1,
      AiurLowering::LeanWideV1,
    );
    bad[34..36].copy_from_slice(&3u16.to_le_bytes());
    assert!(peek_aiur_header(&bad).unwrap_err().contains("randomizer width"));

    let mut bad = dummy_v3_envelope(
      ShrinkMode::Stark128Zk,
      AIUR_DEFAULT_PARAMS,
      1,
      AiurLowering::LeanWideV1,
    );
    bad[36..38].copy_from_slice(&6u16.to_le_bytes());
    assert!(peek_aiur_header(&bad).unwrap_err().contains("min_log_degree"));

    // The inner binary preset passes the key floor, but its blowup is too
    // small for the hiding protocol's additional mode check.
    let mut bad = dummy_v3_envelope(
      ShrinkMode::Stark128Zk,
      AIUR_DEFAULT_PARAMS,
      1,
      AiurLowering::LeanWideV1,
    );
    let (header_params, _) = bad[20..34].as_chunks_mut::<2>();
    for (slot, word) in
      header_params.iter_mut().zip([2u16, 0, 0, 1, 128, 0, 20])
    {
      *slot = word.to_le_bytes();
    }
    let mld_q128 =
      min_zk_log_degree_for_arity(128, EXTENSION_DEGREE as usize, 1);
    bad[36..38]
      .copy_from_slice(&u16::try_from(mld_q128).unwrap().to_le_bytes());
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
      assert_eq!(
        params.check().is_ok(),
        params != OuterFriParams::CUDA_COMPACT_128,
        "{name} production floor"
      );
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
    let pin = Hop1Pin {
      vk_digest: [0xA5; 32],
      entry_call_channel: 1,
      entry_fn_index: 42,
    };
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

    // Distinct VK digests across mode, hops, lowering, and params.
    let vk = |mode: ShrinkMode,
              params: OuterFriParams,
              hops: u8,
              lowering: AiurLowering,
              hop1_pin: Option<&Hop1Pin>| {
      compute_aiur_shrinker_vk_digest(&AiurVkPreimage {
        mode,
        params,
        hops,
        lowering,
        key_policy: AiurKeyPolicy::Pinned,
        zk_randomizer_width: mode.expected_randomizer_width(),
        min_log_degree: mode
          .expected_min_log_degree(params.num_queries, params.max_log_arity),
        entry_call_channel: 1,
        entry_function_index: 7,
        hop1_pin,
        system_vk_digest: &[0x55; 32],
        preprocessed_roots: Some(&[[0x66; 32]]),
      })
    };
    let lean = AiurLowering::LeanWideV1;
    let base =
      vk(ShrinkMode::Stark128, AIUR_DEFAULT_PARAMS, 2, lean, Some(&pin))
        .unwrap();
    for other in [
      vk(ShrinkMode::Stark128Zk, AIUR_DEFAULT_PARAMS, 2, lean, Some(&pin)),
      vk(ShrinkMode::Stark128, AIUR_FAST_PARAMS, 2, lean, Some(&pin)),
      vk(ShrinkMode::Stark128, AIUR_DEFAULT_PARAMS, 1, lean, None),
      vk(
        ShrinkMode::Stark128,
        AIUR_DEFAULT_PARAMS,
        2,
        AiurLowering::CompiledTraceV1,
        Some(&pin),
      ),
    ] {
      assert_ne!(base, other.unwrap());
    }
    // The pin must be present exactly for 2 hops, and hops must be 1..=2.
    assert!(
      vk(ShrinkMode::Stark128, AIUR_DEFAULT_PARAMS, 2, lean, None).is_err()
    );
    assert!(
      vk(ShrinkMode::Stark128, AIUR_DEFAULT_PARAMS, 1, lean, Some(&pin))
        .is_err()
    );
    assert!(
      vk(ShrinkMode::Stark128, AIUR_DEFAULT_PARAMS, 3, lean, Some(&pin))
        .is_err()
    );
  }

  #[test]
  fn header_check_requires_caller_digests_and_pinned_identity() {
    let bytes = dummy_v3_envelope(
      ShrinkMode::Stark128Zk,
      AIUR_DEFAULT_PARAMS,
      1,
      AiurLowering::CompiledTraceV1,
    );
    let header = peek_aiur_header(&bytes).unwrap();
    let expected = ExpectedHeader {
      mode: ShrinkMode::Stark128Zk,
      params: AIUR_DEFAULT_PARAMS,
      hops: 1,
      lowering: AiurLowering::CompiledTraceV1,
      key_policy: AiurKeyPolicy::Pinned,
      shrinker_vk_digest: &[0x11; 32],
      inner_vk_digest: &[0x22; 32],
      claim_digest: &[0x33; 32],
    };
    check_header_against(&header, &expected).unwrap();

    let cases: [(&str, ExpectedHeader<'_>); 8] = [
      (
        "key policy",
        ExpectedHeader { key_policy: AiurKeyPolicy::Development, ..expected },
      ),
      ("cross-mode", ExpectedHeader { mode: ShrinkMode::Stark128, ..expected }),
      (
        "parameter mismatch",
        ExpectedHeader { params: AIUR_FAST_PARAMS, ..expected },
      ),
      ("hop count", ExpectedHeader { hops: 2, ..expected }),
      (
        "lowering",
        ExpectedHeader { lowering: AiurLowering::LeanWideV1, ..expected },
      ),
      (
        "shrinker VK",
        ExpectedHeader { shrinker_vk_digest: &[0x12; 32], ..expected },
      ),
      ("inner VK", ExpectedHeader { inner_vk_digest: &[0x23; 32], ..expected }),
      (
        "claim digest",
        ExpectedHeader { claim_digest: &[0x34; 32], ..expected },
      ),
    ];
    for (needle, case) in cases {
      let err = check_header_against(&header, &case).unwrap_err();
      assert!(err.contains(needle), "{needle}: {err}");
    }
  }

  #[test]
  fn banner_states_enforced_properties_only() {
    let bytes = dummy_v3_envelope(
      ShrinkMode::Stark128Zk,
      AIUR_DEFAULT_PARAMS,
      1,
      AiurLowering::CompiledTraceV1,
    );
    let header = peek_aiur_header(&bytes).unwrap();
    let zk =
      AiurShrinkVerifyReport::build(&header, 1536, 1.0, 3, 5, true).banner();
    assert!(zk.contains("BLINDED"), "{zk}");
    assert!(zk.contains("not fixed by the verifier"), "{zk}");
    assert!(zk.contains("no hiding property is proved"), "{zk}");
    assert!(zk.contains("~85-bit quantum"), "{zk}");
    assert!(zk.contains("compact-v1"), "{zk}");
    assert!(zk.contains("1536 bytes (1.5 KiB;"), "{zk}");
    assert!(zk.contains("3/5 circuits active"), "{zk}");
    assert!(zk.contains("Pinned VK"), "{zk}");
    let unverified_pin =
      AiurShrinkVerifyReport::build(&header, 1536, 1.0, 3, 5, false).banner();
    assert!(unverified_pin.contains("UNVERIFIED pin"), "{unverified_pin}");
    assert!(!unverified_pin.contains("Pinned VK"), "{unverified_pin}");
    let dev = AiurShrinkVerifyReport::build(
      &AiurShrinkHeader { key_policy: AiurKeyPolicy::Development, ..header },
      1536,
      1.0,
      3,
      5,
      false,
    )
    .banner();
    assert!(dev.contains("UNPINNED development key"), "{dev}");
    for overclaim in
      ["Post-quantum", "statistical+ROM", "100%", "ZERO-KNOWLEDGE"]
    {
      assert!(!zk.contains(overclaim), "{overclaim}: {zk}");
    }
    assert_eq!(breakdown::kib_tenths(0), (0, 0));
    assert_eq!(breakdown::kib_tenths(1023), (0, 9));
    assert_eq!(breakdown::kib_tenths(1024), (1, 0));
    assert_eq!(breakdown::kib_tenths(400 * 1024 + 512), (400, 5));
  }

  /// Fast CPU round-trip exercising Protocol `v6` and `v6-zk` with
  /// `OuterFriParams` (`lb=4, mla=3, lfp=8`), FRI-arity height alignment
  /// (`(max_log - log_h) % 3 == 0`), `compact-v1` codec, exact `ProofBreakdown`,
  /// `IXSTARK6\0` v3 envelope encoding, and cross-mode / tamper negative
  /// controls.
  #[test]
  fn synthetic_v6_and_v6_zk_mla3_lfp8_compact_and_alignment_roundtrip() {
    // Use the same proved parameters in the proof and its envelope.
    let fast = AIUR_FAST_PARAMS;
    fast.check().expect("fast Endpoint 1 preset");

    // Two circuits with deliberately mismatched raw heights (2^11 vs 2^14) so
    // FRI-arity alignment puts them on exact 8-ary multiples (14 - 11 = 3).
    let max_log = 14usize;
    let c0_log =
      align_log_height(9, min_outer_log_height(fast.fri(), false), max_log, 3);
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
        fast.commitment(),
        fast.fri(),
        FriBatching::Tensor,
        None,
      ),
      make_inputs(),
    );
    let stage1_v6 =
      sys_v6.prove_stage_1_streaming(build_traces(1 << c0_log, 1 << max_log));
    let proof_v6 =
      sys_v6.prove_committed(&pk_v6, &[claim.as_slice()], stage1_v6);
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
    // Arity-aware v6-zk floor at q=62, mla=3 is 2^9 ((62 << 3) + 6 -> 512),
    // which aligns up to 2^11 on the 8-ary grid anchored at 2^14.
    let zk_min_log = min_outer_log_height(fast.fri(), true);
    assert_eq!(zk_min_log, 9);
    let zk_c0_log = align_log_height(8, zk_min_log, max_log, 3);
    assert_eq!(zk_c0_log, 11);
    assert_eq!((max_log - zk_c0_log) % 3, 0);

    let (sys_zk, pk_zk) = System::new_without_preprocessed(
      GoldilocksBlake3V6ZkConfig::with_options(
        fast.commitment(),
        fast.fri(),
        FriBatching::Tensor,
        ZK_RANDOMIZER_WIDTH,
        None,
      ),
      make_inputs(),
    );
    let stage1_zk = sys_zk
      .prove_stage_1_streaming(build_traces(1 << zk_c0_log, 1 << max_log));
    let proof_zk =
      sys_zk.prove_committed(&pk_zk, &[claim.as_slice()], stage1_zk);
    sys_zk.verify(&claim, &proof_zk).expect("v6-zk native verify");
    assert!(sys_zk.verify(&bad_claim, &proof_zk).is_err());
    let compact_zk = compact_codec::encode_v6_zk(&sys_zk, &proof_zk).unwrap();
    let decoded_zk = compact_codec::decode_v6_zk(&sys_zk, &compact_zk).unwrap();
    sys_zk.verify(&claim, &decoded_zk).expect("v6-zk compact verify");
    let bd_zk = breakdown::analyze_v6_zk(&proof_zk, compact_zk.len()).unwrap();
    assert!(bd_zk.total_compact_bytes < bd_zk.total_bincode_bytes);
    let fri = &proof_zk.opening_proof;
    let input_salts: usize = fri
      .input_openings
      .iter()
      .flat_map(|opening| &opening.opening_proof.salts)
      .map(|group| size_of_val(group.as_slice()))
      .sum();
    let round_salts: usize = fri
      .commit_phase_openings
      .iter()
      .flat_map(|step| &step.opening_proof.salts)
      .map(|group| size_of_val(group.as_slice()))
      .sum();
    assert!(input_salts > 0 && round_salts > 0);
    assert_eq!(bd_zk.input_leaf_salts_bytes, input_salts);
    assert_eq!(bd_zk.fri_leaf_salts_bytes, round_salts);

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

    // 4. Full v3 envelope + AiurKeys + cross-mode re-header tamper matrix
    //    (the base's `005fe62b49`, on the one-shard outer proof form the
    //    shrinker writes).
    let inner_vk_digest = [0x22; 32];
    let claim_digest = [0x33; 32];
    let pinned_v6 = synthetic_key(
      ShrinkMode::Stark128,
      AIUR_FAST_PARAMS,
      AiurKeyPolicy::Pinned,
      &sys_v6.vk_digest,
    );
    let pinned_zk = synthetic_key(
      ShrinkMode::Stark128Zk,
      AIUR_FAST_PARAMS,
      AiurKeyPolicy::Pinned,
      &sys_zk.vk_digest,
    );
    assert_ne!(pinned_v6, pinned_zk);
    let pins = AiurPins::new(vec![
      AiurPin {
        mode: ShrinkMode::Stark128,
        params: AIUR_FAST_PARAMS,
        digest: pinned_v6,
      },
      AiurPin {
        mode: ShrinkMode::Stark128Zk,
        params: AIUR_FAST_PARAMS,
        digest: pinned_zk,
      },
    ])
    .unwrap();
    let keys = AiurKeys::Pinned(&pins);

    // Canonical v3 envelopes carrying the real compact-v1 payloads.
    let make_env = |mode: ShrinkMode,
                    key_policy: AiurKeyPolicy,
                    vk_digest: [u8; 32],
                    proof_bytes: Vec<u8>| {
      let header = AiurShrinkHeader {
        mode,
        params: AIUR_FAST_PARAMS,
        hops: PINNED_HOPS,
        lowering: PINNED_LOWERING,
        zk_randomizer_width: u16::try_from(mode.expected_randomizer_width())
          .unwrap(),
        min_log_degree: u16::try_from(mode.expected_min_log_degree(
          AIUR_FAST_PARAMS.num_queries,
          AIUR_FAST_PARAMS.max_log_arity,
        ))
        .unwrap(),
        shrinker_vk_digest: vk_digest,
        inner_vk_digest,
        claim_digest,
        key_policy,
        proof_len: u64::try_from(proof_bytes.len()).unwrap(),
      };
      AiurShrinkEnvelope { header, proof_bytes }.to_bytes().unwrap()
    };

    let env_v6 = make_env(
      ShrinkMode::Stark128,
      AiurKeyPolicy::Pinned,
      pinned_v6,
      compact_v6.clone(),
    );
    let env_zk = make_env(
      ShrinkMode::Stark128Zk,
      AiurKeyPolicy::Pinned,
      pinned_zk,
      compact_zk.clone(),
    );

    // Header admission passes on honest pinned envelopes.
    let h_v6 = peek_aiur_header(&env_v6).unwrap();
    let h_zk = peek_aiur_header(&env_zk).unwrap();
    admit(keys, &h_v6, &pinned_v6).unwrap();
    admit(keys, &h_zk, &pinned_zk).unwrap();

    // Re-header a raw compact-v1 v6 proof as v6-zk (with a valid pinned v6-zk
    // key) and vice versa: the header passes, the compact decoder must fail.
    let forged_as_zk = make_env(
      ShrinkMode::Stark128Zk,
      AiurKeyPolicy::Pinned,
      pinned_zk,
      compact_v6,
    );
    admit(keys, &peek_aiur_header(&forged_as_zk).unwrap(), &pinned_zk).unwrap();
    assert!(
      compact_codec::decode_v6_zk(
        &sys_zk,
        &AiurShrinkEnvelope::from_bytes(&forged_as_zk).unwrap().proof_bytes
      )
      .is_err(),
      "v6-zk decoder accepted a re-headered raw v6 compact-v1 proof"
    );

    let forged_as_v6 = make_env(
      ShrinkMode::Stark128,
      AiurKeyPolicy::Pinned,
      pinned_v6,
      compact_zk,
    );
    admit(keys, &peek_aiur_header(&forged_as_v6).unwrap(), &pinned_v6).unwrap();
    assert!(
      compact_codec::decode_v6(
        &sys_v6,
        &AiurShrinkEnvelope::from_bytes(&forged_as_v6).unwrap().proof_bytes
      )
      .is_err(),
      "v6 decoder accepted a re-headered raw v6-zk compact-v1 proof"
    );

    // A proof_len that disagrees with the payload is refused by the builder.
    let mut bad_len_env = AiurShrinkEnvelope::from_bytes(&env_v6).unwrap();
    bad_len_env.header.proof_len += 1;
    assert!(bad_len_env.to_bytes().is_err());

    // verify_aiur_with_package fails closed on LeanWideV1 without an exporter
    // and on truncated or corrupted outer `.ixa` package bytes.
    let stmt =
      Statement { key_digest: inner_vk_digest, claims_digest: claim_digest };
    let opts = AiurShrinkerOptions::default();
    let lean_wide_env = dummy_v3_envelope(
      ShrinkMode::Stark128,
      AIUR_FAST_PARAMS,
      1,
      AiurLowering::LeanWideV1,
    );
    let err_no_exp = verify_aiur_with_package(
      AiurPackages { outer: b"not-an-ixa", hop1: None, hop1_layout: None },
      &lean_wide_env,
      None,
      &stmt,
      &opts,
      None,
      AiurKeys::Development,
    )
    .unwrap_err();
    assert!(err_no_exp.contains("wide_export"), "{err_no_exp}");

    let err_corrupt_pkg = verify_aiur_with_package(
      AiurPackages { outer: b"truncated-ixa", hop1: None, hop1_layout: None },
      &env_v6,
      Some(ShrinkMode::Stark128),
      &stmt,
      &opts,
      None,
      keys,
    )
    .unwrap_err();
    assert!(!err_corrupt_pkg.is_empty());
  }

  #[test]
  fn v3_verifier_admits_only_the_shipped_profiles() {
    for mode in [ShrinkMode::Stark128, ShrinkMode::Stark128Zk] {
      for params in [AIUR_DEFAULT_PARAMS, AIUR_FAST_PARAMS, AIUR_COMPACT_PARAMS]
      {
        let h = synthetic_header(mode, params, AiurKeyPolicy::Pinned, [0; 32]);
        assert_eq!(
          admitted_aiur_profile(&h, &AIUR_PROFILES).unwrap(),
          (mode, params)
        );
      }
      // The inner binary preset passes the key floor but is not an outer profile.
      let inner = OuterFriParams {
        log_blowup: 2,
        num_queries: 128,
        max_log_arity: 1,
        log_final_poly_len: 0,
        query_proof_of_work_bits: 20,
        ..AIUR_FAST_PARAMS
      };
      inner.check().unwrap();
      let mut header = synthetic_header(
        mode,
        AIUR_FAST_PARAMS,
        AiurKeyPolicy::Pinned,
        [0; 32],
      );
      header.params = inner;
      assert!(admitted_aiur_profile(&header, &AIUR_PROFILES).is_err());

      // These shapes pass the heuristic estimates but have no admitted preset.
      for params in [
        OuterFriParams::CUDA_COMPACT_128,
        OuterFriParams { num_queries: 59, ..AIUR_DEFAULT_PARAMS },
        OuterFriParams { query_proof_of_work_bits: 32, ..AIUR_FAST_PARAMS },
      ] {
        stark_key::security::check_floor_with_shape(
          &params.commitment(),
          &params.fri(),
          crate::params::OUTER_SHAPE_LIMITS,
        )
        .unwrap();
        assert!(params.check().is_err());
        header.params = params;
        let err = admitted_aiur_profile(&header, &AIUR_PROFILES).unwrap_err();
        assert!(err.contains("not an admitted"), "{err}");
      }
    }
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
    let (system, pk) = System::new(
      GoldilocksBlake3V6Config::new(cp, fp).with_stage_1_pinning(true),
      inputs,
    );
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

  /// Rank of a cached `.ixa` file name as an outer v3 package: `None` when it
  /// is not one, lower is preferred. `stark-shrink.ixa` is the name CI
  /// exports.
  fn cached_package_rank(name: &str) -> Option<u8> {
    let stem = name.strip_suffix(".ixa")?;
    if stem == "stark-shrink" {
      Some(0)
    } else if stem.starts_with("stark-shrink-") {
      Some(1)
    } else if stem.starts_with("stark-export-") {
      Some(2)
    } else {
      None
    }
  }

  #[test]
  fn cached_package_rank_matches_ci_and_cache_names() {
    assert_eq!(cached_package_rank("stark-shrink.ixa"), Some(0));
    assert_eq!(cached_package_rank("stark-shrink-0123abcd.ixa"), Some(1));
    assert_eq!(cached_package_rank("stark-export-0123abcd.ixa"), Some(2));
    for other in [
      "stark-shrink.json",
      "stark-shrinker.ixa",
      "compress-wrap.ixa",
      "stark-shrink",
    ] {
      assert_eq!(cached_package_rank(other), None, "{other}");
    }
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
    let mut candidates: Vec<(u8, PathBuf)> = std::fs::read_dir(&cache_dir)
      .ok()?
      .flatten()
      .map(|entry| entry.path())
      .filter(|path| path.is_file())
      .filter_map(|path| {
        let rank = cached_package_rank(path.file_name()?.to_str()?)?;
        Some((rank, path))
      })
      .collect();
    candidates.sort();
    // Both `aggregation` (`MultiStark::ix_aggr`) and `verifier`
    // (`MultiStark::verify_multi_stark_proof`) cache under `stark-export-*.ixa`;
    // pick the highest-ranked package that actually exposes a shrinker verifier
    // entrypoint.
    candidates.into_iter().find_map(|(_, path)| {
      let bytes = std::fs::read(&path).ok()?;
      let (checked, _) = Package::decode(&bytes).ok()?.traced().ok()?;
      let program = checked.check_field::<Val>().ok()?;
      AiurEntrypoint::detect(&program).ok()?;
      Some(path)
    })
  }

  /// End-to-end CPU integration test when a compiled `StarkShrink` /
  /// `CompressWrap` / `MultiStark` `.ixa` package is available (see
  /// [`find_cached_verifier_package`]).
  #[test]
  fn end_to_end_aiur_v3_roundtrip_if_package_present() {
    let Some(pkg_path) = find_cached_verifier_package() else {
      eprintln!(
        "skipping full Aiur v3 .ixa integration test: no IX_STARK_SHRINK_ARTIFACT / IX_VERIFIER_ARTIFACT and no .lake/aiur/stark-shrink.ixa, stark-shrink-*.ixa or stark-export-*.ixa"
      );
      return;
    };
    let package = read_package(&pkg_path, None).unwrap();
    let digest = *blake3::hash(&package).as_bytes();
    assert_eq!(read_package(&pkg_path, Some(&digest)).unwrap(), package);
    let mut wrong_digest = digest;
    wrong_digest[0] ^= 1;
    assert!(read_package(&pkg_path, Some(&wrong_digest)).is_err());

    let (inner_key, inner_claims, inner_proof) = build_tiny_inner_v6_proof();
    let inner = InnerProof {
      key: &inner_key,
      claims: &inner_claims,
      proof: &inner_proof,
    };
    let inner_vk_digest = *blake3::hash(&inner_key).as_bytes();
    let claim_digest = *blake3::hash(&inner_claims).as_bytes();
    let opts = AiurShrinkerOptions::default();
    let packages =
      AiurPackages { outer: &package, hop1: None, hop1_layout: None };

    for mode in [ShrinkMode::Stark128, ShrinkMode::Stark128Zk] {
      let config = AiurProveConfig {
        mode,
        params: AIUR_FAST_PARAMS,
        options: opts.clone(),
        device: None,
        exporter: None,
        keys: AiurKeys::Development,
      };
      let out =
        shrink_aiur_1hop_with_package(&package, inner, &config).unwrap();
      let verify_with = |keys, expected_mode, claim: &[u8; 32]| {
        verify_aiur_with_package(
          packages,
          &out.envelope_bytes,
          Some(expected_mode),
          &Statement { key_digest: inner_vk_digest, claims_digest: *claim },
          &opts,
          None,
          keys,
        )
      };
      let verify = |expected_mode, claim: &[u8; 32]| {
        verify_with(AiurKeys::Development, expected_mode, claim)
      };
      let rep = verify(mode, &claim_digest).unwrap();
      assert_eq!(rep.mode, mode);
      assert_eq!(rep.hops, 1);
      assert_eq!(rep.key_policy, AiurKeyPolicy::Development);

      // A development proof is refused by a pinned verifier.
      let pins = AiurPins::default();
      let err =
        verify_with(AiurKeys::Pinned(&pins), mode, &claim_digest).unwrap_err();
      assert!(err.contains("development keys"), "{err}");

      // Cross-mode rejection
      let other_mode = match mode {
        ShrinkMode::Stark128 => ShrinkMode::Stark128Zk,
        ShrinkMode::Stark128Zk => ShrinkMode::Stark128,
      };
      assert!(verify(other_mode, &claim_digest).is_err());

      // Wrong expected claim digest rejection
      let mut wrong_claim = claim_digest;
      wrong_claim[0] ^= 1;
      assert!(verify(mode, &wrong_claim).is_err());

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

  /// Writes the outer systems of every admitted profile over the package
  /// `IX_OUTER_PACKAGE` to the directory `IX_OUTER_KEYS_OUT`: per profile the
  /// key bytes (`<mode>-<profile>.key.bin`), the shape and digests
  /// (`.shape.txt`) and the fixed traces (`.fixed.txt`: per circuit a line
  /// `circuit <index> rows <height> width <width>`, then one line of values per
  /// row; `.fixed.bin`: [`fixed_trace_bytes`]). Ignored: it builds six outer systems of the recursive verifier.
  #[test]
  #[ignore = "set IX_OUTER_PACKAGE and IX_OUTER_KEYS_OUT"]
  fn export_outer_keys_to_dir() {
    use std::fmt::Write as _;
    let package = std::env::var("IX_OUTER_PACKAGE").expect("IX_OUTER_PACKAGE");
    let out = PathBuf::from(
      std::env::var("IX_OUTER_KEYS_OUT").expect("IX_OUTER_KEYS_OUT"),
    );
    std::fs::create_dir_all(&out).unwrap();
    let bytes = std::fs::read(&package).unwrap();
    let package_digest = blake3::hash(&bytes);
    let exports =
      export_outer_keys(&bytes, &AiurShrinkerOptions::default()).unwrap();
    for e in exports {
      let profile = aiur_profile_name(e.params).unwrap();
      let mode = e.mode.cli_flag().trim_start_matches("--");
      let stem = format!("{mode}-{profile}");
      std::fs::write(out.join(format!("{stem}.key.bin")), &e.key_bytes)
        .unwrap();
      let mut shape = String::new();
      writeln!(shape, "package {package} blake3 {package_digest}").unwrap();
      writeln!(shape, "params {:?}", e.params).unwrap();
      writeln!(
        shape,
        "shrinker_vk_digest {}",
        hex_digest(&e.shrinker_vk_digest)
      )
      .unwrap();
      writeln!(
        shape,
        "key bytes {} blake3 {}",
        e.key_bytes.len(),
        blake3::hash(&e.key_bytes)
      )
      .unwrap();
      shape.push_str(&e.shape);
      std::fs::write(out.join(format!("{stem}.shape.txt")), shape).unwrap();
      let mut fixed = String::new();
      for (ci, t) in &e.fixed {
        let rows = t.values.len() / t.width;
        writeln!(fixed, "circuit {ci} rows {rows} width {}", t.width).unwrap();
        for row in t.values.chunks(t.width) {
          let line: Vec<String> =
            row.iter().map(|v| v.as_canonical_u64().to_string()).collect();
          writeln!(fixed, "{}", line.join(" ")).unwrap();
        }
      }
      std::fs::write(out.join(format!("{stem}.fixed.txt")), fixed).unwrap();
      std::fs::write(
        out.join(format!("{stem}.fixed.bin")),
        fixed_trace_bytes(e.circuits, &e.fixed).unwrap(),
      )
      .unwrap();
      println!(
        "{stem}: {} key bytes, {} fixed traces",
        e.key_bytes.len(),
        e.fixed.len()
      );
    }
  }

  /// Writes a transparent and a hiding outer proof of a small two-circuit
  /// system at the shipped fast profile ([`AIUR_FAST_PARAMS`]), in the inputs
  /// an independent verifier reads ([`OuterProofInputs`]), to the directory
  /// `IX_OUTER_PROOF_OUT` (`stark-128-fast.inputs.bin`,
  /// `stark-128-zk-fast.inputs.bin`). Ignored: it grinds 24 bits twice.
  #[test]
  #[ignore = "set IX_OUTER_PROOF_OUT"]
  fn export_small_outer_proofs() {
    let out = PathBuf::from(
      std::env::var("IX_OUTER_PROOF_OUT").expect("IX_OUTER_PROOF_OUT"),
    );
    std::fs::create_dir_all(&out).unwrap();
    let params = AIUR_FAST_PARAMS;
    let max_log = 14usize;
    let inputs = || {
      let x = Expr::main(0);
      let y = Expr::main(1);
      let one = Expr::constant(Val::ONE);
      let c0 = CircuitInputs {
        main_width: 3,
        constraints: vec![x.clone() * x.clone() - y.clone()],
        lookups: vec![Lookup::pull(
          Expr::main(2),
          vec![one.clone(), Expr::constant(Val::ZERO), x.clone(), y.clone()],
        )],
        ..Default::default()
      };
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
    let traces = |c0_rows: usize, c1_rows: usize| {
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
    let claims_bytes =
      stark_verifier::claims_bytes(std::slice::from_ref(&claim));

    let c0_log = align_log_height(
      9,
      min_outer_log_height(params.fri(), false),
      max_log,
      3,
    );
    let (sys, pk) = System::new_without_preprocessed(
      GoldilocksBlake3V6Config::with_device(
        params.commitment(),
        params.fri(),
        FriBatching::Tensor,
        None,
      ),
      inputs(),
    );
    let stage1 = sys.prove_stage_1_streaming(traces(1 << c0_log, 1 << max_log));
    let proof = sys.prove_committed(&pk, &[claim.as_slice()], stage1);
    sys.verify(&claim, &proof).unwrap();
    let v6 = OuterProofInputs {
      zk: false,
      profile: "fast".into(),
      key_bytes: stark_key::try_to_bytes(
        &sys,
        params.commitment(),
        params.fri(),
      )
      .unwrap(),
      claims_bytes: claims_bytes.clone(),
      proof_bytes: compact_codec::encode_v6(&sys, &proof).unwrap(),
      fixed_bytes: fixed_trace_bytes(sys.circuits.len(), &[]).unwrap(),
    };
    std::fs::write(
      out.join("stark-128-fast.inputs.bin"),
      v6.to_bytes().unwrap(),
    )
    .unwrap();

    let zk_log =
      align_log_height(8, min_outer_log_height(params.fri(), true), max_log, 3);
    let (sys_zk, pk_zk) = System::new_without_preprocessed(
      GoldilocksBlake3V6ZkConfig::with_options(
        params.commitment(),
        params.fri(),
        FriBatching::Tensor,
        ZK_RANDOMIZER_WIDTH,
        None,
      ),
      inputs(),
    );
    let stage1_zk =
      sys_zk.prove_stage_1_streaming(traces(1 << zk_log, 1 << max_log));
    let proof_zk =
      sys_zk.prove_committed(&pk_zk, &[claim.as_slice()], stage1_zk);
    sys_zk.verify(&claim, &proof_zk).unwrap();
    let zk = OuterProofInputs {
      zk: true,
      profile: "fast".into(),
      key_bytes: stark_key::try_to_bytes_zk(
        &sys_zk,
        params.commitment(),
        params.fri(),
      )
      .unwrap(),
      claims_bytes,
      proof_bytes: compact_codec::encode_v6_zk(&sys_zk, &proof_zk).unwrap(),
      fixed_bytes: fixed_trace_bytes(sys_zk.circuits.len(), &[]).unwrap(),
    };
    std::fs::write(
      out.join("stark-128-zk-fast.inputs.bin"),
      zk.to_bytes().unwrap(),
    )
    .unwrap();
  }
}
