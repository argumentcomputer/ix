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
  tiling2_backend::{
    DEFAULT_TILING2_LOOKUP_GROUP_SIZE, Tiling2ClaimShape, Tiling2FixedMatrices,
    Tiling2Layout, Tiling2OuterBackend, Tiling2OuterConfig,
    Tiling2PinnedVkVerifier,
  },
};
use aiur::{
  Execution,
  artifact::Package,
  bytecode::CheckedProgram,
  field::NativeField,
  trace::{
    Trace, TracePlan,
    stark::{
      Backend, CircuitStatistics, Parameters, RomLayout, VerifyingKey,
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
use std::{
  path::{Path, PathBuf},
  sync::Arc,
  time::Instant,
};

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

/// Maximum supported recursion hops for the v3 Aiur STARK shrinker (up to
/// 8-hop `<500 KiB` chains, including 4-hop synthetic/compact chains and
/// up to 8-hop real-root `11.9 MiB` `IXAGGR2` chains ending in `LeanTiling2V1`).
pub const MAX_AIUR_HOPS: u8 = 8;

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

/// Blowup-32 (`lb=5`) balanced terminal outer FRI parameters for `lean-tiling2-v1`
/// (`lb=5, q=45, qpow=28, mla=3, lfp=8`: 138.48b Johnson, 70.98b UD, 253b conj).
pub const AIUR_LB5_DEFAULT_PARAMS: OuterFriParams =
  OuterFriParams::COMPACT_400KB_BALANCED_LB5;

/// Blowup-32 (`lb=5`) fast-PoW terminal outer FRI parameters for `lean-tiling2-v1`
/// (`lb=5, q=47, qpow=24, mla=3, lfp=8`: 139.39b Johnson, 68.89b UD, 259b conj).
pub const AIUR_LB5_FAST_PARAMS: OuterFriParams =
  OuterFriParams::COMPACT_400KB_FAST_LB5;

/// Blowup-32 (`lb=5`) compact terminal outer FRI parameters for `lean-tiling2-v1`
/// (`lb=5, q=44, qpow=30, mla=3, lfp=8`: 138.02b Johnson, 72.02b UD, 250b conj).
pub const AIUR_LB5_COMPACT_PARAMS: OuterFriParams =
  OuterFriParams::ULTRA_COMPACT_400KB_ZK_LB5;

/// `(mode, params)` pairs admitted for 1-hop `compiled-trace-v1` outer proofs
/// (`lb = 4`).
pub const AIUR_PROFILES: [(ShrinkMode, OuterFriParams); 6] = [
  (ShrinkMode::Stark128, AIUR_DEFAULT_PARAMS),
  (ShrinkMode::Stark128, AIUR_FAST_PARAMS),
  (ShrinkMode::Stark128, AIUR_COMPACT_PARAMS),
  (ShrinkMode::Stark128Zk, AIUR_DEFAULT_PARAMS),
  (ShrinkMode::Stark128Zk, AIUR_FAST_PARAMS),
  (ShrinkMode::Stark128Zk, AIUR_COMPACT_PARAMS),
];

/// `(mode, params)` pairs derived and pinned for multi-hop `lean-tiling2-v1`
/// terminal outer proofs (`lb = 5`, `< 500 KiB` for both `--stark` and `--stark-zk`).
pub const AIUR_TILING2_PROFILES: [(ShrinkMode, OuterFriParams); 6] = [
  (ShrinkMode::Stark128, AIUR_LB5_DEFAULT_PARAMS),
  (ShrinkMode::Stark128, AIUR_LB5_FAST_PARAMS),
  (ShrinkMode::Stark128, AIUR_LB5_COMPACT_PARAMS),
  (ShrinkMode::Stark128Zk, AIUR_LB5_DEFAULT_PARAMS),
  (ShrinkMode::Stark128Zk, AIUR_LB5_FAST_PARAMS),
  (ShrinkMode::Stark128Zk, AIUR_LB5_COMPACT_PARAMS),
];

/// All `(mode, params)` pairs a v3 verifier admits (`lb = 4` and `lb = 5`).
pub const AIUR_ALL_PROFILES: [(ShrinkMode, OuterFriParams); 12] = [
  (ShrinkMode::Stark128, AIUR_DEFAULT_PARAMS),
  (ShrinkMode::Stark128, AIUR_FAST_PARAMS),
  (ShrinkMode::Stark128, AIUR_COMPACT_PARAMS),
  (ShrinkMode::Stark128Zk, AIUR_DEFAULT_PARAMS),
  (ShrinkMode::Stark128Zk, AIUR_FAST_PARAMS),
  (ShrinkMode::Stark128Zk, AIUR_COMPACT_PARAMS),
  (ShrinkMode::Stark128, AIUR_LB5_DEFAULT_PARAMS),
  (ShrinkMode::Stark128, AIUR_LB5_FAST_PARAMS),
  (ShrinkMode::Stark128, AIUR_LB5_COMPACT_PARAMS),
  (ShrinkMode::Stark128Zk, AIUR_LB5_DEFAULT_PARAMS),
  (ShrinkMode::Stark128Zk, AIUR_LB5_FAST_PARAMS),
  (ShrinkMode::Stark128Zk, AIUR_LB5_COMPACT_PARAMS),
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
pub const AIUR_PROFILE_NAMES: [(&str, OuterFriParams); 6] = [
  ("balanced", AIUR_DEFAULT_PARAMS),
  ("fast", AIUR_FAST_PARAMS),
  ("compact", AIUR_COMPACT_PARAMS),
  ("balanced-lb5", AIUR_LB5_DEFAULT_PARAMS),
  ("fast-lb5", AIUR_LB5_FAST_PARAMS),
  ("compact-lb5", AIUR_LB5_COMPACT_PARAMS),
];

/// The short name of an admitted outer FRI profile.
pub fn aiur_profile_name(params: OuterFriParams) -> Option<&'static str> {
  AIUR_PROFILE_NAMES.iter().find(|(_, p)| *p == params).map(|&(name, _)| name)
}

/// Hop count of the 1-hop pinned shrinker configuration: the outer circuit
/// verifies the inner proof directly.
pub const PINNED_HOPS: u8 = 1;

/// Lowering of the 1-hop pinned shrinker configuration. `compiled-trace-v1` is
/// a function of the outer package and this crate alone; `lean-wide-v1` would
/// also depend on a separately built Lean exporter and its on-disk cache.
pub const PINNED_LOWERING: AiurLowering = AiurLowering::CompiledTraceV1;

/// Default hop count of the `LeanTiling2V1` pinned shrinker configuration
/// (any `1..=MAX_AIUR_HOPS` hop count is pinnable for `lean-tiling2-v1`).
pub const PINNED_TILING2_HOPS: u8 = 4;

/// Lowering of the `LeanTiling2V1` pinned shrinker configurations.
pub const PINNED_TILING2_LOWERING: AiurLowering = AiurLowering::LeanTiling2V1;

/// All `(hops, lowering)` configurations that `tools/formal-aiur.keys` may pin
/// (`1 compiled-trace-v1` and `1..=MAX_AIUR_HOPS lean-tiling2-v1`).
pub const PINNED_CONFIGS: [(u8, AiurLowering); 1 + MAX_AIUR_HOPS as usize] = [
  (PINNED_HOPS, PINNED_LOWERING),
  (1, PINNED_TILING2_LOWERING),
  (2, PINNED_TILING2_LOWERING),
  (3, PINNED_TILING2_LOWERING),
  (4, PINNED_TILING2_LOWERING),
  (5, PINNED_TILING2_LOWERING),
  (6, PINNED_TILING2_LOWERING),
  (7, PINNED_TILING2_LOWERING),
  (8, PINNED_TILING2_LOWERING),
];

/// Whether `(hops, lowering)` is a configuration admitted for key pinning in
/// `tools/formal-aiur.keys` (`1 compiled-trace-v1` or `1..=MAX_AIUR_HOPS lean-tiling2-v1`).
pub const fn is_pinned_configuration(hops: u8, lowering: AiurLowering) -> bool {
  (hops == PINNED_HOPS && matches!(lowering, AiurLowering::CompiledTraceV1))
    || (hops >= 1
      && hops <= MAX_AIUR_HOPS
      && matches!(lowering, AiurLowering::LeanTiling2V1))
}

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
/// a pinned `(mode, params, hops, lowering)` configuration (`1 compiled-trace-v1`
/// or `1..=MAX_AIUR_HOPS lean-tiling2-v1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AiurPin {
  pub mode: ShrinkMode,
  pub params: OuterFriParams,
  pub hops: u8,
  pub lowering: AiurLowering,
  pub digest: [u8; 32],
}

impl AiurPin {
  /// Construct a 1-hop `compiled-trace-v1` shrinker pin.
  pub const fn compiled_1hop(
    mode: ShrinkMode,
    params: OuterFriParams,
    digest: [u8; 32],
  ) -> Self {
    Self { mode, params, hops: PINNED_HOPS, lowering: PINNED_LOWERING, digest }
  }

  /// Construct a `1..=MAX_AIUR_HOPS`-hop `lean-tiling2-v1` shrinker pin.
  pub const fn tiling2(
    mode: ShrinkMode,
    params: OuterFriParams,
    hops: u8,
    digest: [u8; 32],
  ) -> Self {
    Self { mode, params, hops, lowering: PINNED_TILING2_LOWERING, digest }
  }

  /// Construct a 4-hop `lean-tiling2-v1` shrinker pin.
  pub const fn tiling2_4hop(
    mode: ShrinkMode,
    params: OuterFriParams,
    digest: [u8; 32],
  ) -> Self {
    Self::tiling2(mode, params, PINNED_TILING2_HOPS, digest)
  }
}

/// The shrinker pins of `tools/formal-aiur.keys` (its `shrinker` lines).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AiurPins {
  pins: Vec<AiurPin>,
}

/// Leading word of a shrinker pin line.
const PIN_LINE_KIND: &str = "shrinker";

/// `--stark balanced, 1-hop compiled-trace-v1` (or `4-hop lean-tiling2-v1`).
fn configuration_label_for(
  mode: ShrinkMode,
  params: OuterFriParams,
  hops: u8,
  lowering: AiurLowering,
) -> String {
  format!(
    "{} {}, {hops}-hop {}",
    mode.cli_flag(),
    aiur_profile_name(params).unwrap_or("(unadmitted profile)"),
    lowering.as_str()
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
    if !is_pinned_configuration(pin.hops, pin.lowering) {
      return Err(format!(
        "shrinker configuration {} is not pinnable: only {PINNED_HOPS}-hop {} or 1..={MAX_AIUR_HOPS}-hop {} keys are eligible for pinning",
        configuration_label_for(pin.mode, pin.params, pin.hops, pin.lowering),
        PINNED_LOWERING.as_str(),
        PINNED_TILING2_LOWERING.as_str(),
      ));
    }
    if self.get_for(pin.mode, pin.params, pin.hops, pin.lowering).is_some() {
      return Err(format!(
        "shrinker configuration {} is pinned twice",
        configuration_label_for(pin.mode, pin.params, pin.hops, pin.lowering)
      ));
    }
    self.pins.push(pin);
    Ok(())
  }

  /// The pinned digest of the 1-hop `compiled-trace-v1` configuration under
  /// `(mode, params)`.
  pub fn get(
    &self,
    mode: ShrinkMode,
    params: OuterFriParams,
  ) -> Option<&[u8; 32]> {
    self.get_for(mode, params, PINNED_HOPS, PINNED_LOWERING)
  }

  /// The pinned digest of `(mode, params, hops, lowering)`.
  pub fn get_for(
    &self,
    mode: ShrinkMode,
    params: OuterFriParams,
    hops: u8,
    lowering: AiurLowering,
  ) -> Option<&[u8; 32]> {
    self
      .pins
      .iter()
      .find(|p| {
        p.mode == mode
          && p.params == params
          && p.hops == hops
          && p.lowering == lowering
      })
      .map(|p| &p.digest)
  }

  pub fn is_empty(&self) -> bool {
    self.pins.is_empty()
  }

  /// The `shrinker` lines of a pin file; every other line is skipped.
  /// A line is `shrinker <mode> <profile> <hops> <lowering> <digest>`, and
  /// must state an admitted pinnable configuration (`1 compiled-trace-v1` or
  /// `4 lean-tiling2-v1`).
  pub fn parse(text: &str) -> Result<Self, String> {
    let mut out = Self::default();
    for raw in text.lines() {
      let line = raw.trim();
      let mut words = line.split_ascii_whitespace();
      if words.next() != Some(PIN_LINE_KIND) {
        continue;
      }
      let words: Vec<&str> = words.collect();
      let [mode, profile, hops_str, lowering_str, digest] = words[..] else {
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
      let Ok(hops) = hops_str.parse::<u8>() else {
        return Err(format!(
          "malformed shrinker hop count `{hops_str}` in `{line}`"
        ));
      };
      let lowering = match lowering_str {
        "compiled-trace-v1" => AiurLowering::CompiledTraceV1,
        "lean-tiling2-v1" => AiurLowering::LeanTiling2V1,
        "lean-wide-v1" => AiurLowering::LeanWideV1,
        other => {
          return Err(format!(
            "unknown shrinker lowering `{other}` in `{line}`"
          ));
        },
      };
      if !is_pinned_configuration(hops, lowering) {
        return Err(format!(
          "`{line}` pins a {hops}-hop {} shrinker; only {PINNED_HOPS}-hop {} or 1..={MAX_AIUR_HOPS}-hop {} keys are eligible for pinning",
          lowering.as_str(),
          PINNED_LOWERING.as_str(),
          PINNED_TILING2_LOWERING.as_str()
        ));
      }
      let Some(digest) = parse_hex32(digest) else {
        return Err(format!("malformed shrinker key digest in `{line}`"));
      };
      out.insert(AiurPin { mode, params, hops, lowering, digest })?;
    }
    Ok(out)
  }

  /// The `shrinker` lines stating these pins, in [`PINNED_CONFIGS`] then
  /// [`AIUR_ALL_PROFILES`] order.
  pub fn render(&self) -> String {
    let mut out = String::new();
    for (hops, lowering) in PINNED_CONFIGS {
      for (mode, params) in AIUR_ALL_PROFILES {
        if let (Some(digest), Some(profile)) = (
          self.get_for(mode, params, hops, lowering),
          aiur_profile_name(params),
        ) {
          out.push_str(&format!(
            "{PIN_LINE_KIND} {} {profile} {hops} {} {}\n",
            mode.cli_flag().trim_start_matches("--"),
            lowering.as_str(),
            hex_digest(digest)
          ));
        }
      }
    }
    out
  }
}

/// Which shrinker verifying keys a prover or verifier accepts.
#[derive(Clone, Copy, Debug)]
pub enum AiurKeys<'a> {
  /// Only a pinned configuration (`1 compiled-trace-v1` or `1..=MAX_AIUR_HOPS lean-tiling2-v1`),
  /// and only keys equal to its pins.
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

  /// Require `(hops, lowering)` to be a pinned configuration when keys are
  /// pinned.
  pub fn require_configuration(
    self,
    hops: u8,
    lowering: AiurLowering,
  ) -> Result<(), String> {
    if matches!(self, Self::Pinned(_))
      && !is_pinned_configuration(hops, lowering)
    {
      return Err(format!(
        "a {hops}-hop {} shrinker has no pinned verifying key: only {PINNED_HOPS}-hop {} or 1..={MAX_AIUR_HOPS}-hop {} keys are eligible for pinning in tools/formal-aiur.keys. Pass --dev-keys to use unpinned development keys",
        lowering.as_str(),
        PINNED_LOWERING.as_str(),
        PINNED_TILING2_LOWERING.as_str()
      ));
    }
    Ok(())
  }

  /// The pinned digest for the 1-hop `compiled-trace-v1` `(mode, params)`
  /// configuration; `None` in development mode.
  pub fn pinned_digest(
    self,
    mode: ShrinkMode,
    params: OuterFriParams,
  ) -> Result<Option<[u8; 32]>, String> {
    self.pinned_digest_for(mode, params, PINNED_HOPS, PINNED_LOWERING)
  }

  /// The pinned digest for `(mode, params, hops, lowering)`; `None` in
  /// development mode. Fails when keys are pinned and the configuration has no
  /// pin.
  pub fn pinned_digest_for(
    self,
    mode: ShrinkMode,
    params: OuterFriParams,
    hops: u8,
    lowering: AiurLowering,
  ) -> Result<Option<[u8; 32]>, String> {
    match self {
      Self::Development => Ok(None),
      Self::Pinned(pins) => pins
        .get_for(mode, params, hops, lowering)
        .copied()
        .map(Some)
        .ok_or_else(|| {
          format!(
            "tools/formal-aiur.keys pins no shrinker verifying key for {}: the file has no `shrinker` line for this configuration. To pin the keys, run `{PIN_UPDATE_COMMAND}` (it rebuilds the formal programs; see \"Regenerating the pins\" in docs/aiur-stark-shrinker-migration.md), review the diff of tools/formal-aiur.keys and commit it. To verify without pins, pass --dev-keys (unpinned development keys)",
            configuration_label_for(mode, params, hops, lowering)
          )
        }),
    }
  }

  /// Require `derived`, the key derived from the local artifacts for the 1-hop
  /// `compiled-trace-v1` `(mode, params)` configuration, to equal its pin.
  pub fn check_derived(
    self,
    mode: ShrinkMode,
    params: OuterFriParams,
    derived: &[u8; 32],
  ) -> Result<(), String> {
    self.check_derived_for(mode, params, PINNED_HOPS, PINNED_LOWERING, derived)
  }

  /// Require `derived`, the key derived from the local artifacts for
  /// `(mode, params, hops, lowering)`, to equal its pin when keys are pinned.
  pub fn check_derived_for(
    self,
    mode: ShrinkMode,
    params: OuterFriParams,
    hops: u8,
    lowering: AiurLowering,
    derived: &[u8; 32],
  ) -> Result<(), String> {
    if let Some(pin) = self.pinned_digest_for(mode, params, hops, lowering)?
      && &pin != derived
    {
      return Err(format!(
        "the shrinker verifying key for {} is not the pinned one: tools/formal-aiur.keys pins {}, the local artifacts derive {}. If the circuits changed on purpose, regenerate the pins with `{PIN_UPDATE_COMMAND}`; pass --dev-keys to use unpinned development keys",
        configuration_label_for(mode, params, hops, lowering),
        hex_digest(&pin),
        hex_digest(derived)
      ));
    }
    Ok(())
  }

  /// Admit an envelope header before any outer system is built: with pinned
  /// keys, the envelope must not be a development proof, must use a pinned
  /// configuration (`1 compiled-trace-v1` or `4 lean-tiling2-v1`), and must
  /// carry the pinned key.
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
    if let Some(pin) = self.pinned_digest_for(
      header.mode,
      header.params,
      header.hops,
      header.lowering,
    )? && pin != header.shrinker_vk_digest
    {
      return Err(format!(
        "the envelope's shrinker verifying key {} is not the one tools/formal-aiur.keys pins for {} ({})",
        hex_digest(&header.shrinker_vk_digest),
        configuration_label_for(
          header.mode,
          header.params,
          header.hops,
          header.lowering
        ),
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
  + 1 // hops (1..=8 for lean-tiling2-v1, 1 or 2 for wide)
  + 1 // lowering (1=lean-wide-v1, 2=compiled-trace-v1, 3=lean-tiling2-v1)
  + 2 * 9 // lb, cap, lfp, mla, q, cpow, qpow, zk_randomizer_width, min_log_degree
  + 32 * 3 // shrinker_vk_digest, inner_vk_digest, claim_digest
  + 1 // key_policy (0=pinned, 1=development)
  + 8; // proof_len

/// Entrypoint for `StarkShrinkNarrow.FixedHopKey.compilePackage`.
pub const FIXED_HOP_ROOT_ENTRYPOINT: &str = "FixedHop::verify_root";

/// Entrypoint for `StarkShrinkNarrow.FixedHopKey.compilePinnedPackage`.
pub const FIXED_HOP_PINNED_ENTRYPOINT: &str = "FixedHop::verify_pinned";

/// Which Lean Aiur recursive verifier entrypoint the outer circuit invokes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AiurEntrypoint {
  /// `CompressWrap::verify_root(0^8, statement_digest)` (preferred; binds
  /// `BLAKE3("ix/compress-wrap/v1\0" || inner_vk_digest || claims_digest)`).
  CompressWrapVerifyRoot,
  /// `MultiStark::verify_multi_stark_proof(inner_vk_words, claim_digest_words)`.
  VerifyMultiStarkProof,
  /// `FixedHop::verify_root(0^8, statement_digest)` (predecessor VK embedded
  /// in fixed tables, statement-digest public signature).
  FixedHopVerifyRoot,
  /// `FixedHop::verify_pinned(inner_vk_words, claim_digest_words)` (predecessor
  /// VK embedded in fixed tables, 16-word public signature).
  FixedHopVerifyPinned,
}

impl AiurEntrypoint {
  pub const fn name(self) -> &'static str {
    match self {
      Self::CompressWrapVerifyRoot => COMPRESS_WRAP_ENTRYPOINT,
      Self::VerifyMultiStarkProof => ENTRYPOINT,
      Self::FixedHopVerifyRoot => FIXED_HOP_ROOT_ENTRYPOINT,
      Self::FixedHopVerifyPinned => FIXED_HOP_PINNED_ENTRYPOINT,
    }
  }

  /// Whether this entrypoint uses the `CompressWrap` statement-digest public
  /// signature `(0^8, statement_digest)` (required for intermediate hops).
  pub const fn is_statement_root(self) -> bool {
    matches!(self, Self::CompressWrapVerifyRoot | Self::FixedHopVerifyRoot)
  }

  /// Detect the preferred entrypoint exposed by `program`.
  pub fn detect(program: &Program) -> Result<Self, String> {
    if program.entry(FIXED_HOP_ROOT_ENTRYPOINT).is_ok() {
      Ok(Self::FixedHopVerifyRoot)
    } else if program.entry(FIXED_HOP_PINNED_ENTRYPOINT).is_ok() {
      Ok(Self::FixedHopVerifyPinned)
    } else if program.entry(COMPRESS_WRAP_ENTRYPOINT).is_ok() {
      Ok(Self::CompressWrapVerifyRoot)
    } else if program.entry(ENTRYPOINT).is_ok() {
      Ok(Self::VerifyMultiStarkProof)
    } else {
      Err(format!(
        "Aiur package exposes none of `{FIXED_HOP_ROOT_ENTRYPOINT}`, `{FIXED_HOP_PINNED_ENTRYPOINT}`, `{COMPRESS_WRAP_ENTRYPOINT}`, or `{ENTRYPOINT}`"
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
      Self::CompressWrapVerifyRoot | Self::FixedHopVerifyRoot => {
        let stmt = Statement {
          key_digest: *inner_vk_digest,
          claims_digest: *claim_digest,
        };
        stmt.arguments().into_iter().map(Val::from_u64).collect()
      },
      Self::VerifyMultiStarkProof | Self::FixedHopVerifyPinned => {
        public_args(inner_vk_digest, claim_digest)
      },
    }
  }
}

/// Independently pinned identity of an intermediate `CompressWrap` hop in
/// multi-hop (`2..=4` hops) pipelines. Bound into `shrinker_vk_digest` so the
/// verifier can reconstruct `root -> hop1 -> ... -> hop_{k-1} -> outer_claim`
/// in microseconds without loading intermediate prover keys.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Hop1Pin {
  /// `BLAKE3(hop_verifying_key_bytes)`.
  pub vk_digest: [u8; 32],
  /// `CALL` channel tag (word 0 of the hop's 18-word claim).
  pub entry_call_channel: u64,
  /// Callable index of `CompressWrap::verify_root` in this hop (word 1 of claim).
  pub entry_fn_index: u64,
}

/// Generalized pinned identity of an intermediate hop (`Hop 1..3`) in
/// `2..=4`-hop `LeanTiling2V1` pipelines. Supports both wide 18-word
/// `CompressWrap` / `FixedHop` hops (`tiling2_claim_shape = None`) and
/// intermediate `LeanTiling2V1` hops (`tiling2_claim_shape = Some(shape)`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct HopPin {
  /// `BLAKE3(hop_verifying_key_bytes)`.
  pub vk_digest: [u8; 32],
  /// Primary claim word 0 (`CALL` channel tag for wide hops, or primary
  /// `bus_code` for intermediate `LeanTiling2V1` hops).
  pub entry_call_channel: u64,
  /// Primary claim word 1 (entry callable index for wide hops, or `root_key` /
  /// `0` for intermediate `LeanTiling2V1` hops).
  pub entry_fn_index: u64,
  /// Optional narrow claim shape when this intermediate hop is a
  /// `LeanTiling2V1` prover (`None` for wide 18-word `CompressWrap` hops).
  pub tiling2_claim_shape: Option<Tiling2ClaimShape>,
}

impl From<Hop1Pin> for HopPin {
  fn from(p: Hop1Pin) -> Self {
    Self {
      vk_digest: p.vk_digest,
      entry_call_channel: p.entry_call_channel,
      entry_fn_index: p.entry_fn_index,
      tiling2_claim_shape: None,
    }
  }
}

impl HopPin {
  /// Construct a wide 18-word `CompressWrap` / `FixedHop` intermediate hop pin.
  pub const fn wide(
    vk_digest: [u8; 32],
    entry_call_channel: u64,
    entry_fn_index: u64,
  ) -> Self {
    Self {
      vk_digest,
      entry_call_channel,
      entry_fn_index,
      tiling2_claim_shape: None,
    }
  }

  /// Construct an intermediate `LeanTiling2V1` hop pin from its VK digest and
  /// deterministic [`Tiling2ClaimShape`].
  pub fn tiling2(vk_digest: [u8; 32], claim_shape: Tiling2ClaimShape) -> Self {
    let (w0, w1) = claim_shape.entry_header_words();
    Self {
      vk_digest,
      entry_call_channel: w0,
      entry_fn_index: w1,
      tiling2_claim_shape: Some(claim_shape),
    }
  }

  /// Extract the canonical wide [`HopPin`] from a constructed [`Wrapper`].
  pub fn from_wrapper(wrapper: &Wrapper) -> Result<Self, String> {
    Ok(Self::from(Hop1Pin::from_wrapper(wrapper)?))
  }

  /// Convert to a legacy [`Hop1Pin`] when this pin has no `tiling2_claim_shape`.
  pub fn as_hop1_pin(&self) -> Option<Hop1Pin> {
    self.tiling2_claim_shape.is_none().then_some(Hop1Pin {
      vk_digest: self.vk_digest,
      entry_call_channel: self.entry_call_channel,
      entry_fn_index: self.entry_fn_index,
    })
  }

  /// Fail-closed validation of this hop pin: checks canonical Goldilocks header
  /// words (`< Val::ORDER_U64`), and when `tiling2_claim_shape` is present,
  /// verifies `shape.validate()` and `(entry_call_channel, entry_fn_index) ==
  /// shape.entry_header_words()`.
  pub fn validate(&self) -> Result<(), String> {
    if self.entry_call_channel >= Val::ORDER_U64
      || self.entry_fn_index >= Val::ORDER_U64
    {
      return Err(format!(
        "hop pin header words ({}, {}) reach Goldilocks modulus",
        self.entry_call_channel, self.entry_fn_index
      ));
    }
    if let Some(shape) = &self.tiling2_claim_shape {
      shape.validate()?;
      let (w0, w1) = shape.entry_header_words();
      if self.entry_call_channel != w0 || self.entry_fn_index != w1 {
        return Err(format!(
          "hop pin header words ({}, {}) disagree with tiling2_claim_shape ({w0}, {w1})",
          self.entry_call_channel, self.entry_fn_index
        ));
      }
    }
    Ok(())
  }

  /// Deterministically reconstruct this hop's public claim rows for `prev_stmt`.
  pub fn claims_for(
    &self,
    prev_stmt: &Statement,
  ) -> Result<Vec<Vec<Val>>, String> {
    self.validate()?;
    let args: Vec<Val> =
      prev_stmt.arguments().into_iter().map(Val::from_u64).collect();
    match &self.tiling2_claim_shape {
      None => {
        let mut claim = Vec::with_capacity(18);
        claim.push(Val::from_u64(self.entry_call_channel));
        claim.push(Val::from_u64(self.entry_fn_index));
        claim.extend(args);
        Ok(vec![claim])
      },
      Some(shape) => shape.encode_claims(&args),
    }
  }

  /// Fallible, panic-free computation of the next hop's statement binding
  /// `(prev_vk_digest, prev_claims_digest)` through this pinned hop (exact
  /// mirror of Lean `OuterCompact.chainHopStatementsChecked`).
  pub fn next_statement_checked(
    &self,
    prev_vk_digest: [u8; 32],
    prev_claims_digest: [u8; 32],
  ) -> Result<Statement, String> {
    let prev_stmt = Statement {
      key_digest: prev_vk_digest,
      claims_digest: prev_claims_digest,
    };
    let hop_claims = self.claims_for(&prev_stmt)?;
    let hop_claims_bytes = stark_verifier::claims_bytes(&hop_claims);
    let hop_claims_digest = *blake3::hash(&hop_claims_bytes).as_bytes();
    Ok(Statement {
      key_digest: self.vk_digest,
      claims_digest: hop_claims_digest,
    })
  }

  /// Deterministically compute the next hop's statement binding
  /// `(prev_vk_digest, prev_claims_digest)` through this pinned hop.
  /// Prefer [`Self::next_statement_checked`] on untrusted inputs.
  pub fn next_statement(
    &self,
    prev_vk_digest: [u8; 32],
    prev_claims_digest: [u8; 32],
  ) -> Statement {
    self
      .next_statement_checked(prev_vk_digest, prev_claims_digest)
      .expect("validated HopPin claim shape encodes 16-word statement")
  }

  /// Legacy alias for [`Self::next_statement`].
  pub fn hop2_statement(
    &self,
    root_vk_digest: [u8; 32],
    root_claims_digest: [u8; 32],
  ) -> Statement {
    self.next_statement(root_vk_digest, root_claims_digest)
  }
}

impl Hop1Pin {
  /// Extract the canonical [`HopPin`] from a constructed [`Wrapper`].
  pub fn from_wrapper(wrapper: &Wrapper) -> Result<Self, String> {
    let dummy = Statement { key_digest: [0; 32], claims_digest: [0; 32] };
    let claim = wrapper.claim_for(&dummy)?;
    if claim.len() != 18 {
      return Err(format!(
        "intermediate CompressWrap hop must expose an 18-word claim (got {})",
        claim.len()
      ));
    }
    Ok(Self {
      vk_digest: *wrapper.key_digest(),
      entry_call_channel: claim[0].as_canonical_u64(),
      entry_fn_index: claim[1].as_canonical_u64(),
    })
  }

  /// Deterministically reconstruct this hop's 18-word public claim for `prev_stmt`.
  pub fn claim_for(&self, prev_stmt: &Statement) -> Vec<Val> {
    let mut claim = Vec::with_capacity(18);
    claim.push(Val::from_u64(self.entry_call_channel));
    claim.push(Val::from_u64(self.entry_fn_index));
    claim.extend(prev_stmt.arguments().into_iter().map(Val::from_u64));
    claim
  }

  /// Deterministically compute the next hop's statement binding
  /// `(prev_vk_digest, prev_claims_digest)` through this pinned hop.
  pub fn next_statement(
    &self,
    prev_vk_digest: [u8; 32],
    prev_claims_digest: [u8; 32],
  ) -> Statement {
    let prev_stmt = Statement {
      key_digest: prev_vk_digest,
      claims_digest: prev_claims_digest,
    };
    let hop_claim = self.claim_for(&prev_stmt);
    let hop_claims_bytes = stark_verifier::claims_bytes(&[hop_claim]);
    let hop_claims_digest = *blake3::hash(&hop_claims_bytes).as_bytes();
    Statement { key_digest: self.vk_digest, claims_digest: hop_claims_digest }
  }

  /// Deterministically compute the Hop-2 statement binding `(root_vk_digest,
  /// root_claims_digest)` through this pinned Hop-1 normalizer.
  pub fn hop2_statement(
    &self,
    root_vk_digest: [u8; 32],
    root_claims_digest: [u8; 32],
  ) -> Statement {
    self.next_statement(root_vk_digest, root_claims_digest)
  }
}

/// Fallible, panic-free multi-hop statement chaining (`1..=4` hops, exact
/// mirror of Lean `OuterCompact.chainHopStatementsChecked`).
pub fn chain_hop_statements_checked(
  pins: &[HopPin],
  root_vk_digest: [u8; 32],
  root_claims_digest: [u8; 32],
) -> Result<Statement, String> {
  let mut stmt =
    Statement { key_digest: root_vk_digest, claims_digest: root_claims_digest };
  for (i, pin) in pins.iter().enumerate() {
    stmt = pin
      .next_statement_checked(stmt.key_digest, stmt.claims_digest)
      .map_err(|e| format!("hop_pins[{i}]: {e}"))?;
  }
  Ok(stmt)
}

/// Deterministically chain `pins` (length `hops - 1`, supporting `1..=4` hops)
/// starting from `(root_vk_digest, root_claims_digest)` to obtain the exact
/// inner statement verified by the final outer hop.
/// Prefer [`chain_hop_statements_checked`] on untrusted inputs.
pub fn chain_hop_statements(
  pins: &[HopPin],
  root_vk_digest: [u8; 32],
  root_claims_digest: [u8; 32],
) -> Statement {
  chain_hop_statements_checked(pins, root_vk_digest, root_claims_digest)
    .expect("validated HopPin list chains statement")
}

/// Optional native executor callback tried before the Aiur bytecode interpreter
/// during shrinker verifier execution (intermediate and outer hops). Returning
/// `None` falls back to the interpreter.
#[derive(Clone, Copy)]
pub struct NativeExecuteHook(pub compress_wrap::ExecuteHook);

impl std::fmt::Debug for NativeExecuteHook {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.write_str("NativeExecuteHook(..)")
  }
}

impl PartialEq for NativeExecuteHook {
  fn eq(&self, other: &Self) -> bool {
    std::ptr::fn_addr_eq(self.0, other.0)
  }
}

impl Eq for NativeExecuteHook {}

/// Tuning options for [`AiurStarkShrinker`], [`AiurStarkShrinkerVerifier`],
/// [`AiurTiling2Shrinker`], and [`AiurTiling2Verifier`].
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
  /// Prove every circuit active at its exact aligned export capacity under
  /// transparent `--stark` so the outer proof's `active` set and `log_degrees`
  /// do not depend on the witness. Off by default for `--stark`; under
  /// `--stark-zk`, [`Self::fixed_outer_shape_zk`] defaults to `true`.
  pub fixed_outer_shape: bool,
  /// Prove every circuit active at its exact fixed export capacity under
  /// `--stark-zk` (default `true`, closing the witness-dependent active-circuit
  /// bitmap / height privacy leak on the prover side). `LeanTiling2V1` is
  /// unconditionally fixed-shape in both modes.
  pub fixed_outer_shape_zk: bool,
  /// LogUp lookup grouping factor for `LeanTiling2V1` circuits (default `3`).
  pub lookup_group_size: usize,
  /// Optional NVMe spill directory for `LeanTiling2V1` committed LDE matrices
  /// (`set_spill_dir` / `with_disk_spill`).
  pub spill_dir: Option<PathBuf>,
  /// Optional `ProverKeyCache` directory for persisting `LeanTiling2V1`
  /// compiled circuits and preprocessed Merkle trees across runs.
  pub prover_cache_dir: Option<PathBuf>,
  /// Hop-1 `CompressWrap` STARK parameters for 2-hop mode (default:
  /// `Parameters::DEFAULT = (lb=2, q=128, qpow=20, mla=1, lfp=0)`).
  pub hop1_params: Parameters,
  /// Optional explicit per-circuit `log_heights` (in Lean `wide_order`) for
  /// `WideExport` ROM capacities. When `None`, derived deterministically from
  /// the program's ROM widths via [`default_wide_capacities_log`].
  pub wide_capacities_log: Option<Vec<u8>>,
  /// Enforce the full 128-bit production security floor (`true` in production).
  pub enforce_security_floor: bool,
  /// Optional native executor hook used for shrinker verifier execution
  /// (intermediate and outer hops) when a compiled kernel matches the program's
  /// fingerprint.
  pub native_execute: Option<NativeExecuteHook>,
}

/// Default scratch directory under `~/.ix/cache/<subpath>` (or
/// `$TMPDIR/ix-<subpath>` when `$HOME` is unset).
fn default_scratch_subdir(subpath: &str) -> PathBuf {
  match std::env::var_os("HOME") {
    Some(home) if !home.is_empty() => {
      PathBuf::from(home).join(".ix").join("cache").join(subpath)
    },
    _ => std::env::temp_dir().join(format!("ix-{subpath}")),
  }
}

/// Default disk-spill directory (`~/.ix/cache/stark-spill`).
fn default_auto_spill_dir() -> PathBuf {
  default_scratch_subdir("stark-spill")
}

fn is_disabled_cache_token(s: &str) -> bool {
  matches!(
    s.trim().to_ascii_lowercase().as_str(),
    "0" | "off" | "none" | "false"
  )
}

/// Whether automatic disk spilling and the default full prover-key disk cache
/// should be enabled when the caller did not specify overrides:
/// - CPU (`device.is_none()`) keeps the existing disk defaults (`true`).
/// - CUDA (`device.is_some()`, both transparent `v6` and hiding `v6-zk`)
///   disables automatic disk defaults (`false`) so GPU `LdeStorage::Recompute`
///   runs directly from 1x traces without writing hundreds of GiB of spilled
///   LDEs or cached prover keys, while still honoring explicit `--spill-dir` /
///   `IX_SHRINK_SPILL_DIR` and `--prover-cache-dir` / `IX_SHRINK_PROVER_CACHE`
///   / `IX_PROVER_KEY_CACHE`.
const fn auto_disk_defaults_for(
  _mode: ShrinkMode,
  device: Option<i32>,
) -> bool {
  device.is_none()
}

fn shrink_phase_timers_enabled() -> bool {
  std::env::var_os("MULTI_STARK_PHASE_TIMERS").is_some()
    || std::env::var_os("IX_PHASE_TIMES").is_some()
}

fn resolve_prover_cache_from_with_default(
  explicit: Option<&Path>,
  primary_env: Option<&str>,
  alias_env: Option<&str>,
  allow_default: bool,
) -> Option<PathBuf> {
  if let Some(dir) = explicit {
    if let Some(s) = dir.to_str() {
      let trimmed = s.trim();
      if trimmed.is_empty() || is_disabled_cache_token(trimmed) {
        return None;
      }
    }
    return Some(dir.to_path_buf());
  }
  for raw in [primary_env, alias_env].into_iter().flatten() {
    let trimmed = raw.trim();
    if is_disabled_cache_token(trimmed) {
      return None;
    }
    if !trimmed.is_empty() {
      return Some(PathBuf::from(trimmed));
    }
  }
  allow_default.then(|| default_scratch_subdir("stark-prover-keys"))
}

#[cfg(test)]
fn resolve_prover_cache_from(
  explicit: Option<&Path>,
  primary_env: Option<&str>,
  alias_env: Option<&str>,
) -> Option<PathBuf> {
  resolve_prover_cache_from_with_default(explicit, primary_env, alias_env, true)
}

/// Resolve the effective `ProverKeyCache` directory for outer STARK proving.
/// Honors explicit overrides (treating `0`/`off`/`none`/`false` as disabled),
/// then `IX_SHRINK_PROVER_CACHE`, then the legacy alias `IX_PROVER_KEY_CACHE`,
/// falling back to `~/.ix/cache/stark-prover-keys` only when `allow_default` is
/// `true`.
fn resolve_effective_prover_cache_dir(
  explicit: Option<&Path>,
  allow_default: bool,
) -> Option<PathBuf> {
  let primary = std::env::var("IX_SHRINK_PROVER_CACHE").ok();
  let alias = std::env::var("IX_PROVER_KEY_CACHE").ok();
  resolve_prover_cache_from_with_default(
    explicit,
    primary.as_deref(),
    alias.as_deref(),
    allow_default,
  )
}

/// Resolve the effective disk-spill directory for STARK proving:
/// 1. Explicit `explicit` (`--spill-dir` / `AiurShrinkerOptions::spill_dir`)
///    always wins when `Some`.
/// 2. Otherwise honor `IX_SHRINK_SPILL_DIR` (`"0"`/`"off"`/`"none"` disables
///    automatic spilling; a path enables spilling to that directory).
/// 3. Otherwise, when `auto_default` is `true` (production `log_blowup >= 4`
///    proving where 16× blowup wide LDEs can exceed 235 GiB host RAM), default
///    to `~/.ix/cache/stark-spill` so `ix compress --stark` never OOMs under
///    default flags.
///
/// Creates the selected directory if needed. Proofs produced with disk
/// spilling are byte-identical to in-memory proofs and temp files are unlinked
/// immediately upon creation on Unix.
pub fn resolve_effective_spill_dir(
  explicit: Option<&Path>,
  auto_default: bool,
) -> Result<Option<PathBuf>, String> {
  if let Some(dir) = explicit {
    std::fs::create_dir_all(dir).map_err(|err| {
      format!("create spill directory {}: {err}", dir.display())
    })?;
    return Ok(Some(dir.to_path_buf()));
  }
  if let Some(env_choice) = compress_wrap::spill_dir_from_env()? {
    return Ok(env_choice);
  }
  if auto_default {
    let dir = default_auto_spill_dir();
    std::fs::create_dir_all(&dir).map_err(|err| {
      format!("create default spill directory {}: {err}", dir.display())
    })?;
    return Ok(Some(dir));
  }
  Ok(None)
}

impl AiurShrinkerOptions {
  /// Effective `fixed_outer_shape` setting for `mode` (`true` by default under
  /// `--stark-zk`, closing the active-circuit bitmap privacy leak).
  pub const fn effective_fixed_outer_shape(&self, mode: ShrinkMode) -> bool {
    self.fixed_outer_shape || (mode.is_zk() && self.fixed_outer_shape_zk)
  }
}

impl Default for AiurShrinkerOptions {
  fn default() -> Self {
    Self {
      align_heights_to_fri_arity: true,
      align_max_log: None,
      max_align_cells: Some(1usize << 28),
      fixed_outer_shape: false,
      fixed_outer_shape_zk: true,
      lookup_group_size: DEFAULT_TILING2_LOOKUP_GROUP_SIZE,
      spill_dir: None,
      prover_cache_dir: None,
      hop1_params: Parameters::DEFAULT,
      wide_capacities_log: None,
      enforce_security_floor: true,
      native_execute: None,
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

/// Domain separation tag appended to `compute_aiur_shrinker_vk_digest_with_hops`
/// for `LeanTiling2V1` envelopes to bind the outermost entrypoint name and full
/// outermost [`Tiling2ClaimShape`] into `shrinker_vk_digest`.
pub const OUTER_TILING2_BINDING_TAG: &[u8] =
  b"ix.shrinker.outer_tiling2_binding.v1";

fn hash_tiling2_claim_shape(
  hasher: &mut blake3::Hasher,
  label: &str,
  shape: &Tiling2ClaimShape,
) -> Result<(), String> {
  let sw = u64::try_from(shape.shard_width)
    .map_err(|err| format!("{label} shard_width exceeds u64: {err}"))?;
  let rows = u64::try_from(shape.request_template.len()).map_err(|err| {
    format!("{label} request_template len exceeds u64: {err}")
  })?;
  hasher.update(&sw.to_le_bytes());
  hasher.update(&rows.to_le_bytes());
  for row in &shape.request_template {
    let rlen = u64::try_from(row.len()).map_err(|err| {
      format!("{label} request_template row len exceeds u64: {err}")
    })?;
    hasher.update(&rlen.to_le_bytes());
    for &w in row {
      hasher.update(&w.to_le_bytes());
    }
  }
  Ok(())
}

/// Independently derive the canonical v3 Aiur shrinker verifying-key pin
/// committing to mode, `OuterFriParams`, the `compact-v1` codec tag, hops
/// (`1..=MAX_AIUR_HOPS`), lowering, key policy, ZK parameters, entrypoint
/// identity, ordered intermediate [`HopPin`] chain (length `hops - 1`), outer
/// `system.vk_digest`, preprocessed Merkle cap roots, and — for
/// `LeanTiling2V1` — the outermost entrypoint name and full outermost
/// [`Tiling2ClaimShape`].
///
/// Bit-identical to [`compute_aiur_shrinker_vk_digest`] for wide 1-hop
/// (`hop_pins = &[]`) and 2-hop (`hop_pins = &[hop1_pin]`) envelopes, while
/// extending injectively to `1..=MAX_AIUR_HOPS` `LeanTiling2V1` chains.
pub fn compute_aiur_shrinker_vk_digest_with_hops(
  preimage: &AiurVkPreimage<'_>,
  hop_pins: &[HopPin],
  outer_tiling2: Option<(AiurEntrypoint, &Tiling2ClaimShape)>,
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
  let expected_pins = usize::from(hops - 1);
  if hop_pins.len() != expected_pins {
    return Err(format!(
      "hop_pins length ({}) must equal hops - 1 ({expected_pins}) for hops={hops}",
      hop_pins.len()
    ));
  }
  for (i, pin) in hop_pins.iter().enumerate() {
    pin.validate().map_err(|e| format!("hop_pins[{i}]: {e}"))?;
  }
  match (lowering, outer_tiling2) {
    (AiurLowering::LeanTiling2V1, None) => {
      return Err(
        "LeanTiling2V1 shrinker VK digest requires outermost entrypoint and Tiling2ClaimShape"
          .into(),
      );
    },
    (AiurLowering::LeanTiling2V1, Some((entrypoint, shape))) => {
      if hops >= 2 && !entrypoint.is_statement_root() {
        return Err(format!(
          "{hops}-hop LeanTiling2V1 shrinker VK requires statement-root entrypoint (got `{}`)",
          entrypoint.name()
        ));
      }
      shape
        .validate()
        .map_err(|e| format!("outer tiling2_claim_shape invalid: {e}"))?;
      let (w0, w1) = shape.entry_header_words();
      if entry_call_channel != w0 || entry_function_index != w1 {
        return Err(format!(
          "preimage outer header words ({entry_call_channel}, {entry_function_index}) disagree with outer tiling2_claim_shape ({w0}, {w1})"
        ));
      }
    },
    (_, Some(_)) => {
      return Err(format!(
        "outer_tiling2 binding is only valid for LeanTiling2V1 lowering (got {})",
        lowering.as_str()
      ));
    },
    (_, None) => {},
  }
  if let Some(p1) = hop1_pin
    && (hop_pins.is_empty()
      || hop_pins[0].vk_digest != p1.vk_digest
      || hop_pins[0].entry_call_channel != p1.entry_call_channel
      || hop_pins[0].entry_fn_index != p1.entry_fn_index)
  {
    return Err("preimage.hop1_pin disagrees with hop_pins[0]".into());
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
  let pin_count = u8::try_from(hop_pins.len())
    .map_err(|err| format!("hop_pins count exceeds u8: {err}"))?;
  hasher.update(&[pin_count]);
  for pin in hop_pins {
    hasher.update(&pin.vk_digest);
    hasher.update(&pin.entry_call_channel.to_le_bytes());
    hasher.update(&pin.entry_fn_index.to_le_bytes());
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
  if hop_pins.iter().any(|p| p.tiling2_claim_shape.is_some()) {
    hasher.update(b"ix.shrinker.hop_tiling2_shapes.v1");
    for pin in hop_pins {
      match &pin.tiling2_claim_shape {
        None => {
          hasher.update(&[0u8]);
        },
        Some(shape) => {
          hasher.update(&[1u8]);
          hash_tiling2_claim_shape(&mut hasher, "tiling2 hop", shape)?;
        },
      }
    }
  }
  if let Some((entrypoint, shape)) = outer_tiling2 {
    hasher.update(OUTER_TILING2_BINDING_TAG);
    let ep_bytes = entrypoint.name().as_bytes();
    let ep_len = u32::try_from(ep_bytes.len()).map_err(|err| {
      format!("outer tiling2 entrypoint name len exceeds u32: {err}")
    })?;
    hasher.update(&ep_len.to_le_bytes());
    hasher.update(ep_bytes);
    hash_tiling2_claim_shape(&mut hasher, "outer tiling2", shape)?;
  }
  Ok(*hasher.finalize().as_bytes())
}

/// Independently derive the canonical v3 Aiur shrinker verifying-key pin
/// for 1-hop or 2-hop wide preimages. For `LeanTiling2V1` or 3..=8-hop
/// pipelines, use [`compute_aiur_shrinker_vk_digest_with_hops`].
pub fn compute_aiur_shrinker_vk_digest(
  preimage: &AiurVkPreimage<'_>,
) -> Result<[u8; 32], String> {
  if preimage.hops == 0 || preimage.hops > 2 {
    return Err(format!(
      "compute_aiur_shrinker_vk_digest supports 1..=2 hops (got {}); use compute_aiur_shrinker_vk_digest_with_hops for 3..={MAX_AIUR_HOPS} hops",
      preimage.hops
    ));
  }
  if (preimage.hops == 2) != preimage.hop1_pin.is_some() {
    return Err(format!(
      "hop1_pin presence ({}) must match hops == 2 (got hops={})",
      preimage.hop1_pin.is_some(),
      preimage.hops
    ));
  }
  match preimage.hop1_pin {
    None => compute_aiur_shrinker_vk_digest_with_hops(preimage, &[], None),
    Some(&pin) => {
      let hp = HopPin::from(pin);
      compute_aiur_shrinker_vk_digest_with_hops(
        preimage,
        std::slice::from_ref(&hp),
        None,
      )
    },
  }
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
  /// Derived Hop-1 pin for 2-hop wide (`compiled-trace-v1` / `lean-wide-v1`)
  /// envelopes (`None` for 1-hop and `lean-tiling2-v1` envelopes).
  pub hop1_pin: Option<Hop1Pin>,
  /// Derived outer entry function index (word 1 of the wide 18-word claim,
  /// `None` for `lean-tiling2-v1` envelopes or synthetic reports without an
  /// evaluated wide outer claim).
  pub entry_fn_index: Option<u64>,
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
      hop1_pin: None,
      entry_fn_index: None,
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
    let hop1_line = match self.hop1_pin {
      Some(pin) => format!(
        "\n  Hop-1 Pin : {} chan={} fn={}",
        hex_digest(&pin.vk_digest),
        pin.entry_call_channel,
        pin.entry_fn_index
      ),
      None => String::new(),
    };
    let entry_line = match self.entry_fn_index {
      Some(fn_idx) => format!("\n  Outer Ent : chan=1 fn={fn_idx}"),
      None => String::new(),
    };
    format!(
      "Endpoint 1 Native Fp^3 Aiur STARK Shrinker ({flag} / {proto}, {hops}-hop, {lowering}, compact-v1)\n\
       \x20 Circuits  : Lean-compiled Aiur ({active}/{total} circuits active)\n\
       \x20 Field/PCS : Fp^3 = Fp[X]/(X^3 - X - 1) | BLAKE3 derive_key | FriBatching::Tensor\n\
       \x20 FRI query : {johnson_whole}.{johnson_frac:02}b finite-m Johnson (m=16) | {ud_whole}.{ud_frac:02}b provable UD | {conj}b conjectured; query-phase floor terms (lb={lb}, q={q}, mla={mla}, lfp={lfp}, cpow={cpow}, qpow={qpow})\n\
       \x20 Trust     : Transparent (zero trusted setup) | 32-byte BLAKE3: ~128-bit classical, ~85-bit quantum collision resistance\n\
       \x20 Privacy   : {zk_line}\n\
       \x20 {key_label}{svk}\n\
       \x20 Inner VK  : {ivk}{hop1_line}{entry_line}\n\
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
    if hops >= 2 && !entrypoint.is_statement_root() {
      return Err(format!(
        "{hops}-hop Aiur {} requires `{COMPRESS_WRAP_ENTRYPOINT}` or `{FIXED_HOP_ROOT_ENTRYPOINT}` entrypoint (got `{}`)",
        role.label(),
        entrypoint.name()
      ));
    }
    let (device, keep_prover_key) = match role {
      OuterRole::Prover { device } => (device, true),
      OuterRole::Verifier => (None, false),
    };
    let allow_disk_defaults = auto_disk_defaults_for(mode, device);
    let spill_dir = if keep_prover_key {
      resolve_effective_spill_dir(
        options.spill_dir.as_deref(),
        allow_disk_defaults
          && options.enforce_security_floor
          && params.log_blowup >= 4,
      )?
    } else {
      None
    };
    let prover_cache_dir = if keep_prover_key {
      resolve_effective_prover_cache_dir(
        options.prover_cache_dir.as_deref(),
        allow_disk_defaults,
      )
    } else {
      None
    };
    let config = WideOuterConfig {
      commitment: params.commitment(),
      fri: params.fri(),
      is_zk: mode.is_zk(),
      align_heights_to_fri_arity: options.align_heights_to_fri_arity,
      align_max_log: options.align_max_log,
      max_align_cells: options.max_align_cells,
      fixed_outer_shape: options.effective_fixed_outer_shape(mode),
      device,
      spill_dir,
      prover_cache_dir,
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
  validate_inner_v6_proof_with_shape(
    inner,
    stark_key::security::ShapeLimits::BINARY,
  )
}

/// [`validate_inner_v6_proof`] admitting an explicit FRI shape limit (e.g.
/// [`crate::params::OUTER_SHAPE_LIMITS`] for a multi-arity Hop 3 proof entering
/// Hop 4 of a 4-hop `LeanTiling2V1` pipeline).
fn validate_inner_v6_proof_with_shape(
  inner: InnerProof<'_>,
  shape: stark_key::security::ShapeLimits,
) -> Result<Statement, String> {
  let vk = VerifyingKey::from_bytes_with_shape(inner.key, shape)
    .map_err(|e| format!("invalid inner v6 verifying key: {e}"))?;
  let claims = compress_wrap::decode_claims(inner.claims)?;
  if claims.is_empty() {
    return Err("inner claims list is empty".into());
  }
  let proof = aiur::trace::stark::decode_batch_proof(inner.proof)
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

/// Enforce `Admissible.fixedActiveOk`: every circuit carrying a preprocessed
/// fixed trace must be active in a wide outer proof (matching
/// `tiling2_backend.rs::check_all_preprocessed_active` and Lean
/// `OuterCompact.outerAcceptsStrict`).
fn check_all_preprocessed_active<C: multi_stark::config::ProofConfig>(
  sys: &multi_stark::system::System<C>,
  active: &[bool],
) -> Result<(), String> {
  if active.len() != sys.circuits.len() {
    return Err(format!(
      "outer active mask length {} != circuit count {}",
      active.len(),
      sys.circuits.len()
    ));
  }
  for (ci, (circuit, &is_active)) in
    sys.circuits.iter().zip(active.iter()).enumerate()
  {
    if (circuit.preprocessed_height > 0
      || sys.preprocessed_indices.get(ci).is_some_and(Option::is_some))
      && !is_active
    {
      return Err(format!(
        "outer proof leaves preprocessed circuit {ci} inactive (Admissible.fixedActiveOk violated)"
      ));
    }
  }
  Ok(())
}

/// Enforce both `check_all_preprocessed_active` (`Admissible.fixedActiveOk`)
/// and `stark_key::security::check_shard_htensor_cap` for a decoded wide outer
/// proof (parity with `Tiling2PinnedVkVerifier::verify_compact_proof`).
fn check_outer_proof_invariants<C: multi_stark::config::ProofConfig>(
  sys: &multi_stark::system::System<C>,
  active: &[bool],
  log_degrees: &[u8],
  params: OuterFriParams,
) -> Result<(), String> {
  check_all_preprocessed_active(sys, active)?;
  let cap = stark_key::security::proved_htensor_cap_for_profile(
    params.log_blowup,
    params.num_queries,
    params.max_log_arity,
  );
  stark_key::security::check_shard_htensor_cap(
    sys,
    active,
    log_degrees,
    params.log_blowup,
    cap,
  )?;
  Ok(())
}

/// Decode a canonical `compact-v1` outer proof and enforce
/// `check_all_preprocessed_active` + `check_shard_htensor_cap`, returning it
/// with its number of active circuits (standard full-cap parity).
fn decode_outer_proof(
  backend: &WideOuterBackend<'_, '_, Field>,
  mode: ShrinkMode,
  params: OuterFriParams,
  bytes: &[u8],
) -> Result<(WideOuterProof, usize), String> {
  decode_outer_proof_with(backend, mode, params, bytes, false)
}

/// Opt-in 64.0-bit post-quantum QROM decoder for a canonical `compact-v1`
/// outer proof: enforces the exact per-preset active trace log-degree cap
/// (`balanced`: `22`/`21`, `fast`: `24`/`23`, `compact`: `19`/`18`, failing
/// closed on non-preset FRI parameters), canonical re-encoding, and
/// `check_outer_proof_invariants`.
pub fn decode_outer_proof_qrom64(
  backend: &WideOuterBackend<'_, '_, NativeField<Val>>,
  mode: ShrinkMode,
  params: OuterFriParams,
  bytes: &[u8],
) -> Result<(WideOuterProof, usize), String> {
  decode_outer_proof_with(backend, mode, params, bytes, true)
}

fn decode_outer_proof_with(
  backend: &WideOuterBackend<'_, '_, NativeField<Val>>,
  mode: ShrinkMode,
  params: OuterFriParams,
  bytes: &[u8],
  require_qrom64: bool,
) -> Result<(WideOuterProof, usize), String> {
  match mode {
    ShrinkMode::Stark128 => {
      let system = backend
        .system_v6()
        .ok_or("cross-mode replay: transparent proof on ZK verifier")?;
      let proof = if require_qrom64 {
        compact_codec::decode_v6_qrom64(system, bytes)?
      } else {
        compact_codec::decode_v6(system, bytes)?
      };
      if compact_codec::encode_v6(system, &proof)? != bytes {
        return Err(
          "noncanonical compact-v1 encoding in v6 outer proof".into(),
        );
      }
      check_outer_proof_invariants(
        system,
        &proof.active,
        &proof.log_degrees,
        params,
      )?;
      let active = proof.active.iter().filter(|&&a| a).count();
      Ok((WideOuterProof::Transparent(proof), active))
    },
    ShrinkMode::Stark128Zk => {
      let system = backend
        .system_zk()
        .ok_or("cross-mode replay: ZK proof on transparent verifier")?;
      let proof = if require_qrom64 {
        compact_codec::decode_v6_zk_qrom64(system, bytes)?
      } else {
        compact_codec::decode_v6_zk(system, bytes)?
      };
      if compact_codec::encode_v6_zk(system, &proof)? != bytes {
        return Err(
          "noncanonical compact-v1 encoding in v6-zk outer proof".into(),
        );
      }
      check_outer_proof_invariants(
        system,
        &proof.active,
        &proof.log_degrees,
        params,
      )?;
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
  native_execute: Option<NativeExecuteHook>,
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
    Ok(Self {
      outer,
      mode,
      params,
      hops,
      hop1_pin,
      native_execute: options.native_execute,
    })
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
    let prepared =
      stark_verifier::prepare_advice(&self.outer.program, &advice)?;
    let record = self
      .native_execute
      .and_then(|hook| {
        (hook.0)(
          &self.outer.program,
          &prepared,
          entrypoint.name(),
          args.clone(),
        )
      })
      .unwrap_or_else(|| prepared.execute(entrypoint.name(), args.clone()))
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
      self.params,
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
    let mut report = AiurShrinkVerifyReport::build(
      &header,
      envelope_bytes.len(),
      verify_ms,
      active_circuits,
      backend.num_circuits(),
      self.outer.key_policy == AiurKeyPolicy::Pinned,
    );
    report.hop1_pin = self.hop1_pin;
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
    let expected_rw = u16::try_from(self.outer.backend.zk_randomizer_width())
      .map_err(|e| {
      format!("verifier zk_randomizer_width exceeds u16: {e}")
    })?;
    let expected_mld = u16::try_from(self.outer.backend.min_log_degree())
      .map_err(|e| format!("verifier min_log_degree exceeds u16: {e}"))?;
    check_header_against(
      h,
      &ExpectedHeader {
        mode: self.mode,
        params: self.params,
        hops: self.hops,
        lowering: self.outer.lowering,
        key_policy: self.outer.key_policy,
        zk_randomizer_width: expected_rw,
        min_log_degree: expected_mld,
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
    let (proof, active_circuits) = decode_outer_proof(
      backend,
      self.mode,
      self.params,
      &envelope.proof_bytes,
    )?;
    backend.verify_claim(&expected_claim, &proof)?;
    let verify_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let mut report = AiurShrinkVerifyReport::build(
      h,
      envelope_bytes.len(),
      verify_ms,
      active_circuits,
      backend.num_circuits(),
      false,
    );
    report.hop1_pin = self.hop1_pin;
    report.entry_fn_index = Some(expected_claim[1].as_canonical_u64());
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
  zk_randomizer_width: u16,
  min_log_degree: u16,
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
  if h.zk_randomizer_width != expected.zk_randomizer_width {
    return Err(format!(
      "zk_randomizer_width mismatch: verifier expects {}, envelope claims {}",
      expected.zk_randomizer_width, h.zk_randomizer_width
    ));
  }
  if h.min_log_degree != expected.min_log_degree {
    return Err(format!(
      "min_log_degree mismatch: verifier expects {}, envelope claims {}",
      expected.min_log_degree, h.min_log_degree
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
  let hop1_spill = resolve_effective_spill_dir(
    config.options.spill_dir.as_deref(),
    auto_disk_defaults_for(ShrinkMode::Stark128, config.device)
      && config.options.enforce_security_floor
      && config.options.hop1_params.log_blowup >= 4,
  )?;
  let wrapper = build_hop1_wrapper(
    Package::decode(hop1_package)?,
    config.options.hop1_params,
    hop1_layout,
    config.device,
    config.exporter,
  )?
  .with_spill_dir(hop1_spill)?;
  let hop1_pin = Hop1Pin::from_wrapper(&wrapper)?;
  let root_input = compress_wrap::Input::from_bytes(
    root.key,
    root_statement.key_digest,
    root.claims,
    root.proof,
  )?;
  let executed = wrapper.execute_with_hook(
    &root_input,
    config.options.native_execute.map(|hook| hook.0),
  )?;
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
      return Err(
        "IXSTARK6 v3 envelope uses lean-tiling2-v1 lowering; verify via verify_aiur_tiling2_pinned / AiurTiling2Verifier with compact pinned outer VK or tiling2 layout artifacts"
          .into(),
      );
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
    pins.push(AiurPin::compiled_1hop(mode, params, *verifier.vk_digest()));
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

// ════════════════════════════════════════════════════════════════════════════
// `AiurLowering::LeanTiling2V1` 1..=4-Hop Prover & Compact Pinned-VK Verifier
// ════════════════════════════════════════════════════════════════════════════

/// Encoded `LeanTiling2V1` outer artifacts produced by `tiling_export2
/// --goldilocks`: the traced `.ixa` package, `ix-tiling-v2-layout-1` JSON,
/// `IXTLFX01` fixed matrix binary, and optional `IXTLFX01` compact tables
/// binary (`Some` for Option B mixed compact, `None` for Option C
/// `--single-circuit`).
#[derive(Clone, Copy, Debug)]
pub struct Tiling2ArtifactSet<'a> {
  pub outer_package: &'a [u8],
  pub layout_json: &'a [u8],
  pub fixed_bin: &'a [u8],
  pub tables_bin: Option<&'a [u8]>,
}

/// Compact pinned outer verifying-key bundle for zero-LDE `LeanTiling2V1`
/// verification (Decision #7): verifies `IXSTARK6\0` v3 envelopes in
/// milliseconds without loading `LAYOUT.json`, `FIXED.bin`, or rebuilding
/// `2^23`-row fixed-trace LDEs.
#[derive(Clone, Copy, Debug)]
pub struct Tiling2PinnedVkArtifact<'a> {
  /// Compact `stark_key::try_to_bytes` (`--stark`) or
  /// `stark_key::try_to_bytes_zk` (`--stark-zk`) verifying-key bytes.
  pub vk_bytes: &'a [u8],
  /// Deterministic O(1) narrow claim shape matching the exported layout.
  pub claim_shape: &'a Tiling2ClaimShape,
  /// Entrypoint used to format the 16 public arguments from `(vk, claims)`.
  pub entrypoint: AiurEntrypoint,
}

/// Configuration for an intermediate `LeanTiling2V1` hop (`stage_1_pinning =
/// true`, transparent Protocol `v6` only, proved via
/// [`Tiling2OuterBackend::prove_batch_packed`]).
pub struct IntermediateTiling2Spec<'a> {
  /// Exported `ix-tiling-v2-layout-1` JSON bytes (`tiling_export2`).
  pub layout_json: &'a [u8],
  /// Exported `IXTLFX01` fixed-trace binary.
  pub fixed_bin: &'a [u8],
  /// Optional exported `IXTLFX01` table binary (Option B).
  pub tables_bin: Option<&'a [u8]>,
  /// Transparent Protocol `v6` FRI parameters for this hop (binary or
  /// multi-arity).
  pub params: OuterFriParams,
  /// LogUp lookup group size (typically `DEFAULT_TILING2_LOOKUP_GROUP_SIZE`).
  pub lookup_group_size: usize,
}

/// Specification of one intermediate hop (`Hop 1..hops-1`) in a multi-hop
/// (`2..=MAX_AIUR_HOPS` hops) `LeanTiling2V1` shrinker pipeline: either a wide
/// `CompressWrap`/`FixedHop` wrapper (`tiling2 = None`) or a transparent
/// `LeanTiling2V1` intermediate prover (`tiling2 = Some(...)`).
pub struct IntermediateHopSpec<'a> {
  /// Encoded `.ixa` package for this intermediate hop (`CompressWrap::verify_root`
  /// or `FixedHop::verify_root`).
  pub package: &'a [u8],
  /// Binary STARK parameters for wide hops when `outer_fri` and `tiling2` are
  /// `None` (e.g. `Parameters::DEFAULT` on Hop 1).
  pub params: Parameters,
  /// Optional multi-arity outer FRI preset for wide hops (e.g.
  /// `AIUR_DEFAULT_PARAMS`). Ignored when `tiling2` is `Some`.
  pub outer_fri: Option<OuterFriParams>,
  /// Optional explicit `CompressWrap` layout for wide hops; planned dynamically
  /// if `None`.
  pub layout: Option<&'a Layout>,
  /// Optional Lean `WideExport` tool for wide binary hops.
  pub exporter: Option<&'a dyn WideExporter>,
  /// Optional `LeanTiling2V1` configuration for transparent `stage_1_pinning`
  /// intermediate hops.
  pub tiling2: Option<IntermediateTiling2Spec<'a>>,
}

fn thread_panic_msg(
  label: &str,
  payload: &(dyn std::any::Any + Send),
) -> String {
  if let Some(s) = payload.downcast_ref::<&str>() {
    format!("{label}: {s}")
  } else if let Some(s) = payload.downcast_ref::<String>() {
    format!("{label}: {s}")
  } else {
    label.to_string()
  }
}

/// On-disk artifact paths for a `LeanTiling2V1` hop, enabling lazy per-hop
/// disk reading and 1-hop-ahead background prefetch during GPU proving.
#[derive(Clone, Debug)]
pub struct Tiling2HopFiles {
  pub package_path: PathBuf,
  pub expected_package_blake3: Option<[u8; 32]>,
  pub layout_json_path: PathBuf,
  pub fixed_bin_path: PathBuf,
  pub tables_bin_path: Option<PathBuf>,
}

/// Lazy on-disk specification for one intermediate hop (`Hop 1..hops-1`) in a
/// multi-hop `LeanTiling2V1` bundle.
#[derive(Clone, Debug)]
pub enum LazyIntermediateHopSpec {
  Wide {
    package_path: PathBuf,
    expected_package_blake3: Option<[u8; 32]>,
    params: Parameters,
    outer_fri: Option<OuterFriParams>,
    layout: Option<Layout>,
  },
  Tiling2 {
    files: Tiling2HopFiles,
    params: OuterFriParams,
    lookup_group_size: usize,
  },
}

struct PreparedTiling2Hop {
  layout: Tiling2Layout,
  fixed: Tiling2FixedMatrices,
  program: Arc<Program>,
  plan: Arc<TracePlan<'static, Field>>,
  entrypoint: AiurEntrypoint,
}

impl PreparedTiling2Hop {
  fn load_from_files(
    files: &Tiling2HopFiles,
    hop_num: usize,
    require_statement_root: bool,
  ) -> Result<Self, String> {
    let package_bytes =
      read_package(&files.package_path, files.expected_package_blake3.as_ref())
        .map_err(|e| format!("hop {hop_num}: {e}"))?;
    let layout_json = std::fs::read(&files.layout_json_path).map_err(|e| {
      format!(
        "hop {hop_num}: reading {}: {e}",
        files.layout_json_path.display()
      )
    })?;
    let layout = Tiling2Layout::parse(&layout_json)?;
    drop(layout_json);
    verify_tiling2_artifact_pin(&layout, &package_bytes)?;
    let fixed_bin = std::fs::read(&files.fixed_bin_path).map_err(|e| {
      format!("hop {hop_num}: reading {}: {e}", files.fixed_bin_path.display())
    })?;
    let tables_bin = match &files.tables_bin_path {
      Some(path) => Some(std::fs::read(path).map_err(|e| {
        format!("hop {hop_num}: reading {}: {e}", path.display())
      })?),
      None => None,
    };
    let fixed =
      Tiling2FixedMatrices::load(&layout, &fixed_bin, tables_bin.as_deref())?;
    drop(fixed_bin);
    drop(tables_bin);
    let pkg = Package::decode(&package_bytes)?;
    drop(package_bytes);
    let (_, _, program, plan) = load_program_and_plan(pkg)?;
    let entrypoint = AiurEntrypoint::detect(&program)?;
    if require_statement_root && !entrypoint.is_statement_root() {
      return Err(format!(
        "hop {hop_num}: tiling2 hop requires `{COMPRESS_WRAP_ENTRYPOINT}` or `{FIXED_HOP_ROOT_ENTRYPOINT}` entrypoint (got `{}`)",
        entrypoint.name()
      ));
    }
    Ok(Self { layout, fixed, program, plan, entrypoint })
  }
}

struct Tiling2WitnessExecution {
  record: Execution<Field>,
  args: Vec<Val>,
  wide_claim: Vec<Val>,
  trace: Trace<Val>,
  exec_secs: f64,
  tracegen_secs: f64,
}

fn execute_and_generate_tiling2_witness(
  program: &Program,
  plan: &TracePlan<'static, Field>,
  entrypoint: AiurEntrypoint,
  native_execute: Option<NativeExecuteHook>,
  hop_num: usize,
  label: &str,
  prev_key_digest: &[u8; 32],
  prev_claims_digest: &[u8; 32],
  prev_key: &[u8],
  prev_claims: &[u8],
  prev_proof: &[u8],
) -> Result<Tiling2WitnessExecution, String> {
  let t_exec = Instant::now();
  let exec_span = tracing::info_span!("shrink/exec", hop = hop_num).entered();
  let args = entrypoint.args(prev_key_digest, prev_claims_digest);
  let advice =
    stark_verifier::advice(program.field(), prev_key, prev_claims, prev_proof)?;
  let prepared = stark_verifier::prepare_advice(program, &advice)?;
  let record = native_execute
    .and_then(|hook| {
      (hook.0)(program, &prepared, entrypoint.name(), args.clone())
    })
    .unwrap_or_else(|| prepared.execute(entrypoint.name(), args.clone()))
    .map_err(|e| format!("{label} (`{}`) failed: {e}", entrypoint.name()))?;
  if !record.output.is_empty() {
    return Err(format!("{label} returned a non-unit value"));
  }
  let public_args = plan.public_args(&record, entrypoint.name(), &args)?;
  let wide_claim =
    plan.public_claim(entrypoint.name(), &public_args, &record.output)?;
  drop(exec_span);
  let exec_secs = t_exec.elapsed().as_secs_f64();

  let t_tracegen = Instant::now();
  let tracegen_span =
    tracing::info_span!("shrink/tracegen", hop = hop_num).entered();
  let trace = plan.generate(&record, entrypoint.name(), &args, false)?;
  drop(tracegen_span);
  let tracegen_secs = t_tracegen.elapsed().as_secs_f64();

  Ok(Tiling2WitnessExecution {
    record,
    args,
    wide_claim,
    trace,
    exec_secs,
    tracegen_secs,
  })
}

fn verify_tiling2_artifact_pin(
  layout: &Tiling2Layout,
  outer_package_bytes: &[u8],
) -> Result<(), String> {
  if let Some(expected_hex) = layout.artifact_blake3() {
    let actual_hex = blake3::hash(outer_package_bytes).to_hex();
    if actual_hex.as_str() != expected_hex {
      return Err(format!(
        "tiling2 LAYOUT.json artifact_blake3 pin ({expected_hex}) disagrees with loaded .ixa package ({actual_hex})"
      ));
    }
  }
  Ok(())
}

/// Final-hop `AiurLowering::LeanTiling2V1` STARK shrinker supporting both
/// Option B (4-circuit mixed compact with wide `Blake3::g_function`) and
/// Option C (1-circuit `SingleCircuit`), across `1..=4`-hop recursion chains,
/// with Rayon-parallel witness packing, `lookup_group_size = 3`, CPU+CUDA
/// execution, optional NVMe disk spilling, and `ProverKeyCache`.
pub struct AiurTiling2Shrinker {
  program: Arc<Program>,
  plan: Arc<TracePlan<'static, Field>>,
  entrypoint: AiurEntrypoint,
  backend: Tiling2OuterBackend,
  claim_shape: Tiling2ClaimShape,
  mode: ShrinkMode,
  params: OuterFriParams,
  hops: u8,
  hop_pins: Vec<HopPin>,
  key_policy: AiurKeyPolicy,
  vk_digest: [u8; 32],
  native_execute: Option<NativeExecuteHook>,
  setup_secs: f64,
}

impl AiurTiling2Shrinker {
  /// Build a `LeanTiling2V1` outer shrinker for `hops = hop_pins.len() + 1`
  /// (`1..=MAX_AIUR_HOPS`).
  pub fn new(
    artifacts: Tiling2ArtifactSet<'_>,
    (mode, params): (ShrinkMode, OuterFriParams),
    options: &AiurShrinkerOptions,
    hop_pins: Vec<HopPin>,
    device: Option<i32>,
    keys: AiurKeys<'_>,
  ) -> Result<Self, String> {
    let t_setup = Instant::now();
    let hops = u8::try_from(hop_pins.len() + 1)
      .ok()
      .filter(|&h| (1..=MAX_AIUR_HOPS).contains(&h))
      .ok_or_else(|| {
        format!(
          "invalid tiling2 hop count {} (expected 1..={MAX_AIUR_HOPS})",
          hop_pins.len() + 1
        )
      })?;
    let _setup_span = tracing::info_span!("shrink/setup", hop = hops).entered();
    for (i, pin) in hop_pins.iter().enumerate() {
      pin.validate().map_err(|e| format!("hop_pins[{i}]: {e}"))?;
    }
    keys.require_configuration(hops, AiurLowering::LeanTiling2V1)?;
    keys.pinned_digest_for(mode, params, hops, AiurLowering::LeanTiling2V1)?;

    let layout = Tiling2Layout::parse(artifacts.layout_json)?;
    verify_tiling2_artifact_pin(&layout, artifacts.outer_package)?;
    let fixed = Tiling2FixedMatrices::load(
      &layout,
      artifacts.fixed_bin,
      artifacts.tables_bin,
    )?;

    let package = Package::decode(artifacts.outer_package)?;
    let (_, _, program, plan) = load_program_and_plan(package)?;
    let entrypoint = AiurEntrypoint::detect(&program)?;
    if hops >= 2 && !entrypoint.is_statement_root() {
      return Err(format!(
        "{hops}-hop tiling2 shrinker requires `{COMPRESS_WRAP_ENTRYPOINT}` or `{FIXED_HOP_ROOT_ENTRYPOINT}` entrypoint (got `{}`)",
        entrypoint.name()
      ));
    }

    let allow_disk_defaults = auto_disk_defaults_for(mode, device);
    let spill_dir = resolve_effective_spill_dir(
      options.spill_dir.as_deref(),
      allow_disk_defaults
        && options.enforce_security_floor
        && params.log_blowup >= 4,
    )?;
    let backend_cfg = Tiling2OuterConfig {
      mode,
      params,
      lookup_group_size: options.lookup_group_size,
      device,
      spill_dir,
      prover_cache_dir: resolve_effective_prover_cache_dir(
        options.prover_cache_dir.as_deref(),
        allow_disk_defaults,
      ),
      keep_prover_key: true,
      enforce_security_floor: options.enforce_security_floor,
      stage_1_pinning: false,
    };
    let backend = Tiling2OuterBackend::new(layout, fixed, backend_cfg)?;
    let claim_shape = backend.layout().claim_shape()?;
    let (entry_call_channel, entry_function_index) =
      claim_shape.entry_header_words();
    let prep_roots = backend.preprocessed_roots();
    let key_policy = keys.policy();
    let hop1_pin = hop_pins.first().and_then(HopPin::as_hop1_pin);
    let vk_digest = compute_aiur_shrinker_vk_digest_with_hops(
      &AiurVkPreimage {
        mode,
        params,
        hops,
        lowering: AiurLowering::LeanTiling2V1,
        key_policy,
        zk_randomizer_width: backend.zk_randomizer_width(),
        min_log_degree: backend.min_log_degree(),
        entry_call_channel,
        entry_function_index,
        hop1_pin: hop1_pin.as_ref(),
        system_vk_digest: &backend.vk_digest(),
        preprocessed_roots: prep_roots.as_deref(),
      },
      &hop_pins,
      Some((entrypoint, &claim_shape)),
    )?;
    keys.check_derived_for(
      mode,
      params,
      hops,
      AiurLowering::LeanTiling2V1,
      &vk_digest,
    )?;

    Ok(Self {
      program,
      plan,
      entrypoint,
      backend,
      claim_shape,
      mode,
      params,
      hops,
      hop_pins,
      key_policy,
      vk_digest,
      native_execute: options.native_execute,
      setup_secs: t_setup.elapsed().as_secs_f64(),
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

  pub const fn entrypoint(&self) -> AiurEntrypoint {
    self.entrypoint
  }

  pub fn hop_pins(&self) -> &[HopPin] {
    &self.hop_pins
  }

  pub fn claim_shape(&self) -> &Tiling2ClaimShape {
    &self.claim_shape
  }

  /// Export the compact outer verifying key bytes (`stark_key::try_to_bytes`
  /// for `--stark` or `stark_key::try_to_bytes_zk` for `--stark-zk`) suitable
  /// for offline pinning and zero-LDE [`AiurTiling2Verifier::from_pinned_vk`].
  pub fn verifying_key_bytes(&self) -> Result<Vec<u8>, String> {
    self.backend.verifying_key_bytes()
  }

  /// Prove a 1-hop `LeanTiling2V1` outer proof directly wrapping `inner`.
  pub fn shrink_1hop(
    &mut self,
    inner: InnerProof<'_>,
    drop_key_after_prove: bool,
  ) -> Result<AiurShrinkOutput, String> {
    if self.hops != 1 {
      return Err(format!(
        "shrink_1hop called on a {}-hop AiurTiling2Shrinker; use shrink_final_hop",
        self.hops
      ));
    }
    let statement = validate_inner_v6_proof_with_shape(
      inner,
      crate::params::OUTER_SHAPE_LIMITS,
    )?;
    self.prove_outer(inner, &statement, &statement, 0.0, drop_key_after_prove)
  }

  /// Prove the final hop (`hops ∈ 2..=4`) of a `LeanTiling2V1` shrink from the
  /// predecessor hop's proof `prev_hop`, verifying that `prev_hop`'s VK and
  /// claims match the deterministic [`chain_hop_statements`] chain from `root`.
  pub fn shrink_final_hop(
    &mut self,
    root: &Statement,
    prev_hop: InnerProof<'_>,
    prev_hops_ms: f64,
    drop_key_after_prove: bool,
  ) -> Result<AiurShrinkOutput, String> {
    if self.hop_pins.is_empty() {
      return Err(
        "shrink_final_hop requires a multi-hop (2..=4) AiurTiling2Shrinker"
          .into(),
      );
    }
    let prev_statement = validate_inner_v6_proof_with_shape(
      prev_hop,
      crate::params::OUTER_SHAPE_LIMITS,
    )?;
    let expected = chain_hop_statements_checked(
      &self.hop_pins,
      root.key_digest,
      root.claims_digest,
    )?;
    if prev_statement.key_digest != expected.key_digest {
      return Err(
        "predecessor hop verifying key digest does not match final HopPin"
          .into(),
      );
    }
    if prev_statement.claims_digest != expected.claims_digest {
      return Err(
        "predecessor hop claims digest does not match deterministic multi-hop root binding"
          .into(),
      );
    }
    self.prove_outer(
      prev_hop,
      &prev_statement,
      root,
      prev_hops_ms,
      drop_key_after_prove,
    )
  }

  fn prove_outer(
    &mut self,
    verified: InnerProof<'_>,
    verified_statement: &Statement,
    header_statement: &Statement,
    prev_hops_ms: f64,
    drop_key_after_prove: bool,
  ) -> Result<AiurShrinkOutput, String> {
    let t_outer = Instant::now();
    let t_exec = Instant::now();
    let exec_span =
      tracing::info_span!("shrink/exec", hop = self.hops).entered();
    let args = self
      .entrypoint
      .args(&verified_statement.key_digest, &verified_statement.claims_digest);
    let advice = stark_verifier::advice(
      self.program.field(),
      verified.key,
      verified.claims,
      verified.proof,
    )?;
    let prepared = stark_verifier::prepare_advice(&self.program, &advice)?;
    let record = self
      .native_execute
      .and_then(|hook| {
        (hook.0)(&self.program, &prepared, self.entrypoint.name(), args.clone())
      })
      .unwrap_or_else(|| prepared.execute(self.entrypoint.name(), args.clone()))
      .map_err(|e| {
        format!(
          "outer tiling2 Aiur verifier execution (`{}`) failed: {e}",
          self.entrypoint.name()
        )
      })?;
    if !record.output.is_empty() {
      return Err(
        "outer tiling2 Aiur verifier returned a non-unit value".into(),
      );
    }
    let public_args =
      self.plan.public_args(&record, self.entrypoint.name(), &args)?;
    let wide_claim = self.plan.public_claim(
      self.entrypoint.name(),
      &public_args,
      &record.output,
    )?;
    drop(exec_span);
    let exec_secs = t_exec.elapsed().as_secs_f64();

    let t_tracegen = Instant::now();
    let tracegen_span =
      tracing::info_span!("shrink/tracegen", hop = self.hops).entered();
    let trace =
      self.plan.generate(&record, self.entrypoint.name(), &args, false)?;
    drop(tracegen_span);
    let tracegen_secs = t_tracegen.elapsed().as_secs_f64();

    let t_pack = Instant::now();
    let pack_span =
      tracing::info_span!("shrink/pack", hop = self.hops).entered();
    let (packed_traces, packed_claims) =
      self.backend.pack_witness(&self.plan, &record, &trace, &wide_claim)?;
    drop(trace);
    drop(record);
    drop(pack_span);
    let pack_secs = t_pack.elapsed().as_secs_f64();

    let t_prove = Instant::now();
    let prove_span =
      tracing::info_span!("shrink/prove", hop = self.hops).entered();
    let (narrow_claims, proof, dims) = self.backend.prove_packed(
      packed_traces,
      packed_claims,
      drop_key_after_prove,
    )?;
    drop(prove_span);
    let prove_secs = t_prove.elapsed().as_secs_f64();
    let outer_prove_ms = t_outer.elapsed().as_secs_f64() * 1000.0;
    if shrink_phase_timers_enabled() {
      eprintln!(
        "[shrink] hop {}/{} (tiling2_outer): total={:.3}s (setup={:.3}s exec={:.3}s tracegen={:.3}s pack={:.3}s prove={:.3}s)",
        self.hops,
        self.hops,
        self.setup_secs + outer_prove_ms / 1000.0,
        self.setup_secs,
        exec_secs,
        tracegen_secs,
        pack_secs,
        prove_secs,
      );
    }

    let (proof_bytes, breakdown) = self.backend.encode_proof(&proof)?;
    let proof_len = u64::try_from(proof_bytes.len()).map_err(|err| {
      format!("outer tiling2 proof length exceeds u64: {err}")
    })?;
    let zk_randomizer_width = u16::try_from(self.backend.zk_randomizer_width())
      .map_err(|err| format!("zk_randomizer_width exceeds u16: {err}"))?;
    let min_log_degree = u16::try_from(self.backend.min_log_degree())
      .map_err(|err| format!("min_log_degree exceeds u16: {err}"))?;

    let header = AiurShrinkHeader {
      mode: self.mode,
      params: self.params,
      hops: self.hops,
      lowering: AiurLowering::LeanTiling2V1,
      zk_randomizer_width,
      min_log_degree,
      shrinker_vk_digest: self.vk_digest,
      inner_vk_digest: header_statement.key_digest,
      claim_digest: header_statement.claims_digest,
      key_policy: self.key_policy,
      proof_len,
    };
    let envelope_bytes =
      AiurShrinkEnvelope { header, proof_bytes }.to_bytes()?;

    // Fail-closed self-verification against the O(1) claim shape before
    // returning the envelope.
    let t_verify = Instant::now();
    let expected_narrow_claims = self.claim_shape.encode_claims(&args)?;
    if narrow_claims != expected_narrow_claims {
      return Err(
        "tiling2 packed narrow claims disagree with deterministic Tiling2ClaimShape"
          .into(),
      );
    }
    let (decoded_proof, active_circuits) =
      self.backend.decode_proof(&envelope_bytes[AIUR_WIDE_HEADER_LEN..])?;
    self.backend.verify_claims(&expected_narrow_claims, &decoded_proof)?;
    let verify_ms = t_verify.elapsed().as_secs_f64() * 1000.0;

    let circuit_dims = self
      .backend
      .circuit_names()
      .iter()
      .cloned()
      .zip(dims)
      .map(|(name, (h, w))| (name, h, w))
      .collect();
    let report = AiurShrinkVerifyReport::build(
      &header,
      envelope_bytes.len(),
      verify_ms,
      active_circuits,
      self.backend.num_circuits(),
      self.key_policy == AiurKeyPolicy::Pinned,
    );
    Ok(AiurShrinkOutput {
      envelope_bytes,
      report,
      breakdown,
      circuit_dims,
      hop1_ms: prev_hops_ms,
      outer_prove_ms,
      total_prove_ms: prev_hops_ms + outer_prove_ms,
    })
  }
}

/// End-to-end 1-hop `LeanTiling2V1` shrink from `Tiling2ArtifactSet`.
pub fn shrink_aiur_tiling2(
  outer: Tiling2ArtifactSet<'_>,
  root: InnerProof<'_>,
  config: &AiurProveConfig<'_>,
) -> Result<AiurShrinkOutput, String> {
  shrink_aiur_nhop_tiling2(&[], outer, root, config)
}

fn detect_wide_intermediate_entry(
  pkg: &Package,
) -> Result<&'static str, String> {
  if pkg.program.entries.iter().any(|e| e.name == FIXED_HOP_ROOT_ENTRYPOINT) {
    Ok(FIXED_HOP_ROOT_ENTRYPOINT)
  } else if pkg
    .program
    .entries
    .iter()
    .any(|e| e.name == COMPRESS_WRAP_ENTRYPOINT)
  {
    Ok(COMPRESS_WRAP_ENTRYPOINT)
  } else {
    Err(format!(
      "intermediate hop package exposes neither `{FIXED_HOP_ROOT_ENTRYPOINT}` nor `{COMPRESS_WRAP_ENTRYPOINT}`"
    ))
  }
}

fn build_wide_intermediate_wrapper(
  spec: &IntermediateHopSpec<'_>,
  hop_idx: usize,
  device: Option<i32>,
  hop_spill: Option<PathBuf>,
) -> Result<Wrapper, String> {
  let pkg = Package::decode(spec.package)?;
  let entry = detect_wide_intermediate_entry(&pkg)?;
  let mut w = if let Some(outer_fri) = spec.outer_fri {
    if spec.exporter.is_some() {
      return Err(format!(
        "hop {}: multi-arity outer_fri intermediate hop does not support WideExporter",
        hop_idx + 1
      ));
    }
    let w = Wrapper::new_with_fri_and_entry(
      pkg,
      outer_fri.commitment(),
      outer_fri.fri(),
      crate::params::OUTER_SHAPE_LIMITS,
      device,
      entry,
    )?;
    if let Some(layout) = spec.layout {
      w.validate_layout(layout)?;
    }
    w
  } else if entry != COMPRESS_WRAP_ENTRYPOINT {
    if spec.exporter.is_some() {
      return Err(format!(
        "hop {}: `{entry}` intermediate hop does not support WideExporter",
        hop_idx + 1
      ));
    }
    let w = Wrapper::new_with_entry(pkg, spec.params, device, entry)?;
    if let Some(layout) = spec.layout {
      w.validate_layout(layout)?;
    }
    w
  } else {
    build_hop1_wrapper(pkg, spec.params, spec.layout, device, spec.exporter)?
  };
  if hop_spill.is_some() {
    w = w.with_spill_dir(hop_spill)?;
  }
  Ok(w)
}

/// Derived pinned verification assets for a `1..=MAX_AIUR_HOPS`-hop
/// `LeanTiling2V1` shrinker chain across all admitted `(mode, profile)` pairs.
pub struct Tiling2ChainArtifacts {
  pub hops: u8,
  pub pins: AiurPins,
  pub entrypoint: AiurEntrypoint,
  pub claim_shape: Tiling2ClaimShape,
  pub hop_pins: Vec<HopPin>,
  /// `(mode, params, compact_outer_vk_bytes)` in [`AIUR_PROFILES`] order.
  pub outer_vks: Vec<(ShrinkMode, OuterFriParams, Vec<u8>)>,
}

impl Tiling2ChainArtifacts {
  /// Render canonical `outer-meta.json` matching `parse_tiling2_pinned_meta`
  /// and Lean `StarkShrinker.parseTiling2PinnedMeta`.
  pub fn render_pinned_meta_json(&self) -> Result<String, String> {
    let hop_pins_json: Vec<serde_json::Value> = self
      .hop_pins
      .iter()
      .map(|hp| {
        let shape_json = hp.tiling2_claim_shape.as_ref().map(|cs| {
          serde_json::json!({
            "shard_width": cs.shard_width,
            "request_template": cs.request_template,
          })
        });
        serde_json::json!({
          "vk_digest": hex_digest(&hp.vk_digest),
          "entry_call_channel": hp.entry_call_channel,
          "entry_fn_index": hp.entry_fn_index,
          "tiling2_claim_shape": shape_json,
        })
      })
      .collect();
    let doc = serde_json::json!({
      "entrypoint": self.entrypoint.name(),
      "shard_width": self.claim_shape.shard_width,
      "request_template": self.claim_shape.request_template,
      "hop_pins": hop_pins_json,
    });
    serde_json::to_string_pretty(&doc)
      .map(|s| format!("{s}\n"))
      .map_err(|e| format!("serialize tiling2 pinned metadata JSON: {e}"))
  }
}

/// Derive the `tools/formal-aiur.keys` `lean-tiling2-v1` pin lines, compact
/// outer verifying keys (`outer-*.vk`), and canonical `outer-meta.json` for a
/// `1..=MAX_AIUR_HOPS`-hop chain without proving.
pub fn derive_tiling2_chain_artifacts(
  intermediate_hops: &[IntermediateHopSpec<'_>],
  outer: Tiling2ArtifactSet<'_>,
  options: &AiurShrinkerOptions,
  device: Option<i32>,
) -> Result<Tiling2ChainArtifacts, String> {
  let hops = u8::try_from(intermediate_hops.len() + 1)
    .ok()
    .filter(|&h| (1..=MAX_AIUR_HOPS).contains(&h))
    .ok_or_else(|| {
      format!(
        "unsupported tiling2 hop count {} (expected 1..={MAX_AIUR_HOPS})",
        intermediate_hops.len() + 1
      )
    })?;
  let mut hop_pins = Vec::with_capacity(intermediate_hops.len());
  for (hop_idx, spec) in intermediate_hops.iter().enumerate() {
    if let Some(t2) = &spec.tiling2 {
      if spec.exporter.is_some() || spec.layout.is_some() {
        return Err(format!(
          "hop {}: tiling2 intermediate hop does not accept wide layout or WideExporter",
          hop_idx + 1
        ));
      }
      let layout = Tiling2Layout::parse(t2.layout_json)?;
      verify_tiling2_artifact_pin(&layout, spec.package)?;
      let fixed =
        Tiling2FixedMatrices::load(&layout, t2.fixed_bin, t2.tables_bin)?;
      let pkg = Package::decode(spec.package)?;
      let (_, _, program, _) = load_program_and_plan(pkg)?;
      let entrypoint = AiurEntrypoint::detect(&program)?;
      if !entrypoint.is_statement_root() {
        return Err(format!(
          "hop {}: tiling2 intermediate hop requires `{COMPRESS_WRAP_ENTRYPOINT}` or `{FIXED_HOP_ROOT_ENTRYPOINT}` entrypoint (got `{}`)",
          hop_idx + 1,
          entrypoint.name()
        ));
      }
      let allow_disk_defaults =
        auto_disk_defaults_for(ShrinkMode::Stark128, device);
      let hop_spill = resolve_effective_spill_dir(
        options.spill_dir.as_deref(),
        allow_disk_defaults
          && options.enforce_security_floor
          && t2.params.log_blowup >= 4,
      )?;
      let prover_cache_dir = if device.is_some() {
        resolve_effective_prover_cache_dir(
          options.prover_cache_dir.as_deref(),
          allow_disk_defaults,
        )
      } else {
        None
      };
      let backend_cfg = Tiling2OuterConfig {
        mode: ShrinkMode::Stark128,
        params: t2.params,
        lookup_group_size: t2.lookup_group_size,
        device,
        spill_dir: hop_spill,
        prover_cache_dir,
        keep_prover_key: device.is_some(),
        enforce_security_floor: options.enforce_security_floor,
        stage_1_pinning: true,
      };
      let backend = Tiling2OuterBackend::new(layout, fixed, backend_cfg)?;
      let claim_shape = backend.layout().claim_shape()?;
      let vk_bytes = backend.verifying_key_bytes()?;
      let vk_digest = *blake3::hash(&vk_bytes).as_bytes();
      hop_pins.push(HopPin::tiling2(vk_digest, claim_shape));
      drop(backend);
      #[cfg(feature = "cuda")]
      multi_stark::cuda::release_device_memory();
    } else {
      let wrapper =
        build_wide_intermediate_wrapper(spec, hop_idx, device, None)?;
      hop_pins.push(HopPin::from_wrapper(&wrapper)?);
      drop(wrapper);
      #[cfg(feature = "cuda")]
      multi_stark::cuda::release_device_memory();
    }
  }

  let outer_layout = Tiling2Layout::parse(outer.layout_json)?;
  verify_tiling2_artifact_pin(&outer_layout, outer.outer_package)?;
  let outer_pkg = Package::decode(outer.outer_package)?;
  let (_, _, outer_program, _) = load_program_and_plan(outer_pkg)?;
  let entrypoint = AiurEntrypoint::detect(&outer_program)?;
  if hops >= 2 && !entrypoint.is_statement_root() {
    return Err(format!(
      "{hops}-hop tiling2 shrinker requires `{COMPRESS_WRAP_ENTRYPOINT}` or `{FIXED_HOP_ROOT_ENTRYPOINT}` entrypoint (got `{}`)",
      entrypoint.name()
    ));
  }
  drop(outer_program);

  let mut pin_entries = Vec::with_capacity(AIUR_TILING2_PROFILES.len());
  let mut outer_vks = Vec::with_capacity(AIUR_TILING2_PROFILES.len());
  let mut outer_claim_shape: Option<Tiling2ClaimShape> = None;
  let hop1_pin = hop_pins.first().and_then(HopPin::as_hop1_pin);
  let mut cached_outer: Option<Tiling2OuterBackend> = None;
  for (mode, params) in AIUR_TILING2_PROFILES {
    if !cached_outer
      .as_ref()
      .is_some_and(|b| b.setup_compatible_with(mode, params))
    {
      drop(cached_outer.take());
      #[cfg(feature = "cuda")]
      multi_stark::cuda::release_device_memory();
      let layout = Tiling2Layout::parse(outer.layout_json)?;
      let fixed =
        Tiling2FixedMatrices::load(&layout, outer.fixed_bin, outer.tables_bin)?;
      let allow_disk_defaults = auto_disk_defaults_for(mode, device);
      let spill_dir = resolve_effective_spill_dir(
        options.spill_dir.as_deref(),
        allow_disk_defaults
          && options.enforce_security_floor
          && params.log_blowup >= 4,
      )?;
      let prover_cache_dir = resolve_effective_prover_cache_dir(
        options.prover_cache_dir.as_deref(),
        false,
      );
      let backend_cfg = Tiling2OuterConfig {
        mode,
        params,
        lookup_group_size: options.lookup_group_size,
        device,
        spill_dir,
        prover_cache_dir,
        keep_prover_key: true,
        enforce_security_floor: options.enforce_security_floor,
        stage_1_pinning: false,
      };
      cached_outer =
        Some(Tiling2OuterBackend::new(layout, fixed, backend_cfg)?);
    }
    let backend = cached_outer.as_ref().expect("cached_outer initialized");
    let claim_shape = backend.layout().claim_shape()?;
    let (entry_call_channel, entry_function_index) =
      claim_shape.entry_header_words();
    let prep_roots = backend.preprocessed_roots();
    let vk_digest = compute_aiur_shrinker_vk_digest_with_hops(
      &AiurVkPreimage {
        mode,
        params,
        hops,
        lowering: AiurLowering::LeanTiling2V1,
        key_policy: AiurKeyPolicy::Pinned,
        zk_randomizer_width: backend.zk_randomizer_width(),
        min_log_degree: backend.min_log_degree_for(params),
        entry_call_channel,
        entry_function_index,
        hop1_pin: hop1_pin.as_ref(),
        system_vk_digest: &backend.vk_digest(),
        preprocessed_roots: prep_roots.as_deref(),
      },
      &hop_pins,
      Some((entrypoint, &claim_shape)),
    )?;
    if outer_claim_shape.is_none() {
      outer_claim_shape = Some(claim_shape);
    }
    pin_entries.push(AiurPin::tiling2(mode, params, hops, vk_digest));
    outer_vks.push((mode, params, backend.verifying_key_bytes_for(params)?));
  }
  drop(cached_outer);
  #[cfg(feature = "cuda")]
  multi_stark::cuda::release_device_memory();
  let claim_shape =
    outer_claim_shape.ok_or("AIUR_PROFILES must be non-empty")?;
  Ok(Tiling2ChainArtifacts {
    hops,
    pins: AiurPins::new(pin_entries)?,
    entrypoint,
    claim_shape,
    hop_pins,
    outer_vks,
  })
}

/// End-to-end `1..=MAX_AIUR_HOPS`-hop `LeanTiling2V1` shrink:
/// 1. Executes each intermediate hop in `intermediate_hops`
///    (`0..=MAX_AIUR_HOPS - 1` hops), deriving its [`HopPin`], proving the
///    normalized `BatchProof` via streaming `prove_stage_1_streaming` with
///    optional disk spill (`--spill-dir` / `IX_SHRINK_SPILL_DIR`), and
///    immediately dropping the hop's prover key and releasing CUDA VRAM.
/// 2. Proves the final outer `LeanTiling2V1` hop (Option B 4-circuit mixed
///    compact or Option C 1-circuit `SingleCircuit`, `v6` or `v6-zk`,
///    `lookup_group_size = 3`, Rayon witness packing, optional disk spill &
///    `ProverKeyCache`) and emits a self-verified `IXSTARK6\0` v3 envelope.
pub fn shrink_aiur_nhop_tiling2(
  intermediate_hops: &[IntermediateHopSpec<'_>],
  outer: Tiling2ArtifactSet<'_>,
  root: InnerProof<'_>,
  config: &AiurProveConfig<'_>,
) -> Result<AiurShrinkOutput, String> {
  let hops = u8::try_from(intermediate_hops.len() + 1)
    .ok()
    .filter(|&h| (1..=MAX_AIUR_HOPS).contains(&h))
    .ok_or_else(|| {
      format!(
        "unsupported tiling2 hop count {} (expected 1..={MAX_AIUR_HOPS})",
        intermediate_hops.len() + 1
      )
    })?;
  config.keys.require_configuration(hops, AiurLowering::LeanTiling2V1)?;
  let root_statement = validate_inner_v6_proof(root)?;

  let t_total = Instant::now();
  let phase_timers = shrink_phase_timers_enabled();
  let mut hop_pins = Vec::with_capacity(intermediate_hops.len());
  let mut prev_hops_ms = 0.0f64;
  let mut cur_key = root.key.to_vec();
  let mut cur_claims = root.claims.to_vec();
  let mut cur_proof = root.proof.to_vec();
  let mut cur_key_digest = root_statement.key_digest;
  let mut cur_shape = stark_key::security::ShapeLimits::BINARY;

  for (hop_idx, spec) in intermediate_hops.iter().enumerate() {
    let hop_num = hop_idx + 1;
    let t_hop = Instant::now();
    if let Some(t2) = &spec.tiling2 {
      let _hop_span = tracing::info_span!(
        "shrink/hop",
        hop = hop_num,
        total_hops = hops,
        kind = "tiling2"
      )
      .entered();
      if spec.exporter.is_some() || spec.layout.is_some() {
        return Err(format!(
          "hop {hop_num}: tiling2 intermediate hop does not accept wide layout or WideExporter",
        ));
      }
      let t_setup = Instant::now();
      let setup_span =
        tracing::info_span!("shrink/setup", hop = hop_num).entered();
      let allow_disk_defaults =
        auto_disk_defaults_for(ShrinkMode::Stark128, config.device);
      let hop_spill = resolve_effective_spill_dir(
        config.options.spill_dir.as_deref(),
        allow_disk_defaults
          && config.options.enforce_security_floor
          && t2.params.log_blowup >= 4,
      )?;
      let layout = Tiling2Layout::parse(t2.layout_json)?;
      verify_tiling2_artifact_pin(&layout, spec.package)?;
      let fixed =
        Tiling2FixedMatrices::load(&layout, t2.fixed_bin, t2.tables_bin)?;
      let pkg = Package::decode(spec.package)?;
      let (_, _, program, plan) = load_program_and_plan(pkg)?;
      let entrypoint = AiurEntrypoint::detect(&program)?;
      if !entrypoint.is_statement_root() {
        return Err(format!(
          "hop {hop_num}: tiling2 intermediate hop requires `{COMPRESS_WRAP_ENTRYPOINT}` or `{FIXED_HOP_ROOT_ENTRYPOINT}` entrypoint (got `{}`)",
          entrypoint.name()
        ));
      }
      let backend_cfg = Tiling2OuterConfig {
        mode: ShrinkMode::Stark128,
        params: t2.params,
        lookup_group_size: t2.lookup_group_size,
        device: config.device,
        spill_dir: hop_spill,
        prover_cache_dir: resolve_effective_prover_cache_dir(
          config.options.prover_cache_dir.as_deref(),
          allow_disk_defaults,
        ),
        keep_prover_key: true,
        enforce_security_floor: config.options.enforce_security_floor,
        stage_1_pinning: true,
      };
      let mut backend = Tiling2OuterBackend::new(layout, fixed, backend_cfg)?;
      let claim_shape = backend.layout().claim_shape()?;
      let vk_bytes = backend.verifying_key_bytes()?;
      let vk_digest = *blake3::hash(&vk_bytes).as_bytes();
      let pin = HopPin::tiling2(vk_digest, claim_shape.clone());
      drop(setup_span);
      let setup_secs = t_setup.elapsed().as_secs_f64();

      let t_exec = Instant::now();
      let exec_span =
        tracing::info_span!("shrink/exec", hop = hop_num).entered();
      let prev_claims_digest = *blake3::hash(&cur_claims).as_bytes();
      let args = entrypoint.args(&cur_key_digest, &prev_claims_digest);
      let advice = stark_verifier::advice(
        program.field(),
        &cur_key,
        &cur_claims,
        &cur_proof,
      )?;
      let prepared = stark_verifier::prepare_advice(&program, &advice)?;
      let record = config
        .options
        .native_execute
        .and_then(|hook| {
          (hook.0)(&program, &prepared, entrypoint.name(), args.clone())
        })
        .unwrap_or_else(|| prepared.execute(entrypoint.name(), args.clone()))
        .map_err(|e| {
          format!(
            "hop {hop_num} tiling2 execution (`{}`) failed: {e}",
            entrypoint.name()
          )
        })?;
      if !record.output.is_empty() {
        return Err(format!(
          "hop {hop_num} tiling2 execution returned a non-unit value",
        ));
      }
      let public_args = plan.public_args(&record, entrypoint.name(), &args)?;
      let wide_claim =
        plan.public_claim(entrypoint.name(), &public_args, &record.output)?;
      drop(exec_span);
      let exec_secs = t_exec.elapsed().as_secs_f64();

      let t_tracegen = Instant::now();
      let tracegen_span =
        tracing::info_span!("shrink/tracegen", hop = hop_num).entered();
      let trace = plan.generate(&record, entrypoint.name(), &args, false)?;
      drop(tracegen_span);
      let tracegen_secs = t_tracegen.elapsed().as_secs_f64();

      let t_pack = Instant::now();
      let pack_span =
        tracing::info_span!("shrink/pack", hop = hop_num).entered();
      let (packed_traces, packed_claims) =
        backend.pack_witness(&plan, &record, &trace, &wide_claim)?;
      drop(trace);
      drop(record);
      let expected_narrow_claims = claim_shape.encode_claims(&args)?;
      if packed_claims != expected_narrow_claims {
        return Err(format!(
          "hop {hop_num} tiling2 packed narrow claims disagree with deterministic Tiling2ClaimShape",
        ));
      }
      drop(pack_span);
      let pack_secs = t_pack.elapsed().as_secs_f64();

      let t_prove = Instant::now();
      let prove_span =
        tracing::info_span!("shrink/prove", hop = hop_num).entered();
      let (narrow_claims, batch, _) =
        backend.prove_batch_packed(packed_traces, packed_claims, true)?;
      drop(prove_span);
      let prove_secs = t_prove.elapsed().as_secs_f64();
      let hop_secs = t_hop.elapsed().as_secs_f64();
      prev_hops_ms += hop_secs * 1000.0;
      if phase_timers {
        eprintln!(
          "[shrink] hop {hop_num}/{hops} (tiling2): total={hop_secs:.3}s (setup={setup_secs:.3}s exec={exec_secs:.3}s tracegen={tracegen_secs:.3}s pack={pack_secs:.3}s prove={prove_secs:.3}s)",
        );
      }

      cur_key_digest = vk_digest;
      cur_key = vk_bytes;
      cur_claims = stark_verifier::claims_bytes(&narrow_claims);
      cur_proof = batch.to_bytes().map_err(|e| {
        format!("hop {hop_num} tiling2 proof serialization failed: {e}")
      })?;
      cur_shape = crate::params::OUTER_SHAPE_LIMITS;
      hop_pins.push(pin);

      drop(backend);
      drop(plan);
      drop(program);
      #[cfg(feature = "cuda")]
      multi_stark::cuda::release_device_memory();
      continue;
    }

    let _hop_span = tracing::info_span!(
      "shrink/hop",
      hop = hop_num,
      total_hops = hops,
      kind = "wide"
    )
    .entered();
    let t_setup = Instant::now();
    let setup_span =
      tracing::info_span!("shrink/setup", hop = hop_num).entered();
    let hop_log_blowup =
      spec.outer_fri.map_or(spec.params.log_blowup, |f| f.log_blowup);
    let allow_disk_defaults =
      auto_disk_defaults_for(ShrinkMode::Stark128, config.device);
    let hop_spill = resolve_effective_spill_dir(
      config.options.spill_dir.as_deref(),
      allow_disk_defaults
        && config.options.enforce_security_floor
        && hop_log_blowup >= 4,
    )?;
    let wrapper =
      build_wide_intermediate_wrapper(spec, hop_idx, config.device, hop_spill)?;
    let pin = HopPin::from_wrapper(&wrapper)?;
    let input = compress_wrap::Input::from_bytes_with_shape(
      &cur_key,
      cur_key_digest,
      &cur_claims,
      &cur_proof,
      cur_shape,
    )
    .map_err(|e| format!("hop {hop_num} input decode failed: {e}"))?;
    drop(setup_span);
    let setup_secs = t_setup.elapsed().as_secs_f64();

    let t_exec = Instant::now();
    let exec_span = tracing::info_span!("shrink/exec", hop = hop_num).entered();
    let executed = wrapper
      .execute_with_hook(
        &input,
        config.options.native_execute.map(|hook| hook.0),
      )
      .map_err(|e| format!("hop {hop_num} execution failed: {e}"))?;
    let chosen_layout = match spec.layout {
      Some(l) => l.clone(),
      None => wrapper.plan_layout(&executed, 0)?,
    };
    drop(exec_span);
    let exec_secs = t_exec.elapsed().as_secs_f64();

    let t_prove = Instant::now();
    let prove_span =
      tracing::info_span!("shrink/prove", hop = hop_num).entered();
    let proven = wrapper
      .prove_normalized(executed, &chosen_layout)
      .map_err(|e| format!("hop {hop_num} proving failed: {e}"))?;
    drop(prove_span);
    let prove_secs = t_prove.elapsed().as_secs_f64();
    let hop_secs = t_hop.elapsed().as_secs_f64();
    prev_hops_ms += hop_secs * 1000.0;
    if phase_timers {
      eprintln!(
        "[shrink] hop {hop_num}/{hops} (wide): total={hop_secs:.3}s (setup={setup_secs:.3}s exec={exec_secs:.3}s prove={prove_secs:.3}s)",
      );
    }

    cur_key_digest = *blake3::hash(&proven.key).as_bytes();
    cur_key = proven.key;
    cur_claims = proven.claims;
    cur_proof = proven.proof;
    cur_shape = if spec.outer_fri.is_some() {
      crate::params::OUTER_SHAPE_LIMITS
    } else {
      stark_key::security::ShapeLimits::BINARY
    };
    hop_pins.push(pin);

    // Release intermediate hop prover key & GPU VRAM before next hop.
    drop(wrapper);
    #[cfg(feature = "cuda")]
    multi_stark::cuda::release_device_memory();
  }

  let _outer_span = tracing::info_span!(
    "shrink/hop",
    hop = hops,
    total_hops = hops,
    kind = "tiling2_outer"
  )
  .entered();
  let mut shrinker = AiurTiling2Shrinker::new(
    outer,
    (config.mode, config.params),
    &config.options,
    hop_pins,
    config.device,
    config.keys,
  )?;
  let output = if intermediate_hops.is_empty() {
    shrinker.shrink_1hop(
      InnerProof { key: &cur_key, claims: &cur_claims, proof: &cur_proof },
      true,
    )?
  } else {
    shrinker.shrink_final_hop(
      &root_statement,
      InnerProof { key: &cur_key, claims: &cur_claims, proof: &cur_proof },
      prev_hops_ms,
      true,
    )?
  };
  if phase_timers {
    eprintln!(
      "[shrink] total ({hops} hops): {:.3}s",
      t_total.elapsed().as_secs_f64(),
    );
  }
  Ok(output)
}

/// Derive `LeanTiling2V1` pinned chain artifacts lazily from on-disk hop files
/// without holding every hop's raw `fixed.bin` bytes in RAM simultaneously.
pub fn derive_tiling2_chain_artifacts_lazy(
  intermediate_hops: &[LazyIntermediateHopSpec],
  outer: &Tiling2HopFiles,
  options: &AiurShrinkerOptions,
  device: Option<i32>,
) -> Result<Tiling2ChainArtifacts, String> {
  let hops = u8::try_from(intermediate_hops.len() + 1)
    .ok()
    .filter(|&h| (1..=MAX_AIUR_HOPS).contains(&h))
    .ok_or_else(|| {
      format!(
        "unsupported tiling2 hop count {} (expected 1..={MAX_AIUR_HOPS})",
        intermediate_hops.len() + 1
      )
    })?;
  let mut hop_pins = Vec::with_capacity(intermediate_hops.len());
  for (hop_idx, spec) in intermediate_hops.iter().enumerate() {
    let hop_num = hop_idx + 1;
    match spec {
      LazyIntermediateHopSpec::Tiling2 { files, params, lookup_group_size } => {
        let prepared =
          PreparedTiling2Hop::load_from_files(files, hop_num, true)?;
        let allow_disk_defaults =
          auto_disk_defaults_for(ShrinkMode::Stark128, device);
        let hop_spill = resolve_effective_spill_dir(
          options.spill_dir.as_deref(),
          allow_disk_defaults
            && options.enforce_security_floor
            && params.log_blowup >= 4,
        )?;
        let prover_cache_dir = resolve_effective_prover_cache_dir(
          options.prover_cache_dir.as_deref(),
          false,
        );
        let backend_cfg = Tiling2OuterConfig {
          mode: ShrinkMode::Stark128,
          params: *params,
          lookup_group_size: *lookup_group_size,
          device,
          spill_dir: hop_spill,
          prover_cache_dir,
          // Key derivation drops `backend` right after extracting the VK;
          // setting `keep_prover_key: true` skips cloning `fixed_retained`
          // (which is only needed for `--dev-keys` verifier-only backends)
          // and keeps `device` active on CUDA.
          keep_prover_key: true,
          enforce_security_floor: options.enforce_security_floor,
          stage_1_pinning: true,
        };
        let backend = Tiling2OuterBackend::new(
          prepared.layout,
          prepared.fixed,
          backend_cfg,
        )?;
        let claim_shape = backend.layout().claim_shape()?;
        let vk_bytes = backend.verifying_key_bytes()?;
        let vk_digest = *blake3::hash(&vk_bytes).as_bytes();
        hop_pins.push(HopPin::tiling2(vk_digest, claim_shape));
        drop(backend);
        #[cfg(feature = "cuda")]
        multi_stark::cuda::release_device_memory();
      },
      LazyIntermediateHopSpec::Wide {
        package_path,
        expected_package_blake3,
        params,
        outer_fri,
        layout,
      } => {
        let pkg_bytes =
          read_package(package_path, expected_package_blake3.as_ref())
            .map_err(|e| format!("hop {hop_num}: {e}"))?;
        let wide_spec = IntermediateHopSpec {
          package: &pkg_bytes,
          params: *params,
          outer_fri: *outer_fri,
          layout: layout.as_ref(),
          exporter: None,
          tiling2: None,
        };
        let wrapper =
          build_wide_intermediate_wrapper(&wide_spec, hop_idx, device, None)?;
        hop_pins.push(HopPin::from_wrapper(&wrapper)?);
        drop(wrapper);
        #[cfg(feature = "cuda")]
        multi_stark::cuda::release_device_memory();
      },
    }
  }

  let outer_pkg_bytes =
    read_package(&outer.package_path, outer.expected_package_blake3.as_ref())?;
  let outer_layout_bytes =
    std::fs::read(&outer.layout_json_path).map_err(|e| {
      format!("reading {}: {e}", outer.layout_json_path.display())
    })?;
  let outer_layout = Tiling2Layout::parse(&outer_layout_bytes)?;
  verify_tiling2_artifact_pin(&outer_layout, &outer_pkg_bytes)?;
  let outer_pkg = Package::decode(&outer_pkg_bytes)?;
  drop(outer_pkg_bytes);
  let (_, _, outer_program, _) = load_program_and_plan(outer_pkg)?;
  let entrypoint = AiurEntrypoint::detect(&outer_program)?;
  if hops >= 2 && !entrypoint.is_statement_root() {
    return Err(format!(
      "{hops}-hop tiling2 shrinker requires `{COMPRESS_WRAP_ENTRYPOINT}` or `{FIXED_HOP_ROOT_ENTRYPOINT}` entrypoint (got `{}`)",
      entrypoint.name()
    ));
  }
  drop(outer_program);
  drop(outer_layout);

  let mut pin_entries = Vec::with_capacity(AIUR_TILING2_PROFILES.len());
  let mut outer_vks = Vec::with_capacity(AIUR_TILING2_PROFILES.len());
  let mut outer_claim_shape: Option<Tiling2ClaimShape> = None;
  let hop1_pin = hop_pins.first().and_then(HopPin::as_hop1_pin);
  let mut cached_outer: Option<Tiling2OuterBackend> = None;
  for (mode, params) in AIUR_TILING2_PROFILES {
    if !cached_outer
      .as_ref()
      .is_some_and(|b| b.setup_compatible_with(mode, params))
    {
      drop(cached_outer.take());
      #[cfg(feature = "cuda")]
      multi_stark::cuda::release_device_memory();
      let layout = Tiling2Layout::parse(&outer_layout_bytes)?;
      let outer_fixed_bytes =
        std::fs::read(&outer.fixed_bin_path).map_err(|e| {
          format!("reading {}: {e}", outer.fixed_bin_path.display())
        })?;
      let outer_tables_bytes = match &outer.tables_bin_path {
        Some(p) => Some(
          std::fs::read(p)
            .map_err(|e| format!("reading {}: {e}", p.display()))?,
        ),
        None => None,
      };
      let fixed = Tiling2FixedMatrices::load(
        &layout,
        &outer_fixed_bytes,
        outer_tables_bytes.as_deref(),
      )?;
      drop(outer_fixed_bytes);
      drop(outer_tables_bytes);
      let allow_disk_defaults = auto_disk_defaults_for(mode, device);
      let spill_dir = resolve_effective_spill_dir(
        options.spill_dir.as_deref(),
        allow_disk_defaults
          && options.enforce_security_floor
          && params.log_blowup >= 4,
      )?;
      let prover_cache_dir = resolve_effective_prover_cache_dir(
        options.prover_cache_dir.as_deref(),
        false,
      );
      // Key derivation drops `backend` once all setup-compatible profiles
      // have been serialized; `keep_prover_key: true` avoids cloning
      // verifier-only `fixed_retained` (~13 GiB) alongside the LDE while
      // keeping both transparent and hiding `v6-zk` CUDA `RecomputeLde` active.
      let backend_cfg = Tiling2OuterConfig {
        mode,
        params,
        lookup_group_size: options.lookup_group_size,
        device,
        spill_dir,
        prover_cache_dir,
        keep_prover_key: true,
        enforce_security_floor: options.enforce_security_floor,
        stage_1_pinning: false,
      };
      cached_outer =
        Some(Tiling2OuterBackend::new(layout, fixed, backend_cfg)?);
    }
    let backend = cached_outer.as_ref().expect("cached_outer initialized");
    let claim_shape = backend.layout().claim_shape()?;
    let (entry_call_channel, entry_function_index) =
      claim_shape.entry_header_words();
    let prep_roots = backend.preprocessed_roots();
    let vk_digest = compute_aiur_shrinker_vk_digest_with_hops(
      &AiurVkPreimage {
        mode,
        params,
        hops,
        lowering: AiurLowering::LeanTiling2V1,
        key_policy: AiurKeyPolicy::Pinned,
        zk_randomizer_width: backend.zk_randomizer_width(),
        min_log_degree: backend.min_log_degree_for(params),
        entry_call_channel,
        entry_function_index,
        hop1_pin: hop1_pin.as_ref(),
        system_vk_digest: &backend.vk_digest(),
        preprocessed_roots: prep_roots.as_deref(),
      },
      &hop_pins,
      Some((entrypoint, &claim_shape)),
    )?;
    if outer_claim_shape.is_none() {
      outer_claim_shape = Some(claim_shape);
    }
    pin_entries.push(AiurPin::tiling2(mode, params, hops, vk_digest));
    outer_vks.push((mode, params, backend.verifying_key_bytes_for(params)?));
  }
  drop(cached_outer);
  #[cfg(feature = "cuda")]
  multi_stark::cuda::release_device_memory();
  let claim_shape =
    outer_claim_shape.ok_or("AIUR_PROFILES must be non-empty")?;
  Ok(Tiling2ChainArtifacts {
    hops,
    pins: AiurPins::new(pin_entries)?,
    entrypoint,
    claim_shape,
    hop_pins,
    outer_vks,
  })
}

/// End-to-end `1..=MAX_AIUR_HOPS`-hop `LeanTiling2V1` shrink reading each hop
/// lazily from disk. When a CUDA device is configured (`config.device.is_some()`),
/// overlaps Hop `k+1`'s file read, JSON parse, and `IXTLFX01` fixed-matrix decode
/// on a background thread while Hop `k` proves on the GPU, and overlaps each
/// tiling2 hop's GPU `system_preprocessed_commit` with CPU execution & tracegen.
pub fn shrink_aiur_nhop_tiling2_lazy(
  intermediate_hops: &[LazyIntermediateHopSpec],
  outer: &Tiling2HopFiles,
  root: InnerProof<'_>,
  config: &AiurProveConfig<'_>,
) -> Result<AiurShrinkOutput, String> {
  let hops = u8::try_from(intermediate_hops.len() + 1)
    .ok()
    .filter(|&h| (1..=MAX_AIUR_HOPS).contains(&h))
    .ok_or_else(|| {
      format!(
        "unsupported tiling2 hop count {} (expected 1..={MAX_AIUR_HOPS})",
        intermediate_hops.len() + 1
      )
    })?;
  config.keys.require_configuration(hops, AiurLowering::LeanTiling2V1)?;
  config.keys.pinned_digest_for(
    config.mode,
    config.params,
    hops,
    AiurLowering::LeanTiling2V1,
  )?;
  let root_statement = validate_inner_v6_proof(root)?;

  let t_total = Instant::now();
  let phase_timers = shrink_phase_timers_enabled();
  let overlap_gpu = config.device.is_some();

  let spawn_tiling2_prefetch = |target_idx: usize| -> Option<
    std::thread::JoinHandle<Result<PreparedTiling2Hop, String>>,
  > {
    if !overlap_gpu {
      return None;
    }
    let hop_num = target_idx + 1;
    if target_idx < intermediate_hops.len() {
      match &intermediate_hops[target_idx] {
        LazyIntermediateHopSpec::Tiling2 { files, .. } => {
          let files = files.clone();
          Some(std::thread::spawn(move || {
            PreparedTiling2Hop::load_from_files(&files, hop_num, true)
          }))
        },
        LazyIntermediateHopSpec::Wide { .. } => None,
      }
    } else if target_idx == intermediate_hops.len() {
      let files = outer.clone();
      let require_sr = hops >= 2;
      Some(std::thread::spawn(move || {
        PreparedTiling2Hop::load_from_files(&files, hop_num, require_sr)
      }))
    } else {
      None
    }
  };

  let mut prefetched_idx: Option<usize> = None;
  let mut prefetched_handle: Option<
    std::thread::JoinHandle<Result<PreparedTiling2Hop, String>>,
  > = None;

  // If Hop 1 is wide and Hop 2 is tiling2/outer, begin decoding Hop 2 in the
  // background immediately so it finishes while Hop 1 executes and proves.
  if intermediate_hops
    .first()
    .is_some_and(|h| matches!(h, LazyIntermediateHopSpec::Wide { .. }))
    && let Some(h) = spawn_tiling2_prefetch(1)
  {
    prefetched_idx = Some(1);
    prefetched_handle = Some(h);
  }

  let mut hop_pins = Vec::with_capacity(intermediate_hops.len());
  let mut prev_hops_ms = 0.0f64;
  let mut cur_key = root.key.to_vec();
  let mut cur_claims = root.claims.to_vec();
  let mut cur_proof = root.proof.to_vec();
  let mut cur_key_digest = root_statement.key_digest;
  let mut cur_shape = stark_key::security::ShapeLimits::BINARY;

  for (hop_idx, spec) in intermediate_hops.iter().enumerate() {
    let hop_num = hop_idx + 1;
    let t_hop = Instant::now();
    match spec {
      LazyIntermediateHopSpec::Tiling2 { files, params, lookup_group_size } => {
        let _hop_span = tracing::info_span!(
          "shrink/hop",
          hop = hop_num,
          total_hops = hops,
          kind = "tiling2"
        )
        .entered();
        let t_setup = Instant::now();
        let setup_span =
          tracing::info_span!("shrink/setup", hop = hop_num).entered();
        let prepared = if prefetched_idx == Some(hop_idx) {
          prefetched_idx = None;
          prefetched_handle
            .take()
            .expect("prefetched handle present")
            .join()
            .map_err(|p| {
            thread_panic_msg(
              &format!("hop {hop_num}: prefetch thread panicked"),
              p.as_ref(),
            )
          })??
        } else {
          PreparedTiling2Hop::load_from_files(files, hop_num, true)?
        };
        // Kick off Hop `k+1` background load/decode while this hop runs.
        if prefetched_handle.is_none()
          && let Some(h) = spawn_tiling2_prefetch(hop_idx + 1)
        {
          prefetched_idx = Some(hop_idx + 1);
          prefetched_handle = Some(h);
        }

        let allow_disk_defaults =
          auto_disk_defaults_for(ShrinkMode::Stark128, config.device);
        let hop_spill = resolve_effective_spill_dir(
          config.options.spill_dir.as_deref(),
          allow_disk_defaults
            && config.options.enforce_security_floor
            && params.log_blowup >= 4,
        )?;
        let backend_cfg = Tiling2OuterConfig {
          mode: ShrinkMode::Stark128,
          params: *params,
          lookup_group_size: *lookup_group_size,
          device: config.device,
          spill_dir: hop_spill,
          prover_cache_dir: resolve_effective_prover_cache_dir(
            config.options.prover_cache_dir.as_deref(),
            allow_disk_defaults,
          ),
          keep_prover_key: true,
          enforce_security_floor: config.options.enforce_security_floor,
          stage_1_pinning: true,
        };
        let PreparedTiling2Hop { layout, fixed, program, plan, entrypoint } =
          prepared;
        let prev_claims_digest = *blake3::hash(&cur_claims).as_bytes();
        let exec_label = format!("hop {hop_num} tiling2 execution");

        // Overlap GPU `system_preprocessed_commit` (main thread) with CPU
        // execution + tracegen (scoped worker thread) when CUDA is enabled.
        let (mut backend, witness) = if overlap_gpu {
          let (backend_res, witness_res) = std::thread::scope(|scope| {
            let exec_handle = scope.spawn(|| {
              execute_and_generate_tiling2_witness(
                &program,
                &plan,
                entrypoint,
                config.options.native_execute,
                hop_num,
                &exec_label,
                &cur_key_digest,
                &prev_claims_digest,
                &cur_key,
                &cur_claims,
                &cur_proof,
              )
            });
            let backend_res =
              Tiling2OuterBackend::new(layout, fixed, backend_cfg);
            let witness_res = exec_handle.join().map_err(|p| {
              thread_panic_msg(
                &format!("hop {hop_num}: exec thread panicked"),
                p.as_ref(),
              )
            });
            (backend_res, witness_res)
          });
          (backend_res?, witness_res??)
        } else {
          let backend = Tiling2OuterBackend::new(layout, fixed, backend_cfg)?;
          let witness = execute_and_generate_tiling2_witness(
            &program,
            &plan,
            entrypoint,
            config.options.native_execute,
            hop_num,
            &exec_label,
            &cur_key_digest,
            &prev_claims_digest,
            &cur_key,
            &cur_claims,
            &cur_proof,
          )?;
          (backend, witness)
        };
        let claim_shape = backend.layout().claim_shape()?;
        let vk_bytes = backend.verifying_key_bytes()?;
        let vk_digest = *blake3::hash(&vk_bytes).as_bytes();
        let pin = HopPin::tiling2(vk_digest, claim_shape.clone());
        drop(setup_span);
        let setup_exec_secs = t_setup.elapsed().as_secs_f64();

        let t_pack = Instant::now();
        let pack_span =
          tracing::info_span!("shrink/pack", hop = hop_num).entered();
        let (packed_traces, packed_claims) = backend.pack_witness(
          &plan,
          &witness.record,
          &witness.trace,
          &witness.wide_claim,
        )?;
        let expected_narrow_claims =
          claim_shape.encode_claims(&witness.args)?;
        drop(witness.trace);
        drop(witness.record);
        if packed_claims != expected_narrow_claims {
          return Err(format!(
            "hop {hop_num} tiling2 packed narrow claims disagree with deterministic Tiling2ClaimShape",
          ));
        }
        drop(pack_span);
        let pack_secs = t_pack.elapsed().as_secs_f64();

        let t_prove = Instant::now();
        let prove_span =
          tracing::info_span!("shrink/prove", hop = hop_num).entered();
        let (narrow_claims, batch, _) =
          backend.prove_batch_packed(packed_traces, packed_claims, true)?;
        drop(prove_span);
        let prove_secs = t_prove.elapsed().as_secs_f64();
        let hop_secs = t_hop.elapsed().as_secs_f64();
        prev_hops_ms += hop_secs * 1000.0;
        if phase_timers {
          eprintln!(
            "[shrink] hop {hop_num}/{hops} (tiling2): total={hop_secs:.3}s (setup+exec+tg={setup_exec_secs:.3}s [exec={:.3}s tg={:.3}s] pack={pack_secs:.3}s prove={prove_secs:.3}s)",
            witness.exec_secs, witness.tracegen_secs,
          );
        }

        cur_key_digest = vk_digest;
        cur_key = vk_bytes;
        cur_claims = stark_verifier::claims_bytes(&narrow_claims);
        cur_proof = batch.to_bytes().map_err(|e| {
          format!("hop {hop_num} tiling2 proof serialization failed: {e}")
        })?;
        cur_shape = crate::params::OUTER_SHAPE_LIMITS;
        hop_pins.push(pin);

        drop(backend);
        drop(plan);
        drop(program);
        #[cfg(feature = "cuda")]
        multi_stark::cuda::release_device_memory();
      },
      LazyIntermediateHopSpec::Wide {
        package_path,
        expected_package_blake3,
        params,
        outer_fri,
        layout,
      } => {
        let _hop_span = tracing::info_span!(
          "shrink/hop",
          hop = hop_num,
          total_hops = hops,
          kind = "wide"
        )
        .entered();
        let t_setup = Instant::now();
        let setup_span =
          tracing::info_span!("shrink/setup", hop = hop_num).entered();
        if prefetched_handle.is_none()
          && let Some(h) = spawn_tiling2_prefetch(hop_idx + 1)
        {
          prefetched_idx = Some(hop_idx + 1);
          prefetched_handle = Some(h);
        }
        let pkg_bytes =
          read_package(package_path, expected_package_blake3.as_ref())
            .map_err(|e| format!("hop {hop_num}: {e}"))?;
        let wide_spec = IntermediateHopSpec {
          package: &pkg_bytes,
          params: *params,
          outer_fri: *outer_fri,
          layout: layout.as_ref(),
          exporter: None,
          tiling2: None,
        };
        let hop_log_blowup =
          outer_fri.map_or(params.log_blowup, |f| f.log_blowup);
        let allow_disk_defaults =
          auto_disk_defaults_for(ShrinkMode::Stark128, config.device);
        let hop_spill = resolve_effective_spill_dir(
          config.options.spill_dir.as_deref(),
          allow_disk_defaults
            && config.options.enforce_security_floor
            && hop_log_blowup >= 4,
        )?;
        let wrapper = build_wide_intermediate_wrapper(
          &wide_spec,
          hop_idx,
          config.device,
          hop_spill,
        )?;
        drop(pkg_bytes);
        let pin = HopPin::from_wrapper(&wrapper)?;
        let input = compress_wrap::Input::from_bytes_with_shape(
          &cur_key,
          cur_key_digest,
          &cur_claims,
          &cur_proof,
          cur_shape,
        )
        .map_err(|e| format!("hop {hop_num} input decode failed: {e}"))?;
        drop(setup_span);
        let setup_secs = t_setup.elapsed().as_secs_f64();

        let t_exec = Instant::now();
        let exec_span =
          tracing::info_span!("shrink/exec", hop = hop_num).entered();
        let executed = wrapper
          .execute_with_hook(
            &input,
            config.options.native_execute.map(|hook| hook.0),
          )
          .map_err(|e| format!("hop {hop_num} execution failed: {e}"))?;
        let chosen_layout = match layout {
          Some(l) => l.clone(),
          None => wrapper.plan_layout(&executed, 0)?,
        };
        drop(exec_span);
        let exec_secs = t_exec.elapsed().as_secs_f64();

        let t_prove = Instant::now();
        let prove_span =
          tracing::info_span!("shrink/prove", hop = hop_num).entered();
        let proven = wrapper
          .prove_normalized(executed, &chosen_layout)
          .map_err(|e| format!("hop {hop_num} proving failed: {e}"))?;
        drop(prove_span);
        let prove_secs = t_prove.elapsed().as_secs_f64();
        let hop_secs = t_hop.elapsed().as_secs_f64();
        prev_hops_ms += hop_secs * 1000.0;
        if phase_timers {
          eprintln!(
            "[shrink] hop {hop_num}/{hops} (wide): total={hop_secs:.3}s (setup={setup_secs:.3}s exec={exec_secs:.3}s prove={prove_secs:.3}s)",
          );
        }

        cur_key_digest = *blake3::hash(&proven.key).as_bytes();
        cur_key = proven.key;
        cur_claims = proven.claims;
        cur_proof = proven.proof;
        cur_shape = if outer_fri.is_some() {
          crate::params::OUTER_SHAPE_LIMITS
        } else {
          stark_key::security::ShapeLimits::BINARY
        };
        hop_pins.push(pin);

        drop(wrapper);
        #[cfg(feature = "cuda")]
        multi_stark::cuda::release_device_memory();
      },
    }
  }

  let outer_idx = intermediate_hops.len();
  let _outer_span = tracing::info_span!(
    "shrink/hop",
    hop = hops,
    total_hops = hops,
    kind = "tiling2_outer"
  )
  .entered();
  let t_outer = Instant::now();
  let prepared = if prefetched_idx == Some(outer_idx) {
    prefetched_handle
      .take()
      .expect("prefetched outer handle present")
      .join()
      .map_err(|p| {
      thread_panic_msg("outer tiling2: prefetch thread panicked", p.as_ref())
    })??
  } else {
    PreparedTiling2Hop::load_from_files(outer, usize::from(hops), hops >= 2)?
  };

  for (i, pin) in hop_pins.iter().enumerate() {
    pin.validate().map_err(|e| format!("hop_pins[{i}]: {e}"))?;
  }
  let prev_hop =
    InnerProof { key: &cur_key, claims: &cur_claims, proof: &cur_proof };
  let verified_statement = validate_inner_v6_proof_with_shape(
    prev_hop,
    crate::params::OUTER_SHAPE_LIMITS,
  )?;
  let header_statement = if intermediate_hops.is_empty() {
    verified_statement.clone()
  } else {
    let expected = chain_hop_statements_checked(
      &hop_pins,
      root_statement.key_digest,
      root_statement.claims_digest,
    )?;
    if verified_statement.key_digest != expected.key_digest {
      return Err(
        "predecessor hop verifying key digest does not match final HopPin"
          .into(),
      );
    }
    if verified_statement.claims_digest != expected.claims_digest {
      return Err(
        "predecessor hop claims digest does not match deterministic multi-hop root binding"
          .into(),
      );
    }
    root_statement
  };

  let allow_disk_defaults = auto_disk_defaults_for(config.mode, config.device);
  let spill_dir = resolve_effective_spill_dir(
    config.options.spill_dir.as_deref(),
    allow_disk_defaults
      && config.options.enforce_security_floor
      && config.params.log_blowup >= 4,
  )?;
  let backend_cfg = Tiling2OuterConfig {
    mode: config.mode,
    params: config.params,
    lookup_group_size: config.options.lookup_group_size,
    device: config.device,
    spill_dir,
    prover_cache_dir: resolve_effective_prover_cache_dir(
      config.options.prover_cache_dir.as_deref(),
      allow_disk_defaults,
    ),
    keep_prover_key: true,
    enforce_security_floor: config.options.enforce_security_floor,
    stage_1_pinning: false,
  };
  let PreparedTiling2Hop { layout, fixed, program, plan, entrypoint } =
    prepared;

  let (mut backend, witness) = if overlap_gpu {
    let (backend_res, witness_res) = std::thread::scope(|scope| {
      let exec_handle = scope.spawn(|| {
        execute_and_generate_tiling2_witness(
          &program,
          &plan,
          entrypoint,
          config.options.native_execute,
          usize::from(hops),
          "outer tiling2 Aiur verifier execution",
          &verified_statement.key_digest,
          &verified_statement.claims_digest,
          prev_hop.key,
          prev_hop.claims,
          prev_hop.proof,
        )
      });
      let backend_res = Tiling2OuterBackend::new(layout, fixed, backend_cfg);
      let witness_res = exec_handle.join().map_err(|p| {
        thread_panic_msg("outer tiling2: exec thread panicked", p.as_ref())
      });
      (backend_res, witness_res)
    });
    (backend_res?, witness_res??)
  } else {
    let backend = Tiling2OuterBackend::new(layout, fixed, backend_cfg)?;
    let witness = execute_and_generate_tiling2_witness(
      &program,
      &plan,
      entrypoint,
      config.options.native_execute,
      usize::from(hops),
      "outer tiling2 Aiur verifier execution",
      &verified_statement.key_digest,
      &verified_statement.claims_digest,
      prev_hop.key,
      prev_hop.claims,
      prev_hop.proof,
    )?;
    (backend, witness)
  };
  let setup_exec_secs = t_outer.elapsed().as_secs_f64();

  let claim_shape = backend.layout().claim_shape()?;
  let (entry_call_channel, entry_function_index) =
    claim_shape.entry_header_words();
  let prep_roots = backend.preprocessed_roots();
  let key_policy = config.keys.policy();
  let hop1_pin = hop_pins.first().and_then(HopPin::as_hop1_pin);
  let vk_digest = compute_aiur_shrinker_vk_digest_with_hops(
    &AiurVkPreimage {
      mode: config.mode,
      params: config.params,
      hops,
      lowering: AiurLowering::LeanTiling2V1,
      key_policy,
      zk_randomizer_width: backend.zk_randomizer_width(),
      min_log_degree: backend.min_log_degree(),
      entry_call_channel,
      entry_function_index,
      hop1_pin: hop1_pin.as_ref(),
      system_vk_digest: &backend.vk_digest(),
      preprocessed_roots: prep_roots.as_deref(),
    },
    &hop_pins,
    Some((entrypoint, &claim_shape)),
  )?;
  config.keys.check_derived_for(
    config.mode,
    config.params,
    hops,
    AiurLowering::LeanTiling2V1,
    &vk_digest,
  )?;

  let t_pack = Instant::now();
  let pack_span = tracing::info_span!("shrink/pack", hop = hops).entered();
  let (packed_traces, packed_claims) = backend.pack_witness(
    &plan,
    &witness.record,
    &witness.trace,
    &witness.wide_claim,
  )?;
  drop(witness.trace);
  drop(witness.record);
  drop(pack_span);
  let pack_secs = t_pack.elapsed().as_secs_f64();

  let t_prove = Instant::now();
  let prove_span = tracing::info_span!("shrink/prove", hop = hops).entered();
  let (narrow_claims, proof, dims) =
    backend.prove_packed(packed_traces, packed_claims, true)?;
  drop(prove_span);
  let prove_secs = t_prove.elapsed().as_secs_f64();
  let outer_prove_ms = t_outer.elapsed().as_secs_f64() * 1000.0;
  if phase_timers {
    eprintln!(
      "[shrink] hop {hops}/{hops} (tiling2_outer): total={:.3}s (setup+exec+tg={setup_exec_secs:.3}s [exec={:.3}s tg={:.3}s] pack={pack_secs:.3}s prove={prove_secs:.3}s)",
      outer_prove_ms / 1000.0,
      witness.exec_secs,
      witness.tracegen_secs,
    );
  }

  let (proof_bytes, breakdown) = backend.encode_proof(&proof)?;
  let proof_len = u64::try_from(proof_bytes.len())
    .map_err(|err| format!("outer tiling2 proof length exceeds u64: {err}"))?;
  let zk_randomizer_width = u16::try_from(backend.zk_randomizer_width())
    .map_err(|err| format!("zk_randomizer_width exceeds u16: {err}"))?;
  let min_log_degree = u16::try_from(backend.min_log_degree())
    .map_err(|err| format!("min_log_degree exceeds u16: {err}"))?;

  let header = AiurShrinkHeader {
    mode: config.mode,
    params: config.params,
    hops,
    lowering: AiurLowering::LeanTiling2V1,
    zk_randomizer_width,
    min_log_degree,
    shrinker_vk_digest: vk_digest,
    inner_vk_digest: header_statement.key_digest,
    claim_digest: header_statement.claims_digest,
    key_policy,
    proof_len,
  };
  let envelope_bytes = AiurShrinkEnvelope { header, proof_bytes }.to_bytes()?;

  let t_verify = Instant::now();
  let expected_narrow_claims = claim_shape.encode_claims(&witness.args)?;
  if narrow_claims != expected_narrow_claims {
    return Err(
      "tiling2 packed narrow claims disagree with deterministic Tiling2ClaimShape"
        .into(),
    );
  }
  let (decoded_proof, active_circuits) =
    backend.decode_proof(&envelope_bytes[AIUR_WIDE_HEADER_LEN..])?;
  backend.verify_claims(&expected_narrow_claims, &decoded_proof)?;
  let verify_ms = t_verify.elapsed().as_secs_f64() * 1000.0;

  let circuit_dims = backend
    .circuit_names()
    .iter()
    .cloned()
    .zip(dims)
    .map(|(name, (h, w))| (name, h, w))
    .collect();
  let report = AiurShrinkVerifyReport::build(
    &header,
    envelope_bytes.len(),
    verify_ms,
    active_circuits,
    backend.num_circuits(),
    key_policy == AiurKeyPolicy::Pinned,
  );
  if phase_timers {
    eprintln!(
      "[shrink] total ({hops} hops): {:.3}s",
      t_total.elapsed().as_secs_f64(),
    );
  }
  Ok(AiurShrinkOutput {
    envelope_bytes,
    report,
    breakdown,
    circuit_dims,
    hop1_ms: prev_hops_ms,
    outer_prove_ms,
    total_prove_ms: prev_hops_ms + outer_prove_ms,
  })
}

enum Tiling2VerifierCore {
  PinnedVk(Box<Tiling2PinnedVkVerifier>),
  FullBackend {
    backend: Box<Tiling2OuterBackend>,
    claim_shape: Tiling2ClaimShape,
  },
}

/// Fail-closed CPU verifier for `AiurLowering::LeanTiling2V1` envelopes across
/// `1..=4` hops.
///
/// Prefer [`Self::from_pinned_vk`] at verify time: it loads only the compact
/// pinned outer VK (`try_to_bytes` / `try_to_bytes_zk`) without rebuilding
/// `2^23`-row fixed-trace LDEs or Merkle trees, and emits `OuterProofInputs`
/// with empty `fixed_bytes` so Lean `BatchVerifier.checkOuter` executes the
/// pinned-VK structural key check (`OuterCompact.outerKeyChecksPinnedVk`,
/// Decision #7).
pub struct AiurTiling2Verifier {
  core: Tiling2VerifierCore,
  entrypoint: AiurEntrypoint,
  mode: ShrinkMode,
  params: OuterFriParams,
  hops: u8,
  hop_pins: Vec<HopPin>,
  key_policy: AiurKeyPolicy,
  vk_digest: [u8; 32],
}

impl AiurTiling2Verifier {
  /// Fast, zero-LDE verifier from compact pinned outer VK bytes and
  /// [`Tiling2ClaimShape`].
  pub fn from_pinned_vk(
    pinned: Tiling2PinnedVkArtifact<'_>,
    (mode, params): (ShrinkMode, OuterFriParams),
    hop_pins: Vec<HopPin>,
    key_policy: AiurKeyPolicy,
    enforce_security_floor: bool,
  ) -> Result<Self, String> {
    let hops = u8::try_from(hop_pins.len() + 1)
      .ok()
      .filter(|&h| (1..=MAX_AIUR_HOPS).contains(&h))
      .ok_or_else(|| {
        format!(
          "invalid tiling2 verifier hop count {} (expected 1..={MAX_AIUR_HOPS})",
          hop_pins.len() + 1
        )
      })?;
    pinned
      .claim_shape
      .validate()
      .map_err(|e| format!("pinned outer claim_shape invalid: {e}"))?;
    for (i, pin) in hop_pins.iter().enumerate() {
      pin.validate().map_err(|e| format!("hop_pins[{i}]: {e}"))?;
    }
    if hops >= 2 && !pinned.entrypoint.is_statement_root() {
      return Err(format!(
        "{hops}-hop tiling2 verifier requires statement-root entrypoint (got `{}`)",
        pinned.entrypoint.name()
      ));
    }
    let verifier = Tiling2PinnedVkVerifier::from_vk_bytes(
      mode,
      params,
      pinned.vk_bytes.to_vec(),
      pinned.claim_shape.clone(),
      enforce_security_floor,
    )?;
    let (entry_call_channel, entry_function_index) =
      pinned.claim_shape.entry_header_words();
    let prep_roots = verifier.preprocessed_roots();
    let hop1_pin = hop_pins.first().and_then(HopPin::as_hop1_pin);
    let vk_digest = compute_aiur_shrinker_vk_digest_with_hops(
      &AiurVkPreimage {
        mode,
        params,
        hops,
        lowering: AiurLowering::LeanTiling2V1,
        key_policy,
        zk_randomizer_width: verifier.zk_randomizer_width(),
        min_log_degree: verifier.min_log_degree(),
        entry_call_channel,
        entry_function_index,
        hop1_pin: hop1_pin.as_ref(),
        system_vk_digest: &verifier.system_vk_digest(),
        preprocessed_roots: prep_roots.as_deref(),
      },
      &hop_pins,
      Some((pinned.entrypoint, pinned.claim_shape)),
    )?;
    Ok(Self {
      core: Tiling2VerifierCore::PinnedVk(Box::new(verifier)),
      entrypoint: pinned.entrypoint,
      mode,
      params,
      hops,
      hop_pins,
      key_policy,
      vk_digest,
    })
  }

  /// Full-artifact verifier that parses `LAYOUT.json` and `FIXED.bin` (useful
  /// for small CPU tests or offline fixed-root audits).
  pub fn from_artifacts(
    artifacts: Tiling2ArtifactSet<'_>,
    (mode, params): (ShrinkMode, OuterFriParams),
    options: &AiurShrinkerOptions,
    hop_pins: Vec<HopPin>,
    key_policy: AiurKeyPolicy,
  ) -> Result<Self, String> {
    let hops = u8::try_from(hop_pins.len() + 1)
      .ok()
      .filter(|&h| (1..=MAX_AIUR_HOPS).contains(&h))
      .ok_or_else(|| {
        format!(
          "invalid tiling2 verifier hop count {} (expected 1..={MAX_AIUR_HOPS})",
          hop_pins.len() + 1
        )
      })?;
    for (i, pin) in hop_pins.iter().enumerate() {
      pin.validate().map_err(|e| format!("hop_pins[{i}]: {e}"))?;
    }
    let layout = Tiling2Layout::parse(artifacts.layout_json)?;
    verify_tiling2_artifact_pin(&layout, artifacts.outer_package)?;
    let fixed = Tiling2FixedMatrices::load(
      &layout,
      artifacts.fixed_bin,
      artifacts.tables_bin,
    )?;
    let package = Package::decode(artifacts.outer_package)?;
    let (_, _, program, _) = load_program_and_plan(package)?;
    let entrypoint = AiurEntrypoint::detect(&program)?;
    if hops >= 2 && !entrypoint.is_statement_root() {
      return Err(format!(
        "{hops}-hop tiling2 verifier requires statement-root entrypoint (got `{}`)",
        entrypoint.name()
      ));
    }
    let backend = Tiling2OuterBackend::new(
      layout,
      fixed,
      Tiling2OuterConfig {
        mode,
        params,
        lookup_group_size: options.lookup_group_size,
        device: None,
        spill_dir: None,
        prover_cache_dir: None,
        keep_prover_key: false,
        enforce_security_floor: options.enforce_security_floor,
        stage_1_pinning: false,
      },
    )?;
    let claim_shape = backend.layout().claim_shape()?;
    let (entry_call_channel, entry_function_index) =
      claim_shape.entry_header_words();
    let prep_roots = backend.preprocessed_roots();
    let hop1_pin = hop_pins.first().and_then(HopPin::as_hop1_pin);
    let vk_digest = compute_aiur_shrinker_vk_digest_with_hops(
      &AiurVkPreimage {
        mode,
        params,
        hops,
        lowering: AiurLowering::LeanTiling2V1,
        key_policy,
        zk_randomizer_width: backend.zk_randomizer_width(),
        min_log_degree: backend.min_log_degree(),
        entry_call_channel,
        entry_function_index,
        hop1_pin: hop1_pin.as_ref(),
        system_vk_digest: &backend.vk_digest(),
        preprocessed_roots: prep_roots.as_deref(),
      },
      &hop_pins,
      Some((entrypoint, &claim_shape)),
    )?;
    Ok(Self {
      core: Tiling2VerifierCore::FullBackend {
        backend: Box::new(backend),
        claim_shape,
      },
      entrypoint,
      mode,
      params,
      hops,
      hop_pins,
      key_policy,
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

  pub fn verify_with_inputs(
    &self,
    envelope_bytes: &[u8],
    expected_inner_vk_digest: &[u8; 32],
    expected_claim_digest: &[u8; 32],
  ) -> Result<(AiurShrinkVerifyReport, OuterProofInputs), String> {
    let t0 = Instant::now();
    let envelope = AiurShrinkEnvelope::from_bytes(envelope_bytes)?;
    let h = &envelope.header;
    let (verifier_rw, verifier_mld) = match &self.core {
      Tiling2VerifierCore::PinnedVk(v) => {
        (v.zk_randomizer_width(), v.min_log_degree())
      },
      Tiling2VerifierCore::FullBackend { backend, .. } => {
        (backend.zk_randomizer_width(), backend.min_log_degree())
      },
    };
    let expected_rw = u16::try_from(verifier_rw)
      .map_err(|e| format!("verifier zk_randomizer_width exceeds u16: {e}"))?;
    let expected_mld = u16::try_from(verifier_mld)
      .map_err(|e| format!("verifier min_log_degree exceeds u16: {e}"))?;
    check_header_against(
      h,
      &ExpectedHeader {
        mode: self.mode,
        params: self.params,
        hops: self.hops,
        lowering: AiurLowering::LeanTiling2V1,
        key_policy: self.key_policy,
        zk_randomizer_width: expected_rw,
        min_log_degree: expected_mld,
        shrinker_vk_digest: &self.vk_digest,
        inner_vk_digest: expected_inner_vk_digest,
        claim_digest: expected_claim_digest,
      },
    )?;
    let verified = chain_hop_statements_checked(
      &self.hop_pins,
      h.inner_vk_digest,
      h.claim_digest,
    )?;
    let args =
      self.entrypoint.args(&verified.key_digest, &verified.claims_digest);

    let (
      narrow_claims,
      active_circuits,
      total_circuits,
      key_bytes,
      fixed_bytes,
    ) = match &self.core {
      Tiling2VerifierCore::PinnedVk(v) => {
        let (claims, active) =
          v.verify_compact_proof(&args, &envelope.proof_bytes)?;
        (claims, active, v.num_circuits(), v.vk_bytes().to_vec(), Vec::new())
      },
      Tiling2VerifierCore::FullBackend { backend, claim_shape } => {
        let claims = claim_shape.encode_claims(&args)?;
        let (proof, active) = backend.decode_proof(&envelope.proof_bytes)?;
        backend.verify_claims(&claims, &proof)?;
        let kb = backend.verifying_key_bytes()?;
        let fb =
          fixed_trace_bytes(backend.num_circuits(), backend.fixed_traces())?;
        (claims, active, backend.num_circuits(), kb, fb)
      },
    };
    let verify_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let report = AiurShrinkVerifyReport::build(
      h,
      envelope_bytes.len(),
      verify_ms,
      active_circuits,
      total_circuits,
      false,
    );
    let inputs = OuterProofInputs {
      zk: self.mode.is_zk(),
      profile: aiur_profile_name(self.params).unwrap_or("").to_owned(),
      key_bytes,
      claims_bytes: stark_verifier::claims_bytes(&narrow_claims),
      proof_bytes: envelope.proof_bytes,
      fixed_bytes,
    };
    Ok((report, inputs))
  }
}

/// Verify a `LeanTiling2V1` envelope directly from compact pinned outer VK
/// bytes (`Tiling2PinnedVkArtifact`, zero fixed-trace LDE rebuild), gated by
/// [`AiurKeys`].
///
/// With [`AiurKeys::Pinned`], rejects `AiurKeyPolicy::Development` (`--dev-keys`)
/// envelopes, requires a pinnable configuration (`1..=MAX_AIUR_HOPS lean-tiling2-v1`), checks
/// both the envelope header and derived `shrinker_vk_digest` against
/// `tools/formal-aiur.keys`, and sets `report.pin_verified = true`.
/// With [`AiurKeys::Development`], skips pin lookup and sets
/// `report.pin_verified = false`.
pub fn verify_aiur_tiling2_pinned(
  pinned: Tiling2PinnedVkArtifact<'_>,
  hop_pins: &[HopPin],
  envelope_bytes: &[u8],
  expected_mode: Option<ShrinkMode>,
  expected: &Statement,
  enforce_security_floor: bool,
  keys: AiurKeys<'_>,
) -> Result<AiurShrinkVerifyReport, String> {
  verify_aiur_tiling2_pinned_inputs(
    pinned,
    hop_pins,
    envelope_bytes,
    expected_mode,
    expected,
    enforce_security_floor,
    keys,
  )
  .map(|(report, _)| report)
}

/// [`verify_aiur_tiling2_pinned`], also returning [`OuterProofInputs`] (with
/// empty `fixed_bytes` for Lean Decision #7 pinned-VK structural checking).
pub fn verify_aiur_tiling2_pinned_inputs(
  pinned: Tiling2PinnedVkArtifact<'_>,
  hop_pins: &[HopPin],
  envelope_bytes: &[u8],
  expected_mode: Option<ShrinkMode>,
  expected: &Statement,
  enforce_security_floor: bool,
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
  if header.lowering != AiurLowering::LeanTiling2V1 {
    return Err(format!(
      "verify_aiur_tiling2_pinned expects lean-tiling2-v1 envelope (got {})",
      header.lowering.as_str()
    ));
  }
  let (mode, params) = admitted_aiur_profile(&header, &AIUR_ALL_PROFILES)?;
  keys.admit_header(&header)?;
  let verifier_policy = match keys {
    AiurKeys::Pinned(_) => AiurKeyPolicy::Pinned,
    AiurKeys::Development => header.key_policy,
  };
  let verifier = AiurTiling2Verifier::from_pinned_vk(
    pinned,
    (mode, params),
    hop_pins.to_vec(),
    verifier_policy,
    enforce_security_floor,
  )?;
  keys.check_derived_for(
    mode,
    params,
    verifier.hops(),
    AiurLowering::LeanTiling2V1,
    verifier.vk_digest(),
  )?;
  let (mut report, inputs) = verifier.verify_with_inputs(
    envelope_bytes,
    &expected.key_digest,
    &expected.claims_digest,
  )?;
  report.pin_verified = matches!(keys, AiurKeys::Pinned(_));
  Ok((report, inputs))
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
        zk_randomizer_width: header.zk_randomizer_width,
        min_log_degree: header.min_log_degree,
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
        .map(|&(mode, params)| {
          AiurPin::compiled_1hop(
            mode,
            params,
            synthetic_key(mode, params, AiurKeyPolicy::Pinned, &system),
          )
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

    // 1..=MAX_AIUR_HOPS lean-tiling2-v1 lines parse cleanly alongside 1-hop compiled-trace-v1.
    let mut mixed_text = lines.clone();
    for hops in 1..=MAX_AIUR_HOPS {
      let d_v6 = [0x80 + hops; 32];
      let d_zk = [0x90 + hops; 32];
      mixed_text.push_str(&format!(
        "shrinker stark fast {hops} lean-tiling2-v1 {}\nshrinker stark-zk fast {hops} lean-tiling2-v1 {}\n",
        hex_digest(&d_v6),
        hex_digest(&d_zk),
      ));
    }
    let mixed = AiurPins::parse(&mixed_text).unwrap();
    for hops in 1..=MAX_AIUR_HOPS {
      assert_eq!(
        mixed.get_for(
          ShrinkMode::Stark128,
          AIUR_FAST_PARAMS,
          hops,
          PINNED_TILING2_LOWERING,
        ),
        Some(&[0x80 + hops; 32])
      );
      assert_eq!(
        mixed.get_for(
          ShrinkMode::Stark128Zk,
          AIUR_FAST_PARAMS,
          hops,
          PINNED_TILING2_LOWERING,
        ),
        Some(&[0x90 + hops; 32])
      );
    }
    assert_eq!(
      mixed.get(ShrinkMode::Stark128, AIUR_FAST_PARAMS),
      pins.get(ShrinkMode::Stark128, AIUR_FAST_PARAMS)
    );
    assert_eq!(AiurPins::parse(&mixed.render()).unwrap(), mixed);

    let digest = "ab".repeat(32);
    for bad in [
      format!("shrinker stark-128 balanced 1 compiled-trace-v1 {digest} x"),
      "shrinker stark-128 balanced 1 compiled-trace-v1".to_owned(),
      format!("shrinker stark-64 balanced 1 compiled-trace-v1 {digest}"),
      format!("shrinker stark-128 turbo 1 compiled-trace-v1 {digest}"),
      format!("shrinker stark-128 balanced 2 compiled-trace-v1 {digest}"),
      format!("shrinker stark-128 balanced 1 lean-wide-v1 {digest}"),
      format!("shrinker stark-128 balanced 0 lean-tiling2-v1 {digest}"),
      format!(
        "shrinker stark-128 balanced {} lean-tiling2-v1 {digest}",
        MAX_AIUR_HOPS + 1
      ),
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
      format!(
        "shrinker stark fast 4 lean-tiling2-v1 {digest}\nshrinker stark fast 4 lean-tiling2-v1 {digest}"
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
      AiurPins::new(vec![AiurPin::compiled_1hop(mode, params, key)]).unwrap();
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
      AiurPins::new(vec![AiurPin::compiled_1hop(mode, params, other)]).unwrap();
    let err = admit(AiurKeys::Pinned(&wrong), &header, &key).unwrap_err();
    assert!(err.contains("not the one tools/formal-aiur.keys pins"), "{err}");

    // A configuration without a pin fails closed and names the command.
    let empty = AiurPins::default();
    let err = admit(AiurKeys::Pinned(&empty), &header, &key).unwrap_err();
    assert!(err.contains("pins no shrinker verifying key"), "{err}");
    assert!(err.contains(PIN_UPDATE_COMMAND), "{err}");

    // Configurations other than the pinned ones are refused with pinned
    // keys, before any system is built, and allowed in development mode.
    for (hops, lowering) in [
      (2, AiurLowering::LeanWideV1),
      (1, AiurLowering::LeanWideV1),
      (2, AiurLowering::CompiledTraceV1),
      (0, AiurLowering::LeanTiling2V1),
      (MAX_AIUR_HOPS + 1, AiurLowering::LeanTiling2V1),
    ] {
      assert!(keys.require_configuration(hops, lowering).is_err());
      AiurKeys::Development.require_configuration(hops, lowering).unwrap();
    }
    // 1..=MAX_AIUR_HOPS lean-tiling2-v1 are all admitted pinnable configurations.
    for hops in 1..=MAX_AIUR_HOPS {
      keys.require_configuration(hops, AiurLowering::LeanTiling2V1).unwrap();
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
      AiurPins::new(vec![AiurPin::compiled_1hop(mode, params, pinned)])
        .unwrap();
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

        // Invalid hops (0 or > MAX_AIUR_HOPS=8) rejected; 3..=8 accepted
        for ok_hops in [3u8, 4u8, 6u8, MAX_AIUR_HOPS] {
          let mut ok = good.clone();
          ok[18] = ok_hops;
          assert_eq!(peek_aiur_header(&ok).unwrap().hops, ok_hops);
        }
        for bad_hops in [0u8, MAX_AIUR_HOPS + 1] {
          let mut bad = good.clone();
          bad[18] = bad_hops;
          assert!(peek_aiur_header(&bad).unwrap_err().contains("hop"));
        }

        // LeanTiling2V1 (tag 3) is enabled; unknown lowering tags rejected
        let mut t2 = good.clone();
        t2[19] = AiurLowering::LeanTiling2V1.tag();
        assert_eq!(
          peek_aiur_header(&t2).unwrap().lowering,
          AiurLowering::LeanTiling2V1
        );
        for bad_lowering in [0u8, 4u8, 9u8] {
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
      zk_randomizer_width: header.zk_randomizer_width,
      min_log_degree: header.min_log_degree,
      shrinker_vk_digest: &[0x11; 32],
      inner_vk_digest: &[0x22; 32],
      claim_digest: &[0x33; 32],
    };
    check_header_against(&header, &expected).unwrap();

    let cases: [(&str, ExpectedHeader<'_>); 10] = [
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
        "zk_randomizer_width",
        ExpectedHeader {
          zk_randomizer_width: header.zk_randomizer_width + 1,
          ..expected
        },
      ),
      (
        "min_log_degree",
        ExpectedHeader {
          min_log_degree: header.min_log_degree + 1,
          ..expected
        },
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
    assert!(!zk.contains("Hop-1 Pin"), "{zk}");
    let mut two_hop_rep = AiurShrinkVerifyReport::build(
      &AiurShrinkHeader {
        hops: 2,
        key_policy: AiurKeyPolicy::Development,
        ..header
      },
      1536,
      1.0,
      3,
      5,
      false,
    );
    two_hop_rep.hop1_pin = Some(Hop1Pin {
      vk_digest: [0xAB; 32],
      entry_call_channel: 1,
      entry_fn_index: 9,
    });
    let two_hop_banner = two_hop_rep.banner();
    assert!(
      two_hop_banner.contains(
        "  Hop-1 Pin : abababababababababababababababababababababababababababababababab chan=1 fn=9"
      ),
      "{two_hop_banner}"
    );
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
      AiurPin::compiled_1hop(ShrinkMode::Stark128, AIUR_FAST_PARAMS, pinned_v6),
      AiurPin::compiled_1hop(
        ShrinkMode::Stark128Zk,
        AIUR_FAST_PARAMS,
        pinned_zk,
      ),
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

  /// Phase 4.2 CPU round-trip + tamper test:
  /// - 4-hop `HopPin` chaining (`chain_hop_statements`) & bit-identical
  ///   1-hop / 2-hop VK digest preservation (`compute_aiur_shrinker_vk_digest`
  ///   vs `compute_aiur_shrinker_vk_digest_with_hops`),
  /// - `fixed_outer_shape = true` default under `--stark-zk`,
  /// - Full `LeanTiling2V1` (`hops = 4`, 3-chunk `W = 8` narrow claim shape,
  ///   `lookup_group_size = 3`, `AIUR_FAST_PARAMS` `lb=4, q=62, qpow=24, mla=3,
  ///   lfp=8`) prove -> `compact-v1` encode -> zero-LDE `AiurTiling2Verifier`
  ///   (`from_pinned_vk`, emitting empty `fixed_bytes`) for BOTH transparent
  ///   `--stark` and hiding `--stark-zk`,
  /// - Full tamper matrix (flipped proof byte, flipped claim digest, flipped
  ///   inner VK digest, wrong hop count, wrong hop pin, cross-mode replay,
  ///   trailing byte, plus header-consistent statement and hop-pin forgeries
  ///   that pass `check_header_against` and fail inside `verify_multiple_claims`
  ///   with `VerificationError::InvalidOpeningArgument`).
  #[test]
  fn lean_tiling2_v1_4hop_chain_pinned_vk_and_tamper_roundtrip() {
    use multi_stark::types::ExtVal3;

    // 1. Default `fixed_outer_shape` is true under `--stark-zk` (closing
    //    active-circuit bitmap leakage) and false under transparent `--stark`.
    let opts = AiurShrinkerOptions::default();
    assert!(!opts.effective_fixed_outer_shape(ShrinkMode::Stark128));
    assert!(opts.effective_fixed_outer_shape(ShrinkMode::Stark128Zk));
    assert_eq!(opts.lookup_group_size, DEFAULT_TILING2_LOOKUP_GROUP_SIZE);
    assert_eq!(MAX_AIUR_HOPS, 8);

    // 2. 4-hop `HopPin` statement chaining + injective VK digests (both wide
    //    and `LeanTiling2V1` intermediate hops).
    let pin1 = HopPin::wide([0x11; 32], 1, 10);
    let pin2 = HopPin::wide([0x22; 32], 1, 20);
    let pin3 = HopPin::wide([0x33; 32], 1, 30);
    let root_vk = [0xAA; 32];
    let root_claims = [0xBB; 32];
    let s0 = chain_hop_statements(&[], root_vk, root_claims);
    assert_eq!(
      s0,
      Statement { key_digest: root_vk, claims_digest: root_claims }
    );
    let s1 =
      chain_hop_statements(std::slice::from_ref(&pin1), root_vk, root_claims);
    assert_eq!(s1, pin1.next_statement(root_vk, root_claims));
    let s2 =
      chain_hop_statements(&[pin1.clone(), pin2.clone()], root_vk, root_claims);
    assert_eq!(s2, pin2.next_statement(s1.key_digest, s1.claims_digest));
    let s3 = chain_hop_statements(
      &[pin1.clone(), pin2.clone(), pin3.clone()],
      root_vk,
      root_claims,
    );
    assert_eq!(s3, pin3.next_statement(s2.key_digest, s2.claims_digest));
    assert_eq!(s3.key_digest, pin3.vk_digest);
    // Swapping hop order changes the chained statement.
    let s3_swapped = chain_hop_statements(
      &[pin2.clone(), pin1.clone(), pin3.clone()],
      root_vk,
      root_claims,
    );
    assert_ne!(s3, s3_swapped);

    // `HopPin::tiling2` intermediate hop uses multi-claim `Tiling2ClaimShape`
    // serialization and produces an injective VK digest distinct from wide.
    let mid_shape = Tiling2ClaimShape {
      shard_width: 8,
      request_template: vec![
        vec![100, 1, 0, 0, 0, 0, 0, 0],
        vec![101, 1, 0, 0, 0, 0, 0, 0],
        vec![102, 1, 0, 0, 0, 0, 0, 0],
      ],
    };
    let pin2_t2 = HopPin::tiling2([0x22; 32], mid_shape.clone());
    let s2_t2 = chain_hop_statements(
      &[pin1.clone(), pin2_t2.clone()],
      root_vk,
      root_claims,
    );
    assert_ne!(s2_t2.claims_digest, s2.claims_digest);
    assert_eq!(s2_t2.key_digest, [0x22; 32]);

    // Bit-identical 1-hop & 2-hop VK digests between legacy and N-hop APIs.
    let pre1 = AiurVkPreimage {
      mode: ShrinkMode::Stark128,
      params: AIUR_FAST_PARAMS,
      hops: 1,
      lowering: AiurLowering::CompiledTraceV1,
      key_policy: AiurKeyPolicy::Pinned,
      zk_randomizer_width: 0,
      min_log_degree: 0,
      entry_call_channel: 1,
      entry_function_index: 7,
      hop1_pin: None,
      system_vk_digest: &[0x55; 32],
      preprocessed_roots: Some(&[[0x66; 32]]),
    };
    assert_eq!(
      compute_aiur_shrinker_vk_digest(&pre1).unwrap(),
      compute_aiur_shrinker_vk_digest_with_hops(&pre1, &[], None).unwrap()
    );
    let pin1_h1 = pin1.as_hop1_pin().unwrap();
    let pre2 = AiurVkPreimage { hops: 2, hop1_pin: Some(&pin1_h1), ..pre1 };
    assert_eq!(
      compute_aiur_shrinker_vk_digest(&pre2).unwrap(),
      compute_aiur_shrinker_vk_digest_with_hops(
        &pre2,
        std::slice::from_ref(&pin1),
        None,
      )
      .unwrap()
    );
    let outer_shape_w8 = Tiling2ClaimShape {
      shard_width: 8,
      request_template: vec![
        vec![100, 1, 0, 0, 0, 0, 0, 0],
        vec![101, 1, 0, 0, 0, 0, 0, 0],
        vec![102, 1, 0, 0, 0, 0, 0, 0],
      ],
    };
    let (outer_w0, outer_w1) = outer_shape_w8.entry_header_words();
    let pre4 = AiurVkPreimage {
      hops: 4,
      lowering: AiurLowering::LeanTiling2V1,
      entry_call_channel: outer_w0,
      entry_function_index: outer_w1,
      hop1_pin: Some(&pin1_h1),
      ..pre1
    };
    let outer_bind =
      Some((AiurEntrypoint::CompressWrapVerifyRoot, &outer_shape_w8));
    // Omitting outermost binding for LeanTiling2V1 must fail closed.
    assert!(
      compute_aiur_shrinker_vk_digest_with_hops(
        &pre4,
        &[pin1.clone(), pin2.clone(), pin3.clone()],
        None,
      )
      .is_err()
    );
    // Supplying outermost binding for wide lowering must fail closed.
    assert!(
      compute_aiur_shrinker_vk_digest_with_hops(&pre1, &[], outer_bind)
        .is_err()
    );
    let vk4 = compute_aiur_shrinker_vk_digest_with_hops(
      &pre4,
      &[pin1.clone(), pin2.clone(), pin3.clone()],
      outer_bind,
    )
    .unwrap();
    let vk4_alt = compute_aiur_shrinker_vk_digest_with_hops(
      &pre4,
      &[pin1.clone(), pin3.clone(), pin2.clone()],
      outer_bind,
    )
    .unwrap();
    assert_ne!(vk4, vk4_alt);
    let vk4_t2 = compute_aiur_shrinker_vk_digest_with_hops(
      &pre4,
      &[pin1.clone(), pin2_t2, pin3.clone()],
      outer_bind,
    )
    .unwrap();
    assert_ne!(vk4, vk4_t2);
    // Mismatched pin count rejected fail-closed.
    assert!(
      compute_aiur_shrinker_vk_digest_with_hops(
        &pre4,
        &[pin1.clone(), pin2.clone()],
        outer_bind,
      )
      .is_err()
    );

    // P0 negative controls: tampering with outermost `shard_width`,
    // `request_template[1..]`, or 1-hop `entrypoint` MUST change `shrinker_vk_digest`!
    let outer_shape_w12 = Tiling2ClaimShape {
      shard_width: 12,
      request_template: vec![
        vec![100, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        vec![101, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ],
    };
    let vk4_diff_width = compute_aiur_shrinker_vk_digest_with_hops(
      &pre4,
      &[pin1.clone(), pin2.clone(), pin3.clone()],
      Some((AiurEntrypoint::CompressWrapVerifyRoot, &outer_shape_w12)),
    )
    .unwrap();
    assert_ne!(
      vk4, vk4_diff_width,
      "changing outermost shard_width (with same entry header words) MUST change shrinker_vk_digest"
    );
    let outer_shape_w8_tampered_row1 = Tiling2ClaimShape {
      shard_width: 8,
      request_template: vec![
        vec![100, 1, 0, 0, 0, 0, 0, 0],
        vec![199, 1, 0, 0, 0, 0, 0, 0],
        vec![102, 1, 0, 0, 0, 0, 0, 0],
      ],
    };
    let vk4_diff_row1 = compute_aiur_shrinker_vk_digest_with_hops(
      &pre4,
      &[pin1.clone(), pin2.clone(), pin3.clone()],
      Some((
        AiurEntrypoint::CompressWrapVerifyRoot,
        &outer_shape_w8_tampered_row1,
      )),
    )
    .unwrap();
    assert_ne!(
      vk4, vk4_diff_row1,
      "tampering with outermost request_template[1..] MUST change shrinker_vk_digest"
    );
    let vk4_diff_ep = compute_aiur_shrinker_vk_digest_with_hops(
      &pre4,
      &[pin1.clone(), pin2.clone(), pin3.clone()],
      Some((AiurEntrypoint::FixedHopVerifyRoot, &outer_shape_w8)),
    )
    .unwrap();
    assert_ne!(
      vk4, vk4_diff_ep,
      "changing outermost entrypoint MUST change shrinker_vk_digest"
    );
    // 1-hop `entrypoint` binding: all 4 entrypoints produce pairwise-distinct digests!
    let pre1_t2 = AiurVkPreimage {
      hops: 1,
      lowering: AiurLowering::LeanTiling2V1,
      entry_call_channel: outer_w0,
      entry_function_index: outer_w1,
      hop1_pin: None,
      ..pre1
    };
    let ep_digests: Vec<[u8; 32]> = [
      AiurEntrypoint::CompressWrapVerifyRoot,
      AiurEntrypoint::VerifyMultiStarkProof,
      AiurEntrypoint::FixedHopVerifyRoot,
      AiurEntrypoint::FixedHopVerifyPinned,
    ]
    .into_iter()
    .map(|ep| {
      compute_aiur_shrinker_vk_digest_with_hops(
        &pre1_t2,
        &[],
        Some((ep, &outer_shape_w8)),
      )
      .unwrap()
    })
    .collect();
    for i in 0..ep_digests.len() {
      for j in (i + 1)..ep_digests.len() {
        assert_ne!(
          ep_digests[i], ep_digests[j],
          "1-hop LeanTiling2V1 entrypoints {i} and {j} must yield distinct shrinker_vk_digest"
        );
      }
    }

    // `Tiling2ClaimShape` parity controls (`OuterCompact.lean:144-154`):
    // reject mismatched `root_key` (tmpl[1] != request_template[0][1]) and > 4 chunks!
    let mismatched_root_key_shape = Tiling2ClaimShape {
      shard_width: 8,
      request_template: vec![
        vec![100, 1, 0, 0, 0, 0, 0, 0],
        vec![101, 2, 0, 0, 0, 0, 0, 0],
        vec![102, 1, 0, 0, 0, 0, 0, 0],
      ],
    };
    assert!(
      mismatched_root_key_shape.validate().is_err(),
      "chunked Tiling2ClaimShape with inconsistent root_key across chunks must fail closed"
    );
    let too_many_chunks_shape = Tiling2ClaimShape {
      shard_width: 4,
      request_template: (0..8u64).map(|i| vec![100 + i, 1, 0, 0]).collect(),
    };
    assert!(
      too_many_chunks_shape.validate().is_err(),
      "chunked Tiling2ClaimShape with > 4 rows must fail closed (outerBounds.claims = 4)"
    );

    // Malformed `tiling2_claim_shape` must fail closed with `Err` (no panic!)
    // across `entry_header_words`, `validate`, `chain_hop_statements_checked`,
    // `compute_aiur_shrinker_vk_digest_with_hops`, and `from_pinned_vk`.
    let empty_shape =
      Tiling2ClaimShape { shard_width: 8, request_template: Vec::new() };
    assert_eq!(empty_shape.entry_header_words(), (0, 0));
    assert!(empty_shape.validate().is_err());

    let malformed_pins = [
      // Empty request_template
      HopPin::tiling2([0x22; 32], empty_shape),
      // shard_width < 4 (chunked)
      HopPin::tiling2(
        [0x22; 32],
        Tiling2ClaimShape {
          shard_width: 3,
          request_template: vec![vec![1, 2, 3]],
        },
      ),
      // Wrong chunk count (2 rows of W=8 only holds 12 args < 16)
      HopPin::tiling2(
        [0x22; 32],
        Tiling2ClaimShape {
          shard_width: 8,
          request_template: vec![vec![100, 1, 0, 0, 0, 0, 0, 0]; 2],
        },
      ),
      // Unchunked row too short (16 < 1 + 16)
      HopPin::tiling2(
        [0x22; 32],
        Tiling2ClaimShape {
          shard_width: 20,
          request_template: vec![vec![200; 16]],
        },
      ),
      // Non-canonical Goldilocks word (>= Val::ORDER_U64)
      HopPin::tiling2(
        [0x22; 32],
        Tiling2ClaimShape {
          shard_width: 20,
          request_template: vec![vec![Val::ORDER_U64; 20]],
        },
      ),
      // Mismatched entry header words vs tiling2_claim_shape
      HopPin {
        vk_digest: [0x22; 32],
        entry_call_channel: 999,
        entry_fn_index: 1,
        tiling2_claim_shape: Some(mid_shape.clone()),
      },
    ];
    for (idx, bad_pin) in malformed_pins.iter().enumerate() {
      assert!(
        bad_pin.validate().is_err(),
        "malformed_pins[{idx}] must fail validate"
      );
      assert!(
        chain_hop_statements_checked(
          &[pin1.clone(), bad_pin.clone(), pin3.clone()],
          root_vk,
          root_claims,
        )
        .is_err(),
        "malformed_pins[{idx}] must fail chain_hop_statements_checked without panicking"
      );
      assert!(
        compute_aiur_shrinker_vk_digest_with_hops(
          &pre4,
          &[pin1.clone(), bad_pin.clone(), pin3.clone()],
          outer_bind,
        )
        .is_err(),
        "malformed_pins[{idx}] must fail compute_aiur_shrinker_vk_digest_with_hops"
      );
    }

    // Cross-language Rust <-> Lean `OuterTiling2Key.outerTiling2ShrinkerVkDigest`
    // deterministic vector (chunked W=12 + unchunked W=20 + wide hop).
    let w12_shape = Tiling2ClaimShape {
      shard_width: 12,
      request_template: vec![
        vec![100, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        vec![101, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ],
    };
    let w20_shape = Tiling2ClaimShape {
      shard_width: 20,
      request_template: vec![vec![
        200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      ]],
    };
    let parity_pre = AiurVkPreimage {
      mode: ShrinkMode::Stark128,
      params: AIUR_DEFAULT_PARAMS,
      hops: 4,
      lowering: AiurLowering::LeanTiling2V1,
      key_policy: AiurKeyPolicy::Pinned,
      zk_randomizer_width: 0,
      min_log_degree: 0,
      entry_call_channel: 100,
      entry_function_index: 1,
      hop1_pin: None,
      system_vk_digest: &[0x55; 32],
      preprocessed_roots: Some(&[[0x66; 32]]),
    };
    let parity_outer =
      Some((AiurEntrypoint::CompressWrapVerifyRoot, &w12_shape));
    let parity_wide = compute_aiur_shrinker_vk_digest_with_hops(
      &parity_pre,
      &[pin1.clone(), pin2.clone(), pin3.clone()],
      parity_outer,
    )
    .unwrap();
    let parity_t2 = compute_aiur_shrinker_vk_digest_with_hops(
      &parity_pre,
      &[
        HopPin::tiling2([0x11; 32], w12_shape.clone()),
        HopPin::tiling2([0x22; 32], w20_shape),
        pin3.clone(),
      ],
      parity_outer,
    )
    .unwrap();
    assert_ne!(parity_wide, parity_t2);
    // Exact byte-for-byte mirror of Lean `OuterTiling2Key`:
    // `outerTiling2ShrinkerVkDigest` & `outerZkTiling2ShrinkerVkDigest`
    // with `some outerBinding`.
    let hex_of = |d: [u8; 32]| -> String {
      d.iter().map(|b| format!("{b:02x}")).collect()
    };
    let parity_wide_hex = hex_of(parity_wide);
    let parity_t2_hex = hex_of(parity_t2);
    assert_eq!(
      parity_wide_hex,
      "0177e0a4aaf5b5783600d3a84aa01c1b38c0219a9afc97471261b7acf33ab41f"
    );
    assert_eq!(
      parity_t2_hex,
      "389f66db994aa1f83c75d2be39edadbf86c0934b430a37c4cd6460f80031ae27"
    );
    let parity_zk_pre = AiurVkPreimage {
      mode: ShrinkMode::Stark128Zk,
      zk_randomizer_width: 1,
      min_log_degree: 9,
      ..parity_pre
    };
    let parity_zk = compute_aiur_shrinker_vk_digest_with_hops(
      &parity_zk_pre,
      &[
        HopPin::tiling2([0x11; 32], w12_shape.clone()),
        HopPin::tiling2(
          [0x22; 32],
          Tiling2ClaimShape {
            shard_width: 20,
            request_template: vec![vec![
              200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
            ]],
          },
        ),
        pin3.clone(),
      ],
      parity_outer,
    )
    .unwrap();
    assert_eq!(
      hex_of(parity_zk),
      "4886b5a7e8a930eb2799abe166b677abc8ea523afec39e2d13249c37d1e4804d"
    );
    let w12_tampered_row1 = Tiling2ClaimShape {
      shard_width: 12,
      request_template: vec![
        vec![100, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        vec![199, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ],
    };
    assert_eq!(
      hex_of(
        compute_aiur_shrinker_vk_digest_with_hops(
          &parity_pre,
          &[pin1.clone(), pin2.clone(), pin3.clone()],
          Some((AiurEntrypoint::CompressWrapVerifyRoot, &w12_tampered_row1)),
        )
        .unwrap()
      ),
      "2d93ea4a4e078b69170b44c16573b7910055d6d421156148c395e03653134e39"
    );
    assert_eq!(
      hex_of(
        compute_aiur_shrinker_vk_digest_with_hops(
          &parity_pre,
          &[pin1.clone(), pin2.clone(), pin3.clone()],
          Some((AiurEntrypoint::CompressWrapVerifyRoot, &outer_shape_w8)),
        )
        .unwrap()
      ),
      "e16c56542014e639c602dfd56ca3457cfbc6a39be5378a6cdfce59c1a0f2ac33"
    );
    let parity_1hop_pre = AiurVkPreimage { hops: 1, ..parity_pre };
    assert_eq!(
      hex_of(
        compute_aiur_shrinker_vk_digest_with_hops(
          &parity_1hop_pre,
          &[],
          Some((AiurEntrypoint::CompressWrapVerifyRoot, &w12_shape)),
        )
        .unwrap()
      ),
      "d9e2d6c0928adf2318204bb2f433513b8a7ae25cbc30101cd0ebdf81ae358692"
    );
    assert_eq!(
      hex_of(
        compute_aiur_shrinker_vk_digest_with_hops(
          &parity_1hop_pre,
          &[],
          Some((AiurEntrypoint::VerifyMultiStarkProof, &w12_shape)),
        )
        .unwrap()
      ),
      "c20b241f69f7c4561426535d33bdbb48132fc471238a7d8037a88a7e3f6f0200"
    );

    // 3. End-to-end 4-hop `LeanTiling2V1` 3-chunk W=8 outer STARK round-trip
    //    + zero-LDE `AiurTiling2Verifier::from_pinned_vk` + tamper tests for
    //    BOTH `--stark` and `--stark-zk` (measuring exact envelope bytes!).
    let fast = AIUR_FAST_PARAMS;
    let hop_pins = vec![pin1, pin2, pin3];
    let claim_shape = Tiling2ClaimShape {
      shard_width: 8,
      request_template: vec![
        vec![100, 1, 0, 0, 0, 0, 0, 0],
        vec![101, 1, 0, 0, 0, 0, 0, 0],
        vec![102, 1, 0, 0, 0, 0, 0, 0],
      ],
    };
    let verified_stmt = chain_hop_statements(&hop_pins, root_vk, root_claims);
    let pub_args = AiurEntrypoint::CompressWrapVerifyRoot
      .args(&verified_stmt.key_digest, &verified_stmt.claims_digest);
    let narrow_claims = claim_shape.encode_claims(&pub_args).unwrap();
    assert_eq!(narrow_claims.len(), 3);
    assert!(narrow_claims.iter().all(|c| c.len() == 8));

    // Build a small 1-circuit system with a fixed preprocessed column and
    // 3 grouped lookups (`lookup_group_size = 3`) pulling the exact 3 narrow
    // W=8 chunk claims at rows 0, 1, 2 (height 2^11 = 2048 so mla=3, lfp=8
    // executes a clean 8-ary FRI step and satisfies v6-zk min_log_degree=9).
    let rows = 1usize << 11;
    let prep = RowMajorMatrix::new(
      (0..rows).map(|r| if r < 3 { Val::ONE } else { Val::ZERO }).collect(),
      1,
    );
    let make_circuit = || {
      let mut lookups = Vec::with_capacity(3);
      for chunk_i in 0..3usize {
        let base = chunk_i * 8;
        let args = (0..8)
          .map(|j| Expr::main(u32::try_from(base + j).unwrap()))
          .collect();
        lookups.push(Lookup::pull(Expr::preprocessed(0), args));
      }
      // Simple degree-3 constraint on main[0] (passes when main[0] matches).
      let c0 = Expr::main(0) - Expr::main(0);
      vec![CircuitInputs {
        main_width: 24,
        preprocessed: Some(prep.clone()),
        constraints: vec![c0],
        ext_constraints: Vec::new(),
        lookups,
        lookup_group_size: DEFAULT_TILING2_LOOKUP_GROUP_SIZE,
      }]
    };
    let build_trace = || {
      let mut vals = Val::zero_vec(rows * 24);
      // Row 0 emits chunk 0 on lookup 0, chunk 1 on lookup 1, chunk 2 on
      // lookup 2; rows 1..2 emit zero-multiplicity? Wait: Expr::preprocessed(0)
      // is 1 ONLY on row 0 so the 3 lookups pull the 3 chunks exactly once!
      for (chunk_i, claim) in narrow_claims.iter().enumerate() {
        vals[chunk_i * 8..chunk_i * 8 + 8].copy_from_slice(claim);
      }
      vec![RowMajorMatrix::new(vals, 24)]
    };
    let prep_row0 = RowMajorMatrix::new(
      (0..rows).map(|r| if r == 0 { Val::ONE } else { Val::ZERO }).collect(),
      1,
    );
    let make_circuit_row0 = || {
      let mut c = make_circuit();
      c[0].preprocessed = Some(prep_row0.clone());
      c
    };
    let claim_refs: Vec<&[Val]> =
      narrow_claims.iter().map(Vec::as_slice).collect();
    let _unused_ext = ExtVal3::ONE;

    let mut env_by_mode: Vec<(ShrinkMode, Vec<u8>, Vec<u8>)> = Vec::new();
    for mode in [ShrinkMode::Stark128, ShrinkMode::Stark128Zk] {
      let (vk_bytes, proof_bytes, sys_vk_digest, prep_roots, rw, mld) =
        match mode {
          ShrinkMode::Stark128 => {
            let (sys, pk) = System::new(
              GoldilocksBlake3V6Config::with_device(
                fast.commitment(),
                fast.fri(),
                FriBatching::Tensor,
                None,
              ),
              make_circuit_row0(),
            );
            let s1 = sys.prove_stage_1_streaming(build_trace());
            let proof = sys.prove_committed(&pk, &claim_refs, s1);
            let wire = compact_codec::encode_v6(&sys, &proof).unwrap();
            let vk_b =
              stark_key::try_to_bytes(&sys, fast.commitment(), fast.fri())
                .unwrap();
            let roots =
              sys.preprocessed_commit.as_ref().map(|c| c.roots().to_vec());
            (vk_b, wire, sys.vk_digest, roots, 0usize, 0usize)
          },
          ShrinkMode::Stark128Zk => {
            let (sys, pk) = System::new(
              GoldilocksBlake3V6ZkConfig::with_options(
                fast.commitment(),
                fast.fri(),
                FriBatching::Tensor,
                ZK_RANDOMIZER_WIDTH,
                None,
              ),
              make_circuit_row0(),
            );
            let s1 = sys.prove_stage_1_streaming(build_trace());
            let proof = sys.prove_committed(&pk, &claim_refs, s1);
            let wire = compact_codec::encode_v6_zk(&sys, &proof).unwrap();
            let vk_b =
              stark_key::try_to_bytes_zk(&sys, fast.commitment(), fast.fri())
                .unwrap();
            let roots =
              sys.preprocessed_commit.as_ref().map(|c| c.roots().to_vec());
            let mld = mode
              .expected_min_log_degree(fast.num_queries, fast.max_log_arity);
            (
              vk_b,
              wire,
              sys.vk_digest,
              roots,
              sys.config.randomizer_width(),
              mld,
            )
          },
        };

      let (c_chan, c_fn) = claim_shape.entry_header_words();
      let hop1_pin = hop_pins.first().and_then(HopPin::as_hop1_pin);
      let svk = compute_aiur_shrinker_vk_digest_with_hops(
        &AiurVkPreimage {
          mode,
          params: fast,
          hops: 4,
          lowering: AiurLowering::LeanTiling2V1,
          key_policy: AiurKeyPolicy::Development,
          zk_randomizer_width: rw,
          min_log_degree: mld,
          entry_call_channel: c_chan,
          entry_function_index: c_fn,
          hop1_pin: hop1_pin.as_ref(),
          system_vk_digest: &sys_vk_digest,
          preprocessed_roots: prep_roots.as_deref(),
        },
        &hop_pins,
        Some((AiurEntrypoint::CompressWrapVerifyRoot, &claim_shape)),
      )
      .unwrap();
      let header = AiurShrinkHeader {
        mode,
        params: fast,
        hops: 4,
        lowering: AiurLowering::LeanTiling2V1,
        zk_randomizer_width: u16::try_from(rw).unwrap(),
        min_log_degree: u16::try_from(mld).unwrap(),
        shrinker_vk_digest: svk,
        inner_vk_digest: root_vk,
        claim_digest: root_claims,
        key_policy: AiurKeyPolicy::Development,
        proof_len: u64::try_from(proof_bytes.len()).unwrap(),
      };
      let env = AiurShrinkEnvelope { header, proof_bytes: proof_bytes.clone() }
        .to_bytes()
        .unwrap();

      let svk_pinned = compute_aiur_shrinker_vk_digest_with_hops(
        &AiurVkPreimage {
          mode,
          params: fast,
          hops: 4,
          lowering: AiurLowering::LeanTiling2V1,
          key_policy: AiurKeyPolicy::Pinned,
          zk_randomizer_width: rw,
          min_log_degree: mld,
          entry_call_channel: c_chan,
          entry_function_index: c_fn,
          hop1_pin: hop1_pin.as_ref(),
          system_vk_digest: &sys_vk_digest,
          preprocessed_roots: prep_roots.as_deref(),
        },
        &hop_pins,
        Some((AiurEntrypoint::CompressWrapVerifyRoot, &claim_shape)),
      )
      .unwrap();
      assert_ne!(svk, svk_pinned);
      let pinned_header = AiurShrinkHeader {
        mode,
        params: fast,
        hops: 4,
        lowering: AiurLowering::LeanTiling2V1,
        zk_randomizer_width: u16::try_from(rw).unwrap(),
        min_log_degree: u16::try_from(mld).unwrap(),
        shrinker_vk_digest: svk_pinned,
        inner_vk_digest: root_vk,
        claim_digest: root_claims,
        key_policy: AiurKeyPolicy::Pinned,
        proof_len: u64::try_from(proof_bytes.len()).unwrap(),
      };
      let env_pinned =
        AiurShrinkEnvelope { header: pinned_header, proof_bytes }
          .to_bytes()
          .unwrap();
      let matching_pins =
        AiurPins::new(vec![AiurPin::tiling2_4hop(mode, fast, svk_pinned)])
          .unwrap();
      let mut wrong_digest = svk_pinned;
      wrong_digest[0] ^= 0xff;
      let wrong_pins =
        AiurPins::new(vec![AiurPin::tiling2_4hop(mode, fast, wrong_digest)])
          .unwrap();
      let empty_pins = AiurPins::default();

      let pinned = Tiling2PinnedVkArtifact {
        vk_bytes: &vk_bytes,
        claim_shape: &claim_shape,
        entrypoint: AiurEntrypoint::CompressWrapVerifyRoot,
      };
      let expected_stmt =
        Statement { key_digest: root_vk, claims_digest: root_claims };

      // Malformed intermediate hop claim_shape or outer claim_shape must be
      // rejected with `Err` (no panic!) even under `AiurKeys::Development`.
      let bad_hop_pins = vec![
        hop_pins[0].clone(),
        HopPin::tiling2(
          [0x22; 32],
          Tiling2ClaimShape {
            shard_width: 3,
            request_template: vec![vec![1, 2, 3]],
          },
        ),
        hop_pins[2].clone(),
      ];
      assert!(
        AiurTiling2Verifier::from_pinned_vk(
          pinned,
          (mode, fast),
          bad_hop_pins,
          AiurKeyPolicy::Development,
          true,
        )
        .is_err()
      );
      let bad_outer_shape =
        Tiling2ClaimShape { shard_width: 8, request_template: Vec::new() };
      let bad_pinned = Tiling2PinnedVkArtifact {
        vk_bytes: &vk_bytes,
        claim_shape: &bad_outer_shape,
        entrypoint: AiurEntrypoint::CompressWrapVerifyRoot,
      };
      assert!(
        AiurTiling2Verifier::from_pinned_vk(
          bad_pinned,
          (mode, fast),
          hop_pins.clone(),
          AiurKeyPolicy::Development,
          true,
        )
        .is_err()
      );

      // Development envelope succeeds under AiurKeys::Development with pin_verified=false.
      let (rep, inputs) = verify_aiur_tiling2_pinned_inputs(
        pinned,
        &hop_pins,
        &env,
        Some(mode),
        &expected_stmt,
        true,
        AiurKeys::Development,
      )
      .expect("pinned-VK LeanTiling2V1 4-hop dev verification must succeed");
      assert_eq!(rep.hops, 4);
      assert_eq!(rep.lowering, AiurLowering::LeanTiling2V1);
      assert_eq!(rep.mode, mode);
      assert_eq!(rep.active_circuits, 1);
      assert!(!rep.pin_verified, "dev mode must report pin_verified=false");
      assert!(
        inputs.fixed_bytes.is_empty(),
        "pinned-VK verifier must emit empty fixed_bytes (Decision #7)"
      );
      assert_eq!(inputs.key_bytes, vk_bytes);

      // P0 #4 negative controls: Development envelope MUST be rejected in pinned mode!
      let err = verify_aiur_tiling2_pinned(
        pinned,
        &hop_pins,
        &env,
        Some(mode),
        &expected_stmt,
        true,
        AiurKeys::Pinned(&matching_pins),
      )
      .unwrap_err();
      assert!(err.contains("unpinned development keys"), "{err}");

      // Flipping key_policy byte (Development -> Pinned) fails closed under both modes.
      let mut stripped_dev = env.clone();
      stripped_dev[KEY_POLICY_OFFSET] = AiurKeyPolicy::Pinned.tag();
      assert!(
        verify_aiur_tiling2_pinned(
          pinned,
          &hop_pins,
          &stripped_dev,
          Some(mode),
          &expected_stmt,
          true,
          AiurKeys::Pinned(&matching_pins),
        )
        .is_err()
      );
      assert!(
        verify_aiur_tiling2_pinned(
          pinned,
          &hop_pins,
          &stripped_dev,
          Some(mode),
          &expected_stmt,
          true,
          AiurKeys::Development,
        )
        .is_err()
      );

      // Pinned 4-hop envelope succeeds under matching AiurKeys::Pinned with pin_verified=true!
      let (pinned_rep, _) = verify_aiur_tiling2_pinned_inputs(
        pinned,
        &hop_pins,
        &env_pinned,
        Some(mode),
        &expected_stmt,
        true,
        AiurKeys::Pinned(&matching_pins),
      )
      .expect("pinned 4-hop LeanTiling2V1 verification must succeed");
      assert!(
        pinned_rep.pin_verified,
        "pinned mode must honestly report pin_verified=true"
      );

      // P0 negative controls on live `verify_aiur_tiling2_pinned`:
      // tampering with outermost `request_template[1..]`, `shard_width`, or
      // `entrypoint` MUST fail VK pin verification!
      let tampered_row1_shape = Tiling2ClaimShape {
        shard_width: 8,
        request_template: vec![
          vec![100, 1, 0, 0, 0, 0, 0, 0],
          vec![199, 1, 0, 0, 0, 0, 0, 0],
          vec![102, 1, 0, 0, 0, 0, 0, 0],
        ],
      };
      let tampered_width_shape = Tiling2ClaimShape {
        shard_width: 12,
        request_template: vec![
          vec![100, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
          vec![101, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ],
      };
      for (label, bad_pinned_meta) in [
        (
          "outer request_template[1..]",
          Tiling2PinnedVkArtifact {
            vk_bytes: &vk_bytes,
            claim_shape: &tampered_row1_shape,
            entrypoint: AiurEntrypoint::CompressWrapVerifyRoot,
          },
        ),
        (
          "outer shard_width",
          Tiling2PinnedVkArtifact {
            vk_bytes: &vk_bytes,
            claim_shape: &tampered_width_shape,
            entrypoint: AiurEntrypoint::CompressWrapVerifyRoot,
          },
        ),
        (
          "outer entrypoint",
          Tiling2PinnedVkArtifact {
            vk_bytes: &vk_bytes,
            claim_shape: &claim_shape,
            entrypoint: AiurEntrypoint::FixedHopVerifyRoot,
          },
        ),
      ] {
        assert!(
          verify_aiur_tiling2_pinned(
            bad_pinned_meta,
            &hop_pins,
            &env_pinned,
            Some(mode),
            &expected_stmt,
            true,
            AiurKeys::Pinned(&matching_pins),
          )
          .is_err(),
          "tampering with {label} must fail pinned verification"
        );
        assert!(
          verify_aiur_tiling2_pinned(
            bad_pinned_meta,
            &hop_pins,
            &env,
            Some(mode),
            &expected_stmt,
            true,
            AiurKeys::Development,
          )
          .is_err(),
          "tampering with {label} must fail development verification via shrinker_vk_digest mismatch"
        );
      }

      // Unpinned (empty pins) and wrong-pin VKs fail closed under AiurKeys::Pinned!
      let err = verify_aiur_tiling2_pinned(
        pinned,
        &hop_pins,
        &env_pinned,
        Some(mode),
        &expected_stmt,
        true,
        AiurKeys::Pinned(&empty_pins),
      )
      .unwrap_err();
      assert!(err.contains("pins no shrinker verifying key"), "{err}");
      let err = verify_aiur_tiling2_pinned(
        pinned,
        &hop_pins,
        &env_pinned,
        Some(mode),
        &expected_stmt,
        true,
        AiurKeys::Pinned(&wrong_pins),
      )
      .unwrap_err();
      assert!(err.contains("not the one tools/formal-aiur.keys pins"), "{err}");

      // For hiding v6-zk, decode_outer_vk_v6_zk must reject randomizer_width != ZK_RANDOMIZER_WIDTH.
      if mode.is_zk() {
        // v6-zk header: ver(2)+ext(2)+batch(2)+vk_digest(32)+cp(4)+fp(10) = offset 52 is randomizer_width u16.
        let mut bad_rw_vk = vk_bytes.clone();
        bad_rw_vk[52] ^= 0x01;
        let err = crate::tiling2_backend::decode_outer_vk_v6_zk(&bad_rw_vk)
          .err()
          .expect("decode_outer_vk_v6_zk must reject bad randomizer_width");
        assert!(err.contains("randomizer_width"), "{err}");
      }

      let (kib_whole, kib_tenth) = breakdown::kib_tenths(env.len());
      eprintln!(
        "[LeanTiling2V1 4-hop {}] envelope={} B ({kib_whole}.{kib_tenth} KiB), payload={} B, vk={} B, verify={:.2} ms",
        mode.cli_flag(),
        env.len(),
        rep.proof_bytes,
        vk_bytes.len(),
        rep.verify_ms,
      );

      // Tamper 1: corrupted payload byte rejected
      let mut bad_payload = env.clone();
      let mid = AIUR_WIDE_HEADER_LEN + rep.proof_bytes / 2;
      bad_payload[mid] ^= 0x01;
      assert!(
        verify_aiur_tiling2_pinned(
          pinned,
          &hop_pins,
          &bad_payload,
          Some(mode),
          &expected_stmt,
          true,
          AiurKeys::Development,
        )
        .is_err(),
        "flipped payload byte must be rejected"
      );

      // Tamper 2: wrong expected claim digest rejected at header check
      let mut bad_claim = expected_stmt.clone();
      bad_claim.claims_digest[0] ^= 0x01;
      let err = verify_aiur_tiling2_pinned(
        pinned,
        &hop_pins,
        &env,
        Some(mode),
        &bad_claim,
        true,
        AiurKeys::Development,
      )
      .unwrap_err();
      assert!(err.contains("claim digest mismatch"), "{err}");

      // Tamper 3: wrong expected inner VK digest rejected at header check
      let mut bad_vk = expected_stmt.clone();
      bad_vk.key_digest[31] ^= 0x80;
      let err = verify_aiur_tiling2_pinned(
        pinned,
        &hop_pins,
        &env,
        Some(mode),
        &bad_vk,
        true,
        AiurKeys::Development,
      )
      .unwrap_err();
      assert!(err.contains("inner VK digest mismatch"), "{err}");

      // Tamper 4: wrong intermediate HopPin rejected at header check
      let mut bad_pins = hop_pins.clone();
      bad_pins[1].vk_digest[0] ^= 0x01;
      let err = verify_aiur_tiling2_pinned(
        pinned,
        &bad_pins,
        &env,
        Some(mode),
        &expected_stmt,
        true,
        AiurKeys::Development,
      )
      .unwrap_err();
      assert!(err.contains("shrinker VK digest mismatch"), "{err}");

      // Tamper 5: wrong hop count (3 pins vs 2 pins) rejected at header check
      let err = verify_aiur_tiling2_pinned(
        pinned,
        &hop_pins[..2],
        &env,
        Some(mode),
        &expected_stmt,
        true,
        AiurKeys::Development,
      )
      .unwrap_err();
      assert!(err.contains("hop count mismatch"), "{err}");

      // Tamper 6: trailing byte rejected at header framing check
      let mut trailing = env.clone();
      trailing.push(0x00);
      let err = verify_aiur_tiling2_pinned(
        pinned,
        &hop_pins,
        &trailing,
        Some(mode),
        &expected_stmt,
        true,
        AiurKeys::Development,
      )
      .unwrap_err();
      assert!(err.contains("length mismatch"), "{err}");

      // Tamper 8: header-consistent forgeries rewrite `header.claim_digest`,
      // `header.inner_vk_digest` (and `header.shrinker_vk_digest` for a forged
      // intermediate `HopPin`) so every framing, pin, and `check_header_against`
      // check passes and the canonical proof bytes are rejected specifically
      // inside `System::verify_multiple_claims` with
      // `VerificationError::InvalidOpeningArgument`.
      let rewrite_envelope = |base: &[u8],
                              stmt: &Statement,
                              svk_override: Option<[u8; 32]>|
       -> Vec<u8> {
        let mut parsed = AiurShrinkEnvelope::from_bytes(base).unwrap();
        parsed.header.inner_vk_digest = stmt.key_digest;
        parsed.header.claim_digest = stmt.claims_digest;
        if let Some(new_svk) = svk_override {
          parsed.header.shrinker_vk_digest = new_svk;
        }
        parsed.to_bytes().unwrap()
      };
      let raw_proof = &env[AIUR_WIDE_HEADER_LEN..];
      let mode_tag = match mode {
        ShrinkMode::Stark128 => "v6",
        ShrinkMode::Stark128Zk => "v6-zk",
      };
      let expected_direct_err = |label: &str,
                                 pins_for_chain: &[HopPin],
                                 stmt: &Statement|
       -> String {
        use multi_stark::verifier::VerificationError;
        let forged_verified = chain_hop_statements_checked(
          pins_for_chain,
          stmt.key_digest,
          stmt.claims_digest,
        )
        .unwrap();
        let forged_args = AiurEntrypoint::CompressWrapVerifyRoot
          .args(&forged_verified.key_digest, &forged_verified.claims_digest);
        let forged_claims = claim_shape.encode_claims(&forged_args).unwrap();
        assert_ne!(
          forged_claims, narrow_claims,
          "{label}: forged statement must alter outer narrow claims"
        );
        let forged_refs: Vec<&[Val]> =
          forged_claims.iter().map(Vec::as_slice).collect();
        match mode {
          ShrinkMode::Stark128 => {
            let (sys, _, _) =
              crate::tiling2_backend::decode_outer_vk_v6(&vk_bytes).unwrap();
            let decoded = compact_codec::decode_v6(&sys, raw_proof).unwrap();
            assert_eq!(
              compact_codec::encode_v6(&sys, &decoded).unwrap(),
              raw_proof
            );
            sys.verify_multiple_claims(&claim_refs, &decoded).unwrap();
            let err =
              sys.verify_multiple_claims(&forged_refs, &decoded).unwrap_err();
            assert!(
              matches!(err, VerificationError::InvalidOpeningArgument(_)),
              "{mode_tag} {label}: unexpected direct error variant: {err:?}"
            );
            format!("pinned {mode_tag} outer verification failed: {err:?}")
          },
          ShrinkMode::Stark128Zk => {
            let (sys, _, _) =
              crate::tiling2_backend::decode_outer_vk_v6_zk(&vk_bytes).unwrap();
            let decoded = compact_codec::decode_v6_zk(&sys, raw_proof).unwrap();
            assert_eq!(
              compact_codec::encode_v6_zk(&sys, &decoded).unwrap(),
              raw_proof
            );
            sys.verify_multiple_claims(&claim_refs, &decoded).unwrap();
            let err =
              sys.verify_multiple_claims(&forged_refs, &decoded).unwrap_err();
            assert!(
              matches!(err, VerificationError::InvalidOpeningArgument(_)),
              "{mode_tag} {label}: unexpected direct error variant: {err:?}"
            );
            format!("pinned {mode_tag} outer verification failed: {err:?}")
          },
        }
      };

      let bad_both = Statement {
        key_digest: bad_vk.key_digest,
        claims_digest: bad_claim.claims_digest,
      };
      for (label, forged_stmt) in [
        ("claim_digest", &bad_claim),
        ("inner_vk_digest", &bad_vk),
        ("inner_vk_and_claim_digest", &bad_both),
      ] {
        let want_err = expected_direct_err(label, &hop_pins, forged_stmt);
        let forged_dev = rewrite_envelope(&env, forged_stmt, None);
        let err_dev = verify_aiur_tiling2_pinned(
          pinned,
          &hop_pins,
          &forged_dev,
          Some(mode),
          forged_stmt,
          true,
          AiurKeys::Development,
        )
        .unwrap_err();
        assert_eq!(err_dev, want_err, "{mode_tag} dev {label}");

        let forged_pinned = rewrite_envelope(&env_pinned, forged_stmt, None);
        let err_pinned = verify_aiur_tiling2_pinned(
          pinned,
          &hop_pins,
          &forged_pinned,
          Some(mode),
          forged_stmt,
          true,
          AiurKeys::Pinned(&matching_pins),
        )
        .unwrap_err();
        assert_eq!(err_pinned, want_err, "{mode_tag} pinned {label}");
      }

      // Header-consistent intermediate `HopPin` forgery: recompute
      // `shrinker_vk_digest` over `bad_pins` so `check_header_against` passes.
      let bad_hop1_pin = bad_pins.first().and_then(HopPin::as_hop1_pin);
      let svk_for_bad_pins = |policy| {
        compute_aiur_shrinker_vk_digest_with_hops(
          &AiurVkPreimage {
            mode,
            params: fast,
            hops: 4,
            lowering: AiurLowering::LeanTiling2V1,
            key_policy: policy,
            zk_randomizer_width: rw,
            min_log_degree: mld,
            entry_call_channel: c_chan,
            entry_function_index: c_fn,
            hop1_pin: bad_hop1_pin.as_ref(),
            system_vk_digest: &sys_vk_digest,
            preprocessed_roots: prep_roots.as_deref(),
          },
          &bad_pins,
          Some((AiurEntrypoint::CompressWrapVerifyRoot, &claim_shape)),
        )
        .unwrap()
      };
      let want_hop_err =
        expected_direct_err("intermediate_hop_pin", &bad_pins, &expected_stmt);
      let forged_hop_dev = rewrite_envelope(
        &env,
        &expected_stmt,
        Some(svk_for_bad_pins(AiurKeyPolicy::Development)),
      );
      let err_hop_dev = verify_aiur_tiling2_pinned(
        pinned,
        &bad_pins,
        &forged_hop_dev,
        Some(mode),
        &expected_stmt,
        true,
        AiurKeys::Development,
      )
      .unwrap_err();
      assert_eq!(
        err_hop_dev, want_hop_err,
        "{mode_tag} dev intermediate_hop_pin"
      );

      let bad_pins_svk_pinned = svk_for_bad_pins(AiurKeyPolicy::Pinned);
      let forged_hop_pinned = rewrite_envelope(
        &env_pinned,
        &expected_stmt,
        Some(bad_pins_svk_pinned),
      );
      let err_hop_pin_reject = verify_aiur_tiling2_pinned(
        pinned,
        &bad_pins,
        &forged_hop_pinned,
        Some(mode),
        &expected_stmt,
        true,
        AiurKeys::Pinned(&matching_pins),
      )
      .unwrap_err();
      assert!(
        err_hop_pin_reject.contains("not the one tools/formal-aiur.keys pins"),
        "{err_hop_pin_reject}"
      );
      let bad_matching_pins = AiurPins::new(vec![AiurPin::tiling2_4hop(
        mode,
        fast,
        bad_pins_svk_pinned,
      )])
      .unwrap();
      let err_hop_pinned = verify_aiur_tiling2_pinned(
        pinned,
        &bad_pins,
        &forged_hop_pinned,
        Some(mode),
        &expected_stmt,
        true,
        AiurKeys::Pinned(&bad_matching_pins),
      )
      .unwrap_err();
      assert_eq!(
        err_hop_pinned, want_hop_err,
        "{mode_tag} pinned intermediate_hop_pin"
      );

      env_by_mode.push((mode, env, vk_bytes));
    }

    // Tamper 7: cross-mode replay rejected
    let (_, ref env_v6, ref vk_v6) = env_by_mode[0];
    let (_, ref env_zk, ref vk_zk) = env_by_mode[1];
    let expected_stmt =
      Statement { key_digest: root_vk, claims_digest: root_claims };
    assert!(
      verify_aiur_tiling2_pinned(
        Tiling2PinnedVkArtifact {
          vk_bytes: vk_zk,
          claim_shape: &claim_shape,
          entrypoint: AiurEntrypoint::CompressWrapVerifyRoot,
        },
        &hop_pins,
        env_v6,
        Some(ShrinkMode::Stark128Zk),
        &expected_stmt,
        true,
        AiurKeys::Development,
      )
      .is_err()
    );
    assert!(
      verify_aiur_tiling2_pinned(
        Tiling2PinnedVkArtifact {
          vk_bytes: vk_v6,
          claim_shape: &claim_shape,
          entrypoint: AiurEntrypoint::CompressWrapVerifyRoot,
        },
        &hop_pins,
        env_zk,
        Some(ShrinkMode::Stark128),
        &expected_stmt,
        true,
        AiurKeys::Development,
      )
      .is_err()
    );
  }

  /// Phase 4.1a Unit Test Gate: executes the compiled `StarkShrinkNarrow`
  /// (`StarkVerifierOuterHop` + `PcsMultiArity` + `Blake3Narrow`) `.ixa` in
  /// Rust on a REAL synthetic 1-circuit stage-1-pinned Protocol `v6` proof
  /// with **`lb=4, q=58, qpow=28, mla=3, lfp=8`** (height `2^14` -> two 8-ary
  /// FRI folding rounds + 256-coeff Horner `final_poly`), asserting:
  /// 1. Honest proof ACCEPT (100% transcript parity with `multi-stark`!),
  /// 2. Corrupted FRI commit-phase Merkle sibling -> REJECT,
  /// 3. Wrong `final_poly` coefficient -> REJECT,
  /// 4. Wrong `log_arity` -> REJECT.
  ///
  /// Set `IX_STARK_SHRINK_NARROW_ARTIFACT=/path/to/stark_shrink_narrow_verifier.ixa`
  /// to run this gate.
  #[test]
  #[ignore = "set IX_STARK_SHRINK_NARROW_ARTIFACT to run Phase 4.1a outer-hop parity gate"]
  fn stark_verifier_outer_hop_multi_arity_parity_and_forgeries() {
    use multi_stark::types::ExtVal3;

    let pkg_path = PathBuf::from(
      std::env::var("IX_STARK_SHRINK_NARROW_ARTIFACT")
        .expect("set IX_STARK_SHRINK_NARROW_ARTIFACT"),
    );
    let pkg_bytes = read_package(&pkg_path, None).unwrap();
    let package = Package::decode(&pkg_bytes).unwrap();
    let checked = package.program.check_field::<Val>().unwrap();
    let entrypoint = AiurEntrypoint::detect(&checked).unwrap();

    // Build a real synthetic 1-circuit stage-1-pinned proof at the exact
    // balanced outer preset: lb=4, q=58, qpow=28, mla=3, lfp=8, height=2^14.
    let params = AIUR_DEFAULT_PARAMS;
    assert_eq!(params.log_blowup, 4);
    assert_eq!(params.num_queries, 58);
    assert_eq!(params.query_proof_of_work_bits, 28);
    assert_eq!(params.max_log_arity, 3);
    assert_eq!(params.log_final_poly_len, 8);
    let cp = params.commitment();
    let fp = params.fri();

    let rows = 1usize << 14;
    let x = Expr::main(0);
    let y = Expr::main(1);
    let one = Expr::constant(Val::ONE);
    let inputs = vec![CircuitInputs {
      main_width: 3,
      constraints: vec![x.clone() * x.clone() - y.clone()],
      lookups: vec![Lookup::pull(
        Expr::main(2),
        vec![one, Expr::constant(Val::ZERO), x, y],
      )],
      ..Default::default()
    }];
    let (system, pk) = System::new(
      GoldilocksBlake3V6Config::new(cp, fp).with_stage_1_pinning(true),
      inputs,
    );
    let claims =
      vec![vec![Val::ONE, Val::ZERO, Val::from_u64(7), Val::from_u64(49)]];
    let mut trace_vals = Val::zero_vec(rows * 3);
    trace_vals[0] = Val::from_u64(7);
    trace_vals[1] = Val::from_u64(49);
    trace_vals[2] = Val::ONE;
    let witness = SystemWitness::from_stage_1(
      vec![RowMajorMatrix::new(trace_vals, 3)],
      &system,
    );
    let t_prove = Instant::now();
    let proof = system.prove_batch(
      &pk,
      vec![ShardInput { claims: claims.clone(), witness }],
      vec![],
    );
    let prove_ms = t_prove.elapsed().as_secs_f64() * 1000.0;

    // Sanity check: confirm multi-arity 8-ary FRI rounds & 256-coeff final_poly
    // actually executed!
    let fri = &proof.proofs[0].opening_proof;
    assert_eq!(
      fri.commit_phase_openings.len(),
      2,
      "2^14 trace with lb=4 -> 2^18 LDE -> two 8-ary rounds to 2^12 (lfp=8+lb=4)"
    );
    assert!(
      fri.commit_phase_openings.iter().all(|s| s.log_arity == 3),
      "expected 8-ary folding (log_arity=3) in every FRI round"
    );
    assert_eq!(fri.final_poly.len(), 256, "expected 256-coeff final_poly");

    let vk_bytes = stark_key::to_bytes(&system, cp, fp);
    let claims_bytes = stark_verifier::claims_bytes(&claims);
    let honest_proof_bytes = proof.to_bytes().unwrap();

    // Native multi-stark verifier accepts the honest proof (note: `stark_key::from_bytes`
    // is restricted to the inner binary preset `lfp=0`, so multi-arity outer proofs
    // verify natively against `system.verify_batch`).
    system
      .verify_batch(&proof)
      .expect("multi-stark native verify_batch must accept honest proof");

    let vk_digest = *blake3::hash(&vk_bytes).as_bytes();
    let claims_digest = *blake3::hash(&claims_bytes).as_bytes();
    let args = entrypoint.args(&vk_digest, &claims_digest);

    let run_aiur = |proof_wire: &[u8]| -> Result<(), String> {
      let advice = stark_verifier::advice(
        checked.field(),
        &vk_bytes,
        &claims_bytes,
        proof_wire,
      )?;
      let rec = stark_verifier::prepare_advice(&checked, &advice)?
        .execute(entrypoint.name(), args.clone())
        .map_err(|e| format!("{e}"))?;
      if !rec.output.is_empty() {
        return Err("non-unit output".into());
      }
      Ok(())
    };

    // 1. Honest proof MUST ACCEPT in `StarkVerifierOuterHop`!
    let t_exec = Instant::now();
    run_aiur(&honest_proof_bytes)
      .expect("StarkVerifierOuterHop must ACCEPT honest lb=4 q=58 qpow=28 mla=3 lfp=8 proof");
    let exec_ms = t_exec.elapsed().as_secs_f64() * 1000.0;
    eprintln!(
      "[Phase 4.1a Parity Gate] ACCEPT honest lb=4 q=58 qpow=28 mla=3 lfp=8 (2x 8-ary rounds, 256-coeff final_poly): prove={prove_ms:.1}ms, aiur_exec={exec_ms:.1}ms, proof={} B",
      honest_proof_bytes.len()
    );

    // 2. Negative forgery 1: corrupted FRI commit-phase Merkle sibling -> REJECT.
    let mut forged_sibling = proof.clone();
    let sib_hashes =
      &mut forged_sibling.proofs[0].opening_proof.commit_phase_openings[0]
        .opening_proof
        .sibling_hashes;
    assert!(!sib_hashes.is_empty(), "expected non-empty FRI sibling hashes");
    sib_hashes[0][0] ^= 0x01;
    let forged_sibling_bytes = forged_sibling.to_bytes().unwrap();
    let err_sib = run_aiur(&forged_sibling_bytes)
      .expect_err("corrupted FRI sibling MUST be rejected");
    eprintln!("[Phase 4.1a Forgery 1] Corrupted sibling REJECTED: {err_sib}");

    // 3. Negative forgery 2: wrong `final_poly` coefficient -> REJECT.
    let mut forged_fpoly = proof.clone();
    forged_fpoly.proofs[0].opening_proof.final_poly[0] += ExtVal3::ONE;
    let forged_fpoly_bytes = forged_fpoly.to_bytes().unwrap();
    let err_fp = run_aiur(&forged_fpoly_bytes)
      .expect_err("wrong final_poly coefficient MUST be rejected");
    eprintln!("[Phase 4.1a Forgery 2] Wrong final_poly REJECTED: {err_fp}");

    // 4. Negative forgery 3: wrong `log_arity` -> REJECT.
    let mut forged_arity = proof;
    let step0 =
      &mut forged_arity.proofs[0].opening_proof.commit_phase_openings[0];
    step0.log_arity = 2;
    for sibs in &mut step0.sibling_values {
      sibs.truncate(3);
    }
    let forged_arity_bytes = forged_arity.to_bytes().unwrap();
    let err_arity = run_aiur(&forged_arity_bytes)
      .expect_err("wrong log_arity MUST be rejected");
    eprintln!("[Phase 4.1a Forgery 3] Wrong log_arity REJECTED: {err_arity}");
  }

  /// Smoke-test loading real `tiling_export2 --goldilocks` Option C & Option B
  /// layouts exported from `StarkShrinkNarrow` when `IX_TILING2_ARTIFACT_DIR`
  /// is set on the build box.
  #[test]
  #[ignore = "set IX_TILING2_ARTIFACT_DIR to verify real tiling_export2 Option B & C layout loading"]
  fn lean_tiling2_v1_real_tiling_export2_smoke_if_artifacts_present() {
    let dir = PathBuf::from(
      std::env::var("IX_TILING2_ARTIFACT_DIR")
        .expect("set IX_TILING2_ARTIFACT_DIR"),
    );
    let pkg_bytes =
      std::fs::read(dir.join("stark_shrink_narrow_wrap.ixa")).unwrap();

    // Option C (SingleCircuit)
    let opt_c_layout =
      std::fs::read(dir.join("tiling2_option_c_layout.json")).unwrap();
    let opt_c_fixed =
      std::fs::read(dir.join("tiling2_option_c_fixed.bin")).unwrap();
    let lc = Tiling2Layout::parse(&opt_c_layout).unwrap();
    assert!(lc.is_single_circuit());
    verify_tiling2_artifact_pin(&lc, &pkg_bytes).unwrap();
    let fc = Tiling2FixedMatrices::load(&lc, &opt_c_fixed, None).unwrap();
    let mut cfg_c =
      Tiling2OuterConfig::new(ShrinkMode::Stark128, AIUR_FAST_PARAMS);
    cfg_c.keep_prover_key = false;
    let backend_c = Tiling2OuterBackend::new(lc, fc, cfg_c).unwrap();
    assert_eq!(backend_c.num_circuits(), 1);
    let vk_c = backend_c.verifying_key_bytes().unwrap();
    let shape_c = backend_c.layout().claim_shape().unwrap();
    let pv_c = Tiling2PinnedVkVerifier::from_vk_bytes(
      ShrinkMode::Stark128,
      AIUR_FAST_PARAMS,
      vk_c.clone(),
      shape_c,
      true,
    )
    .unwrap();
    assert_eq!(pv_c.system_vk_digest(), backend_c.vk_digest());
    assert_eq!(pv_c.preprocessed_roots(), backend_c.preprocessed_roots());
    eprintln!(
      "[Tiling2 Smoke Option C] 1 circuit, vk={} B, pinned-VK digest parity OK!",
      vk_c.len()
    );

    // Option B (4-circuit MixedCompact with Blake3::g_function wide unit)
    let opt_b_layout =
      std::fs::read(dir.join("tiling2_option_b_layout.json")).unwrap();
    let opt_b_fixed =
      std::fs::read(dir.join("tiling2_option_b_fixed.bin")).unwrap();
    let opt_b_tables =
      std::fs::read(dir.join("tiling2_option_b_tables.bin")).unwrap();
    let lb = Tiling2Layout::parse(&opt_b_layout).unwrap();
    assert!(!lb.is_single_circuit());
    verify_tiling2_artifact_pin(&lb, &pkg_bytes).unwrap();
    let fb = Tiling2FixedMatrices::load(&lb, &opt_b_fixed, Some(&opt_b_tables))
      .unwrap();
    let mut cfg_b =
      Tiling2OuterConfig::new(ShrinkMode::Stark128Zk, AIUR_FAST_PARAMS);
    cfg_b.keep_prover_key = false;
    let backend_b = Tiling2OuterBackend::new(lb, fb, cfg_b).unwrap();
    assert!(backend_b.num_circuits() >= 3);
    let vk_b = backend_b.verifying_key_bytes().unwrap();
    let shape_b = backend_b.layout().claim_shape().unwrap();
    let pv_b = Tiling2PinnedVkVerifier::from_vk_bytes(
      ShrinkMode::Stark128Zk,
      AIUR_FAST_PARAMS,
      vk_b.clone(),
      shape_b,
      true,
    )
    .unwrap();
    assert_eq!(pv_b.system_vk_digest(), backend_b.vk_digest());
    assert_eq!(pv_b.preprocessed_roots(), backend_b.preprocessed_roots());
    eprintln!(
      "[Tiling2 Smoke Option B] {} circuits ({:?}), v6-zk vk={} B, pinned-VK digest parity OK!",
      backend_b.num_circuits(),
      backend_b.circuit_names(),
      vk_b.len()
    );
  }

  #[test]
  fn resolve_effective_spill_dir_prefers_explicit_and_creates_directory() {
    let tmp = std::env::temp_dir()
      .join(format!("ix-spill-dir-test-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    let resolved = resolve_effective_spill_dir(Some(&tmp), false).unwrap();
    assert_eq!(resolved.as_deref(), Some(tmp.as_path()));
    assert!(tmp.is_dir());
    let _ = std::fs::remove_dir_all(&tmp);
  }

  #[test]
  fn aiur_shrink_verifier_checks_preprocessed_active_and_htensor_cap() {
    let params = AIUR_FAST_PARAMS;
    let cfg = GoldilocksBlake3V6Config::new(params.commitment(), params.fri());
    let (sys, _pk) = System::new(
      cfg,
      [
        CircuitInputs {
          main_width: 2,
          preprocessed: Some(RowMajorMatrix::new_col(vec![Val::ZERO; 4])),
          ..Default::default()
        },
        CircuitInputs {
          main_width: 2,
          preprocessed: None,
          ..Default::default()
        },
      ],
    );
    // Active preprocessed circuit within htensor cap passes.
    check_outer_proof_invariants(&sys, &[true, true], &[2, 2], params).unwrap();
    // Inactive preprocessed circuit MUST be rejected (Admissible.fixedActiveOk).
    let err = check_outer_proof_invariants(&sys, &[false, true], &[4], params)
      .unwrap_err();
    assert!(
      err.contains("leaves preprocessed circuit 0 inactive"),
      "unexpected error: {err}"
    );
    // Active mask length mismatch MUST be rejected.
    let err =
      check_outer_proof_invariants(&sys, &[true], &[2], params).unwrap_err();
    assert!(err.contains("active mask length"), "unexpected error: {err}");
    // Excessive trace log_degree violating htensor cap MUST be rejected.
    let err =
      check_outer_proof_invariants(&sys, &[true, true], &[2, 39], params)
        .unwrap_err();
    assert!(
      err.contains("htensor") || err.contains("cap") || err.contains("volume"),
      "expected htensor cap error, got: {err}"
    );
    // Same parity for v6-zk config.
    let zk_cfg =
      GoldilocksBlake3V6ZkConfig::new(params.commitment(), params.fri());
    let (zk_sys, _zk_pk) = System::new(
      zk_cfg,
      [
        CircuitInputs {
          main_width: 2,
          preprocessed: Some(RowMajorMatrix::new_col(vec![Val::ZERO; 512])),
          ..Default::default()
        },
        CircuitInputs {
          main_width: 2,
          preprocessed: None,
          ..Default::default()
        },
      ],
    );
    check_outer_proof_invariants(&zk_sys, &[true, true], &[9, 9], params)
      .unwrap();
    let err =
      check_outer_proof_invariants(&zk_sys, &[false, true], &[9], params)
        .unwrap_err();
    assert!(
      err.contains("leaves preprocessed circuit 0 inactive"),
      "unexpected zk error: {err}"
    );
  }

  #[test]
  fn resolve_prover_cache_honors_disable_tokens_and_alias() {
    for off in ["0", "off", "NONE", "False", "  "] {
      assert_eq!(
        resolve_prover_cache_from(Some(Path::new(off)), None, None),
        None
      );
    }
    assert_eq!(
      resolve_prover_cache_from(
        Some(Path::new("/tmp/explicit")),
        Some("0"),
        Some("/tmp/alias")
      ),
      Some(PathBuf::from("/tmp/explicit"))
    );
    assert_eq!(
      resolve_prover_cache_from(None, Some("0"), Some("/tmp/alias")),
      None
    );
    assert_eq!(
      resolve_prover_cache_from(None, Some("/tmp/primary"), Some("/tmp/alias")),
      Some(PathBuf::from("/tmp/primary"))
    );
    assert_eq!(
      resolve_prover_cache_from(None, Some("  "), Some("/tmp/alias")),
      Some(PathBuf::from("/tmp/alias"))
    );
    assert_eq!(resolve_prover_cache_from(None, None, Some("off")), None);
  }

  #[test]
  fn cuda_disables_auto_disk_defaults_for_v6_and_v6_zk_while_honoring_overrides()
   {
    assert!(!auto_disk_defaults_for(ShrinkMode::Stark128, Some(0)));
    assert!(auto_disk_defaults_for(ShrinkMode::Stark128, None));
    assert!(!auto_disk_defaults_for(ShrinkMode::Stark128Zk, Some(0)));
    assert!(auto_disk_defaults_for(ShrinkMode::Stark128Zk, None));

    assert_eq!(
      resolve_prover_cache_from_with_default(None, None, None, false),
      None
    );
    assert!(
      resolve_prover_cache_from_with_default(None, None, None, true).is_some()
    );
    assert_eq!(
      resolve_prover_cache_from_with_default(
        Some(Path::new("/tmp/explicit")),
        None,
        None,
        false
      ),
      Some(PathBuf::from("/tmp/explicit"))
    );
    assert_eq!(
      resolve_prover_cache_from_with_default(
        None,
        Some("/tmp/primary"),
        None,
        false
      ),
      Some(PathBuf::from("/tmp/primary"))
    );
    assert_eq!(
      resolve_prover_cache_from_with_default(
        None,
        None,
        Some("/tmp/alias"),
        false
      ),
      Some(PathBuf::from("/tmp/alias"))
    );
  }
}
