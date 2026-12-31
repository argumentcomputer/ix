//! Option D2 (`WHIR-in-WHIR`) Option A (`m_4 = 23`, `< 512,000 B` Transparent /
//! `< 560,000 B` ZK) bound `CertiWHIR` compression & `WhirEnvelopeHeaderV2` wire
//! codec for `ix-prover`.
//!
//! Matches `whir-d2-interface-spec.md` §0–§8, W1/W3's certified `Cryptix.CertiWHIR.Params`,
//! W2's `whir-prover` (`Hop3V7AggrAir` + `Hop4WhirVerAir` + `WhirEnvelopeHeaderV2`),
//! W3's `Cryptix.CertiWHIR.Hop4Air`, and Lean `Ix.Cert.Whir.EnvelopeV2` **100% bit-for-bit**.
//!
//! Wired live to `whir-prover`'s unforgeable `Hop 3` (`PROG_VERIFY_BATCH_V7`) and
//! `Hop 4` (`WhirVerAir` direct & `Hop 4a -> Hop 4b` bridged) provers and verifiers via
//! [`LiveW2ProverBackend`] and [`WhirD2Compressor::with_live_backend`].

use std::fmt;

use multi_stark::p3_adapter::domain_blake2b::Blake2bDomain;
use stark_key::security::check_v7_zk_seed;
use whir_prover::field_ext5::{bytes_to_digest64, digest64_to_bytes};
pub use whir_prover::{
  Digest64, HEADER_TRANSPARENT as WHIR_TRANSPARENT_HEADER,
  HEADER_ZK as WHIR_ZK_HEADER, Hop3RomSpec, IX_VERSION as WHIR_IX_VERSION,
  WhirBackend, WhirDomain, WhirParams,
};

use crate::whir::{WhirDevice, WhirMode};

/// Fixed byte length of the `WhirEnvelopeHeaderV2` outer header (`141 B`).
pub const WHIR_ENVELOPE_HEADER_V2_LEN: usize = 141;

/// Bound Option D2 `CertiWHIR` envelope schema version (`2`; rejects `v1` stubs fail-closed).
pub const WHIR_ENVELOPE_VERSION_V2: u8 = 2;

/// Strict `< 500 KiB` (`< 512,000 B`) total envelope ceiling for `F9 04` Transparent envelopes.
pub const WHIR_MAX_TRANSPARENT_ENVELOPE_BYTES: usize =
  whir_prover::WHIR_MAX_TRANSPARENT_ENVELOPE_BYTES;

/// Strict `< 550 KiB` (`< 560,000 B`) total envelope ceiling for `F9 05` ZK envelopes (Option A).
pub const WHIR_MAX_ENVELOPE_BYTES: usize = whir_prover::WHIR_MAX_ENVELOPE_BYTES;

/// Mode-specific strict envelope byte cap (`< 512,000 B` for `F9 04` Transparent,
/// `< 560,000 B` for `F9 05` ZK), matching `wire.rs` & `EnvelopeV2.lean` bit-for-bit.
#[inline]
pub const fn max_envelope_bytes_for_mode(zk: bool) -> usize {
  if zk { WHIR_MAX_ENVELOPE_BYTES } else { WHIR_MAX_TRANSPARENT_ENVELOPE_BYTES }
}

/// Extension field degree byte (`5` = `GoldilocksExt5 = Fp[X] / (X^5 - 3)`).
pub const EXT_DEGREE_FP5: u8 = 5;

/// Per-leaf keyed `BLAKE2b-512` salt width (`64 B`) in `F9 05` ZK mode.
pub const ZK_LEAF_SALT_BYTES: usize = 64;

/// Header byte representation of [`ZK_LEAF_SALT_BYTES`] (`64`).
pub const ZK_LEAF_SALT_BYTES_U8: u8 = 64;
const _: () = assert!(ZK_LEAF_SALT_BYTES_U8 as usize == ZK_LEAF_SALT_BYTES);

/// Locked production Option A `Hop 4` / `Hop 4b` hypercube log-rows (`m_4 = 23`;
/// `~525.9/527.5 KiB < 560,000 B` ZK, `~449.2/460.3 KiB < 512,000 B` `S=1` trans).
pub const WHIR_PROD_LOG_N: u16 = 23;

/// Locked production Path I `Hop 4` / `Hop 4a` transparent bridge log-rows (`m = 24`;
/// `~486 KiB` `v7-J`, `~499 KiB` `CDHZ25`, `qpow = 32`, strictly `< 500 KiB`).
pub const WHIR_PROD_M24_LOG_N: u16 = 24;

/// Locked `query_pow_bits` (`32`) for Path I `m = 24` transparent `Hop 4` / `Hop 4a`.
pub const WHIR_PROD_M24_TRANS_QPOW: u8 = 32;

/// Locked production `Hop 4` base-field columns (`C = 20`).
pub const WHIR_PROD_NUM_COLS: u8 = 20;

/// Maximum `aggregation-v7` shard count accepted directly by `Hop 3` (`S <= 8`).
pub const HOP3_MAX_SHARDS: usize = 8;

/// Fixed `CoreChipAir` v2 `d_pub` ROM-digest IO base (`0x1_0000 = 65536`, §7.5).
pub const ROM_IO_BASE: u64 = 0x1_0000;

/// Goldilocks prime modulus `p = 2^64 - 2^32 + 1`.
const GOLDILOCKS_P: u64 = 0xFFFF_FFFF_0000_0001;

/// Domain-separation prefix for `hop3VkDigest64` (`18 B`, §4.1).
pub const HOP3_VK_DIGEST_DOMAIN: &[u8; 18] = b"ix/whir/hop3vk/v2\0";

/// Domain-separation prefix for `hop4aVkDigest64` (`19 B`, Path I `m=24` transparent bridge).
pub const HOP4A_VK_DIGEST_DOMAIN: &[u8; 19] = b"ix/whir/hop4avk/v2\0";

/// Domain-separation prefix for `Hop 4` `pub_io_bytes` (`16 B`, §4.1).
pub const HOP4_PUB_IO_DOMAIN: &[u8; 16] = b"ix/whir/hop4/v2\0";

/// Domain-separation prefix for `Hop 3` `pub_io_bytes` (`16 B`, §3.2).
pub const HOP3_PUB_IO_DOMAIN: &[u8; 16] = b"ix/whir/hop3/v2\0";

/// Pinned Option 1A (`DOM_V7_VK_AUTH`) `aggregation-v7` authenticated VK hex digest from `tools/formal-aiur.keys` (§3.1).
pub const AGGREGATION_V7_VK64_HEX: &str = "2c7f02f75e2826c3146373c47b39da7326ba06089075e4c447774f96aa2cce9c3fe0ea35790c7d15ade36f04f342054986a61d0aa37ea17f12a350efc3394502";

/// Pinned Option 1A (`DOM_V7_VK_AUTH`) `aggregation-v7-a` authenticated VK hex digest from `tools/formal-aiur.keys` (§3.1).
pub const AGGREGATION_V7_A_VK64_HEX: &str = "00a0545cb6ce712d067efbc96e26111c7a811b6ec973f192a2c926ea2031a3b9ed7d8136abbed9c396783beeb373f1336c46570f74f178435885b2f9565ceabd";

/// Pinned Option 1A (`DOM_V7_VK_AUTH`) `hop25-tiling2-v7-a` (`FixedHopV7Full` narrow-tiling shrinker for `aggregation-v7-a`) authenticated VK hex digest from `tools/formal-aiur.keys`.
pub const HOP25_TILING2_V7_A_VK64_HEX: &str = "e29c1245a7537e14dbc3ef8315f61074bf2e48a0183620fb2ef5d889ba41345c90ac13dc318bf501686bb36df2603103658ae6a7acbe8698272eda3192a5fcb6";

/// Pinned Option 1A (`DOM_V7_VK_AUTH`) `aggregation-v7-c` authenticated VK hex digest from `tools/formal-aiur.keys` (§3.1).
pub const AGGREGATION_V7_C_VK64_HEX: &str = "40d039f0d30b9ce5eda586e7551edcc78ceb4748cf708857602c2e86d5d34d8891c517162525b0cb9db9a401e0ce8ec0626e98bbef5424d31353de1a90abb88e";

/// Pinned Option 1A (`DOM_V7_VK_AUTH`) `hop25-tiling2-v7-c` (`FixedHopV7Full` narrow-tiling shrinker for `aggregation-v7-c`) authenticated VK hex digest from `tools/formal-aiur.keys`.
pub const HOP25_TILING2_V7_C_VK64_HEX: &str = "2bee9f707b099b568fb936e500ff9258aadd61bafcb44ea124923308387bc34d3d58da8b9d87d952ae2a5bc50ed6ac9ec70fc564d139fdf41dcfd7d5b7dbe65f";

/// Optional alias for Option 1A (`DOM_V7_VK_AUTH`) `aggregation-v7-c` authenticated VK slot.
pub const AGGREGATION_V7_C_VK64_HEX_OPT: Option<&str> = Some(AGGREGATION_V7_C_VK64_HEX);

/// Optional alias for Option 1A (`DOM_V7_VK_AUTH`) `hop25-tiling2-v7-c` authenticated VK slot.
pub const HOP25_TILING2_V7_C_VK64_HEX_OPT: Option<&str> = Some(HOP25_TILING2_V7_C_VK64_HEX);

/// Structured error type for Option D2 `WhirEnvelopeHeaderV2` coding, validation, and proving.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WhirD2Error {
  TruncatedHeader { needed: usize, available: usize },
  EnvelopeOversized { size: usize, cap: usize },
  InvalidHeader { got: [u8; 4] },
  InvalidExtDegree(u8),
  InvalidPreset(u8),
  InvalidGeometry { log_n: u16, num_cols: u8, query_pow_bits: u8 },
  ReservedFlagsNonZero(u8),
  InvalidHop3Tier(u8),
  UnsupportedEnvelopeVersion(u8),
  MissingFixedOuterShape,
  InvalidSaltBytes { zk: bool, got: u8 },
  InvalidShardCount(usize),
  UnpinnedInnerVk(String),
  InnerVkMismatch,
  ClaimDigestMismatch,
  MalformedV7Key(String),
  MalformedClaims(String),
  InnerFramingError(String),
  TrailingBytes(usize),
  InvalidConfig(String),
  BackendNotLinked(&'static str),
  BackendFailed(String),
}

impl fmt::Display for WhirD2Error {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::TruncatedHeader { needed, available } => {
        write!(f, "WhirEnvelopeHeaderV2 truncated ({available} < {needed} B)")
      },
      Self::EnvelopeOversized { size, cap } => {
        write!(f, "WhirEnvelopeHeaderV2 size {size} B violates strict < {cap} B cap")
      },
      Self::InvalidHeader { got } => {
        write!(f, "invalid CertiWHIR v2 prefix {got:02X?} (expected F9 04|05 00 06)")
      },
      Self::InvalidExtDegree(b) => write!(f, "unsupported extDegree {b} (expected 5)"),
      Self::InvalidPreset(b) => write!(f, "unknown Hop4Preset code {b} (expected 1 or 2)"),
      Self::InvalidGeometry { log_n, num_cols, query_pow_bits } => write!(
        f,
        "invalid Hop-4 geometry (logN={log_n}, numCols={num_cols}, qpow={query_pow_bits})"
      ),
      Self::ReservedFlagsNonZero(fl) => {
        write!(f, "reserved WhirEnvelopeHeaderV2 flag bits nonzero (0x{fl:02X})")
      },
      Self::InvalidHop3Tier(bits) => {
        write!(f, "invalid Hop3Tier bits {bits} in flags (expected 0, 1, or 2)")
      },
      Self::UnsupportedEnvelopeVersion(v) => write!(
        f,
        "unsupported envelopeVersion {v} (v1 stubs rejected fail-closed; expected v2)"
      ),
      Self::MissingFixedOuterShape => {
        write!(f, "F9 05 ZK envelope requires fixedOuterShape=1")
      },
      Self::InvalidSaltBytes { zk, got } => write!(
        f,
        "invalid saltBytes {got} for {} envelope",
        if *zk { "ZK" } else { "transparent" }
      ),
      Self::InvalidShardCount(s) => write!(
        f,
        "Hop 3 directly supports 1..={HOP3_MAX_SHARDS} shards (got {s}); shrink via Shape 1 first"
      ),
      Self::UnpinnedInnerVk(hex) => {
        write!(f, "innerVkDigest64 {hex} is not a frozen aggregation-v7{{,-a,-c}}-vk64 pin")
      },
      Self::InnerVkMismatch => write!(f, "envelope innerVkDigest64 mismatch"),
      Self::ClaimDigestMismatch => write!(f, "envelope claimDigest64 mismatch"),
      Self::MalformedV7Key(msg) => write!(f, "malformed Pure v7 layout-8 VK: {msg}"),
      Self::MalformedClaims(msg) => write!(f, "malformed bincode claims: {msg}"),
      Self::InnerFramingError(msg) => write!(f, "invalid Hop-4 inner envelope framing: {msg}"),
      Self::TrailingBytes(extra) => {
        write!(f, "Hop-4 inner envelope carries {extra} trailing byte(s)")
      },
      Self::InvalidConfig(msg) => write!(f, "invalid Option D2 config: {msg}"),
      Self::BackendNotLinked(msg) => write!(f, "Option D2 prover backend not yet linked: {msg}"),
      Self::BackendFailed(msg) => write!(f, "Option D2 backend failed: {msg}"),
    }
  }
}

impl std::error::Error for WhirD2Error {}

/// Locked 128-bit PQ Option D2 `Hop 4` security preset (`whir-d2-interface-spec.md` §5).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Hop4Preset {
  /// `1`: `v7-J` dyadic Johnson (`qpow = 32` ZK, `28` trans; `488.39 KiB` ZK).
  V7J = 1,
  /// `2`: `CDHZ25` 128-bit PQ QROM (`qpow = 34` ZK, `28` trans; `~495.1 KiB` ZK).
  Cdhz25 = 2,
}

impl Hop4Preset {
  #[inline]
  pub const fn code(self) -> u8 {
    self as u8
  }

  #[inline]
  pub const fn from_code(b: u8) -> Option<Self> {
    match b {
      1 => Some(Self::V7J),
      2 => Some(Self::Cdhz25),
      _ => None,
    }
  }

  #[inline]
  pub const fn name(self) -> &'static str {
    match self {
      Self::V7J => "v7-J",
      Self::Cdhz25 => "CDHZ25",
    }
  }

  pub fn parse(raw: &str) -> Result<Self, WhirD2Error> {
    match raw.to_ascii_lowercase().as_str() {
      "v7-j" | "v7j" => Ok(Self::V7J),
      "cdhz25" => Ok(Self::Cdhz25),
      other => Err(WhirD2Error::InvalidConfig(format!(
        "unknown Hop4Preset {other:?} (expected `v7-j` or `cdhz25`)"
      ))),
    }
  }

  #[inline]
  pub const fn to_wire_preset(self) -> whir_prover::WhirEnvelopePreset {
    match self {
      Self::V7J => whir_prover::WhirEnvelopePreset::V7J,
      Self::Cdhz25 => whir_prover::WhirEnvelopePreset::Cdhz25,
    }
  }

  #[inline]
  pub const fn from_wire_preset(p: whir_prover::WhirEnvelopePreset) -> Self {
    match p {
      whir_prover::WhirEnvelopePreset::V7J => Self::V7J,
      whir_prover::WhirEnvelopePreset::Cdhz25 => Self::Cdhz25,
    }
  }

  /// Locked production `query_pow_bits` (`32` for `v7-J` ZK, `34` for `CDHZ25` ZK, `28` trans).
  #[inline]
  pub const fn expected_prod_query_pow_bits(self, zk: bool) -> u8 {
    if zk {
      match self {
        Self::V7J => 32,
        Self::Cdhz25 => 34,
      }
    } else {
      28
    }
  }

  /// Certified Option A (`m_4 = 23`, `#1295`) production `Hop 4` `WhirParams`,
  /// delegating directly to `whir_prover::hop4_params_for_preset`.
  pub fn hop4_whir_params(self, mode: WhirMode) -> WhirParams {
    whir_prover::hop4_params_for_preset(mode.is_zk(), self.to_wire_preset())
  }

  /// Kernel-certified (`#1276`) Path I transparent `m = 24` `Hop 4` / `Hop 4a` bridge `WhirParams`,
  /// delegating directly to `whir_prover::hop4a_m24_params_for_preset`.
  pub fn hop4_m24_transparent_params(self) -> WhirParams {
    whir_prover::hop4a_m24_params_for_preset(self.to_wire_preset())
  }
}

/// `Hop 3` shard-capacity tier encoded in `WhirEnvelopeHeaderV2.flags` bits `1..2`.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Hop3Tier {
  /// `0`: General `S <= 8` shards (`m = 27`).
  Shards8 = 0,
  /// `1`: Single-shard fast path `S = 1` (`m = 24`).
  Shard1 = 1,
  /// `2`: Mid-scale `S <= 5` shards (`m = 26`, covers `Init-32` & `Mathlib-128`).
  Shards5 = 2,
}

impl Hop3Tier {
  #[inline]
  pub const fn code(self) -> u8 {
    self as u8
  }

  #[inline]
  pub const fn from_code(b: u8) -> Option<Self> {
    match b {
      0 => Some(Self::Shards8),
      1 => Some(Self::Shard1),
      2 => Some(Self::Shards5),
      _ => None,
    }
  }

  #[inline]
  pub const fn name(self) -> &'static str {
    match self {
      Self::Shards8 => "s8",
      Self::Shard1 => "s1",
      Self::Shards5 => "s5",
    }
  }

  #[inline]
  pub const fn max_shards(self) -> usize {
    match self {
      Self::Shards8 => 8,
      Self::Shard1 => 1,
      Self::Shards5 => 5,
    }
  }

  /// Capacity rank (`Shard1 < Shards5 < Shards8`) for taking the larger of shard-based and trace-based tiers.
  #[inline]
  pub const fn capacity_rank(self) -> u8 {
    match self {
      Self::Shard1 => 0,
      Self::Shards5 => 1,
      Self::Shards8 => 2,
    }
  }

  /// Parse a CLI `Hop3Tier` flag (`s1`, `s5`, `s8`).
  pub fn parse(raw: &str) -> Result<Self, WhirD2Error> {
    match raw.to_ascii_lowercase().as_str() {
      "s1" | "1" | "shard1" => Ok(Self::Shard1),
      "s5" | "5" | "shards5" => Ok(Self::Shards5),
      "s8" | "8" | "shards8" => Ok(Self::Shards8),
      other => Err(WhirD2Error::InvalidConfig(format!(
        "unknown Hop3Tier {other:?} (expected `s1`, `s5`, or `s8`)"
      ))),
    }
  }

  /// Automatic minimal `Hop 3` tier selector (`S = 1 -> s1`, `2..=5 -> s5`, `6..=8 -> s8`).
  pub const fn select_for_shards(shards: usize) -> Result<Self, WhirD2Error> {
    match shards {
      1 => Ok(Self::Shard1),
      2..=5 => Ok(Self::Shards5),
      6..=8 => Ok(Self::Shards8),
      other => Err(WhirD2Error::InvalidShardCount(other)),
    }
  }

  #[inline]
  pub const fn to_wire_tier(self) -> whir_prover::Hop3Tier {
    match self {
      Self::Shards8 => whir_prover::Hop3Tier::Shards8,
      Self::Shard1 => whir_prover::Hop3Tier::Shard1,
      Self::Shards5 => whir_prover::Hop3Tier::Shards5,
    }
  }

  #[inline]
  pub const fn from_wire_tier(t: whir_prover::Hop3Tier) -> Self {
    match t {
      whir_prover::Hop3Tier::Shards8 => Self::Shards8,
      whir_prover::Hop3Tier::Shard1 => Self::Shard1,
      whir_prover::Hop3Tier::Shards5 => Self::Shards5,
    }
  }

  /// Certified W1/W2 Path I transparent `Hop 3` `WhirParams`,
  /// delegating directly to `whir_prover::hop3_params_for_tier`.
  pub fn hop3_whir_params(self) -> WhirParams {
    whir_prover::hop3_params_for_tier(self.to_wire_tier())
  }
}

/// Frozen pinned Option 1A (`DOM_V7_VK_AUTH`) Pure Protocol `v7` inner programs (`tools/formal-aiur.keys` §3.1).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum PinnedAggrV7Vk {
  AggregationV7,
  AggregationV7A,
  AggregationV7C,
  Hop25Tiling2V7A,
  Hop25Tiling2V7C,
}

impl PinnedAggrV7Vk {
  pub const ALL: [Self; 5] = [
    Self::AggregationV7,
    Self::AggregationV7A,
    Self::AggregationV7C,
    Self::Hop25Tiling2V7A,
    Self::Hop25Tiling2V7C,
  ];

  #[inline]
  pub const fn program_name(self) -> &'static str {
    match self {
      Self::AggregationV7 => "aggregation-v7",
      Self::AggregationV7A => "aggregation-v7-a",
      Self::AggregationV7C => "aggregation-v7-c",
      Self::Hop25Tiling2V7A => "hop25-tiling2-v7-a",
      Self::Hop25Tiling2V7C => "hop25-tiling2-v7-c",
    }
  }

  /// True iff this pinned inner VK is a `Hop 2.5` narrow-tiling shrinker (`FixedHopV7Full`).
  #[inline]
  pub const fn is_hop25(self) -> bool {
    matches!(self, Self::Hop25Tiling2V7A | Self::Hop25Tiling2V7C)
  }

  #[inline]
  pub const fn hex(self) -> &'static str {
    match self {
      Self::AggregationV7 => AGGREGATION_V7_VK64_HEX,
      Self::AggregationV7A => AGGREGATION_V7_A_VK64_HEX,
      Self::AggregationV7C => AGGREGATION_V7_C_VK64_HEX,
      Self::Hop25Tiling2V7A => HOP25_TILING2_V7_A_VK64_HEX,
      Self::Hop25Tiling2V7C => HOP25_TILING2_V7_C_VK64_HEX,
    }
  }

  pub fn digest64(self) -> Digest64 {
    digest64_from_hex(self.hex()).expect("compile-time pinned hex digest is valid")
  }

  pub fn from_digest64(d: &Digest64) -> Option<Self> {
    Self::ALL.into_iter().find(|p| &p.digest64() == d)
  }
}

/// Returns `true` iff `d` matches a pinned `Hop 2.5` narrow-tiling shrinker VK
/// (`hop25-tiling2-v7-a` or optional `hop25-tiling2-v7-c` once populated).
pub fn is_pinned_hop25_vk64(d: &Digest64) -> bool {
  if PinnedAggrV7Vk::from_digest64(d).is_some_and(PinnedAggrV7Vk::is_hop25) {
    return true;
  }
  if let Some(hex) = HOP25_TILING2_V7_C_VK64_HEX_OPT
    && digest64_from_hex(hex).is_ok_and(|pin| &pin == d)
  {
    return true;
  }
  false
}

/// Returns `true` iff `d` matches one of the frozen Option 1A (`DOM_V7_VK_AUTH`) pinned inner VKs
/// (including optional `aggregation-v7-c` / `hop25-tiling2-v7-c` slots once populated).
pub fn is_pinned_aggr_v7_vk64(d: &Digest64) -> bool {
  if PinnedAggrV7Vk::from_digest64(d).is_some() {
    return true;
  }
  for opt_hex in [AGGREGATION_V7_C_VK64_HEX_OPT, HOP25_TILING2_V7_C_VK64_HEX_OPT] {
    if let Some(hex) = opt_hex
      && digest64_from_hex(hex).is_ok_and(|pin| &pin == d)
    {
      return true;
    }
  }
  false
}

/// Parses a 128-char hex string into a canonical `Digest64`.
pub fn digest64_from_hex(hex: &str) -> Result<Digest64, WhirD2Error> {
  if hex.len() != 128 {
    return Err(WhirD2Error::InvalidConfig(format!(
      "expected 128-char Digest64 hex, got {} chars",
      hex.len()
    )));
  }
  let raw = hex.as_bytes();
  let mut bytes = [0u8; 64];
  let nibble = |b: u8| -> Result<u8, WhirD2Error> {
    match b {
      b'0'..=b'9' => Ok(b - b'0'),
      b'a'..=b'f' => Ok(b - b'a' + 10),
      b'A'..=b'F' => Ok(b - b'A' + 10),
      other => Err(WhirD2Error::InvalidConfig(format!("invalid hex byte 0x{other:02X}"))),
    }
  };
  for i in 0..64usize {
    bytes[i] = (nibble(raw[2 * i])? << 4) | nibble(raw[2 * i + 1])?;
  }
  Ok(bytes_to_digest64(&bytes))
}

/// Formats a `Digest64` as 128 lowercase hex characters (matching Lean `Digest64.toHex`).
pub fn digest64_to_hex(d: &Digest64) -> String {
  const HEX: &[u8; 16] = b"0123456789abcdef";
  let bytes = digest64_to_bytes(d);
  let mut out = String::with_capacity(128);
  for b in bytes {
    out.push(HEX[(b >> 4) as usize] as char);
    out.push(HEX[(b & 0x0f) as usize] as char);
  }
  out
}

/// Extracts and header-checks the 64-byte raw `*-vk64` (`vkBytes[6..70)`) from dense layout-8
/// Pure Protocol `v7` verifying-key bytes (used by `F9 00` headers; for `Hop 3` / `CertiWHIR` v2,
/// use [`extract_v7_vk_auth64_from_key_bytes`] which binds `prep_commit` and FRI params!).
pub fn extract_v7_vk64_from_key_bytes(vk_bytes: &[u8]) -> Result<Digest64, WhirD2Error> {
  if vk_bytes.len() < 70 {
    return Err(WhirD2Error::MalformedV7Key(format!(
      "layout-8 VK truncated ({} < 70 B)",
      vk_bytes.len()
    )));
  }
  let version = u16::from_le_bytes([vk_bytes[0], vk_bytes[1]]);
  let ext_deg = u16::from_le_bytes([vk_bytes[2], vk_bytes[3]]);
  let batching = u16::from_le_bytes([vk_bytes[4], vk_bytes[5]]);
  if version != 8 || ext_deg != 5 || batching != 1 {
    return Err(WhirD2Error::MalformedV7Key(format!(
      "unexpected layout-8 header (version={version}, ext_deg={ext_deg}, batching={batching})"
    )));
  }
  let arr: [u8; 64] = vk_bytes[6..70].try_into().unwrap();
  Ok(bytes_to_digest64(&arr))
}

/// Strictly decodes dense layout-8 Pure Protocol `v7` verifying-key bytes and computes the
/// Option 1A (`DOM_V7_VK_AUTH`, `"ix/v7/vk/auth\0\0\0"`) authenticated VK digest binding
/// `v7_vk_digest_64`, `stage_1_pinning`, `cap_height`, ALL FRI params, `n_circ`, per-circuit
/// `(prep_h, prep_idx, num_publics=20)`, `has_prep`, and `prep_commit`.
pub fn extract_v7_vk_auth64_from_key_bytes(
  vk_bytes: &[u8],
  enforce_cdhz25_floor: bool,
) -> Result<Digest64, WhirD2Error> {
  let sys = whir_prover::decode_v7_key_bytes(vk_bytes, enforce_cdhz25_floor)
    .map_err(|e| WhirD2Error::MalformedV7Key(format!("{e:?}")))?;
  Ok(sys.vk_auth_digest_64())
}

/// Decodes bincode `Vec<Vec<Val>>` claims strictly (`< p`, exact EOF) and computes the
/// canonical framed 64-byte `v7ClaimDigest64` (`Blake2bDomain::V7Claim`,
/// `"ix/v7/claim/dig\0"`, over `u64le(claims.len()) || concat_row (u64le(row.len()) ||
/// concat_v u64le(v))`) matching `whir_prover::v7_claim_digest_64_from_claims` and Lean
/// `Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes` bit-for-bit.
pub fn v7_claim_digest64_from_bincode(claims_bytes: &[u8]) -> Result<Digest64, WhirD2Error> {
  let read_u64 = |pos: &mut usize| -> Result<u64, WhirD2Error> {
    let end = pos
      .checked_add(8)
      .ok_or_else(|| WhirD2Error::MalformedClaims("offset overflow".into()))?;
    if end > claims_bytes.len() {
      return Err(WhirD2Error::MalformedClaims(format!(
        "truncated bincode claims at offset {}",
        *pos
      )));
    }
    let arr: [u8; 8] = claims_bytes[*pos..end].try_into().unwrap();
    *pos = end;
    Ok(u64::from_le_bytes(arr))
  };
  let mut pos = 0usize;
  let num_claims = usize::try_from(read_u64(&mut pos)?)
    .map_err(|_err| WhirD2Error::MalformedClaims("claim count overflow".into()))?;
  if num_claims > 65_536 {
    return Err(WhirD2Error::MalformedClaims(format!(
      "claim count {num_claims} exceeds limit"
    )));
  }
  for _ in 0..num_claims {
    let row_len = usize::try_from(read_u64(&mut pos)?)
      .map_err(|_err| WhirD2Error::MalformedClaims("claim row length overflow".into()))?;
    if row_len > 65_536 {
      return Err(WhirD2Error::MalformedClaims(format!(
        "claim row length {row_len} exceeds limit"
      )));
    }
    for _ in 0..row_len {
      let w = read_u64(&mut pos)?;
      if w >= GOLDILOCKS_P {
        return Err(WhirD2Error::MalformedClaims(format!(
          "non-canonical Goldilocks word {w}"
        )));
      }
    }
  }
  if pos != claims_bytes.len() {
    return Err(WhirD2Error::MalformedClaims(format!(
      "trailing {} byte(s) in bincode claims",
      claims_bytes.len() - pos
    )));
  }
  // Strictly validated canonical bincode `Vec<Vec<Val>>` bytes are bit-identical
  // to `u64le(claims.len()) || concat_row (u64le(row.len()) || concat_v u64le(v))`.
  let dig = Blake2bDomain::V7Claim.hash_bytes(claims_bytes);
  Ok(bytes_to_digest64(&dig))
}

/// Canonical `141`-byte `WhirEnvelopeHeaderV2` matching Lean `Ix.Cert.Whir.WhirEnvelopeHeaderV2`
/// and Path I (`flags` bit 3 = `via_m24_bridge`) bit-for-bit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WhirEnvelopeHeaderV2 {
  pub zk: bool,
  pub preset: Hop4Preset,
  pub log_n: u16,
  pub query_pow_bits: u8,
  pub num_cols: u8,
  pub fixed_outer_shape: bool,
  pub hop3_tier: Hop3Tier,
  /// `flags` bit 3 (`0x08`): `true` when `Hop 4b` (`m=23`) verifies `Hop 4a` (`m=24` transparent bridge).
  pub via_m24_bridge: bool,
  pub salt_bytes: u8,
  pub inner_vk_digest_64: Digest64,
  pub claim_digest_64: Digest64,
}

impl WhirEnvelopeHeaderV2 {
  /// Constructs a locked Path I production `WhirEnvelopeHeaderV2`:
  /// - `hop3_tier == Shard1` (`S = 1`): direct 1-hop `log_n = 22`, `via_m24_bridge = false`.
  /// - `hop3_tier ∈ {Shards5, Shards8}` (`S = 2..8`):
  ///   - `zk = true` (`F9 05`): `log_n = 22`, `via_m24_bridge = true` (`488.4 / 495.1 KiB`).
  ///   - `zk = false` (`F9 04`): `log_n = 24`, `qpow = 32`, `via_m24_bridge = false` (`486 / 499 KiB`).
  pub const fn new_prod(
    zk: bool,
    preset: Hop4Preset,
    hop3_tier: Hop3Tier,
    inner_vk_digest_64: Digest64,
    claim_digest_64: Digest64,
  ) -> Self {
    let needs_bridge = !matches!(hop3_tier, Hop3Tier::Shard1);
    let log_n = if zk || !needs_bridge { WHIR_PROD_LOG_N } else { WHIR_PROD_M24_LOG_N };
    let query_pow_bits = if !zk && needs_bridge {
      WHIR_PROD_M24_TRANS_QPOW
    } else {
      preset.expected_prod_query_pow_bits(zk)
    };
    Self {
      zk,
      preset,
      log_n,
      query_pow_bits,
      num_cols: WHIR_PROD_NUM_COLS,
      fixed_outer_shape: true,
      hop3_tier,
      via_m24_bridge: zk && needs_bridge,
      salt_bytes: if zk { ZK_LEAF_SALT_BYTES_U8 } else { 0 },
      inner_vk_digest_64,
      claim_digest_64,
    }
  }

  /// Constructs a direct `m_4 = 23` (`via_m24_bridge = false`) production `WhirEnvelopeHeaderV2`.
  pub const fn new_prod_direct_m23(
    zk: bool,
    preset: Hop4Preset,
    hop3_tier: Hop3Tier,
    inner_vk_digest_64: Digest64,
    claim_digest_64: Digest64,
  ) -> Self {
    Self {
      zk,
      preset,
      log_n: WHIR_PROD_LOG_N,
      query_pow_bits: preset.expected_prod_query_pow_bits(zk),
      num_cols: WHIR_PROD_NUM_COLS,
      fixed_outer_shape: true,
      hop3_tier,
      via_m24_bridge: false,
      salt_bytes: if zk { ZK_LEAF_SALT_BYTES_U8 } else { 0 },
      inner_vk_digest_64,
      claim_digest_64,
    }
  }

  /// Locked Option A / Path I production geometry check matching Lean
  /// `WhirEnvelopeHeaderV2.geometryValid` bit-for-bit.
  /// Transparent `F9 04` envelopes unconditionally reject `via_m24_bridge = true`,
  /// and production `Hop3Tier::Shard1` (`S = 1`) rejects redundant `via_m24_bridge = true` (P2-4).
  #[inline]
  const fn geometry_valid(
    enforce_prod_geometry: bool,
    zk: bool,
    preset: Hop4Preset,
    hop3_tier: Hop3Tier,
    log_n: u16,
    num_cols: u8,
    query_pow_bits: u8,
    via_m24_bridge: bool,
  ) -> bool {
    if enforce_prod_geometry {
      if num_cols != WHIR_PROD_NUM_COLS {
        return false;
      }
      if zk {
        !(matches!(hop3_tier, Hop3Tier::Shard1) && via_m24_bridge)
          && log_n == WHIR_PROD_LOG_N
          && query_pow_bits == preset.expected_prod_query_pow_bits(true)
      } else {
        !via_m24_bridge
          && ((log_n == WHIR_PROD_LOG_N
            && query_pow_bits == preset.expected_prod_query_pow_bits(false))
            || (log_n == WHIR_PROD_M24_LOG_N && query_pow_bits == WHIR_PROD_M24_TRANS_QPOW))
      }
    } else {
      log_n > 0 && log_n <= 30 && num_cols > 0 && query_pow_bits < 64 && (zk || !via_m24_bridge)
    }
  }

  /// Encodes into exact `141` canonical wire bytes.
  pub fn encode(
    &self,
    enforce_prod_geometry: bool,
  ) -> Result<[u8; WHIR_ENVELOPE_HEADER_V2_LEN], WhirD2Error> {
    if self.zk && !self.fixed_outer_shape {
      return Err(WhirD2Error::MissingFixedOuterShape);
    }
    if self.zk && self.salt_bytes as usize != ZK_LEAF_SALT_BYTES {
      return Err(WhirD2Error::InvalidSaltBytes { zk: true, got: self.salt_bytes });
    }
    if !self.zk && self.salt_bytes != 0 {
      return Err(WhirD2Error::InvalidSaltBytes { zk: false, got: self.salt_bytes });
    }
    if !Self::geometry_valid(
      enforce_prod_geometry,
      self.zk,
      self.preset,
      self.hop3_tier,
      self.log_n,
      self.num_cols,
      self.query_pow_bits,
      self.via_m24_bridge,
    ) {
      return Err(WhirD2Error::InvalidGeometry {
        log_n: self.log_n,
        num_cols: self.num_cols,
        query_pow_bits: self.query_pow_bits,
      });
    }

    let mut out = [0u8; WHIR_ENVELOPE_HEADER_V2_LEN];
    let hdr4 = if self.zk { WHIR_ZK_HEADER } else { WHIR_TRANSPARENT_HEADER };
    out[0..4].copy_from_slice(&hdr4);
    out[4] = EXT_DEGREE_FP5;
    out[5] = self.preset.code();
    out[6..8].copy_from_slice(&self.log_n.to_le_bytes());
    out[8] = self.query_pow_bits;
    out[9] = self.num_cols;
    out[10] = u8::from(self.fixed_outer_shape)
      | (self.hop3_tier.code() << 1)
      | (u8::from(self.via_m24_bridge) << 3);
    out[11] = WHIR_ENVELOPE_VERSION_V2;
    out[12] = self.salt_bytes;
    out[13..77].copy_from_slice(&digest64_to_bytes(&self.inner_vk_digest_64));
    out[77..141].copy_from_slice(&digest64_to_bytes(&self.claim_digest_64));
    Ok(out)
  }

  /// Decodes and validates a `141`-byte `WhirEnvelopeHeaderV2` fail-closed.
  /// Enforces **strict** mode-aware caps when `enforce_cap = true`:
  /// `< 512,000 B` for `F9 04` Transparent, `< 560,000 B` for `F9 05` ZK (Option A `#1295`).
  pub fn decode(
    bytes: &[u8],
    enforce_prod_geometry: bool,
    enforce_cap: bool,
  ) -> Result<Self, WhirD2Error> {
    if bytes.len() < WHIR_ENVELOPE_HEADER_V2_LEN {
      return Err(WhirD2Error::TruncatedHeader {
        needed: WHIR_ENVELOPE_HEADER_V2_LEN,
        available: bytes.len(),
      });
    }
    if enforce_cap && bytes.len() >= WHIR_MAX_ENVELOPE_BYTES {
      return Err(WhirD2Error::EnvelopeOversized {
        size: bytes.len(),
        cap: WHIR_MAX_ENVELOPE_BYTES,
      });
    }
    let hdr4: [u8; 4] = bytes[0..4].try_into().unwrap();
    let zk = if hdr4 == WHIR_TRANSPARENT_HEADER {
      false
    } else if hdr4 == WHIR_ZK_HEADER {
      true
    } else {
      return Err(WhirD2Error::InvalidHeader { got: hdr4 });
    };
    let mode_cap = max_envelope_bytes_for_mode(zk);
    if enforce_cap && bytes.len() >= mode_cap {
      return Err(WhirD2Error::EnvelopeOversized {
        size: bytes.len(),
        cap: mode_cap,
      });
    }
    if bytes[4] != EXT_DEGREE_FP5 {
      return Err(WhirD2Error::InvalidExtDegree(bytes[4]));
    }
    let preset = Hop4Preset::from_code(bytes[5])
      .ok_or(WhirD2Error::InvalidPreset(bytes[5]))?;
    let flags = bytes[10];
    if (flags & !0x0F) != 0 {
      return Err(WhirD2Error::ReservedFlagsNonZero(flags));
    }
    let fixed_outer_shape = (flags & 0x01) != 0;
    let tier_bits = (flags >> 1) & 0x03;
    let via_m24_bridge = (flags & 0x08) != 0;
    let hop3_tier = Hop3Tier::from_code(tier_bits)
      .ok_or(WhirD2Error::InvalidHop3Tier(tier_bits))?;
    if bytes[11] != WHIR_ENVELOPE_VERSION_V2 {
      return Err(WhirD2Error::UnsupportedEnvelopeVersion(bytes[11]));
    }
    let log_n = u16::from_le_bytes([bytes[6], bytes[7]]);
    let query_pow_bits = bytes[8];
    let num_cols = bytes[9];
    if !Self::geometry_valid(
      enforce_prod_geometry,
      zk,
      preset,
      hop3_tier,
      log_n,
      num_cols,
      query_pow_bits,
      via_m24_bridge,
    ) {
      return Err(WhirD2Error::InvalidGeometry {
        log_n,
        num_cols,
        query_pow_bits,
      });
    }
    let salt_bytes = bytes[12];
    if zk && !fixed_outer_shape {
      return Err(WhirD2Error::MissingFixedOuterShape);
    }
    if zk && salt_bytes as usize != ZK_LEAF_SALT_BYTES {
      return Err(WhirD2Error::InvalidSaltBytes { zk: true, got: salt_bytes });
    }
    if !zk && salt_bytes != 0 {
      return Err(WhirD2Error::InvalidSaltBytes { zk: false, got: salt_bytes });
    }
    let vk_arr: [u8; 64] = bytes[13..77].try_into().unwrap();
    let cl_arr: [u8; 64] = bytes[77..141].try_into().unwrap();
    Ok(Self {
      zk,
      preset,
      log_n,
      query_pow_bits,
      num_cols,
      fixed_outer_shape,
      hop3_tier,
      via_m24_bridge,
      salt_bytes,
      inner_vk_digest_64: bytes_to_digest64(&vk_arr),
      claim_digest_64: bytes_to_digest64(&cl_arr),
    })
  }

  /// Effective previous-hop VK pinned on `TAG_PUB_IO`:
  /// `hop4a_vk_digest_64` when `via_m24_bridge` is set, else `hop3_vk_digest_64`.
  pub fn effective_prev_vk_digest64(&self) -> Digest64 {
    let hop3_vk = compute_hop3_vk_digest64(self.hop3_tier, &self.inner_vk_digest_64);
    if self.via_m24_bridge {
      compute_hop4a_vk_digest64(self.preset, &self.inner_vk_digest_64, &hop3_vk)
    } else {
      hop3_vk
    }
  }

  /// Locked Path I `Hop 4` `WhirParams` matching this header.
  pub fn hop4_whir_params(&self) -> WhirParams {
    if !self.zk && self.log_n == WHIR_PROD_M24_LOG_N {
      self.preset.hop4_m24_transparent_params()
    } else {
      let mode = if self.zk { WhirMode::Zk } else { WhirMode::Transparent };
      self.preset.hop4_whir_params(mode)
    }
  }
}

/// Encodes `WhirParams` into the canonical seed header bytes matching
/// `Cryptix.CertiWHIR.WhirParams.encodeSeedHeader` and W2 `WhirParams::encode_seed_header`.
pub fn encode_whir_seed_header(
  params: &WhirParams,
  header4: [u8; 4],
  zk_salt_bytes: usize,
) -> Vec<u8> {
  let scalars: [u64; 10] = [
    params.log_n as u64,
    params.num_cols as u64,
    params.initial_log_inv_rate as u64,
    params.folding_factor as u64,
    params.domain_shrink as u64,
    params.final_log_len as u64,
    params.ood_samples as u64,
    params.query_pow_bits as u64,
    zk_salt_bytes as u64,
    params.queries.len() as u64,
  ];
  let mut out = Vec::with_capacity(4 + (10 + params.queries.len()) * 8);
  out.extend_from_slice(&header4);
  for s in scalars {
    out.extend_from_slice(&s.to_le_bytes());
  }
  for &q in &params.queries {
    out.extend_from_slice(&(q as u64).to_le_bytes());
  }
  out
}

/// Computes canonical `hop3VkDigest64` (`whir-d2-interface-spec.md` §4.1):
/// `WHIR_TX_INIT(b"ix/whir/hop3vk/v2\0" || hop3_params.encode_seed_header() || innerVkDigest64)`.
/// Bit-for-bit identical to Lean `Ix.Cert.Whir.deriveHop3VkDigest64` and W2 `compute_hop3_vk_digest64`.
pub fn compute_hop3_vk_digest64(
  tier: Hop3Tier,
  inner_vk_digest_64: &Digest64,
) -> Digest64 {
  let hop3_params = tier.hop3_whir_params();
  let seed_hdr = encode_whir_seed_header(&hop3_params, WHIR_TRANSPARENT_HEADER, 0);
  let mut buf = Vec::with_capacity(HOP3_VK_DIGEST_DOMAIN.len() + seed_hdr.len() + 64);
  buf.extend_from_slice(HOP3_VK_DIGEST_DOMAIN);
  buf.extend_from_slice(&seed_hdr);
  buf.extend_from_slice(&digest64_to_bytes(inner_vk_digest_64));
  WhirDomain::TxInit.hash_digest64(&buf)
}

/// Computes canonical `hop4aVkDigest64` for Path I (`via_m24_bridge = true`):
/// `WHIR_TX_INIT(b"ix/whir/hop4avk/v2\0" || hop4_m24_params.encode_seed_header() || innerVkDigest64 || hop3VkDigest64)`.
/// Bit-for-bit identical to Lean `Ix.Cert.Whir.deriveHop4aVkDigest64`.
pub fn compute_hop4a_vk_digest64(
  preset: Hop4Preset,
  inner_vk_digest_64: &Digest64,
  hop3_vk_digest_64: &Digest64,
) -> Digest64 {
  let m24_params = preset.hop4_m24_transparent_params();
  let seed_hdr = encode_whir_seed_header(&m24_params, WHIR_TRANSPARENT_HEADER, 0);
  let mut buf = Vec::with_capacity(HOP4A_VK_DIGEST_DOMAIN.len() + seed_hdr.len() + 128);
  buf.extend_from_slice(HOP4A_VK_DIGEST_DOMAIN);
  buf.extend_from_slice(&seed_hdr);
  buf.extend_from_slice(&digest64_to_bytes(inner_vk_digest_64));
  buf.extend_from_slice(&digest64_to_bytes(hop3_vk_digest_64));
  WhirDomain::TxInit.hash_digest64(&buf)
}

/// Builds the canonical `208`-byte (direct) or `272`-byte (bridged `Hop 4b`) `Hop 4`
/// public statement preimage (§4.1 & §8.1):
/// `b"ix/whir/hop4/v2\0" || innerVkDigest64 || claimDigest64 || hop3VkDigest64 [|| hop4aVkDigest64]`.
pub fn build_hop4_pub_io_bytes_opt(
  inner_vk_digest_64: &Digest64,
  claim_digest_64: &Digest64,
  hop3_vk_digest_64: &Digest64,
  hop4a_vk_digest_64: Option<&Digest64>,
) -> Vec<u8> {
  let mut out = Vec::with_capacity(if hop4a_vk_digest_64.is_some() { 272 } else { 208 });
  out.extend_from_slice(HOP4_PUB_IO_DOMAIN);
  out.extend_from_slice(&digest64_to_bytes(inner_vk_digest_64));
  out.extend_from_slice(&digest64_to_bytes(claim_digest_64));
  out.extend_from_slice(&digest64_to_bytes(hop3_vk_digest_64));
  if let Some(h4a) = hop4a_vk_digest_64 {
    out.extend_from_slice(&digest64_to_bytes(h4a));
  }
  out
}

/// Builds the canonical `208`-byte direct `Hop 4` public statement preimage (§4.1):
/// `b"ix/whir/hop4/v2\0" (16 B) || innerVkDigest64 (64 B) || claimDigest64 (64 B) || hop3VkDigest64 (64 B)`.
pub fn build_hop4_pub_io_bytes(
  inner_vk_digest_64: &Digest64,
  claim_digest_64: &Digest64,
  hop3_vk_digest_64: &Digest64,
) -> [u8; 208] {
  let mut out = [0u8; 208];
  out[0..16].copy_from_slice(HOP4_PUB_IO_DOMAIN);
  out[16..80].copy_from_slice(&digest64_to_bytes(inner_vk_digest_64));
  out[80..144].copy_from_slice(&digest64_to_bytes(claim_digest_64));
  out[144..208].copy_from_slice(&digest64_to_bytes(hop3_vk_digest_64));
  out
}

/// Packs `(air_section, whir_body)` into `header4 || u32le(air_section.len()) || air_section[4..] || whir_body[4..]`,
/// matching W2 `hop4_air.rs::pack_hop4_envelope` and Lean `Ix.Cert.Whir.packHop4InnerEnvelope`.
pub fn pack_hop4_inner_envelope(
  zk: bool,
  air_section: &[u8],
  whir_body: &[u8],
) -> Result<Vec<u8>, WhirD2Error> {
  let expected = if zk { WHIR_ZK_HEADER } else { WHIR_TRANSPARENT_HEADER };
  if air_section.len() < 4 || whir_body.len() < 4 {
    return Err(WhirD2Error::InnerFramingError(
      "air_section and whir_body must each start with a 4-byte framing header".into(),
    ));
  }
  if air_section[..4] != expected || whir_body[..4] != expected {
    return Err(WhirD2Error::InnerFramingError(
      "air_section/whir_body framing header disagrees with mode".into(),
    ));
  }
  let air_len_u32 = u32::try_from(air_section.len())
    .map_err(|_err| WhirD2Error::InnerFramingError("air_section length exceeds u32".into()))?;
  let mut out = Vec::with_capacity(8 + (air_section.len() - 4) + (whir_body.len() - 4));
  out.extend_from_slice(&expected);
  out.extend_from_slice(&air_len_u32.to_le_bytes());
  out.extend_from_slice(&air_section[4..]);
  out.extend_from_slice(&whir_body[4..]);
  Ok(out)
}

/// Unpacks `(air_section, whir_body)` from a packed Hop-4 inner envelope, checking exact
/// 4-byte header, `air_len >= 4`, bounds, non-empty `whir_body`, and optional exact length
/// (rejecting trailing bytes fail-closed!).
pub fn unpack_hop4_inner_envelope(
  inner: &[u8],
  zk: bool,
  expected_total_len: Option<usize>,
) -> Result<(Vec<u8>, Vec<u8>), WhirD2Error> {
  if inner.len() < 8 {
    return Err(WhirD2Error::InnerFramingError(format!(
      "inner envelope truncated ({} < 8 B)",
      inner.len()
    )));
  }
  if let Some(exp) = expected_total_len {
    if inner.len() > exp {
      return Err(WhirD2Error::TrailingBytes(inner.len() - exp));
    }
    if inner.len() < exp {
      return Err(WhirD2Error::InnerFramingError(format!(
        "inner envelope truncated ({} < {exp} B)",
        inner.len()
      )));
    }
  }
  let expected = if zk { WHIR_ZK_HEADER } else { WHIR_TRANSPARENT_HEADER };
  if inner[..4] != expected {
    return Err(WhirD2Error::InnerFramingError(format!(
      "inner header {:02X?} != expected {:02X?}",
      &inner[..4],
      expected
    )));
  }
  let air_len = u32::from_le_bytes(inner[4..8].try_into().unwrap()) as usize;
  if air_len < 4 {
    return Err(WhirD2Error::InnerFramingError(format!(
      "air_section length {air_len} < 4"
    )));
  }
  let air_body_len = air_len - 4;
  let whir_body_start = 8usize
    .checked_add(air_body_len)
    .ok_or_else(|| WhirD2Error::InnerFramingError("air_len overflow".into()))?;
  if inner.len() < whir_body_start {
    return Err(WhirD2Error::InnerFramingError(format!(
      "inner envelope truncated before air_section end ({} < {whir_body_start})",
      inner.len()
    )));
  }
  if inner.len() == whir_body_start {
    return Err(WhirD2Error::InnerFramingError("empty whir_body in inner envelope".into()));
  }
  let mut air = Vec::with_capacity(air_len);
  air.extend_from_slice(&expected);
  air.extend_from_slice(&inner[8..whir_body_start]);
  let mut whir = Vec::with_capacity(4 + (inner.len() - whir_body_start));
  whir.extend_from_slice(&expected);
  whir.extend_from_slice(&inner[whir_body_start..]);
  Ok((air, whir))
}

/// Complete configuration for Option D2 (`WHIR-in-WHIR`) `ix compress` execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WhirD2CompressConfig {
  pub preset: Hop4Preset,
  pub mode: WhirMode,
  pub device: WhirDevice,
  /// Optional caller-supplied 32-byte deterministic ZK seed (closes `audit-w3-helium` P2-1).
  pub zk_seed: Option<[u8; 32]>,
  /// Require `innerVkDigest64` to match one of the 3 frozen `aggregation-v7{,-a,-c}-vk64` pins.
  pub require_pinned_vk: bool,
  /// Enforce strict mode-aware output size caps (`< 512,000 B` trans / `< 560,000 B` ZK).
  pub enforce_size_cap: bool,
  /// Enforce locked Option A / Path I production geometry (`m_4 = 23` / `m = 24` trans, `C = 20`).
  pub enforce_prod_geometry: bool,
  /// Optional panel-stream column count for Round-0 LDE memory bounding (`None` = auto `Some(4)` for `m >= 24`).
  pub panel_cols: Option<usize>,
  /// Optional explicit `Hop3Tier` override (e.g., `Some(Hop3Tier::Shards5)` `m = 26` for
  /// `Hop 2.5` narrow-tiling 1-shard proofs which need `~7.9M–12.5M` `CoreChipAir` v2 macro-rows).
  pub hop3_tier_override: Option<Hop3Tier>,
}

impl WhirD2CompressConfig {
  pub const fn v7_j_zk() -> Self {
    Self {
      preset: Hop4Preset::V7J,
      mode: WhirMode::Zk,
      device: WhirDevice::Cpu,
      zk_seed: None,
      require_pinned_vk: true,
      enforce_size_cap: true,
      enforce_prod_geometry: true,
      panel_cols: None,
      hop3_tier_override: None,
    }
  }

  pub const fn cdhz25_zk() -> Self {
    Self {
      preset: Hop4Preset::Cdhz25,
      mode: WhirMode::Zk,
      device: WhirDevice::Cpu,
      zk_seed: None,
      require_pinned_vk: true,
      enforce_size_cap: true,
      enforce_prod_geometry: true,
      panel_cols: None,
      hop3_tier_override: None,
    }
  }

  pub const fn v7_j_transparent() -> Self {
    Self {
      preset: Hop4Preset::V7J,
      mode: WhirMode::Transparent,
      device: WhirDevice::Cpu,
      zk_seed: None,
      require_pinned_vk: true,
      enforce_size_cap: true,
      enforce_prod_geometry: true,
      panel_cols: None,
      hop3_tier_override: None,
    }
  }

  pub const fn cdhz25_transparent() -> Self {
    Self {
      preset: Hop4Preset::Cdhz25,
      mode: WhirMode::Transparent,
      device: WhirDevice::Cpu,
      zk_seed: None,
      require_pinned_vk: true,
      enforce_size_cap: true,
      enforce_prod_geometry: true,
      panel_cols: None,
      hop3_tier_override: None,
    }
  }

  #[must_use]
  pub const fn with_device(mut self, device: WhirDevice) -> Self {
    self.device = device;
    self
  }

  #[must_use]
  pub const fn with_zk_seed(mut self, seed: [u8; 32]) -> Self {
    self.zk_seed = Some(seed);
    self
  }

  #[must_use]
  pub const fn with_require_pinned_vk(mut self, require: bool) -> Self {
    self.require_pinned_vk = require;
    self
  }

  #[must_use]
  pub const fn with_panel_cols(mut self, panel_cols: Option<usize>) -> Self {
    self.panel_cols = panel_cols;
    self
  }

  #[must_use]
  pub const fn with_hop3_tier_override(mut self, tier: Option<Hop3Tier>) -> Self {
    self.hop3_tier_override = tier;
    self
  }

  pub fn validate(&self) -> Result<(), WhirD2Error> {
    self.device.validate().map_err(WhirD2Error::InvalidConfig)?;
    if self.mode.is_zk()
      && let Some(seed) = &self.zk_seed
    {
      check_v7_zk_seed(seed).map_err(WhirD2Error::InvalidConfig)?;
    }
    let m24 = self.preset.hop4_m24_transparent_params();
    m24
      .validate()
      .map_err(|e| WhirD2Error::InvalidConfig(format!("invalid Hop-4 m=24 params: {e:?}")))?;
    if self.mode.is_zk() {
      let p = self.preset.hop4_whir_params(WhirMode::Zk);
      p.validate_zk()
        .map_err(|e| WhirD2Error::InvalidConfig(format!("invalid Hop-4b WHIR-ZK params: {e:?}")))?;
      whir_prover::validate_air_zk_layout(&p)
        .map_err(|e| WhirD2Error::InvalidConfig(format!("invalid Hop-4b AIR-ZK layout: {e:?}")))?;
    } else {
      let p = self.preset.hop4_whir_params(WhirMode::Transparent);
      p.validate()
        .map_err(|e| WhirD2Error::InvalidConfig(format!("invalid Hop-4 m=23 trans params: {e:?}")))?;
    }
    Ok(())
  }
}

/// Fill a fresh 32-byte zero-knowledge entropy seed directly from the OS CSPRNG
/// (`getrandom(2)` on Linux, `/dev/urandom` fallback elsewhere) and validate it via
/// [`check_v7_zk_seed`] (rejecting all-zero / constant / low-diversity seeds fail-closed).
pub fn fill_os_csprng_seed() -> Result<[u8; 32], String> {
  let mut seed = [0u8; 32];
  #[cfg(target_os = "linux")]
  {
    let mut filled = 0usize;
    while filled < seed.len() {
      // SAFETY: `seed[filled..]` is valid writable memory of length `seed.len() - filled`;
      // flags = 0 requests blocking CSPRNG bytes from the kernel pool (`GRND_RANDOM` unset).
      let rc = unsafe {
        libc::getrandom(
          seed[filled..].as_mut_ptr().cast::<libc::c_void>(),
          seed.len() - filled,
          0,
        )
      };
      if rc < 0 {
        let err = std::io::Error::last_os_error();
        if err.kind() == std::io::ErrorKind::Interrupted {
          continue;
        }
        return Err(format!("OS getrandom(2) failed for zk_seed: {err}"));
      }
      if rc == 0 {
        return Err("OS getrandom(2) returned 0 bytes for zk_seed".into());
      }
      filled += usize::try_from(rc).map_err(|_err| "getrandom negative count".to_owned())?;
    }
  }
  #[cfg(not(target_os = "linux"))]
  {
    use std::io::Read as _;
    let mut f = std::fs::File::open("/dev/urandom")
      .map_err(|e| format!("failed to open /dev/urandom for zk_seed: {e}"))?;
    f.read_exact(&mut seed)
      .map_err(|e| format!("failed to read 32-byte zk_seed from /dev/urandom: {e}"))?;
  }
  check_v7_zk_seed(&seed)?;
  Ok(seed)
}

/// Request passed to the W2 `Hop3V7AggrAir` + `WhirVerAir` backend.
#[derive(Clone, Debug)]
pub struct WhirD2ProveRequest<'a> {
  pub aggr_vk_bytes: &'a [u8],
  pub claims_bytes: &'a [u8],
  pub batch_proof_bytes: &'a [u8],
  pub inner_vk_digest_64: Digest64,
  pub claim_digest_64: Digest64,
  pub hop3_vk_digest_64: Digest64,
  /// Path I `hop4aVkDigest64` when `via_m24_bridge == true` (`S = 2..8` ZK mode).
  pub hop4a_vk_digest_64: Option<Digest64>,
  pub via_m24_bridge: bool,
  pub hop3_tier: Hop3Tier,
  pub hop3_params: WhirParams,
  pub hop4_m24_params: WhirParams,
  pub hop4_params: WhirParams,
  pub preset: Hop4Preset,
  pub mode: WhirMode,
  pub device: WhirDevice,
  pub zk_seed: Option<&'a [u8; 32]>,
}

/// Inner Hop-4 proof output produced by [`WhirD2Backend::prove_hop3_and_hop4`].
#[derive(Clone, Debug)]
pub struct WhirD2InnerProof {
  /// Packed `pack_hop4_envelope(air_section, whir_body)` bytes (without 141 B outer header).
  pub inner_envelope: Vec<u8>,
  /// Hop-4 `root_0` commitment.
  pub hop4_root0: Digest64,
  /// Hop-3 transparent intermediate proof byte length (for telemetry).
  pub hop3_proof_bytes: usize,
  /// Hop-4 prover stats (timings + byte breakdown).
  pub stats: whir_prover::Hop4ProofStats,
  /// When `via_m24_bridge` runs (`Hop 3 -> Hop 4a m=24 trans -> Hop 4b m=23 ZK`),
  /// the intermediate standalone `Hop 4a` `F9 04` inner envelope (`pack_hop4_envelope`).
  pub hop4a_inner_envelope: Option<Vec<u8>>,
}

/// Verified output of [`WhirD2Compressor::compress_batch_proof`].
#[derive(Clone, Debug)]
pub struct WhirD2CompressedEnvelope {
  pub header: WhirEnvelopeHeaderV2,
  pub hop3_vk_digest_64: Digest64,
  pub hop4a_vk_digest_64: Option<Digest64>,
  pub hop4_root0: Digest64,
  pub hop3_proof_bytes: usize,
  pub stats: whir_prover::Hop4ProofStats,
  /// Final canonical bound envelope (`141 B` `WhirEnvelopeHeaderV2 || hop4_inner_envelope`),
  /// strictly `< 512,000 B` (Transparent) or `< 560,000 B` (ZK).
  pub envelope: Vec<u8>,
  /// When `via_m24_bridge` ran (`F9 05` ZK over `Hop 4a` `m = 24` transparent),
  /// the verified standalone `F9 04` Transparent envelope (`< 512,000 B`).
  pub hop4a_transparent_envelope: Option<Vec<u8>>,
}

/// Pluggable Option D2 prover/verifier backend trait matching W2's `Hop3V7AggrAir` + `Hop4WhirVerAir`
/// (`whir-prover/src/{hop3_v7_aggr_air,hop4_whir_ver_air}.rs`).
pub trait WhirD2Backend {
  /// Derive the Option 1A (`DOM_V7_VK_AUTH`) authenticated inner VK digest from layout-8
  /// verifying-key bytes. Production backends MUST decode the full VK and bind `prep_commit`.
  fn derive_inner_vk_digest_64(&self, aggr_vk_bytes: &[u8]) -> Result<Digest64, WhirD2Error> {
    extract_v7_vk_auth64_from_key_bytes(aggr_vk_bytes, true)
  }

  fn prove_hop3_and_hop4(
    &self,
    req: &WhirD2ProveRequest<'_>,
  ) -> Result<WhirD2InnerProof, WhirD2Error>;

  fn verify_hop4_inner(
    &self,
    hdr: &WhirEnvelopeHeaderV2,
    bound_prev_vk_digest_64: &Digest64,
    hop3_params: &WhirParams,
    hop4_params: &WhirParams,
    inner_envelope: &[u8],
  ) -> Result<Digest64, WhirD2Error>;
}

/// Strip optional `IXV7AG0\0` or `141 B` `F9 00 00 06` transparent Protocol `v7` envelope framing
/// from `batch_proof_bytes`, returning the canonical bincode `V7PinnedBatchProof` payload.
pub fn strip_v7_batch_proof_framing(batch_proof_bytes: &[u8]) -> Result<&[u8], WhirD2Error> {
  if batch_proof_bytes.starts_with(&stark_shrinker::v7::V7_128_WIRE_HEADER) {
    if batch_proof_bytes.len() <= stark_shrinker::v7::V7_HEADER_LEN {
      return Err(WhirD2Error::BackendFailed(
        "truncated F9 00 Protocol v7 envelope".into(),
      ));
    }
    Ok(&batch_proof_bytes[stark_shrinker::v7::V7_HEADER_LEN..])
  } else if batch_proof_bytes.starts_with(&stark_shrinker::v7::V7_128_ZK_WIRE_HEADER) {
    Err(WhirD2Error::InvalidConfig(
      "Option D2 Hop 3 expects a transparent Pure v7 batch proof (F9 00 or IXV7AG0), not F9 02 v7-zk"
        .into(),
    ))
  } else {
    Ok(batch_proof_bytes.strip_prefix(b"IXV7AG0\0").unwrap_or(batch_proof_bytes))
  }
}

/// Executes `PROG_VERIFY_BATCH_V7` in the `MicroVM` over `(aggr_vk_bytes, batch_proof_bytes)`
/// and returns `(steps, needed_macro_rows, tier)` where `tier` is the smallest [`Hop3Tier`]
/// (`s1 m=24` -> `s5 m=26` -> `s8 m=27`) accommodating both `shard_count` and the exact trace!
pub fn select_minimal_hop3_tier_for_v7_batch(
  aggr_vk_bytes: &[u8],
  batch_proof_bytes: &[u8],
  shard_count: usize,
  enforce_cdhz25_floor: bool,
) -> Result<(usize, usize, Hop3Tier), WhirD2Error> {
  let shard_tier = Hop3Tier::select_for_shards(shard_count)?;
  let raw_batch = strip_v7_batch_proof_framing(batch_proof_bytes)?;
  let sys = whir_prover::decode_v7_key_bytes(aggr_vk_bytes, enforce_cdhz25_floor)
    .map_err(|e| WhirD2Error::MalformedV7Key(format!("{e:?}")))?;
  let pb_proof = whir_prover::decode_v7_pinned_batch_proof(raw_batch)
    .map_err(|e| WhirD2Error::BackendFailed(format!("decode v7 batch proof: {e:?}")))?;
  let (steps, needed_macro, wire_min_tier) =
    whir_prover::estimate_hop3_min_tier(&sys, &pb_proof, enforce_cdhz25_floor)
      .map_err(|e| WhirD2Error::BackendFailed(format!("Hop 3 auto-tier estimate: {e:?}")))?;
  let trace_tier = Hop3Tier::from_wire_tier(wire_min_tier);
  let chosen =
    if trace_tier.capacity_rank() >= shard_tier.capacity_rank() { trace_tier } else { shard_tier };
  Ok((steps, needed_macro, chosen))
}

/// Resolve [`WhirBackend`] from [`WhirDevice`], failing closed on mismatched CUDA devices or CPU builds.
pub fn resolve_whir_backend(device: WhirDevice) -> Result<WhirBackend, WhirD2Error> {
  match device {
    WhirDevice::Cpu => Ok(WhirBackend::Cpu),
    WhirDevice::Cuda(id) => {
      device.validate().map_err(WhirD2Error::InvalidConfig)?;
      #[cfg(feature = "cuda")]
      {
        let configured = whir_prover::configured_device();
        if id != configured {
          return Err(WhirD2Error::InvalidConfig(format!(
            "CertiWHIR CUDA device {id} does not match configured device {configured}; set WHIR_CUDA_DEVICE={id}"
          )));
        }
        Ok(WhirBackend::Cuda)
      }
      #[cfg(not(feature = "cuda"))]
      {
        let _ = id;
        Err(WhirD2Error::InvalidConfig(
          "CUDA device requested for CertiWHIR from a CPU build; build with --features cuda".into(),
        ))
      }
    },
  }
}

/// Live Option D2 (`WHIR-in-WHIR`) prover & verifier backend wired directly to W2's
/// `whir-prover` (`Hop3V7AggrAir` `PROG_VERIFY_BATCH_V7` + `Hop4WhirVerAir` `WhirVerAir`).
#[derive(Clone, Debug)]
pub struct LiveW2ProverBackend {
  /// Enforce 128-bit PQ `CDHZ25` floor inside `Hop 3` `PROG_VERIFY_BATCH_V7` (`true` in production).
  pub enforce_cdhz25_floor: bool,
  /// Enforce locked Option A / Path I production geometry in header verification (`true` in production).
  pub enforce_prod_geometry: bool,
  /// Optional panel-stream column count for Round-0 LDE memory bounding.
  pub panel_cols: Option<usize>,
  /// Optional custom `Hop 3` `WhirParams` override (for fast small-param CPU E2E tests).
  pub custom_hop3_params: Option<WhirParams>,
  /// Optional custom `Hop 4a` transparent bridge `WhirParams` override (for tests).
  pub custom_hop4a_params: Option<WhirParams>,
  /// Optional custom `Hop 4` `WhirParams` override (for fast small-param CPU E2E tests).
  pub custom_hop4_params: Option<WhirParams>,
}

impl Default for LiveW2ProverBackend {
  fn default() -> Self {
    Self::production()
  }
}

impl LiveW2ProverBackend {
  /// Production 128-bit PQ Option A (`m_4 = 23`) / Path I backend (`enforce_cdhz25_floor = true`).
  pub const fn production() -> Self {
    Self {
      enforce_cdhz25_floor: true,
      enforce_prod_geometry: true,
      panel_cols: None,
      custom_hop3_params: None,
      custom_hop4a_params: None,
      custom_hop4_params: None,
    }
  }

  /// Custom-parameter backend for fast CPU end-to-end tests exercising 100% of real
  /// `MultiStark BatchProof -> Hop 3 -> Hop 4` proving & verification.
  pub fn custom(
    enforce_cdhz25_floor: bool,
    hop3_params: WhirParams,
    hop4_params: WhirParams,
    hop4a_params: Option<WhirParams>,
  ) -> Self {
    Self {
      enforce_cdhz25_floor,
      enforce_prod_geometry: false,
      panel_cols: None,
      custom_hop3_params: Some(hop3_params),
      custom_hop4a_params: hop4a_params,
      custom_hop4_params: Some(hop4_params),
    }
  }

  #[must_use]
  pub const fn with_panel_cols(mut self, panel_cols: Option<usize>) -> Self {
    self.panel_cols = panel_cols;
    self
  }
}

impl WhirD2Backend for LiveW2ProverBackend {
  fn derive_inner_vk_digest_64(&self, aggr_vk_bytes: &[u8]) -> Result<Digest64, WhirD2Error> {
    extract_v7_vk_auth64_from_key_bytes(aggr_vk_bytes, self.enforce_cdhz25_floor)
  }

  fn prove_hop3_and_hop4(
    &self,
    req: &WhirD2ProveRequest<'_>,
  ) -> Result<WhirD2InnerProof, WhirD2Error> {
    let raw_batch = strip_v7_batch_proof_framing(req.batch_proof_bytes)?;
    let sys = whir_prover::decode_v7_key_bytes(req.aggr_vk_bytes, self.enforce_cdhz25_floor)
      .map_err(|e| WhirD2Error::MalformedV7Key(format!("{e:?}")))?;
    if sys.vk_auth_digest_64() != req.inner_vk_digest_64 {
      return Err(WhirD2Error::InnerVkMismatch);
    }
    let pb_proof = whir_prover::decode_v7_pinned_batch_proof(raw_batch)
      .map_err(|e| WhirD2Error::BackendFailed(format!("decode v7 batch proof: {e:?}")))?;
    if pb_proof.claim_digest_64() != req.claim_digest_64 {
      return Err(WhirD2Error::ClaimDigestMismatch);
    }
    let backend = resolve_whir_backend(req.device)?;
    let hop3_params = self.custom_hop3_params.as_ref().unwrap_or(&req.hop3_params);
    let hop4a_params = self.custom_hop4a_params.as_ref().unwrap_or(&req.hop4_m24_params);
    let hop4_params = self.custom_hop4_params.as_ref().unwrap_or(&req.hop4_params);

    // P2-2: Fallible pre-validation of all WHIR + AIR-ZK layout parameters before entering
    // `whir-prover` so misconfigured params return `Err` instead of panicking across FFI.
    hop3_params
      .validate()
      .map_err(|e| WhirD2Error::InvalidConfig(format!("invalid Hop 3 params: {e:?}")))?;
    if req.via_m24_bridge {
      hop4a_params
        .validate()
        .map_err(|e| WhirD2Error::InvalidConfig(format!("invalid Hop 4a params: {e:?}")))?;
    }
    if req.mode.is_zk() {
      hop4_params
        .validate_zk()
        .map_err(|e| WhirD2Error::InvalidConfig(format!("invalid Hop 4 ZK params: {e:?}")))?;
      whir_prover::validate_air_zk_layout(hop4_params)
        .map_err(|e| WhirD2Error::InvalidConfig(format!("invalid Hop 4 AIR-ZK layout: {e:?}")))?;
    } else {
      hop4_params
        .validate()
        .map_err(|e| WhirD2Error::InvalidConfig(format!("invalid Hop 4 trans params: {e:?}")))?;
    }

    // Auto-enable 4-column Round-0 LDE paneling for `log_n >= 24` or large LDE domains `>= 2^28`
    // (essential on `m = 26` `Shards5`, `m = 27` `Shards8`, and `m = 23/24` `b0 = 8/9` where
    // unpaneled 20-col Round-0 LDE needs `320–640 GiB` > `249 GiB` host RAM!).
    let hop3_panel_cols = self.panel_cols.or_else(|| {
      (hop3_params.log_n >= 24 || hop3_params.log_domain_at_round(0) >= 28).then_some(4)
    });
    let hop4_panel_cols = self.panel_cols.or_else(|| {
      (hop4a_params.log_n >= 24
        || hop4_params.log_n >= 24
        || hop4_params.log_domain_at_round(0) >= 28)
      .then_some(4)
    });

    let (hop3_proof, _hop3_root0, _hop3_stats, hop3_rom) = whir_prover::prove_hop3_transparent(
      &sys,
      &pb_proof,
      hop3_params,
      self.enforce_cdhz25_floor,
      backend,
      hop3_panel_cols,
    )
    .map_err(|e| WhirD2Error::BackendFailed(format!("Hop 3 prove_hop3_transparent: {e:?}")))?;

    let wire_preset = req.preset.to_wire_preset();
    let wire_tier = req.hop3_tier.to_wire_tier();
    let (full_envelope, hop4_root0, stats, hop4a_inner_envelope) = if req.via_m24_bridge {
      if !req.mode.is_zk() {
        return Err(WhirD2Error::InvalidConfig(
          "via_m24_bridge is only valid for F9 05 ZK envelopes".into(),
        ));
      }
      let (env, root0, st, hop4a_proof) = whir_prover::prove_hop4_bridged_zk_seeded(
        hop3_params,
        &hop3_rom,
        hop4a_params,
        hop4_params,
        wire_preset,
        wire_tier,
        &req.inner_vk_digest_64,
        &req.claim_digest_64,
        &hop3_proof,
        backend,
        hop4_panel_cols,
        req.zk_seed,
      )
      .map_err(|e| {
        WhirD2Error::BackendFailed(format!("Hop 4b prove_hop4_bridged_zk_seeded: {e:?}"))
      })?;
      (env, root0, st, Some(hop4a_proof))
    } else if req.mode.is_zk() {
      let (env, root0, st) = whir_prover::prove_hop4_bound_zk_seeded(
        hop3_params,
        &hop3_rom,
        hop4_params,
        wire_preset,
        wire_tier,
        &req.inner_vk_digest_64,
        &req.claim_digest_64,
        &hop3_proof,
        backend,
        hop4_panel_cols,
        req.zk_seed,
      )
      .map_err(|e| {
        WhirD2Error::BackendFailed(format!("Hop 4 prove_hop4_bound_zk_seeded: {e:?}"))
      })?;
      (env, root0, st, None)
    } else {
      let (env, root0, st) = whir_prover::prove_hop4_bound_transparent(
        hop3_params,
        &hop3_rom,
        hop4_params,
        wire_preset,
        wire_tier,
        &req.inner_vk_digest_64,
        &req.claim_digest_64,
        &hop3_proof,
        backend,
        hop4_panel_cols,
      )
      .map_err(|e| {
        WhirD2Error::BackendFailed(format!("Hop 4 prove_hop4_bound_transparent: {e:?}"))
      })?;
      (env, root0, st, None)
    };

    if full_envelope.len() <= WHIR_ENVELOPE_HEADER_V2_LEN {
      return Err(WhirD2Error::InnerFramingError(
        "Hop 4 prover returned truncated envelope".into(),
      ));
    }
    Ok(WhirD2InnerProof {
      inner_envelope: full_envelope[WHIR_ENVELOPE_HEADER_V2_LEN..].to_vec(),
      hop4_root0,
      hop3_proof_bytes: hop3_proof.len(),
      stats,
      hop4a_inner_envelope,
    })
  }

  fn verify_hop4_inner(
    &self,
    hdr: &WhirEnvelopeHeaderV2,
    bound_prev_vk_digest_64: &Digest64,
    hop3_params: &WhirParams,
    hop4_params: &WhirParams,
    inner_envelope: &[u8],
  ) -> Result<Digest64, WhirD2Error> {
    let use_h3 = self.custom_hop3_params.as_ref().unwrap_or(hop3_params);
    let use_h4 = self.custom_hop4_params.as_ref().unwrap_or(hop4_params);
    let expected_h3_vk = whir_prover::compute_hop3_vk_digest64(use_h3, &hdr.inner_vk_digest_64);
    let expected_prev_vk = if hdr.via_m24_bridge {
      let default_h4a = hdr.preset.hop4_m24_transparent_params();
      let use_h4a = self.custom_hop4a_params.as_ref().unwrap_or(&default_h4a);
      whir_prover::compute_hop4a_vk_digest64(use_h4a, &hdr.inner_vk_digest_64, &expected_h3_vk)
    } else {
      expected_h3_vk
    };
    if bound_prev_vk_digest_64 != &expected_prev_vk {
      return Err(WhirD2Error::InnerVkMismatch);
    }
    let hdr_bytes = hdr.encode(self.enforce_prod_geometry)?;
    let mut full = Vec::with_capacity(WHIR_ENVELOPE_HEADER_V2_LEN + inner_envelope.len());
    full.extend_from_slice(&hdr_bytes);
    full.extend_from_slice(inner_envelope);
    let hop3_rom = Hop3RomSpec::for_mode(self.enforce_cdhz25_floor);
    let (_, root0, _) = whir_prover::verify_hop4_bound_envelope_bridged(
      &full,
      &hdr.inner_vk_digest_64,
      &hdr.claim_digest_64,
      Some(use_h3),
      Some(&hop3_rom),
      self.custom_hop4a_params.as_ref(),
      Some(use_h4),
      self.enforce_prod_geometry,
    )
    .map_err(|e| WhirD2Error::BackendFailed(format!("verify_hop4_bound_envelope_bridged: {e:?}")))?;
    Ok(root0)
  }
}

/// Option D2 (`WHIR-in-WHIR`) compressor & verifier engine for `ix compress` / `ix-prover`.
#[derive(Clone, Debug)]
pub struct WhirD2Compressor<B: WhirD2Backend = LiveW2ProverBackend> {
  pub config: WhirD2CompressConfig,
  pub backend: B,
}

impl WhirD2Compressor<LiveW2ProverBackend> {
  /// Construct a production Option D2 compressor/verifier backed by live `whir-prover`.
  pub const fn with_live_backend(config: WhirD2CompressConfig) -> Self {
    let backend = LiveW2ProverBackend::production().with_panel_cols(config.panel_cols);
    Self { config, backend }
  }

  /// Verify a production Option A / Path I `WhirEnvelopeHeaderV2` envelope fail-closed
  /// against `(expected_inner_vk, expected_claim_digest)`, enforcing pinned
  /// `aggregation-v7{,-a,-c}-vk64` when `require_pinned_vk = true`.
  pub fn verify_production_envelope(
    expected_inner_vk: &Digest64,
    expected_claim_digest: &Digest64,
    envelope: &[u8],
    require_pinned_vk: bool,
  ) -> Result<(WhirEnvelopeHeaderV2, Digest64), WhirD2Error> {
    let hdr = WhirEnvelopeHeaderV2::decode(envelope, true, true)?;
    let cfg = WhirD2CompressConfig {
      preset: hdr.preset,
      mode: if hdr.zk { WhirMode::Zk } else { WhirMode::Transparent },
      device: WhirDevice::Cpu,
      zk_seed: None,
      require_pinned_vk,
      enforce_size_cap: true,
      enforce_prod_geometry: true,
      panel_cols: None,
      hop3_tier_override: None,
    };
    Self::with_live_backend(cfg).verify_envelope(
      expected_inner_vk,
      expected_claim_digest,
      envelope,
    )
  }
}

impl<B: WhirD2Backend> WhirD2Compressor<B> {
  pub const fn new(config: WhirD2CompressConfig, backend: B) -> Self {
    Self { config, backend }
  }

  /// Compress a Pure Protocol `v7` `PinnedBatchProof` (`1 <= shard_count <= 8`) into a
  /// canonical bound Option D2 `WhirEnvelopeHeaderV2` envelope (`< 512,000 B` Transparent /
  /// `< 560,000 B` ZK), asserting:
  /// 1. Valid config, device, and (in ZK mode) `zk_seed.len() == 32`.
  /// 2. Automatic `Hop3Tier` selection (`1 -> s1`, `2..=5 -> s5`, `6..=8 -> s8`).
  /// 3. Valid layout-8 `aggr_vk_bytes` + frozen pinned `aggregation-v7{,-a,-c}-vk64` check.
  /// 4. Canonical `v7ClaimDigest64`, `hop3VkDigest64`, and optional `hop4aVkDigest64` derivation.
  /// 5. Strict mode-aware total envelope size cap (`< 512,000 B` trans / `< 560,000 B` ZK).
  /// 6. Immediate self-verification via [`Self::verify_envelope`].
  pub fn compress_batch_proof(
    &self,
    aggr_vk_bytes: &[u8],
    claims_bytes: &[u8],
    batch_proof_bytes: &[u8],
    shard_count: usize,
  ) -> Result<WhirD2CompressedEnvelope, WhirD2Error> {
    self.compress_batch_proof_with_params(
      aggr_vk_bytes,
      claims_bytes,
      batch_proof_bytes,
      shard_count,
      None,
      None,
      None,
    )
  }

  /// Variant of [`Self::compress_batch_proof`] allowing explicit `WhirParams` overrides
  /// (when `config.enforce_prod_geometry = false`) for fast CPU E2E testing.
  #[allow(clippy::too_many_arguments)]
  pub fn compress_batch_proof_with_params(
    &self,
    aggr_vk_bytes: &[u8],
    claims_bytes: &[u8],
    batch_proof_bytes: &[u8],
    shard_count: usize,
    custom_hop3_params: Option<WhirParams>,
    custom_hop4a_params: Option<WhirParams>,
    custom_hop4_params: Option<WhirParams>,
  ) -> Result<WhirD2CompressedEnvelope, WhirD2Error> {
    self.config.validate()?;
    let inner_vk_digest_64 = self.backend.derive_inner_vk_digest_64(aggr_vk_bytes)?;
    if self.config.require_pinned_vk && !is_pinned_aggr_v7_vk64(&inner_vk_digest_64) {
      return Err(WhirD2Error::UnpinnedInnerVk(digest64_to_hex(&inner_vk_digest_64)));
    }
    let hop3_tier = if let Some(ov) = self.config.hop3_tier_override {
      if shard_count == 0 || shard_count > ov.max_shards() {
        return Err(WhirD2Error::InvalidShardCount(shard_count));
      }
      ov
    } else if shard_count == 1 && is_pinned_hop25_vk64(&inner_vk_digest_64) {
      // `Hop 2.5` narrow-tiling 1-shard proofs require `Hop3Tier::Shards5` (`m = 26`).
      Hop3Tier::Shards5
    } else {
      Hop3Tier::select_for_shards(shard_count)?
    };
    let claim_digest_64 = v7_claim_digest64_from_bincode(claims_bytes)?;
    let hop3_params = custom_hop3_params.unwrap_or_else(|| hop3_tier.hop3_whir_params());
    let hop3_vk_digest_64 =
      whir_prover::compute_hop3_vk_digest64(&hop3_params, &inner_vk_digest_64);
    let needs_m24_bridge = !matches!(hop3_tier, Hop3Tier::Shard1);
    let via_m24_bridge = self.config.mode.is_zk() && needs_m24_bridge;
    let hop4_m24_params =
      custom_hop4a_params.unwrap_or_else(|| self.config.preset.hop4_m24_transparent_params());
    let hop4a_vk_digest_64 = if via_m24_bridge {
      Some(whir_prover::compute_hop4a_vk_digest64(
        &hop4_m24_params,
        &inner_vk_digest_64,
        &hop3_vk_digest_64,
      ))
    } else {
      None
    };
    let hop4_params = custom_hop4_params.unwrap_or_else(|| {
      if self.config.mode.is_zk() || !needs_m24_bridge {
        self.config.preset.hop4_whir_params(self.config.mode)
      } else {
        hop4_m24_params.clone()
      }
    });

    let req = WhirD2ProveRequest {
      aggr_vk_bytes,
      claims_bytes,
      batch_proof_bytes,
      inner_vk_digest_64,
      claim_digest_64,
      hop3_vk_digest_64,
      hop4a_vk_digest_64,
      via_m24_bridge,
      hop3_tier,
      hop3_params: hop3_params.clone(),
      hop4_m24_params: hop4_m24_params.clone(),
      hop4_params: hop4_params.clone(),
      preset: self.config.preset,
      mode: self.config.mode,
      device: self.config.device,
      zk_seed: self.config.zk_seed.as_ref(),
    };
    let inner = self.backend.prove_hop3_and_hop4(&req)?;
    let _ = unpack_hop4_inner_envelope(&inner.inner_envelope, self.config.mode.is_zk(), None)?;

    let header = if self.config.enforce_prod_geometry {
      WhirEnvelopeHeaderV2::new_prod(
        self.config.mode.is_zk(),
        self.config.preset,
        hop3_tier,
        inner_vk_digest_64,
        claim_digest_64,
      )
    } else {
      let log_n = u16::try_from(hop4_params.log_n).map_err(|_err| {
        WhirD2Error::InvalidConfig("hop4_params.log_n overflows u16".into())
      })?;
      let query_pow_bits = u8::try_from(hop4_params.query_pow_bits).map_err(|_err| {
        WhirD2Error::InvalidConfig("hop4_params.query_pow_bits overflows u8".into())
      })?;
      let num_cols = u8::try_from(hop4_params.num_cols).map_err(|_err| {
        WhirD2Error::InvalidConfig("hop4_params.num_cols overflows u8".into())
      })?;
      WhirEnvelopeHeaderV2 {
        zk: self.config.mode.is_zk(),
        preset: self.config.preset,
        log_n,
        query_pow_bits,
        num_cols,
        fixed_outer_shape: true,
        hop3_tier,
        via_m24_bridge,
        salt_bytes: if self.config.mode.is_zk() { ZK_LEAF_SALT_BYTES_U8 } else { 0 },
        inner_vk_digest_64,
        claim_digest_64,
      }
    };
    let header_bytes = header.encode(self.config.enforce_prod_geometry)?;
    let total_len = WHIR_ENVELOPE_HEADER_V2_LEN + inner.inner_envelope.len();
    let mode_cap = max_envelope_bytes_for_mode(header.zk);
    if self.config.enforce_size_cap && total_len >= mode_cap {
      return Err(WhirD2Error::EnvelopeOversized {
        size: total_len,
        cap: mode_cap,
      });
    }
    let mut envelope = Vec::with_capacity(total_len);
    envelope.extend_from_slice(&header_bytes);
    envelope.extend_from_slice(&inner.inner_envelope);

    let (verified_hdr, verified_root0) = self.verify_envelope_with_params(
      &inner_vk_digest_64,
      &claim_digest_64,
      &envelope,
      Some(&hop3_params),
      if via_m24_bridge { Some(&hop4_m24_params) } else { None },
      Some(&hop4_params),
    )?;
    if verified_hdr != header || verified_root0 != inner.hop4_root0 {
      return Err(WhirD2Error::BackendFailed(
        "Option D2 self-verification header/root0 mismatch".into(),
      ));
    }

    let hop4a_transparent_envelope = if let Some(hop4a_inner) = inner.hop4a_inner_envelope {
      let trans_hdr = if self.config.enforce_prod_geometry {
        WhirEnvelopeHeaderV2::new_prod(
          false,
          self.config.preset,
          hop3_tier,
          inner_vk_digest_64,
          claim_digest_64,
        )
      } else {
        WhirEnvelopeHeaderV2 {
          zk: false,
          preset: self.config.preset,
          log_n: u16::try_from(hop4_m24_params.log_n).unwrap_or(WHIR_PROD_M24_LOG_N),
          query_pow_bits: u8::try_from(hop4_m24_params.query_pow_bits)
            .unwrap_or(WHIR_PROD_M24_TRANS_QPOW),
          num_cols: u8::try_from(hop4_m24_params.num_cols).unwrap_or(WHIR_PROD_NUM_COLS),
          fixed_outer_shape: true,
          hop3_tier,
          via_m24_bridge: false,
          salt_bytes: 0,
          inner_vk_digest_64,
          claim_digest_64,
        }
      };
      let trans_hdr_bytes = trans_hdr.encode(self.config.enforce_prod_geometry)?;
      let trans_len = WHIR_ENVELOPE_HEADER_V2_LEN + hop4a_inner.len();
      let trans_cap = max_envelope_bytes_for_mode(false);
      if self.config.enforce_size_cap && trans_len >= trans_cap {
        return Err(WhirD2Error::EnvelopeOversized { size: trans_len, cap: trans_cap });
      }
      let mut trans_env = Vec::with_capacity(trans_len);
      trans_env.extend_from_slice(&trans_hdr_bytes);
      trans_env.extend_from_slice(&hop4a_inner);
      let (vh, _) = self.verify_envelope_with_params(
        &inner_vk_digest_64,
        &claim_digest_64,
        &trans_env,
        Some(&hop3_params),
        None,
        Some(&hop4_m24_params),
      )?;
      if vh != trans_hdr {
        return Err(WhirD2Error::BackendFailed(
          "Hop 4a transparent self-verification header mismatch".into(),
        ));
      }
      Some(trans_env)
    } else {
      None
    };

    Ok(WhirD2CompressedEnvelope {
      header,
      hop3_vk_digest_64,
      hop4a_vk_digest_64,
      hop4_root0: inner.hop4_root0,
      hop3_proof_bytes: inner.hop3_proof_bytes,
      stats: inner.stats,
      envelope,
      hop4a_transparent_envelope,
    })
  }

  /// Verifies a `WhirEnvelopeHeaderV2` envelope fail-closed against
  /// `(expected_inner_vk, expected_claim_digest)`.
  pub fn verify_envelope(
    &self,
    expected_inner_vk: &Digest64,
    expected_claim_digest: &Digest64,
    envelope: &[u8],
  ) -> Result<(WhirEnvelopeHeaderV2, Digest64), WhirD2Error> {
    self.verify_envelope_with_params(
      expected_inner_vk,
      expected_claim_digest,
      envelope,
      None,
      None,
      None,
    )
  }

  /// Verifies a `WhirEnvelopeHeaderV2` envelope with optional custom `WhirParams` overrides.
  pub fn verify_envelope_with_params(
    &self,
    expected_inner_vk: &Digest64,
    expected_claim_digest: &Digest64,
    envelope: &[u8],
    custom_hop3_params: Option<&WhirParams>,
    custom_hop4a_params: Option<&WhirParams>,
    custom_hop4_params: Option<&WhirParams>,
  ) -> Result<(WhirEnvelopeHeaderV2, Digest64), WhirD2Error> {
    let hdr = WhirEnvelopeHeaderV2::decode(
      envelope,
      self.config.enforce_prod_geometry,
      self.config.enforce_size_cap,
    )?;
    if &hdr.inner_vk_digest_64 != expected_inner_vk {
      return Err(WhirD2Error::InnerVkMismatch);
    }
    if self.config.require_pinned_vk && !is_pinned_aggr_v7_vk64(expected_inner_vk) {
      return Err(WhirD2Error::UnpinnedInnerVk(digest64_to_hex(expected_inner_vk)));
    }
    if &hdr.claim_digest_64 != expected_claim_digest {
      return Err(WhirD2Error::ClaimDigestMismatch);
    }
    let inner = &envelope[WHIR_ENVELOPE_HEADER_V2_LEN..];
    let _ = unpack_hop4_inner_envelope(inner, hdr.zk, None)?;
    let hop3_params = custom_hop3_params
      .cloned()
      .unwrap_or_else(|| hdr.hop3_tier.hop3_whir_params());
    let hop4_params = custom_hop4_params
      .cloned()
      .unwrap_or_else(|| hdr.hop4_whir_params());
    let hop3_vk = whir_prover::compute_hop3_vk_digest64(&hop3_params, &hdr.inner_vk_digest_64);
    let bound_prev_vk = if hdr.via_m24_bridge {
      if self.config.enforce_prod_geometry {
        hdr.effective_prev_vk_digest64()
      } else {
        let default_h4a = hdr.preset.hop4_m24_transparent_params();
        let h4a_params = custom_hop4a_params.unwrap_or(&default_h4a);
        whir_prover::compute_hop4a_vk_digest64(h4a_params, &hdr.inner_vk_digest_64, &hop3_vk)
      }
    } else {
      hop3_vk
    };
    let root0 = self.backend.verify_hop4_inner(
      &hdr,
      &bound_prev_vk,
      &hop3_params,
      &hop4_params,
      inner,
    )?;
    Ok((hdr, root0))
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  struct MockAcceptingBackend {
    emit_oversized: bool,
  }

  impl WhirD2Backend for MockAcceptingBackend {
    fn derive_inner_vk_digest_64(&self, aggr_vk_bytes: &[u8]) -> Result<Digest64, WhirD2Error> {
      extract_v7_vk64_from_key_bytes(aggr_vk_bytes)
    }

    fn prove_hop3_and_hop4(
      &self,
      req: &WhirD2ProveRequest<'_>,
    ) -> Result<WhirD2InnerProof, WhirD2Error> {
      let hdr4 = if req.mode.is_zk() { WHIR_ZK_HEADER } else { WHIR_TRANSPARENT_HEADER };
      let mut air = Vec::from(hdr4);
      air.extend_from_slice(&[0x11, 0x22, 0x33, 0x44]);
      let mut whir = Vec::from(hdr4);
      if self.emit_oversized {
        let cap = max_envelope_bytes_for_mode(req.mode.is_zk());
        whir.resize(cap - WHIR_ENVELOPE_HEADER_V2_LEN, 0x55);
      } else {
        whir.extend_from_slice(&[0xAA, 0xBB, 0xCC, 0xDD]);
      }
      let inner_envelope = pack_hop4_inner_envelope(req.mode.is_zk(), &air, &whir)?;
      let bound_prev = req.hop4a_vk_digest_64.unwrap_or(req.hop3_vk_digest_64);
      Ok(WhirD2InnerProof {
        inner_envelope,
        hop4_root0: bound_prev,
        hop3_proof_bytes: 700_000,
        stats: whir_prover::Hop4ProofStats {
          total_bytes: 0,
          air_sumcheck_bytes: 0,
          whir_stats: whir_prover::WhirProofStats {
            total_bytes: 0,
            front_bytes: 0,
            openings_bytes: 0,
            residual_bytes: 0,
            round_leaf_bytes: vec![],
            round_salt_bytes: vec![],
            round_sibling_count: vec![],
            prove_ms: 0.0,
          },
          prove_ms: 0.0,
          verify_ms: 0.0,
        },
        hop4a_inner_envelope: None,
      })
    }

    fn verify_hop4_inner(
      &self,
      _hdr: &WhirEnvelopeHeaderV2,
      bound_prev_vk_digest_64: &Digest64,
      _hop3_params: &WhirParams,
      _hop4_params: &WhirParams,
      _inner_envelope: &[u8],
    ) -> Result<Digest64, WhirD2Error> {
      Ok(*bound_prev_vk_digest_64)
    }
  }

  fn synthetic_layout8_vk(vk64: &Digest64) -> Vec<u8> {
    let mut vk = vec![0u8; 96];
    vk[0..2].copy_from_slice(&8u16.to_le_bytes());
    vk[2..4].copy_from_slice(&5u16.to_le_bytes());
    vk[4..6].copy_from_slice(&1u16.to_le_bytes());
    vk[6..70].copy_from_slice(&digest64_to_bytes(vk64));
    vk
  }

  fn sample_claims_bincode() -> Vec<u8> {
    // 1 claim row of 2 Goldilocks words: [42, 7]
    let mut bs = Vec::new();
    bs.extend_from_slice(&1u64.to_le_bytes());
    bs.extend_from_slice(&2u64.to_le_bytes());
    bs.extend_from_slice(&42u64.to_le_bytes());
    bs.extend_from_slice(&7u64.to_le_bytes());
    bs
  }

  #[test]
  fn all_prod_presets_and_tiers_header_roundtrip() {
    let vk = PinnedAggrV7Vk::Hop25Tiling2V7A.digest64();
    let cl = v7_claim_digest64_from_bincode(&sample_claims_bincode()).unwrap();
    for preset in [Hop4Preset::V7J, Hop4Preset::Cdhz25] {
      for zk in [false, true] {
        for tier in [Hop3Tier::Shards8, Hop3Tier::Shard1, Hop3Tier::Shards5] {
          for hdr in [
            WhirEnvelopeHeaderV2::new_prod(zk, preset, tier, vk, cl),
            WhirEnvelopeHeaderV2::new_prod_direct_m23(zk, preset, tier, vk, cl),
          ] {
            let enc = hdr.encode(true).expect("prod header must encode");
            assert_eq!(enc.len(), WHIR_ENVELOPE_HEADER_V2_LEN);
            let dec = WhirEnvelopeHeaderV2::decode(&enc, true, true)
              .expect("prod header must decode");
            assert_eq!(dec, hdr);
          }
        }
      }
    }
  }

  #[test]
  fn hop3_tier_auto_selector_matches_spec() {
    assert_eq!(Hop3Tier::select_for_shards(0), Err(WhirD2Error::InvalidShardCount(0)));
    assert_eq!(Hop3Tier::select_for_shards(1), Ok(Hop3Tier::Shard1));
    for s in 2..=5 {
      assert_eq!(Hop3Tier::select_for_shards(s), Ok(Hop3Tier::Shards5));
    }
    for s in 6..=8 {
      assert_eq!(Hop3Tier::select_for_shards(s), Ok(Hop3Tier::Shards8));
    }
    assert_eq!(Hop3Tier::select_for_shards(9), Err(WhirD2Error::InvalidShardCount(9)));
  }

  #[test]
  fn strict_mode_caps_and_header_negative_controls() {
    let vk = PinnedAggrV7Vk::AggregationV7.digest64();
    let cl = v7_claim_digest64_from_bincode(&sample_claims_bincode()).unwrap();
    let hdr = WhirEnvelopeHeaderV2::new_prod(true, Hop4Preset::V7J, Hop3Tier::Shards5, vk, cl);
    let enc = hdr.encode(true).unwrap();

    // 1. Strict mode-aware caps:
    //    - F9 05 ZK: 559,999 OK, 560,000 REJECTED.
    //    - F9 04 Transparent: 511,999 OK, 512,000 REJECTED.
    let mut ok_max = enc.to_vec();
    ok_max.resize(WHIR_MAX_ENVELOPE_BYTES - 1, 0);
    assert_eq!(WhirEnvelopeHeaderV2::decode(&ok_max, true, true).unwrap(), hdr);

    let mut exact_cap = enc.to_vec();
    exact_cap.resize(WHIR_MAX_ENVELOPE_BYTES, 0);
    assert_eq!(
      WhirEnvelopeHeaderV2::decode(&exact_cap, true, true),
      Err(WhirD2Error::EnvelopeOversized {
        size: WHIR_MAX_ENVELOPE_BYTES,
        cap: WHIR_MAX_ENVELOPE_BYTES,
      })
    );

    let trans_hdr =
      WhirEnvelopeHeaderV2::new_prod(false, Hop4Preset::V7J, Hop3Tier::Shard1, vk, cl);
    let trans_enc = trans_hdr.encode(true).unwrap();
    let mut ok_trans = trans_enc.to_vec();
    ok_trans.resize(WHIR_MAX_TRANSPARENT_ENVELOPE_BYTES - 1, 0);
    assert_eq!(WhirEnvelopeHeaderV2::decode(&ok_trans, true, true).unwrap(), trans_hdr);
    let mut exact_trans = trans_enc.to_vec();
    exact_trans.resize(WHIR_MAX_TRANSPARENT_ENVELOPE_BYTES, 0);
    assert_eq!(
      WhirEnvelopeHeaderV2::decode(&exact_trans, true, true),
      Err(WhirD2Error::EnvelopeOversized {
        size: WHIR_MAX_TRANSPARENT_ENVELOPE_BYTES,
        cap: WHIR_MAX_TRANSPARENT_ENVELOPE_BYTES,
      })
    );

    // 2. Truncated header rejected.
    assert!(matches!(
      WhirEnvelopeHeaderV2::decode(&enc[..140], true, true),
      Err(WhirD2Error::TruncatedHeader { needed: 141, available: 140 })
    ));

    // 3. v1 stub & dev envelope versions rejected.
    for bad_ver in [0u8, 1, 3, 0xFF] {
      let mut bad = enc;
      bad[11] = bad_ver;
      assert_eq!(
        WhirEnvelopeHeaderV2::decode(&bad, true, true),
        Err(WhirD2Error::UnsupportedEnvelopeVersion(bad_ver))
      );
    }

    // 4. Dev IxVersion (`0xFF 0x06`, `0x00 0x05`) and non-WHIR tags (`F9 00`, `F9 02`) rejected.
    for bad_hdr4 in [
      [0xF9, 0x05, 0xFF, 0x06],
      [0xF9, 0x05, 0x00, 0x05],
      [0xF9, 0x00, 0x00, 0x06],
      [0xF9, 0x02, 0x00, 0x06],
    ] {
      let mut bad = enc;
      bad[0..4].copy_from_slice(&bad_hdr4);
      assert!(matches!(
        WhirEnvelopeHeaderV2::decode(&bad, true, true),
        Err(WhirD2Error::InvalidHeader { .. })
      ));
    }

    // 5. Reserved flag bits (4..7), invalid hop3Tier=3, and invalid bridge combos rejected.
    for bit in 4..8u8 {
      let mut bad = enc;
      bad[10] |= 1u8 << bit;
      assert!(matches!(
        WhirEnvelopeHeaderV2::decode(&bad, true, true),
        Err(WhirD2Error::ReservedFlagsNonZero(_))
      ));
    }
    let mut bad_tier = enc;
    bad_tier[10] = 0x01 | (3 << 1);
    assert_eq!(
      WhirEnvelopeHeaderV2::decode(&bad_tier, true, true),
      Err(WhirD2Error::InvalidHop3Tier(3))
    );
    // m=24 ZK rejected (exceeds cap), and ALL transparent with via_m24_bridge=1 rejected (Helium QC P2-2).
    let mut m24_zk = enc;
    m24_zk[6..8].copy_from_slice(&24u16.to_le_bytes());
    assert!(matches!(
      WhirEnvelopeHeaderV2::decode(&m24_zk, true, true),
      Err(WhirD2Error::InvalidGeometry { log_n: 24, .. })
    ));
    let mut m24_trans_bridge = WhirEnvelopeHeaderV2::new_prod(
      false,
      Hop4Preset::V7J,
      Hop3Tier::Shards8,
      vk,
      cl,
    )
    .encode(true)
    .unwrap();
    m24_trans_bridge[10] |= 0x08;
    assert!(matches!(
      WhirEnvelopeHeaderV2::decode(&m24_trans_bridge, true, true),
      Err(WhirD2Error::InvalidGeometry { log_n: 24, .. })
    ));
    let mut m23_trans_bridge = trans_enc;
    m23_trans_bridge[10] |= 0x08;
    assert!(matches!(
      WhirEnvelopeHeaderV2::decode(&m23_trans_bridge, true, true),
      Err(WhirD2Error::InvalidGeometry { log_n: 23, .. })
    ));

    // 6. ZK missing fixedOuterShape or wrong saltBytes rejected.
    let mut no_fix = enc;
    no_fix[10] &= !0x01;
    assert_eq!(
      WhirEnvelopeHeaderV2::decode(&no_fix, true, true),
      Err(WhirD2Error::MissingFixedOuterShape)
    );
    let mut bad_salt = enc;
    bad_salt[12] = 0;
    assert_eq!(
      WhirEnvelopeHeaderV2::decode(&bad_salt, true, true),
      Err(WhirD2Error::InvalidSaltBytes { zk: true, got: 0 })
    );

    // 7. Old v1 geometry (logN=20), retired m=22 ZK, and wrong CDHZ25 ZK qpow=32 rejected.
    for old_m in [20u16, 22u16] {
      let mut old_log_n = enc;
      old_log_n[6..8].copy_from_slice(&old_m.to_le_bytes());
      assert!(matches!(
        WhirEnvelopeHeaderV2::decode(&old_log_n, true, true),
        Err(WhirD2Error::InvalidGeometry { .. })
      ));
    }
    let mut bad_cdhz_qpow = WhirEnvelopeHeaderV2::new_prod(
      true,
      Hop4Preset::Cdhz25,
      Hop3Tier::Shards8,
      vk,
      cl,
    )
    .encode(true)
    .unwrap();
    bad_cdhz_qpow[8] = 32; // CDHZ25 ZK requires 34
    assert!(matches!(
      WhirEnvelopeHeaderV2::decode(&bad_cdhz_qpow, true, true),
      Err(WhirD2Error::InvalidGeometry { .. })
    ));
  }

  #[test]
  fn inner_envelope_pack_unpack_and_trailing_bytes_rejection() {
    for zk in [false, true] {
      let hdr4 = if zk { WHIR_ZK_HEADER } else { WHIR_TRANSPARENT_HEADER };
      let mut air = Vec::from(hdr4);
      air.extend_from_slice(&[1, 2, 3, 4, 5]);
      let mut whir = Vec::from(hdr4);
      whir.extend_from_slice(&[9, 8, 7]);
      let packed = pack_hop4_inner_envelope(zk, &air, &whir).unwrap();
      let (u_air, u_whir) =
        unpack_hop4_inner_envelope(&packed, zk, Some(packed.len())).unwrap();
      assert_eq!(u_air, air);
      assert_eq!(u_whir, whir);

      // Trailing byte rejected when expected length is checked.
      let mut with_trail = packed.clone();
      with_trail.push(0x00);
      assert_eq!(
        unpack_hop4_inner_envelope(&with_trail, zk, Some(packed.len())),
        Err(WhirD2Error::TrailingBytes(1))
      );

      // Opposite mode rejected.
      assert!(matches!(
        unpack_hop4_inner_envelope(&packed, !zk, None),
        Err(WhirD2Error::InnerFramingError(_))
      ));
    }
  }

  #[test]
  fn compressor_plumbing_pinned_vk_cap_and_live_backend_fail_closed_on_malformed() {
    let vk_c = PinnedAggrV7Vk::AggregationV7A.digest64();
    let vk_bytes = synthetic_layout8_vk(&vk_c);
    let claims = sample_claims_bincode();

    // 1. Live backend rejects malformed synthetic VK/batch proof fail-closed (NEVER accepts dummies!).
    let live = WhirD2Compressor::with_live_backend(WhirD2CompressConfig::v7_j_zk());
    assert!(matches!(
      live.compress_batch_proof(&vk_bytes, &claims, &[0u8; 16], 4),
      Err(WhirD2Error::MalformedV7Key(_) | WhirD2Error::BackendFailed(_))
    ));

    // 2. Mock backend round-trips cleanly with auto-selected Hop3Tier::Shards5 (S=4).
    // Degenerate zero & constant ZK seeds must fail closed (P1-1), while OS CSPRNG passes!
    assert!(
      WhirD2CompressConfig::cdhz25_zk()
        .with_zk_seed([0u8; 32])
        .validate()
        .is_err(),
      "all-zero zk_seed must be rejected by WhirD2CompressConfig::validate"
    );
    assert!(
      WhirD2CompressConfig::cdhz25_zk()
        .with_zk_seed([0x42u8; 32])
        .validate()
        .is_err(),
      "constant repeated zk_seed must be rejected by WhirD2CompressConfig::validate"
    );
    let csprng_a = fill_os_csprng_seed().expect("OS CSPRNG seed A");
    let csprng_b = fill_os_csprng_seed().expect("OS CSPRNG seed B");
    assert_ne!(csprng_a, csprng_b, "OS CSPRNG must produce fresh distinct seeds");

    let cfg = WhirD2CompressConfig::cdhz25_zk().with_zk_seed(csprng_a);
    let comp = WhirD2Compressor::new(cfg, MockAcceptingBackend { emit_oversized: false });
    let out = comp
      .compress_batch_proof(&vk_bytes, &claims, &[0u8; 16], 4)
      .expect("mock D2 compress must succeed");
    assert_eq!(out.header.hop3_tier, Hop3Tier::Shards5);
    assert_eq!(out.header.preset, Hop4Preset::Cdhz25);
    assert_eq!(out.header.log_n, 23);
    assert_eq!(out.header.query_pow_bits, 34);
    assert!(out.header.via_m24_bridge);
    assert!(out.envelope.len() < WHIR_MAX_ENVELOPE_BYTES);

    // P2-4(b): production `Hop3Tier::Shard1` with redundant `via_m24_bridge = true` fails closed.
    let mut bad_s1_bridge =
      WhirEnvelopeHeaderV2::new_prod(true, Hop4Preset::V7J, Hop3Tier::Shard1, vk_c, out.header.claim_digest_64);
    bad_s1_bridge.via_m24_bridge = true;
    assert!(matches!(
      bad_s1_bridge.encode(true),
      Err(WhirD2Error::InvalidGeometry { .. })
    ));
    let mut bad_s1_bytes = out.envelope[..WHIR_ENVELOPE_HEADER_V2_LEN].to_vec();
    // Set tier bits (1..2) = Shard1 (1) while keeping fixed_outer_shape=1 & via_m24_bridge=1.
    bad_s1_bytes[10] = 0x01 | (1 << 1) | 0x08;
    assert!(matches!(
      WhirEnvelopeHeaderV2::decode(&bad_s1_bytes, true, true),
      Err(WhirD2Error::InvalidGeometry { .. })
    ));

    // 2b. 1-shard `Hop25Tiling2V7A` auto-selects `Hop3Tier::Shards5` (`m = 26`, bridged ZK).
    let vk_h25 = PinnedAggrV7Vk::Hop25Tiling2V7A.digest64();
    let vk_h25_bytes = synthetic_layout8_vk(&vk_h25);
    let out_h25 = comp
      .compress_batch_proof(&vk_h25_bytes, &claims, &[0u8; 16], 1)
      .expect("mock D2 Hop 2.5 1-shard compress must succeed");
    assert_eq!(out_h25.header.hop3_tier, Hop3Tier::Shards5);
    assert!(out_h25.header.via_m24_bridge);

    // 3. Unpinned VK fails closed before invoking backend.
    let mut bad_vk = vk_c;
    bad_vk[0] ^= 1;
    let bad_vk_bytes = synthetic_layout8_vk(&bad_vk);
    assert!(matches!(
      comp.compress_batch_proof(&bad_vk_bytes, &claims, &[0u8; 16], 1),
      Err(WhirD2Error::UnpinnedInnerVk(_))
    ));

    // 4. Oversized outputs (>= 560,000 B ZK & >= 512,000 B trans) fail closed strictly.
    for cfg_big in [WhirD2CompressConfig::v7_j_zk(), WhirD2CompressConfig::v7_j_transparent()] {
      let big_comp = WhirD2Compressor::new(
        cfg_big,
        MockAcceptingBackend { emit_oversized: true },
      );
      assert!(matches!(
        big_comp.compress_batch_proof(&vk_bytes, &claims, &[0u8; 16], 1),
        Err(WhirD2Error::EnvelopeOversized { .. })
      ));
    }
  }

  #[test]
  fn kat_vectors_for_lean_rust_parity() {
    // Hard cross-language KAT lock (Option A `m_4 = 23` + Option 1A `DOM_V7_VK_AUTH`):
    // every constant below MUST match `Tests/Ix/WhirD2Tests.lean` bit-for-bit across
    // Lean 4 and Rust (`claimDigest64`, all 3 `Hop3Tier` `hop3VkDigest64`, direct &
    // bridged `141 B` `WhirEnvelopeHeaderV2`, `hop4aVkDigest64`, and `208 B`/`272 B`
    // `hop4PubIoBytesOpt` anchored on `Hop25Tiling2V7A`).
    const KAT_CLAIM_DIGEST64_HEX: &str =
      "196c553fd83b95f4076dceeace76f0c1b907990ab9f6391392a1fc58821026a46afb1d7d8f7358b3d7aa6ff4398bdb82448ed763b6d2a4cfa60ceccba2d9464e";
    const KAT_HOP3_VK_S1_H25A_HEX: &str =
      "4a91b05a975c3a4dfef3ed62259dcf682dd764aac396ff3a77c3522e234a43e2b69a232f530692080119ffb690139381c8c88084fcf4031d40842a47752285dd";
    const KAT_HOP3_VK_S5_H25A_HEX: &str =
      "b0c955b45b3fa79649442cc3340a95ae48b5002515301627dca71ff426ef9c9550708f09d38a94d1f3d18fa55425c8dd6c413303275629461a797508602e3b33";
    const KAT_HOP3_VK_S8_H25A_HEX: &str =
      "e874a1ede7fb7999d7bd629198d02bd3fc3efd9d4a92939679eeae0ec6bde3cafb9893b2e4f6471638421fe6160043035ae776dec369553e1c40b4185f6642af";
    const KAT_HEADER141_CDHZ25_ZK_S5_H25A_HEX: &str =
      "f9050006050217002214050240e29c1245a7537e14dbc3ef8315f61074bf2e48a0183620fb2ef5d889ba41345c90ac13dc318bf501686bb36df2603103658ae6a7acbe8698272eda3192a5fcb6196c553fd83b95f4076dceeace76f0c1b907990ab9f6391392a1fc58821026a46afb1d7d8f7358b3d7aa6ff4398bdb82448ed763b6d2a4cfa60ceccba2d9464e";
    const KAT_PUB_IO_208_HASH_HEX: &str =
      "7425317ab22ba1fc11f85bca783fd18d7738cd5436352eca94ed4e3d628425c03997491e2a48e4eba4886232137a8ef5c22100bbf47aeb24adf1e9d37f64b0f2";

    let bytes_to_hex = |bs: &[u8]| -> String {
      const HEX: &[u8; 16] = b"0123456789abcdef";
      let mut out = String::with_capacity(bs.len() * 2);
      for &b in bs {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
      }
      out
    };

    let vk_v7 = PinnedAggrV7Vk::AggregationV7.digest64();
    let vk_a = PinnedAggrV7Vk::AggregationV7A.digest64();
    let vk_c = PinnedAggrV7Vk::AggregationV7C.digest64();
    let vk_h25 = PinnedAggrV7Vk::Hop25Tiling2V7A.digest64();
    let vk_h25c = PinnedAggrV7Vk::Hop25Tiling2V7C.digest64();
    assert_eq!(digest64_to_hex(&vk_v7), AGGREGATION_V7_VK64_HEX);
    assert_eq!(digest64_to_hex(&vk_a), AGGREGATION_V7_A_VK64_HEX);
    assert_eq!(digest64_to_hex(&vk_c), AGGREGATION_V7_C_VK64_HEX);
    assert_eq!(digest64_to_hex(&vk_h25), HOP25_TILING2_V7_A_VK64_HEX);
    assert_eq!(digest64_to_hex(&vk_h25c), HOP25_TILING2_V7_C_VK64_HEX);

    let cl = v7_claim_digest64_from_bincode(&sample_claims_bincode()).unwrap();
    assert_eq!(digest64_to_hex(&cl), KAT_CLAIM_DIGEST64_HEX);

    let h3_s1 = compute_hop3_vk_digest64(Hop3Tier::Shard1, &vk_h25);
    let h3_s5 = compute_hop3_vk_digest64(Hop3Tier::Shards5, &vk_h25);
    let h3_s8 = compute_hop3_vk_digest64(Hop3Tier::Shards8, &vk_h25);
    assert_eq!(digest64_to_hex(&h3_s1), KAT_HOP3_VK_S1_H25A_HEX);
    assert_eq!(digest64_to_hex(&h3_s5), KAT_HOP3_VK_S5_H25A_HEX);
    assert_eq!(digest64_to_hex(&h3_s8), KAT_HOP3_VK_S8_H25A_HEX);

    let hdr = WhirEnvelopeHeaderV2::new_prod_direct_m23(
      true,
      Hop4Preset::Cdhz25,
      Hop3Tier::Shards5,
      vk_h25,
      cl,
    );
    let hdr_bytes = hdr.encode(true).unwrap();
    assert_eq!(bytes_to_hex(&hdr_bytes), KAT_HEADER141_CDHZ25_ZK_S5_H25A_HEX);

    // Option A bridged header (`m_4 = 23`, `via_m24_bridge = true`, flags byte = 0x0D) & hop4aVk KAT locks:
    const KAT_HOP4A_VK_CDHZ25_S5_H25A_HEX: &str =
      "c6d9fc41172dc0ffcb022461baf61264bc11c352adb21d8b276784c9ed97fd0555a05fa6877c5ea246e35e098a0afddda8625a6094abc83c4caf5fdc4806f7b5";
    const KAT_HOP4A_VK_V7J_S8_H25A_HEX: &str =
      "1339b926cbd39d4a1b6c9759879a0fab70acb34b6520a7ae59756a313fdaec843fa685bcb1405c81f1726a6950f77f0039b297f5a60399eeee7e78319fcee55a";
    const KAT_HEADER141_BRIDGE_CDHZ25_ZK_S5_H25A_HEX: &str =
      "f90500060502170022140d0240e29c1245a7537e14dbc3ef8315f61074bf2e48a0183620fb2ef5d889ba41345c90ac13dc318bf501686bb36df2603103658ae6a7acbe8698272eda3192a5fcb6196c553fd83b95f4076dceeace76f0c1b907990ab9f6391392a1fc58821026a46afb1d7d8f7358b3d7aa6ff4398bdb82448ed763b6d2a4cfa60ceccba2d9464e";

    let hdr_b = WhirEnvelopeHeaderV2::new_prod(
      true,
      Hop4Preset::Cdhz25,
      Hop3Tier::Shards5,
      vk_h25,
      cl,
    );
    let hdr_b_bytes = hdr_b.encode(true).unwrap();
    assert_eq!(hdr_b_bytes[10], 0x0D); // fixedOuterShape(1) | s5(2<<1) | viaM24Bridge(1<<3)
    assert_eq!(bytes_to_hex(&hdr_b_bytes), KAT_HEADER141_BRIDGE_CDHZ25_ZK_S5_H25A_HEX);
    assert_eq!(WhirEnvelopeHeaderV2::decode(&hdr_b_bytes, true, true).unwrap(), hdr_b);

    let h4a_cdhz_s5 = compute_hop4a_vk_digest64(Hop4Preset::Cdhz25, &vk_h25, &h3_s5);
    let h4a_v7j_s8 = compute_hop4a_vk_digest64(Hop4Preset::V7J, &vk_h25, &h3_s8);
    assert_eq!(digest64_to_hex(&h4a_cdhz_s5), KAT_HOP4A_VK_CDHZ25_S5_H25A_HEX);
    assert_eq!(digest64_to_hex(&h4a_v7j_s8), KAT_HOP4A_VK_V7J_S8_H25A_HEX);
    assert_eq!(hdr_b.effective_prev_vk_digest64(), h4a_cdhz_s5);

    let pub_io = build_hop4_pub_io_bytes(&vk_h25, &cl, &h3_s5);
    assert_eq!(&pub_io[0..16], HOP4_PUB_IO_DOMAIN);
    assert_eq!(&pub_io[16..80], &digest64_to_bytes(&vk_h25));
    assert_eq!(&pub_io[80..144], &digest64_to_bytes(&cl));
    assert_eq!(&pub_io[144..208], &digest64_to_bytes(&h3_s5));
    let pub_io_hash = WhirDomain::TxInit.hash_digest64(&pub_io);
    assert_eq!(digest64_to_hex(&pub_io_hash), KAT_PUB_IO_208_HASH_HEX);

    let pub_io_272 = build_hop4_pub_io_bytes_opt(&vk_h25, &cl, &h3_s5, Some(&h4a_cdhz_s5));
    assert_eq!(pub_io_272.len(), 272);
    assert_eq!(&pub_io_272[..208], &pub_io[..]);
    assert_eq!(&pub_io_272[208..272], &digest64_to_bytes(&h4a_cdhz_s5));
  }

  #[test]
  fn v7_claim_digest64_framing_kats_and_adversarial_separation() {
    use multi_stark::{p3_field::PrimeCharacteristicRing, types::Val};
    use whir_prover::field_ext5::Val as WhirVal;

    let encode_rows = |rows: &[&[u64]]| -> Vec<u8> {
      let mut out = Vec::new();
      out.extend_from_slice(&(rows.len() as u64).to_le_bytes());
      for row in rows {
        out.extend_from_slice(&(row.len() as u64).to_le_bytes());
        for &w in *row {
          out.extend_from_slice(&w.to_le_bytes());
        }
      }
      out
    };

    let b_12_3 = encode_rows(&[&[1, 2], &[3]]);
    let b_1_23 = encode_rows(&[&[1], &[2, 3]]);
    let b_123 = encode_rows(&[&[1, 2, 3]]);
    let b_empty = encode_rows(&[]);
    let b_one_empty = encode_rows(&[&[]]);

    let d_12_3 = v7_claim_digest64_from_bincode(&b_12_3).unwrap();
    let d_1_23 = v7_claim_digest64_from_bincode(&b_1_23).unwrap();
    let d_123 = v7_claim_digest64_from_bincode(&b_123).unwrap();
    let d_empty = v7_claim_digest64_from_bincode(&b_empty).unwrap();
    let d_one_empty = v7_claim_digest64_from_bincode(&b_one_empty).unwrap();

    assert_eq!(
      digest64_to_hex(&d_12_3),
      "9c27d5570463fa99eb3090525c72b09fb5d706d57d2adc6ee8965cebaa47cd4d\
       8abc4ca019b44b899c491e3efcba33bc5a19863a369376b9d4f7822aef4ab275"
    );
    assert_eq!(
      digest64_to_hex(&d_1_23),
      "acba5c4b33242babc1015f7f212dc17a7c3cd5285d8bb3cbda85d26e319c75cf\
       39e56d548d663e466b9135e3db50b2997fa211d33a9acde8072763f003c4c211"
    );

    assert_ne!(d_12_3, d_1_23);
    assert_ne!(d_12_3, d_123);
    assert_ne!(d_1_23, d_123);
    assert_ne!(d_empty, d_one_empty);

    // Cross-crate parity with `whir_prover` and `stark_verifier`.
    assert_eq!(
      d_12_3,
      whir_prover::v7_claim_digest_64_from_claims(&[
        vec![WhirVal::from_u64(1), WhirVal::from_u64(2)],
        vec![WhirVal::from_u64(3)],
      ])
    );
    assert_eq!(
      d_123,
      whir_prover::v7_claim_digest_64_from_row(&[
        WhirVal::from_u64(1),
        WhirVal::from_u64(2),
        WhirVal::from_u64(3),
      ])
    );
    assert_eq!(
      digest64_to_bytes(&d_12_3),
      stark_verifier::v7::v7_claim_digest_64(&[
        vec![Val::from_u64(1), Val::from_u64(2)],
        vec![Val::from_u64(3)],
      ])
    );
    assert_eq!(
      digest64_to_bytes(&d_123),
      stark_verifier::v7::hash_publics_v7(&[
        Val::from_u64(1),
        Val::from_u64(2),
        Val::from_u64(3),
      ])
    );

    // Strict domain separation from `Blake2bDomain::V7VerifyingKey`.
    assert_ne!(
      digest64_to_bytes(&d_12_3),
      Blake2bDomain::V7VerifyingKey.hash_bytes(&b_12_3)
    );
  }

  /// Live end-to-end Rust test exercising `WhirD2Compressor` + `LiveW2ProverBackend`
  /// on a genuine `multi-stark` Protocol `v7` `PinnedBatchProof` through:
  /// 1. Direct `F9 04` Transparent (`S = 1`, `via_m24_bridge = false`, `< 512,000 B`),
  /// 2. Direct `F9 05` ZK (`S = 1`, `via_m24_bridge = false`, `< 560,000 B`),
  /// 3. Bridged `F9 05` ZK (`S = 2`, `Hop 3 -> Hop 4a -> Hop 4b`, `via_m24_bridge = true`, `< 560,000 B`).
  ///
  /// Also verifies 1-byte tamper, wrong-VK, wrong-claim, and trailing-byte negative controls.
  #[test]
  #[ignore = "live CPU MultiStark -> Hop3 -> Hop4 E2E; run with --release -- --ignored"]
  fn live_w2_prover_backend_real_v7_batch_to_hop4_direct_and_bridged_e2e() {
    use aiur::trace::stark::V7Parameters;
    use multi_stark::{
      batch::{BatchMessage, ShardInput},
      expr::Expr,
      lookup::Lookup,
      p3_field::PrimeCharacteristicRing,
      p3_matrix::dense::RowMajorMatrix,
      system::{CircuitInputs, System, SystemWitness},
      types::{GoldilocksBlake2b512V7Config, Val},
    };
    use stark_verifier::v7::v7_vk_to_bytes;

    let v7_params = V7Parameters {
      log_blowup: 2,
      num_queries: 2,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
      max_log_arity: 2,
      log_final_poly_len: 1,
    };
    let cfg_v7 =
      GoldilocksBlake2b512V7Config::new(v7_params.commitment(), v7_params.fri());
    let prep_vals: Vec<Val> = (0..16u64).map(Val::from_u64).collect();
    let circ0 = CircuitInputs::<Val> {
      main_width: 1,
      preprocessed: Some(RowMajorMatrix::new(prep_vals, 1)),
      lookups: vec![Lookup::pull(
        Expr::main(0),
        vec![Expr::constant(Val::ONE), Expr::preprocessed(0)],
      )],
      lookup_group_size: 1,
      ..Default::default()
    };
    let circ1 = CircuitInputs::<Val> {
      main_width: 4,
      constraints: vec![
        Expr::main(0) + Expr::main(1) - Expr::main(2),
        Expr::main(3) * (Expr::main(3) - Expr::constant(Val::ONE)),
      ],
      lookups: vec![
        Lookup::push(
          Expr::constant(Val::ONE),
          vec![Expr::constant(Val::ONE), Expr::main(0)],
        ),
        Lookup::push(
          Expr::constant(Val::ONE),
          vec![Expr::constant(Val::ONE), Expr::main(1)],
        ),
        Lookup::pull(
          Expr::main(3),
          vec![
            Expr::constant(Val::from_u64(2)),
            Expr::main(0),
            Expr::main(1),
            Expr::main(2),
          ],
        ),
      ],
      lookup_group_size: 2,
      ..Default::default()
    };
    let (system, pk) = System::new(cfg_v7, [circ0, circ1]);
    let vk_bytes = v7_vk_to_bytes(&system, v7_params).expect("encode v7 vk");
    let inner_vk = extract_v7_vk_auth64_from_key_bytes(&vk_bytes, false).expect("extract vk_auth64");

    let encode_claims = |rows: &[&[u64]]| -> Vec<u8> {
      let mut out = Vec::new();
      out.extend_from_slice(&(rows.len() as u64).to_le_bytes());
      for row in rows {
        out.extend_from_slice(&(row.len() as u64).to_le_bytes());
        for &w in *row {
          out.extend_from_slice(&w.to_le_bytes());
        }
      }
      out
    };

    // Case A & B: 1-shard (`Hop3Tier::Shard1`) -> Direct `F9 04` Transparent & Direct `F9 05` ZK.
    let mut rc1 = [0u64; 16];
    let mut add1 = Vec::with_capacity(8 * 4);
    for r in 0..8usize {
      let (a, b, act) = if r == 0 { (2u64, 3u64, 1u64) } else { (1, 4, 0) };
      rc1[usize::try_from(a).unwrap()] += 1;
      rc1[usize::try_from(b).unwrap()] += 1;
      add1.extend_from_slice(&[
        Val::from_u64(a),
        Val::from_u64(b),
        Val::from_u64(a + b),
        Val::from_u64(act),
      ]);
    }
    let s0_wit1 = SystemWitness::from_stage_1(
      vec![
        RowMajorMatrix::new(rc1.iter().map(|&c| Val::from_u64(c)).collect(), 1),
        RowMajorMatrix::new(add1, 4),
      ],
      &system,
    );
    let bp1 = system.prove_batch(
      &pk,
      vec![ShardInput {
        claims: vec![vec![
          Val::from_u64(2),
          Val::from_u64(2),
          Val::from_u64(3),
          Val::from_u64(5),
        ]],
        witness: s0_wit1,
      }],
      vec![],
    );
    system.verify_batch(&bp1).expect("1-shard v7 batch verifies");
    let bp1_bytes = bp1.to_bytes().expect("bp1 to_bytes");
    let claims1 = encode_claims(&[&[2, 2, 3, 5]]);
    let claim1_dig = v7_claim_digest64_from_bincode(&claims1).unwrap();

    let decoded_sys = whir_prover::decode_v7_key_bytes(&vk_bytes, false)
      .expect("decode_v7_key_bytes must accept stark_verifier::v7::v7_vk_to_bytes");
    let decoded_bp1 = whir_prover::decode_v7_pinned_batch_proof(&bp1_bytes)
      .expect("decode_v7_pinned_batch_proof must accept multi-stark BatchProof::to_bytes");
    assert_eq!(decoded_sys.vk_auth_digest_64(), inner_vk);
    assert_eq!(decoded_bp1.claim_digest_64(), claim1_dig);
    whir_prover::verify_v7_batch_ref(&decoded_sys, &decoded_bp1)
      .expect("verify_v7_batch_ref must accept 1-shard v7 batch");

    let pick_hop3_params = |pb: &whir_prover::V7PinnedBatchProof| -> WhirParams {
      let compiled = whir_prover::build_prog_verify_batch_v7(false);
      let (wit_s, wit_e) =
        whir_prover::hop3_v7_aggr_air::encode_hop3_witness_tapes(&decoded_sys, pb, false)
          .expect("encode_hop3_witness_tapes");
      let mut pub_io = std::collections::BTreeMap::new();
      let cl = pb.claim_digest_64();
      for (base, dig) in [(0u64, &inner_vk), (4u64, &cl)] {
        for k in 0..4u64 {
          let w0 = dig[usize::try_from(2 * k).unwrap()];
          let w1 = dig[usize::try_from(2 * k + 1).unwrap()];
          pub_io.insert(
            base + k,
            [
              u32::try_from(w0 & 0xFFFF_FFFF).unwrap(),
              u32::try_from(w0 >> 32).unwrap(),
              u32::try_from(w1 & 0xFFFF_FFFF).unwrap(),
              u32::try_from(w1 >> 32).unwrap(),
            ],
          );
        }
      }
      let tr = whir_prover::run_micro_vm(
        &compiled.prog,
        &pub_io,
        &wit_s,
        &wit_e,
        compiled.mem_size,
        1 << 22,
      )
      .expect("Hop 3 MicroVM must accept real multi-stark v7 proof");
      let mrows = whir_prover::estimate_micro_vm_macro_rows(&compiled.prog, &tr);
      let mut log_n = 17usize;
      while (1usize << (log_n - 2)) - whir_prover::gadgets::XOR_LUT_MACRO_ROWS < mrows {
        log_n += 1;
      }
      let rounds = (log_n - 7) / 3;
      WhirParams {
        log_n,
        num_cols: 20,
        initial_log_inv_rate: 3,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: log_n - 3 * rounds,
        ood_samples: 2,
        query_pow_bits: 0,
        queries: vec![2; rounds],
      }
    };

    let h3_p1 = pick_hop3_params(&decoded_bp1);
    let h4_direct_p = WhirParams {
      log_n: 22,
      num_cols: 20,
      initial_log_inv_rate: 2,
      folding_factor: 3,
      domain_shrink: 1,
      final_log_len: 7,
      ood_samples: 2,
      query_pow_bits: 0,
      queries: vec![2, 2, 2, 2, 2],
    };

    let direct_seed: [u8; 32] =
      core::array::from_fn(|i| u8::try_from((i * 31 + 0x5A) & 0xFF).unwrap());
    for (mode, seed) in [
      (WhirMode::Transparent, None),
      (WhirMode::Zk, Some(direct_seed)),
    ] {
      let mut cfg = if mode.is_zk() {
        WhirD2CompressConfig::v7_j_zk()
      } else {
        WhirD2CompressConfig::v7_j_transparent()
      };
      cfg.zk_seed = seed;
      cfg.require_pinned_vk = false;
      cfg.enforce_prod_geometry = false;
      cfg.panel_cols = Some(4);
      let backend = LiveW2ProverBackend::custom(
        false,
        h3_p1.clone(),
        h4_direct_p.clone(),
        None,
      )
      .with_panel_cols(Some(4));
      let comp = WhirD2Compressor::new(cfg, backend);
      let out = comp
        .compress_batch_proof_with_params(
          &vk_bytes,
          &claims1,
          &bp1_bytes,
          1,
          Some(h3_p1.clone()),
          None,
          Some(h4_direct_p.clone()),
        )
        .expect("live direct Option D2 compress must succeed");
      eprintln!(
        "[LIVE D2 DIRECT] mode={:?} h3_log_n={} h4_log_n={} env={} B (cap {} B)",
        mode,
        h3_p1.log_n,
        h4_direct_p.log_n,
        out.envelope.len(),
        max_envelope_bytes_for_mode(mode.is_zk()),
      );
      assert_eq!(out.header.zk, mode.is_zk());
      assert_eq!(out.header.hop3_tier, Hop3Tier::Shard1);
      assert!(!out.header.via_m24_bridge);
      assert!(out.envelope.len() < max_envelope_bytes_for_mode(mode.is_zk()));

      // Tamper negative controls: flags (`via_m24_bridge`, reserved, and `fixed_outer_shape` in ZK),
      // `envelopeVersion`, `innerVkDigest64`, `claimDigest64`, AIR body, WHIR tail, trailing byte.
      let mut flips: Vec<(&str, usize, u8)> = vec![
        ("flags via_m24_bridge bit", 10, 0x08),
        ("flags reserved bit 4", 10, 0x10),
        ("envelopeVersion", 11, 0x01),
        ("innerVkDigest64", 13, 0x01),
        ("claimDigest64", 80, 0x01),
        ("inner AIR section", 150, 0x01),
        ("outer WHIR proof tail", out.envelope.len() - 1, 0x01),
      ];
      if mode.is_zk() {
        flips.push(("ZK fixed_outer_shape bit", 10, 0x01));
      }
      for (label, flip_idx, mask) in flips {
        let mut bad = out.envelope.clone();
        bad[flip_idx] ^= mask;
        assert!(
          comp
            .verify_envelope_with_params(
              &inner_vk,
              &claim1_dig,
              &bad,
              Some(&h3_p1),
              None,
              Some(&h4_direct_p),
            )
            .is_err(),
          "tamper ({label} @ {flip_idx}) must fail closed"
        );
      }
      let mut trail = out.envelope.clone();
      trail.push(0);
      assert!(
        comp
          .verify_envelope_with_params(
            &inner_vk,
            &claim1_dig,
            &trail,
            Some(&h3_p1),
            None,
            Some(&h4_direct_p),
          )
          .is_err(),
        "trailing byte must fail closed"
      );
      let mut wrong_claim = claim1_dig;
      wrong_claim[0] ^= 1;
      assert!(
        comp
          .verify_envelope_with_params(
            &inner_vk,
            &wrong_claim,
            &out.envelope,
            Some(&h3_p1),
            None,
            Some(&h4_direct_p),
          )
          .is_err(),
        "wrong claim digest must fail closed"
      );
    }

    // Case C: 2-shard (`Hop3Tier::Shards5`) -> Bridged `F9 05` ZK (`Hop 3 -> Hop 4a -> Hop 4b`, `via_m24_bridge = true`).
    let mut rc2 = [0u64; 16];
    let mut s0_add = Vec::with_capacity(8 * 4);
    let mut s1_add = Vec::with_capacity(8 * 4);
    for r in 0..8usize {
      let (a0, b0, act0) = if r == 0 { (2u64, 3u64, 1u64) } else { (1, 4, 0) };
      rc2[usize::try_from(a0).unwrap()] += 1;
      rc2[usize::try_from(b0).unwrap()] += 1;
      s0_add.extend_from_slice(&[
        Val::from_u64(a0),
        Val::from_u64(b0),
        Val::from_u64(a0 + b0),
        Val::from_u64(act0),
      ]);
      let (a1, b1, act1) = if r == 0 { (4u64, 6u64, 1u64) } else { (0, 7, 0) };
      rc2[usize::try_from(a1).unwrap()] += 1;
      rc2[usize::try_from(b1).unwrap()] += 1;
      s1_add.extend_from_slice(&[
        Val::from_u64(a1),
        Val::from_u64(b1),
        Val::from_u64(a1 + b1),
        Val::from_u64(act1),
      ]);
    }
    let bp2 = system.prove_batch(
      &pk,
      vec![
        ShardInput {
          claims: vec![vec![
            Val::from_u64(2),
            Val::from_u64(2),
            Val::from_u64(3),
            Val::from_u64(5),
          ]],
          witness: SystemWitness::from_stage_1(
            vec![
              RowMajorMatrix::new(rc2.iter().map(|&c| Val::from_u64(c)).collect(), 1),
              RowMajorMatrix::new(s0_add, 4),
            ],
            &system,
          ),
        },
        ShardInput {
          claims: vec![],
          witness: SystemWitness::from_stage_1(
            vec![
              RowMajorMatrix::new(vec![], 1),
              RowMajorMatrix::new(s1_add, 4),
            ],
            &system,
          ),
        },
      ],
      vec![BatchMessage::push(vec![
        Val::from_u64(2),
        Val::from_u64(4),
        Val::from_u64(6),
        Val::from_u64(10),
      ])],
    );
    system.verify_batch(&bp2).expect("2-shard v7 batch verifies");
    let bp2_bytes = bp2.to_bytes().expect("bp2 to_bytes");
    let decoded_bp2 = whir_prover::decode_v7_pinned_batch_proof(&bp2_bytes)
      .expect("decode_v7_pinned_batch_proof 2-shard");
    whir_prover::verify_v7_batch_ref(&decoded_sys, &decoded_bp2)
      .expect("verify_v7_batch_ref 2-shard");

    let h3_p2 = pick_hop3_params(&decoded_bp2);
    let h4a_p = WhirParams {
      log_n: 22,
      num_cols: 20,
      initial_log_inv_rate: 2,
      folding_factor: 3,
      domain_shrink: 1,
      final_log_len: 7,
      ood_samples: 2,
      query_pow_bits: 0,
      queries: vec![2, 2, 2, 2, 2],
    };
    let h4b_p = WhirParams {
      log_n: 22,
      num_cols: 20,
      initial_log_inv_rate: 2,
      folding_factor: 3,
      domain_shrink: 1,
      final_log_len: 7,
      ood_samples: 2,
      query_pow_bits: 0,
      queries: vec![2, 2, 2, 2, 2],
    };
    let bridged_seed: [u8; 32] =
      core::array::from_fn(|i| u8::try_from((i * 43 + 0xA5) & 0xFF).unwrap());
    let mut cfg_br = WhirD2CompressConfig::cdhz25_zk().with_zk_seed(bridged_seed);
    cfg_br.require_pinned_vk = false;
    cfg_br.enforce_prod_geometry = false;
    cfg_br.panel_cols = Some(4);
    let backend_br = LiveW2ProverBackend::custom(
      false,
      h3_p2.clone(),
      h4b_p.clone(),
      Some(h4a_p.clone()),
    )
    .with_panel_cols(Some(4));
    let comp_br = WhirD2Compressor::new(cfg_br, backend_br);
    let out_br = comp_br
      .compress_batch_proof_with_params(
        &vk_bytes,
        &claims1,
        &bp2_bytes,
        2,
        Some(h3_p2.clone()),
        Some(h4a_p.clone()),
        Some(h4b_p.clone()),
      )
      .expect("live bridged Option D2 Hop3->Hop4a->Hop4b ZK compress must succeed");
    eprintln!(
      "[LIVE D2 BRIDGED] h3_log_n={} h4a_log_n=22 h4b_log_n=22 env={} B (cap {} B)",
      h3_p2.log_n,
      out_br.envelope.len(),
      WHIR_MAX_ENVELOPE_BYTES,
    );
    assert!(out_br.header.zk);
    assert_eq!(out_br.header.hop3_tier, Hop3Tier::Shards5);
    assert!(out_br.header.via_m24_bridge);
    assert!(out_br.hop4a_vk_digest_64.is_some());
    assert!(out_br.envelope.len() < WHIR_MAX_ENVELOPE_BYTES);

    // Flip `via_m24_bridge` bit (byte 10, 0x08) and last proof byte -> MUST REJECT!
    for (label, idx, mask) in [
      ("flags via_m24_bridge bit", 10usize, 0x08u8),
      ("last proof byte", out_br.envelope.len() - 1, 0x01u8),
    ] {
      let mut bad = out_br.envelope.clone();
      bad[idx] ^= mask;
      assert!(
        comp_br
          .verify_envelope_with_params(
            &inner_vk,
            &claim1_dig,
            &bad,
            Some(&h3_p2),
            Some(&h4a_p),
            Some(&h4b_p),
          )
          .is_err(),
        "bridged tamper ({label}) must fail closed"
      );
    }
  }

  /// Fast 3-mode live `ix-prover` -> Pure-Lean `Ix.Cert.Whir.BoundVerifier` cross-verification
  /// KAT generator (`Direct F9 04` + `Direct F9 05 ZK` + `Bridged F9 05 ZK`, `qpow = 4`).
  ///
  /// When `WHIR_D2_KAT_OUT_DIR` is set, writes `direct_f904.bin`, `direct_f905_zk.bin`, and
  /// `bridged_f905.bin` matching `kats_configs.lean` for direct Pure-Lean verification.
  #[test]
  #[ignore = "live Rust->Pure-Lean 3-mode E2E KAT test; run with --release -- --ignored"]
  fn live_ix_prover_three_mode_kat_export_and_verify() {
    use std::collections::BTreeMap;
    use whir_prover::{
      CoreChipAir, Hop3RomSpec, ProgramBuilder, WhirBackend, compile_micro_vm_trace_to_air,
      compute_prog_rom_digest64,
      gadgets::{digest64_to_pub_io_tuples, micro_vm_boundary_tuples},
      hop3_v7_aggr_air::HOP3_PUB_IO_DOMAIN,
      prove_air_transparent, prove_hop4_bound_transparent, prove_hop4_bound_zk_seeded,
      prove_hop4_bridged_zk_seeded, run_micro_vm, verify_air_transparent,
      verify_hop4_bound_envelope_bridged,
      wire::{Hop3Tier as WireHop3Tier, WhirEnvelopePreset},
    };

    let h3_p = WhirParams {
      log_n: 17,
      num_cols: 20,
      initial_log_inv_rate: 3,
      folding_factor: 3,
      domain_shrink: 1,
      final_log_len: 5,
      ood_samples: 2,
      query_pow_bits: 4,
      queries: vec![2, 2, 2, 2],
    };
    let h4a_p = WhirParams {
      log_n: 21,
      num_cols: 20,
      initial_log_inv_rate: 2,
      folding_factor: 3,
      domain_shrink: 1,
      final_log_len: 6,
      ood_samples: 2,
      query_pow_bits: 4,
      queries: vec![2, 2, 2, 2, 2],
    };
    let h4b_p = WhirParams {
      log_n: 22,
      num_cols: 20,
      initial_log_inv_rate: 2,
      folding_factor: 3,
      domain_shrink: 1,
      final_log_len: 7,
      ood_samples: 2,
      query_pow_bits: 4,
      queries: vec![2, 2, 2, 2, 2],
    };

    let tag = b"lean-e2e-kat-v2";
    let inner_vk = WhirDomain::TxInit.hash_digest64(&[b"kat-inner-vk-", tag.as_slice()].concat());
    let claim_dig = WhirDomain::TxInit.hash_digest64(&[b"kat-claim-", tag.as_slice()].concat());
    let mut pb = ProgramBuilder::new();
    pb.emit_prologue();
    pb.emit_read_pub_digest64(0, 128);
    pb.emit_read_pub_digest64(4, 144);
    pb.movi(1);
    pb.halt_accept();
    let prog = pb.finish();
    let rom_dig = compute_prog_rom_digest64(&prog);
    let mem_size = 160usize;
    let mut pub_io = BTreeMap::new();
    for (base, dig) in [(0u64, &inner_vk), (4u64, &claim_dig)] {
      for k in 0..4u64 {
        let w0 = dig[usize::try_from(2 * k).unwrap()];
        let w1 = dig[usize::try_from(2 * k + 1).unwrap()];
        pub_io.insert(
          base + k,
          [
            u32::try_from(w0 & 0xFFFF_FFFF).unwrap(),
            u32::try_from(w0 >> 32).unwrap(),
            u32::try_from(w1 & 0xFFFF_FFFF).unwrap(),
            u32::try_from(w1 >> 32).unwrap(),
          ],
        );
      }
    }
    let tr = run_micro_vm(&prog, &pub_io, &[], &[], mem_size, 4096).unwrap();
    let cols = compile_micro_vm_trace_to_air(&prog, &tr, h3_p.log_n);
    let mut h3_pub = Vec::with_capacity(144);
    h3_pub.extend_from_slice(HOP3_PUB_IO_DOMAIN);
    h3_pub.extend_from_slice(&digest64_to_bytes(&inner_vk));
    h3_pub.extend_from_slice(&digest64_to_bytes(&claim_dig));
    let mut h3_tuples = digest64_to_pub_io_tuples(0, &inner_vk);
    h3_tuples.extend(digest64_to_pub_io_tuples(4, &claim_dig));
    h3_tuples.extend(micro_vm_boundary_tuples(&rom_dig, prog.len(), mem_size));
    let h3_air = CoreChipAir::new(h3_pub, h3_tuples);
    let (h3_proof, _, _) = prove_air_transparent(&h3_air, &h3_p, &cols, WhirBackend::Cpu, None);
    verify_air_transparent(&h3_air, &h3_p, &h3_proof).unwrap();
    let h3_rom = Hop3RomSpec {
      prog_rom_digest_64: rom_dig,
      rom_len: prog.len(),
      mem_size,
      enforce_cdhz25_floor: false,
    };

    let zk_seed = [0xD2u8; 32];
    let (direct_f904, d4_r0, _) = prove_hop4_bound_transparent(
      &h3_p,
      &h3_rom,
      &h4a_p,
      WhirEnvelopePreset::V7J,
      WireHop3Tier::Shard1,
      &inner_vk,
      &claim_dig,
      &h3_proof,
      WhirBackend::Cpu,
      Some(4),
    )
    .expect("direct F9 04 prove");
    let (direct_f905, d5_r0, _) = prove_hop4_bound_zk_seeded(
      &h3_p,
      &h3_rom,
      &h4b_p,
      WhirEnvelopePreset::V7J,
      WireHop3Tier::Shard1,
      &inner_vk,
      &claim_dig,
      &h3_proof,
      WhirBackend::Cpu,
      Some(4),
      Some(&zk_seed),
    )
    .expect("direct F9 05 ZK prove");
    let (bridged_f905, b5_r0, _, _) = prove_hop4_bridged_zk_seeded(
      &h3_p,
      &h3_rom,
      &h4a_p,
      &h4b_p,
      WhirEnvelopePreset::V7J,
      WireHop3Tier::Shards8,
      &inner_vk,
      &claim_dig,
      &h3_proof,
      WhirBackend::Cpu,
      Some(4),
      Some(&zk_seed),
    )
    .expect("bridged F9 05 ZK prove");

    // Verify all 3 through `ix-prover::whir_d2::WhirEnvelopeHeaderV2` + `whir_prover`:
    let h_d4 = WhirEnvelopeHeaderV2::decode(&direct_f904, false, true).unwrap();
    let h_d5 = WhirEnvelopeHeaderV2::decode(&direct_f905, false, true).unwrap();
    let h_b5 = WhirEnvelopeHeaderV2::decode(&bridged_f905, false, true).unwrap();
    assert!(!h_d4.zk && !h_d4.via_m24_bridge && direct_f904.len() < WHIR_MAX_TRANSPARENT_ENVELOPE_BYTES);
    assert!(h_d5.zk && !h_d5.via_m24_bridge && direct_f905.len() < WHIR_MAX_ENVELOPE_BYTES);
    assert!(h_b5.zk && h_b5.via_m24_bridge && bridged_f905.len() < WHIR_MAX_ENVELOPE_BYTES);

    let (_, r0, _) = verify_hop4_bound_envelope_bridged(
      &direct_f904,
      &inner_vk,
      &claim_dig,
      Some(&h3_p),
      Some(&h3_rom),
      None,
      Some(&h4a_p),
      false,
    )
    .unwrap();
    assert_eq!(r0, d4_r0);
    let (_, r0, _) = verify_hop4_bound_envelope_bridged(
      &direct_f905,
      &inner_vk,
      &claim_dig,
      Some(&h3_p),
      Some(&h3_rom),
      None,
      Some(&h4b_p),
      false,
    )
    .unwrap();
    assert_eq!(r0, d5_r0);
    let (_, r0, _) = verify_hop4_bound_envelope_bridged(
      &bridged_f905,
      &inner_vk,
      &claim_dig,
      Some(&h3_p),
      Some(&h3_rom),
      Some(&h4a_p),
      Some(&h4b_p),
      false,
    )
    .unwrap();
    assert_eq!(r0, b5_r0);

    eprintln!(
      "[3-MODE RUST KAT] direct_f904={} B, direct_f905_zk={} B, bridged_f905={} B",
      direct_f904.len(),
      direct_f905.len(),
      bridged_f905.len()
    );

    if let Ok(out_dir) = std::env::var("WHIR_D2_KAT_OUT_DIR") {
      let dir = std::path::Path::new(&out_dir);
      std::fs::create_dir_all(dir).expect("create WHIR_D2_KAT_OUT_DIR");
      std::fs::write(dir.join("direct_f904.bin"), &direct_f904).expect("write direct_f904.bin");
      std::fs::write(dir.join("direct_f905_zk.bin"), &direct_f905)
        .expect("write direct_f905_zk.bin");
      std::fs::write(dir.join("bridged_f905.bin"), &bridged_f905).expect("write bridged_f905.bin");
    }
  }
}
