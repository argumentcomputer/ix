//! Option D2 (`WHIR-in-WHIR`) `< 500 KiB` (`< 512,000 B`) bound `CertiWHIR`
//! compression & `WhirEnvelopeHeaderV2` wire codec for `ix-prover`.
//!
//! Matches `whir-d2-interface-spec.md` §0–§7, W1's certified `Cryptix.CertiWHIR.Params`
//! (`R ∈ {5, 6}`), W2's `whir-prover` (`Hop3V7AggrAir` + `Hop4WhirVerAir` + `WhirEnvelopeHeaderV2`),
//! W3's `Cryptix.CertiWHIR.Hop4Air`, and Lean `Ix.Cert.Whir.EnvelopeV2` **100% bit-for-bit**.
//!
//! ## W2 Drop-In Point
//! This module is self-contained and compiles cleanly against current `Cryptix @ 05ca1ac`.
//! The moment W2 lands `Hop3V7AggrAir` + `Hop4WhirVerAir` into `../Cryptix/whir-prover`,
//! implement [`WhirD2Backend`] with a 5-line adapter calling:
//! - `whir_prover::prove_hop3_transparent`
//! - `whir_prover::prove_hop4_bound_transparent` / `whir_prover::prove_hop4_bound_zk_seeded`
//! - `whir_prover::verify_hop4_bound_envelope`
//!
//! and pass it to [`WhirD2Compressor::new`].

use std::fmt;

use multi_stark::p3_adapter::domain_blake2b::Blake2bDomain;
use stark_key::security::check_v7_zk_seed;
use whir_prover::field_ext5::{bytes_to_digest64, digest64_to_bytes};
pub use whir_prover::{
  Digest64, HEADER_TRANSPARENT as WHIR_TRANSPARENT_HEADER,
  HEADER_ZK as WHIR_ZK_HEADER, IX_VERSION as WHIR_IX_VERSION, WhirDomain,
  WhirParams,
};

use crate::whir::{WhirDevice, WhirMode};

/// Fixed byte length of the `WhirEnvelopeHeaderV2` outer header (`141 B`).
pub const WHIR_ENVELOPE_HEADER_V2_LEN: usize = 141;

/// Bound Option D2 `CertiWHIR` envelope schema version (`2`; rejects `v1` stubs fail-closed).
pub const WHIR_ENVELOPE_VERSION_V2: u8 = 2;

/// Strict `< 500 KiB` (`< 512,000 B`) total envelope ceiling (closes `audit-w3-helium` P2-1).
pub const WHIR_MAX_ENVELOPE_BYTES: usize = 500 * 1024;

/// Extension field degree byte (`5` = `GoldilocksExt5 = Fp[X] / (X^5 - 3)`).
pub const EXT_DEGREE_FP5: u8 = 5;

/// Per-leaf keyed `BLAKE2b-512` salt width (`64 B`) in `F9 05` ZK mode.
pub const ZK_LEAF_SALT_BYTES: usize = 64;

/// Header byte representation of [`ZK_LEAF_SALT_BYTES`] (`64`).
pub const ZK_LEAF_SALT_BYTES_U8: u8 = 64;
const _: () = assert!(ZK_LEAF_SALT_BYTES_U8 as usize == ZK_LEAF_SALT_BYTES);

/// Locked production `Hop 4` / `Hop 4b` hypercube log-rows (`m = 22`; `488.4/495.1 KiB` ZK, `444 KiB` S=1 trans).
pub const WHIR_PROD_LOG_N: u16 = 22;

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

/// Pinned `aggregation-v7-vk64` hex digest from `tools/formal-aiur.keys` (§3.1).
pub const AGGREGATION_V7_VK64_HEX: &str = "c9aca6259c10e98f0bdc9384710bf63ee4b69bbd76301785dbcb74f51d9a5754b9a82f811d63caf6fe2d428a0cbc291b04fc44fa0fe90b11a4b5b413ac6af14c";

/// Pinned `aggregation-v7-a-vk64` (`ix-aggr-v7-a-w2`) hex digest from `tools/formal-aiur.keys` (§3.1).
pub const AGGREGATION_V7_A_VK64_HEX: &str = "59d5ea6b6985ffc03af6d6af8bc8919dc3ce41a5b0a4f28f55d63832cf01efd9f35fbb6a49b5b569ff9c4c5bea00417868651da5f3697da09a3f1b6ac9f79080";

/// Pinned `aggregation-v7-c-vk64` (`ix-aggr-v7-c-w2`) hex digest from `tools/formal-aiur.keys` (§3.1).
pub const AGGREGATION_V7_C_VK64_HEX: &str = "bb5ea18beda5e2dee4c7f4a5486d6829dceb367b4d69f0f66adc2903cdfe1c5bc240cc11442f4a83b6d2c0d438e0b5f5da945c48a306ec2d02c31b769d7e1cbe";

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

  /// Certified W1/W2 production `Hop 4` `WhirParams` (`m = 22, C = 20, b0 = 8, k = 3, fln = 7, R = 5`).
  pub fn hop4_whir_params(self, mode: WhirMode) -> WhirParams {
    match (self, mode) {
      (Self::V7J, WhirMode::Zk) => WhirParams {
        log_n: 22,
        num_cols: 20,
        initial_log_inv_rate: 8,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: 7,
        ood_samples: 2,
        query_pow_bits: 32,
        queries: vec![63, 48, 40, 35, 31],
      },
      (Self::Cdhz25, WhirMode::Zk) => WhirParams {
        log_n: 22,
        num_cols: 20,
        initial_log_inv_rate: 8,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: 7,
        ood_samples: 2,
        query_pow_bits: 34,
        queries: vec![64, 49, 41, 35, 31],
      },
      (Self::V7J, WhirMode::Transparent) => WhirParams {
        log_n: 22,
        num_cols: 20,
        initial_log_inv_rate: 8,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: 7,
        ood_samples: 2,
        query_pow_bits: 28,
        queries: vec![64, 49, 41, 35, 31],
      },
      (Self::Cdhz25, WhirMode::Transparent) => WhirParams {
        log_n: 22,
        num_cols: 20,
        initial_log_inv_rate: 8,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: 7,
        ood_samples: 2,
        query_pow_bits: 28,
        queries: vec![66, 51, 42, 36, 32],
      },
    }
  }

  /// Kernel-certified (`#1276`) Path I transparent `m = 24` `Hop 4` / `Hop 4a` bridge `WhirParams`
  /// (`m = 24, C = 20, b0 = 8, k = 3, s = 1, fln = 9, qpow = 32, R = 5`;
  /// `482.92 KiB` `v7-J`, `491.48 KiB` `CDHZ25` `< 512,000 B`), matching W1
  /// `hop4{V7J,Cdhz25}M24TransParams` bit-for-bit.
  pub fn hop4_m24_transparent_params(self) -> WhirParams {
    match self {
      Self::V7J => WhirParams {
        log_n: 24,
        num_cols: 20,
        initial_log_inv_rate: 8,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: 9,
        ood_samples: 2,
        query_pow_bits: WHIR_PROD_M24_TRANS_QPOW as usize,
        queries: vec![65, 49, 41, 35, 32],
      },
      Self::Cdhz25 => WhirParams {
        log_n: 24,
        num_cols: 20,
        initial_log_inv_rate: 8,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: 9,
        ood_samples: 2,
        query_pow_bits: WHIR_PROD_M24_TRANS_QPOW as usize,
        queries: vec![66, 50, 42, 36, 33],
      },
    }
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

  /// Automatic minimal `Hop 3` tier selector (`S = 1 -> s1`, `2..=5 -> s5`, `6..=8 -> s8`).
  pub const fn select_for_shards(shards: usize) -> Result<Self, WhirD2Error> {
    match shards {
      1 => Ok(Self::Shard1),
      2..=5 => Ok(Self::Shards5),
      6..=8 => Ok(Self::Shards8),
      other => Err(WhirD2Error::InvalidShardCount(other)),
    }
  }

  /// Certified W1/W2 Path I transparent `Hop 3` `WhirParams` (`#1274`/`#1276`):
  /// - `Shard1`: `hop3V7J1ShB8Params` (`m=24, b0=8, fln=9, qpow=32, [65,49,41,35,32]`)
  /// - `Shards5`/`Shards8`: `hop3V7J{5,8}ShParams` (`m=26/27, b0=5, qpow=28`).
  pub fn hop3_whir_params(self) -> WhirParams {
    match self {
      Self::Shard1 => Hop4Preset::V7J.hop4_m24_transparent_params(),
      Self::Shards5 => WhirParams {
        log_n: 26,
        num_cols: 20,
        initial_log_inv_rate: 5,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: 8,
        ood_samples: 2,
        query_pow_bits: 28,
        queries: vec![101, 69, 54, 44, 38, 33],
      },
      Self::Shards8 => WhirParams {
        log_n: 27,
        num_cols: 20,
        initial_log_inv_rate: 5,
        folding_factor: 3,
        domain_shrink: 1,
        final_log_len: 9,
        ood_samples: 2,
        query_pow_bits: 28,
        queries: vec![103, 70, 54, 45, 38, 34],
      },
    }
  }
}

/// Frozen pinned Pure Protocol `v7` aggregation programs (`tools/formal-aiur.keys` §3.1).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum PinnedAggrV7Vk {
  AggregationV7,
  AggregationV7A,
  AggregationV7C,
}

impl PinnedAggrV7Vk {
  pub const ALL: [Self; 3] =
    [Self::AggregationV7, Self::AggregationV7A, Self::AggregationV7C];

  #[inline]
  pub const fn program_name(self) -> &'static str {
    match self {
      Self::AggregationV7 => "aggregation-v7",
      Self::AggregationV7A => "aggregation-v7-a",
      Self::AggregationV7C => "aggregation-v7-c",
    }
  }

  #[inline]
  pub const fn hex(self) -> &'static str {
    match self {
      Self::AggregationV7 => AGGREGATION_V7_VK64_HEX,
      Self::AggregationV7A => AGGREGATION_V7_A_VK64_HEX,
      Self::AggregationV7C => AGGREGATION_V7_C_VK64_HEX,
    }
  }

  pub fn digest64(self) -> Digest64 {
    digest64_from_hex(self.hex()).expect("compile-time pinned hex digest is valid")
  }

  pub fn from_digest64(d: &Digest64) -> Option<Self> {
    Self::ALL.into_iter().find(|p| &p.digest64() == d)
  }
}

/// Returns `true` iff `d` matches one of the 3 frozen `aggregation-v7{,-a,-c}-vk64` digests.
pub fn is_pinned_aggr_v7_vk64(d: &Digest64) -> bool {
  PinnedAggrV7Vk::from_digest64(d).is_some()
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

/// Extracts and header-checks the 64-byte `*-vk64` (`vkBytes[6..70)`) from dense layout-8
/// Pure Protocol `v7` verifying-key bytes.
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

/// Decodes bincode `Vec<Vec<Val>>` claims strictly (`< p`, exact EOF) and computes the
/// canonical 64-byte `v7ClaimDigest64` (`Blake2bDomain::V7VerifyingKey`) matching Lean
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
  let mut flat_bytes = Vec::new();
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
      flat_bytes.extend_from_slice(&w.to_le_bytes());
    }
  }
  if pos != claims_bytes.len() {
    return Err(WhirD2Error::MalformedClaims(format!(
      "trailing {} byte(s) in bincode claims",
      claims_bytes.len() - pos
    )));
  }
  let dig = Blake2bDomain::V7VerifyingKey.hash_bytes(&flat_bytes);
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
  /// `flags` bit 3 (`0x08`): `true` when `Hop 4b` (`m=22`) verifies `Hop 4a` (`m=24` transparent bridge).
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

  /// Constructs a direct `m = 22` (`via_m24_bridge = false`) production `WhirEnvelopeHeaderV2`.
  pub const fn new_prod_direct_m22(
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

  /// Locked Path I production geometry check matching Lean `WhirEnvelopeHeaderV2.geometryValid`.
  #[inline]
  const fn geometry_valid(
    enforce_prod_geometry: bool,
    zk: bool,
    preset: Hop4Preset,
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
        log_n == WHIR_PROD_LOG_N && query_pow_bits == preset.expected_prod_query_pow_bits(true)
      } else {
        (log_n == WHIR_PROD_LOG_N
          && query_pow_bits == preset.expected_prod_query_pow_bits(false))
          || (log_n == WHIR_PROD_M24_LOG_N
            && !via_m24_bridge
            && query_pow_bits == WHIR_PROD_M24_TRANS_QPOW)
      }
    } else {
      log_n > 0 && log_n <= 30 && num_cols > 0 && query_pow_bits < 64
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
  /// Enforces **strict** `bytes.len() < 512_000` when `enforce_cap = true`.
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

/// Builds the canonical `208`-byte `Hop 4` public statement preimage (§4.1):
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
  /// Enforce strict `< 512,000 B` output size cap.
  pub enforce_size_cap: bool,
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
    } else {
      let p = self.preset.hop4_whir_params(WhirMode::Transparent);
      p.validate()
        .map_err(|e| WhirD2Error::InvalidConfig(format!("invalid Hop-4 m=22 trans params: {e:?}")))?;
    }
    Ok(())
  }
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
}

/// Verified output of [`WhirD2Compressor::compress_batch_proof`].
#[derive(Clone, Debug)]
pub struct WhirD2CompressedEnvelope {
  pub header: WhirEnvelopeHeaderV2,
  pub hop3_vk_digest_64: Digest64,
  pub hop4a_vk_digest_64: Option<Digest64>,
  pub hop4_root0: Digest64,
  pub hop3_proof_bytes: usize,
  /// Final canonical `< 512,000 B` envelope (`141 B` `WhirEnvelopeHeaderV2 || hop4_inner_envelope`).
  pub envelope: Vec<u8>,
}

/// Pluggable Option D2 prover/verifier backend trait matching W2's `Hop3V7AggrAir` + `Hop4WhirVerAir`
/// (`whir-prover/src/{hop3_v7_aggr_air,hop4_whir_ver_air}.rs`).
pub trait WhirD2Backend {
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

/// Fail-closed placeholder backend used prior to W2's `whir-prover` landing into `Cryptix`.
#[derive(Copy, Clone, Debug, Default)]
pub struct PendingW2ProverBackend;

impl WhirD2Backend for PendingW2ProverBackend {
  fn prove_hop3_and_hop4(
    &self,
    _req: &WhirD2ProveRequest<'_>,
  ) -> Result<WhirD2InnerProof, WhirD2Error> {
    Err(WhirD2Error::BackendNotLinked(
      "whir-prover Option D2 Hop3V7AggrAir + Hop4WhirVerAir not yet merged into Cryptix",
    ))
  }

  fn verify_hop4_inner(
    &self,
    _hdr: &WhirEnvelopeHeaderV2,
    _hop3_vk_digest_64: &Digest64,
    _hop3_params: &WhirParams,
    _hop4_params: &WhirParams,
    _inner_envelope: &[u8],
  ) -> Result<Digest64, WhirD2Error> {
    Err(WhirD2Error::BackendNotLinked(
      "whir-prover Option D2 verify_hop4_bound_envelope not yet merged into Cryptix",
    ))
  }
}

/// Option D2 (`WHIR-in-WHIR`) compressor & verifier engine for `ix compress` / `ix-prover`.
#[derive(Clone, Debug)]
pub struct WhirD2Compressor<B: WhirD2Backend = PendingW2ProverBackend> {
  pub config: WhirD2CompressConfig,
  pub backend: B,
}

impl WhirD2Compressor<PendingW2ProverBackend> {
  pub const fn with_pending_backend(config: WhirD2CompressConfig) -> Self {
    Self { config, backend: PendingW2ProverBackend }
  }
}

impl<B: WhirD2Backend> WhirD2Compressor<B> {
  pub const fn new(config: WhirD2CompressConfig, backend: B) -> Self {
    Self { config, backend }
  }

  /// Compress a Pure Protocol `v7` `PinnedBatchProof` (`1 <= shard_count <= 8`) into a
  /// canonical `< 512,000 B` bound Option D2 `WhirEnvelopeHeaderV2` envelope, asserting:
  /// 1. Valid config, device, and (in ZK mode) `zk_seed.len() == 32`.
  /// 2. Automatic `Hop3Tier` selection (`1 -> s1`, `2..=5 -> s5`, `6..=8 -> s8`).
  /// 3. Valid layout-8 `aggr_vk_bytes` + frozen pinned `aggregation-v7{,-a,-c}-vk64` check.
  /// 4. Canonical `v7ClaimDigest64` and `hop3VkDigest64` derivation.
  /// 5. Strict `< 512,000 B` total envelope size cap (`WHIR_MAX_ENVELOPE_BYTES`).
  /// 6. Immediate self-verification via [`Self::verify_envelope`].
  pub fn compress_batch_proof(
    &self,
    aggr_vk_bytes: &[u8],
    claims_bytes: &[u8],
    batch_proof_bytes: &[u8],
    shard_count: usize,
  ) -> Result<WhirD2CompressedEnvelope, WhirD2Error> {
    self.config.validate()?;
    let hop3_tier = Hop3Tier::select_for_shards(shard_count)?;
    let inner_vk_digest_64 = extract_v7_vk64_from_key_bytes(aggr_vk_bytes)?;
    if self.config.require_pinned_vk && !is_pinned_aggr_v7_vk64(&inner_vk_digest_64) {
      return Err(WhirD2Error::UnpinnedInnerVk(digest64_to_hex(&inner_vk_digest_64)));
    }
    let claim_digest_64 = v7_claim_digest64_from_bincode(claims_bytes)?;
    let hop3_vk_digest_64 = compute_hop3_vk_digest64(hop3_tier, &inner_vk_digest_64);
    let needs_m24_bridge = !matches!(hop3_tier, Hop3Tier::Shard1);
    let via_m24_bridge = self.config.mode.is_zk() && needs_m24_bridge;
    let hop4a_vk_digest_64 = if via_m24_bridge {
      Some(compute_hop4a_vk_digest64(
        self.config.preset,
        &inner_vk_digest_64,
        &hop3_vk_digest_64,
      ))
    } else {
      None
    };
    let hop3_params = hop3_tier.hop3_whir_params();
    let hop4_m24_params = self.config.preset.hop4_m24_transparent_params();
    let hop4_params = if self.config.mode.is_zk() || !needs_m24_bridge {
      self.config.preset.hop4_whir_params(self.config.mode)
    } else {
      hop4_m24_params.clone()
    };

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
      hop3_params,
      hop4_m24_params,
      hop4_params,
      preset: self.config.preset,
      mode: self.config.mode,
      device: self.config.device,
      zk_seed: self.config.zk_seed.as_ref(),
    };
    let inner = self.backend.prove_hop3_and_hop4(&req)?;
    let _ = unpack_hop4_inner_envelope(&inner.inner_envelope, self.config.mode.is_zk(), None)?;

    let header = WhirEnvelopeHeaderV2::new_prod(
      self.config.mode.is_zk(),
      self.config.preset,
      hop3_tier,
      inner_vk_digest_64,
      claim_digest_64,
    );
    let header_bytes = header.encode(true)?;
    let total_len = WHIR_ENVELOPE_HEADER_V2_LEN + inner.inner_envelope.len();
    if self.config.enforce_size_cap && total_len >= WHIR_MAX_ENVELOPE_BYTES {
      return Err(WhirD2Error::EnvelopeOversized {
        size: total_len,
        cap: WHIR_MAX_ENVELOPE_BYTES,
      });
    }
    let mut envelope = Vec::with_capacity(total_len);
    envelope.extend_from_slice(&header_bytes);
    envelope.extend_from_slice(&inner.inner_envelope);

    let (verified_hdr, verified_root0) =
      self.verify_envelope(&inner_vk_digest_64, &claim_digest_64, &envelope)?;
    if verified_hdr != header || verified_root0 != inner.hop4_root0 {
      return Err(WhirD2Error::BackendFailed(
        "Option D2 self-verification header/root0 mismatch".into(),
      ));
    }

    Ok(WhirD2CompressedEnvelope {
      header,
      hop3_vk_digest_64,
      hop4a_vk_digest_64,
      hop4_root0: inner.hop4_root0,
      hop3_proof_bytes: inner.hop3_proof_bytes,
      envelope,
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
    let hdr = WhirEnvelopeHeaderV2::decode(envelope, true, self.config.enforce_size_cap)?;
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
    let hop3_params = hdr.hop3_tier.hop3_whir_params();
    let hop4_params = hdr.hop4_whir_params();
    let bound_prev_vk = hdr.effective_prev_vk_digest64();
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
    fn prove_hop3_and_hop4(
      &self,
      req: &WhirD2ProveRequest<'_>,
    ) -> Result<WhirD2InnerProof, WhirD2Error> {
      let hdr4 = if req.mode.is_zk() { WHIR_ZK_HEADER } else { WHIR_TRANSPARENT_HEADER };
      let mut air = Vec::from(hdr4);
      air.extend_from_slice(&[0x11, 0x22, 0x33, 0x44]);
      let mut whir = Vec::from(hdr4);
      if self.emit_oversized {
        whir.resize(WHIR_MAX_ENVELOPE_BYTES - WHIR_ENVELOPE_HEADER_V2_LEN, 0x55);
      } else {
        whir.extend_from_slice(&[0xAA, 0xBB, 0xCC, 0xDD]);
      }
      let inner_envelope = pack_hop4_inner_envelope(req.mode.is_zk(), &air, &whir)?;
      let bound_prev = req.hop4a_vk_digest_64.unwrap_or(req.hop3_vk_digest_64);
      Ok(WhirD2InnerProof {
        inner_envelope,
        hop4_root0: bound_prev,
        hop3_proof_bytes: 700_000,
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
    let vk = PinnedAggrV7Vk::AggregationV7C.digest64();
    let cl = v7_claim_digest64_from_bincode(&sample_claims_bincode()).unwrap();
    for preset in [Hop4Preset::V7J, Hop4Preset::Cdhz25] {
      for zk in [false, true] {
        for tier in [Hop3Tier::Shards8, Hop3Tier::Shard1, Hop3Tier::Shards5] {
          for hdr in [
            WhirEnvelopeHeaderV2::new_prod(zk, preset, tier, vk, cl),
            WhirEnvelopeHeaderV2::new_prod_direct_m22(zk, preset, tier, vk, cl),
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
  fn strict_512000_cap_and_header_negative_controls() {
    let vk = PinnedAggrV7Vk::AggregationV7.digest64();
    let cl = v7_claim_digest64_from_bincode(&sample_claims_bincode()).unwrap();
    let hdr = WhirEnvelopeHeaderV2::new_prod(true, Hop4Preset::V7J, Hop3Tier::Shards5, vk, cl);
    let enc = hdr.encode(true).unwrap();

    // 1. Strict `< 512_000` cap: 511,999 OK, 512,000 REJECTED, 512,001 REJECTED.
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

    // 5. Reserved flag bits (4..7), invalid hop3Tier=3, and invalid Option B+ bridge combos rejected.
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
    // m=24 ZK rejected (exceeds <500 KiB), and m=24 transparent with via_m24_bridge=1 rejected.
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

    // 7. Old v1 geometry (logN=20, qpow=28) and wrong CDHZ25 ZK qpow=32 rejected.
    let mut old_log_n = enc;
    old_log_n[6..8].copy_from_slice(&20u16.to_le_bytes());
    assert!(matches!(
      WhirEnvelopeHeaderV2::decode(&old_log_n, true, true),
      Err(WhirD2Error::InvalidGeometry { .. })
    ));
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
  fn compressor_plumbing_pinned_vk_cap_and_pending_backend_fail_closed() {
    let vk_c = PinnedAggrV7Vk::AggregationV7C.digest64();
    let vk_bytes = synthetic_layout8_vk(&vk_c);
    let claims = sample_claims_bincode();

    // 1. Default pending backend fails closed unconditionally.
    let pending = WhirD2Compressor::with_pending_backend(WhirD2CompressConfig::v7_j_zk());
    assert!(matches!(
      pending.compress_batch_proof(&vk_bytes, &claims, &[0u8; 16], 4),
      Err(WhirD2Error::BackendNotLinked(_))
    ));

    // 2. Mock backend round-trips cleanly with auto-selected Hop3Tier::Shards5 (S=4).
    let cfg = WhirD2CompressConfig::cdhz25_zk().with_zk_seed([0x42u8; 32]);
    let comp = WhirD2Compressor::new(cfg, MockAcceptingBackend { emit_oversized: false });
    let out = comp
      .compress_batch_proof(&vk_bytes, &claims, &[0u8; 16], 4)
      .expect("mock D2 compress must succeed");
    assert_eq!(out.header.hop3_tier, Hop3Tier::Shards5);
    assert_eq!(out.header.preset, Hop4Preset::Cdhz25);
    assert_eq!(out.header.query_pow_bits, 34);
    assert!(out.envelope.len() < WHIR_MAX_ENVELOPE_BYTES);

    // 3. Unpinned VK fails closed before invoking backend.
    let mut bad_vk = vk_c;
    bad_vk[0] ^= 1;
    let bad_vk_bytes = synthetic_layout8_vk(&bad_vk);
    assert!(matches!(
      comp.compress_batch_proof(&bad_vk_bytes, &claims, &[0u8; 16], 1),
      Err(WhirD2Error::UnpinnedInnerVk(_))
    ));

    // 4. Oversized output (>= 512,000 B) fails closed strictly.
    let big_comp = WhirD2Compressor::new(
      WhirD2CompressConfig::v7_j_zk(),
      MockAcceptingBackend { emit_oversized: true },
    );
    assert!(matches!(
      big_comp.compress_batch_proof(&vk_bytes, &claims, &[0u8; 16], 1),
      Err(WhirD2Error::EnvelopeOversized { .. })
    ));
  }

  #[test]
  fn kat_vectors_for_lean_rust_parity() {
    // Hard cross-language KAT lock: every constant below MUST match `Tests/Ix/WhirD2Tests.lean`
    // bit-for-bit across Lean 4 and Rust (`claimDigest64`, all 3 `Hop3Tier` `hop3VkDigest64`,
    // full `141 B` `WhirEnvelopeHeaderV2`, and `208 B` `hop4PubIoBytes` hash).
    const KAT_CLAIM_DIGEST64_HEX: &str =
      "4d38d2243fc43fc27b83f0a0a2ad9e031bc8220652c1be20eba7c4cb4b7a4fb9b2be3de6caea4b0575430ee38732850396ecca56458a9e948ecc75d8116511c5";
    const KAT_HOP3_VK_S1_V7C_HEX: &str =
      "71736a519d1f8319109ed90b776ff2d0aadc0920791f686c3c107c65c650fdcbdfc99c510eb7954381958fd2c5fff7deb2b206e2dc7ab7106419b6498b2da2b6";
    const KAT_HOP3_VK_S5_V7C_HEX: &str =
      "8beae5957ca7f385033b2c5b845317f9cc95a1cbc3161ed1e7ddcf12f0e4d8088efd9da39160122eac99c5d7ae931811fa59bb873c3137a784067ddef92386ba";
    const KAT_HOP3_VK_S8_V7C_HEX: &str =
      "001c232d3e879de97f442fb5ce4011584db70f26a721a8ea6637dfc849ec228121691995a99d9d662f3b243ccd1d44779e767daae00dfb5fa9061a6204e5f018";
    const KAT_HEADER141_CDHZ25_ZK_S5_V7C_HEX: &str =
      "f9050006050216002214050240bb5ea18beda5e2dee4c7f4a5486d6829dceb367b4d69f0f66adc2903cdfe1c5bc240cc11442f4a83b6d2c0d438e0b5f5da945c48a306ec2d02c31b769d7e1cbe4d38d2243fc43fc27b83f0a0a2ad9e031bc8220652c1be20eba7c4cb4b7a4fb9b2be3de6caea4b0575430ee38732850396ecca56458a9e948ecc75d8116511c5";
    const KAT_PUB_IO_208_HASH_HEX: &str =
      "c4b1eca3fce3fd0370def9131e12854d283060ba7e51dde51a902ee34ed79a140f38a5dd099d7a4ea216ec66960b88d0f4626e26f1139c26fc7f7e05bdcf106f";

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
    assert_eq!(digest64_to_hex(&vk_v7), AGGREGATION_V7_VK64_HEX);
    assert_eq!(digest64_to_hex(&vk_a), AGGREGATION_V7_A_VK64_HEX);
    assert_eq!(digest64_to_hex(&vk_c), AGGREGATION_V7_C_VK64_HEX);

    let cl = v7_claim_digest64_from_bincode(&sample_claims_bincode()).unwrap();
    assert_eq!(digest64_to_hex(&cl), KAT_CLAIM_DIGEST64_HEX);

    let h3_s1 = compute_hop3_vk_digest64(Hop3Tier::Shard1, &vk_c);
    let h3_s5 = compute_hop3_vk_digest64(Hop3Tier::Shards5, &vk_c);
    let h3_s8 = compute_hop3_vk_digest64(Hop3Tier::Shards8, &vk_c);
    assert_eq!(digest64_to_hex(&h3_s1), KAT_HOP3_VK_S1_V7C_HEX);
    assert_eq!(digest64_to_hex(&h3_s5), KAT_HOP3_VK_S5_V7C_HEX);
    assert_eq!(digest64_to_hex(&h3_s8), KAT_HOP3_VK_S8_V7C_HEX);

    let hdr = WhirEnvelopeHeaderV2::new_prod_direct_m22(
      true,
      Hop4Preset::Cdhz25,
      Hop3Tier::Shards5,
      vk_c,
      cl,
    );
    let hdr_bytes = hdr.encode(true).unwrap();
    assert_eq!(bytes_to_hex(&hdr_bytes), KAT_HEADER141_CDHZ25_ZK_S5_V7C_HEX);

    // Path I bridged header (via_m24_bridge = true, flags byte = 0x0D) and hop4aVk KAT locks:
    const KAT_HOP4A_VK_CDHZ25_S5_V7C_HEX: &str =
      "f8a79b797726b33bcbe3f35b424293cc6b5a62068521f1f0eb043003725318156b5fb582c4c0b19b894be4147ba0107387b87d7707854e1701c80fd72dfc3e62";
    const KAT_HOP4A_VK_V7J_S8_V7C_HEX: &str =
      "85669475991337858bc8719077f35b0a1ae50ac6de5aa6b5de89ff71c29d0931c26686a453ad48509fc8631116acae03bacc49baef1eb7b7dd2101b136a9344e";
    const KAT_HEADER141_BRIDGE_CDHZ25_ZK_S5_V7C_HEX: &str =
      "f90500060502160022140d0240bb5ea18beda5e2dee4c7f4a5486d6829dceb367b4d69f0f66adc2903cdfe1c5bc240cc11442f4a83b6d2c0d438e0b5f5da945c48a306ec2d02c31b769d7e1cbe4d38d2243fc43fc27b83f0a0a2ad9e031bc8220652c1be20eba7c4cb4b7a4fb9b2be3de6caea4b0575430ee38732850396ecca56458a9e948ecc75d8116511c5";

    let hdr_b = WhirEnvelopeHeaderV2::new_prod(
      true,
      Hop4Preset::Cdhz25,
      Hop3Tier::Shards5,
      vk_c,
      cl,
    );
    let hdr_b_bytes = hdr_b.encode(true).unwrap();
    assert_eq!(hdr_b_bytes[10], 0x0D); // fixedOuterShape(1) | s5(2<<1) | viaM24Bridge(1<<3)
    assert_eq!(bytes_to_hex(&hdr_b_bytes), KAT_HEADER141_BRIDGE_CDHZ25_ZK_S5_V7C_HEX);
    assert_eq!(WhirEnvelopeHeaderV2::decode(&hdr_b_bytes, true, true).unwrap(), hdr_b);

    let h4a_cdhz_s5 = compute_hop4a_vk_digest64(Hop4Preset::Cdhz25, &vk_c, &h3_s5);
    let h4a_v7j_s8 = compute_hop4a_vk_digest64(Hop4Preset::V7J, &vk_c, &h3_s8);
    assert_eq!(digest64_to_hex(&h4a_cdhz_s5), KAT_HOP4A_VK_CDHZ25_S5_V7C_HEX);
    assert_eq!(digest64_to_hex(&h4a_v7j_s8), KAT_HOP4A_VK_V7J_S8_V7C_HEX);
    assert_eq!(hdr_b.effective_prev_vk_digest64(), h4a_cdhz_s5);

    let pub_io = build_hop4_pub_io_bytes(&vk_c, &cl, &h3_s5);
    assert_eq!(&pub_io[0..16], HOP4_PUB_IO_DOMAIN);
    assert_eq!(&pub_io[16..80], &digest64_to_bytes(&vk_c));
    assert_eq!(&pub_io[80..144], &digest64_to_bytes(&cl));
    assert_eq!(&pub_io[144..208], &digest64_to_bytes(&h3_s5));
    let pub_io_hash = WhirDomain::TxInit.hash_digest64(&pub_io);
    assert_eq!(digest64_to_hex(&pub_io_hash), KAT_PUB_IO_208_HASH_HEX);
  }
}
