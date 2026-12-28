//! Canonical `IxInferenceReceipt` wire codec & strict verification-tier domain separation.
//!
//! 100% byte-identical with `Ix/Zkml/Receipt.lean`:
//! - Header: `[0xEA, 0x06, major, minor]` (`ObjectTag.softReceipt` + `IxVersion [0x00, 0x06]`)
//! - Tier: `0x01 = FullZk`, `0x02 = IxBisect`, `0x03 = IxSlpAudit`
//! - Flags: `0x01 = EXACT_DETERMINISTIC` (bit 0 MUST be 1, bits 1..7 MUST be 0 — ZERO
//!   clipped-gap `DiFR` tolerance loopholes!)
//! - Fixed unsigned prefix: `362` bytes; fixed header+meta: `364` bytes;
//!   canonical compact receipt (`64 B` provider MAC / detached PQ sig ref): **`428` bytes**
//!   (`< 595 B` target class).

use core::fmt;

use crate::b2m16::{
  Digest64, IxVersion, VersionError, ZkmlDomainTag, hash_keyed_with_salt_personal,
  hash_with_salt_personal,
};

/// `ObjectTag.softReceipt` 2-byte wire prefix (`[0xEA, 0x06]`).
pub const RECEIPT_TAG: [u8; 2] = [0xEA, 0x06];
/// Mandatory `flags` byte: exact deterministic semantics (bit 0 = 1, reserved bits 1..7 = 0).
pub const FLAG_EXACT_DETERMINISTIC: u8 = 0x01;
/// Reserved `flags` bitmask (`bits 1..7`).
pub const FLAG_RESERVED_MASK: u8 = 0xFE;
/// Fixed unsigned receipt body length (bytes `0..362`).
pub const RECEIPT_UNSIGNED_SIZE: usize = 362;
/// Fixed length before `sig` payload (`362 + 2 = 364`).
pub const RECEIPT_HEADER_AND_META_SIZE: usize = 364;
/// Minimum signature / authentication tag length (`64 B`).
pub const MIN_SIG_BYTES: usize = 64;
/// Maximum signature payload length (`32,768 B`).
pub const MAX_SIG_BYTES: usize = 32_768;
/// Maximum layer count (`65,536`).
pub const MAX_LAYERS: u32 = 65_536;
/// Exact wire length of a compact receipt carrying a 64-byte MAC/detached-sig commitment.
pub const COMPACT_RECEIPT_WIRE_SIZE: usize = RECEIPT_HEADER_AND_META_SIZE + MIN_SIG_BYTES;

/// Verification assurance tier with strictly disjoint cryptographic domains.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum VerificationTier {
  /// Full deterministic `2^-128` PQ QROM zero-knowledge proof.
  FullZk = 0x01,
  /// `Ix-Bisect` deterministic execution + `⌈log2 L⌉`-round ZK fraud proof.
  IxBisect = 0x02,
  /// `Ix-SLP` probabilistic batch audit tier (NEVER accepted as `FullZk`).
  IxSlpAudit = 0x03,
}

impl VerificationTier {
  pub const ALL: [Self; 3] = [Self::FullZk, Self::IxBisect, Self::IxSlpAudit];

  #[inline]
  pub const fn code(self) -> u8 {
    self as u8
  }

  #[inline]
  pub const fn from_code(code: u8) -> Option<Self> {
    match code {
      0x01 => Some(Self::FullZk),
      0x02 => Some(Self::IxBisect),
      0x03 => Some(Self::IxSlpAudit),
      _ => None,
    }
  }

  #[inline]
  pub const fn domain_tag(self) -> ZkmlDomainTag {
    match self {
      Self::FullZk => ZkmlDomainTag::FullZkReceipt,
      Self::IxBisect => ZkmlDomainTag::BisectReceipt,
      Self::IxSlpAudit => ZkmlDomainTag::SlpReceipt,
    }
  }
}

/// Explicit verification context preventing cross-tier downgrade attacks.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum VerifierContext {
  /// Requires `VerificationTier::FullZk` ONLY.
  FullZkOnly,
  /// Requires `VerificationTier::IxBisect` ONLY.
  BisectDispute,
  /// Requires `VerificationTier::IxSlpAudit` ONLY.
  SlpAudit,
}

/// 32-byte (256-bit) PQ anti-replay nonce.
pub type Nonce32 = [u8; 32];

/// Construct a [`Nonce32`] from four little-endian `u64` words (matching `Ix.Zkml.Nonce32`).
pub fn nonce32_from_words(words: [u64; 4]) -> Nonce32 {
  let mut out = [0u8; 32];
  for (i, w) in words.iter().enumerate() {
    out[i * 8..(i + 1) * 8].copy_from_slice(&w.to_le_bytes());
  }
  out
}

/// Structured fail-closed error for [`IxInferenceReceipt`] codec and admission.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReceiptError {
  Truncated { needed: usize, available: usize },
  WrongTag([u8; 2]),
  Version(VersionError),
  UnknownTier(u8),
  MissingExactDeterminismFlag,
  ReservedFlagsSet(u8),
  ZeroLayersRejected,
  LayersOutOfRange { actual: u32, max_allowed: u32 },
  SigTooShort { actual: usize, min_allowed: usize },
  SigTooLong { actual: usize, max_allowed: usize },
  TrailingBytes { expected: usize, actual: usize },
  TierNotAllowedForContext { actual: VerificationTier, ctx: VerifierContext },
  InvalidMac,
}

impl fmt::Display for ReceiptError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::Truncated { needed, available } => {
        write!(f, "Receipt: truncated (need {needed}, got {available})")
      }
      Self::WrongTag(t) => write!(f, "Receipt: wrong tag [{:#04x}, {:#04x}]", t[0], t[1]),
      Self::Version(e) => write!(f, "Receipt: {e}"),
      Self::UnknownTier(c) => write!(f, "Receipt: unknown verification tier {c:#04x}"),
      Self::MissingExactDeterminismFlag => {
        write!(f, "Receipt: bit0 exact-determinism flag cleared (clipped-gap DiFR forbidden)")
      }
      Self::ReservedFlagsSet(fl) => write!(f, "Receipt: reserved flags bits set ({fl:#04x})"),
      Self::ZeroLayersRejected => write!(f, "Receipt: numLayers == 0 rejected"),
      Self::LayersOutOfRange { actual, max_allowed } => {
        write!(f, "Receipt: numLayers {actual} > max {max_allowed}")
      }
      Self::SigTooShort { actual, min_allowed } => {
        write!(f, "Receipt: sig length {actual} < min {min_allowed}")
      }
      Self::SigTooLong { actual, max_allowed } => {
        write!(f, "Receipt: sig length {actual} > max {max_allowed}")
      }
      Self::TrailingBytes { expected, actual } => {
        write!(f, "Receipt: trailing bytes (expected {expected}, got {actual})")
      }
      Self::TierNotAllowedForContext { actual, ctx } => {
        write!(f, "Receipt: tier {actual:?} rejected in verifier context {ctx:?}")
      }
      Self::InvalidMac => write!(f, "Receipt: authentication tag (MAC/signature) invalid"),
    }
  }
}

impl std::error::Error for ReceiptError {}

/// Unified `Ix 0.7` verifiable inference receipt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IxInferenceReceipt {
  pub version: IxVersion,
  pub tier: VerificationTier,
  pub model_commit_id: Digest64,
  pub config_hash: Digest64,
  pub input_hash: Digest64,
  pub output_hash: Digest64,
  pub num_layers: u32,
  pub layer_merkle_root: Digest64,
  pub nonce: Nonce32,
  pub sig: Vec<u8>,
}

impl IxInferenceReceipt {
  /// Validate all structural invariants fail-closed.
  pub fn validate(&self) -> Result<(), ReceiptError> {
    self.version.validate_production().map_err(ReceiptError::Version)?;
    if self.num_layers == 0 {
      return Err(ReceiptError::ZeroLayersRejected);
    }
    if self.num_layers > MAX_LAYERS {
      return Err(ReceiptError::LayersOutOfRange {
        actual: self.num_layers,
        max_allowed: MAX_LAYERS,
      });
    }
    if self.sig.len() < MIN_SIG_BYTES {
      return Err(ReceiptError::SigTooShort {
        actual: self.sig.len(),
        min_allowed: MIN_SIG_BYTES,
      });
    }
    if self.sig.len() > MAX_SIG_BYTES {
      return Err(ReceiptError::SigTooLong {
        actual: self.sig.len(),
        max_allowed: MAX_SIG_BYTES,
      });
    }
    Ok(())
  }

  /// Canonical 362-byte unsigned receipt prefix (`encodeUnsigned` in `Ix/Zkml/Receipt.lean`).
  pub fn encode_unsigned(&self) -> [u8; RECEIPT_UNSIGNED_SIZE] {
    let mut out = [0u8; RECEIPT_UNSIGNED_SIZE];
    out[0..2].copy_from_slice(&RECEIPT_TAG);
    out[2..4].copy_from_slice(&self.version.to_bytes());
    out[4] = self.tier.code();
    out[5] = FLAG_EXACT_DETERMINISTIC;
    out[6..70].copy_from_slice(&self.model_commit_id);
    out[70..134].copy_from_slice(&self.config_hash);
    out[134..198].copy_from_slice(&self.input_hash);
    out[198..262].copy_from_slice(&self.output_hash);
    out[262..266].copy_from_slice(&self.num_layers.to_le_bytes());
    out[266..330].copy_from_slice(&self.layer_merkle_root);
    out[330..362].copy_from_slice(&self.nonce);
    out
  }

  /// Validate and serialize to canonical `EA 06` wire bytes.
  pub fn encode(&self) -> Result<Vec<u8>, ReceiptError> {
    self.validate()?;
    let unsigned = self.encode_unsigned();
    let sig_len_u16 = u16::try_from(self.sig.len()).expect("validated sig.len() <= 32768");
    let mut out = Vec::with_capacity(RECEIPT_HEADER_AND_META_SIZE + self.sig.len());
    out.extend_from_slice(&unsigned);
    out.extend_from_slice(&sig_len_u16.to_le_bytes());
    out.extend_from_slice(&self.sig);
    Ok(out)
  }

  /// Tier-domain-separated 64-byte signing digest:
  /// `BLAKE2b-512(personal = tier.domain_tag(), salt = 0^16, encode_unsigned())`.
  pub fn signing_digest(&self) -> Digest64 {
    let unsigned = self.encode_unsigned();
    hash_with_salt_personal(&[0u8; 16], &self.tier.domain_tag().personal(), &unsigned)
  }

  /// Compute the 64-byte keyed `BLAKE2b-512` provider MAC under `self.tier`'s domain tag.
  pub fn compute_mac(&self, provider_key: &[u8]) -> Option<Digest64> {
    let unsigned = self.encode_unsigned();
    hash_keyed_with_salt_personal(
      provider_key,
      &[0u8; 16],
      &self.tier.domain_tag().personal(),
      &unsigned,
    )
  }

  /// Populate `self.sig` with the canonical 64-byte keyed `BLAKE2b-512` provider MAC.
  pub fn sign_with_mac(&mut self, provider_key: &[u8]) -> Result<(), ReceiptError> {
    let mac = self.compute_mac(provider_key).ok_or(ReceiptError::InvalidMac)?;
    self.sig = mac.to_vec();
    Ok(())
  }

  /// Verify `self.sig` against `provider_key` in constant time.
  pub fn verify_mac(&self, provider_key: &[u8]) -> Result<(), ReceiptError> {
    let expected = self.compute_mac(provider_key).ok_or(ReceiptError::InvalidMac)?;
    if self.sig.len() != expected.len() {
      return Err(ReceiptError::InvalidMac);
    }
    let mut diff = 0u8;
    for (a, b) in self.sig.iter().zip(expected.iter()) {
      diff |= a ^ b;
    }
    if diff == 0 {
      Ok(())
    } else {
      Err(ReceiptError::InvalidMac)
    }
  }

  /// Decode and fail-closed validate an `EA 06` `IxInferenceReceipt` wire buffer.
  pub fn decode(bytes: &[u8]) -> Result<Self, ReceiptError> {
    Self::decode_with_max_minor(bytes, None)
  }

  /// Decode with optional `max_minor` override (matching `IxInferenceReceipt.decode`).
  pub fn decode_with_max_minor(
    bytes: &[u8],
    max_minor: Option<u8>,
  ) -> Result<Self, ReceiptError> {
    if bytes.len() < 4 {
      return Err(ReceiptError::Truncated {
        needed: 4,
        available: bytes.len(),
      });
    }
    let tag = [bytes[0], bytes[1]];
    if tag != RECEIPT_TAG {
      return Err(ReceiptError::WrongTag(tag));
    }
    let ver = IxVersion::read_at(bytes, 2).map_err(ReceiptError::Version)?;
    let ver = match max_minor {
      Some(mm) => ver.validate_supported(mm),
      None => ver.validate_production(),
    }
    .map_err(ReceiptError::Version)?;

    if bytes.len() < RECEIPT_HEADER_AND_META_SIZE {
      return Err(ReceiptError::Truncated {
        needed: RECEIPT_HEADER_AND_META_SIZE,
        available: bytes.len(),
      });
    }

    let tier_code = bytes[4];
    let tier =
      VerificationTier::from_code(tier_code).ok_or(ReceiptError::UnknownTier(tier_code))?;

    let flags = bytes[5];
    if (flags & FLAG_RESERVED_MASK) != 0 {
      return Err(ReceiptError::ReservedFlagsSet(flags));
    }
    if (flags & FLAG_EXACT_DETERMINISTIC) == 0 {
      return Err(ReceiptError::MissingExactDeterminismFlag);
    }

    let model_commit_id: Digest64 = bytes[6..70].try_into().expect("64 B slice");
    let config_hash: Digest64 = bytes[70..134].try_into().expect("64 B slice");
    let input_hash: Digest64 = bytes[134..198].try_into().expect("64 B slice");
    let output_hash: Digest64 = bytes[198..262].try_into().expect("64 B slice");
    let num_layers = u32::from_le_bytes(bytes[262..266].try_into().expect("4 B slice"));
    if num_layers == 0 {
      return Err(ReceiptError::ZeroLayersRejected);
    }
    if num_layers > MAX_LAYERS {
      return Err(ReceiptError::LayersOutOfRange {
        actual: num_layers,
        max_allowed: MAX_LAYERS,
      });
    }
    let layer_merkle_root: Digest64 = bytes[266..330].try_into().expect("64 B slice");
    let nonce: Nonce32 = bytes[330..362].try_into().expect("32 B slice");
    let sig_len = usize::from(u16::from_le_bytes(
      bytes[362..364].try_into().expect("2 B slice"),
    ));
    if sig_len < MIN_SIG_BYTES {
      return Err(ReceiptError::SigTooShort {
        actual: sig_len,
        min_allowed: MIN_SIG_BYTES,
      });
    }
    if sig_len > MAX_SIG_BYTES {
      return Err(ReceiptError::SigTooLong {
        actual: sig_len,
        max_allowed: MAX_SIG_BYTES,
      });
    }
    let total_expected = RECEIPT_HEADER_AND_META_SIZE + sig_len;
    if bytes.len() < total_expected {
      return Err(ReceiptError::Truncated {
        needed: total_expected,
        available: bytes.len(),
      });
    }
    if bytes.len() > total_expected {
      return Err(ReceiptError::TrailingBytes {
        expected: total_expected,
        actual: bytes.len(),
      });
    }
    let sig = bytes[RECEIPT_HEADER_AND_META_SIZE..total_expected].to_vec();
    Ok(Self {
      version: ver,
      tier,
      model_commit_id,
      config_hash,
      input_hash,
      output_hash,
      num_layers,
      layer_merkle_root,
      nonce,
      sig,
    })
  }
}

/// Fail-closed verifier-context admission (rejects `IxSlpAudit` / `IxBisect` in `FullZkOnly`).
#[inline]
pub const fn admit_receipt(
  ctx: VerifierContext,
  receipt: &IxInferenceReceipt,
) -> Result<(), ReceiptError> {
  match (ctx, receipt.tier) {
    (VerifierContext::FullZkOnly, VerificationTier::FullZk)
    | (VerifierContext::BisectDispute, VerificationTier::IxBisect)
    | (VerifierContext::SlpAudit, VerificationTier::IxSlpAudit) => Ok(()),
    (ctx, actual) => Err(ReceiptError::TierNotAllowedForContext { actual, ctx }),
  }
}
