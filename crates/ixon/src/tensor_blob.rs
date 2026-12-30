//! Canonical 64-byte-aligned `TensorBlobV1` (`[0xE9, 0x14, major, minor]`).
//!
//! Mirrors `Ix/TensorBlobV1.lean` bit-for-bit:
//! ```text
//! header          : [0xE9, 0x14, major, minor]   (4 bytes, ObjectTag::TensorBlob)
//! dtype           : u8                           (0x01..0x08, 0x10..0x12)
//! flags           : u8                           (bit0=finiteOnly, bit1=canonicalQNaNOnly MUST be 1,
//!                                                 bit2=hasBlockScaleRef, bits3..7==0)
//! rank            : u8                           (0..=8)
//! dims            : rank × u64_le                (checked overflow-free product; rank 0 => 1 elem)
//! maxAbsBits      : u64_le                       (canonical unsigned magnitude ceiling)
//! payloadLen      : u64_le                       (exact packed byte length)
//! blockScaleRef?  : [u8; 64]                     (present iff flags bit2 == 1; B2M16 digest)
//! zeroPad         : padLen × 0x00                (aligns payload start to 64-byte boundary; verified == 0)
//! payload         : payloadLen × u8              (packed LE elements; zero trailing bytes)
//! ```

use core::fmt;

use ix_common::b2m16;
use ix_common::domain::Digest64;
use ix_common::version::IxVersion;

use crate::tag_registry::{HeaderError, ObjectTag, encode_header, peek_header};

/// Maximum supported tensor rank (`0..=8`).
pub const MAX_RANK: usize = 8;
/// Required payload alignment in bytes.
pub const PAYLOAD_ALIGN: usize = 64;

/// `flags` bit 0: reject `±Inf`, canonical `+qNaN`, `MX_E8M0 == 0xFF`, and `|w| > maxAbs`.
pub const FLAG_FINITE_ONLY: u8 = 0x01;
/// `flags` bit 1: MUST be `1` on every valid `TensorBlobV1`.
pub const FLAG_CANONICAL_QNAN_ONLY: u8 = 0x02;
/// `flags` bit 2: carries a 64-byte `B2M16` `blockScaleRef` before alignment padding.
pub const FLAG_HAS_BLOCK_SCALE_REF: u8 = 0x04;
/// Reserved `flags` bits (`bits 3..=7`): MUST be `0`.
pub const FLAG_RESERVED_MASK: u8 = 0xF8;

/// Canonical `+qNaN` bit patterns.
pub const F32_CANONICAL_QNAN: u32 = 0x7FC0_0000;
pub const F64_CANONICAL_QNAN: u64 = 0x7FF8_0000_0000_0000;
pub const BF16_CANONICAL_QNAN: u16 = 0x7FC0;
pub const F16_CANONICAL_QNAN: u16 = 0x7E00;
pub const E4M3_CANONICAL_QNAN: u8 = 0x7F;
pub const E5M2_CANONICAL_QNAN: u8 = 0x7E;

/// Supported element encodings matching `Ix.TensorBlobV1.DType`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum DType {
  F32 = 0x01,
  F64 = 0x02,
  Bf16 = 0x03,
  F16 = 0x04,
  Fp8E4m3fn = 0x05,
  Fp8E5m2 = 0x06,
  MxE8m0 = 0x07,
  Nvfp4E2m1 = 0x08,
  I8 = 0x10,
  I32 = 0x11,
  I64 = 0x12,
}

impl DType {
  pub const ALL: [Self; 11] = [
    Self::F32,
    Self::F64,
    Self::Bf16,
    Self::F16,
    Self::Fp8E4m3fn,
    Self::Fp8E5m2,
    Self::MxE8m0,
    Self::Nvfp4E2m1,
    Self::I8,
    Self::I32,
    Self::I64,
  ];

  #[inline]
  pub const fn code(self) -> u8 {
    self as u8
  }

  #[inline]
  pub const fn from_code(code: u8) -> Option<Self> {
    match code {
      0x01 => Some(Self::F32),
      0x02 => Some(Self::F64),
      0x03 => Some(Self::Bf16),
      0x04 => Some(Self::F16),
      0x05 => Some(Self::Fp8E4m3fn),
      0x06 => Some(Self::Fp8E5m2),
      0x07 => Some(Self::MxE8m0),
      0x08 => Some(Self::Nvfp4E2m1),
      0x10 => Some(Self::I8),
      0x11 => Some(Self::I32),
      0x12 => Some(Self::I64),
      _ => None,
    }
  }

  #[inline]
  pub const fn elem_bytes(self) -> Option<usize> {
    match self {
      Self::F32 | Self::I32 => Some(4),
      Self::F64 | Self::I64 => Some(8),
      Self::Bf16 | Self::F16 => Some(2),
      Self::Fp8E4m3fn | Self::Fp8E5m2 | Self::MxE8m0 | Self::I8 => Some(1),
      Self::Nvfp4E2m1 => None,
    }
  }
}

/// Structured fail-closed error for `TensorBlobV1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TensorBlobError {
  Header(HeaderError),
  WrongTag(ObjectTag),
  Truncated { needed: usize, available: usize },
  UnknownDType(u8),
  MissingCanonicalQNaNFlag,
  ReservedFlagsSet(u8),
  RankOutOfRange(usize),
  DimCountMismatch { declared: usize, actual: usize },
  DimsProductOverflow,
  PayloadLenOverflow,
  PayloadLenMismatch { expected: u64, actual: u64 },
  NonZeroPadding { offset: usize, byte: u8 },
  TrailingBytes { consumed: usize, total: usize },
  InvalidMaxAbsBits { dtype: DType, bits: u64 },
  OddNvfp4HighNibbleNonZero(u8),
  SignalingNaN { elem_idx: usize, bits: u64 },
  NonCanonicalQNaN { elem_idx: usize, bits: u64 },
  NonFiniteValue { elem_idx: usize, bits: u64 },
  ExceedsMaxAbs { elem_idx: usize, elem_mag: u64, max_abs_mag: u64 },
}

impl fmt::Display for TensorBlobError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    write!(f, "TensorBlobV1: {self:?}")
  }
}

impl std::error::Error for TensorBlobError {}

/// Typed `TensorBlobV1` (`[0xE9, 0x14, major, minor]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TensorBlob {
  pub version: IxVersion,
  pub dtype: DType,
  pub finite_only: bool,
  pub rank: u8,
  pub dims: Vec<u64>,
  pub max_abs_bits: u64,
  pub block_scale_ref: Option<Digest64>,
  pub payload: Vec<u8>,
}

#[inline]
pub const fn encode_flags(finite_only: bool, has_block_scale_ref: bool) -> u8 {
  (if finite_only { FLAG_FINITE_ONLY } else { 0 })
    | FLAG_CANONICAL_QNAN_ONLY
    | (if has_block_scale_ref { FLAG_HAS_BLOCK_SCALE_REF } else { 0 })
}

#[inline]
pub const fn pre_pad_size(rank: usize, has_block_scale_ref: bool) -> usize {
  4 + 1 + 1 + 1 + rank * 8 + 8 + 8 + if has_block_scale_ref { 64 } else { 0 }
}

#[inline]
pub const fn padding_size(pre_pad: usize) -> usize {
  (PAYLOAD_ALIGN - (pre_pad % PAYLOAD_ALIGN)) % PAYLOAD_ALIGN
}

#[inline]
pub const fn payload_offset_of(rank: usize, has_block_scale_ref: bool) -> usize {
  let pre = pre_pad_size(rank, has_block_scale_ref);
  pre + padding_size(pre)
}

pub fn checked_element_count(dims: &[u64]) -> Result<u64, TensorBlobError> {
  let mut acc: u64 = 1;
  for &d in dims {
    acc = acc.checked_mul(d).ok_or(TensorBlobError::DimsProductOverflow)?;
  }
  Ok(acc)
}

pub fn checked_payload_len(dtype: DType, num_elems: u64) -> Result<u64, TensorBlobError> {
  match dtype.elem_bytes() {
    Some(w) => num_elems
      .checked_mul(w as u64)
      .ok_or(TensorBlobError::PayloadLenOverflow),
    None => Ok((num_elems / 2) + (num_elems % 2)),
  }
}

pub fn validate_max_abs_bits(
  dtype: DType,
  finite_only: bool,
  bits: u64,
) -> Result<(), TensorBlobError> {
  let bad = TensorBlobError::InvalidMaxAbsBits { dtype, bits };
  match dtype {
    DType::F32 => {
      if (bits & 0xFFFF_FFFF_8000_0000) != 0 {
        return Err(bad);
      }
      if finite_only && (bits & 0x7F80_0000) == 0x7F80_0000 {
        return Err(bad);
      }
    },
    DType::F64 => {
      if (bits & 0x8000_0000_0000_0000) != 0 {
        return Err(bad);
      }
      if finite_only && (bits & 0x7FF0_0000_0000_0000) == 0x7FF0_0000_0000_0000 {
        return Err(bad);
      }
    },
    DType::Bf16 => {
      if (bits & 0xFFFF_FFFF_FFFF_8000) != 0 {
        return Err(bad);
      }
      if finite_only && (bits & 0x7F80) == 0x7F80 {
        return Err(bad);
      }
    },
    DType::F16 => {
      if (bits & 0xFFFF_FFFF_FFFF_8000) != 0 {
        return Err(bad);
      }
      if finite_only && (bits & 0x7C00) == 0x7C00 {
        return Err(bad);
      }
    },
    DType::Fp8E4m3fn => {
      if (bits & 0xFFFF_FFFF_FFFF_FF80) != 0 {
        return Err(bad);
      }
      if finite_only && bits == 0x7F {
        return Err(bad);
      }
    },
    DType::Fp8E5m2 => {
      if (bits & 0xFFFF_FFFF_FFFF_FF80) != 0 {
        return Err(bad);
      }
      if finite_only && (bits & 0x7C) == 0x7C {
        return Err(bad);
      }
    },
    DType::MxE8m0 => {
      if (bits & 0xFFFF_FFFF_FFFF_FF00) != 0 {
        return Err(bad);
      }
      if finite_only && bits == 0xFF {
        return Err(bad);
      }
    },
    DType::Nvfp4E2m1 => {
      if bits > 0x07 {
        return Err(bad);
      }
    },
    DType::I8 | DType::I32 | DType::I64 => {},
  }
  Ok(())
}

#[inline]
fn signed_abs_u64(bits: u64, sign_mask: u64, width_mask: u64) -> u64 {
  let v = bits & width_mask;
  if (v & sign_mask) != 0 {
    0u64.wrapping_sub(v) & width_mask
  } else {
    v
  }
}

fn check_f32(idx: usize, finite_only: bool, max_abs: u64, w: u32) -> Result<(), TensorBlobError> {
  if (w & 0x7F80_0000) == 0x7F80_0000 {
    if (w & 0x007F_FFFF) != 0 {
      if (w & 0x0040_0000) == 0 {
        return Err(TensorBlobError::SignalingNaN { elem_idx: idx, bits: u64::from(w) });
      }
      if w != F32_CANONICAL_QNAN {
        return Err(TensorBlobError::NonCanonicalQNaN { elem_idx: idx, bits: u64::from(w) });
      }
      if finite_only {
        return Err(TensorBlobError::NonFiniteValue { elem_idx: idx, bits: u64::from(w) });
      }
    } else if finite_only {
      return Err(TensorBlobError::NonFiniteValue { elem_idx: idx, bits: u64::from(w) });
    }
  } else if finite_only {
    let mag = u64::from(w & 0x7FFF_FFFF);
    if mag > max_abs {
      return Err(TensorBlobError::ExceedsMaxAbs {
        elem_idx: idx,
        elem_mag: mag,
        max_abs_mag: max_abs,
      });
    }
  }
  Ok(())
}

fn check_f64(idx: usize, finite_only: bool, max_abs: u64, w: u64) -> Result<(), TensorBlobError> {
  if (w & 0x7FF0_0000_0000_0000) == 0x7FF0_0000_0000_0000 {
    if (w & 0x000F_FFFF_FFFF_FFFF) != 0 {
      if (w & 0x0008_0000_0000_0000) == 0 {
        return Err(TensorBlobError::SignalingNaN { elem_idx: idx, bits: w });
      }
      if w != F64_CANONICAL_QNAN {
        return Err(TensorBlobError::NonCanonicalQNaN { elem_idx: idx, bits: w });
      }
      if finite_only {
        return Err(TensorBlobError::NonFiniteValue { elem_idx: idx, bits: w });
      }
    } else if finite_only {
      return Err(TensorBlobError::NonFiniteValue { elem_idx: idx, bits: w });
    }
  } else if finite_only {
    let mag = w & 0x7FFF_FFFF_FFFF_FFFF;
    if mag > max_abs {
      return Err(TensorBlobError::ExceedsMaxAbs {
        elem_idx: idx,
        elem_mag: mag,
        max_abs_mag: max_abs,
      });
    }
  }
  Ok(())
}

fn check_bf16(idx: usize, finite_only: bool, max_abs: u64, w: u16) -> Result<(), TensorBlobError> {
  if (w & 0x7F80) == 0x7F80 {
    if (w & 0x007F) != 0 {
      if (w & 0x0040) == 0 {
        return Err(TensorBlobError::SignalingNaN { elem_idx: idx, bits: u64::from(w) });
      }
      if w != BF16_CANONICAL_QNAN {
        return Err(TensorBlobError::NonCanonicalQNaN { elem_idx: idx, bits: u64::from(w) });
      }
      if finite_only {
        return Err(TensorBlobError::NonFiniteValue { elem_idx: idx, bits: u64::from(w) });
      }
    } else if finite_only {
      return Err(TensorBlobError::NonFiniteValue { elem_idx: idx, bits: u64::from(w) });
    }
  } else if finite_only {
    let mag = u64::from(w & 0x7FFF);
    if mag > max_abs {
      return Err(TensorBlobError::ExceedsMaxAbs {
        elem_idx: idx,
        elem_mag: mag,
        max_abs_mag: max_abs,
      });
    }
  }
  Ok(())
}

fn check_f16(idx: usize, finite_only: bool, max_abs: u64, w: u16) -> Result<(), TensorBlobError> {
  if (w & 0x7C00) == 0x7C00 {
    if (w & 0x03FF) != 0 {
      if (w & 0x0200) == 0 {
        return Err(TensorBlobError::SignalingNaN { elem_idx: idx, bits: u64::from(w) });
      }
      if w != F16_CANONICAL_QNAN {
        return Err(TensorBlobError::NonCanonicalQNaN { elem_idx: idx, bits: u64::from(w) });
      }
      if finite_only {
        return Err(TensorBlobError::NonFiniteValue { elem_idx: idx, bits: u64::from(w) });
      }
    } else if finite_only {
      return Err(TensorBlobError::NonFiniteValue { elem_idx: idx, bits: u64::from(w) });
    }
  } else if finite_only {
    let mag = u64::from(w & 0x7FFF);
    if mag > max_abs {
      return Err(TensorBlobError::ExceedsMaxAbs {
        elem_idx: idx,
        elem_mag: mag,
        max_abs_mag: max_abs,
      });
    }
  }
  Ok(())
}

fn check_fp8_e4m3fn(
  idx: usize,
  finite_only: bool,
  max_abs: u64,
  w: u8,
) -> Result<(), TensorBlobError> {
  if (w & 0x7F) == 0x7F {
    if w != E4M3_CANONICAL_QNAN {
      return Err(TensorBlobError::NonCanonicalQNaN { elem_idx: idx, bits: u64::from(w) });
    }
    if finite_only {
      return Err(TensorBlobError::NonFiniteValue { elem_idx: idx, bits: u64::from(w) });
    }
  } else if finite_only {
    let mag = u64::from(w & 0x7F);
    if mag > max_abs {
      return Err(TensorBlobError::ExceedsMaxAbs {
        elem_idx: idx,
        elem_mag: mag,
        max_abs_mag: max_abs,
      });
    }
  }
  Ok(())
}

fn check_fp8_e5m2(
  idx: usize,
  finite_only: bool,
  max_abs: u64,
  w: u8,
) -> Result<(), TensorBlobError> {
  if (w & 0x7C) == 0x7C {
    if (w & 0x03) != 0 {
      if (w & 0x02) == 0 {
        return Err(TensorBlobError::SignalingNaN { elem_idx: idx, bits: u64::from(w) });
      }
      if w != E5M2_CANONICAL_QNAN {
        return Err(TensorBlobError::NonCanonicalQNaN { elem_idx: idx, bits: u64::from(w) });
      }
      if finite_only {
        return Err(TensorBlobError::NonFiniteValue { elem_idx: idx, bits: u64::from(w) });
      }
    } else if finite_only {
      return Err(TensorBlobError::NonFiniteValue { elem_idx: idx, bits: u64::from(w) });
    }
  } else if finite_only {
    let mag = u64::from(w & 0x7F);
    if mag > max_abs {
      return Err(TensorBlobError::ExceedsMaxAbs {
        elem_idx: idx,
        elem_mag: mag,
        max_abs_mag: max_abs,
      });
    }
  }
  Ok(())
}

pub fn validate_payload(
  dtype: DType,
  finite_only: bool,
  max_abs_bits: u64,
  num_elems: u64,
  payload: &[u8],
) -> Result<(), TensorBlobError> {
  let expected_len = checked_payload_len(dtype, num_elems)?;
  if payload.len() as u64 != expected_len {
    return Err(TensorBlobError::PayloadLenMismatch {
      expected: expected_len,
      actual: payload.len() as u64,
    });
  }
  validate_max_abs_bits(dtype, finite_only, max_abs_bits)?;
  let n = usize::try_from(num_elems).map_err(|_| TensorBlobError::PayloadLenOverflow)?;
  match dtype {
    DType::F32 => {
      for (i, ch) in payload.chunks_exact(4).enumerate() {
        check_f32(i, finite_only, max_abs_bits, u32::from_le_bytes(ch.try_into().unwrap()))?;
      }
    },
    DType::F64 => {
      for (i, ch) in payload.chunks_exact(8).enumerate() {
        check_f64(i, finite_only, max_abs_bits, u64::from_le_bytes(ch.try_into().unwrap()))?;
      }
    },
    DType::Bf16 => {
      for (i, ch) in payload.chunks_exact(2).enumerate() {
        check_bf16(i, finite_only, max_abs_bits, u16::from_le_bytes(ch.try_into().unwrap()))?;
      }
    },
    DType::F16 => {
      for (i, ch) in payload.chunks_exact(2).enumerate() {
        check_f16(i, finite_only, max_abs_bits, u16::from_le_bytes(ch.try_into().unwrap()))?;
      }
    },
    DType::Fp8E4m3fn => {
      for (i, &b) in payload.iter().enumerate() {
        check_fp8_e4m3fn(i, finite_only, max_abs_bits, b)?;
      }
    },
    DType::Fp8E5m2 => {
      for (i, &b) in payload.iter().enumerate() {
        check_fp8_e5m2(i, finite_only, max_abs_bits, b)?;
      }
    },
    DType::MxE8m0 => {
      if finite_only {
        for (i, &b) in payload.iter().enumerate() {
          if b == 0xFF {
            return Err(TensorBlobError::NonFiniteValue { elem_idx: i, bits: u64::from(b) });
          }
          if u64::from(b) > max_abs_bits {
            return Err(TensorBlobError::ExceedsMaxAbs {
              elem_idx: i,
              elem_mag: u64::from(b),
              max_abs_mag: max_abs_bits,
            });
          }
        }
      }
    },
    DType::Nvfp4E2m1 => {
      if n % 2 == 1 {
        let last = payload[payload.len() - 1];
        if (last & 0xF0) != 0 {
          return Err(TensorBlobError::OddNvfp4HighNibbleNonZero(last));
        }
      }
      if finite_only {
        for i in 0..n {
          let b = payload[i / 2];
          let nib = if i % 2 == 0 { b & 0x0F } else { (b >> 4) & 0x0F };
          let mag = u64::from(nib & 0x07);
          if mag > max_abs_bits {
            return Err(TensorBlobError::ExceedsMaxAbs {
              elem_idx: i,
              elem_mag: mag,
              max_abs_mag: max_abs_bits,
            });
          }
        }
      }
    },
    DType::I8 => {
      if finite_only {
        for (i, &b) in payload.iter().enumerate() {
          let mag = signed_abs_u64(u64::from(b), 0x80, 0xFF);
          if mag > max_abs_bits {
            return Err(TensorBlobError::ExceedsMaxAbs {
              elem_idx: i,
              elem_mag: mag,
              max_abs_mag: max_abs_bits,
            });
          }
        }
      }
    },
    DType::I32 => {
      if finite_only {
        for (i, ch) in payload.chunks_exact(4).enumerate() {
          let w = u32::from_le_bytes(ch.try_into().unwrap());
          let mag = signed_abs_u64(u64::from(w), 0x8000_0000, 0xFFFF_FFFF);
          if mag > max_abs_bits {
            return Err(TensorBlobError::ExceedsMaxAbs {
              elem_idx: i,
              elem_mag: mag,
              max_abs_mag: max_abs_bits,
            });
          }
        }
      }
    },
    DType::I64 => {
      if finite_only {
        for (i, ch) in payload.chunks_exact(8).enumerate() {
          let w = u64::from_le_bytes(ch.try_into().unwrap());
          let mag = signed_abs_u64(w, 0x8000_0000_0000_0000, 0xFFFF_FFFF_FFFF_FFFF);
          if mag > max_abs_bits {
            return Err(TensorBlobError::ExceedsMaxAbs {
              elem_idx: i,
              elem_mag: mag,
              max_abs_mag: max_abs_bits,
            });
          }
        }
      }
    },
  }
  Ok(())
}

impl TensorBlob {
  /// Validate all invariants before encoding.
  pub fn validate(&self) -> Result<(), TensorBlobError> {
    self
      .version
      .validate_production()
      .map_err(|e| TensorBlobError::Header(HeaderError::Version(e)))?;
    let r = usize::from(self.rank);
    if r > MAX_RANK {
      return Err(TensorBlobError::RankOutOfRange(r));
    }
    if self.dims.len() != r {
      return Err(TensorBlobError::DimCountMismatch {
        declared: r,
        actual: self.dims.len(),
      });
    }
    let num_elems = checked_element_count(&self.dims)?;
    validate_payload(self.dtype, self.finite_only, self.max_abs_bits, num_elems, &self.payload)
  }

  /// Encode to canonical 64-byte-aligned `E9 14` wire bytes.
  pub fn encode(&self) -> Result<Vec<u8>, TensorBlobError> {
    self.validate()?;
    let has_ref = self.block_scale_ref.is_some();
    let pre = pre_pad_size(self.dims.len(), has_ref);
    let pad = padding_size(pre);
    let mut out = Vec::with_capacity(pre + pad + self.payload.len());
    out.extend_from_slice(&encode_header(ObjectTag::TensorBlob, self.version));
    out.push(self.dtype.code());
    out.push(encode_flags(self.finite_only, has_ref));
    out.push(self.rank);
    for &d in &self.dims {
      out.extend_from_slice(&d.to_le_bytes());
    }
    out.extend_from_slice(&self.max_abs_bits.to_le_bytes());
    out.extend_from_slice(&(self.payload.len() as u64).to_le_bytes());
    if let Some(ref digest) = self.block_scale_ref {
      out.extend_from_slice(digest);
    }
    out.resize(pre + pad, 0u8);
    out.extend_from_slice(&self.payload);
    debug_assert_eq!((pre + pad) % PAYLOAD_ALIGN, 0);
    Ok(out)
  }

  /// Decode and fail-closed validate an `E9 14` `TensorBlobV1` buffer.
  pub fn decode(bytes: &[u8], max_minor: Option<u8>) -> Result<Self, TensorBlobError> {
    if bytes.len() < 7 {
      return Err(TensorBlobError::Truncated { needed: 7, available: bytes.len() });
    }
    let hdr = peek_header(bytes, false, max_minor).map_err(TensorBlobError::Header)?;
    if hdr.tag != ObjectTag::TensorBlob {
      return Err(TensorBlobError::WrongTag(hdr.tag));
    }
    let version = hdr.version.unwrap_or(IxVersion::CURRENT);
    let dtype = DType::from_code(bytes[4]).ok_or(TensorBlobError::UnknownDType(bytes[4]))?;
    let flags = bytes[5];
    if (flags & FLAG_RESERVED_MASK) != 0 {
      return Err(TensorBlobError::ReservedFlagsSet(flags));
    }
    if (flags & FLAG_CANONICAL_QNAN_ONLY) == 0 {
      return Err(TensorBlobError::MissingCanonicalQNaNFlag);
    }
    let finite_only = (flags & FLAG_FINITE_ONLY) != 0;
    let has_ref = (flags & FLAG_HAS_BLOCK_SCALE_REF) != 0;
    let rank = bytes[6];
    let rank_usize = usize::from(rank);
    if rank_usize > MAX_RANK {
      return Err(TensorBlobError::RankOutOfRange(rank_usize));
    }
    let pre = pre_pad_size(rank_usize, has_ref);
    let pad = padding_size(pre);
    let payload_off = pre + pad;
    if bytes.len() < pre {
      return Err(TensorBlobError::Truncated { needed: pre, available: bytes.len() });
    }
    let mut off = 7;
    let mut dims = Vec::with_capacity(rank_usize);
    for _ in 0..rank_usize {
      dims.push(u64::from_le_bytes(bytes[off..off + 8].try_into().unwrap()));
      off += 8;
    }
    let max_abs_bits = u64::from_le_bytes(bytes[off..off + 8].try_into().unwrap());
    off += 8;
    let declared_payload_len = u64::from_le_bytes(bytes[off..off + 8].try_into().unwrap());
    off += 8;
    let block_scale_ref = if has_ref {
      let mut d = [0u8; 64];
      d.copy_from_slice(&bytes[off..off + 64]);
      off += 64;
      Some(d)
    } else {
      None
    };
    debug_assert_eq!(off, pre);
    if bytes.len() < payload_off {
      return Err(TensorBlobError::Truncated { needed: payload_off, available: bytes.len() });
    }
    for (i, &b) in bytes[pre..payload_off].iter().enumerate() {
      if b != 0x00 {
        return Err(TensorBlobError::NonZeroPadding { offset: pre + i, byte: b });
      }
    }
    let num_elems = checked_element_count(&dims)?;
    let expected_payload_len = checked_payload_len(dtype, num_elems)?;
    if declared_payload_len != expected_payload_len {
      return Err(TensorBlobError::PayloadLenMismatch {
        expected: expected_payload_len,
        actual: declared_payload_len,
      });
    }
    let expected_usize =
      usize::try_from(expected_payload_len).map_err(|_| TensorBlobError::PayloadLenOverflow)?;
    let end_off = payload_off
      .checked_add(expected_usize)
      .ok_or(TensorBlobError::PayloadLenOverflow)?;
    if bytes.len() < end_off {
      return Err(TensorBlobError::Truncated { needed: end_off, available: bytes.len() });
    }
    if bytes.len() > end_off {
      return Err(TensorBlobError::TrailingBytes { consumed: end_off, total: bytes.len() });
    }
    let payload_slice = &bytes[payload_off..end_off];
    validate_payload(dtype, finite_only, max_abs_bits, num_elems, payload_slice)?;
    Ok(Self {
      version,
      dtype,
      finite_only,
      rank,
      dims,
      max_abs_bits,
      block_scale_ref,
      payload: payload_slice.to_vec(),
    })
  }

  /// Compute the 64-byte `B2M16` commitment digest over the canonical encoded bytes.
  pub fn commitment(&self) -> Result<Digest64, TensorBlobError> {
    let wire = self.encode()?;
    Ok(b2m16::root(&wire))
  }

  /// Validate raw `E9 14` wire bytes and return their 64-byte `B2M16` commitment digest.
  pub fn commitment_of_bytes(
    bytes: &[u8],
    max_minor: Option<u8>,
  ) -> Result<Digest64, TensorBlobError> {
    let _ = Self::decode(bytes, max_minor)?;
    Ok(b2m16::root(bytes))
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  fn mk_blob(
    dtype: DType,
    finite_only: bool,
    dims: Vec<u64>,
    max_abs_bits: u64,
    block_scale_ref: Option<Digest64>,
    payload: Vec<u8>,
  ) -> TensorBlob {
    TensorBlob {
      version: IxVersion::CURRENT,
      dtype,
      finite_only,
      rank: u8::try_from(dims.len()).unwrap(),
      dims,
      max_abs_bits,
      block_scale_ref,
      payload,
    }
  }

  #[test]
  fn roundtrip_all_dtypes_and_alignment() {
    let f32_max = 10.0f32.to_bits() as u64;
    let f64_max = 10.0f64.to_bits();
    let scale_ref = [0xABu8; 64];
    let cases = vec![
      mk_blob(DType::F32, true, vec![2], f32_max, None, {
        let mut v = Vec::new();
        v.extend_from_slice(&1.5f32.to_le_bytes());
        v.extend_from_slice(&(-2.0f32).to_le_bytes());
        v
      }),
      mk_blob(DType::F64, true, vec![], f64_max, Some(scale_ref), (-3.25f64).to_le_bytes().to_vec()),
      mk_blob(DType::Bf16, false, vec![2], 0, None, {
        let mut v = Vec::new();
        v.extend_from_slice(&BF16_CANONICAL_QNAN.to_le_bytes());
        v.extend_from_slice(&0x7F80u16.to_le_bytes()); // +Inf
        v
      }),
      mk_blob(DType::F16, false, vec![2], 0, None, {
        let mut v = Vec::new();
        v.extend_from_slice(&F16_CANONICAL_QNAN.to_le_bytes());
        v.extend_from_slice(&0xFC00u16.to_le_bytes()); // -Inf
        v
      }),
      mk_blob(DType::Fp8E4m3fn, false, vec![2], 0, None, vec![0x40, E4M3_CANONICAL_QNAN]),
      mk_blob(DType::Fp8E5m2, false, vec![3], 0, None, vec![0x3C, E5M2_CANONICAL_QNAN, 0xFC]),
      mk_blob(DType::MxE8m0, true, vec![2], 200, None, vec![127, 200]),
      // Odd length NVFP4: 3 elems = 2 bytes, upper nibble of byte 1 MUST be 0.
      mk_blob(DType::Nvfp4E2m1, true, vec![3], 5, Some(scale_ref), vec![0xD2, 0x03]),
      mk_blob(DType::I8, true, vec![2], 128, None, vec![0x80, 0x7F]), // -128, 127
      mk_blob(DType::I32, true, vec![2], 1u64 << 31, None, {
        let mut v = Vec::new();
        v.extend_from_slice(&i32::MIN.to_le_bytes());
        v.extend_from_slice(&i32::MAX.to_le_bytes());
        v
      }),
      mk_blob(DType::I64, true, vec![2], 1u64 << 63, None, {
        let mut v = Vec::new();
        v.extend_from_slice(&i64::MIN.to_le_bytes());
        v.extend_from_slice(&i64::MAX.to_le_bytes());
        v
      }),
    ];
    for blob in cases {
      let wire = blob.encode().expect("encode ok");
      let off = payload_offset_of(blob.dims.len(), blob.block_scale_ref.is_some());
      assert_eq!(off % 64, 0);
      assert_eq!(&wire[off..], blob.payload.as_slice());
      let decoded = TensorBlob::decode(&wire, Some(IxVersion::MINOR_CURRENT)).expect("decode ok");
      assert_eq!(decoded, blob);
      let c1 = blob.commitment().expect("commitment");
      let c2 = TensorBlob::commitment_of_bytes(&wire, Some(IxVersion::MINOR_CURRENT))
        .expect("commitment_of_bytes");
      assert_eq!(c1, c2);
    }
    // Check ranks 0..=8 all align payload offset to 64.
    for r in 0..=MAX_RANK {
      let dims = vec![1u64; r];
      let b = mk_blob(DType::I8, true, dims, 10, None, vec![1]);
      let w = b.encode().unwrap();
      assert_eq!(payload_offset_of(r, false) % 64, 0);
      assert_eq!(TensorBlob::decode(&w, Some(IxVersion::MINOR_CURRENT)).unwrap(), b);
    }
  }

  #[test]
  fn negative_nan_inf_maxabs_padding_and_framing() {
    // Reject sNaN and non-canonical qNaN for every float dtype.
    assert!(matches!(
      mk_blob(DType::F32, false, vec![1], 0, None, 0x7F80_0001u32.to_le_bytes().to_vec()).encode(),
      Err(TensorBlobError::SignalingNaN { .. })
    ));
    assert!(matches!(
      mk_blob(DType::F32, false, vec![1], 0, None, 0xFFC0_0000u32.to_le_bytes().to_vec()).encode(),
      Err(TensorBlobError::NonCanonicalQNaN { .. })
    ));
    assert!(matches!(
      mk_blob(DType::F32, false, vec![1], 0, None, 0x7FC0_0001u32.to_le_bytes().to_vec()).encode(),
      Err(TensorBlobError::NonCanonicalQNaN { .. })
    ));
    assert!(matches!(
      mk_blob(DType::F64, false, vec![1], 0, None, 0x7FF0_0000_0000_0001u64.to_le_bytes().to_vec()).encode(),
      Err(TensorBlobError::SignalingNaN { .. })
    ));
    assert!(matches!(
      mk_blob(DType::F64, false, vec![1], 0, None, 0xFFF8_0000_0000_0000u64.to_le_bytes().to_vec()).encode(),
      Err(TensorBlobError::NonCanonicalQNaN { .. })
    ));
    assert!(matches!(
      mk_blob(DType::Bf16, false, vec![1], 0, None, 0x7F81u16.to_le_bytes().to_vec()).encode(),
      Err(TensorBlobError::SignalingNaN { .. })
    ));
    assert!(matches!(
      mk_blob(DType::Bf16, false, vec![1], 0, None, 0xFFC0u16.to_le_bytes().to_vec()).encode(),
      Err(TensorBlobError::NonCanonicalQNaN { .. })
    ));
    assert!(matches!(
      mk_blob(DType::F16, false, vec![1], 0, None, 0x7C01u16.to_le_bytes().to_vec()).encode(),
      Err(TensorBlobError::SignalingNaN { .. })
    ));
    assert!(matches!(
      mk_blob(DType::F16, false, vec![1], 0, None, 0xFE00u16.to_le_bytes().to_vec()).encode(),
      Err(TensorBlobError::NonCanonicalQNaN { .. })
    ));
    assert!(matches!(
      mk_blob(DType::Fp8E4m3fn, false, vec![1], 0, None, vec![0xFF]).encode(),
      Err(TensorBlobError::NonCanonicalQNaN { .. })
    ));
    assert!(matches!(
      mk_blob(DType::Fp8E5m2, false, vec![1], 0, None, vec![0x7D]).encode(),
      Err(TensorBlobError::SignalingNaN { .. })
    ));
    assert!(matches!(
      mk_blob(DType::Fp8E5m2, false, vec![1], 0, None, vec![0x7F]).encode(),
      Err(TensorBlobError::NonCanonicalQNaN { .. })
    ));
    assert!(matches!(
      mk_blob(DType::Fp8E5m2, false, vec![1], 0, None, vec![0xFE]).encode(),
      Err(TensorBlobError::NonCanonicalQNaN { .. })
    ));
    assert!(matches!(
      mk_blob(DType::Fp8E5m2, false, vec![1], 0, None, vec![0xFF]).encode(),
      Err(TensorBlobError::NonCanonicalQNaN { .. })
    ));
    // finiteOnly rejects MX_E8M0 == 0xFF, canonical +qNaN, Inf, and |w| > maxAbs.
    assert!(matches!(
      mk_blob(DType::MxE8m0, true, vec![1], 254, None, vec![0xFF]).encode(),
      Err(TensorBlobError::NonFiniteValue { .. })
    ));
    assert!(matches!(
      mk_blob(DType::F32, true, vec![1], 1.0f32.to_bits() as u64, None, F32_CANONICAL_QNAN.to_le_bytes().to_vec()).encode(),
      Err(TensorBlobError::NonFiniteValue { .. })
    ));
    assert!(matches!(
      mk_blob(DType::F32, true, vec![1], 1.0f32.to_bits() as u64, None, 2.0f32.to_le_bytes().to_vec()).encode(),
      Err(TensorBlobError::ExceedsMaxAbs { .. })
    ));
    assert!(matches!(
      mk_blob(DType::I8, true, vec![1], 127, None, vec![0x80]).encode(),
      Err(TensorBlobError::ExceedsMaxAbs { .. })
    ));
    assert!(matches!(
      mk_blob(DType::Nvfp4E2m1, true, vec![1], 7, None, vec![0x10]).encode(),
      Err(TensorBlobError::OddNvfp4HighNibbleNonZero(0x10))
    ));
    // Overflow & rank bounds.
    assert!(matches!(
      mk_blob(DType::I8, true, vec![u64::MAX, 2], 1, None, vec![]).encode(),
      Err(TensorBlobError::DimsProductOverflow)
    ));
    assert!(matches!(
      mk_blob(DType::I8, true, vec![1; 9], 1, None, vec![1]).encode(),
      Err(TensorBlobError::RankOutOfRange(9))
    ));
    // Wire-level header, flags, pad, dev version, and trailing byte rejections.
    let valid = mk_blob(DType::I8, true, vec![2], 10, None, vec![1, 2]).encode().unwrap();
    let mut no_qnan = valid.clone();
    no_qnan[5] &= !FLAG_CANONICAL_QNAN_ONLY;
    assert_eq!(TensorBlob::decode(&no_qnan, None), Err(TensorBlobError::MissingCanonicalQNaNFlag));
    let mut bad_flag = valid.clone();
    bad_flag[5] |= 0x08;
    assert!(matches!(TensorBlob::decode(&bad_flag, None), Err(TensorBlobError::ReservedFlagsSet(_))));
    let mut bad_pad = valid.clone();
    bad_pad[pre_pad_size(1, false)] = 0x01;
    assert!(matches!(TensorBlob::decode(&bad_pad, None), Err(TensorBlobError::NonZeroPadding { .. })));
    let mut trailing = valid.clone();
    trailing.push(0x00);
    assert!(matches!(TensorBlob::decode(&trailing, None), Err(TensorBlobError::TrailingBytes { .. })));
    let mut dev_ver = valid.clone();
    dev_ver[2] = 0xFF;
    assert!(matches!(TensorBlob::decode(&dev_ver, None), Err(TensorBlobError::Header(_))));
    let mut wrong_tag = valid;
    wrong_tag[1] = 0x15;
    assert_eq!(TensorBlob::decode(&wrong_tag, None), Err(TensorBlobError::WrongTag(ObjectTag::IxhBinderHints)));
  }
}
