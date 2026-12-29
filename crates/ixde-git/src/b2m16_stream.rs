//! Incremental `16 KiB` `B2M16` (`BLAKE2b-512`) streaming Merkle outboard
//! generator & chunk-by-chunk verifier (`E9 08`), replacing legacy `32 B`
//! BLAKE3/Bao outboards.

use ix_common::address::Address;
use ix_common::b2m16::{
  self, CHUNK_SIZE, NODE_PAIR_SIZE, OUTBOARD_HEADER_SIZE, chunk_count,
  chunk_len, hash_leaf, hash_node, left_split, parse_outboard_header,
};
use ix_common::domain::Digest64;

use crate::error::{IxGitError, Result};

/// `B2M16` chunk size in bytes (`16 KiB`).
pub const B2M16_CHUNK_SIZE: usize = CHUNK_SIZE;
/// `B2M16` chunk size as `u32` (`16_384`).
pub const B2M16_CHUNK_SIZE_U32: u32 = 16_384;

/// Generated `B2M16` root + pre-order `E9 08` outboard ready for `IXPT v1.0`
/// pointer emission and `IxStore v10` storage.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GeneratedOutboard {
  /// Exact `64 B` `B2M16` root address of the payload.
  pub b2m16_root: Address,
  /// Exact `64 B` `B2M16` address of `outboard_bytes`.
  pub outboard_addr: Address,
  /// Exact uncompressed payload length in bytes.
  pub byte_len: u64,
  /// Canonical pre-order `E9 08` outboard bytes
  /// (`[0xE9, 0x08, major, minor] || byte_len:u64_le || (N-1)*128 B`).
  pub outboard_bytes: Vec<u8>,
}

/// Generates the `64 B` `B2M16` root and pre-order `E9 08` outboard for `data`.
#[must_use]
pub fn generate_outboard(data: &[u8]) -> GeneratedOutboard {
  let (b2m16_root, outboard_bytes) = Address::hash_and_outboard(data);
  let outboard_addr = Address::hash(&outboard_bytes);
  GeneratedOutboard {
    b2m16_root,
    outboard_addr,
    byte_len: data.len() as u64,
    outboard_bytes,
  }
}

/// Slices chunk `chunk_index` (`<= 16 KiB`) out of `data`, or returns `None` if
/// `chunk_index >= chunk_count(data.len())`.
#[must_use]
pub fn slice_chunk(data: &[u8], chunk_index: u64) -> Option<&[u8]> {
  let byte_len = data.len() as u64;
  let total = chunk_count(byte_len);
  if chunk_index >= total {
    return None;
  }
  let start = usize::try_from(chunk_index * (B2M16_CHUNK_SIZE as u64)).ok()?;
  let len = chunk_len(byte_len, chunk_index);
  Some(&data[start..start + len])
}

/// Validated `E9 08` `B2M16` outboard whose `B2M16` digest, header version, and
/// exact byte length have been verified against the `IXPT v1.0` pointer.
#[derive(Clone, Debug)]
pub struct VerifiedB2m16Outboard {
  b2m16_root: Address,
  byte_len: u64,
  outboard_bytes: Vec<u8>,
}

impl VerifiedB2m16Outboard {
  /// Validates `outboard_bytes` fail-closed against `expected_outboard_addr`
  /// and `byte_len` before any payload chunk is accepted.
  pub fn verify_new(
    b2m16_root: Address,
    expected_outboard_addr: &Address,
    byte_len: u64,
    outboard_bytes: Vec<u8>,
  ) -> Result<Self> {
    let actual_ob_addr = Address::hash(&outboard_bytes);
    if &actual_ob_addr != expected_outboard_addr {
      return Err(IxGitError::IntegrityMismatch {
        address: *expected_outboard_addr,
        expected: expected_outboard_addr.hex(),
        actual: actual_ob_addr.hex(),
      });
    }
    let (_ver, declared_len) =
      parse_outboard_header(&outboard_bytes, None).map_err(|e| {
        IxGitError::B2m16VerificationFailed {
          address: b2m16_root,
          chunk_index: 0,
          reason: e.to_string(),
        }
      })?;
    if declared_len != byte_len {
      return Err(IxGitError::B2m16VerificationFailed {
        address: b2m16_root,
        chunk_index: 0,
        reason: format!(
          "outboard declared byte_len {declared_len} != pointer byte_len {byte_len}"
        ),
      });
    }
    Ok(Self { b2m16_root, byte_len, outboard_bytes })
  }

  /// Total number of `16 KiB` chunks (`>= 1`).
  #[must_use]
  pub const fn num_chunks(&self) -> u64 {
    chunk_count(self.byte_len)
  }

  /// Converts into a stateful chunk-by-chunk pre-order stream verifier.
  #[must_use]
  pub fn into_stream_verifier(self) -> B2m16StreamVerifier {
    let n = chunk_count(self.byte_len);
    let root_cv = *self.b2m16_root.as_bytes();
    B2m16StreamVerifier {
      b2m16_root: self.b2m16_root,
      byte_len: self.byte_len,
      outboard_bytes: self.outboard_bytes,
      ob_idx: OUTBOARD_HEADER_SIZE,
      stack: vec![(root_cv, 0, n, true)],
      next_chunk: 0,
    }
  }
}

/// Incremental O(log N)-memory pre-order chunk verifier for `E9 08` `B2M16` outboards.
///
/// Rejects any 1-bit flip in any internal node pair or any `16 KiB` leaf chunk
/// immediately at the offending chunk index.
#[derive(Clone, Debug)]
pub struct B2m16StreamVerifier {
  b2m16_root: Address,
  byte_len: u64,
  outboard_bytes: Vec<u8>,
  ob_idx: usize,
  stack: Vec<(Digest64, u64, u64, bool)>,
  next_chunk: u64,
}

impl B2m16StreamVerifier {
  /// Verifies the next sequential `16 KiB` chunk (`self.next_chunk`) against
  /// the pre-order `E9 08` outboard before the caller persists or consumes it.
  pub fn verify_next_chunk(&mut self, chunk: &[u8]) -> Result<()> {
    let chunk_idx = self.next_chunk;
    loop {
      let Some((expected_cv, start_chunk, count, is_root)) = self.stack.pop()
      else {
        return Err(IxGitError::B2m16VerificationFailed {
          address: self.b2m16_root,
          chunk_index: chunk_idx,
          reason: "unexpected extra chunk past declared byte_len".to_owned(),
        });
      };

      if count > 1 {
        let end = self.ob_idx.checked_add(NODE_PAIR_SIZE).ok_or_else(|| {
          IxGitError::B2m16VerificationFailed {
            address: self.b2m16_root,
            chunk_index: chunk_idx,
            reason: "outboard offset overflow".to_owned(),
          }
        })?;
        if end > self.outboard_bytes.len() {
          return Err(IxGitError::B2m16VerificationFailed {
            address: self.b2m16_root,
            chunk_index: chunk_idx,
            reason: "truncated outboard node pair".to_owned(),
          });
        }
        let left_cv: Digest64 = self.outboard_bytes
          [self.ob_idx..self.ob_idx + 64]
          .try_into()
          .expect("64-byte left cv");
        let right_cv: Digest64 = self.outboard_bytes
          [self.ob_idx + 64..end]
          .try_into()
          .expect("64-byte right cv");
        self.ob_idx = end;

        if hash_node(&left_cv, &right_cv, is_root) != expected_cv {
          return Err(IxGitError::B2m16VerificationFailed {
            address: self.b2m16_root,
            chunk_index: chunk_idx,
            reason: format!(
              "internal node hash mismatch at subtree start={start_chunk}, count={count}"
            ),
          });
        }
        let split = left_split(count);
        self
          .stack
          .push((right_cv, start_chunk + split, count - split, false));
        self.stack.push((left_cv, start_chunk, split, false));
      } else {
        if start_chunk != chunk_idx {
          return Err(IxGitError::B2m16VerificationFailed {
            address: self.b2m16_root,
            chunk_index: chunk_idx,
            reason: format!(
              "chunk index desync: expected {start_chunk}, got {chunk_idx}"
            ),
          });
        }
        let expected_len = chunk_len(self.byte_len, chunk_idx);
        if chunk.len() != expected_len {
          return Err(IxGitError::B2m16VerificationFailed {
            address: self.b2m16_root,
            chunk_index: chunk_idx,
            reason: format!(
              "chunk length mismatch: expected {expected_len}, got {}",
              chunk.len()
            ),
          });
        }
        if hash_leaf(chunk, chunk_idx, is_root) != expected_cv {
          return Err(IxGitError::B2m16VerificationFailed {
            address: self.b2m16_root,
            chunk_index: chunk_idx,
            reason: "16 KiB leaf B2M16 hash mismatch".to_owned(),
          });
        }
        self.next_chunk += 1;
        return Ok(());
      }
    }
  }

  /// Ensures all chunks and all outboard bytes were consumed with zero trailers.
  pub fn finish(self) -> Result<()> {
    if !self.stack.is_empty() {
      return Err(IxGitError::B2m16VerificationFailed {
        address: self.b2m16_root,
        chunk_index: self.next_chunk,
        reason: "stream ended before all B2M16 chunks were verified".to_owned(),
      });
    }
    if self.ob_idx != self.outboard_bytes.len() {
      return Err(IxGitError::B2m16VerificationFailed {
        address: self.b2m16_root,
        chunk_index: self.next_chunk,
        reason: format!(
          "trailing outboard bytes: consumed {} of {}",
          self.ob_idx,
          self.outboard_bytes.len()
        ),
      });
    }
    Ok(())
  }
}

/// Convenience wrapper verifying an entire slice against `(root, outboard)` via `ix_common::b2m16`.
pub fn verify_whole(
  expected_root: &Address,
  outboard: &[u8],
  bytes: &[u8],
) -> Result<()> {
  b2m16::verify_with_outboard(expected_root.as_bytes(), outboard, bytes, None)
    .map_err(|e| IxGitError::B2m16VerificationFailed {
      address: *expected_root,
      chunk_index: 0,
      reason: e.to_string(),
    })
}
