//! Universal `Ix 1.0` content address: `B2M16` (`BLAKE2b-512` 16 KiB streaming
//! Merkle tree) and pre-order `E9 08` outboard generation & chunk-by-chunk
//! verification.
//!
//! Mirrors `Ix/Address/B2M16.lean` bit-for-bit:
//! - `CHUNK_SIZE = 16,384` bytes; `N = max(1, ceil(L / 16384))`.
//! - `left_split(N) = 2 ^ floor(log2(N - 1))` for `N >= 2`.
//! - `N = 1` (`L <= 16,384`): single `IxB2mLeaf` compression with `is_root = 1`.
//! - `IxB2mLeaf` `salt[0..16]`: `idx_u64_le || len_u32_le || is_root_u32_le`.
//! - `IxB2mNode` `salt[0..16]`: `is_root_u32_le || 0u96`.
//! - Outboard (`E9 08`):
//!   `[0xE9, 0x08, major, minor] || byte_len:u64_le || (N - 1) * (left_cv[64] || right_cv[64])`.

use core::fmt;
use std::io::Read;

use crate::domain::{Digest64, DomainTag};
use crate::version::{IxVersion, VersionError};

/// Leaf chunk size in bytes (16 KiB).
pub const CHUNK_SIZE: usize = 16_384;
/// Tag prefix for `B2M16` pre-order outboard (`TagRegistry::B2m16Outboard`).
pub const OUTBOARD_TAG: [u8; 2] = [0xE9, 0x08];
/// Fixed header size: `[0xE9, 0x08, major, minor] || byte_len:u64_le`.
pub const OUTBOARD_HEADER_SIZE: usize = 12;
/// Byte size of one `(left_cv[64], right_cv[64])` internal node pair.
pub const NODE_PAIR_SIZE: usize = 128;

/// Structured fail-closed error for `B2M16` outboard & chunk verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum B2m16Error {
  /// Outboard shorter than the 12-byte header or missing node pairs.
  OutboardTruncated { needed: usize, actual: usize },
  /// Tag prefix is not `[0xE9, 0x08]`.
  WrongTag([u8; 2]),
  /// Version check failed (`0xFF.*` dev, unsupported major, or `0.x`/future minor mismatch).
  Version(VersionError),
  /// Outboard byte size does not match `12 + (chunk_count(byte_len) - 1) * 128`.
  OutboardLengthMismatch { expected: usize, actual: usize },
  /// Outboard had unconsumed trailing bytes.
  OutboardTrailingBytes { consumed: usize, total: usize },
  /// Declared `byte_len` does not match actual data length.
  DataLengthMismatch { expected: u64, actual: u64 },
  /// A leaf chunk did not match its expected length.
  ChunkLengthMismatch {
    chunk_idx: u64,
    expected: usize,
    actual: usize,
  },
  /// Internal node pair hash did not match its expected parent chaining value.
  NodeHashMismatch { chunk_start: u64, count: u64 },
  /// Leaf chunk hash did not match its expected chaining value.
  LeafHashMismatch { chunk_idx: u64 },
  /// Input length or chunk count exceeds supported `usize` bounds.
  LengthOverflow(u64),
  /// Underlying stream I/O error.
  Io(String),
}

impl fmt::Display for B2m16Error {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::OutboardTruncated { needed, actual } => {
        write!(f, "B2M16: outboard truncated (need {needed}, got {actual})")
      },
      Self::WrongTag(t) => {
        write!(f, "B2M16: wrong outboard tag [{:#04x}, {:#04x}]", t[0], t[1])
      },
      Self::Version(e) => write!(f, "B2M16: {e}"),
      Self::OutboardLengthMismatch { expected, actual } => write!(
        f,
        "B2M16: outboard length mismatch (expected {expected}, got {actual})"
      ),
      Self::OutboardTrailingBytes { consumed, total } => write!(
        f,
        "B2M16: trailing outboard bytes (consumed {consumed} of {total})"
      ),
      Self::DataLengthMismatch { expected, actual } => write!(
        f,
        "B2M16: data length mismatch (expected {expected}, got {actual})"
      ),
      Self::ChunkLengthMismatch { chunk_idx, expected, actual } => write!(
        f,
        "B2M16: chunk {chunk_idx} length mismatch (expected {expected}, got {actual})"
      ),
      Self::NodeHashMismatch { chunk_start, count } => write!(
        f,
        "B2M16: node hash mismatch at start={chunk_start}, count={count}"
      ),
      Self::LeafHashMismatch { chunk_idx } => {
        write!(f, "B2M16: leaf hash mismatch at chunk {chunk_idx}")
      },
      Self::LengthOverflow(len) => write!(f, "B2M16: length overflow {len}"),
      Self::Io(msg) => write!(f, "B2M16: I/O error: {msg}"),
    }
  }
}

impl std::error::Error for B2m16Error {}

/// Number of 16 KiB leaf chunks for `byte_len` (`>= 1`, even when `byte_len == 0`).
#[inline]
pub const fn chunk_count(byte_len: u64) -> u64 {
  if byte_len == 0 {
    1
  } else {
    let cs = CHUNK_SIZE as u64;
    (byte_len - 1) / cs + 1
  }
}

/// Expected byte length of chunk `idx` within a message of length `byte_len`.
#[inline]
pub fn chunk_len(byte_len: u64, idx: u64) -> usize {
  if byte_len == 0 {
    return 0;
  }
  let cs = CHUNK_SIZE as u64;
  let Some(start) = idx.checked_mul(cs) else {
    return 0;
  };
  if start >= byte_len {
    0
  } else {
    let rem = byte_len - start;
    usize::try_from(rem.min(cs)).expect("min(rem, CHUNK_SIZE) fits usize")
  }
}

/// Largest power of 2 strictly less than `n` (`n >= 2`).
#[inline]
pub const fn left_split(n: u64) -> u64 {
  if n <= 1 { 0 } else { 1u64 << (63 - (n - 1).leading_zeros()) }
}

/// Expected byte size of the `E9 08` outboard for a message of length `byte_len`.
pub fn expected_outboard_size(byte_len: u64) -> Result<usize, B2m16Error> {
  let pairs = chunk_count(byte_len) - 1;
  let pair_bytes = pairs
    .checked_mul(NODE_PAIR_SIZE as u64)
    .ok_or(B2m16Error::LengthOverflow(byte_len))?;
  let total = (OUTBOARD_HEADER_SIZE as u64)
    .checked_add(pair_bytes)
    .ok_or(B2m16Error::LengthOverflow(byte_len))?;
  usize::try_from(total).map_or(Err(B2m16Error::LengthOverflow(byte_len)), Ok)
}

/// Build the 16-byte `IxB2mLeaf` salt: `idx_u64_le || len_u32_le || is_root_u32_le`.
#[inline]
pub fn leaf_salt(idx: u64, len: u32, is_root: bool) -> [u8; 16] {
  let mut salt = [0u8; 16];
  salt[0..8].copy_from_slice(&idx.to_le_bytes());
  salt[8..12].copy_from_slice(&len.to_le_bytes());
  salt[12..16].copy_from_slice(&u32::from(is_root).to_le_bytes());
  salt
}

/// Build the 16-byte `IxB2mNode` salt: `is_root_u32_le || 0u96`.
#[inline]
pub fn node_salt(is_root: bool) -> [u8; 16] {
  let mut salt = [0u8; 16];
  salt[0..4].copy_from_slice(&u32::from(is_root).to_le_bytes());
  salt
}

/// Hash a single `B2M16` leaf chunk (`chunk.len() <= CHUNK_SIZE`).
#[inline]
pub fn hash_leaf(chunk: &[u8], idx: u64, is_root: bool) -> Digest64 {
  let len = u32::try_from(chunk.len()).expect("B2M16 chunk fits u32");
  let salt = leaf_salt(idx, len, is_root);
  DomainTag::IxB2mLeaf.hash_bytes_with_salt(&salt, chunk)
}

/// Compress two 64-byte child digests into one `B2M16` parent node (1 compression).
#[inline]
pub fn hash_node(left: &Digest64, right: &Digest64, is_root: bool) -> Digest64 {
  let salt = node_salt(is_root);
  DomainTag::IxB2mNode.compress_pair_with_salt(&salt, left, right)
}

fn hash_subtree(
  bytes: &[u8],
  start_chunk: u64,
  count: u64,
  is_root: bool,
  outboard: &mut Vec<u8>,
) -> Digest64 {
  if count <= 1 {
    let start = usize::try_from(start_chunk * (CHUNK_SIZE as u64))
      .expect("chunk offset fits usize");
    let len = chunk_len(bytes.len() as u64, start_chunk);
    return hash_leaf(&bytes[start..start + len], start_chunk, is_root);
  }
  let split = left_split(count);
  let pair_offset = outboard.len();
  outboard.resize(pair_offset + NODE_PAIR_SIZE, 0u8);
  let left_cv = hash_subtree(bytes, start_chunk, split, false, outboard);
  let right_cv =
    hash_subtree(bytes, start_chunk + split, count - split, false, outboard);
  outboard[pair_offset..pair_offset + 64].copy_from_slice(&left_cv);
  outboard[pair_offset + 64..pair_offset + NODE_PAIR_SIZE]
    .copy_from_slice(&right_cv);
  hash_node(&left_cv, &right_cv, is_root)
}

/// Compute the 64-byte `B2M16` root and pre-order `E9 08` outboard with explicit `ver`.
pub fn hash_and_outboard_with_version(
  bytes: &[u8],
  ver: IxVersion,
) -> (Digest64, Vec<u8>) {
  let byte_len = bytes.len() as u64;
  let n = chunk_count(byte_len);
  let ob_cap =
    expected_outboard_size(byte_len).expect("in-memory slice fits outboard");
  let mut outboard = Vec::with_capacity(ob_cap);
  outboard.extend_from_slice(&OUTBOARD_TAG);
  outboard.extend_from_slice(&ver.to_bytes());
  outboard.extend_from_slice(&byte_len.to_le_bytes());
  let root = hash_subtree(bytes, 0, n, true, &mut outboard);
  debug_assert_eq!(outboard.len(), ob_cap);
  (root, outboard)
}

/// Compute the 64-byte `B2M16` root and pre-order `E9 08` outboard (`IxVersion::CURRENT`).
pub fn hash_and_outboard(bytes: &[u8]) -> (Digest64, Vec<u8>) {
  hash_and_outboard_with_version(bytes, IxVersion::CURRENT)
}

/// Compute only the 64-byte `B2M16` root digest.
pub fn root(bytes: &[u8]) -> Digest64 {
  hash_and_outboard(bytes).0
}

/// Parse and validate an `E9 08` outboard header.
pub fn parse_outboard_header(
  outboard: &[u8],
  max_minor: Option<u8>,
) -> Result<(IxVersion, u64), B2m16Error> {
  if outboard.len() < OUTBOARD_HEADER_SIZE {
    return Err(B2m16Error::OutboardTruncated {
      needed: OUTBOARD_HEADER_SIZE,
      actual: outboard.len(),
    });
  }
  let tag = [outboard[0], outboard[1]];
  if tag != OUTBOARD_TAG {
    return Err(B2m16Error::WrongTag(tag));
  }
  let ver = IxVersion::read_at(outboard, 2).map_err(B2m16Error::Version)?;
  let ver = match max_minor {
    Some(m) => ver.validate_supported(m),
    None => ver.validate_production(),
  }
  .map_err(B2m16Error::Version)?;
  let len_bytes: [u8; 8] = outboard[4..12].try_into().expect("8-byte length");
  let declared_len = u64::from_le_bytes(len_bytes);
  let expected_ob = expected_outboard_size(declared_len)?;
  if outboard.len() != expected_ob {
    return Err(B2m16Error::OutboardLengthMismatch {
      expected: expected_ob,
      actual: outboard.len(),
    });
  }
  Ok((ver, declared_len))
}

fn read_exact_or_eof<R: Read>(
  reader: &mut R,
  buf: &mut [u8],
) -> Result<usize, B2m16Error> {
  let mut filled = 0usize;
  while filled < buf.len() {
    match reader.read(&mut buf[filled..]) {
      Ok(0) => break,
      Ok(n) => filled += n,
      Err(e) => return Err(B2m16Error::Io(e.to_string())),
    }
  }
  Ok(filled)
}

/// Stream-verify `reader` chunk-by-chunk against `expected_root` and `outboard`
/// using `O(log N)` stack space and rejecting trailing bytes in either input.
pub fn verify_stream<R: Read>(
  expected_root: &Digest64,
  outboard: &[u8],
  mut reader: R,
  max_minor: Option<u8>,
) -> Result<(), B2m16Error> {
  let (_, declared_len) = parse_outboard_header(outboard, max_minor)?;
  let n = chunk_count(declared_len);
  let mut ob_idx = OUTBOARD_HEADER_SIZE;
  let mut stack: Vec<(Digest64, u64, u64, bool)> = vec![(*expected_root, 0, n, true)];
  let mut chunk_buf = vec![0u8; CHUNK_SIZE];
  let mut total_read = 0u64;

  while let Some((expected_cv, start_chunk, count, is_root)) = stack.pop() {
    if count > 1 {
      let end = ob_idx
        .checked_add(NODE_PAIR_SIZE)
        .ok_or(B2m16Error::OutboardTruncated {
          needed: usize::MAX,
          actual: outboard.len(),
        })?;
      if end > outboard.len() {
        return Err(B2m16Error::OutboardTruncated {
          needed: end,
          actual: outboard.len(),
        });
      }
      let left_cv: Digest64 = outboard[ob_idx..ob_idx + 64]
        .try_into()
        .expect("64-byte left cv");
      let right_cv: Digest64 = outboard[ob_idx + 64..end]
        .try_into()
        .expect("64-byte right cv");
      ob_idx = end;
      if hash_node(&left_cv, &right_cv, is_root) != expected_cv {
        return Err(B2m16Error::NodeHashMismatch { chunk_start: start_chunk, count });
      }
      let split = left_split(count);
      // LIFO stack: push right first so left is verified next (pre-order).
      stack.push((right_cv, start_chunk + split, count - split, false));
      stack.push((left_cv, start_chunk, split, false));
    } else {
      let expected_len = chunk_len(declared_len, start_chunk);
      let got = read_exact_or_eof(&mut reader, &mut chunk_buf[..expected_len])?;
      if got != expected_len {
        return Err(B2m16Error::ChunkLengthMismatch {
          chunk_idx: start_chunk,
          expected: expected_len,
          actual: got,
        });
      }
      total_read += got as u64;
      if hash_leaf(&chunk_buf[..expected_len], start_chunk, is_root) != expected_cv {
        return Err(B2m16Error::LeafHashMismatch { chunk_idx: start_chunk });
      }
    }
  }

  // Reject any trailing bytes in data stream or outboard.
  let mut probe = [0u8; 1];
  if read_exact_or_eof(&mut reader, &mut probe)? != 0 {
    return Err(B2m16Error::DataLengthMismatch {
      expected: declared_len,
      actual: total_read.saturating_add(1),
    });
  }
  if total_read != declared_len {
    return Err(B2m16Error::DataLengthMismatch {
      expected: declared_len,
      actual: total_read,
    });
  }
  if ob_idx != outboard.len() {
    return Err(B2m16Error::OutboardTrailingBytes {
      consumed: ob_idx,
      total: outboard.len(),
    });
  }
  Ok(())
}

/// Convenience wrapper over [`verify_stream`] for an in-memory slice.
pub fn verify_with_outboard(
  expected_root: &Digest64,
  outboard: &[u8],
  bytes: &[u8],
  max_minor: Option<u8>,
) -> Result<(), B2m16Error> {
  verify_stream(expected_root, outboard, bytes, max_minor)
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn boundary_sizes_and_single_bit_flip_mutants() {
    let sizes = [0usize, 1, 16_383, 16_384, 16_385, 32_768, 65_536, 1_048_576];
    for size in sizes {
      let data: Vec<u8> = (0..size)
        .map(|i| u8::try_from((i.wrapping_mul(131).wrapping_add(17)) & 0xFF).unwrap())
        .collect();
      let (root_digest, outboard) = hash_and_outboard(&data);
      assert_eq!(
        outboard.len(),
        expected_outboard_size(size as u64).unwrap(),
        "size={size}"
      );
      verify_with_outboard(&root_digest, &outboard, &data, None)
        .unwrap_or_else(|e| panic!("verify failed for size={size}: {e}"));

      if size > 0 {
        // Flip 1 bit in first, middle, and last byte of data.
        for pos in [0, size / 2, size - 1] {
          let mut mut_data = data.clone();
          mut_data[pos] ^= 0x01;
          assert!(
            verify_with_outboard(&root_digest, &outboard, &mut_data, None)
              .is_err(),
            "accepted 1-bit data flip at size={size} pos={pos}"
          );
        }
      }
      // Flip 1 bit in outboard parent pair if present.
      if outboard.len() > OUTBOARD_HEADER_SIZE {
        for pos in [OUTBOARD_HEADER_SIZE, outboard.len() - 1] {
          let mut mut_ob = outboard.clone();
          mut_ob[pos] ^= 0x80;
          assert!(
            verify_with_outboard(&root_digest, &mut_ob, &data, None).is_err(),
            "accepted 1-bit outboard flip at size={size} pos={pos}"
          );
        }
      }
      // Trailing byte rejected.
      let mut extended_data = data.clone();
      extended_data.push(0x00);
      assert!(
        verify_with_outboard(&root_digest, &outboard, &extended_data, None)
          .is_err()
      );
      let mut extended_ob = outboard.clone();
      extended_ob.push(0x00);
      assert!(
        verify_with_outboard(&root_digest, &extended_ob, &data, None).is_err()
      );
    }
  }
}
