//! Content-addressed identifiers based on Blake3 hashing.
//!
//! [`Address`] wraps a 32-byte Blake3 digest and is used throughout the Ix
//! pipeline to uniquely identify constants, blobs, and other data.

use blake3::Hash;
use core::array::TryFromSliceError;
use std::cmp::{Ordering, PartialOrd};
use std::hash::{Hash as StdHash, Hasher};

/// A 32-byte Blake3 content address.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Address {
  hash: Hash,
}

impl Address {
  /// Constructs an address from a 32-byte slice.
  pub fn from_slice(input: &[u8]) -> Result<Self, TryFromSliceError> {
    Ok(Address { hash: Hash::from_slice(input)? })
  }
  /// Wraps an existing Blake3 hash as an address.
  pub fn from_blake3_hash(hash: Hash) -> Self {
    Address { hash }
  }
  /// Hashes arbitrary bytes with Blake3 and returns the resulting address.
  pub fn hash(input: &[u8]) -> Self {
    Address { hash: blake3::hash(input) }
  }
  /// Returns the address as a lowercase hexadecimal string.
  pub fn hex(&self) -> String {
    self.hash.to_hex().as_str().to_owned()
  }
  /// Returns the raw 32-byte digest.
  pub fn as_bytes(&self) -> &[u8; 32] {
    self.hash.as_bytes()
  }

  /// Flatten a slice of addresses into a `[u8; 32 * N]` byte blob.
  pub fn pack(addrs: &[Address]) -> Vec<u8> {
    let mut out = Vec::with_capacity(addrs.len() * 32);
    for a in addrs {
      out.extend_from_slice(a.as_bytes());
    }
    out
  }

  /// Iterate addresses out of a flat `[u8; 32 * N]` byte blob. Trailing
  /// bytes shorter than 32 are silently dropped.
  pub fn unpack(bytes: &[u8]) -> impl Iterator<Item = Address> + '_ {
    bytes
      .as_chunks::<32>()
      .0
      .iter()
      .map(|c| Address::from_slice(c).expect("malformed address chunk"))
  }

  /// Constructs an address from a 64-character ASCII hexadecimal string.
  pub fn from_hex(hex: &str) -> Option<Self> {
    if hex.len() != 64 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
      return None;
    }
    let mut bytes = [0u8; 32];
    for (i, slot) in bytes.iter_mut().enumerate() {
      *slot = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).ok()?;
    }
    Some(Address { hash: Hash::from(bytes) })
  }
}

impl Ord for Address {
  fn cmp(&self, other: &Address) -> Ordering {
    self.as_bytes().cmp(other.as_bytes())
  }
}

impl PartialOrd for Address {
  fn partial_cmp(&self, other: &Address) -> Option<Ordering> {
    Some(self.cmp(other))
  }
}
impl StdHash for Address {
  fn hash<H: Hasher>(&self, state: &mut H) {
    self.as_bytes().hash(state);
  }
}

#[cfg(any(test, feature = "quickcheck"))]
pub mod arbitrary {
  use super::*;
  use quickcheck::{Arbitrary, Gen};

  impl Arbitrary for Address {
    fn arbitrary(g: &mut Gen) -> Self {
      let mut bytes = [0u8; 32];
      for b in &mut bytes {
        *b = u8::arbitrary(g);
      }
      Address::from_slice(&bytes).unwrap()
    }
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn from_hex_accepts_valid_hex() {
    let bytes: [u8; 32] = core::array::from_fn(|i| u8::try_from(i).unwrap());
    let expected = Address::from_slice(&bytes).unwrap();
    let lower = expected.hex();
    assert_eq!(lower.len(), 64);
    assert_eq!(Address::from_hex(&lower), Some(expected.clone()));

    let upper = lower.to_ascii_uppercase();
    assert_eq!(Address::from_hex(&upper), Some(expected.clone()));

    let mixed: String = lower
      .char_indices()
      .map(|(i, c)| if i % 3 == 0 { c.to_ascii_uppercase() } else { c })
      .collect();
    assert_eq!(Address::from_hex(&mixed), Some(expected));
  }

  #[test]
  fn from_hex_rejects_plus_sign() {
    let leading = format!("+f{}", "0".repeat(62));
    assert_eq!(leading.len(), 64);
    assert_eq!(Address::from_hex(&leading), None);

    let middle = format!("00+1{}", "0".repeat(60));
    assert_eq!(middle.len(), 64);
    assert_eq!(Address::from_hex(&middle), None);

    let repeated = "+0".repeat(32);
    assert_eq!(repeated.len(), 64);
    assert_eq!(Address::from_hex(&repeated), None);
  }

  #[test]
  fn from_hex_rejects_non_ascii_64_byte_utf8_without_panicking() {
    // 32 two-byte characters = 64 bytes (even char boundaries).
    let two_byte_aligned = "é".repeat(32);
    assert_eq!(two_byte_aligned.len(), 64);
    assert_eq!(Address::from_hex(&two_byte_aligned), None);

    // 1 + 62 + 1 = 64 bytes (byte offset 2 splits inside a multi-byte char).
    let two_byte_unaligned = format!("a{}b", "é".repeat(31));
    assert_eq!(two_byte_unaligned.len(), 64);
    assert_eq!(Address::from_hex(&two_byte_unaligned), None);

    // 16 four-byte characters = 64 bytes (byte offset 2 splits inside a char).
    let four_byte = "🦀".repeat(16);
    assert_eq!(four_byte.len(), 64);
    assert_eq!(Address::from_hex(&four_byte), None);
  }

  #[test]
  fn from_hex_rejects_wrong_length_and_invalid_hex() {
    assert_eq!(Address::from_hex(""), None);
    assert_eq!(Address::from_hex(&"0".repeat(63)), None);
    assert_eq!(Address::from_hex(&"0".repeat(65)), None);
    assert_eq!(Address::from_hex(&format!("0x{}", "0".repeat(64))), None);
    assert_eq!(Address::from_hex(&format!("0x{}", "0".repeat(62))), None);
    assert_eq!(Address::from_hex(&format!("-1{}", "0".repeat(62))), None);
    assert_eq!(Address::from_hex(&format!("0g{}", "0".repeat(62))), None);
    assert_eq!(Address::from_hex(&format!(" 0{}", "0".repeat(62))), None);
  }
}
