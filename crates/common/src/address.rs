//! Content-addressed identifiers for Ix objects.
//!
//! - [`AddressV1`]: the `Ix 1.0` universal 64-byte `BLAKE2b-512` `B2M16`
//!   content address (16 KiB streaming Merkle tree, 1 compression for inputs
//!   `<= 16 KiB`, `E9 08` outboard verification for larger blobs).
//! - [`Address`] (alias [`AddressV05`]): the legacy `v0.5` 32-byte digest kept
//!   strictly for read-only archive reading, migration, and verification until
//!   Wave-3 removes all remaining `v0.5` callers.

use core::array::TryFromSliceError;
use core::fmt;
use std::cmp::{Ordering, PartialOrd};
use std::hash::{Hash as StdHash, Hasher};

use blake3::Hash;

use crate::b2m16::{self, B2m16Error};
use crate::domain::Digest64;

/// A legacy `v0.5` 32-byte content address (read-only archive / migration compat).
pub type AddressV05 = Address;

/// A 64-byte `Ix 1.0` `BLAKE2b-512` `B2M16` content address.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct AddressV1 {
  hash: Digest64,
}

impl AddressV1 {
  /// Raw digest width in bytes (`BLAKE2b-512`).
  pub const SIZE: usize = 64;
  /// Lowercase hexadecimal string length.
  pub const HEX_LEN: usize = 128;
  /// Fixed 64-byte zero sentinel (e.g. canonical Merkle odd-level padding).
  pub const ZERO: Self = Self { hash: [0u8; 64] };

  /// Wraps an existing 64-byte `BLAKE2b-512` / `B2M16` digest.
  #[inline]
  pub const fn from_bytes(hash: Digest64) -> Self {
    Self { hash }
  }

  /// Constructs a `v1.0` address from a 64-byte slice.
  #[inline]
  pub fn from_slice(input: &[u8]) -> Result<Self, TryFromSliceError> {
    let hash: Digest64 = input.try_into()?;
    Ok(Self { hash })
  }

  /// Computes the universal `B2M16` content address of `input`.
  #[inline]
  pub fn hash(input: &[u8]) -> Self {
    Self { hash: b2m16::root(input) }
  }

  /// Computes both the `B2M16` root address and its pre-order `E9 08` outboard.
  #[inline]
  pub fn hash_and_outboard(input: &[u8]) -> (Self, Vec<u8>) {
    let (root, outboard) = b2m16::hash_and_outboard(input);
    (Self { hash: root }, outboard)
  }

  /// Verifies `bytes` chunk-by-chunk against `self` and an `E9 08` `outboard`.
  #[inline]
  pub fn verify_with_outboard(
    &self,
    outboard: &[u8],
    bytes: &[u8],
    max_minor: Option<u8>,
  ) -> Result<(), B2m16Error> {
    b2m16::verify_with_outboard(&self.hash, outboard, bytes, max_minor)
  }

  /// Returns the raw 64-byte digest.
  #[inline]
  pub const fn as_bytes(&self) -> &Digest64 {
    &self.hash
  }

  /// Consumes `self` and returns the raw 64-byte array.
  #[inline]
  pub const fn to_bytes(self) -> Digest64 {
    self.hash
  }

  /// Returns the address as a lowercase 128-character hexadecimal string.
  pub fn hex(&self) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(Self::HEX_LEN);
    for &b in &self.hash {
      out.push(HEX[(b >> 4) as usize] as char);
      out.push(HEX[(b & 0x0F) as usize] as char);
    }
    out
  }

  /// Constructs a `v1.0` address from a 128-character ASCII hexadecimal string.
  pub fn from_hex(hex: &str) -> Option<Self> {
    if hex.len() != Self::HEX_LEN || !hex.bytes().all(|b| b.is_ascii_hexdigit())
    {
      return None;
    }
    let mut bytes = [0u8; Self::SIZE];
    for (i, slot) in bytes.iter_mut().enumerate() {
      *slot = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).ok()?;
    }
    Some(Self { hash: bytes })
  }

  /// Flattens a slice of `v1.0` addresses into a `[u8; 64 * N]` byte blob.
  pub fn pack(addrs: &[Self]) -> Vec<u8> {
    let mut out = Vec::with_capacity(addrs.len() * Self::SIZE);
    for a in addrs {
      out.extend_from_slice(&a.hash);
    }
    out
  }

  /// Iterates `v1.0` addresses out of a flat `[u8; 64 * N]` blob; drops short tails.
  pub fn unpack(bytes: &[u8]) -> impl Iterator<Item = Self> + '_ {
    bytes
      .as_chunks::<64>()
      .0
      .iter()
      .map(|c| Self::from_bytes(*c))
  }

  /// Strictly unpacks `[u8; 64 * N]`, failing closed on any trailing bytes.
  pub fn unpack_exact(bytes: &[u8]) -> Result<Vec<Self>, &'static str> {
    let (chunks, rem) = bytes.as_chunks::<64>();
    if !rem.is_empty() {
      return Err("AddressV1::unpack_exact: trailing bytes (not multiple of 64)");
    }
    Ok(chunks.iter().map(|c| Self::from_bytes(*c)).collect())
  }
}

impl fmt::Debug for AddressV1 {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    write!(f, "AddressV1({})", self.hex())
  }
}

impl fmt::Display for AddressV1 {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(&self.hex())
  }
}

impl Ord for AddressV1 {
  fn cmp(&self, other: &Self) -> Ordering {
    self.hash.cmp(&other.hash)
  }
}

impl PartialOrd for AddressV1 {
  fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
    Some(self.cmp(other))
  }
}

impl StdHash for AddressV1 {
  fn hash<H: Hasher>(&self, state: &mut H) {
    self.hash.hash(state);
  }
}

impl From<Digest64> for AddressV1 {
  #[inline]
  fn from(hash: Digest64) -> Self {
    Self { hash }
  }
}

impl From<AddressV1> for Digest64 {
  #[inline]
  fn from(addr: AddressV1) -> Self {
    addr.hash
  }
}

impl TryFrom<&[u8]> for AddressV1 {
  type Error = TryFromSliceError;

  #[inline]
  fn try_from(value: &[u8]) -> Result<Self, Self::Error> {
    Self::from_slice(value)
  }
}

/// A legacy `v0.5` 32-byte Blake3 content address.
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

  impl Arbitrary for AddressV1 {
    fn arbitrary(g: &mut Gen) -> Self {
      let mut bytes = [0u8; 64];
      for b in &mut bytes {
        *b = u8::arbitrary(g);
      }
      AddressV1::from_bytes(bytes)
    }
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn address_v1_b2m16_hex_pack_and_rejects() {
    let bytes: [u8; 64] = core::array::from_fn(|i| u8::try_from(i).unwrap());
    let expected = AddressV1::from_bytes(bytes);
    assert_eq!(AddressV1::from_slice(&bytes).unwrap(), expected);
    assert!(AddressV1::from_slice(&bytes[..32]).is_err());

    let lower = expected.hex();
    assert_eq!(lower.len(), 128);
    assert_eq!(AddressV1::from_hex(&lower), Some(expected));
    assert_eq!(AddressV1::from_hex(&lower.to_ascii_uppercase()), Some(expected));

    assert_eq!(AddressV1::from_hex(&"0".repeat(64)), None);
    assert_eq!(AddressV1::from_hex(&"0".repeat(127)), None);
    assert_eq!(AddressV1::from_hex(&"0".repeat(129)), None);
    assert_eq!(AddressV1::from_hex(&format!("+f{}", "0".repeat(126))), None);
    assert_eq!(AddressV1::from_hex(&"é".repeat(64)), None);

    // Pack / unpack_exact round-trip and trailing-byte rejection.
    let a1 = AddressV1::hash(b"alpha");
    let a2 = AddressV1::hash(&vec![0x5Au8; 20_000]);
    let packed = AddressV1::pack(&[a1, a2]);
    assert_eq!(packed.len(), 128);
    assert_eq!(AddressV1::unpack_exact(&packed), Ok(vec![a1, a2]));
    let mut bad_packed = packed.clone();
    bad_packed.push(0x00);
    assert!(AddressV1::unpack_exact(&bad_packed).is_err());

    // B2M16 outboard verification on > 16 KiB payload.
    let big: Vec<u8> = (0..40_000usize).map(|i| u8::try_from(i & 0xFF).unwrap()).collect();
    let (root, ob) = AddressV1::hash_and_outboard(&big);
    assert_eq!(root, AddressV1::hash(&big));
    assert!(root.verify_with_outboard(&ob, &big, Some(crate::version::IxVersion::MINOR_CURRENT)).is_ok());
    let mut flipped = big.clone();
    flipped[16_384] ^= 0x01;
    assert!(root.verify_with_outboard(&ob, &flipped, Some(crate::version::IxVersion::MINOR_CURRENT)).is_err());
  }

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
