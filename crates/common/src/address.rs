//! Content-addressed identifiers for Ix objects.
//!
//! - [`Address`] (alias [`AddressV1`]): the `Ix 1.0` universal 64-byte
//!   `BLAKE2b-512` `B2M16` content address (16 KiB streaming Merkle tree,
//!   1 compression for inputs `<= 16 KiB`, `E9 08` outboard verification
//!   for larger blobs).
//! - [`AddressV05`]: the legacy `v0.5` 32-byte BLAKE3 digest kept strictly for
//!   read-only `v0.5` archive reading and `v0.5 → v0.6` migration.

use core::array::TryFromSliceError;
use core::fmt;
use std::cmp::{Ordering, PartialOrd};
use std::hash::{Hash as StdHash, Hasher};

use blake3::Hash;

use crate::b2m16::{self, B2m16Error};
use crate::domain::Digest64;

/// Alias for the universal 64-byte `Ix 1.0` `B2M16` content address.
pub type AddressV1 = Address;

/// A 64-byte `Ix 1.0` `BLAKE2b-512` `B2M16` content address.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Address {
  hash: Digest64,
}

impl Address {
  /// Raw digest width in bytes (`BLAKE2b-512` / `B2M16`).
  pub const SIZE: usize = 64;
  /// Lowercase hexadecimal string length.
  pub const HEX_LEN: usize = 128;
  /// Fixed 64-byte zero sentinel (e.g. canonical Merkle odd-level padding).
  pub const ZERO: Self = Self { hash: [0u8; 64] };

  /// All sixteen little-endian u32 limbs, widened without reduction for
  /// the Goldilocks public input and digest-keyed advice channels.
  #[inline]
  pub fn packed_words(&self) -> [u64; 16] {
    let words = self.as_bytes().as_chunks::<4>().0;
    std::array::from_fn(|i| u64::from(u32::from_le_bytes(words[i])))
  }

  /// Wraps an existing 64-byte `BLAKE2b-512` / `B2M16` digest.
  #[inline]
  pub const fn from_bytes(hash: Digest64) -> Self {
    Self { hash }
  }

  /// Constructs an address from a 64-byte slice.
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

  /// Constructs an address from a 128-character ASCII hexadecimal string.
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

  /// Flattens a slice of addresses into a `[u8; 64 * N]` byte blob.
  pub fn pack(addrs: &[Self]) -> Vec<u8> {
    let mut out = Vec::with_capacity(addrs.len() * Self::SIZE);
    for a in addrs {
      out.extend_from_slice(&a.hash);
    }
    out
  }

  /// Iterates addresses out of a flat `[u8; 64 * N]` blob; drops short tails.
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
      return Err("Address::unpack_exact: trailing bytes (not multiple of 64)");
    }
    Ok(chunks.iter().map(|c| Self::from_bytes(*c)).collect())
  }
}

impl fmt::Debug for Address {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    write!(f, "Address({})", self.hex())
  }
}

impl fmt::Display for Address {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(&self.hex())
  }
}

impl Ord for Address {
  fn cmp(&self, other: &Self) -> Ordering {
    self.hash.cmp(&other.hash)
  }
}

impl PartialOrd for Address {
  fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
    Some(self.cmp(other))
  }
}

impl StdHash for Address {
  fn hash<H: Hasher>(&self, state: &mut H) {
    self.hash.hash(state);
  }
}

impl From<Digest64> for Address {
  #[inline]
  fn from(hash: Digest64) -> Self {
    Self { hash }
  }
}

impl From<Address> for Digest64 {
  #[inline]
  fn from(addr: Address) -> Self {
    addr.hash
  }
}

impl TryFrom<&[u8]> for Address {
  type Error = TryFromSliceError;

  #[inline]
  fn try_from(value: &[u8]) -> Result<Self, Self::Error> {
    Self::from_slice(value)
  }
}

/// A legacy `v0.5` 32-byte BLAKE3 content address, strictly for read-only
/// `v0.5` archive reading and `v0.5 → v0.6` migration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AddressV05 {
  hash: Hash,
}

impl AddressV05 {
  /// Raw digest width in bytes (`BLAKE3-256`).
  pub const SIZE: usize = 32;
  /// Lowercase hexadecimal string length.
  pub const HEX_LEN: usize = 64;

  /// Fixed 32-byte zero sentinel for legacy `v0.5` Merkle trees.
  #[inline]
  pub fn zero() -> Self {
    Self { hash: Hash::from([0u8; 32]) }
  }

  /// Constructs a legacy `v0.5` address from a 32-byte slice.
  pub fn from_slice(input: &[u8]) -> Result<Self, TryFromSliceError> {
    Ok(AddressV05 { hash: Hash::from_slice(input)? })
  }

  /// Wraps an existing BLAKE3 hash as a legacy `v0.5` address.
  pub fn from_blake3_hash(hash: Hash) -> Self {
    AddressV05 { hash }
  }

  /// Hashes arbitrary bytes with BLAKE3 and returns the resulting `v0.5` address.
  pub fn hash(input: &[u8]) -> Self {
    AddressV05 { hash: blake3::hash(input) }
  }

  /// Returns the legacy `v0.5` address as a 64-character lowercase hex string.
  pub fn hex(&self) -> String {
    self.hash.to_hex().as_str().to_owned()
  }

  /// Returns the raw 32-byte BLAKE3 digest.
  pub fn as_bytes(&self) -> &[u8; 32] {
    self.hash.as_bytes()
  }

  /// Flatten a slice of `v0.5` addresses into a `[u8; 32 * N]` byte blob.
  pub fn pack(addrs: &[AddressV05]) -> Vec<u8> {
    let mut out = Vec::with_capacity(addrs.len() * 32);
    for a in addrs {
      out.extend_from_slice(a.as_bytes());
    }
    out
  }

  /// Iterate `v0.5` addresses out of a flat `[u8; 32 * N]` byte blob.
  pub fn unpack(bytes: &[u8]) -> impl Iterator<Item = AddressV05> + '_ {
    bytes
      .as_chunks::<32>()
      .0
      .iter()
      .map(|c| AddressV05::from_slice(c).expect("malformed v0.5 address chunk"))
  }

  /// Constructs a `v0.5` address from a 64-character ASCII hexadecimal string.
  pub fn from_hex(hex: &str) -> Option<Self> {
    if hex.len() != 64 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
      return None;
    }
    let mut bytes = [0u8; 32];
    for (i, slot) in bytes.iter_mut().enumerate() {
      *slot = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).ok()?;
    }
    Some(AddressV05 { hash: Hash::from(bytes) })
  }
}

impl fmt::Display for AddressV05 {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(&self.hex())
  }
}

impl Ord for AddressV05 {
  fn cmp(&self, other: &AddressV05) -> Ordering {
    self.as_bytes().cmp(other.as_bytes())
  }
}

impl PartialOrd for AddressV05 {
  fn partial_cmp(&self, other: &AddressV05) -> Option<Ordering> {
    Some(self.cmp(other))
  }
}

impl StdHash for AddressV05 {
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
      let mut bytes = [0u8; 64];
      for b in &mut bytes {
        *b = u8::arbitrary(g);
      }
      Address::from_bytes(bytes)
    }
  }

  impl Arbitrary for AddressV05 {
    fn arbitrary(g: &mut Gen) -> Self {
      let mut bytes = [0u8; 32];
      for b in &mut bytes {
        *b = u8::arbitrary(g);
      }
      AddressV05::from_slice(&bytes).unwrap()
    }
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn address_v1_b2m16_hex_pack_and_rejects() {
    let bytes: [u8; 64] = core::array::from_fn(|i| u8::try_from(i).unwrap());
    let expected = Address::from_bytes(bytes);
    assert_eq!(Address::from_slice(&bytes).unwrap(), expected);
    assert!(Address::from_slice(&bytes[..32]).is_err());

    let lower = expected.hex();
    assert_eq!(lower.len(), 128);
    assert_eq!(Address::from_hex(&lower), Some(expected));
    assert_eq!(Address::from_hex(&lower.to_ascii_uppercase()), Some(expected));

    let mixed: String = lower
      .char_indices()
      .map(|(i, c)| if i % 3 == 0 { c.to_ascii_uppercase() } else { c })
      .collect();
    assert_eq!(Address::from_hex(&mixed), Some(expected));

    assert_eq!(Address::from_hex(&"0".repeat(64)), None);
    assert_eq!(Address::from_hex(&"0".repeat(127)), None);
    assert_eq!(Address::from_hex(&"0".repeat(129)), None);
    assert_eq!(Address::from_hex(&format!("+f{}", "0".repeat(126))), None);
    assert_eq!(Address::from_hex(&"é".repeat(64)), None);
    assert_eq!(Address::from_hex(&"🦀".repeat(32)), None);

    // Pack / unpack_exact round-trip and trailing-byte rejection.
    let a1 = Address::hash(b"alpha");
    let a2 = Address::hash(&vec![0x5Au8; 20_000]);
    let packed = Address::pack(&[a1, a2]);
    assert_eq!(packed.len(), 128);
    assert_eq!(Address::unpack_exact(&packed), Ok(vec![a1, a2]));
    let mut bad_packed = packed.clone();
    bad_packed.push(0x00);
    assert!(Address::unpack_exact(&bad_packed).is_err());

    // B2M16 outboard verification on > 16 KiB payload.
    let big: Vec<u8> = (0..40_000usize).map(|i| u8::try_from(i & 0xFF).unwrap()).collect();
    let (root, ob) = Address::hash_and_outboard(&big);
    assert_eq!(root, Address::hash(&big));
    assert!(root.verify_with_outboard(&ob, &big, Some(crate::version::IxVersion::MINOR_CURRENT)).is_ok());
    let mut flipped = big.clone();
    flipped[16_384] ^= 0x01;
    assert!(root.verify_with_outboard(&ob, &flipped, Some(crate::version::IxVersion::MINOR_CURRENT)).is_err());
  }

  #[test]
  fn address_v05_from_hex_accepts_and_rejects() {
    let bytes: [u8; 32] = core::array::from_fn(|i| u8::try_from(i).unwrap());
    let expected = AddressV05::from_slice(&bytes).unwrap();
    let lower = expected.hex();
    assert_eq!(lower.len(), 64);
    assert_eq!(AddressV05::from_hex(&lower), Some(expected));
    assert_eq!(AddressV05::from_hex(&lower.to_ascii_uppercase()), Some(expected));

    assert_eq!(AddressV05::from_hex(""), None);
    assert_eq!(AddressV05::from_hex(&"0".repeat(63)), None);
    assert_eq!(AddressV05::from_hex(&"0".repeat(65)), None);
    assert_eq!(AddressV05::from_hex(&format!("+f{}", "0".repeat(62))), None);
    assert_eq!(AddressV05::from_hex(&"é".repeat(32)), None);
    assert_eq!(AddressV05::from_hex(&format!("a{}b", "é".repeat(31))), None);
    assert_eq!(AddressV05::from_hex(&"🦀".repeat(16)), None);
    assert_eq!(AddressV05::from_hex(&format!("0x{}", "0".repeat(62))), None);
    assert_eq!(AddressV05::from_hex(&format!("-1{}", "0".repeat(62))), None);
    assert_eq!(AddressV05::from_hex(&format!("0g{}", "0".repeat(62))), None);
    assert_eq!(AddressV05::from_hex(&format!(" 0{}", "0".repeat(62))), None);
  }
}
