//! Cryptographic commitments.

#![allow(clippy::map_err_ignore)]
#![allow(clippy::needless_pass_by_value)]

use ix_common::address::{Address, AddressV1};
use ix_common::domain::DomainTag;

use super::tag::TagN;

/// TagN variant for Commitment (flag=0xE, value=1).
pub const VARIANT: u64 = 1;

/// An `Ix 1.0` cryptographic commitment over 64-byte `B2M16` addresses.
///
/// The commitment digest is a single-compression 128-byte `BLAKE2b-512` call:
/// `BLAKE2b-512(personal = "ix/comm/v1\0\0\0\0\0\0", secret[64] || payload[64])`.
/// Domain separation lives strictly in the RFC 7693 `personal` parameter block,
/// avoiding a 129-byte two-block compression spill.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CommV1 {
  /// 64-byte `B2M16` address of the blinding secret.
  pub secret: AddressV1,
  /// 64-byte `B2M16` address of the committed constant.
  pub payload: AddressV1,
}

impl CommV1 {
  /// Untagged wire size (`secret[64] || payload[64]`).
  pub const WIRE_SIZE: usize = 128;
  /// Tagged wire size (`0xE1 || secret[64] || payload[64]`).
  pub const TAGGED_WIRE_SIZE: usize = 129;

  /// Constructs a `v1.0` commitment from secret and payload addresses.
  #[inline]
  pub const fn new(secret: AddressV1, payload: AddressV1) -> Self {
    Self { secret, payload }
  }

  /// Serialize without tag header (exact 128 bytes).
  pub fn put(&self, buf: &mut Vec<u8>) {
    buf.extend_from_slice(self.secret.as_bytes());
    buf.extend_from_slice(self.payload.as_bytes());
  }

  /// Deserialize without tag header (exact 128 bytes).
  pub fn get(buf: &mut &[u8]) -> Result<Self, String> {
    if buf.len() < Self::WIRE_SIZE {
      return Err(format!(
        "CommV1::get: need {} bytes, have {}",
        Self::WIRE_SIZE,
        buf.len()
      ));
    }
    let (secret_bytes, rest) = buf.split_at(AddressV1::SIZE);
    let (payload_bytes, rest) = rest.split_at(AddressV1::SIZE);
    *buf = rest;

    let secret = AddressV1::from_slice(secret_bytes)
      .map_err(|_| "CommV1::get: invalid secret")?;
    let payload = AddressV1::from_slice(payload_bytes)
      .map_err(|_| "CommV1::get: invalid payload")?;

    Ok(Self { secret, payload })
  }

  /// Serialize with `TagN(4, 0xE, 1)` (`0xE1`) header (129 bytes).
  pub fn put_tagged(&self, buf: &mut Vec<u8>) {
    TagN::put(4, 0xE, VARIANT, buf);
    self.put(buf);
  }

  /// Deserialize with `TagN(4, 0xE, 1)` (`0xE1`) header.
  pub fn get_tagged(buf: &mut &[u8]) -> Result<Self, String> {
    let tag = TagN::get(4, buf)?;
    if tag.flag != 0xE || tag.value != VARIANT {
      return Err(format!(
        "CommV1::get_tagged: expected header {{0xE, 1}}, got {{{}, {}}}",
        tag.flag, tag.value
      ));
    }
    Self::get(buf)
  }

  /// Single-compression 128-byte `BLAKE2b-512` commitment digest with
  /// `personal = "ix/comm/v1\0\0\0\0\0\0"` (zero `0xE1` byte in the hash block).
  #[inline]
  pub fn commit(&self) -> AddressV1 {
    AddressV1::from_bytes(DomainTag::IxComm.compress_pair_with_salt(
      &[0u8; 16],
      self.secret.as_bytes(),
      self.payload.as_bytes(),
    ))
  }
}

/// A cryptographic commitment.
///
/// The commitment is computed as `blake3(TagN{0xE,1} || secret || payload)` where:
/// - `secret` is the address of a random blinding factor (stored in blobs)
/// - `payload` is the address of the committed constant
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Comm {
  /// Address of the blinding secret (in blobs map)
  pub secret: Address,
  /// Address of the committed constant
  pub payload: Address,
}

impl Comm {
  pub fn new(secret: Address, payload: Address) -> Self {
    Comm { secret, payload }
  }

  /// Serialize without tag header (for use within Env section serialization).
  pub fn put(&self, buf: &mut Vec<u8>) {
    buf.extend_from_slice(self.secret.as_bytes());
    buf.extend_from_slice(self.payload.as_bytes());
  }

  /// Deserialize without tag header (for use within Env section serialization).
  pub fn get(buf: &mut &[u8]) -> Result<Self, String> {
    if buf.len() < 128 {
      return Err(format!("Comm::get: need 128 bytes, have {}", buf.len()));
    }
    let (secret_bytes, rest) = buf.split_at(64);
    let (payload_bytes, rest) = rest.split_at(64);
    *buf = rest;

    let secret = Address::from_slice(secret_bytes)
      .map_err(|_| "Comm::get: invalid secret")?;
    let payload = Address::from_slice(payload_bytes)
      .map_err(|_| "Comm::get: invalid payload")?;

    Ok(Comm { secret, payload })
  }

  /// Serialize with TagN{0xE, 1} header.
  pub fn put_tagged(&self, buf: &mut Vec<u8>) {
    TagN::put(4, 0xE, VARIANT, buf);
    self.put(buf);
  }

  /// Deserialize with TagN{0xE, 1} header.
  pub fn get_tagged(buf: &mut &[u8]) -> Result<Self, String> {
    let tag = TagN::get(4, buf)?;
    if tag.flag != 0xE || tag.value != VARIANT {
      return Err(format!(
        "Comm::get_tagged: expected header {{0xE, 1}}, got {{{}, {}}}",
        tag.flag, tag.value
      ));
    }
    Self::get(buf)
  }

  /// Serialize with tag and compute content address: `blake3(0xE1 + secret + payload)`.
  pub fn commit(&self) -> Address {
    let mut buf = Vec::new();
    self.put_tagged(&mut buf);
    Address::hash(&buf)
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use quickcheck::Arbitrary;
  use quickcheck_macros::quickcheck;

  impl Arbitrary for Comm {
    fn arbitrary(g: &mut quickcheck::Gen) -> Self {
      Comm::new(Address::arbitrary(g), Address::arbitrary(g))
    }
  }

  fn comm_roundtrip(c: &Comm) -> bool {
    let mut buf = Vec::new();
    c.put(&mut buf);
    match Comm::get(&mut buf.as_slice()) {
      Ok(c2) => c == &c2,
      Err(_) => false,
    }
  }

  fn comm_tagged_roundtrip(c: &Comm) -> bool {
    let mut buf = Vec::new();
    c.put_tagged(&mut buf);
    match Comm::get_tagged(&mut buf.as_slice()) {
      Ok(c2) => c == &c2,
      Err(_) => false,
    }
  }

  #[quickcheck]
  fn prop_comm_roundtrip(c: Comm) -> bool {
    comm_roundtrip(&c)
  }

  #[quickcheck]
  fn prop_comm_tagged_roundtrip(c: Comm) -> bool {
    comm_tagged_roundtrip(&c)
  }

  #[test]
  fn test_comm_roundtrip() {
    let comm = Comm::new(Address::hash(b"secret"), Address::hash(b"payload"));
    assert!(comm_roundtrip(&comm));
  }

  #[test]
  fn test_comm_tagged_roundtrip() {
    let comm = Comm::new(Address::hash(b"secret"), Address::hash(b"payload"));
    assert!(comm_tagged_roundtrip(&comm));
  }

  #[test]
  fn test_comm_tagged_tag_byte() {
    let comm = Comm::new(Address::hash(b"a"), Address::hash(b"b"));
    let mut buf = Vec::new();
    comm.put_tagged(&mut buf);
    assert_eq!(buf[0], 0xE1, "Comm tagged should start with 0xE1");
  }

  #[test]
  fn test_comm_commit() {
    let comm = Comm::new(Address::hash(b"secret"), Address::hash(b"payload"));
    let addr = comm.commit();
    // Commit should be deterministic
    let addr2 = comm.commit();
    assert_eq!(addr, addr2);
  }

  #[test]
  fn test_comm_v1_single_block_128b_and_roundtrip() {
    let s = AddressV1::hash(b"secret-v1");
    let p = AddressV1::hash(b"payload-v1");
    let c = CommV1::new(s, p);

    let mut untagged = Vec::new();
    c.put(&mut untagged);
    assert_eq!(untagged.len(), 128);
    assert_eq!(CommV1::get(&mut untagged.as_slice()).unwrap(), c);

    let mut tagged = Vec::new();
    c.put_tagged(&mut tagged);
    assert_eq!(tagged.len(), 129);
    assert_eq!(tagged[0], 0xE1);
    assert_eq!(CommV1::get_tagged(&mut tagged.as_slice()).unwrap(), c);

    // Wrong tag rejected.
    let mut bad_tag = tagged.clone();
    bad_tag[0] = 0xE2;
    assert!(CommV1::get_tagged(&mut bad_tag.as_slice()).is_err());

    // Exact single-block 128-byte BLAKE2b-512 with personal = "ix/comm/v1\0\0\0\0\0\0".
    let direct = ix_common::domain::blake2b_checked(
      64,
      b"",
      b"",
      b"ix/comm/v1\0\0\0\0\0\0",
      &untagged,
    )
    .unwrap();
    assert_eq!(c.commit().as_bytes(), direct.as_slice());

    // Differs from hashing the 129-byte tagged spill (0xE1 || secret || payload).
    let spill_129 = ix_common::domain::blake2b_checked(
      64,
      b"",
      b"",
      b"ix/comm/v1\0\0\0\0\0\0",
      &tagged,
    )
    .unwrap();
    assert_ne!(c.commit().as_bytes(), spill_129.as_slice());

    // Domain separation from Merkle node hash on identical 128-byte pair.
    assert_ne!(c.commit(), crate::merkle::node_hash_v1(&s, &p));
  }
}
