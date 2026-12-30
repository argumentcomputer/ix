//! RFC 7693 `BLAKE2b-512` domain-separation registry (31 `/v1` `Ix 1.0` tags)
//! and full `salt` + `key` + `personal` + `out_len` helpers.
//!
//! Mirrors `Ix/Crypto/Blake2b512.lean` bit-for-bit. All 31 `Ix 1.0` tags are
//! exact 16-byte ASCII strings zero-padded to 16 bytes, bind strictly to hash
//! schema major `/v1` (zero `minor` bytes), and are compile-time verified to be
//! pairwise distinct and disjoint from all 15 `CertiFRI v7` / `v7-zk` / `Plain`
//! tags (`46` distinct 16-byte parameter blocks total).

use core::fmt;

/// A 64-byte (512-bit) `BLAKE2b-512` digest.
pub type Digest64 = [u8; 64];

/// Parameter error for bounded RFC 7693 `BLAKE2b` calls.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Blake2bParamError {
  /// Output length must be in `1..=64`.
  InvalidOutLen(usize),
  /// Key length must be in `0..=64`.
  KeyTooLong(usize),
  /// Salt length must be in `0..=16`.
  SaltTooLong(usize),
  /// Personalization length must be in `0..=16`.
  PersonalTooLong(usize),
}

impl fmt::Display for Blake2bParamError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match *self {
      Self::InvalidOutLen(n) => write!(f, "BLAKE2b: out_len {n} outside 1..=64"),
      Self::KeyTooLong(n) => write!(f, "BLAKE2b: key length {n} > 64"),
      Self::SaltTooLong(n) => write!(f, "BLAKE2b: salt length {n} > 16"),
      Self::PersonalTooLong(n) => write!(f, "BLAKE2b: personal length {n} > 16"),
    }
  }
}

impl std::error::Error for Blake2bParamError {}

/// Full RFC 7693 `BLAKE2b` hash supporting `out_len` (`1..=64`), `key`
/// (`0..=64`), `salt` (`0..=16`), and `personal` (`0..=16`).
pub fn blake2b_checked(
  out_len: usize,
  key: &[u8],
  salt: &[u8],
  personal: &[u8],
  input: &[u8],
) -> Result<Vec<u8>, Blake2bParamError> {
  if out_len == 0 || out_len > 64 {
    return Err(Blake2bParamError::InvalidOutLen(out_len));
  }
  if key.len() > 64 {
    return Err(Blake2bParamError::KeyTooLong(key.len()));
  }
  if salt.len() > 16 {
    return Err(Blake2bParamError::SaltTooLong(salt.len()));
  }
  if personal.len() > 16 {
    return Err(Blake2bParamError::PersonalTooLong(personal.len()));
  }
  let mut params = blake2b_simd::Params::new();
  params.hash_length(out_len);
  if !key.is_empty() {
    params.key(key);
  }
  if !salt.is_empty() {
    params.salt(salt);
  }
  if !personal.is_empty() {
    params.personal(personal);
  }
  Ok(params.hash(input).as_bytes().to_vec())
}

/// Unkeyed RFC 7693 `BLAKE2b-512` with exact 16-byte `salt` and `personal`.
#[inline]
pub fn hash_with_salt_personal(
  salt: &[u8; 16],
  personal: &[u8; 16],
  input: &[u8],
) -> Digest64 {
  let mut params = blake2b_simd::Params::new();
  params.hash_length(64).salt(salt).personal(personal);
  let hash = params.hash(input);
  let mut out = [0u8; 64];
  out.copy_from_slice(hash.as_bytes());
  out
}

/// Keyed RFC 7693 `BLAKE2b-512` with `salt[0..16]` and `personal[0..16]`.
pub fn hash_keyed_with_salt_personal(
  key: &[u8],
  salt: &[u8; 16],
  personal: &[u8; 16],
  input: &[u8],
) -> Result<Digest64, Blake2bParamError> {
  if key.len() > 64 {
    return Err(Blake2bParamError::KeyTooLong(key.len()));
  }
  let mut params = blake2b_simd::Params::new();
  params.hash_length(64).salt(salt).personal(personal);
  if !key.is_empty() {
    params.key(key);
  }
  let hash = params.hash(input);
  let mut out = [0u8; 64];
  out.copy_from_slice(hash.as_bytes());
  Ok(out)
}

/// All 31 frozen `Ix 1.0` schema-major `/v1` RFC 7693 `personal` domain roles.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DomainTag {
  IxB2mLeaf,
  IxB2mNode,
  IxMrkLeaf,
  IxMrkNode,
  IxComm,
  IxNsName,
  IxNsSegKey,
  IxNsNode,
  IxNsChildLeaf,
  IxNsChildBranch,
  IxNsPkHash,
  IxNsAuthMsg,
  IxNsDelegMsg,
  IxNsUpdateMsg,
  IxNsForcedAcc,
  IxKemComb,
  IxKemCtx,
  IxKemCt1,
  IxKemCt2,
  IxLetoC2s,
  IxLetoS2c,
  IxAeadKdf,
  IxAeadMac,
  SlhDsaF,
  SlhDsaH,
  SlhDsaTl,
  SlhDsaHmsg,
  SlhDsaPrf,
  SlhDsaPrfMsg,
  IxHachCom,
  IxHachTrn,
}

impl DomainTag {
  /// Ordered slice of all 31 `Ix 1.0` domain tags.
  pub const ALL: [Self; 31] = [
    Self::IxB2mLeaf,
    Self::IxB2mNode,
    Self::IxMrkLeaf,
    Self::IxMrkNode,
    Self::IxComm,
    Self::IxNsName,
    Self::IxNsSegKey,
    Self::IxNsNode,
    Self::IxNsChildLeaf,
    Self::IxNsChildBranch,
    Self::IxNsPkHash,
    Self::IxNsAuthMsg,
    Self::IxNsDelegMsg,
    Self::IxNsUpdateMsg,
    Self::IxNsForcedAcc,
    Self::IxKemComb,
    Self::IxKemCtx,
    Self::IxKemCt1,
    Self::IxKemCt2,
    Self::IxLetoC2s,
    Self::IxLetoS2c,
    Self::IxAeadKdf,
    Self::IxAeadMac,
    Self::SlhDsaF,
    Self::SlhDsaH,
    Self::SlhDsaTl,
    Self::SlhDsaHmsg,
    Self::SlhDsaPrf,
    Self::SlhDsaPrfMsg,
    Self::IxHachCom,
    Self::IxHachTrn,
  ];

  /// Exact 16-byte RFC 7693 `personal` tag (zero-padded ASCII `/v1`).
  #[inline]
  pub const fn personal(self) -> [u8; 16] {
    match self {
      Self::IxB2mLeaf => *b"ix/b2m/leaf/v1\0\0",
      Self::IxB2mNode => *b"ix/b2m/node/v1\0\0",
      Self::IxMrkLeaf => *b"ix/mrk/leaf/v1\0\0",
      Self::IxMrkNode => *b"ix/mrk/node/v1\0\0",
      Self::IxComm => *b"ix/comm/v1\0\0\0\0\0\0",
      Self::IxNsName => *b"ix/ns/name/v1\0\0\0",
      Self::IxNsSegKey => *b"ix/ns/segk/v1\0\0\0",
      Self::IxNsNode => *b"ix/ns/node/v1\0\0\0",
      Self::IxNsChildLeaf => *b"ix/ns/cleaf/v1\0\0",
      Self::IxNsChildBranch => *b"ix/ns/cbr/v1\0\0\0\0",
      Self::IxNsPkHash => *b"ix/ns/pk/v1\0\0\0\0\0",
      Self::IxNsAuthMsg => *b"ix/ns/auth/v1\0\0\0",
      Self::IxNsDelegMsg => *b"ix/ns/deleg/v1\0\0",
      Self::IxNsUpdateMsg => *b"ix/ns/upd/v1\0\0\0\0",
      Self::IxNsForcedAcc => *b"ix/ns/fqueue/v1\0",
      Self::IxKemComb => *b"ix/kem/comb/v1\0\0",
      Self::IxKemCtx => *b"ix/kem/ctx/v1\0\0\0",
      Self::IxKemCt1 => *b"ix/kem/ct1/v1\0\0\0",
      Self::IxKemCt2 => *b"ix/kem/ct2/v1\0\0\0",
      Self::IxLetoC2s => *b"ix/leto/c2s/v1\0\0",
      Self::IxLetoS2c => *b"ix/leto/s2c/v1\0\0",
      Self::IxAeadKdf => *b"ix/aead/kdf/v1\0\0",
      Self::IxAeadMac => *b"ix/aead/mac/v1\0\0",
      Self::SlhDsaF => *b"ix/slh/f/v1\0\0\0\0\0",
      Self::SlhDsaH => *b"ix/slh/h/v1\0\0\0\0\0",
      Self::SlhDsaTl => *b"ix/slh/tl/v1\0\0\0\0",
      Self::SlhDsaHmsg => *b"ix/slh/hmsg/v1\0\0",
      Self::SlhDsaPrf => *b"ix/slh/prf/v1\0\0\0",
      Self::SlhDsaPrfMsg => *b"ix/slh/prfmsg/v1",
      Self::IxHachCom => *b"ix/hach/com/v1\0\0",
      Self::IxHachTrn => *b"ix/hach/trn/v1\0\0",
    }
  }

  /// Build a `blake2b_simd::Params` configured for this domain and optional `salt`.
  #[inline]
  pub fn params(self, salt: &[u8; 16]) -> blake2b_simd::Params {
    let mut p = blake2b_simd::Params::new();
    p.hash_length(64).personal(&self.personal());
    if *salt != [0u8; 16] {
      p.salt(salt);
    }
    p
  }

  /// Hash `input` into 64 bytes under this domain with `salt = 0^16`.
  #[inline]
  pub fn hash_bytes(self, input: &[u8]) -> Digest64 {
    hash_with_salt_personal(&[0u8; 16], &self.personal(), input)
  }

  /// Hash `input` into 64 bytes under this domain with explicit `salt[0..16]`.
  #[inline]
  pub fn hash_bytes_with_salt(
    self,
    salt: &[u8; 16],
    input: &[u8],
  ) -> Digest64 {
    hash_with_salt_personal(salt, &self.personal(), input)
  }

  /// Keyed `BLAKE2b-512` under this domain with explicit `salt[0..16]`.
  #[inline]
  pub fn hash_keyed_with_salt(
    self,
    key: &[u8],
    salt: &[u8; 16],
    input: &[u8],
  ) -> Result<Digest64, Blake2bParamError> {
    hash_keyed_with_salt_personal(key, salt, &self.personal(), input)
  }

  /// Compress `left || right` (exact 128 bytes = 1 compression) under `self` + `salt`.
  #[inline]
  pub fn compress_pair_with_salt(
    self,
    salt: &[u8; 16],
    left: &Digest64,
    right: &Digest64,
  ) -> Digest64 {
    let mut buf = [0u8; 128];
    buf[..64].copy_from_slice(left);
    buf[64..].copy_from_slice(right);
    self.hash_bytes_with_salt(salt, &buf)
  }
}

/// All 15 `CertiFRI v7` / `v7-zk` / `Plain` 16-byte `personal` blocks, pinned
/// here for compile-time disjointness against [`DomainTag::ALL`].
pub const CERTIFRI_V7_PERSONAL_TAGS: [[u8; 16]; 15] = [
  [0u8; 16],
  *b"ix/v7/merkle/lf\0",
  *b"ix/v7/merkle/nd\0",
  *b"ix/v7/fs/abs/sg\0",
  *b"ix/v7/fs/sqz/sg\0",
  *b"ix/v7/fs/abs/bt\0",
  *b"ix/v7/fs/sqz/bt\0",
  *b"ix/v7/vk/digest\0",
  *b"ix/v7zk/mrk/lf\0\0",
  *b"ix/v7zk/mrk/nd\0\0",
  *b"ix/v7zk/abs/sg\0\0",
  *b"ix/v7zk/sqz/sg\0\0",
  *b"ix/v7zk/abs/bt\0\0",
  *b"ix/v7zk/sqz/bt\0\0",
  *b"ix/v7zk/vk/digs\0",
];

const fn bytes_eq_16(a: &[u8; 16], b: &[u8; 16]) -> bool {
  let mut i = 0;
  while i < 16 {
    if a[i] != b[i] {
      return false;
    }
    i += 1;
  }
  true
}

const fn ends_with_v1(tag: &[u8; 16]) -> bool {
  let mut len = 16;
  while len > 0 && tag[len - 1] == 0 {
    len -= 1;
  }
  len >= 3 && tag[len - 3] == b'/' && tag[len - 2] == b'v' && tag[len - 1] == b'1'
}

const fn all_46_disjoint_and_v1_major_only() -> bool {
  let mut all = [[0u8; 16]; 46];
  let mut i = 0;
  while i < 31 {
    let t = DomainTag::ALL[i].personal();
    if !ends_with_v1(&t) {
      return false;
    }
    all[i] = t;
    i += 1;
  }
  let mut j = 0;
  while j < 15 {
    all[31 + j] = CERTIFRI_V7_PERSONAL_TAGS[j];
    j += 1;
  }
  let mut a = 0;
  while a < 46 {
    let mut b = a + 1;
    while b < 46 {
      if bytes_eq_16(&all[a], &all[b]) {
        return false;
      }
      b += 1;
    }
    a += 1;
  }
  true
}

// Compile-time proof: all 46 tags are pairwise distinct and all 31 Ix tags end in `/v1`.
const _: () = assert!(all_46_disjoint_and_v1_major_only());

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn param_bounds_rejected() {
    assert_eq!(
      blake2b_checked(0, b"", b"", b"", b""),
      Err(Blake2bParamError::InvalidOutLen(0))
    );
    assert_eq!(
      blake2b_checked(65, b"", b"", b"", b""),
      Err(Blake2bParamError::InvalidOutLen(65))
    );
    assert_eq!(
      blake2b_checked(64, &[0u8; 65], b"", b"", b""),
      Err(Blake2bParamError::KeyTooLong(65))
    );
    assert_eq!(
      blake2b_checked(64, b"", &[0u8; 17], b"", b""),
      Err(Blake2bParamError::SaltTooLong(17))
    );
    assert_eq!(
      blake2b_checked(64, b"", b"", &[0u8; 17], b""),
      Err(Blake2bParamError::PersonalTooLong(17))
    );
  }

  #[test]
  fn salt_personal_and_key_affect_digest() {
    let base = blake2b_checked(64, b"", b"", b"", b"abc").unwrap();
    let salted =
      blake2b_checked(64, b"", b"0123456789abcdef", b"", b"abc").unwrap();
    let pers =
      blake2b_checked(64, b"", b"", b"ix/b2m/leaf/v1\0\0", b"abc").unwrap();
    let keyed = blake2b_checked(64, b"secret-key", b"", b"", b"abc").unwrap();
    let all = blake2b_checked(
      64,
      b"secret-key",
      b"0123456789abcdef",
      b"ix/b2m/leaf/v1\0\0",
      b"abc",
    )
    .unwrap();
    assert_ne!(base, salted);
    assert_ne!(base, pers);
    assert_ne!(base, keyed);
    assert_ne!(salted, pers);
    assert_ne!(all, keyed);
    assert_ne!(all, salted);
    assert_ne!(all, pers);
  }
}
