//! RFC 7693 `BLAKE2b-512`, universal `B2M16` content addressing, `IxVersion`,
//! and the 6 dedicated `Ix.Zkml` 16-byte `/v1` domain-separation tags.
//!
//! Mirrors `Ix/Version.lean`, `Ix/Crypto/Blake2b512.lean`, `Ix/Address/B2M16.lean`,
//! and `Ix/Zkml/LayerMerkle.lean` bit-for-bit.

use core::fmt;

/// A 64-byte (512-bit) RFC 7693 `BLAKE2b-512` / `B2M16` digest.
pub type Digest64 = [u8; 64];

/// All-zero 64-byte digest.
pub const DIGEST_ZERO: Digest64 = [0u8; 64];

/// `B2M16` leaf chunk size in bytes (`16 KiB`), matching `Ix.Address.B2M16.chunkSize`.
pub const B2M16_CHUNK_SIZE: usize = 16_384;

/// Outer 2-byte `Ix` wire version `[major, minor]`, mirroring `Ix/Version.lean`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct IxVersion {
  pub major: u8,
  pub minor: u8,
}

/// Fail-closed validation error for [`IxVersion`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VersionError {
  DevVersionRejected(IxVersion),
  UnsupportedMajor(IxVersion),
  UnsupportedMinor { actual: IxVersion, max_supported: u8 },
  VersionMismatch { expected: IxVersion, actual: IxVersion },
  Truncated { available: usize },
}

impl fmt::Display for VersionError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match *self {
      Self::DevVersionRejected(v) => write!(
        f,
        "IxVersion: dev/experimental [{:#04x}, {:#04x}] (0xFF.*) rejected",
        v.major, v.minor
      ),
      Self::UnsupportedMajor(v) => write!(
        f,
        "IxVersion: unsupported major {:#04x} (expected {:#04x})",
        v.major,
        IxVersion::MAJOR_CURRENT
      ),
      Self::UnsupportedMinor { actual, max_supported } => write!(
        f,
        "IxVersion: unsupported minor {:#04x} (max {max_supported:#04x})",
        actual.minor
      ),
      Self::VersionMismatch { expected, actual } => write!(
        f,
        "IxVersion: expected [{:#04x}, {:#04x}], got [{:#04x}, {:#04x}]",
        expected.major, expected.minor, actual.major, actual.minor
      ),
      Self::Truncated { available } => {
        write!(f, "IxVersion: truncated, need 2 bytes, got {available}")
      }
    }
  }
}

impl std::error::Error for VersionError {}

impl IxVersion {
  pub const MAJOR_CURRENT: u8 = 0x00;
  pub const MINOR_CURRENT: u8 = 0x06;
  pub const MAJOR_DEV: u8 = 0xFF;
  pub const CURRENT: Self = Self {
    major: Self::MAJOR_CURRENT,
    minor: Self::MINOR_CURRENT,
  };

  #[inline]
  pub const fn to_bytes(self) -> [u8; 2] {
    [self.major, self.minor]
  }

  #[inline]
  pub fn read_at(bytes: &[u8], offset: usize) -> Result<Self, VersionError> {
    let available = bytes.len().saturating_sub(offset);
    if available < 2 {
      return Err(VersionError::Truncated { available });
    }
    Ok(Self {
      major: bytes[offset],
      minor: bytes[offset + 1],
    })
  }

  #[inline]
  pub const fn validate_production(self) -> Result<Self, VersionError> {
    if self.major == Self::MAJOR_DEV {
      Err(VersionError::DevVersionRejected(self))
    } else if self.major != Self::MAJOR_CURRENT {
      Err(VersionError::UnsupportedMajor(self))
    } else if Self::MAJOR_CURRENT == 0x00 && self.minor != Self::MINOR_CURRENT {
      Err(VersionError::VersionMismatch {
        expected: Self::CURRENT,
        actual: self,
      })
    } else {
      Ok(self)
    }
  }

  #[inline]
  pub const fn validate_supported(self, max_minor: u8) -> Result<Self, VersionError> {
    if self.major == Self::MAJOR_DEV {
      Err(VersionError::DevVersionRejected(self))
    } else if self.major != Self::MAJOR_CURRENT {
      Err(VersionError::UnsupportedMajor(self))
    } else if self.minor > max_minor {
      Err(VersionError::UnsupportedMinor {
        actual: self,
        max_supported: max_minor,
      })
    } else if Self::MAJOR_CURRENT == 0x00 && self.minor < Self::MINOR_CURRENT {
      Err(VersionError::VersionMismatch {
        expected: Self::CURRENT,
        actual: self,
      })
    } else {
      Ok(self)
    }
  }
}

/// Six dedicated 16-byte `/v1` RFC 7693 `personal` tags mirroring `Ix.Zkml.ZkmlDomainTag`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ZkmlDomainTag {
  FullZkReceipt,
  BisectReceipt,
  SlpReceipt,
  LayerMerkleLeaf,
  LayerMerkleNode,
  SlpChallenge,
}

impl ZkmlDomainTag {
  pub const ALL: [Self; 6] = [
    Self::FullZkReceipt,
    Self::BisectReceipt,
    Self::SlpReceipt,
    Self::LayerMerkleLeaf,
    Self::LayerMerkleNode,
    Self::SlpChallenge,
  ];

  #[inline]
  pub const fn personal(self) -> [u8; 16] {
    match self {
      Self::FullZkReceipt => *b"ix/zkml/fzk/v1\0\0",
      Self::BisectReceipt => *b"ix/zkml/bis/v1\0\0",
      Self::SlpReceipt => *b"ix/zkml/slp/v1\0\0",
      Self::LayerMerkleLeaf => *b"ix/zkml/mlf/v1\0\0",
      Self::LayerMerkleNode => *b"ix/zkml/mnd/v1\0\0",
      Self::SlpChallenge => *b"ix/zkml/chs/v1\0\0",
    }
  }
}

/// Existing 56 `Cryptix.CertiBlake2b` personal tags pinned for compile-time disjointness check.
const EXISTING_56_PERSONAL_TAGS: [[u8; 16]; 56] = [
  // 31 Ix /v1 tags
  *b"ix/b2m/leaf/v1\0\0",
  *b"ix/b2m/node/v1\0\0",
  *b"ix/mrk/leaf/v1\0\0",
  *b"ix/mrk/node/v1\0\0",
  *b"ix/comm/v1\0\0\0\0\0\0",
  *b"ix/ns/name/v1\0\0\0",
  *b"ix/ns/segk/v1\0\0\0",
  *b"ix/ns/node/v1\0\0\0",
  *b"ix/ns/cleaf/v1\0\0",
  *b"ix/ns/cbr/v1\0\0\0\0",
  *b"ix/ns/pk/v1\0\0\0\0\0",
  *b"ix/ns/auth/v1\0\0\0",
  *b"ix/ns/deleg/v1\0\0",
  *b"ix/ns/upd/v1\0\0\0\0",
  *b"ix/ns/fqueue/v1\0",
  *b"ix/kem/comb/v1\0\0",
  *b"ix/kem/ctx/v1\0\0\0",
  *b"ix/kem/ct1/v1\0\0\0",
  *b"ix/kem/ct2/v1\0\0\0",
  *b"ix/leto/c2s/v1\0\0",
  *b"ix/leto/s2c/v1\0\0",
  *b"ix/aead/kdf/v1\0\0",
  *b"ix/aead/mac/v1\0\0",
  *b"ix/slh/f/v1\0\0\0\0\0",
  *b"ix/slh/h/v1\0\0\0\0\0",
  *b"ix/slh/tl/v1\0\0\0\0",
  *b"ix/slh/hmsg/v1\0\0",
  *b"ix/slh/prf/v1\0\0\0",
  *b"ix/slh/prfmsg/v1",
  *b"ix/hach/com/v1\0\0",
  *b"ix/hach/trn/v1\0\0",
  // 15 CertiFRI v7 / Plain tags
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
  // 10 CertiWHIR tags
  *b"ix/whir/mrk/lf\0\0",
  *b"ix/whir/mrk/nd\0\0",
  *b"ix/whir/fs/abs\0\0",
  *b"ix/whir/fs/sqz\0\0",
  *b"ix/whir/vk/digs\0",
  *b"ix/whirz/mrk/lf\0",
  *b"ix/whirz/mrk/nd\0",
  *b"ix/whirz/fs/abs\0",
  *b"ix/whirz/fs/sqz\0",
  *b"ix/whirz/vk/dig\0",
];

const fn eq_16(a: &[u8; 16], b: &[u8; 16]) -> bool {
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

const fn all_62_personal_pairwise_disjoint() -> bool {
  let mut all = [[0u8; 16]; 62];
  let mut i = 0;
  while i < 6 {
    let t = ZkmlDomainTag::ALL[i].personal();
    if !ends_with_v1(&t) {
      return false;
    }
    all[i] = t;
    i += 1;
  }
  let mut j = 0;
  while j < 56 {
    all[6 + j] = EXISTING_56_PERSONAL_TAGS[j];
    j += 1;
  }
  let mut a = 0;
  while a < 62 {
    let mut b = a + 1;
    while b < 62 {
      if eq_16(&all[a], &all[b]) {
        return false;
      }
      b += 1;
    }
    a += 1;
  }
  true
}

// Compile-time proof mirroring `Ix.Zkml.ZkmlDomainTag.all_62_personal_pairwise_disjoint`.
const _: () = assert!(all_62_personal_pairwise_disjoint());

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

/// Keyed RFC 7693 `BLAKE2b-512` with `key.len() <= 64`, `salt[0..16]`, and `personal[0..16]`.
#[inline]
pub fn hash_keyed_with_salt_personal(
  key: &[u8],
  salt: &[u8; 16],
  personal: &[u8; 16],
  input: &[u8],
) -> Option<Digest64> {
  if key.len() > 64 {
    return None;
  }
  let mut params = blake2b_simd::Params::new();
  params.hash_length(64).salt(salt).personal(personal);
  if !key.is_empty() {
    params.key(key);
  }
  let hash = params.hash(input);
  let mut out = [0u8; 64];
  out.copy_from_slice(hash.as_bytes());
  Some(out)
}

/// Compress two 64-byte child digests (`left || right`, 128 bytes = 1 compression).
#[inline]
pub fn compress_pair_with_salt_personal(
  salt: &[u8; 16],
  personal: &[u8; 16],
  left: &Digest64,
  right: &Digest64,
) -> Digest64 {
  let mut buf = [0u8; 128];
  buf[..64].copy_from_slice(left);
  buf[64..].copy_from_slice(right);
  hash_with_salt_personal(salt, personal, &buf)
}

/// `B2M16` `left_split(n) = 2 ^ floor(log2(n - 1))` for `n >= 2` (exact mirror of `Ix.Address.B2M16.leftSplit`).
#[inline]
pub const fn left_split(n: u64) -> u64 {
  if n <= 1 {
    0
  } else {
    1u64 << (63 - (n - 1).leading_zeros())
  }
}

/// Number of 16 KiB `B2M16` leaf chunks for `byte_len` (`>= 1`).
#[inline]
pub const fn b2m16_chunk_count(byte_len: u64) -> u64 {
  if byte_len == 0 {
    1
  } else {
    let cs = B2M16_CHUNK_SIZE as u64;
    (byte_len - 1) / cs + 1
  }
}

#[inline]
fn b2m16_leaf_salt(idx: u64, len: u32, is_root: bool) -> [u8; 16] {
  let mut salt = [0u8; 16];
  salt[0..8].copy_from_slice(&idx.to_le_bytes());
  salt[8..12].copy_from_slice(&len.to_le_bytes());
  salt[12..16].copy_from_slice(&u32::from(is_root).to_le_bytes());
  salt
}

#[inline]
fn b2m16_node_salt(is_root: bool) -> [u8; 16] {
  let mut salt = [0u8; 16];
  salt[0..4].copy_from_slice(&u32::from(is_root).to_le_bytes());
  salt
}

const B2M16_LEAF_PERSONAL: [u8; 16] = *b"ix/b2m/leaf/v1\0\0";
const B2M16_NODE_PERSONAL: [u8; 16] = *b"ix/b2m/node/v1\0\0";

fn b2m16_subtree(bytes: &[u8], start_chunk: u64, count: u64, is_root: bool) -> Digest64 {
  if count <= 1 {
    let start = usize::try_from(start_chunk * (B2M16_CHUNK_SIZE as u64))
      .expect("chunk offset fits usize");
    let end = bytes.len().min(start.saturating_add(B2M16_CHUNK_SIZE));
    let chunk = if start <= bytes.len() {
      &bytes[start..end]
    } else {
      &[]
    };
    let len = u32::try_from(chunk.len()).expect("B2M16 chunk fits u32");
    return hash_with_salt_personal(&b2m16_leaf_salt(start_chunk, len, is_root), &B2M16_LEAF_PERSONAL, chunk);
  }
  let split = left_split(count);
  let left_cv = b2m16_subtree(bytes, start_chunk, split, false);
  let right_cv = b2m16_subtree(bytes, start_chunk + split, count - split, false);
  compress_pair_with_salt_personal(&b2m16_node_salt(is_root), &B2M16_NODE_PERSONAL, &left_cv, &right_cv)
}

/// Compute the universal 64-byte `B2M16` root digest (100% bit-identical to `Ix.Address.B2M16.root`).
pub fn b2m16_root(bytes: &[u8]) -> Digest64 {
  let n = b2m16_chunk_count(bytes.len() as u64);
  b2m16_subtree(bytes, 0, n, true)
}

/// Construct a `Digest64` from eight little-endian `u64` words (matching `Cryptix.CertiBlake2b.Digest64`).
pub fn digest64_from_words(words: [u64; 8]) -> Digest64 {
  let mut out = [0u8; 64];
  for (i, w) in words.iter().enumerate() {
    out[i * 8..(i + 1) * 8].copy_from_slice(&w.to_le_bytes());
  }
  out
}

/// Encode bytes as lowercase hex.
pub fn to_hex(bytes: &[u8]) -> String {
  const HEX: &[u8; 16] = b"0123456789abcdef";
  let mut out = String::with_capacity(bytes.len() * 2);
  for &b in bytes {
    out.push(HEX[(b >> 4) as usize] as char);
    out.push(HEX[(b & 0x0f) as usize] as char);
  }
  out
}

/// Decode lowercase/uppercase hex string into bytes.
pub fn from_hex(s: &str) -> Option<Vec<u8>> {
  let bytes = s.as_bytes();
  if !bytes.len().is_multiple_of(2) {
    return None;
  }
  let nibble = |c: u8| -> Option<u8> {
    match c {
      b'0'..=b'9' => Some(c - b'0'),
      b'a'..=b'f' => Some(c - b'a' + 10),
      b'A'..=b'F' => Some(c - b'A' + 10),
      _ => None,
    }
  };
  let mut out = Vec::with_capacity(bytes.len() / 2);
  let mut i = 0;
  while i < bytes.len() {
    let hi = nibble(bytes[i])?;
    let lo = nibble(bytes[i + 1])?;
    out.push((hi << 4) | lo);
    i += 2;
  }
  Some(out)
}
