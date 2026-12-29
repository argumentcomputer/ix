//! Canonical binary `IxON v6` / `Ix.TagRegistry` wire encoding helpers for
//! `crates/ixde-git` (**ZERO JSON** anywhere in `refs/ix/*` records!).

use ix_common::address::Address;
use ix_common::version::IxVersion;

use crate::error::{IxGitError, Result};
use crate::oid::GitOid;

/// `Ix.TagRegistry` Bank `0xE9` / `0xEA` / `0xF8` / `0xF9` 2-byte tag constants.
pub const TAG_GIT_POINTER: [u8; 2] = [0xE9, 0x03];
pub const TAG_B2M16_OUTBOARD: [u8; 2] = [0xE9, 0x08];
pub const TAG_WORKSPACE_REVISION: [u8; 2] = [0xE9, 0x0A];
pub const TAG_EVENTS_LOG: [u8; 2] = [0xE9, 0x0B];
pub const TAG_WIKI_PAGE_OP: [u8; 2] = [0xE9, 0x18];
pub const TAG_ISSUE_OP: [u8; 2] = [0xE9, 0x19];
pub const TAG_REVIEW_RECORD: [u8; 2] = [0xE9, 0x1A];
pub const TAG_CONV_NODE: [u8; 2] = [0xE9, 0x1B];
pub const TAG_PRE_IXON: [u8; 2] = [0xE9, 0x1D];
pub const TAG_EPOCH_BUNDLE: [u8; 2] = [0xEA, 0x07];

pub const TAG_HOST_ADMISSION_RECEIPT: [u8; 2] = [0xF8, 0x03];
pub const TAG_CERTIFRI_128: [u8; 2] = [0xF9, 0x00];
pub const TAG_CERTIFRI_128_ZK: [u8; 2] = [0xF9, 0x02];
pub const TAG_CERTIWHIR_128: [u8; 2] = [0xF9, 0x04];
pub const TAG_CERTIWHIR_128_ZK: [u8; 2] = [0xF9, 0x05];
pub const TAG_SLH_DSA_BLAKE2B: [u8; 2] = [0xF9, 0x20];
pub const TAG_SLH_DSA_SHAKE: [u8; 2] = [0xF9, 0x21];
pub const TAG_ML_DSA_87: [u8; 2] = [0xF9, 0x22];

/// Returns `true` iff `bytes` begins with a valid production-versioned
/// `CertiWHIR` proof header (`F9 04` transparent or `F9 05` ZK).
#[must_use]
pub fn is_certiwhir_proof(bytes: &[u8]) -> bool {
  if bytes.len() < 4 {
    return false;
  }
  let tag = [bytes[0], bytes[1]];
  if tag != TAG_CERTIWHIR_128 && tag != TAG_CERTIWHIR_128_ZK {
    return false;
  }
  IxVersion::read_at(bytes, 2)
    .and_then(IxVersion::validate_production)
    .is_ok()
}

/// Returns `true` iff `bytes` begins with a valid production-versioned PQ
/// signature tag (`F9 20`, `F9 21`, or `F9 22`).
#[must_use]
pub fn is_pq_signature_tag(bytes: &[u8]) -> bool {
  if bytes.len() < 4 {
    return false;
  }
  let tag = [bytes[0], bytes[1]];
  if tag != TAG_SLH_DSA_BLAKE2B
    && tag != TAG_SLH_DSA_SHAKE
    && tag != TAG_ML_DSA_87
  {
    return false;
  }
  IxVersion::read_at(bytes, 2)
    .and_then(IxVersion::validate_production)
    .is_ok()
}

/// Deterministic canonical binary writer for `refs/ix/*` records.
#[derive(Clone, Debug, Default)]
pub struct WireWriter {
  buf: Vec<u8>,
}

impl WireWriter {
  #[must_use]
  pub fn with_capacity(cap: usize) -> Self {
    Self { buf: Vec::with_capacity(cap) }
  }

  /// Writes a 4-byte Bank `0xE9`/`0xEA`/`0xF9` versioned header `[b0, b1, major, minor]`.
  pub fn write_tag_header(&mut self, tag: [u8; 2], ver: IxVersion) {
    self.buf.extend_from_slice(&tag);
    self.buf.extend_from_slice(&ver.to_bytes());
  }

  pub fn write_u8(&mut self, v: u8) {
    self.buf.push(v);
  }

  pub fn write_bool(&mut self, v: bool) {
    self.buf.push(u8::from(v));
  }

  pub fn write_u32_le(&mut self, v: u32) {
    self.buf.extend_from_slice(&v.to_le_bytes());
  }

  pub fn write_u64_le(&mut self, v: u64) {
    self.buf.extend_from_slice(&v.to_le_bytes());
  }

  /// Writes a `u32` LE length prefix followed by raw bytes.
  pub fn write_bytes(&mut self, bytes: &[u8]) -> Result<()> {
    let len = u32::try_from(bytes.len()).map_err(|_| IxGitError::WireFormat {
      reason: format!("byte slice length {} exceeds u32::MAX", bytes.len()),
    })?;
    self.write_u32_le(len);
    self.buf.extend_from_slice(bytes);
    Ok(())
  }

  /// Writes a `u32` LE length prefix followed by UTF-8 string bytes.
  pub fn write_str(&mut self, s: &str) -> Result<()> {
    self.write_bytes(s.as_bytes())
  }

  /// Writes a fixed `64 B` `B2M16` `Address`.
  pub fn write_addr(&mut self, addr: &Address) {
    self.buf.extend_from_slice(addr.as_bytes());
  }

  /// Writes a format-tagged `GitOid` (`0x01 || 20 B` for SHA-1; `0x02 || 32 B` for SHA-256).
  pub fn write_git_oid(&mut self, oid: GitOid) {
    match oid {
      GitOid::Sha1(b) => {
        self.write_u8(1);
        self.buf.extend_from_slice(&b);
      },
      GitOid::Sha256(b) => {
        self.write_u8(2);
        self.buf.extend_from_slice(&b);
      },
    }
  }

  pub fn write_opt<T, F>(&mut self, opt: Option<&T>, mut f: F) -> Result<()>
  where
    F: FnMut(&mut Self, &T) -> Result<()>,
  {
    match opt {
      None => {
        self.write_u8(0);
        Ok(())
      },
      Some(v) => {
        self.write_u8(1);
        f(self, v)
      },
    }
  }

  pub fn write_slice<T, F>(&mut self, items: &[T], mut f: F) -> Result<()>
  where
    F: FnMut(&mut Self, &T) -> Result<()>,
  {
    let len = u32::try_from(items.len()).map_err(|_| IxGitError::WireFormat {
      reason: format!("sequence length {} exceeds u32::MAX", items.len()),
    })?;
    self.write_u32_le(len);
    for item in items {
      f(self, item)?;
    }
    Ok(())
  }

  #[must_use]
  pub fn into_bytes(self) -> Vec<u8> {
    self.buf
  }
}

/// Fail-closed canonical binary reader rejecting truncation, invalid versions,
/// invalid UTF-8, and trailing bytes.
pub struct WireReader<'a> {
  bytes: &'a [u8],
  pos: usize,
}

impl<'a> WireReader<'a> {
  #[must_use]
  pub const fn new(bytes: &'a [u8]) -> Self {
    Self { bytes, pos: 0 }
  }

  fn take(&mut self, n: usize) -> Result<&'a [u8]> {
    let end = self.pos.checked_add(n).ok_or_else(|| IxGitError::WireFormat {
      reason: "wire length overflow".to_owned(),
    })?;
    if end > self.bytes.len() {
      return Err(IxGitError::WireFormat {
        reason: format!(
          "truncated binary record: need {n} bytes at offset {}, total {}",
          self.pos,
          self.bytes.len()
        ),
      });
    }
    let slice = &self.bytes[self.pos..end];
    self.pos = end;
    Ok(slice)
  }

  /// Reads and validates a 4-byte `[b0, b1, major, minor]` tag header against
  /// `expected_tag` and `IxVersion::validate_production`.
  pub fn read_tag_header(&mut self, expected_tag: [u8; 2]) -> Result<IxVersion> {
    let hdr = self.take(4)?;
    let actual_tag = [hdr[0], hdr[1]];
    if actual_tag != expected_tag {
      return Err(IxGitError::WireFormat {
        reason: format!(
          "expected tag [{:#04x}, {:#04x}], got [{:#04x}, {:#04x}]",
          expected_tag[0], expected_tag[1], actual_tag[0], actual_tag[1]
        ),
      });
    }
    let ver = IxVersion::read_at(hdr, 2)
      .and_then(IxVersion::validate_production)
      .map_err(|e| IxGitError::WireFormat { reason: e.to_string() })?;
    Ok(ver)
  }

  pub fn read_u8(&mut self) -> Result<u8> {
    Ok(self.take(1)?[0])
  }

  pub fn read_bool(&mut self) -> Result<bool> {
    match self.read_u8()? {
      0 => Ok(false),
      1 => Ok(true),
      other => Err(IxGitError::WireFormat {
        reason: format!("invalid bool tag {other:#04x}"),
      }),
    }
  }

  pub fn read_u32_le(&mut self) -> Result<u32> {
    let b = self.take(4)?;
    Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
  }

  pub fn read_u64_le(&mut self) -> Result<u64> {
    let b = self.take(8)?;
    Ok(u64::from_le_bytes([
      b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
    ]))
  }

  pub fn read_bytes(&mut self) -> Result<Vec<u8>> {
    let len = self.read_u32_le()? as usize;
    Ok(self.take(len)?.to_vec())
  }

  pub fn read_str(&mut self) -> Result<String> {
    let len = self.read_u32_le()? as usize;
    let raw = self.take(len)?;
    std::str::from_utf8(raw)
      .map(str::to_owned)
      .map_err(|e| IxGitError::WireFormat {
        reason: format!("invalid UTF-8 string: {e}"),
      })
  }

  pub fn read_addr(&mut self) -> Result<Address> {
    let raw = self.take(Address::SIZE)?;
    Address::from_slice(raw).map_err(|e| IxGitError::WireFormat {
      reason: format!("invalid 64-byte B2M16 address: {e}"),
    })
  }

  pub fn read_git_oid(&mut self) -> Result<GitOid> {
    match self.read_u8()? {
      1 => {
        let raw = self.take(20)?;
        let mut arr = [0u8; 20];
        arr.copy_from_slice(raw);
        Ok(GitOid::Sha1(arr))
      },
      2 => {
        let raw = self.take(32)?;
        let mut arr = [0u8; 32];
        arr.copy_from_slice(raw);
        Ok(GitOid::Sha256(arr))
      },
      other => Err(IxGitError::WireFormat {
        reason: format!("invalid GitOid format tag {other:#04x}"),
      }),
    }
  }

  pub fn read_opt<T, F>(&mut self, mut f: F) -> Result<Option<T>>
  where
    F: FnMut(&mut Self) -> Result<T>,
  {
    match self.read_u8()? {
      0 => Ok(None),
      1 => Ok(Some(f(self)?)),
      other => Err(IxGitError::WireFormat {
        reason: format!("invalid Option tag {other:#04x}"),
      }),
    }
  }

  pub fn read_vec<T, F>(&mut self, mut f: F) -> Result<Vec<T>>
  where
    F: FnMut(&mut Self) -> Result<T>,
  {
    let count = self.read_u32_le()? as usize;
    let mut out = Vec::with_capacity(count.min(1024));
    for _ in 0..count {
      out.push(f(self)?);
    }
    Ok(out)
  }

  /// Ensures all bytes were consumed, failing closed on trailing bytes.
  pub fn finish(self) -> Result<()> {
    if self.pos != self.bytes.len() {
      return Err(IxGitError::WireFormat {
        reason: format!(
          "trailing bytes in binary record: {} unconsumed",
          self.bytes.len() - self.pos
        ),
      });
    }
    Ok(())
  }
}
