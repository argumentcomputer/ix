//! Format-agnostic Git object identifiers supporting both SHA-256 (default for
//! new IxDE 0.7 repos) and SHA-1 (for existing repos such as `ix` itself).

use std::fmt;
use std::str::FromStr;

use crate::error::{IxGitError, Result};

/// Git repository object hash format.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum GitObjectFormat {
  /// Legacy 20-byte SHA-1 object format (`40` lowercase hex).
  Sha1,
  /// Modern 32-byte SHA-256 object format (`64` lowercase hex, default for new IxDE repos).
  Sha256,
}

impl GitObjectFormat {
  /// CLI argument accepted by `git init --object-format=<value>`.
  #[must_use]
  pub const fn as_git_arg(self) -> &'static str {
    match self {
      Self::Sha1 => "sha1",
      Self::Sha256 => "sha256",
    }
  }

  /// Raw byte length of an OID in this format (`20` or `32`).
  #[must_use]
  pub const fn byte_len(self) -> usize {
    match self {
      Self::Sha1 => 20,
      Self::Sha256 => 32,
    }
  }

  /// Lowercase hex length of an OID in this format (`40` or `64`).
  #[must_use]
  pub const fn hex_len(self) -> usize {
    self.byte_len() * 2
  }
}

/// Format-agnostic Git object identifier (`Sha1` 20 B or `Sha256` 32 B).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum GitOid {
  Sha1([u8; 20]),
  Sha256([u8; 32]),
}

impl GitOid {
  /// Null all-zero SHA-1 OID.
  pub const ZERO_SHA1: Self = Self::Sha1([0u8; 20]);
  /// Null all-zero SHA-256 OID.
  pub const ZERO_SHA256: Self = Self::Sha256([0u8; 32]);

  /// Returns the all-zero null OID for `format`.
  #[must_use]
  pub const fn zero(format: GitObjectFormat) -> Self {
    match format {
      GitObjectFormat::Sha1 => Self::ZERO_SHA1,
      GitObjectFormat::Sha256 => Self::ZERO_SHA256,
    }
  }

  /// Returns this OID's [`GitObjectFormat`].
  #[must_use]
  pub const fn format(self) -> GitObjectFormat {
    match self {
      Self::Sha1(_) => GitObjectFormat::Sha1,
      Self::Sha256(_) => GitObjectFormat::Sha256,
    }
  }

  /// Returns the raw digest bytes (`20` for SHA-1, `32` for SHA-256).
  #[must_use]
  pub const fn as_bytes(&self) -> &[u8] {
    match self {
      Self::Sha1(b) => b,
      Self::Sha256(b) => b,
    }
  }

  /// Converts from a `gix::ObjectId` (supports both SHA-1 and SHA-256).
  pub fn from_gix(id: gix::ObjectId) -> Result<Self> {
    match id {
      gix::ObjectId::Sha1(b) => Ok(Self::Sha1(b)),
      gix::ObjectId::Sha256(b) => Ok(Self::Sha256(b)),
      other => Err(IxGitError::UnsupportedObjectFormat {
        found: format!("{:?}", other.kind()),
        hint: "expected Git object format `sha256` or `sha1`".to_owned(),
      }),
    }
  }

  /// Converts into a `gix::ObjectId`.
  #[must_use]
  pub const fn to_gix(self) -> gix::ObjectId {
    match self {
      Self::Sha1(b) => gix::ObjectId::Sha1(b),
      Self::Sha256(b) => gix::ObjectId::Sha256(b),
    }
  }

  /// Encodes as lowercase ASCII hex (`40` chars for SHA-1, `64` chars for SHA-256).
  #[must_use]
  pub fn to_hex(self) -> String {
    hex_encode(self.as_bytes())
  }

  /// Decodes either 40-char (SHA-1) or 64-char (SHA-256) lowercase ASCII hex.
  pub fn from_hex(s: &str) -> Result<Self> {
    match s.len() {
      40 => Ok(Self::Sha1(hex_decode_20(s).map_err(IxGitError::Git)?)),
      64 => Ok(Self::Sha256(hex_decode_32(s).map_err(IxGitError::Git)?)),
      _ => Err(IxGitError::Git(format!(
        "expected 40 (sha1) or 64 (sha256) lowercase hex characters, got `{s}`"
      ))),
    }
  }

  /// Decodes lowercase ASCII hex enforcing an exact expected [`GitObjectFormat`].
  pub fn from_hex_for_format(s: &str, format: GitObjectFormat) -> Result<Self> {
    let oid = Self::from_hex(s)?;
    if oid.format() != format {
      return Err(IxGitError::UnsupportedObjectFormat {
        found: oid.format().as_git_arg().to_owned(),
        hint: format!(
          "repository uses `{}` object format",
          format.as_git_arg()
        ),
      });
    }
    Ok(oid)
  }
}

impl fmt::Debug for GitOid {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::Sha1(_) => write!(f, "GitOid::Sha1({})", self.to_hex()),
      Self::Sha256(_) => write!(f, "GitOid::Sha256({})", self.to_hex()),
    }
  }
}

impl fmt::Display for GitOid {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(&self.to_hex())
  }
}

impl FromStr for GitOid {
  type Err = IxGitError;

  fn from_str(s: &str) -> Result<Self> {
    Self::from_hex(s)
  }
}

/// Encodes arbitrary bytes as lowercase hexadecimal.
#[must_use]
pub(crate) fn hex_encode(bytes: &[u8]) -> String {
  const HEX: &[u8; 16] = b"0123456789abcdef";
  let mut out = String::with_capacity(bytes.len() * 2);
  for &b in bytes {
    out.push(HEX[(b >> 4) as usize] as char);
    out.push(HEX[(b & 0x0f) as usize] as char);
  }
  out
}

fn hex_decode_fixed<const N: usize>(s: &str) -> std::result::Result<[u8; N], String> {
  if s.len() != N * 2
    || !s.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
  {
    return Err(format!(
      "expected {} lowercase hex characters, got `{s}`",
      N * 2
    ));
  }
  let mut out = [0u8; N];
  for (i, slot) in out.iter_mut().enumerate() {
    *slot = u8::from_str_radix(&s[2 * i..2 * i + 2], 16)
      .map_err(|e| format!("invalid hex in `{s}`: {e}"))?;
  }
  Ok(out)
}

pub(crate) fn hex_decode_20(s: &str) -> std::result::Result<[u8; 20], String> {
  hex_decode_fixed::<20>(s)
}

pub(crate) fn hex_decode_32(s: &str) -> std::result::Result<[u8; 32], String> {
  hex_decode_fixed::<32>(s)
}
