//! Outer 2-byte `Ix 1.0` wire version (`[major, minor]`).
//!
//! Mirrors `Ix/Version.lean` rule for rule:
//! - `CURRENT = [0x01, 0x00]`.
//! - `patch` (`1.0.x`) is strictly off-wire and 100% hash-preserving.
//! - `minor` (`0x00..`) bumps only when wire framing or newly added canonical
//!   schemas roll newly emitted hashes; Layer 1 RFC 7693 `personal` tags omit
//!   `minor`, keeping unchanged object digests immutable across `1.0 -> 1.x`.
//! - `0xFF.*` is permanently reserved for local dev / experimental objects and
//!   is rejected fail-closed in production.

use core::fmt;

/// Outer 2-byte `Ix 1.0` wire version `[major, minor]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct IxVersion {
  pub major: u8,
  pub minor: u8,
}

/// Structured fail-closed validation error for [`IxVersion`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VersionError {
  /// Major byte `0xFF` (dev/experimental) is banned in production.
  DevVersionRejected(IxVersion),
  /// Major byte is not `0x01`.
  UnsupportedMajor(IxVersion),
  /// Minor byte exceeds caller's maximum supported minor version.
  UnsupportedMinor { actual: IxVersion, max_supported: u8 },
  /// Exact version mismatch.
  VersionMismatch { expected: IxVersion, actual: IxVersion },
  /// Fewer than 2 bytes remained when reading the version header.
  Truncated { available: usize },
}

impl fmt::Display for VersionError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match *self {
      Self::DevVersionRejected(v) => write!(
        f,
        "IxVersion: dev/experimental version [{:#04x}, {:#04x}] (0xFF.*) rejected in production",
        v.major, v.minor
      ),
      Self::UnsupportedMajor(v) => write!(
        f,
        "IxVersion: unsupported major epoch {:#04x} (expected {:#04x})",
        v.major,
        IxVersion::MAJOR_V1
      ),
      Self::UnsupportedMinor { actual, max_supported } => write!(
        f,
        "IxVersion: unsupported minor version {:#04x} (max supported {max_supported:#04x})",
        actual.minor
      ),
      Self::VersionMismatch { expected, actual } => write!(
        f,
        "IxVersion: expected [{:#04x}, {:#04x}], got [{:#04x}, {:#04x}]",
        expected.major, expected.minor, actual.major, actual.minor
      ),
      Self::Truncated { available } => {
        write!(f, "IxVersion: EOF, need 2 bytes, got {available}")
      },
    }
  }
}

impl std::error::Error for VersionError {}

impl IxVersion {
  /// Production `Ix 1.0` major epoch byte.
  pub const MAJOR_V1: u8 = 0x01;
  /// Reserved major byte prefix (`0xFF.*`) for local dev / experimental objects.
  pub const MAJOR_DEV: u8 = 0xFF;
  /// Current canonical `Ix 1.0` wire version (`[0x01, 0x00]`).
  pub const CURRENT: Self = Self { major: 0x01, minor: 0x00 };
  /// Exact encoded byte width.
  pub const WIRE_SIZE: usize = 2;

  /// Encode as exact `[major, minor]`.
  #[inline]
  pub const fn to_bytes(self) -> [u8; 2] {
    [self.major, self.minor]
  }

  /// Decode from exact `[major, minor]`.
  #[inline]
  pub const fn from_bytes(bytes: [u8; 2]) -> Self {
    Self { major: bytes[0], minor: bytes[1] }
  }

  /// Decode from the start of `bytes` without advancing any outer cursor.
  #[inline]
  pub fn read_at(bytes: &[u8], offset: usize) -> Result<Self, VersionError> {
    let available = bytes.len().saturating_sub(offset);
    if available < Self::WIRE_SIZE {
      return Err(VersionError::Truncated { available });
    }
    Ok(Self { major: bytes[offset], minor: bytes[offset + 1] })
  }

  /// True iff `self` falls in the permanently reserved dev range `0xFF.*`.
  #[inline]
  pub const fn is_dev(self) -> bool {
    self.major == Self::MAJOR_DEV
  }

  /// Validate that `self` belongs to production epoch `0x01.*`.
  #[inline]
  pub const fn validate_production(self) -> Result<Self, VersionError> {
    if self.major == Self::MAJOR_DEV {
      Err(VersionError::DevVersionRejected(self))
    } else if self.major != Self::MAJOR_V1 {
      Err(VersionError::UnsupportedMajor(self))
    } else {
      Ok(self)
    }
  }

  /// Validate `0x01.*` and enforce `minor <= max_supported`.
  #[inline]
  pub const fn validate_supported(
    self,
    max_supported: u8,
  ) -> Result<Self, VersionError> {
    match self.validate_production() {
      Ok(v) if v.minor > max_supported => {
        Err(VersionError::UnsupportedMinor { actual: v, max_supported })
      },
      other => other,
    }
  }

  /// Validate exact equality with `expected` (reporting `0xFF.*` distinctly).
  #[inline]
  pub const fn validate_exact(
    self,
    expected: Self,
  ) -> Result<Self, VersionError> {
    if self.major == Self::MAJOR_DEV {
      Err(VersionError::DevVersionRejected(self))
    } else if self.major == expected.major && self.minor == expected.minor {
      Ok(self)
    } else if self.major != expected.major {
      Err(VersionError::UnsupportedMajor(self))
    } else {
      Err(VersionError::VersionMismatch { expected, actual: self })
    }
  }

  /// True iff `from -> to` is a valid non-breaking `minor` bump within `0x01`.
  #[inline]
  pub const fn is_compatible_minor_bump(from: Self, to: Self) -> bool {
    from.major == Self::MAJOR_V1
      && to.major == Self::MAJOR_V1
      && from.minor <= to.minor
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn current_and_roundtrip() {
    assert_eq!(IxVersion::CURRENT.to_bytes(), [0x01, 0x00]);
    assert_eq!(
      IxVersion::CURRENT.validate_production(),
      Ok(IxVersion::CURRENT)
    );
    assert_eq!(
      IxVersion::read_at(&[0xE9, 0x08, 0x01, 0x00], 2),
      Ok(IxVersion::CURRENT)
    );
    assert_eq!(
      IxVersion::read_at(&[0x01], 0),
      Err(VersionError::Truncated { available: 1 })
    );
  }

  #[test]
  fn reject_dev_and_non_v1_majors() {
    for minor in 0..=u8::MAX {
      let dev = IxVersion { major: 0xFF, minor };
      assert!(dev.is_dev());
      assert_eq!(
        dev.validate_production(),
        Err(VersionError::DevVersionRejected(dev))
      );
    }
    for maj in [0x00u8, 0x02, 0x04, 0x05, 0xFE] {
      let v = IxVersion { major: maj, minor: 0x00 };
      assert_eq!(
        v.validate_production(),
        Err(VersionError::UnsupportedMajor(v))
      );
    }
    let future_minor = IxVersion { major: 0x01, minor: 0x01 };
    assert_eq!(future_minor.validate_production(), Ok(future_minor));
    assert_eq!(
      future_minor.validate_supported(0x00),
      Err(VersionError::UnsupportedMinor {
        actual: future_minor,
        max_supported: 0x00
      })
    );
    assert!(IxVersion::is_compatible_minor_bump(
      IxVersion::CURRENT,
      future_minor
    ));
    assert!(!IxVersion::is_compatible_minor_bump(
      future_minor,
      IxVersion::CURRENT
    ));
  }
}
