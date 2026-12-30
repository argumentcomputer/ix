//! Outer 2-byte `Ix 0.6.0` ("Bourbaki") wire version (`[major, minor]`).
//!
//! Mirrors `Ix/Version.lean` rule for rule (standard SemVer):
//! - `CURRENT = [0x00, 0x06]` (`CODENAME = "Bourbaki"`).
//! - During `0.x` (`major == 0x00`), each `0.minor` (`0.5`, `0.6`, `0.7`, ...)
//!   is its own breaking epoch; `0.minor.patch` (`0.6.x`) is strictly off-wire.
//! - Starting at `1.0` (`major >= 0x01`, reserved until production-ready),
//!   `major` is the breaking epoch and `minor <= max_supported` is compatible.
//! - `0xFF.*` is permanently reserved for local dev / experimental objects and
//!   is rejected fail-closed in production.

use core::fmt;

/// Outer 2-byte `Ix` wire version `[major, minor]`.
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
  /// Major byte does not match `MAJOR_CURRENT`.
  UnsupportedMajor(IxVersion),
  /// Minor byte exceeds caller's maximum supported minor version.
  UnsupportedMinor { actual: IxVersion, max_supported: u8 },
  /// Exact version mismatch (including `0.x` minor epoch mismatch).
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
        IxVersion::MAJOR_CURRENT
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
  /// Current production major epoch byte (`0x00` during `0.x`).
  pub const MAJOR_CURRENT: u8 = 0x00;
  /// Current production minor version byte (`0x06` for `Ix 0.6.0` "Bourbaki").
  pub const MINOR_CURRENT: u8 = 0x06;
  /// Release codename for the current wire version.
  pub const CODENAME: &'static str = "Bourbaki";
  /// Future `Ix 1.0` major epoch byte (reserved until production-ready).
  pub const MAJOR_V1: u8 = 0x01;
  /// Reserved major byte prefix (`0xFF.*`) for local dev / experimental objects.
  pub const MAJOR_DEV: u8 = 0xFF;
  /// Current canonical `Ix 0.6.0` ("Bourbaki") wire version (`[0x00, 0x06]`).
  pub const CURRENT: Self =
    Self { major: Self::MAJOR_CURRENT, minor: Self::MINOR_CURRENT };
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

  /// Validate that `self` matches the current production SemVer epoch.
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

  /// Validate `MAJOR_CURRENT.*`, enforce `minor <= max_supported`, and
  /// (during `0.x`) reject older minor epochs (`minor < MINOR_CURRENT`).
  #[inline]
  pub const fn validate_supported(
    self,
    max_supported: u8,
  ) -> Result<Self, VersionError> {
    if self.major == Self::MAJOR_DEV {
      Err(VersionError::DevVersionRejected(self))
    } else if self.major != Self::MAJOR_CURRENT {
      Err(VersionError::UnsupportedMajor(self))
    } else if self.minor > max_supported {
      Err(VersionError::UnsupportedMinor { actual: self, max_supported })
    } else if Self::MAJOR_CURRENT == 0x00 && self.minor < Self::MINOR_CURRENT {
      Err(VersionError::VersionMismatch {
        expected: Self::CURRENT,
        actual: self,
      })
    } else {
      Ok(self)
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

  /// Alpha-stage wire compatibility (`0.x`): strict exact-match only
  /// (`!from.is_dev() && from.major == to.major && from.minor == to.minor`).
  /// Post-`1.0` cross-version compatibility rules are deferred until `1.0`.
  #[inline]
  pub const fn is_compatible_semver(from: Self, to: Self) -> bool {
    !from.is_dev() && from.major == to.major && from.minor == to.minor
  }

  /// Alias for [`Self::is_compatible_semver`] (exact-match only during `0.x` alpha).
  #[inline]
  pub const fn is_compatible_minor_bump(from: Self, to: Self) -> bool {
    Self::is_compatible_semver(from, to)
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn current_and_roundtrip() {
    assert_eq!(IxVersion::CURRENT.to_bytes(), [0x00, 0x06]);
    assert_eq!(IxVersion::CODENAME, "Bourbaki");
    assert_eq!(
      IxVersion::CURRENT.validate_production(),
      Ok(IxVersion::CURRENT)
    );
    assert_eq!(
      IxVersion::CURRENT.validate_supported(0x06),
      Ok(IxVersion::CURRENT)
    );
    assert_eq!(
      IxVersion::read_at(&[0xE9, 0x08, 0x00, 0x06], 2),
      Ok(IxVersion::CURRENT)
    );
    assert_eq!(
      IxVersion::read_at(&[0x00], 0),
      Err(VersionError::Truncated { available: 1 })
    );
  }

  #[test]
  fn reject_dev_wrong_majors_and_semver_rules() {
    for minor in 0..=u8::MAX {
      let dev = IxVersion { major: 0xFF, minor };
      assert!(dev.is_dev());
      assert_eq!(
        dev.validate_production(),
        Err(VersionError::DevVersionRejected(dev))
      );
    }
    for maj in [0x01u8, 0x02, 0x04, 0x05, 0xFE] {
      let v = IxVersion { major: maj, minor: 0x00 };
      assert_eq!(
        v.validate_production(),
        Err(VersionError::UnsupportedMajor(v))
      );
    }
    let v05 = IxVersion { major: 0x00, minor: 0x05 };
    let v07 = IxVersion { major: 0x00, minor: 0x07 };
    assert_eq!(
      v05.validate_production(),
      Err(VersionError::VersionMismatch {
        expected: IxVersion::CURRENT,
        actual: v05
      })
    );
    assert_eq!(
      v05.validate_supported(0x06),
      Err(VersionError::VersionMismatch {
        expected: IxVersion::CURRENT,
        actual: v05
      })
    );
    assert_eq!(
      v07.validate_production(),
      Err(VersionError::VersionMismatch {
        expected: IxVersion::CURRENT,
        actual: v07
      })
    );
    assert_eq!(
      v07.validate_supported(0x06),
      Err(VersionError::UnsupportedMinor { actual: v07, max_supported: 0x06 })
    );
    assert!(IxVersion::is_compatible_semver(
      IxVersion::CURRENT,
      IxVersion::CURRENT
    ));
    assert!(!IxVersion::is_compatible_semver(IxVersion::CURRENT, v07));
    assert!(!IxVersion::is_compatible_semver(v05, IxVersion::CURRENT));
    let v10 = IxVersion { major: 0x01, minor: 0x00 };
    let v11 = IxVersion { major: 0x01, minor: 0x01 };
    assert!(!IxVersion::is_compatible_semver(v10, v11));
    assert!(!IxVersion::is_compatible_semver(v11, v10));
    assert!(!IxVersion::is_compatible_minor_bump(
      IxVersion { major: 0x02, minor: 0x00 },
      IxVersion { major: 0x02, minor: 0x01 }
    ));
    assert!(!IxVersion::is_compatible_semver(
      v10,
      IxVersion { major: 0x02, minor: 0x00 }
    ));
    assert!(!IxVersion::is_compatible_semver(
      IxVersion { major: 0xFF, minor: 0x00 },
      IxVersion { major: 0xFF, minor: 0x00 }
    ));
  }
}
