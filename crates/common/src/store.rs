//! Side-by-side `v0.5` (read-only archive) and `v1.0` (`B2M16` 64-byte)
//! content-addressed object store with `E9 00..03` container framing.
//!
//! Layout under a store root directory:
//! - `v10/<b0>/<b1>/<b2>/<122-hex>`: read/write `Ix 1.0` objects addressed by
//!   64-byte `B2M16` ([`AddressV1`]).
//! - `v05/<b0>/<b1>/<b2>/<58-hex>`: read-only `v0.5` archive objects addressed
//!   by 32-byte [`Address`] (fallback: legacy flat `<b0>/<b1>/<b2>/<58-hex>`
//!   under the store root).
//!
//! Writes strictly target `v10/`. There is intentionally no `write_v05` method.
//! Container headers follow `Ix.TagRegistry` Bank `0xE9`:
//! - `0xE9 0x00`: `.ixe` environment (`IxeEnv`)
//! - `0xE9 0x01`: `.ixs` slab (`IxsSlab`)
//! - `0xE9 0x02`: `.ixsp` slab index (`IxspSlabIndex`)
//! - `0xE9 0x03`: Git pointer (`GitPointer`)
//!
//! Each header is followed by the 2-byte [`IxVersion`] (`[0x00, 0x06]`).

use core::fmt;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process;
use std::time::{SystemTime, UNIX_EPOCH};

use crate::address::{AddressV05, AddressV1};
use crate::version::{IxVersion, VersionError};

/// `Ix.TagRegistry` Bank `0xE9` storage/container object kinds (`00..03`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum StoreObjectKind {
  /// `E9 00`: anonymous/metadata `.ixe` environment container.
  IxeEnv = 0x00,
  /// `E9 01`: `.ixs` slab container.
  IxsSlab = 0x01,
  /// `E9 02`: `.ixsp` slab index container.
  IxspSlabIndex = 0x02,
  /// `E9 03`: Git pointer record.
  GitPointer = 0x03,
}

impl StoreObjectKind {
  /// Exact 2-byte `TagN(4)` prefix (`[0xE9, kind]`).
  #[inline]
  pub const fn tag_bytes(self) -> [u8; 2] {
    [0xE9, self as u8]
  }

  /// Exact 4-byte versioned header (`[0xE9, kind, major, minor]`).
  #[inline]
  pub const fn header_bytes(self, ver: IxVersion) -> [u8; 4] {
    [0xE9, self as u8, ver.major, ver.minor]
  }

  /// Decode a `StoreObjectKind` from its 2-byte `TagN(4)` prefix.
  #[inline]
  pub const fn from_tag_bytes(tag: [u8; 2]) -> Option<Self> {
    if tag[0] != 0xE9 {
      return None;
    }
    match tag[1] {
      0x00 => Some(Self::IxeEnv),
      0x01 => Some(Self::IxsSlab),
      0x02 => Some(Self::IxspSlabIndex),
      0x03 => Some(Self::GitPointer),
      _ => None,
    }
  }
}

/// Exact byte width of an `E9 00..03` versioned header.
pub const CONTAINER_HEADER_SIZE: usize = 4;

/// Structured fail-closed error for [`DualStore`] and container framing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StoreError {
  /// Container shorter than the 4-byte `E9 xx major minor` header.
  TruncatedHeader(usize),
  /// First byte is not `0xE9` or second byte is not in `0x00..=0x03`.
  InvalidContainerTag([u8; 2]),
  /// Decoded container kind did not match the caller's expected kind.
  UnexpectedContainerKind {
    expected: StoreObjectKind,
    actual: StoreObjectKind,
  },
  /// Version check failed (`0xFF.*` dev, unsupported major, or `0.x`/future minor mismatch).
  Version(VersionError),
  /// Stored bytes did not hash to the requested content address.
  DigestMismatch { expected: String, actual: String },
  /// Requested object was not found in the store.
  NotFound(String),
  /// Underlying filesystem error.
  Io(String),
}

impl fmt::Display for StoreError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::TruncatedHeader(n) => {
        write!(f, "store: truncated E9 header (need 4 bytes, got {n})")
      },
      Self::InvalidContainerTag(t) => {
        write!(f, "store: invalid E9 container tag [{:#04x}, {:#04x}]", t[0], t[1])
      },
      Self::UnexpectedContainerKind { expected, actual } => write!(
        f,
        "store: expected container {expected:?}, got {actual:?}"
      ),
      Self::Version(e) => write!(f, "store: {e}"),
      Self::DigestMismatch { expected, actual } => write!(
        f,
        "store: content digest mismatch (expected {expected}, got {actual})"
      ),
      Self::NotFound(addr) => write!(f, "store: object not found: {addr}"),
      Self::Io(msg) => write!(f, "store: I/O error: {msg}"),
    }
  }
}

impl std::error::Error for StoreError {}

impl From<io::Error> for StoreError {
  fn from(err: io::Error) -> Self {
    Self::Io(err.to_string())
  }
}

/// Frame `payload` with `[0xE9, kind, major, minor]`.
pub fn wrap_container(
  kind: StoreObjectKind,
  ver: IxVersion,
  payload: &[u8],
) -> Vec<u8> {
  let mut out = Vec::with_capacity(CONTAINER_HEADER_SIZE + payload.len());
  out.extend_from_slice(&kind.header_bytes(ver));
  out.extend_from_slice(payload);
  out
}

/// Parse and validate an `E9 00..03` container header, returning
/// `(kind, version, payload)`. Rejects `0xFF.*` dev versions, unsupported
/// majors, `0.x` minor mismatches, unknown kinds, and truncated inputs.
pub fn unwrap_container(
  bytes: &[u8],
  max_minor: Option<u8>,
) -> Result<(StoreObjectKind, IxVersion, &[u8]), StoreError> {
  if bytes.len() < CONTAINER_HEADER_SIZE {
    return Err(StoreError::TruncatedHeader(bytes.len()));
  }
  let tag = [bytes[0], bytes[1]];
  let kind = StoreObjectKind::from_tag_bytes(tag)
    .ok_or(StoreError::InvalidContainerTag(tag))?;
  let ver = IxVersion::read_at(bytes, 2).map_err(StoreError::Version)?;
  let ver = match max_minor {
    Some(m) => ver.validate_supported(m),
    None => ver.validate_production(),
  }
  .map_err(StoreError::Version)?;
  Ok((kind, ver, &bytes[CONTAINER_HEADER_SIZE..]))
}

/// Parse and validate an `E9 00..03` container enforcing an exact `expected` kind.
pub fn unwrap_container_kind(
  expected: StoreObjectKind,
  bytes: &[u8],
  max_minor: Option<u8>,
) -> Result<(IxVersion, &[u8]), StoreError> {
  let (actual, ver, payload) = unwrap_container(bytes, max_minor)?;
  if actual != expected {
    return Err(StoreError::UnexpectedContainerKind { expected, actual });
  }
  Ok((ver, payload))
}

/// Side-by-side content-addressed store: writable `v10/` (`B2M16` 64 B) and
/// strictly read-only `v05/` archive (`v0.5` 32 B + flat legacy fallback).
#[derive(Clone, Debug)]
pub struct DualStore {
  root: PathBuf,
}

impl DualStore {
  /// Open or prepare a side-by-side store rooted at `root`.
  pub fn new(root: impl Into<PathBuf>) -> Self {
    Self { root: root.into() }
  }

  /// Root directory of this store.
  pub fn root(&self) -> &Path {
    &self.root
  }

  /// Directory containing writable `v1.0` `B2M16` objects.
  pub fn v10_dir(&self) -> PathBuf {
    self.root.join("v10")
  }

  /// Directory containing the read-only `v0.5` archive.
  pub fn v05_dir(&self) -> PathBuf {
    self.root.join("v05")
  }

  fn sharded_path(base: &Path, hex: &str) -> PathBuf {
    base
      .join(&hex[0..2])
      .join(&hex[2..4])
      .join(&hex[4..6])
      .join(&hex[6..])
  }

  /// Path for a `v1.0` object under `v10/<b0>/<b1>/<b2>/<122-hex>`.
  pub fn path_v10(&self, addr: &AddressV1) -> PathBuf {
    let hex = addr.hex();
    Self::sharded_path(&self.v10_dir(), &hex)
  }

  /// Primary archive path for a `v0.5` object under `v05/<b0>/<b1>/<b2>/<58-hex>`.
  pub fn path_v05_archive(&self, addr: &AddressV05) -> PathBuf {
    let hex = addr.hex();
    Self::sharded_path(&self.v05_dir(), &hex)
  }

  /// Legacy flat pre-side-by-side path `<root>/<b0>/<b1>/<b2>/<58-hex>`.
  pub fn path_v05_legacy_flat(&self, addr: &AddressV05) -> PathBuf {
    let hex = addr.hex();
    Self::sharded_path(&self.root, &hex)
  }

  fn publish(path: &Path, bytes: &[u8]) -> Result<(), StoreError> {
    if let Some(parent) = path.parent() {
      fs::create_dir_all(parent)?;
    }
    let pid = process::id();
    let nanos = SystemTime::now()
      .duration_since(UNIX_EPOCH)
      .unwrap_or_default()
      .as_nanos();
    let tmp_name = format!(
      "{}.tmp.{pid}.{nanos}",
      path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("obj")
    );
    let tmp_path = path.with_file_name(tmp_name);
    fs::write(&tmp_path, bytes)?;
    fs::rename(&tmp_path, path)?;
    Ok(())
  }

  /// Write `bytes` to `v10/`, keyed by its `B2M16` content address.
  pub fn write_v10(&self, bytes: &[u8]) -> Result<AddressV1, StoreError> {
    let addr = AddressV1::hash(bytes);
    self.write_v10_at(&addr, bytes)?;
    Ok(addr)
  }

  /// Write `bytes` to `v10/` under an explicit `AddressV1` key (e.g. a Merkle root).
  pub fn write_v10_at(
    &self,
    addr: &AddressV1,
    bytes: &[u8],
  ) -> Result<(), StoreError> {
    let path = self.path_v10(addr);
    Self::publish(&path, bytes)
  }

  /// Wrap `payload` in `[0xE9, kind, 0x00, 0x06]` and store it in `v10/`.
  pub fn write_v10_container(
    &self,
    kind: StoreObjectKind,
    payload: &[u8],
  ) -> Result<AddressV1, StoreError> {
    let framed = wrap_container(kind, IxVersion::CURRENT, payload);
    self.write_v10(&framed)
  }

  /// True iff a `v1.0` object exists at `addr`.
  pub fn exists_v10(&self, addr: &AddressV1) -> bool {
    self.path_v10(addr).is_file()
  }

  /// Read raw bytes from `v10/` without recomputing the hash.
  pub fn read_v10(&self, addr: &AddressV1) -> Result<Vec<u8>, StoreError> {
    let path = self.path_v10(addr);
    match fs::read(&path) {
      Ok(bytes) => Ok(bytes),
      Err(e) if e.kind() == io::ErrorKind::NotFound => {
        Err(StoreError::NotFound(addr.hex()))
      },
      Err(e) => Err(e.into()),
    }
  }

  /// Read raw bytes from `v10/` and verify their `B2M16` digest equals `addr`.
  pub fn read_v10_verified(
    &self,
    addr: &AddressV1,
  ) -> Result<Vec<u8>, StoreError> {
    let bytes = self.read_v10(addr)?;
    let actual = AddressV1::hash(&bytes);
    if actual != *addr {
      return Err(StoreError::DigestMismatch {
        expected: addr.hex(),
        actual: actual.hex(),
      });
    }
    Ok(bytes)
  }

  /// Read, digest-verify, and unwrap an `E9 00..03` container from `v10/`.
  pub fn read_v10_container(
    &self,
    expected_kind: StoreObjectKind,
    addr: &AddressV1,
    max_minor: Option<u8>,
  ) -> Result<(IxVersion, Vec<u8>), StoreError> {
    let bytes = self.read_v10_verified(addr)?;
    let (ver, payload) = unwrap_container_kind(expected_kind, &bytes, max_minor)?;
    Ok((ver, payload.to_vec()))
  }

  fn resolve_v05_path(&self, addr: &AddressV05) -> Option<PathBuf> {
    let archived = self.path_v05_archive(addr);
    if archived.is_file() {
      return Some(archived);
    }
    let flat = self.path_v05_legacy_flat(addr);
    if flat.is_file() {
      return Some(flat);
    }
    None
  }

  /// True iff a read-only `v0.5` object exists under `v05/` or flat legacy layout.
  pub fn exists_v05_archive(&self, addr: &AddressV05) -> bool {
    self.resolve_v05_path(addr).is_some()
  }

  /// Read a legacy `v0.5` archive object strictly read-only.
  pub fn read_v05_archive(&self, addr: &AddressV05) -> Result<Vec<u8>, StoreError> {
    let Some(path) = self.resolve_v05_path(addr) else {
      return Err(StoreError::NotFound(addr.hex()));
    };
    Ok(fs::read(path)?)
  }

  /// Read a legacy `v0.5` archive object and verify its digest equals `addr`.
  pub fn read_v05_archive_verified(
    &self,
    addr: &AddressV05,
  ) -> Result<Vec<u8>, StoreError> {
    let bytes = self.read_v05_archive(addr)?;
    let actual = AddressV05::hash(&bytes);
    if actual != *addr {
      return Err(StoreError::DigestMismatch {
        expected: addr.hex(),
        actual: actual.hex(),
      });
    }
    Ok(bytes)
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  fn temp_store(label: &str) -> DualStore {
    let nanos = SystemTime::now()
      .duration_since(UNIX_EPOCH)
      .unwrap_or_default()
      .as_nanos();
    let dir = std::env::temp_dir().join(format!(
      "ix-dual-store-{label}-{}-{nanos}",
      process::id()
    ));
    DualStore::new(dir)
  }

  #[test]
  fn container_roundtrip_and_fail_closed() {
    let kinds = [
      StoreObjectKind::IxeEnv,
      StoreObjectKind::IxsSlab,
      StoreObjectKind::IxspSlabIndex,
      StoreObjectKind::GitPointer,
    ];
    for kind in kinds {
      let payload = b"ixon-v10-payload";
      let framed = wrap_container(kind, IxVersion::CURRENT, payload);
      assert_eq!(&framed[..4], &[0xE9, kind as u8, 0x00, 0x06]);
      let (ver, got) = unwrap_container_kind(kind, &framed, Some(IxVersion::MINOR_CURRENT)).unwrap();
      assert_eq!(ver, IxVersion::CURRENT);
      assert_eq!(got, payload);
    }
    // Wrong kind rejected.
    let env_framed = wrap_container(StoreObjectKind::IxeEnv, IxVersion::CURRENT, b"x");
    assert!(matches!(
      unwrap_container_kind(StoreObjectKind::IxsSlab, &env_framed, None),
      Err(StoreError::UnexpectedContainerKind {
        expected: StoreObjectKind::IxsSlab,
        actual: StoreObjectKind::IxeEnv
      })
    ));
    // Dev version 0xFF.00 rejected.
    let dev_framed =
      wrap_container(StoreObjectKind::IxeEnv, IxVersion { major: 0xFF, minor: 0 }, b"x");
    assert!(matches!(
      unwrap_container(&dev_framed, None),
      Err(StoreError::Version(VersionError::DevVersionRejected(_)))
    ));
    // Invalid tag rejected (e.g. legacy 0xE5).
    assert!(matches!(
      unwrap_container(&[0xE5, 0x00, 0x00, 0x06], None),
      Err(StoreError::InvalidContainerTag([0xE5, 0x00]))
    ));
    // Truncated header rejected.
    assert_eq!(
      unwrap_container(&[0xE9, 0x00, 0x00], None),
      Err(StoreError::TruncatedHeader(3))
    );
  }

  #[test]
  fn side_by_side_v05_readonly_and_v10_rw() {
    let store = temp_store("rw");
    let _ = fs::remove_dir_all(store.root());

    // Seed a v0.5 archive object directly (no write_v05 API exists).
    let v05_bytes = b"legacy-v05-constant-bytes";
    let v05_addr = AddressV05::hash(v05_bytes);
    let v05_path = store.path_v05_archive(&v05_addr);
    fs::create_dir_all(v05_path.parent().unwrap()).unwrap();
    fs::write(&v05_path, v05_bytes).unwrap();

    // Seed a flat legacy v0.5 object directly under root.
    let flat_bytes = b"legacy-flat-v05-object";
    let flat_addr = AddressV05::hash(flat_bytes);
    let flat_path = store.path_v05_legacy_flat(&flat_addr);
    fs::create_dir_all(flat_path.parent().unwrap()).unwrap();
    fs::write(&flat_path, flat_bytes).unwrap();

    assert!(store.exists_v05_archive(&v05_addr));
    assert_eq!(
      store.read_v05_archive_verified(&v05_addr).unwrap(),
      v05_bytes
    );
    assert_eq!(
      store.read_v05_archive_verified(&flat_addr).unwrap(),
      flat_bytes
    );

    // Write & verify v1.0 container (B2M16 64-byte path under v10/).
    let v10_addr = store
      .write_v10_container(StoreObjectKind::IxeEnv, v05_bytes)
      .unwrap();
    assert!(store.path_v10(&v10_addr).starts_with(store.v10_dir()));
    let (ver, payload) = store
      .read_v10_container(StoreObjectKind::IxeEnv, &v10_addr, Some(IxVersion::MINOR_CURRENT))
      .unwrap();
    assert_eq!(ver, IxVersion::CURRENT);
    assert_eq!(payload, v05_bytes);

    // Corrupt v1.0 file and ensure verified read fails closed.
    let mut bad = store.read_v10(&v10_addr).unwrap();
    bad[0] ^= 0x01;
    fs::write(store.path_v10(&v10_addr), &bad).unwrap();
    assert!(matches!(
      store.read_v10_verified(&v10_addr),
      Err(StoreError::DigestMismatch { .. })
    ));

    // Corrupt v0.5 archive file and ensure verified read fails closed.
    let mut bad_v05 = v05_bytes.to_vec();
    bad_v05[0] ^= 0x01;
    fs::write(&v05_path, &bad_v05).unwrap();
    assert!(matches!(
      store.read_v05_archive_verified(&v05_addr),
      Err(StoreError::DigestMismatch { .. })
    ));

    let _ = fs::remove_dir_all(store.root());
  }
}
