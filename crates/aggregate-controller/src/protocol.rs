//! The `ix_aggr` shapes, shared by every backend (`Ix/Aggr/Protocol.lean`).

use std::{
  env, fs,
  path::{Path, PathBuf},
};

/// Environment variable selecting an explicit compiled-aggregator `self_vk_adm`
/// trailer file appended to the 80-byte `allowed_blob`.
pub const SELF_ADM_ENV: &str = "IX_AGGR_SELF_ADM";

/// Environment variable naming the compiled aggregation artifact whose
/// adjacent `<path>.self-adm.bin` sidecar is loaded when [`SELF_ADM_ENV`] is
/// unset.
const COMPILED_AGGR_ENV: &str = "IX_AGGR_COMPILED_ARTIFACT";

/// Filename suffix appended to a compiled aggregation artifact path to form
/// its `self_vk_adm` sidecar (`<aggr>.self-adm.bin`).
pub const SELF_ADM_SIDECAR_SUFFIX: &str = ".self-adm.bin";

const SELF_ADM_HEADER_LEN: usize = 5;
const SELF_ADM_FLAGS_MASK: u8 = 0x3f;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChildKind {
  Ixvm,
  Aggr,
}

impl ChildKind {
  pub const fn code(self) -> u8 {
    match self {
      Self::Ixvm => 0,
      Self::Aggr => 1,
    }
  }
}

pub fn shape_code(left: ChildKind, right: Option<ChildKind>) -> u8 {
  match right {
    None => left.code(),
    Some(right) => 2 + 2 * left.code() + right.code(),
  }
}

pub fn structural_shape_code(left: ChildKind, right: ChildKind) -> u8 {
  6 + 2 * left.code() + right.code()
}

/// Shapes 13 and 14 (`Aggr.dischargeShapeCode`): a child that assumes its
/// role binding, and in slot 1 an IxVM proof of the `Binding` claim.
pub fn discharge_shape_code(child: ChildKind) -> u8 {
  13 + child.code()
}

/// Shape 15 (`Aggr.crossBindingShapeCode`): the structural fold of two
/// unconditional `CheckEnv` claims under their common literal class.
pub const CROSS_BINDING_SHAPE: u8 = 15;

/// Shape 16 (`Aggr.catalogShapeCode`): the join of two claims of different
/// literal classes, or of catalogs, into a `Catalog` claim.
pub const CATALOG_SHAPE: u8 = 16;

/// The packed Blake3 digest of `bytes`: eight little-endian `u32` words
/// (`MultiStark.digestGs`).
pub fn packed_digest(bytes: &[u8]) -> Vec<u64> {
  crate::streams::digest_key(bytes)
}

/// `MultiStark.serializeClaims`: the claim count, then each claim's
/// length and canonical words, all `u64` little-endian.
pub fn serialize_claims(claims: &[&[u64]]) -> Vec<u8> {
  let mut out = Vec::new();
  out.extend_from_slice(&(claims.len() as u64).to_le_bytes());
  for claim in claims {
    out.extend_from_slice(&(claim.len() as u64).to_le_bytes());
    for word in *claim {
      out.extend_from_slice(&word.to_le_bytes());
    }
  }
  out
}

/// Validate a `self_vk_adm` trailer appended to `allowed_blob`:
/// `flags (u8, bits 6..=7 zero) ‖ N (u16 LE, > 0) ‖ M (u16 LE, <= N) ‖
/// weights[N] (u16 LE) ‖ romWidths[M] (u16 LE)` (`5 + 2*N + 2*M` bytes).
pub fn validate_self_vk_adm(bytes: &[u8]) -> Result<(), String> {
  if bytes.len() < SELF_ADM_HEADER_LEN {
    return Err(format!(
      "self_vk_adm trailer too short: {} bytes (need at least {SELF_ADM_HEADER_LEN})",
      bytes.len()
    ));
  }
  let flags = bytes[0];
  if flags & !SELF_ADM_FLAGS_MASK != 0 {
    return Err(format!(
      "self_vk_adm trailer has reserved flag bits set: 0x{flags:02x}"
    ));
  }
  let n = usize::from(u16::from_le_bytes([bytes[1], bytes[2]]));
  if n == 0 {
    return Err("self_vk_adm trailer has zero circuit count N".into());
  }
  let m = usize::from(u16::from_le_bytes([bytes[3], bytes[4]]));
  if m > n {
    return Err(format!(
      "self_vk_adm trailer has romWidths count M={m} > circuit count N={n}"
    ));
  }
  let expected = SELF_ADM_HEADER_LEN + 2 * n + 2 * m;
  if bytes.len() != expected {
    return Err(format!(
      "self_vk_adm trailer length mismatch: got {} bytes, expected {expected} (N={n}, M={m})",
      bytes.len()
    ));
  }
  Ok(())
}

/// Sidecar path `<aggr_path>.self-adm.bin` for a compiled aggregation artifact.
pub fn self_vk_adm_sidecar_path(aggr_path: &Path) -> PathBuf {
  let mut os = aggr_path.as_os_str().to_os_string();
  os.push(SELF_ADM_SIDECAR_SUFFIX);
  PathBuf::from(os)
}

/// Read and validate a `self_vk_adm` trailer from disk.
pub fn read_self_vk_adm(path: &Path) -> Result<Vec<u8>, String> {
  let bytes =
    fs::read(path).map_err(|e| format!("read {}: {e}", path.display()))?;
  validate_self_vk_adm(&bytes).map_err(|e| format!("{}: {e}", path.display()))?;
  Ok(bytes)
}

/// Load the optional `self_vk_adm` trailer: [`SELF_ADM_ENV`] when set and
/// non-empty, otherwise the `<aggr_path>.self-adm.bin` sidecar (using
/// `aggr_path` when provided, else [`COMPILED_AGGR_ENV`]) if present on disk.
pub fn load_self_vk_adm(
  aggr_path: Option<&Path>,
) -> Result<Option<(PathBuf, Vec<u8>)>, String> {
  match env::var(SELF_ADM_ENV) {
    Ok(raw) => {
      let trimmed = raw.trim();
      if !trimmed.is_empty() {
        let path = PathBuf::from(trimmed);
        return Ok(Some((path.clone(), read_self_vk_adm(&path)?)));
      }
    },
    Err(env::VarError::NotPresent) => {},
    Err(e) => return Err(format!("{SELF_ADM_ENV}: {e}")),
  }
  let sidecar = match aggr_path {
    Some(path) => self_vk_adm_sidecar_path(path),
    None => match env::var(COMPILED_AGGR_ENV) {
      Ok(raw) => {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
          return Ok(None);
        }
        self_vk_adm_sidecar_path(Path::new(trimmed))
      },
      Err(env::VarError::NotPresent) => return Ok(None),
      Err(e) => return Err(format!("{COMPILED_AGGR_ENV}: {e}")),
    },
  };
  if sidecar.is_file() {
    Ok(Some((sidecar.clone(), read_self_vk_adm(&sidecar)?)))
  } else {
    Ok(None)
  }
}

/// `Aggr.allowedBlob`: both verifying-key digests with their entry indices.
pub fn allowed_blob(
  ixvm_key: &[u8],
  ixvm_index: u64,
  aggr_key: &[u8],
  aggr_index: u64,
) -> Vec<u8> {
  allowed_blob_with_self_adm(ixvm_key, ixvm_index, aggr_key, aggr_index, None)
}

/// `Aggr.allowedBlob` with an optional `self_vk_adm` trailer appended after
/// the 80-byte verifying-key header.
pub fn allowed_blob_with_self_adm(
  ixvm_key: &[u8],
  ixvm_index: u64,
  aggr_key: &[u8],
  aggr_index: u64,
  self_vk_adm: Option<&[u8]>,
) -> Vec<u8> {
  let trailer_len = self_vk_adm.map_or(0, <[u8]>::len);
  let mut out = Vec::with_capacity(80 + trailer_len);
  out.extend_from_slice(blake3::hash(ixvm_key).as_bytes());
  out.extend_from_slice(&ixvm_index.to_le_bytes());
  out.extend_from_slice(blake3::hash(aggr_key).as_bytes());
  out.extend_from_slice(&aggr_index.to_le_bytes());
  if let Some(trailer) = self_vk_adm {
    out.extend_from_slice(trailer);
  }
  out
}

/// The version of the aggregate cache-key layout.
pub const CACHE_VERSION: u64 = 2;

/// The claims and cache keys of a proof system whose claims are canonical
/// field words: the call channel, the entry index, then the packed digest
/// of the claim (IxVM) or of the identity blob and the claim (`ix_aggr`).
pub struct WordIdentity {
  /// The call namespace of both entries: 0 in legacy Aiur, 1 in formal.
  pub channel: u64,
  pub ixvm_index: u64,
  pub aggr_index: u64,
  pub allowed: Vec<u8>,
  aggr_key_digest: [u8; 32],
  /// The FRI parameters of `ix_aggr` proofs, which the verifying key does
  /// not bind, so a cache entry from other parameters is never reused.
  fri_bytes: Vec<u8>,
}

impl WordIdentity {
  pub fn new(
    channel: u64,
    ixvm_key: &[u8],
    ixvm_index: u64,
    aggr_key: &[u8],
    aggr_index: u64,
    fri_bytes: Vec<u8>,
  ) -> Self {
    Self::new_with_self_adm(
      channel, ixvm_key, ixvm_index, aggr_key, aggr_index, fri_bytes, None,
    )
  }

  pub fn new_with_self_adm(
    channel: u64,
    ixvm_key: &[u8],
    ixvm_index: u64,
    aggr_key: &[u8],
    aggr_index: u64,
    fri_bytes: Vec<u8>,
    self_vk_adm: Option<&[u8]>,
  ) -> Self {
    Self {
      channel,
      ixvm_index,
      aggr_index,
      allowed: allowed_blob_with_self_adm(
        ixvm_key,
        ixvm_index,
        aggr_key,
        aggr_index,
        self_vk_adm,
      ),
      aggr_key_digest: *blake3::hash(aggr_key).as_bytes(),
      fri_bytes,
    }
  }
}

impl crate::backend::Identity for WordIdentity {
  type Claim = Vec<u64>;

  fn outer_claim(&self, kind: ChildKind, claim_bytes: &[u8]) -> Vec<u64> {
    let mut claim = vec![self.channel];
    match kind {
      ChildKind::Ixvm => claim.push(self.ixvm_index),
      ChildKind::Aggr => {
        claim.push(self.aggr_index);
        claim.extend(packed_digest(&self.allowed));
      },
    }
    claim.extend(packed_digest(claim_bytes));
    claim
  }

  fn claims_bytes(&self, outer: &Vec<u64>) -> Vec<u8> {
    serialize_claims(&[outer])
  }

  fn cache_key(&self, outer: &Vec<u64>) -> ix_common::address::Address {
    let mut bytes = Vec::with_capacity(8 + 32 + self.fri_bytes.len() + 256);
    bytes.extend_from_slice(&CACHE_VERSION.to_le_bytes());
    bytes.extend_from_slice(&self.aggr_key_digest);
    bytes.extend_from_slice(&self.fri_bytes);
    bytes.extend(serialize_claims(&[outer]));
    ix_common::address::Address::hash(&bytes)
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::backend::Identity;

  fn sample_trailer(flags: u8, weights: &[u16], rom_widths: &[u16]) -> Vec<u8> {
    let mut out =
      Vec::with_capacity(SELF_ADM_HEADER_LEN + 2 * weights.len() + 2 * rom_widths.len());
    out.push(flags);
    out.extend_from_slice(&(weights.len() as u16).to_le_bytes());
    out.extend_from_slice(&(rom_widths.len() as u16).to_le_bytes());
    for &w in weights {
      out.extend_from_slice(&w.to_le_bytes());
    }
    for &r in rom_widths {
      out.extend_from_slice(&r.to_le_bytes());
    }
    out
  }

  #[test]
  fn self_vk_adm_validation_enforces_header_and_length() {
    let valid = sample_trailer(0x27, &[1, 2, 17], &[3, 10]);
    assert_eq!(valid.len(), 5 + 2 * 3 + 2 * 2);
    assert!(validate_self_vk_adm(&valid).is_ok());
    assert!(validate_self_vk_adm(&sample_trailer(0x00, &[4], &[])).is_ok());
    assert!(validate_self_vk_adm(&sample_trailer(0x3f, &[4, 5], &[3, 8])).is_ok());

    assert!(validate_self_vk_adm(&[]).is_err());
    assert!(validate_self_vk_adm(&[0, 1, 0, 0]).is_err());
    assert!(validate_self_vk_adm(&sample_trailer(0x40, &[1], &[])).is_err());
    assert!(validate_self_vk_adm(&sample_trailer(0x80, &[1], &[])).is_err());
    assert!(validate_self_vk_adm(&sample_trailer(0x03, &[], &[])).is_err());
    assert!(validate_self_vk_adm(&sample_trailer(0x03, &[1], &[3, 8])).is_err());

    let mut short = valid.clone();
    short.pop();
    assert!(validate_self_vk_adm(&short).is_err());
    let mut long = valid;
    long.push(0);
    assert!(validate_self_vk_adm(&long).is_err());
  }

  #[test]
  fn allowed_blob_and_identity_append_optional_self_vk_adm() {
    let trailer = sample_trailer(0x03, &[2, 5], &[3]);
    let base = allowed_blob(b"ixvm", 1, b"aggr", 2);
    assert_eq!(base.len(), 80);
    assert_eq!(
      base,
      allowed_blob_with_self_adm(b"ixvm", 1, b"aggr", 2, None)
    );
    let ext = allowed_blob_with_self_adm(b"ixvm", 1, b"aggr", 2, Some(&trailer));
    assert_eq!(ext.len(), 80 + trailer.len());
    assert_eq!(&ext[..80], base.as_slice());
    assert_eq!(&ext[80..], trailer.as_slice());

    let id_base = WordIdentity::new(1, b"ixvm", 1, b"aggr", 2, vec![9]);
    let id_ext = WordIdentity::new_with_self_adm(
      1,
      b"ixvm",
      1,
      b"aggr",
      2,
      vec![9],
      Some(&trailer),
    );
    let c_base = id_base.outer_claim(ChildKind::Aggr, b"claim");
    let c_ext = id_ext.outer_claim(ChildKind::Aggr, b"claim");
    assert_eq!(c_base[..2], c_ext[..2]);
    assert_ne!(c_base[2..10], c_ext[2..10]);
    assert_eq!(c_base[10..], c_ext[10..]);
    assert_ne!(id_base.cache_key(&c_base), id_ext.cache_key(&c_ext));
  }
}
