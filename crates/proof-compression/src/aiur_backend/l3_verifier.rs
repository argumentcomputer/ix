//! Standalone verifier and envelope codec for legacy Aiur L3
//! (`ix legacy` / `--aiur-stages`) pairing-based PLONK proofs.
//!
//! **Legacy pairing disclaimer (unsupported in production):** BN254 (`~100`b
//! classical exTNFS / `0`b PQ) and BLS12-381 (`~113.4`b classical limited by
//! Cheon's attack on Filecoin `challenge_19` `2^28 - 2` setup — **not**
//! 128-bit — and `0`b PQ) L3 envelopes (`IXL3BN1\0` / `IXL3BL1\0`) are
//! refused by `ix verify` unless `--allow-legacy` is passed
//! (`docs/legacy-pairing.md`). Production proofs use transparent Endpoint 1
//! STARK shrinking (`ix compress --stark` / `--stark-zk`).
//!
//! # Public-input derivation specification
//!
//! Both L3 (`CompressGL`) and L4 (`CompressGLFixed`) prove a two-layer
//! `CompressWrap` statement over the root `ix_aggr` claim row:
//!
//! 1. **Claim digest**: `claim_digest = BLAKE3(claim_bytes)` (32 bytes).
//! 2. **Root `ix_aggr` claims bytes** (160 bytes, 20 little-endian `u64` words):
//!    `u64le(1) ‖ u64le(18) ‖ root_statement_prefix[0..10] ‖ pack_u32_le(claim_digest)[0..8]`,
//!    where every word of `root_statement_prefix` is canonical (`< p_GL = 2^64 - 2^32 + 1`),
//!    and `pack_u32_le(d)[i] = u32::from_le_bytes(d[4*i .. 4*i+4]) as u64`.
//! 3. **Layer 1 (`CompressWrap`) root statement**:
//!    `root_claims_digest = BLAKE3(root_claims_bytes)` (32 bytes),
//!    `S_root = BLAKE3("ix/compress-wrap/v1\0" ‖ root_vk_blake3 ‖ root_claims_digest)` (32 bytes).
//! 4. **Wrapper claims bytes** (160 bytes, 20 little-endian `u64` words):
//!    `u64le(1) ‖ u64le(18) ‖ wrap_claim_prefix[0..2] ‖ [0u64; 8] ‖ pack_u32_le(S_root)[0..8]`.
//! 5. **Layer 2 (`CompressGL` / `CompressGLFixed`) terminal statement**:
//!    `wrap_claims_digest = BLAKE3(wrap_claims_bytes)` (32 bytes),
//!    `S = BLAKE3("ix/compress-wrap/v1\0" ‖ wrap_key_blake3 ‖ wrap_claims_digest)` (32 bytes).
//! 6. **Terminal PLONK public inputs** (two little-endian 128-bit scalar limbs):
//!    `stmt_low  = u128::from_le_bytes(S[0..16])`,
//!    `stmt_high = u128::from_le_bytes(S[16..32])`.
//!
//! All keys, prefixes, anchors, and the terminal verifying key digest MUST be
//! independently pinned in [`L3VerifierPins`] — never read from untrusted proof
//! bytes or prover directories. Verification runs directly in pure Rust via
//! [`super::plonk::native::verifier`] with zero Go or CGo dependencies.

use super::{
  AiurCurve, compress_gl::WrapPolicy, pairing::final_program, plonk::native,
};
use crate::kzg::{
  Curve, CurveScalar, KzgCurve,
  curve::{Bls12381 as Bls12381Curve, Bn254 as Bn254Curve},
  setup::SetupClass,
  srs::{filecoin::filecoin_anchors, ignition::ignition_parameters},
};
use multi_stark::{p3_field::PrimeField64, types::Val};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use stark_verifier::compress_wrap::{self, Statement};
use std::{
  fs,
  io::Read,
  path::{Component, Path, PathBuf},
};

/// 4-byte family prefix shared by all Aiur L3 compressed proof payloads.
pub const L3_PROOF_FAMILY_PREFIX: &[u8; 4] = b"IXL3";

/// 8-byte envelope tag for BN254 Aiur L3 PLONK proofs.
pub const L3_BN254_PROOF_TAG: &[u8; 8] = b"IXL3BN1\0";

/// 8-byte envelope tag for BLS12-381 Aiur L3 PLONK proofs.
pub const L3_BLS12_381_PROOF_TAG: &[u8; 8] = b"IXL3BL1\0";

/// Maximum accepted native PLONK proof byte length (1 MiB).
pub const MAX_L3_PROOF_BYTES: usize = 1 << 20;

/// Maximum accepted JSON verifier bundle byte length (2 MiB).
const MAX_BUNDLE_BYTES: usize = 2 << 20;

/// Canonical JSON format identifier for pinned L3 verifier bundles.
pub const L3_VERIFIER_BUNDLE_FORMAT: &str = "ix-l3-verifier-v1";

/// Domain separator used in both layers of `CompressWrap` statement hashing.
pub const STATEMENT_DOMAIN: &[u8; 20] = compress_wrap::STATEMENT_DOMAIN;

const ENVELOPE_HEADER_BYTES: usize = 8 + 32;

/// Whether `bytes` begins with the Aiur L3 proof family prefix (`IXL3`).
pub fn is_l3_proof_bytes(bytes: &[u8]) -> bool {
  bytes.starts_with(L3_PROOF_FAMILY_PREFIX)
}

/// Canonical wire envelope for an Aiur L3 PLONK proof carried inside
/// `Ixon.Proof.proof`:
///
/// `magic (8B) ‖ terminal_vk_sha256 (32B) ‖ native_plonk_proof (1..=1 MiB)`
///
/// The envelope carries no statement limbs, verifying key bytes, anchors, or
/// policy metadata; all trust roots come solely from [`L3VerifierPins`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct L3ProofEnvelope {
  pub curve: Curve,
  pub terminal_vk_sha256: [u8; 32],
  pub proof: Vec<u8>,
}

impl L3ProofEnvelope {
  /// Exact 8-byte envelope magic tag for `curve`.
  pub const fn tag_for_curve(curve: Curve) -> &'static [u8; 8] {
    match curve {
      Curve::Bn254 => L3_BN254_PROOF_TAG,
      Curve::Bls12381 => L3_BLS12_381_PROOF_TAG,
    }
  }

  /// Encode this envelope into canonical bytes.
  pub fn encode(&self) -> Result<Vec<u8>, String> {
    if self.proof.is_empty() || self.proof.len() > MAX_L3_PROOF_BYTES {
      return Err(format!(
        "invalid L3 PLONK proof payload length: {}",
        self.proof.len()
      ));
    }
    let mut out = Vec::with_capacity(ENVELOPE_HEADER_BYTES + self.proof.len());
    out.extend_from_slice(Self::tag_for_curve(self.curve));
    out.extend_from_slice(&self.terminal_vk_sha256);
    out.extend_from_slice(&self.proof);
    Ok(out)
  }

  /// Strictly decode a canonical L3 proof envelope, failing closed on any
  /// unknown tag, truncation, empty payload, or oversized payload.
  pub fn decode(bytes: &[u8]) -> Result<Self, String> {
    if bytes.len() < ENVELOPE_HEADER_BYTES {
      return Err("truncated L3 proof envelope header".into());
    }
    let curve = if bytes.starts_with(L3_BN254_PROOF_TAG) {
      Curve::Bn254
    } else if bytes.starts_with(L3_BLS12_381_PROOF_TAG) {
      Curve::Bls12381
    } else if bytes.starts_with(L3_PROOF_FAMILY_PREFIX) {
      return Err("unsupported L3 proof envelope version or curve tag".into());
    } else {
      return Err(
        "invalid magic: expected IXL3BN1\\0 or IXL3BL1\\0 envelope".into(),
      );
    };
    let proof_len = bytes.len() - ENVELOPE_HEADER_BYTES;
    if proof_len == 0 || proof_len > MAX_L3_PROOF_BYTES {
      return Err(format!(
        "invalid L3 PLONK proof payload length: {proof_len}"
      ));
    }
    let mut terminal_vk_sha256 = [0u8; 32];
    terminal_vk_sha256.copy_from_slice(&bytes[8..40]);
    Ok(Self { curve, terminal_vk_sha256, proof: bytes[40..].to_vec() })
  }
}

/// Pack a 32-byte digest into eight little-endian `u32` words zero-extended
/// to `u64` (matching `MultiStark.digestGs` and `stark_verifier::digest_words`).
pub fn pack_digest_u32_le(digest: &[u8; 32]) -> [u64; 8] {
  std::array::from_fn(|i| {
    u64::from(u32::from_le_bytes(digest.as_chunks::<4>().0[i]))
  })
}

fn check_canonical_goldilocks(
  words: &[u64],
  label: &str,
) -> Result<(), String> {
  for (idx, &word) in words.iter().enumerate() {
    if word >= Val::ORDER_U64 {
      return Err(format!(
        "{label}[{idx}] = {word} is not a canonical Goldilocks field element"
      ));
    }
  }
  Ok(())
}

fn parse_hex_32(text: &str, label: &str) -> Result<[u8; 32], String> {
  let clean = text.strip_prefix("0x").unwrap_or(text);
  parse_hex_32_raw(clean, label)
}

fn parse_hex_32_raw(text: &str, label: &str) -> Result<[u8; 32], String> {
  if text.len() != 64 || !text.bytes().all(|b| b.is_ascii_hexdigit()) {
    return Err(format!("{label}: expected 64 ASCII hexadecimal characters"));
  }
  let mut out = [0u8; 32];
  for (i, slot) in out.iter_mut().enumerate() {
    *slot = u8::from_str_radix(&text[2 * i..2 * i + 2], 16)
      .map_err(|e| format!("{label}: invalid hex: {e}"))?;
  }
  Ok(out)
}

fn parse_hex_bytes(text: &str, label: &str) -> Result<Vec<u8>, String> {
  let clean = text.strip_prefix("0x").unwrap_or(text);
  if !clean.len().is_multiple_of(2)
    || !clean.bytes().all(|b| b.is_ascii_hexdigit())
  {
    return Err(format!("{label}: invalid hexadecimal byte string"));
  }
  (0..clean.len())
    .step_by(2)
    .map(|i| {
      u8::from_str_radix(&clean[i..i + 2], 16)
        .map_err(|e| format!("{label}: invalid hex: {e}"))
    })
    .collect()
}

fn read_bounded_regular_file(
  path: &Path,
  max_bytes: usize,
  label: &str,
) -> Result<Vec<u8>, String> {
  let meta =
    fs::metadata(path).map_err(|e| format!("{}: {e}", path.display()))?;
  if !meta.is_file() {
    return Err(format!("{}: {label} is not a regular file", path.display()));
  }
  if meta.len() > max_bytes as u64 {
    return Err(format!(
      "{}: {label} exceeds maximum size limit ({max_bytes} bytes)",
      path.display()
    ));
  }
  let file =
    fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
  let fmeta =
    file.metadata().map_err(|e| format!("{}: {e}", path.display()))?;
  if !fmeta.is_file() {
    return Err(format!("{}: {label} is not a regular file", path.display()));
  }
  if fmeta.len() > max_bytes as u64 {
    return Err(format!(
      "{}: {label} exceeds maximum size limit ({max_bytes} bytes)",
      path.display()
    ));
  }
  let cap = usize::try_from(fmeta.len()).unwrap_or(0).min(max_bytes);
  let mut buf = Vec::with_capacity(cap);
  file
    .take((max_bytes as u64).saturating_add(1))
    .read_to_end(&mut buf)
    .map_err(|e| format!("{}: {e}", path.display()))?;
  if buf.len() > max_bytes {
    return Err(format!(
      "{}: {label} exceeds maximum size limit ({max_bytes} bytes)",
      path.display()
    ));
  }
  Ok(buf)
}

fn read_bounded_terminal_vk_path(
  base_dir: Option<&Path>,
  path: &Path,
) -> Result<Vec<u8>, String> {
  if path.is_absolute() {
    return Err(
      "terminal_vk_path must be a relative path inside the bundle directory"
        .into(),
    );
  }
  let mut segments = Vec::new();
  for comp in path.components() {
    match comp {
      Component::Normal(seg) => segments.push(seg),
      Component::CurDir => {},
      Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
        return Err(
          "terminal_vk_path must not contain '..' or root path components"
            .into(),
        );
      },
    }
  }
  if segments.is_empty() {
    return Err("terminal_vk_path must name a file".into());
  }
  let raw_base = base_dir
    .ok_or("relative terminal_vk_path requires a bundle file base directory")?;
  let base =
    if raw_base.as_os_str().is_empty() { Path::new(".") } else { raw_base };
  let mut cur = base.to_path_buf();
  for (idx, seg) in segments.iter().enumerate() {
    cur.push(seg);
    let lmeta = fs::symlink_metadata(&cur)
      .map_err(|e| format!("{}: {e}", cur.display()))?;
    if lmeta.file_type().is_symlink() {
      return Err(format!(
        "terminal_vk_path refuses symlink {}",
        cur.display()
      ));
    }
    if idx + 1 < segments.len() {
      if !lmeta.is_dir() {
        return Err(format!(
          "terminal_vk_path parent {} is not a directory",
          cur.display()
        ));
      }
    } else if !lmeta.is_file() {
      return Err(format!(
        "terminal_vk_path {} is not a regular file",
        cur.display()
      ));
    }
  }
  let canon_base =
    fs::canonicalize(base).map_err(|e| format!("{}: {e}", base.display()))?;
  let canon_target =
    fs::canonicalize(&cur).map_err(|e| format!("{}: {e}", cur.display()))?;
  if !canon_target.starts_with(&canon_base) {
    return Err("terminal_vk_path escapes bundle base directory".into());
  }
  read_bounded_regular_file(
    &cur,
    MAX_L3_PROOF_BYTES,
    "L3 terminal verifying key",
  )
}

fn encode_hex(bytes: &[u8]) -> String {
  use std::fmt::Write as _;
  let mut out = String::with_capacity(bytes.len() * 2);
  for b in bytes {
    write!(out, "{b:02x}").expect("write to String");
  }
  out
}

fn validate_wrap_policy(policy: &WrapPolicy) -> Result<(), String> {
  let artifact =
    parse_hex_32_raw(&policy.artifact_blake3, "wrap_policy.artifact_blake3")?;
  let key = parse_hex_32_raw(&policy.key_blake3, "wrap_policy.key_blake3")?;
  let layout =
    parse_hex_32_raw(&policy.layout_blake3, "wrap_policy.layout_blake3")?;
  if artifact == [0u8; 32] || key == [0u8; 32] || layout == [0u8; 32] {
    return Err("wrap_policy digests must be nonzero".into());
  }
  check_canonical_goldilocks(&policy.claim_prefix, "wrap_policy.claim_prefix")
}

/// Serialize the canonical 160-byte `ix_aggr` root claims batch from the
/// pinned 10-word backend prefix and 32-byte `claim_digest = BLAKE3(claim_bytes)`.
pub fn derive_root_claims_bytes(
  root_statement_prefix: &[u64; 10],
  claim_digest: &[u8; 32],
) -> Result<[u8; 160], String> {
  check_canonical_goldilocks(root_statement_prefix, "root_statement_prefix")?;
  let mut out = [0u8; 160];
  let mut pos = 0usize;
  let mut push = |word: u64| {
    out[pos..pos + 8].copy_from_slice(&word.to_le_bytes());
    pos += 8;
  };
  push(1);
  push(18);
  for &w in root_statement_prefix {
    push(w);
  }
  for w in pack_digest_u32_le(claim_digest) {
    push(w);
  }
  debug_assert_eq!(pos, 160);
  Ok(out)
}

/// Derive the 32-byte L3 terminal statement digest `S` from pinned
/// `(root_vk_blake3, wrap_policy)` and raw serialized `root_claims_bytes`.
///
/// Exact formula:
/// `S_root = BLAKE3("ix/compress-wrap/v1\0" ‖ root_vk_blake3 ‖ BLAKE3(root_claims_bytes))`
/// `wrap_claims = claims_bytes([[wrap_claim_prefix[0], wrap_claim_prefix[1], 0×8, pack_u32_le(S_root)]])`
/// `S = BLAKE3("ix/compress-wrap/v1\0" ‖ wrap_key_blake3 ‖ BLAKE3(wrap_claims))`.
pub fn derive_l3_statement_from_root_claims(
  root_vk_blake3: &[u8; 32],
  root_claims_bytes: &[u8],
  wrap_policy: &WrapPolicy,
) -> Result<[u8; 32], String> {
  if *root_vk_blake3 == [0u8; 32] {
    return Err("root_vk_blake3 must be nonzero".into());
  }
  if root_claims_bytes.is_empty() {
    return Err("root_claims_bytes must be nonempty".into());
  }
  validate_wrap_policy(wrap_policy)?;
  let root_statement = Statement {
    key_digest: *root_vk_blake3,
    claims_digest: *blake3::hash(root_claims_bytes).as_bytes(),
  };
  let gl_statement = wrap_policy.statement_for(&root_statement)?;
  Ok(*blake3::hash(&gl_statement.preimage()).as_bytes())
}

/// Derive the 32-byte L3 terminal statement digest `S` from a 32-byte
/// `claim_digest = BLAKE3(claim_bytes)` and pinned statement parameters.
pub fn derive_l3_statement_from_claim_digest(
  root_vk_blake3: &[u8; 32],
  root_statement_prefix: &[u64; 10],
  wrap_policy: &WrapPolicy,
  claim_digest: &[u8; 32],
) -> Result<[u8; 32], String> {
  let root_claims_bytes =
    derive_root_claims_bytes(root_statement_prefix, claim_digest)?;
  derive_l3_statement_from_root_claims(
    root_vk_blake3,
    &root_claims_bytes,
    wrap_policy,
  )
}

/// Derive the 32-byte L3 terminal statement digest `S` directly from serialized
/// `claim_bytes` (`Ix.Claim.ser`) and pinned statement parameters.
pub fn derive_l3_statement_from_claim_bytes(
  root_vk_blake3: &[u8; 32],
  root_statement_prefix: &[u64; 10],
  wrap_policy: &WrapPolicy,
  claim_bytes: &[u8],
) -> Result<[u8; 32], String> {
  let claim_digest = *blake3::hash(claim_bytes).as_bytes();
  derive_l3_statement_from_claim_digest(
    root_vk_blake3,
    root_statement_prefix,
    wrap_policy,
    &claim_digest,
  )
}

/// Split a 32-byte terminal statement `S` into its two canonical little-endian
/// 128-bit integer public inputs `[stmt_low, stmt_high]`.
pub fn derive_l3_public_limbs(statement: &[u8; 32]) -> [u128; 2] {
  [
    u128::from_le_bytes(statement.as_chunks::<16>().0[0]),
    u128::from_le_bytes(statement.as_chunks::<16>().0[1]),
  ]
}

/// Split a 32-byte terminal statement `S` into its two pairing-curve scalar
/// public inputs `[stmt_low, stmt_high]` for curve `C`.
pub fn derive_l3_public_inputs_for<C: AiurCurve>(
  statement: &[u8; 32],
) -> [CurveScalar<C>; 2] {
  final_program::statement_arguments_for::<C>(statement)
}

/// Compiled-in ceremony setup anchors for production setups (`Ignition` on
/// BN254 or `Filecoin` on BLS12-381).
pub fn ceremony_anchors(
  setup: SetupClass,
  curve: Curve,
) -> Result<Vec<u8>, String> {
  match (setup, curve) {
    (SetupClass::Ignition, Curve::Bn254) => {
      let params = ignition_parameters();
      Ok(Bn254Curve::encode_plonk_anchors(
        &params.g1[0],
        &params.g2,
        &params.tau_g2,
      ))
    },
    (SetupClass::Filecoin, Curve::Bls12381) => {
      let srs = filecoin_anchors();
      Ok(Bls12381Curve::encode_plonk_anchors(&srs.g1[0], &srs.g2, &srs.tau_g2))
    },
    (SetupClass::Ignition, Curve::Bls12381) => {
      Err("Ignition ceremony setup is only valid for BN254".into())
    },
    (SetupClass::Filecoin, Curve::Bn254) => {
      Err("Filecoin ceremony setup is only valid for BLS12-381".into())
    },
    (SetupClass::Development, _) => {
      Err("development setup has no compiled-in ceremony anchors".into())
    },
    (SetupClass::Groth16, _) => {
      Err("Groth16 setup is not valid for L3 PLONK verification".into())
    },
  }
}

/// Independently pinned verifier trust roots for Aiur L3 PLONK proofs.
///
/// Every field must originate from trusted release pins or a caller-pinned
/// verifier bundle — never from untrusted proof bytes or prover files.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct L3VerifierPins {
  pub curve: Curve,
  pub setup: SetupClass,
  pub root_vk_blake3: [u8; 32],
  pub root_statement_prefix: [u64; 10],
  pub wrap_policy: WrapPolicy,
  pub terminal_vk_sha256: [u8; 32],
  pub terminal_vk: Vec<u8>,
  pub anchors: Vec<u8>,
}

impl L3VerifierPins {
  /// Validate internal consistency, key pin integrity, setup trust policy,
  /// and ceremony anchor authenticity.
  pub fn validate(&self, allow_development: bool) -> Result<(), String> {
    match self.setup {
      SetupClass::Development => {
        if !allow_development {
          return Err(
            "L3 verifier uses a known-trapdoor development setup; pass --dev-srs to accept it (not production-secure)".into(),
          );
        }
      },
      SetupClass::Ignition | SetupClass::Filecoin => {
        let expected_anchors = ceremony_anchors(self.setup, self.curve)?;
        if self.anchors != expected_anchors {
          return Err(format!(
            "L3 verifier anchors do not match the compiled-in {} ceremony parameters",
            self.setup.label()
          ));
        }
      },
      SetupClass::Groth16 => {
        return Err(
          "Groth16 setup class is not valid for L3 PLONK verification".into(),
        );
      },
    }
    let expected_anchor_len = match self.curve {
      Curve::Bn254 => Bn254Curve::PLONK_ANCHOR_BYTES,
      Curve::Bls12381 => Bls12381Curve::PLONK_ANCHOR_BYTES,
    };
    if self.anchors.len() != expected_anchor_len {
      return Err(format!(
        "invalid L3 anchor length for {}: expected {expected_anchor_len}, got {}",
        self.curve.as_str(),
        self.anchors.len()
      ));
    }
    if self.root_vk_blake3 == [0u8; 32] {
      return Err("L3 root_vk_blake3 pin must be nonzero".into());
    }
    check_canonical_goldilocks(
      &self.root_statement_prefix,
      "root_statement_prefix",
    )?;
    // Release root binding: always enforced for ceremony setups (Ignition /
    // Filecoin) even when `--dev-srs` is passed (D2b-2), and relaxed only for
    // explicit `SetupClass::Development` bundles under `--dev-srs`.
    if !allow_development || self.setup != SetupClass::Development {
      let expected_c_vk = parse_hex_32(
        crate::statement::RELEASE_ROOT_VK_BLAKE3,
        "compiled-in RELEASE_ROOT_VK_BLAKE3",
      )?;
      let expected_a_vk = parse_hex_32(
        crate::statement::IXVM_A_ROOT_VK_BLAKE3,
        "compiled-in IXVM_A_ROOT_VK_BLAKE3",
      )?;
      match self.matched_release_backend() {
        Some("IxVM-C") => {
          if self.root_vk_blake3 != expected_c_vk {
            return Err(format!(
              "L3 root_vk_blake3 {} differs from this release's compiled-in IxVM-C aggregation key {} (ceremony bundles must bind the release root key even with --dev-srs)",
              encode_hex(&self.root_vk_blake3),
              crate::statement::RELEASE_ROOT_VK_BLAKE3,
            ));
          }
          tracing::info!(
            backend = "IxVM-C",
            curve = self.curve.as_str(),
            setup = self.setup.label(),
            "L3 root_statement_prefix matched release backend"
          );
        },
        Some("IxVM-A") => {
          if self.root_vk_blake3 != expected_a_vk {
            return Err(format!(
              "L3 root_vk_blake3 {} differs from this release's compiled-in IxVM-A aggregation key {} (ceremony bundles must bind the release root key even with --dev-srs)",
              encode_hex(&self.root_vk_blake3),
              crate::statement::IXVM_A_ROOT_VK_BLAKE3,
            ));
          }
          tracing::info!(
            backend = "IxVM-A",
            curve = self.curve.as_str(),
            setup = self.setup.label(),
            "L3 root_statement_prefix matched release backend"
          );
        },
        _ => {
          return Err(
            "L3 root_statement_prefix differs from this release's compiled-in aggregation prefixes (ceremony bundles must bind a release statement prefix even with --dev-srs)"
              .into(),
          );
        },
      }
    }
    validate_wrap_policy(&self.wrap_policy)?;
    if self.terminal_vk_sha256 == [0u8; 32] {
      return Err("L3 terminal_vk_sha256 pin must be nonzero".into());
    }
    if self.terminal_vk.is_empty()
      || self.terminal_vk.len() > MAX_L3_PROOF_BYTES
    {
      return Err("invalid L3 terminal verifying key size".into());
    }
    let actual_vk_sha256: [u8; 32] = Sha256::digest(&self.terminal_vk).into();
    if actual_vk_sha256 != self.terminal_vk_sha256 {
      return Err(
        "L3 terminal verifying key bytes differ from pinned terminal_vk_sha256"
          .into(),
      );
    }
    match self.curve {
      Curve::Bn254 => {
        let vk =
          native::VerifyingKey::<Bn254Curve>::from_bytes(&self.terminal_vk)
            .map_err(|e| format!("L3 BN254 terminal VK decode failed: {e}"))?;
        vk.check_anchor_bytes(&self.anchors)?;
      },
      Curve::Bls12381 => {
        let vk =
          native::VerifyingKey::<Bls12381Curve>::from_bytes(&self.terminal_vk)
            .map_err(|e| {
              format!("L3 BLS12-381 terminal VK decode failed: {e}")
            })?;
        vk.check_anchor_bytes(&self.anchors)?;
      },
    }
    Ok(())
  }

  /// Returns the release IxVM backend label matched by
  /// `self.root_statement_prefix` (`Some("IxVM-C")` for
  /// [`crate::statement::RELEASE_STATEMENT_PREFIX`], `Some("IxVM-A")` for
  /// [`crate::statement::IXVM_A_STATEMENT_PREFIX`], or `None` for custom or
  /// development prefixes).
  pub fn matched_release_backend(&self) -> Option<&'static str> {
    if self.root_statement_prefix == crate::statement::RELEASE_STATEMENT_PREFIX
    {
      Some("IxVM-C")
    } else if self.root_statement_prefix
      == crate::statement::IXVM_A_STATEMENT_PREFIX
    {
      Some("IxVM-A")
    } else {
      None
    }
  }

  /// Recompute the 32-byte terminal statement `S` for `claim_bytes`.
  pub fn derive_statement(
    &self,
    claim_bytes: &[u8],
  ) -> Result<[u8; 32], String> {
    derive_l3_statement_from_claim_bytes(
      &self.root_vk_blake3,
      &self.root_statement_prefix,
      &self.wrap_policy,
      claim_bytes,
    )
  }

  /// Recompute the 32-byte terminal statement `S` for `claim_digest`.
  pub fn derive_statement_from_digest(
    &self,
    claim_digest: &[u8; 32],
  ) -> Result<[u8; 32], String> {
    derive_l3_statement_from_claim_digest(
      &self.root_vk_blake3,
      &self.root_statement_prefix,
      &self.wrap_policy,
      claim_digest,
    )
  }

  /// Recompute the 32-byte terminal statement `S` for raw `root_claims_bytes`.
  pub fn derive_statement_from_root_claims(
    &self,
    root_claims_bytes: &[u8],
  ) -> Result<[u8; 32], String> {
    derive_l3_statement_from_root_claims(
      &self.root_vk_blake3,
      root_claims_bytes,
      &self.wrap_policy,
    )
  }

  /// Recompute `[stmt_low, stmt_high]` for `claim_bytes`.
  pub fn derive_public_limbs(
    &self,
    claim_bytes: &[u8],
  ) -> Result<[u128; 2], String> {
    Ok(derive_l3_public_limbs(&self.derive_statement(claim_bytes)?))
  }

  /// Convert these pins into a self-contained [`L3VerifierBundle`] with
  /// embedded hex verifying key bytes (or referencing `terminal_vk_path`).
  pub fn to_bundle(
    &self,
    terminal_vk_path: Option<PathBuf>,
  ) -> L3VerifierBundle {
    let (terminal_vk_hex, terminal_vk_path) = match terminal_vk_path {
      Some(path) => (None, Some(path)),
      None => (Some(encode_hex(&self.terminal_vk)), None),
    };
    L3VerifierBundle {
      format: L3_VERIFIER_BUNDLE_FORMAT.to_owned(),
      curve: self.curve.as_str().to_owned(),
      setup: self.setup.label().to_owned(),
      root_vk_blake3: encode_hex(&self.root_vk_blake3),
      root_statement_prefix: self.root_statement_prefix,
      wrap_policy: self.wrap_policy.clone(),
      terminal_vk_sha256: encode_hex(&self.terminal_vk_sha256),
      terminal_vk_hex,
      terminal_vk_path,
      anchors_hex: Some(encode_hex(&self.anchors)),
    }
  }
}

/// JSON-serializable L3 verifier bundle (`ix-l3-verifier-v1`), loaded strictly
/// under an independent caller-supplied BLAKE3 pin of its exact bytes.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct L3VerifierBundle {
  pub format: String,
  pub curve: String,
  pub setup: String,
  pub root_vk_blake3: String,
  pub root_statement_prefix: [u64; 10],
  pub wrap_policy: WrapPolicy,
  pub terminal_vk_sha256: String,
  #[serde(default, skip_serializing_if = "Option::is_none")]
  pub terminal_vk_hex: Option<String>,
  #[serde(default, skip_serializing_if = "Option::is_none")]
  pub terminal_vk_path: Option<PathBuf>,
  #[serde(default, skip_serializing_if = "Option::is_none")]
  pub anchors_hex: Option<String>,
}

fn parse_setup_class(label: &str) -> Result<SetupClass, String> {
  match label {
    "ignition" => Ok(SetupClass::Ignition),
    "filecoin" => Ok(SetupClass::Filecoin),
    "development" => Ok(SetupClass::Development),
    other => Err(format!(
      "unknown L3 setup class {other:?} (expected ignition, filecoin, or development)"
    )),
  }
}

impl L3VerifierBundle {
  /// Authenticate `bytes` against `expected_blake3`, parse strictly, and
  /// resolve into [`L3VerifierPins`].
  pub fn from_pinned_bytes(
    bytes: &[u8],
    expected_blake3: &[u8; 32],
    base_dir: Option<&Path>,
  ) -> Result<L3VerifierPins, String> {
    if bytes.len() > MAX_BUNDLE_BYTES {
      return Err("L3 verifier bundle exceeds maximum size limit".into());
    }
    let actual = *blake3::hash(bytes).as_bytes();
    if &actual != expected_blake3 {
      return Err(format!(
        "L3 verifier bundle BLAKE3 {} differs from pinned {}",
        encode_hex(&actual),
        encode_hex(expected_blake3)
      ));
    }
    let bundle: Self = serde_json::from_slice(bytes)
      .map_err(|e| format!("invalid L3 verifier bundle JSON: {e}"))?;
    if bundle.format != L3_VERIFIER_BUNDLE_FORMAT {
      return Err(format!(
        "unsupported L3 verifier bundle format {:?} (expected {L3_VERIFIER_BUNDLE_FORMAT:?})",
        bundle.format
      ));
    }
    let curve = Curve::parse(&bundle.curve)?;
    let setup = parse_setup_class(&bundle.setup)?;
    let root_vk_blake3 =
      parse_hex_32(&bundle.root_vk_blake3, "root_vk_blake3")?;
    let terminal_vk_sha256 =
      parse_hex_32(&bundle.terminal_vk_sha256, "terminal_vk_sha256")?;
    let terminal_vk = match (&bundle.terminal_vk_hex, &bundle.terminal_vk_path)
    {
      (Some(hex), None) => parse_hex_bytes(hex, "terminal_vk_hex")?,
      (None, Some(path)) => read_bounded_terminal_vk_path(base_dir, path)?,
      (Some(_), Some(_)) => {
        return Err(
          "L3 verifier bundle must set exactly one of terminal_vk_hex or terminal_vk_path"
            .into(),
        );
      },
      (None, None) => {
        return Err(
          "L3 verifier bundle is missing terminal_vk_hex / terminal_vk_path"
            .into(),
        );
      },
    };
    let anchors = match (setup, &bundle.anchors_hex) {
      (SetupClass::Development, None) => {
        return Err(
          "development L3 verifier bundle must supply anchors_hex".into(),
        );
      },
      (SetupClass::Ignition | SetupClass::Filecoin, None) => {
        ceremony_anchors(setup, curve)?
      },
      (
        SetupClass::Development | SetupClass::Ignition | SetupClass::Filecoin,
        Some(hex),
      ) => parse_hex_bytes(hex, "anchors_hex")?,
      (SetupClass::Groth16, _) => {
        return Err(
          "Groth16 setup class is not valid for L3 PLONK verification".into(),
        );
      },
    };
    let pins = L3VerifierPins {
      curve,
      setup,
      root_vk_blake3,
      root_statement_prefix: bundle.root_statement_prefix,
      wrap_policy: bundle.wrap_policy,
      terminal_vk_sha256,
      terminal_vk,
      anchors,
    };
    // Validate structural integrity and ceremony anchor match here; the
    // development opt-in check runs at verification time.
    pins.validate(true)?;
    Ok(pins)
  }

  /// Read a bundle file from disk, check its exact bytes against
  /// `expected_blake3_hex`, and resolve into [`L3VerifierPins`].
  pub fn from_pinned_file(
    path: &Path,
    expected_blake3_hex: &str,
  ) -> Result<L3VerifierPins, String> {
    let expected = parse_hex_32(expected_blake3_hex, "l3-verifier-blake3")?;
    let bytes =
      read_bounded_regular_file(path, MAX_BUNDLE_BYTES, "L3 verifier bundle")?;
    Self::from_pinned_bytes(&bytes, &expected, path.parent())
  }
}

/// Verify an Aiur L3 proof envelope against `claim_bytes` and independently
/// pinned production verifier parameters.
///
/// Refuses development keys; call [`verify_l3_proof_with_options`] with
/// `allow_development = true` to explicitly opt into development verification.
pub fn verify_l3_proof(
  claim_bytes: &[u8],
  proof_bytes: &[u8],
  pins: &L3VerifierPins,
) -> Result<SetupClass, String> {
  verify_l3_proof_with_options(claim_bytes, proof_bytes, pins, false)
}

/// Verify an Aiur L3 proof envelope against `claim_bytes` and independently
/// pinned verifier parameters, with explicit opt-in for development setups.
pub fn verify_l3_proof_with_options(
  claim_bytes: &[u8],
  proof_bytes: &[u8],
  pins: &L3VerifierPins,
  allow_development: bool,
) -> Result<SetupClass, String> {
  pins.validate(allow_development)?;
  let root_claims_bytes = derive_root_claims_bytes(
    &pins.root_statement_prefix,
    blake3::hash(claim_bytes).as_bytes(),
  )?;
  verify_l3_proof_from_root_claims(
    &root_claims_bytes,
    proof_bytes,
    pins,
    allow_development,
  )
}

/// Verify an Aiur L3 proof envelope against raw serialized `root_claims_bytes`
/// and independently pinned verifier parameters.
pub fn verify_l3_proof_from_root_claims(
  root_claims_bytes: &[u8],
  proof_bytes: &[u8],
  pins: &L3VerifierPins,
  allow_development: bool,
) -> Result<SetupClass, String> {
  pins.validate(allow_development)?;
  let envelope = L3ProofEnvelope::decode(proof_bytes)?;
  if envelope.curve != pins.curve {
    return Err(format!(
      "L3 proof curve {} differs from pinned verifier curve {}",
      envelope.curve.as_str(),
      pins.curve.as_str()
    ));
  }
  if envelope.terminal_vk_sha256 != pins.terminal_vk_sha256 {
    return Err(
      "L3 proof envelope names a different terminal PLONK verifying key than the pin"
        .into(),
    );
  }
  let statement = pins.derive_statement_from_root_claims(root_claims_bytes)?;
  verify_terminal_plonk(pins, &envelope.proof, &statement)?;
  Ok(pins.setup)
}

fn verify_terminal_plonk_for<C: AiurCurve>(
  pins: &L3VerifierPins,
  proof: &[u8],
  statement: &[u8; 32],
) -> Result<(), String> {
  let vk = native::VerifyingKey::<C>::from_bytes(&pins.terminal_vk)
    .map_err(|e| format!("L3 {} terminal VK decode failed: {e}", C::NAME))?;
  vk.check_anchor_bytes(&pins.anchors)?;
  let expected = derive_l3_public_inputs_for::<C>(statement);
  let public_inputs = [expected[0].0, expected[1].0];
  native::verify_native_bytes::<C>(
    &vk,
    &pins.terminal_vk_sha256,
    proof,
    &public_inputs,
  )
  .map_err(|e| format!("L3 {} PLONK verification failed: {e}", C::NAME))
}

fn verify_terminal_plonk(
  pins: &L3VerifierPins,
  proof: &[u8],
  statement: &[u8; 32],
) -> Result<(), String> {
  match pins.curve {
    Curve::Bn254 => {
      verify_terminal_plonk_for::<Bn254Curve>(pins, proof, statement)
    },
    Curve::Bls12381 => {
      verify_terminal_plonk_for::<Bls12381Curve>(pins, proof, statement)
    },
  }
}

#[cfg(test)]
mod tests {
  use super::super::l3_verifier_test_fixture as fx;
  use super::*;
  use crate::kzg::{
    Srs,
    srs::filecoin::{
      FILECOIN_PREFIX_2P8_FIXTURE, FILECOIN_PREFIX_2P8_MANIFEST_BLAKE3,
      load_filecoin_cache,
    },
  };
  use multi_stark::p3_field::PrimeCharacteristicRing;

  fn sample_wrap_policy(wrap_key_byte: u8) -> WrapPolicy {
    WrapPolicy {
      artifact_blake3: encode_hex(&[0x11; 32]),
      key_blake3: encode_hex(&[wrap_key_byte; 32]),
      layout_blake3: encode_hex(&[0x33; 32]),
      claim_prefix: [1, 0],
    }
  }

  /// The statement prefix of the release-0.5 aggregation backend.
  const RELEASE_05_PREFIX: [u64; 10] = [
    1, 0, 2736370005, 1983549104, 896032380, 1564468090, 1137178757,
    4223943773, 1723211272, 3024343524,
  ];

  #[test]
  fn two_layer_statement_matches_wrap_policy_and_claim_encoding() {
    let root_vk_blake3 = [0x42u8; 32];
    let policy = sample_wrap_policy(0x22);
    let claim_bytes = b"sample-ix-claim-payload";
    let claim_digest = *blake3::hash(claim_bytes).as_bytes();

    // Independently build the 18-word root claim row via stark_verifier::claims_bytes.
    let mut row = Vec::with_capacity(18);
    row.extend(RELEASE_05_PREFIX.into_iter().map(Val::from_u64));
    row
      .extend(pack_digest_u32_le(&claim_digest).into_iter().map(Val::from_u64));
    let expected_root_claims = stark_verifier::claims_bytes(&[row]);
    assert_eq!(expected_root_claims.len(), 160);

    let derived_root_claims =
      derive_root_claims_bytes(&RELEASE_05_PREFIX, &claim_digest).unwrap();
    assert_eq!(derived_root_claims.as_slice(), expected_root_claims.as_slice());

    // Layer 1 + Layer 2 via WrapPolicy::statement_for.
    let s_root = Statement {
      key_digest: root_vk_blake3,
      claims_digest: *blake3::hash(&expected_root_claims).as_bytes(),
    };
    let s_gl = policy.statement_for(&s_root).unwrap();
    let expected_terminal = *blake3::hash(&s_gl.preimage()).as_bytes();

    let derived_terminal = derive_l3_statement_from_claim_bytes(
      &root_vk_blake3,
      &RELEASE_05_PREFIX,
      &policy,
      claim_bytes,
    )
    .unwrap();
    assert_eq!(derived_terminal, expected_terminal);

    // Limb splitting must match statement_arguments_for on both curves.
    let limbs = derive_l3_public_limbs(&derived_terminal);
    let bn_args = derive_l3_public_inputs_for::<Bn254Curve>(&derived_terminal);
    assert_eq!(bn_args[0].0, ark_bn254::Fr::from(limbs[0]));
    assert_eq!(bn_args[1].0, ark_bn254::Fr::from(limbs[1]));
    let bls_args =
      derive_l3_public_inputs_for::<Bls12381Curve>(&derived_terminal);
    assert_eq!(bls_args[0].0, ark_bls12_381::Fr::from(limbs[0]));
    assert_eq!(bls_args[1].0, ark_bls12_381::Fr::from(limbs[1]));

    // Every input component must affect the terminal statement.
    let mut alt_root_vk = root_vk_blake3;
    alt_root_vk[0] ^= 1;
    assert_ne!(
      derive_l3_statement_from_claim_bytes(
        &alt_root_vk,
        &RELEASE_05_PREFIX,
        &policy,
        claim_bytes
      )
      .unwrap(),
      derived_terminal
    );
    let alt_policy = sample_wrap_policy(0x23);
    assert_ne!(
      derive_l3_statement_from_claim_bytes(
        &root_vk_blake3,
        &RELEASE_05_PREFIX,
        &alt_policy,
        claim_bytes
      )
      .unwrap(),
      derived_terminal
    );
    let mut alt_prefix = RELEASE_05_PREFIX;
    alt_prefix[1] = 1;
    assert_ne!(
      derive_l3_statement_from_claim_bytes(
        &root_vk_blake3,
        &alt_prefix,
        &policy,
        claim_bytes
      )
      .unwrap(),
      derived_terminal
    );
    let mut alt_wrap_prefix = policy.clone();
    alt_wrap_prefix.claim_prefix[1] = 7;
    assert_ne!(
      derive_l3_statement_from_claim_bytes(
        &root_vk_blake3,
        &RELEASE_05_PREFIX,
        &alt_wrap_prefix,
        claim_bytes
      )
      .unwrap(),
      derived_terminal
    );
    assert_ne!(
      derive_l3_statement_from_claim_bytes(
        &root_vk_blake3,
        &RELEASE_05_PREFIX,
        &policy,
        b"different-claim"
      )
      .unwrap(),
      derived_terminal
    );
  }

  #[test]
  fn deterministic_solidity_parity_vector() {
    // Fixed test vector mirrored in contracts/plonk/test/IxL3PlonkVerifier.t.sol
    // so Rust and pure-Solidity BLAKE3 statement derivation stay byte-identical.
    let root_vk_blake3 = parse_hex_32(
      "d3813ae554af0aa6a24c5c72c796e17403756aa1f9cabbb08519ed4d767c9f13",
      "root_vk",
    )
    .unwrap();
    let wrap_key_blake3 =
      "1bc0cd05e3d1ad8d0102030405060708090a0b0c0d0e0f101112131415161718";
    let policy = WrapPolicy {
      artifact_blake3:
        "9db8e6585bfc730ba7859e0c387f26daebdc1ae3625eebed76d6f4da7364d548"
          .to_owned(),
      key_blake3: wrap_key_blake3.to_owned(),
      layout_blake3:
        "81b62471a48b5ec8000000000000000000000000000000000000000000000001"
          .to_owned(),
      claim_prefix: [1, 0],
    };
    let claim_digest = parse_hex_32(
      "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
      "claim_digest",
    )
    .unwrap();
    let root_claims =
      derive_root_claims_bytes(&RELEASE_05_PREFIX, &claim_digest).unwrap();
    let root_claims_digest = *blake3::hash(&root_claims).as_bytes();
    let s_root = *blake3::hash(
      &Statement {
        key_digest: root_vk_blake3,
        claims_digest: root_claims_digest,
      }
      .preimage(),
    )
    .as_bytes();
    let s_term = derive_l3_statement_from_claim_digest(
      &root_vk_blake3,
      &RELEASE_05_PREFIX,
      &policy,
      &claim_digest,
    )
    .unwrap();
    let [stmt_low, stmt_high] = derive_l3_public_limbs(&s_term);

    // Pin the exact hex digests and u128 limbs (cross-checked identically in Foundry).
    assert_eq!(
      encode_hex(&root_claims_digest),
      "fbb5f303d20295349bc0ef398479dfaf2ff87ff7dd12208dcb8e2ef2752cc88f"
    );
    let _ = s_root;
    assert_eq!(
      encode_hex(&s_term),
      "4ff9237e250652a41232734d32290ff46ccc00f54cccafeb52cf50c6f985da51"
    );
    assert_eq!(stmt_low, 324410350988568979522366464252184885583u128);
    assert_eq!(stmt_high, 108802105723404254921887945212305656940u128);
  }

  #[test]
  fn envelope_roundtrip_and_fail_closed_decoding() {
    let env = L3ProofEnvelope {
      curve: Curve::Bn254,
      terminal_vk_sha256: [0x5Au8; 32],
      proof: vec![1, 2, 3, 4],
    };
    let encoded = env.encode().unwrap();
    assert!(is_l3_proof_bytes(&encoded));
    assert_eq!(&encoded[..8], L3_BN254_PROOF_TAG);
    assert_eq!(L3ProofEnvelope::decode(&encoded).unwrap(), env);

    let bls_env = L3ProofEnvelope {
      curve: Curve::Bls12381,
      terminal_vk_sha256: [0xA5u8; 32],
      proof: vec![9, 8, 7],
    };
    let bls_encoded = bls_env.encode().unwrap();
    assert_eq!(&bls_encoded[..8], L3_BLS12_381_PROOF_TAG);
    assert_eq!(L3ProofEnvelope::decode(&bls_encoded).unwrap(), bls_env);

    // Truncated header, empty proof, unknown IXL3 version, wrong magic, oversized.
    assert!(L3ProofEnvelope::decode(&encoded[..39]).is_err());
    assert!(L3ProofEnvelope::decode(&encoded[..40]).is_err());
    let mut bad_ver = encoded.clone();
    bad_ver[6] = b'9';
    assert!(is_l3_proof_bytes(&bad_ver));
    assert!(L3ProofEnvelope::decode(&bad_ver).is_err());
    let mut bad_magic = encoded.clone();
    bad_magic[0] = b'X';
    assert!(L3ProofEnvelope::decode(&bad_magic).is_err());
    let mut oversized = encoded[..40].to_vec();
    oversized.resize(40 + MAX_L3_PROOF_BYTES + 1, 1);
    assert!(L3ProofEnvelope::decode(&oversized).is_err());
  }

  #[test]
  fn pins_and_bundle_enforce_trust_policy_and_ceremony_anchors() {
    let dev_srs = Srs::<Bn254Curve>::unsafe_dev_setup(16, b"l3-pins-policy");
    let dev_fixture = fx::NativeL3Fixture::<Bn254Curve>::new(&dev_srs);
    let ignition_params = ignition_parameters();
    let ignition_anchors =
      ceremony_anchors(SetupClass::Ignition, Curve::Bn254).unwrap();
    assert_eq!(ignition_anchors.len(), Bn254Curve::PLONK_ANCHOR_BYTES);
    let filecoin_anchors =
      ceremony_anchors(SetupClass::Filecoin, Curve::Bls12381).unwrap();
    assert_eq!(filecoin_anchors.len(), Bls12381Curve::PLONK_ANCHOR_BYTES);

    // Construct a structurally valid BN254 VK carrying the compiled-in Ignition
    // ceremony anchors so eager VK decode & anchor validation passes.
    let mut ignition_vk = dev_fixture.vk.clone();
    ignition_vk.g1 = ignition_params.g1[0];
    ignition_vk.g2 = ignition_params.g2;
    ignition_vk.tau_g2 = ignition_params.tau_g2;
    let vk = ignition_vk.to_bytes().unwrap();
    let vk_sha256: [u8; 32] = Sha256::digest(&vk).into();

    let release_root_vk = parse_hex_32(
      crate::statement::RELEASE_ROOT_VK_BLAKE3,
      "compiled-in RELEASE_ROOT_VK_BLAKE3",
    )
    .unwrap();
    let pins = L3VerifierPins {
      curve: Curve::Bn254,
      setup: SetupClass::Ignition,
      root_vk_blake3: release_root_vk,
      root_statement_prefix: crate::statement::RELEASE_STATEMENT_PREFIX,
      wrap_policy: sample_wrap_policy(0x22),
      terminal_vk_sha256: vk_sha256,
      terminal_vk: vk.clone(),
      anchors: ignition_anchors.clone(),
    };
    pins.validate(false).unwrap();
    assert_eq!(pins.matched_release_backend(), Some("IxVM-C"));

    // Ceremony bundles also accept the Aiur-authored IxVM-A release prefix.
    let mut ixvm_a_pins = pins.clone();
    ixvm_a_pins.root_vk_blake3 = parse_hex_32(
      crate::statement::IXVM_A_ROOT_VK_BLAKE3,
      "compiled-in IXVM_A_ROOT_VK_BLAKE3",
    )
    .unwrap();
    ixvm_a_pins.root_statement_prefix =
      crate::statement::IXVM_A_STATEMENT_PREFIX;
    ixvm_a_pins.validate(false).unwrap();
    let expected_a = if crate::statement::IXVM_A_STATEMENT_PREFIX
      == crate::statement::RELEASE_STATEMENT_PREFIX
    {
      Some("IxVM-C")
    } else {
      Some("IxVM-A")
    };
    assert_eq!(ixvm_a_pins.matched_release_backend(), expected_a);

    // Ceremony bundles must reject a non-release root VK or non-release
    // statement prefix even when `--dev-srs` (`allow_development = true`) is
    // passed (D2b-2).
    let mut spoofed_root_vk = pins.clone();
    spoofed_root_vk.root_vk_blake3 = [0x11; 32];
    assert!(spoofed_root_vk.validate(false).is_err());
    assert!(spoofed_root_vk.validate(true).is_err());

    let mut spoofed_prefix = pins.clone();
    spoofed_prefix.root_statement_prefix[0] ^= 1;
    assert_eq!(spoofed_prefix.matched_release_backend(), None);
    assert!(spoofed_prefix.validate(false).is_err());
    assert!(spoofed_prefix.validate(true).is_err());

    // Bundle round-trip under exact BLAKE3 pin.
    let bundle_bytes = serde_json::to_vec(&pins.to_bundle(None)).unwrap();
    let bundle_pin = *blake3::hash(&bundle_bytes).as_bytes();
    let loaded =
      L3VerifierBundle::from_pinned_bytes(&bundle_bytes, &bundle_pin, None)
        .unwrap();
    assert_eq!(loaded, pins);

    // Wrong bundle BLAKE3 pin must fail closed.
    let mut wrong_pin = bundle_pin;
    wrong_pin[0] ^= 1;
    assert!(
      L3VerifierBundle::from_pinned_bytes(&bundle_bytes, &wrong_pin, None)
        .is_err()
    );

    // Spoofed Ignition anchors must be refused.
    let mut bad_anchors = pins.clone();
    bad_anchors.anchors[0] ^= 1;
    assert!(bad_anchors.validate(true).is_err());

    // Eager N-14 validation: a bundle claiming Ignition setup with a dev VK
    // (or malformed VK bytes) must fail inside `validate` / `from_pinned_bytes`
    // without waiting until proof verification.
    let mut dev_vk_under_ignition = pins.clone();
    dev_vk_under_ignition.terminal_vk = dev_fixture.vk_bytes.clone();
    dev_vk_under_ignition.terminal_vk_sha256 = dev_fixture.vk_sha256;
    assert!(dev_vk_under_ignition.validate(true).is_err());

    let mut garbage_vk = pins.clone();
    garbage_vk.terminal_vk = vec![0x77u8; 64];
    garbage_vk.terminal_vk_sha256 =
      Sha256::digest(&garbage_vk.terminal_vk).into();
    assert!(garbage_vk.validate(true).is_err());

    // Development setup refused by default, accepted only with explicit opt-in
    // (including custom development root VK / statement prefix).
    let dev_pins = L3VerifierPins {
      setup: SetupClass::Development,
      terminal_vk_sha256: dev_fixture.vk_sha256,
      terminal_vk: dev_fixture.vk_bytes.clone(),
      anchors: dev_fixture.anchors.clone(),
      ..pins.clone()
    };
    assert!(dev_pins.validate(false).is_err());
    assert!(dev_pins.validate(true).is_ok());

    let mut dev_custom_root = dev_pins;
    dev_custom_root.root_vk_blake3 = [0x11; 32];
    dev_custom_root.root_statement_prefix[0] ^= 1;
    assert!(dev_custom_root.validate(false).is_err());
    assert!(dev_custom_root.validate(true).is_ok());

    // Non-canonical Goldilocks prefix word rejected.
    let mut bad_prefix = pins.clone();
    bad_prefix.root_statement_prefix[0] = Val::ORDER_U64;
    assert!(bad_prefix.validate(true).is_err());

    // VK digest mismatch rejected.
    let mut bad_vk = pins.clone();
    bad_vk.terminal_vk[0] ^= 1;
    assert!(bad_vk.validate(true).is_err());

    // WrapPolicy with "0x" prefix or '+' hex digit rejected consistently.
    let mut prefixed_policy = pins.clone();
    prefixed_policy.wrap_policy.key_blake3 =
      format!("0x{}", prefixed_policy.wrap_policy.key_blake3);
    assert!(prefixed_policy.validate(true).is_err());

    let mut plus_policy = pins.clone();
    plus_policy.wrap_policy.key_blake3.replace_range(0..2, "+f");
    assert!(plus_policy.validate(true).is_err());

    // Envelope targeting wrong curve or wrong VK digest rejected before PLONK.
    let wrong_vk_env = L3ProofEnvelope {
      curve: Curve::Bn254,
      terminal_vk_sha256: [0xEE; 32],
      proof: vec![1, 2, 3],
    }
    .encode()
    .unwrap();
    assert!(verify_l3_proof(b"claim", &wrong_vk_env, &pins).is_err());

    let wrong_curve_env = L3ProofEnvelope {
      curve: Curve::Bls12381,
      terminal_vk_sha256: vk_sha256,
      proof: vec![1, 2, 3],
    }
    .encode()
    .unwrap();
    assert!(verify_l3_proof(b"claim", &wrong_curve_env, &pins).is_err());
  }

  #[test]
  fn bundle_loader_bounds_file_reads_and_restricts_terminal_vk_path() {
    use std::os::unix::fs::symlink;

    let tmp = std::env::temp_dir().join(format!(
      "ix-l3-n3-test-{}-{}",
      std::process::id(),
      std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos())
    ));
    let _ = fs::remove_dir_all(&tmp);
    let bundle_dir = tmp.join("bundle");
    let outside_dir = tmp.join("outside");
    fs::create_dir_all(bundle_dir.join("sub")).unwrap();
    fs::create_dir_all(&outside_dir).unwrap();

    let srs = Srs::<Bn254Curve>::unsafe_dev_setup(16, b"l3-n3-path-test");
    let fixture = fx::NativeL3Fixture::<Bn254Curve>::new(&srs);
    let pins = L3VerifierPins {
      curve: Curve::Bn254,
      setup: SetupClass::Development,
      root_vk_blake3: [0x11; 32],
      root_statement_prefix: RELEASE_05_PREFIX,
      wrap_policy: sample_wrap_policy(0x22),
      terminal_vk_sha256: fixture.vk_sha256,
      terminal_vk: fixture.vk_bytes.clone(),
      anchors: fixture.anchors.clone(),
    };

    let vk_rel = PathBuf::from("sub/vk.bin");
    fs::write(bundle_dir.join(&vk_rel), &fixture.vk_bytes).unwrap();
    let outside_vk = outside_dir.join("outside-vk.bin");
    fs::write(&outside_vk, &fixture.vk_bytes).unwrap();

    let write_and_load = |rel: PathBuf, name: &str| {
      let bundle_bytes =
        serde_json::to_vec(&pins.to_bundle(Some(rel))).unwrap();
      let bundle_path = bundle_dir.join(name);
      fs::write(&bundle_path, &bundle_bytes).unwrap();
      let pin = blake3::hash(&bundle_bytes).to_hex().to_string();
      L3VerifierBundle::from_pinned_file(&bundle_path, &pin)
    };

    // 1. Valid relative non-symlink path inside bundle_dir succeeds.
    assert_eq!(write_and_load(vk_rel, "ok.json").unwrap(), pins);

    // 2. Absolute path is rejected.
    let abs_err = write_and_load(outside_vk.clone(), "abs.json").unwrap_err();
    assert!(abs_err.contains("relative"), "unexpected error: {abs_err}");

    // 3. Parent traversal ('..') is rejected.
    let trav_err =
      write_and_load(PathBuf::from("../outside/outside-vk.bin"), "trav.json")
        .unwrap_err();
    assert!(trav_err.contains(".."), "unexpected error: {trav_err}");

    // 4. Symlink file pointing to a valid VK is rejected.
    let sym_vk = bundle_dir.join("sym-vk.bin");
    symlink(&outside_vk, &sym_vk).unwrap();
    let sym_err =
      write_and_load(PathBuf::from("sym-vk.bin"), "sym.json").unwrap_err();
    assert!(sym_err.contains("symlink"), "unexpected error: {sym_err}");

    // 5. Symlink intermediate directory is rejected.
    let sym_dir = bundle_dir.join("symdir");
    symlink(&outside_dir, &sym_dir).unwrap();
    let symdir_err =
      write_and_load(PathBuf::from("symdir/outside-vk.bin"), "symdir.json")
        .unwrap_err();
    assert!(symdir_err.contains("symlink"), "unexpected error: {symdir_err}");

    // 6. Oversized terminal VK file is rejected before allocating unbounded memory.
    let big_vk_path = bundle_dir.join("big-vk.bin");
    let big_file = fs::File::create(&big_vk_path).unwrap();
    big_file.set_len((MAX_L3_PROOF_BYTES as u64) + 1).unwrap();
    drop(big_file);
    let big_vk_err =
      write_and_load(PathBuf::from("big-vk.bin"), "bigvk.json").unwrap_err();
    assert!(
      big_vk_err.contains("maximum size limit"),
      "unexpected error: {big_vk_err}"
    );

    // 7. Oversized bundle file is rejected by from_pinned_file before reading.
    let big_bundle = bundle_dir.join("big-bundle.json");
    let big_bfile = fs::File::create(&big_bundle).unwrap();
    big_bfile.set_len((MAX_BUNDLE_BYTES as u64) + 1).unwrap();
    drop(big_bfile);
    let big_b_err =
      L3VerifierBundle::from_pinned_file(&big_bundle, &"aa".repeat(32))
        .unwrap_err();
    assert!(
      big_b_err.contains("maximum size limit"),
      "unexpected error: {big_b_err}"
    );

    // 8. Non-regular file (/dev/zero or directory) is rejected immediately.
    let dir_err =
      L3VerifierBundle::from_pinned_file(&bundle_dir, &"aa".repeat(32))
        .unwrap_err();
    assert!(
      dir_err.contains("not a regular file"),
      "unexpected error: {dir_err}"
    );
    if Path::new("/dev/zero").exists() {
      let dev_err = L3VerifierBundle::from_pinned_file(
        Path::new("/dev/zero"),
        &"aa".repeat(32),
      )
      .unwrap_err();
      assert!(
        dev_err.contains("not a regular file"),
        "unexpected error: {dev_err}"
      );
    }

    let _ = fs::remove_dir_all(&tmp);
  }

  fn check_native_plonk_l3_controls<C: AiurCurve>(
    srs: &Srs<C>,
    setup_class: SetupClass,
  ) {
    let fixture = fx::NativeL3Fixture::<C>::new(srs);
    let root_vk =
      parse_hex_32(crate::statement::RELEASE_ROOT_VK_BLAKE3, "root_vk")
        .unwrap();
    let rogue_root_vk =
      parse_hex_32(fx::ROGUE_ROOT_KEY_HEX, "rogue_root_vk").unwrap();
    let wrap_policy = WrapPolicy {
      artifact_blake3: encode_hex(&[0x11; 32]),
      key_blake3: fx::WRAP_KEY_HEX.to_owned(),
      layout_blake3: encode_hex(&[0x33; 32]),
      claim_prefix: [1, 0],
    };
    let rogue_wrap_policy = WrapPolicy {
      key_blake3: fx::ROGUE_WRAP_KEY_HEX.to_owned(),
      ..wrap_policy.clone()
    };

    let pins = L3VerifierPins {
      curve: C::CURVE,
      setup: setup_class,
      root_vk_blake3: root_vk,
      root_statement_prefix: crate::statement::RELEASE_STATEMENT_PREFIX,
      wrap_policy: wrap_policy.clone(),
      terminal_vk_sha256: fixture.vk_sha256,
      terminal_vk: fixture.vk_bytes.clone(),
      anchors: fixture.anchors.clone(),
    };

    let honest_stmt = pins.derive_statement(fx::CLAIM_BYTES).unwrap();
    let honest_args = derive_l3_public_inputs_for::<C>(&honest_stmt);
    let honest_proof =
      fixture.prove([honest_args[0].0, honest_args[1].0], [1u8; 32]);
    let honest_env = L3ProofEnvelope {
      curve: C::CURVE,
      terminal_vk_sha256: fixture.vk_sha256,
      proof: honest_proof,
    }
    .encode()
    .unwrap();

    // 1. Setup policy: development refused by default; ceremony accepted directly.
    if setup_class == SetupClass::Development {
      assert!(verify_l3_proof(fx::CLAIM_BYTES, &honest_env, &pins).is_err());
    } else {
      assert_eq!(
        verify_l3_proof(fx::CLAIM_BYTES, &honest_env, &pins).unwrap(),
        setup_class
      );
    }

    // 2. Positive control: honest L3 proof verifies.
    assert_eq!(
      verify_l3_proof_with_options(fx::CLAIM_BYTES, &honest_env, &pins, true)
        .unwrap(),
      setup_class
    );

    // 3. Wrong claim_bytes is rejected.
    assert!(
      verify_l3_proof_with_options(b"wrong-claim", &honest_env, &pins, true)
        .is_err()
    );

    // 4. Critical negative control A: valid native PLONK proof for a foreign
    // wrapper STARK key K* under the SAME terminal PLONK verifying key.
    let rogue_wrap_stmt = derive_l3_statement_from_claim_bytes(
      &root_vk,
      &pins.root_statement_prefix,
      &rogue_wrap_policy,
      fx::CLAIM_BYTES,
    )
    .unwrap();
    let rogue_wrap_args = derive_l3_public_inputs_for::<C>(&rogue_wrap_stmt);
    let rogue_wrap_proof =
      fixture.prove([rogue_wrap_args[0].0, rogue_wrap_args[1].0], [2u8; 32]);
    // Sanity check: raw native::verify_native_bytes ACCEPTS this proof on S* under the SAME VK!
    native::verify_native_bytes::<C>(
      &fixture.vk,
      &fixture.vk_sha256,
      &rogue_wrap_proof,
      &[rogue_wrap_args[0].0, rogue_wrap_args[1].0],
    )
    .unwrap();
    let rogue_wrap_env = L3ProofEnvelope {
      curve: C::CURVE,
      terminal_vk_sha256: fixture.vk_sha256,
      proof: rogue_wrap_proof,
    }
    .encode()
    .unwrap();
    assert!(
      verify_l3_proof_with_options(
        fx::CLAIM_BYTES,
        &rogue_wrap_env,
        &pins,
        true
      )
      .is_err(),
      "valid L3 proof for foreign wrapper STARK key K* must be rejected"
    );

    // 5. Critical negative control B: valid native PLONK proof for a foreign
    // root STARK key K_root* under the SAME terminal PLONK verifying key.
    let rogue_root_stmt = derive_l3_statement_from_claim_bytes(
      &rogue_root_vk,
      &pins.root_statement_prefix,
      &wrap_policy,
      fx::CLAIM_BYTES,
    )
    .unwrap();
    let rogue_root_args = derive_l3_public_inputs_for::<C>(&rogue_root_stmt);
    let rogue_root_proof =
      fixture.prove([rogue_root_args[0].0, rogue_root_args[1].0], [3u8; 32]);
    native::verify_native_bytes::<C>(
      &fixture.vk,
      &fixture.vk_sha256,
      &rogue_root_proof,
      &[rogue_root_args[0].0, rogue_root_args[1].0],
    )
    .unwrap();
    let rogue_root_env = L3ProofEnvelope {
      curve: C::CURVE,
      terminal_vk_sha256: fixture.vk_sha256,
      proof: rogue_root_proof,
    }
    .encode()
    .unwrap();
    assert!(
      verify_l3_proof_with_options(
        fx::CLAIM_BYTES,
        &rogue_root_env,
        &pins,
        true
      )
      .is_err(),
      "valid L3 proof for foreign root STARK key K_root* must be rejected"
    );

    // 6. Anchor mismatch between pinned anchors and embedded VK anchors fails closed.
    if setup_class == SetupClass::Development {
      let mut spoofed_anchor_pins = pins.clone();
      spoofed_anchor_pins.anchors[0] ^= 1;
      assert!(
        verify_l3_proof_with_options(
          fx::CLAIM_BYTES,
          &honest_env,
          &spoofed_anchor_pins,
          true
        )
        .is_err()
      );
    }

    // 7. Pinned JSON bundle round-trip + tampered proof byte rejection.
    let bundle_bytes = serde_json::to_vec(&pins.to_bundle(None)).unwrap();
    let bundle_pin = *blake3::hash(&bundle_bytes).as_bytes();
    let loaded =
      L3VerifierBundle::from_pinned_bytes(&bundle_bytes, &bundle_pin, None)
        .unwrap();
    assert_eq!(
      verify_l3_proof_with_options(fx::CLAIM_BYTES, &honest_env, &loaded, true)
        .unwrap(),
      setup_class
    );
    let mut tampered = honest_env.clone();
    *tampered.last_mut().unwrap() ^= 1;
    assert!(
      verify_l3_proof_with_options(fx::CLAIM_BYTES, &tampered, &loaded, true)
        .is_err()
    );
  }

  /// Pure-Rust native BN254 PLONK L3 verification tests: positive control,
  /// default dev-key refusal, wrong claim rejection, foreign wrapper STARK key
  /// K* negative control, foreign root STARK key K_root* negative control,
  /// anchor binding, and pinned JSON bundle round-trip.
  #[test]
  fn real_native_plonk_accepts_honest_l3_and_rejects_foreign_stark_key_bn254() {
    let srs = Srs::<Bn254Curve>::unsafe_dev_setup(16, b"l3-native-bn254-test");
    check_native_plonk_l3_controls::<Bn254Curve>(&srs, SetupClass::Development);
  }

  /// Pure-Rust native BLS12-381 PLONK L3 verification tests using the real
  /// pinned Filecoin ceremony SRS fixture (`SetupClass::Filecoin`, accepted
  /// without `--dev-srs`) plus foreign STARK key negative controls.
  #[test]
  fn real_native_plonk_accepts_honest_l3_and_rejects_foreign_stark_key_bls12_381()
   {
    let fixture_dir =
      Path::new(env!("CARGO_MANIFEST_DIR")).join(FILECOIN_PREFIX_2P8_FIXTURE);
    let srs = load_filecoin_cache(
      &fixture_dir,
      FILECOIN_PREFIX_2P8_MANIFEST_BLAKE3,
      16,
    )
    .unwrap();
    check_native_plonk_l3_controls::<Bls12381Curve>(&srs, SetupClass::Filecoin);
  }

  fn check_l3_deep_tamper_controls<C: AiurCurve>(
    srs: &Srs<C>,
    setup_class: SetupClass,
  ) {
    use crate::kzg::curve::{G1AffineOf, G1ProjectiveOf};
    use ark_ec::{CurveGroup, PrimeGroup};

    let fixture = fx::NativeL3Fixture::<C>::new(srs);
    let root_vk =
      parse_hex_32(crate::statement::RELEASE_ROOT_VK_BLAKE3, "root_vk")
        .unwrap();
    let wrap_policy = WrapPolicy {
      artifact_blake3: encode_hex(&[0x11; 32]),
      key_blake3: fx::WRAP_KEY_HEX.to_owned(),
      layout_blake3: encode_hex(&[0x33; 32]),
      claim_prefix: [1, 0],
    };
    let pins = L3VerifierPins {
      curve: C::CURVE,
      setup: setup_class,
      root_vk_blake3: root_vk,
      root_statement_prefix: crate::statement::RELEASE_STATEMENT_PREFIX,
      wrap_policy,
      terminal_vk_sha256: fixture.vk_sha256,
      terminal_vk: fixture.vk_bytes.clone(),
      anchors: fixture.anchors.clone(),
    };
    let stmt = pins.derive_statement(fx::CLAIM_BYTES).unwrap();
    let args = derive_l3_public_inputs_for::<C>(&stmt);
    let raw_proof = fixture.prove([args[0].0, args[1].0], [0x44u8; 32]);
    let decoded = native::NativeProof::<C>::from_native_bytes(&raw_proof)
      .expect("decode honest native proof");
    let wrap_env = |proof: Vec<u8>| {
      L3ProofEnvelope {
        curve: C::CURVE,
        terminal_vk_sha256: fixture.vk_sha256,
        proof,
      }
      .encode()
      .unwrap()
    };
    let honest_env = wrap_env(raw_proof.clone());
    assert_eq!(
      verify_l3_proof_with_options(fx::CLAIM_BYTES, &honest_env, &pins, true)
        .unwrap(),
      setup_class
    );

    let shift_g1 = |p: G1AffineOf<C>| -> G1AffineOf<C> {
      (G1ProjectiveOf::<C>::from(p) + G1ProjectiveOf::<C>::generator())
        .into_affine()
    };

    // 1. Mutating every cryptographic proof component fails verification through
    //    `verify_l3_proof_with_options`.
    let mutations: [(&str, Box<dyn Fn(&mut native::NativeProof<C>)>); 9] = [
      ("lro[0]", Box::new(|p| p.lro[0] = shift_g1(p.lro[0]))),
      ("z", Box::new(|p| p.z = shift_g1(p.z))),
      ("h[0]", Box::new(|p| p.h[0] = shift_g1(p.h[0]))),
      (
        "bsb22[0]",
        Box::new(|p| p.bsb22_commitments[0] = shift_g1(p.bsb22_commitments[0])),
      ),
      ("w_zeta", Box::new(|p| p.w_zeta = shift_g1(p.w_zeta))),
      ("w_zeta_omega", Box::new(|p| p.w_zeta_omega = shift_g1(p.w_zeta_omega))),
      ("claimed[0]", Box::new(|p| p.claimed_values[0] += C::FR_ONE)),
      ("claimed[1]", Box::new(|p| p.claimed_values[1] += C::FR_ONE)),
      ("z_shifted_eval", Box::new(|p| p.z_shifted_eval += C::FR_ONE)),
    ];
    for (name, mutate) in mutations {
      let mut bad = decoded.clone();
      mutate(&mut bad);
      let env = wrap_env(bad.to_native_bytes().unwrap());
      assert!(
        verify_l3_proof_with_options(fx::CLAIM_BYTES, &env, &pins, true)
          .is_err(),
        "{}: L3 accepted mutated {name}",
        C::NAME
      );
    }

    // 2. Truncated and trailing-byte native proof payloads fail closed.
    let trunc_env = wrap_env(raw_proof[..raw_proof.len() - 1].to_vec());
    assert!(
      verify_l3_proof_with_options(fx::CLAIM_BYTES, &trunc_env, &pins, true)
        .is_err()
    );
    let mut ext_proof = raw_proof.clone();
    ext_proof.push(0);
    let ext_env = wrap_env(ext_proof);
    assert!(
      verify_l3_proof_with_options(fx::CLAIM_BYTES, &ext_env, &pins, true)
        .is_err()
    );

    // 3. Forged / different-circuit VK substituted into pins with matching
    //    SHA-256 and matching envelope header MUST still fail verification!
    let mut forged_vk = fixture.vk.clone();
    forged_vk.ql = shift_g1(forged_vk.ql);
    let forged_vk_bytes = forged_vk.to_bytes().unwrap();
    let forged_vk_sha256: [u8; 32] = Sha256::digest(&forged_vk_bytes).into();
    let forged_pins = L3VerifierPins {
      terminal_vk_sha256: forged_vk_sha256,
      terminal_vk: forged_vk_bytes,
      ..pins.clone()
    };
    let forged_env = L3ProofEnvelope {
      curve: C::CURVE,
      terminal_vk_sha256: forged_vk_sha256,
      proof: raw_proof,
    }
    .encode()
    .unwrap();
    assert!(
      verify_l3_proof_with_options(
        fx::CLAIM_BYTES,
        &forged_env,
        &forged_pins,
        true
      )
      .is_err(),
      "{}: L3 accepted proof under forged VK with matching SHA-256",
      C::NAME
    );

    // 4. Ceremony bundles must reject a non-release root VK or prefix both by
    //    default (`allow_development = false`) and under `--dev-srs`
    //    (`allow_development = true`, D2b-2).
    if setup_class != SetupClass::Development {
      let mut non_release_vk_pins = pins.clone();
      non_release_vk_pins.root_vk_blake3[0] ^= 1;
      assert!(
        verify_l3_proof(fx::CLAIM_BYTES, &honest_env, &non_release_vk_pins)
          .is_err()
      );
      assert!(
        verify_l3_proof_with_options(
          fx::CLAIM_BYTES,
          &honest_env,
          &non_release_vk_pins,
          true
        )
        .is_err()
      );
      let mut non_release_prefix_pins = pins;
      non_release_prefix_pins.root_statement_prefix[1] ^= 1;
      assert!(
        verify_l3_proof(fx::CLAIM_BYTES, &honest_env, &non_release_prefix_pins)
          .is_err()
      );
      assert!(
        verify_l3_proof_with_options(
          fx::CLAIM_BYTES,
          &honest_env,
          &non_release_prefix_pins,
          true
        )
        .is_err()
      );
    }
  }

  #[test]
  fn l3_verifier_deep_tamper_controls_both_curves_and_bundle_schema() {
    let bn_srs = Srs::<Bn254Curve>::unsafe_dev_setup(16, b"l3-deep-bn254");
    check_l3_deep_tamper_controls::<Bn254Curve>(
      &bn_srs,
      SetupClass::Development,
    );

    let fixture_dir =
      Path::new(env!("CARGO_MANIFEST_DIR")).join(FILECOIN_PREFIX_2P8_FIXTURE);
    let bls_srs = load_filecoin_cache(
      &fixture_dir,
      FILECOIN_PREFIX_2P8_MANIFEST_BLAKE3,
      16,
    )
    .unwrap();
    check_l3_deep_tamper_controls::<Bls12381Curve>(
      &bls_srs,
      SetupClass::Filecoin,
    );

    // Cross-curve `IXNPPR01` proof (BN254 proof stuffed inside BLS12-381 `IXL3`
    // envelope) and BLS12-381 torsion point `(0, 2)` rejected fail-closed.
    let bn_fx = fx::NativeL3Fixture::<Bn254Curve>::new(&bn_srs);
    let bls_fx = fx::NativeL3Fixture::<Bls12381Curve>::new(&bls_srs);
    let root_vk =
      parse_hex_32(crate::statement::RELEASE_ROOT_VK_BLAKE3, "root_vk")
        .unwrap();
    let wrap_policy = WrapPolicy {
      artifact_blake3: encode_hex(&[0x11; 32]),
      key_blake3: fx::WRAP_KEY_HEX.to_owned(),
      layout_blake3: encode_hex(&[0x33; 32]),
      claim_prefix: [1, 0],
    };
    let bls_pins = L3VerifierPins {
      curve: Curve::Bls12381,
      setup: SetupClass::Filecoin,
      root_vk_blake3: root_vk,
      root_statement_prefix: crate::statement::RELEASE_STATEMENT_PREFIX,
      wrap_policy,
      terminal_vk_sha256: bls_fx.vk_sha256,
      terminal_vk: bls_fx.vk_bytes.clone(),
      anchors: bls_fx.anchors.clone(),
    };
    let bn_stmt = bls_pins.derive_statement(fx::CLAIM_BYTES).unwrap();
    let bn_args = derive_l3_public_inputs_for::<Bn254Curve>(&bn_stmt);
    let bn_proof = bn_fx.prove([bn_args[0].0, bn_args[1].0], [0x55u8; 32]);
    let cross_curve_env = L3ProofEnvelope {
      curve: Curve::Bls12381,
      terminal_vk_sha256: bls_fx.vk_sha256,
      proof: bn_proof,
    }
    .encode()
    .unwrap();
    assert!(
      verify_l3_proof(fx::CLAIM_BYTES, &cross_curve_env, &bls_pins).is_err(),
      "BLS12-381 L3 verifier accepted BN254 IXNPPR01 payload"
    );

    // BLS12-381 torsion point (0, 2) serialized into native proof rejected.
    let bls_args = derive_l3_public_inputs_for::<Bls12381Curve>(&bn_stmt);
    let bls_raw = bls_fx.prove([bls_args[0].0, bls_args[1].0], [0x66u8; 32]);
    let mut bls_proof =
      native::NativeProof::<Bls12381Curve>::from_native_bytes(&bls_raw)
        .unwrap();
    let torsion = ark_bls12_381::G1Affine::new_unchecked(
      ark_bls12_381::Fq::from(0u64),
      ark_bls12_381::Fq::from(2u64),
    );
    assert!(torsion.is_on_curve());
    assert!(!torsion.is_in_correct_subgroup_assuming_on_curve());
    bls_proof.lro[0] = torsion;
    let torsion_env = L3ProofEnvelope {
      curve: Curve::Bls12381,
      terminal_vk_sha256: bls_fx.vk_sha256,
      proof: bls_proof.to_native_bytes().unwrap(),
    }
    .encode()
    .unwrap();
    assert!(
      verify_l3_proof(fx::CLAIM_BYTES, &torsion_env, &bls_pins).is_err(),
      "BLS12-381 L3 verifier accepted torsion G1 point"
    );

    // Bundle schema negative controls (checked under valid BLAKE3 pin).
    let base_bundle = bls_pins.to_bundle(None);
    let check_bundle_rejected = |json_bytes: &[u8], label: &str| {
      let pin = *blake3::hash(json_bytes).as_bytes();
      assert!(
        L3VerifierBundle::from_pinned_bytes(json_bytes, &pin, None).is_err(),
        "bundle schema accepted {label}"
      );
    };

    // Both terminal_vk_hex and terminal_vk_path set.
    let mut both_vk = base_bundle.clone();
    both_vk.terminal_vk_path = Some(PathBuf::from("vk.bin"));
    check_bundle_rejected(
      &serde_json::to_vec(&both_vk).unwrap(),
      "both VK fields",
    );

    // Neither terminal_vk_hex nor terminal_vk_path set.
    let mut neither_vk = base_bundle.clone();
    neither_vk.terminal_vk_hex = None;
    check_bundle_rejected(
      &serde_json::to_vec(&neither_vk).unwrap(),
      "missing VK fields",
    );

    // Unsupported format.
    let mut bad_fmt = base_bundle.clone();
    bad_fmt.format = "ix-l3-verifier-v99".into();
    check_bundle_rejected(&serde_json::to_vec(&bad_fmt).unwrap(), "bad format");

    // Groth16 setup rejected for L3 PLONK.
    let mut groth16_setup = base_bundle.clone();
    groth16_setup.setup = "groth16".into();
    check_bundle_rejected(
      &serde_json::to_vec(&groth16_setup).unwrap(),
      "groth16 setup",
    );

    // Unknown JSON field rejected via deny_unknown_fields.
    let mut val = serde_json::to_value(&base_bundle).unwrap();
    val["unexpected_field"] = serde_json::json!(true);
    check_bundle_rejected(
      &serde_json::to_vec(&val).unwrap(),
      "unknown JSON field",
    );

    // Cross-curve VK bytes inside BLS12-381 bundle rejected eagerly.
    let mut cross_vk = base_bundle;
    cross_vk.terminal_vk_hex = Some(encode_hex(&bn_fx.vk_bytes));
    cross_vk.terminal_vk_sha256 = encode_hex(&bn_fx.vk_sha256);
    check_bundle_rejected(
      &serde_json::to_vec(&cross_vk).unwrap(),
      "BN254 VK in BLS12-381 bundle",
    );
  }
}
