//! Endpoint 1 Protocol `v7-128` (`F9 00`) and `v7-128-zk` (`F9 02`) post-quantum
//! CPU shrinker envelope and `CDHZ25` parameters (replacing legacy `IXSTARK7`).
//!
//! Wire header (`141` bytes, exact match with `Ix.Cert.V7.Envelope`):
//! - `[0..2]`:   `[0xF9, 0x00]` (transparent `v7-128`) or `[0xF9, 0x02]` (`v7-128-zk`)
//! - `[2..4]`:   `[0x00, 0x06]` (`IxVersion = [0x00, 0x06]`)
//! - `[4]`:      `ext_degree` (`5` = `Goldilocks^5`, `6` = `Goldilocks^6`)
//! - `[5]`:      `log_blowup` (`3` or `4`)
//! - `[6..8]`:   `num_queries` (`u16` LE: `185`, `140`, `136`)
//! - `[8]`:      `query_proof_of_work_bits` (`28`)
//! - `[9]`:      `max_log_arity` (`1` inner, `3` EP-1)
//! - `[10]`:     `log_final_poly_len` (`0` inner, `8` EP-1)
//! - `[11]`:     `flags` (bit 0 = `fixed_outer_shape`; bits 1..7 must be `0`)
//! - `[12]`:     `salt_bytes` (`0` for `F9 00`, `64` for `F9 02`)
//! - `[13..77]`: `shrinker_vk_digest_64` (`64 B` `BLAKE2b-512`)
//! - `[77..141]`: `claim_digest_64` (`64 B` `BLAKE2b-512`)

use aiur::{
  Execution,
  trace::{
    TracePlan,
    stark::{
      V7Backend, V7BatchProof, V7Parameters, V7ZkBackend, V7ZkBatchProof,
      WitnessField,
    },
  },
};
use multi_stark::{
  p3_adapter::domain_blake2b::Blake2bDomain,
  p3_field::{PrimeCharacteristicRing, PrimeField64},
  types::{
    V7_MAX_BATCH_SHARDS_FP5, V7_MAX_BATCH_SHARDS_FP6, V7_ZK_FIXED_OUTER_SHAPE,
    V7_ZK_LEAF_SALT_BYTES, Val,
  },
};

/// `Ix 1.0` `TagN(4)` prefix for `CertiFRI v7-128` (transparent).
pub const V7_128_TAG: [u8; 2] = [0xF9, 0x00];

/// `Ix 1.0` `TagN(4)` prefix for `CertiFRI v7-128-zk` (zero-knowledge).
pub const V7_128_ZK_TAG: [u8; 2] = [0xF9, 0x02];

/// `IxVersion = [0x00, 0x06]` (`Ix 0.6.0` "Bourbaki").
pub const IX_VERSION_V0_6: [u8; 2] = [0x00, 0x06];

/// Legacy ASCII prefix rejected fail-closed.
const LEGACY_IXSTARK7_MAGIC: [u8; 8] = *b"IXSTARK7";

/// Flag bit 0 in byte `11`: `fixed_outer_shape = true`.
pub const V7_FLAG_FIXED_OUTER_SHAPE: u8 = 0x01;

/// Fixed byte length of [`V7EnvelopeHeader`] (`141` bytes).
pub const V7_HEADER_LEN: usize = 141;

/// Canonical Protocol `v7-128` / `v7-128-zk` Endpoint 1 `CDHZ25` parameters:
/// `(lb=4, q=136, cpow=0, qpow=28, max_log_arity=3, log_final_poly_len=8)`.
pub const V7_EP1_PARAMS: V7Parameters = V7Parameters::EP1_DEFAULT;

/// Canonical Protocol `v7-128` inner-layer `lb = 3` `CDHZ25` parameters:
/// `(lb=3, q=185, cpow=0, qpow=28, max_log_arity=1, log_final_poly_len=0)`.
pub const V7_INNER_LB3_PARAMS: V7Parameters = V7Parameters::INNER_DEFAULT;

/// Canonical Protocol `v7-128` inner-layer `lb = 4` `CDHZ25` parameters:
/// `(lb=4, q=140, cpow=0, qpow=28, max_log_arity=1, log_final_poly_len=0)`.
pub const V7_INNER_LB4_PARAMS: V7Parameters = V7Parameters {
  log_blowup: 4,
  num_queries: 140,
  commit_proof_of_work_bits: 0,
  query_proof_of_work_bits: 28,
  max_log_arity: 1,
  log_final_poly_len: 0,
};

/// Re-exported `CDHZ25` shard caps (`<= 1,000` on `Fp^5`, `<= 4,096` on `Fp^6`).
pub const V7_BATCH_SHARDS_CAP_FP5: usize = V7_MAX_BATCH_SHARDS_FP5;
pub const V7_BATCH_SHARDS_CAP_FP6: usize = V7_MAX_BATCH_SHARDS_FP6;

/// Convert a 64-byte `BLAKE2b-512` digest into 16 canonical Goldilocks `u32`
/// limb field elements (matching `MultiStark` in-circuit `Digest64` words).
pub fn digest64_to_vals(digest: &[u8; 64]) -> [Val; 16] {
  let mut out = [Val::from_u64(0); 16];
  for (slot, chunk) in out.iter_mut().zip(digest.as_chunks::<4>().0) {
    *slot = Val::from_u64(u64::from(u32::from_le_bytes(*chunk)));
  }
  out
}

/// Compute a 64-byte `BLAKE2b-512` digest over canonical Goldilocks public
/// inputs under `Blake2bDomain::V7VerifyingKey`.
pub fn hash_publics_v7(values: &[Val]) -> [u8; 64] {
  let mut bytes = Vec::with_capacity(values.len() * 8);
  for &v in values {
    bytes.extend_from_slice(&v.as_canonical_u64().to_le_bytes());
  }
  Blake2bDomain::V7VerifyingKey.hash_bytes(&bytes)
}

/// Check `CDHZ25` query-count floor matching `Ix.Cert.V7.meetsCdhz25Floor`.
pub fn check_cdhz25_params(params: &V7Parameters) -> Result<(), String> {
  let ok = params.commit_proof_of_work_bits == 0
    && params.query_proof_of_work_bits == 28
    && ((params.log_blowup == 3
      && params.max_log_arity == 1
      && params.log_final_poly_len == 0
      && params.num_queries >= 185)
      || (params.log_blowup == 4
        && params.max_log_arity == 1
        && params.log_final_poly_len == 0
        && params.num_queries >= 140)
      || (params.log_blowup == 4
        && params.max_log_arity == 3
        && params.log_final_poly_len == 8
        && params.num_queries >= 136));
  if ok {
    Ok(())
  } else {
    Err(format!(
      "v7 parameters below CDHZ25 floor: lb={}, q={}, cpow={}, qpow={}, mla={}, lfp={}",
      params.log_blowup,
      params.num_queries,
      params.commit_proof_of_work_bits,
      params.query_proof_of_work_bits,
      params.max_log_arity,
      params.log_final_poly_len
    ))
  }
}

/// Header carried by every `F9 00` / `F9 02` Endpoint 1 post-quantum envelope.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct V7EnvelopeHeader {
  pub zk: bool,
  pub ext_degree: u8,
  pub params: V7Parameters,
  pub fixed_outer_shape: bool,
  pub salt_bytes: u8,
  pub shrinker_vk_digest_64: [u8; 64],
  pub claim_digest_64: [u8; 64],
}

impl V7EnvelopeHeader {
  pub fn to_bytes(&self) -> Result<[u8; V7_HEADER_LEN], String> {
    if !matches!(self.ext_degree, 5 | 6) {
      return Err(format!(
        "unsupported v7 ext_degree {} (expected 5 or 6)",
        self.ext_degree
      ));
    }
    if self.zk && !self.fixed_outer_shape {
      return Err("F9 02 v7-128-zk requires fixed_outer_shape = true".into());
    }
    let expected_salt =
      if self.zk { u8::try_from(V7_ZK_LEAF_SALT_BYTES).unwrap() } else { 0 };
    if self.salt_bytes != expected_salt {
      return Err(format!(
        "invalid salt_bytes {} for zk={} (expected {expected_salt})",
        self.salt_bytes, self.zk
      ));
    }
    check_cdhz25_params(&self.params)?;
    let mut out = [0u8; V7_HEADER_LEN];
    out[0..2].copy_from_slice(if self.zk { &V7_128_ZK_TAG } else { &V7_128_TAG });
    out[2..4].copy_from_slice(&IX_VERSION_V0_6);
    out[4] = self.ext_degree;
    out[5] = u8::try_from(self.params.log_blowup)
      .map_err(|error| format!("log_blowup exceeds u8: {error}"))?;
    let q_u16 = u16::try_from(self.params.num_queries)
      .map_err(|error| format!("num_queries exceeds u16: {error}"))?;
    out[6..8].copy_from_slice(&q_u16.to_le_bytes());
    out[8] = u8::try_from(self.params.query_proof_of_work_bits)
      .map_err(|error| format!("query_proof_of_work_bits exceeds u8: {error}"))?;
    out[9] = u8::try_from(self.params.max_log_arity)
      .map_err(|error| format!("max_log_arity exceeds u8: {error}"))?;
    out[10] = u8::try_from(self.params.log_final_poly_len)
      .map_err(|error| format!("log_final_poly_len exceeds u8: {error}"))?;
    out[11] = if self.fixed_outer_shape { V7_FLAG_FIXED_OUTER_SHAPE } else { 0 };
    out[12] = self.salt_bytes;
    out[13..77].copy_from_slice(&self.shrinker_vk_digest_64);
    out[77..141].copy_from_slice(&self.claim_digest_64);
    Ok(out)
  }

  pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
    if bytes.starts_with(&LEGACY_IXSTARK7_MAGIC) {
      return Err(
        "legacy IXSTARK7 header retired in Ix 0.6; use F9 00 / F9 02 (IxVersion [0x00, 0x06])"
          .into(),
      );
    }
    if bytes.len() < V7_HEADER_LEN {
      return Err(format!(
        "F9 00/02 header truncated: {} < {V7_HEADER_LEN}",
        bytes.len()
      ));
    }
    let zk = match [bytes[0], bytes[1]] {
      V7_128_TAG => false,
      V7_128_ZK_TAG => true,
      other => {
        return Err(format!(
          "invalid v7 tag [{:#04x}, {:#04x}] (expected F9 00 or F9 02)",
          other[0], other[1]
        ));
      },
    };
    if [bytes[2], bytes[3]] != IX_VERSION_V0_6 {
      return Err(format!(
        "unsupported IxVersion [{:#04x}, {:#04x}] (expected [0x00, 0x06])",
        bytes[2], bytes[3]
      ));
    }
    let ext_degree = bytes[4];
    if !matches!(ext_degree, 5 | 6) {
      return Err(format!("unsupported v7 ext_degree {ext_degree}"));
    }
    let flags = bytes[11];
    if (flags & !V7_FLAG_FIXED_OUTER_SHAPE) != 0 {
      return Err(format!("non-zero reserved flag bits {flags:#04x}"));
    }
    let fixed_outer_shape = (flags & V7_FLAG_FIXED_OUTER_SHAPE) != 0;
    if zk && !fixed_outer_shape {
      return Err("F9 02 v7-128-zk requires fixed_outer_shape = true".into());
    }
    let salt_bytes = bytes[12];
    let expected_salt =
      if zk { u8::try_from(V7_ZK_LEAF_SALT_BYTES).unwrap() } else { 0 };
    if salt_bytes != expected_salt {
      return Err(format!(
        "invalid salt_bytes {salt_bytes} for zk={zk} (expected {expected_salt})"
      ));
    }
    let params = V7Parameters {
      log_blowup: usize::from(bytes[5]),
      num_queries: usize::from(u16::from_le_bytes([bytes[6], bytes[7]])),
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: usize::from(bytes[8]),
      max_log_arity: usize::from(bytes[9]),
      log_final_poly_len: usize::from(bytes[10]),
    };
    check_cdhz25_params(&params)?;
    let mut shrinker_vk_digest_64 = [0u8; 64];
    shrinker_vk_digest_64.copy_from_slice(&bytes[13..77]);
    let mut claim_digest_64 = [0u8; 64];
    claim_digest_64.copy_from_slice(&bytes[77..141]);
    Ok(Self {
      zk,
      ext_degree,
      params,
      fixed_outer_shape,
      salt_bytes,
      shrinker_vk_digest_64,
      claim_digest_64,
    })
  }
}

/// Prove an Aiur program execution under Endpoint 1 Protocol `v7-128` (`F9 00`).
pub fn prove_v7_cpu<B: WitnessField>(
  plan: &TracePlan<'_, B>,
  record: &Execution<B>,
  entry: &str,
  args: &[B::Element],
  output: &[B::Element],
  params: V7Parameters,
) -> Result<(V7EnvelopeHeader, V7BatchProof), String> {
  check_cdhz25_params(&params)?;
  let backend = V7Backend::new(plan, params)?;
  let witness = backend.generate(record, entry, args)?;
  let claim_vals = backend.claim(entry, args, output)?;
  let proof = backend.prove(entry, args, output, witness)?;
  let header = V7EnvelopeHeader {
    zk: false,
    ext_degree: 5,
    params,
    fixed_outer_shape: true,
    salt_bytes: 0,
    shrinker_vk_digest_64: backend.vk_digest_64(),
    claim_digest_64: hash_publics_v7(&claim_vals),
  };
  Ok((header, proof))
}

/// Prove an Aiur program execution under Endpoint 1 Protocol `v7-128-zk` (`F9 02`).
pub fn prove_v7_zk_cpu<B: WitnessField>(
  plan: &TracePlan<'_, B>,
  record: &Execution<B>,
  entry: &str,
  args: &[B::Element],
  output: &[B::Element],
  params: V7Parameters,
) -> Result<(V7EnvelopeHeader, V7ZkBatchProof), String> {
  check_cdhz25_params(&params)?;
  let backend = V7ZkBackend::new(plan, params)?;
  let witness = backend.generate(record, entry, args)?;
  let claim_vals = backend.claim(entry, args, output)?;
  let proof = backend.prove(entry, args, output, witness)?;
  let header = V7EnvelopeHeader {
    zk: true,
    ext_degree: 5,
    params,
    fixed_outer_shape: V7_ZK_FIXED_OUTER_SHAPE,
    salt_bytes: u8::try_from(V7_ZK_LEAF_SALT_BYTES).unwrap(),
    shrinker_vk_digest_64: backend.vk_digest_64(),
    claim_digest_64: hash_publics_v7(&claim_vals),
  };
  Ok((header, proof))
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn f9_00_and_f9_02_header_roundtrip_and_rejects() {
    assert_eq!(V7_BATCH_SHARDS_CAP_FP5, 1_000);
    assert_eq!(V7_BATCH_SHARDS_CAP_FP6, 4_096);
    assert_eq!(V7_ZK_LEAF_SALT_BYTES, 64);
    assert!(V7_ZK_FIXED_OUTER_SHAPE);
    check_cdhz25_params(&V7_INNER_LB3_PARAMS).unwrap();
    check_cdhz25_params(&V7_INNER_LB4_PARAMS).unwrap();
    check_cdhz25_params(&V7_EP1_PARAMS).unwrap();

    for (zk, ext_degree, salt_bytes, params) in [
      (false, 5, 0, V7_INNER_LB3_PARAMS),
      (false, 6, 0, V7_INNER_LB4_PARAMS),
      (true, 5, 64, V7_EP1_PARAMS),
      (true, 6, 64, V7_EP1_PARAMS),
    ] {
      let hdr = V7EnvelopeHeader {
        zk,
        ext_degree,
        params,
        fixed_outer_shape: true,
        salt_bytes,
        shrinker_vk_digest_64: [0xABu8; 64],
        claim_digest_64: [0xCDu8; 64],
      };
      let raw = hdr.to_bytes().unwrap();
      assert_eq!(raw.len(), V7_HEADER_LEN);
      assert_eq!(&raw[0..2], if zk { &V7_128_ZK_TAG } else { &V7_128_TAG });
      assert_eq!(&raw[2..4], &IX_VERSION_V0_6);
      assert_eq!(V7EnvelopeHeader::from_bytes(&raw).unwrap(), hdr);
    }

    // Legacy IXSTARK7 rejected fail-closed.
    assert!(V7EnvelopeHeader::from_bytes(b"IXSTARK7").is_err());
    // F9 01 (v7-100) and F9 11 (legacyAkitaCat1) rejected.
    let mut bad = [0u8; V7_HEADER_LEN];
    bad[0..2].copy_from_slice(&[0xF9, 0x01]);
    bad[2..4].copy_from_slice(&IX_VERSION_V0_6);
    assert!(V7EnvelopeHeader::from_bytes(&bad).is_err());
    bad[1] = 0x11;
    assert!(V7EnvelopeHeader::from_bytes(&bad).is_err());
    // Wrong IxVersion (0.x minor mismatches, 1.0, dev 0xFF.*) rejected.
    for bad_ver in [[0x00u8, 0x05], [0x00, 0x07], [0x01, 0x00], [0xFF, 0x00]] {
      let mut bad_v = V7EnvelopeHeader {
        zk: false,
        ext_degree: 5,
        params: V7_INNER_LB3_PARAMS,
        fixed_outer_shape: true,
        salt_bytes: 0,
        shrinker_vk_digest_64: [0x11; 64],
        claim_digest_64: [0x22; 64],
      }
      .to_bytes()
      .unwrap();
      bad_v[2..4].copy_from_slice(&bad_ver);
      assert!(V7EnvelopeHeader::from_bytes(&bad_v).is_err());
    }
    // F9 02 without fixed_outer_shape or with 32B salt rejected.
    let mut zk_raw = V7EnvelopeHeader {
      zk: true,
      ext_degree: 5,
      params: V7_EP1_PARAMS,
      fixed_outer_shape: true,
      salt_bytes: 64,
      shrinker_vk_digest_64: [0x11; 64],
      claim_digest_64: [0x22; 64],
    }
    .to_bytes()
    .unwrap();
    zk_raw[11] = 0;
    assert!(V7EnvelopeHeader::from_bytes(&zk_raw).is_err());
    zk_raw[11] = V7_FLAG_FIXED_OUTER_SHAPE;
    zk_raw[12] = 32;
    assert!(V7EnvelopeHeader::from_bytes(&zk_raw).is_err());
    // Legacy pre-CDHZ25 query counts rejected.
    let old_ep1 = V7Parameters { num_queries: 130, ..V7_EP1_PARAMS };
    assert!(check_cdhz25_params(&old_ep1).is_err());
    let old_inner = V7Parameters { num_queries: 174, ..V7_INNER_LB3_PARAMS };
    assert!(check_cdhz25_params(&old_inner).is_err());
  }
}
