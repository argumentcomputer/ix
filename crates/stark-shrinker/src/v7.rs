//! Endpoint 1 Protocol `v7` and `v7-zk` (128-bit Post-Quantum QROM-Q1) CPU
//! shrinker envelope and parameters.
//!
//! Uses `Goldilocks^5 = Fp[X]/(X^5 - 3)` (~320-bit extension), RFC 7693
//! `BLAKE2b-512` (64-byte `[u64; 8]` digests and 16-byte `personal` domains),
//! fixed-state chained-absorb / counter-mode-squeeze Fiat-Shamir transcripts,
//! mandatory `FriBatching::Tensor`, Stage-1 out-of-domain pinning (`z_0`), and
//! canonical EP1 parameters `(lb=4, q=130, cpow=0, qpow=28, 8-ary, lfp=8)`.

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
  types::Val,
};

/// Wire magic bytes for Endpoint 1 Protocol `v7` / `v7-zk` post-quantum envelopes.
pub const V7_ENVELOPE_MAGIC: [u8; 8] = *b"IXSTARK7";

/// Envelope version tag for Protocol `v7` (transparent PQ-128).
pub const V7_MODE_TRANSPARENT: u8 = 1;

/// Envelope version tag for Protocol `v7-zk` (zero-knowledge PQ-128).
pub const V7_MODE_ZK: u8 = 2;

/// Fixed byte length of [`V7EnvelopeHeader`]:
/// `8 (magic) + 1 (mode) + 1 (log_blowup) + 2 (num_queries LE) + 1 (qpow) + 1 (max_log_arity) + 1 (log_final_poly_len) + 1 (reserved) + 64 (shrinker_vk_digest_64) + 64 (claim_digest_64) = 144`.
pub const V7_HEADER_LEN: usize = 144;

/// Canonical Protocol `v7` / `v7-zk` Endpoint 1 FRI parameters:
/// `(lb=4, q=130, cpow=0, qpow=28, max_log_arity=3, log_final_poly_len=8)`.
pub const V7_EP1_PARAMS: V7Parameters = V7Parameters::EP1_DEFAULT;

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

/// Header carried by every `IXSTARK7` Endpoint 1 post-quantum envelope.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct V7EnvelopeHeader {
  pub zk: bool,
  pub params: V7Parameters,
  pub shrinker_vk_digest_64: [u8; 64],
  pub claim_digest_64: [u8; 64],
}

impl V7EnvelopeHeader {
  pub fn to_bytes(&self) -> Result<[u8; V7_HEADER_LEN], String> {
    let mut out = [0u8; V7_HEADER_LEN];
    out[0..8].copy_from_slice(&V7_ENVELOPE_MAGIC);
    out[8] = if self.zk { V7_MODE_ZK } else { V7_MODE_TRANSPARENT };
    out[9] = u8::try_from(self.params.log_blowup)
      .map_err(|error| format!("log_blowup exceeds u8: {error}"))?;
    let q_u16 = u16::try_from(self.params.num_queries)
      .map_err(|error| format!("num_queries exceeds u16: {error}"))?;
    out[10..12].copy_from_slice(&q_u16.to_le_bytes());
    out[12] =
      u8::try_from(self.params.query_proof_of_work_bits).map_err(|error| {
        format!("query_proof_of_work_bits exceeds u8: {error}")
      })?;
    out[13] = u8::try_from(self.params.max_log_arity)
      .map_err(|error| format!("max_log_arity exceeds u8: {error}"))?;
    out[14] = u8::try_from(self.params.log_final_poly_len)
      .map_err(|error| format!("log_final_poly_len exceeds u8: {error}"))?;
    out[15] = 0;
    out[16..80].copy_from_slice(&self.shrinker_vk_digest_64);
    out[80..144].copy_from_slice(&self.claim_digest_64);
    Ok(out)
  }

  pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
    if bytes.len() < V7_HEADER_LEN {
      return Err(format!(
        "IXSTARK7 header truncated: {} < {V7_HEADER_LEN}",
        bytes.len()
      ));
    }
    if bytes[0..8] != V7_ENVELOPE_MAGIC {
      return Err("invalid IXSTARK7 magic".into());
    }
    let zk = match bytes[8] {
      V7_MODE_TRANSPARENT => false,
      V7_MODE_ZK => true,
      other => return Err(format!("unknown IXSTARK7 mode byte {other}")),
    };
    if bytes[15] != 0 {
      return Err(format!("non-zero reserved byte {}", bytes[15]));
    }
    let params = V7Parameters {
      log_blowup: usize::from(bytes[9]),
      num_queries: usize::from(u16::from_le_bytes([bytes[10], bytes[11]])),
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: usize::from(bytes[12]),
      max_log_arity: usize::from(bytes[13]),
      log_final_poly_len: usize::from(bytes[14]),
    };
    let mut shrinker_vk_digest_64 = [0u8; 64];
    shrinker_vk_digest_64.copy_from_slice(&bytes[16..80]);
    let mut claim_digest_64 = [0u8; 64];
    claim_digest_64.copy_from_slice(&bytes[80..144]);
    Ok(Self { zk, params, shrinker_vk_digest_64, claim_digest_64 })
  }
}

/// Prove an Aiur program execution under Endpoint 1 Protocol `v7` (transparent
/// 128-bit QROM-Q1) on CPU.
pub fn prove_v7_cpu<B: WitnessField>(
  plan: &TracePlan<'_, B>,
  record: &Execution<B>,
  entry: &str,
  args: &[B::Element],
  output: &[B::Element],
  params: V7Parameters,
) -> Result<(V7EnvelopeHeader, V7BatchProof), String> {
  let backend = V7Backend::new(plan, params)?;
  let witness = backend.generate(record, entry, args)?;
  let claim_vals = backend.claim(entry, args, output)?;
  let proof = backend.prove(entry, args, output, witness)?;
  let header = V7EnvelopeHeader {
    zk: false,
    params,
    shrinker_vk_digest_64: backend.vk_digest_64(),
    claim_digest_64: hash_publics_v7(&claim_vals),
  };
  Ok((header, proof))
}

/// Prove an Aiur program execution under Endpoint 1 Protocol `v7-zk`
/// (zero-knowledge 128-bit QROM-Q1) on CPU.
pub fn prove_v7_zk_cpu<B: WitnessField>(
  plan: &TracePlan<'_, B>,
  record: &Execution<B>,
  entry: &str,
  args: &[B::Element],
  output: &[B::Element],
  params: V7Parameters,
) -> Result<(V7EnvelopeHeader, V7ZkBatchProof), String> {
  let backend = V7ZkBackend::new(plan, params)?;
  let witness = backend.generate(record, entry, args)?;
  let claim_vals = backend.claim(entry, args, output)?;
  let proof = backend.prove(entry, args, output, witness)?;
  let header = V7EnvelopeHeader {
    zk: true,
    params,
    shrinker_vk_digest_64: backend.vk_digest_64(),
    claim_digest_64: hash_publics_v7(&claim_vals),
  };
  Ok((header, proof))
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn v7_envelope_header_roundtrip_and_ep1_params_check() {
    V7_EP1_PARAMS.check().unwrap();
    let hdr = V7EnvelopeHeader {
      zk: true,
      params: V7_EP1_PARAMS,
      shrinker_vk_digest_64: [0xABu8; 64],
      claim_digest_64: [0xCDu8; 64],
    };
    let raw = hdr.to_bytes().unwrap();
    assert_eq!(raw.len(), V7_HEADER_LEN);
    assert_eq!(V7EnvelopeHeader::from_bytes(&raw).unwrap(), hdr);
    let mut bad = raw;
    bad[0] ^= 1;
    assert!(V7EnvelopeHeader::from_bytes(&bad).is_err());
  }
}
