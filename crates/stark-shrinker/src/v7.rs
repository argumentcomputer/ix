//! Endpoint 1 Protocol `v7-128` (`F9 00`) and `v7-128-zk` (`F9 02`) post-quantum
//! STARK shrinker envelope and `CDHZ25` parameters (replacing legacy `IXSTARK7`).
//!
//! Wire header (`141` bytes, exact match with `Ix.Cert.V7.Envelope`):
//! - `[0..2]`:   `[0xF9, 0x00]` (transparent `v7-128`) or `[0xF9, 0x02]` (`v7-128-zk`)
//! - `[2..4]`:   `[0x00, 0x06]` (`IxVersion = [0x00, 0x06]`)
//! - `[4]`:      `ext_degree` (`5` = `Goldilocks^5`; strict `P1-2.3` wire parity)
//! - `[5]`:      `log_blowup` (`3` or `4`)
//! - `[6..8]`:   `num_queries` (`u16` LE: `>= 187` inner lb=3, `>= 142` inner lb=4, `== 136` EP-1)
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
      WitnessField, decode_v7_batch_proof, decode_v7_zk_batch_proof,
    },
  },
};
use multi_stark::{
  p3_field::PrimeCharacteristicRing,
  types::{
    V7_INNER_LB4_COMMIT_PARAMS, V7_INNER_LB4_FRI_PARAMS,
    V7_MAX_BATCH_SHARDS_FP5, V7_MAX_BATCH_SHARDS_FP6, V7_ZK_FIXED_OUTER_SHAPE,
    V7_ZK_LEAF_SALT_BYTES, Val,
  },
};
use stark_key::security::{
  EXTENSION_DEGREE_V7, V7_EP1_NUM_QUERIES, V7_INNER_LB4_NUM_QUERIES,
  V7_INNER_NUM_QUERIES, V7_INNER_QUERY_POW_BITS, check_v7_zk_seed,
};

/// `Ix 0.6.0` `TagN(4)` prefix for `CertiFRI v7-128` (transparent).
pub const V7_128_TAG: [u8; 2] = [0xF9, 0x00];

/// `Ix 0.6.0` `TagN(4)` prefix for `CertiFRI v7-128-zk` (zero-knowledge).
pub const V7_128_ZK_TAG: [u8; 2] = [0xF9, 0x02];

/// `IxVersion = [0x00, 0x06]` (`Ix 0.6.0` "Bourbaki").
pub const IX_VERSION_V0_6: [u8; 2] = [0x00, 0x06];

/// Full 4-byte framing prefix for `CertiFRI v7-128` (`F9 00 00 06`).
pub const V7_128_WIRE_HEADER: [u8; 4] = [0xF9, 0x00, 0x00, 0x06];

/// Full 4-byte framing prefix for `CertiFRI v7-128-zk` (`F9 02 00 06`).
pub const V7_128_ZK_WIRE_HEADER: [u8; 4] = [0xF9, 0x02, 0x00, 0x06];

/// Legacy ASCII prefix rejected fail-closed.
const LEGACY_IXSTARK7_MAGIC: [u8; 8] = *b"IXSTARK7";

/// Retired Protocol `v6` shrunk STARK magic rejected fail-closed.
pub const RETIRED_IXSTARK6_MAGIC: [u8; 9] = *b"IXSTARK6\0";

/// Retired Protocol `v6` direct IxVM magic rejected fail-closed.
pub const RETIRED_IXAIUR2_MAGIC: [u8; 8] = *b"IXAIUR2\0";

/// Retired Protocol `v6` aggregate magic rejected fail-closed.
pub const RETIRED_IXAGGR2_MAGIC: [u8; 8] = *b"IXAGGR2\0";

/// Retired legacy `F8` STARK framing prefix rejected fail-closed.
pub const RETIRED_F8_STARK_PREFIX: [u8; 4] = [0xF8, 0x00, 0x00, 0x06];

/// Flag bit 0 in byte `11`: `fixed_outer_shape = true`.
pub const V7_FLAG_FIXED_OUTER_SHAPE: u8 = 0x01;

/// Fixed byte length of [`V7EnvelopeHeader`] (`141` bytes).
pub const V7_HEADER_LEN: usize = 141;

/// Canonical Protocol `v7-128` / `v7-128-zk` Endpoint 1 `CDHZ25` parameters:
/// `(lb=4, q=136, cpow=0, qpow=28, max_log_arity=3, log_final_poly_len=8)`.
pub const V7_EP1_PARAMS: V7Parameters = V7Parameters::EP1_DEFAULT;

/// Canonical Pure Protocol `v7-128` inner-layer `lb = 3` contractive `CDHZ25`
/// parameters: `(lb=3, q=187, cpow=0, qpow=28, max_log_arity=4, log_final_poly_len=8)`.
pub const V7_INNER_LB3_PARAMS: V7Parameters = V7Parameters::INNER_ARITY16_DEFAULT;

/// Canonical Protocol `v7-128` inner-layer `lb = 4` contractive `CDHZ25`
/// parameters: `(lb=4, q=142, cpow=0, qpow=28, max_log_arity=4, log_final_poly_len=8)`.
pub const V7_INNER_LB4_PARAMS: V7Parameters = V7Parameters {
  log_blowup: V7_INNER_LB4_COMMIT_PARAMS.log_blowup,
  num_queries: V7_INNER_LB4_FRI_PARAMS.num_queries,
  commit_proof_of_work_bits: V7_INNER_LB4_FRI_PARAMS.commit_proof_of_work_bits,
  query_proof_of_work_bits: V7_INNER_LB4_FRI_PARAMS.query_proof_of_work_bits,
  max_log_arity: V7_INNER_LB4_FRI_PARAMS.max_log_arity,
  log_final_poly_len: V7_INNER_LB4_FRI_PARAMS.log_final_poly_len,
};

/// Batch limits shared by the prover and the v7 envelope checks.
pub const V7_BATCH_SHARDS_CAP_FP5: usize = V7_MAX_BATCH_SHARDS_FP5;
pub const V7_BATCH_SHARDS_CAP_FP6: usize = V7_MAX_BATCH_SHARDS_FP6;

/// Fast prefix check distinguishing `F9 00` / `F9 02` (`Ix 0.6.0`) Protocol
/// `v7` / `v7-zk` envelopes from `IXSTARK6\0` (`v6`) envelopes.
pub fn is_v7_envelope(bytes: &[u8]) -> bool {
  bytes.starts_with(&V7_128_WIRE_HEADER)
    || bytes.starts_with(&V7_128_ZK_WIRE_HEADER)
}

/// Convert a 64-byte `BLAKE2b-512` digest into 16 canonical Goldilocks `u32`
/// limb field elements (matching `MultiStark` in-circuit `Digest64` words).
pub fn digest64_to_vals(digest: &[u8; 64]) -> [Val; 16] {
  let mut out = [Val::from_u64(0); 16];
  for (slot, chunk) in out.iter_mut().zip(digest.as_chunks::<4>().0) {
    *slot = Val::from_u64(u64::from(u32::from_le_bytes(*chunk)));
  }
  out
}

/// Re-export canonical framed Protocol `v7` claim digest helpers
/// (`Blake2bDomain::V7Claim`, `"ix/v7/claim/dig\0"`).
pub use stark_verifier::v7::{hash_publics_v7, v7_claim_digest_64};

/// Check strict contractive `CDHZ25` query-count floor (Pure Protocol `v7`,
/// rejecting retired legacy binary `max_log_arity = 1` fail-closed):
/// - `commit_proof_of_work_bits == 0` and `query_proof_of_work_bits == 28`,
/// - inner `lb = 3`: `mla in 3..=4, lfp = 8, q >= 187`,
/// - inner `lb = 4`: `mla in 3..=4, lfp = 8, q >= 142`,
/// - EP-1 `lb = 4`: `mla = 3, lfp = 8, q == 136`.
pub fn check_cdhz25_params(params: &V7Parameters) -> Result<(), String> {
  if params.max_log_arity == 1 {
    return Err(format!(
      "legacy binary FRI (max_log_arity=1) was retired in Ix 0.6.0; use contractive arity-16 (mla=4, lfp=8) or arity-8 (mla=3, lfp=8) (got lb={}, q={}, lfp={})",
      params.log_blowup, params.num_queries, params.log_final_poly_len
    ));
  }
  let ok = params.commit_proof_of_work_bits == 0
    && params.query_proof_of_work_bits == V7_INNER_QUERY_POW_BITS
    && ((params.log_blowup == 3
      && (params.max_log_arity == 3 || params.max_log_arity == 4)
      && params.log_final_poly_len == 8
      && params.num_queries >= V7_INNER_NUM_QUERIES)
      || (params.log_blowup == 4
        && (params.max_log_arity == 3 || params.max_log_arity == 4)
        && params.log_final_poly_len == 8
        && params.num_queries >= V7_INNER_LB4_NUM_QUERIES)
      || (params.log_blowup == 4
        && params.max_log_arity == 3
        && params.log_final_poly_len == 8
        && params.num_queries == V7_EP1_NUM_QUERIES));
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
    if usize::from(self.ext_degree) != EXTENSION_DEGREE_V7 {
      return Err(format!(
        "unsupported v7 ext_degree {} (expected {EXTENSION_DEGREE_V7} = Goldilocks^5)",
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
    if bytes.starts_with(&RETIRED_IXSTARK6_MAGIC) {
      return Err(
        "Protocol v6 (IXSTARK6) was retired in Ix 0.6.0; use Pure v7 (F9 00 / F9 02) + CertiWHIR"
          .into(),
      );
    }
    if bytes.starts_with(&RETIRED_IXAIUR2_MAGIC)
      || bytes.starts_with(&RETIRED_IXAGGR2_MAGIC)
    {
      return Err(
        "Protocol v6 (IXAIUR2/IXAGGR2) was retired in Ix 0.6.0; use Pure v7 (F9 00 / F9 02)"
          .into(),
      );
    }
    if bytes.starts_with(&RETIRED_F8_STARK_PREFIX)
      || bytes.first() == Some(&0xF8)
    {
      return Err(
        "legacy F8 STARK envelope was retired in Ix 0.6.0; use Pure v7 (F9 00 / F9 02)"
          .into(),
      );
    }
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
    if ext_degree == 3 {
      return Err(
        "Protocol v6 Fp^3 (ext_degree=3) was retired in Ix 0.6.0; expected 5 = Goldilocks^5"
          .into(),
      );
    }
    if usize::from(ext_degree) != EXTENSION_DEGREE_V7 {
      return Err(format!(
        "unsupported v7 ext_degree {ext_degree} (expected {EXTENSION_DEGREE_V7} = Goldilocks^5)"
      ));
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

/// Encode a transparent Protocol `v7` (`F9 00`) envelope (`141 B` header +
/// canonical pinned `V7BatchProof` bytes).
pub fn encode_v7_envelope(
  header: &V7EnvelopeHeader,
  proof: &V7BatchProof,
) -> Result<Vec<u8>, String> {
  if header.zk {
    return Err("encode_v7_envelope requires transparent header (zk = false)".into());
  }
  let hdr_bytes = header.to_bytes()?;
  let body = proof.to_bytes().map_err(|e| format!("v7 proof encode: {e}"))?;
  let mut out = Vec::with_capacity(V7_HEADER_LEN + body.len());
  out.extend_from_slice(&hdr_bytes);
  out.extend_from_slice(&body);
  Ok(out)
}

/// Decode a transparent Protocol `v7` (`F9 00`) envelope fail-closed, enforcing
/// header validation, mandatory stage-1 pins, and canonical re-encoding.
pub fn decode_v7_envelope(
  bytes: &[u8],
) -> Result<(V7EnvelopeHeader, V7BatchProof), String> {
  let header = V7EnvelopeHeader::from_bytes(bytes)?;
  if header.zk {
    return Err(
      "expected F9 00 transparent v7 envelope, got F9 02 v7-zk header".into(),
    );
  }
  let body = &bytes[V7_HEADER_LEN..];
  let proof = decode_v7_batch_proof(body)
    .map_err(|e| format!("v7 proof decode: {e}"))?;
  if proof.to_bytes().map_err(|e| e.to_string())? != body {
    return Err("noncanonical or trailing v7 proof bytes".into());
  }
  Ok((header, proof))
}

/// Encode a hiding Protocol `v7-zk` (`F9 02`) envelope (`141 B` header +
/// canonical pinned `V7ZkBatchProof` bytes).
pub fn encode_v7_zk_envelope(
  header: &V7EnvelopeHeader,
  proof: &V7ZkBatchProof,
) -> Result<Vec<u8>, String> {
  if !header.zk {
    return Err("encode_v7_zk_envelope requires ZK header (zk = true)".into());
  }
  let hdr_bytes = header.to_bytes()?;
  let body =
    proof.to_bytes().map_err(|e| format!("v7-zk proof encode: {e}"))?;
  let mut out = Vec::with_capacity(V7_HEADER_LEN + body.len());
  out.extend_from_slice(&hdr_bytes);
  out.extend_from_slice(&body);
  Ok(out)
}

/// Decode a hiding Protocol `v7-zk` (`F9 02`) envelope fail-closed, enforcing
/// header validation (`fixed_outer_shape = true`, `salt_bytes = 64`),
/// mandatory stage-1 pins, and canonical re-encoding.
pub fn decode_v7_zk_envelope(
  bytes: &[u8],
) -> Result<(V7EnvelopeHeader, V7ZkBatchProof), String> {
  let header = V7EnvelopeHeader::from_bytes(bytes)?;
  if !header.zk {
    return Err(
      "expected F9 02 v7-zk envelope, got F9 00 transparent v7 header".into(),
    );
  }
  let body = &bytes[V7_HEADER_LEN..];
  let proof = decode_v7_zk_batch_proof(body)
    .map_err(|e| format!("v7-zk proof decode: {e}"))?;
  if proof.to_bytes().map_err(|e| e.to_string())? != body {
    return Err("noncanonical or trailing v7-zk proof bytes".into());
  }
  Ok((header, proof))
}

/// Prove an Aiur program execution under Protocol `v7-128` (`F9 00`) on CPU.
pub fn prove_v7_cpu<B: WitnessField>(
  plan: &TracePlan<'_, B>,
  record: &Execution<B>,
  entry: &str,
  args: &[B::Element],
  output: &[B::Element],
  params: V7Parameters,
) -> Result<(V7EnvelopeHeader, V7BatchProof), String> {
  prove_v7_on_device(plan, record, entry, args, output, params, None)
}

/// Prove an Aiur program execution under Protocol `v7-128` (`F9 00`) targeting
/// an optional CUDA device (failing closed on CPU-only builds when `Some`).
pub fn prove_v7_on_device<B: WitnessField>(
  plan: &TracePlan<'_, B>,
  record: &Execution<B>,
  entry: &str,
  args: &[B::Element],
  output: &[B::Element],
  params: V7Parameters,
  device: Option<i32>,
) -> Result<(V7EnvelopeHeader, V7BatchProof), String> {
  if device.is_some() && !cfg!(feature = "cuda") {
    return Err(
      "GPU device requested for v7 proving from a CPU build; build with --features cuda"
        .into(),
    );
  }
  check_cdhz25_params(&params)?;
  let backend = V7Backend::new_on_device(plan, params, device)?;
  let witness = backend.generate(record, entry, args)?;
  let claim_vals = backend.claim(entry, args, output)?;
  let proof = backend.prove(entry, args, output, witness)?;
  let header = V7EnvelopeHeader {
    zk: false,
    ext_degree: u8::try_from(EXTENSION_DEGREE_V7).unwrap(),
    params,
    fixed_outer_shape: true,
    salt_bytes: 0,
    shrinker_vk_digest_64: backend.vk_digest_64(),
    claim_digest_64: hash_publics_v7(&claim_vals),
  };
  Ok((header, proof))
}

/// Verify a transparent Protocol `v7-128` (`F9 00`) header and proof against a
/// trusted [`TracePlan`] and expected public `(entry, args, output)`.
pub fn verify_v7_cpu<B: WitnessField>(
  plan: &TracePlan<'_, B>,
  entry: &str,
  args: &[B::Element],
  output: &[B::Element],
  header: &V7EnvelopeHeader,
  proof: &V7BatchProof,
) -> Result<(), String> {
  if header.zk {
    return Err("verify_v7_cpu rejected F9 02 v7-zk header".into());
  }
  // Re-validate all header invariants (tag/ext_degree/salt/CDHZ25 floor).
  let _ = header.to_bytes()?;
  let backend = V7Backend::for_verification(plan, header.params)?;
  if header.shrinker_vk_digest_64 != backend.vk_digest_64() {
    return Err("v7 envelope vk_digest_64 mismatch".into());
  }
  let claim_vals = backend.claim(entry, args, output)?;
  if header.claim_digest_64 != hash_publics_v7(&claim_vals) {
    return Err("v7 envelope claim_digest_64 mismatch".into());
  }
  backend.verify(entry, args, output, proof)
}

/// Decode and verify a full `F9 00` Protocol `v7-128` wire envelope on CPU.
pub fn verify_v7_envelope<B: WitnessField>(
  plan: &TracePlan<'_, B>,
  entry: &str,
  args: &[B::Element],
  output: &[B::Element],
  envelope: &[u8],
) -> Result<V7EnvelopeHeader, String> {
  let (header, proof) = decode_v7_envelope(envelope)?;
  verify_v7_cpu(plan, entry, args, output, &header, &proof)?;
  Ok(header)
}

/// Prove an Aiur program execution under Protocol `v7-128-zk` (`F9 02`) on CPU.
pub fn prove_v7_zk_cpu<B: WitnessField>(
  plan: &TracePlan<'_, B>,
  record: &Execution<B>,
  entry: &str,
  args: &[B::Element],
  output: &[B::Element],
  params: V7Parameters,
) -> Result<(V7EnvelopeHeader, V7ZkBatchProof), String> {
  prove_v7_zk_on_device(plan, record, entry, args, output, params, None, None)
}

/// Prove an Aiur program execution under Protocol `v7-128-zk` (`F9 02`) on CPU
/// after enforcing `zk_seed.len() >= 32`.
pub fn prove_v7_zk_cpu_with_seed<B: WitnessField>(
  plan: &TracePlan<'_, B>,
  record: &Execution<B>,
  entry: &str,
  args: &[B::Element],
  output: &[B::Element],
  params: V7Parameters,
  zk_seed: &[u8],
) -> Result<(V7EnvelopeHeader, V7ZkBatchProof), String> {
  prove_v7_zk_on_device(
    plan,
    record,
    entry,
    args,
    output,
    params,
    Some(zk_seed),
    None,
  )
}

/// Prove an Aiur program execution under Protocol `v7-128-zk` (`F9 02`)
/// targeting an optional CUDA device and optional caller-supplied `zk_seed`
/// (`>= 32` bytes when `Some`).
#[allow(clippy::too_many_arguments)]
pub fn prove_v7_zk_on_device<B: WitnessField>(
  plan: &TracePlan<'_, B>,
  record: &Execution<B>,
  entry: &str,
  args: &[B::Element],
  output: &[B::Element],
  params: V7Parameters,
  zk_seed: Option<&[u8]>,
  device: Option<i32>,
) -> Result<(V7EnvelopeHeader, V7ZkBatchProof), String> {
  if device.is_some() && !cfg!(feature = "cuda") {
    return Err(
      "GPU device requested for v7-zk proving from a CPU build; build with --features cuda"
        .into(),
    );
  }
  if let Some(seed) = zk_seed {
    check_v7_zk_seed(seed)?;
  }
  check_cdhz25_params(&params)?;
  let backend = V7ZkBackend::new_on_device(plan, params, device)?;
  let witness = backend.generate(record, entry, args)?;
  let claim_vals = backend.claim(entry, args, output)?;
  let proof = match zk_seed {
    Some(seed) => backend.prove_with_seed(entry, args, output, witness, seed)?,
    None => backend.prove(entry, args, output, witness)?,
  };
  let header = V7EnvelopeHeader {
    zk: true,
    ext_degree: u8::try_from(EXTENSION_DEGREE_V7).unwrap(),
    params,
    fixed_outer_shape: V7_ZK_FIXED_OUTER_SHAPE,
    salt_bytes: u8::try_from(V7_ZK_LEAF_SALT_BYTES).unwrap(),
    shrinker_vk_digest_64: backend.vk_digest_64(),
    claim_digest_64: hash_publics_v7(&claim_vals),
  };
  Ok((header, proof))
}

/// Verify a hiding Protocol `v7-128-zk` (`F9 02`) header and proof against a
/// trusted [`TracePlan`] and expected public `(entry, args, output)`.
pub fn verify_v7_zk_cpu<B: WitnessField>(
  plan: &TracePlan<'_, B>,
  entry: &str,
  args: &[B::Element],
  output: &[B::Element],
  header: &V7EnvelopeHeader,
  proof: &V7ZkBatchProof,
) -> Result<(), String> {
  if !header.zk {
    return Err("verify_v7_zk_cpu rejected F9 00 transparent v7 header".into());
  }
  let _ = header.to_bytes()?;
  let backend = V7ZkBackend::for_verification(plan, header.params)?;
  if header.shrinker_vk_digest_64 != backend.vk_digest_64() {
    return Err("v7-zk envelope vk_digest_64 mismatch".into());
  }
  let claim_vals = backend.claim(entry, args, output)?;
  if header.claim_digest_64 != hash_publics_v7(&claim_vals) {
    return Err("v7-zk envelope claim_digest_64 mismatch".into());
  }
  backend.verify(entry, args, output, proof)
}

/// Decode and verify a full `F9 02` Protocol `v7-128-zk` wire envelope on CPU.
pub fn verify_v7_zk_envelope<B: WitnessField>(
  plan: &TracePlan<'_, B>,
  entry: &str,
  args: &[B::Element],
  output: &[B::Element],
  envelope: &[u8],
) -> Result<V7EnvelopeHeader, String> {
  let (header, proof) = decode_v7_zk_envelope(envelope)?;
  verify_v7_zk_cpu(plan, entry, args, output, &header, &proof)?;
  Ok(header)
}

#[cfg(test)]
mod tests {
  use super::*;
  use multi_stark::p3_field::PrimeField64;

  #[test]
  fn f9_00_and_f9_02_header_roundtrip_and_rejects() {
    assert_eq!(V7_BATCH_SHARDS_CAP_FP5, 4_096);
    assert_eq!(V7_BATCH_SHARDS_CAP_FP6, 4_096);
    assert_eq!(V7_ZK_LEAF_SALT_BYTES, 64);
    const { assert!(V7_ZK_FIXED_OUTER_SHAPE); }
    assert_eq!(V7_INNER_LB3_PARAMS.num_queries, 187);
    assert_eq!(V7_INNER_LB4_PARAMS.num_queries, 142);
    for params in [V7_INNER_LB3_PARAMS, V7_INNER_LB4_PARAMS] {
      assert_eq!(params.max_log_arity, 4);
      assert_eq!(params.log_final_poly_len, 8);
      assert_eq!(params.commit_proof_of_work_bits, 0);
      assert_eq!(params.query_proof_of_work_bits, 28);
    }
    assert_eq!(V7_EP1_PARAMS.num_queries, 136);
    check_cdhz25_params(&V7_INNER_LB3_PARAMS).unwrap();
    check_cdhz25_params(&V7_INNER_LB4_PARAMS).unwrap();
    check_cdhz25_params(&V7_EP1_PARAMS).unwrap();

    for (zk, salt_bytes, params) in [
      (false, 0, V7_INNER_LB3_PARAMS),
      (false, 0, V7_INNER_LB4_PARAMS),
      (false, 0, V7_EP1_PARAMS),
      (true, 64, V7_INNER_LB3_PARAMS),
      (true, 64, V7_INNER_LB4_PARAMS),
      (true, 64, V7_EP1_PARAMS),
    ] {
      let hdr = V7EnvelopeHeader {
        zk,
        ext_degree: 5,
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
      assert!(is_v7_envelope(&raw));
      assert_eq!(V7EnvelopeHeader::from_bytes(&raw).unwrap(), hdr);
    }

    // Strict P1-2.3 parity: ext_degree = 6 rejected fail-closed on wire.
    let fp6_hdr = V7EnvelopeHeader {
      zk: false,
      ext_degree: 6,
      params: V7_INNER_LB4_PARAMS,
      fixed_outer_shape: true,
      salt_bytes: 0,
      shrinker_vk_digest_64: [0x11; 64],
      claim_digest_64: [0x22; 64],
    };
    assert!(fp6_hdr.to_bytes().is_err());
    let mut fp6_raw = V7EnvelopeHeader { ext_degree: 5, ..fp6_hdr }
      .to_bytes()
      .unwrap();
    fp6_raw[4] = 6;
    assert!(V7EnvelopeHeader::from_bytes(&fp6_raw).is_err());

    // Legacy IXSTARK7, IXSTARK6\0, IXAIUR2\0, IXAGGR2\0, F8, Fp^3, and mla=1 rejected fail-closed.
    assert!(V7EnvelopeHeader::from_bytes(b"IXSTARK7").is_err());
    assert!(!is_v7_envelope(b"IXSTARK6\0"));
    let err_v6 = V7EnvelopeHeader::from_bytes(b"IXSTARK6\0payload").unwrap_err();
    assert!(err_v6.contains("IXSTARK6") && err_v6.contains("retired"), "{err_v6}");
    let err_ixvm = V7EnvelopeHeader::from_bytes(b"IXAIUR2\0payload").unwrap_err();
    assert!(err_ixvm.contains("retired"), "{err_ixvm}");
    let err_aggr = V7EnvelopeHeader::from_bytes(b"IXAGGR2\0payload").unwrap_err();
    assert!(err_aggr.contains("retired"), "{err_aggr}");
    let err_f8 = V7EnvelopeHeader::from_bytes(&[0xF8, 0x00, 0x00, 0x06, 0x03]).unwrap_err();
    assert!(err_f8.contains("F8") && err_f8.contains("retired"), "{err_f8}");
    let mut fp3_raw = V7EnvelopeHeader {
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
    fp3_raw[4] = 3;
    let err_fp3 = V7EnvelopeHeader::from_bytes(&fp3_raw).unwrap_err();
    assert!(err_fp3.contains("Fp^3") && err_fp3.contains("retired"), "{err_fp3}");
    let err_mla1 = check_cdhz25_params(&V7Parameters::INNER_DEFAULT).unwrap_err();
    assert!(err_mla1.contains("max_log_arity=1") && err_mla1.contains("retired"), "{err_mla1}");
    let err_mla1_lb4 =
      check_cdhz25_params(&V7Parameters::INNER_LB4_DEFAULT).unwrap_err();
    assert!(
      err_mla1_lb4.contains("max_log_arity=1") && err_mla1_lb4.contains("retired"),
      "{err_mla1_lb4}"
    );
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
    // Legacy pre-CDHZ25 and pre-union-bound query counts rejected.
    for bad_params in [
      V7Parameters { num_queries: 130, ..V7_EP1_PARAMS },
      V7Parameters { num_queries: 135, ..V7_EP1_PARAMS },
      V7Parameters { num_queries: 137, ..V7_EP1_PARAMS },
      V7Parameters { num_queries: 174, ..V7_INNER_LB3_PARAMS },
      V7Parameters { num_queries: 185, ..V7_INNER_LB3_PARAMS },
      V7Parameters { num_queries: 186, ..V7_INNER_LB3_PARAMS },
      V7Parameters { num_queries: 140, ..V7_INNER_LB4_PARAMS },
      V7Parameters { num_queries: 141, ..V7_INNER_LB4_PARAMS },
    ] {
      assert!(check_cdhz25_params(&bad_params).is_err(), "{bad_params:?}");
    }
  }

  #[test]
  fn v7_envelope_guards_reject_mode_swap_and_short_seed_and_cpu_gpu() {
    use aiur::{
      bytecode::{
        Binary, Entry, Function, Instruction, Program as RawProgram, Type,
        VERSION,
      },
      trace::{
        Action, Chip, ChipDepth, ColumnWrite, FunctionPlan, Polynomial,
        PopulationStep, TraceArtifact,
      },
      value::IoType,
    };

    let raw = RawProgram {
      version: VERSION,
      modulus: Val::ORDER_U64,
      functions: vec![Function {
        name: "inc".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 3,
        code: vec![
          Instruction::Literal { dest: 1, value: 1 },
          Instruction::Binary {
            dest: 2,
            operator: Binary::Add,
            left: 0,
            right: 1,
          },
          Instruction::Ret { value: vec![2] },
        ],
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "inc".into(),
        function: 0,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      }],
    };
    let trace = TraceArtifact {
      version: 3,
      modulus: Val::ORDER_U64,
      limbs: vec![],
      chips: vec![Chip {
        name: "inc".into(),
        width: 4,
        activation: 3,
        inputs: vec![0],
        output: vec![Polynomial::Var(2)],
        constraints: vec![
          Polynomial::Sub(Box::new([Polynomial::Var(1), Polynomial::Var(3)])),
          Polynomial::Sub(Box::new([
            Polynomial::Var(2),
            Polynomial::Add(Box::new([Polynomial::Var(0), Polynomial::Var(1)])),
          ])),
        ],
        sends: vec![],
        memory: vec![],
        depth: ChipDepth::default(),
      }],
      functions: vec![FunctionPlan {
        name: "inc".into(),
        chip: "inc".into(),
        witnesses: 3,
        inputs: vec![0],
        output: vec![2],
        steps: vec![
          PopulationStep {
            guard: Polynomial::Const(1),
            action: Action::Assign {
              dest: vec![1],
              values: vec![Polynomial::Const(1)],
            },
          },
          PopulationStep {
            guard: Polynomial::Const(1),
            action: Action::Assign {
              dest: vec![2],
              values: vec![Polynomial::Add(Box::new([
                Polynomial::Var(0),
                Polynomial::Var(1),
              ]))],
            },
          },
        ],
        writes: (0..3)
          .map(|col| ColumnWrite {
            column: col,
            source: col,
            guard: Polynomial::Const(1),
          })
          .collect(),
      }],
      groups: vec![],
      vectorized: vec![],
    };
    let mut checked = raw.check().expect("check");
    checked.track_depth(&trace).expect("depth");
    let plan = TracePlan::new(&checked, trace).expect("plan");
    let rec = checked.execute("inc", vec![41]).expect("exec");
    assert_eq!(rec.output, vec![42]);

    // Short zk_seed (< 32 B) fails closed before proving.
    let err = prove_v7_zk_cpu_with_seed(
      &plan,
      &rec,
      "inc",
      &[41],
      &[42],
      V7_INNER_LB3_PARAMS,
      &[0x99u8; 31],
    )
    .err()
    .expect("short zk_seed must be rejected");
    assert!(err.contains("seed too short"), "{err}");

    // GPU request on CPU build fails closed.
    #[cfg(not(feature = "cuda"))]
    {
      assert!(
        prove_v7_on_device(
          &plan,
          &rec,
          "inc",
          &[41],
          &[42],
          V7_INNER_LB3_PARAMS,
          Some(0),
        )
        .is_err()
      );
      assert!(
        prove_v7_zk_on_device(
          &plan,
          &rec,
          "inc",
          &[41],
          &[42],
          V7_INNER_LB3_PARAMS,
          Some(&[0x99u8; 32]),
          Some(0),
        )
        .is_err()
      );
    }

    // Swapping F9 00 and F9 02 envelope headers fails closed on decode.
    let hdr_t = V7EnvelopeHeader {
      zk: false,
      ext_degree: 5,
      params: V7_INNER_LB3_PARAMS,
      fixed_outer_shape: true,
      salt_bytes: 0,
      shrinker_vk_digest_64: [0x11; 64],
      claim_digest_64: [0x22; 64],
    };
    let hdr_z = V7EnvelopeHeader {
      zk: true,
      ext_degree: 5,
      params: V7_INNER_LB3_PARAMS,
      fixed_outer_shape: true,
      salt_bytes: 64,
      shrinker_vk_digest_64: [0x11; 64],
      claim_digest_64: [0x22; 64],
    };
    assert!(decode_v7_zk_envelope(&hdr_t.to_bytes().unwrap()).is_err());
    assert!(decode_v7_envelope(&hdr_z.to_bytes().unwrap()).is_err());
  }
}
