//! Protocol `v7` (`F9 00`, `Fp^5` + `BLAKE2b-512` + Stage-1 pinning) and
//! `v7-zk` (`F9 02`, `64 B` keyed `BLAKE2b-512` leaf salts, `zk_seed.len() >= 32`,
//! `W_R = 8` randomizer, and `fixed_outer_shape = true`) proving and
//! verification handles for `ix-prover`.
//!
//! Wraps [`aiur::trace::stark::V7Backend`] / [`V7ZkBackend`] and
//! [`stark_shrinker::v7`] `F9 00` / `F9 02` framing over `ix-prover`'s cached
//! [`Program`] handles, with clean CPU default execution and `#[cfg(feature = "cuda")]`
//! device plumbing ready for `multi-stark/cuda` `v7` / `v7-zk`.

use std::{sync::Arc, time::Instant};

use aggregate_controller::streams::Streams as AggrStreams;
use aiur::{
  Execution,
  field::FieldBackend,
  library::advice::AdviceBuilder,
  trace::stark::{
    V7Backend, V7BatchProof, V7Parameters, V7ZkBackend, V7ZkBatchProof,
    decode_v7_batch_proof, decode_v7_zk_batch_proof,
  },
};
use multi_stark::{
  p3_field::PrimeField64,
  types::{V7_ZK_FIXED_OUTER_SHAPE, V7_ZK_LEAF_SALT_BYTES, Val},
};
use stark_key::security::{EXTENSION_DEGREE_V7, check_v7_zk_seed};
use stark_shrinker::v7::{
  V7_128_WIRE_HEADER, V7_128_ZK_WIRE_HEADER, V7_HEADER_LEN, V7EnvelopeHeader,
  check_cdhz25_params, decode_v7_envelope, decode_v7_zk_envelope,
  encode_v7_envelope, encode_v7_zk_envelope, hash_publics_v7,
};
use stark_verifier::v7::{
  V7_AGGR_ENTRY, v7_aggr_args, v7_vk_to_bytes, v7_zk_vk_to_bytes,
};

use crate::{
  Field,
  protocol::{Kind, ProtocolMode, Request},
  system::Program,
  tools,
};

/// Result of proving an execution under Protocol `v7` (`F9 00`).
pub struct V7Proven {
  pub mode: ProtocolMode,
  pub header: V7EnvelopeHeader,
  pub proof: V7BatchProof,
  /// Canonical serialized `V7BatchProof` bytes (body after the 141-byte header).
  pub proof_bytes: Vec<u8>,
  /// Full `141 B` `F9 00` wire header + canonical `proof_bytes` when `params`
  /// meets the production `CDHZ25` floor (`None` only for below-floor tests).
  pub envelope_bytes: Option<Vec<u8>>,
  pub vk_digest_64: [u8; 64],
  pub claim_digest_64: [u8; 64],
  pub witness_ms: f64,
  pub prove_ms: f64,
}

/// Result of proving an execution under Protocol `v7-zk` (`F9 02`).
pub struct V7ZkProven {
  pub mode: ProtocolMode,
  pub header: V7EnvelopeHeader,
  pub proof: V7ZkBatchProof,
  /// Canonical serialized `V7ZkBatchProof` bytes (body after the 141-byte header).
  pub proof_bytes: Vec<u8>,
  /// Full `141 B` `F9 02` wire header + canonical `proof_bytes` when `params`
  /// meets the production `CDHZ25` floor (`None` only for below-floor tests).
  pub envelope_bytes: Option<Vec<u8>>,
  pub vk_digest_64: [u8; 64],
  pub claim_digest_64: [u8; 64],
  pub witness_ms: f64,
  pub prove_ms: f64,
}

struct V7SystemInner {
  program: Program,
  parameters: V7Parameters,
  backend: V7Backend<'static, 'static, Field>,
  device: Option<i32>,
}

/// A checked [`Program`] prepared for Protocol `v7` (`F9 00`, `Fp^5` +
/// `BLAKE2b-512` + Stage-1 pinning) proving and verification.
#[derive(Clone)]
pub struct V7System(Arc<V7SystemInner>);

impl V7System {
  /// Prepare a CPU Protocol `v7` system enforcing the 128-bit PQ `CDHZ25` floor.
  pub fn prepare(
    program: &Program,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::prepare_on_device(program, parameters, None)
  }

  /// Prepare a Protocol `v7` system targeting an optional CUDA device (rejects
  /// GPU requests in CPU-only builds and negative device indices).
  pub fn prepare_on_device(
    program: &Program,
    parameters: V7Parameters,
    device: Option<i32>,
  ) -> Result<Self, String> {
    let plan = program.plan()?;
    let backend = V7Backend::new_on_device(plan, parameters, device)?;
    Ok(Self(Arc::new(V7SystemInner {
      program: program.clone(),
      parameters,
      backend,
      device,
    })))
  }

  /// Prepare a CPU Protocol `v7` system without enforcing the 128-bit PQ floor
  /// (for fast unit tests and diagnostics only; never use in production).
  #[doc(hidden)]
  pub fn prepare_below_floor(
    program: &Program,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    let plan = program.plan()?;
    let backend = V7Backend::new_below_floor(plan, parameters)?;
    Ok(Self(Arc::new(V7SystemInner {
      program: program.clone(),
      parameters,
      backend,
      device: None,
    })))
  }

  pub fn program(&self) -> &Program {
    &self.0.program
  }

  pub fn parameters(&self) -> V7Parameters {
    self.0.parameters
  }

  pub fn device(&self) -> Option<i32> {
    self.0.device
  }

  pub fn vk_digest_64(&self) -> [u8; 64] {
    self.0.backend.vk_digest_64()
  }

  pub fn circuits(&self) -> usize {
    self.0.backend.system().circuits.len()
  }

  pub fn backend(&self) -> &V7Backend<'static, 'static, Field> {
    &self.0.backend
  }

  /// Dense Protocol `v7` verifying-key bytes (layout version `8`, matching
  /// `MultiStark/MultiStark/Modules/V7/SystemDeserializeV7.lean`).
  pub fn vk_bytes(&self) -> Result<Vec<u8>, String> {
    v7_vk_to_bytes(self.0.backend.system(), self.0.parameters)
  }

  /// Function-table entry index carried in `entry`'s public claim
  /// (`[1, entry_index, ...args, ...output]`).
  pub fn entry_index(&self, entry: &str, arity: usize) -> Result<u64, String> {
    let claim =
      self.0.backend.claim(entry, &vec![Val::default(); arity], &[])?;
    let [_channel, idx, ..] = claim.as_slice() else {
      return Err(format!("entry {entry}: claim missing call header"));
    };
    Ok(idx.as_canonical_u64())
  }

  /// Execute `MultiStark::ix_aggr_v7` against aggregation IO streams (`0..6`),
  /// returning the 16 canonical field arguments and execution record.
  pub fn execute_aggr_v7(
    &self,
    streams: &AggrStreams<'_>,
    allowed_blob: &[u8],
    out_claim_bytes: &[u8],
  ) -> Result<(Vec<Val>, Execution<Field>), String> {
    execute_aggr_v7_on_program(
      &self.0.program,
      streams,
      allowed_blob,
      out_claim_bytes,
    )
  }

  /// Execute, prove under Protocol `v7` (`F9 00`), and self-verify one
  /// `MultiStark::ix_aggr_v7` recursive aggregation step.
  pub fn prove_aggr_v7(
    &self,
    streams: &AggrStreams<'_>,
    allowed_blob: &[u8],
    out_claim_bytes: &[u8],
  ) -> Result<V7Proven, String> {
    let (args, record) =
      self.execute_aggr_v7(streams, allowed_blob, out_claim_bytes)?;
    let proven =
      self.prove_record(&record, V7_AGGR_ENTRY, &args, &record.output)?;
    self.verify_proof(V7_AGGR_ENTRY, &args, &record.output, &proven.proof)?;
    Ok(proven)
  }

  /// Prove an executed [`Execution`] under Protocol `v7` (`F9 00`), returning
  /// the canonical proof bytes and (for `CDHZ25`-admitted parameters) the
  /// 141-byte `F9 00 00 06` framed wire envelope.
  pub fn prove_record(
    &self,
    record: &Execution<Field>,
    entry: &str,
    args: &[Val],
    output: &[Val],
  ) -> Result<V7Proven, String> {
    let t_wit = Instant::now();
    let witness = self.0.backend.generate(record, entry, args)?;
    let witness_ms = t_wit.elapsed().as_secs_f64() * 1_000.0;

    let t_prove = Instant::now();
    let proof = self.0.backend.prove(entry, args, output, witness)?;
    let prove_ms = t_prove.elapsed().as_secs_f64() * 1_000.0;

    let claim_vals = self.0.backend.claim(entry, args, output)?;
    let vk_digest_64 = self.0.backend.vk_digest_64();
    let claim_digest_64 = hash_publics_v7(&claim_vals);
    let header = V7EnvelopeHeader {
      zk: false,
      ext_degree: u8::try_from(EXTENSION_DEGREE_V7).unwrap(),
      params: self.0.parameters,
      fixed_outer_shape: true,
      salt_bytes: 0,
      shrinker_vk_digest_64: vk_digest_64,
      claim_digest_64,
    };
    let proof_bytes =
      proof.to_bytes().map_err(|e| format!("v7 proof encode: {e}"))?;
    let envelope_bytes = if check_cdhz25_params(&self.0.parameters).is_ok() {
      let env = encode_v7_envelope(&header, &proof)?;
      debug_assert!(env.starts_with(&V7_128_WIRE_HEADER));
      debug_assert_eq!(env.len(), V7_HEADER_LEN + proof_bytes.len());
      Some(env)
    } else {
      None
    };
    Ok(V7Proven {
      mode: ProtocolMode::V7,
      header,
      proof,
      proof_bytes,
      envelope_bytes,
      vk_digest_64,
      claim_digest_64,
      witness_ms,
      prove_ms,
    })
  }

  /// Bind, execute, prove, and self-verify a [`Request`] under Protocol `v7`
  /// (`F9 00`).
  pub fn prove_request(
    &self,
    kind: Kind,
    request: &Request,
  ) -> Result<V7Proven, String> {
    let (entry, args, record) =
      tools::execute_request_for_v7(&self.0.program, kind, request)?;
    let proven = self.prove_record(&record, &entry, &args, &record.output)?;
    self.verify_proof(&entry, &args, &record.output, &proven.proof)?;
    Ok(proven)
  }

  /// Verify a decoded [`V7BatchProof`] against this system.
  pub fn verify_proof(
    &self,
    entry: &str,
    args: &[Val],
    output: &[Val],
    proof: &V7BatchProof,
  ) -> Result<(), String> {
    self.0.backend.verify(entry, args, output, proof)
  }

  /// Decode and verify raw canonical `V7BatchProof` bytes (without the 141-byte
  /// `F9 00` header).
  pub fn verify_proof_bytes(
    &self,
    entry: &str,
    args: &[Val],
    output: &[Val],
    bytes: &[u8],
  ) -> Result<usize, String> {
    let proof = decode_v7_batch_proof(bytes)
      .map_err(|e| format!("v7 proof decode: {e}"))?;
    if proof.to_bytes().map_err(|e| e.to_string())? != bytes {
      return Err("noncanonical or trailing v7 proof bytes".into());
    }
    self.0.backend.verify(entry, args, output, &proof)?;
    Ok(proof.proofs.len())
  }

  /// Decode and verify a full `F9 00 00 06` (`141 B` header + canonical
  /// `V7BatchProof`) envelope fail-closed.
  pub fn verify_envelope(
    &self,
    entry: &str,
    args: &[Val],
    output: &[Val],
    envelope: &[u8],
  ) -> Result<V7EnvelopeHeader, String> {
    let (header, proof) = decode_v7_envelope(envelope)?;
    if header.params != self.0.parameters {
      return Err(format!(
        "v7 envelope params {:?} differ from system params {:?}",
        header.params, self.0.parameters
      ));
    }
    if header.shrinker_vk_digest_64 != self.0.backend.vk_digest_64() {
      return Err("v7 envelope vk_digest_64 mismatch".into());
    }
    let claim_vals = self.0.backend.claim(entry, args, output)?;
    if header.claim_digest_64 != hash_publics_v7(&claim_vals) {
      return Err("v7 envelope claim_digest_64 mismatch".into());
    }
    self.0.backend.verify(entry, args, output, &proof)?;
    Ok(header)
  }
}

struct V7ZkSystemInner {
  program: Program,
  parameters: V7Parameters,
  backend: V7ZkBackend<'static, 'static, Field>,
  device: Option<i32>,
}

/// A checked [`Program`] prepared for Protocol `v7-zk` (`F9 02`, `Fp^5` +
/// `64 B` keyed `BLAKE2b-512` leaf salts + `W_R = 8` + `fixed_outer_shape` +
/// `zk_seed.len() >= 32`) proving and verification.
#[derive(Clone)]
pub struct V7ZkSystem(Arc<V7ZkSystemInner>);

impl V7ZkSystem {
  /// Prepare a CPU Protocol `v7-zk` system enforcing the 128-bit PQ `CDHZ25`
  /// floor.
  pub fn prepare(
    program: &Program,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::prepare_on_device(program, parameters, None)
  }

  /// Prepare a Protocol `v7-zk` system targeting an optional CUDA device
  /// (rejects GPU requests in CPU-only builds and negative device indices).
  pub fn prepare_on_device(
    program: &Program,
    parameters: V7Parameters,
    device: Option<i32>,
  ) -> Result<Self, String> {
    let plan = program.plan()?;
    let backend = V7ZkBackend::new_on_device(plan, parameters, device)?;
    Ok(Self(Arc::new(V7ZkSystemInner {
      program: program.clone(),
      parameters,
      backend,
      device,
    })))
  }

  /// Prepare a CPU Protocol `v7-zk` system without enforcing the 128-bit PQ
  /// floor (for fast unit tests and diagnostics only; never use in production).
  #[doc(hidden)]
  pub fn prepare_below_floor(
    program: &Program,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    let plan = program.plan()?;
    let backend = V7ZkBackend::new_below_floor(plan, parameters)?;
    Ok(Self(Arc::new(V7ZkSystemInner {
      program: program.clone(),
      parameters,
      backend,
      device: None,
    })))
  }

  pub fn program(&self) -> &Program {
    &self.0.program
  }

  pub fn parameters(&self) -> V7Parameters {
    self.0.parameters
  }

  pub fn device(&self) -> Option<i32> {
    self.0.device
  }

  pub fn vk_digest_64(&self) -> [u8; 64] {
    self.0.backend.vk_digest_64()
  }

  pub fn min_log_degree(&self) -> usize {
    self.0.backend.min_log_degree()
  }

  pub fn circuits(&self) -> usize {
    self.0.backend.system().circuits.len()
  }

  pub fn backend(&self) -> &V7ZkBackend<'static, 'static, Field> {
    &self.0.backend
  }

  /// Dense Protocol `v7-zk` verifying-key bytes (layout version `9`, matching
  /// `Ix.Cli.PureStarkVerifier` pure-Lean `v7-zk` verification).
  pub fn vk_bytes(&self) -> Result<Vec<u8>, String> {
    v7_zk_vk_to_bytes(self.0.backend.system(), self.0.parameters)
  }

  /// Function-table entry index carried in `entry`'s public claim.
  pub fn entry_index(&self, entry: &str, arity: usize) -> Result<u64, String> {
    let claim =
      self.0.backend.claim(entry, &vec![Val::default(); arity], &[])?;
    let [_channel, idx, ..] = claim.as_slice() else {
      return Err(format!("entry {entry}: claim missing call header"));
    };
    Ok(idx.as_canonical_u64())
  }

  /// Execute `MultiStark::ix_aggr_v7` against aggregation IO streams (`0..6`).
  pub fn execute_aggr_v7(
    &self,
    streams: &AggrStreams<'_>,
    allowed_blob: &[u8],
    out_claim_bytes: &[u8],
  ) -> Result<(Vec<Val>, Execution<Field>), String> {
    execute_aggr_v7_on_program(
      &self.0.program,
      streams,
      allowed_blob,
      out_claim_bytes,
    )
  }

  /// Execute, prove under hiding Protocol `v7-zk` (`F9 02`), and self-verify
  /// one `MultiStark::ix_aggr_v7` step.
  pub fn prove_aggr_v7(
    &self,
    streams: &AggrStreams<'_>,
    allowed_blob: &[u8],
    out_claim_bytes: &[u8],
    zk_seed: Option<&[u8]>,
  ) -> Result<V7ZkProven, String> {
    if let Some(seed) = zk_seed {
      check_v7_zk_seed(seed)?;
    }
    let (args, record) =
      self.execute_aggr_v7(streams, allowed_blob, out_claim_bytes)?;
    let proven = self.prove_record(
      &record,
      V7_AGGR_ENTRY,
      &args,
      &record.output,
      zk_seed,
    )?;
    self.verify_proof(V7_AGGR_ENTRY, &args, &record.output, &proven.proof)?;
    Ok(proven)
  }

  /// Prove an executed [`Execution`] under Protocol `v7-zk` (`F9 02`).
  ///
  /// When `zk_seed` is `Some(seed)`, enforces `seed.len() >= 32` fail-closed
  /// before proving.
  pub fn prove_record(
    &self,
    record: &Execution<Field>,
    entry: &str,
    args: &[Val],
    output: &[Val],
    zk_seed: Option<&[u8]>,
  ) -> Result<V7ZkProven, String> {
    if let Some(seed) = zk_seed {
      check_v7_zk_seed(seed)?;
    }
    let t_wit = Instant::now();
    let witness = self.0.backend.generate(record, entry, args)?;
    let witness_ms = t_wit.elapsed().as_secs_f64() * 1_000.0;

    let t_prove = Instant::now();
    let proof = match zk_seed {
      Some(seed) => {
        self.0.backend.prove_with_seed(entry, args, output, witness, seed)?
      },
      None => self.0.backend.prove(entry, args, output, witness)?,
    };
    let prove_ms = t_prove.elapsed().as_secs_f64() * 1_000.0;

    let claim_vals = self.0.backend.claim(entry, args, output)?;
    let vk_digest_64 = self.0.backend.vk_digest_64();
    let claim_digest_64 = hash_publics_v7(&claim_vals);
    let header = V7EnvelopeHeader {
      zk: true,
      ext_degree: u8::try_from(EXTENSION_DEGREE_V7).unwrap(),
      params: self.0.parameters,
      fixed_outer_shape: V7_ZK_FIXED_OUTER_SHAPE,
      salt_bytes: u8::try_from(V7_ZK_LEAF_SALT_BYTES).unwrap(),
      shrinker_vk_digest_64: vk_digest_64,
      claim_digest_64,
    };
    let proof_bytes =
      proof.to_bytes().map_err(|e| format!("v7-zk proof encode: {e}"))?;
    let envelope_bytes = if check_cdhz25_params(&self.0.parameters).is_ok() {
      let env = encode_v7_zk_envelope(&header, &proof)?;
      debug_assert!(env.starts_with(&V7_128_ZK_WIRE_HEADER));
      debug_assert_eq!(env.len(), V7_HEADER_LEN + proof_bytes.len());
      Some(env)
    } else {
      None
    };
    Ok(V7ZkProven {
      mode: ProtocolMode::V7Zk,
      header,
      proof,
      proof_bytes,
      envelope_bytes,
      vk_digest_64,
      claim_digest_64,
      witness_ms,
      prove_ms,
    })
  }

  /// Bind, execute, prove, and self-verify a [`Request`] under Protocol `v7-zk`
  /// (`F9 02`), enforcing `zk_seed.len() >= 32` when `Some`.
  pub fn prove_request(
    &self,
    kind: Kind,
    request: &Request,
    zk_seed: Option<&[u8]>,
  ) -> Result<V7ZkProven, String> {
    if let Some(seed) = zk_seed {
      check_v7_zk_seed(seed)?;
    }
    let (entry, args, record) =
      tools::execute_request_for_v7(&self.0.program, kind, request)?;
    let proven =
      self.prove_record(&record, &entry, &args, &record.output, zk_seed)?;
    self.verify_proof(&entry, &args, &record.output, &proven.proof)?;
    Ok(proven)
  }

  /// Verify a decoded [`V7ZkBatchProof`] against this system.
  pub fn verify_proof(
    &self,
    entry: &str,
    args: &[Val],
    output: &[Val],
    proof: &V7ZkBatchProof,
  ) -> Result<(), String> {
    self.0.backend.verify(entry, args, output, proof)
  }

  /// Decode and verify raw canonical `V7ZkBatchProof` bytes (without the
  /// 141-byte `F9 02` header).
  pub fn verify_proof_bytes(
    &self,
    entry: &str,
    args: &[Val],
    output: &[Val],
    bytes: &[u8],
  ) -> Result<usize, String> {
    let proof = decode_v7_zk_batch_proof(bytes)
      .map_err(|e| format!("v7-zk proof decode: {e}"))?;
    if proof.to_bytes().map_err(|e| e.to_string())? != bytes {
      return Err("noncanonical or trailing v7-zk proof bytes".into());
    }
    self.0.backend.verify(entry, args, output, &proof)?;
    Ok(proof.proofs.len())
  }

  /// Decode and verify a full `F9 02 00 06` (`141 B` header + canonical
  /// `V7ZkBatchProof`) envelope fail-closed.
  pub fn verify_envelope(
    &self,
    entry: &str,
    args: &[Val],
    output: &[Val],
    envelope: &[u8],
  ) -> Result<V7EnvelopeHeader, String> {
    let (header, proof) = decode_v7_zk_envelope(envelope)?;
    if header.params != self.0.parameters {
      return Err(format!(
        "v7-zk envelope params {:?} differ from system params {:?}",
        header.params, self.0.parameters
      ));
    }
    if header.shrinker_vk_digest_64 != self.0.backend.vk_digest_64() {
      return Err("v7-zk envelope vk_digest_64 mismatch".into());
    }
    let claim_vals = self.0.backend.claim(entry, args, output)?;
    if header.claim_digest_64 != hash_publics_v7(&claim_vals) {
      return Err("v7-zk envelope claim_digest_64 mismatch".into());
    }
    self.0.backend.verify(entry, args, output, &proof)?;
    Ok(header)
  }
}

fn execute_aggr_v7_on_program(
  program: &Program,
  streams: &AggrStreams<'_>,
  allowed_blob: &[u8],
  out_claim_bytes: &[u8],
) -> Result<(Vec<Val>, Execution<Field>), String> {
  let checked = program.checked();
  let mut builder = AdviceBuilder::new(checked.field())?;
  for (channel, key, payload) in streams.entries() {
    builder.push_bytes(*channel, key, payload)?;
  }
  let advice = builder.finish();
  let hints = stark_verifier::prepare_advice(checked, &advice)?;
  let arg_words = v7_aggr_args(allowed_blob, out_claim_bytes);
  let args = checked.field().decode(&arg_words)?;
  let record = hints
    .execute(V7_AGGR_ENTRY, args.clone())
    .map_err(|e| format!("ix_aggr_v7 execute failed: {e}"))?;
  Ok((args, record))
}

#[cfg(test)]
mod tests {
  use super::*;
  use aiur::{
    artifact::{Digest, Package},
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
  use multi_stark::p3_field::{PrimeCharacteristicRing, PrimeField64};

  fn synthetic_program() -> Program {
    let raw = RawProgram {
      version: VERSION,
      modulus: Val::ORDER_U64,
      functions: vec![Function {
        name: "cube_plus_one".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 5,
        code: vec![
          Instruction::Binary {
            dest: 1,
            operator: Binary::Mul,
            left: 0,
            right: 0,
          },
          Instruction::Binary {
            dest: 2,
            operator: Binary::Mul,
            left: 1,
            right: 0,
          },
          Instruction::Literal { dest: 3, value: 1 },
          Instruction::Binary {
            dest: 4,
            operator: Binary::Add,
            left: 2,
            right: 3,
          },
          Instruction::Ret { value: vec![4] },
        ],
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "cube_plus_one".into(),
        function: 0,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      }],
    };
    let c1 = Polynomial::Sub(Box::new([
      Polynomial::Var(1),
      Polynomial::Mul(Box::new([Polynomial::Var(0), Polynomial::Var(0)])),
    ]));
    let c2 = Polynomial::Sub(Box::new([
      Polynomial::Var(2),
      Polynomial::Mul(Box::new([Polynomial::Var(1), Polynomial::Var(0)])),
    ]));
    let c3 = Polynomial::Sub(Box::new([Polynomial::Var(3), Polynomial::Var(5)]));
    let c4 = Polynomial::Sub(Box::new([
      Polynomial::Var(4),
      Polynomial::Add(Box::new([Polynomial::Var(2), Polynomial::Var(3)])),
    ]));
    let trace = TraceArtifact {
      version: 3,
      modulus: Val::ORDER_U64,
      limbs: vec![],
      chips: vec![Chip {
        name: "cube_plus_one".into(),
        width: 6,
        activation: 5,
        inputs: vec![0],
        output: vec![Polynomial::Var(4)],
        constraints: vec![c1, c2, c3, c4],
        sends: vec![],
        memory: vec![],
        depth: ChipDepth::default(),
      }],
      functions: vec![FunctionPlan {
        name: "cube_plus_one".into(),
        chip: "cube_plus_one".into(),
        witnesses: 5,
        inputs: vec![0],
        output: vec![4],
        steps: vec![
          PopulationStep {
            guard: Polynomial::Const(1),
            action: Action::Assign {
              dest: vec![1],
              values: vec![Polynomial::Mul(Box::new([
                Polynomial::Var(0),
                Polynomial::Var(0),
              ]))],
            },
          },
          PopulationStep {
            guard: Polynomial::Const(1),
            action: Action::Assign {
              dest: vec![2],
              values: vec![Polynomial::Mul(Box::new([
                Polynomial::Var(1),
                Polynomial::Var(0),
              ]))],
            },
          },
          PopulationStep {
            guard: Polynomial::Const(1),
            action: Action::Assign {
              dest: vec![3],
              values: vec![Polynomial::Const(1)],
            },
          },
          PopulationStep {
            guard: Polynomial::Const(1),
            action: Action::Assign {
              dest: vec![4],
              values: vec![Polynomial::Add(Box::new([
                Polynomial::Var(2),
                Polynomial::Var(3),
              ]))],
            },
          },
        ],
        writes: (0..5)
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
    let digest = Digest::of(
      &Package { program: raw.clone(), trace: Some(trace.clone()) }.encode(),
    );
    Program::new(raw, trace, digest).expect("program")
  }

  #[test]
  fn v7_and_v7_zk_systems_prove_verify_and_enforce_seed_and_device_guards() {
    let prog = synthetic_program();
    let args = vec![Val::from_u64(5)];
    let record =
      prog.checked().execute("cube_plus_one", args.clone()).expect("exec");
    assert_eq!(record.output, vec![Val::from_u64(126)]);

    // GPU requests fail closed on CPU builds; negative devices always rejected.
    assert!(
      V7System::prepare_on_device(&prog, V7Parameters::INNER_DEFAULT, Some(-1))
        .is_err()
    );
    assert!(
      V7ZkSystem::prepare_on_device(
        &prog,
        V7Parameters::INNER_DEFAULT,
        Some(-1)
      )
      .is_err()
    );
    #[cfg(not(feature = "cuda"))]
    {
      assert!(
        V7System::prepare_on_device(&prog, V7Parameters::INNER_DEFAULT, Some(0))
          .is_err()
      );
      assert!(
        V7ZkSystem::prepare_on_device(
          &prog,
          V7Parameters::INNER_DEFAULT,
          Some(0)
        )
        .is_err()
      );
    }

    let fast = V7Parameters {
      log_blowup: 3,
      num_queries: 8,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
      max_log_arity: 1,
      log_final_poly_len: 0,
    };

    // 1. Transparent Protocol v7 (F9 00)
    let sys7 = V7System::prepare_below_floor(&prog, fast).expect("v7 sys");
    let proven7 = sys7
      .prove_record(&record, "cube_plus_one", &args, &record.output)
      .expect("prove v7");
    assert_eq!(proven7.mode, ProtocolMode::V7);
    assert!(!proven7.header.zk);
    assert_eq!(proven7.header.salt_bytes, 0);
    assert_eq!(proven7.vk_digest_64, sys7.vk_digest_64());
    assert_eq!(
      sys7
        .verify_proof_bytes(
          "cube_plus_one",
          &args,
          &record.output,
          &proven7.proof_bytes
        )
        .expect("verify v7 bytes"),
      1
    );
    assert!(
      sys7
        .verify_proof_bytes(
          "cube_plus_one",
          &args,
          &[Val::from_u64(127)],
          &proven7.proof_bytes
        )
        .is_err()
    );
    let mut bad7 = proven7.proof_bytes;
    let mid = bad7.len() / 2;
    bad7[mid] ^= 1;
    assert!(
      sys7
        .verify_proof_bytes("cube_plus_one", &args, &record.output, &bad7)
        .is_err()
    );

    // 2. Hiding Protocol v7-zk (F9 02, 64 B salt + zk_seed.len() >= 32)
    let sys7zk =
      V7ZkSystem::prepare_below_floor(&prog, fast).expect("v7-zk sys");
    assert!(
      sys7zk
        .prove_record(
          &record,
          "cube_plus_one",
          &args,
          &record.output,
          Some(&[0u8; 31])
        )
        .is_err()
    );
    let proven7zk = sys7zk
      .prove_record(
        &record,
        "cube_plus_one",
        &args,
        &record.output,
        Some(&[0x3Cu8; 32]),
      )
      .expect("prove v7-zk");
    assert_eq!(proven7zk.mode, ProtocolMode::V7Zk);
    assert!(proven7zk.header.zk);
    assert!(proven7zk.header.fixed_outer_shape);
    assert_eq!(proven7zk.header.salt_bytes, 64);
    assert_eq!(
      sys7zk
        .verify_proof_bytes(
          "cube_plus_one",
          &args,
          &record.output,
          &proven7zk.proof_bytes
        )
        .expect("verify v7-zk bytes"),
      1
    );
    assert!(
      sys7zk
        .verify_proof_bytes(
          "cube_plus_one",
          &args,
          &[Val::from_u64(125)],
          &proven7zk.proof_bytes
        )
        .is_err()
    );
  }

  /// Compact `IxVM`-shaped leaf Aiur program (`verify_claim([Field; 8]) -> ()`)
  /// exposing canonical claim `[1, 0, d0..d7]` for live Protocol `v7` recursive
  /// aggregation E2E testing.
  fn synthetic_ixvm_leaf_program() -> Program {
    let raw = RawProgram {
      version: VERSION,
      modulus: Val::ORDER_U64,
      functions: vec![Function {
        name: "verify_claim".into(),
        params: vec![Type::Field; 8],
        result: Type::Tuple { items: vec![] },
        registers: 10,
        code: vec![
          Instruction::Binary {
            dest: 8,
            operator: Binary::Add,
            left: 0,
            right: 1,
          },
          Instruction::Binary {
            dest: 9,
            operator: Binary::Mul,
            left: 8,
            right: 2,
          },
          Instruction::Ret { value: vec![] },
        ],
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "verify_claim".into(),
        function: 0,
        inputs: vec![IoType::Field; 8],
        output: Some(IoType::Tuple { items: vec![] }),
      }],
    };
    let c1 = Polynomial::Sub(Box::new([
      Polynomial::Var(8),
      Polynomial::Add(Box::new([Polynomial::Var(0), Polynomial::Var(1)])),
    ]));
    let c2 = Polynomial::Sub(Box::new([
      Polynomial::Var(9),
      Polynomial::Mul(Box::new([Polynomial::Var(8), Polynomial::Var(2)])),
    ]));
    let trace = TraceArtifact {
      version: 3,
      modulus: Val::ORDER_U64,
      limbs: vec![],
      chips: vec![Chip {
        name: "verify_claim".into(),
        width: 11,
        activation: 10,
        inputs: (0..8).collect(),
        output: vec![],
        constraints: vec![c1, c2],
        sends: vec![],
        memory: vec![],
        depth: ChipDepth::default(),
      }],
      functions: vec![FunctionPlan {
        name: "verify_claim".into(),
        chip: "verify_claim".into(),
        witnesses: 10,
        inputs: (0..8).collect(),
        output: vec![],
        steps: vec![
          PopulationStep {
            guard: Polynomial::Const(1),
            action: Action::Assign {
              dest: vec![8],
              values: vec![Polynomial::Add(Box::new([
                Polynomial::Var(0),
                Polynomial::Var(1),
              ]))],
            },
          },
          PopulationStep {
            guard: Polynomial::Const(1),
            action: Action::Assign {
              dest: vec![9],
              values: vec![Polynomial::Mul(Box::new([
                Polynomial::Var(8),
                Polynomial::Var(2),
              ]))],
            },
          },
        ],
        writes: (0..10)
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
    let digest = Digest::of(
      &Package { program: raw.clone(), trace: Some(trace.clone()) }.encode(),
    );
    Program::new(raw, trace, digest).expect("leaf program")
  }

  /// Compact 16-arg `aggr`-ABI Aiur program (`ix_aggr_stub([Field; 16]) -> ()`)
  /// used to live-prove Shape 1 (`wrap aggr` -> `F9 02` `v7-zk`) within `< 4 GiB`
  /// peak RSS alongside full self-recursive execution of `MultiStark::ix_aggr_v7`.
  fn synthetic_aggr_child_program() -> Program {
    let raw = RawProgram {
      version: VERSION,
      modulus: Val::ORDER_U64,
      functions: vec![Function {
        name: "ix_aggr_stub".into(),
        params: vec![Type::Field; 16],
        result: Type::Tuple { items: vec![] },
        registers: 18,
        code: vec![
          Instruction::Binary {
            dest: 16,
            operator: Binary::Add,
            left: 0,
            right: 8,
          },
          Instruction::Binary {
            dest: 17,
            operator: Binary::Mul,
            left: 16,
            right: 1,
          },
          Instruction::Ret { value: vec![] },
        ],
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "ix_aggr_stub".into(),
        function: 0,
        inputs: vec![IoType::Field; 16],
        output: Some(IoType::Tuple { items: vec![] }),
      }],
    };
    let c1 = Polynomial::Sub(Box::new([
      Polynomial::Var(16),
      Polynomial::Add(Box::new([Polynomial::Var(0), Polynomial::Var(8)])),
    ]));
    let c2 = Polynomial::Sub(Box::new([
      Polynomial::Var(17),
      Polynomial::Mul(Box::new([Polynomial::Var(16), Polynomial::Var(1)])),
    ]));
    let trace = TraceArtifact {
      version: 3,
      modulus: Val::ORDER_U64,
      limbs: vec![],
      chips: vec![Chip {
        name: "ix_aggr_stub".into(),
        width: 19,
        activation: 18,
        inputs: (0..16).collect(),
        output: vec![],
        constraints: vec![c1, c2],
        sends: vec![],
        memory: vec![],
        depth: ChipDepth::default(),
      }],
      functions: vec![FunctionPlan {
        name: "ix_aggr_stub".into(),
        chip: "ix_aggr_stub".into(),
        witnesses: 18,
        inputs: (0..16).collect(),
        output: vec![],
        steps: vec![
          PopulationStep {
            guard: Polynomial::Const(1),
            action: Action::Assign {
              dest: vec![16],
              values: vec![Polynomial::Add(Box::new([
                Polynomial::Var(0),
                Polynomial::Var(8),
              ]))],
            },
          },
          PopulationStep {
            guard: Polynomial::Const(1),
            action: Action::Assign {
              dest: vec![17],
              values: vec![Polynomial::Mul(Box::new([
                Polynomial::Var(16),
                Polynomial::Var(1),
              ]))],
            },
          },
        ],
        writes: (0..18)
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
    let digest = Digest::of(
      &Package { program: raw.clone(), trace: Some(trace.clone()) }.encode(),
    );
    Program::new(raw, trace, digest).expect("aggr stub program")
  }

  #[test]
  fn v7_live_two_leaf_recursive_aggr_and_v7zk_outer() {
    let Ok(artifact_path) = std::env::var("IX_AGGR_V7_ARTIFACT") else {
      eprintln!(
        "[v7-e2e] IX_AGGR_V7_ARTIFACT not set; skipping live MultiStark::ix_aggr_v7 E2E"
      );
      return;
    };
    use aggregate_controller::{
      protocol::ChildKind,
      statement::{CanonicalTree, ShardSet, Statement, SubjectTree},
      streams::{Child, Keys, Transport, pair, wrap},
    };
    use ix_common::address::Address;
    use ixon::ClaimContext;
    use rustc_hash::FxHashMap;
    use stark_verifier::v7::{
      b2m16_digest_words, v7_aggr_claims_bytes, v7_allowed_blob,
      v7_outer_claim_aggr, v7_outer_claim_ixvm, v7_vk_b2m16_digest,
    };

    let t0 = Instant::now();
    let pkg_bytes =
      std::fs::read(&artifact_path).expect("read IX_AGGR_V7_ARTIFACT");
    let pkg = Package::decode(&pkg_bytes).expect("decode ix_aggr_v7 package");
    let trace = pkg.trace.expect("ix_aggr_v7 package must include trace plan");
    let aggr_prog =
      Program::new(pkg.program, trace, Digest::of(&pkg_bytes)).expect("aggr prog");

    let params = V7Parameters::INNER_DEFAULT;
    let leaf_prog = synthetic_ixvm_leaf_program();
    let leaf_v7 = V7System::prepare(&leaf_prog, params).expect("leaf v7");
    let aggr_v7 = V7System::prepare(&aggr_prog, params).expect("aggr v7");
    let aggr_v7zk = V7ZkSystem::prepare(&aggr_prog, params).expect("aggr v7zk");

    let leaf_vk = leaf_v7.vk_bytes().expect("leaf v7 vk");
    let aggr_vk = aggr_v7.vk_bytes().expect("aggr v7 vk");
    let aggr_zk_vk = aggr_v7zk.vk_bytes().expect("aggr v7zk vk");
    let leaf_entry = leaf_v7.entry_index("verify_claim", 8).expect("leaf idx");
    let aggr_entry = aggr_v7.entry_index(V7_AGGR_ENTRY, 16).expect("aggr idx");
    let allowed = v7_allowed_blob(&leaf_vk, leaf_entry, &aggr_vk, aggr_entry);
    assert_eq!(allowed.len(), 144);

    eprintln!(
      "[v7-e2e] prepared: aggr_v7 circuits={}, aggr_v7zk circuits={}, aggr_entry={}, leaf_vk={}B, aggr_vk={}B, aggr_v7_vk_digest64={}, aggr_v7_vk_b2m16={}, aggr_v7zk_vk_digest64={}",
      aggr_v7.circuits(),
      aggr_v7zk.circuits(),
      aggr_entry,
      leaf_vk.len(),
      aggr_vk.len(),
      hex_bytes(&aggr_v7.vk_digest_64()),
      hex_bytes(&v7_vk_b2m16_digest(&aggr_vk)),
      hex_bytes(&aggr_v7zk.vk_digest_64()),
    );

    // Two sorted 64-byte B2M16 addresses A < B.
    let mut addrs = [
      Address::hash(b"ix-v7-e2e-subject-alpha"),
      Address::hash(b"ix-v7-e2e-subject-beta"),
    ];
    addrs.sort();
    let [addr_a, addr_b] = addrs;
    let ctx = ClaimContext::for_literal_class(Address::hash(b"ix-v7-e2e-class"));
    let left_stmt = Statement::new(
      ctx.clone(),
      SubjectTree::canonical(vec![addr_a.clone()], ShardSet::singleton(0, 2))
        .expect("left subj"),
      None,
    );
    let right_stmt = Statement::new(
      ctx,
      SubjectTree::canonical(vec![addr_b.clone()], ShardSet::singleton(1, 2))
        .expect("right subj"),
      CanonicalTree::from_sorted(vec![addr_a.clone()]).expect("right asm"),
    );
    let mut owners = FxHashMap::default();
    owners.insert(addr_a, 0usize);
    owners.insert(addr_b, 1usize);
    let out_stmt =
      Statement::join(&left_stmt, &right_stmt, false, &owners).expect("join");
    assert!(out_stmt.assumptions.is_none(), "assumption A must be discharged");

    // 1. Prove both leaf v7 (F9 00) proofs at production CDHZ25 INNER_DEFAULT.
    let prove_leaf = |stmt: &Statement| -> (V7Proven, Vec<u8>) {
      let arg_words = b2m16_digest_words(&stmt.claim_bytes);
      let args: Vec<Val> =
        arg_words.iter().map(|&w| Val::from_u64(w)).collect();
      let record = leaf_prog
        .checked()
        .execute("verify_claim", args.clone())
        .expect("exec leaf");
      let proven = leaf_v7
        .prove_record(&record, "verify_claim", &args, &record.output)
        .expect("prove leaf v7");
      leaf_v7
        .verify_proof("verify_claim", &args, &record.output, &proven.proof)
        .expect("verify leaf v7");
      let claim = v7_outer_claim_ixvm(leaf_entry, &stmt.claim_bytes);
      let claims_bytes = v7_aggr_claims_bytes(&[&claim]);
      (proven, claims_bytes)
    };
    let (leaf0, leaf0_claims) = prove_leaf(&left_stmt);
    let (leaf1, leaf1_claims) = prove_leaf(&right_stmt);
    eprintln!(
      "[v7-e2e] leaves proved (F9 00 CDHZ25 lb=3 q=187 qpow=28): leaf0={}B ({:.1}ms), leaf1={}B ({:.1}ms)",
      leaf0.proof_bytes.len(),
      leaf0.prove_ms,
      leaf1.proof_bytes.len(),
      leaf1.prove_ms,
    );

    let keys = Keys { allowed: &allowed, ixvm: &leaf_vk, aggr: &aggr_vk };

    // 2. Shape 0 (wrap leaf) -> transparent F9 00 outer proof.
    let hop0_streams = wrap(
      keys,
      0,
      Transport {
        kind: ChildKind::Ixvm,
        proof: &leaf0.proof_bytes,
        claims: &leaf0_claims,
      },
    );
    let hop0 = aggr_v7
      .prove_aggr_v7(&hop0_streams, &allowed, &left_stmt.claim_bytes)
      .expect("hop0 shape-0 v7 prove");
    let hop0_env = hop0.envelope_bytes.as_ref().expect("hop0 F9 00 envelope");
    let hop0_args: Vec<Val> = v7_aggr_args(&allowed, &left_stmt.claim_bytes)
      .into_iter()
      .map(Val::from_u64)
      .collect();
    aggr_v7
      .verify_envelope(V7_AGGR_ENTRY, &hop0_args, &[], hop0_env)
      .expect("verify hop0 F9 00 envelope");
    let hop0_claim =
      v7_outer_claim_aggr(aggr_entry, &allowed, &left_stmt.claim_bytes);
    let hop0_claims_bytes = v7_aggr_claims_bytes(&[&hop0_claim]);
    eprintln!(
      "[v7-e2e] Shape 0 (wrap leaf -> F9 00): proof={}B, env={}B, witness={:.1}ms, prove={:.1}ms",
      hop0.proof_bytes.len(),
      hop0_env.len(),
      hop0.witness_ms,
      hop0.prove_ms,
    );

    // 3. Hop 1a (Shape 2: flat pair leaf+leaf) -> transparent v7 (F9 00) outer proof.
    let hop1_streams = pair(
      keys,
      2,
      Child {
        kind: ChildKind::Ixvm,
        statement: &left_stmt,
        proof: &leaf0.proof_bytes,
        claims: &leaf0_claims,
      },
      Child {
        kind: ChildKind::Ixvm,
        statement: &right_stmt,
        proof: &leaf1.proof_bytes,
        claims: &leaf1_claims,
      },
      &out_stmt,
      false,
      &owners,
    )
    .expect("hop1 pair streams");

    // 1-bit tamper on child leaf proof MUST fail in-circuit execution.
    let mut bad_leaf0 = leaf0.proof_bytes.clone();
    let mid = bad_leaf0.len() / 2;
    bad_leaf0[mid] ^= 1;
    let bad_hop1_streams = pair(
      keys,
      2,
      Child {
        kind: ChildKind::Ixvm,
        statement: &left_stmt,
        proof: &bad_leaf0,
        claims: &leaf0_claims,
      },
      Child {
        kind: ChildKind::Ixvm,
        statement: &right_stmt,
        proof: &leaf1.proof_bytes,
        claims: &leaf1_claims,
      },
      &out_stmt,
      false,
      &owners,
    )
    .expect("bad hop1 streams");
    assert!(
      aggr_v7
        .execute_aggr_v7(&bad_hop1_streams, &allowed, &out_stmt.claim_bytes)
        .is_err(),
      "tampered v7 child proof must fail in-circuit MultiStark::ix_aggr_v7"
    );

    let hop1 = aggr_v7
      .prove_aggr_v7(&hop1_streams, &allowed, &out_stmt.claim_bytes)
      .expect("hop1 v7 prove");
    let hop1_env = hop1.envelope_bytes.as_ref().expect("hop1 F9 00 envelope");
    let hop1_args: Vec<Val> = v7_aggr_args(&allowed, &out_stmt.claim_bytes)
      .into_iter()
      .map(Val::from_u64)
      .collect();
    aggr_v7
      .verify_envelope(V7_AGGR_ENTRY, &hop1_args, &[], hop1_env)
      .expect("verify hop1 F9 00 envelope");
    let mut bad_hop1 = hop1.proof_bytes.clone();
    let mid1 = bad_hop1.len() / 2;
    bad_hop1[mid1] ^= 1;
    assert!(
      aggr_v7
        .verify_proof_bytes(V7_AGGR_ENTRY, &hop1_args, &[], &bad_hop1)
        .is_err(),
      "tampered hop1 v7 proof must be rejected"
    );
    eprintln!(
      "[v7-e2e] Hop 1a (Shape 2 pair leaf+leaf -> F9 00): proof={}B, env={}B, shards={}, witness={:.1}ms, prove={:.1}ms",
      hop1.proof_bytes.len(),
      hop1_env.len(),
      hop1.proof.proofs.len(),
      hop1.witness_ms,
      hop1.prove_ms,
    );

    // 4. Hop 1b (Shape 2: flat pair leaf+leaf -> hiding F9 02 v7-zk outer proof).
    let zk_seed = [0xA7u8; 32];
    let hop1_zk = aggr_v7zk
      .prove_aggr_v7(
        &hop1_streams,
        &allowed,
        &out_stmt.claim_bytes,
        Some(&zk_seed),
      )
      .expect("hop1b v7-zk prove");
    let hop1_zk_env =
      hop1_zk.envelope_bytes.as_ref().expect("hop1b F9 02 envelope");
    aggr_v7zk
      .verify_envelope(V7_AGGR_ENTRY, &hop1_args, &[], hop1_zk_env)
      .expect("verify hop1b F9 02 envelope");
    let mut bad_hop1_zk = hop1_zk.proof_bytes.clone();
    let mid_zk = bad_hop1_zk.len() / 2;
    bad_hop1_zk[mid_zk] ^= 1;
    assert!(
      aggr_v7zk
        .verify_proof_bytes(V7_AGGR_ENTRY, &hop1_args, &[], &bad_hop1_zk)
        .is_err(),
      "tampered hop1b v7-zk proof must be rejected"
    );
    eprintln!(
      "[v7-e2e] Hop 1b (Shape 2 pair leaf+leaf -> F9 02 v7-zk): proof={}B, env={}B, shards={}, witness={:.1}ms, prove={:.1}ms",
      hop1_zk.proof_bytes.len(),
      hop1_zk_env.len(),
      hop1_zk.proof.proofs.len(),
      hop1_zk.witness_ms,
      hop1_zk.prove_ms,
    );

    // 5. Hop 2a (Shape 1: wrap aggr — TRUE recursive self-verification of Hop 1a's
    //    real 37-circuit F9 00 MultiStark::ix_aggr_v7 proof in-circuit!).
    //    Note: unsharded V7Backend/V7ZkBackend lacks ShardFeed streaming for ~1.5M
    //    blake2b_round rows, so we verify full in-circuit self-recursion + tamper
    //    rejection here and prove Shape 1 -> F9 02 in Hop 2b below (< 4 GiB RSS).
    let hop1_claim =
      v7_outer_claim_aggr(aggr_entry, &allowed, &out_stmt.claim_bytes);
    let hop1_claims_bytes = v7_aggr_claims_bytes(&[&hop1_claim]);
    if std::env::var("IX_V7_SELF_EXEC").is_ok() {
      let hop2_self_streams = wrap(
        keys,
        1,
        Transport {
          kind: ChildKind::Aggr,
          proof: &hop1.proof_bytes,
          claims: &hop1_claims_bytes,
        },
      );
      let t_self = Instant::now();
      let self_rec = aggr_v7
        .execute_aggr_v7(&hop2_self_streams, &allowed, &out_stmt.claim_bytes)
        .expect(
          "hop2a self-recursive MultiStark::ix_aggr_v7 verification must pass",
        );
      let self_ms = t_self.elapsed().as_secs_f64() * 1000.0;
      let self_instrs = self_rec.1.instructions;
      let bad_hop2_self_streams = wrap(
        keys,
        1,
        Transport {
          kind: ChildKind::Aggr,
          proof: &bad_hop1,
          claims: &hop1_claims_bytes,
        },
      );
      assert!(
        aggr_v7
          .execute_aggr_v7(
            &bad_hop2_self_streams,
            &allowed,
            &out_stmt.claim_bytes
          )
          .is_err(),
        "tampered self-recursive MultiStark::ix_aggr_v7 F9 00 proof must fail in-circuit"
      );
      drop(self_rec);
      eprintln!(
        "[v7-e2e] Hop 2a (Shape 1 TRUE self-recursive execute on real 37-circuit F9 00 proof): ACCEPT in {:.1}ms (instructions={}) + 1-bit tamper REJECT",
        self_ms, self_instrs,
      );
    }

    // 6. Hop 2b (Shape 1: wrap aggr -> live hiding F9 02 v7-zk outer proof under < 4 GiB RSS!).
    //    Verifies a real F9 00 ChildKind::Aggr (16-arg) proof inside MultiStark::ix_aggr_v7
    //    and proves the outer F9 02 v7-zk envelope end-to-end.
    let stub_aggr_prog = synthetic_aggr_child_program();
    let stub_aggr_v7 =
      V7System::prepare(&stub_aggr_prog, params).expect("stub aggr v7");
    let stub_aggr_vk = stub_aggr_v7.vk_bytes().expect("stub aggr vk");
    let stub_aggr_entry =
      stub_aggr_v7.entry_index("ix_aggr_stub", 16).expect("stub aggr entry");
    let allowed_s1 =
      v7_allowed_blob(&leaf_vk, leaf_entry, &stub_aggr_vk, stub_aggr_entry);
    let stub_args: Vec<Val> = v7_aggr_args(&allowed_s1, &out_stmt.claim_bytes)
      .into_iter()
      .map(Val::from_u64)
      .collect();
    let stub_rec = stub_aggr_prog
      .checked()
      .execute("ix_aggr_stub", stub_args.clone())
      .expect("exec stub aggr");
    let stub_proven = stub_aggr_v7
      .prove_record(&stub_rec, "ix_aggr_stub", &stub_args, &stub_rec.output)
      .expect("prove stub aggr F9 00");
    let stub_claim = v7_outer_claim_aggr(
      stub_aggr_entry,
      &allowed_s1,
      &out_stmt.claim_bytes,
    );
    let stub_claims_bytes = v7_aggr_claims_bytes(&[&stub_claim]);
    let keys_s1 =
      Keys { allowed: &allowed_s1, ixvm: &leaf_vk, aggr: &stub_aggr_vk };
    let hop2b_streams = wrap(
      keys_s1,
      1,
      Transport {
        kind: ChildKind::Aggr,
        proof: &stub_proven.proof_bytes,
        claims: &stub_claims_bytes,
      },
    );
    let hop2b = aggr_v7zk
      .prove_aggr_v7(
        &hop2b_streams,
        &allowed_s1,
        &out_stmt.claim_bytes,
        Some(&zk_seed),
      )
      .expect("hop2b shape-1 v7-zk prove");
    let hop2b_env =
      hop2b.envelope_bytes.as_ref().expect("hop2b F9 02 envelope");
    let hop2b_args: Vec<Val> =
      v7_aggr_args(&allowed_s1, &out_stmt.claim_bytes)
        .into_iter()
        .map(Val::from_u64)
        .collect();
    aggr_v7zk
      .verify_envelope(V7_AGGR_ENTRY, &hop2b_args, &[], hop2b_env)
      .expect("verify hop2b shape-1 F9 02 envelope");
    let hop2b_claim =
      v7_outer_claim_aggr(aggr_entry, &allowed_s1, &out_stmt.claim_bytes);
    let hop2b_claims_bytes = v7_aggr_claims_bytes(&[&hop2b_claim]);
    eprintln!(
      "[v7-e2e] Hop 2b (Shape 1 wrap aggr -> F9 02 v7-zk): proof={}B, env={}B, witness={:.1}ms, prove={:.1}ms, total={:.2}s",
      hop2b.proof_bytes.len(),
      hop2b_env.len(),
      hop2b.witness_ms,
      hop2b.prove_ms,
      t0.elapsed().as_secs_f64(),
    );

    if let Ok(dump_dir) = std::env::var("IX_V7_E2E_DUMP_DIR") {
      let dir = std::path::Path::new(&dump_dir);
      std::fs::create_dir_all(dir).expect("mkdir dump dir");
      std::fs::write(dir.join("aggr_v7.vk.bin"), &aggr_vk).unwrap();
      std::fs::write(dir.join("aggr_v7zk.vk.bin"), &aggr_zk_vk).unwrap();
      std::fs::write(dir.join("hop0_claims.bin"), &hop0_claims_bytes).unwrap();
      std::fs::write(dir.join("hop0_v7_envelope.bin"), hop0_env).unwrap();
      std::fs::write(dir.join("hop1_claims.bin"), &hop1_claims_bytes).unwrap();
      std::fs::write(dir.join("hop1_v7_proof.bin"), &hop1.proof_bytes).unwrap();
      std::fs::write(dir.join("hop1_v7_envelope.bin"), hop1_env).unwrap();
      std::fs::write(dir.join("hop1_v7zk_proof.bin"), &hop1_zk.proof_bytes)
        .unwrap();
      std::fs::write(dir.join("hop1_v7zk_envelope.bin"), hop1_zk_env).unwrap();
      std::fs::write(dir.join("hop2b_claims.bin"), &hop2b_claims_bytes)
        .unwrap();
      std::fs::write(dir.join("hop2b_v7zk_envelope.bin"), hop2b_env).unwrap();
      eprintln!("[v7-e2e] dumped live artifacts to {dump_dir}");
    }
  }

  fn hex_bytes(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
      use std::fmt::Write as _;
      let _ = write!(s, "{b:02x}");
    }
    s
  }
}
