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

use aiur::{
  Execution,
  trace::stark::{
    V7Backend, V7BatchProof, V7Parameters, V7ZkBackend, V7ZkBatchProof,
    decode_v7_batch_proof, decode_v7_zk_batch_proof,
  },
};
use multi_stark::types::{V7_ZK_FIXED_OUTER_SHAPE, V7_ZK_LEAF_SALT_BYTES, Val};
use stark_key::security::{EXTENSION_DEGREE_V7, check_v7_zk_seed};
use stark_shrinker::v7::{
  V7_128_WIRE_HEADER, V7_128_ZK_WIRE_HEADER, V7_HEADER_LEN, V7EnvelopeHeader,
  check_cdhz25_params, decode_v7_envelope, decode_v7_zk_envelope,
  encode_v7_envelope, encode_v7_zk_envelope, hash_publics_v7,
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
}
