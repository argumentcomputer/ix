//! CPU-only Protocol `v7` (`F9 00`, `Fp^5` + `BLAKE2b-512`) and `v7-zk`
//! (`F9 02`, `64 B` keyed `BLAKE2b-512` leaf salts + `zk_seed.len() >= 32`)
//! verification helpers for standalone verifier isolation (zero CUDA linkage
//! under default features).

use aiur::trace::{
  TracePlan,
  stark::{
    V7Backend, V7Parameters, V7ZkBackend, WitnessField, decode_v7_batch_proof,
    decode_v7_zk_batch_proof,
  },
};
use multi_stark::{
  p3_adapter::domain_blake2b::Blake2bDomain,
  p3_field::PrimeField64,
  types::{V7_ZK_LEAF_SALT_BYTES, Val},
};

/// `Ix 0.6.0` framing prefix for transparent Protocol `v7-128` (`F9 00 00 06`).
pub const V7_WIRE_HEADER: [u8; 4] = [0xF9, 0x00, 0x00, 0x06];

/// `Ix 0.6.0` framing prefix for hiding Protocol `v7-128-zk` (`F9 02 00 06`).
pub const V7_ZK_WIRE_HEADER: [u8; 4] = [0xF9, 0x02, 0x00, 0x06];

/// Protocol `v7` verification mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum V7Mode {
  /// Transparent `v7-128` (`F9 00`, `Fp^5` + `BLAKE2b-512`).
  Transparent,
  /// Zero-knowledge `v7-128-zk` (`F9 02`, `Fp^5` + `64 B` keyed `BLAKE2b-512`
  /// leaf salts + `W_R = 8` + `fixed_outer_shape = true`).
  Zk,
}

impl V7Mode {
  pub const fn wire_header(self) -> [u8; 4] {
    match self {
      Self::Transparent => V7_WIRE_HEADER,
      Self::Zk => V7_ZK_WIRE_HEADER,
    }
  }

  pub const fn is_zk(self) -> bool {
    matches!(self, Self::Zk)
  }

  pub const fn salt_bytes(self) -> usize {
    match self {
      Self::Transparent => 0,
      Self::Zk => V7_ZK_LEAF_SALT_BYTES,
    }
  }

  pub const fn label(self) -> &'static str {
    match self {
      Self::Transparent => "v7 (F9 00)",
      Self::Zk => "v7-zk (F9 02)",
    }
  }
}

/// Summary of a verified Protocol `v7` / `v7-zk` system and proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct V7VerifyReport {
  pub mode: V7Mode,
  pub vk_digest_64: [u8; 64],
  pub claim_digest_64: [u8; 64],
  pub params: V7Parameters,
  pub circuits: usize,
  pub shards: usize,
  pub proof_bytes: usize,
}

/// Decode a 64-byte `BLAKE2b-512` digest into 16 little-endian `u32` words
/// encoded as `u64` (matching `MultiStark` in-circuit `Digest64` limbs).
pub fn digest64_words(digest: &[u8; 64]) -> [u64; 16] {
  let mut out = [0u64; 16];
  for (slot, chunk) in out.iter_mut().zip(digest.as_chunks::<4>().0) {
    *slot = u64::from(u32::from_le_bytes(*chunk));
  }
  out
}

/// Compute the 64-byte `BLAKE2b-512` digest of canonical Goldilocks public
/// values under `Blake2bDomain::V7VerifyingKey`.
pub fn hash_publics_v7(values: &[Val]) -> [u8; 64] {
  let mut bytes = Vec::with_capacity(values.len() * 8);
  for &v in values {
    bytes.extend_from_slice(&v.as_canonical_u64().to_le_bytes());
  }
  Blake2bDomain::V7VerifyingKey.hash_bytes(&bytes)
}

/// Verify canonical serialized Protocol `v7` (`F9 00`) batch-proof bytes on CPU
/// against a trusted [`TracePlan`] and production `CDHZ25` [`V7Parameters`].
pub fn verify_v7_proof_bytes<B: WitnessField>(
  plan: &TracePlan<'_, B>,
  params: V7Parameters,
  entry: &str,
  args: &[B::Element],
  output: &[B::Element],
  proof_bytes: &[u8],
) -> Result<V7VerifyReport, String> {
  let backend = V7Backend::for_verification(plan, params)?;
  verify_v7_with_backend(&backend, entry, args, output, proof_bytes)
}

/// Verify canonical serialized Protocol `v7-zk` (`F9 02`) batch-proof bytes on
/// CPU against a trusted [`TracePlan`] and production `CDHZ25` [`V7Parameters`].
pub fn verify_v7_zk_proof_bytes<B: WitnessField>(
  plan: &TracePlan<'_, B>,
  params: V7Parameters,
  entry: &str,
  args: &[B::Element],
  output: &[B::Element],
  proof_bytes: &[u8],
) -> Result<V7VerifyReport, String> {
  let backend = V7ZkBackend::for_verification(plan, params)?;
  verify_v7_zk_with_backend(&backend, entry, args, output, proof_bytes)
}

/// Verify canonical serialized Protocol `v7` batch-proof bytes against an
/// already-constructed [`V7Backend`].
pub fn verify_v7_with_backend<B: WitnessField>(
  backend: &V7Backend<'_, '_, B>,
  entry: &str,
  args: &[B::Element],
  output: &[B::Element],
  proof_bytes: &[u8],
) -> Result<V7VerifyReport, String> {
  let proof = decode_v7_batch_proof(proof_bytes)
    .map_err(|e| format!("v7 proof decode failed: {e}"))?;
  if proof.to_bytes().map_err(|e| e.to_string())? != proof_bytes {
    return Err("noncanonical or trailing v7 proof bytes".into());
  }
  backend.verify(entry, args, output, &proof)?;
  let claim_vals = backend.claim(entry, args, output)?;
  Ok(V7VerifyReport {
    mode: V7Mode::Transparent,
    vk_digest_64: backend.vk_digest_64(),
    claim_digest_64: hash_publics_v7(&claim_vals),
    params: backend.parameters(),
    circuits: backend.system().circuits.len(),
    shards: proof.proofs.len(),
    proof_bytes: proof_bytes.len(),
  })
}

/// Verify canonical serialized Protocol `v7-zk` batch-proof bytes against an
/// already-constructed [`V7ZkBackend`].
pub fn verify_v7_zk_with_backend<B: WitnessField>(
  backend: &V7ZkBackend<'_, '_, B>,
  entry: &str,
  args: &[B::Element],
  output: &[B::Element],
  proof_bytes: &[u8],
) -> Result<V7VerifyReport, String> {
  let proof = decode_v7_zk_batch_proof(proof_bytes)
    .map_err(|e| format!("v7-zk proof decode failed: {e}"))?;
  if proof.to_bytes().map_err(|e| e.to_string())? != proof_bytes {
    return Err("noncanonical or trailing v7-zk proof bytes".into());
  }
  backend.verify(entry, args, output, &proof)?;
  let claim_vals = backend.claim(entry, args, output)?;
  Ok(V7VerifyReport {
    mode: V7Mode::Zk,
    vk_digest_64: backend.vk_digest_64(),
    claim_digest_64: hash_publics_v7(&claim_vals),
    params: backend.parameters(),
    circuits: backend.system().circuits.len(),
    shards: proof.proofs.len(),
    proof_bytes: proof_bytes.len(),
  })
}

#[cfg(test)]
mod tests {
  use super::*;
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
  use multi_stark::p3_field::PrimeCharacteristicRing;

  fn synthetic_v7_program() -> (aiur::bytecode::CheckedProgram, TraceArtifact) {
    let raw = RawProgram {
      version: VERSION,
      modulus: Val::ORDER_U64,
      functions: vec![Function {
        name: "square_plus_one".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 4,
        code: vec![
          Instruction::Binary {
            dest: 1,
            operator: Binary::Mul,
            left: 0,
            right: 0,
          },
          Instruction::Literal { dest: 2, value: 1 },
          Instruction::Binary {
            dest: 3,
            operator: Binary::Add,
            left: 1,
            right: 2,
          },
          Instruction::Ret { value: vec![3] },
        ],
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "square_plus_one".into(),
        function: 0,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      }],
    };
    // Constraint: col1 = col0 * col0, col2 = 1, col3 = col1 + col2
    let c1 = Polynomial::Sub(Box::new([
      Polynomial::Var(1),
      Polynomial::Mul(Box::new([Polynomial::Var(0), Polynomial::Var(0)])),
    ]));
    let c2 = Polynomial::Sub(Box::new([Polynomial::Var(2), Polynomial::Var(4)]));
    let c3 = Polynomial::Sub(Box::new([
      Polynomial::Var(3),
      Polynomial::Add(Box::new([Polynomial::Var(1), Polynomial::Var(2)])),
    ]));
    let trace = TraceArtifact {
      version: 3,
      modulus: Val::ORDER_U64,
      limbs: vec![],
      chips: vec![Chip {
        name: "square_plus_one".into(),
        width: 5,
        activation: 4,
        inputs: vec![0],
        output: vec![Polynomial::Var(3)],
        constraints: vec![c1, c2, c3],
        sends: vec![],
        memory: vec![],
        depth: ChipDepth::default(),
      }],
      functions: vec![FunctionPlan {
        name: "square_plus_one".into(),
        chip: "square_plus_one".into(),
        witnesses: 4,
        inputs: vec![0],
        output: vec![3],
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
              values: vec![Polynomial::Const(1)],
            },
          },
          PopulationStep {
            guard: Polynomial::Const(1),
            action: Action::Assign {
              dest: vec![3],
              values: vec![Polynomial::Add(Box::new([
                Polynomial::Var(1),
                Polynomial::Var(2),
              ]))],
            },
          },
        ],
        writes: (0..4)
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
    checked.track_depth(&trace).expect("track_depth");
    (checked, trace)
  }

  #[test]
  fn verify_v7_and_v7_zk_bytes_roundtrip_and_reject_tamper() {
    let (program, trace) = synthetic_v7_program();
    let plan = TracePlan::new(&program, trace).expect("plan");
    let record = program.execute("square_plus_one", vec![7]).expect("exec");
    assert_eq!(record.output, vec![50]);

    let params = V7Parameters {
      log_blowup: 3,
      num_queries: 8,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
      max_log_arity: 1,
      log_final_poly_len: 0,
    };

    // 1. Transparent Protocol v7 (F9 00)
    let v7 = V7Backend::new_below_floor(&plan, params).expect("v7");
    let w7 = v7.generate(&record, "square_plus_one", &[7]).expect("w7");
    let p7 = v7.prove("square_plus_one", &[7], &[50], w7).expect("p7");
    let b7 = p7.to_bytes().expect("b7");
    let rep7 =
      verify_v7_with_backend(&v7, "square_plus_one", &[7], &[50], &b7)
        .expect("verify v7");
    assert_eq!(rep7.mode, V7Mode::Transparent);
    assert_eq!(rep7.mode.wire_header(), V7_WIRE_HEADER);
    assert_eq!(rep7.mode.salt_bytes(), 0);
    assert_eq!(rep7.shards, 1);
    assert_eq!(rep7.proof_bytes, b7.len());
    assert_eq!(digest64_words(&rep7.vk_digest_64).len(), 16);
    assert_eq!(
      hash_publics_v7(&[Val::from_u64(7)]),
      Blake2bDomain::V7VerifyingKey.hash_bytes(&7u64.to_le_bytes())
    );

    // Wrong output rejected.
    assert!(
      verify_v7_with_backend(&v7, "square_plus_one", &[7], &[51], &b7).is_err()
    );
    // Trailing byte rejected.
    let mut b7_trail = b7.clone();
    b7_trail.push(0);
    assert!(
      verify_v7_with_backend(&v7, "square_plus_one", &[7], &[50], &b7_trail)
        .is_err()
    );
    // Mid-proof bit flip rejected.
    let mut b7_bad = b7;
    let mid = b7_bad.len() / 2;
    b7_bad[mid] ^= 1;
    assert!(
      verify_v7_with_backend(&v7, "square_plus_one", &[7], &[50], &b7_bad)
        .is_err()
    );

    // 2. Hiding Protocol v7-zk (F9 02, 64 B keyed salts + >= 32 B seed)
    let v7zk = V7ZkBackend::new_below_floor(&plan, params).expect("v7zk");
    let w7zk = v7zk.generate(&record, "square_plus_one", &[7]).expect("w7zk");
    let seed = [0x5Au8; 32];
    let p7zk = v7zk
      .prove_with_seed("square_plus_one", &[7], &[50], w7zk, &seed)
      .expect("p7zk");
    let b7zk = p7zk.to_bytes().expect("b7zk");
    let rep7zk =
      verify_v7_zk_with_backend(&v7zk, "square_plus_one", &[7], &[50], &b7zk)
        .expect("verify v7-zk");
    assert_eq!(rep7zk.mode, V7Mode::Zk);
    assert_eq!(rep7zk.mode.wire_header(), V7_ZK_WIRE_HEADER);
    assert_eq!(rep7zk.mode.salt_bytes(), 64);
    assert_eq!(rep7zk.shards, 1);

    // Wrong output and trailing bytes rejected.
    assert!(
      verify_v7_zk_with_backend(&v7zk, "square_plus_one", &[7], &[49], &b7zk)
        .is_err()
    );
    let mut b7zk_trail = b7zk;
    b7zk_trail.push(0);
    assert!(
      verify_v7_zk_with_backend(
        &v7zk,
        "square_plus_one",
        &[7],
        &[50],
        &b7zk_trail
      )
      .is_err()
    );
  }
}
