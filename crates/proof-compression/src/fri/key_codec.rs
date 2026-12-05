//! Versioned Protocol v6 (`F_p^3`) verifier-only transport; no prover
//! matrices are serialized. Legacy v5 (`version == 1`), `F_p^2`, Horner
//! batching, and mismatched `vk_digest` keys are rejected fail-closed.
use p3_blake3::Blake3;
use p3_symmetric::CryptographicHasher;
use serde::{Deserialize, Serialize};

use super::algebra::EXTENSION_DEGREE;
use super::plan::VerifierError;
use super::plan::VerifierKey;
use super::plan::validate_circuit;
use multi_stark::graph::ConstraintGraph;
use multi_stark::p3_adapter::fri_batching::FriBatching;
use multi_stark::system::{Circuit, System, compute_vk_digest};
use multi_stark::types::{
  Commitment, CommitmentParameters, ExtVal3, FriParameters,
  GoldilocksBlake3V6Config, Val,
};

const KEY_CODEC_VERSION: u32 = 2;
const PROTOCOL_V6_VERSION: u16 = 6;
const EXTENSION_DEGREE_U16: u16 = 3;
const FRI_BATCHING_TENSOR_TAG: u16 = 1;

#[derive(Serialize, Deserialize)]
struct CircuitData {
  graph: ConstraintGraph<Val>,
  metadata: [usize; 8],
}

#[derive(Serialize, Deserialize)]
struct KeyData {
  version: u32,
  protocol_version: u16,
  extension_degree: u16,
  fri_batching: u16,
  vk_digest: [u8; 32],
  commitment: [usize; 2],
  fri: [usize; 5],
  stage_1_pinning: bool,
  circuits: Vec<CircuitData>,
  preprocessing: Option<Commitment>,
  indices: Vec<Option<usize>>,
}

impl VerifierKey {
  /// Instance statistics for parameter sizing, decoded through the native key codec.
  pub fn statistics(&self) -> serde_json::Value {
    use multi_stark::config::StarkGenericConfig;
    let system = self.system();
    let fri = system.config.fri_parameters();
    serde_json::json!({
      "protocol_version": PROTOCOL_V6_VERSION,
      "extension_degree": EXTENSION_DEGREE,
      "fri_batching": "tensor",
      "log_blowup": system.config.log_blowup(), "cap": system.config.cap_height(),
      "num_queries": fri.num_queries, "commit_pow": fri.commit_proof_of_work_bits,
      "query_pow": fri.query_proof_of_work_bits, "max_log_arity": fri.max_log_arity,
      "stage_1_pinning": system.config.stage_1_pinning(),
      "circuits": system.circuits.iter().map(|c| serde_json::json!({
        "main": c.main_width, "pre": c.preprocessed_width, "height": c.preprocessed_height,
        "lookups": c.num_lookups, "stage2": c.stage_2_width, "group": c.lookup_group_size,
        "max_degree": c.max_constraint_degree, "zeros": c.graph.zeros.len(),
        "max_lookup_width": c.graph.lookups.iter().map(|lookup| lookup.args.len()).max().unwrap_or(0),
      })).collect::<Vec<_>>()
    })
  }

  /// Canonical versioned Protocol v6 (`F_p^3`) encoding for trusted key
  /// transport and fingerprints.
  pub fn to_bytes(&self) -> Result<Vec<u8>, VerifierError> {
    let s = self.system();
    if s.config.fri_batching() != FriBatching::Tensor {
      return Err(VerifierError::Unsupported(
        "Protocol v6 key codec requires FriBatching::Tensor",
      ));
    }
    let expected_vk_digest = compute_vk_digest::<Val, ExtVal3>(&s.circuits);
    if s.vk_digest != expected_vk_digest {
      return Err(VerifierError::Profile("vk digest mismatch"));
    }
    let fp = s.config.fri_parameters();
    use multi_stark::config::StarkGenericConfig;
    let data = KeyData {
      version: KEY_CODEC_VERSION,
      protocol_version: PROTOCOL_V6_VERSION,
      extension_degree: EXTENSION_DEGREE_U16,
      fri_batching: FRI_BATCHING_TENSOR_TAG,
      vk_digest: s.vk_digest,
      commitment: [s.config.log_blowup(), s.config.cap_height()],
      fri: [
        fp.log_final_poly_len,
        fp.max_log_arity,
        fp.num_queries,
        fp.commit_proof_of_work_bits,
        fp.query_proof_of_work_bits,
      ],
      stage_1_pinning: s.config.stage_1_pinning(),
      circuits: s
        .circuits
        .iter()
        .map(|c| CircuitData {
          graph: c.graph.clone(),
          metadata: [
            c.main_width,
            c.preprocessed_width,
            c.preprocessed_height,
            c.num_lookups,
            c.stage_2_width,
            c.num_publics,
            c.lookup_group_size,
            c.max_constraint_degree,
          ],
        })
        .collect(),
      preprocessing: s.preprocessed_commit.clone(),
      indices: s.preprocessed_indices.clone(),
    };
    bincode::serde::encode_to_vec(data, bincode::config::standard())
      .map_err(|e| VerifierError::Encoding(e.to_string()))
  }

  /// Decode a trusted Protocol v6 (`F_p^3`) key, with a 256 MiB decoding
  /// budget. Rejects legacy v5, `F_p^2`, Horner batching, below-floor
  /// parameters, and mismatched `vk_digest` fail-closed. Trust/authentication
  /// remains the caller's responsibility. Profile validation is still required.
  pub fn from_bytes(bytes: &[u8]) -> Result<Self, VerifierError> {
    let (data, used): (KeyData, usize) = bincode::serde::decode_from_slice(
      bytes,
      bincode::config::standard().with_limit::<268435456>(),
    )
    .map_err(|e| VerifierError::Encoding(e.to_string()))?;
    if used != bytes.len() || data.version != KEY_CODEC_VERSION {
      return Err(VerifierError::Profile("key version/trailing bytes"));
    }
    if data.protocol_version != PROTOCOL_V6_VERSION
      || data.extension_degree != EXTENSION_DEGREE_U16
      || data.fri_batching != FRI_BATCHING_TENSOR_TAG
    {
      return Err(VerifierError::Unsupported(
        "only Protocol v6 (F_p^3, FriBatching::Tensor) keys are supported",
      ));
    }
    let commitment = CommitmentParameters {
      log_blowup: data.commitment[0],
      cap_height: data.commitment[1],
    };
    let fri = FriParameters {
      log_final_poly_len: data.fri[0],
      max_log_arity: data.fri[1],
      num_queries: data.fri[2],
      commit_proof_of_work_bits: data.fri[3],
      query_proof_of_work_bits: data.fri[4],
    };
    super::validate_parameters(commitment, fri)?;
    let mut circuits = Vec::with_capacity(data.circuits.len());
    for (index, c) in data.circuits.into_iter().enumerate() {
      let [
        main_width,
        preprocessed_width,
        preprocessed_height,
        num_lookups,
        stage_2_width,
        num_publics,
        lookup_group_size,
        max_constraint_degree,
      ] = c.metadata;
      if !(1..=multi_stark::lookup::MAX_LOOKUP_GROUP)
        .contains(&lookup_group_size)
      {
        return Err(VerifierError::Circuit {
          index,
          field: "lookup group size",
        });
      }
      let count = num_lookups
        .max(1)
        .div_ceil(lookup_group_size)
        .checked_mul(EXTENSION_DEGREE)
        .and_then(|n| c.graph.zeros.len().checked_add(n))
        .ok_or(VerifierError::Profile("constraint count overflow"))?;
      let circuit = Circuit {
        graph: c.graph,
        main_width,
        preprocessed: None,
        preprocessed_width,
        preprocessed_height,
        num_lookups,
        stage_2_width,
        num_publics,
        lookup_group_size,
        constraint_count: count,
        max_constraint_degree,
      };
      validate_circuit(&circuit, index)?;
      circuits.push(circuit);
    }
    let expected_vk_digest = compute_vk_digest::<Val, ExtVal3>(&circuits);
    if data.vk_digest != expected_vk_digest {
      return Err(VerifierError::Profile("vk digest mismatch"));
    }
    let key = Self::new(System {
      config: GoldilocksBlake3V6Config::new(commitment, fri)
        .with_stage_1_pinning(data.stage_1_pinning),
      circuits,
      preprocessed_commit: data.preprocessing,
      preprocessed_indices: data.indices,
      vk_digest: expected_vk_digest,
      vk_digest_64: [0u8; 64],
    });
    let system = key.system();
    if system.preprocessed_indices.len() != system.circuits.len() {
      return Err(VerifierError::Profile("preprocessing map length"));
    }
    let mut slot = 0;
    for (index, c) in system.circuits.iter().enumerate() {
      let expected = if c.preprocessed_width == 0 {
        if c.preprocessed_height != 0 {
          return Err(VerifierError::Circuit {
            index,
            field: "unexpected preprocessing height",
          });
        }
        None
      } else {
        if !c.preprocessed_height.is_power_of_two() {
          return Err(VerifierError::Circuit {
            index,
            field: "preprocessing height",
          });
        }
        let current = slot;
        slot += 1;
        Some(current)
      };
      if system.preprocessed_indices[index] != expected {
        return Err(VerifierError::Circuit {
          index,
          field: "preprocessing matrix order",
        });
      }
    }
    if (slot == 0 && system.preprocessed_commit.is_some())
      || (slot != 0
        && system.preprocessed_commit.as_ref().map(|c| c.roots().len())
          != Some(1))
    {
      return Err(VerifierError::Profile("preprocessing commitment"));
    }
    if key.to_bytes()? != bytes {
      return Err(VerifierError::Profile("noncanonical key encoding"));
    }
    Ok(key)
  }

  pub fn fingerprint(&self) -> Result<[u8; 32], VerifierError> {
    Ok(Blake3.hash_iter(
      b"multi-stark/verifier-key/v2".iter().copied().chain(self.to_bytes()?),
    ))
  }
}
