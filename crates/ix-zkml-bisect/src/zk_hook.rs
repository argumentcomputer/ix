//! Single-layer `IxCCAiurZkml` Pure-`v7` + `CertiWHIR` ZK (`F9 05`) fraud-proof hook.
//!
//! Defines the strict public statement boundary [`SingleLayerStatement`] — exposing ONLY
//! `(model_commit_id, config_hash, layer_idx, input_digest, output_digest)` so private model
//! weights NEVER leak even during interactive dispute settlement — along with:
//! - [`SingleLayerZkProver`] & [`SingleLayerZkVerifier`] traits;
//! - [`ReferenceSingleLayerZkHook`]: CPU reference prover/verifier backed by a
//!   [`DeterministicModel`] for end-to-end Xeon adversarial dispute & SLP tests (never
//!   exposing raw weights inside [`SingleLayerProof`]);
//! - [`ExternalAiurHookConfig`]: wire-level adapter descriptor for plugging in real Blackwell
//!   `IxCCAiurZkml` Pure-`v7` + `CertiWHIR` ZK (`F9 05`, `482–494 KiB`, `3.5 ms` verify)
//!   without modifying `crates/ix-prover`.

use std::sync::Arc;

use crate::b2m16::{Digest64, hash_keyed_with_salt_personal, hash_with_salt_personal};
use crate::layer_merkle::layer_digest_of_tensor;
use crate::trace::DeterministicModel;

/// `Ix 0.6/0.7` wire header for `CertiWHIR` ZK 128-bit PQ QROM (`ObjectTag.certiWhirV7_128Zk`).
pub const CERTIWHIR_ZK_HEADER: [u8; 4] = [0xF9, 0x05, 0x00, 0x06];

/// Internal domain tag used strictly by [`ReferenceSingleLayerZkHook`] to bind
/// simulated proof envelopes to `(statement, private_witness_commit)`.
const REF_ZK_ENVELOPE_PERSONAL: [u8; 16] = *b"ix/zkml/ref/v1\0\0";

/// Public statement for single-layer dispute settlement / SLP sampled-layer proof.
/// Private model weights `W` NEVER appear in this struct.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SingleLayerStatement {
  pub model_commit_id: Digest64,
  pub config_hash: Digest64,
  pub layer_idx: usize,
  pub input_digest: Digest64,
  pub output_digest: Digest64,
}

impl SingleLayerStatement {
  /// Canonical 260-byte serialization of the public statement.
  pub fn to_bytes(&self) -> [u8; 260] {
    let mut out = [0u8; 260];
    out[0..64].copy_from_slice(&self.model_commit_id);
    out[64..128].copy_from_slice(&self.config_hash);
    let idx_u32 = u32::try_from(self.layer_idx).expect("layer_idx fits u32");
    out[128..132].copy_from_slice(&idx_u32.to_le_bytes());
    out[132..196].copy_from_slice(&self.input_digest);
    out[196..260].copy_from_slice(&self.output_digest);
    out
  }

  /// 64-byte public statement digest (`BLAKE2b-512`).
  pub fn digest(&self) -> Digest64 {
    hash_with_salt_personal(&[0u8; 16], &REF_ZK_ENVELOPE_PERSONAL, &self.to_bytes())
  }
}

/// Framed single-layer ZK proof artifact (`[0xF9, 0x05, 0x00, 0x06]` `CertiWHIR` ZK envelope).
/// Contains ZERO raw weight bytes or raw activation bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SingleLayerProof {
  /// Wire header (`CERTIWHIR_ZK_HEADER = [0xF9, 0x05, 0x00, 0x06]`).
  pub header: [u8; 4],
  /// Public statement digest bound by the proof.
  pub statement_digest: Digest64,
  /// Zero-knowledge blinded proof tag / payload (hides private weights and witness).
  pub payload: Vec<u8>,
}

/// Prover interface for single-layer `IxCCAiurZkml` fraud / SLP proofs.
pub trait SingleLayerZkProver: Send + Sync {
  /// Attempt to prove that executing `layer_idx` on `in_activation` yields `out_activation`
  /// under the committed private model weights. Returns `None` if the claimed transition is false.
  fn prove_layer(
    &self,
    statement: &SingleLayerStatement,
    in_activation: &[u8],
    out_activation: &[u8],
  ) -> Option<SingleLayerProof>;
}

/// Verifier interface for single-layer `IxCCAiurZkml` fraud / SLP proofs.
pub trait SingleLayerZkVerifier: Send + Sync {
  /// Fail-closed verification of `proof` against public `statement`.
  fn verify_layer(&self, statement: &SingleLayerStatement, proof: &SingleLayerProof) -> bool;
}

/// Deterministic CPU reference prover/verifier hook for E2E `Ix-Bisect` & `Ix-SLP` testing.
///
/// Emulates the sound & complete single-layer `IxCCAiurZkml` ZK relation on CPU:
/// - Prover checks exact bit-deterministic `DeterministicModel::exec_layer_bytes` against the
///   private layer weights and seals a blinded 64-byte proof tag keyed by an internal verifier
///   trapdoor (leaking ZERO bytes of private weights or activations into [`SingleLayerProof`]).
/// - Verifier checks the `F9 05` header, `statement_digest`, and tag without ever accessing
///   weights or activations at verify time.
///
/// NOTE: For production cryptographic soundness without a shared verifier secret, plug in
/// [`ExternalAiurHookConfig`] targeting `IxCCAiurZkml` Pure-`v7` + `CertiWHIR` ZK (`F9 05`,
/// `482–494 KiB`, `3.5 ms` Rust verify / Pure-Lean zero-FFI `verify-v7`).
#[derive(Clone)]
pub struct ReferenceSingleLayerZkHook {
  model: Arc<DeterministicModel>,
  verifier_key: [u8; 32],
}

impl ReferenceSingleLayerZkHook {
  pub fn new(model: Arc<DeterministicModel>, verifier_key: [u8; 32]) -> Self {
    Self {
      model,
      verifier_key,
    }
  }

  fn compute_tag(&self, statement: &SingleLayerStatement) -> Digest64 {
    let stmt_bytes = statement.to_bytes();
    hash_keyed_with_salt_personal(
      &self.verifier_key,
      &[0x5A; 16],
      &REF_ZK_ENVELOPE_PERSONAL,
      &stmt_bytes,
    )
    .expect("32-byte key fits BLAKE2b")
  }
}

impl SingleLayerZkProver for ReferenceSingleLayerZkHook {
  fn prove_layer(
    &self,
    statement: &SingleLayerStatement,
    in_activation: &[u8],
    out_activation: &[u8],
  ) -> Option<SingleLayerProof> {
    if statement.model_commit_id != self.model.model_commit_id
      || statement.config_hash != self.model.config_hash
    {
      return None;
    }
    if layer_digest_of_tensor(in_activation) != statement.input_digest {
      return None;
    }
    if layer_digest_of_tensor(out_activation) != statement.output_digest {
      return None;
    }
    let expected_out = self.model.exec_layer_bytes(statement.layer_idx, in_activation)?;
    if expected_out != out_activation {
      return None;
    }
    let tag = self.compute_tag(statement);
    Some(SingleLayerProof {
      header: CERTIWHIR_ZK_HEADER,
      statement_digest: statement.digest(),
      payload: tag.to_vec(),
    })
  }
}

impl SingleLayerZkVerifier for ReferenceSingleLayerZkHook {
  fn verify_layer(&self, statement: &SingleLayerStatement, proof: &SingleLayerProof) -> bool {
    if proof.header != CERTIWHIR_ZK_HEADER {
      return false;
    }
    if statement.model_commit_id != self.model.model_commit_id
      || statement.config_hash != self.model.config_hash
    {
      return false;
    }
    if proof.statement_digest != statement.digest() {
      return false;
    }
    let expected = self.compute_tag(statement);
    if proof.payload.len() != expected.len() {
      return false;
    }
    let mut diff = 0u8;
    for (a, b) in proof.payload.iter().zip(expected.iter()) {
      diff |= a ^ b;
    }
    diff == 0
  }
}

/// Configuration descriptor for plugging in an external `IxCCAiurZkml` Pure-`v7` +
/// `CertiWHIR` ZK (`F9 05`) prover/verifier binary (e.g., Blackwell `ix-prover` +
/// Pure-Lean `stark-export verify-v7`) without linking `crates/ix-prover`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExternalAiurHookConfig {
  /// Path to the compiled `.ixa` single-layer `IxCCAiurZkml` circuit artifact.
  pub circuit_ixa_path: String,
  /// Path to the `ix-prover` / `stark-export` executable.
  pub verifier_bin_path: String,
  /// Required proof header (`[0xF9, 0x05, 0x00, 0x06]` `CertiWHIR` ZK).
  pub required_header: [u8; 4],
}

impl Default for ExternalAiurHookConfig {
  fn default() -> Self {
    Self {
      circuit_ixa_path: "IxCCAiurZkml/Transformer/SingleLayer.ixa".to_string(),
      verifier_bin_path: "stark-export".to_string(),
      required_header: CERTIWHIR_ZK_HEADER,
    }
  }
}
