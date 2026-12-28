//! `Ix-SLP` ("Seal, Then Sample", `arXiv:2609.27367`) commit-before-challenge sampler,
//! audit bundle verifier, and decoupled async proxy/middleware.
//!
//! Mirrors `Ix/Zkml/SlpPolicy.lean` bit-for-bit:
//! - Provider commits ALL layer boundaries into `layerMerkleRoot` and returns the
//!   `428 B` signed `IxInferenceReceipt` (`VerificationTier::IxSlpAudit`) immediately
//!   on the synchronous serving hot path;
//! - A dedicated background audit worker thread consumes sealed jobs from a bounded queue,
//!   derives `k` Fiat-Shamir layer indices strictly from `encode_unsigned(receipt) || auditor_seed`,
//!   proves & verifies those `k` layers plus `h_0`/`h_L` boundaries asynchronously;
//! - Claim hygiene is enforced fail-closed: `IxSlpAudit` receipts are strictly rejected by
//!   `VerifierContext::FullZkOnly`.

use std::sync::{Arc, mpsc};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use crate::b2m16::{Digest64, IxVersion, ZkmlDomainTag, hash_with_salt_personal};
use crate::layer_merkle::{LayerOpening, open_layer, verify_layer_opening};
use crate::receipt::{
  IxInferenceReceipt, Nonce32, ReceiptError, VerificationTier, VerifierContext, admit_receipt,
};
use crate::trace::{DeterministicModel, ExecutionTrace};
use crate::zk_hook::{
  CERTIWHIR_ZK_HEADER, SingleLayerProof, SingleLayerStatement, SingleLayerZkProver,
  SingleLayerZkVerifier,
};

/// 16-byte salt for `Ix-SLP` Fiat-Shamir draw `draw_idx` out of `sample_count`:
/// `sample_count_u32_le || draw_idx_u32_le || 0u64`.
#[inline]
pub fn slp_challenge_salt(sample_count: usize, draw_idx: usize) -> [u8; 16] {
  let mut salt = [0u8; 16];
  let sc_u32 = u32::try_from(sample_count).expect("sample_count fits u32");
  let idx_u32 = u32::try_from(draw_idx).expect("draw_idx fits u32");
  salt[0..4].copy_from_slice(&sc_u32.to_le_bytes());
  salt[4..8].copy_from_slice(&idx_u32.to_le_bytes());
  salt
}

/// Commit-before-challenge Fiat-Shamir digest for draw `draw_idx`, matching `Ix.Zkml.slpDrawDigest`.
pub fn slp_draw_digest(
  receipt: &IxInferenceReceipt,
  auditor_seed: &Digest64,
  sample_count: usize,
  draw_idx: usize,
) -> Digest64 {
  let unsigned = receipt.encode_unsigned();
  let mut msg = [0u8; 362 + 64];
  msg[..362].copy_from_slice(&unsigned);
  msg[362..].copy_from_slice(auditor_seed);
  let salt = slp_challenge_salt(sample_count, draw_idx);
  hash_with_salt_personal(&salt, &ZkmlDomainTag::SlpChallenge.personal(), &msg)
}

/// Derive `sample_count` deterministic layer indices in `[0, receipt.num_layers)` from the
/// sealed receipt body + `auditor_seed` (bit-identical to `Ix.Zkml.deriveSlpSampleIndices`).
pub fn derive_slp_sample_indices(
  receipt: &IxInferenceReceipt,
  auditor_seed: &Digest64,
  sample_count: usize,
) -> Vec<usize> {
  let num_layers = receipt.num_layers as usize;
  if num_layers == 0 {
    return Vec::new();
  }
  let l_u64 = num_layers as u64;
  (0..sample_count)
    .map(|j| {
      let digest = slp_draw_digest(receipt, auditor_seed, sample_count, j);
      let w0 = u64::from_le_bytes(digest[0..8].try_into().expect("8 B slice"));
      usize::try_from(w0 % l_u64).expect("mod fits usize")
    })
    .collect()
}

/// Exact miss probability `((m - c) / m)^k` for `k` independent uniform draws (`m > 0`).
pub fn miss_probability_independent(m: usize, c: usize, k: usize) -> f64 {
  assert!(m > 0, "m must be > 0");
  let c_clamped = c.min(m);
  let honest_frac = (m - c_clamped) as f64 / (m as f64);
  honest_frac.powi(i32::try_from(k).expect("k fits i32"))
}

/// Exact miss probability `∏_{i=0}^{k-1} (m - c - i) / (m - i)` for `k <= m` distinct draws.
pub fn miss_probability_without_replacement(m: usize, c: usize, k: usize) -> f64 {
  assert!(m > 0 && k <= m, "require 0 < m and k <= m");
  let c_clamped = c.min(m);
  let mut prob = 1.0f64;
  for i in 0..k {
    let rem_honest = (m - c_clamped).saturating_sub(i);
    prob *= (rem_honest as f64) / ((m - i) as f64);
  }
  prob
}

/// One audited layer sample inside an [`SlpAuditBundle`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlpSampleEntry {
  pub layer_idx: usize,
  pub in_digest: Digest64,
  pub out_digest: Digest64,
  pub in_opening: LayerOpening,
  pub out_opening: LayerOpening,
  pub proof: SingleLayerProof,
}

/// Non-interactive `Ix-SLP` audit bundle verifying `k` Fiat-Shamir sampled layers + boundaries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlpAuditBundle {
  pub receipt: IxInferenceReceipt,
  pub auditor_seed: Digest64,
  pub sample_count: usize,
  pub open_0: LayerOpening,
  pub open_l: LayerOpening,
  pub samples: Vec<SlpSampleEntry>,
}

/// Explicit verdict distinguishing probabilistic `Ix-SLP` audit from `FullZk`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SlpAuditVerdict {
  VerifiedProbabilisticAudit {
    sampled_draws: usize,
    total_layers: usize,
  },
}

/// Fail-closed error for [`verify_slp_audit_bundle`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SlpAuditError {
  ReceiptError(ReceiptError),
  InvalidParameters,
  BoundaryOpeningFailed,
  SampleCountMismatch { expected: usize, actual: usize },
  SampleIndexMismatch {
    draw_idx: usize,
    expected: usize,
    actual: usize,
  },
  SampleOpeningFailed { draw_idx: usize },
  SampleZkProofFailed { draw_idx: usize, layer_idx: usize },
}

/// Build an [`SlpAuditBundle`] for a sealed `IxSlpAudit` receipt and execution trace.
/// If a sampled layer in `trace` was corrupted (so `prover.prove_layer` returns `None`),
/// attaches a placeholder unverified proof so the verifier catches the exact failing draw.
pub fn build_slp_audit_bundle<P: SingleLayerZkProver>(
  receipt: IxInferenceReceipt,
  trace: &ExecutionTrace,
  auditor_seed: Digest64,
  sample_count: usize,
  prover: &P,
) -> Option<SlpAuditBundle> {
  let num_layers = receipt.num_layers as usize;
  if num_layers == 0 || trace.boundaries.len() != num_layers + 1 {
    return None;
  }
  let open_0 = open_layer(&trace.boundaries, 0)?;
  let open_l = open_layer(&trace.boundaries, num_layers)?;
  let indices = derive_slp_sample_indices(&receipt, &auditor_seed, sample_count);
  let mut samples = Vec::with_capacity(sample_count);

  for layer_idx in indices {
    let in_digest = trace.boundaries[layer_idx];
    let out_digest = trace.boundaries[layer_idx + 1];
    let in_opening = open_layer(&trace.boundaries, layer_idx)?;
    let out_opening = open_layer(&trace.boundaries, layer_idx + 1)?;
    let stmt = SingleLayerStatement {
      model_commit_id: receipt.model_commit_id,
      config_hash: receipt.config_hash,
      layer_idx,
      input_digest: in_digest,
      output_digest: out_digest,
    };
    let proof = prover
      .prove_layer(
        &stmt,
        &trace.activations[layer_idx],
        &trace.activations[layer_idx + 1],
      )
      .unwrap_or_else(|| SingleLayerProof {
        header: CERTIWHIR_ZK_HEADER,
        statement_digest: stmt.digest(),
        payload: vec![0u8; 64],
      });
    samples.push(SlpSampleEntry {
      layer_idx,
      in_digest,
      out_digest,
      in_opening,
      out_opening,
      proof,
    });
  }

  Some(SlpAuditBundle {
    receipt,
    auditor_seed,
    sample_count,
    open_0,
    open_l,
    samples,
  })
}

/// Fail-closed verifier for an [`SlpAuditBundle`], mirroring `Ix.Zkml.verifySlpAuditBundle`.
pub fn verify_slp_audit_bundle<V: SingleLayerZkVerifier>(
  zk_verifier: &V,
  bundle: &SlpAuditBundle,
) -> Result<SlpAuditVerdict, SlpAuditError> {
  bundle.receipt.validate().map_err(SlpAuditError::ReceiptError)?;
  admit_receipt(VerifierContext::SlpAudit, &bundle.receipt).map_err(SlpAuditError::ReceiptError)?;

  let l = bundle.receipt.num_layers as usize;
  if l == 0 || bundle.sample_count == 0 {
    return Err(SlpAuditError::InvalidParameters);
  }
  if bundle.open_0.leaf_idx != 0 || bundle.open_l.leaf_idx != l {
    return Err(SlpAuditError::BoundaryOpeningFailed);
  }
  let total_leaves = l + 1;
  verify_layer_opening(
    &bundle.receipt.layer_merkle_root,
    total_leaves,
    &bundle.receipt.input_hash,
    &bundle.open_0,
  )
  .map_err(|_| SlpAuditError::BoundaryOpeningFailed)?;
  verify_layer_opening(
    &bundle.receipt.layer_merkle_root,
    total_leaves,
    &bundle.receipt.output_hash,
    &bundle.open_l,
  )
  .map_err(|_| SlpAuditError::BoundaryOpeningFailed)?;

  let expected_indices =
    derive_slp_sample_indices(&bundle.receipt, &bundle.auditor_seed, bundle.sample_count);
  if bundle.samples.len() != expected_indices.len() {
    return Err(SlpAuditError::SampleCountMismatch {
      expected: expected_indices.len(),
      actual: bundle.samples.len(),
    });
  }

  for (draw_idx, (&expected_idx, entry)) in
    expected_indices.iter().zip(bundle.samples.iter()).enumerate()
  {
    if entry.layer_idx != expected_idx {
      return Err(SlpAuditError::SampleIndexMismatch {
        draw_idx,
        expected: expected_idx,
        actual: entry.layer_idx,
      });
    }
    if entry.in_opening.leaf_idx != expected_idx || entry.out_opening.leaf_idx != expected_idx + 1 {
      return Err(SlpAuditError::SampleOpeningFailed { draw_idx });
    }
    verify_layer_opening(
      &bundle.receipt.layer_merkle_root,
      total_leaves,
      &entry.in_digest,
      &entry.in_opening,
    )
    .map_err(|_| SlpAuditError::SampleOpeningFailed { draw_idx })?;
    verify_layer_opening(
      &bundle.receipt.layer_merkle_root,
      total_leaves,
      &entry.out_digest,
      &entry.out_opening,
    )
    .map_err(|_| SlpAuditError::SampleOpeningFailed { draw_idx })?;

    let stmt = SingleLayerStatement {
      model_commit_id: bundle.receipt.model_commit_id,
      config_hash: bundle.receipt.config_hash,
      layer_idx: expected_idx,
      input_digest: entry.in_digest,
      output_digest: entry.out_digest,
    };
    if !zk_verifier.verify_layer(&stmt, &entry.proof) {
      return Err(SlpAuditError::SampleZkProofFailed {
        draw_idx,
        layer_idx: expected_idx,
      });
    }
  }

  Ok(SlpAuditVerdict::VerifiedProbabilisticAudit {
    sampled_draws: bundle.sample_count,
    total_layers: l,
  })
}

/* ---------------------------------------------------------------------------
 * Decoupled Async `Ix-SLP` Serving Proxy / Middleware
 * ------------------------------------------------------------------------ */

/// Synchronous response returned immediately to the API caller on the serving hot path.
#[derive(Clone, Debug)]
pub struct ServedInferenceResponse {
  pub request_id: u64,
  pub output_bytes: Vec<u8>,
  /// Canonical signed `428 B` `IxInferenceReceipt` (`VerificationTier::IxSlpAudit`).
  pub receipt_wire: Vec<u8>,
  pub hot_path_latency: Duration,
}

/// Asynchronous audit outcome recorded by the background `Ix-SLP` audit worker thread.
#[derive(Clone, Debug)]
pub struct AsyncAuditRecord {
  pub request_id: u64,
  pub sampled_layers: Vec<usize>,
  pub result: Result<SlpAuditVerdict, SlpAuditError>,
  pub audit_duration: Duration,
}

struct SealedAuditJob {
  request_id: u64,
  receipt: IxInferenceReceipt,
  trace: ExecutionTrace,
}

/// Decoupled `Ix-SLP` inference middleware:
/// - **Hot path (`serve_request`)**: runs deterministic inference, computes `B2M16`
///   `layerMerkleRoot`, emits and signs the `428 B` `IxInferenceReceipt`, and returns
///   immediately to the caller while enqueueing the sealed trace onto a bounded async channel.
/// - **Background audit worker**: asynchronously samples `k` Fiat-Shamir layers per sealed
///   receipt, builds & verifies [`SlpAuditBundle`] without stalling serving throughput.
pub struct SlpAsyncMiddleware {
  model: Arc<DeterministicModel>,
  provider_key: [u8; 32],
  next_request_id: u64,
  job_tx: Option<mpsc::SyncSender<SealedAuditJob>>,
  worker: Option<JoinHandle<Vec<AsyncAuditRecord>>>,
}

impl SlpAsyncMiddleware {
  /// Spawn a new async `Ix-SLP` middleware with a bounded background audit queue.
  pub fn spawn<P, V>(
    model: Arc<DeterministicModel>,
    provider_key: [u8; 32],
    auditor_seed: Digest64,
    sample_count: usize,
    queue_capacity: usize,
    prover: Arc<P>,
    verifier: Arc<V>,
  ) -> Self
  where
    P: SingleLayerZkProver + 'static,
    V: SingleLayerZkVerifier + 'static,
  {
    let (tx, rx) = mpsc::sync_channel::<SealedAuditJob>(queue_capacity.max(1));
    let worker = thread::spawn(move || {
      let mut records = Vec::new();
      while let Ok(job) = rx.recv() {
        let t0 = Instant::now();
        let sampled_layers = derive_slp_sample_indices(&job.receipt, &auditor_seed, sample_count);
        let result = match build_slp_audit_bundle(
          job.receipt,
          &job.trace,
          auditor_seed,
          sample_count,
          prover.as_ref(),
        ) {
          Some(bundle) => verify_slp_audit_bundle(verifier.as_ref(), &bundle),
          None => Err(SlpAuditError::InvalidParameters),
        };
        records.push(AsyncAuditRecord {
          request_id: job.request_id,
          sampled_layers,
          result,
          audit_duration: t0.elapsed(),
        });
      }
      records
    });

    Self {
      model,
      provider_key,
      next_request_id: 1,
      job_tx: Some(tx),
      worker: Some(worker),
    }
  }

  /// Serve a prompt honestly (or with injected `tamper_flips` for adversarial middleware tests),
  /// emitting a `428 B` signed `IxSlpAudit` receipt immediately and scheduling async SLP audit.
  pub fn serve_request(
    &mut self,
    prompt: &[u8],
    nonce: Nonce32,
    tamper_flips: &[(usize, usize, u8)],
  ) -> Result<ServedInferenceResponse, ReceiptError> {
    let t0 = Instant::now();
    let req_id = self.next_request_id;
    self.next_request_id += 1;

    let input_act = self.model.embed_input(prompt);
    let trace = if tamper_flips.is_empty() {
      self.model.execute_honest_trace(&input_act)
    } else {
      self.model.execute_with_bit_flips(&input_act, tamper_flips)
    };

    let mut receipt = IxInferenceReceipt {
      version: IxVersion::CURRENT,
      tier: VerificationTier::IxSlpAudit,
      model_commit_id: self.model.model_commit_id,
      config_hash: self.model.config_hash,
      input_hash: trace.input_hash(),
      output_hash: trace.output_hash(),
      num_layers: u32::try_from(self.model.num_layers).expect("num_layers fits u32"),
      layer_merkle_root: trace.layer_merkle_root,
      nonce,
      sig: Vec::new(),
    };
    receipt.sign_with_mac(&self.provider_key)?;
    let receipt_wire = receipt.encode()?;
    let output_bytes = trace.output_bytes().to_vec();
    let hot_path_latency = t0.elapsed();

    if let Some(tx) = &self.job_tx {
      tx.send(SealedAuditJob {
        request_id: req_id,
        receipt,
        trace,
      })
      .expect("background SLP audit worker alive");
    }

    Ok(ServedInferenceResponse {
      request_id: req_id,
      output_bytes,
      receipt_wire,
      hot_path_latency,
    })
  }

  /// Close the audit queue, wait for all queued async SLP audits to complete, and return their records.
  pub fn shutdown_and_drain(mut self) -> Vec<AsyncAuditRecord> {
    drop(self.job_tx.take());
    self
      .worker
      .take()
      .map(|h| h.join().expect("SLP audit worker thread panicked"))
      .unwrap_or_default()
  }
}
