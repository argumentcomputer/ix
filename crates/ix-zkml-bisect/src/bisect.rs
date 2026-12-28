//! `Ix-Bisect` interactive Challenger + Defender dispute driver.
//!
//! Mirrors `Ix/Zkml/BisectSpec.lean` rule for rule:
//! - Converges in at most `⌈log2 L⌉` rounds (exact `5` rounds for 32 layers, `6` for 64,
//!   `<= 7` for 80 — vs `opML`'s `~30` MIPS FPVM rounds).
//! - Every defender midpoint reveal is checked fail-closed against `receipt.layer_merkle_root`
//!   via [`verify_layer_opening`] before advancing the bisection interval.
//! - Final isolated layer `ℓ` (`hi == lo + 1`) is settled by a single-layer ZK proof over
//!   public boundary digests `(model_commit_id, config_hash, ℓ, h_ℓ, h_{ℓ+1})`, keeping
//!   private weights hidden throughout the dispute.

use std::time::{Duration, Instant};

use crate::b2m16::Digest64;
use crate::layer_merkle::{
  LayerMerkleError, LayerOpening, log2_ceil, open_layer, verify_layer_opening,
};
use crate::receipt::{IxInferenceReceipt, ReceiptError, VerifierContext, admit_receipt};
use crate::trace::ExecutionTrace;
use crate::zk_hook::{
  SingleLayerProof, SingleLayerStatement, SingleLayerZkProver, SingleLayerZkVerifier,
};

/// Challenger branch choice after inspecting the defender's revealed midpoint digest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BisectBranch {
  /// Disagree at `mid`: recurse into `[lo, mid]`.
  GoLeft,
  /// Agree at `mid`: recurse into `[mid, hi]`.
  GoRight,
}

/// Active `Ix-Bisect` interval state spanning `[lo, hi] ⊆ [0, num_layers]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BisectState {
  pub num_layers: usize,
  pub lo: usize,
  pub hi: usize,
  pub round: usize,
  pub lo_digest: Digest64,
  pub hi_def_digest: Digest64,
  pub hi_chal_digest: Digest64,
}

impl BisectState {
  #[inline]
  pub const fn initial(
    num_layers: usize,
    input_digest: Digest64,
    def_out_digest: Digest64,
    chal_out_digest: Digest64,
  ) -> Self {
    Self {
      num_layers,
      lo: 0,
      hi: num_layers,
      round: 0,
      lo_digest: input_digest,
      hi_def_digest: def_out_digest,
      hi_chal_digest: chal_out_digest,
    }
  }

  /// Canonical midpoint `lo + (hi - lo) / 2` matching `Ix.Zkml.BisectState.midpoint`.
  #[inline]
  pub const fn midpoint(&self) -> usize {
    self.lo + (self.hi - self.lo) / 2
  }
}

/// Audit record of one interactive bisection round.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BisectRoundLog {
  pub round: usize,
  pub lo: usize,
  pub hi: usize,
  pub mid: usize,
  pub revealed_digest: Digest64,
  pub opening_sibling_count: usize,
  pub branch: BisectBranch,
}

/// Final verdict of an `Ix-Bisect` dispute.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DisputeVerdict {
  DefenderWins {
    isolated_layer: usize,
    rounds: usize,
  },
  ChallengerWins {
    isolated_layer: Option<usize>,
    rounds: usize,
    reason: DisputeRejectReason,
  },
}

/// Structured fail-closed reason why the defender lost a dispute.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DisputeRejectReason {
  ReceiptRejected(ReceiptError),
  InvalidInitialDispute,
  DefenderTimeoutAtMidpoint { round: usize, mid: usize },
  InvalidMidpointOpening {
    round: usize,
    mid: usize,
    error: LayerMerkleError,
  },
  InvalidSettlementOpening,
  MissingSingleLayerProof { layer_idx: usize },
  SingleLayerZkProofRejected { layer_idx: usize },
}

/// Complete E2E dispute transcript and timing telemetry.
#[derive(Clone, Debug)]
pub struct DisputeTranscript {
  pub verdict: DisputeVerdict,
  pub rounds: Vec<BisectRoundLog>,
  pub isolated_state: Option<BisectState>,
  pub bisection_duration: Duration,
  pub settlement_duration: Duration,
  pub total_duration: Duration,
}

/// Defender participant in `Ix-Bisect`.
pub trait BisectDefender {
  /// Reveal `(h_mid, opening_mid)` for layer boundary `mid`.
  fn reveal_midpoint(&self, mid: usize) -> Option<(Digest64, LayerOpening)>;

  /// Provide the boundary anchor openings `(open_0, open_L, open_lo, open_hi)` and
  /// single-layer ZK proof for the isolated layer `lo`.
  fn settle_layer(
    &self,
    receipt: &IxInferenceReceipt,
    isolated: &BisectState,
  ) -> Option<(LayerOpening, LayerOpening, LayerOpening, LayerOpening, SingleLayerProof)>;
}

/// Challenger participant in `Ix-Bisect`.
pub trait BisectChallenger {
  /// Compare `def_mid_digest` against challenger's expectation at `mid` and pick branch.
  fn decide_branch(&self, mid: usize, def_mid_digest: &Digest64) -> (BisectBranch, Digest64);
}

/// Trace-backed defender using a [`SingleLayerZkProver`] (honest if `trace` is honest,
/// or dishonest if `trace` was tampered).
pub struct TraceDefender<'a, P: SingleLayerZkProver> {
  pub trace: &'a ExecutionTrace,
  pub prover: &'a P,
  /// Optional forged proof override for negative-control testing (dishonest defender
  /// attempting to submit a bogus proof for a corrupted layer).
  pub forged_proof_fallback: Option<SingleLayerProof>,
}

impl<P: SingleLayerZkProver> BisectDefender for TraceDefender<'_, P> {
  fn reveal_midpoint(&self, mid: usize) -> Option<(Digest64, LayerOpening)> {
    let digest = *self.trace.boundaries.get(mid)?;
    let opening = open_layer(&self.trace.boundaries, mid)?;
    Some((digest, opening))
  }

  fn settle_layer(
    &self,
    receipt: &IxInferenceReceipt,
    isolated: &BisectState,
  ) -> Option<(LayerOpening, LayerOpening, LayerOpening, LayerOpening, SingleLayerProof)> {
    let l = receipt.num_layers as usize;
    let op0 = open_layer(&self.trace.boundaries, 0)?;
    let op_l = open_layer(&self.trace.boundaries, l)?;
    let op_lo = open_layer(&self.trace.boundaries, isolated.lo)?;
    let op_hi = open_layer(&self.trace.boundaries, isolated.lo + 1)?;
    let stmt = SingleLayerStatement {
      model_commit_id: receipt.model_commit_id,
      config_hash: receipt.config_hash,
      layer_idx: isolated.lo,
      input_digest: isolated.lo_digest,
      output_digest: isolated.hi_def_digest,
    };
    let proof = self
      .prover
      .prove_layer(
        &stmt,
        self.trace.activations.get(isolated.lo)?,
        self.trace.activations.get(isolated.lo + 1)?,
      )
      .or_else(|| self.forged_proof_fallback.clone())?;
    Some((op0, op_l, op_lo, op_hi, proof))
  }
}

/// Malicious defender that tampers with a sibling digest inside its Merkle opening on a target round.
pub struct BadOpeningDefender<'a, P: SingleLayerZkProver> {
  pub inner: TraceDefender<'a, P>,
  pub corrupt_mid_round: usize,
}

impl<P: SingleLayerZkProver> BisectDefender for BadOpeningDefender<'_, P> {
  fn reveal_midpoint(&self, mid: usize) -> Option<(Digest64, LayerOpening)> {
    let (d, mut op) = self.inner.reveal_midpoint(mid)?;
    if mid == self.corrupt_mid_round
      && let Some(first_sib) = op.siblings.first_mut()
    {
      first_sib[0] ^= 0x01;
    }
    Some((d, op))
  }

  fn settle_layer(
    &self,
    receipt: &IxInferenceReceipt,
    isolated: &BisectState,
  ) -> Option<(LayerOpening, LayerOpening, LayerOpening, LayerOpening, SingleLayerProof)> {
    self.inner.settle_layer(receipt, isolated)
  }
}

/// Honest challenger holding a reference deterministic execution trace.
pub struct HonestChallenger<'a> {
  pub reference_trace: &'a ExecutionTrace,
}

impl BisectChallenger for HonestChallenger<'_> {
  fn decide_branch(&self, mid: usize, def_mid_digest: &Digest64) -> (BisectBranch, Digest64) {
    let expected = self.reference_trace.boundaries[mid];
    if *def_mid_digest == expected {
      (BisectBranch::GoRight, expected)
    } else {
      (BisectBranch::GoLeft, expected)
    }
  }
}

/// Adversarial challenger that ignores true layer values and picks arbitrary branches.
pub struct AdversarialChallenger {
  pub prefer_left_mask: u64,
}

impl BisectChallenger for AdversarialChallenger {
  fn decide_branch(&self, mid: usize, _def_mid_digest: &Digest64) -> (BisectBranch, Digest64) {
    let bit = (self.prefer_left_mask >> (mid % 64)) & 1;
    let branch = if bit == 1 {
      BisectBranch::GoLeft
    } else {
      BisectBranch::GoRight
    };
    (branch, [0xAA; 64])
  }
}

/// Execute a full `Ix-Bisect` interactive dispute and settle the isolated layer with `zk_verifier`.
pub fn run_interactive_dispute<D: BisectDefender, C: BisectChallenger, V: SingleLayerZkVerifier>(
  receipt: &IxInferenceReceipt,
  chal_output_digest: Digest64,
  defender: &D,
  challenger: &C,
  zk_verifier: &V,
) -> DisputeTranscript {
  let t0 = Instant::now();
  let mut rounds = Vec::new();

  if let Err(err) = receipt.validate().and_then(|()| admit_receipt(VerifierContext::BisectDispute, receipt)) {
    return DisputeTranscript {
      verdict: DisputeVerdict::ChallengerWins {
        isolated_layer: None,
        rounds: 0,
        reason: DisputeRejectReason::ReceiptRejected(err),
      },
      rounds,
      isolated_state: None,
      bisection_duration: Duration::ZERO,
      settlement_duration: Duration::ZERO,
      total_duration: t0.elapsed(),
    };
  }

  let num_layers = receipt.num_layers as usize;
  if num_layers == 0 || receipt.output_hash == chal_output_digest {
    return DisputeTranscript {
      verdict: DisputeVerdict::ChallengerWins {
        isolated_layer: None,
        rounds: 0,
        reason: DisputeRejectReason::InvalidInitialDispute,
      },
      rounds,
      isolated_state: None,
      bisection_duration: Duration::ZERO,
      settlement_duration: Duration::ZERO,
      total_duration: t0.elapsed(),
    };
  }

  let total_leaves = num_layers + 1;
  let max_rounds = log2_ceil(num_layers);
  let mut state = BisectState::initial(
    num_layers,
    receipt.input_hash,
    receipt.output_hash,
    chal_output_digest,
  );

  let t_bisect = Instant::now();
  while state.hi - state.lo > 1 {
    debug_assert!(state.round < max_rounds);
    let mid = state.midpoint();
    let Some((def_mid, opening)) = defender.reveal_midpoint(mid) else {
      let bd = t_bisect.elapsed();
      return DisputeTranscript {
        verdict: DisputeVerdict::ChallengerWins {
          isolated_layer: None,
          rounds: state.round,
          reason: DisputeRejectReason::DefenderTimeoutAtMidpoint {
            round: state.round,
            mid,
          },
        },
        rounds,
        isolated_state: None,
        bisection_duration: bd,
        settlement_duration: Duration::ZERO,
        total_duration: t0.elapsed(),
      };
    };

    if opening.leaf_idx != mid {
      let bd = t_bisect.elapsed();
      return DisputeTranscript {
        verdict: DisputeVerdict::ChallengerWins {
          isolated_layer: None,
          rounds: state.round,
          reason: DisputeRejectReason::InvalidMidpointOpening {
            round: state.round,
            mid,
            error: LayerMerkleError::LeafIndexOutOfBounds {
              leaf_idx: opening.leaf_idx,
              total_leaves,
            },
          },
        },
        rounds,
        isolated_state: None,
        bisection_duration: bd,
        settlement_duration: Duration::ZERO,
        total_duration: t0.elapsed(),
      };
    }

    if let Err(error) =
      verify_layer_opening(&receipt.layer_merkle_root, total_leaves, &def_mid, &opening)
    {
      let bd = t_bisect.elapsed();
      return DisputeTranscript {
        verdict: DisputeVerdict::ChallengerWins {
          isolated_layer: None,
          rounds: state.round,
          reason: DisputeRejectReason::InvalidMidpointOpening {
            round: state.round,
            mid,
            error,
          },
        },
        rounds,
        isolated_state: None,
        bisection_duration: bd,
        settlement_duration: Duration::ZERO,
        total_duration: t0.elapsed(),
      };
    }

    let (branch, chal_mid) = challenger.decide_branch(mid, &def_mid);
    rounds.push(BisectRoundLog {
      round: state.round,
      lo: state.lo,
      hi: state.hi,
      mid,
      revealed_digest: def_mid,
      opening_sibling_count: opening.siblings.len(),
      branch,
    });

    match branch {
      BisectBranch::GoLeft => {
        state.hi = mid;
        state.hi_def_digest = def_mid;
        state.hi_chal_digest = chal_mid;
      }
      BisectBranch::GoRight => {
        state.lo = mid;
        state.lo_digest = def_mid;
      }
    }
    state.round += 1;
  }
  let bisection_duration = t_bisect.elapsed();

  let t_settle = Instant::now();
  let isolated_layer = state.lo;
  let Some((op0, op_l, op_lo, op_hi, proof)) = defender.settle_layer(receipt, &state) else {
    let sd = t_settle.elapsed();
    return DisputeTranscript {
      verdict: DisputeVerdict::ChallengerWins {
        isolated_layer: Some(isolated_layer),
        rounds: state.round,
        reason: DisputeRejectReason::MissingSingleLayerProof {
          layer_idx: isolated_layer,
        },
      },
      rounds,
      isolated_state: Some(state),
      bisection_duration,
      settlement_duration: sd,
      total_duration: t0.elapsed(),
    };
  };

  let openings_ok = op0.leaf_idx == 0
    && op_l.leaf_idx == num_layers
    && op_lo.leaf_idx == isolated_layer
    && op_hi.leaf_idx == isolated_layer + 1
    && verify_layer_opening(&receipt.layer_merkle_root, total_leaves, &receipt.input_hash, &op0).is_ok()
    && verify_layer_opening(&receipt.layer_merkle_root, total_leaves, &receipt.output_hash, &op_l).is_ok()
    && verify_layer_opening(&receipt.layer_merkle_root, total_leaves, &state.lo_digest, &op_lo).is_ok()
    && verify_layer_opening(&receipt.layer_merkle_root, total_leaves, &state.hi_def_digest, &op_hi).is_ok();

  if !openings_ok {
    let sd = t_settle.elapsed();
    return DisputeTranscript {
      verdict: DisputeVerdict::ChallengerWins {
        isolated_layer: Some(isolated_layer),
        rounds: state.round,
        reason: DisputeRejectReason::InvalidSettlementOpening,
      },
      rounds,
      isolated_state: Some(state),
      bisection_duration,
      settlement_duration: sd,
      total_duration: t0.elapsed(),
    };
  }

  let stmt = SingleLayerStatement {
    model_commit_id: receipt.model_commit_id,
    config_hash: receipt.config_hash,
    layer_idx: isolated_layer,
    input_digest: state.lo_digest,
    output_digest: state.hi_def_digest,
  };
  let verified = zk_verifier.verify_layer(&stmt, &proof);
  let settlement_duration = t_settle.elapsed();

  let verdict = if verified {
    DisputeVerdict::DefenderWins {
      isolated_layer,
      rounds: state.round,
    }
  } else {
    DisputeVerdict::ChallengerWins {
      isolated_layer: Some(isolated_layer),
      rounds: state.round,
      reason: DisputeRejectReason::SingleLayerZkProofRejected {
        layer_idx: isolated_layer,
      },
    }
  };

  DisputeTranscript {
    verdict,
    rounds,
    isolated_state: Some(state),
    bisection_duration,
    settlement_duration,
    total_duration: t0.elapsed(),
  }
}
