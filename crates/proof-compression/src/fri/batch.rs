//! Shared Protocol v6 (`F_p^3`) batch transcript and residual balance,
//! distinct from the ordinary-proof transcript. Compatibility helpers
//! specialize messages to constants; the validated plan uses the same
//! implementation with bound wires. Application policy belongs to the caller in
//! both cases.
use super::AlgebraicInputs;
use super::Blake3Challenger;
use super::Blake3Domain;
use super::ByteGadgets;
use super::CubicValue as E;
use super::ExpandedPcsWitness;
use super::FixedPcsShape;
use super::FixedVerifierInputs;
use super::PcsInputs;
use super::TranscriptCommitments;
use super::algebra::EXTENSION_DEGREE;
use super::algebra::constrain_algebraic_checks_with_residual;
use super::pcs::{constrain_pcs, constrain_pinning_point_ok};
use super::pcs_witness::expand_after_lookup;
use multi_stark::batch::BatchMessage;
use multi_stark::batch::BatchProof;
use multi_stark::config::ProofConfig;
use multi_stark::p3_adapter::fri_batching::FriBatching;
use multi_stark::p3_field::PrimeCharacteristicRing;
use multi_stark::plonkish::Circuit;
use multi_stark::plonkish::CircuitBuilder;
use multi_stark::plonkish::Value;
use multi_stark::system::{System, compute_vk_digest};
use multi_stark::types::ExtVal3;
use multi_stark::types::GoldilocksBlake3V6Config as Config;
use multi_stark::types::Val;
use p3_challenger::CanObserve;

pub fn build_single_batch_verifier(
  system: &System<Config>,
  shape: &FixedPcsShape,
  claim_lengths: &[usize],
  messages: &[BatchMessage<Config>],
) -> (Circuit<Val>, FixedVerifierInputs) {
  let mut b = CircuitBuilder::new();
  let claims = claim_lengths
    .iter()
    .enumerate()
    .map(|(i, &n)| {
      (0..n).map(|j| b.public_input(format!("claim[{i}][{j}]"))).collect()
    })
    .collect();
  let bytes = ByteGadgets::new(&mut b);
  let inputs = constrain_single_batch_verifier(
    &mut b, &bytes, system, shape, claims, messages,
  );
  (b.finish(), inputs)
}

/// All claims remain caller-owned wires. Every message is fixed into the
/// transcript and residual-balance constraints, never trusted witness advice.
pub fn constrain_single_batch_verifier(
  b: &mut CircuitBuilder<Val>,
  bytes: &ByteGadgets,
  system: &System<Config>,
  shape: &FixedPcsShape,
  claims: Vec<Vec<Value>>,
  messages: &[BatchMessage<Config>],
) -> FixedVerifierInputs {
  let messages: Vec<_> = messages
    .iter()
    .map(|m| super::plan::Message {
      args: m.args.iter().map(|&v| b.constant(v)).collect(),
      multiplicity: b.constant(m.multiplicity),
    })
    .collect();
  constrain_bound_batch_verifier(b, bytes, system, shape, claims, &messages)
}

pub(super) fn constrain_bound_batch_verifier(
  b: &mut CircuitBuilder<Val>,
  bytes: &ByteGadgets,
  system: &System<Config>,
  shape: &FixedPcsShape,
  claims: Vec<Vec<Value>>,
  messages: &[super::plan::Message<Value>],
) -> FixedVerifierInputs {
  constrain_bound_batch_queries(
    b,
    bytes,
    system,
    shape,
    claims,
    messages,
    0..system.config.fri_parameters().num_queries,
    true,
  )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn constrain_bound_batch_queries(
  b: &mut CircuitBuilder<Val>,
  bytes: &ByteGadgets,
  system: &System<Config>,
  shape: &FixedPcsShape,
  claims: Vec<Vec<Value>>,
  messages: &[super::plan::Message<Value>],
  queries: std::ops::Range<usize>,
  check_algebra: bool,
) -> FixedVerifierInputs {
  constrain_batch_queries(
    b,
    bytes,
    system,
    std::slice::from_ref(shape),
    vec![claims],
    messages,
    queries,
    check_algebra,
  )
  .remove(0)
}

/// Verify every shard under a shared preamble, then constrain the sum of
/// their residuals against the messages. Shapes and message policy must be
/// validated by the caller; statements are caller-owned wires.
pub fn constrain_batch_verifier(
  b: &mut CircuitBuilder<Val>,
  bytes: &ByteGadgets,
  system: &System<Config>,
  shapes: &[FixedPcsShape],
  claims: Vec<Vec<Vec<Value>>>,
  messages: &[super::plan::Message<Value>],
) -> Vec<FixedVerifierInputs> {
  constrain_batch_queries(
    b,
    bytes,
    system,
    shapes,
    claims,
    messages,
    0..system.config.fri_parameters().num_queries,
    true,
  )
}

#[allow(clippy::too_many_arguments)]
fn constrain_batch_queries(
  b: &mut CircuitBuilder<Val>,
  bytes: &ByteGadgets,
  system: &System<Config>,
  shapes: &[FixedPcsShape],
  claims: Vec<Vec<Vec<Value>>>,
  messages: &[super::plan::Message<Value>],
  queries: std::ops::Range<usize>,
  check_algebra: bool,
) -> Vec<FixedVerifierInputs> {
  assert!(!shapes.is_empty());
  assert_eq!(shapes.len(), claims.len());
  let shapes: Vec<_> = shapes
    .iter()
    .map(|shape| {
      let mut checked =
        FixedPcsShape::from_profile(system, &shape.active, &shape.log_degrees);
      checked.max_field_retries = shape.max_field_retries;
      checked
    })
    .collect();
  // A shared challenger has one retry policy across the whole batch.
  assert!(
    shapes.iter().all(|s| s.max_field_retries == shapes[0].max_field_retries)
  );
  let algebra: Vec<_> = shapes
    .iter()
    .zip(claims)
    .map(|(shape, claims)| {
      let circuits: Vec<_> = system
        .circuits
        .iter()
        .zip(&shape.active)
        .filter_map(|(c, &active)| active.then_some(c))
        .collect();
      AlgebraicInputs::with_claims(b, &circuits, claims)
    })
    .collect();
  let commitments: Vec<_> =
    shapes.iter().map(|_| TranscriptCommitments::allocate(b, bytes)).collect();
  let pinned_per_shard: Vec<Vec<Vec<E>>> = if system.config.stage_1_pinning() {
    shapes
      .iter()
      .enumerate()
      .map(|(shard, shape)| {
        shape
          .active
          .iter()
          .enumerate()
          .filter_map(|(ci, &is_active)| is_active.then_some(ci))
          .enumerate()
          .map(|(pos, ci)| {
            (0..system.pinned_width(ci))
              .map(|col| {
                E::input(b, &format!("shard[{shard}].pinned[{pos}][{col}]"))
              })
              .collect()
          })
          .collect()
      })
      .collect()
  } else {
    vec![Vec::new(); shapes.len()]
  };
  let mut ch = Blake3Challenger::with_domain_and_retry_limit(
    b,
    bytes,
    Blake3Domain::TranscriptBatch,
    system.config.challenger_seed(),
    shapes[0].max_field_retries,
  );
  ch.observe_v6_system_shape(b, bytes, system);
  if let Some(commit) = &system.preprocessed_commit {
    assert_eq!(commit.roots().len(), 1);
    ch.observe_bytes(&commit.roots()[0].map(|v| bytes.constant(b, v)));
  }
  ch.observe_constant(b, bytes, shapes.len());
  for ((shape, algebra), commitments) in
    shapes.iter().zip(&algebra).zip(&commitments)
  {
    for &active in &shape.active {
      ch.observe_constant(b, bytes, usize::from(active));
    }
    ch.observe_bytes(&commitments.stage1);
    ch.observe_constant(b, bytes, shape.log_degrees.len());
    for &log in &shape.log_degrees {
      ch.observe_constant(b, bytes, usize::from(log));
    }
    ch.observe_constant(b, bytes, algebra.claims.len());
    for claim in &algebra.claims {
      ch.observe_constant(b, bytes, claim.len());
      for &value in claim {
        ch.observe_field(b, bytes, value);
      }
    }
  }
  ch.observe_constant(b, bytes, messages.len());
  for message in messages {
    ch.observe_constant(b, bytes, message.args.len());
    for &value in
      message.args.iter().chain(std::iter::once(&message.multiplicity))
    {
      ch.observe_field(b, bytes, value);
    }
  }
  let pin_point = if system.config.stage_1_pinning() {
    let z0 = ch.sample_extension(b, bytes);
    for shard_pins in &pinned_per_shard {
      for row in shard_pins {
        for &value in row {
          ch.observe_extension(b, bytes, value);
        }
      }
    }
    Some(z0)
  } else {
    None
  };
  let beta = ch.sample_extension(b, bytes);
  ch.observe_extension(b, bytes, beta);
  let gamma = ch.sample_extension(b, bytes);
  ch.observe_extension(b, bytes, gamma);
  let zero = E::constant(b, [Val::ZERO; EXTENSION_DEGREE]);
  let mut total = zero;
  if check_algebra {
    for message in messages {
      let mut fingerprint = zero;
      for &value in message.args.iter().rev() {
        fingerprint = fingerprint.mul(b, gamma);
        let arg = E::from_base(b, value);
        fingerprint = fingerprint.add(b, arg);
      }
      let term =
        beta.add(b, fingerprint).inverse(b).mul_base(b, message.multiplicity);
      total = total.add(b, term);
    }
  }
  let inputs = shapes
    .into_iter()
    .zip(algebra)
    .zip(commitments)
    .zip(pinned_per_shard)
    .enumerate()
    .map(|(index, (((shape, algebra), commitments), shard_pins))| {
      if let Some(z0) = pin_point {
        constrain_pinning_point_ok(b, z0, &shape.log_degrees, shape.log_blowup);
      }
      beta.assert_equal(b, algebra.challenges.beta);
      gamma.assert_equal(b, algebra.challenges.gamma);
      let mut shard_ch = ch.clone();
      shard_ch.observe_constant(b, bytes, index);
      shard_ch.observe_bytes(&commitments.stage2);
      for opening in &algebra.openings {
        shard_ch.observe_extension(b, bytes, opening.accumulator);
      }
      shard_ch
        .sample_extension(b, bytes)
        .assert_equal(b, algebra.challenges.alpha);
      shard_ch.observe_bytes(&commitments.quotient);
      shard_ch
        .sample_extension(b, bytes)
        .assert_equal(b, algebra.challenges.zeta);
      if check_algebra {
        let circuits: Vec<_> = system
          .circuits
          .iter()
          .zip(&shape.active)
          .filter_map(|(c, &active)| active.then_some(c))
          .collect();
        let residual = algebra
          .openings
          .last()
          .expect("nonempty active circuits")
          .accumulator;
        constrain_algebraic_checks_with_residual(
          b,
          &circuits,
          &shape.log_degrees,
          &algebra,
          residual,
        );
        total = total.add(b, residual);
      }
      let pcs = PcsInputs::allocate_queries(b, bytes, &shape, queries.clone());
      let query_bits = constrain_pcs(
        b,
        bytes,
        system,
        &shape,
        &algebra,
        &commitments,
        &pcs,
        pin_point.map(|z0| (z0, shard_pins.as_slice())),
        shard_ch,
      );
      FixedVerifierInputs {
        shape,
        algebra,
        commitments,
        pcs,
        pinned: shard_pins,
        query_bits,
      }
    })
    .collect();
  if check_algebra {
    total.assert_equal(b, zero);
  }
  inputs
}

/// Untrusted normalization. Native verification is not used as an oracle.
/// The circuit replays every challenge and constrains all openings and paths.
pub fn expand_single_batch_witness(
  system: &System<Config>,
  shape: &FixedPcsShape,
  batch: &BatchProof<Config>,
  messages: &[BatchMessage<Config>],
) -> Result<ExpandedPcsWitness, String> {
  if batch.preamble.headers.len() != 1 || batch.proofs.len() != 1 {
    return Err("expected exactly one batch shard".into());
  }
  if batch.preamble.messages.len() != messages.len()
    || batch
      .preamble
      .messages
      .iter()
      .zip(messages)
      .any(|(a, b)| a.args != b.args || a.multiplicity != b.multiplicity)
  {
    return Err("batch messages differ from the circuit profile".into());
  }
  Ok(
    expand_batch_witness(system, std::slice::from_ref(shape), batch)?.remove(0),
  )
}

/// Normalize all shards without pre-verifying them. Assignment and circuit
/// constraints, rather than native verification, authenticate the result.
pub fn expand_batch_witness(
  system: &System<Config>,
  shapes: &[FixedPcsShape],
  batch: &BatchProof<Config>,
) -> Result<Vec<ExpandedPcsWitness>, String> {
  if system.config.fri_batching() != FriBatching::Tensor {
    return Err("Protocol v6 verifier requires FriBatching::Tensor".into());
  }
  if system.vk_digest != compute_vk_digest::<Val, ExtVal3>(&system.circuits) {
    return Err("system vk_digest mismatch".into());
  }
  if shapes.is_empty()
    || shapes.len() != batch.proofs.len()
    || shapes.len() != batch.preamble.headers.len()
  {
    return Err("batch shard count differs from profile".into());
  }
  for ((shape, header), proof) in
    shapes.iter().zip(&batch.preamble.headers).zip(&batch.proofs)
  {
    if header.active != shape.active
      || header.log_degrees != shape.log_degrees
      || header.active != proof.active
      || header.log_degrees != proof.log_degrees
      || header.stage_1_trace != proof.commitments.stage_1_trace
    {
      return Err("batch header differs from proof or profile".into());
    }
  }
  let (challenger, pin_point, beta, gamma) =
    if system.config.stage_1_pinning() {
      if batch.pinned.len() != shapes.len() {
        return Err("batch pinned shard count differs from profile".into());
      }
      let (ch, z0, beta, gamma) =
        system.pinned_batch_challenger(&batch.preamble, &batch.pinned);
      (ch, Some(z0), beta, gamma)
    } else {
      if !batch.pinned.is_empty() {
        return Err("unexpected pinned values on unpinned system".into());
      }
      let (ch, beta, gamma) = system.batch_challenger(&batch.preamble);
      (ch, None, beta, gamma)
    };
  shapes
    .iter()
    .zip(&batch.preamble.headers)
    .zip(&batch.proofs)
    .enumerate()
    .map(|(index, ((shape, header), proof))| {
      let mut ch = challenger.clone();
      ch.observe(Val::from_usize(index));
      let claims: Vec<_> = header.claims.iter().map(Vec::as_slice).collect();
      let pin = pin_point.map(|z0| (z0, batch.pinned[index].as_slice()));
      expand_after_lookup(system, shape, proof, &claims, ch, beta, gamma, pin)
    })
    .collect()
}
