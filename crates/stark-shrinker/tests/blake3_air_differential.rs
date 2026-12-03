//! Differential, horizontal-packing, tamper, and end-to-end STARK tests for
//! the native 16-row/compression `Blake3Air` chip in `stark-shrinker`.
//!
//! Verifies:
//! 1. Unmerged `Blake3Air`, merged `[Comp, Blake3Air, UnifiedTable]`, and
//!    horizontally packed 1-circuit `Blake3Air` satisfy every constraint (with
//!    cyclic `RowOffset::Next` wrap-around) and achieve an exact zero LogUp
//!    ledger across `align_arity` `1..=3`, matching `Compact` (`B3_All`) and
//!    the official `blake3` crate on all `Blake3Domain` variants and block/tree
//!    boundaries (`0..=2049` bytes);
//! 2. Single-cell mutations on active rows of the horizontally packed 1-circuit
//!    `Blake3Air` trace are rejected (nonzero constraint or nonempty ledger);
//! 3. End-to-end `prove_plonkish_circuit`, independent
//!    `PlonkishCircuitVerifier::derive`, and `verify_report` pass in both `v6`
//!    (`--stark-128`) and `v6-zk` (`--stark-128-zk`) with `num_circuits == 1`
//!    and reject tampered claims.

use std::collections::BTreeMap;

use ix_proof_compression::fri::{
  Blake3Domain, ByteGadgets, ByteValue, DEFAULT_FIELD_RETRIES, Envelope,
  ImplementationOptions, ProofEnvelope, ProofProfile, Statement, StatementSlot,
  VerifierKey, VerifierLimits, VerifierPlan, blake3_domain,
};
use multi_stark::{
  blake3_air::MAIN_WIDTH as BLAKE3_AIR_MAIN_WIDTH,
  expr::{Expr, RowOffset, Source},
  p3_adapter::fri_batching::FriBatching,
  p3_field::{PrimeCharacteristicRing, PrimeField64},
  p3_matrix::{Matrix, dense::RowMajorMatrix},
  plonkish::{Assignment, Circuit, CircuitBuilder},
  system::{CircuitInputs, System, SystemWitness},
  types::{CommitmentParameters, FriParameters, GoldilocksBlake3V6Config, Val},
};
use stark_shrinker::{
  OuterFriParams, PlonkishCircuitVerifier, PlonkishEnvelope, PlonkishOptions,
  circuit_merge::MergedLayout, envelope::ShrinkMode, hash_publics,
  prove_plonkish_circuit,
};

const NS: u8 = 107;

fn ev(
  e: &Expr<Val>,
  main_cur: &[Val],
  main_next: &[Val],
  fixed_cur: &[Val],
  fixed_next: &[Val],
) -> Val {
  match e {
    Expr::Const(c) => *c,
    Expr::Var(c) => {
      let idx = c.index as usize;
      match (c.source, c.offset) {
        (Source::Main, RowOffset::Current) => main_cur[idx],
        (Source::Main, RowOffset::Next) => main_next[idx],
        (Source::Preprocessed, RowOffset::Current) => fixed_cur[idx],
        (Source::Preprocessed, RowOffset::Next) => fixed_next[idx],
        (Source::Stage2, _) => panic!("stage-2 variable"),
      }
    },
    Expr::Add(a, b) => {
      ev(a, main_cur, main_next, fixed_cur, fixed_next)
        + ev(b, main_cur, main_next, fixed_cur, fixed_next)
    },
    Expr::Sub(a, b) => {
      ev(a, main_cur, main_next, fixed_cur, fixed_next)
        - ev(b, main_cur, main_next, fixed_cur, fixed_next)
    },
    Expr::Mul(a, b) => {
      ev(a, main_cur, main_next, fixed_cur, fixed_next)
        * ev(b, main_cur, main_next, fixed_cur, fixed_next)
    },
    Expr::Neg(a) => -ev(a, main_cur, main_next, fixed_cur, fixed_next),
    other => panic!("unsupported expression {other:?}"),
  }
}

type Tuple = Vec<u64>;

fn trim(mut t: Tuple) -> Tuple {
  while t.last() == Some(&0) {
    t.pop();
  }
  t
}

fn add(ledger: &mut BTreeMap<Tuple, Val>, t: Tuple, mult: Val) {
  if mult == Val::ZERO {
    return;
  }
  *ledger.entry(t).or_insert(Val::ZERO) += mult;
}

/// Evaluate all constraints (with cyclic `RowOffset::Next`) and the global
/// LogUp ledger (plus external claims), returning `(violated_rows, residual_tuples)`.
fn check_global_relations(
  defs: &[CircuitInputs<Val>],
  traces: &[RowMajorMatrix<Val>],
  claims: &[Vec<Val>],
) -> (usize, usize) {
  assert_eq!(defs.len(), traces.len());
  let mut bad_rows = 0usize;
  let mut ledger = BTreeMap::new();
  for claim in claims {
    let t = trim(claim.iter().map(|v| v.as_canonical_u64()).collect());
    add(&mut ledger, t, Val::ONE);
  }
  for (def, tr) in defs.iter().zip(traces) {
    let prep = def.preprocessed.as_ref().expect("preprocessed");
    let h = tr.height();
    assert_eq!(h, prep.height());
    assert_eq!(tr.width(), def.main_width);
    let mw = tr.width();
    let pw = prep.width();
    for r in 0..h {
      let next = (r + 1) % h;
      let m_cur = &tr.values[r * mw..(r + 1) * mw];
      let m_next = &tr.values[next * mw..(next + 1) * mw];
      let p_cur = &prep.values[r * pw..(r + 1) * pw];
      let p_next = &prep.values[next * pw..(next + 1) * pw];
      if def
        .constraints
        .iter()
        .any(|c| ev(c, m_cur, m_next, p_cur, p_next) != Val::ZERO)
      {
        bad_rows += 1;
      }
      for lk in &def.lookups {
        let mult = ev(&lk.multiplicity, m_cur, m_next, p_cur, p_next);
        if mult == Val::ZERO {
          continue;
        }
        let args: Vec<u64> = lk
          .args
          .iter()
          .map(|a| ev(a, m_cur, m_next, p_cur, p_next).as_canonical_u64())
          .collect();
        add(&mut ledger, trim(args), mult);
      }
    }
  }
  let residual = ledger.values().filter(|&&v| v != Val::ZERO).count();
  (bad_rows, residual)
}

/// Build a Plonkish test circuit exercising all BLAKE3 domains, lengths across
/// chunk/block/tree boundaries, and chained hash outputs.
fn build_blake3_fixture(
  use_air: bool,
  lengths: &[usize],
) -> (Circuit<Val>, Vec<(Blake3Domain, Vec<ByteValue>)>) {
  let domains = [
    Blake3Domain::Plain,
    Blake3Domain::MerkleLeaf,
    Blake3Domain::MerkleCompress,
    Blake3Domain::TranscriptSingle,
    Blake3Domain::TranscriptBatch,
    Blake3Domain::ZkMerkleLeaf,
    Blake3Domain::ZkMerkleCompress,
  ];
  let mut b = CircuitBuilder::<Val>::new();
  if use_air {
    b.enable_blake3_air();
  } else {
    b.enable_compact_blake3();
  }
  let bytes = ByteGadgets::new(&mut b);
  let mut calls = Vec::with_capacity(lengths.len());
  let mut prev_digest: Option<[ByteValue; 32]> = None;

  for (idx, &len) in lengths.iter().enumerate() {
    let domain = domains[idx % domains.len()];
    let input: Vec<ByteValue> =
      (0..len).map(|i| bytes.input(&mut b, &format!("c{idx}_b{i}"))).collect();
    let digest = blake3_domain(&mut b, &bytes, domain, &input);
    for byte in digest {
      b.expose_public(byte.value());
    }
    if let Some(prev) = prev_digest {
      // Also chain two digests through a 64-byte Merkle internal node.
      let mut pair = Vec::with_capacity(64);
      pair.extend_from_slice(&prev);
      pair.extend_from_slice(&digest);
      let node =
        blake3_domain(&mut b, &bytes, Blake3Domain::MerkleCompress, &pair);
      for byte in node {
        b.expose_public(byte.value());
      }
    }
    prev_digest = Some(digest);
    calls.push((domain, input));
  }
  (b.finish(), calls)
}

fn assign_fixture(
  circuit: &Circuit<Val>,
  calls: &[(Blake3Domain, Vec<ByteValue>)],
  seed: u8,
) -> (Assignment<Val>, Vec<Val>) {
  let mut w = circuit.witness();
  let mut expected = Vec::new();
  let mut prev_digest: Option<[u8; 32]> = None;
  for (idx, (domain, input)) in calls.iter().enumerate() {
    let msg: Vec<u8> = (0..input.len())
      .map(|i| {
        u8::try_from((i * 29 + idx * 7 + usize::from(seed)) % 256).unwrap()
      })
      .collect();
    for (wire, &byte) in input.iter().zip(&msg) {
      w.set(wire.value(), Val::from_u8(byte)).unwrap();
    }
    let digest = domain.hash_bytes(&msg);
    let official = match domain.context() {
      None => *blake3::hash(&msg).as_bytes(),
      Some(ctx) => blake3::derive_key(ctx, &msg),
    };
    assert_eq!(digest, official);
    expected.extend(digest.map(Val::from_u8));
    if let Some(prev) = prev_digest {
      let mut pair = [0u8; 64];
      pair[..32].copy_from_slice(&prev);
      pair[32..].copy_from_slice(&digest);
      let node = Blake3Domain::MerkleCompress.hash_bytes(&pair);
      expected.extend(node.map(Val::from_u8));
    }
    prev_digest = Some(digest);
  }
  let assignment = w.generate().unwrap();
  assert_eq!(assignment.public_values(), expected);
  (assignment, expected)
}

#[test]
fn blake3_air_merge_and_horizontal_pack_differential_and_tamper() {
  let lengths = [0usize, 1, 3, 63, 64, 65, 1024, 1025, 2049];
  let (air_circuit, air_calls) = build_blake3_fixture(true, &lengths);
  let (compact_circuit, compact_calls) = build_blake3_fixture(false, &lengths);

  let (air_assignment, air_publics) =
    assign_fixture(&air_circuit, &air_calls, 17);
  let (compact_assignment, compact_publics) =
    assign_fixture(&compact_circuit, &compact_calls, 17);
  assert_eq!(air_publics, compact_publics);

  let max_h = 1usize << 20;
  let compiled_air = air_circuit
    .lower_to_multi_stark_sharded(Val::from_u8(NS), max_h)
    .unwrap()
    .merge_table_traces(max_h)
    .unwrap();
  let compiled_compact = compact_circuit
    .lower_to_multi_stark_sharded(Val::from_u8(NS), max_h)
    .unwrap()
    .merge_table_traces(max_h)
    .unwrap();

  let air_claims = compiled_air.claims(&air_publics).unwrap();
  let compact_claims = compiled_compact.claims(&compact_publics).unwrap();
  // Comp + UnifiedTable merged traces must satisfy all relations for both.
  let raw_air_defs = compiled_air.circuit_inputs();
  let raw_air_traces = compiled_air.traces(&air_assignment).unwrap();
  assert_eq!(
    check_global_relations(&raw_air_defs, &raw_air_traces, &air_claims),
    (0, 0),
    "unmerged Blake3Air must satisfy all relations"
  );

  // Also check Compact B3_All baseline height vs Blake3Air height.
  let (_, compact_layout) = MergedLayout::try_merge(
    &compiled_compact,
    compiled_compact.circuit_inputs(),
    NS,
    max_h,
    1,
    false,
  )
  .unwrap();
  let compact_traces = compact_layout
    .build_traces(&compiled_compact, &compact_assignment)
    .unwrap();
  assert!(!compact_traces.is_empty());
  assert!(!compact_claims.is_empty());

  // Check every align_arity in 1..=3 with and without horizontal packing!
  for align_arity in 1..=3 {
    for pack in [false, true] {
      let (defs, layout) = MergedLayout::try_merge(
        &compiled_air,
        compiled_air.circuit_inputs(),
        NS,
        max_h,
        align_arity,
        pack,
      )
      .unwrap();
      assert!(layout.is_merged());
      assert!(layout.is_blake3_air());
      assert!(
        layout.b3_height() < compact_layout.b3_height(),
        "Blake3Air height {} should be strictly smaller than B3_All height {}",
        layout.b3_height(),
        compact_layout.b3_height(),
      );
      if pack {
        assert_eq!(
          defs.len(),
          1,
          "horizontally packed system must have 1 circuit"
        );
      } else {
        assert_eq!(defs.len(), compiled_air.main_heights().len() + 2);
      }
      let traces = layout.build_traces(&compiled_air, &air_assignment).unwrap();
      assert_eq!(
        check_global_relations(&defs, &traces, &air_claims),
        (0, 0),
        "merged Blake3Air (align_arity={align_arity}, pack={pack}) failed"
      );

      // Single-cell tamper check on the horizontally packed 1-circuit trace.
      if pack && align_arity == 3 {
        let comp_width: usize =
          compiled_air.main_heights().len() * compiled_air.main_width();
        let air_col_offset = comp_width;
        let packed_w = traces[0].width();
        assert_eq!(packed_w, comp_width + BLAKE3_AIR_MAIN_WIDTH + 1);
        for &(row, local_col) in &[
          (0usize, 0usize), // state word 0 on row 0
          (0, 64),          // msg word 0 on row 0
          (0, 80),          // G-lane a0 on row 0
          (1, 16),          // diagonal half-round state on row 1
          (14, 80),         // finalize output on row 14
          (15, 208),        // obuf[0] on row 15
          (15, 220),        // output bridge byte on row 15
          (16, 216),        // input bridge byte on comp 1 row 0
        ] {
          let mut bad = traces.clone();
          bad[0].values[row * packed_w + air_col_offset + local_col] +=
            Val::ONE;
          let (bad_rows, residual) =
            check_global_relations(&defs, &bad, &air_claims);
          assert!(
            bad_rows > 0 || residual > 0,
            "packed Blake3Air mutation at row={row}, local_col={local_col} was not caught"
          );
        }
      }
    }
  }
}

#[test]
fn blake3_air_1circuit_v6_and_v6_zk_end_to_end_prove_verify() {
  let lengths = [0usize, 1, 64, 65];
  let (circuit, calls) = build_blake3_fixture(true, &lengths);
  let (_, publics) = assign_fixture(&circuit, &calls, 41);
  drop(circuit);
  let inner_vk_digest = [0x5au8; 32];
  let claim_digest = hash_publics(&publics);

  let params = OuterFriParams {
    log_blowup: 3,
    num_queries: 75,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 20,
    cap_height: 0,
    max_log_arity: 3,
    log_final_poly_len: 8,
  };
  let opts = PlonkishOptions::blake3_air();

  for mode in [ShrinkMode::Stark128, ShrinkMode::Stark128Zk] {
    let (derive_circuit, _) = build_blake3_fixture(true, &lengths);
    let verifier =
      PlonkishCircuitVerifier::derive(derive_circuit, mode, params, opts, 1)
        .unwrap();
    assert_eq!(verifier.num_outer_circuits(), 1);

    let (prove_circuit, prove_calls) = build_blake3_fixture(true, &lengths);
    let (prove_assign, _) = assign_fixture(&prove_circuit, &prove_calls, 41);
    let (out, _) = prove_plonkish_circuit(
      prove_circuit,
      prove_assign,
      inner_vk_digest,
      claim_digest,
      mode,
      params,
      opts,
      1,
      None,
    )
    .unwrap();
    assert_eq!(out.vk_digest, *verifier.vk_digest());
    assert_eq!(out.trace_dimensions.len(), 1);
    assert_eq!(out.report.header.mode, mode);
    assert_eq!(out.report.outer_circuits, 1);

    let rep = verifier
      .verify_report(
        &out.envelope_bytes,
        &publics,
        &inner_vk_digest,
        &claim_digest,
      )
      .unwrap();
    assert_eq!(rep.header.mode, mode);

    // Tampered public digest must be rejected fail-closed.
    let mut bad_publics = publics.clone();
    bad_publics[0] += Val::ONE;
    let bad_claim_digest = hash_publics(&bad_publics);
    let mut reheadered =
      PlonkishEnvelope::from_bytes(&out.envelope_bytes).unwrap();
    reheadered.header.claim_digest = bad_claim_digest;
    assert!(
      verifier
        .verify(
          &reheadered.to_bytes().unwrap(),
          &bad_publics,
          &inner_vk_digest,
          &bad_claim_digest,
        )
        .is_err()
    );
  }
}

#[test]
fn blake3_air_verifier_plan_multi_arity_mla3_lfp8_roundtrip() {
  // Build a height-2^11 inner circuit (`log_degree = 11 > lfp = 8`) and prove
  // it under `lb = 2, q = 135, mla = 3, lfp = 8` (passes 128b security floor
  // with 0 PoW bits and exercises an 8-ary FRI fold `2^13 -> 2^10`).
  let mut b = CircuitBuilder::<Val>::new();
  let x = b.public_input("x");
  let mut acc = x;
  for _ in 0..1024 {
    acc = b.mul(acc, x);
  }
  b.expose_public(acc);
  let inner = b.finish().lower_to_multi_stark(Val::from_u8(99)).unwrap();
  let mut iw = inner.witness();
  iw.set(x, Val::from_u64(7)).unwrap();
  let inner_assign = iw.generate().unwrap();
  let inner_traces = inner.traces(&inner_assign).unwrap();
  let claims = inner.claims(inner_assign.public_values()).unwrap();

  let cfg = GoldilocksBlake3V6Config::with_device(
    CommitmentParameters { log_blowup: 2, cap_height: 0 },
    FriParameters {
      log_final_poly_len: 8,
      max_log_arity: 3,
      num_queries: 135,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
    },
    FriBatching::Tensor,
    None,
  );
  let (sys, key) = System::new(cfg, inner.circuit_inputs());
  let claim_refs: Vec<&[Val]> = claims.iter().map(Vec::as_slice).collect();
  let inner_proof = sys.prove_multiple_claims(
    &key,
    &claim_refs,
    SystemWitness::from_stage_1(inner_traces, &sys),
  );
  sys.verify_multiple_claims(&claim_refs, &inner_proof).unwrap();

  let vk = VerifierKey::new(sys);
  let profile = ProofProfile {
    envelope: Envelope::Ordinary,
    active: vec![true; vk.system().circuits.len()],
    log_degrees: vk
      .system()
      .circuits
      .iter()
      .map(|c| u8::try_from(c.preprocessed_height.ilog2()).unwrap())
      .collect(),
    claim_lengths: claims.iter().map(Vec::len).collect(),
    message_lengths: vec![],
    max_field_retries: DEFAULT_FIELD_RETRIES,
  };
  let stmt_schema = Statement {
    claims: claims
      .iter()
      .map(|row| vec![StatementSlot::Public; row.len()])
      .collect(),
    messages: vec![],
  };
  let plan =
    VerifierPlan::validate(&vk, profile, VerifierLimits::default()).unwrap();
  assert_eq!(plan.shape().max_log_arity, 3);
  assert_eq!(plan.shape().log_final_poly_len, 8);
  assert_eq!(plan.shape().fri_log_arities, vec![3]);

  let (ver_circuit, ver_inputs) = plan
    .build_with_blake3_air(
      stmt_schema,
      ImplementationOptions { compact_blake3: true },
    )
    .unwrap();
  assert!(ver_circuit.is_blake3_air());

  let expanded = plan
    .expand_witness(ProofEnvelope::Ordinary {
      proof: &inner_proof,
      claims: &claims,
    })
    .unwrap();
  let mut w = ver_circuit.witness();
  ver_inputs
    .assign_statement(&mut w, &Statement { claims, messages: vec![] })
    .unwrap();
  expanded.assign_proof(&mut w, &ver_inputs).unwrap();
  let ver_assign = w.generate().unwrap();

  let max_h = 1usize << 20;
  let compiled = ver_circuit
    .lower_to_multi_stark_sharded(Val::from_u8(NS), max_h)
    .unwrap()
    .merge_table_traces(max_h)
    .unwrap();
  let (defs, layout) = MergedLayout::try_merge(
    &compiled,
    compiled.circuit_inputs(),
    NS,
    max_h,
    3,
    true,
  )
  .unwrap();
  assert!(layout.is_merged());
  assert!(layout.is_blake3_air());
  assert_eq!(defs.len(), 1);
  let traces = layout.build_traces(&compiled, &ver_assign).unwrap();
  let ver_claims = compiled.claims(ver_assign.public_values()).unwrap();
  assert_eq!(
    check_global_relations(&defs, &traces, &ver_claims),
    (0, 0),
    "horizontally packed Blake3Air verifier for mla=3, lfp=8 proof must satisfy all relations"
  );
}
