//! CLI driver for `ix-zkml-bisect`: cross-language KAT verification & E2E Xeon benchmarks.

use std::env;
use std::process;
use std::sync::Arc;
use std::time::Instant;

use ix_zkml_bisect::b2m16::IxVersion;
use ix_zkml_bisect::bisect::{
  AdversarialChallenger, DisputeVerdict, HonestChallenger, TraceDefender, run_interactive_dispute,
};
use ix_zkml_bisect::kat;
use ix_zkml_bisect::receipt::{COMPACT_RECEIPT_WIRE_SIZE, IxInferenceReceipt, VerificationTier};
use ix_zkml_bisect::slp::{
  SlpAsyncMiddleware, miss_probability_independent, miss_probability_without_replacement,
};
use ix_zkml_bisect::trace::DeterministicModel;
use ix_zkml_bisect::zk_hook::ReferenceSingleLayerZkHook;

fn run_bench() {
  println!("=== Ix 0.7 (Gauss) Track E: Ix-Bisect & Ix-SLP Benchmarks ===");
  println!("Compact IxInferenceReceipt wire size: {COMPACT_RECEIPT_WIRE_SIZE} B (< 595 B target)");

  let key = kat::kat_provider_key();

  // 1. 32-layer (Llama-3-8B depth) 5-round Ix-Bisect benchmark (dishonest + honest).
  for &(layers, dim, target_flip) in &[(32usize, 64usize, 17usize), (80usize, 64usize, 53usize)] {
    let model = Arc::new(DeterministicModel::new_deterministic(layers, dim, 0x0707_0707));
    let zk = ReferenceSingleLayerZkHook::new(Arc::clone(&model), [0x55; 32]);
    let input = model.embed_input(b"ix-bisect-xeon-benchmark-prompt");

    let t_honest = Instant::now();
    let honest_trace = model.execute_honest_trace(&input);
    let trace_us = t_honest.elapsed().as_micros();

    let bad_trace = model.execute_with_bit_flips(&input, &[(target_flip, 0, 0)]);
    let mut bad_receipt = IxInferenceReceipt {
      version: IxVersion::CURRENT,
      tier: VerificationTier::IxBisect,
      model_commit_id: model.model_commit_id,
      config_hash: model.config_hash,
      input_hash: bad_trace.input_hash(),
      output_hash: bad_trace.output_hash(),
      num_layers: u32::try_from(layers).expect("layers fits u32"),
      layer_merkle_root: bad_trace.layer_merkle_root,
      nonce: kat::kat_nonce(),
      sig: Vec::new(),
    };
    bad_receipt.sign_with_mac(&key).expect("sign bad");

    let defender = TraceDefender {
      trace: &bad_trace,
      prover: &zk,
      forged_proof_fallback: None,
    };
    let challenger = HonestChallenger {
      reference_trace: &honest_trace,
    };

    let iters = 200u32;
    let t_loop = Instant::now();
    let mut last_rounds = 0usize;
    let mut last_verdict = None;
    for _ in 0..iters {
      let tr = run_interactive_dispute(
        &bad_receipt,
        honest_trace.output_hash(),
        &defender,
        &challenger,
        &zk,
      );
      last_rounds = tr.rounds.len();
      last_verdict = Some(tr.verdict);
    }
    let avg_dispute_us = t_loop.elapsed().as_micros() / u128::from(iters);

    // Honest provider vs adversarial challenger.
    let mut honest_receipt = IxInferenceReceipt {
      version: IxVersion::CURRENT,
      tier: VerificationTier::IxBisect,
      model_commit_id: model.model_commit_id,
      config_hash: model.config_hash,
      input_hash: honest_trace.input_hash(),
      output_hash: honest_trace.output_hash(),
      num_layers: u32::try_from(layers).expect("layers fits u32"),
      layer_merkle_root: honest_trace.layer_merkle_root,
      nonce: kat::kat_nonce(),
      sig: Vec::new(),
    };
    honest_receipt.sign_with_mac(&key).expect("sign honest");
    let honest_def = TraceDefender {
      trace: &honest_trace,
      prover: &zk,
      forged_proof_fallback: None,
    };
    let adv_chal = AdversarialChallenger {
      prefer_left_mask: 0xAAAA_AAAA_AAAA_AAAA,
    };
    let mut fake_out = honest_trace.output_hash();
    fake_out[0] ^= 0xFF;
    let honest_tr =
      run_interactive_dispute(&honest_receipt, fake_out, &honest_def, &adv_chal, &zk);
    assert!(matches!(honest_tr.verdict, DisputeVerdict::DefenderWins { .. }));

    println!(
      "Ix-Bisect L={layers} (dim={dim}, flip@{target_flip}): trace+layerMerkle={trace_us} us | rounds={last_rounds} | avg_dispute={avg_dispute_us} us | verdict={:?}",
      last_verdict.expect("verdict")
    );
  }

  // 2. Ix-SLP async middleware hot-path vs background audit benchmark (32 layers, k=6).
  let model = Arc::new(DeterministicModel::new_deterministic(32, 64, 0x5190_0001));
  let zk = Arc::new(ReferenceSingleLayerZkHook::new(Arc::clone(&model), [0x88; 32]));
  let mut mw = SlpAsyncMiddleware::spawn(
    Arc::clone(&model),
    key,
    kat::kat_auditor_seed(),
    6,
    64,
    Arc::clone(&zk),
    Arc::clone(&zk),
  );
  let num_reqs = 50usize;
  let mut hot_total_us = 0u128;
  let t_all = Instant::now();
  for i in 0..num_reqs {
    let prompt = format!("slp-async-bench-request-{i}");
    let mut nonce = [0u8; 32];
    nonce[0..8].copy_from_slice(&(i as u64).to_le_bytes());
    let resp = mw.serve_request(prompt.as_bytes(), nonce, &[]).expect("serve");
    assert_eq!(resp.receipt_wire.len(), 428);
    hot_total_us += resp.hot_path_latency.as_micros();
  }
  let records = mw.shutdown_and_drain();
  let wall_us = t_all.elapsed().as_micros();
  let passed = records.iter().filter(|r| r.result.is_ok()).count();
  let avg_audit_us: u128 = records.iter().map(|r| r.audit_duration.as_micros()).sum::<u128>()
    / u128::try_from(records.len().max(1)).expect("len");
  println!(
    "Ix-SLP Async Middleware (L=32, k=6, N={num_reqs}): avg_hot_path={} us | avg_bg_audit={} us | total_wall={} us | passed={passed}/{num_reqs}",
    hot_total_us / (num_reqs as u128),
    avg_audit_us,
    wall_us,
  );
  println!(
    "Ix-SLP Prob Bounds (M=32, c=16, k=10): indep_miss={:.6e} | without_repl_miss={:.6e}",
    miss_probability_independent(32, 16, 10),
    miss_probability_without_replacement(32, 16, 10),
  );
}

fn main() {
  let args: Vec<String> = env::args().skip(1).collect();
  match args.first().map(String::as_str) {
    Some("kat-dump") => {
      println!("{}", kat::format_kat_dump());
    }
    Some("bench") | None => {
      run_bench();
    }
    Some(other) => {
      eprintln!("Usage: ix-zkml-bisect [kat-dump|bench]\nUnknown subcommand: {other}");
      process::exit(2);
    }
  }
}
