//! End-to-end fixed-`kind=0` `IxVM` VK vs dynamic-VK `MultiStark::ix_aggr`
//! roundtrip verifier, negative-control suite, and exact MultiSTARK v6 FFT/LDE
//! A/B benchmark (`ix-prover aggr-compare`).

use std::{
  path::{Path, PathBuf},
  time::Instant,
};

use aggregate_controller::{
  protocol::{ChildKind, allowed_blob, packed_digest, serialize_claims},
  streams::{self, IxvmVkMode, Keys, Streams, Transport},
};
use aiur::{
  Execution,
  field::FieldBackend,
  library::advice::AdviceBuilder,
  trace::stark::{Parameters, planning::Options},
};
use ixvm::fft::{FftSummary, giga, mega, pct, ratio_u128};
use multi_stark::{
  batch::ShardInput,
  expr::Expr,
  lookup::Lookup,
  p3_field::PrimeCharacteristicRing,
  p3_matrix::dense::RowMajorMatrix,
  system::{CircuitInputs, System as StarkSystem, SystemWitness},
  types::{GoldilocksBlake3V6Config, Val},
};
use record_pool::{RecordPool, RecordReservation};
use serde_json::{Value, json};

use crate::{
  Field,
  aggregate::{AGGR_ENTRY, AGGR_V7_MAGIC, IXVM_V7_MAGIC},
  codegen,
  protocol::atomic_json,
  system::{ProtocolParameters, System},
};

const USAGE: &str = "usage:\n  \
  ix-prover aggr-compare make-leaf OUT_DIR\n  \
  ix-prover aggr-compare FIXED_AGGR.ixa DYNAMIC_AGGR.ixa --vk IXVM.vk --proof LEAF.proof --claims LEAF.claims [--wrong-vk OTHER.vk --wrong-proof OTHER.proof --wrong-claims OTHER.claims] [--prove] [--max-ram-gb N] [--check-codegen] [--top N] [--report-out PATH]";

struct CompareConfig {
  fixed_aggr: PathBuf,
  dynamic_aggr: PathBuf,
  vk: PathBuf,
  proof: PathBuf,
  claims: PathBuf,
  wrong_vk: Option<PathBuf>,
  wrong_proof: Option<PathBuf>,
  wrong_claims: Option<PathBuf>,
  prove: bool,
  max_ram_bytes: u64,
  check_codegen: bool,
  top: usize,
  report_out: Option<PathBuf>,
}

struct ExecMetrics {
  vk_bytes: usize,
  circuits: usize,
  executor: &'static str,
  exec_ms: f64,
  instructions: u64,
  queries: usize,
  rom_cells: usize,
  fft: FftSummary,
}

struct ProveMetrics {
  prove_seconds: f64,
  trace_seconds: f64,
  shards: usize,
  proof_bytes: usize,
  raw_proof: Vec<u8>,
}

pub fn run(args: impl IntoIterator<Item = String>) -> Result<(), String> {
  let args: Vec<String> = args.into_iter().collect();
  if args.first().map(String::as_str) == Some("make-leaf") {
    if args.len() != 2 {
      return Err(USAGE.into());
    }
    return make_leaf(Path::new(&args[1]));
  }
  let cfg = parse_args(&args)?;
  run_compare(&cfg)
}

fn parse_args(args: &[String]) -> Result<CompareConfig, String> {
  if args.len() < 2 {
    return Err(USAGE.into());
  }
  let fixed_aggr = PathBuf::from(&args[0]);
  let dynamic_aggr = PathBuf::from(&args[1]);
  let mut vk = None;
  let mut proof = None;
  let mut claims = None;
  let mut wrong_vk = None;
  let mut wrong_proof = None;
  let mut wrong_claims = None;
  let mut prove = false;
  let mut max_ram_bytes = 8u64 << 30;
  let mut check_codegen = false;
  let mut top = 12usize;
  let mut report_out = None;

  let mut i = 2usize;
  let need = |flag: &str, idx: &mut usize| -> Result<String, String> {
    *idx += 1;
    args
      .get(*idx)
      .cloned()
      .ok_or_else(|| format!("missing argument for {flag}"))
  };
  while i < args.len() {
    match args[i].as_str() {
      "--vk" => vk = Some(PathBuf::from(need("--vk", &mut i)?)),
      "--proof" => proof = Some(PathBuf::from(need("--proof", &mut i)?)),
      "--claims" => claims = Some(PathBuf::from(need("--claims", &mut i)?)),
      "--wrong-vk" => {
        wrong_vk = Some(PathBuf::from(need("--wrong-vk", &mut i)?));
      },
      "--wrong-proof" => {
        wrong_proof = Some(PathBuf::from(need("--wrong-proof", &mut i)?));
      },
      "--wrong-claims" => {
        wrong_claims = Some(PathBuf::from(need("--wrong-claims", &mut i)?));
      },
      "--prove" => prove = true,
      "--max-ram-gb" => {
        let raw = need("--max-ram-gb", &mut i)?;
        let gb =
          raw.parse::<u64>().map_err(|e| format!("--max-ram-gb {raw}: {e}"))?;
        max_ram_bytes = gb
          .checked_shl(30)
          .ok_or_else(|| format!("--max-ram-gb {raw}: overflow"))?;
      },
      "--check-codegen" => check_codegen = true,
      "--top" => {
        let raw = need("--top", &mut i)?;
        top = raw.parse::<usize>().map_err(|e| format!("--top {raw}: {e}"))?;
      },
      "--report-out" => {
        report_out = Some(PathBuf::from(need("--report-out", &mut i)?));
      },
      other => return Err(format!("unknown argument {other}\n{USAGE}")),
    }
    i += 1;
  }

  Ok(CompareConfig {
    fixed_aggr,
    dynamic_aggr,
    vk: vk.ok_or_else(|| format!("missing --vk\n{USAGE}"))?,
    proof: proof.ok_or_else(|| format!("missing --proof\n{USAGE}"))?,
    claims: claims.ok_or_else(|| format!("missing --claims\n{USAGE}"))?,
    wrong_vk,
    wrong_proof,
    wrong_claims,
    prove,
    max_ram_bytes,
    check_codegen,
    top,
    report_out,
  })
}

/// Only for the v6 comparison tool and its historical fixture. The v7
/// verifier never accepts this eight-word format.
pub(crate) fn legacy_v6_digest(bytes: &[u8]) -> Vec<u64> {
  packed_digest(bytes)[..8].to_vec()
}

/// Generate a matched pair of real Protocol v6 (`Parameters::DEFAULT`) 10-word
/// `IxVM`-shaped leaf fixtures in `out_dir`:
/// - `ixvm.vk` / `leaf.proof` / `leaf.claims` (honest `kind = 0` VK)
/// - `wrong_ixvm.vk` / `wrong_leaf.proof` / `wrong_leaf.claims` (different
///   `kind = 0` VK proving the exact same 10-word claim, for negative control)
fn make_leaf(out_dir: &Path) -> Result<(), String> {
  std::fs::create_dir_all(out_dir).map_err(|e| e.to_string())?;
  let (cp, fp) = (Parameters::DEFAULT.commitment(), Parameters::DEFAULT.fri());

  let build = |prep_val: u64,
               subtract_one: bool|
   -> Result<(Vec<u8>, Vec<u8>, Vec<u8>), String> {
    let x = Expr::main(0);
    let y = Expr::main(1);
    let sel = Expr::main(2);
    let one = Expr::constant(Val::ONE);
    let mut message =
      vec![one.clone(), Expr::constant(Val::ZERO), x.clone(), y.clone()];
    message.resize(10, Expr::constant(Val::ZERO));
    let prep_factor = if subtract_one {
      Expr::preprocessed(0) - one.clone()
    } else {
      Expr::preprocessed(0)
    };
    let square = x.clone() * x - y * prep_factor;
    let sel_bool = sel.clone() * (sel.clone() - one.clone());
    let sel_first = Expr::IsFirstRow * (sel.clone() - one);
    let sel_last = Expr::IsLastRow * sel.clone();
    let pval = Val::from_u64(prep_val);
    let inputs = vec![CircuitInputs {
      main_width: 3,
      preprocessed: Some(RowMajorMatrix::new(vec![pval, pval], 1)),
      constraints: vec![square, sel_bool, sel_first, sel_last],
      lookups: vec![Lookup::pull(sel, message)],
      ..Default::default()
    }];
    let (system, pk) = StarkSystem::new(
      GoldilocksBlake3V6Config::new(cp, fp).with_stage_1_pinning(true),
      inputs,
    );
    let xv = Val::from_u64(3);
    let yv = Val::from_u64(9);
    let mut claim = vec![Val::ONE, Val::ZERO, xv, yv];
    claim.resize(10, Val::ZERO);
    let claims = vec![claim];
    let witness = SystemWitness::from_stage_1(
      vec![RowMajorMatrix::new(
        vec![xv, yv, Val::ONE, Val::from_u64(4), Val::from_u64(16), Val::ZERO],
        3,
      )],
      &system,
    );
    let proof = system.prove_batch(
      &pk,
      vec![ShardInput { claims: claims.clone(), witness }],
      vec![],
    );
    system.verify_batch(&proof).map_err(|e| {
      format!("synthetic leaf failed native verification: {e:?}")
    })?;
    let vk = stark_key::to_bytes(&system, cp, fp);
    let claims_bytes = stark_verifier::claims_bytes(&claims);
    let proof_bytes = proof.to_bytes().map_err(|e| e.to_string())?;
    Ok((vk, proof_bytes, claims_bytes))
  };

  let (vk, proof, claims) = build(1, false)?;
  let (wrong_vk, wrong_proof, wrong_claims) = build(2, true)?;
  if vk == wrong_vk {
    return Err("synthetic honest and wrong VKs unexpectedly collided".into());
  }

  let write = |name: &str, data: &[u8]| -> Result<(), String> {
    std::fs::write(out_dir.join(name), data).map_err(|e| e.to_string())
  };
  write("ixvm.vk", &vk)?;
  write("leaf.proof", &proof)?;
  write("leaf.claims", &claims)?;
  write("wrong_ixvm.vk", &wrong_vk)?;
  write("wrong_leaf.proof", &wrong_proof)?;
  write("wrong_leaf.claims", &wrong_claims)?;

  println!(
    "{}",
    json!({
      "dir": out_dir,
      "ixvm_vk_blake3": blake3::hash(&vk).to_hex().as_str(),
      "ixvm_vk_bytes": vk.len(),
      "wrong_ixvm_vk_blake3": blake3::hash(&wrong_vk).to_hex().as_str(),
      "leaf_proof_bytes": proof.len(),
      "leaf_claims_bytes": claims.len(),
    })
  );
  Ok(())
}

/// Parse a serialized 1-claim batch (`MultiStark.serializeClaims`) of one
/// 10-word `IxVM::verify_claim` claim, returning `(verify_idx, claim_digest[0..8])`.
fn parse_single_ixvm_claim(bytes: &[u8]) -> Result<(u64, [u64; 8]), String> {
  if bytes.len() != 12 * 8 {
    return Err(format!(
      "expected 96-byte serialized 10-word IxVM claims batch, got {} bytes",
      bytes.len()
    ));
  }
  let word = |idx: usize| -> u64 {
    let start = idx * 8;
    u64::from_le_bytes(bytes[start..start + 8].try_into().expect("8 bytes"))
  };
  if word(0) != 1 {
    return Err(format!("expected 1 claim in batch, got {}", word(0)));
  }
  if word(1) != 10 {
    return Err(format!("expected 10-word IxVM claim, got {}", word(1)));
  }
  if word(2) != 1 {
    return Err(format!("expected formal call channel 1, got {}", word(2)));
  }
  let verify_idx = word(3);
  let mut digest = [0u64; 8];
  for (i, slot) in digest.iter_mut().enumerate() {
    *slot = word(4 + i);
  }
  Ok((verify_idx, digest))
}

fn execute_aggr(
  system: &System,
  streams: &Streams<'_>,
  pub_args: &[u64],
  reservation: &RecordReservation,
) -> Result<(Execution<Field>, &'static str, f64), String> {
  let program = system.program().checked();
  let mut builder = AdviceBuilder::new(program.field())?;
  for (channel, key, payload) in streams.entries() {
    builder.push_bytes(*channel, key, payload)?;
  }
  let advice = builder.finish();
  let hints = stark_verifier::prepare_advice(program, &advice)?;
  let args = program.field().decode(pub_args)?;
  let t0 = Instant::now();
  let (result, ran) =
    system.program().executor().execute(&hints, AGGR_ENTRY, args, reservation);
  let elapsed_ms = t0.elapsed().as_secs_f64() * 1_000.0;
  let record = result.map_err(|e| e.to_string())?;
  if !record.output.is_empty() {
    return Err("ix_aggr returned a non-empty output".into());
  }
  Ok((record, ran, elapsed_ms))
}

fn prove_and_verify_aggr(
  system: &System,
  record: &Execution<Field>,
  pub_args: &[u64],
  max_ram_bytes: u64,
) -> Result<ProveMetrics, String> {
  crate::register_compiled_traces();
  let prover = system.prover(None)?;
  let args = system.program().checked().field().decode(pub_args)?;
  let options =
    Options { max_ram_bytes: Some(max_ram_bytes), ..Options::default() };
  let batch = prover.plan_batch(record, &options)?;
  if !batch.fits {
    return Err(format!(
      "aggr proving plan did not fit budget (gen={} B, prove={} B)",
      batch.generation_peak_bytes, batch.proving_peak_bytes
    ));
  }
  let layout =
    batch.layout.as_ref().ok_or("aggr proving plan has no layout")?;
  let timed = prover.prove_incremental_timed(
    record,
    AGGR_ENTRY,
    &args,
    &[],
    layout,
    batch.retention(),
    batch.pipelined,
  )?;
  let raw_proof = timed.proof.to_bytes().map_err(|e| e.to_string())?;
  let verified_shards = system.verify(AGGR_ENTRY, pub_args, &raw_proof)?;
  if verified_shards != timed.proof.proofs.len() {
    return Err("verified shard count mismatch".into());
  }
  Ok(ProveMetrics {
    prove_seconds: timed.proving_seconds,
    trace_seconds: timed.trace_seconds,
    shards: timed.proof.proofs.len(),
    proof_bytes: raw_proof.len(),
    raw_proof,
  })
}

fn metrics_from_exec(
  system: &System,
  record: &Execution<Field>,
  executor: &'static str,
  exec_ms: f64,
) -> ExecMetrics {
  let stats = system.verifier().execution_statistics(record);
  let fft = FftSummary::from_execution_statistics(&stats);
  ExecMetrics {
    vk_bytes: system.key().len(),
    circuits: system.verifier().system().circuits.len(),
    executor,
    exec_ms,
    instructions: record.instructions,
    queries: record.queries.len(),
    rom_cells: record.memory.len(),
    fft,
  }
}

fn run_compare(cfg: &CompareConfig) -> Result<(), String> {
  let ixvm_vk = std::fs::read(&cfg.vk)
    .map_err(|e| format!("read {}: {e}", cfg.vk.display()))?;
  let raw_proof_file = std::fs::read(&cfg.proof)
    .map_err(|e| format!("read {}: {e}", cfg.proof.display()))?;
  if raw_proof_file.starts_with(b"IXAIUR2\0")
    || raw_proof_file.starts_with(b"IXAGGR2\0")
    || raw_proof_file.starts_with(b"IXSTARK6\0")
    || raw_proof_file.starts_with(&[0xF8, 0x00, 0x00, 0x06])
  {
    return Err(crate::output::retired_v6_proof_error());
  }
  if raw_proof_file.starts_with(IXVM_V7_MAGIC)
    || raw_proof_file.starts_with(AGGR_V7_MAGIC)
    || raw_proof_file.starts_with(b"IXV7VM0\0")
  {
    return Err(
      "aggr-compare is a legacy v6 tool and does not accept Pure Protocol v7 magic prefixes (IXV7LF0/IXV7AG0/IXV7VM0)"
        .into(),
    );
  }
  let leaf_proof = raw_proof_file.as_slice();
  let leaf_claims = std::fs::read(&cfg.claims)
    .map_err(|e| format!("read {}: {e}", cfg.claims.display()))?;
  let (verify_idx, claim_digest) = parse_single_ixvm_claim(&leaf_claims)?;

  let fixed_prog = crate::load_program(&cfg.fixed_aggr)?;
  let dyn_prog = crate::load_program(&cfg.dynamic_aggr)?;

  // 1. Validate fixed-VK detection & fail-closed VK binding.
  let fixed_info = fixed_prog.fixed_ixvm_key().ok_or_else(|| {
    format!(
      "{} is not a fixed-IxVM-VK aggregation artifact (FixedIxvmKey missing)",
      cfg.fixed_aggr.display()
    )
  })?;
  if dyn_prog.fixed_ixvm_key().is_some() {
    return Err(format!(
      "{} unexpectedly contains FixedIxvmKey (expected dynamic-VK baseline)",
      cfg.dynamic_aggr.display()
    ));
  }
  fixed_info.verify_against_vk(&ixvm_vk)?;

  // Negative precheck: bit-flipped kind=0 VK must be rejected fail-closed.
  let mut flipped_vk = ixvm_vk.clone();
  flipped_vk[0] ^= 1;
  if fixed_info.verify_against_vk(&flipped_vk).is_ok() {
    return Err(
      "CONTROL FAILED: verify_against_vk accepted tampered kind=0 VK".into(),
    );
  }
  if let Some(wrong_vk_path) = &cfg.wrong_vk {
    let wrong_vk = std::fs::read(wrong_vk_path)
      .map_err(|e| format!("read {}: {e}", wrong_vk_path.display()))?;
    if fixed_info.verify_against_vk(&wrong_vk).is_ok() {
      return Err(
        "CONTROL FAILED: verify_against_vk accepted wrong kind=0 VK".into(),
      );
    }
  }

  // Optional native codegen check on the real fixed-VK artifact.
  let codegen_report = if cfg.check_codegen {
    let files = codegen::sources_for(
      &fixed_prog,
      "aggregation_fixed",
      "AggregationFixed",
      false,
    )?;
    let bytes: usize = files.iter().map(|(_, c)| c.len()).sum();
    Some(json!({
      "ok": true,
      "fingerprint": fixed_prog.native_fingerprint(),
      "files": files.len(),
      "bytes": bytes,
    }))
  } else {
    None
  };

  let params = ProtocolParameters::default();
  let fixed_sys = System::prepare(&fixed_prog, params)?;
  let dyn_sys = System::prepare(&dyn_prog, params)?;
  let fixed_aggr_id = fixed_sys.identity(AGGR_ENTRY, 16)?;
  let dyn_aggr_id = dyn_sys.identity(AGGR_ENTRY, 16)?;

  let fixed_allowed = allowed_blob(
    &ixvm_vk,
    verify_idx,
    fixed_sys.key(),
    fixed_aggr_id.function_index,
  );
  let dyn_allowed = allowed_blob(
    &ixvm_vk,
    verify_idx,
    dyn_sys.key(),
    dyn_aggr_id.function_index,
  );

  let make_pub = |allowed: &[u8]| -> Vec<u64> {
    let mut args = legacy_v6_digest(allowed);
    args.extend_from_slice(&claim_digest);
    args
  };
  let fixed_pub = make_pub(&fixed_allowed);
  let dyn_pub = make_pub(&dyn_allowed);

  let pool = RecordPool::new(usize::MAX / 2, 16 << 20);
  let reservation = pool
    .try_admit()
    .map_err(|e| format!("record pool: {e:?}"))?
    .ok_or("record pool refused admission")?;

  // 2. Honest Shape-0 (kind=0) execution on BOTH fixed-VK and dynamic-VK.
  let fixed_keys =
    Keys { allowed: &fixed_allowed, ixvm: &ixvm_vk, aggr: fixed_sys.key() };
  let fixed_streams = streams::wrap_with_mode(
    fixed_keys,
    IxvmVkMode::FixedInCircuit,
    0,
    Transport {
      kind: ChildKind::Ixvm,
      proof: leaf_proof,
      claims: &leaf_claims,
    },
  );
  // Confirm channel 1 key 0 was omitted in FixedInCircuit mode.
  if fixed_streams.entries().iter().any(|(c, _, _)| *c == 1) {
    return Err(
      "FixedInCircuit Shape-0 streams unexpectedly emitted channel 1".into(),
    );
  }
  let (fixed_rec, fixed_exec, fixed_ms) =
    execute_aggr(&fixed_sys, &fixed_streams, &fixed_pub, &reservation)?;
  let fixed_metrics =
    metrics_from_exec(&fixed_sys, &fixed_rec, fixed_exec, fixed_ms);

  let dyn_keys =
    Keys { allowed: &dyn_allowed, ixvm: &ixvm_vk, aggr: dyn_sys.key() };
  let dyn_streams = streams::wrap_with_mode(
    dyn_keys,
    IxvmVkMode::Dynamic,
    0,
    Transport {
      kind: ChildKind::Ixvm,
      proof: leaf_proof,
      claims: &leaf_claims,
    },
  );
  let (dyn_rec, dyn_exec, dyn_ms) =
    execute_aggr(&dyn_sys, &dyn_streams, &dyn_pub, &reservation)?;
  let dyn_metrics = metrics_from_exec(&dyn_sys, &dyn_rec, dyn_exec, dyn_ms);

  // 3. Mandatory in-circuit negative controls on `FIXED_AGGR.ixa`:
  // 3a. Wrong kind=0 VK digest in `allowed` must fail in `assert_vk_digest`.
  let mut bad_allowed = fixed_allowed.clone();
  bad_allowed[0] ^= 1;
  let bad_allowed_pub = make_pub(&bad_allowed);
  let bad_allowed_streams = streams::wrap_with_mode(
    Keys { allowed: &bad_allowed, ixvm: &ixvm_vk, aggr: fixed_sys.key() },
    IxvmVkMode::FixedInCircuit,
    0,
    Transport {
      kind: ChildKind::Ixvm,
      proof: leaf_proof,
      claims: &leaf_claims,
    },
  );
  let neg_wrong_k0_digest = match execute_aggr(
    &fixed_sys,
    &bad_allowed_streams,
    &bad_allowed_pub,
    &reservation,
  ) {
    Ok(_) => {
      return Err(
        "CONTROL FAILED: fixed ix_aggr accepted wrong kind=0 VK digest in allowed"
          .into(),
      );
    },
    Err(err) => {
      if !err.contains("fixed ixvm vk: digest word") {
        return Err(format!(
          "CONTROL FAILED: unexpected rejection for wrong kind=0 VK digest: {err}"
        ));
      }
      err
    },
  };

  // 3b. Tampered kind=0 child proof byte must be rejected in-circuit.
  let mut tampered_proof = leaf_proof.to_vec();
  let mid = tampered_proof.len() / 2;
  *tampered_proof.get_mut(mid).ok_or("empty child proof")? ^= 1;
  let tampered_proof_streams = streams::wrap_with_mode(
    fixed_keys,
    IxvmVkMode::FixedInCircuit,
    0,
    Transport {
      kind: ChildKind::Ixvm,
      proof: &tampered_proof,
      claims: &leaf_claims,
    },
  );
  let neg_tampered_k0_proof = match execute_aggr(
    &fixed_sys,
    &tampered_proof_streams,
    &fixed_pub,
    &reservation,
  ) {
    Ok(_) => {
      return Err(
        "CONTROL FAILED: fixed ix_aggr accepted tampered kind=0 child proof"
          .into(),
      );
    },
    Err(err) => err,
  };

  // 3c. Tampered kind=0 child claim word must be rejected in-circuit.
  let mut tampered_claims = leaf_claims.clone();
  tampered_claims[32] ^= 1;
  let tampered_claim_streams = streams::wrap_with_mode(
    fixed_keys,
    IxvmVkMode::FixedInCircuit,
    0,
    Transport {
      kind: ChildKind::Ixvm,
      proof: leaf_proof,
      claims: &tampered_claims,
    },
  );
  let neg_tampered_k0_claim = match execute_aggr(
    &fixed_sys,
    &tampered_claim_streams,
    &fixed_pub,
    &reservation,
  ) {
    Ok(_) => {
      return Err(
        "CONTROL FAILED: fixed ix_aggr accepted tampered kind=0 child claim"
          .into(),
      );
    },
    Err(err) => err,
  };

  // 3d. Optional wrong kind=0 child proof (valid proof from a different VK).
  let neg_wrong_k0_proof = if let (Some(wp), Some(wc)) =
    (&cfg.wrong_proof, &cfg.wrong_claims)
  {
    let wp_raw =
      std::fs::read(wp).map_err(|e| format!("read {}: {e}", wp.display()))?;
    if wp_raw.starts_with(b"IXAIUR2\0")
      || wp_raw.starts_with(b"IXAGGR2\0")
      || wp_raw.starts_with(b"IXSTARK6\0")
      || wp_raw.starts_with(&[0xF8, 0x00, 0x00, 0x06])
    {
      return Err(crate::output::retired_v6_proof_error());
    }
    if wp_raw.starts_with(IXVM_V7_MAGIC)
      || wp_raw.starts_with(AGGR_V7_MAGIC)
      || wp_raw.starts_with(b"IXV7VM0\0")
    {
      return Err(
        "aggr-compare is a legacy v6 tool and does not accept Pure Protocol v7 magic prefixes (IXV7LF0/IXV7AG0/IXV7VM0)"
          .into(),
      );
    }
    let wp_bytes = wp_raw.as_slice();
    let wc_bytes =
      std::fs::read(wc).map_err(|e| format!("read {}: {e}", wc.display()))?;
    let wrong_k0_streams = streams::wrap_with_mode(
      fixed_keys,
      IxvmVkMode::FixedInCircuit,
      0,
      Transport { kind: ChildKind::Ixvm, proof: wp_bytes, claims: &wc_bytes },
    );
    match execute_aggr(&fixed_sys, &wrong_k0_streams, &fixed_pub, &reservation)
    {
      Ok(_) => {
        return Err(
          "CONTROL FAILED: fixed ix_aggr accepted proof from wrong kind=0 VK"
            .into(),
        );
      },
      Err(err) => Some(err),
    }
  } else {
    None
  };

  // 3e. Wrong kind=1 (aggr) VK on channel 1 key 1 must be rejected in-circuit.
  let mut fake_k1_outer = vec![1u64, fixed_aggr_id.function_index];
  fake_k1_outer.extend_from_slice(&fixed_pub);
  let fake_k1_claims = serialize_claims(&[&fake_k1_outer]);
  let wrong_k1_vk_streams = streams::wrap_with_mode(
    Keys { allowed: &fixed_allowed, ixvm: &ixvm_vk, aggr: dyn_sys.key() },
    IxvmVkMode::FixedInCircuit,
    1,
    Transport {
      kind: ChildKind::Aggr,
      proof: leaf_proof,
      claims: &fake_k1_claims,
    },
  );
  let neg_wrong_k1_vk = match execute_aggr(
    &fixed_sys,
    &wrong_k1_vk_streams,
    &fixed_pub,
    &reservation,
  ) {
    Ok(_) => {
      return Err(
        "CONTROL FAILED: fixed ix_aggr accepted wrong kind=1 VK".into(),
      );
    },
    Err(err) => err,
  };

  // 4. Optional full proving + kind=1 recursive wrap roundtrip + kind=1 controls.
  let (fixed_prove, dyn_prove, kind1_report) = if cfg.prove {
    let fp = prove_and_verify_aggr(
      &fixed_sys,
      &fixed_rec,
      &fixed_pub,
      cfg.max_ram_bytes,
    )?;
    let dp =
      prove_and_verify_aggr(&dyn_sys, &dyn_rec, &dyn_pub, cfg.max_ram_bytes)?;

    // Build honest kind=1 Shape-1 wrap over the real Shape-0 fixed_aggr proof!
    let mut k1_outer = vec![1u64, fixed_aggr_id.function_index];
    k1_outer.extend_from_slice(&fixed_pub);
    let k1_claims = serialize_claims(&[&k1_outer]);
    let k1_streams = streams::wrap_with_mode(
      fixed_keys,
      IxvmVkMode::FixedInCircuit,
      1,
      Transport {
        kind: ChildKind::Aggr,
        proof: &fp.raw_proof,
        claims: &k1_claims,
      },
    );
    // Confirm channel 1 key 1 IS present for kind=1 recursive verification.
    let ch1: Vec<u64> = k1_streams
      .entries()
      .iter()
      .filter(|(c, _, _)| *c == 1)
      .map(|(_, k, _)| k[0])
      .collect();
    if ch1 != [1] {
      return Err(format!(
        "FixedInCircuit Shape-1 expected channel 1 keys [1], got {ch1:?}"
      ));
    }
    let (k1_rec, k1_exec, k1_ms) =
      execute_aggr(&fixed_sys, &k1_streams, &fixed_pub, &reservation)?;
    let k1_metrics = metrics_from_exec(&fixed_sys, &k1_rec, k1_exec, k1_ms);
    let k1_prove = prove_and_verify_aggr(
      &fixed_sys,
      &k1_rec,
      &fixed_pub,
      cfg.max_ram_bytes,
    )?;

    // Real kind=1 negative controls:
    // (i) Wrong kind=1 VK (dynamic aggr VK) with the REAL Shape-0 proof.
    let k1_wrong_vk = streams::wrap_with_mode(
      Keys { allowed: &fixed_allowed, ixvm: &ixvm_vk, aggr: dyn_sys.key() },
      IxvmVkMode::FixedInCircuit,
      1,
      Transport {
        kind: ChildKind::Aggr,
        proof: &fp.raw_proof,
        claims: &k1_claims,
      },
    );
    if execute_aggr(&fixed_sys, &k1_wrong_vk, &fixed_pub, &reservation).is_ok()
    {
      return Err(
        "CONTROL FAILED: kind=1 wrap accepted wrong aggr VK on real child"
          .into(),
      );
    }

    // (ii) Tampered kind=1 child proof byte.
    let mut k1_bad_proof = fp.raw_proof.clone();
    let k1_mid = k1_bad_proof.len() / 2;
    *k1_bad_proof.get_mut(k1_mid).ok_or("empty kind=1 child proof")? ^= 1;
    let k1_bad_proof_streams = streams::wrap_with_mode(
      fixed_keys,
      IxvmVkMode::FixedInCircuit,
      1,
      Transport {
        kind: ChildKind::Aggr,
        proof: &k1_bad_proof,
        claims: &k1_claims,
      },
    );
    if execute_aggr(&fixed_sys, &k1_bad_proof_streams, &fixed_pub, &reservation)
      .is_ok()
    {
      return Err(
        "CONTROL FAILED: kind=1 wrap accepted tampered child proof".into(),
      );
    }

    let k1_json = json!({
      "verified": true,
      "executor": k1_metrics.executor,
      "exec_ms": k1_metrics.exec_ms,
      "instructions": k1_metrics.instructions,
      "queries": k1_metrics.queries,
      "rom_cells": k1_metrics.rom_cells,
      "total_fft_butterflies": k1_metrics.fft.total_fft_butterflies,
      "prove_seconds": k1_prove.prove_seconds,
      "trace_seconds": k1_prove.trace_seconds,
      "shards": k1_prove.shards,
      "proof_bytes": k1_prove.proof_bytes,
      "rejected_wrong_kind1_vk_real_child": true,
      "rejected_tampered_kind1_proof": true,
    });
    (Some(fp), Some(dp), Some(k1_json))
  } else {
    (None, None, None)
  };

  // Print crisp side-by-side summary.
  println!("=== ix_aggr Fixed kind=0 IxVM VK vs Dynamic VK A/B ===");
  println!(
    "  fixed IxVM VK digest : {} (circuits={}, nodes={}, ids={}, lookups={}, tlimbs={}, prep_commit={})",
    fixed_info.vk_digest_hex(),
    fixed_info.circuit_count,
    fixed_info.node_count,
    fixed_info.id_count,
    fixed_info.lookup_count,
    fixed_info.tlimb_count,
    fixed_info.preprocessed_commit.is_some(),
  );
  println!(
    "  aggr VK bytes        : fixed={} B ({} circuits) vs dynamic={} B ({} circuits)",
    fixed_metrics.vk_bytes,
    fixed_metrics.circuits,
    dyn_metrics.vk_bytes,
    dyn_metrics.circuits,
  );
  println!(
    "  instructions         : fixed={} vs dynamic={} ({:.2}x)",
    fixed_metrics.instructions,
    dyn_metrics.instructions,
    ratio_u128(
      u128::from(dyn_metrics.instructions),
      u128::from(fixed_metrics.instructions),
    ),
  );
  println!(
    "  ROM cells            : fixed={} vs dynamic={} ({:.2}x)",
    fixed_metrics.rom_cells,
    dyn_metrics.rom_cells,
    ratio_u128(dyn_metrics.rom_cells as u128, fixed_metrics.rom_cells as u128),
  );
  println!(
    "  raw rows             : fixed={} vs dynamic={} ({:.2}x)",
    fixed_metrics.fft.raw_rows,
    dyn_metrics.fft.raw_rows,
    ratio_u128(dyn_metrics.fft.raw_rows, fixed_metrics.fft.raw_rows),
  );
  println!(
    "  padded rows          : fixed={} vs dynamic={} ({:.2}x)",
    fixed_metrics.fft.padded_rows,
    dyn_metrics.fft.padded_rows,
    ratio_u128(dyn_metrics.fft.padded_rows, fixed_metrics.fft.padded_rows),
  );
  println!(
    "  FFT butterflies      : fixed={:.3} G vs dynamic={:.3} G ({:.2}x reduction, -{:.1}%)",
    giga(fixed_metrics.fft.total_fft_butterflies),
    giga(dyn_metrics.fft.total_fft_butterflies),
    ratio_u128(
      dyn_metrics.fft.total_fft_butterflies,
      fixed_metrics.fft.total_fft_butterflies,
    ),
    100.0
      - pct(
        fixed_metrics.fft.total_fft_butterflies,
        dyn_metrics.fft.total_fft_butterflies,
      ),
  );
  println!(
    "  LDE cells            : fixed={:.2} M vs dynamic={:.2} M ({:.2}x)",
    mega(fixed_metrics.fft.lde_cells),
    mega(dyn_metrics.fft.lde_cells),
    ratio_u128(dyn_metrics.fft.lde_cells, fixed_metrics.fft.lde_cells),
  );
  println!(
    "  exec wall (ms)       : fixed={:.1} ({}) vs dynamic={:.1} ({})",
    fixed_metrics.exec_ms,
    fixed_metrics.executor,
    dyn_metrics.exec_ms,
    dyn_metrics.executor,
  );
  if let (Some(fp), Some(dp)) = (&fixed_prove, &dyn_prove) {
    println!(
      "  prove wall (s)       : fixed={:.2}s (trace {:.2}s, {} shards, {} B) vs dynamic={:.2}s (trace {:.2}s, {} shards, {} B)",
      fp.prove_seconds,
      fp.trace_seconds,
      fp.shards,
      fp.proof_bytes,
      dp.prove_seconds,
      dp.trace_seconds,
      dp.shards,
      dp.proof_bytes,
    );
  }
  println!(
    "  top {} circuits (fixed):",
    cfg.top.min(fixed_metrics.fft.circuits.len())
  );
  for c in fixed_metrics.fft.top_circuits(cfg.top) {
    println!(
      "    {:40} raw={:8} pad={:8} bfly={:7.3} G ({:5.1}%)",
      c.name,
      c.raw_rows,
      c.padded_rows,
      giga(c.total_fft_butterflies),
      pct(c.total_fft_butterflies, fixed_metrics.fft.total_fft_butterflies),
    );
  }
  println!(
    "  top {} circuits (dynamic):",
    cfg.top.min(dyn_metrics.fft.circuits.len())
  );
  for c in dyn_metrics.fft.top_circuits(cfg.top) {
    println!(
      "    {:40} raw={:8} pad={:8} bfly={:7.3} G ({:5.1}%)",
      c.name,
      c.raw_rows,
      c.padded_rows,
      giga(c.total_fft_butterflies),
      pct(c.total_fft_butterflies, dyn_metrics.fft.total_fft_butterflies),
    );
  }
  println!(
    "  negative controls    : ALL PASSED (wrong kind=0 VK digest, tampered kind=0 proof, tampered kind=0 claim, wrong kind=1 VK{})",
    if neg_wrong_k0_proof.is_some() {
      ", wrong kind=0 child proof"
    } else {
      ""
    }
  );

  let exec_json = |m: &ExecMetrics, p: Option<&ProveMetrics>| -> Value {
    let mut obj = json!({
      "vk_bytes": m.vk_bytes,
      "circuits": m.circuits,
      "executor": m.executor,
      "exec_ms": m.exec_ms,
      "instructions": m.instructions,
      "queries": m.queries,
      "rom_cells": m.rom_cells,
      "fft": m.fft.to_json_top(cfg.top),
    });
    if let Some(p) = p {
      obj["prove"] = json!({
        "prove_seconds": p.prove_seconds,
        "trace_seconds": p.trace_seconds,
        "shards": p.shards,
        "proof_bytes": p.proof_bytes,
      });
    }
    obj
  };

  let report = json!({
    "schema": "ix-aggr-fixed-vk-compare/1",
    "fixed_ixvm_vk": {
      "vk_digest": fixed_info.vk_digest_hex(),
      "circuits": fixed_info.circuit_count,
      "nodes": fixed_info.node_count,
      "ids": fixed_info.id_count,
      "lookups": fixed_info.lookup_count,
      "tlimbs": fixed_info.tlimb_count,
      "has_preprocessed_commit": fixed_info.preprocessed_commit.is_some(),
    },
    "fixed": exec_json(&fixed_metrics, fixed_prove.as_ref()),
    "dynamic": exec_json(&dyn_metrics, dyn_prove.as_ref()),
    "speedup": {
      "instructions_ratio": ratio_u128(
        u128::from(dyn_metrics.instructions),
        u128::from(fixed_metrics.instructions),
      ),
      "rom_cells_ratio": ratio_u128(
        dyn_metrics.rom_cells as u128,
        fixed_metrics.rom_cells as u128,
      ),
      "raw_rows_ratio": ratio_u128(
        dyn_metrics.fft.raw_rows,
        fixed_metrics.fft.raw_rows,
      ),
      "padded_rows_ratio": ratio_u128(
        dyn_metrics.fft.padded_rows,
        fixed_metrics.fft.padded_rows,
      ),
      "fft_butterflies_ratio": ratio_u128(
        dyn_metrics.fft.total_fft_butterflies,
        fixed_metrics.fft.total_fft_butterflies,
      ),
      "lde_cells_ratio": ratio_u128(
        dyn_metrics.fft.lde_cells,
        fixed_metrics.fft.lde_cells,
      ),
    },
    "kind1_roundtrip": kind1_report,
    "codegen": codegen_report,
    "negative_controls": {
      "rejected_wrong_kind0_vk_digest": neg_wrong_k0_digest,
      "rejected_tampered_kind0_proof": neg_tampered_k0_proof,
      "rejected_tampered_kind0_claim": neg_tampered_k0_claim,
      "rejected_wrong_kind0_child_proof": neg_wrong_k0_proof,
      "rejected_wrong_kind1_vk": neg_wrong_k1_vk,
    },
  });

  if let Some(path) = &cfg.report_out {
    atomic_json(path, &report)?;
    println!("  wrote report         : {}", path.display());
  }
  Ok(())
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn make_leaf_produces_natively_verified_distinct_vks_for_same_claim() {
    let dir = std::env::temp_dir()
      .join(format!("ix-prover-aggr-compare-leaf-test-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    make_leaf(&dir).unwrap();
    let vk = std::fs::read(dir.join("ixvm.vk")).unwrap();
    let wrong_vk = std::fs::read(dir.join("wrong_ixvm.vk")).unwrap();
    let claims = std::fs::read(dir.join("leaf.claims")).unwrap();
    let wrong_claims = std::fs::read(dir.join("wrong_leaf.claims")).unwrap();
    assert_ne!(vk, wrong_vk);
    assert_eq!(claims, wrong_claims);
    let (verify_idx, digest) = parse_single_ixvm_claim(&claims).unwrap();
    assert_eq!(verify_idx, 0);
    assert_eq!(digest[0], 3);
    assert_eq!(digest[1], 9);
    // Both VKs pass full Protocol v6 security floor decoding.
    stark_key::from_bytes(&vk).unwrap();
    stark_key::from_bytes(&wrong_vk).unwrap();
    let _ = std::fs::remove_dir_all(&dir);
  }
}
