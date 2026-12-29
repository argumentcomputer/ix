//! End-to-end Protocol `v7` (`F9 00`) Stage-2 PCS-Pinned `Fp^5` Freivalds
//! benchmark, adversarial negative-control suite, and Pure-Lean `verify-v7`
//! proof exporter for `ix-prover`.
//!
//! Compares apples-to-apples at production 128-bit PQ `CDHZ25` parameters
//! (`V7Parameters::INNER_ARITY16_DEFAULT`: `lb=3, mla=4, lfp=8, q=187, qpow=28`):
//! - `FreivaldsStage2` (`INT8` `n ∈ {16, 64, 128, 256}`, `FP8` `n ∈ {16, 64}`):
//!   ZERO online `B2M16` hashing, 100% bound via Stage-1 `BLAKE2b-512` PCS
//!   commitment + Stage-2 `Fp^5` Fiat-Shamir challenge + `z_0` column pinning!
//! - `FreivaldsCommitted` (`INT8` `n ∈ {16, 64, 128, 256}`, `FP8` `n = 16`):
//!   online `B2M16` hashing of `(A, B, C)`.
//! - `DirectMatmulTile16` (`INT8` `n ∈ {16, 64}`): direct `O(n^3)` baseline.
//! - `FreivaldsCore` (`INT8` `ext5`, `n ∈ {16, 64, 128, 256}`): unpinned floor.
//!
//! Also exports `vk.bin`, `claims.bin`, and `envelope.bin` (`F9 00`) for
//! `ix-prover v7-check` and Pure-Lean zero-FFI `stark-export verify-v7 --tamper-test`.

use std::{
  fs,
  path::{Path, PathBuf},
  time::Instant,
};

use aiur::{
  field::FieldBackend,
  library::io::Invocation,
  trace::stark::{
    ExecutionStatistics, V7Parameters,
    v7::{Stage1StreamSpec, ext5_to_u64s},
  },
};
use ix_prover::v7::V7System;
use multi_stark::{
  p3_field::{PrimeCharacteristicRing, PrimeField64},
  types::Val,
};

#[cfg(target_os = "linux")]
fn peak_rss_mib() -> f64 {
  let mut usage = std::mem::MaybeUninit::<libc::rusage>::zeroed();
  // SAFETY: `usage` is valid writable storage for `getrusage`.
  let rc = unsafe { libc::getrusage(libc::RUSAGE_SELF, usage.as_mut_ptr()) };
  if rc == 0 {
    // SAFETY: `getrusage` initialized `usage` on return code 0.
    let ru = unsafe { usage.assume_init() };
    #[allow(clippy::cast_precision_loss)]
    {
      ru.ru_maxrss as f64 / 1024.0
    }
  } else {
    0.0
  }
}

#[cfg(not(target_os = "linux"))]
fn peak_rss_mib() -> f64 {
  0.0
}

fn decode_fp8_scaled(b: u64) -> Val {
  let s = (b / 128) % 2;
  let e = (b / 8) % 16;
  let m = b % 8;
  let mag = if e == 0 { m } else { (8 + m) << (e - 1) };
  if s == 1 {
    Val::ZERO - Val::from_u64(mag)
  } else {
    Val::from_u64(mag)
  }
}

struct CellSummary {
  active_circuits: usize,
  padded_rows: u64,
  stage1_cells: u64,
  stage2_cells: u64,
  quotient_cells: u64,
}

impl CellSummary {
  fn stage12_cells(&self) -> u64 {
    self.stage1_cells + self.stage2_cells
  }

  fn total_cells(&self) -> u64 {
    self.stage1_cells + self.stage2_cells + self.quotient_cells
  }
}

fn summarize_cells(
  stats: &ExecutionStatistics,
  min_active_h: usize,
) -> CellSummary {
  let mut active_circuits = 0usize;
  let mut padded_rows = 0u64;
  let mut stage1_cells = 0u64;
  let mut stage2_cells = 0u64;
  let mut quotient_cells = 0u64;
  let ext_deg = stats.extension_degree as u64;
  for c in &stats.circuits {
    if c.rows == 0 {
      continue;
    }
    active_circuits += 1;
    let h = if c.shape.preprocessed_height > 0 {
      c.shape.preprocessed_height
    } else {
      c.rows.next_power_of_two().max(min_active_h)
    };
    let h64 = h as u64;
    padded_rows += h64;
    stage1_cells += h64 * c.shape.stage1_width as u64;
    stage2_cells += h64 * c.shape.stage2_width as u64;
    quotient_cells += h64 * (c.shape.quotient_degree as u64 * ext_deg);
  }
  CellSummary {
    active_circuits,
    padded_rows,
    stage1_cells,
    stage2_cells,
    quotient_cells,
  }
}

struct BenchRow {
  label: String,
  stage12_cells: u64,
  total_cells: u64,
  stage1_commit_ms: f64,
  exec_ms: f64,
  v7_prove_ms: f64,
  bind_ms: f64,
}

fn save_v7_bundle(
  out_dir: &Path,
  prefix: &str,
  sys: &V7System,
  entry: &str,
  args: &[Val],
  output: &[Val],
  envelope: &[u8],
) -> Result<(), String> {
  fs::create_dir_all(out_dir).map_err(|e| e.to_string())?;
  let vk_bytes = sys.vk_bytes()?;
  let claim_vals = sys.backend().claim(entry, args, output)?;
  let claims_bytes = stark_verifier::claims_bytes(&[claim_vals]);
  fs::write(out_dir.join(format!("{prefix}.vk.bin")), &vk_bytes)
    .map_err(|e| e.to_string())?;
  fs::write(out_dir.join(format!("{prefix}.claims.bin")), &claims_bytes)
    .map_err(|e| e.to_string())?;
  fs::write(out_dir.join(format!("{prefix}.envelope.bin")), envelope)
    .map_err(|e| e.to_string())?;
  Ok(())
}

#[allow(clippy::too_many_arguments)]
fn run_stage2_case(
  label: &str,
  sys: &V7System,
  inv_path: &Path,
  domain_tag: u64,
  fp8: bool,
  export_dir: Option<&Path>,
  export_prefix: Option<&str>,
) -> Result<BenchRow, String> {
  let inv = Invocation::load(inv_path)?;
  if inv.streams.0.len() < 3 || inv.args.len() < 8 {
    return Err(format!("{label}: malformed stage2 invocation"));
  }
  let dims = &inv.args[..3];
  let to_vals = |raw: &[u64], decode_fp8: bool| -> Result<Vec<Val>, String> {
    if decode_fp8 {
      Ok(raw.iter().map(|&b| decode_fp8_scaled(b)).collect())
    } else {
      sys.program().checked().field().decode(raw)
    }
  };
  let a_vals = to_vals(&inv.streams.0[0].values, fp8)?;
  let b_vals = to_vals(&inv.streams.0[1].values, fp8)?;
  let c_vals = to_vals(&inv.streams.0[2].values, false)?;
  let (ca, cb, cc) = if fp8 {
    (
      "FreivaldsStage2::load8_a_fp8",
      "FreivaldsStage2::load8_b_fp8",
      "FreivaldsStage2::load8_c_i63",
    )
  } else {
    (
      "FreivaldsStage2::load8_a_int8",
      "FreivaldsStage2::load8_b_int8",
      "FreivaldsStage2::load8_c_i32",
    )
  };
  let specs = [
    Stage1StreamSpec { circuit_name: ca, data: &a_vals, lanes: 8, stride: 8 },
    Stage1StreamSpec { circuit_name: cb, data: &b_vals, lanes: 8, stride: 8 },
    Stage1StreamSpec { circuit_name: cc, data: &c_vals, lanes: 8, stride: 8 },
  ];

  // 1. Stage-1 PCS commitment BEFORE any Stage-2 challenge exists!
  let t_s1 = Instant::now();
  let stage1 = sys.backend().commit_stage1_matrices(&specs)?;
  let stage1_commit_ms = t_s1.elapsed().as_secs_f64() * 1_000.0;

  // 2. Stage-2 Fp^5 Fiat-Shamir challenge drawn from `stage1.commit`!
  let (alpha_fp5, _) =
    sys.backend().derive_stage2_challenge(domain_tag, dims, &stage1);
  let alpha_u64 = ext5_to_u64s(alpha_fp5);
  let mut real_args_u64 = Vec::with_capacity(8);
  real_args_u64.extend_from_slice(dims);
  real_args_u64.extend_from_slice(&alpha_u64);
  let real_args = sys.program().checked().field().decode(&real_args_u64)?;

  // 3. Execute `FreivaldsStage2` under the PCS-pinned `alpha_fp5`.
  let t_exec = Instant::now();
  let hints = stark_verifier::prepare(sys.program().checked(), &inv.streams)?;
  let record = hints
    .execute(&inv.entry, real_args.clone())
    .map_err(|e| format!("{label} execute failed: {e}"))?;
  let exec_ms = t_exec.elapsed().as_secs_f64() * 1_000.0;
  let stats = sys.backend().execution_statistics(&record)?;
  let min_h = 1usize << (sys.parameters().log_final_poly_len + 1).max(3);
  let cells = summarize_cells(&stats, min_h);

  // 4. Prove unmodified Pure-v7 (`F9 00`).
  let t_prove = Instant::now();
  let proven =
    sys.prove_record(&record, &inv.entry, &real_args, &record.output)?;
  let v7_prove_ms = t_prove.elapsed().as_secs_f64() * 1_000.0;

  // 5. Stage-2 `z_0`-pinning binding proof linking `stage1.commit` to `v7_proof.pinned`.
  let t_bind = Instant::now();
  let binding = sys.backend().bind_stage2_freivalds(
    domain_tag,
    dims,
    &stage1,
    &proven.proof,
  )?;
  let bind_ms = t_bind.elapsed().as_secs_f64() * 1_000.0;

  // 6. Full verifier check: unmodified `v7` envelope/proof + Stage-2 `z_0` binding.
  let t_ver = Instant::now();
  let env_len = if let Some(env) = proven.envelope_bytes.as_deref() {
    let hdr = sys.verify_envelope(&inv.entry, &real_args, &record.output, env)?;
    if hdr.zk {
      return Err(format!("{label}: unexpected zk header"));
    }
    if let (Some(dir), Some(pfx)) = (export_dir, export_prefix) {
      save_v7_bundle(dir, pfx, sys, &inv.entry, &real_args, &record.output, env)?;
    }
    env.len()
  } else {
    sys.verify_proof(&inv.entry, &real_args, &record.output, &proven.proof)?;
    proven.proof_bytes.len()
  };
  sys
    .backend()
    .verify_stage2_freivalds_binding(&binding, &proven.proof)?;
  let verify_ms = t_ver.elapsed().as_secs_f64() * 1_000.0;

  println!(
    "  {label:<28} | s1+2={:>11} | tot={:>12} | rows={:>8} | s1={:>6.1}ms exec={:>5.1}ms v7={:>8.1}ms bind={:>5.1}ms ver={:>5.1}ms | env={:>7} B (chips={})",
    cells.stage12_cells(),
    cells.total_cells(),
    cells.padded_rows,
    stage1_commit_ms,
    exec_ms,
    v7_prove_ms,
    bind_ms,
    verify_ms,
    env_len,
    cells.active_circuits,
  );
  Ok(BenchRow {
    label: label.to_owned(),
    stage12_cells: cells.stage12_cells(),
    total_cells: cells.total_cells(),
    stage1_commit_ms,
    exec_ms,
    v7_prove_ms,
    bind_ms,
  })
}

fn run_baseline_case(
  label: &str,
  sys: &V7System,
  inv_path: &Path,
) -> Result<BenchRow, String> {
  let inv = Invocation::load(inv_path)?;
  let args = sys.program().checked().field().decode(&inv.args)?;
  let t_exec = Instant::now();
  let hints = stark_verifier::prepare(sys.program().checked(), &inv.streams)?;
  let record = hints
    .execute(&inv.entry, args.clone())
    .map_err(|e| format!("{label} execute failed: {e}"))?;
  let exec_ms = t_exec.elapsed().as_secs_f64() * 1_000.0;
  let stats = sys.backend().execution_statistics(&record)?;
  let min_h = 1usize << (sys.parameters().log_final_poly_len + 1).max(3);
  let cells = summarize_cells(&stats, min_h);

  let t_prove = Instant::now();
  let proven = sys.prove_record(&record, &inv.entry, &args, &record.output)?;
  let v7_prove_ms = t_prove.elapsed().as_secs_f64() * 1_000.0;

  let t_ver = Instant::now();
  let env_len = if let Some(env) = proven.envelope_bytes.as_deref() {
    sys.verify_envelope(&inv.entry, &args, &record.output, env)?;
    env.len()
  } else {
    sys.verify_proof(&inv.entry, &args, &record.output, &proven.proof)?;
    proven.proof_bytes.len()
  };
  let verify_ms = t_ver.elapsed().as_secs_f64() * 1_000.0;

  println!(
    "  {label:<28} | s1+2={:>11} | tot={:>12} | rows={:>8} | s1={:>6.1}ms exec={:>5.1}ms v7={:>8.1}ms bind={:>5.1}ms ver={:>5.1}ms | env={:>7} B (chips={})",
    cells.stage12_cells(),
    cells.total_cells(),
    cells.padded_rows,
    0.0,
    exec_ms,
    v7_prove_ms,
    0.0,
    verify_ms,
    env_len,
    cells.active_circuits,
  );
  Ok(BenchRow {
    label: label.to_owned(),
    stage12_cells: cells.stage12_cells(),
    total_cells: cells.total_cells(),
    stage1_commit_ms: 0.0,
    exec_ms,
    v7_prove_ms,
    bind_ms: 0.0,
  })
}

fn run_adversarial_c_plus_1_controls(
  sys: &V7System,
  inv_path: &Path,
) -> Result<(), String> {
  println!("\n=== Adversarial Negative Controls (Real FreivaldsStage2 INT8 n=16) ===");
  let inv = Invocation::load(inv_path)?;
  let dims = &inv.args[..3];
  let a_vals = sys.program().checked().field().decode(&inv.streams.0[0].values)?;
  let b_vals = sys.program().checked().field().decode(&inv.streams.0[1].values)?;
  let c_honest =
    sys.program().checked().field().decode(&inv.streams.0[2].values)?;
  let mut c_tampered = c_honest.clone();
  c_tampered[73] += Val::ONE;

  let bad_specs = [
    Stage1StreamSpec {
      circuit_name: "FreivaldsStage2::load8_a_int8",
      data: &a_vals,
      lanes: 8,
      stride: 8,
    },
    Stage1StreamSpec {
      circuit_name: "FreivaldsStage2::load8_b_int8",
      data: &b_vals,
      lanes: 8,
      stride: 8,
    },
    Stage1StreamSpec {
      circuit_name: "FreivaldsStage2::load8_c_i32",
      data: &c_tampered,
      lanes: 8,
      stride: 8,
    },
  ];
  let stage1_bad = sys.backend().commit_stage1_matrices(&bad_specs)?;
  let (alpha_bad, _) =
    sys.backend().derive_stage2_challenge(1, dims, &stage1_bad);
  let mut args_u64 = Vec::with_capacity(8);
  args_u64.extend_from_slice(dims);
  args_u64.extend_from_slice(&ext5_to_u64s(alpha_bad));
  let args_bad = sys.program().checked().field().decode(&args_u64)?;

  // Control 1: Pre-commit C[73]+1 -> execution or v7 proving/verification MUST REJECT!
  // Note: `constrain_eq!` uses deferred STARK checks (`runtime_check = false`), so
  // the interpreter produces a trace with violated AIR constraints and `v7` MUST reject!
  let mut bad_streams = inv.streams.clone();
  bad_streams.0[2].values[73] = c_tampered[73].as_canonical_u64();
  let bad_hints =
    stark_verifier::prepare(sys.program().checked(), &bad_streams)?;
  match bad_hints.execute(&inv.entry, args_bad.clone()) {
    Err(e) => {
      println!(
        "  [PASS] Control 1 (Pre-commit C[73]+1): REJECTED during execution ({e})"
      );
    },
    Ok(bad_record) => {
      match sys.prove_record(
        &bad_record,
        &inv.entry,
        &args_bad,
        &bad_record.output,
      ) {
        Err(e) => {
          println!(
            "  [PASS] Control 1 (Pre-commit C[73]+1): REJECTED by v7 prover ({e})"
          );
        },
        Ok(bad_proven) => {
          let verify_res =
            if let Some(env) = bad_proven.envelope_bytes.as_deref() {
              sys
                .verify_envelope(
                  &inv.entry,
                  &args_bad,
                  &bad_record.output,
                  env,
                )
                .map(|_| ())
            } else {
              sys.verify_proof(
                &inv.entry,
                &args_bad,
                &bad_record.output,
                &bad_proven.proof,
              )
            };
          let err = verify_res.err().ok_or(
            "CONTROL 1 FAILED: v7 prover & verifier accepted C[73]+1!",
          )?;
          println!(
            "  [PASS] Control 1 (Pre-commit C[73]+1): REJECTED by Pure-v7 STARK verifier ({err})!"
          );
        },
      }
    },
  }

  // Control 2: Prover commits C_bad = C+1 in Stage-1, receives real `alpha_bad`,
  // then swaps honest `C_honest = A*B` into Stage-2 v7 proof -> `bind_stage2_freivalds` MUST REJECT at z_0!
  let honest_hints =
    stark_verifier::prepare(sys.program().checked(), &inv.streams)?;
  let cheat_record = honest_hints
    .execute(&inv.entry, args_bad.clone())
    .map_err(|e| format!("Control 2 setup failed: {e}"))?;
  let cheat_proven = sys.prove_record(
    &cheat_record,
    &inv.entry,
    &args_bad,
    &cheat_record.output,
  )?;
  let bind_err = sys
    .backend()
    .bind_stage2_freivalds(1, dims, &stage1_bad, &cheat_proven.proof)
    .err()
    .ok_or(
      "CONTROL 2 FAILED: Stage-1/Stage-2 C-substitution passed z_0 pinning!",
    )?;
  println!(
    "  [PASS] Control 2 (Stage-1 C[73]+1 -> Stage-2 C_honest swap): REJECTED at z_0 ({bind_err})"
  );

  // Control 3: 1-bit flip in valid v7 proof/envelope body MUST REJECT!
  if let Some(env) = cheat_proven.envelope_bytes.as_deref() {
    let mut env_tampered = env.to_vec();
    let mid = env_tampered.len() / 2;
    env_tampered[mid] ^= 1;
    if sys
      .verify_envelope(
        &inv.entry,
        &args_bad,
        &cheat_record.output,
        &env_tampered,
      )
      .is_ok()
    {
      return Err("CONTROL 3 FAILED: v7 accepted 1-bit flipped envelope!".into());
    }
    println!("  [PASS] Control 3 (1-bit F9 00 envelope body flip): REJECTED by V7System!");
  } else {
    let mut bytes_tampered = cheat_proven.proof_bytes.clone();
    let mid = bytes_tampered.len() / 2;
    bytes_tampered[mid] ^= 1;
    if sys
      .verify_proof_bytes(
        &inv.entry,
        &args_bad,
        &cheat_record.output,
        &bytes_tampered,
      )
      .is_ok()
    {
      return Err("CONTROL 3 FAILED: v7 accepted 1-bit flipped proof!".into());
    }
    println!("  [PASS] Control 3 (1-bit v7 proof body flip): REJECTED by V7System!");
  }
  Ok(())
}

fn run() -> Result<(), String> {
  let mut artifacts_dir = PathBuf::from("artifacts");
  let mut export_proofs: Option<PathBuf> = None;
  let mut qpow = V7Parameters::INNER_ARITY16_DEFAULT.query_proof_of_work_bits;
  let args: Vec<String> = std::env::args().skip(1).collect();
  let mut i = 0usize;
  while i < args.len() {
    match args[i].as_str() {
      "--artifacts" => {
        i += 1;
        artifacts_dir =
          PathBuf::from(args.get(i).ok_or("--artifacts requires a dir")?);
      },
      "--export-proofs" => {
        i += 1;
        export_proofs = Some(PathBuf::from(
          args.get(i).ok_or("--export-proofs requires a dir")?,
        ));
      },
      "--qpow" => {
        i += 1;
        qpow = args
          .get(i)
          .ok_or("--qpow requires a number")?
          .parse::<usize>()
          .map_err(|e| e.to_string())?;
      },
      other => return Err(format!("unknown argument: {other}")),
    }
    i += 1;
  }

  let params = V7Parameters {
    query_proof_of_work_bits: qpow,
    ..V7Parameters::INNER_ARITY16_DEFAULT
  };
  let use_floor =
    qpow >= V7Parameters::INNER_ARITY16_DEFAULT.query_proof_of_work_bits;
  let prepare_sys = |pkg: &Path| -> Result<V7System, String> {
    let prog = ix_prover::load_program(pkg)?;
    if use_floor {
      V7System::prepare(&prog, params)
    } else {
      V7System::prepare_below_floor(&prog, params)
    }
  };

  println!("=== Ix 0.7 Track B: Stage-2 PCS-Pinned Fp^5 Freivalds Pure-v7 Benchmark ===");
  println!(
    "params: lb={} mla={} lfp={} q={} qpow={} (CDHZ25 floor={use_floor}) | artifacts={}",
    params.log_blowup,
    params.max_log_arity,
    params.log_final_poly_len,
    params.num_queries,
    params.query_proof_of_work_bits,
    artifacts_dir.display(),
  );

  let sys_s2 = prepare_sys(&artifacts_dir.join("FreivaldsStage2.ixa"))?;
  let sys_comm = prepare_sys(&artifacts_dir.join("FreivaldsCommitted.ixa"))?;
  let sys_dir = prepare_sys(&artifacts_dir.join("DirectMatmul.ixa"))?;
  let sys_core = prepare_sys(&artifacts_dir.join("FreivaldsCore.ixa"))?;

  let exp_dir = export_proofs.as_deref();
  let mut s2_rows: Vec<BenchRow> = Vec::new();
  let mut comm_rows: Vec<BenchRow> = Vec::new();
  let mut dir_rows: Vec<BenchRow> = Vec::new();

  println!("\n--- 1. FreivaldsStage2 (Stage-1 PCS + Stage-2 Fp^5 + z_0 Pinning, ZERO B2M16) ---");
  for n in [16usize, 64, 128, 256] {
    let pfx = format!("stage2_int8_{n}");
    let export_pfx = (n == 16 || n == 64 || n == 256).then_some(pfx.as_str());
    s2_rows.push(run_stage2_case(
      &format!("Stage2 INT8 n={n}"),
      &sys_s2,
      &artifacts_dir.join(format!("stage2_int8_{n}.ixi")),
      1,
      false,
      exp_dir,
      export_pfx,
    )?);
  }
  for n in [16usize, 64] {
    let pfx = format!("stage2_fp8_{n}");
    let export_pfx = (n == 16).then_some(pfx.as_str());
    run_stage2_case(
      &format!("Stage2 FP8  n={n}"),
      &sys_s2,
      &artifacts_dir.join(format!("stage2_fp8_{n}.ixi")),
      2,
      true,
      exp_dir,
      export_pfx,
    )?;
  }

  println!("\n--- 2. FreivaldsCommitted Baseline (Online B2M16 Hashing of A, B, C) ---");
  for n in [16usize, 64, 128, 256] {
    comm_rows.push(run_baseline_case(
      &format!("Committed INT8 n={n}"),
      &sys_comm,
      &artifacts_dir.join(format!("freivalds_committed_int8_blob_{n}.ixi")),
    )?);
  }
  run_baseline_case(
    "Committed FP8  n=16",
    &sys_comm,
    &artifacts_dir.join("freivalds_committed_fp8_blob_16.ixi"),
  )?;

  println!("\n--- 3. DirectMatmulTile16 Baseline (O(n^3) Direct Matmul) ---");
  for n in [16usize, 64] {
    dir_rows.push(run_baseline_case(
      &format!("Direct INT8 n={n}"),
      &sys_dir,
      &artifacts_dir.join(format!("direct_int8_{n}.ixi")),
    )?);
  }

  println!("\n--- 4. FreivaldsCore ext5 Reference (Unpinned Floor) ---");
  for n in [16usize, 64, 128, 256] {
    run_baseline_case(
      &format!("Core ext5 INT8 n={n}"),
      &sys_core,
      &artifacts_dir.join(format!("freivalds_core_int8_ext5_{n}.ixi")),
    )?;
  }

  println!("\n=== Headline Speedup Ratios (FreivaldsStage2 vs Baselines) ===");
  #[allow(clippy::cast_precision_loss)]
  for (s2, cm) in s2_rows.iter().zip(&comm_rows) {
    let cell_ratio = cm.stage12_cells as f64 / s2.stage12_cells.max(1) as f64;
    let tot_ratio = cm.total_cells as f64 / s2.total_cells.max(1) as f64;
    let s2_wall = s2.stage1_commit_ms + s2.exec_ms + s2.v7_prove_ms + s2.bind_ms;
    let cm_wall = cm.exec_ms + cm.v7_prove_ms;
    let wall_ratio = cm_wall / s2_wall.max(0.001);
    println!(
      "  {} vs {}: s1+2_cells={:.2}x | tot_cells={:.2}x | total_prove_wall={:.2}x ({:.1}ms vs {:.1}ms)",
      s2.label, cm.label, cell_ratio, tot_ratio, wall_ratio, s2_wall, cm_wall
    );
  }
  #[allow(clippy::cast_precision_loss)]
  for (s2, dr) in s2_rows.iter().zip(&dir_rows) {
    let cell_ratio = dr.stage12_cells as f64 / s2.stage12_cells.max(1) as f64;
    let tot_ratio = dr.total_cells as f64 / s2.total_cells.max(1) as f64;
    let s2_wall = s2.stage1_commit_ms + s2.exec_ms + s2.v7_prove_ms + s2.bind_ms;
    let dr_wall = dr.exec_ms + dr.v7_prove_ms;
    let wall_ratio = dr_wall / s2_wall.max(0.001);
    println!(
      "  {} vs {}: s1+2_cells={:.2}x | tot_cells={:.2}x | total_prove_wall={:.2}x ({:.1}ms vs {:.1}ms)",
      s2.label, dr.label, cell_ratio, tot_ratio, wall_ratio, s2_wall, dr_wall
    );
  }

  run_adversarial_c_plus_1_controls(
    &sys_s2,
    &artifacts_dir.join("stage2_int8_16.ixi"),
  )?;

  println!("\nPeak RSS: {:.1} MiB", peak_rss_mib());
  Ok(())
}

fn main() {
  if let Err(e) = run() {
    eprintln!("ERROR: {e}");
    std::process::exit(1);
  }
}
