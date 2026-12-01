//! Derive exact production Endpoint 1 (`IXSTARK6` v2 Plonkish) circuit
//! statistics for `lake exe fri-security` and `soundcalc` directly from the
//! pinned aggregation `.ixa` artifact and bundled `FixedRoot` layout `.ixl`
//! without generating any proof or witness, or benchmark live Endpoint 1
//! proving (`--prove-root-dir`) with optional persistent `ProverKeyCache`.
//!
//! Usage:
//!   `ep1_statistics AGGREGATE.ixa LAYOUT.ixl [--zk] [--compact] [--blake3-air] [--compact-root] [--compact-root-lb 2|3|4] [--max-log-height N] [--all-hops] [--cache-dir PATH] [--cache-mode full|compact]`
//!   `ep1_statistics --prove-root-dir ROOT_DIR [LAYOUT.ixl] [--zk] [--compact] [--blake3-air] [--max-log-height N] [--device N] [--cache-dir PATH] [--cache-mode full|compact] [--out ENVELOPE.ixs] [--verify-derive]`

use aiur::{
  artifact::Package,
  trace::{
    TracePlan,
    stark::{Backend, BatchProof as AiurBatchProof, Parameters, VerifyingKey},
  },
};
use ix_proof_compression::{
  fri::{
    DEFAULT_FIELD_RETRIES, Envelope as FriEnvelope, ImplementationOptions,
    Message, ProofProfile, Statement, StatementSlot, VerifierKey,
    VerifierLimits, VerifierPlan,
  },
  pipeline::FixedRoot,
};
use multi_stark::{
  p3_adapter::fri_batching::FriBatching,
  p3_field::PrimeCharacteristicRing,
  types::{CommitmentParameters, FriParameters, GoldilocksBlake3V6Config, Val},
};
use stark_shrinker::{
  CacheMode, HopStatistics, OuterFriParams, PlonkishCircuitVerifier,
  PlonkishOptions, decode_single_claim_bytes,
  derive_circuit_hop_statistics_with_cache_mode,
  derive_fixed_root_hop_statistics_with_cache_mode, envelope::ShrinkMode,
  hash_publics, shrink_fixed_root_with_cache_mode,
};
use std::{
  path::{Path, PathBuf},
  time::Instant,
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
  let args: Vec<String> = std::env::args().skip(1).collect();
  let mut positional = Vec::new();
  let mut is_zk = false;
  let mut compact = false;
  let mut blake3_air = false;
  let mut compact_root = false;
  let mut compact_root_lb: usize = 2;
  let mut max_log_height: Option<u32> = None;
  let mut all_hops = false;
  let mut verify_derive = false;
  let mut cache_dir: Option<PathBuf> = None;
  let mut cache_mode: Option<CacheMode> = None;
  let mut prove_root_dir: Option<PathBuf> = None;
  let mut device: Option<i32> = None;
  let mut out_path: Option<PathBuf> = None;
  let mut i = 0;
  while i < args.len() {
    match args[i].as_str() {
      "--zk" => is_zk = true,
      "--compact" => compact = true,
      "--blake3-air" => blake3_air = true,
      "--compact-root" => compact_root = true,
      "--compact-root-lb" => {
        i += 1;
        let val = args
          .get(i)
          .ok_or("--compact-root-lb requires 2, 3, or 4")?;
        compact_root_lb = val.parse::<usize>()?;
        if !(2..=4).contains(&compact_root_lb) {
          return Err(
            format!(
              "invalid --compact-root-lb `{compact_root_lb}` (expected 2, 3, or 4)"
            )
            .into(),
          );
        }
        compact_root = true;
      },
      "--compact-cache" => cache_mode = Some(CacheMode::CompactNoLde),
      "--all-hops" => all_hops = true,
      "--verify-derive" => verify_derive = true,
      "--max-log-height" => {
        i += 1;
        let val = args
          .get(i)
          .ok_or("--max-log-height requires an integer argument")?;
        max_log_height = Some(val.parse::<u32>()?);
      },
      "--cache-dir" => {
        i += 1;
        let val = args.get(i).ok_or("--cache-dir requires a path argument")?;
        cache_dir = Some(PathBuf::from(val));
      },
      "--cache-mode" => {
        i += 1;
        let val = args
          .get(i)
          .ok_or("--cache-mode requires `full` or `compact`")?;
        cache_mode = Some(
          CacheMode::from_env_str(val).ok_or_else(|| {
            format!("invalid --cache-mode `{val}` (expected `full` or `compact`)")
          })?,
        );
      },
      "--prove-root-dir" => {
        i += 1;
        let val =
          args.get(i).ok_or("--prove-root-dir requires a directory path")?;
        prove_root_dir = Some(PathBuf::from(val));
      },
      "--device" => {
        i += 1;
        let val = args.get(i).ok_or("--device requires an integer argument")?;
        device = Some(val.parse::<i32>()?);
      },
      "--out" => {
        i += 1;
        let val = args.get(i).ok_or("--out requires a path argument")?;
        out_path = Some(PathBuf::from(val));
      },
      other if other.starts_with("--") => {
        return Err(format!("unknown flag: {other}").into());
      },
      other => positional.push(other),
    }
    i += 1;
  }

  let mode = if is_zk { ShrinkMode::Stark128Zk } else { ShrinkMode::Stark128 };
  let params = if compact {
    OuterFriParams::ULTRA_COMPACT_400KB_ZK
  } else {
    OuterFriParams::COMPACT_400KB_BALANCED
  };
  let mut options = if blake3_air {
    PlonkishOptions::blake3_air()
  } else {
    PlonkishOptions::default()
  };
  if let Some(log_h) = max_log_height {
    options.max_trace_height = 1usize << log_h;
  }

  if let Some(root_dir) = prove_root_dir {
    if compact_root {
      return Err(
        "--compact-root is a simulation flag and cannot be combined with --prove-root-dir"
          .into(),
      );
    }
    let layout_path = match positional.as_slice() {
      [] => root_dir.join("fixed-root.ixl"),
      [p] => PathBuf::from(*p),
      _ => {
        return Err(
          "usage: ep1_statistics --prove-root-dir ROOT_DIR [LAYOUT.ixl] [--zk] [--compact] [--blake3-air] [--max-log-height N] [--device N] [--cache-dir PATH] [--out ENVELOPE.ixs] [--verify-derive]"
            .into(),
        );
      },
    };
    let vk_bytes = std::fs::read(root_dir.join("root-vk.bin"))?;
    let proof_bytes = std::fs::read(root_dir.join("root-proof.bin"))?;
    let claim_bytes = std::fs::read(root_dir.join("root-claims.bin"))?;
    let layout_bytes = std::fs::read(&layout_path)?;

    let inner_key = VerifyingKey::from_bytes_with_shape(
      &vk_bytes,
      stark_shrinker::OUTER_SHAPE_LIMITS,
    )?;
    let layout = FixedRoot::from_bytes(&layout_bytes)?;
    let inner_proof = AiurBatchProof::from_bytes(&proof_bytes)?;
    let claim_vals = decode_single_claim_bytes(&claim_bytes)?;

    eprintln!(
      "prove_root_dir={} layout={} mode={} blake3_air={} max_h=2^{} device={:?} cache_dir={:?} cache_mode={:?} params=({},{},{},{})",
      root_dir.display(),
      layout_path.display(),
      mode.protocol_name(),
      options.blake3_air,
      options.max_trace_height.ilog2(),
      device,
      cache_dir,
      cache_mode,
      params.log_blowup,
      params.num_queries,
      params.commit_proof_of_work_bits,
      params.query_proof_of_work_bits,
    );

    let wall_start = Instant::now();
    let (output, _verifier) = shrink_fixed_root_with_cache_mode(
      &inner_key,
      &layout,
      &inner_proof,
      &claim_vals,
      mode,
      params,
      options,
      device,
      cache_dir.as_deref(),
      cache_mode,
    )?;
    let wall_s = wall_start.elapsed().as_secs_f64();

    if let Some(out) = out_path {
      std::fs::write(&out, &output.envelope_bytes)?;
      eprintln!(
        "wrote shrunk envelope ({} bytes) to {}",
        output.envelope_bytes.len(),
        out.display(),
      );
    }

    eprintln!(
      "EP1_PROVE wall={wall_s:.2}s prove={:.2}s verify={:.2}ms hops={} dims={:?} env={}B | {}",
      output.prove_ms / 1000.0,
      output.verify_ms,
      output.report.header.hops,
      output.trace_dimensions,
      output.envelope_bytes.len(),
      output.breakdown.summary_line(),
    );
    eprintln!("{}", output.report.banner());

    if verify_derive {
      let derive_start = Instant::now();
      let ver = PlonkishCircuitVerifier::derive_fixed_root_with_cache_mode(
        &inner_key,
        &layout,
        mode,
        params,
        options,
        cache_dir.as_deref(),
        cache_mode,
      )?;
      let derive_s = derive_start.elapsed().as_secs_f64();
      let rep = ver.verify_report(
        &output.envelope_bytes,
        &claim_vals,
        &layout.identity(&inner_key),
        &hash_publics(&claim_vals),
      )?;
      eprintln!(
        "EP1_VERIFY_DERIVE derive={derive_s:.2}s verify={:.2}ms hops={} vk={}",
        rep.verify_ms,
        rep.header.hops,
        blake3::Hash::from_bytes(*ver.vk_digest()),
      );
    }
    return Ok(());
  }

  let [ixa_path, layout_path] = positional.as_slice() else {
    return Err(
      "usage: ep1_statistics AGGREGATE.ixa LAYOUT.ixl [--zk] [--compact] [--blake3-air] [--compact-root] [--max-log-height N] [--all-hops] [--cache-dir PATH]"
        .into(),
    );
  };

  let (package, art_digest) = Package::load(Path::new(ixa_path))?;
  let mut program = package.program.check_field::<Val>()?;
  let trace = package.trace.ok_or("aggregation artifact has no circuits")?;
  program.track_depth(&trace)?;
  let plan = TracePlan::new(&program, trace)?;
  let (compact_q, compact_qpow) = match compact_root_lb {
    2 => (108usize, 28usize),
    3 => (70, 28),
    4 => (58, 28),
    _ => unreachable!("validated above"),
  };
  let root_params = if compact_root {
    Parameters {
      log_blowup: compact_root_lb,
      num_queries: compact_q,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: compact_qpow,
    }
  } else {
    Parameters::DEFAULT
  };
  let backend = Backend::for_batch_verification(&plan, root_params)?;
  let vk_bytes = backend.verifying_key_bytes()?;
  let vk_digest = blake3::hash(&vk_bytes);
  let inner_key = VerifyingKey::from_bytes(&vk_bytes)?;

  let layout_bytes = std::fs::read(layout_path)?;
  let layout_digest = blake3::hash(&layout_bytes);
  let layout = FixedRoot::from_bytes(&layout_bytes)?;

  eprintln!(
    "artifact={art_digest} inner_vk={vk_digest} layout={layout_digest} mode={} blake3_air={} compact_root={} max_h=2^{} cache_dir={:?} params=({},{},{},{})",
    mode.protocol_name(),
    options.blake3_air,
    compact_root,
    options.max_trace_height.ilog2(),
    cache_dir,
    params.log_blowup,
    params.num_queries,
    params.commit_proof_of_work_bits,
    params.query_proof_of_work_bits,
  );

  let derive_start = Instant::now();
  let (hops, verifier) = if compact_root {
    let min_log = layout.log_heights().iter().copied().min().unwrap_or(0);
    let sim_lfp = 8usize.min(usize::from(min_log).saturating_sub(1));
    let claim_len =
      layout.estimate(&inner_key, VerifierLimits::default())?.publics;
    let (mut sim_sys, _, _) = stark_key::from_bytes(&vk_bytes)?;
    sim_sys.config = GoldilocksBlake3V6Config::with_device(
      CommitmentParameters { log_blowup: compact_root_lb, cap_height: 0 },
      FriParameters {
        log_final_poly_len: sim_lfp,
        max_log_arity: 3,
        num_queries: compact_q,
        commit_proof_of_work_bits: 0,
        query_proof_of_work_bits: compact_qpow,
      },
      FriBatching::Tensor,
      None,
    );
    let num_circuits = sim_sys.circuits.len();
    let num_messages = layout.memory_traces().len() * 2;
    let sim_vk = VerifierKey::new(sim_sys);
    let sim_profile = ProofProfile {
      envelope: FriEnvelope::SingleBatch,
      active: vec![true; num_circuits],
      log_degrees: layout.log_heights().to_vec(),
      claim_lengths: vec![claim_len],
      message_lengths: vec![3; num_messages],
      max_field_retries: DEFAULT_FIELD_RETRIES,
    };
    let sim_plan =
      VerifierPlan::validate(&sim_vk, sim_profile, VerifierLimits::default())?;
    let sim_schema = Statement {
      claims: vec![vec![StatementSlot::Public; claim_len]],
      messages: vec![
        Message {
          args: vec![StatementSlot::Constant(Val::ZERO); 3],
          multiplicity: StatementSlot::Constant(Val::ONE),
        };
        num_messages
      ],
    };
    let impl_opts =
      ImplementationOptions { compact_blake3: options.compact_blake3 };
    let (sim_circuit, _inputs) = if options.blake3_air {
      sim_plan.build_with_blake3_air(sim_schema, impl_opts)?
    } else {
      sim_plan.build(sim_schema, impl_opts)?
    };
    let mut sim_hasher =
      blake3::Hasher::new_derive_key("ix/ep1-statistics/compact-root/v2");
    sim_hasher.update(vk_digest.as_bytes());
    sim_hasher.update(layout_digest.as_bytes());
    sim_hasher.update(&(compact_root_lb as u64).to_le_bytes());
    sim_hasher.update(&(compact_q as u64).to_le_bytes());
    sim_hasher.update(&(compact_qpow as u64).to_le_bytes());
    sim_hasher.update(&(sim_lfp as u64).to_le_bytes());
    let sim_root_id = *sim_hasher.finalize().as_bytes();
    eprintln!(
      "simulating --compact-root: root=(lb={compact_root_lb}, q={compact_q}, qpow={compact_qpow}, mla=3, lfp={sim_lfp}) min_log={min_log} circuits={num_circuits} claim_len={claim_len} messages={num_messages}",
    );
    derive_circuit_hop_statistics_with_cache_mode(
      sim_circuit,
      mode,
      params,
      options,
      Some(sim_root_id),
      cache_dir.as_deref(),
      cache_mode,
    )?
  } else {
    derive_fixed_root_hop_statistics_with_cache_mode(
      &inner_key,
      &layout,
      mode,
      params,
      options,
      cache_dir.as_deref(),
      cache_mode,
    )?
  };
  let derive_s = derive_start.elapsed().as_secs_f64();
  eprintln!(
    "derived {} hops in {derive_s:.2}s, outer_circuits={}, shrinker_vk={}",
    hops.len(),
    verifier.num_outer_circuits(),
    blake3::Hash::from_bytes(*verifier.vk_digest()),
  );
  for h in &hops {
    eprintln!(
      "  hop {} (final={}): mode={} lb={} q={} qpow={} mla={} lfp={} wr={} circuits={}",
      h.hop,
      h.is_final,
      h.mode.protocol_name(),
      h.params.log_blowup,
      h.params.num_queries,
      h.params.query_proof_of_work_bits,
      h.params.max_log_arity,
      h.params.log_final_poly_len,
      h.zk_randomizer_width,
      h.circuits.len(),
    );
    let is_zk = matches!(h.mode, ShrinkMode::Stark128Zk);
    for (ci, c) in h.circuits.iter().enumerate() {
      let qcols = if is_zk {
        6 * c.quotient_degree + h.zk_randomizer_width
      } else {
        3 * c.quotient_degree
      };
      eprintln!(
        "    circuit[{ci}]: h={} (2^{}) pre={} main={} s2={} qdeg={} (qcols={}) max_deg={} zeros={} lookups={} group={} max_lw={} constr={}",
        c.height,
        if c.height > 0 { c.height.ilog2() } else { 0 },
        c.pre,
        c.main,
        c.stage2,
        c.quotient_degree,
        qcols,
        c.max_degree,
        c.zeros,
        c.lookups,
        c.group,
        c.max_lookup_width,
        c.constraint_count,
      );
    }
  }

  if all_hops {
    println!(
      "[{}]",
      hops
        .iter()
        .map(HopStatistics::to_fri_security_json)
        .collect::<Vec<_>>()
        .join(",")
    );
  } else if let Some(last) = hops.last() {
    println!("{}", last.to_fri_security_json());
  }
  Ok(())
}
