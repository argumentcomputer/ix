//! Derive exact production Endpoint 1 (`IXSTARK6` v2 Plonkish) circuit
//! statistics for `lake exe fri-security` and `soundcalc` directly from the
//! pinned aggregation `.ixa` artifact and bundled `FixedRoot` layout `.ixl`
//! without generating any proof or witness.
//!
//! Usage:
//!   `ep1_statistics AGGREGATE.ixa LAYOUT.ixl [--zk] [--compact] [--blake3-air] [--max-log-height N] [--all-hops]`

use aiur::{
  artifact::Package,
  trace::{
    TracePlan,
    stark::{Backend, Parameters, VerifyingKey},
  },
};
use ix_proof_compression::pipeline::FixedRoot;
use multi_stark::types::Val;
use stark_shrinker::{
  OuterFriParams, PlonkishOptions, derive_fixed_root_hop_statistics,
  envelope::ShrinkMode,
};
use std::path::Path;

fn main() -> Result<(), Box<dyn std::error::Error>> {
  let args: Vec<String> = std::env::args().skip(1).collect();
  let mut positional = Vec::new();
  let mut is_zk = false;
  let mut compact = false;
  let mut blake3_air = false;
  let mut max_log_height: Option<u32> = None;
  let mut all_hops = false;
  let mut i = 0;
  while i < args.len() {
    match args[i].as_str() {
      "--zk" => is_zk = true,
      "--compact" => compact = true,
      "--blake3-air" => blake3_air = true,
      "--all-hops" => all_hops = true,
      "--max-log-height" => {
        i += 1;
        let val = args
          .get(i)
          .ok_or("--max-log-height requires an integer argument")?;
        max_log_height = Some(val.parse::<u32>()?);
      },
      other if other.starts_with("--") => {
        return Err(format!("unknown flag: {other}").into());
      },
      other => positional.push(other),
    }
    i += 1;
  }
  let [ixa_path, layout_path] = positional.as_slice() else {
    return Err(
      "usage: ep1_statistics AGGREGATE.ixa LAYOUT.ixl [--zk] [--compact] [--blake3-air] [--max-log-height N] [--all-hops]"
        .into(),
    );
  };

  let (package, art_digest) = Package::load(Path::new(ixa_path))?;
  let mut program = package.program.check_field::<Val>()?;
  let trace = package.trace.ok_or("aggregation artifact has no circuits")?;
  program.track_depth(&trace)?;
  let plan = TracePlan::new(&program, trace)?;
  let backend = Backend::for_batch_verification(&plan, Parameters::DEFAULT)?;
  let vk_bytes = backend.verifying_key_bytes()?;
  let vk_digest = blake3::hash(&vk_bytes);
  let inner_key = VerifyingKey::from_bytes(&vk_bytes)?;

  let layout_bytes = std::fs::read(layout_path)?;
  let layout_digest = blake3::hash(&layout_bytes);
  let layout = FixedRoot::from_bytes(&layout_bytes)?;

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
  eprintln!(
    "artifact={art_digest} inner_vk={vk_digest} layout={layout_digest} mode={} blake3_air={} max_h=2^{} params=({},{},{},{})",
    mode.protocol_name(),
    options.blake3_air,
    options.max_trace_height.ilog2(),
    params.log_blowup,
    params.num_queries,
    params.commit_proof_of_work_bits,
    params.query_proof_of_work_bits,
  );

  let (hops, verifier) = derive_fixed_root_hop_statistics(
    &inner_key,
    &layout,
    mode,
    params,
    options,
  )?;
  eprintln!(
    "derived {} hops, outer_circuits={}, shrinker_vk={}",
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
        .map(stark_shrinker::HopStatistics::to_fri_security_json)
        .collect::<Vec<_>>()
        .join(",")
    );
  } else if let Some(last) = hops.last() {
    println!("{}", last.to_fri_security_json());
  }
  Ok(())
}
