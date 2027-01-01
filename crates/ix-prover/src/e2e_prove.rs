//! End-to-end Blackwell GPU / CPU proving, static sharding, and Pure `v7`
//! (`F9 00`) vs `v7-zk` (`F9 02`) benchmarking over canonical 64 B `B2M16`
//! `.ixe` bundles (`Init.ixe`, `InitStd.ixe`, `Mathlib.ixe`).
//!
//! Legacy Protocol `v6` (`Fp^3` + BLAKE3) was retired in `Ix 0.6.0`; any
//! `--protocol v6` or `bench-v6-v7` invocation fails closed with an explicit
//! retirement error.

use std::{
  fs,
  path::{Path, PathBuf},
  sync::{Arc, Mutex},
  time::Instant,
};

use aggregate_controller::{
  backend::Backend as _,
  plan::{
    PlanOp, QuadJoinMode, build_statement_specs_with_quad, resolve_quad_joins,
  },
  protocol::ChildKind,
};
use aiur::trace::stark::{ShardFeed, V7Retention, planning::Options};
use ix_common::address::Address;
use ixon::{
  Env,
  shard::{ShardManifest, ShardPlanConfig},
  shard_claim::{inert_users, owned_per_shard, outside_logic_at, shard_check_env_claim},
  witness::claim_context,
};
use multi_stark::types::Val;
use record_pool::RecordPool;
use serde_json::{Value, json};
use stark_verifier::compress_wrap::decode_claims as decode_claims_vals;

use crate::{
  aggregate::{
    FormalV7, FormalV7Config, LaneConfig, V7FormalProof,
    execute_ixvm_claim_record, parse_protocol_mode, prove_lanes_v7,
  },
  load_program,
  protocol::ProtocolMode,
  v7::{
    DEFAULT_V7_SHARD_MAX_ROWS, V7Lever3CMode, V7System, V7ZkSystem,
    configured_v7_kind_max_cells, configured_v7_lever3c_mode,
    configured_v7_params, configured_v7_retention,
    configured_v7_shard_max_rows_for_device, parse_v7_arity, parse_v7_params,
    v7_params_label,
  },
  whir::{
    WhirConfig, WhirDevice, WhirMode, WhirPreset,
    prove_bound_root_d2_with_tier, verify_hop4,
  },
};

fn rss_hwm_mib() -> f64 {
  #[cfg(target_os = "linux")]
  {
    if let Ok(text) = fs::read_to_string("/proc/self/status") {
      for line in text.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:")
          && let Some(kb_str) = rest.split_whitespace().next()
          && let Ok(kb) = kb_str.parse::<f64>()
        {
          return kb / 1024.0;
        }
      }
    }
  }
  0.0
}

fn rss_cur_mib() -> f64 {
  #[cfg(target_os = "linux")]
  {
    if let Ok(text) = fs::read_to_string("/proc/self/status") {
      for line in text.lines() {
        if let Some(rest) = line.strip_prefix("VmRSS:")
          && let Some(kb_str) = rest.split_whitespace().next()
          && let Ok(kb) = kb_str.parse::<f64>()
        {
          return kb / 1024.0;
        }
      }
    }
  }
  0.0
}

fn cuda_vram_info(device: Option<i32>) -> Option<(f64, f64)> {
  #[cfg(feature = "cuda")]
  if let Some(dev) = device
    && let Ok(out) = std::process::Command::new("nvidia-smi")
      .args([
        "--query-gpu=memory.used,memory.total",
        "--format=csv,noheader,nounits",
        "-i",
        &dev.to_string(),
      ])
      .output()
    && out.status.success()
  {
    let line = String::from_utf8_lossy(&out.stdout);
    let mut parts = line.trim().split(',');
    let used = parts.next()?.trim().parse::<f64>().ok()?;
    let total = parts.next()?.trim().parse::<f64>().ok()?;
    return Some((used, total));
  }
  let _ = device;
  None
}

fn release_cuda_if_enabled(device: Option<i32>) {
  if device.is_some() {
    #[cfg(feature = "cuda")]
    multi_stark::cuda::release_device_memory();
  }
}

fn hex_digest64(words: &[u64; 8]) -> String {
  let mut s = String::with_capacity(128);
  for &w in words {
    for b in w.to_le_bytes() {
      use std::fmt::Write as _;
      let _ = write!(s, "{b:02x}");
    }
  }
  s
}

fn parse_device_arg(raw: &str) -> Result<Option<i32>, String> {
  if raw.eq_ignore_ascii_case("cpu") || raw.eq_ignore_ascii_case("none") {
    return Ok(None);
  }
  let id = raw
    .parse::<i32>()
    .map_err(|e| format!("invalid --device {raw:?}: {e}"))?;
  if id < 0 {
    return Err(format!("--device must be >= 0 or cpu, got {id}"));
  }
  Ok(Some(id))
}

fn parse_u32_list(raw: &str) -> Result<Vec<u32>, String> {
  let mut out = Vec::new();
  for part in raw.split(',') {
    let s = part.trim();
    if s.is_empty() {
      continue;
    }
    let id = s
      .parse::<u32>()
      .map_err(|e| format!("invalid shard id {s:?}: {e}"))?;
    out.push(id);
  }
  Ok(out)
}

/// `ix-prover shard ENV.ixe OUT.ixes [--shards N | --max-ram GIB] [--balance PCT] [--ixvm-a]`
pub fn run_shard(mut args: impl Iterator<Item = String>) -> Result<(), String> {
  let mut pos = Vec::new();
  let mut requested_shards: usize = 0;
  let mut ram_gib: u64 = 0;
  let mut balance_pct: u64 = 5;
  let mut ixvm_a = false;
  let mut rebalance = true;

  while let Some(arg) = args.next() {
    match arg.as_str() {
      "--shards" => {
        let s = args.next().ok_or("--shards requires N")?;
        requested_shards = s
          .parse::<usize>()
          .map_err(|e| format!("invalid --shards {s:?}: {e}"))?;
        if requested_shards == 0 {
          return Err("--shards must be positive".into());
        }
      },
      "--max-ram" => {
        let s = args.next().ok_or("--max-ram requires GiB")?;
        ram_gib = s
          .parse::<u64>()
          .map_err(|e| format!("invalid --max-ram {s:?}: {e}"))?;
        if ram_gib == 0 {
          return Err("--max-ram must be positive".into());
        }
      },
      "--balance" => {
        let s = args.next().ok_or("--balance requires percentage")?;
        balance_pct = s
          .parse::<u64>()
          .map_err(|e| format!("invalid --balance {s:?}: {e}"))?;
      },
      "--ixvm-a" => ixvm_a = true,
      "--no-rebalance" => rebalance = false,
      other if other.starts_with('-') => {
        return Err(format!("unknown flag {other} for `ix-prover shard`"));
      },
      other => pos.push(other.to_owned()),
    }
  }
  if pos.len() != 2 {
    return Err(
      "usage: ix-prover shard ENV.ixe OUT.ixes [--shards N | --max-ram GIB] [--balance PCT] [--ixvm-a]"
        .into(),
    );
  }
  if requested_shards > 0 && ram_gib > 0 {
    return Err("--shards and --max-ram are mutually exclusive".into());
  }

  let env_path = Path::new(&pos[0]);
  let out_path = &pos[1];
  let storage_factor = ixon::shard::record_storage_factor(ixvm_a);
  let order = ixon::shard::shard_order_from_env()?;
  let env_target_shards = ixon::shard::target_shards_from_env()?;
  let budget = if ram_gib > 0 {
    usize::try_from(ram_gib.saturating_mul(1u64 << 30)).unwrap_or(usize::MAX)
  } else if requested_shards > 0 || env_target_shards.is_some() {
    0
  } else {
    match aiur::trace::stark::planning::default_budget() {
      Some(bytes) => usize::try_from(bytes).unwrap_or(usize::MAX),
      None => {
        return Err(
          "cannot read MemTotal; pass --max-ram or --shards".into(),
        );
      },
    }
  };
  let budget_gib = u64::try_from(budget >> 30).unwrap_or(u64::MAX);
  let balance = (balance_pct as f64) / 100.0;

  let t0 = Instant::now();
  let env = Env::get_anon_mmap(env_path)?;
  let t_load = t0.elapsed();
  let t1 = Instant::now();
  let profile = ixon::shard::static_block_profile(&env);
  let t_graph = t1.elapsed();

  let num_shards = if requested_shards > 0 {
    requested_shards
  } else if let Some(target) = env_target_shards {
    target
  } else if cfg!(feature = "cuda") {
    let cells =
      usize::try_from(aiur::trace::stark::planning::configured_cells()?)
        .unwrap_or(usize::MAX);
    let gpus = aiur::trace::stark::planning::gpu_count();
    let workspace =
      aggregate_controller::lanes::cell_workspace(cells).unwrap_or(usize::MAX);
    let ixon::shard::RecordShare { share, .. } =
      ixon::shard::record_share(budget, workspace, gpus);
    ixon::shard::gpu_seed_shards_with_factor(&profile, share, storage_factor)
  } else {
    ixon::shard::static_seed_shards(&profile, budget_gib)
  };

  let config = ShardPlanConfig::with_target_shards(num_shards)
    .with_balance(balance)
    .with_order(order)
    .with_ixvm_a(ixvm_a)
    .with_rebalance(rebalance);
  let (mut manifest, report) =
    ixon::shard::shard_static_with_config(&profile, &config, None)?;

  // Merge any shards that own zero claimable constants (e.g., isolated unsafe/
  // partial/inert blocks) into the smallest safe shard so both Rust
  // `prepare_run` and Lean `Ix.Shard.shardsCover` accept the manifest cleanly
  // with 100% DAG-disjoint block coverage.
  let inert = inert_users(&env);
  let blocks_per_shard: Vec<Vec<Address>> =
    manifest.shards.iter().map(|s| s.blocks.clone()).collect();
  let owned_raw = owned_per_shard(&env, &blocks_per_shard)?;
  let claimable_counts: Vec<usize> = owned_raw
    .iter()
    .map(|v| {
      v.iter()
        .filter(|a| !outside_logic_at(&env, a) && !inert.contains(*a))
        .count()
    })
    .collect();
  let unsafe_only: Vec<usize> = claimable_counts
    .iter()
    .enumerate()
    .filter_map(|(i, &c)| (c == 0).then_some(i))
    .collect();
  let merged_unsafe_shards = unsafe_only.len();
  if !unsafe_only.is_empty() {
    let target_idx = claimable_counts
      .iter()
      .enumerate()
      .filter(|&(_, &c)| c > 0)
      .min_by_key(|&(_, &c)| c)
      .map(|(i, _)| i)
      .ok_or("manifest has no shard with claimable constants")?;
    let mut orphan_blocks = Vec::new();
    for &i in &unsafe_only {
      orphan_blocks.extend_from_slice(&manifest.shards[i].blocks);
    }
    manifest.shards[target_idx].blocks.extend(orphan_blocks);
    manifest.shards[target_idx].blocks.sort_unstable();
    let keep: Vec<_> = manifest
      .shards
      .into_iter()
      .enumerate()
      .filter(|(i, _)| claimable_counts[*i] > 0)
      .enumerate()
      .map(|(new_id, (_, mut s))| {
        s.id = u32::try_from(new_id).expect("shard count fits u32");
        s
      })
      .collect();
    manifest.num_shards = u32::try_from(keep.len()).expect("shard count fits u32");
    manifest.shards = keep;
    manifest.tree = None;
    eprintln!(
      "[ix-prover shard] merged {merged_unsafe_shards} unsafe/inert-only shard(s) -> {} claimable shards",
      manifest.shards.len(),
    );
  }
  if let Some(parent) = Path::new(out_path).parent()
    && !parent.as_os_str().is_empty()
  {
    fs::create_dir_all(parent).map_err(|e| e.to_string())?;
  }
  fs::write(out_path, manifest.to_bytes())
    .map_err(|e| format!("write {out_path}: {e}"))?;

  let mut safe_consts = 0usize;
  let mut unsafe_consts = 0usize;
  for entry in env.consts.iter() {
    if outside_logic_at(&env, entry.key()) {
      unsafe_consts += 1;
    } else {
      safe_consts += 1;
    }
  }
  let non_empty_shards =
    manifest.shards.iter().filter(|s| !s.blocks.is_empty()).count();
  eprintln!("[ix-prover shard]\n{report}");
  println!(
    "{}",
    json!({
      "ixe": env_path.display().to_string(),
      "ixes": out_path,
      "total_consts": env.consts.len(),
      "safe_consts": safe_consts,
      "outside_logic_consts": unsafe_consts,
      "inert_consts": inert.len(),
      "merged_unsafe_shards": merged_unsafe_shards,
      "blocks": profile.num_blocks(),
      "edges": profile.num_edges(),
      "requested_shards": num_shards,
      "manifest_shards": manifest.shards.len(),
      "non_empty_shards": non_empty_shards,
      "load_ms": t_load.as_secs_f64() * 1000.0,
      "graph_ms": t_graph.as_secs_f64() * 1000.0,
      "total_ms": t0.elapsed().as_secs_f64() * 1000.0,
      "rss_hwm_mib": rss_hwm_mib(),
    })
  );
  Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum WhirPresetChoice {
  Cdhz25,
  V7J,
  Both,
}

impl WhirPresetChoice {
  fn parse(raw: &str) -> Result<Self, String> {
    match raw.to_ascii_lowercase().as_str() {
      "cdhz25" => Ok(Self::Cdhz25),
      "v7-j" | "v7j" => Ok(Self::V7J),
      "both" => Ok(Self::Both),
      other => Err(format!(
        "invalid --whir-preset {other:?} (expected cdhz25, v7-j, or both)"
      )),
    }
  }

  fn presets(self) -> Vec<WhirPreset> {
    match self {
      Self::Cdhz25 => vec![WhirPreset::Cdhz25],
      Self::V7J => vec![WhirPreset::V7J],
      Self::Both => vec![WhirPreset::Cdhz25, WhirPreset::V7J],
    }
  }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum WhirTerminalChoice {
  Off,
  Zk,
  Transparent,
  Both,
}

impl WhirTerminalChoice {
  fn parse(raw: &str) -> Result<Self, String> {
    match raw.to_ascii_lowercase().as_str() {
      "off" | "none" | "0" => Ok(Self::Off),
      "zk" | "f905" | "v7-whir-128-zk" => Ok(Self::Zk),
      "transparent" | "f904" | "v7-whir-128" => Ok(Self::Transparent),
      "both" => Ok(Self::Both),
      other => Err(format!(
        "invalid --whir-terminal {other:?} (expected zk, transparent, both, or off)"
      )),
    }
  }

  fn is_enabled(self) -> bool {
    !matches!(self, Self::Off)
  }
}

// A bridged run emits two envelopes. Charge the terminal prover stats and
// the whole run's wall time only once. The bridge has no separate prover
// timer here, but its independent verification is measured on its own row.
enum TerminalWhirTiming {
  Measured { prove_ms: f64, wall_ms: f64 },
  SharedBridge,
}

impl TerminalWhirTiming {
  fn charge(self, tag: &str) -> (f64, f64, Option<String>) {
    match self {
      Self::Measured { prove_ms, wall_ms } => (prove_ms, wall_ms, None),
      Self::SharedBridge => (0.0, 0.0, Some(format!("terminal_whir_{tag}_zk.bin"))),
    }
  }
}

#[allow(clippy::too_many_arguments)]
fn compress_root_to_terminal_whir(
  log_tag: &str,
  out_dir: &Path,
  device: Option<i32>,
  aggr_vk: &[u8],
  claims_bytes: &[u8],
  proof_bytes: &[u8],
  shard_count: usize,
  hop25_bundle: Option<&crate::hop25::Hop25BundleDir>,
  whir_terminal: WhirTerminalChoice,
  whir_preset: WhirPresetChoice,
  whir_qpow_override: Option<usize>,
  require_pinned_vk: bool,
  explicit_hop3_tier: Option<crate::whir_d2::Hop3Tier>,
) -> Result<(Option<Value>, Vec<Value>), String> {
  if !whir_terminal.is_enabled() {
    return Ok((None, Vec::new()));
  }
  release_cuda_if_enabled(device);

  let (eff_vk, eff_claims, eff_proof, eff_shards, hop25_report) =
    if let Some(bundle) = hop25_bundle {
      if shard_count != 1 {
        return Err(format!(
          "Hop 2.5 requires a 1-shard Pure v7 root proof, got {shard_count} shards"
        ));
      }
      let spill_dir = crate::aggregate::resolve_prover_spill_dir()?;
      let t_h25 = Instant::now();
      let h25 = crate::hop25::prove_hop25_for_root(
        bundle,
        claims_bytes,
        proof_bytes,
        device,
        spill_dir,
        stark_shrinker::TILING2_V7_DEFAULT_PARAMS,
      )?;
      let h25_wall_s = t_h25.elapsed().as_secs_f64();

      fs::write(out_dir.join("hop25.vk.bin"), &h25.hop25_vk_bytes)
        .map_err(|e| e.to_string())?;
      fs::write(out_dir.join("hop25_claims.bin"), &h25.hop25_claims_bytes)
        .map_err(|e| e.to_string())?;
      fs::write(out_dir.join("hop25_v7_proof.bin"), &h25.hop25_proof_bytes)
        .map_err(|e| e.to_string())?;
      fs::write(out_dir.join("hop25_v7_envelope.bin"), &h25.hop25_f900_envelope)
        .map_err(|e| e.to_string())?;

      let hex_bytes = |b: &[u8; 64]| {
        let mut s = String::with_capacity(128);
        for &byte in b {
          use std::fmt::Write as _;
          let _ = write!(s, "{byte:02x}");
        }
        s
      };
      let h25_vk64_hex = hex_bytes(&h25.hop25_vk_digest_64);
      let inner_cd_hex = hex_bytes(&h25.inner_claim_digest_64);
      let h25_cd_hex = hex_bytes(&h25.hop25_claim_digest_64);
      let vram_after_h25 = cuda_vram_info(device);
      eprintln!(
        "[{log_tag}] Hop 2.5 (n_circ={}, total_nodes={}, vk64={}..): exec={:.1}ms trace={:.1}ms prep={:.1}ms pack={:.1}ms prove={:.1}ms verify={:.1}ms wall={:.2}s | proof={} B env={} B | rss_hwm={:.1} MiB",
        h25.vk_stats.n_circ,
        h25.vk_stats.total_nodes,
        &h25_vk64_hex[..16],
        h25.exec_ms,
        h25.trace_ms,
        h25.prepare_ms,
        h25.pack_ms,
        h25.prove_ms,
        h25.verify_ms,
        h25_wall_s,
        h25.hop25_proof_bytes.len(),
        h25.hop25_f900_envelope.len(),
        rss_hwm_mib(),
      );
      let report = json!({
        "bundle_dir": bundle.root.display().to_string(),
        "hop25_vk_bytes": h25.hop25_vk_bytes.len(),
        "hop25_vk_digest_64": h25_vk64_hex,
        "inner_claim_digest_64": inner_cd_hex,
        "hop25_claim_digest_64": h25_cd_hex,
        "hop25_proof_bytes": h25.hop25_proof_bytes.len(),
        "hop25_f900_envelope_bytes": h25.hop25_f900_envelope.len(),
        "num_circuits": h25.vk_stats.n_circ,
        "total_nodes": h25.vk_stats.total_nodes,
        "total_zeros": h25.vk_stats.total_zeros,
        "total_lookups": h25.vk_stats.total_lookups,
        "total_lookup_args": h25.vk_stats.total_lookup_args,
        "max_width": h25.vk_stats.max_width,
        "max_leaf_vals": h25.vk_stats.max_leaf_vals,
        "hop3_witness_scalar_len": h25.hop3_witness_scalar_len,
        "hop3_witness_ext_len": h25.hop3_witness_ext_len,
        "exec_ms": h25.exec_ms,
        "trace_ms": h25.trace_ms,
        "prepare_ms": h25.prepare_ms,
        "pack_ms": h25.pack_ms,
        "prove_ms": h25.prove_ms,
        "verify_ms": h25.verify_ms,
        "wall_s": h25_wall_s,
        "rss_hwm_mib": rss_hwm_mib(),
        "vram_after_drop_mib": vram_after_h25.map(|(u, _)| u),
      });
      (
        h25.hop25_vk_bytes,
        h25.hop25_claims_bytes,
        h25.hop25_proof_bytes,
        1usize,
        Some(report),
      )
    } else {
      (
        aggr_vk.to_vec(),
        claims_bytes.to_vec(),
        proof_bytes.to_vec(),
        shard_count,
        None,
      )
    };

  release_cuda_if_enabled(device);
  let resolved_tier = match explicit_hop3_tier {
    Some(ov) => ov,
    None => {
      let (steps, needed_macro, tier) =
        crate::whir_d2::select_minimal_hop3_tier_for_v7_batch(
          &eff_vk, &eff_proof, eff_shards, true,
        )
        .map_err(|e| e.to_string())?;
      eprintln!(
        "[{log_tag}] Hop 3 auto-tier: steps={steps}, needed_macro={needed_macro} -> tier={} (m={})",
        tier.name(),
        tier.hop3_whir_params().log_n,
      );
      tier
    },
  };
  let hop3_tier_override = Some(resolved_tier);
  let wdev = WhirDevice::from_option(device);
  let expected_inner_vk64 =
    crate::whir_d2::extract_v7_vk_auth64_from_key_bytes(&eff_vk, true)
      .map_err(|e| e.to_string())?;
  let expected_claim_digest64 = crate::whir_d2::v7_claim_digest64_from_bincode(&eff_claims)
    .map_err(|e| e.to_string())?;

  let verify_and_record = |preset: WhirPreset,
                           wmode: WhirMode,
                           wcfg: &WhirConfig,
                           env_bytes: &[u8],
                           expected_root0: Option<[u64; 8]>,
                           timing: TerminalWhirTiming,
                           qpow_used: usize,
                           source: &str|
   -> Result<Value, String> {
    let hdr = crate::whir_d2::WhirEnvelopeHeaderV2::decode(env_bytes, true, true)
      .map_err(|e| format!("decode terminal WHIR header: {e}"))?;
    if hdr.inner_vk_digest_64 != expected_inner_vk64 {
      return Err("CertiWHIR envelope inner_vk_digest_64 mismatch".into());
    }
    if hdr.claim_digest_64 != expected_claim_digest64 {
      return Err("CertiWHIR envelope claim_digest_64 mismatch".into());
    }
    let (vroot, vms) = verify_hop4(wcfg, env_bytes)?;
    if let Some(exp_r0) = expected_root0
      && vroot != exp_r0
    {
      return Err("CertiWHIR verify root0 mismatch".into());
    }
    let mut bad = env_bytes.to_vec();
    if let Some(last) = bad.last_mut() {
      *last ^= 1;
    }
    if verify_hop4(wcfg, &bad).is_ok() {
      return Err("CONTROL FAILED: CertiWHIR accepted tampered proof".into());
    }
    let other_mode = match wmode {
      WhirMode::Transparent => WhirMode::Zk,
      WhirMode::Zk => WhirMode::Transparent,
    };
    let other_qpow =
      usize::from(preset.to_d2_preset().expected_prod_query_pow_bits(other_mode.is_zk()));
    let other_cfg = WhirConfig::from_preset(preset, other_mode, other_qpow);
    if verify_hop4(&other_cfg, env_bytes).is_ok() {
      return Err("CONTROL FAILED: CertiWHIR accepted wrong mode".into());
    }
    let tag = match preset {
      WhirPreset::Cdhz25 => "cdhz25",
      WhirPreset::V7J => "v7j",
    };
    let mode_tag = if wmode.is_zk() { "zk" } else { "transparent" };
    let fname = format!("terminal_whir_{tag}_{mode_tag}.bin");
    let (prove_ms, wall_ms, shared_with) = timing.charge(tag);
    let timing_scope = if shared_with.is_some() { "shared" } else { "measured" };
    fs::write(out_dir.join(&fname), env_bytes).map_err(|e| e.to_string())?;
    let mode_cap = wmode.max_envelope_bytes();
    eprintln!(
      "[{log_tag}] Option D2 CertiWHIR {} {} (dev={}, tier={}, src={source}, timing={timing_scope}): {} B ({:.2} KiB < {} B), prove={:.1}ms, wall={:.1}ms, verify={:.2}ms, tamper=REJECT",
      preset.name(),
      wmode.label(),
      wdev.label(),
      hdr.hop3_tier.name(),
      env_bytes.len(),
      env_bytes.len() as f64 / 1024.0,
      mode_cap,
      prove_ms,
      wall_ms,
      vms,
    );
    Ok(json!({
      "file": fname,
      "source": source,
      "timing_scope": timing_scope,
      "shared_timing_with_file": shared_with,
      "preset": preset.name(),
      "mode": wmode.label(),
      "hop3_tier": hdr.hop3_tier.name(),
      "via_m24_bridge": hdr.via_m24_bridge,
      "log_n": hdr.log_n,
      "qpow": qpow_used,
      "device": wdev.label(),
      "proof_bytes": env_bytes.len(),
      "proof_kib": env_bytes.len() as f64 / 1024.0,
      "under_mode_cap": env_bytes.len() < mode_cap,
      "prove_ms": prove_ms,
      "wall_ms": wall_ms,
      "verify_ms": vms,
      "root0_hex": hex_digest64(&vroot),
      "inner_vk_digest_64": crate::whir_d2::digest64_to_hex(&hdr.inner_vk_digest_64),
      "claim_digest_64": crate::whir_d2::digest64_to_hex(&hdr.claim_digest_64),
      "tamper_rejected": true,
      "cross_mode_rejected": true,
    }))
  };

  let mut whir_reports = Vec::new();
  for preset in whir_preset.presets() {
    let tier = match hop3_tier_override {
      Some(ov) => ov,
      None => crate::whir_d2::Hop3Tier::select_for_shards(eff_shards)
        .map_err(|e| e.to_string())?,
    };
    let modes_to_run: Vec<WhirMode> = match whir_terminal {
      WhirTerminalChoice::Off => Vec::new(),
      WhirTerminalChoice::Zk => vec![WhirMode::Zk],
      WhirTerminalChoice::Transparent => vec![WhirMode::Transparent],
      WhirTerminalChoice::Both => {
        if !matches!(tier, crate::whir_d2::Hop3Tier::Shard1) {
          // Bridged ZK emits BOTH the final `F9 05` ZK (`m=23`) AND standalone
          // `Hop 4a` `F9 04` Transparent (`m=24`) from the exact same `Hop 3` pass!
          vec![WhirMode::Zk]
        } else {
          vec![WhirMode::Zk, WhirMode::Transparent]
        }
      },
    };
    let mut emitted_transparent = false;
    for wmode in modes_to_run {
      let locked_qpow: usize =
        if !wmode.is_zk() && !matches!(tier, crate::whir_d2::Hop3Tier::Shard1) {
          usize::from(crate::whir_d2::WHIR_PROD_M24_TRANS_QPOW)
        } else {
          usize::from(preset.to_d2_preset().expected_prod_query_pow_bits(wmode.is_zk()))
        };
      let effective_qpow = whir_qpow_override.unwrap_or(locked_qpow);
      let wcfg = WhirConfig::from_preset(preset, wmode, effective_qpow)
        .with_device(wdev);
      let fresh_seed = if wmode.is_zk() {
        Some(crate::whir_d2::fill_os_csprng_seed()?)
      } else {
        None
      };
      let t_w = Instant::now();
      let wproof = prove_bound_root_d2_with_tier(
        &wcfg,
        &eff_vk,
        &eff_claims,
        &eff_proof,
        eff_shards,
        fresh_seed.as_ref().map(|s| s.as_slice()),
        require_pinned_vk,
        hop3_tier_override,
      )?;
      let w_wall_ms = t_w.elapsed().as_secs_f64() * 1000.0;
      whir_reports.push(verify_and_record(
        preset,
        wmode,
        &wcfg,
        &wproof.proof,
        Some(wproof.root0),
        TerminalWhirTiming::Measured { prove_ms: wproof.stats.prove_ms, wall_ms: w_wall_ms },
        wproof.params.query_pow_bits,
        if wmode.is_zk() { "hop4b-zk" } else { "hop4-trans" },
      )?);
      if !wmode.is_zk() {
        emitted_transparent = true;
      }
      if whir_terminal == WhirTerminalChoice::Both
        && !emitted_transparent
        && let Some(ref trans_env) = wproof.hop4a_transparent_proof
      {
        let trans_qpow = usize::from(crate::whir_d2::WHIR_PROD_M24_TRANS_QPOW);
        let trans_cfg = WhirConfig::from_preset(
          preset,
          WhirMode::Transparent,
          trans_qpow,
        )
        .with_device(wdev);
        whir_reports.push(verify_and_record(
          preset,
          WhirMode::Transparent,
          &trans_cfg,
          trans_env,
          None,
          TerminalWhirTiming::SharedBridge,
          trans_qpow,
          "hop4a-trans-from-bridge",
        )?);
        emitted_transparent = true;
      }
      release_cuda_if_enabled(device);
    }
  }

  Ok((hop25_report, whir_reports))
}

/// `ix-prover e2e-prove --ixe ENV.ixe --ixes MANIFEST.ixes --ixvm IXVM.ixa --aggr AGGR.ixa --out-dir DIR ...`
#[allow(clippy::too_many_lines)]
pub fn run_e2e_prove(
  mut args: impl Iterator<Item = String>,
) -> Result<(), String> {
  let mut ixe_path: Option<PathBuf> = None;
  let mut ixes_path: Option<PathBuf> = None;
  let mut ixvm_path: Option<PathBuf> = None;
  let mut aggr_path: Option<PathBuf> = None;
  let mut out_dir: Option<PathBuf> = None;
  let mut store_dir: Option<PathBuf> = None;
  let mut protocol = ProtocolMode::V7;
  let mut lanes: usize = 1;
  let mut device: Option<i32> = if cfg!(feature = "cuda") { Some(0) } else { None };
  let mut max_ram_gib: usize = 0;
  let mut exec_jobs: usize = 0;
  let mut structural_above: usize = 0;
  let mut quad_joins: Option<QuadJoinMode> = None;
  let mut assume_binding = true;
  let mut use_cache = true;
  let mut fresh = false;
  let mut claims_only = false;
  let mut select: Option<Vec<u32>> = None;
  let mut whir_terminal = WhirTerminalChoice::Zk;
  let mut whir_preset = WhirPresetChoice::Both;
  let mut whir_qpow_override: Option<usize> = None;
  let mut hop25_dir: Option<PathBuf> = None;
  let mut disable_hop25 = false;
  let mut require_pinned_vk = true;
  let mut v7_params = configured_v7_params()?;
  let mut v7_max_cells: Option<u64> = None;
  let mut v7_leaf_max_cells: Option<u64> =
    configured_v7_kind_max_cells("IX_V7_LEAF_MAX_CELLS")?;
  let mut v7_aggr_max_cells: Option<u64> =
    configured_v7_kind_max_cells("IX_V7_AGGR_MAX_CELLS")?;
  let mut lever3c = configured_v7_lever3c_mode()?;
  let mut shard_max_rows_override: Option<usize> = None;
  let mut shard_max_rows_leaf: Option<usize> =
    configured_v7_kind_max_cells("IX_V7_LEAF_MAX_ROWS")?
      .map(|n| usize::try_from(n).map_err(|_| "IX_V7_LEAF_MAX_ROWS overflow".to_owned()))
      .transpose()?;
  let mut shard_max_rows_aggr: Option<usize> =
    configured_v7_kind_max_cells("IX_V7_AGGR_MAX_ROWS")?
      .map(|n| usize::try_from(n).map_err(|_| "IX_V7_AGGR_MAX_ROWS overflow".to_owned()))
      .transpose()?;
  let mut retention = configured_v7_retention().unwrap_or(V7Retention::Drop);

  while let Some(arg) = args.next() {
    match arg.as_str() {
      "--ixe" => ixe_path = Some(PathBuf::from(args.next().ok_or("--ixe requires path")?)),
      "--ixes" => ixes_path = Some(PathBuf::from(args.next().ok_or("--ixes requires path")?)),
      "--ixvm" => ixvm_path = Some(PathBuf::from(args.next().ok_or("--ixvm requires path")?)),
      "--aggr" => aggr_path = Some(PathBuf::from(args.next().ok_or("--aggr requires path")?)),
      "--out-dir" => out_dir = Some(PathBuf::from(args.next().ok_or("--out-dir requires dir")?)),
      "--store-dir" => store_dir = Some(PathBuf::from(args.next().ok_or("--store-dir requires dir")?)),
      "--protocol" => {
        let s = args.next().ok_or("--protocol requires v7|v7-zk")?;
        protocol = parse_protocol_mode(&s)?;
      },
      "--v7-arity" => {
        let s = args.next().ok_or("--v7-arity requires 16|8")?;
        v7_params = parse_v7_arity(&s)?;
      },
      "--v7-params" => {
        let s = args.next().ok_or("--v7-params requires arity16|arity8|ep1")?;
        v7_params = parse_v7_params(&s)?;
      },
      "--v7-max-cells" => {
        let s = args.next().ok_or("--v7-max-cells requires N")?;
        let n: u64 = s
          .parse()
          .map_err(|e| format!("invalid --v7-max-cells {s:?}: {e}"))?;
        if n == 0 {
          return Err("--v7-max-cells must be positive".into());
        }
        v7_max_cells = Some(n);
      },
      "--v7-leaf-max-cells" => {
        let s = args.next().ok_or("--v7-leaf-max-cells requires N")?;
        let n: u64 = s
          .parse()
          .map_err(|e| format!("invalid --v7-leaf-max-cells {s:?}: {e}"))?;
        if n == 0 {
          return Err("--v7-leaf-max-cells must be positive".into());
        }
        v7_leaf_max_cells = Some(n);
      },
      "--v7-aggr-max-cells" => {
        let s = args.next().ok_or("--v7-aggr-max-cells requires N")?;
        let n: u64 = s
          .parse()
          .map_err(|e| format!("invalid --v7-aggr-max-cells {s:?}: {e}"))?;
        if n == 0 {
          return Err("--v7-aggr-max-cells must be positive".into());
        }
        v7_aggr_max_cells = Some(n);
      },
      "--lever3c" => {
        let s = args.next().ok_or("--lever3c requires off|ld23|ld24")?;
        lever3c = V7Lever3CMode::parse(&s)?;
      },
      "--lanes" => {
        let s = args.next().ok_or("--lanes requires N")?;
        lanes = s.parse().map_err(|e| format!("invalid --lanes {s:?}: {e}"))?;
      },
      "--device" => {
        let s = args.next().ok_or("--device requires D or cpu")?;
        device = parse_device_arg(&s)?;
      },
      "--max-ram-gib" | "--max-ram" => {
        let s = args.next().ok_or("--max-ram-gib requires G")?;
        max_ram_gib = s.parse().map_err(|e| format!("invalid --max-ram-gib {s:?}: {e}"))?;
      },
      "--exec-jobs" => {
        let s = args.next().ok_or("--exec-jobs requires J")?;
        exec_jobs = s.parse().map_err(|e| format!("invalid --exec-jobs {s:?}: {e}"))?;
      },
      "--structural-above" => {
        let s = args.next().ok_or("--structural-above requires N")?;
        structural_above =
          s.parse().map_err(|e| format!("invalid --structural-above {s:?}: {e}"))?;
      },
      "--quad-joins" => {
        let s = args.next().ok_or("--quad-joins requires off|hybrid|full")?;
        quad_joins = Some(QuadJoinMode::parse(&s)?);
      },
      "--assume-binding" => assume_binding = true,
      "--no-assume-binding" => assume_binding = false,
      "--no-cache" => use_cache = false,
      "--fresh" => fresh = true,
      "--claims-only" => claims_only = true,
      "--select" => {
        let s = args.next().ok_or("--select requires comma-separated shard ids")?;
        select = Some(parse_u32_list(&s)?);
      },
      "--whir-terminal" => {
        let s = args
          .next()
          .ok_or("--whir-terminal requires zk|transparent|both|off")?;
        whir_terminal = WhirTerminalChoice::parse(&s)?;
      },
      "--hop25-dir" => {
        hop25_dir = Some(PathBuf::from(args.next().ok_or("--hop25-dir requires DIR")?));
      },
      "--no-hop25" => disable_hop25 = true,
      "--require-pinned-vk" => require_pinned_vk = true,
      "--allow-unpinned-vk" => require_pinned_vk = false,
      "--whir-preset" => {
        let s = args.next().ok_or("--whir-preset requires cdhz25|v7-j|both")?;
        whir_preset = WhirPresetChoice::parse(&s)?;
      },
      "--whir-qpow" => {
        let s = args.next().ok_or("--whir-qpow requires N")?;
        whir_qpow_override =
          Some(s.parse().map_err(|e| format!("invalid --whir-qpow {s:?}: {e}"))?);
      },
      "--shard-max-rows" => {
        let s = args.next().ok_or("--shard-max-rows requires N")?;
        shard_max_rows_override =
          Some(s.parse().map_err(|e| format!("invalid --shard-max-rows {s:?}: {e}"))?);
      },
      "--v7-leaf-max-rows" => {
        let s = args.next().ok_or("--v7-leaf-max-rows requires N")?;
        shard_max_rows_leaf =
          Some(s.parse().map_err(|e| format!("invalid --v7-leaf-max-rows {s:?}: {e}"))?);
      },
      "--v7-aggr-max-rows" => {
        let s = args.next().ok_or("--v7-aggr-max-rows requires N")?;
        shard_max_rows_aggr =
          Some(s.parse().map_err(|e| format!("invalid --v7-aggr-max-rows {s:?}: {e}"))?);
      },
      "--retention" => {
        let s = args.next().ok_or("--retention requires drop|retain|drop-all")?;
        retention = match s.to_ascii_lowercase().as_str() {
          "drop" => V7Retention::Drop,
          "retain" => V7Retention::Retain,
          "drop-all" | "drop_all" => V7Retention::DropAll,
          other => return Err(format!("invalid --retention {other:?}")),
        };
      },
      other => return Err(format!("unknown flag {other} for `ix-prover e2e-prove`")),
    }
  }
  let shard_max_rows = match shard_max_rows_override {
    Some(r) => r,
    None => lever3c.default_max_rows().unwrap_or_else(|| {
      configured_v7_shard_max_rows_for_device(device)
        .unwrap_or(DEFAULT_V7_SHARD_MAX_ROWS)
    }),
  };
  if v7_max_cells.is_none()
    && let Some(l3c_cells) = lever3c.default_max_cells()
  {
    v7_max_cells = Some(l3c_cells);
  }

  let ixe_path = ixe_path.ok_or("--ixe is required")?;
  let ixes_path = ixes_path.ok_or("--ixes is required")?;
  let ixvm_path = ixvm_path.ok_or("--ixvm is required")?;
  let aggr_path = aggr_path.ok_or("--aggr is required")?;
  let out_dir = out_dir.ok_or("--out-dir is required")?;
  fs::create_dir_all(&out_dir).map_err(|e| format!("mkdir {}: {e}", out_dir.display()))?;
  let store_dir = store_dir.unwrap_or_else(|| out_dir.join("store"));
  fs::create_dir_all(&store_dir)
    .map_err(|e| format!("mkdir {}: {e}", store_dir.display()))?;

  let t_total = Instant::now();
  let t_load = Instant::now();
  // Overlap `.ixe` mmap + safe-constant scan with `ixvm.ixa` and `aggr.ixa`
  // program loading / trace-plan construction to cut cold startup time.
  let (env, manifest, safe_consts, unsafe_consts, ixvm_prog, aggr_prog) =
    std::thread::scope(|s| -> Result<_, String> {
      let ixvm_h = s.spawn(|| load_program(&ixvm_path));
      let aggr_h = s.spawn(|| load_program(&aggr_path));
      let manifest_h = s.spawn(|| -> Result<ShardManifest, String> {
        let manifest_bytes = fs::read(&ixes_path)
          .map_err(|e| format!("read {}: {e}", ixes_path.display()))?;
        ShardManifest::from_bytes(&manifest_bytes)
      });
      let env = Env::get_anon_mmap(&ixe_path)?;
      let keys: Vec<Address> =
        env.consts.iter().map(|entry| entry.key().clone()).collect();
      use rayon::prelude::*;
      let (safe_consts, unsafe_consts) = keys
        .par_iter()
        .map(|k| if outside_logic_at(&env, k) { (0usize, 1usize) } else { (1usize, 0usize) })
        .reduce(|| (0, 0), |a, b| (a.0 + b.0, a.1 + b.1));
      let manifest = manifest_h
        .join()
        .map_err(|_| "manifest loader thread panicked".to_string())??;
      let ixvm_prog = ixvm_h
        .join()
        .map_err(|_| "ixvm loader thread panicked".to_string())??;
      let aggr_prog = aggr_h
        .join()
        .map_err(|_| "aggr loader thread panicked".to_string())??;
      Ok((env, manifest, safe_consts, unsafe_consts, ixvm_prog, aggr_prog))
    })?;
  let non_empty_shards =
    manifest.shards.iter().filter(|s| !s.blocks.is_empty()).count();
  let load_ms = t_load.elapsed().as_secs_f64() * 1000.0;
  eprintln!(
    "[e2e-prove] loaded ixe={} ({} consts: {} safe, {} outside-logic), manifest={} shards ({} non-empty), ixvm={} ({}), aggr={} ({}) in {:.1}ms",
    ixe_path.display(),
    env.consts.len(),
    safe_consts,
    unsafe_consts,
    manifest.shards.len(),
    non_empty_shards,
    ixvm_path.display(),
    ixvm_prog.executor_name(),
    aggr_path.display(),
    aggr_prog.executor_name(),
    load_ms,
  );

  // Protocol v7 recursive aggregation records (especially k=4 QuadJoin) reach
  // 34–48 GiB, exceeding `aggregate_controller`'s legacy 48 GiB/lane (30.4 GiB
  // record) default on large-RAM hosts. When `--max-ram-gib` is omitted on v7,
  // auto-size up to 75% of effective total RAM (capped at 180 GiB per lane) so
  // QuadJoin and Depth 0..5+ run cleanly out of the box with 25% OS headroom.
  let effective_max_ram_bytes = if max_ram_gib > 0 {
    max_ram_gib.saturating_mul(1usize << 30)
  } else {
    record_pool::host::total_memory()
      .map(|total_ram| {
        let target = (total_ram / 4).saturating_mul(3);
        let cap = (180usize << 30).saturating_mul(lanes.max(1));
        target.min(cap)
      })
      .or_else(|| {
        aiur::trace::stark::planning::default_budget().map(|half_ram| {
          let target = half_ram.saturating_mul(3) / 2;
          let cap = (180u64 << 30).saturating_mul(lanes.max(1) as u64);
          usize::try_from(target.min(cap)).unwrap_or(usize::MAX)
        })
      })
      .unwrap_or(0)
  };

  let lane_cfg = LaneConfig {
    manifest: ixes_path.clone(),
    lanes,
    device,
    max_ram_bytes: effective_max_ram_bytes,
    exec_jobs,
    structural_above,
    quad_joins,
    use_cache,
    use_index: use_cache,
    fresh,
    out_manifest: None,
    claims_only,
    select,
    assume_binding,
    binding_proof: None,
    options: Options::default(),
    store_dir: Some(store_dir.clone()),
  };

  let summary = match protocol {
    ProtocolMode::V7 | ProtocolMode::V7Zk => {
      // P1-1: Draw fresh OS CSPRNG entropy per ZK proof (`zk_seed: None`), never a hardcoded constant!
      let v7_cfg = FormalV7Config {
        params: v7_params,
        mode: protocol,
        terminal_whir: None,
        shard_max_cells: v7_max_cells,
        shard_max_cells_leaf: v7_leaf_max_cells,
        shard_max_cells_aggr: v7_aggr_max_cells,
        shard_max_rows,
        shard_max_rows_leaf,
        shard_max_rows_aggr,
        retention,
        zk_seed: None,
      };
      let t_run = Instant::now();
      let bundle = prove_lanes_v7(&lane_cfg, v7_cfg.clone(), &env, &ixvm_prog, &aggr_prog)?;
      let prove_wall_s = t_run.elapsed().as_secs_f64();

      fs::write(out_dir.join("ixvm.vk.bin"), &bundle.ixvm_vk)
        .map_err(|e| e.to_string())?;
      fs::write(out_dir.join("aggr.vk.bin"), &bundle.aggr_vk)
        .map_err(|e| e.to_string())?;
      if let Some(ref zk_vk) = bundle.aggr_zk_vk {
        fs::write(out_dir.join("aggr_zk.vk.bin"), zk_vk)
          .map_err(|e| e.to_string())?;
      }
      fs::write(out_dir.join("root_claim.bin"), &bundle.root_claim_bytes)
        .map_err(|e| e.to_string())?;
      fs::write(out_dir.join("root_claims.bin"), &bundle.root_outer_claims_bytes)
        .map_err(|e| e.to_string())?;
      fs::write(out_dir.join("root_v7_proof.bin"), &bundle.root_v7_proof_bytes)
        .map_err(|e| e.to_string())?;

      let mut v7_verify_ms = 0.0f64;
      let mut v7_env_bytes = 0usize;
      let mut v7_tamper_rejected = false;

      if let Some(ref env_bytes) = bundle.root_v7_envelope {
        v7_env_bytes = env_bytes.len();
        fs::write(out_dir.join("root_v7_envelope.bin"), env_bytes)
          .map_err(|e| e.to_string())?;
        // Full Rust verification + tamper negative controls on root F9 00 envelope!
        let t_v = Instant::now();
        let (sys, params) = stark_verifier::v7::v7_vk_from_bytes(&bundle.aggr_vk)?;
        let (hdr, proof) = stark_shrinker::v7::decode_v7_envelope(env_bytes)?;
        if hdr.params != params || hdr.shrinker_vk_digest_64 != sys.vk_digest_64 {
          return Err("root v7 envelope header mismatch".into());
        }
        let claim_vals = decode_claims_vals(&bundle.root_outer_claims_bytes)?;
        if hdr.claim_digest_64 != stark_verifier::v7::v7_claim_digest_64(&claim_vals) {
          return Err("root v7 envelope claim_digest_64 mismatch".into());
        }
        let slices: Vec<&[Val]> = claim_vals.iter().map(Vec::as_slice).collect();
        sys
          .verify_batch_statement(&slices, &proof.preamble.messages, &proof)
          .map_err(|e| format!("root v7 verify failed: {e:?}"))?;
        v7_verify_ms = t_v.elapsed().as_secs_f64() * 1000.0;

        // Tamper negative control: flip 1 bit in body.
        let mut bad = env_bytes.clone();
        let mid = stark_shrinker::v7::V7_HEADER_LEN
          + (bad.len() - stark_shrinker::v7::V7_HEADER_LEN) / 2;
        bad[mid] ^= 1;
        v7_tamper_rejected = match stark_shrinker::v7::decode_v7_envelope(&bad) {
          Err(_) => true,
          Ok((_, bp)) => sys
            .verify_batch_statement(&slices, &bp.preamble.messages, &bp)
            .is_err(),
        };
        if !v7_tamper_rejected {
          return Err("CONTROL FAILED: root v7 verifier accepted tampered proof".into());
        }
        if stark_shrinker::v7::decode_v7_zk_envelope(env_bytes).is_ok() {
          return Err("CONTROL FAILED: v7-zk decoder accepted F9 00".into());
        }
      }

      let mut v7zk_env_bytes = 0usize;
      if let Some(ref zk_env) = bundle.root_v7_zk_envelope {
        v7zk_env_bytes = zk_env.len();
        fs::write(out_dir.join("root_v7_zk_envelope.bin"), zk_env)
          .map_err(|e| e.to_string())?;
        let _ = stark_shrinker::v7::decode_v7_zk_envelope(zk_env)?;
      }

      // Bound Option D2 CertiWHIR (`Hop 2.5 -> Hop 3 -> Hop 4a -> Hop 4b`, Option A `m_4 = 23`) terminal proofs!
      let mut whir_reports = Vec::new();
      let mut root_shrink_report: Option<Value> = None;
      let mut hop25_report: Option<Value> = None;
      if whir_terminal.is_enabled() {
        let pb_root = whir_prover::decode_v7_pinned_batch_proof(&bundle.root_v7_proof_bytes)
          .map_err(|e| format!("decode root v7 batch proof for Option D2: {e:?}"))?;
        let initial_shards = pb_root.headers.len();
        let (whir_root_bytes, whir_claims_bytes, shard_count) =
          if initial_shards > 1 {
            let shrunk = shrink_root_for_whir(
              &ixvm_prog,
              &aggr_prog,
              device,
              lane_cfg.max_ram_bytes,
              v7_cfg.clone(),
              &bundle.root_claim_bytes,
              &bundle.root_outer_claims_bytes,
              &bundle.root_v7_proof_bytes,
              initial_shards,
              &out_dir,
            )?;
            root_shrink_report = Some(json!({
              "initial_shards": initial_shards,
              "final_shards": shrunk.final_shards,
              "hop_shards": shrunk.hop_shards,
              "wall_s": shrunk.wall_s,
              "proof_bytes": shrunk.proof_bytes.len(),
              "envelope_bytes": shrunk.envelope_bytes.as_ref().map_or(0, Vec::len),
            }));
            (shrunk.proof_bytes, shrunk.claims_bytes, shrunk.final_shards)
          } else {
            (
              bundle.root_v7_proof_bytes.clone(),
              bundle.root_outer_claims_bytes.clone(),
              initial_shards,
            )
          };
        let resolved_hop25 = if disable_hop25 {
          None
        } else {
          crate::hop25::Hop25BundleDir::resolve(
            hop25_dir.as_deref(),
            Some(&aggr_path),
          )?
        };
        let (h25_rep, w_reps) = compress_root_to_terminal_whir(
          "e2e-prove",
          &out_dir,
          device,
          &bundle.aggr_vk,
          &whir_claims_bytes,
          &whir_root_bytes,
          shard_count,
          resolved_hop25.as_ref(),
          whir_terminal,
          whir_preset,
          whir_qpow_override,
          require_pinned_vk,
          None,
        )?;
        hop25_report = h25_rep;
        whir_reports = w_reps;
      }

      let vram = cuda_vram_info(device);
      json!({
        "protocol": protocol.label(),
        "v7_params_label": v7_params_label(v7_params),
        "v7_params": {
          "log_blowup": v7_params.log_blowup,
          "max_log_arity": v7_params.max_log_arity,
          "log_final_poly_len": v7_params.log_final_poly_len,
          "num_queries": v7_params.num_queries,
          "commit_pow_bits": v7_params.commit_proof_of_work_bits,
          "query_pow_bits": v7_params.query_proof_of_work_bits,
        },
        "v7_shard_max_cells": bundle.effective_shard_max_cells,
        "v7_shard_max_rows": shard_max_rows,
        "fixed_ixvm_vk": bundle.fixed_ixvm_vk,
        "quad_joins_mode": bundle.quad_joins_mode,
        "quad_join_count": bundle.quad_join_count,
        "binary_join_count": bundle.binary_join_count,
        "ixe": ixe_path.display().to_string(),
        "ixes": ixes_path.display().to_string(),
        "ixvm_executor": ixvm_prog.executor_name(),
        "aggr_executor": aggr_prog.executor_name(),
        "total_consts": env.consts.len(),
        "safe_consts": safe_consts,
        "outside_logic_consts": unsafe_consts,
        "manifest_shards": manifest.shards.len(),
        "non_empty_shards": non_empty_shards,
        "root_address": bundle.root_address.hex(),
        "root_claim_b2m16": Address::hash(&bundle.root_claim_bytes).hex(),
        "ixvm_vk_bytes": bundle.ixvm_vk.len(),
        "ixvm_vk_b2m16": Address::hash(&bundle.ixvm_vk).hex(),
        "aggr_vk_bytes": bundle.aggr_vk.len(),
        "aggr_vk_b2m16": Address::hash(&bundle.aggr_vk).hex(),
        "root_v7_proof_bytes": bundle.root_v7_proof_bytes.len(),
        "root_v7_envelope_bytes": v7_env_bytes,
        "root_v7_zk_envelope_bytes": v7zk_env_bytes,
        "root_v7_rust_verify_ms": v7_verify_ms,
        "root_v7_tamper_rejected": v7_tamper_rejected,
        "claim_trace_shards": bundle.claim_trace_shards,
        "stats": bundle.stats,
        "joins": bundle.joins,
        "load_ms": load_ms,
        "prove_wall_s": prove_wall_s,
        "total_wall_s": t_total.elapsed().as_secs_f64(),
        "root_shrink": root_shrink_report,
        "hop25": hop25_report,
        "terminal_whir": whir_reports,
        "rss_cur_mib": rss_cur_mib(),
        "rss_hwm_mib": rss_hwm_mib(),
        "vram_used_mib": vram.map(|(u, _)| u),
        "vram_total_mib": vram.map(|(_, t)| t),
      })
    },
  };

  let summary_path = out_dir.join("summary.json");
  let pretty =
    serde_json::to_string_pretty(&summary).map_err(|e| e.to_string())?;
  fs::write(&summary_path, &pretty).map_err(|e| e.to_string())?;
  println!("{pretty}");
  Ok(())
}

/// Retired `bench-v6-v7` subcommand (fails closed).
pub fn run_bench_v6_v7(
  _args: impl Iterator<Item = String>,
) -> Result<(), String> {
  Err(
    "`ix-prover bench-v6-v7` was retired with Protocol v6 in Ix 0.6.0; use `ix-prover bench-v7`"
      .into(),
  )
}

/// `ix-prover bench-v7 --ixe ENV.ixe --ixes MANIFEST.ixes --ixvm IXVM.ixa [--v7-arity 16|8] [--v7-params arity16|arity8|ep1] [--shards 0,1,...] [--max-shards K] [--device D|cpu] [--assume-binding] [--skip-v7-zk] [--out-json PATH]`
#[allow(clippy::too_many_lines)]
pub fn run_bench_v7(
  mut args: impl Iterator<Item = String>,
) -> Result<(), String> {
  let mut ixe_path: Option<PathBuf> = None;
  let mut ixes_path: Option<PathBuf> = None;
  let mut ixvm_path: Option<PathBuf> = None;
  let mut shard_ids: Option<Vec<u32>> = None;
  let mut pick_smallest: Option<usize> = None;
  let mut max_shards: usize = 5;
  let mut device: Option<i32> = if cfg!(feature = "cuda") { Some(0) } else { None };
  let mut assume_binding = true;
  let mut skip_v7_zk = false;
  let mut v7_params = configured_v7_params()?;
  let mut out_json: Option<PathBuf> = None;

  while let Some(arg) = args.next() {
    match arg.as_str() {
      "--ixe" => ixe_path = Some(PathBuf::from(args.next().ok_or("--ixe requires path")?)),
      "--ixes" => ixes_path = Some(PathBuf::from(args.next().ok_or("--ixes requires path")?)),
      "--ixvm" => ixvm_path = Some(PathBuf::from(args.next().ok_or("--ixvm requires path")?)),
      "--shards" => {
        let s = args.next().ok_or("--shards requires comma-separated ids")?;
        shard_ids = Some(parse_u32_list(&s)?);
      },
      "--pick-smallest" => {
        let s = args.next().ok_or("--pick-smallest requires K")?;
        pick_smallest = Some(
          s.parse().map_err(|e| format!("invalid --pick-smallest {s:?}: {e}"))?,
        );
      },
      "--max-shards" => {
        let s = args.next().ok_or("--max-shards requires K")?;
        max_shards = s.parse().map_err(|e| format!("invalid --max-shards {s:?}: {e}"))?;
      },
      "--device" => {
        let s = args.next().ok_or("--device requires D or cpu")?;
        device = parse_device_arg(&s)?;
      },
      "--v7-arity" => {
        let s = args.next().ok_or("--v7-arity requires 16|8")?;
        v7_params = parse_v7_arity(&s)?;
      },
      "--v7-params" => {
        let s = args.next().ok_or("--v7-params requires arity16|arity8|ep1")?;
        v7_params = parse_v7_params(&s)?;
      },
      "--assume-binding" => assume_binding = true,
      "--no-assume-binding" => assume_binding = false,
      "--skip-v7-zk" => skip_v7_zk = true,
      "--out-json" => {
        out_json = Some(PathBuf::from(args.next().ok_or("--out-json requires path")?));
      },
      other => {
        return Err(format!("unknown flag {other} for `ix-prover bench-v7`"));
      },
    }
  }

  let ixe_path = ixe_path.ok_or("--ixe is required")?;
  let ixes_path = ixes_path.ok_or("--ixes is required")?;
  let ixvm_path = ixvm_path.ok_or("--ixvm is required")?;

  crate::register_compiled_traces();
  let env = Env::get_anon_mmap(&ixe_path)?;
  let manifest = ShardManifest::from_bytes(
    &fs::read(&ixes_path).map_err(|e| format!("read {}: {e}", ixes_path.display()))?,
  )?;
  let ixvm_prog = load_program(&ixvm_path)?;
  let ixvm_entry = ixvm::resolve_entry(ixvm_prog.checked())?;

  let blocks_per_shard: Vec<Vec<Address>> =
    manifest.shards.iter().map(|s| s.blocks.clone()).collect();
  let owned_all = owned_per_shard(&env, &blocks_per_shard)?;
  let inert = inert_users(&env);
  let ctx = claim_context(&env, assume_binding)
    .map_err(|e| format!("claim_context: {e:?}"))?;

  let selected_ids: Vec<u32> = match (shard_ids, pick_smallest) {
    (Some(ids), _) => ids,
    (None, Some(k)) => {
      let mut by_size: Vec<(usize, u32)> = manifest
        .shards
        .iter()
        .enumerate()
        .filter_map(|(i, s)| {
          let n = owned_all.get(i).map_or(0, Vec::len);
          (n > 0).then_some((n, s.id))
        })
        .collect();
      by_size.sort_unstable();
      eprintln!(
        "[bench-v7] smallest shards (owned_consts, shard_id): {:?}",
        &by_size[..by_size.len().min(10)]
      );
      by_size.into_iter().take(k).map(|(_, id)| id).collect()
    },
    (None, None) => manifest
      .shards
      .iter()
      .filter(|s| !s.blocks.is_empty())
      .take(max_shards)
      .map(|s| s.id)
      .collect(),
  };

  let pool = RecordPool::new(192usize << 30, 1usize << 20);
  let role_maps_cache = Mutex::new(None);

  let mut records = Vec::new();
  for sid in &selected_ids {
    let idx = usize::try_from(*sid).map_err(|_| "shard id overflow")?;
    let owned = owned_all
      .get(idx)
      .ok_or_else(|| format!("shard id {sid} out of range"))?;
    let Some((expected, _frontier)) =
      shard_check_env_claim(&ctx, &env, &inert, owned)
    else {
      continue;
    };
    let reservation = pool
      .try_admit()
      .map_err(|e| format!("{e:?}"))?
      .ok_or("record pool admission returned none")?;
    let t_exec = Instant::now();
    let (_claim_bytes, args, rec) = execute_ixvm_claim_record(
      &ixvm_prog,
      ixvm_entry,
      None,
      &role_maps_cache,
      &env,
      &inert,
      owned,
      &expected,
      &reservation,
    )
    .map_err(String::from)?;
    let exec_ms = t_exec.elapsed().as_secs_f64() * 1000.0;
    eprintln!(
      "[bench-v7] shard {sid}: owned={} consts, exec={:.1}ms, instructions={}",
      owned.len(),
      exec_ms,
      rec.instructions,
    );
    records.push((*sid, owned.len(), exec_ms, args, rec, reservation));
  }

  let feed = ShardFeed::matching_current()?;
  let max_rows =
    configured_v7_shard_max_rows_for_device(device).unwrap_or(DEFAULT_V7_SHARD_MAX_ROWS);
  let retention = configured_v7_retention().unwrap_or(V7Retention::Drop);

  // Pass 1: Protocol v7 (F9 00)
  let mut v7_results: Vec<Value> = Vec::with_capacity(records.len());
  {
    let t_prep = Instant::now();
    let sys_v7 = V7System::prepare_batch_on_device(&ixvm_prog, v7_params, device)?;
    eprintln!(
      "[bench-v7] prepared v7 batch system ({}, device={device:?}, {} circuits) in {:.1}ms",
      v7_params_label(v7_params),
      sys_v7.circuits(),
      t_prep.elapsed().as_secs_f64() * 1000.0,
    );
    for (sid, owned_n, _exec_ms, args, rec, _) in &records {
      let t_all = Instant::now();
      let streamed = sys_v7.prove_record_streamed(
        rec,
        ixvm_entry,
        args,
        &rec.output,
        max_rows,
        retention,
        Some(&feed),
        false,
      )?;
      let wall_ms = t_all.elapsed().as_secs_f64() * 1000.0;
      let env_bytes = streamed
        .proven
        .envelope_bytes
        .as_ref()
        .ok_or("missing v7 envelope")?;
      let t_v = Instant::now();
      sys_v7.verify_envelope(ixvm_entry, args, &rec.output, env_bytes)?;
      let verify_ms = t_v.elapsed().as_secs_f64() * 1000.0;
      eprintln!(
        "[bench-v7] v7 shard {sid} (owned={owned_n}): shards={}, wall={:.1}ms (trace={:.1}ms, prove={:.1}ms), verify={:.1}ms, proof={}B, env={}B",
        streamed.proven.proof.proofs.len(),
        wall_ms,
        streamed.run.trace_seconds * 1000.0,
        streamed.run.proving_seconds * 1000.0,
        verify_ms,
        streamed.proven.proof_bytes.len(),
        env_bytes.len(),
      );
      v7_results.push(json!({
        "shard_id": sid,
        "trace_shards": streamed.proven.proof.proofs.len(),
        "trace_ms": streamed.run.trace_seconds * 1000.0,
        "prove_ms": streamed.run.proving_seconds * 1000.0,
        "wall_ms": wall_ms,
        "verify_ms": verify_ms,
        "proof_bytes": streamed.proven.proof_bytes.len(),
        "envelope_bytes": env_bytes.len(),
      }));
    }
    sys_v7.release_device_memory();
    drop(sys_v7);
    release_cuda_if_enabled(device);
  }

  // Pass 2: Protocol v7-zk (F9 02)
  let mut v7zk_results: Vec<Value> = Vec::with_capacity(records.len());
  if !skip_v7_zk {
    let t_prep = Instant::now();
    let sys_v7zk = V7ZkSystem::prepare_on_device(&ixvm_prog, v7_params, device)?;
    eprintln!(
      "[bench-v7] prepared v7-zk system ({}, device={device:?}, {} circuits) in {:.1}ms",
      v7_params_label(v7_params),
      sys_v7zk.circuits(),
      t_prep.elapsed().as_secs_f64() * 1000.0,
    );
    for (sid, owned_n, _exec_ms, args, rec, _) in &records {
      let t_all = Instant::now();
      let fresh_seed = crate::whir_d2::fill_os_csprng_seed()?;
      match sys_v7zk.prove_record(
        rec,
        ixvm_entry,
        args,
        &rec.output,
        Some(&fresh_seed),
      ) {
        Ok(proven) => {
          let wall_ms = t_all.elapsed().as_secs_f64() * 1000.0;
          let env_bytes = proven
            .envelope_bytes
            .as_ref()
            .ok_or("missing v7-zk envelope")?;
          let t_v = Instant::now();
          sys_v7zk.verify_envelope(ixvm_entry, args, &rec.output, env_bytes)?;
          let verify_ms = t_v.elapsed().as_secs_f64() * 1000.0;
          eprintln!(
            "[bench-v7] v7-zk shard {sid} (owned={owned_n}): wall={:.1}ms (wit={:.1}ms, prove={:.1}ms), verify={:.1}ms, proof={}B, env={}B",
            wall_ms,
            proven.witness_ms,
            proven.prove_ms,
            verify_ms,
            proven.proof_bytes.len(),
            env_bytes.len(),
          );
          v7zk_results.push(json!({
            "shard_id": sid,
            "ok": true,
            "witness_ms": proven.witness_ms,
            "prove_ms": proven.prove_ms,
            "wall_ms": wall_ms,
            "verify_ms": verify_ms,
            "proof_bytes": proven.proof_bytes.len(),
            "envelope_bytes": env_bytes.len(),
          }));
        },
        Err(err) => {
          eprintln!("[bench-v7] v7-zk shard {sid} skipped/error: {err}");
          v7zk_results.push(json!({
            "shard_id": sid,
            "ok": false,
            "error": err,
          }));
        },
      }
    }
    sys_v7zk.release_device_memory();
    drop(sys_v7zk);
    release_cuda_if_enabled(device);
  }

  let mut combined = Vec::with_capacity(records.len());
  for i in 0..records.len() {
    let v7_wall = v7_results[i]["wall_ms"].as_f64().unwrap_or(0.0);
    let v7zk_wall = v7zk_results.get(i).and_then(|v| v["wall_ms"].as_f64());
    combined.push(json!({
      "shard_id": records[i].0,
      "owned_consts": records[i].1,
      "exec_ms": records[i].2,
      "v7": v7_results[i],
      "v7_zk": v7zk_results.get(i).cloned().unwrap_or(Value::Null),
      "v7zk_vs_v7_ratio": v7zk_wall.map(|w| if v7_wall > 0.0 { w / v7_wall } else { 0.0 }),
    }));
  }

  let report = json!({
    "protocol": "v7",
    "v7_params_label": v7_params_label(v7_params),
    "ixe": ixe_path.display().to_string(),
    "ixes": ixes_path.display().to_string(),
    "ixvm": ixvm_path.display().to_string(),
    "ixvm_executor": ixvm_prog.executor_name(),
    "device": device,
    "shards_tested": records.len(),
    "results": combined,
    "rss_hwm_mib": rss_hwm_mib(),
  });
  let pretty =
    serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?;
  if let Some(path) = out_json {
    fs::write(&path, &pretty)
      .map_err(|e| format!("write {}: {e}", path.display()))?;
  }
  println!("{pretty}");
  Ok(())
}

/// `ix-prover submanifest IN.ixes OUT.ixes [--shards ID1,ID2,... | --smallest K | --range LO..HI] [--min-blocks N]`
pub fn run_submanifest(
  mut args: impl Iterator<Item = String>,
) -> Result<(), String> {
  let mut pos = Vec::new();
  let mut shard_ids: Option<Vec<u32>> = None;
  let mut smallest: Option<usize> = None;
  let mut range: Option<(usize, usize)> = None;
  let mut coalesce: Option<usize> = None;
  let mut ixe_path: Option<PathBuf> = None;
  let mut min_blocks: usize = 1;

  while let Some(arg) = args.next() {
    match arg.as_str() {
      "--shards" => {
        let s = args.next().ok_or("--shards requires comma-separated ids")?;
        shard_ids = Some(parse_u32_list(&s)?);
      },
      "--smallest" => {
        let s = args.next().ok_or("--smallest requires K")?;
        smallest = Some(
          s.parse().map_err(|e| format!("invalid --smallest {s:?}: {e}"))?,
        );
      },
      "--range" => {
        let s = args.next().ok_or("--range requires LO..HI")?;
        let (lo_s, hi_s) = s
          .split_once("..")
          .ok_or_else(|| format!("invalid --range {s:?} (expected LO..HI)"))?;
        let lo = lo_s
          .parse::<usize>()
          .map_err(|e| format!("invalid range lo {lo_s:?}: {e}"))?;
        let hi = hi_s
          .parse::<usize>()
          .map_err(|e| format!("invalid range hi {hi_s:?}: {e}"))?;
        range = Some((lo, hi));
      },
      "--coalesce" => {
        let s = args.next().ok_or("--coalesce requires K")?;
        let k: usize =
          s.parse().map_err(|e| format!("invalid --coalesce {s:?}: {e}"))?;
        if k == 0 {
          return Err("--coalesce must be positive".into());
        }
        coalesce = Some(k);
      },
      "--ixe" => {
        ixe_path = Some(PathBuf::from(args.next().ok_or("--ixe requires path")?));
      },
      "--min-blocks" => {
        let s = args.next().ok_or("--min-blocks requires N")?;
        min_blocks =
          s.parse().map_err(|e| format!("invalid --min-blocks {s:?}: {e}"))?;
      },
      other if other.starts_with('-') => {
        return Err(format!("unknown flag {other} for `ix-prover submanifest`"));
      },
      other => pos.push(other.to_owned()),
    }
  }
  if pos.len() != 2 {
    return Err(
      "usage: ix-prover submanifest IN.ixes OUT.ixes [--shards ID,... | --smallest K | --range LO..HI | --coalesce K --ixe ENV.ixe] [--min-blocks N]"
        .into(),
    );
  }
  let in_path = Path::new(&pos[0]);
  let out_path = Path::new(&pos[1]);
  let bytes =
    fs::read(in_path).map_err(|e| format!("read {}: {e}", in_path.display()))?;
  let manifest = ShardManifest::from_bytes(&bytes)?;

  if let Some(group_size) = coalesce {
    fn collect_leaves(node: &ixon::shard::AggNode, out: &mut Vec<u32>) {
      match node {
        ixon::shard::AggNode::Leaf(id) => out.push(*id),
        ixon::shard::AggNode::Internal(l, r) => {
          collect_leaves(l, out);
          collect_leaves(r, out);
        },
      }
    }
    let ordered_ids: Vec<u32> = if let Some(ref tree) = manifest.tree {
      let mut ids = Vec::with_capacity(manifest.shards.len());
      collect_leaves(tree, &mut ids);
      ids
    } else {
      manifest.shards.iter().map(|s| s.id).collect()
    };
    let by_id: std::collections::HashMap<u32, usize> = manifest
      .shards
      .iter()
      .enumerate()
      .map(|(idx, s)| (s.id, idx))
      .collect();
    let new_n = ordered_ids.len().div_ceil(group_size);
    let ixe = ixe_path.ok_or("--coalesce requires --ixe ENV.ixe")?;
    let env = Env::get_anon_mmap(&ixe)?;
    let profile = ixon::shard::static_block_profile(&env);
    let mut block_to_new: std::collections::HashMap<Address, u32> =
      std::collections::HashMap::with_capacity(profile.num_blocks());
    for (pos, &orig_id) in ordered_ids.iter().enumerate() {
      let new_id = u32::try_from(pos / group_size)
        .map_err(|_| "coalesced shard id overflow")?;
      let orig_idx = *by_id
        .get(&orig_id)
        .ok_or_else(|| format!("tree leaf id {orig_id} missing from manifest"))?;
      for &addr in &manifest.shards[orig_idx].blocks {
        block_to_new.insert(addr, new_id);
      }
    }
    let mut shard_of = vec![0u32; profile.num_blocks()];
    for b in 0..profile.num_blocks() {
      let addr = profile.block(b as u32).addr;
      shard_of[b] = *block_to_new.get(&addr).ok_or_else(|| {
        format!("block {addr} in env missing from input manifest")
      })?;
    }
    let coalesced = ShardManifest::build(&profile, &shard_of, new_n);
    let back = ixon::shard::count_f52_backward_edges(&profile, &coalesced);
    if back != 0 {
      return Err(format!(
        "coalesced manifest introduced {back} F52 backward edges"
      ));
    }
    let metrics = ixon::shard::measure_partition_overhead(&profile, &coalesced);
    let out_bytes = coalesced.to_bytes();
    if let Some(parent) = out_path.parent()
      && !parent.as_os_str().is_empty()
    {
      fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    }
    fs::write(out_path, &out_bytes)
      .map_err(|e| format!("write {}: {e}", out_path.display()))?;
    println!(
      "{}",
      json!({
        "in": in_path.display().to_string(),
        "out": out_path.display().to_string(),
        "coalesce_group": group_size,
        "in_shards": ordered_ids.len(),
        "out_shards": coalesced.num_shards,
        "nonempty_shards": metrics.nonempty_shards,
        "f52_backward_edges": back,
        "total_cross_mb": metrics.total_cross_ingress_bytes as f64 / 1e6,
        "cross_overhead_pct": metrics.cross_byte_overhead_ratio * 100.0,
        "record_spread": metrics.record_spread,
        "static_cost_spread": metrics.static_cost_spread,
        "own_mb": coalesced.shards.iter().map(|s| s.own_size as f64 / 1e6).collect::<Vec<_>>(),
        "cross_mb": coalesced.shards.iter().map(|s| s.cross_ingress as f64 / 1e6).collect::<Vec<_>>(),
      })
    );
    return Ok(());
  }

  let picked: Vec<usize> = if let Some(ids) = shard_ids {
    ids
      .into_iter()
      .map(|id| usize::try_from(id).map_err(|_| "shard id overflow".to_owned()))
      .collect::<Result<Vec<_>, _>>()?
  } else if let Some(k) = smallest {
    let mut ranked: Vec<(usize, usize)> = manifest
      .shards
      .iter()
      .enumerate()
      .filter(|(_, s)| s.blocks.len() >= min_blocks)
      .map(|(i, s)| (s.blocks.len(), i))
      .collect();
    ranked.sort_unstable();
    ranked.into_iter().take(k).map(|(_, i)| i).collect()
  } else if let Some((lo, hi)) = range {
    let mut ranked: Vec<(usize, usize)> = manifest
      .shards
      .iter()
      .enumerate()
      .filter(|(_, s)| s.blocks.len() >= min_blocks)
      .map(|(i, s)| (s.blocks.len(), i))
      .collect();
    ranked.sort_unstable();
    let end = hi.min(ranked.len());
    let start = lo.min(end);
    ranked[start..end].iter().map(|&(_, i)| i).collect()
  } else {
    return Err("specify --shards, --smallest, or --range".into());
  };

  let mut sub_shards = Vec::with_capacity(picked.len());
  let mut total_blocks = 0usize;
  let mut source_ids = Vec::with_capacity(picked.len());
  for (new_id, idx) in picked.into_iter().enumerate() {
    let orig = manifest
      .shards
      .get(idx)
      .ok_or_else(|| format!("shard index {idx} out of range"))?;
    source_ids.push(orig.id);
    total_blocks += orig.blocks.len();
    let mut s = orig.clone();
    s.id = u32::try_from(new_id).map_err(|_| "submanifest shard overflow")?;
    sub_shards.push(s);
  }
  let sub = ShardManifest {
    num_shards: u32::try_from(sub_shards.len())
      .map_err(|_| "submanifest count overflow")?,
    shards: sub_shards,
    total_cross_ingress: 0,
    tree: None,
  };
  let out_bytes = sub.to_bytes();
  if let Some(parent) = out_path.parent()
    && !parent.as_os_str().is_empty()
  {
    fs::create_dir_all(parent).map_err(|e| e.to_string())?;
  }
  fs::write(out_path, &out_bytes)
    .map_err(|e| format!("write {}: {e}", out_path.display()))?;
  println!(
    "{}",
    json!({
      "in": in_path.display().to_string(),
      "out": out_path.display().to_string(),
      "shards": sub.num_shards,
      "source_ids": source_ids,
      "total_blocks": total_blocks,
      "block_counts": sub.shards.iter().map(|s| s.blocks.len()).collect::<Vec<_>>(),
    })
  );
  Ok(())
}

/// `ix-prover subtree-prove --ixe ENV.ixe --ixes MANIFEST.ixes --ixvm IXVM.ixa --aggr AGGR.ixa --out-dir DIR [--protocol v7|v7-zk] [--subtree-slot S | --auto-leaves MIN..MAX [--min-subjects N] [--max-subjects M]] ...`
#[allow(clippy::too_many_lines)]
pub fn run_subtree_prove(
  mut args: impl Iterator<Item = String>,
) -> Result<(), String> {
  use aggregate_controller::prepare::prepare_run;
  let mut ixe_path: Option<PathBuf> = None;
  let mut ixes_path: Option<PathBuf> = None;
  let mut ixvm_path: Option<PathBuf> = None;
  let mut aggr_path: Option<PathBuf> = None;
  let mut out_dir: Option<PathBuf> = None;
  let mut store_dir: Option<PathBuf> = None;
  let mut protocol = ProtocolMode::V7;
  let mut device: Option<i32> = if cfg!(feature = "cuda") { Some(0) } else { None };
  let mut exec_jobs: usize = 4;
  let mut quad_joins: Option<QuadJoinMode> = None;
  let mut subtree_slot: Option<usize> = None;
  let mut auto_leaves: Option<(usize, usize)> = None;
  let mut min_subjects: usize = 1;
  let mut max_subjects: usize = usize::MAX;
  let mut pick_largest = false;
  let mut assume_binding = true;
  let mut fresh = false;
  let mut whir_terminal = WhirTerminalChoice::Zk;
  let mut whir_preset = WhirPresetChoice::Both;
  let mut whir_qpow_override: Option<usize> = None;
  let mut hop25_dir: Option<PathBuf> = None;
  let mut disable_hop25 = false;
  let mut require_pinned_vk = true;
  let mut v7_params = configured_v7_params()?;
  let mut v7_max_cells: Option<u64> = None;
  let mut v7_leaf_max_cells: Option<u64> =
    configured_v7_kind_max_cells("IX_V7_LEAF_MAX_CELLS")?;
  let mut v7_aggr_max_cells: Option<u64> =
    configured_v7_kind_max_cells("IX_V7_AGGR_MAX_CELLS")?;
  let mut lever3c = configured_v7_lever3c_mode()?;
  let mut shard_max_rows_override: Option<usize> = None;
  let mut shard_max_rows_leaf: Option<usize> =
    configured_v7_kind_max_cells("IX_V7_LEAF_MAX_ROWS")?
      .map(|n| usize::try_from(n).map_err(|_| "IX_V7_LEAF_MAX_ROWS overflow".to_owned()))
      .transpose()?;
  let mut shard_max_rows_aggr: Option<usize> =
    configured_v7_kind_max_cells("IX_V7_AGGR_MAX_ROWS")?
      .map(|n| usize::try_from(n).map_err(|_| "IX_V7_AGGR_MAX_ROWS overflow".to_owned()))
      .transpose()?;
  let mut retention = configured_v7_retention().unwrap_or(V7Retention::Drop);

  while let Some(arg) = args.next() {
    match arg.as_str() {
      "--ixe" => ixe_path = Some(PathBuf::from(args.next().ok_or("--ixe requires path")?)),
      "--ixes" => ixes_path = Some(PathBuf::from(args.next().ok_or("--ixes requires path")?)),
      "--ixvm" => ixvm_path = Some(PathBuf::from(args.next().ok_or("--ixvm requires path")?)),
      "--aggr" => aggr_path = Some(PathBuf::from(args.next().ok_or("--aggr requires path")?)),
      "--out-dir" => out_dir = Some(PathBuf::from(args.next().ok_or("--out-dir requires dir")?)),
      "--store-dir" => store_dir = Some(PathBuf::from(args.next().ok_or("--store-dir requires dir")?)),
      "--protocol" => {
        let s = args.next().ok_or("--protocol requires v7|v7-zk")?;
        protocol = parse_protocol_mode(&s)?;
      },
      "--v7-arity" => {
        let s = args.next().ok_or("--v7-arity requires 16|8")?;
        v7_params = parse_v7_arity(&s)?;
      },
      "--v7-params" => {
        let s = args.next().ok_or("--v7-params requires arity16|arity8|ep1")?;
        v7_params = parse_v7_params(&s)?;
      },
      "--v7-max-cells" => {
        let s = args.next().ok_or("--v7-max-cells requires N")?;
        let n: u64 = s
          .parse()
          .map_err(|e| format!("invalid --v7-max-cells {s:?}: {e}"))?;
        if n == 0 {
          return Err("--v7-max-cells must be positive".into());
        }
        v7_max_cells = Some(n);
      },
      "--v7-leaf-max-cells" => {
        let s = args.next().ok_or("--v7-leaf-max-cells requires N")?;
        let n: u64 = s
          .parse()
          .map_err(|e| format!("invalid --v7-leaf-max-cells {s:?}: {e}"))?;
        if n == 0 {
          return Err("--v7-leaf-max-cells must be positive".into());
        }
        v7_leaf_max_cells = Some(n);
      },
      "--v7-aggr-max-cells" => {
        let s = args.next().ok_or("--v7-aggr-max-cells requires N")?;
        let n: u64 = s
          .parse()
          .map_err(|e| format!("invalid --v7-aggr-max-cells {s:?}: {e}"))?;
        if n == 0 {
          return Err("--v7-aggr-max-cells must be positive".into());
        }
        v7_aggr_max_cells = Some(n);
      },
      "--lever3c" => {
        let s = args.next().ok_or("--lever3c requires off|ld23|ld24")?;
        lever3c = V7Lever3CMode::parse(&s)?;
      },
      "--device" => {
        let s = args.next().ok_or("--device requires D or cpu")?;
        device = parse_device_arg(&s)?;
      },
      "--exec-jobs" => {
        let s = args.next().ok_or("--exec-jobs requires J")?;
        exec_jobs = s.parse().map_err(|e| format!("invalid --exec-jobs {s:?}: {e}"))?;
      },
      "--quad-joins" => {
        let s = args.next().ok_or("--quad-joins requires off|hybrid|full")?;
        quad_joins = Some(QuadJoinMode::parse(&s)?);
      },
      "--subtree-slot" => {
        let s = args.next().ok_or("--subtree-slot requires S")?;
        subtree_slot = Some(s.parse().map_err(|e| format!("invalid --subtree-slot {s:?}: {e}"))?);
      },
      "--auto-leaves" => {
        let s = args.next().ok_or("--auto-leaves requires MIN..MAX")?;
        let (a, b) = s
          .split_once("..")
          .ok_or_else(|| format!("invalid --auto-leaves {s:?}"))?;
        let lo = a.parse::<usize>().map_err(|e| format!("invalid min {a:?}: {e}"))?;
        let hi = b.parse::<usize>().map_err(|e| format!("invalid max {b:?}: {e}"))?;
        auto_leaves = Some((lo, hi));
      },
      "--min-subjects" => {
        let s = args.next().ok_or("--min-subjects requires N")?;
        min_subjects = s.parse().map_err(|e| format!("invalid --min-subjects {s:?}: {e}"))?;
      },
      "--max-subjects" => {
        let s = args.next().ok_or("--max-subjects requires M")?;
        max_subjects = s.parse().map_err(|e| format!("invalid --max-subjects {s:?}: {e}"))?;
      },
      "--pick-largest" => pick_largest = true,
      "--assume-binding" => assume_binding = true,
      "--no-assume-binding" => assume_binding = false,
      "--fresh" => fresh = true,
      "--whir-terminal" => {
        let s = args
          .next()
          .ok_or("--whir-terminal requires zk|transparent|both|off")?;
        whir_terminal = WhirTerminalChoice::parse(&s)?;
      },
      "--hop25-dir" => {
        hop25_dir = Some(PathBuf::from(args.next().ok_or("--hop25-dir requires DIR")?));
      },
      "--no-hop25" => disable_hop25 = true,
      "--require-pinned-vk" => require_pinned_vk = true,
      "--allow-unpinned-vk" => require_pinned_vk = false,
      "--whir-preset" => {
        let s = args.next().ok_or("--whir-preset requires cdhz25|v7-j|both")?;
        whir_preset = WhirPresetChoice::parse(&s)?;
      },
      "--whir-qpow" => {
        let s = args.next().ok_or("--whir-qpow requires N")?;
        whir_qpow_override =
          Some(s.parse().map_err(|e| format!("invalid --whir-qpow {s:?}: {e}"))?);
      },
      "--shard-max-rows" => {
        let s = args.next().ok_or("--shard-max-rows requires N")?;
        shard_max_rows_override =
          Some(s.parse().map_err(|e| format!("invalid --shard-max-rows {s:?}: {e}"))?);
      },
      "--v7-leaf-max-rows" => {
        let s = args.next().ok_or("--v7-leaf-max-rows requires N")?;
        shard_max_rows_leaf =
          Some(s.parse().map_err(|e| format!("invalid --v7-leaf-max-rows {s:?}: {e}"))?);
      },
      "--v7-aggr-max-rows" => {
        let s = args.next().ok_or("--v7-aggr-max-rows requires N")?;
        shard_max_rows_aggr =
          Some(s.parse().map_err(|e| format!("invalid --v7-aggr-max-rows {s:?}: {e}"))?);
      },
      "--retention" => {
        let s = args.next().ok_or("--retention requires drop|retain|drop-all")?;
        retention = match s.to_ascii_lowercase().as_str() {
          "drop" => V7Retention::Drop,
          "retain" => V7Retention::Retain,
          "drop-all" | "drop_all" => V7Retention::DropAll,
          other => return Err(format!("invalid --retention {other:?}")),
        };
      },
      other => return Err(format!("unknown flag {other} for `ix-prover subtree-prove`")),
    }
  }
  let shard_max_rows = match shard_max_rows_override {
    Some(r) => r,
    None => lever3c.default_max_rows().unwrap_or_else(|| {
      configured_v7_shard_max_rows_for_device(device)
        .unwrap_or(DEFAULT_V7_SHARD_MAX_ROWS)
    }),
  };
  if v7_max_cells.is_none()
    && let Some(l3c_cells) = lever3c.default_max_cells()
  {
    v7_max_cells = Some(l3c_cells);
  }

  let ixe_path = ixe_path.ok_or("--ixe is required")?;
  let ixes_path = ixes_path.ok_or("--ixes is required")?;
  let ixvm_path = ixvm_path.ok_or("--ixvm is required")?;
  let aggr_path = aggr_path.ok_or("--aggr is required")?;
  let out_dir = out_dir.ok_or("--out-dir is required")?;
  fs::create_dir_all(&out_dir).map_err(|e| e.to_string())?;
  let store_dir = store_dir.unwrap_or_else(|| out_dir.join("store"));
  fs::create_dir_all(&store_dir).map_err(|e| e.to_string())?;

  let t_total = Instant::now();
  let env = Env::get_anon_mmap(&ixe_path)?;
  let manifest_bytes =
    fs::read(&ixes_path).map_err(|e| format!("read {}: {e}", ixes_path.display()))?;
  let manifest = ShardManifest::from_bytes(&manifest_bytes)?;
  let ixvm_prog = load_program(&ixvm_path)?;
  let aggr_prog = load_program(&aggr_path)?;
  let resolved_quad =
    resolve_quad_joins(quad_joins, aggr_prog.supports_quad_joins())?;
  let ctx = aggregate_controller::claim_context(&env, assume_binding)?;
  let prepared = prepare_run(&ctx, &env, &manifest)?;
  let specs = build_statement_specs_with_quad(&prepared, 0, resolved_quad)?;

  let collect_leaves = |root_slot: usize| -> Vec<u32> {
    let mut stack = vec![root_slot];
    let mut ids = Vec::new();
    while let Some(idx) = stack.pop() {
      match specs[idx].op {
        PlanOp::Leaf(shard) => ids.push(prepared.shards[shard].original_id),
        other => {
          for &child in other.children().iter().rev() {
            stack.push(child);
          }
        },
      }
    }
    ids.sort_unstable();
    ids
  };

  let target_slot = if let Some(s) = subtree_slot {
    s
  } else {
    let (min_l, max_l) = auto_leaves.unwrap_or((2, 4));
    let mut cands: Vec<(usize, usize, usize)> = Vec::new();
    for (idx, spec) in specs.iter().enumerate() {
      if spec.op.is_join() {
        let leaves = collect_leaves(idx);
        if leaves.len() >= min_l
          && leaves.len() <= max_l
          && spec.subject_count >= min_subjects
          && spec.subject_count <= max_subjects
        {
          cands.push((spec.subject_count, leaves.len(), idx));
        }
      }
    }
    if cands.is_empty() {
      return Err(format!(
        "no join slot with leaves in {min_l}..={max_l} and subjects in {min_subjects}..={max_subjects}"
      ));
    }
    cands.sort_unstable();
    let chosen = if pick_largest { *cands.last().unwrap() } else { cands[0] };
    chosen.2
  };
  let leaf_ids = collect_leaves(target_slot);
  let subtree_subjects = specs[target_slot].subject_count;
  let subtree_joins = {
    let mut stack = vec![target_slot];
    let mut joins = 0usize;
    while let Some(idx) = stack.pop() {
      if specs[idx].op.is_join() {
        joins += 1;
        stack.extend(specs[idx].op.children().iter().copied());
      }
    }
    joins
  };
  eprintln!(
    "[subtree-prove] selected slot {target_slot}: {} leaves ({leaf_ids:?}), {subtree_subjects} safe consts, {subtree_joins} joins (quad_joins={})",
    leaf_ids.len(),
    resolved_quad.as_str(),
  );

  let lane_cfg = LaneConfig {
    manifest: ixes_path.clone(),
    lanes: 1,
    device,
    max_ram_bytes: 0,
    exec_jobs,
    structural_above: 0,
    quad_joins: Some(resolved_quad),
    use_cache: true,
    use_index: true,
    fresh,
    out_manifest: None,
    claims_only: true,
    select: Some(leaf_ids.clone()),
    assume_binding,
    binding_proof: None,
    options: Options::default(),
    store_dir: Some(store_dir.clone()),
  };
  let summary = match protocol {
    ProtocolMode::V7 | ProtocolMode::V7Zk => {
      // P1-1: Draw fresh OS CSPRNG entropy per ZK proof (`zk_seed: None`), never a hardcoded constant!
      let v7_cfg = FormalV7Config {
        params: v7_params,
        mode: protocol,
        terminal_whir: None,
        shard_max_cells: v7_max_cells,
        shard_max_cells_leaf: v7_leaf_max_cells,
        shard_max_cells_aggr: v7_aggr_max_cells,
        shard_max_rows,
        shard_max_rows_leaf,
        shard_max_rows_aggr,
        retention,
        zk_seed: None,
      };
      let t_leaves = Instant::now();
      let (claim_addrs, leaf_stats) = crate::aggregate::prove_claims_v7(
        &lane_cfg,
        v7_cfg.clone(),
        &env,
        &ixvm_prog,
        &aggr_prog,
      )?;
      let leaves_wall_s = t_leaves.elapsed().as_secs_f64();
      let aggr_cfg = crate::aggregate::AggregateConfig {
        manifest: ixes_path.clone(),
        proofs: claim_addrs.clone(),
        lanes: 1,
        device,
        exec_ahead: 0,
        structural_above: 0,
        quad_joins: Some(resolved_quad),
        reprove_slot: None,
        subtree: Some(target_slot),
        plan_only: false,
        use_cache: true,
        write_outputs: true,
        wrap_root: false,
        assume_binding,
        binding_proof: None,
        options: Options::default(),
        store_dir: Some(store_dir.clone()),
      };
      let t_aggr = Instant::now();
      let bundle = crate::aggregate::aggregate_v7_bundle(
        &aggr_cfg,
        v7_cfg.clone(),
        &env,
        &ixvm_prog,
        &aggr_prog,
        None,
      )?
      .ok_or("aggregate_v7_bundle returned none")?;
      let aggr_wall_s = t_aggr.elapsed().as_secs_f64();

      fs::write(out_dir.join("ixvm.vk.bin"), &bundle.ixvm_vk).map_err(|e| e.to_string())?;
      fs::write(out_dir.join("aggr.vk.bin"), &bundle.aggr_vk).map_err(|e| e.to_string())?;
      if let Some(ref zk_vk) = bundle.aggr_zk_vk {
        fs::write(out_dir.join("aggr_zk.vk.bin"), zk_vk).map_err(|e| e.to_string())?;
      }
      fs::write(out_dir.join("root_claim.bin"), &bundle.root_claim_bytes).map_err(|e| e.to_string())?;
      fs::write(out_dir.join("root_claims.bin"), &bundle.root_outer_claims_bytes).map_err(|e| e.to_string())?;
      fs::write(out_dir.join("root_v7_proof.bin"), &bundle.root_v7_proof_bytes).map_err(|e| e.to_string())?;

      let mut v7_verify_ms = 0.0f64;
      let mut v7_env_bytes = 0usize;
      let mut v7_tamper_rejected = false;
      if let Some(ref env_bytes) = bundle.root_v7_envelope {
        v7_env_bytes = env_bytes.len();
        fs::write(out_dir.join("root_v7_envelope.bin"), env_bytes).map_err(|e| e.to_string())?;
        let t_v = Instant::now();
        let (sys, params) = stark_verifier::v7::v7_vk_from_bytes(&bundle.aggr_vk)?;
        let (hdr, proof) = stark_shrinker::v7::decode_v7_envelope(env_bytes)?;
        if hdr.params != params || hdr.shrinker_vk_digest_64 != sys.vk_digest_64 {
          return Err("subtree v7 envelope header mismatch".into());
        }
        let claim_vals = decode_claims_vals(&bundle.root_outer_claims_bytes)?;
        let slices: Vec<&[Val]> = claim_vals.iter().map(Vec::as_slice).collect();
        sys
          .verify_batch_statement(&slices, &proof.preamble.messages, &proof)
          .map_err(|e| format!("subtree v7 verify failed: {e:?}"))?;
        v7_verify_ms = t_v.elapsed().as_secs_f64() * 1000.0;
        let mut bad = env_bytes.clone();
        let mid = stark_shrinker::v7::V7_HEADER_LEN
          + (bad.len() - stark_shrinker::v7::V7_HEADER_LEN) / 2;
        bad[mid] ^= 1;
        v7_tamper_rejected = match stark_shrinker::v7::decode_v7_envelope(&bad) {
          Err(_) => true,
          Ok((_, bp)) => sys
            .verify_batch_statement(&slices, &bp.preamble.messages, &bp)
            .is_err(),
        };
        if !v7_tamper_rejected {
          return Err("CONTROL FAILED: subtree v7 verifier accepted tamper".into());
        }
      }
      let mut v7zk_env_bytes = 0usize;
      if let Some(ref zk_env) = bundle.root_v7_zk_envelope {
        v7zk_env_bytes = zk_env.len();
        fs::write(out_dir.join("root_v7_zk_envelope.bin"), zk_env).map_err(|e| e.to_string())?;
        let _ = stark_shrinker::v7::decode_v7_zk_envelope(zk_env)?;
      }

      let mut whir_reports = Vec::new();
      let mut hop25_report: Option<Value> = None;
      if whir_terminal.is_enabled() {
        let pb_root = whir_prover::decode_v7_pinned_batch_proof(&bundle.root_v7_proof_bytes)
          .map_err(|e| format!("decode subtree root v7 batch proof for Option D2: {e:?}"))?;
        let initial_shards = pb_root.headers.len();
        let (whir_root_bytes, whir_claims_bytes, shard_count) =
          if initial_shards > 1 {
            let shrunk = shrink_root_for_whir(
              &ixvm_prog,
              &aggr_prog,
              device,
              lane_cfg.max_ram_bytes,
              v7_cfg.clone(),
              &bundle.root_claim_bytes,
              &bundle.root_outer_claims_bytes,
              &bundle.root_v7_proof_bytes,
              initial_shards,
              &out_dir,
            )?;
            (shrunk.proof_bytes, shrunk.claims_bytes, shrunk.final_shards)
          } else {
            (
              bundle.root_v7_proof_bytes.clone(),
              bundle.root_outer_claims_bytes.clone(),
              initial_shards,
            )
          };
        let resolved_hop25 = if disable_hop25 {
          None
        } else {
          crate::hop25::Hop25BundleDir::resolve(
            hop25_dir.as_deref(),
            Some(&aggr_path),
          )?
        };
        let (h25_rep, w_reps) = compress_root_to_terminal_whir(
          "subtree-prove",
          &out_dir,
          device,
          &bundle.aggr_vk,
          &whir_claims_bytes,
          &whir_root_bytes,
          shard_count,
          resolved_hop25.as_ref(),
          whir_terminal,
          whir_preset,
          whir_qpow_override,
          require_pinned_vk,
          None,
        )?;
        hop25_report = h25_rep;
        whir_reports = w_reps;
      }
      let vram = cuda_vram_info(device);
      json!({
        "protocol": protocol.label(),
        "v7_params_label": v7_params_label(v7_params),
        "v7_params": {
          "log_blowup": v7_params.log_blowup,
          "max_log_arity": v7_params.max_log_arity,
          "log_final_poly_len": v7_params.log_final_poly_len,
          "num_queries": v7_params.num_queries,
          "commit_pow_bits": v7_params.commit_proof_of_work_bits,
          "query_pow_bits": v7_params.query_proof_of_work_bits,
        },
        "v7_shard_max_cells": bundle.effective_shard_max_cells,
        "v7_shard_max_rows": shard_max_rows,
        "fixed_ixvm_vk": bundle.fixed_ixvm_vk,
        "quad_joins_mode": bundle.quad_joins_mode,
        "quad_join_count": bundle.quad_join_count,
        "binary_join_count": bundle.binary_join_count,
        "ixe": ixe_path.display().to_string(),
        "ixes": ixes_path.display().to_string(),
        "subtree_slot": target_slot,
        "leaf_ids": leaf_ids,
        "leaf_count": leaf_ids.len(),
        "subtree_subjects": subtree_subjects,
        "subtree_joins": subtree_joins,
        "root_address": bundle.root_address.hex(),
        "root_claim_b2m16": Address::hash(&bundle.root_claim_bytes).hex(),
        "root_v7_envelope_bytes": v7_env_bytes,
        "root_v7_zk_envelope_bytes": v7zk_env_bytes,
        "root_v7_rust_verify_ms": v7_verify_ms,
        "root_v7_tamper_rejected": v7_tamper_rejected,
        "leaf_stats": leaf_stats,
        "aggr_stats": bundle.stats,
        "joins": bundle.joins,
        "leaves_wall_s": leaves_wall_s,
        "aggr_wall_s": aggr_wall_s,
        "total_wall_s": t_total.elapsed().as_secs_f64(),
        "hop25": hop25_report,
        "terminal_whir": whir_reports,
        "rss_hwm_mib": rss_hwm_mib(),
        "vram_used_mib": vram.map(|(u, _)| u),
      })
    },
  };
  let summary_path = out_dir.join("summary.json");
  let pretty =
    serde_json::to_string_pretty(&summary).map_err(|e| e.to_string())?;
  fs::write(&summary_path, &pretty).map_err(|e| e.to_string())?;
  println!("{pretty}");
  Ok(())
}

struct ShrunkRootForWhir {
  proof_bytes: Vec<u8>,
  claims_bytes: Vec<u8>,
  envelope_bytes: Option<Vec<u8>>,
  final_shards: usize,
  hop_shards: Vec<usize>,
  wall_s: f64,
}

// The Blackwell final wrap can need >2.55B cells and >2^23 rows to
// shrink 3 shards to 1. On CPU, leave the normal limits in place:
// an override skips RAM-aware sizing in prove_record_streamed_batch.
fn configure_root_shrink_caps(
  cfg: &mut FormalV7Config,
  device: Option<i32>,
  initial_shards: usize,
) {
  if device.is_none() || initial_shards > 4 {
    return;
  }
  cfg.shard_max_cells_aggr
    .get_or_insert(cfg.shard_max_cells.unwrap_or(0).max(12_000_000_000));
  cfg.shard_max_rows_aggr
    .get_or_insert(cfg.shard_max_rows.max(33_554_432));
}

#[allow(clippy::too_many_arguments)]
fn shrink_root_for_whir(
  ixvm_prog: &crate::system::Program,
  aggr_prog: &crate::system::Program,
  device: Option<i32>,
  max_ram_bytes: usize,
  mut v7_cfg: FormalV7Config,
  root_claim_bytes: &[u8],
  root_outer_claims_bytes: &[u8],
  root_v7_proof_bytes: &[u8],
  initial_shards: usize,
  out_dir: &Path,
) -> Result<ShrunkRootForWhir, String> {
  configure_root_shrink_caps(&mut v7_cfg, device, initial_shards);
  let backend = FormalV7::new(ixvm_prog, aggr_prog, 1, device, v7_cfg)?
    .with_max_ram_bytes(max_ram_bytes);
  let lanes = backend.lanes(1)?;
  let root_proof = V7FormalProof::from_raw(
    ChildKind::Aggr,
    Arc::from(root_v7_proof_bytes),
    initial_shards,
  );
  let outcome = backend.shrink_root_to_single_shard(
    &lanes[0],
    root_claim_bytes,
    &root_proof,
    root_outer_claims_bytes,
  )?;
  let shrunk_bytes = outcome.proof.raw_bytes()?.to_vec();
  fs::write(out_dir.join("root_v7_1sh_proof.bin"), &shrunk_bytes)
    .map_err(|e| e.to_string())?;
  if let Some(ref env_bytes) = outcome.envelope_bytes {
    fs::write(out_dir.join("root_v7_1sh_envelope.bin"), env_bytes)
      .map_err(|e| e.to_string())?;
  }
  backend.release_device_memory(&lanes[0]);
  eprintln!(
    "[e2e-prove] unary root shrink {:?} completed in {:.2}s ({} B)",
    outcome.hop_shards,
    outcome.wall_s,
    shrunk_bytes.len(),
  );
  Ok(ShrunkRootForWhir {
    proof_bytes: shrunk_bytes,
    claims_bytes: outcome.claims_bytes,
    envelope_bytes: outcome.envelope_bytes,
    final_shards: outcome.proof.shards,
    hop_shards: outcome.hop_shards,
    wall_s: outcome.wall_s,
  })
}

/// Shrink an existing verified multi-shard Pure `v7` root proof down to a
/// single shard (`18 -> 4 -> 1`) via iterative unary `aggregation-v7` wraps
/// (or consume an already 1-shard root directly via `--aggr-vk` + `--root-claims`)
/// and optionally compress it via `Hop 2.5 -> Hop 3 -> Hop 4a -> Hop 4b` into
/// bound Option D2 `CertiWHIR` (`F9 04` / `F9 05`) terminal proofs.
#[allow(clippy::too_many_lines)]
pub fn run_v7_shrink_whir<I: Iterator<Item = String>>(
  mut args: I,
) -> Result<(), String> {
  let mut ixvm_path: Option<PathBuf> = None;
  let mut aggr_path: Option<PathBuf> = None;
  let mut aggr_vk_path: Option<PathBuf> = None;
  let mut root_claim_path: Option<PathBuf> = None;
  let mut root_claims_path: Option<PathBuf> = None;
  let mut root_proof_path: Option<PathBuf> = None;
  let mut out_dir: Option<PathBuf> = None;
  let mut hop25_dir: Option<PathBuf> = None;
  let mut disable_hop25 = false;
  let mut require_pinned_vk = true;
  let mut device: Option<i32> =
    if cfg!(feature = "cuda") { Some(0) } else { None };
  let mut max_ram_gib: usize = 0;
  let mut v7_params = configured_v7_params()?;
  let mut v7_max_cells: Option<u64> = None;
  let mut v7_aggr_max_cells: Option<u64> =
    configured_v7_kind_max_cells("IX_V7_AGGR_MAX_CELLS")?;
  let mut shard_max_rows_override: Option<usize> = None;
  let mut shard_max_rows_aggr: Option<usize> =
    configured_v7_kind_max_cells("IX_V7_AGGR_MAX_ROWS")?
      .map(|n| {
        usize::try_from(n).map_err(|_| "IX_V7_AGGR_MAX_ROWS overflow".to_owned())
      })
      .transpose()?;
  let mut whir_terminal = WhirTerminalChoice::Zk;
  let mut whir_preset = WhirPresetChoice::V7J;
  let mut whir_qpow_override: Option<usize> = None;
  let mut hop3_tier_override: Option<crate::whir_d2::Hop3Tier> = None;

  while let Some(arg) = args.next() {
    match arg.as_str() {
      "--ixvm" => ixvm_path = Some(PathBuf::from(args.next().ok_or("--ixvm requires PATH")?)),
      "--aggr" => aggr_path = Some(PathBuf::from(args.next().ok_or("--aggr requires PATH")?)),
      "--aggr-vk" => {
        aggr_vk_path =
          Some(PathBuf::from(args.next().ok_or("--aggr-vk requires PATH")?))
      },
      "--root-claim" => {
        root_claim_path =
          Some(PathBuf::from(args.next().ok_or("--root-claim requires PATH")?))
      },
      "--root-claims" => {
        root_claims_path =
          Some(PathBuf::from(args.next().ok_or("--root-claims requires PATH")?))
      },
      "--root-proof" => {
        root_proof_path =
          Some(PathBuf::from(args.next().ok_or("--root-proof requires PATH")?))
      },
      "--hop25-dir" => {
        hop25_dir =
          Some(PathBuf::from(args.next().ok_or("--hop25-dir requires DIR")?))
      },
      "--no-hop25" => disable_hop25 = true,
      "--require-pinned-vk" => require_pinned_vk = true,
      "--allow-unpinned-vk" => require_pinned_vk = false,
      "--out-dir" => {
        out_dir = Some(PathBuf::from(args.next().ok_or("--out-dir requires DIR")?))
      },
      "--device" => {
        let s = args.next().ok_or("--device requires cpu|N")?;
        device = if s.eq_ignore_ascii_case("cpu") || s.eq_ignore_ascii_case("none") {
          None
        } else {
          Some(s.parse().map_err(|e| format!("invalid --device {s:?}: {e}"))?)
        };
      },
      "--max-ram-gib" => {
        let s = args.next().ok_or("--max-ram-gib requires N")?;
        max_ram_gib = s.parse().map_err(|e| format!("invalid --max-ram-gib {s:?}: {e}"))?;
      },
      "--v7-arity" => {
        let s = args.next().ok_or("--v7-arity requires 16|8")?;
        v7_params = parse_v7_arity(&s)?;
      },
      "--v7-params" => {
        let s = args.next().ok_or("--v7-params requires arity16|arity8|ep1")?;
        v7_params = parse_v7_params(&s)?;
      },
      "--v7-max-cells" => {
        let s = args.next().ok_or("--v7-max-cells requires N")?;
        v7_max_cells = Some(s.parse().map_err(|e| format!("invalid --v7-max-cells {s:?}: {e}"))?);
      },
      "--v7-aggr-max-cells" => {
        let s = args.next().ok_or("--v7-aggr-max-cells requires N")?;
        v7_aggr_max_cells =
          Some(s.parse().map_err(|e| format!("invalid --v7-aggr-max-cells {s:?}: {e}"))?);
      },
      "--shard-max-rows" => {
        let s = args.next().ok_or("--shard-max-rows requires N")?;
        shard_max_rows_override =
          Some(s.parse().map_err(|e| format!("invalid --shard-max-rows {s:?}: {e}"))?);
      },
      "--v7-aggr-max-rows" => {
        let s = args.next().ok_or("--v7-aggr-max-rows requires N")?;
        shard_max_rows_aggr =
          Some(s.parse().map_err(|e| format!("invalid --v7-aggr-max-rows {s:?}: {e}"))?);
      },
      "--whir-terminal" => {
        let s = args
          .next()
          .ok_or("--whir-terminal requires zk|transparent|both|off")?;
        whir_terminal = WhirTerminalChoice::parse(&s)?;
      },
      "--whir-preset" => {
        let s = args.next().ok_or("--whir-preset requires cdhz25|v7-j|both")?;
        whir_preset = WhirPresetChoice::parse(&s)?;
      },
      "--whir-qpow" => {
        let s = args.next().ok_or("--whir-qpow requires N")?;
        whir_qpow_override = Some(s.parse().map_err(|e| format!("invalid --whir-qpow {s:?}: {e}"))?);
      },
      "--hop3-tier" => {
        let s = args.next().ok_or("--hop3-tier requires s1|s5|s8")?;
        hop3_tier_override = Some(crate::whir_d2::Hop3Tier::parse(&s).map_err(|e| e.to_string())?);
      },
      other => return Err(format!("unknown v7-shrink-whir argument {other:?}")),
    }
  }

  let root_proof_path = root_proof_path.ok_or("--root-proof is required")?;
  let out_dir = out_dir.ok_or("--out-dir is required")?;
  fs::create_dir_all(&out_dir).map_err(|e| format!("create {}: {e}", out_dir.display()))?;

  let t_total = Instant::now();
  let raw_proof_bytes = fs::read(&root_proof_path)
    .map_err(|e| format!("read {}: {e}", root_proof_path.display()))?;
  let raw_proof_bytes = crate::whir_d2::strip_v7_batch_proof_framing(&raw_proof_bytes)
    .map_err(|e| e.to_string())?
    .to_vec();

  let pb_in = whir_prover::decode_v7_pinned_batch_proof(&raw_proof_bytes)
    .map_err(|e| format!("decode input root v7 batch proof: {e:?}"))?;
  let initial_shards = pb_in.headers.len();

  let direct_1sh =
    initial_shards == 1 && aggr_vk_path.is_some() && root_claims_path.is_some();

  let (
    aggr_vk,
    root_claim_bytes_opt,
    shrunk_claims_bytes,
    shrunk_proof_bytes,
    shrunk_envelope_bytes,
    final_shards,
    hop_shards,
    shrink_wall_s,
    mut v7_verify_ms,
  ) = if direct_1sh {
    let vk_path = aggr_vk_path.as_ref().unwrap();
    let claims_path = root_claims_path.as_ref().unwrap();
    let aggr_vk =
      fs::read(vk_path).map_err(|e| format!("read {}: {e}", vk_path.display()))?;
    let claims_bytes = fs::read(claims_path)
      .map_err(|e| format!("read {}: {e}", claims_path.display()))?;
    let root_claim_bytes_opt = root_claim_path
      .as_ref()
      .map(|p| fs::read(p).map_err(|e| format!("read {}: {e}", p.display())))
      .transpose()?;
    // Fail closed: verify the 1-shard root batch proof against `aggr.vk.bin` + `root_claims.bin`!
    let t_v = Instant::now();
    if require_pinned_vk {
      let decoded_aggr = whir_prover::decode_v7_key_bytes(&aggr_vk, true)
        .map_err(|e| format!("decode input 1-shard aggr.vk for pin check: {e:?}"))?;
      let aggr_vk_auth = decoded_aggr.vk_auth_digest_64();
      if !crate::whir_d2::is_pinned_aggr_v7_vk64(&aggr_vk_auth) {
        return Err(format!(
          "input 1-shard aggr.vk Option 1A vk_auth_64 {} is not in the pinned aggregation-v7 set \
           (pass --allow-unpinned-vk only for non-canonical dev/bench runs)",
          crate::whir_d2::digest64_to_hex(&aggr_vk_auth)
        ));
      }
    }
    let (sys, params) = stark_verifier::v7::v7_vk_from_bytes(&aggr_vk)?;
    let claim_vals = decode_claims_vals(&claims_bytes)?;
    let slices: Vec<&[Val]> = claim_vals.iter().map(Vec::as_slice).collect();
    let proof_decoded = aiur::trace::stark::decode_v7_batch_proof(&raw_proof_bytes)
      .map_err(|e| format!("decode input 1-shard v7 root batch proof: {e}"))?;
    sys
      .verify_batch_statement(&slices, &proof_decoded.preamble.messages, &proof_decoded)
      .map_err(|e| format!("input 1-shard v7 root verify failed: {e:?}"))?;
    let verify_ms = t_v.elapsed().as_secs_f64() * 1000.0;
    let hdr = stark_shrinker::v7::V7EnvelopeHeader {
      zk: false,
      ext_degree: 5,
      params,
      fixed_outer_shape: false,
      salt_bytes: 0,
      shrinker_vk_digest_64: sys.vk_digest_64,
      claim_digest_64: stark_verifier::v7::v7_claim_digest_64(&claim_vals),
    };
    let env_bytes = stark_shrinker::v7::encode_v7_envelope(&hdr, &proof_decoded)?;
    (
      aggr_vk,
      root_claim_bytes_opt,
      claims_bytes,
      raw_proof_bytes,
      Some(env_bytes),
      1usize,
      vec![1usize],
      0.0f64,
      verify_ms,
    )
  } else {
    let ixvm_path = ixvm_path.ok_or(
      "--ixvm is required (or pass --aggr-vk + --root-claims for a direct 1-shard root)",
    )?;
    let aggr_path = aggr_path.as_ref().ok_or(
      "--aggr is required (or pass --aggr-vk + --root-claims for a direct 1-shard root)",
    )?;
    let root_claim_path = root_claim_path.ok_or("--root-claim is required")?;
    let ixvm_prog = load_program(&ixvm_path)?;
    let aggr_prog = load_program(aggr_path)?;
    let root_claim_bytes = fs::read(&root_claim_path)
      .map_err(|e| format!("read {}: {e}", root_claim_path.display()))?;

    let shard_max_rows = match shard_max_rows_override {
      Some(r) => r,
      None => configured_v7_shard_max_rows_for_device(device)?,
    };
    let effective_max_ram_bytes = if max_ram_gib > 0 {
      max_ram_gib.saturating_mul(1usize << 30)
    } else {
      record_pool::host::total_memory()
        .map(|total| ((total / 4).saturating_mul(3)).min(180usize << 30))
        .unwrap_or(0)
    };
    let mut v7_cfg = FormalV7Config {
      params: v7_params,
      mode: ProtocolMode::V7,
      terminal_whir: None,
      shard_max_cells: v7_max_cells,
      shard_max_cells_leaf: None,
      shard_max_cells_aggr: v7_aggr_max_cells,
      shard_max_rows,
      shard_max_rows_leaf: None,
      shard_max_rows_aggr,
      retention: configured_v7_retention().unwrap_or(V7Retention::Drop),
      zk_seed: None,
    };
    configure_root_shrink_caps(&mut v7_cfg, device, initial_shards);

    let backend = FormalV7::new(&ixvm_prog, &aggr_prog, 1, device, v7_cfg)?
      .with_max_ram_bytes(effective_max_ram_bytes);
    let outer = aggregate_controller::backend::Identity::outer_claim(
      &backend,
      ChildKind::Aggr,
      &root_claim_bytes,
    );
    let claims_bytes =
      aggregate_controller::backend::Identity::claims_bytes(&backend, &outer);
    let in_proof = V7FormalProof::from_raw(
      ChildKind::Aggr,
      Arc::from(raw_proof_bytes.as_slice()),
      initial_shards,
    );
    // Fail closed: verify the input root proof before shrinking.
    backend.verify(ChildKind::Aggr, &outer, &in_proof)?;

    let lanes = backend.lanes(1)?;
    let shrunk = backend.shrink_root_to_single_shard(
      &lanes[0],
      &root_claim_bytes,
      &in_proof,
      &claims_bytes,
    )?;
    let aggr_vk = backend.aggr_vk().to_vec();
    let shrunk_proof_bytes = shrunk.proof.raw_bytes()?.to_vec();
    let final_shards = shrunk.proof.shards;
    backend.release_device_memory(&lanes[0]);
    drop(lanes);
    drop(backend);
    (
      aggr_vk,
      Some(root_claim_bytes),
      shrunk.claims_bytes,
      shrunk_proof_bytes,
      shrunk.envelope_bytes,
      final_shards,
      shrunk.hop_shards,
      shrunk.wall_s,
      0.0f64,
    )
  };

  fs::write(out_dir.join("aggr.vk.bin"), &aggr_vk).map_err(|e| e.to_string())?;
  if let Some(ref rc) = root_claim_bytes_opt {
    fs::write(out_dir.join("root_claim.bin"), rc).map_err(|e| e.to_string())?;
  }
  fs::write(out_dir.join("root_claims.bin"), &shrunk_claims_bytes)
    .map_err(|e| e.to_string())?;
  fs::write(out_dir.join("root_v7_proof.bin"), &shrunk_proof_bytes)
    .map_err(|e| e.to_string())?;

  let mut v7_env_bytes = 0usize;
  let mut v7_tamper_rejected = false;
  if let Some(ref env_bytes) = shrunk_envelope_bytes {
    v7_env_bytes = env_bytes.len();
    fs::write(out_dir.join("root_v7_envelope.bin"), env_bytes)
      .map_err(|e| e.to_string())?;
    let t_v = Instant::now();
    let (sys, params) = stark_verifier::v7::v7_vk_from_bytes(&aggr_vk)?;
    let (hdr, proof) = stark_shrinker::v7::decode_v7_envelope(env_bytes)?;
    if hdr.params != params || hdr.shrinker_vk_digest_64 != sys.vk_digest_64 {
      return Err("shrunk root v7 envelope header mismatch".into());
    }
    let claim_vals = decode_claims_vals(&shrunk_claims_bytes)?;
    if hdr.claim_digest_64 != stark_verifier::v7::v7_claim_digest_64(&claim_vals) {
      return Err("shrunk root v7 envelope claim_digest_64 mismatch".into());
    }
    let slices: Vec<&[Val]> = claim_vals.iter().map(Vec::as_slice).collect();
    sys
      .verify_batch_statement(&slices, &proof.preamble.messages, &proof)
      .map_err(|e| format!("shrunk root v7 verify failed: {e:?}"))?;
    v7_verify_ms = t_v.elapsed().as_secs_f64() * 1000.0;

    let mut bad = env_bytes.clone();
    let mid = stark_shrinker::v7::V7_HEADER_LEN
      + (bad.len() - stark_shrinker::v7::V7_HEADER_LEN) / 2;
    bad[mid] ^= 1;
    v7_tamper_rejected = match stark_shrinker::v7::decode_v7_envelope(&bad) {
      Err(_) => true,
      Ok((_, bp)) => sys
        .verify_batch_statement(&slices, &bp.preamble.messages, &bp)
        .is_err(),
    };
    if !v7_tamper_rejected {
      return Err("CONTROL FAILED: shrunk root v7 verifier accepted tamper".into());
    }
  }

  let resolved_hop25 = if disable_hop25 {
    None
  } else {
    crate::hop25::Hop25BundleDir::resolve(
      hop25_dir.as_deref(),
      aggr_path.as_deref(),
    )?
  };
  let (hop25_report, whir_reports) = compress_root_to_terminal_whir(
    "v7-shrink-whir",
    &out_dir,
    device,
    &aggr_vk,
    &shrunk_claims_bytes,
    &shrunk_proof_bytes,
    final_shards,
    resolved_hop25.as_ref(),
    whir_terminal,
    whir_preset,
    whir_qpow_override,
    require_pinned_vk,
    hop3_tier_override,
  )?;

  let vram = cuda_vram_info(device);
  let summary = json!({
    "root_claim_b2m16": root_claim_bytes_opt.as_ref().map(|b| Address::hash(b).hex()),
    "aggr_vk_b2m16": Address::hash(&aggr_vk).hex(),
    "initial_shards": initial_shards,
    "final_shards": final_shards,
    "hop_shards": hop_shards,
    "shrink_wall_s": shrink_wall_s,
    "root_v7_proof_bytes": shrunk_proof_bytes.len(),
    "root_v7_envelope_bytes": v7_env_bytes,
    "root_v7_rust_verify_ms": v7_verify_ms,
    "root_v7_tamper_rejected": v7_tamper_rejected,
    "hop25": hop25_report,
    "terminal_whir": whir_reports,
    "total_wall_s": t_total.elapsed().as_secs_f64(),
    "rss_hwm_mib": rss_hwm_mib(),
    "vram_used_mib": vram.map(|(u, _)| u),
    "vram_total_mib": vram.map(|(_, t)| t),
  });
  let pretty =
    serde_json::to_string_pretty(&summary).map_err(|e| e.to_string())?;
  fs::write(out_dir.join("summary.json"), &pretty).map_err(|e| e.to_string())?;
  println!("{pretty}");
  Ok(())
}

#[cfg(test)]
mod mathlib_diag_tests {
  use super::*;
  use crate::system::{ProtocolParameters, System};
  use aiur::trace::stark::planning::default_device_cells_for_vram;
  use ixon::shard::{
    IXVM_A_RECORD_STORAGE_FACTOR, RECORD_STORAGE_FACTOR, ShardOrder,
    build_static_manifest, count_f52_backward_edges, measure_partition_overhead,
    predicted_record_bytes, static_block_profile,
  };
  use ixvm::fft::{FftSummary, giga, trace_chip_gpu_eligible};
  use std::collections::HashSet;

  #[test]
  fn v7_root_claims_roundtrip_all_roles_and_reject_aliases() {
    use multi_stark::p3_field::PrimeField64;
    use stark_verifier::v7::{
      v7_aggr_claims_bytes, v7_outer_claim_aggr, v7_outer_claim_ixvm,
    };
    let leaf = v7_outer_claim_ixvm(0, b"statement");
    let root = v7_outer_claim_aggr(1, b"allowed", b"statement");
    let aggr = v7_aggr_claims_bytes(&[&root]);
    let (narrow, _, _) =
      crate::hop25::hop25_narrow_claims_from_inner_claims(1, &aggr).unwrap();
    assert_eq!(decode_claims_vals(&narrow).unwrap()[0].len(), 20);
    for wire in [
      v7_aggr_claims_bytes(&[]),
      v7_aggr_claims_bytes(&[&[]]),
      v7_aggr_claims_bytes(&[&leaf]),
      aggr,
      narrow,
      v7_aggr_claims_bytes(&[&leaf, &[], &root, &[Val::ORDER_U64 - 1]]),
      v7_aggr_claims_bytes(&[&vec![1; 65_537]]),
    ] {
      let rows = decode_claims_vals(&wire).unwrap();
      assert_eq!(stark_verifier::claims_bytes(&rows), wire);
      assert!(decode_claims_vals(&wire[..wire.len() - 1]).is_err());
      let mut trailing = wire;
      trailing.extend_from_slice(&0u64.to_le_bytes());
      assert!(decode_claims_vals(&trailing).is_err());
    }
    for word in [Val::ORDER_U64, Val::ORDER_U64 + 1, u64::MAX] {
      assert!(decode_claims_vals(&v7_aggr_claims_bytes(&[&[word]])).is_err());
    }
    assert!(decode_claims_vals(&u64::MAX.to_le_bytes()).is_err());
    let mut bad_row = 1u64.to_le_bytes().to_vec();
    bad_row.extend_from_slice(&u64::MAX.to_le_bytes());
    assert!(decode_claims_vals(&bad_row).is_err());
  }

  #[test]
  fn terminal_whir_charges_shared_bridge_once_per_preset() {
    for tag in ["v7j", "cdhz25"] {
      let measured = || TerminalWhirTiming::Measured { prove_ms: 17.0, wall_ms: 53.0 }.charge(tag);
      let (prove, wall, shared) = measured();
      assert!(shared.is_none());
      let (bridge_prove, bridge_wall, owner) = TerminalWhirTiming::SharedBridge.charge(tag);
      assert_eq!(owner, Some(format!("terminal_whir_{tag}_zk.bin")));
      assert_eq!((prove + bridge_prove, wall + bridge_wall), (17.0, 53.0));
      // Direct two-mode runs do invoke the prover separately.
      let (other_prove, other_wall, _) = measured();
      assert_eq!((prove + other_prove, wall + other_wall), (34.0, 106.0));
    }
  }

  #[test]
  fn root_shrink_cpu_keeps_ram_sizing_and_explicit_limits() {
    let mut cfg = FormalV7Config::default();
    configure_root_shrink_caps(&mut cfg, None, 3);
    assert_eq!(cfg.shard_max_rows_aggr, None);
    assert_eq!(cfg.shard_max_cells_aggr.or(cfg.shard_max_cells), None);
    let ram = 8u64 << 30;
    let cells = crate::v7::default_v7_shard_max_cells_for_resources(
      None,
      cfg.params.log_blowup,
      Some(ram),
    );
    assert_eq!(cells, ram / (2 * 64));

    cfg.shard_max_cells = Some(50_000_000);
    cfg.shard_max_rows = 1 << 20;
    configure_root_shrink_caps(&mut cfg, None, 4);
    assert_eq!(cfg.shard_max_cells_aggr, None);
    assert_eq!(cfg.shard_max_rows_aggr, None);
    assert_eq!(cfg.shard_max_cells, Some(50_000_000));
    assert_eq!(cfg.shard_max_rows, 1 << 20);
  }

  #[test]
  fn root_shrink_gpu_lift_respects_explicit_aggregation_caps() {
    let mut cfg = FormalV7Config::default();
    configure_root_shrink_caps(&mut cfg, Some(0), 5);
    assert_eq!(cfg.shard_max_cells_aggr, None);
    assert_eq!(cfg.shard_max_rows_aggr, None);
    configure_root_shrink_caps(&mut cfg, Some(0), 4);
    assert_eq!(cfg.shard_max_cells_aggr, Some(12_000_000_000));
    assert_eq!(cfg.shard_max_rows_aggr, Some(1 << 25));

    for device in [None, Some(1)] {
      cfg.shard_max_cells_aggr = Some(40_000_000);
      cfg.shard_max_rows_aggr = Some(1 << 19);
      configure_root_shrink_caps(&mut cfg, device, 2);
      assert_eq!(cfg.shard_max_cells_aggr, Some(40_000_000));
      assert_eq!(cfg.shard_max_rows_aggr, Some(1 << 19));
    }
  }

  #[test]
  fn cli_rejects_retired_v6_flags_and_subcommands_fail_closed() {
    let e1 = run_e2e_prove(["--protocol", "v6"].into_iter().map(str::to_owned))
      .unwrap_err();
    assert!(e1.contains("Protocol v6") && e1.contains("retired"), "{e1}");

    let e2 = run_subtree_prove(
      ["--protocol", "v6"].into_iter().map(str::to_owned),
    )
    .unwrap_err();
    assert!(e2.contains("Protocol v6") && e2.contains("retired"), "{e2}");

    let e3 = run_bench_v6_v7(std::iter::empty()).unwrap_err();
    assert!(e3.contains("bench-v6-v7") && e3.contains("retired"), "{e3}");

    let e4 = run_e2e_prove(["--v7-arity", "2"].into_iter().map(str::to_owned))
      .unwrap_err();
    assert!(e4.contains("retired"), "{e4}");

    let e5 = run_e2e_prove(
      ["--v7-params", "inner"].into_iter().map(str::to_owned),
    )
    .unwrap_err();
    assert!(e5.contains("retired"), "{e5}");

    let e6 = run_bench_v7(["--v7-arity", "2"].into_iter().map(str::to_owned))
      .unwrap_err();
    assert!(e6.contains("retired"), "{e6}");
  }

  fn gpu_generated_mask(sys: &System) -> Vec<bool> {
    let prog = sys.program();
    let map_names: HashSet<&str> = prog
      .checked()
      .program()
      .maps
      .iter()
      .map(|m| m.name.as_str())
      .collect();
    let eligible = trace_chip_gpu_eligible(prog.trace(), &map_names);
    let verifier = sys.verifier();
    verifier
      .statistics()
      .iter()
      .map(|c| {
        if c.preprocessed_height > 0 || c.name.starts_with("memory_") {
          false
        } else {
          c.name
            .split('+')
            .all(|part| eligible.get(part).copied().unwrap_or(false))
        }
      })
      .collect()
  }

  fn record_storage_estimate(rec: &aiur::Execution<crate::Field>) -> usize {
    let s = rec.storage_usage();
    s.query_vector_capacity_bytes
      .saturating_add(s.query_index_estimate_bytes)
      .saturating_add(s.query_refs_bytes)
      .saturating_add(s.rom_vector_capacity_bytes)
      .saturating_add(s.rom_index_estimate_bytes)
  }

  #[test]
  fn diag_mathlib_shard_sweep() {
    if std::env::var("IX_DIAG_SHARD_SWEEP").as_deref() != Ok("1") {
      return;
    }
    let ixe_path = std::env::var("IX_DIAG_IXE")
      .expect("IX_DIAG_IXE must be set for IX_DIAG_SHARD_SWEEP=1");
    let out_dir = PathBuf::from(
      std::env::var("IX_DIAG_OUT_DIR")
        .expect("IX_DIAG_OUT_DIR must be set for IX_DIAG_SHARD_SWEEP=1"),
    );
    fs::create_dir_all(&out_dir).unwrap();
    let t0 = Instant::now();
    let env = Env::get_anon_mmap(Path::new(&ixe_path)).unwrap();
    let load_s = t0.elapsed().as_secs_f64();
    let t1 = Instant::now();
    let profile = static_block_profile(&env);
    let prof_s = t1.elapsed().as_secs_f64();
    eprintln!(
      "[diag-shard] loaded {} in {load_s:.1}s, static_block_profile ({} blocks, {} edges) in {prof_s:.1}s",
      ixe_path,
      profile.num_blocks(),
      profile.num_edges(),
    );

    let mut by_size: Vec<(u32, usize)> = (0..profile.num_blocks())
      .filter(|&i| !profile.is_outside_logic(i as u32))
      .map(|i| (profile.block(i as u32).serialized_size, i))
      .collect();
    by_size.sort_unstable_by(|a, b| b.0.cmp(&a.0));
    eprintln!("[diag-shard] TOP-15 claimable blocks by serialized_size:");
    for &(sz, i) in by_size.iter().take(15) {
      let sig = profile.cost_signals(i as u32);
      let b = profile.block(i as u32);
      let mega = profile.is_mega_isolated(
        i as u32,
        ixon::shard::DEFAULT_TARGET_TRACE_CELLS,
      );
      eprintln!(
        "  blk#{i} size={sz}B ({:.2}MB) consts={} dag_nodes={} log2_tree={} nat_limbs={} reduce={} est_l2={} mega={mega}",
        f64::from(sz) / 1e6,
        b.const_count,
        sig.dag_nodes,
        sig.log2_tree_size,
        sig.max_nat_limbs,
        sig.has_reduce,
        sig.est_trace_log2,
      );
    }

    let mut by_dag: Vec<(u32, usize)> = (0..profile.num_blocks())
      .filter(|&i| !profile.is_outside_logic(i as u32))
      .map(|i| (profile.cost_signals(i as u32).dag_nodes, i))
      .collect();
    by_dag.sort_unstable_by(|a, b| b.0.cmp(&a.0));
    eprintln!("[diag-shard] TOP-15 claimable blocks by dag_nodes:");
    for &(dn, i) in by_dag.iter().take(15) {
      let sig = profile.cost_signals(i as u32);
      let b = profile.block(i as u32);
      let mega = profile.is_mega_isolated(
        i as u32,
        ixon::shard::DEFAULT_TARGET_TRACE_CELLS,
      );
      eprintln!(
        "  blk#{i} dag_nodes={dn} size={}B ({:.2}MB) ratio={:.2}x log2_tree={} nat_limbs={} reduce={} est_l2={} mega={mega}",
        b.serialized_size,
        f64::from(b.serialized_size) / 1e6,
        f64::from(dn) / f64::from(b.serialized_size.max(1)),
        sig.log2_tree_size,
        sig.max_nat_limbs,
        sig.has_reduce,
        sig.est_trace_log2,
      );
    }

    let mega_count = (0..profile.num_blocks())
      .filter(|&i| {
        profile.is_mega_isolated(
          i as u32,
          ixon::shard::DEFAULT_TARGET_TRACE_CELLS,
        )
      })
      .count();
    let reduce_big_nat = (0..profile.num_blocks())
      .filter(|&i| {
        !profile.is_outside_logic(i as u32)
          && profile.cost_signals(i as u32).max_nat_limbs >= 4
          && profile.cost_signals(i as u32).has_reduce
      })
      .count();
    eprintln!(
      "[diag-shard] mega_isolated_blocks={mega_count}, reduce_nat>=256b_blocks={reduce_big_nat}"
    );

    let ns: Vec<usize> = std::env::var("IX_DIAG_NS")
      .ok()
      .map(|s| {
        s.split(',')
          .filter_map(|p| p.trim().parse::<usize>().ok())
          .collect()
      })
      .filter(|v: &Vec<usize>| !v.is_empty())
      .unwrap_or_else(|| vec![128, 192, 256, 384, 512]);
    let tag = std::env::var("IX_DIAG_TAG").unwrap_or_else(|_| "base".into());
    for n in ns {
      let ts = Instant::now();
      let cfg = ShardPlanConfig::with_target_shards(n)
        .with_balance(0.05)
        .with_order(ShardOrder::SmallestFirst)
        .with_ixvm_a(true)
        .with_rebalance(true);
      let (manifest, moves) = build_static_manifest(&profile, &cfg);
      let elapsed = ts.elapsed().as_secs_f64();
      let m = measure_partition_overhead(&profile, &manifest);
      let back = count_f52_backward_edges(&profile, &manifest);
      let singletons =
        manifest.shards.iter().filter(|s| s.blocks.len() == 1).count();
      let mut own_sizes: Vec<u64> =
        manifest.shards.iter().map(|s| s.own_size).collect();
      own_sizes.sort_unstable();
      let own_min = own_sizes.first().copied().unwrap_or(0);
      let own_max = own_sizes.last().copied().unwrap_or(0);
      let own_mean =
        own_sizes.iter().sum::<u64>() as f64 / own_sizes.len().max(1) as f64;
      let own_p90 = own_sizes[(own_sizes.len().saturating_sub(1) * 9) / 10];
      let mut pred_a: Vec<(f64, u32, usize, u64, u64)> = manifest
        .shards
        .iter()
        .map(|s| {
          let pr = predicted_record_bytes(s.own_size, s.cross_ingress) as f64
            * IXVM_A_RECORD_STORAGE_FACTOR
            / (1u64 << 30) as f64;
          (pr, s.id, s.blocks.len(), s.own_size, s.cross_ingress)
        })
        .collect();
      pred_a.sort_by(|a, b| a.0.total_cmp(&b.0));
      let pa_min = pred_a.first().map_or(0.0, |x| x.0);
      let pa_mean =
        pred_a.iter().map(|x| x.0).sum::<f64>() / pred_a.len().max(1) as f64;
      let pa_p90 = pred_a[(pred_a.len().saturating_sub(1) * 9) / 10].0;
      let pa_max = pred_a.last().map_or(0.0, |x| x.0);
      let pc_mean =
        pa_mean * (RECORD_STORAGE_FACTOR / IXVM_A_RECORD_STORAGE_FACTOR);
      let pc_max =
        pa_max * (RECORD_STORAGE_FACTOR / IXVM_A_RECORD_STORAGE_FACTOR);
      let out_path = out_dir.join(format!("Mathlib-{n}-{tag}.ixes"));
      fs::write(&out_path, manifest.to_bytes()).unwrap();
      eprintln!(
        "[diag-shard] N={n} ({tag}): shards={} empty={} singletons={singletons} f52_back={back} moves={moves} time={elapsed:.1}s | \
         own[min={:.2} mean={:.2} p90={:.2} max={:.2} MB, imb={:.2}x] | \
         cross={:.1}MB ({:.1}% own, dup={:.1}%) | \
         pred_ixvmA[min={pa_min:.2} mean={pa_mean:.2} p90={pa_p90:.2} max={pa_max:.2} GiB, spread={:.2}x] | \
         pred_ixvmC[mean={pc_mean:.2} max={pc_max:.2} GiB] | \
         fft_spread={:.2}x joins={} join_in_blks={}",
        m.num_shards,
        m.num_shards - m.nonempty_shards,
        own_min as f64 / 1e6,
        own_mean / 1e6,
        own_p90 as f64 / 1e6,
        own_max as f64 / 1e6,
        own_max as f64 / own_mean.max(1.0),
        m.total_cross_ingress_bytes as f64 / 1e6,
        m.cross_byte_overhead_ratio * 100.0,
        m.cross_const_duplication_ratio * 100.0,
        m.record_spread,
        m.static_cost_spread,
        m.agg_join_count,
        m.agg_join_assumed_block_inputs,
      );
      eprintln!(
        "  top-5 heaviest shards (N={n}): {:?}",
        pred_a
          .iter()
          .rev()
          .take(5)
          .map(|&(pr, id, blks, own, cross)| format!(
            "s{id}: predA={pr:.2}GiB blks={blks} own={:.2}MB cross={:.2}MB",
            own as f64 / 1e6,
            cross as f64 / 1e6
          ))
          .collect::<Vec<_>>()
      );
    }
  }

  #[test]
  fn diag_mathlib_plan_sim() {
    if std::env::var("IX_DIAG_PLAN_SIM").as_deref() != Ok("1") {
      return;
    }
    let ixe_path = std::env::var("IX_DIAG_IXE").expect("IX_DIAG_IXE");
    let ixes_path = std::env::var("IX_DIAG_IXES").expect("IX_DIAG_IXES");
    let ixvm_path = std::env::var("IX_DIAG_IXVM").expect("IX_DIAG_IXVM");

    let env = Env::get_anon_mmap(Path::new(&ixe_path)).unwrap();
    let manifest =
      ShardManifest::from_bytes(&fs::read(&ixes_path).unwrap()).unwrap();
    let ixvm_prog = load_program(Path::new(&ixvm_path)).unwrap();
    let ixvm_entry = ixvm::resolve_entry(ixvm_prog.checked()).unwrap();
    let ixvm_sys =
      System::prepare(&ixvm_prog, ProtocolParameters::default()).unwrap();
    let gpu_mask = gpu_generated_mask(&ixvm_sys);
    let gpu_count = gpu_mask.iter().filter(|&&b| b).count();
    let total_circuits = gpu_mask.len();
    let fixed_plan =
      ixvm_sys.verifier().plan_fixed(&Options::default(), 0).unwrap();
    eprintln!(
      "[diag-plan] ixvm={} exec={} circuits={total_circuits} gpu_eligible={gpu_count}/{total_circuits} fixed_prep_peak={:.2} MiB",
      ixvm_path,
      ixvm_prog.executor_name(),
      fixed_plan.proving_peak_bytes as f64 / (1u64 << 20) as f64,
    );

    let blocks_per_shard: Vec<Vec<Address>> =
      manifest.shards.iter().map(|s| s.blocks.clone()).collect();
    let owned_all = owned_per_shard(&env, &blocks_per_shard).unwrap();
    let inert = inert_users(&env);
    let ctx = claim_context(&env, true).unwrap();

    let selected_ids: Vec<usize> =
      if let Ok(raw) = std::env::var("IX_DIAG_SHARD_IDS") {
        raw
          .split(',')
          .filter_map(|s| s.trim().parse::<usize>().ok())
          .collect()
      } else {
        let mut ranked: Vec<(u64, usize)> = manifest
          .shards
          .iter()
          .enumerate()
          .filter(|(i, _)| !owned_all[*i].is_empty())
          .map(|(i, s)| (s.own_size + s.cross_ingress / 3, i))
          .collect();
        ranked.sort_unstable();
        let len = ranked.len();
        let mut picks = vec![
          ranked[0].1,
          ranked[len / 4].1,
          ranked[len / 2].1,
          ranked[(len * 3) / 4].1,
          ranked[(len * 9) / 10].1,
          ranked[len - 1].1,
        ];
        picks.sort_unstable();
        picks.dedup();
        picks
      };

    let pool = RecordPool::new(192usize << 30, 1usize << 20);
    let role_maps_cache = Mutex::new(None);
    let gib = (1u64 << 30) as f64;
    let vram_96 = 96u64 << 30;
    let configs: &[(&str, u64, u64, bool)] = &[
      ("base_12G_1.5B_host", 12 << 30, 1_500_000_000, false),
      ("base_12G_1.5B_gpu", 12 << 30, 1_500_000_000, true),
      ("opt_16G_2.0B_host", 16 << 30, 2_000_000_000, false),
      ("opt_16G_2.0B_gpu", 16 << 30, 2_000_000_000, true),
      ("opt_20G_2.0B_gpu", 20 << 30, 2_000_000_000, true),
      ("opt_24G_2.2B_host", 24 << 30, 2_200_000_000, false),
      ("opt_24G_2.2B_gpu", 24 << 30, 2_200_000_000, true),
      ("opt_24G_2.4B_gpu", 24 << 30, 2_400_000_000, true),
    ];
    let mut shard_sums = vec![0usize; configs.len()];
    let mut max_dev_peak = vec![0u64; configs.len()];
    let mut max_host_peak = vec![0u64; configs.len()];
    let mut tested = 0usize;

    for idx in selected_ids {
      let owned = &owned_all[idx];
      let Some((expected, _)) =
        shard_check_env_claim(&ctx, &env, &inert, owned)
      else {
        continue;
      };
      let res = pool.try_admit().unwrap().unwrap();
      let t0 = Instant::now();
      let (_cb, args, rec) = execute_ixvm_claim_record(
        &ixvm_prog,
        ixvm_entry,
        None,
        &role_maps_cache,
        &env,
        &inert,
        owned,
        &expected,
        &res,
      )
      .unwrap();
      let exec_s = t0.elapsed().as_secs_f64();
      let pre_bytes = record_storage_estimate(&rec);
      let stats = ixvm_sys.verifier().execution_statistics(&rec);
      let fft = FftSummary::from_execution_statistics(&stats);
      let total_cells = fft.stage1_words + fft.stage2_words + fft.quotient_words;
      let tallest = stats
        .circuits
        .iter()
        .filter(|c| c.shape.preprocessed_height == 0)
        .map(|c| c.rows.next_power_of_two())
        .max()
        .unwrap_or(0);
      let dev_rec_est = (pre_bytes as u64).min(12 << 30);
      let s_info = &manifest.shards[idx];
      eprintln!(
        "\n[diag-plan] shard {idx} (id={}, own={:.2}MB, cross={:.2}MB, consts={}): \
         exec={exec_s:.2}s insns={} rec={:.2}GiB total_cells={:.2}B tallest={tallest} fft={:.2}Gbfly",
        s_info.id,
        s_info.own_size as f64 / 1e6,
        s_info.cross_ingress as f64 / 1e6,
        owned.len(),
        rec.instructions,
        pre_bytes as f64 / gib,
        total_cells as f64 / 1e9,
        giga(fft.total_fft_butterflies),
      );
      let empty_gen = vec![false; total_circuits];
      for (ci, &(label, ws, cells, use_gpu)) in configs.iter().enumerate() {
        let gen_mask = if use_gpu { &gpu_mask } else { &empty_gen };
        let dev_rec = if use_gpu { dev_rec_est } else { 0 };
        let plan = ixvm_sys
          .verifier()
          .simulate_cuda_plan(
            &rec,
            ws,
            vram_96,
            Some(cells),
            None,
            gen_mask,
            dev_rec,
          )
          .unwrap();
        shard_sums[ci] += plan.shards;
        max_dev_peak[ci] = max_dev_peak[ci].max(plan.device_peak_bytes);
        max_host_peak[ci] = max_host_peak[ci].max(plan.proving_peak_bytes);
        eprintln!(
          "  {label:<20} shards={} shard_cells={:.2}B max_rows={} dev_peak={:.2}GiB/88GiB host_peak={:.2}GiB/{:.0}GiB pipe={} fits={}",
          plan.shards,
          plan.shard_cells as f64 / 1e9,
          plan.max_rows,
          plan.device_peak_bytes as f64 / gib,
          plan.proving_peak_bytes as f64 / gib,
          ws as f64 / gib,
          plan.pipelined,
          plan.fits,
        );
      }
      let t_prep = Instant::now();
      let prepared = ixvm_sys
        .verifier()
        .prepare_host(rec, ixvm_entry, &args)
        .unwrap();
      let post_bytes = record_storage_estimate(prepared.record());
      eprintln!(
        "  prepare_host={:.2}s rec: {:.2}GiB -> {:.2}GiB (meta={:.1}MiB)",
        t_prep.elapsed().as_secs_f64(),
        pre_bytes as f64 / gib,
        post_bytes as f64 / gib,
        prepared.retained_bytes() as f64 / (1u64 << 20) as f64,
      );
      drop(prepared);
      drop(res);
      tested += 1;
    }
    eprintln!("\n[diag-plan] SUMMARY ({tested} shards on {ixes_path}):");
    for (ci, &(label, _, _, _)) in configs.iter().enumerate() {
      eprintln!(
        "  {label:<20} mean_shards={:.2} max_dev_peak={:.2}GiB max_host_peak={:.2}GiB",
        shard_sums[ci] as f64 / tested.max(1) as f64,
        max_dev_peak[ci] as f64 / gib,
        max_host_peak[ci] as f64 / gib,
      );
    }
    let _ = default_device_cells_for_vram(Some(vram_96));
  }

  #[test]
  fn cli_parses_and_rejects_invalid_quad_joins_flag() {
    let bad_e2e = run_e2e_prove(
      ["--quad-joins", "bogus"].into_iter().map(str::to_owned),
    )
    .unwrap_err();
    assert!(bad_e2e.contains("invalid quad-joins mode"), "{bad_e2e}");

    let bad_sub = run_subtree_prove(
      ["--quad-joins", "bogus"].into_iter().map(str::to_owned),
    )
    .unwrap_err();
    assert!(bad_sub.contains("invalid quad-joins mode"), "{bad_sub}");

    for mode in ["off", "hybrid", "full"] {
      let err = run_e2e_prove(
        ["--quad-joins", mode].into_iter().map(str::to_owned),
      )
      .unwrap_err();
      assert!(
        err.contains("--ixe is required"),
        "mode={mode}: expected flag accepted and missing --ixe, got {err}"
      );
    }
  }
}
