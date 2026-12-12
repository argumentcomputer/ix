//! Offline claim-partitioning sweep & Channel-8 boundary cut analyzer.
//!
//! Measures Claim-0 startup size, predicted record spread, cross-claim
//! assumed-constant duplication overhead (`Channel 8` boundary cut), and
//! aggregation-tree join assumption-merge volume across configurable shard
//! counts (e.g. `3,6,9,12`) or owned/record size thresholds on any `.ixe`
//! environment.
//!
//! ```text
//! cargo run --release -p ixon --example shard_sweep -- <env.ixe>
//!   [--counts 3,6,9,12]
//!   [--max-owned-mb <f64>]
//!   [--max-record-gib <f64>]
//!   [--order smallest-first|bisection]
//!   [--balance 0.05]
//!   [--no-rebalance]
//!   [--write-dir <dir>]
//! ```

#![allow(clippy::cast_precision_loss)]
#![allow(clippy::cast_possible_truncation)]
#![allow(clippy::cast_sign_loss)]

use std::path::{Path, PathBuf};
use std::time::Instant;

use ixon::env::Env as IxonEnv;
use ixon::shard::{
  ShardManifest, ShardOrder, ShardPlanConfig, build_static_manifest,
  format_partition_sweep, measure_partition_overhead, static_block_profile,
  static_env_bytes,
};

struct CliArgs {
  env_path: PathBuf,
  counts: Vec<usize>,
  max_owned_mb: Option<f64>,
  max_record_gib: Option<f64>,
  order: ShardOrder,
  balance: f64,
  rebalance: bool,
  write_dir: Option<PathBuf>,
}

fn usage() -> &'static str {
  "usage: shard_sweep <env.ixe> [--counts 3,6,9,12] [--max-owned-mb N] \
   [--max-record-gib N] [--order smallest-first|bisection] [--balance 0.05] \
   [--no-rebalance] [--write-dir DIR]"
}

fn parse_args() -> Result<CliArgs, String> {
  let mut args = std::env::args().skip(1);
  let env_path = PathBuf::from(args.next().ok_or_else(|| usage().to_owned())?);
  let mut counts = vec![3usize, 6, 9, 12];
  let mut max_owned_mb = None;
  let mut max_record_gib = None;
  let mut order = ShardOrder::SmallestFirst;
  let mut balance = 0.05f64;
  let mut rebalance = true;
  let mut write_dir = None;

  while let Some(flag) = args.next() {
    match flag.as_str() {
      "--counts" => {
        let raw = args.next().ok_or("--counts requires a value")?;
        counts = raw
          .split(',')
          .map(|s| {
            s.trim()
              .parse::<usize>()
              .map_err(|e| format!("invalid count '{s}': {e}"))
          })
          .collect::<Result<Vec<_>, _>>()?;
        if counts.is_empty() {
          return Err("--counts must contain at least one value".into());
        }
      },
      "--max-owned-mb" => {
        let raw = args.next().ok_or("--max-owned-mb requires a value")?;
        let mb: f64 = raw
          .parse()
          .map_err(|e| format!("invalid --max-owned-mb '{raw}': {e}"))?;
        if !mb.is_finite() || mb <= 0.0 {
          return Err("--max-owned-mb must be positive".into());
        }
        max_owned_mb = Some(mb);
      },
      "--max-record-gib" => {
        let raw = args.next().ok_or("--max-record-gib requires a value")?;
        let gib: f64 = raw
          .parse()
          .map_err(|e| format!("invalid --max-record-gib '{raw}': {e}"))?;
        if !gib.is_finite() || gib <= 0.0 {
          return Err("--max-record-gib must be positive".into());
        }
        max_record_gib = Some(gib);
      },
      "--order" => {
        let raw = args.next().ok_or("--order requires a value")?;
        order = match raw.as_str() {
          "smallest-first" => ShardOrder::SmallestFirst,
          "bisection" => ShardOrder::Bisection,
          other => {
            return Err(format!(
              "unknown --order '{other}' (expected smallest-first or bisection)"
            ));
          },
        };
      },
      "--balance" => {
        let raw = args.next().ok_or("--balance requires a value")?;
        balance =
          raw.parse().map_err(|e| format!("invalid --balance '{raw}': {e}"))?;
      },
      "--no-rebalance" => {
        rebalance = false;
      },
      "--write-dir" => {
        let raw = args.next().ok_or("--write-dir requires a path")?;
        write_dir = Some(PathBuf::from(raw));
      },
      "-h" | "--help" => return Err(usage().to_owned()),
      other => return Err(format!("unknown argument '{other}'\n{}", usage())),
    }
  }

  Ok(CliArgs {
    env_path,
    counts,
    max_owned_mb,
    max_record_gib,
    order,
    balance,
    rebalance,
    write_dir,
  })
}

fn write_manifest(
  dir: &Path,
  manifest: &ShardManifest,
  order: ShardOrder,
) -> Result<PathBuf, String> {
  std::fs::create_dir_all(dir)
    .map_err(|e| format!("create {}: {e}", dir.display()))?;
  let tag = match order {
    ShardOrder::SmallestFirst => "sf",
    ShardOrder::Bisection => "bi",
  };
  let path = dir.join(format!("shards_{}_{tag}.ixes", manifest.shards.len()));
  std::fs::write(&path, manifest.to_bytes())
    .map_err(|e| format!("write {}: {e}", path.display()))?;
  Ok(path)
}

fn run() -> Result<(), String> {
  let cli = parse_args()?;
  let t0 = Instant::now();
  let env = IxonEnv::get_anon_mmap(&cli.env_path)
    .map_err(|e| format!("load {}: {e}", cli.env_path.display()))?;
  let t_load = t0.elapsed();
  let t1 = Instant::now();
  let profile = static_block_profile(&env);
  let t_prof = t1.elapsed();

  let total_consts: u64 =
    profile.blocks().iter().map(|b| u64::from(b.const_count)).sum();
  println!(
    "env={} blocks={} consts={} edges={} own={:.2} MB (load={t_load:.2?}, graph={t_prof:.2?})",
    cli.env_path.display(),
    profile.num_blocks(),
    total_consts,
    profile.num_edges(),
    static_env_bytes(&profile) / 1e6,
  );

  let base_cfg = ShardPlanConfig::default()
    .with_balance(cli.balance)
    .with_rebalance(cli.rebalance)
    .with_order(cli.order);

  if cli.max_owned_mb.is_some() || cli.max_record_gib.is_some() {
    let mut cfg = base_cfg;
    if let Some(mb) = cli.max_owned_mb {
      cfg.max_owned_bytes_per_shard = Some((mb * 1e6).round().max(1.0) as u64);
    } else if let Some(gib) = cli.max_record_gib {
      cfg.max_record_bytes_per_shard =
        Some((gib * (1u64 << 30) as f64).round().max(1.0) as u64);
    }
    let resolved = cfg.resolve_num_shards(&profile);
    println!(
      "threshold resolved to {resolved} shard(s), order={:?}:",
      cli.order
    );
    let (manifest, _) = build_static_manifest(&profile, &cfg);
    let metrics = measure_partition_overhead(&profile, &manifest);
    print!("{}", format_partition_sweep(&[metrics]));
    if let Some(dir) = &cli.write_dir {
      let path = write_manifest(dir, &manifest, cli.order)?;
      println!("wrote {}", path.display());
    }
    return Ok(());
  }

  let mut bisection_cfg = base_cfg;
  bisection_cfg.order = ShardOrder::Bisection;
  let mut results = Vec::with_capacity(cli.counts.len());
  let mut order_deltas = Vec::with_capacity(cli.counts.len());
  for &k in &cli.counts {
    let mut cfg = bisection_cfg;
    cfg.target_shards = Some(k.max(1));
    let (mut manifest, _) = build_static_manifest(&profile, &cfg);
    let bi_c0 = measure_partition_overhead(&profile, &manifest)
      .claim0_predicted_record_bytes;
    if cli.order == ShardOrder::SmallestFirst {
      manifest.order_smallest_first();
    }
    let metrics = measure_partition_overhead(&profile, &manifest);
    order_deltas.push((
      metrics.nonempty_shards,
      bi_c0,
      metrics.claim0_predicted_record_bytes,
    ));
    results.push((manifest, metrics));
  }
  let metrics: Vec<_> = results.iter().map(|(_, m)| m.clone()).collect();
  println!(
    "\nOrder: {:?} (balance={}, rebalance={}):",
    cli.order, cli.balance, cli.rebalance
  );
  print!("{}", format_partition_sweep(&metrics));
  if cli.order == ShardOrder::SmallestFirst {
    let gib = (1u64 << 30) as f64;
    println!("\nClaim-0 Bisection -> SmallestFirst delta:");
    for (k, bi_c0, sf_c0) in order_deltas {
      let pct = if bi_c0 == 0 {
        0.0
      } else {
        (sf_c0 as f64 / bi_c0 as f64 - 1.0) * 100.0
      };
      println!(
        "  shards={k:>2}: {:.2} GiB -> {:.2} GiB ({pct:+.1}%)",
        bi_c0 as f64 / gib,
        sf_c0 as f64 / gib,
      );
    }
  }

  if let Some(dir) = &cli.write_dir {
    for (manifest, _) in &results {
      let path = write_manifest(dir, manifest, cli.order)?;
      println!("wrote {}", path.display());
    }
  }
  Ok(())
}

fn main() {
  if let Err(err) = run() {
    eprintln!("shard_sweep: {err}");
    std::process::exit(1);
  }
}
