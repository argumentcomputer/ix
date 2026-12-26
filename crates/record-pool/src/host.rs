//! Host memory as the prover sizes it: the machine's total memory (capped by
//! any static cgroup memory ceiling), less one fixed reservation.
//!
//! Sizing deliberately ignores fluctuating `MemAvailable`: free memory changes
//! with page cache, tmpfs and other processes, so deriving budgets from it
//! would give the same environment different partitions on the same machine.
//! Static cgroup ceilings (`memory.max` on cgroup v2, `memory.limit_in_bytes`
//! on cgroup v1) are deterministic per-container limits and are honored so a
//! prover running inside systemd/Docker/K8s/CI cgroups does not size beyond
//! its container ceiling.
use std::{
  fs,
  path::{Path, PathBuf},
};

/// Percent of effective total memory reserved for the operating system,
/// allocator pages and transient buffers. It is the only reservation taken
/// from the host: records, prover workspaces and resident state all come out
/// of the rest.
pub const RESERVED_PERCENT: usize = 20;

/// Default per-lane upper cap (48 GiB) on a prover process's automatic
/// host-RAM budget when `--max-ram` is omitted.
///
/// Prevents a single-GPU run on a large (256–512 GiB) server from claiming
/// ~200+ GiB of host RSS before record admission throttles. Callers needing a
/// larger budget pass `--max-ram` explicitly, or set [`DEFAULT_BUDGET_CAP_GIB_ENV`].
pub const DEFAULT_MAX_BUDGET_BYTES: usize = 48 << 30;

/// Optional environment variable overriding [`DEFAULT_MAX_BUDGET_BYTES`] per
/// lane (in GiB; `"0"` / `"unlimited"` disables the cap and uses the full
/// `100 - RESERVED_PERCENT` fraction of host memory).
pub const DEFAULT_BUDGET_CAP_GIB_ENV: &str = "IX_DEFAULT_MAX_RAM_GIB";

fn meminfo_bytes(meminfo: &str, field: &str) -> Option<usize> {
  let rest = meminfo.lines().find_map(|l| l.strip_prefix(field))?;
  let kib: usize = rest.trim().strip_suffix("kB")?.trim().parse().ok()?;
  kib.checked_mul(1024)
}

fn parse_cgroup_v2_path(proc_self_cgroup: &str) -> Option<&str> {
  proc_self_cgroup.lines().find_map(|line| {
    let trimmed = line.trim();
    trimmed.strip_prefix("0::")
  })
}

fn parse_cgroup_v1_memory_path(proc_self_cgroup: &str) -> Option<&str> {
  proc_self_cgroup.lines().find_map(|line| {
    let trimmed = line.trim();
    let (_, rest) = trimmed.split_once(':')?;
    let (controllers, path) = rest.split_once(':')?;
    controllers.split(',').any(|c| c == "memory").then_some(path)
  })
}

fn parse_cgroup_limit(contents: &str) -> Option<usize> {
  let trimmed = contents.trim();
  if trimmed.is_empty() || trimmed == "max" {
    return None;
  }
  let raw: u64 = trimmed.parse().ok()?;
  if raw == 0 {
    return None;
  }
  usize::try_from(raw).ok()
}

fn walk_cgroup_min(root: &Path, rel: &str, filename: &str) -> Option<usize> {
  let mut dirs: Vec<PathBuf> = vec![root.to_path_buf()];
  let mut cur = root.to_path_buf();
  for seg in rel.split('/') {
    if seg.is_empty() || seg == "." || seg == ".." {
      continue;
    }
    cur.push(seg);
    dirs.push(cur.clone());
  }
  let mut best: Option<usize> = None;
  for dir in dirs.into_iter().rev() {
    if let Ok(text) = fs::read_to_string(dir.join(filename))
      && let Some(limit) = parse_cgroup_limit(&text)
    {
      best = Some(best.map_or(limit, |cur_min| cur_min.min(limit)));
    }
  }
  best
}

fn cgroup_memory_limit_in(
  cgroup_root: &Path,
  proc_self_cgroup: &str,
) -> Option<usize> {
  if let Some(v2_rel) = parse_cgroup_v2_path(proc_self_cgroup)
    && let Some(limit) = walk_cgroup_min(cgroup_root, v2_rel, "memory.max")
  {
    return Some(limit);
  }
  let v1_rel = parse_cgroup_v1_memory_path(proc_self_cgroup).unwrap_or("");
  walk_cgroup_min(&cgroup_root.join("memory"), v1_rel, "memory.limit_in_bytes")
}

/// Static cgroup memory ceiling (`memory.max` for cgroup v2,
/// `memory.limit_in_bytes` for cgroup v1), in bytes, if bounded.
pub fn cgroup_memory_limit() -> Option<usize> {
  let proc_cgroup = fs::read_to_string("/proc/self/cgroup").unwrap_or_default();
  cgroup_memory_limit_in(Path::new("/sys/fs/cgroup"), &proc_cgroup)
}

/// The host's effective total memory (`min(MemTotal, cgroup_max)`), in bytes.
pub fn total_memory() -> Option<usize> {
  let total =
    meminfo_bytes(&fs::read_to_string("/proc/meminfo").ok()?, "MemTotal:")?;
  Some(match cgroup_memory_limit() {
    Some(limit) => total.min(limit),
    None => total,
  })
}

fn parse_default_budget_cap(raw: Option<&str>) -> Option<usize> {
  match raw.map(str::trim).filter(|s| !s.is_empty()) {
    None => Some(DEFAULT_MAX_BUDGET_BYTES),
    Some(value)
      if value == "0"
        || value.eq_ignore_ascii_case("off")
        || value.eq_ignore_ascii_case("none")
        || value.eq_ignore_ascii_case("unlimited") =>
    {
      None
    },
    Some(value) => value
      .parse::<usize>()
      .ok()
      .filter(|&gib| gib > 0)
      .map(|gib| gib.saturating_mul(1usize << 30))
      .or(Some(DEFAULT_MAX_BUDGET_BYTES)),
  }
}

fn configured_default_budget_cap() -> Option<usize> {
  match std::env::var(DEFAULT_BUDGET_CAP_GIB_ENV) {
    Ok(value) => parse_default_budget_cap(Some(&value)),
    Err(_) => Some(DEFAULT_MAX_BUDGET_BYTES),
  }
}

/// Compute the automatic host budget for `total_bytes` of effective memory and
/// `lanes` proving lanes, honoring `per_lane_cap` when present.
pub fn default_budget_for_total(
  total_bytes: usize,
  lanes: usize,
  per_lane_cap: Option<usize>,
) -> usize {
  let pct_budget = total_bytes / 100 * (100 - RESERVED_PERCENT);
  match per_lane_cap {
    Some(cap) => pct_budget.min(cap.saturating_mul(lanes.max(1))),
    None => pct_budget,
  }
}

/// The default host budget for a prover process with `lanes` proving lanes:
/// effective total memory less [`RESERVED_PERCENT`], capped at
/// `lanes * DEFAULT_MAX_BUDGET_BYTES` (48 GiB/lane) unless overridden via
/// `--max-ram` or [`DEFAULT_BUDGET_CAP_GIB_ENV`].
pub fn default_budget_for_lanes(lanes: usize) -> Option<usize> {
  let cap = configured_default_budget_cap();
  total_memory().map(|bytes| default_budget_for_total(bytes, lanes, cap))
}

/// The default host budget for one prover process (1 lane): effective total
/// memory less [`RESERVED_PERCENT`], capped at [`DEFAULT_MAX_BUDGET_BYTES`]
/// (48 GiB) so single-GPU runs on 256+ GiB hosts do not balloon to ~200 GiB.
pub fn default_budget() -> Option<usize> {
  default_budget_for_lanes(1)
}

#[cfg(test)]
mod tests {
  use super::*;
  use std::sync::atomic::{AtomicUsize, Ordering};

  fn fresh_temp_dir(label: &str) -> PathBuf {
    static NEXT_ID: AtomicUsize = AtomicUsize::new(0);
    let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir()
      .join(format!("record-pool-host-{label}-{}-{id}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
  }

  #[test]
  fn reads_total_not_available_memory() {
    let meminfo = "MemTotal:       261066088 kB\n\
                   MemFree:        160000000 kB\n\
                   MemAvailable:   216000000 kB\n";
    assert_eq!(meminfo_bytes(meminfo, "MemTotal:"), Some(261_066_088 * 1024));
    assert_eq!(meminfo_bytes(meminfo, "SwapTotal:"), None);
    assert_eq!(meminfo_bytes("MemTotal: junk kB\n", "MemTotal:"), None);
  }

  #[test]
  fn parses_cgroup_paths_and_limits() {
    let v2 = "0::/user.slice/user-1000.slice/session-1.scope\n";
    assert_eq!(
      parse_cgroup_v2_path(v2),
      Some("/user.slice/user-1000.slice/session-1.scope")
    );
    let v1 = "6:cpu,memory,cpuacct:/docker/abc123\n2:pids:/docker/abc123\n";
    assert_eq!(parse_cgroup_v2_path(v1), None);
    assert_eq!(parse_cgroup_v1_memory_path(v1), Some("/docker/abc123"));

    assert_eq!(parse_cgroup_limit("max\n"), None);
    assert_eq!(parse_cgroup_limit("0\n"), None);
    assert_eq!(parse_cgroup_limit("garbage\n"), None);
    assert_eq!(
      parse_cgroup_limit("236223201280\n"),
      Some(236_223_201_280usize)
    );
  }

  #[test]
  fn walks_nested_cgroup_v2_and_v1_hierarchies() {
    let root = fresh_temp_dir("cgroup");
    let slice = root.join("user.slice");
    let scope = slice.join("session.scope");
    fs::create_dir_all(&scope).unwrap();
    fs::write(root.join("memory.max"), "max\n").unwrap();
    fs::write(slice.join("memory.max"), "236223201280\n").unwrap();
    fs::write(scope.join("memory.max"), "max\n").unwrap();

    let v2_proc = "0::/user.slice/session.scope\n";
    assert_eq!(
      cgroup_memory_limit_in(&root, v2_proc),
      Some(236_223_201_280usize)
    );
    // Tighter leaf limit overrides parent limit.
    fs::write(scope.join("memory.max"), "107374182400\n").unwrap();
    assert_eq!(
      cgroup_memory_limit_in(&root, v2_proc),
      Some(107_374_182_400usize)
    );

    // Fallback to cgroup v1 when v2 has no finite ceiling.
    fs::write(slice.join("memory.max"), "max\n").unwrap();
    fs::write(scope.join("memory.max"), "max\n").unwrap();
    let v1_dir = root.join("memory/docker/job1");
    fs::create_dir_all(&v1_dir).unwrap();
    fs::write(v1_dir.join("memory.limit_in_bytes"), "68719476736\n").unwrap();
    let v1_proc = "4:memory:/docker/job1\n";
    assert_eq!(
      cgroup_memory_limit_in(&root, v1_proc),
      Some(68_719_476_736usize)
    );

    let _ = fs::remove_dir_all(&root);
  }

  #[test]
  fn default_budget_caps_large_hosts_and_scales_per_lane() {
    let gib = 1usize << 30;
    // 249 GiB server, 1 lane: capped at 48 GiB instead of 80% = 199.2 GiB.
    assert_eq!(
      default_budget_for_total(249 * gib, 1, Some(DEFAULT_MAX_BUDGET_BYTES)),
      48 * gib
    );
    // 249 GiB server, 4 lanes: scales cleanly to 4 * 48 = 192 GiB (<= 199.2 GiB).
    assert_eq!(
      default_budget_for_total(249 * gib, 4, Some(DEFAULT_MAX_BUDGET_BYTES)),
      192 * gib
    );
    // 32 GiB host stays at 80% = 25.6 GiB (never exceeds physical reserve).
    assert_eq!(
      default_budget_for_total(32 * gib, 1, Some(DEFAULT_MAX_BUDGET_BYTES)),
      (32 * gib) / 100 * (100 - RESERVED_PERCENT)
    );
    // Unlimited override restores full 80% behavior.
    assert_eq!(parse_default_budget_cap(None), Some(DEFAULT_MAX_BUDGET_BYTES));
    assert_eq!(parse_default_budget_cap(Some("64")), Some(64 * gib));
    assert_eq!(parse_default_budget_cap(Some("0")), None);
    assert_eq!(parse_default_budget_cap(Some("unlimited")), None);
    assert_eq!(
      default_budget_for_total(249 * gib, 1, None),
      (249 * gib) / 100 * (100 - RESERVED_PERCENT)
    );
  }
}
