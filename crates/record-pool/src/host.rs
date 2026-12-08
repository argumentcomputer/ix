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

/// The default host budget for one prover process: effective total memory less
/// [`RESERVED_PERCENT`].
pub fn default_budget() -> Option<usize> {
  total_memory().map(|bytes| bytes / 100 * (100 - RESERVED_PERCENT))
}

#[cfg(test)]
mod tests {
  use super::*;
  use std::sync::atomic::{AtomicUsize, Ordering};

  fn fresh_temp_dir(label: &str) -> PathBuf {
    static NEXT_ID: AtomicUsize = AtomicUsize::new(0);
    let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
      "record-pool-host-{label}-{}-{id}",
      std::process::id()
    ));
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
}
