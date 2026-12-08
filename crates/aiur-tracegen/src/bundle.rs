//! Sources and build-script support for compiled trace bundles.
//!
//! [`sources`] renders a bundle as files for one directory: a CUDA
//! unit per compiled circuit and `bundle.rs`, the Rust binding. A bundle
//! crate depends on `aiur` with `cuda` and on `multi-stark` (for its CUDA
//! field header), calls [`build`] on that directory from `build.rs`, and
//! includes `bundle.rs`, which defines
//! `pub static BUNDLE: aiur::trace::stark::compiled::Bundle`.
//!
//! Objects are cached in a shared content-addressed directory
//! (`IX_NVCC_CACHE_DIR`, `<target>/nvcc-cache`, or `OUT_DIR` fallback) under a
//! key covering the nvcc version, its path and flags, the field header and the
//! unit source.
#[cfg(feature = "emit")]
use crate::{
  Described,
  cuda::{CompiledCircuit, Selection, emit},
};
use std::{
  collections::HashSet,
  env,
  ffi::OsStr,
  fmt::Write as _,
  path::{Path, PathBuf},
  process::Command,
  sync::atomic::{AtomicU64, AtomicUsize, Ordering},
};

/// The file name of a bundle's Rust binding.
pub const BINDING: &str = "bundle.rs";

/// The source files of the bundle `tag` for `described`, as (file name,
/// contents) pairs: every supported circuit's unit and the binding. Every
/// file starts with `preamble`, which must consist of `//` comment lines,
/// followed by the population fingerprint.
#[cfg(feature = "emit")]
pub fn sources(
  described: &Described,
  tag: &str,
  preamble: &str,
) -> Result<Vec<(String, String)>, String> {
  if preamble.lines().any(|line| !line.starts_with("//")) {
    return Err("the preamble must consist of `//` comment lines".into());
  }
  let emitted = emit(described, &Selection::All, tag)?;
  let header = format!(
    "{preamble}// Population fingerprint {} (compiled ABI {}).\n",
    described.fingerprint,
    aiur::trace::describe::COMPILED_ABI_VERSION
  );
  let mut files = Vec::with_capacity(emitted.circuits.len() + 1);
  for c in &emitted.circuits {
    files.push((c.file.clone(), format!("{header}{}", c.source)));
  }
  let binding = binding(
    tag,
    &described.program,
    &described.fingerprint,
    &emitted.circuits,
    &emitted.skipped,
  );
  files.push((BINDING.to_owned(), format!("{header}{binding}")));
  Ok(files)
}

/// What a bundle crate compiles.
pub struct Config<'a> {
  /// The bundle's tag, as given to [`sources`].
  pub tag: &'a str,
  /// The directory [`sources`] was written to.
  pub directory: &'a Path,
}

fn rerun_env(name: &str) -> Option<String> {
  println!("cargo:rerun-if-env-changed={name}");
  env::var(name).ok()
}

/// Compiles and links the bundle's units, and writes their `ptxas -v`
/// report to `$OUT_DIR/<tag>.ptxas`, which the binding includes.
pub fn build(config: &Config<'_>) {
  if let Err(error) = try_build(config) {
    panic!("compiled trace bundle {}: {error}", config.tag);
  }
}

/// A unit of a bundle directory: its file name and source.
struct Unit {
  file: String,
  source: String,
}

fn try_build(config: &Config<'_>) -> Result<(), String> {
  let out =
    PathBuf::from(env::var_os("OUT_DIR").ok_or("Cargo did not set OUT_DIR")?);
  let directory = config.directory;
  println!("cargo:rerun-if-changed={}", directory.display());
  let binding_path = directory.join(BINDING);
  if binding_path.is_file() {
    println!("cargo:rerun-if-changed={}", binding_path.display());
  }
  let mut units = vec![];
  for entry in std::fs::read_dir(directory)
    .map_err(|e| format!("{}: {e}", directory.display()))?
  {
    let path = entry.map_err(|e| e.to_string())?.path();
    if path.extension().is_some_and(|e| e == "cu") {
      println!("cargo:rerun-if-changed={}", path.display());
      let file = path
        .file_name()
        .and_then(|f| f.to_str())
        .ok_or_else(|| format!("{}: not a UTF-8 name", path.display()))?
        .to_owned();
      let source = std::fs::read_to_string(&path)
        .map_err(|e| format!("{}: {e}", path.display()))?;
      units.push(Unit { file, source });
    }
  }
  units.sort_by(|a, b| a.file.cmp(&b.file));
  let library = format!("aiur_tracegen_{}", config.tag);
  let ptxas = compile(&out, &units, &library)?;
  let ptxas_path = out.join(format!("{}.ptxas", config.tag));
  if std::fs::read_to_string(&ptxas_path).ok().as_deref()
    != Some(ptxas.as_str())
  {
    std::fs::write(&ptxas_path, &ptxas).map_err(|e| e.to_string())?;
  }
  Ok(())
}

#[cfg(feature = "emit")]
fn binding(
  tag: &str,
  program: &aiur::Program,
  fingerprint: &str,
  circuits: &[CompiledCircuit],
  skipped: &[(String, String)],
) -> String {
  let mut s = String::new();
  s.push_str("unsafe extern \"C\" {\n");
  for c in circuits {
    let _ = writeln!(
      s,
      "fn {}(device: i32, circuit: *const ::core::ffi::c_void, arenas: *const ::core::ffi::c_void, \
       arena_count: u64, callees: *const u32, callee_count: u32, output: *mut u64, base: u64, \
       first: u64, rows: u64, height: u64, error: *mut ::core::ffi::c_void, \
       status: *mut ::core::ffi::c_void) -> i32;",
      c.symbol
    );
  }
  s.push_str("}\n");
  let _ = writeln!(
    s,
    "/// The compiled trace bundle; register it with \
     `aiur::trace::stark::compiled::register`.\n\
     pub static BUNDLE: ::aiur::trace::stark::compiled::Bundle = \
     ::aiur::trace::stark::compiled::Bundle {{\n\
     tag: {tag:?},\nabi: {abi},\nprogram: {program:?},\nfingerprint: {fingerprint:?},\ncircuits: &[",
    abi = aiur::trace::describe::COMPILED_ABI_VERSION,
    program = aiur::trace::describe::program_identity(program),
  );
  for c in circuits {
    let _ = writeln!(
      s,
      "::aiur::trace::stark::compiled::CompiledCircuit {{ name: {:?}, members: &{:?}, \
       callees: &{:?}, roms: &{:?}, launch: {} }},",
      c.name, c.members, c.callees, c.roms, c.symbol
    );
  }
  s.push_str("],\nskipped: &[");
  for (name, reason) in skipped {
    let _ = writeln!(s, "({name:?}, {reason:?}),");
  }
  let _ = writeln!(
    s,
    "],\nptxas: include_str!(concat!(env!(\"OUT_DIR\"), \"/{tag}.ptxas\")),\n}};"
  );
  s
}

fn nvcc_path() -> std::ffi::OsString {
  if let Some(nvcc) = env::var_os("NVCC") {
    return nvcc;
  }
  if let Some(root) =
    env::var_os("CUDA_HOME").or_else(|| env::var_os("CUDA_PATH"))
  {
    let candidate = PathBuf::from(root).join("bin/nvcc");
    if candidate.is_file() {
      return candidate.into_os_string();
    }
  }
  "nvcc".into()
}

/// `MULTI_STARK_CUDA_ARCHS` when set, otherwise the visible GPUs'
/// architectures, otherwise sm_80, as `aiur`'s own CUDA build chooses.
fn architectures() -> Result<Vec<String>, String> {
  let configured = rerun_env("MULTI_STARK_CUDA_ARCHS").or_else(|| {
    let output = Command::new("nvidia-smi")
      .args(["--query-gpu=compute_cap", "--format=csv,noheader"])
      .output()
      .ok()?;
    let text = String::from_utf8(output.stdout).ok()?;
    let mut found: Vec<String> = text
      .lines()
      .map(|line| line.chars().filter(char::is_ascii_digit).collect())
      .filter(|arch: &String| !arch.is_empty())
      .collect();
    found.sort();
    found.dedup();
    (!found.is_empty()).then(|| found.join(","))
  });
  let architectures: Vec<String> = configured
    .unwrap_or_else(|| "80".into())
    .split(',')
    .map(str::trim)
    .filter(|a| !a.is_empty())
    .map(str::to_owned)
    .collect();
  if architectures.is_empty()
    || !architectures.iter().all(|a| a.chars().all(|c| c.is_ascii_digit()))
  {
    return Err("invalid MULTI_STARK_CUDA_ARCHS".into());
  }
  Ok(architectures)
}

fn is_cache_disabled(val: &str) -> bool {
  matches!(
    val.trim().to_ascii_lowercase().as_str(),
    "0" | "off" | "none" | "false"
  )
}

/// Resolve the directory used for content-addressed `<unit>-<hash>.{o,ptxas}`
/// caching:
/// 1. `IX_NVCC_CACHE_DIR` when set to a non-empty path (or `out` when set to a
///    disable token `0`/`off`/`none`/`false`).
/// 2. `<target>/nvcc-cache` derived from Cargo's
///    `<target>/<profile>/build/<pkg>-<hash>/out` layout.
/// 3. Fallback to `out` when `out` is not inside a Cargo `build/` tree.
fn resolve_cache_dir(out: &Path, env_override: Option<&str>) -> PathBuf {
  if let Some(raw) = env_override.map(str::trim).filter(|s| !s.is_empty()) {
    if is_cache_disabled(raw) {
      return out.to_path_buf();
    }
    return PathBuf::from(raw);
  }
  for ancestor in out.ancestors() {
    if ancestor.file_name() == Some(OsStr::new("build"))
      && let Some(target_root) = ancestor.parent().and_then(Path::parent)
    {
      return target_root.join("nvcc-cache");
    }
  }
  out.to_path_buf()
}

fn prepare_cache_dir(out: &Path, env_override: Option<&str>) -> PathBuf {
  let dir = resolve_cache_dir(out, env_override);
  if dir != out && std::fs::create_dir_all(&dir).is_err() {
    return out.to_path_buf();
  }
  dir
}

/// Compiles every unit (cached), archives them into `lib{library}.a` and
/// links it. Returns the `ptxas -v` report of every unit.
fn compile(
  out: &Path,
  units: &[Unit],
  library: &str,
) -> Result<String, String> {
  for name in ["NVCC", "CUDA_HOME", "CUDA_PATH"] {
    rerun_env(name);
  }
  let cache_override = rerun_env("IX_NVCC_CACHE_DIR");
  let cache_dir = prepare_cache_dir(out, cache_override.as_deref());
  let nvcc = nvcc_path();
  let include =
    PathBuf::from(env::var_os("DEP_MULTI_STARK_CUDA_INCLUDE").ok_or(
      "the bundle crate must depend on multi-stark with its cuda feature",
    )?);
  let header = include.join("goldilocks.cuh");
  println!("cargo:rerun-if-changed={}", header.display());
  let mut flags: Vec<String> = [
    "--std=c++17",
    "--cudart=static",
    "--default-stream=per-thread",
    "-O3",
    "-lineinfo",
    "--compiler-options=-fPIC",
    "--ptxas-options=-v",
    "--diag-suppress=177",
  ]
  .map(str::to_owned)
  .to_vec();
  for architecture in architectures()? {
    flags.push(format!(
      "-gencode=arch=compute_{architecture},code=sm_{architecture}"
    ));
  }
  let version = Command::new(&nvcc)
    .arg("--version")
    .output()
    .map_err(|e| format!("cannot run nvcc: {e}"))?;
  if !version.status.success() {
    return Err("nvcc --version failed".into());
  }
  let mut key = blake3::Hasher::new();
  key.update(&version.stdout);
  key.update(nvcc.as_encoded_bytes());
  for flag in &flags {
    key.update(flag.as_bytes());
    key.update(&[0]);
  }
  key.update(
    &std::fs::read(&header)
      .map_err(|e| format!("{}: {e}", header.display()))?,
  );
  let jobs: Vec<_> = units
    .iter()
    .map(|u| {
      let mut hash = key.clone();
      hash.update(u.source.as_bytes());
      let name = u.file.strip_suffix(".cu").unwrap_or(&u.file);
      let stem_name = format!("{name}-{}", &hash.finalize().to_hex()[..32]);
      let stem = cache_dir.join(&stem_name);
      (u, name, stem_name, stem)
    })
    .collect();
  // Dispatch the largest CUDA units first so long nvcc compilations start
  // immediately rather than forming a straggler tail, while keeping `jobs` in
  // alphabetical order for deterministic archive layout and ptxas reports.
  let mut order: Vec<usize> = (0..jobs.len()).collect();
  order.sort_by_key(|&i| (std::cmp::Reverse(jobs[i].0.source.len()), i));
  let workers =
    std::thread::available_parallelism().map_or(1, std::num::NonZero::get);
  let next = AtomicUsize::new(0);
  let results: Vec<Result<(), String>> = std::thread::scope(|scope| {
    let handles: Vec<_> = (0..workers.min(jobs.len()))
      .map(|_| {
        scope.spawn(|| {
          let mut results = vec![];
          loop {
            let pos = next.fetch_add(1, Ordering::Relaxed);
            let Some(&i) = order.get(pos) else { break };
            let (u, _, _, stem) = &jobs[i];
            results.push(unit(&nvcc, &flags, &include, u, stem));
          }
          results
        })
      })
      .collect();
    handles
      .into_iter()
      .flat_map(|h| h.join().expect("nvcc worker panicked"))
      .collect()
  });
  results.into_iter().collect::<Result<Vec<_>, _>>()?;
  let mut report = String::new();
  for (u, _, _, stem) in &jobs {
    let log =
      std::fs::read_to_string(stem.with_extension("ptxas")).unwrap_or_default();
    let _ = writeln!(report, "== {}", u.file);
    for line in log.lines().filter(|l| {
      (l.contains("ptxas info") && !l.contains("Compiling entry"))
        || l.contains("bytes stack frame")
    }) {
      let _ = writeln!(report, "{}", line.trim());
    }
  }
  let archive = out.join(format!("lib{library}.a"));
  let stamp = out.join(format!("lib{library}.a.stamp"));
  if jobs.is_empty() {
    let _ = std::fs::remove_file(&archive);
    let _ = std::fs::remove_file(&stamp);
  } else {
    let archive_hash = archive_stamp(&jobs);
    let up_to_date = archive.is_file()
      && std::fs::read_to_string(&stamp).ok().as_deref()
        == Some(archive_hash.as_str());
    if !up_to_date {
      let _ = std::fs::remove_file(&archive);
      let _ = std::fs::remove_file(&stamp);
      let status = Command::new(&nvcc)
        .arg("--lib")
        .arg("-o")
        .arg(&archive)
        .args(jobs.iter().map(|(_, _, _, stem)| stem.with_extension("o")))
        .status()
        .map_err(|e| format!("cannot run nvcc --lib: {e}"))?;
      if !status.success() {
        return Err(format!("nvcc archive failed: {status}"));
      }
      std::fs::write(&stamp, &archive_hash).map_err(|e| e.to_string())?;
    }
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static={library}");
  }
  let unit_names: HashSet<&str> =
    jobs.iter().map(|(_, name, _, _)| *name).collect();
  let keep_stems: HashSet<&str> =
    jobs.iter().map(|(_, _, stem_name, _)| stem_name.as_str()).collect();
  prune_stale_cache(out, library, &unit_names, &keep_stems);
  Ok(report)
}

fn archive_stamp(jobs: &[(&Unit, &str, String, PathBuf)]) -> String {
  let mut hasher = blake3::Hasher::new();
  for (_, _, stem_name, _) in jobs {
    hasher.update(stem_name.as_bytes());
    hasher.update(&[0]);
  }
  hasher.finalize().to_hex().as_str().to_owned()
}

fn is_hex_hash(s: &str) -> bool {
  s.len() == 32 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// Remove unreferenced hash-stamped `<unit>-<hash>.{o,cu,ptxas}` files in
/// `out` belonging to `library` (or any unit in `unit_names`) so iterative
/// GPU builds do not accumulate stale objects in `$OUT_DIR`.
fn prune_stale_cache(
  out: &Path,
  library: &str,
  unit_names: &HashSet<&str>,
  keep_stems: &HashSet<&str>,
) {
  let Ok(entries) = std::fs::read_dir(out) else {
    return;
  };
  let library_prefix = format!("{library}_");
  for entry in entries.flatten() {
    let path = entry.path();
    let Some(ext) = path.extension().and_then(|e| e.to_str()) else {
      continue;
    };
    if !matches!(ext, "o" | "cu" | "ptxas") {
      continue;
    }
    let Some(stem) = path.file_stem().and_then(|s| s.to_str()) else {
      continue;
    };
    if keep_stems.contains(stem) {
      continue;
    }
    let Some((base, hash)) = stem.rsplit_once('-') else {
      continue;
    };
    if !is_hex_hash(hash) {
      continue;
    }
    let belongs_to_library =
      base.strip_prefix(&library_prefix).is_some_and(|idx| {
        !idx.is_empty() && idx.bytes().all(|b| b.is_ascii_digit())
      });
    if belongs_to_library || unit_names.contains(base) {
      let _ = std::fs::remove_file(&path);
    }
  }
}

fn unit(
  nvcc: &OsStr,
  flags: &[String],
  include: &Path,
  u: &Unit,
  stem: &Path,
) -> Result<(), String> {
  let object = stem.with_extension("o");
  let ptxas_path = stem.with_extension("ptxas");
  if object.is_file() && ptxas_path.is_file() {
    return Ok(());
  }
  static NEXT_TMP: AtomicU64 = AtomicU64::new(0);
  let tmp_id = NEXT_TMP.fetch_add(1, Ordering::Relaxed);
  let pid = std::process::id();
  let dir = stem.parent().unwrap_or_else(|| Path::new("."));
  let base = stem.file_name().and_then(OsStr::to_str).unwrap_or("unit");
  let tmp_source = dir.join(format!(".{base}.{pid}.{tmp_id}.cu"));
  let tmp_object = dir.join(format!(".{base}.{pid}.{tmp_id}.o"));
  let tmp_ptxas = dir.join(format!(".{base}.{pid}.{tmp_id}.ptxas"));

  std::fs::write(&tmp_source, &u.source).map_err(|e| e.to_string())?;
  let output = Command::new(nvcc)
    .args(flags)
    .arg("-I")
    .arg(include)
    .arg("-c")
    .arg(&tmp_source)
    .arg("-o")
    .arg(&tmp_object)
    .output()
    .map_err(|e| {
      let _ = std::fs::remove_file(&tmp_source);
      let _ = std::fs::remove_file(&tmp_object);
      format!("cannot run nvcc: {e}")
    })?;
  let _ = std::fs::remove_file(&tmp_source);
  if !output.status.success() {
    let _ = std::fs::remove_file(&tmp_object);
    return Err(format!(
      "nvcc failed for {} ({}): {}",
      u.file,
      stem.with_extension("cu").display(),
      String::from_utf8_lossy(&output.stderr)
    ));
  }
  std::fs::write(&tmp_ptxas, &output.stderr).map_err(|e| {
    let _ = std::fs::remove_file(&tmp_object);
    let _ = std::fs::remove_file(&tmp_ptxas);
    e.to_string()
  })?;
  // Publish `.ptxas` before atomically publishing `.o` so concurrent readers
  // checking `object.is_file() && ptxas_path.is_file()` never observe partial
  // writes.
  if let Err(e) = std::fs::rename(&tmp_ptxas, &ptxas_path) {
    let _ = std::fs::remove_file(&tmp_ptxas);
    if !ptxas_path.is_file() {
      let _ = std::fs::remove_file(&tmp_object);
      return Err(e.to_string());
    }
  }
  if let Err(e) = std::fs::rename(&tmp_object, &object) {
    let _ = std::fs::remove_file(&tmp_object);
    if !object.is_file() {
      return Err(e.to_string());
    }
  }
  Ok(())
}

#[cfg(test)]
mod tests {
  use super::*;

  fn fresh_temp_dir(label: &str) -> PathBuf {
    static NEXT_ID: AtomicUsize = AtomicUsize::new(0);
    let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!(
      "aiur-tracegen-bundle-{label}-{}-{id}",
      std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
  }

  #[test]
  fn hex_hash_validation_accepts_only_32_lowercase_hex_digits() {
    assert!(is_hex_hash("0123456789abcdef0123456789abcdef"));
    assert!(!is_hex_hash("0123456789abcdef0123456789abcde"));
    assert!(!is_hex_hash("0123456789abcdef0123456789abcdef0"));
    assert!(!is_hex_hash("0123456789ABCDEF0123456789abcdef"));
    assert!(!is_hex_hash("0123456789abcdeg0123456789abcdef"));
  }

  #[test]
  fn prune_stale_cache_removes_only_unreferenced_bundle_files() {
    let dir = fresh_temp_dir("prune");
    let old_hash = "00000000000000000000000000000000";
    let new_hash = "11111111111111111111111111111111";

    let should_keep = [
      format!("aiur_tracegen_ixvm_0-{new_hash}.o"),
      format!("aiur_tracegen_ixvm_0-{new_hash}.cu"),
      format!("aiur_tracegen_ixvm_0-{new_hash}.ptxas"),
      format!("custom_unit-{new_hash}.o"),
      // Other bundles and prefix-colliding tags must stay intact.
      format!("aiur_tracegen_other_0-{old_hash}.o"),
      format!("aiur_tracegen_other_0-{old_hash}.cu"),
      format!("aiur_tracegen_ixvm_v2_0-{old_hash}.o"),
      // Archives, stamps, summaries, and non-hash files must stay intact.
      "libaiur_tracegen_ixvm.a".to_owned(),
      "libaiur_tracegen_ixvm.a.stamp".to_owned(),
      "ixvm.ptxas".to_owned(),
      "aiur_tracegen_ixvm_0-notahash.o".to_owned(),
    ];
    let should_remove = [
      // Previous hash of an existing circuit.
      format!("aiur_tracegen_ixvm_0-{old_hash}.o"),
      format!("aiur_tracegen_ixvm_0-{old_hash}.cu"),
      format!("aiur_tracegen_ixvm_0-{old_hash}.ptxas"),
      // Circuit index no longer emitted by the current bundle.
      format!("aiur_tracegen_ixvm_99-{old_hash}.o"),
      format!("aiur_tracegen_ixvm_99-{old_hash}.cu"),
      format!("aiur_tracegen_ixvm_99-{old_hash}.ptxas"),
      // Previous hash of an explicitly named custom unit.
      format!("custom_unit-{old_hash}.o"),
      format!("custom_unit-{old_hash}.cu"),
      format!("custom_unit-{old_hash}.ptxas"),
    ];

    for name in should_keep.iter().chain(&should_remove) {
      std::fs::write(dir.join(name), b"stub").unwrap();
    }

    let unit_names: HashSet<&str> =
      ["aiur_tracegen_ixvm_0", "custom_unit"].into_iter().collect();
    let keep_0 = format!("aiur_tracegen_ixvm_0-{new_hash}");
    let keep_custom = format!("custom_unit-{new_hash}");
    let keep_stems: HashSet<&str> =
      [keep_0.as_str(), keep_custom.as_str()].into_iter().collect();

    prune_stale_cache(&dir, "aiur_tracegen_ixvm", &unit_names, &keep_stems);

    for name in &should_keep {
      assert!(dir.join(name).is_file(), "expected {name} to be kept");
    }
    for name in &should_remove {
      assert!(!dir.join(name).exists(), "expected {name} to be pruned");
    }

    let _ = std::fs::remove_dir_all(&dir);
  }

  #[test]
  fn resolve_cache_dir_prefers_override_then_target_root_then_out() {
    let out = Path::new(
      "/work/ix/target/release/build/formal-generated-abc123/out",
    );
    assert_eq!(
      resolve_cache_dir(out, None),
      PathBuf::from("/work/ix/target/nvcc-cache")
    );
    assert_eq!(
      resolve_cache_dir(out, Some("  ")),
      PathBuf::from("/work/ix/target/nvcc-cache")
    );
    assert_eq!(
      resolve_cache_dir(out, Some("/opt/dlami/nvme/nvcc-cache")),
      PathBuf::from("/opt/dlami/nvme/nvcc-cache")
    );
    for off in ["0", "off", "NONE", "false"] {
      assert_eq!(resolve_cache_dir(out, Some(off)), out);
    }
    let non_cargo = Path::new("/tmp/custom-out");
    assert_eq!(resolve_cache_dir(non_cargo, None), non_cargo);
  }
}
