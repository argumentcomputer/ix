use std::path::{Path, PathBuf};

use olean_reader::{
  ConstantKind, OleanError, collect_olean_paths, load_modules_parallel, parse_header,
  parse_olean_bytes, parse_olean_file,
};

fn toolchain_lib_dir(env_override: &str, toolchain: &str) -> Option<PathBuf> {
  if let Some(p) = std::env::var_os(env_override) {
    let pb = PathBuf::from(p);
    return pb.is_dir().then_some(pb);
  }
  let home = std::env::var_os("HOME")?;
  let pb = Path::new(&home)
    .join(".elan")
    .join("toolchains")
    .join(toolchain)
    .join("lib")
    .join("lean");
  pb.is_dir().then_some(pb)
}

#[test]
fn rejects_corrupt_and_truncated_headers() {
  assert!(matches!(parse_header(&[]), Err(OleanError::Truncated { .. })));
  let mut bad_magic = vec![0u8; 128];
  bad_magic[..5].copy_from_slice(b"nope!");
  assert_eq!(parse_header(&bad_magic), Err(OleanError::BadMagic(*b"nope!")));

  let mut bad_ver = vec![0u8; 128];
  bad_ver[..5].copy_from_slice(b"olean");
  bad_ver[5] = 99;
  assert_eq!(parse_header(&bad_ver), Err(OleanError::UnsupportedFormatVersion(99)));

  let mut bad_root = vec![0u8; 128];
  bad_root[..5].copy_from_slice(b"olean");
  bad_root[5] = 4;
  bad_root[7..13].copy_from_slice(b"4.37.1");
  bad_root[80..88].copy_from_slice(&0x1000_0000u64.to_le_bytes());
  bad_root[88..96].copy_from_slice(&24u64.to_le_bytes());
  bad_root[96..104].copy_from_slice(&0x9000_0000u64.to_le_bytes());
  assert!(matches!(
    parse_olean_bytes(&bad_root, false),
    Err(OleanError::InvalidRootPointer { .. })
  ));

  let mut bad_rsz = bad_root.clone();
  bad_rsz[88..96].copy_from_slice(&999_999u64.to_le_bytes());
  assert!(matches!(
    parse_header(&bad_rsz),
    Err(OleanError::RegionSizeMismatch { .. })
  ));
}

#[test]
fn parses_real_v437_core_modules_and_exprs() {
  let Some(root) = toolchain_lib_dir("OLEAN_TEST_LIB_DIR_437", "leanprover--lean4---v4.37.1") else {
    eprintln!("skipping real v4.37.1 test: toolchain directory not present");
    return;
  };

  let init = parse_olean_file(&root.join("Init.olean"), true).expect("Init.olean");
  assert_eq!(init.header.format_version, 4);
  assert_eq!(init.header.lean_version, "4.37.1");
  assert!(init.header.is_module());
  assert_eq!(init.module.imports.len(), 44);
  assert_eq!(init.module.constants.len(), 0);

  let name_mod =
    parse_olean_file(&root.join("Lean/Data/Name.olean"), true).expect("Lean/Data/Name.olean");
  assert_eq!(name_mod.header.format_version, 4);
  assert_eq!(name_mod.module.imports.len(), 6);
  assert_eq!(name_mod.module.const_names.len(), 55);
  assert_eq!(name_mod.module.constants.len(), 55);
  assert!(name_mod.module.const_names.iter().any(|n| n == "Lean.Name.getNumParts"));
  assert!(name_mod.module.const_names.iter().any(|n| n == "Lean.Name.isAnonymous"));
  assert!(name_mod.module.constants.iter().all(|c| c.typ.is_some()));

  let prelude =
    parse_olean_file(&root.join("Init/Prelude.olean"), true).expect("Init/Prelude.olean");
  assert_eq!(prelude.header.format_version, 4);
  assert_eq!(prelude.module.constants.len(), 2236);
  assert!(prelude.module.const_names.iter().any(|n| n == "Nat"));
  assert!(prelude.module.const_names.iter().any(|n| n == "List"));
  assert!(prelude.module.constants.iter().any(|c| c.kind == ConstantKind::Induct));
  assert!(prelude.module.constants.iter().any(|c| c.kind == ConstantKind::Rec));
  assert!(prelude.module.constants.iter().any(|c| c.kind == ConstantKind::Ctor));
  assert!(prelude.module.constants.iter().any(|c| c.kind == ConstantKind::Defn));
  assert!(prelude.module.constants.iter().all(|c| c.typ.is_some()));
  eprintln!(
    "v4.37.1 Init/Prelude.olean: {} constants, {} const_names, {} extra, {} bytes",
    prelude.module.constants.len(),
    prelude.module.const_names.len(),
    prelude.module.extra_const_names_count,
    std::fs::metadata(root.join("Init/Prelude.olean")).unwrap().len(),
  );
}

#[test]
fn parses_real_v434_cross_version_module() {
  let Some(root) = toolchain_lib_dir("OLEAN_TEST_LIB_DIR_434", "leanprover--lean4---v4.34.1") else {
    eprintln!("skipping real v4.34.1 test: toolchain directory not present");
    return;
  };
  let name_mod =
    parse_olean_file(&root.join("Lean/Data/Name.olean"), true).expect("v4.34.1 Name.olean");
  assert_eq!(name_mod.header.format_version, 2);
  assert_eq!(name_mod.header.lean_version, "4.34.1");
  assert_eq!(name_mod.module.constants.len(), 59);
  assert!(name_mod.module.constants.iter().all(|c| c.typ.is_some()));
  eprintln!(
    "v4.34.1 Lean/Data/Name.olean: {} constants (format v{})",
    name_mod.module.constants.len(),
    name_mod.header.format_version,
  );
}

#[test]
fn parallel_mmap_sweep_all_v437_oleans() {
  let Some(root) = toolchain_lib_dir("OLEAN_TEST_LIB_DIR_437", "leanprover--lean4---v4.37.1") else {
    eprintln!("skipping parallel v4.37.1 sweep: toolchain directory not present");
    return;
  };
  let paths = collect_olean_paths(&root).expect("collect .olean paths");
  assert!(paths.len() > 2000, "expected >2000 v4.37.1 .olean files, got {}", paths.len());
  let summary = load_modules_parallel(&paths).expect("parallel mmap parse");
  assert_eq!(summary.modules.len(), paths.len());
  assert!(summary.total_counts.total() > 100_000);
  eprintln!(
    "v4.37.1 parallel mmap sweep: {} modules, {} MiB, {} imports, {} constants ({:?}, {:.1} MiB/s)",
    summary.modules.len(),
    summary.total_bytes as f64 / (1024.0 * 1024.0),
    summary.total_imports,
    summary.total_counts.total(),
    summary.elapsed,
    summary.throughput_mib_per_sec(),
  );
  // Spot-check deterministic sorted order.
  assert!(summary.modules.windows(2).all(|w| w[0].path < w[1].path));
}
