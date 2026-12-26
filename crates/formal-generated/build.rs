//! Checks that `lake build ix` generated the sources, and compiles the
//! IxVM and aggregation trace writers with feature `cuda`.
//!
//! Protocol `v7` aggregation executors (`aggregation_v7`, `aggregation_v7_fixed`)
//! and their CUDA trace bundles are automatically wired in whenever their
//! generated files exist under `.lake/build/formal-generated/{native,cuda}`,
//! while keeping builds without generated `v7` sources working cleanly.
use std::path::Path;

fn main() {
  println!("cargo:rerun-if-changed=build.rs");
  for cfg_name in [
    "has_ixvm_a",
    "has_aggregation_v7",
    "has_aggregation_v7_fixed",
    "has_aggregation_v7_a",
    "has_cuda_ixvm_a",
    "has_cuda_aggregation_v7",
    "has_cuda_aggregation_v7_fixed",
    "has_cuda_aggregation_v7_a",
  ] {
    println!("cargo:rustc-check-cfg=cfg({cfg_name})");
  }
  if std::env::var_os("CARGO_FEATURE_EXECUTORS").is_none() {
    return;
  }
  for var in [
    "IX_AIUR_ARTIFACT",
    "IX_VERIFIER_ARTIFACT",
    "IX_AGGR_ARTIFACT",
    "IX_AGGR_V7_ARTIFACT",
    "IX_AGGR_V7_FIXED_IXVM_VK",
    "IX_IXVM_COMPILED_ARTIFACT",
    "IX_IXVM_COMPILED_PIN",
    "IX_IXVM_COMPILED_PIN_DIGEST",
    "IX_IXVM_COMPILED_DIGEST",
    "IX_IXVM_COMPILED_VK_DIGEST",
    "IX_AGGR_FIXED_IXVM_VK",
    "IX_CODEGEN_IXVM_A",
  ] {
    println!("cargo:rerun-if-env-changed={var}");
  }
  let directory = Path::new(env!("CARGO_MANIFEST_DIR"))
    .join("../../.lake/build/formal-generated");
  let native_dir = directory.join("native");
  if native_dir.is_dir() {
    println!("cargo:rerun-if-changed={}", native_dir.display());
  }
  for name in ["ixvm", "verifier", "aggregation", "aggregation_fixed"] {
    let path = native_dir.join(format!("{name}.rs"));
    println!("cargo:rerun-if-changed={}", path.display());
    assert!(
      path.is_file(),
      "{} is missing; `lake build ix` generates it",
      path.display()
    );
  }
  for (name, cfg_flag) in [
    ("ixvm_a", "has_ixvm_a"),
    ("aggregation_v7", "has_aggregation_v7"),
    ("aggregation_v7_fixed", "has_aggregation_v7_fixed"),
    ("aggregation_v7_a", "has_aggregation_v7_a"),
  ] {
    let path = native_dir.join(format!("{name}.rs"));
    println!("cargo:rerun-if-changed={}", path.display());
    if path.is_file() {
      println!("cargo:rustc-cfg={cfg_flag}");
    }
  }
  #[cfg(feature = "cuda")]
  {
    let cuda_dir = directory.join("cuda");
    if cuda_dir.is_dir() {
      println!("cargo:rerun-if-changed={}", cuda_dir.display());
    }
    for tag in ["ixvm", "aggregation", "aggregation_fixed"] {
      let cuda = cuda_dir.join(tag);
      assert!(
        cuda.is_dir(),
        "{} is missing; `lake build ix` generates it when CUDA is enabled",
        cuda.display()
      );
      let binding = cuda.join(aiur_tracegen::bundle::BINDING);
      println!("cargo:rerun-if-changed={}", binding.display());
      assert!(
        binding.is_file(),
        "{} is missing; `lake build ix` generates it when CUDA is enabled",
        binding.display()
      );
      aiur_tracegen::bundle::build(&aiur_tracegen::bundle::Config {
        tag,
        directory: &cuda,
      });
    }
    for (tag, cfg_flag) in [
      ("ixvm_a", "has_cuda_ixvm_a"),
      ("aggregation_v7", "has_cuda_aggregation_v7"),
      ("aggregation_v7_fixed", "has_cuda_aggregation_v7_fixed"),
      ("aggregation_v7_a", "has_cuda_aggregation_v7_a"),
    ] {
      let cuda = cuda_dir.join(tag);
      let binding = cuda.join(aiur_tracegen::bundle::BINDING);
      println!("cargo:rerun-if-changed={}", binding.display());
      if binding.is_file() {
        println!("cargo:rustc-cfg={cfg_flag}");
        aiur_tracegen::bundle::build(&aiur_tracegen::bundle::Config {
          tag,
          directory: &cuda,
        });
      }
    }
  }
}
