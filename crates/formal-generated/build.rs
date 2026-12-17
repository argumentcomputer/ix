//! Checks that `lake build ix` generated the sources of every enabled slot,
//! and compiles the IxVM and aggregation trace writers (and those of the
//! enabled `ixvm_compiled` and `aggregation_compiled` slots) with feature
//! `cuda`. The hop slots have native executors only.
use std::path::Path;

fn main() {
  println!("cargo:rerun-if-changed=build.rs");
  if std::env::var_os("CARGO_FEATURE_EXECUTORS").is_none() {
    return;
  }
  for var in [
    "IX_AIUR_ARTIFACT",
    "IX_VERIFIER_ARTIFACT",
    "IX_AGGR_ARTIFACT",
    "IX_IXVM_COMPILED_ARTIFACT",
    "IX_IXVM_COMPILED_PIN",
    "IX_IXVM_COMPILED_PIN_DIGEST",
    "IX_IXVM_COMPILED_DIGEST",
    "IX_IXVM_COMPILED_VK_DIGEST",
    "IX_AGGR_FIXED_IXVM_VK",
    "IX_AGGR_COMPILED_ARTIFACT",
    "IX_HOP1_ARTIFACT",
    "IX_FIXED_HOP2_ARTIFACT",
    "IX_FIXED_HOP3_ARTIFACT",
    "IX_FIXED_HOP4_ARTIFACT",
    "IX_FIXED_HOP5_ARTIFACT",
    "IX_FIXED_HOP6_ARTIFACT",
    "IX_FIXED_HOP7_ARTIFACT",
    "IX_FIXED_HOP_FINAL_ARTIFACT",
    "IX_CODEGEN_IXVM_A",
  ] {
    println!("cargo:rerun-if-env-changed={var}");
  }
  let directory = Path::new(env!("CARGO_MANIFEST_DIR"))
    .join("../../.lake/build/formal-generated");
  let feature =
    |name: &str| std::env::var_os(format!("CARGO_FEATURE_{name}")).is_some();
  let with_aggregation_compiled = feature("AGGREGATION_COMPILED");
  let mut names = vec!["ixvm", "verifier", "aggregation", "aggregation_fixed"];
  for (enabled, slot) in [
    (with_aggregation_compiled, "aggregation_compiled"),
    (feature("HOP1"), "hop1"),
    (feature("FIXED_HOP2"), "fixed_hop2"),
    (feature("FIXED_HOP3"), "fixed_hop3"),
    (feature("FIXED_HOP4"), "fixed_hop4"),
    (feature("FIXED_HOP5"), "fixed_hop5"),
    (feature("FIXED_HOP6"), "fixed_hop6"),
    (feature("FIXED_HOP7"), "fixed_hop7"),
    (feature("FIXED_HOP_FINAL"), "fixed_hop_final"),
  ] {
    if enabled {
      names.push(slot);
    }
  }
  for name in names {
    let path = directory.join("native").join(format!("{name}.rs"));
    println!("cargo:rerun-if-changed={}", path.display());
    assert!(
      path.is_file(),
      "{} is missing; `lake build ix` generates it",
      path.display()
    );
  }
  #[cfg(feature = "cuda")]
  {
    let mut tags = vec!["ixvm", "aggregation", "aggregation_fixed"];
    if with_aggregation_compiled {
      tags.push("aggregation_compiled");
    }
    for tag in tags {
      let cuda = directory.join("cuda").join(tag);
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
  }
}
