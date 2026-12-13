//! Checks that `lake build ix` generated the sources, and compiles the
//! IxVM and aggregation trace writers with feature `cuda`.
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
    "IX_CODEGEN_IXVM_A",
  ] {
    println!("cargo:rerun-if-env-changed={var}");
  }
  let directory = Path::new(env!("CARGO_MANIFEST_DIR"))
    .join("../../.lake/build/formal-generated");
  for name in ["ixvm", "verifier", "aggregation", "aggregation_fixed"] {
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
    for tag in ["ixvm", "aggregation", "aggregation_fixed"] {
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
