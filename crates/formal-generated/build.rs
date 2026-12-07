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
  ] {
    println!("cargo:rerun-if-env-changed={var}");
  }
  let directory = Path::new(env!("CARGO_MANIFEST_DIR"))
    .join("../../.lake/build/formal-generated");
  println!("cargo:rerun-if-changed={}", directory.join("inputs").display());
  let with_ixvm_compiled =
    std::env::var_os("CARGO_FEATURE_IXVM_COMPILED").is_some();
  let mut names = vec!["ixvm", "verifier", "aggregation"];
  if with_ixvm_compiled {
    names.push("ixvm_compiled");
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
    let mut tags = vec!["ixvm", "aggregation"];
    if with_ixvm_compiled {
      tags.push("ixvm_compiled");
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
