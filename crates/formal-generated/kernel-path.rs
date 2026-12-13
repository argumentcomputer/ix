use std::{env, path::PathBuf};

fn main() {
  println!("cargo:rerun-if-changed=../formal-generated/kernel-path.rs");
  let workspace = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap());
  let mut generated = workspace.join("../../.lake/build/formal-generated");
  if env::var_os("CARGO_FEATURE_ISOLATED_KERNELS").is_some() {
    println!("cargo:rerun-if-env-changed=IX_BENCH_CODEGEN_DIR");
    if let Some(path) = env::var_os("IX_BENCH_CODEGEN_DIR") {
      let path = PathBuf::from(path);
      assert!(path.is_absolute(), "IX_BENCH_CODEGEN_DIR must be absolute");
      generated = path;
    }
  }
  println!(
    "cargo:rustc-env=IX_NATIVE_KERNEL_DIR={}",
    generated.join("native").display()
  );
}
