//! IxVM and the base recursive kernels have no dependency on the generated
//! aggregation envelope or fixed-key hops, so Cargo can reuse these objects
//! across updates to those programs.
#[cfg(feature = "generated")]
macro_rules! kernel {
  ($module:ident, $name:ident) => {
    #[allow(warnings, clippy::all, clippy::pedantic)]
    mod $module {
      include!(concat!(
        env!("IX_NATIVE_KERNEL_DIR"),
        "/",
        stringify!($module),
        ".rs"
      ));
    }
    pub use $module::$name;
  };
}

#[cfg(feature = "generated")]
kernel!(ixvm, Ixvm);
#[cfg(feature = "generated")]
kernel!(verifier, Verifier);
#[cfg(feature = "generated")]
kernel!(aggregation, Aggregation);
#[cfg(feature = "generated")]
kernel!(aggregation_fixed, AggregationFixed);
