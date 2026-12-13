//! The envelope kernel compiles independently so changing its artifact reuses
//! the native code for IxVM and the compression hops.
#[cfg(feature = "generated")]
#[allow(warnings, clippy::all, clippy::pedantic)]
mod generated {
  include!(concat!(env!("IX_NATIVE_KERNEL_DIR"), "/aggregation_compiled.rs"));
}

#[cfg(feature = "generated")]
pub use generated::AggregationCompiled;
