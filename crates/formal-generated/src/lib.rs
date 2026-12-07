//! The generated code of the formal Aiur programs: IxVM's claim verifier,
//! the recursive verifier and aggregation. `lake build ix` generates it
//! from the certified programs into `.lake/build/formal-generated` before
//! Cargo runs (see `ix_prover::codegen`); with feature `executors` this
//! crate compiles the native executors, and with `cuda` also the trace
//! writers.
//!
//! Each native executor implements [`aiur::native::Kernel`] and binds only
//! to a program with exactly its fingerprint; each trace bundle is
//! registered by fingerprint as well. A program that changed since its code
//! was generated therefore runs on the interpreter and the host population
//! until `ix` is rebuilt.

#[cfg(feature = "executors")]
macro_rules! generated {
  ($module:ident, $file:literal) => {
    #[allow(warnings, clippy::all, clippy::pedantic)]
    mod $module {
      include!(concat!("../../../.lake/build/formal-generated", $file));
    }
  };
}

#[cfg(feature = "executors")]
generated!(ixvm, "/native/ixvm.rs");
#[cfg(feature = "executors")]
generated!(verifier, "/native/verifier.rs");
#[cfg(feature = "executors")]
generated!(aggregation, "/native/aggregation.rs");
#[cfg(all(feature = "executors", feature = "ixvm-compiled"))]
generated!(ixvm_compiled, "/native/ixvm_compiled.rs");

#[cfg(feature = "executors")]
pub use aggregation::Aggregation;
#[cfg(feature = "executors")]
pub use ixvm::Ixvm;
#[cfg(all(feature = "executors", feature = "ixvm-compiled"))]
pub use ixvm_compiled::IxvmCompiled;
#[cfg(feature = "executors")]
pub use verifier::Verifier;

/// The compiled IxVM, aggregation, and optional compiled-IxCK (`ixvm-compiled`)
/// trace writers, registered with `aiur::trace::stark::compiled::register`. The
/// recursive outer verifier runs on the tiling2/wide outer prover rather than
/// the multi-stark device population path, so its bundle is omitted here.
#[cfg(feature = "cuda")]
pub mod cuda {
  macro_rules! bundle {
    ($module:ident, $file:literal) => {
      #[allow(warnings, clippy::all, clippy::pedantic)]
      pub mod $module {
        include!(concat!("../../../.lake/build/formal-generated", $file));
      }
    };
  }

  bundle!(ixvm, "/cuda/ixvm/bundle.rs");
  bundle!(aggregation, "/cuda/aggregation/bundle.rs");
  #[cfg(feature = "ixvm-compiled")]
  bundle!(ixvm_compiled, "/cuda/ixvm_compiled/bundle.rs");
}
