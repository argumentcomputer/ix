//! The generated code of the formal Aiur programs: IxVM's claim verifier,
//! the recursive verifier and aggregation, and behind their features the
//! compiled IxVM and aggregation programs and the recursion hops. `lake build ix` generates it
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

#[cfg(all(feature = "executors", feature = "aggregation-compiled"))]
pub use formal_generated_aggregation::AggregationCompiled;
#[cfg(feature = "executors")]
pub use formal_generated_base::{Aggregation, AggregationFixed, Ixvm, Verifier};
#[cfg(all(feature = "executors", feature = "fixed-hop2"))]
pub use formal_generated_hops::FixedHop2;
#[cfg(all(feature = "executors", feature = "fixed-hop3"))]
pub use formal_generated_hops::FixedHop3;
#[cfg(all(feature = "executors", feature = "fixed-hop4"))]
pub use formal_generated_hops::FixedHop4;
#[cfg(all(feature = "executors", feature = "fixed-hop5"))]
pub use formal_generated_hops::FixedHop5;
#[cfg(all(feature = "executors", feature = "fixed-hop6"))]
pub use formal_generated_hops::FixedHop6;
#[cfg(all(feature = "executors", feature = "fixed-hop7"))]
pub use formal_generated_hops::FixedHop7;
#[cfg(all(feature = "executors", feature = "fixed-hop-final"))]
pub use formal_generated_hops::FixedHopFinal;
#[cfg(all(feature = "executors", feature = "hop1"))]
pub use formal_generated_hops::Hop1;
/// Concrete field used by formal proving (`Goldilocks`). Pre-monomorphizing the
/// generated executors inside this crate keeps downstream `ix-prover` builds
/// from recompiling the full generated kernel graph on every incremental edit.
#[cfg(feature = "executors")]
pub type Field = aiur::field::NativeField<multi_stark::types::Val>;
#[cfg(feature = "executors")]
pub type Element = <Field as aiur::field::FieldBackend>::Element;

#[cfg(feature = "executors")]
fn run_execute<K: aiur::native::Kernel>(
  hints: &aiur::hints::PreparedHints<'_, Field>,
  entry: &str,
  args: Vec<Element>,
  reservation: &record_pool::RecordReservation,
) -> Option<Result<aiur::Execution<Field>, aiur::ExecutionError>> {
  let native = hints.bind_native::<K>().ok()?;
  Some(native.execute_reserved(entry, args, reservation))
}

#[cfg(feature = "executors")]
fn run_execute_unreserved<K: aiur::native::Kernel>(
  hints: &aiur::hints::PreparedHints<'_, Field>,
  entry: &str,
  args: Vec<Element>,
) -> Option<Result<aiur::Execution<Field>, aiur::ExecutionError>> {
  let native = hints.bind_native::<K>().ok()?;
  Some(native.execute(entry, args))
}

#[cfg(feature = "executors")]
fn run_execute_demand<K: aiur::native::Kernel>(
  hints: &aiur::hints::PreparedHints<'_, Field>,
  entry: &str,
  args: Vec<Element>,
  plan: &aiur::DemandPlan,
  reservation: &record_pool::RecordReservation,
) -> Option<Result<aiur::DemandExecution<Field>, aiur::ExecutionError>> {
  let native = hints.bind_native::<K>().ok()?;
  Some(native.execute_demand_reserved(entry, args, plan, reservation))
}

#[cfg(feature = "executors")]
#[inline(never)]
pub fn execute_ixvm(
  hints: &aiur::hints::PreparedHints<'_, Field>,
  entry: &str,
  args: Vec<Element>,
  reservation: &record_pool::RecordReservation,
) -> Option<Result<aiur::Execution<Field>, aiur::ExecutionError>> {
  run_execute::<Ixvm>(hints, entry, args, reservation)
}

#[cfg(feature = "executors")]
#[inline(never)]
pub fn execute_verifier(
  hints: &aiur::hints::PreparedHints<'_, Field>,
  entry: &str,
  args: Vec<Element>,
  reservation: &record_pool::RecordReservation,
) -> Option<Result<aiur::Execution<Field>, aiur::ExecutionError>> {
  run_execute::<Verifier>(hints, entry, args, reservation)
}

#[cfg(feature = "executors")]
#[inline(never)]
pub fn execute_aggregation(
  hints: &aiur::hints::PreparedHints<'_, Field>,
  entry: &str,
  args: Vec<Element>,
  reservation: &record_pool::RecordReservation,
) -> Option<Result<aiur::Execution<Field>, aiur::ExecutionError>> {
  run_execute::<Aggregation>(hints, entry, args, reservation)
}

#[cfg(feature = "executors")]
#[inline(never)]
pub fn execute_aggregation_fixed(
  hints: &aiur::hints::PreparedHints<'_, Field>,
  entry: &str,
  args: Vec<Element>,
  reservation: &record_pool::RecordReservation,
) -> Option<Result<aiur::Execution<Field>, aiur::ExecutionError>> {
  run_execute::<AggregationFixed>(hints, entry, args, reservation)
}

#[cfg(feature = "executors")]
#[inline(never)]
pub fn execute_unreserved_ixvm(
  hints: &aiur::hints::PreparedHints<'_, Field>,
  entry: &str,
  args: Vec<Element>,
) -> Option<Result<aiur::Execution<Field>, aiur::ExecutionError>> {
  run_execute_unreserved::<Ixvm>(hints, entry, args)
}

#[cfg(feature = "executors")]
#[inline(never)]
pub fn execute_unreserved_verifier(
  hints: &aiur::hints::PreparedHints<'_, Field>,
  entry: &str,
  args: Vec<Element>,
) -> Option<Result<aiur::Execution<Field>, aiur::ExecutionError>> {
  run_execute_unreserved::<Verifier>(hints, entry, args)
}

#[cfg(feature = "executors")]
#[inline(never)]
pub fn execute_unreserved_aggregation(
  hints: &aiur::hints::PreparedHints<'_, Field>,
  entry: &str,
  args: Vec<Element>,
) -> Option<Result<aiur::Execution<Field>, aiur::ExecutionError>> {
  run_execute_unreserved::<Aggregation>(hints, entry, args)
}

#[cfg(feature = "executors")]
#[inline(never)]
pub fn execute_unreserved_aggregation_fixed(
  hints: &aiur::hints::PreparedHints<'_, Field>,
  entry: &str,
  args: Vec<Element>,
) -> Option<Result<aiur::Execution<Field>, aiur::ExecutionError>> {
  run_execute_unreserved::<AggregationFixed>(hints, entry, args)
}

#[cfg(feature = "executors")]
#[inline(never)]
pub fn execute_demand_ixvm(
  hints: &aiur::hints::PreparedHints<'_, Field>,
  entry: &str,
  args: Vec<Element>,
  plan: &aiur::DemandPlan,
  reservation: &record_pool::RecordReservation,
) -> Option<Result<aiur::DemandExecution<Field>, aiur::ExecutionError>> {
  run_execute_demand::<Ixvm>(hints, entry, args, plan, reservation)
}

#[cfg(feature = "executors")]
#[inline(never)]
pub fn execute_demand_verifier(
  hints: &aiur::hints::PreparedHints<'_, Field>,
  entry: &str,
  args: Vec<Element>,
  plan: &aiur::DemandPlan,
  reservation: &record_pool::RecordReservation,
) -> Option<Result<aiur::DemandExecution<Field>, aiur::ExecutionError>> {
  run_execute_demand::<Verifier>(hints, entry, args, plan, reservation)
}

#[cfg(feature = "executors")]
#[inline(never)]
pub fn execute_demand_aggregation(
  hints: &aiur::hints::PreparedHints<'_, Field>,
  entry: &str,
  args: Vec<Element>,
  plan: &aiur::DemandPlan,
  reservation: &record_pool::RecordReservation,
) -> Option<Result<aiur::DemandExecution<Field>, aiur::ExecutionError>> {
  run_execute_demand::<Aggregation>(hints, entry, args, plan, reservation)
}

#[cfg(feature = "executors")]
#[inline(never)]
pub fn execute_demand_aggregation_fixed(
  hints: &aiur::hints::PreparedHints<'_, Field>,
  entry: &str,
  args: Vec<Element>,
  plan: &aiur::DemandPlan,
  reservation: &record_pool::RecordReservation,
) -> Option<Result<aiur::DemandExecution<Field>, aiur::ExecutionError>> {
  run_execute_demand::<AggregationFixed>(hints, entry, args, plan, reservation)
}

#[cfg(feature = "executors")]
mod registry {
  use super::*;
  use aiur::{
    DemandExecution, DemandPlan, Execution, ExecutionError,
    hints::PreparedHints, native::Kernel,
  };
  use record_pool::RecordReservation;

  type Record = Option<Result<Execution<Field>, ExecutionError>>;
  type DemandRecord = Option<Result<DemandExecution<Field>, ExecutionError>>;

  /// A concrete kernel's operations. Monomorphizing them here keeps a prover
  /// relink independent of the size of the generated Rust source.
  #[derive(Debug)]
  pub struct NativeKernel {
    pub name: &'static str,
    pub fingerprint: &'static str,
    pub execute: fn(
      &PreparedHints<'_, Field>,
      &str,
      Vec<Element>,
      &RecordReservation,
    ) -> Record,
    pub execute_unreserved:
      fn(&PreparedHints<'_, Field>, &str, Vec<Element>) -> Record,
    pub demand: fn(
      &PreparedHints<'_, Field>,
      &str,
      Vec<Element>,
      &DemandPlan,
      &RecordReservation,
    ) -> DemandRecord,
  }

  impl NativeKernel {
    const fn of<K: Kernel>(name: &'static str) -> Self {
      Self {
        name,
        fingerprint: K::FINGERPRINT,
        execute: run_execute::<K>,
        execute_unreserved: run_execute_unreserved::<K>,
        demand: run_execute_demand::<K>,
      }
    }
  }

  /// Only kernels compiled into this build participate in fingerprint lookup.
  pub static KERNELS: &[NativeKernel] = &[
    NativeKernel::of::<Ixvm>("native-ixvm"),
    NativeKernel::of::<Verifier>("native-verifier"),
    NativeKernel::of::<Aggregation>("native-aggregation"),
    NativeKernel::of::<AggregationFixed>("native-aggregation-fixed"),
    #[cfg(feature = "aggregation-compiled")]
    NativeKernel::of::<AggregationCompiled>("native-aggregation-compiled"),
    #[cfg(feature = "hop1")]
    NativeKernel::of::<Hop1>("native-hop1"),
    #[cfg(feature = "fixed-hop2")]
    NativeKernel::of::<FixedHop2>("native-fixed-hop2"),
    #[cfg(feature = "fixed-hop3")]
    NativeKernel::of::<FixedHop3>("native-fixed-hop3"),
    #[cfg(feature = "fixed-hop4")]
    NativeKernel::of::<FixedHop4>("native-fixed-hop4"),
    #[cfg(feature = "fixed-hop5")]
    NativeKernel::of::<FixedHop5>("native-fixed-hop5"),
    #[cfg(feature = "fixed-hop6")]
    NativeKernel::of::<FixedHop6>("native-fixed-hop6"),
    #[cfg(feature = "fixed-hop7")]
    NativeKernel::of::<FixedHop7>("native-fixed-hop7"),
    #[cfg(feature = "fixed-hop-final")]
    NativeKernel::of::<FixedHopFinal>("native-fixed-hop-final"),
  ];
}

#[cfg(feature = "executors")]
pub use registry::{KERNELS, NativeKernel};

/// The compiled IxVM, aggregation, and optional compiled-aggregation
/// (`aggregation-compiled`) trace writers, registered with
/// `aiur::trace::stark::compiled::register`. The recursive outer verifier
/// and the hops run on the tiling2/wide outer prover rather than the
/// multi-stark device population path, so their bundles are omitted here.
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
  bundle!(aggregation_fixed, "/cuda/aggregation_fixed/bundle.rs");
  #[cfg(feature = "aggregation-compiled")]
  bundle!(aggregation_compiled, "/cuda/aggregation_compiled/bundle.rs");
}
