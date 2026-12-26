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
#[cfg(feature = "executors")]
generated!(aggregation_fixed, "/native/aggregation_fixed.rs");
#[cfg(all(feature = "executors", has_aggregation_v7))]
generated!(aggregation_v7, "/native/aggregation_v7.rs");
#[cfg(all(feature = "executors", has_aggregation_v7_fixed))]
generated!(aggregation_v7_fixed, "/native/aggregation_v7_fixed.rs");

#[cfg(feature = "executors")]
pub use aggregation::Aggregation;
#[cfg(feature = "executors")]
pub use aggregation_fixed::AggregationFixed;
#[cfg(all(feature = "executors", has_aggregation_v7))]
pub use aggregation_v7::AggregationV7;
#[cfg(all(feature = "executors", has_aggregation_v7_fixed))]
pub use aggregation_v7_fixed::AggregationV7Fixed;
#[cfg(feature = "executors")]
pub use ixvm::Ixvm;
#[cfg(feature = "executors")]
pub use verifier::Verifier;

/// Whether the Protocol `v7` native aggregation executor (`aggregation_v7.rs`)
/// was compiled into this build.
#[cfg(feature = "executors")]
pub const HAS_AGGREGATION_V7: bool = cfg!(has_aggregation_v7);

/// Whether the fixed-`IxVM`-VK Protocol `v7` native aggregation executor
/// (`aggregation_v7_fixed.rs`) was compiled into this build.
#[cfg(feature = "executors")]
pub const HAS_AGGREGATION_V7_FIXED: bool = cfg!(has_aggregation_v7_fixed);

#[cfg(all(feature = "executors", not(has_aggregation_v7)))]
#[derive(Clone, Copy, Debug, Default)]
pub struct AggregationV7;

#[cfg(all(feature = "executors", not(has_aggregation_v7)))]
impl aiur::native::Kernel for AggregationV7 {
  const FINGERPRINT: &'static str = "";

  fn run<B: aiur::field::FieldBackend<Word = u64>>(
    _rt: &mut aiur::native::Runtime<'_, B>,
    _function: usize,
    _row: usize,
    _args: &[B::Element],
    _output: &mut Vec<B::Element>,
  ) -> Result<(), aiur::native::Failed> {
    unreachable!("aggregation_v7 native executor was not linked into this build")
  }
}

#[cfg(all(feature = "executors", not(has_aggregation_v7_fixed)))]
#[derive(Clone, Copy, Debug, Default)]
pub struct AggregationV7Fixed;

#[cfg(all(feature = "executors", not(has_aggregation_v7_fixed)))]
impl aiur::native::Kernel for AggregationV7Fixed {
  const FINGERPRINT: &'static str = "";

  fn run<B: aiur::field::FieldBackend<Word = u64>>(
    _rt: &mut aiur::native::Runtime<'_, B>,
    _function: usize,
    _row: usize,
    _args: &[B::Element],
    _output: &mut Vec<B::Element>,
  ) -> Result<(), aiur::native::Failed> {
    unreachable!(
      "aggregation_v7_fixed native executor was not linked into this build"
    )
  }
}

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
pub fn execute_aggregation_v7(
  hints: &aiur::hints::PreparedHints<'_, Field>,
  entry: &str,
  args: Vec<Element>,
  reservation: &record_pool::RecordReservation,
) -> Option<Result<aiur::Execution<Field>, aiur::ExecutionError>> {
  #[cfg(has_aggregation_v7)]
  {
    run_execute::<AggregationV7>(hints, entry, args, reservation)
  }
  #[cfg(not(has_aggregation_v7))]
  {
    let _ = (hints, entry, args, reservation);
    None
  }
}

#[cfg(feature = "executors")]
#[inline(never)]
pub fn execute_aggregation_v7_fixed(
  hints: &aiur::hints::PreparedHints<'_, Field>,
  entry: &str,
  args: Vec<Element>,
  reservation: &record_pool::RecordReservation,
) -> Option<Result<aiur::Execution<Field>, aiur::ExecutionError>> {
  #[cfg(has_aggregation_v7_fixed)]
  {
    run_execute::<AggregationV7Fixed>(hints, entry, args, reservation)
  }
  #[cfg(not(has_aggregation_v7_fixed))]
  {
    let _ = (hints, entry, args, reservation);
    None
  }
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
pub fn execute_unreserved_aggregation_v7(
  hints: &aiur::hints::PreparedHints<'_, Field>,
  entry: &str,
  args: Vec<Element>,
) -> Option<Result<aiur::Execution<Field>, aiur::ExecutionError>> {
  #[cfg(has_aggregation_v7)]
  {
    run_execute_unreserved::<AggregationV7>(hints, entry, args)
  }
  #[cfg(not(has_aggregation_v7))]
  {
    let _ = (hints, entry, args);
    None
  }
}

#[cfg(feature = "executors")]
#[inline(never)]
pub fn execute_unreserved_aggregation_v7_fixed(
  hints: &aiur::hints::PreparedHints<'_, Field>,
  entry: &str,
  args: Vec<Element>,
) -> Option<Result<aiur::Execution<Field>, aiur::ExecutionError>> {
  #[cfg(has_aggregation_v7_fixed)]
  {
    run_execute_unreserved::<AggregationV7Fixed>(hints, entry, args)
  }
  #[cfg(not(has_aggregation_v7_fixed))]
  {
    let _ = (hints, entry, args);
    None
  }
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
#[inline(never)]
pub fn execute_demand_aggregation_v7(
  hints: &aiur::hints::PreparedHints<'_, Field>,
  entry: &str,
  args: Vec<Element>,
  plan: &aiur::DemandPlan,
  reservation: &record_pool::RecordReservation,
) -> Option<Result<aiur::DemandExecution<Field>, aiur::ExecutionError>> {
  #[cfg(has_aggregation_v7)]
  {
    run_execute_demand::<AggregationV7>(hints, entry, args, plan, reservation)
  }
  #[cfg(not(has_aggregation_v7))]
  {
    let _ = (hints, entry, args, plan, reservation);
    None
  }
}

#[cfg(feature = "executors")]
#[inline(never)]
pub fn execute_demand_aggregation_v7_fixed(
  hints: &aiur::hints::PreparedHints<'_, Field>,
  entry: &str,
  args: Vec<Element>,
  plan: &aiur::DemandPlan,
  reservation: &record_pool::RecordReservation,
) -> Option<Result<aiur::DemandExecution<Field>, aiur::ExecutionError>> {
  #[cfg(has_aggregation_v7_fixed)]
  {
    run_execute_demand::<AggregationV7Fixed>(
      hints,
      entry,
      args,
      plan,
      reservation,
    )
  }
  #[cfg(not(has_aggregation_v7_fixed))]
  {
    let _ = (hints, entry, args, plan, reservation);
    None
  }
}

/// The compiled IxVM and aggregation trace writers, registered with
/// `aiur::trace::stark::compiled::register`. The recursive outer verifier
/// runs on the tiling2/wide outer prover rather than the multi-stark device
/// population path, so its bundle is omitted here.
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
  #[cfg(has_cuda_aggregation_v7)]
  bundle!(aggregation_v7, "/cuda/aggregation_v7/bundle.rs");
  #[cfg(has_cuda_aggregation_v7_fixed)]
  bundle!(aggregation_v7_fixed, "/cuda/aggregation_v7_fixed/bundle.rs");

  /// Optional Protocol `v7` compiled CUDA trace bundles linked into this build.
  pub fn v7_bundles() -> &'static [&'static aiur::trace::stark::compiled::Bundle]
  {
    static BUNDLES: &[&aiur::trace::stark::compiled::Bundle] = &[
      #[cfg(has_cuda_aggregation_v7)]
      &aggregation_v7::BUNDLE,
      #[cfg(has_cuda_aggregation_v7_fixed)]
      &aggregation_v7_fixed::BUNDLE,
    ];
    BUNDLES
  }
}
