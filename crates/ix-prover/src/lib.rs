//! The formal IxVM and recursive verifier prover as a library. [`aggregate`]
//! is the formal backend of the aggregate controller, which proves
//! manifests, their joins and `ix aggregate` with streamed shard proving,
//! per-lane GPU arena switching (`Ixvm` ↔ `Aggr`, serialized by `Lane::gpu_use`
//! and releasing CUDA memory pools on transitions), and bounded host admission
//! (`ixon::shard::EXECUTIONS_PER_GPU = 3` executors per GPU plus a live OS
//! `VmRSS` guard in `aggregate-controller`); [`tools`] holds the stateless
//! operations: single-claim proving, verification, key identity, execution
//! checks and proof inspection, on the program and system handles of
//! [`system`]. The `ix` CLI links it through FFI.
pub mod aggr_compare;
pub mod aggregate;
pub mod codegen;
mod executor;
pub mod fft_compare;
pub mod fixed_ixvm_key;
pub mod lazy_assumed;
mod output;
pub mod protocol;
pub mod request;
pub mod system;
pub mod tools;

use aiur::{bytecode::CheckedProgram, field::NativeField};
use multi_stark::types::Val;
use record_pool::BudgetError;

type Field = NativeField<Val>;
type Program = CheckedProgram<Field>;

/// Execute `entry` via a compiled native executor matching `program` when
/// feature `native` is enabled and `IX_PROVER_EXECUTOR` is not `interpreter`.
pub fn try_execute_native(
  program: &CheckedProgram<NativeField<Val>>,
  hints: &aiur::hints::PreparedHints<'_, NativeField<Val>>,
  entry: &str,
  args: Vec<Val>,
) -> Option<Result<aiur::Execution<NativeField<Val>>, aiur::ExecutionError>> {
  executor::Executor::try_execute_native(program, hints, entry, args)
}

/// Load and check the compiled package at `path`. A content-addressed file
/// name must match its contents ([`aiur::artifact::read`]); the digest is the
/// program's identity.
///
/// For any `IxVM::verify_claim` artifact (or any artifact declaring
/// `"ixcc.guess.*"` hint channels), leaving `verifier` and `aggregation`
/// artifacts untouched:
/// - if `IX_AIUR_PIN` is set (non-empty), verifies the `ixcc-aiur-pin/1` JSON
///   pin against the raw artifact bytes and digest;
/// - if the program declares `"ixcc.guess.*"` channels and `IX_AIUR_ADVICE` is
///   set (non-empty), attaches the pre-guess advice artifact via
///   [`system::Program::with_advice_path`].
pub fn load_program(path: &std::path::Path) -> Result<system::Program, String> {
  let (raw_bytes, digest) = aiur::artifact::read(path)?;
  let package = aiur::artifact::Package::decode(&raw_bytes)?;
  let (program, trace) = package.traced()?;
  let program = system::Program::new(program, trace, digest)?;
  let guess_channels =
    aiur::library::ixcc::collect_guess_channels(program.checked())?;
  let is_ixvm = ixvm::resolve_entry(program.checked()).is_ok()
    || !guess_channels.is_empty();
  let mut program = program;
  if is_ixvm
    && let Ok(pin) = std::env::var("IX_AIUR_PIN")
    && !pin.is_empty()
  {
    let report = ixvm::pin::check_pin(
      std::path::Path::new(&pin),
      &raw_bytes,
      digest,
      None,
    )?;
    program = program.with_row_cap(report.row_cap)?;
  }
  drop(raw_bytes);
  if guess_channels.is_empty() {
    return Ok(program);
  }
  if let Ok(adv) = std::env::var("IX_AIUR_ADVICE")
    && !adv.is_empty()
  {
    let attached = program.with_advice_path(std::path::Path::new(&adv))?;
    eprintln!(
      "[ix-prover] attached IX_AIUR_ADVICE={adv} ({} ixcc.guess.* channel(s))",
      guess_channels.len()
    );
    return Ok(attached);
  }
  Ok(program)
}

/// Load and check the compiled package at `path`, optionally verifying an
/// `ixcc-aiur-pin/1` JSON pin (`pin_path`) before decoding and attaching a
/// pre-guess `"ixcc.guess.*"` advice artifact (`advice_path`).
pub fn load_program_with_options(
  path: &std::path::Path,
  advice_path: Option<&std::path::Path>,
  pin_path: Option<&std::path::Path>,
) -> Result<system::Program, String> {
  let (raw_bytes, digest) = aiur::artifact::read(path)?;
  let row_cap = if let Some(pin) = pin_path {
    let report = ixvm::pin::check_pin(pin, &raw_bytes, digest, None)?;
    report.row_cap
  } else {
    None
  };
  let package = aiur::artifact::Package::decode(&raw_bytes)?;
  drop(raw_bytes);
  let (program, trace) = package.traced()?;
  let program =
    system::Program::new(program, trace, digest)?.with_row_cap(row_cap)?;
  match advice_path {
    Some(adv) => program.with_advice_path(adv),
    None => Ok(program),
  }
}

/// Names the executors this build links: `interpreter`, plus the generated
/// native executors with feature `native`.
pub fn executors() -> &'static [&'static str] {
  executor::Executor::available()
}

/// Register the compiled CUDA trace writers (`compiled-trace`) for IxVM,
/// aggregation, and (when `ixvm-compiled` is enabled) compiled IxCK with
/// `aiur::trace::stark::compiled`.
pub(crate) fn register_compiled_traces() {
  ixvm::register_compiled_trace();
  #[cfg(feature = "compiled-trace")]
  aiur::trace::stark::compiled::register(
    &formal_generated::cuda::aggregation::BUNDLE,
  );
  #[cfg(all(feature = "compiled-trace", feature = "ixvm-compiled"))]
  aiur::trace::stark::compiled::register(
    &formal_generated::cuda::ixvm_compiled::BUNDLE,
  );
}

/// Install the texray subscriber. A process has one global subscriber; if
/// another is already installed (in `ix`, by `--texray` elsewhere), spans go
/// to that one instead.
pub fn init_tracing(enabled: bool) {
  use tracing_subscriber::{layer::SubscriberExt, util::SubscriberInitExt};
  if enabled {
    let _ = tracing_subscriber::Registry::default()
      .with(tracing_texray::TeXRayLayer::new().track_ram().streaming())
      .try_init();
  }
}

enum PrepFailure {
  Resource(BudgetError),
  Other(String),
}
impl From<BudgetError> for PrepFailure {
  fn from(e: BudgetError) -> Self {
    Self::Resource(e)
  }
}
