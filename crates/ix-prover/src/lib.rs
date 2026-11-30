//! The formal IxVM and recursive verifier prover as a library. [`aggregate`]
//! is the formal backend of the aggregate controller, which proves
//! manifests, their joins and `ix aggregate`; [`tools`] holds the stateless
//! operations: single-claim proving, verification, key identity, execution
//! checks and proof inspection, on the program and system handles of
//! [`system`]. The `ix` CLI links it through FFI.
pub mod aggregate;
pub mod codegen;
mod executor;
pub mod fft_compare;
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

/// Load and check the compiled package at `path`. A content-addressed file
/// name must match its contents ([`aiur::artifact::read`]); the digest is the
/// program's identity.
pub fn load_program(path: &std::path::Path) -> Result<system::Program, String> {
  load_program_with_options(path, None, None)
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
  if let Some(pin) = pin_path {
    ixvm::pin::check_pin(pin, &raw_bytes, digest, None)?;
  }
  let package = aiur::artifact::Package::decode(&raw_bytes)?;
  drop(raw_bytes);
  let (program, trace) = package.traced()?;
  let program = system::Program::new(program, trace, digest)?;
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
