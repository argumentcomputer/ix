//! Executor selection. With feature `native`, a loaded program runs on the
//! native executor generated from exactly that program, if one is linked
//! (`crates/formal-generated`); otherwise, or with
//! `IX_PROVER_EXECUTOR=interpreter`, on the interpreter. Both produce
//! identical records, including the call heights depth circuits read.
use crate::Field;
use aiur::{
  DemandExecution, DemandPlan, Execution, ExecutionError, hints::PreparedHints,
};
use record_pool::RecordReservation;

type Element = <Field as aiur::field::FieldBackend>::Element;

#[derive(Clone, Copy, Debug)]
pub(crate) enum Executor {
  Interpreter,
  #[cfg(feature = "native")]
  Native(&'static formal_generated::NativeKernel),
}

#[cfg(feature = "native")]
fn matching(
  program: &crate::Program,
) -> Option<&'static formal_generated::NativeKernel> {
  let fingerprint = program.native_fingerprint();
  formal_generated::KERNELS
    .iter()
    .find(|kernel| kernel.fingerprint == fingerprint)
}

impl Executor {
  fn require_native(entry: &str) -> Option<ExecutionError> {
    (std::env::var("IX_FORMAL_NATIVE").as_deref() == Ok("1")).then(|| ExecutionError {
      function: entry.into(),
      instruction: 0,
      message: "IX_FORMAL_NATIVE=1: no linked native executor could bind this program and its hints".into(),
      resource: None,
    })
  }

  /// The executor for `program`, chosen once when its artifact is loaded.
  pub(crate) fn select(program: &crate::Program) -> Result<Self, String> {
    match std::env::var("IX_PROVER_EXECUTOR").as_deref() {
      Ok("interpreter") => return Ok(Self::Interpreter),
      Ok("native") | Err(_) => {},
      Ok(other) => {
        return Err(format!(
          "IX_PROVER_EXECUTOR must be `native` or `interpreter`, not `{other}`"
        ));
      },
    }
    #[cfg(feature = "native")]
    if let Some(kernel) = matching(program) {
      return Ok(Self::Native(kernel));
    }
    #[cfg(not(feature = "native"))]
    let _ = program;
    Ok(Self::Interpreter)
  }

  /// Every executor compiled into this build.
  pub(crate) fn available() -> &'static [&'static str] {
    #[cfg(feature = "native")]
    {
      static NAMES: std::sync::LazyLock<Vec<&'static str>> =
        std::sync::LazyLock::new(|| {
          std::iter::once("interpreter")
            .chain(formal_generated::KERNELS.iter().map(|kernel| kernel.name))
            .collect()
        });
      &NAMES
    }
    #[cfg(not(feature = "native"))]
    {
      &["interpreter"]
    }
  }

  pub(crate) fn is_native(self) -> bool {
    #[cfg(feature = "native")]
    {
      matches!(self, Self::Native(_))
    }
    #[cfg(not(feature = "native"))]
    {
      let _ = self;
      false
    }
  }

  pub(crate) fn name(self) -> &'static str {
    match self {
      Self::Interpreter => "interpreter",
      #[cfg(feature = "native")]
      Self::Native(kernel) => kernel.name,
    }
  }

  /// Execute `entry` under `reservation`, and name the executor that ran.
  /// A kernel that refuses to bind (a map override that disagrees with its
  /// table) leaves the job to the interpreter, which honours overrides.
  pub(crate) fn execute(
    self,
    hints: &PreparedHints<'_, Field>,
    entry: &str,
    args: Vec<Element>,
    reservation: &RecordReservation,
  ) -> (Result<Execution<Field>, ExecutionError>, &'static str) {
    #[cfg(feature = "native")]
    if let Self::Native(kernel) = self
      && let Some(result) =
        (kernel.execute)(hints, entry, args.clone(), reservation)
    {
      return (result, self.name());
    }
    if let Some(error) = Self::require_native(entry) {
      return (Err(error), "none");
    }
    (hints.execute_reserved(entry, args, reservation), Self::Interpreter.name())
  }

  /// Return the executing kernel's name alongside its result. A missing kernel
  /// or a hint binding the kernel cannot implement leaves execution to the caller.
  pub(crate) fn try_execute_native(
    program: &crate::Program,
    hints: &PreparedHints<'_, Field>,
    entry: &str,
    args: Vec<Element>,
  ) -> Option<(&'static str, Result<Execution<Field>, ExecutionError>)> {
    if std::env::var("IX_PROVER_EXECUTOR").as_deref() == Ok("interpreter") {
      return None;
    }
    #[cfg(feature = "native")]
    {
      let kernel = matching(program)?;
      let result = (kernel.execute_unreserved)(hints, entry, args)?;
      Some((Self::Native(kernel).name(), result))
    }
    #[cfg(not(feature = "native"))]
    {
      let _ = (program, hints, entry, args);
      None
    }
  }

  /// Execute `entry` in untrusted Pass-1 demand mode under `reservation`, and
  /// name the executor that ran. Uses the linked native kernel's demand mode
  /// when available, falling back to the demand interpreter otherwise.
  pub(crate) fn execute_demand(
    self,
    hints: &PreparedHints<'_, Field>,
    entry: &str,
    args: Vec<Element>,
    plan: &DemandPlan,
    reservation: &RecordReservation,
  ) -> (Result<DemandExecution<Field>, ExecutionError>, &'static str) {
    #[cfg(feature = "native")]
    if let Self::Native(kernel) = self
      && let Some(result) =
        (kernel.demand)(hints, entry, args.clone(), plan, reservation)
    {
      return (result, self.name());
    }
    if let Some(error) = Self::require_native(entry) {
      return (Err(error), "none");
    }
    (
      hints.execute_demand_reserved(entry, args, plan, reservation),
      Self::Interpreter.name(),
    )
  }
}
