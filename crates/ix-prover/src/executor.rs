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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Executor {
  Interpreter,
  #[cfg(feature = "native")]
  Native(Kernel),
}

/// The generated native executors compiled into this prover.
#[cfg(feature = "native")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kernel {
  Ixvm,
  Verifier,
  Aggregation,
  #[cfg(feature = "ixvm-compiled")]
  IxvmCompiled,
}

impl Executor {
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
    if let Some(kernel) = Kernel::matching(program) {
      return Ok(Self::Native(kernel));
    }
    #[cfg(not(feature = "native"))]
    let _ = program;
    Ok(Self::Interpreter)
  }

  /// Every executor compiled into this build.
  pub(crate) fn available() -> &'static [&'static str] {
    #[cfg(all(feature = "native", feature = "ixvm-compiled"))]
    {
      &[
        "interpreter",
        "native-ixvm",
        "native-verifier",
        "native-aggregation",
        "native-ixvm-compiled",
      ]
    }
    #[cfg(all(feature = "native", not(feature = "ixvm-compiled")))]
    {
      &["interpreter", "native-ixvm", "native-verifier", "native-aggregation"]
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
      Self::Native(Kernel::Ixvm) => "native-ixvm",
      #[cfg(feature = "native")]
      Self::Native(Kernel::Verifier) => "native-verifier",
      #[cfg(feature = "native")]
      Self::Native(Kernel::Aggregation) => "native-aggregation",
      #[cfg(all(feature = "native", feature = "ixvm-compiled"))]
      Self::Native(Kernel::IxvmCompiled) => "native-ixvm-compiled",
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
        kernel.execute(hints, entry, args.clone(), reservation)
    {
      return (result, self.name());
    }
    (hints.execute_reserved(entry, args, reservation), Self::Interpreter.name())
  }

  /// Execute `entry` using a linked native kernel matching `program`, if one
  /// is compiled in and not disabled by `IX_PROVER_EXECUTOR=interpreter`.
  /// Returns `None` when no matching native kernel is available or binding
  /// declines.
  pub fn try_execute_native(
    program: &crate::Program,
    hints: &PreparedHints<'_, Field>,
    entry: &str,
    args: Vec<Element>,
  ) -> Option<Result<Execution<Field>, ExecutionError>> {
    if std::env::var("IX_PROVER_EXECUTOR").as_deref() == Ok("interpreter") {
      return None;
    }
    #[cfg(feature = "native")]
    {
      let kernel = Kernel::matching(program)?;
      kernel.execute_unreserved(hints, entry, args)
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
        kernel.execute_demand(hints, entry, args.clone(), plan, reservation)
    {
      return (result, self.name());
    }
    (
      hints.execute_demand_reserved(entry, args, plan, reservation),
      Self::Interpreter.name(),
    )
  }
}

#[cfg(feature = "native")]
impl Kernel {
  fn matching(program: &crate::Program) -> Option<Self> {
    fn fp<K: aiur::native::Kernel<Field>>() -> &'static str {
      K::FINGERPRINT
    }
    let fingerprint = program.native_fingerprint();
    let candidates: &[(&str, Self)] = &[
      (fp::<formal_generated::Ixvm>(), Self::Ixvm),
      (fp::<formal_generated::Verifier>(), Self::Verifier),
      (fp::<formal_generated::Aggregation>(), Self::Aggregation),
      #[cfg(feature = "ixvm-compiled")]
      (fp::<formal_generated::IxvmCompiled>(), Self::IxvmCompiled),
    ];
    candidates
      .iter()
      .copied()
      .find_map(|(k, kernel)| (k == fingerprint).then_some(kernel))
  }

  fn execute(
    self,
    hints: &PreparedHints<'_, Field>,
    entry: &str,
    args: Vec<Element>,
    reservation: &RecordReservation,
  ) -> Option<Result<Execution<Field>, ExecutionError>> {
    fn run<K: aiur::native::Kernel<Field>>(
      hints: &PreparedHints<'_, Field>,
      entry: &str,
      args: Vec<Element>,
      reservation: &RecordReservation,
    ) -> Option<Result<Execution<Field>, ExecutionError>> {
      let native = hints.bind_native::<K>().ok()?;
      Some(native.execute_reserved(entry, args, reservation))
    }
    match self {
      Self::Ixvm => {
        run::<formal_generated::Ixvm>(hints, entry, args, reservation)
      },
      Self::Verifier => {
        run::<formal_generated::Verifier>(hints, entry, args, reservation)
      },
      Self::Aggregation => {
        run::<formal_generated::Aggregation>(hints, entry, args, reservation)
      },
      #[cfg(feature = "ixvm-compiled")]
      Self::IxvmCompiled => {
        run::<formal_generated::IxvmCompiled>(hints, entry, args, reservation)
      },
    }
  }

  fn execute_unreserved(
    self,
    hints: &PreparedHints<'_, Field>,
    entry: &str,
    args: Vec<Element>,
  ) -> Option<Result<Execution<Field>, ExecutionError>> {
    fn run<K: aiur::native::Kernel<Field>>(
      hints: &PreparedHints<'_, Field>,
      entry: &str,
      args: Vec<Element>,
    ) -> Option<Result<Execution<Field>, ExecutionError>> {
      let native = hints.bind_native::<K>().ok()?;
      Some(native.execute(entry, args))
    }
    match self {
      Self::Ixvm => run::<formal_generated::Ixvm>(hints, entry, args),
      Self::Verifier => run::<formal_generated::Verifier>(hints, entry, args),
      Self::Aggregation => {
        run::<formal_generated::Aggregation>(hints, entry, args)
      },
      #[cfg(feature = "ixvm-compiled")]
      Self::IxvmCompiled => {
        run::<formal_generated::IxvmCompiled>(hints, entry, args)
      },
    }
  }

  fn execute_demand(
    self,
    hints: &PreparedHints<'_, Field>,
    entry: &str,
    args: Vec<Element>,
    plan: &DemandPlan,
    reservation: &RecordReservation,
  ) -> Option<Result<DemandExecution<Field>, ExecutionError>> {
    fn run<K: aiur::native::Kernel<Field>>(
      hints: &PreparedHints<'_, Field>,
      entry: &str,
      args: Vec<Element>,
      plan: &DemandPlan,
      reservation: &RecordReservation,
    ) -> Option<Result<DemandExecution<Field>, ExecutionError>> {
      let native = hints.bind_native::<K>().ok()?;
      Some(native.execute_demand_reserved(entry, args, plan, reservation))
    }
    match self {
      Self::Ixvm => {
        run::<formal_generated::Ixvm>(hints, entry, args, plan, reservation)
      },
      Self::Verifier => {
        run::<formal_generated::Verifier>(hints, entry, args, plan, reservation)
      },
      Self::Aggregation => run::<formal_generated::Aggregation>(
        hints,
        entry,
        args,
        plan,
        reservation,
      ),
      #[cfg(feature = "ixvm-compiled")]
      Self::IxvmCompiled => run::<formal_generated::IxvmCompiled>(
        hints,
        entry,
        args,
        plan,
        reservation,
      ),
    }
  }
}
