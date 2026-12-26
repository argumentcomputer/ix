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
  IxvmA,
  Verifier,
  Aggregation,
  AggregationFixed,
  AggregationV7,
  AggregationV7Fixed,
  AggregationV7A,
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
    #[cfg(feature = "native")]
    {
      formal_generated::AVAILABLE_EXECUTORS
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
      Self::Native(Kernel::IxvmA) => "native-ixvm-a",
      #[cfg(feature = "native")]
      Self::Native(Kernel::Verifier) => "native-verifier",
      #[cfg(feature = "native")]
      Self::Native(Kernel::Aggregation) => "native-aggregation",
      #[cfg(feature = "native")]
      Self::Native(Kernel::AggregationFixed) => "native-aggregation-fixed",
      #[cfg(feature = "native")]
      Self::Native(Kernel::AggregationV7) => "native-aggregation-v7",
      #[cfg(feature = "native")]
      Self::Native(Kernel::AggregationV7Fixed) => "native-aggregation-v7-fixed",
      #[cfg(feature = "native")]
      Self::Native(Kernel::AggregationV7A) => "native-aggregation-v7-a",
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
  pub(crate) fn try_execute_native(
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
    use aiur::native::Kernel as _;
    let fingerprint = program.native_fingerprint();
    [
      (formal_generated::Ixvm::FINGERPRINT, Self::Ixvm),
      (formal_generated::IxvmA::FINGERPRINT, Self::IxvmA),
      (formal_generated::Verifier::FINGERPRINT, Self::Verifier),
      (formal_generated::Aggregation::FINGERPRINT, Self::Aggregation),
      (formal_generated::AggregationFixed::FINGERPRINT, Self::AggregationFixed),
      (formal_generated::AggregationV7::FINGERPRINT, Self::AggregationV7),
      (
        formal_generated::AggregationV7Fixed::FINGERPRINT,
        Self::AggregationV7Fixed,
      ),
      (formal_generated::AggregationV7A::FINGERPRINT, Self::AggregationV7A),
    ]
    .into_iter()
    .find_map(|(k, kernel)| (!k.is_empty() && k == fingerprint).then_some(kernel))
  }

  fn execute(
    self,
    hints: &PreparedHints<'_, Field>,
    entry: &str,
    args: Vec<Element>,
    reservation: &RecordReservation,
  ) -> Option<Result<Execution<Field>, ExecutionError>> {
    match self {
      Self::Ixvm => {
        formal_generated::execute_ixvm(hints, entry, args, reservation)
      },
      Self::IxvmA => {
        formal_generated::execute_ixvm_a(hints, entry, args, reservation)
      },
      Self::Verifier => {
        formal_generated::execute_verifier(hints, entry, args, reservation)
      },
      Self::Aggregation => {
        formal_generated::execute_aggregation(hints, entry, args, reservation)
      },
      Self::AggregationFixed => formal_generated::execute_aggregation_fixed(
        hints,
        entry,
        args,
        reservation,
      ),
      Self::AggregationV7 => formal_generated::execute_aggregation_v7(
        hints,
        entry,
        args,
        reservation,
      ),
      Self::AggregationV7Fixed => {
        formal_generated::execute_aggregation_v7_fixed(
          hints,
          entry,
          args,
          reservation,
        )
      },
      Self::AggregationV7A => formal_generated::execute_aggregation_v7_a(
        hints,
        entry,
        args,
        reservation,
      ),
    }
  }

  fn execute_unreserved(
    self,
    hints: &PreparedHints<'_, Field>,
    entry: &str,
    args: Vec<Element>,
  ) -> Option<Result<Execution<Field>, ExecutionError>> {
    match self {
      Self::Ixvm => {
        formal_generated::execute_unreserved_ixvm(hints, entry, args)
      },
      Self::IxvmA => {
        formal_generated::execute_unreserved_ixvm_a(hints, entry, args)
      },
      Self::Verifier => {
        formal_generated::execute_unreserved_verifier(hints, entry, args)
      },
      Self::Aggregation => {
        formal_generated::execute_unreserved_aggregation(hints, entry, args)
      },
      Self::AggregationFixed => {
        formal_generated::execute_unreserved_aggregation_fixed(
          hints, entry, args,
        )
      },
      Self::AggregationV7 => {
        formal_generated::execute_unreserved_aggregation_v7(hints, entry, args)
      },
      Self::AggregationV7Fixed => {
        formal_generated::execute_unreserved_aggregation_v7_fixed(
          hints, entry, args,
        )
      },
      Self::AggregationV7A => {
        formal_generated::execute_unreserved_aggregation_v7_a(
          hints, entry, args,
        )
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
    match self {
      Self::Ixvm => formal_generated::execute_demand_ixvm(
        hints,
        entry,
        args,
        plan,
        reservation,
      ),
      Self::IxvmA => formal_generated::execute_demand_ixvm_a(
        hints,
        entry,
        args,
        plan,
        reservation,
      ),
      Self::Verifier => formal_generated::execute_demand_verifier(
        hints,
        entry,
        args,
        plan,
        reservation,
      ),
      Self::Aggregation => formal_generated::execute_demand_aggregation(
        hints,
        entry,
        args,
        plan,
        reservation,
      ),
      Self::AggregationFixed => {
        formal_generated::execute_demand_aggregation_fixed(
          hints,
          entry,
          args,
          plan,
          reservation,
        )
      },
      Self::AggregationV7 => formal_generated::execute_demand_aggregation_v7(
        hints,
        entry,
        args,
        plan,
        reservation,
      ),
      Self::AggregationV7Fixed => {
        formal_generated::execute_demand_aggregation_v7_fixed(
          hints,
          entry,
          args,
          plan,
          reservation,
        )
      },
      Self::AggregationV7A => {
        formal_generated::execute_demand_aggregation_v7_a(
          hints,
          entry,
          args,
          plan,
          reservation,
        )
      },
    }
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn available_executors_match_compiled_feature_matrix() {
    let available = Executor::available();
    assert_eq!(available[0], "interpreter");
    #[cfg(feature = "native")]
    {
      assert!(available.contains(&"native-ixvm"));
      assert_eq!(
        available.contains(&"native-ixvm-a"),
        formal_generated::HAS_IXVM_A
      );
      assert!(available.contains(&"native-verifier"));
      assert!(available.contains(&"native-aggregation"));
      assert!(available.contains(&"native-aggregation-fixed"));
      assert_eq!(
        available.contains(&"native-aggregation-v7"),
        formal_generated::HAS_AGGREGATION_V7
      );
      assert_eq!(
        available.contains(&"native-aggregation-v7-fixed"),
        formal_generated::HAS_AGGREGATION_V7_FIXED
      );
      assert_eq!(
        available.contains(&"native-aggregation-v7-a"),
        formal_generated::HAS_AGGREGATION_V7_A
      );
      assert_eq!(Executor::Native(Kernel::IxvmA).name(), "native-ixvm-a");
      assert_eq!(
        Executor::Native(Kernel::AggregationV7).name(),
        "native-aggregation-v7"
      );
      assert_eq!(
        Executor::Native(Kernel::AggregationV7Fixed).name(),
        "native-aggregation-v7-fixed"
      );
      assert_eq!(
        Executor::Native(Kernel::AggregationV7A).name(),
        "native-aggregation-v7-a"
      );
    }
    #[cfg(not(feature = "native"))]
    {
      assert_eq!(available, &["interpreter"]);
    }
  }

  /// Live parity + latency benchmark for `MultiStark::ix_aggr_v7` comparing
  /// the interpreter against the linked `native-aggregation-v7` executor on a
  /// real Shape-2 (`pair` leaf+leaf) join verifying two CDHZ25 v7 proofs.
  /// Runs only when `IX_AGGR_V7_ARTIFACT` points to a compiled `ix-aggr-v7.ixa`.
  #[test]
  fn aggr_v7_native_matches_interpreter_and_reports_speedup() {
    let Ok(artifact_path) = std::env::var("IX_AGGR_V7_ARTIFACT") else {
      return;
    };
    use crate::{system::Program as SystemProgram, v7::V7System};
    use aiur::trace::stark::V7Parameters;
    use aggregate_controller::{
      protocol::ChildKind,
      statement::{CanonicalTree, ShardSet, Statement, SubjectTree},
      streams::{Child, Keys, pair},
    };
    use aiur::{
      artifact::{Digest, Package},
      bytecode::{
        Binary, Entry, Function, Instruction, Program as RawProgram, Type,
        VERSION,
      },
      field::FieldBackend,
      library::advice::AdviceBuilder,
      trace::{
        Action, Chip, ChipDepth, ColumnWrite, FunctionPlan, Polynomial,
        PopulationStep, TraceArtifact,
      },
      value::IoType,
    };
    use ix_common::address::Address;
    use ixon::ClaimContext;
    use multi_stark::p3_field::{PrimeCharacteristicRing, PrimeField64};
    use rustc_hash::FxHashMap;
    use stark_verifier::v7::{
      V7_AGGR_ENTRY, b2m16_digest_words, v7_aggr_args, v7_aggr_claims_bytes,
      v7_allowed_blob, v7_outer_claim_ixvm,
    };
    use std::time::Instant;

    let pkg_bytes =
      std::fs::read(&artifact_path).expect("read IX_AGGR_V7_ARTIFACT");
    let pkg = Package::decode(&pkg_bytes).expect("decode ix_aggr_v7 package");
    let trace = pkg.trace.expect("ix_aggr_v7 package must include trace plan");
    let aggr_prog = SystemProgram::new(pkg.program, trace, Digest::of(&pkg_bytes))
      .expect("aggr prog");

    let raw_leaf = RawProgram {
      version: VERSION,
      modulus: Element::ORDER_U64,
      functions: vec![Function {
        name: "verify_claim".into(),
        params: vec![Type::Field; 8],
        result: Type::Tuple { items: vec![] },
        registers: 10,
        code: vec![
          Instruction::Binary {
            dest: 8,
            operator: Binary::Add,
            left: 0,
            right: 1,
          },
          Instruction::Binary {
            dest: 9,
            operator: Binary::Mul,
            left: 8,
            right: 2,
          },
          Instruction::Ret { value: vec![] },
        ],
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "verify_claim".into(),
        function: 0,
        inputs: vec![IoType::Field; 8],
        output: Some(IoType::Tuple { items: vec![] }),
      }],
    };
    let c1 = Polynomial::Sub(Box::new([
      Polynomial::Var(8),
      Polynomial::Add(Box::new([Polynomial::Var(0), Polynomial::Var(1)])),
    ]));
    let c2 = Polynomial::Sub(Box::new([
      Polynomial::Var(9),
      Polynomial::Mul(Box::new([Polynomial::Var(8), Polynomial::Var(2)])),
    ]));
    let leaf_trace = TraceArtifact {
      version: 3,
      modulus: Element::ORDER_U64,
      limbs: vec![],
      chips: vec![Chip {
        name: "verify_claim".into(),
        width: 11,
        activation: 10,
        inputs: (0..8).collect(),
        output: vec![],
        constraints: vec![c1, c2],
        sends: vec![],
        memory: vec![],
        depth: ChipDepth::default(),
      }],
      functions: vec![FunctionPlan {
        name: "verify_claim".into(),
        chip: "verify_claim".into(),
        witnesses: 10,
        inputs: (0..8).collect(),
        output: vec![],
        steps: vec![
          PopulationStep {
            guard: Polynomial::Const(1),
            action: Action::Assign {
              dest: vec![8],
              values: vec![Polynomial::Add(Box::new([
                Polynomial::Var(0),
                Polynomial::Var(1),
              ]))],
            },
          },
          PopulationStep {
            guard: Polynomial::Const(1),
            action: Action::Assign {
              dest: vec![9],
              values: vec![Polynomial::Mul(Box::new([
                Polynomial::Var(8),
                Polynomial::Var(2),
              ]))],
            },
          },
        ],
        writes: (0..10)
          .map(|col| ColumnWrite {
            column: col,
            source: col,
            guard: Polynomial::Const(1),
          })
          .collect(),
      }],
      groups: vec![],
      vectorized: vec![],
    };
    let leaf_digest = Digest::of(
      &Package { program: raw_leaf.clone(), trace: Some(leaf_trace.clone()) }
        .encode(),
    );
    let leaf_prog = SystemProgram::new(raw_leaf, leaf_trace, leaf_digest)
      .expect("leaf program");

    let params = V7Parameters::INNER_DEFAULT;
    let leaf_v7 =
      V7System::prepare_on_device(&leaf_prog, params, None).expect("leaf v7");
    let aggr_v7 =
      V7System::prepare_batch_on_device(&aggr_prog, params, None)
        .expect("aggr v7");
    let leaf_vk = leaf_v7.vk_bytes().expect("leaf vk");
    let aggr_vk = aggr_v7.vk_bytes().expect("aggr vk");
    let leaf_entry = leaf_v7.entry_index("verify_claim", 8).expect("leaf idx");
    let aggr_entry = aggr_v7.entry_index(V7_AGGR_ENTRY, 16).expect("aggr idx");
    let allowed = v7_allowed_blob(&leaf_vk, leaf_entry, &aggr_vk, aggr_entry);

    let mut addrs = [
      Address::hash(b"ix-v7-exec-bench-alpha"),
      Address::hash(b"ix-v7-exec-bench-beta"),
    ];
    addrs.sort();
    let [addr_a, addr_b] = addrs;
    let ctx = ClaimContext::for_literal_class(Address::hash(b"ix-v7-exec-class"));
    let left_stmt = Statement::new(
      ctx.clone(),
      SubjectTree::canonical(vec![addr_a.clone()], ShardSet::singleton(0, 2))
        .expect("left subj"),
      None,
    );
    let right_stmt = Statement::new(
      ctx,
      SubjectTree::canonical(vec![addr_b.clone()], ShardSet::singleton(1, 2))
        .expect("right subj"),
      CanonicalTree::from_sorted(vec![addr_a.clone()]).expect("right asm"),
    );
    let mut owners = FxHashMap::default();
    owners.insert(addr_a, 0usize);
    owners.insert(addr_b, 1usize);
    let out_stmt =
      Statement::join(&left_stmt, &right_stmt, false, &owners).expect("join");

    let prove_leaf = |stmt: &Statement| -> (Vec<u8>, Vec<u8>) {
      let args: Vec<Element> = b2m16_digest_words(&stmt.claim_bytes)
        .into_iter()
        .map(Element::from_u64)
        .collect();
      let rec = leaf_prog
        .checked()
        .execute("verify_claim", args.clone())
        .expect("exec leaf");
      let proven = leaf_v7
        .prove_record(&rec, "verify_claim", &args, &rec.output)
        .expect("prove leaf");
      let claim = v7_outer_claim_ixvm(leaf_entry, &stmt.claim_bytes);
      (proven.proof_bytes, v7_aggr_claims_bytes(&[&claim]))
    };
    let (leaf0_proof, leaf0_claims) = prove_leaf(&left_stmt);
    let (leaf1_proof, leaf1_claims) = prove_leaf(&right_stmt);

    let keys = Keys { allowed: &allowed, ixvm: &leaf_vk, aggr: &aggr_vk };
    let streams = pair(
      keys,
      2,
      Child {
        kind: ChildKind::Ixvm,
        statement: &left_stmt,
        proof: &leaf0_proof,
        claims: &leaf0_claims,
      },
      Child {
        kind: ChildKind::Ixvm,
        statement: &right_stmt,
        proof: &leaf1_proof,
        claims: &leaf1_claims,
      },
      &out_stmt,
      false,
      &owners,
    )
    .expect("pair streams");

    let checked = aggr_prog.checked();
    let mut builder = AdviceBuilder::new(checked.field()).expect("advice builder");
    for (channel, key, payload) in streams.entries() {
      builder.push_bytes(*channel, key, payload).expect("push advice");
    }
    let advice = builder.finish();
    let hints = stark_verifier::prepare_advice(checked, &advice).expect("hints");
    let arg_words = v7_aggr_args(&allowed, &out_stmt.claim_bytes);
    let args = checked.field().decode(&arg_words).expect("decode args");

    let t_interp = Instant::now();
    let interp = hints
      .execute(V7_AGGR_ENTRY, args.clone())
      .expect("interpreter execute ix_aggr_v7");
    let interp_ms = t_interp.elapsed().as_secs_f64() * 1e3;

    #[cfg(feature = "native")]
    {
      let selected = Executor::select(checked).expect("select executor");
      if selected.is_native() {
        let t_native = Instant::now();
        let native = Executor::try_execute_native(
          checked,
          &hints,
          V7_AGGR_ENTRY,
          args,
        )
        .expect("native aggregation_v7 kernel bound")
        .expect("native execute ix_aggr_v7");
        let native_ms = t_native.elapsed().as_secs_f64() * 1e3;
        assert_eq!(
          aiur::native::record_diff(&interp, &native),
          Ok(()),
          "native aggregation_v7 execution diverged from interpreter"
        );
        eprintln!(
          "[aggr-v7-bench] executor={} interp_ms={interp_ms:.1} native_ms={native_ms:.1} speedup={:.2}x insns={}",
          selected.name(),
          interp_ms / native_ms,
          native.instructions,
        );
      } else {
        eprintln!(
          "[aggr-v7-bench] no matching native kernel (selected={}); interp_ms={interp_ms:.1}",
          selected.name()
        );
      }
    }
    #[cfg(not(feature = "native"))]
    {
      eprintln!(
        "[aggr-v7-bench] native feature disabled; interp_ms={interp_ms:.1} insns={}",
        interp.instructions,
      );
    }
  }
}
