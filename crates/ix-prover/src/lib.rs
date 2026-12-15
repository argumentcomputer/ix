//! The formal IxVM and recursive verifier prover as a library. [`aggregate`]
//! is the formal backend of the aggregate controller, which proves
//! manifests, their joins and `ix aggregate` with streamed shard proving,
//! per-lane GPU arena switching (`Ixvm` ↔ `Aggr`, serialized by `Lane::gpu_use`
//! and releasing CUDA memory pools on transitions), and bounded host admission
//! (`ixon::shard::EXECUTIONS_PER_GPU = 3` executors per GPU plus a live OS
//! `VmRSS` guard in `aggregate-controller`); [`tools`] holds the stateless
//! operations: single-claim proving, verification, key identity, execution
//! checks and proof inspection, on the program and system handles of
//! [`system`]. The `ix` CLI links it through FFI (`Ix/Prover/FormalProver.lean`).
//!
//! Artifacts cache under `.lake/aiur` (resolved from the checkout or `IX_ROOT`);
//! `lake build ix` precompiles them ahead of time. `--lanes` selects CUDA
//! (`IX_PROVER_SHARED_DEVICES=1` permits multiple lanes on one GPU), while
//! `--aggregate --jobs N` runs CPU lanes. `--texray` and `IX_TEXRAY_JSON=<file>`
//! emit span timings and RSS telemetry.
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
/// Each call reports on stderr
/// which executor ran: `[programs] executor ENTRY: native-KERNEL fp=FP`, or
/// `none` when the caller is left to run it on the interpreter.
pub fn try_execute_native(
  program: &CheckedProgram<NativeField<Val>>,
  hints: &aiur::hints::PreparedHints<'_, NativeField<Val>>,
  entry: &str,
  args: Vec<Val>,
) -> Option<Result<aiur::Execution<NativeField<Val>>, aiur::ExecutionError>> {
  let result =
    executor::Executor::try_execute_native(program, hints, entry, args);
  let kernel = result.as_ref().map_or("none", |(name, _)| *name);
  #[cfg(feature = "native")]
  let fingerprint = program.native_fingerprint();
  #[cfg(not(feature = "native"))]
  let fingerprint = "-";
  eprintln!("[programs] executor {entry}: {kernel} fp={fingerprint}");
  result.map(|(_, record)| record)
}
fn is_hex_digest(s: &str) -> bool {
  s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit())
}

fn optional_nonempty_env(name: &str) -> Result<Option<String>, String> {
  match std::env::var(name) {
    Ok(v) if v.is_empty() => Ok(None),
    Ok(v) => Ok(Some(v)),
    Err(std::env::VarError::NotPresent) => Ok(None),
    Err(e) => Err(format!("{name}: {e}")),
  }
}

fn allow_unsigned_pin_env() -> Result<bool, String> {
  match std::env::var("IX_AIUR_ALLOW_UNSIGNED_PIN") {
    Ok(v) if v.is_empty() || v == "0" => Ok(false),
    Ok(v) if v == "1" => Ok(true),
    Ok(other) => {
      Err(format!("IX_AIUR_ALLOW_UNSIGNED_PIN must be 0 or 1, not {other:?}"))
    },
    Err(std::env::VarError::NotPresent) => Ok(false),
    Err(e) => Err(format!("IX_AIUR_ALLOW_UNSIGNED_PIN: {e}")),
  }
}

fn check_authenticated_pin(
  pin_path: &std::path::Path,
  raw_bytes: &[u8],
  digest: aiur::artifact::Digest,
  expected_pin_digest: Option<&str>,
  allow_unsigned: bool,
) -> Result<ixvm::pin::PinReport, String> {
  let label = pin_path.display().to_string();
  let pin_bytes = std::fs::read(pin_path)
    .map_err(|e| format!("cannot read pin {label}: {e}"))?;
  match expected_pin_digest {
    Some(want_raw) => {
      let want = want_raw.trim().to_ascii_lowercase();
      if !is_hex_digest(&want) {
        return Err(format!(
          "pin {label} refused: invalid pin digest {want_raw:?} (expected 64 hex characters)"
        ));
      }
      let actual = blake3::hash(&pin_bytes).to_hex().to_string();
      if actual != want {
        return Err(format!(
          "pin {label} refused: BLAKE3 {actual} does not match expected pin digest {want}"
        ));
      }
    },
    None => {
      if !allow_unsigned {
        return Err(format!(
          "pin {label} refused (S8-04): unsigned .pin.json metadata is not a trust anchor; \
           pass expected_pin_digest / set IX_AIUR_PIN_DIGEST=<64-hex>, or explicitly opt in \
           with IX_AIUR_ALLOW_UNSIGNED_PIN=1"
        ));
      }
      eprintln!(
        "[ix-prover] warning: loading unauthenticated pin {label} \
         (IX_AIUR_ALLOW_UNSIGNED_PIN=1); S8-04 metadata is NOT digest-authenticated"
      );
    },
  }
  ixvm::pin::check_pin_bytes(&label, &pin_bytes, raw_bytes, digest, None)
}

/// Load and check the compiled package at `path`. A content-addressed file
/// name must match its contents ([`aiur::artifact::read`]); the digest is the
/// program's identity.
///
/// For any `IxVM::verify_claim` artifact (or any artifact declaring
/// `"ixcc.guess.*"` hint channels), leaving `verifier` and `aggregation`
/// artifacts untouched:
/// - if `IX_AIUR_PIN` is set (non-empty), authenticates the `.pin.json` bytes
///   against `IX_AIUR_PIN_DIGEST` (64-hex BLAKE3, failing closed if missing
///   unless `IX_AIUR_ALLOW_UNSIGNED_PIN=1` is set) and verifies the
///   `ixcc-aiur-pin/1` JSON pin against the raw artifact bytes and digest;
/// - if the program declares `"ixcc.guess.*"` channels and `IX_AIUR_ADVICE` is
///   set (non-empty), attaches the pre-guess advice artifact via
///   [`system::Program::with_advice_path`].
pub fn load_program(path: &std::path::Path) -> Result<system::Program, String> {
  let pin = optional_nonempty_env("IX_AIUR_PIN")?;
  let pin_digest = optional_nonempty_env("IX_AIUR_PIN_DIGEST")?;
  let allow_unsigned =
    if pin.is_some() { allow_unsigned_pin_env()? } else { false };
  let advice = optional_nonempty_env("IX_AIUR_ADVICE")?;
  load_program_with_env_values(
    path,
    pin.as_deref(),
    pin_digest.as_deref(),
    allow_unsigned,
    advice.as_deref(),
  )
}

fn load_program_with_env_values(
  path: &std::path::Path,
  pin_env: Option<&str>,
  pin_digest_env: Option<&str>,
  allow_unsigned_pin: bool,
  advice_env: Option<&str>,
) -> Result<system::Program, String> {
  let (raw_bytes, digest) = aiur::artifact::read(path)?;
  let package = aiur::artifact::Package::decode(&raw_bytes)?;
  let (program, trace) = package.traced()?;
  let enforce =
    std::env::var_os("IX_AIUR_CIRCUIT_VERDICT").is_some_and(|v| v == "1");
  let program =
    system::Program::new_with_checks(program, trace, digest, enforce)?;
  let guess_channels =
    aiur::library::ixcc::collect_guess_channels(program.checked())?;
  let is_ixvm = ixvm::resolve_entry(program.checked()).is_ok()
    || !guess_channels.is_empty();
  let mut program = program;
  if is_ixvm {
    if let Some(count) = program.deferred_checks() {
      eprintln!(
        "circuit verdict: {count} deferred assertions enforced in execution"
      );
    }
    match (pin_env, pin_digest_env) {
      (None, Some(_)) => {
        return Err("IX_AIUR_PIN_DIGEST requires IX_AIUR_PIN".into());
      },
      (Some(pin), pin_digest) => {
        let report = check_authenticated_pin(
          std::path::Path::new(pin),
          &raw_bytes,
          digest,
          pin_digest,
          allow_unsigned_pin,
        )?;
        program = program.with_row_cap(report.row_cap)?;
      },
      (None, None) => {},
    }
  }
  drop(raw_bytes);
  if guess_channels.is_empty() {
    return Ok(program);
  }
  if let Some(adv) = advice_env {
    let attached = program.with_advice_path(std::path::Path::new(adv))?;
    eprintln!(
      "[ix-prover] attached IX_AIUR_ADVICE={adv} ({} ixcc.guess.* channel(s))",
      guess_channels.len()
    );
    return Ok(attached);
  }
  Ok(program)
}

/// Load and check the compiled package at `path`, optionally verifying an
/// `ixcc-aiur-pin/1` JSON pin (`pin_path`) authenticated against
/// `expected_pin_digest` (64-hex BLAKE3 of `.pin.json` bytes; fails closed if
/// `None` unless `IX_AIUR_ALLOW_UNSIGNED_PIN=1` is set) before decoding and
/// attaching a pre-guess `"ixcc.guess.*"` advice artifact (`advice_path`).
pub fn load_program_with_options(
  path: &std::path::Path,
  advice_path: Option<&std::path::Path>,
  pin_path: Option<&std::path::Path>,
  expected_pin_digest: Option<&str>,
) -> Result<system::Program, String> {
  load_program_with_pin_auth(
    path,
    advice_path,
    pin_path,
    expected_pin_digest,
    allow_unsigned_pin_env()?,
  )
}

fn load_program_with_pin_auth(
  path: &std::path::Path,
  advice_path: Option<&std::path::Path>,
  pin_path: Option<&std::path::Path>,
  expected_pin_digest: Option<&str>,
  allow_unsigned_pin: bool,
) -> Result<system::Program, String> {
  if pin_path.is_none() && expected_pin_digest.is_some() {
    return Err("expected_pin_digest requires pin_path".into());
  }
  let (raw_bytes, digest) = aiur::artifact::read(path)?;
  let row_cap = if let Some(pin) = pin_path {
    let report = check_authenticated_pin(
      pin,
      &raw_bytes,
      digest,
      expected_pin_digest,
      allow_unsigned_pin,
    )?;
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
/// aggregation, fixed-key aggregation, and (when enabled) compiled aggregation
/// (`aggregation-compiled`) with `aiur::trace::stark::compiled`.
pub(crate) fn register_compiled_traces() {
  ixvm::register_compiled_trace();
  #[cfg(feature = "compiled-trace")]
  {
    aiur::trace::stark::compiled::register(
      &formal_generated::cuda::aggregation::BUNDLE,
    );
    aiur::trace::stark::compiled::register(
      &formal_generated::cuda::aggregation_fixed::BUNDLE,
    );
  }
  #[cfg(all(feature = "compiled-trace", feature = "aggregation-compiled"))]
  aiur::trace::stark::compiled::register(
    &formal_generated::cuda::aggregation_compiled::BUNDLE,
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

#[cfg(test)]
mod tests {
  use super::*;
  use aiur::{
    artifact::{Digest, Package},
    bytecode::{
      Entry, Function, Instruction, Program as RawProgram, Type, VERSION,
    },
    trace::{
      Chip, ChipDepth, ColumnWrite, FunctionPlan, Polynomial, TraceArtifact,
    },
    value::IoType,
  };
  use multi_stark::p3_field::PrimeField64;
  use serde_json::json;

  fn synthetic_ixvm() -> (RawProgram, TraceArtifact) {
    let pair = Type::Tuple { items: vec![Type::Field; 2] };
    let words8 = Type::Tuple { items: vec![Type::Field; 8] };
    let bytes32 = Type::Tuple { items: vec![Type::Field; 32] };
    let code = vec![
      Instruction::Literal { dest: 8, value: 0 },
      Instruction::Literal { dest: 9, value: 2 },
      Instruction::Literal { dest: 10, value: 3 },
      Instruction::Hint {
        channel: ixvm::PARAMS_CLAIM_LEN_CHANNEL.into(),
        key_type: Type::Field,
        r#type: Type::Field,
        key: vec![8],
        dest: vec![11],
      },
      Instruction::Hint {
        channel: ixvm::PARAMS_COUNT_CHANNEL.into(),
        key_type: Type::Field,
        r#type: Type::Field,
        key: vec![9],
        dest: vec![12],
      },
      Instruction::Hint {
        channel: ixvm::PARAMS_KEY_CHANNEL.into(),
        key_type: pair.clone(),
        r#type: words8,
        key: vec![9, 8],
        dest: (13..21).collect(),
      },
      Instruction::Hint {
        channel: ixvm::PARAMS_SPAN_CHANNEL.into(),
        key_type: pair.clone(),
        r#type: pair.clone(),
        key: vec![9, 8],
        dest: vec![21, 22],
      },
      Instruction::Hint {
        channel: ixvm::PARAMS_TAGKEY_CHANNEL.into(),
        key_type: pair,
        r#type: bytes32,
        key: vec![10, 8],
        dest: (23..55).collect(),
      },
      Instruction::Ret { value: vec![] },
    ];
    let raw_prog = RawProgram {
      version: VERSION,
      modulus: Val::ORDER_U64,
      functions: vec![Function {
        name: ixvm::IXVM_ENTRY.into(),
        params: vec![Type::Field; 8],
        result: Type::Tuple { items: vec![] },
        registers: 55,
        code,
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: ixvm::IXVM_ENTRY.into(),
        function: 0,
        inputs: vec![IoType::Field; 8],
        output: Some(IoType::Tuple { items: vec![] }),
      }],
    };
    let trace = TraceArtifact {
      version: 3,
      modulus: Val::ORDER_U64,
      limbs: vec![],
      chips: vec![Chip {
        name: ixvm::IXVM_ENTRY.into(),
        width: 9,
        activation: 8,
        inputs: (0..8).collect(),
        output: vec![],
        constraints: vec![],
        sends: vec![],
        memory: vec![],
        depth: ChipDepth::default(),
      }],
      functions: vec![FunctionPlan {
        name: ixvm::IXVM_ENTRY.into(),
        chip: ixvm::IXVM_ENTRY.into(),
        witnesses: 8,
        inputs: (0..8).collect(),
        output: vec![],
        steps: vec![],
        writes: (0..8)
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
    (raw_prog, trace)
  }

  #[test]
  fn circuit_verdict_enforces_deferred_checks_on_the_execution_copy() {
    use multi_stark::p3_field::PrimeCharacteristicRing;
    let (mut raw, trace) = synthetic_ixvm();
    let f = &mut raw.functions[0];
    f.registers = 8;
    f.code = vec![
      Instruction::AssertEq {
        left: vec![0],
        right: vec![1],
        message: Some("deferred equality".into()),
        runtime_check: false,
      },
      Instruction::Ret { value: vec![] },
    ];
    let digest = Digest::of(
      &Package { program: raw.clone(), trace: Some(trace.clone()) }.encode(),
    );
    let normal =
      system::Program::new(raw.clone(), trace.clone(), digest).unwrap();
    let checked =
      system::Program::new_with_checks(raw, trace, digest, true).unwrap();
    assert_eq!(normal.identity(), checked.identity());
    assert_eq!(normal.deferred_checks(), None);
    assert_eq!(checked.deferred_checks(), Some(1));
    assert_eq!(checked.executor_name(), "interpreter");
    let mut args = vec![Val::ZERO; 8];
    checked.checked().execute(ixvm::IXVM_ENTRY, args.clone()).unwrap();
    args[1] = Val::ONE;
    normal.checked().execute(ixvm::IXVM_ENTRY, args.clone()).unwrap();
    let err = checked.checked().execute(ixvm::IXVM_ENTRY, args).err().unwrap();
    assert!(err.to_string().contains("deferred equality"), "{err}");
  }

  fn write_synthetic_certified_ixvm_and_pin(
    dir: &std::path::Path,
    row_cap: u64,
  ) -> (std::path::PathBuf, std::path::PathBuf, String) {
    let (raw_prog, trace) = synthetic_ixvm();
    let program_only =
      Package { program: raw_prog.clone(), trace: None }.encode();
    let program_digest = Digest::of(&program_only);
    let package_bytes =
      Package { program: raw_prog, trace: Some(trace) }.encode();
    let package_digest = Digest::of(&package_bytes);

    let ixa_path = dir.join(format!("{package_digest}.ixa"));
    let pin_path = dir.join(format!("{package_digest}.ixa.pin.json"));
    std::fs::write(&ixa_path, &package_bytes).unwrap();

    let pin_json = json!({
      "format": ixvm::pin::FORMAT,
      "entry": ixvm::IXVM_ENTRY,
      "package_blake3": package_digest.to_string(),
      "package_bytes": package_bytes.len() as u64,
      "program_blake3": program_digest.to_string(),
      "program_bytes": program_only.len() as u64,
      "certified_build": true,
      "certified_artifact": true,
      "params_entry": true,
      "const_fold": false,
      "inline_fuse": false,
      "fuel_erase_min": ixvm::pin::MIN_FUEL_ERASE_55,
      "row_cap": row_cap,
      "static_hfuel_ok": true,
      "inlined_fn_count": 1,
      "max_expand_depth": 4,
      "bind_slope": 1,
      "bind_slack": 1,
      "ptr_slope": 0,
      "ptr_slack": 0,
      "rom_depth": 0,
      "u32_d": 0,
      "root_address": ixvm::pin::canonical_ixvm_root_address().to_string(),
      "certified_bindings_allowlist_count": ixvm::pin::CANONICAL_IXVM_ALLOWLIST_COUNT,
      "certified_bindings_allowlist_blake3": ixvm::pin::canonical_ixvm_allowlist_blake3().to_string(),
      "vectorized": false,
      "vectorized_count": 0,
    });
    let pin_bytes = serde_json::to_vec_pretty(&pin_json).unwrap();
    let pin_digest = blake3::hash(&pin_bytes).to_hex().to_string();
    std::fs::write(&pin_path, &pin_bytes).unwrap();
    (ixa_path, pin_path, pin_digest)
  }

  #[test]
  fn load_program_and_options_reject_unsigned_or_mismatched_pin_digest() {
    let dir = std::env::temp_dir()
      .join(format!("ix-prover-pin-auth-test-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();

    let (ixa_path, pin_path, pin_digest) =
      write_synthetic_certified_ixvm_and_pin(&dir, 12345);
    let mut wrong_digest = pin_digest.clone();
    wrong_digest
      .replace_range(0..1, if pin_digest.starts_with('0') { "1" } else { "0" });
    let pin_str = pin_path.to_str().unwrap();

    // 1. Unsigned pin via `load_program_with_options` fails closed by default.
    let err = load_program_with_options(&ixa_path, None, Some(&pin_path), None)
      .err()
      .expect("unsigned pin must be rejected");
    assert!(err.contains("unsigned .pin.json"), "{err}");

    // 2. Digest mismatch fails closed.
    let err = load_program_with_options(
      &ixa_path,
      None,
      Some(&pin_path),
      Some(&wrong_digest),
    )
    .err()
    .expect("mismatched pin digest must be rejected");
    assert!(err.contains("does not match expected pin digest"), "{err}");

    // 3. Invalid non-hex digest fails closed.
    let err = load_program_with_options(
      &ixa_path,
      None,
      Some(&pin_path),
      Some("not-a-digest"),
    )
    .err()
    .expect("malformed pin digest must be rejected");
    assert!(err.contains("invalid pin digest"), "{err}");

    // 4. `expected_pin_digest` without `pin_path` fails closed.
    let err =
      load_program_with_options(&ixa_path, None, None, Some(&pin_digest))
        .err()
        .expect("pin digest without pin path must be rejected");
    assert!(err.contains("expected_pin_digest requires pin_path"), "{err}");

    // 5. Authenticated pin digest succeeds and attaches `row_cap`.
    let prog = load_program_with_options(
      &ixa_path,
      None,
      Some(&pin_path),
      Some(&pin_digest),
    )
    .expect("authenticated pin must succeed");
    assert_eq!(prog.row_cap(), Some(12345));

    // 6. Explicit dev opt-in (`allow_unsigned_pin = true`) succeeds and attaches `row_cap`.
    let prog_dev =
      load_program_with_pin_auth(&ixa_path, None, Some(&pin_path), None, true)
        .expect("dev opt-in unsigned pin must succeed");
    assert_eq!(prog_dev.row_cap(), Some(12345));

    // 7. `load_program` env path: IX_AIUR_PIN without IX_AIUR_PIN_DIGEST fails closed.
    let err =
      load_program_with_env_values(&ixa_path, Some(pin_str), None, false, None)
        .err()
        .expect("IX_AIUR_PIN without IX_AIUR_PIN_DIGEST must fail closed");
    assert!(err.contains("unsigned .pin.json"), "{err}");

    // 8. `load_program` env path: IX_AIUR_PIN_DIGEST without IX_AIUR_PIN fails closed.
    let err = load_program_with_env_values(
      &ixa_path,
      None,
      Some(&pin_digest),
      false,
      None,
    )
    .err()
    .expect("IX_AIUR_PIN_DIGEST without IX_AIUR_PIN must fail closed");
    assert!(err.contains("IX_AIUR_PIN_DIGEST requires IX_AIUR_PIN"), "{err}");

    // 9. `load_program` env path: wrong IX_AIUR_PIN_DIGEST fails closed.
    let err = load_program_with_env_values(
      &ixa_path,
      Some(pin_str),
      Some(&wrong_digest),
      false,
      None,
    )
    .err()
    .expect("mismatched IX_AIUR_PIN_DIGEST must fail closed");
    assert!(err.contains("does not match expected pin digest"), "{err}");

    // 10. `load_program` env path: valid IX_AIUR_PIN + IX_AIUR_PIN_DIGEST succeeds.
    let prog_env = load_program_with_env_values(
      &ixa_path,
      Some(pin_str),
      Some(&pin_digest),
      false,
      None,
    )
    .expect("authenticated IX_AIUR_PIN + IX_AIUR_PIN_DIGEST must succeed");
    assert_eq!(prog_env.row_cap(), Some(12345));

    // 11. `load_program` env path: IX_AIUR_PIN + IX_AIUR_ALLOW_UNSIGNED_PIN=1 succeeds.
    let prog_env_dev =
      load_program_with_env_values(&ixa_path, Some(pin_str), None, true, None)
        .expect("IX_AIUR_PIN with IX_AIUR_ALLOW_UNSIGNED_PIN=1 must succeed");
    assert_eq!(prog_env_dev.row_cap(), Some(12345));

    let _ = std::fs::remove_dir_all(&dir);
  }
}
