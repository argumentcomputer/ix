//! A statement-bound Goldilocks verifier executed and proved over BN254.
//!
//! The compiler artifact and setup capacities are release inputs. Root keys
//! and claims enter the public statement as authenticated data, while trace
//! heights vary per execution beneath the same public capacity.
use super::{
  AiurCurve, AiurField, Bn254,
  kzg::{Backend, Compiler, MAX_TOTAL_ROWS, VerifyingKey},
};
use crate::{
  kzg::setup::SetupConfig,
  kzg::{CurveScalar, KzgConfig, curve::Bn254 as Bn254Curve},
};
use aiur::{
  Execution,
  artifact::WidePackage,
  budget::{RecordPool, RecordReservation},
  bytecode::CheckedProgram,
  trace::{TracePlan, stark::planning},
};
use multi_stark::{
  lookup::{logup_max_degree, stage2_width},
  system::extension_params,
};
use multi_stark::{
  p3_field::{PrimeCharacteristicRing, PrimeField64},
  types::Val,
};
use serde::{Deserialize, Serialize};
use stark_verifier::compress_wrap::{
  self as wrap, Input, Layout, STATEMENT_BYTES, Statement,
};
use std::{sync::Arc, time::Instant};

pub const ENTRY: &str = "CompressGL::verify_root";
const DEVELOPMENT_SEED: &[u8] = b"ix/aiur-compress-gl/kzg/v1";

pub struct Wrapper<F: AiurField = Bn254> {
  program: Arc<CheckedProgram<F>>,
  plan: TracePlan<'static, F>,
  artifact_digest: [u8; 32],
}

pub struct Executed<'a, F: AiurField = Bn254> {
  input: &'a Input,
  record: Execution<F>,
  args: Vec<F::Element>,
  artifact_digest: [u8; 32],
  execution_seconds: f64,
}

impl<F: AiurField> Executed<'_, F> {
  pub const fn input(&self) -> &Input {
    self.input
  }
  pub const fn record(&self) -> &Execution<F> {
    &self.record
  }
  pub fn args(&self) -> &[F::Element] {
    &self.args
  }
}

#[derive(Clone, Debug, Serialize)]
pub struct CircuitSize {
  pub name: String,
  pub height: usize,
  pub main_width: usize,
  pub fixed_width: usize,
  /// Stage-two accumulator columns, distinct from concrete lookup tuples.
  pub lookup_width: usize,
  pub concrete_lookup_width: usize,
  pub quotient_degree: usize,
}

#[derive(Clone, Debug, Serialize)]
pub struct Profile {
  pub artifact_blake3: String,
  pub root_key_blake3: String,
  pub root_claims_blake3: String,
  pub instructions: u64,
  pub record: aiur::execute::RecordStorage,
  pub circuits: Vec<CircuitSize>,
  pub max_height: usize,
  pub total_rows: usize,
  pub main_cells: usize,
  pub fixed_cells: usize,
  /// Stage-two accumulator cells, excluding concrete lookup tuple payloads.
  pub lookup_cells: usize,
  pub stage2_accumulator_cells: usize,
  pub stage2_accumulator_bytes: usize,
  /// The tuple payload a fully materialized lookup witness would allocate.
  pub concrete_lookup_cells: usize,
  pub concrete_lookup_bytes: usize,
  pub main_fixed_lookup_bytes: usize,
  pub quotient_degree: usize,
  pub execution_seconds: f64,
  pub planning_seconds: f64,
  pub resident_bytes: u64,
  pub peak_resident_bytes: u64,
}

/// Public limits belong to the verifier key. Loading a shorter SRS prefix for
/// a smaller execution must not change these values or the setup identity.
#[derive(Clone, Copy, Debug, Serialize)]
pub struct Capacity {
  pub max_log_height: u8,
  pub quotient_degree: usize,
}

impl Capacity {
  pub fn height_for<C: AiurCurve>(self) -> Result<usize, String> {
    if self.max_log_height == 0
      || !self.quotient_degree.is_power_of_two()
      || u32::from(self.max_log_height) + self.quotient_degree.ilog2()
        > C::MAX_LOG_DOMAIN
    {
      return Err(format!("invalid {} trace/quotient capacity", C::NAME));
    }
    1usize
      .checked_shl(u32::from(self.max_log_height))
      .ok_or_else(|| "trace capacity overflow".into())
  }

  pub fn height(self) -> Result<usize, String> {
    self.height_for::<Bn254Curve>()
  }

  /// Load proving powers under the same setup identity for every Aiur stage
  /// over curve `C`. The loaded prefix affects memory use, while the public
  /// capacity stays fixed.
  pub fn config_for<C: AiurCurve>(
    self,
    setup: &SetupConfig,
    loaded_height: usize,
  ) -> Result<KzgConfig<C>, String> {
    let cap = self.height_for::<C>()?;
    if loaded_height < 2
      || !loaded_height.is_power_of_two()
      || loaded_height > cap
    {
      return Err("execution exceeds the admitted trace capacity".into());
    }
    let source =
      setup.for_stage::<C>(DEVELOPMENT_SEED, cap).map_err(|e| e.to_string())?;
    let srs = source.srs(loaded_height, false).map_err(|e| e.to_string())?;
    Ok(
      KzgConfig::<C>::with_max_trace_len(
        Arc::new(srs),
        cap,
        self.quotient_degree,
      )
      .with_streaming_lookups()
      .with_streaming_quotient(),
    )
  }

  /// Load proving powers under the same setup identity for every BN254 Aiur
  /// stage.
  pub fn config(
    self,
    setup: &SetupConfig,
    loaded_height: usize,
  ) -> Result<KzgConfig, String> {
    self.config_for::<Bn254Curve>(setup, loaded_height)
  }
}

pub struct Proven<C: AiurCurve = Bn254Curve> {
  pub key: Vec<u8>,
  pub proof: Vec<u8>,
  pub claim: Vec<CurveScalar<C>>,
  pub statement: [u8; STATEMENT_BYTES],
  pub profile: Profile,
  pub capacity: Capacity,
  pub setup: &'static str,
  pub setup_seconds: f64,
  pub trace_seconds: f64,
  pub proving_seconds: f64,
  pub verification_seconds: f64,
}

impl Wrapper<Bn254> {
  /// Authenticate bytes before parsing. A matching digest identifies trusted
  /// compiler output; structural validation alone cannot establish meaning.
  pub fn from_bytes(
    bytes: &[u8],
    expected_digest: &[u8; 32],
  ) -> Result<Self, String> {
    Self::from_bytes_for(bytes, expected_digest)
  }
}

impl<F: AiurField> Wrapper<F> {
  /// Authenticate bytes before parsing for curve field `F`.
  pub fn from_bytes_for(
    bytes: &[u8],
    expected_digest: &[u8; 32],
  ) -> Result<Self, String> {
    let artifact_digest = *blake3::hash(bytes).as_bytes();
    if &artifact_digest != expected_digest {
      return Err("CompressGL artifact differs from the trusted pin".into());
    }
    let package = WidePackage::decode(bytes)?;
    let trace =
      package.trace.ok_or("CompressGL needs a compiler trace artifact")?;
    let field = F::default();
    let mut program = package.program.check_with(field)?;
    program.track_depth(&trace)?;
    program.entry(ENTRY)?;
    let program = Arc::new(program);
    let plan = TracePlan::new(Arc::clone(&program), trace)?;
    if plan.public_claim(ENTRY, &[field.zero(); 16], &[])?.len() != 18 {
      return Err(
        "CompressGL entry must have 16 arguments and unit output".into(),
      );
    }
    Ok(Self { program, plan, artifact_digest })
  }

  pub const fn artifact_digest(&self) -> &[u8; 32] {
    &self.artifact_digest
  }
  pub const fn plan(&self) -> &TracePlan<'static, F> {
    &self.plan
  }

  pub fn claim(
    &self,
    statement: &Statement,
  ) -> Result<Vec<F::Element>, String> {
    self.plan.public_claim(ENTRY, &arguments::<F>(statement), &[])
  }

  /// Compile the release key with only the powers required by fixed tables.
  /// Execution-dependent trace heights do not enter this key.
  pub fn verifying_key(
    &self,
    setup: &SetupConfig,
    capacity: Capacity,
  ) -> Result<Vec<u8>, String> {
    let compiler = Compiler::new(&self.plan)?;
    let height = compiler
      .inputs()
      .iter()
      .filter_map(|input| input.preprocessed.as_ref())
      .map(|matrix| matrix.values.len() / matrix.width)
      .max()
      .unwrap_or(2)
      .max(2);
    Backend::new(&self.plan, capacity.config_for::<F::Curve>(setup, height)?)?
      .verifying_key()?
      .to_bytes()
  }

  pub fn execute<'a>(
    &self,
    input: &'a Input,
  ) -> Result<Executed<'a, F>, String> {
    self.execute_inner(input, None)
  }

  /// Limit resident interpreter storage, including temporary growth. Program
  /// artifacts, source advice and prover workspaces are separate allocations.
  pub fn execute_with_record_limit<'a>(
    &self,
    input: &'a Input,
    max_record_bytes: usize,
  ) -> Result<Executed<'a, F>, String> {
    if max_record_bytes == 0 {
      return Err("CompressGL record limit must be positive".into());
    }
    let pool = RecordPool::new(max_record_bytes, max_record_bytes);
    let reservation = pool
      .try_admit()
      .map_err(|error| error.to_string())?
      .ok_or("CompressGL record reservation unavailable")?;
    let execution = self.execute_inner(input, Some(&reservation))?;
    reservation.finish_execution();
    Ok(execution)
  }

  fn execute_inner<'a>(
    &self,
    input: &'a Input,
    reservation: Option<&RecordReservation>,
  ) -> Result<Executed<'a, F>, String> {
    let started = Instant::now();
    let advice = stark_verifier::advice(
      F::default(),
      input.key_bytes(),
      input.claims_bytes(),
      input.proof_bytes(),
    )?;
    let prepared =
      stark_verifier::prepare_compress_gl_advice(&self.program, &advice)?;
    let args = arguments::<F>(input.statement());
    let record = match reservation {
      Some(reservation) => {
        prepared.execute_reserved(ENTRY, args.clone(), reservation)
      },
      None => prepared.execute(ENTRY, args.clone()),
    }
    .map_err(|error| error.to_string())?;
    if !record.output.is_empty() {
      return Err("CompressGL returned non-unit output".into());
    }
    Ok(Executed {
      input,
      record,
      args,
      artifact_digest: self.artifact_digest,
      execution_seconds: started.elapsed().as_secs_f64(),
    })
  }

  fn check_execution(&self, execution: &Executed<'_, F>) -> Result<(), String> {
    if execution.artifact_digest != self.artifact_digest {
      return Err(
        "CompressGL execution belongs to another compiler artifact".into(),
      );
    }
    Ok(())
  }

  /// Exact padded trace cells without trace population. These figures exclude
  /// polynomial transforms, quotient workspaces, commitments and allocator slack.
  pub fn profile(
    &self,
    execution: &Executed<'_, F>,
  ) -> Result<Profile, String> {
    self.check_execution(execution)?;
    let started = Instant::now();
    let compiler = Compiler::new(&self.plan)?;
    let heights = compiler.row_counts(&execution.record)?;
    let params = extension_params::<KzgConfig<F::Curve>>();
    let mut circuits = Vec::with_capacity(heights.len());
    let (mut main_cells, mut fixed_cells, mut lookup_cells, mut total_rows) =
      (0usize, 0usize, 0usize, 0usize);
    let mut max_height = 2;
    let mut quotient_degree = 1;
    let mut concrete_lookup_cells = 0usize;
    for ((input, name), height) in
      compiler.inputs().iter().zip(compiler.names()).zip(heights)
    {
      let graph =
        input.compile_graph(&params).map_err(|e| format!("{name}: {e:?}"))?;
      let degree = graph
        .max_constraint_degree
        .max(logup_max_degree(&graph, input.lookup_group_size))
        as usize;
      let quotient = (degree.max(2) - 1)
        .checked_next_power_of_two()
        .ok_or("quotient degree overflow")?;
      let fixed_width =
        input.preprocessed.as_ref().map_or(0, |matrix| matrix.width);
      let lookup_width = stage2_width(
        input.lookups.len(),
        input.lookup_group_size,
        params.degree,
      );
      let concrete_lookup_width =
        graph.lookups.iter().map(|lookup| lookup.args.len() + 1).sum();
      add_cells(&mut main_cells, height, input.main_width)?;
      add_cells(&mut fixed_cells, height, fixed_width)?;
      add_cells(&mut lookup_cells, height, lookup_width)?;
      add_cells(&mut concrete_lookup_cells, height, concrete_lookup_width)?;
      total_rows =
        total_rows.checked_add(height).ok_or("row count overflow")?;
      max_height = max_height.max(height);
      quotient_degree = quotient_degree.max(quotient);
      circuits.push(CircuitSize {
        name: name.clone(),
        height,
        main_width: input.main_width,
        fixed_width,
        lookup_width,
        concrete_lookup_width,
        quotient_degree: quotient,
      });
    }
    let bytes = main_cells
      .checked_add(fixed_cells)
      .and_then(|n| n.checked_add(lookup_cells))
      .and_then(|n| n.checked_mul(size_of::<F::Element>()))
      .ok_or("trace byte count overflow")?;
    Ok(Profile {
      artifact_blake3: blake3::Hash::from_bytes(self.artifact_digest)
        .to_hex()
        .to_string(),
      root_key_blake3: blake3::Hash::from_bytes(
        execution.input.statement().key_digest,
      )
      .to_hex()
      .to_string(),
      root_claims_blake3: blake3::Hash::from_bytes(
        execution.input.statement().claims_digest,
      )
      .to_hex()
      .to_string(),
      instructions: execution.record.instructions,
      record: execution.record.storage_usage(),
      circuits,
      max_height,
      total_rows,
      main_cells,
      fixed_cells,
      lookup_cells,
      stage2_accumulator_cells: lookup_cells,
      stage2_accumulator_bytes: lookup_cells
        .checked_mul(size_of::<F::Element>())
        .ok_or("stage-two byte count overflow")?,
      concrete_lookup_cells,
      concrete_lookup_bytes: concrete_lookup_cells
        .checked_mul(size_of::<F::Element>())
        .ok_or("lookup tuple byte count overflow")?,
      main_fixed_lookup_bytes: bytes,
      quotient_degree,
      execution_seconds: execution.execution_seconds,
      planning_seconds: started.elapsed().as_secs_f64(),
      resident_bytes: planning::resident_memory(),
      peak_resident_bytes: planning::peak_resident_memory(),
    })
  }

  pub fn prove(
    &self,
    execution: &Executed<'_, F>,
    setup: &SetupConfig,
    capacity: Capacity,
  ) -> Result<Proven<F::Curve>, String> {
    self.prove_inner(execution, setup, capacity, None)
  }

  /// Reproduce the caller-pinned key before allocating execution traces.
  pub fn prove_with_expected_key(
    &self,
    execution: &Executed<'_, F>,
    setup: &SetupConfig,
    capacity: Capacity,
    expected_key_digest: &[u8; 32],
  ) -> Result<Proven<F::Curve>, String> {
    self.prove_inner(execution, setup, capacity, Some(expected_key_digest))
  }

  fn prove_inner(
    &self,
    execution: &Executed<'_, F>,
    setup: &SetupConfig,
    capacity: Capacity,
    expected_key_digest: Option<&[u8; 32]>,
  ) -> Result<Proven<F::Curve>, String> {
    let profile = self.profile(execution)?;
    if profile.max_height > capacity.height_for::<F::Curve>()?
      || profile.quotient_degree > capacity.quotient_degree
      || u64::try_from(profile.total_rows)
        .map_err(|_error| "row count overflow")?
        > MAX_TOTAL_ROWS
    {
      return Err("CompressGL trace exceeds the admitted capacity".into());
    }
    let started = Instant::now();
    let config = capacity.config_for::<F::Curve>(setup, profile.max_height)?;
    let backend = Backend::new(&self.plan, config)?;
    let portable = backend.verifying_key()?;
    let key = portable.to_bytes()?;
    if expected_key_digest
      .is_some_and(|expected| blake3::hash(&key).as_bytes() != expected)
    {
      return Err("CompressGL proving key differs from the trusted pin".into());
    }
    let setup_seconds = started.elapsed().as_secs_f64();
    let started = Instant::now();
    let witness =
      backend.generate(&execution.record, ENTRY, &execution.args)?;
    let trace_seconds = started.elapsed().as_secs_f64();
    let started = Instant::now();
    let proof = backend.prove(ENTRY, &execution.args, &[], witness)?;
    let proving_seconds = started.elapsed().as_secs_f64();
    let started = Instant::now();
    backend.verify(ENTRY, &execution.args, &[], &proof)?;
    let proof = portable.encode_proof(&proof)?;
    let claim = self.claim(execution.input.statement())?;
    VerifyingKey::<F::Curve>::from_bytes_for(
      &key,
      blake3::hash(&key).as_bytes(),
    )?
    .verify_bytes(&claim, &proof)?;
    Ok(Proven {
      key,
      proof,
      claim,
      statement: execution.input.statement().preimage(),
      profile,
      capacity,
      setup: setup.class().label(),
      setup_seconds,
      trace_seconds,
      proving_seconds,
      verification_seconds: started.elapsed().as_secs_f64(),
    })
  }
}

const WRAP_POLICY_DOMAIN: &[u8] = b"ix/compress-gl/wrap-predecessor/v1\0";

/// A fixed `CompressWrap` predecessor for CompressGL: one wrapper artifact and
/// key, proven at one normalized layout. CompressGL then verifies wrapper
/// proofs of a single shape instead of raw roots whose shape follows the
/// aggregated program.
///
/// CompressGL's statement names the wrapper key and the wrapper claim. That
/// claim is `prefix ++ root.arguments()`, so the root statement determines the
/// CompressGL statement through [`Self::statement_for`] without the wrapper.
/// The layout is enforced at admission; CompressGL itself accepts any shape.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WrapPolicy {
  pub artifact_blake3: String,
  pub key_blake3: String,
  pub layout_blake3: String,
  pub claim_prefix: [u64; 2],
}

impl WrapPolicy {
  pub fn new(wrapper: &wrap::Wrapper, layout: &Layout) -> Result<Self, String> {
    wrapper.validate_layout(layout)?;
    let claim = wrapper
      .claim_for(&Statement { key_digest: [0; 32], claims_digest: [0; 32] })?;
    let [call, callable, ..] = claim.as_slice() else {
      return Err("compression wrapper claim is too short".into());
    };
    Ok(Self {
      artifact_blake3: hex(wrapper.artifact_digest()),
      key_blake3: hex(wrapper.key_digest()),
      layout_blake3: hex(&layout.blake3()?),
      claim_prefix: [call.as_canonical_u64(), callable.as_canonical_u64()],
    })
  }

  pub fn digest(&self) -> Result<[u8; 32], String> {
    let mut hasher = blake3::Hasher::new();
    hasher.update(WRAP_POLICY_DOMAIN);
    hasher
      .update(&serde_json::to_vec(self).map_err(|error| error.to_string())?);
    Ok(*hasher.finalize().as_bytes())
  }

  /// The serialized wrapper claim a root statement must produce.
  pub fn claims_for(&self, root: &Statement) -> Vec<u8> {
    let claim = self
      .claim_prefix
      .into_iter()
      .chain(root.arguments())
      .map(Val::from_u64)
      .collect();
    stark_verifier::claims_bytes(&[claim])
  }

  /// The CompressGL statement for an authorized root statement.
  pub fn statement_for(&self, root: &Statement) -> Result<Statement, String> {
    Ok(Statement {
      key_digest: *blake3::Hash::from_hex(&self.key_blake3)
        .map_err(|error| error.to_string())?
        .as_bytes(),
      claims_digest: *blake3::hash(&self.claims_for(root)).as_bytes(),
    })
  }

  /// Accept a wrapper proof as CompressGL input only if it was produced by
  /// the pinned wrapper at the pinned layout for `root`, then verify it again
  /// as the generic STARK input CompressGL executes.
  pub fn admit(
    &self,
    wrapper: &wrap::Wrapper,
    layout: &Layout,
    root: &Statement,
    key: &[u8],
    claims: &[u8],
    proof: &[u8],
  ) -> Result<Input, String> {
    if self.artifact_blake3 != hex(wrapper.artifact_digest())
      || self.key_blake3 != hex(wrapper.key_digest())
      || key != wrapper.key_bytes()
    {
      return Err("wrapper differs from the CompressGL predecessor pin".into());
    }
    if self.layout_blake3 != hex(&layout.blake3()?) {
      return Err("wrapper layout differs from the CompressGL pin".into());
    }
    let expected = self.claims_for(root);
    if claims != expected
      || expected != stark_verifier::claims_bytes(&[wrapper.claim_for(root)?])
    {
      return Err("wrapper claim differs from the root statement".into());
    }
    wrapper.verify_normalized(root, proof, layout)?;
    let input =
      Input::from_bytes(key, *blake3::hash(key).as_bytes(), claims, proof)?;
    if input.statement() != &self.statement_for(root)? {
      return Err("wrapper input statement differs from its policy".into());
    }
    Ok(input)
  }
}

fn hex(digest: &[u8; 32]) -> String {
  blake3::Hash::from_bytes(*digest).to_hex().to_string()
}

fn arguments<F: AiurField>(statement: &Statement) -> Vec<F::Element> {
  let field = F::default();
  statement.arguments().into_iter().map(|word| field.from_u64(word)).collect()
}

fn add_cells(
  total: &mut usize,
  height: usize,
  width: usize,
) -> Result<(), String> {
  *total = height
    .checked_mul(width)
    .and_then(|n| total.checked_add(n))
    .ok_or("trace cell count overflow")?;
  Ok(())
}

#[cfg(test)]
mod tests {
  use super::*;
  use multi_stark::config::ProofConfig;
  #[test]
  fn setup_prefix_does_not_change_public_capacity_or_transcript() {
    let setup = SetupConfig::Development { cache_directory: None };
    let cap = Capacity { max_log_height: 6, quotient_degree: 8 };
    let a = cap.config(&setup, 16).unwrap();
    let b = cap.config(&setup, 64).unwrap();
    assert_eq!(a.transcript_seed(), b.transcript_seed());
    assert_eq!(
      a.pcs().verifier_params().to_bytes().unwrap(),
      b.pcs().verifier_params().to_bytes().unwrap()
    );
    assert!(cap.config(&setup, 128).is_err());
    assert!(
      Capacity { max_log_height: 27, quotient_degree: 4 }.height().is_err()
    );
  }
}
