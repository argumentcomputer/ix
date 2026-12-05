//! Protocol `v7` and `v7-zk` (128-bit Post-Quantum QROM-Q1) CPU STARK backends
//! for Aiur programs.
//!
//! Shares circuit lowering, vectorized ROM, fixed-table setup, and parallel
//! witness generation with [`super::Backend`], targeting:
//! - [`GoldilocksBlake2b512V7Config`] (`Goldilocks^5 = Fp[X]/(X^5 - 3)`,
//!   RFC 7693 `BLAKE2b-512` 64-byte digests & 16-byte `personal` domains,
//!   fixed-state chained-absorb / counter-mode-squeeze Fiat-Shamir transcript,
//!   mandatory `FriBatching::Tensor`, and Stage-1 out-of-domain pinning `z_0`).
//! - [`GoldilocksBlake2b512V7ZkConfig`] (the same PQ-128 protocol plus 2x
//!   odd-coset hiding PCS, 256-bit keyed `BLAKE2b-512` leaf salting, `W_R = 8`
//!   randomizer columns, telescoping half-stride quotient blinding, and
//!   standalone non-segmented ROM).
use super::*;
use multi_stark::{
  batch::ShardInput,
  config::ProofConfig,
  p3_adapter::domain_blake2b::Blake2bDomain,
  system::compute_vk_digest_v7,
  types::{
    ExtVal5, GoldilocksBlake2b512V7Config, GoldilocksBlake2b512V7ZkConfig,
    V7_EP1_COMMIT_PARAMS, V7_EP1_FRI_PARAMS, V7_INNER_COMMIT_PARAMS,
    V7_INNER_FRI_PARAMS,
  },
};
use stark_key::security::{
  DIGEST_BYTES_BLAKE2B512, EXTENSION_DEGREE_V7, PROTOCOL_VERSION_V7,
  ShapeLimits, check_v7_pq_128,
};

pub type V7BatchProof =
  multi_stark::batch::BatchProof<GoldilocksBlake2b512V7Config>;
pub type V7ZkBatchProof =
  multi_stark::batch::BatchProof<GoldilocksBlake2b512V7ZkConfig>;

/// Protocol `v7` / `v7-zk` FRI and commitment parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct V7Parameters {
  pub log_blowup: usize,
  pub num_queries: usize,
  pub commit_proof_of_work_bits: usize,
  pub query_proof_of_work_bits: usize,
  pub max_log_arity: usize,
  pub log_final_poly_len: usize,
}

impl V7Parameters {
  /// Canonical Protocol `v7` inner-layer parameters (IxVM, Recursion,
  /// Aggregation): `(lb=3, q=174, cpow=0, qpow=28, max_log_arity=1, lfp=0)`.
  /// Clears 128-bit QROM-Q1 even at conservative CMS19 constants (`C1=32, C2=128`).
  pub const INNER_DEFAULT: Self = Self {
    log_blowup: V7_INNER_COMMIT_PARAMS.log_blowup,
    num_queries: V7_INNER_FRI_PARAMS.num_queries,
    commit_proof_of_work_bits: V7_INNER_FRI_PARAMS.commit_proof_of_work_bits,
    query_proof_of_work_bits: V7_INNER_FRI_PARAMS.query_proof_of_work_bits,
    max_log_arity: V7_INNER_FRI_PARAMS.max_log_arity,
    log_final_poly_len: V7_INNER_FRI_PARAMS.log_final_poly_len,
  };

  /// Canonical Protocol `v7` / `v7-zk` Endpoint 1 parameters:
  /// `(lb=4, q=130, cpow=0, qpow=28, max_log_arity=3, lfp=8)`.
  /// Clears 128-bit QROM-Q1 even at conservative CMS19 constants (`C1=32, C2=128`).
  pub const EP1_DEFAULT: Self = Self {
    log_blowup: V7_EP1_COMMIT_PARAMS.log_blowup,
    num_queries: V7_EP1_FRI_PARAMS.num_queries,
    commit_proof_of_work_bits: V7_EP1_FRI_PARAMS.commit_proof_of_work_bits,
    query_proof_of_work_bits: V7_EP1_FRI_PARAMS.query_proof_of_work_bits,
    max_log_arity: V7_EP1_FRI_PARAMS.max_log_arity,
    log_final_poly_len: V7_EP1_FRI_PARAMS.log_final_poly_len,
  };

  pub const fn commitment(self) -> CommitmentParameters {
    CommitmentParameters { log_blowup: self.log_blowup, cap_height: 0 }
  }

  pub const fn fri(self) -> FriParameters {
    FriParameters {
      log_final_poly_len: self.log_final_poly_len,
      max_log_arity: self.max_log_arity,
      num_queries: self.num_queries,
      commit_proof_of_work_bits: self.commit_proof_of_work_bits,
      query_proof_of_work_bits: self.query_proof_of_work_bits,
    }
  }

  /// Maximum FRI shape admitted by Protocol `v7` / `v7-zk` presets:
  /// folding arity up to 8 (`max_log_arity <= 3`, covering both `INNER_DEFAULT`
  /// binary folding and `EP1_DEFAULT` 8-ary folding) and a final polynomial of
  /// at most `2^8` coefficients (`log_final_poly_len <= 8`).
  pub const MAX_SHAPE_LIMITS: ShapeLimits =
    ShapeLimits { max_log_arity: 3, max_log_final_poly_len: 8 };

  /// Verify that these parameters clear the 128-bit QROM-Q1 PQ security floor
  /// under explicit [`ShapeLimits`].
  pub fn check_with_shape(self, shape: ShapeLimits) -> Result<(), String> {
    check_v7_pq_128(
      EXTENSION_DEGREE_V7,
      PROTOCOL_VERSION_V7,
      DIGEST_BYTES_BLAKE2B512,
      true,
      &self.commitment(),
      &self.fri(),
      shape,
    )
  }

  /// Verify that these parameters clear the 128-bit QROM-Q1 PQ security floor
  /// under [`Self::MAX_SHAPE_LIMITS`].
  pub fn check(self) -> Result<(), String> {
    self.check_with_shape(Self::MAX_SHAPE_LIMITS)
  }
}

impl Default for V7Parameters {
  fn default() -> Self {
    Self::INNER_DEFAULT
  }
}

/// CPU Protocol `v7` (128-bit QROM-Q1, `Goldilocks^5` + `BLAKE2b-512` +
/// Stage-1 pinning) backend for an Aiur [`TracePlan`].
pub struct V7Backend<'p, 'a, B: WitnessField = PrimeField> {
  plan: Shared<'p, TracePlan<'a, B>>,
  system: System<GoldilocksBlake2b512V7Config>,
  key: ProverKey<GoldilocksBlake2b512V7Config>,
  tables: Vec<tables::FixedTable>,
  rom: rom::Rom,
  lookup_plans: Vec<witness::LookupPlan>,
  member_lookup_plans: Vec<witness::MemberLookupPlan>,
  circuit_chips: Vec<Vec<usize>>,
  circuit_lanes: Vec<usize>,
  members: Vec<Vec<usize>>,
  placements: Vec<grouping::Placement>,
  parameters: V7Parameters,
}

impl<'p, 'a, B: WitnessField> V7Backend<'p, 'a, B> {
  /// Build a CPU Protocol `v7` backend enforcing the 128-bit QROM-Q1 floor.
  pub fn new(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, true)
  }

  /// Build a CPU Protocol `v7` backend without enforcing the 128-bit PQ floor
  /// (for unit tests with small query counts / PoW). Never use in production.
  #[doc(hidden)]
  pub fn new_below_floor(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, false)
  }

  fn build(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
    floor: bool,
  ) -> Result<Self, String> {
    if floor {
      parameters.check()?;
    } else if !stark_key::security::LOG_BLOWUP_RANGE
      .contains(&parameters.log_blowup)
      || parameters.num_queries == 0
    {
      return Err(
        "expected log_blowup in 1..=4 and positive num_queries".into(),
      );
    }
    let plan: Shared<'p, TracePlan<'a, B>> = plan.into();
    if plan.program.field.modulus() != Val::ORDER_U64 {
      return Err(
        "multi-stark v7 adapter requires the Goldilocks field".into(),
      );
    }

    let rom = rom::Rom::new(&plan, RomLayout::Vectorized);
    let mut inputs = vec![];
    let mut names = vec![];
    let placements = grouping::build(&plan, &rom, &mut inputs, &mut names)?;
    let function_circuits = inputs.len();
    let min_height = if parameters.log_final_poly_len > 0 {
      1usize << (parameters.log_final_poly_len + 1)
    } else {
      1
    };
    let tables = tables::fixed_tables(
      &plan,
      &mut inputs,
      &mut names,
      parameters.log_blowup,
      true,
      min_height,
      false,
    )?;
    rom.append_circuits(&mut inputs, &mut names, false)?;

    let blowup = 1usize << parameters.log_blowup;
    let ext_degree = EXTENSION_DEGREE_V7;
    let config = GoldilocksBlake2b512V7Config::new(
      parameters.commitment(),
      parameters.fri(),
    );
    let (mut system, key) = System::new(config, inputs);
    for circuit in &mut system.circuits {
      lookup_groups::retune_with_zk(circuit, blowup, ext_degree, false);
    }
    system.vk_digest_64 = compute_vk_digest_v7::<Val, ExtVal5>(
      &system.circuits,
      Blake2bDomain::V7VerifyingKey,
    );

    let lookup_plans = system
      .circuits
      .iter()
      .map(|circuit| witness::LookupPlan::compile(&circuit.graph))
      .collect::<Result<_, _>>()?;
    let member_lookup_plans =
      witness::compile_member_lookup_plans(&placements, &system.circuits)?;
    let mut circuit_chips = vec![vec![]; function_circuits];
    let mut circuit_lanes = vec![1usize; function_circuits];
    for (chip, placement) in placements.iter().enumerate() {
      circuit_chips[placement.circuit].push(chip);
      circuit_lanes[placement.circuit] = placement.lanes;
    }
    let mut members = vec![vec![]; function_circuits];
    for (function, &chip) in plan.members.iter().enumerate() {
      members[placements[chip].circuit].push(function);
    }

    Ok(Self {
      plan,
      system,
      key,
      tables,
      rom,
      lookup_plans,
      member_lookup_plans,
      circuit_chips,
      circuit_lanes,
      members,
      placements,
      parameters,
    })
  }

  fn witness_view(&self) -> witness::WitnessView<'_, '_, B> {
    witness::WitnessView {
      plan: &self.plan,
      circuits: &self.system.circuits,
      tables: &self.tables,
      rom: &self.rom,
      lookup_plans: &self.lookup_plans,
      member_lookup_plans: &self.member_lookup_plans,
      circuit_chips: &self.circuit_chips,
      circuit_lanes: &self.circuit_lanes,
      members: &self.members,
      placements: &self.placements,
    }
  }

  pub const fn parameters(&self) -> V7Parameters {
    self.parameters
  }

  pub const fn system(&self) -> &System<GoldilocksBlake2b512V7Config> {
    &self.system
  }

  /// 64-byte (`BLAKE2b-512`) verifying-key digest bound in every Protocol `v7`
  /// transcript.
  pub const fn vk_digest_64(&self) -> [u8; 64] {
    self.system.vk_digest_64
  }

  pub fn claim(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
  ) -> Result<Vec<Val>, String> {
    build_claim(&self.plan, entry, args, output)
  }

  /// Generate a full witness for a single execution record.
  pub fn generate(
    &self,
    record: &Execution<B>,
    entry: &str,
    args: &[B::Element],
  ) -> Result<SystemWitness<Val>, String> {
    let min_height = if self.parameters.log_final_poly_len > 0 {
      1usize << (self.parameters.log_final_poly_len + 1)
    } else {
      1
    };
    self.witness_view().generate_with_min_active_height::<true>(
      record,
      Some((entry, args)),
      min_height,
    )
  }

  /// Prove a single-shard Protocol `v7` execution with Stage-1 pinning.
  pub fn prove(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    witness: SystemWitness<Val>,
  ) -> Result<V7BatchProof, String> {
    let claim = self.claim(entry, args, output)?;
    let stage1 = self.system.prove_stage_1(witness);
    self
      .system
      .prove_one_shard(&self.key, &[claim.as_slice()], stage1)
      .map_err(|err| format!("v7 prove failed: {err:?}"))
  }

  /// Verify a single-shard Protocol `v7` pinned proof.
  pub fn verify(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    proof: &V7BatchProof,
  ) -> Result<(), String> {
    let claim = self.claim(entry, args, output)?;
    self
      .system
      .verify_one_shard(&[claim.as_slice()], proof)
      .map_err(|err| format!("v7 verify failed: {err:?}"))
  }

  /// Prove a multi-shard Protocol `v7` pinned batch (`shards`: `(claims, witness)`).
  pub fn prove_batch(
    &self,
    shards: Vec<(Vec<Vec<Val>>, SystemWitness<Val>)>,
  ) -> V7BatchProof {
    let inputs: Vec<ShardInput<GoldilocksBlake2b512V7Config>> = shards
      .into_iter()
      .map(|(claims, witness)| ShardInput { claims, witness })
      .collect();
    self.system.prove_batch(&self.key, inputs, vec![])
  }

  /// Verify a multi-shard Protocol `v7` pinned batch proof.
  pub fn verify_batch(&self, proof: &V7BatchProof) -> Result<(), String> {
    self
      .system
      .verify_batch(proof)
      .map_err(|err| format!("v7 batch verify failed: {err:?}"))
  }
}

/// CPU Protocol `v7-zk` (zero-knowledge 128-bit QROM-Q1, `Goldilocks^5` +
/// 256-bit salted `BLAKE2b-512` + `W_R = 8` randomizer + Stage-1 pinning)
/// backend for an Aiur [`TracePlan`].
pub struct V7ZkBackend<'p, 'a, B: WitnessField = PrimeField> {
  plan: Shared<'p, TracePlan<'a, B>>,
  system: System<GoldilocksBlake2b512V7ZkConfig>,
  key: ProverKey<GoldilocksBlake2b512V7ZkConfig>,
  tables: Vec<tables::FixedTable>,
  rom: rom::Rom,
  lookup_plans: Vec<witness::LookupPlan>,
  member_lookup_plans: Vec<witness::MemberLookupPlan>,
  circuit_chips: Vec<Vec<usize>>,
  circuit_lanes: Vec<usize>,
  members: Vec<Vec<usize>>,
  placements: Vec<grouping::Placement>,
  parameters: V7Parameters,
}

impl<'p, 'a, B: WitnessField> V7ZkBackend<'p, 'a, B> {
  /// Build a CPU Protocol `v7-zk` backend enforcing the 128-bit QROM-Q1 floor.
  pub fn new(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, true)
  }

  /// Build a CPU Protocol `v7-zk` backend without enforcing the 128-bit PQ floor
  /// (for unit tests with small query counts / PoW). Never use in production.
  #[doc(hidden)]
  pub fn new_below_floor(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::build(plan, parameters, false)
  }

  fn build(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    parameters: V7Parameters,
    floor: bool,
  ) -> Result<Self, String> {
    if floor {
      parameters.check()?;
    } else if !stark_key::security::LOG_BLOWUP_RANGE
      .contains(&parameters.log_blowup)
      || parameters.num_queries == 0
    {
      return Err(
        "expected log_blowup in 1..=4 and positive num_queries".into(),
      );
    }
    let plan: Shared<'p, TracePlan<'a, B>> = plan.into();
    if plan.program.field.modulus() != Val::ORDER_U64 {
      return Err(
        "multi-stark v7-zk adapter requires the Goldilocks field".into(),
      );
    }
    let ext_degree = EXTENSION_DEGREE_V7;
    let min_log_deg = stark_key::security::min_zk_log_degree_for_arity(
      parameters.num_queries,
      ext_degree,
      parameters.max_log_arity,
    )
    .max(if parameters.log_final_poly_len > 0 {
      parameters.log_final_poly_len + 1
    } else {
      0
    });
    let min_height = 1usize << min_log_deg;

    let rom = rom::Rom::new(&plan, RomLayout::Vectorized);
    let mut inputs = vec![];
    let mut names = vec![];
    let placements = grouping::build(&plan, &rom, &mut inputs, &mut names)?;
    let function_circuits = inputs.len();
    let tables = tables::fixed_tables(
      &plan,
      &mut inputs,
      &mut names,
      parameters.log_blowup,
      true,
      min_height,
      true,
    )?;
    rom.append_circuits(&mut inputs, &mut names, false)?;

    let blowup = 1usize << parameters.log_blowup;
    let config = GoldilocksBlake2b512V7ZkConfig::new(
      parameters.commitment(),
      parameters.fri(),
    );
    let (mut system, key) = System::new(config, inputs);
    for circuit in &mut system.circuits {
      lookup_groups::retune_with_zk(circuit, blowup, ext_degree, true);
    }
    system.vk_digest_64 = compute_vk_digest_v7::<Val, ExtVal5>(
      &system.circuits,
      Blake2bDomain::V7ZkVerifyingKey,
    );

    let lookup_plans = system
      .circuits
      .iter()
      .map(|circuit| witness::LookupPlan::compile(&circuit.graph))
      .collect::<Result<_, _>>()?;
    let member_lookup_plans =
      witness::compile_member_lookup_plans(&placements, &system.circuits)?;
    let mut circuit_chips = vec![vec![]; function_circuits];
    let mut circuit_lanes = vec![1usize; function_circuits];
    for (chip, placement) in placements.iter().enumerate() {
      circuit_chips[placement.circuit].push(chip);
      circuit_lanes[placement.circuit] = placement.lanes;
    }
    let mut members = vec![vec![]; function_circuits];
    for (function, &chip) in plan.members.iter().enumerate() {
      members[placements[chip].circuit].push(function);
    }

    Ok(Self {
      plan,
      system,
      key,
      tables,
      rom,
      lookup_plans,
      member_lookup_plans,
      circuit_chips,
      circuit_lanes,
      members,
      placements,
      parameters,
    })
  }

  fn witness_view(&self) -> witness::WitnessView<'_, '_, B> {
    witness::WitnessView {
      plan: &self.plan,
      circuits: &self.system.circuits,
      tables: &self.tables,
      rom: &self.rom,
      lookup_plans: &self.lookup_plans,
      member_lookup_plans: &self.member_lookup_plans,
      circuit_chips: &self.circuit_chips,
      circuit_lanes: &self.circuit_lanes,
      members: &self.members,
      placements: &self.placements,
    }
  }

  pub const fn parameters(&self) -> V7Parameters {
    self.parameters
  }

  pub const fn system(&self) -> &System<GoldilocksBlake2b512V7ZkConfig> {
    &self.system
  }

  pub const fn vk_digest_64(&self) -> [u8; 64] {
    self.system.vk_digest_64
  }

  pub fn min_log_degree(&self) -> usize {
    self.system.config.min_log_degree()
  }

  pub fn claim(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
  ) -> Result<Vec<Val>, String> {
    build_claim(&self.plan, entry, args, output)
  }

  pub fn generate(
    &self,
    record: &Execution<B>,
    entry: &str,
    args: &[B::Element],
  ) -> Result<SystemWitness<Val>, String> {
    let min_log_deg =
      self.min_log_degree().max(if self.parameters.log_final_poly_len > 0 {
        self.parameters.log_final_poly_len + 1
      } else {
        0
      });
    let min_height = 1usize << min_log_deg;
    self.witness_view().generate_with_min_active_height::<true>(
      record,
      Some((entry, args)),
      min_height,
    )
  }

  pub fn prove(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    witness: SystemWitness<Val>,
  ) -> Result<V7ZkBatchProof, String> {
    let claim = self.claim(entry, args, output)?;
    let stage1 = self.system.prove_stage_1(witness);
    self
      .system
      .prove_one_shard(&self.key, &[claim.as_slice()], stage1)
      .map_err(|err| format!("v7-zk prove failed: {err:?}"))
  }

  pub fn verify(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    proof: &V7ZkBatchProof,
  ) -> Result<(), String> {
    let claim = self.claim(entry, args, output)?;
    self
      .system
      .verify_one_shard(&[claim.as_slice()], proof)
      .map_err(|err| format!("v7-zk verify failed: {err:?}"))
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::trace::TracePlan;
  use crate::trace::stark::tests::fixture;

  #[test]
  fn v7_default_parameters_clear_128bit_pq_floor() {
    V7Parameters::INNER_DEFAULT.check().unwrap();
    V7Parameters::EP1_DEFAULT.check().unwrap();
    let weak = V7Parameters {
      log_blowup: 2,
      num_queries: 128,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 20,
      max_log_arity: 1,
      log_final_poly_len: 0,
    };
    assert!(weak.check().is_err());
    // Out-of-bounds FRI shapes must be rejected rather than accepted vacuously.
    let bad_arity =
      V7Parameters { max_log_arity: 4, ..V7Parameters::EP1_DEFAULT };
    assert!(bad_arity.check().is_err());
    let zero_arity =
      V7Parameters { max_log_arity: 0, ..V7Parameters::INNER_DEFAULT };
    assert!(zero_arity.check().is_err());
    let bad_final_poly =
      V7Parameters { log_final_poly_len: 9, ..V7Parameters::EP1_DEFAULT };
    assert!(bad_final_poly.check().is_err());
    // Binary shape limit rejects 8-ary EP1 parameters.
    assert!(
      V7Parameters::EP1_DEFAULT.check_with_shape(ShapeLimits::BINARY).is_err()
    );
  }

  #[test]
  fn v7_and_v7_zk_prove_and_verify_aiur_program_on_cpu() {
    let (program, artifact) = fixture();
    let plan =
      TracePlan::new(&program, crate::trace::tests::activate(artifact))
        .expect("trace plan");
    let record = program.execute("root", vec![3]).expect("execute");

    // 1. Protocol v7 (binary inner style, Stage-1 pinned)
    let params = V7Parameters {
      log_blowup: 3,
      num_queries: 16,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 8,
      max_log_arity: 1,
      log_final_poly_len: 0,
    };
    let backend =
      V7Backend::new_below_floor(&plan, params).expect("v7 backend");
    assert_ne!(backend.vk_digest_64(), [0u8; 64]);
    let w = backend.generate(&record, "root", &[3]).expect("witness");
    let proof = backend.prove("root", &[3], &[9], w).expect("v7 prove");
    backend.verify("root", &[3], &[9], &proof).expect("v7 verify");
    // Wrong output claim must fail verification.
    assert!(backend.verify("root", &[3], &[8], &proof).is_err());

    // 2. Protocol v7-zk (8-ary EP1 style, 256-bit salted BLAKE2b-512, W_R = 8)
    let params_zk = V7Parameters {
      log_blowup: 4,
      num_queries: 16,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 8,
      max_log_arity: 3,
      log_final_poly_len: 2,
    };
    let zk =
      V7ZkBackend::new_below_floor(&plan, params_zk).expect("v7-zk backend");
    assert_ne!(zk.vk_digest_64(), [0u8; 64]);
    assert_ne!(zk.vk_digest_64(), backend.vk_digest_64());
    let w_zk = zk.generate(&record, "root", &[3]).expect("zk witness");
    let proof_zk = zk.prove("root", &[3], &[9], w_zk).expect("v7-zk prove");
    zk.verify("root", &[3], &[9], &proof_zk).expect("v7-zk verify");
    assert!(zk.verify("root", &[3], &[8], &proof_zk).is_err());
  }
}
