//! Partitioned KZG commitment, proving and verification.
use super::{Result, storage};
#[cfg(test)]
use crate::kzg::Scalar;
use crate::{
  foreign::KzgCircuitExt,
  kzg::{
    KzgCommitment, KzgConfig,
    compact::FixedProofCodec,
    curve::{Bn254, KzgCurve},
    field::CurveScalar,
    pcs::KzgProverData,
  },
};
#[cfg(test)]
use multi_stark::plonkish::TraceShards;
use multi_stark::{
  config::ProofConfig,
  lookup::LookupValues,
  plonkish::MultiStarkCircuit,
  prover::{Proof, Stage1},
  system::{Circuit, ProverKey, System},
  traits::Pcs,
};
use p3_matrix::Matrix;
use std::{
  fs::{self, File},
  io::{BufReader, BufWriter, Write},
  path::Path,
  time::Instant,
};

/// Committed columns own their data, so the circuit and assignment can be
/// released before allocating lookup and quotient working sets.
pub(super) struct Committed<C: KzgCurve = Bn254> {
  system: System<KzgConfig<C>>,
  key: ProverKey<KzgConfig<C>>,
  stage: Stage1<KzgConfig<C>>,
}

pub(super) struct Proved<C: KzgCurve = Bn254> {
  pub system: System<KzgConfig<C>>,
  pub proof: Proof<KzgConfig<C>>,
  pub codec: FixedProofCodec<C>,
  pub bytes: Vec<u8>,
  pub verify_seconds: f64,
}

trait PartitionSource<C: KzgCurve>: Sync {
  fn compiled(&self) -> &MultiStarkCircuit<CurveScalar<C>>;
  fn trace(
    &self,
    index: usize,
  ) -> std::result::Result<
    p3_matrix::dense::RowMajorMatrix<CurveScalar<C>>,
    String,
  >;
}

#[cfg(test)]
impl<C: KzgCurve> PartitionSource<C> for &TraceShards<'_, CurveScalar<C>> {
  fn compiled(&self) -> &MultiStarkCircuit<CurveScalar<C>> {
    TraceShards::compiled(self)
  }

  fn trace(
    &self,
    index: usize,
  ) -> std::result::Result<
    p3_matrix::dense::RowMajorMatrix<CurveScalar<C>>,
    String,
  > {
    TraceShards::trace(self, index).map_err(|error| error.to_string())
  }
}

impl<C: KzgCurve> PartitionSource<C> for super::lowering::Lowered<C> {
  fn compiled(&self) -> &MultiStarkCircuit<CurveScalar<C>> {
    &self.compiled
  }

  fn trace(
    &self,
    index: usize,
  ) -> std::result::Result<
    p3_matrix::dense::RowMajorMatrix<CurveScalar<C>>,
    String,
  > {
    self
      .compiled
      .trace_shards(&self.assignment)
      .and_then(|shards| shards.trace(index))
      .map_err(|error| error.to_string())
  }
}

impl<C: KzgCurve> Committed<C> {
  /// Commit one partition at a time while taking ownership of `lowered`,
  /// dropping the compiled circuit and logical assignment immediately after
  /// the last partition's witness is materialized (before its KZG commit).
  #[tracing::instrument(level = "info", skip_all, name = "compression/prepare")]
  pub(super) fn prepare_owned(
    config: KzgConfig<C>,
    lowered: super::lowering::Lowered<C>,
    preprocessing: Option<&Path>,
    prefetch_bytes: usize,
  ) -> Result<Self> {
    let _ = lowered.compiled.trace_shards(&lowered.assignment)?;
    Self::prepare_source(config, lowered, preprocessing, prefetch_bytes)
  }

  /// Commit one partition at a time. A trusted preprocessing directory holds
  /// only fixed columns and circuit metadata; witness columns stay in memory
  /// unless disk spilling is configured.
  /// Prefetch overlaps the next witness with the current partition's commits
  /// only when that witness fits within the byte budget.
  #[cfg(test)]
  #[tracing::instrument(level = "info", skip_all, name = "compression/prepare")]
  pub(super) fn prepare(
    config: KzgConfig<C>,
    traces: &TraceShards<'_, CurveScalar<C>>,
    preprocessing: Option<&Path>,
    prefetch_bytes: usize,
  ) -> Result<Self> {
    Self::prepare_source(config, traces, preprocessing, prefetch_bytes)
  }

  fn prepare_source<S: PartitionSource<C>>(
    config: KzgConfig<C>,
    source: S,
    preprocessing: Option<&Path>,
    prefetch_bytes: usize,
  ) -> Result<Self> {
    let mut source = Some(source);
    let count = source.as_ref().unwrap().compiled().num_circuits();
    let dimensions = {
      let compiled = source.as_ref().unwrap().compiled();
      (0..count)
        .map(|i| compiled.trace_dimensions(i).ok_or("missing compiled trace"))
        .collect::<std::result::Result<Vec<_>, _>>()?
    };
    if let Some(directory) = preprocessing {
      fs::create_dir_all(directory)?;
    }
    let mut circuits = Vec::with_capacity(count);
    let mut fixed = Vec::with_capacity(count);
    let mut main = Vec::with_capacity(count);
    let parent = tracing::Span::current();
    let dispatch = tracing::dispatcher::get_default(Clone::clone);
    let generate_witness = |source: &S,
                            i: usize|
     -> std::result::Result<_, String> {
      let _span =
        tracing::info_span!(parent: &parent, "compression/trace", circuit = i)
          .entered();
      let started = Instant::now();
      let trace = source.trace(i)?;
      if (trace.height(), trace.width()) != dimensions[i] {
        return Err(
          "generated trace dimensions differ from the compiled circuit".into(),
        );
      }
      tracing::info!(
        circuit = i,
        seconds = started.elapsed().as_secs_f64(),
        "KZG witness generated"
      );
      Ok(trace)
    };
    let mut prefetched = None;
    for i in 0..count {
      // Without prefetch, generate fixed columns before the witness so their
      // full evaluation matrices never need to coexist in memory.
      let witness = if prefetch_bytes == 0 {
        None
      } else {
        Some(
          prefetched
            .take()
            .unwrap_or_else(|| generate_witness(source.as_ref().unwrap(), i))?,
        )
      };
      let is_last = i + 1 == count;
      let can_prefetch =
        dimensions.get(i + 1).is_some_and(|&(height, width)| {
          height
            .checked_mul(width)
            .and_then(|values| values.checked_mul(size_of::<CurveScalar<C>>()))
            .is_some_and(|bytes| bytes <= prefetch_bytes)
        });
      if can_prefetch {
        let src = source.as_ref().unwrap();
        let prepare = || -> Result<()> {
          let started = Instant::now();
          let (circuit, data) =
            tracing::info_span!(parent: &parent, "compression/fixed", circuit = i)
              .in_scope(|| {
                fixed_partition(&config, src.compiled(), i, preprocessing)
              })?;
          circuits.push(circuit);
          fixed.push(data);
          tracing::info!(
            circuit = i,
            seconds = started.elapsed().as_secs_f64(),
            "KZG fixed prepared"
          );
          let witness = witness.map_or_else(|| generate_witness(src, i), Ok)?;
          #[cfg(not(feature = "cuda"))]
          let retain_evaluations =
            config.stream_lookups() && circuits[i].num_lookups > 0;
          let started = Instant::now();
          let (_, data) =
            tracing::info_span!(parent: &parent, "compression/main_commit", circuit = i)
              .in_scope(|| -> Result<_> {
                let domain =
                  config.pcs().natural_domain_for_degree(dimensions[i].0);
                #[cfg(not(feature = "cuda"))]
                if let Some(spill_dir) = config.spill_dir() {
                  return Ok(
                    config.pcs().commit_matrix_spilled_with_evaluations(
                      domain,
                      witness,
                      spill_dir,
                      retain_evaluations,
                    )?,
                  );
                }
                Ok(config.pcs().commit(vec![(domain, witness)]))
              })?;
          main.push(data);
          tracing::info!(
            circuit = i,
            seconds = started.elapsed().as_secs_f64(),
            "KZG main committed"
          );
          Ok(())
        };
        let (prepared, next) = p3_maybe_rayon::prelude::join(
          || {
            tracing::dispatcher::with_default(&dispatch, || {
              prepare().map_err(|error| error.to_string())
            })
          },
          || {
            tracing::dispatcher::with_default(&dispatch, || {
              generate_witness(src, i + 1)
            })
          },
        );
        prepared?;
        prefetched = Some(next);
      } else {
        let started = Instant::now();
        let (circuit, data) =
          tracing::info_span!(parent: &parent, "compression/fixed", circuit = i)
            .in_scope(|| {
              fixed_partition(
                &config,
                source.as_ref().unwrap().compiled(),
                i,
                preprocessing,
              )
            })?;
        circuits.push(circuit);
        fixed.push(data);
        tracing::info!(
          circuit = i,
          seconds = started.elapsed().as_secs_f64(),
          "KZG fixed prepared"
        );
        let witness = witness
          .map_or_else(|| generate_witness(source.as_ref().unwrap(), i), Ok)?;
        if is_last {
          drop(source.take());
          storage::release_host_memory();
        }
        #[cfg(not(feature = "cuda"))]
        let retain_evaluations =
          config.stream_lookups() && circuits[i].num_lookups > 0;
        let started = Instant::now();
        let (_, data) =
          tracing::info_span!(parent: &parent, "compression/main_commit", circuit = i)
            .in_scope(|| -> Result<_> {
              let domain =
                config.pcs().natural_domain_for_degree(dimensions[i].0);
              #[cfg(not(feature = "cuda"))]
              if let Some(spill_dir) = config.spill_dir() {
                return Ok(
                  config.pcs().commit_matrix_spilled_with_evaluations(
                    domain,
                    witness,
                    spill_dir,
                    retain_evaluations,
                  )?,
                );
              }
              Ok(config.pcs().commit(vec![(domain, witness)]))
            })?;
        main.push(data);
        tracing::info!(
          circuit = i,
          seconds = started.elapsed().as_secs_f64(),
          "KZG main committed"
        );
      }
    }
    drop(source);
    storage::release_host_memory();
    let lookups = circuits
      .iter()
      .zip(&dimensions)
      .map(|(c, &(height, _))| {
        LookupValues::shape_only(
          height,
          &c.graph.lookups.iter().map(|l| l.args.len()).collect::<Vec<_>>(),
        )
      })
      .collect();
    let (fixed_commitment, fixed_data) = KzgProverData::concatenate(fixed);
    let (stage_1_trace_commit, stage_1_trace_data) =
      KzgProverData::concatenate(main);
    let mut system = System {
      config,
      circuits,
      preprocessed_commit: Some(fixed_commitment),
      preprocessed_indices: (0..count).map(Some).collect(),
      vk_digest: [0u8; 32],
      vk_digest_64: [0u8; 64],
    };
    crate::kzg::config::bind_system_key(&mut system);
    Ok(Self {
      system,
      key: ProverKey { preprocessed_data: Some(fixed_data) },
      stage: Stage1 {
        active: vec![true; count],
        active_indices: (0..count).collect(),
        log_degrees: dimensions
          .iter()
          .map(|&(height, _)| height.ilog2() as usize)
          .collect(),
        stage_1_trace_commit,
        stage_1_trace_data,
        lookups,
      },
    })
  }

  pub(super) fn prove(
    self,
    claims: &[Vec<CurveScalar<C>>],
  ) -> Result<Proved<C>> {
    let Self { system, key, stage } = self;
    let logs = stage
      .log_degrees
      .iter()
      .map(|&log| u8::try_from(log))
      .collect::<std::result::Result<Vec<_>, _>>()?;
    let codec = FixedProofCodec::new(&system, &logs)?;
    let refs = claims.iter().map(Vec::as_slice).collect::<Vec<_>>();
    let started = Instant::now();
    let proof = tracing::info_span!("compression/prove")
      .in_scope(|| system.prove_committed(&key, &refs, stage));
    drop(key);
    storage::release_host_memory();
    tracing::info!(
      seconds = started.elapsed().as_secs_f64(),
      "KZG proof computed"
    );
    let bytes = codec.encode(&proof)?;
    let proof = codec.decode(&bytes)?;
    let started = Instant::now();
    tracing::info_span!("compression/verify")
      .in_scope(|| system.verify_multiple_claims(&refs, &proof))
      .map_err(|error| format!("encoded KZG proof: {error:?}"))?;
    Ok(Proved {
      system,
      proof,
      codec,
      bytes,
      verify_seconds: started.elapsed().as_secs_f64(),
    })
  }
}

/// A partition's circuit metadata and fixed commitment, as its
/// `setup-{i}.bin` checkpoint records them.
pub(super) type FixedSetup<C = Bn254> =
  (Circuit<CurveScalar<C>>, KzgCommitment<C>);

/// Commit each fixed partition without allocating a witness.
pub(super) fn fixed_setup<C: KzgCurve>(
  config: &KzgConfig<C>,
  compiled: &MultiStarkCircuit<CurveScalar<C>>,
) -> Result<Vec<FixedSetup<C>>> {
  (0..compiled.num_circuits())
    .map(|i| {
      #[cfg(not(feature = "cuda"))]
      {
        fixed_partition_commitment_only(config, compiled, i)
      }
      #[cfg(feature = "cuda")]
      {
        let (circuit, data) = fixed_partition(config, compiled, i, None)?;
        Ok((circuit, KzgProverData::concatenate([data]).0))
      }
    })
    .collect()
}

/// Commit each fixed partition without allocating a witness, writing its
/// `setup-{i}.bin` and `fixed-{i}.bin` checkpoints into `dir`.
pub(super) fn fixed_setup_in<C: KzgCurve>(
  config: &KzgConfig<C>,
  compiled: &MultiStarkCircuit<CurveScalar<C>>,
  dir: &Path,
) -> Result<Vec<FixedSetup<C>>> {
  (0..compiled.num_circuits())
    .map(|i| {
      #[cfg(not(feature = "cuda"))]
      {
        fixed_partition_checkpoint_only(config, compiled, i, dir)
      }
      #[cfg(feature = "cuda")]
      {
        let (circuit, data) = fixed_partition(config, compiled, i, Some(dir))?;
        Ok((circuit, KzgProverData::concatenate([data]).0))
      }
    })
    .collect()
}

/// The system of fixed partitions in canonical order under `config`.
pub(super) fn fixed_system<C: KzgCurve>(
  config: KzgConfig<C>,
  parts: Vec<FixedSetup<C>>,
) -> Result<System<KzgConfig<C>>> {
  let count = parts.len();
  let mut circuits = Vec::with_capacity(count);
  let mut fixed = KzgCommitment(vec![]);
  for (circuit, mut commitment) in parts {
    if circuit.preprocessed.is_some() || commitment.0.len() != 1 {
      return Err("inconsistent setup metadata".into());
    }
    circuits.push(circuit);
    fixed.0.append(&mut commitment.0);
  }
  let mut system = System {
    config,
    circuits,
    preprocessed_commit: Some(fixed),
    preprocessed_indices: (0..count).map(Some).collect(),
    vk_digest: [0u8; 32],
    vk_digest_64: [0u8; 64],
  };
  crate::kzg::config::bind_system_key(&mut system);
  Ok(system)
}

/// Commit each fixed partition without allocating a witness.
#[cfg(test)]
pub(super) fn setup<C: KzgCurve>(
  config: KzgConfig<C>,
  compiled: &MultiStarkCircuit<CurveScalar<C>>,
) -> Result<System<KzgConfig<C>>> {
  let parts = fixed_setup(&config, compiled)?;
  fixed_system(config, parts)
}

#[cfg(not(feature = "cuda"))]
fn compile_fixed_circuit<C: KzgCurve>(
  config: &KzgConfig<C>,
  definition: &multi_stark::system::CircuitInputs<CurveScalar<C>>,
) -> Result<Circuit<CurveScalar<C>>> {
  let params = multi_stark::system::extension_params::<KzgConfig<C>>();
  let num_lookups = definition.lookups.len();
  let group_size = definition.lookup_group_size.max(1);
  if group_size > multi_stark::lookup::MAX_LOOKUP_GROUP {
    return Err("lookup group size exceeds maximum".into());
  }
  let preprocessed_width =
    definition.preprocessed.as_ref().map_or(0, Matrix::width);
  let preprocessed_height =
    definition.preprocessed.as_ref().map_or(0, Matrix::height);
  let graph = definition
    .compile_graph(&params)
    .map_err(|e| format!("compression circuit: {e:?}"))?;
  let d = params.degree;
  let stage_2_width =
    multi_stark::lookup::stage2_width(num_lookups, group_size, d);
  let num_publics = multi_stark::lookup::num_publics(d);
  let constraint_count = graph.zeros.len()
    + multi_stark::lookup::logup_constraint_count(num_lookups, group_size, d);
  let max_constraint_degree = graph
    .max_constraint_degree
    .max(multi_stark::lookup::logup_max_degree(&graph, group_size))
    as usize;
  let circuit = Circuit {
    graph,
    main_width: definition.main_width,
    preprocessed: None,
    preprocessed_width,
    preprocessed_height,
    num_lookups,
    stage_2_width,
    num_publics,
    lookup_group_size: group_size,
    constraint_count,
    max_constraint_degree,
  };
  let quotient = circuit.quotient_degree();
  if quotient > config.max_quotient_degree() {
    return Err(format!(
      "compression circuit requires quotient degree {quotient}; increase the PCS degree budget"
    )
    .into());
  }
  if preprocessed_height != 0
    && (!preprocessed_height.is_power_of_two()
      || preprocessed_height.ilog2() as usize > config.max_log_degree()
      || preprocessed_height.ilog2() as usize + quotient.ilog2() as usize
        > config.max_log_quotient_domain())
  {
    return Err("compression trace exceeds the PCS domain".into());
  }
  Ok(circuit)
}

#[cfg(not(feature = "cuda"))]
fn fixed_partition_commitment_only<C: KzgCurve>(
  config: &KzgConfig<C>,
  compiled: &MultiStarkCircuit<CurveScalar<C>>,
  index: usize,
) -> Result<FixedSetup<C>> {
  let mut definition = compiled
    .kzg_circuit_input(
      index,
      config.pcs().verifier_params().max_trace_len(),
      config.max_quotient_degree(),
    )?
    .ok_or("missing compiled fixed trace")?;
  let circuit = compile_fixed_circuit(config, &definition)?;
  let preprocessed =
    definition.preprocessed.take().ok_or("missing fixed columns")?;
  let domain = config.pcs().natural_domain_for_degree(preprocessed.height());
  let commitment =
    config.pcs().commit_matrix_commitment_only(domain, preprocessed);
  Ok((circuit, commitment))
}

#[cfg(not(feature = "cuda"))]
fn fixed_partition_checkpoint_only<C: KzgCurve>(
  config: &KzgConfig<C>,
  compiled: &MultiStarkCircuit<CurveScalar<C>>,
  index: usize,
  dir: &Path,
) -> Result<FixedSetup<C>> {
  let meta = dir.join(format!("setup-{index}.bin"));
  let fixed = dir.join(format!("fixed-{index}.bin"));
  if meta.exists() && fixed.exists() {
    let (circuit, commitment): (Circuit<CurveScalar<C>>, KzgCommitment<C>) =
      storage::load(&meta)?;
    if compiled.trace_dimensions(index)
      != Some((circuit.preprocessed_height, circuit.main_width))
    {
      return Err(
        "setup checkpoint dimensions differ from the compiled circuit".into(),
      );
    }
    let data = read_checkpoint::<C>(&fixed)?;
    let (actual, _) = KzgProverData::concatenate([data]);
    if actual != commitment {
      return Err(
        "fixed checkpoint commitment differs from the setup metadata".into(),
      );
    }
    return Ok((circuit, commitment));
  }
  let mut definition = compiled
    .kzg_circuit_input(
      index,
      config.pcs().verifier_params().max_trace_len(),
      config.max_quotient_degree(),
    )?
    .ok_or("missing compiled fixed trace")?;
  let circuit = compile_fixed_circuit(config, &definition)?;
  let preprocessed =
    definition.preprocessed.take().ok_or("missing fixed columns")?;
  let domain = config.pcs().natural_domain_for_degree(preprocessed.height());
  let temp = storage::temporary_path(&fixed);
  let result =
    config.pcs().commit_matrix_to_checkpoint(domain, preprocessed, &temp);
  let (commitment, _) = match result {
    Ok(committed) => committed,
    Err(error) => {
      let _ = fs::remove_file(&temp);
      return Err(error.into());
    },
  };
  storage::persist(&temp, &fixed)?;
  storage::save(&meta, &(&circuit, &commitment))?;
  Ok((circuit, commitment))
}

fn fixed_partition<C: KzgCurve>(
  config: &KzgConfig<C>,
  compiled: &MultiStarkCircuit<CurveScalar<C>>,
  index: usize,
  preprocessing: Option<&Path>,
) -> Result<(Circuit<CurveScalar<C>>, KzgProverData<C>)> {
  let paths = preprocessing.map(|dir| {
    (
      dir.join(format!("setup-{index}.bin")),
      dir.join(format!("fixed-{index}.bin")),
    )
  });
  if let Some((meta, fixed)) = &paths
    && meta.exists()
    && fixed.exists()
  {
    let (circuit, commitment): (Circuit<CurveScalar<C>>, KzgCommitment<C>) =
      storage::load(meta)?;
    if compiled.trace_dimensions(index)
      != Some((circuit.preprocessed_height, circuit.main_width))
    {
      return Err(
        "setup checkpoint dimensions differ from the compiled circuit".into(),
      );
    }
    let data = read_checkpoint::<C>(fixed)?;
    let (actual, data) = KzgProverData::concatenate([data]);
    if actual != commitment {
      return Err(
        "fixed checkpoint commitment differs from the setup metadata".into(),
      );
    }
    return Ok((circuit, data));
  }
  #[cfg(not(feature = "cuda"))]
  if let Some((meta, fixed)) = paths {
    let mut definition = compiled
      .kzg_circuit_input(
        index,
        config.pcs().verifier_params().max_trace_len(),
        config.max_quotient_degree(),
      )?
      .ok_or("missing compiled fixed trace")?;
    let circuit = compile_fixed_circuit(config, &definition)?;
    let preprocessed =
      definition.preprocessed.take().ok_or("missing fixed columns")?;
    let domain = config.pcs().natural_domain_for_degree(preprocessed.height());
    let temp = storage::temporary_path(&fixed);
    let result =
      config.pcs().commit_matrix_to_checkpoint(domain, preprocessed, &temp);
    let (commitment, columns) = match result {
      Ok(committed) => committed,
      Err(error) => {
        let _ = fs::remove_file(&temp);
        return Err(error.into());
      },
    };
    storage::persist(&temp, &fixed)?;
    storage::save(&meta, &(&circuit, &commitment))?;
    let data = crate::kzg::pcs::KzgPcs::<C>::open_streamed_checkpoint(
      &fixed, domain, commitment, columns,
    )?;
    return Ok((circuit, data));
  }
  #[cfg(not(feature = "cuda"))]
  if let Some(spill_dir) = config.spill_dir() {
    let mut definition = compiled
      .kzg_circuit_input(
        index,
        config.pcs().verifier_params().max_trace_len(),
        config.max_quotient_degree(),
      )?
      .ok_or("missing compiled fixed trace")?;
    let circuit = compile_fixed_circuit(config, &definition)?;
    let preprocessed =
      definition.preprocessed.take().ok_or("missing fixed columns")?;
    let domain = config.pcs().natural_domain_for_degree(preprocessed.height());
    let (_, data) =
      config.pcs().commit_matrix_spilled(domain, preprocessed, spill_dir)?;
    return Ok((circuit, data));
  }
  let definition = compiled
    .kzg_circuit_input(
      index,
      config.pcs().verifier_params().max_trace_len(),
      config.max_quotient_degree(),
    )?
    .ok_or("missing compiled fixed trace")?;
  validate_config(config, std::slice::from_ref(&definition))?;
  let (mut local, key) =
    System::new_without_preprocessed(config.clone(), [definition]);
  let mut circuit = local.circuits.remove(0);
  circuit.preprocessed = None;
  let mut data = key.preprocessed_data.ok_or("missing fixed columns")?;
  if let Some((meta, fixed)) = paths {
    let temp = storage::temporary_path(&fixed);
    let mut file = BufWriter::with_capacity(1 << 20, File::create(&temp)?);
    data.write_checkpoint(&mut file)?;
    file.flush()?;
    drop(file);
    storage::persist(&temp, &fixed)?;
    if !cfg!(feature = "cuda") {
      drop(data);
      data = read_checkpoint::<C>(&fixed)?;
    }
    storage::save(
      &meta,
      &(&circuit, local.preprocessed_commit.ok_or("missing fixed commitment")?),
    )?;
  }
  Ok((circuit, data))
}

/// CUDA needs host coefficients; CPU proving can stream them from disk.
fn read_checkpoint<C: KzgCurve>(path: &Path) -> Result<KzgProverData<C>> {
  Ok(if cfg!(feature = "cuda") {
    KzgProverData::<C>::read_checkpoint(BufReader::with_capacity(
      1 << 20,
      File::open(path)?,
    ))?
  } else {
    KzgProverData::<C>::read_checkpoint_file(path)?
  })
}

// System::new asserts these conditions. Check caller-selected parameters
// before committing matrices so an unsupported configuration is an error.
pub(super) fn validate_config<SC: ProofConfig>(
  config: &SC,
  definitions: &[multi_stark::system::CircuitInputs<
    multi_stark::config::Val<SC>,
  >],
) -> Result<()> {
  let params = multi_stark::system::extension_params::<SC>();
  for definition in definitions {
    let graph = definition
      .compile_graph(&params)
      .map_err(|e| format!("compression circuit: {e:?}"))?;
    let degree =
      graph.max_constraint_degree.max(multi_stark::lookup::logup_max_degree(
        &graph,
        definition.lookup_group_size,
      )) as usize;
    let quotient = (degree.max(2) - 1).next_power_of_two();
    if quotient > config.max_quotient_degree() {
      return Err(format!("compression circuit requires quotient degree {quotient}; increase the PCS degree budget").into());
    }
    if let Some(fixed) = &definition.preprocessed {
      let height = fixed.height();
      if !height.is_power_of_two()
        || height.ilog2() as usize > config.max_log_degree()
        || height.ilog2() as usize + quotient.ilog2() as usize
          > config.max_log_quotient_domain()
      {
        return Err("compression trace exceeds the PCS domain".into());
      }
    }
  }
  Ok(())
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::kzg::{Srs, TranscriptKind};
  use multi_stark::{
    plonkish::CircuitBuilder,
    system::SystemWitness,
    traits::{Algebra, Field},
  };
  use std::sync::Arc;

  #[derive(Clone, Default)]
  struct TraceOutput(Arc<std::sync::Mutex<Vec<u8>>>);

  impl Write for TraceOutput {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
      self.0.lock().unwrap().extend_from_slice(bytes);
      Ok(bytes.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
      Ok(())
    }
  }

  #[test]
  fn partitioned_proving_preserves_bytes_with_prefetch_and_checkpoints()
  -> Result<()> {
    use tracing_subscriber::layer::SubscriberExt;
    let output = TraceOutput::default();
    let subscriber = tracing_subscriber::registry().with(
      tracing_texray::TeXRayLayer::new().streaming().writer(output.clone()),
    );
    tracing::subscriber::set_global_default(subscriber)?;
    // A thread blocked inside the examined span can steal rayon jobs from
    // concurrently running tests, whose spans would then be counted as its
    // children. A private pool only runs this fixture's jobs.
    let pool = rayon::ThreadPoolBuilder::new().build()?;
    let partitions = pool.install(|| {
      tracing_texray::examine(tracing::info_span!("compression/test"))
        .in_scope(parity_fixture)
        .map_err(|e| e.to_string())
    })?;
    let text = String::from_utf8(output.0.lock().unwrap().clone())?;
    for name in
      ["compression/trace", "compression/fixed", "compression/main_commit"]
    {
      assert_eq!(
        text.matches(&format!("[texray] {name}:")).count(),
        10 * partitions,
        "{text}"
      );
    }
    for name in [
      "compression/prove",
      "compression/verify",
      "stark/lookup_construction",
      "stark/quotient",
      "stark/fri_open",
    ] {
      assert!(text.contains(&format!("[texray] {name}:")), "{text}");
    }
    Ok(())
  }

  fn parity_fixture() -> Result<usize> {
    let mut builder = CircuitBuilder::new();
    let table =
      builder.fixed_table("small", vec![vec![Scalar::ONE], vec![Scalar::TWO]]);
    let input = builder.public_input("input");
    for _ in 0..50 {
      builder.lookup(table, &[input]);
    }
    let square = builder.mul(input, input);
    builder.expose_public(square);
    let compiled = builder
      .finish()
      .lower_to_multi_stark_sharded(Scalar::ONE, 32)?
      .merge_table_traces(32)?;
    assert!(compiled.num_circuits() > 2);
    let mut witness = compiled.witness();
    witness.set(input, Scalar::TWO)?;
    let assignment = witness.generate()?;
    let claims = compiled.claims(assignment.public_values())?;
    let refs = claims.iter().map(Vec::as_slice).collect::<Vec<_>>();
    let srs = Arc::new(Srs::unsafe_dev_setup(64, b"partitioned-prover"));
    for kind in [TranscriptKind::Blake3, TranscriptKind::Keccak256] {
      let config = KzgConfig::new(srs.clone(), 2).with_transcript(kind);
      let (mut reference, key) =
        System::new(config.clone(), compiled.kzg_circuit_inputs(64, 2)?);
      crate::kzg::config::bind_system_key(&mut reference);
      let proof = reference.prove_multiple_claims(
        &key,
        &refs,
        SystemWitness::from_stage_1(compiled.traces(&assignment)?, &reference),
      );
      let expected =
        FixedProofCodec::new(&reference, &proof.log_degrees)?.encode(&proof)?;
      let scratch = crate::test_support::TempDir::new("kzg-prover");
      let directory = scratch.join("preprocessing");
      let traces = compiled.trace_shards(&assignment)?;
      for (preprocessing, prefetch) in [
        (None, 0),
        (None, 1),
        (None, usize::MAX),
        (Some(directory.as_path()), 0),
        (Some(directory.as_path()), usize::MAX),
      ] {
        let result = Committed::prepare(
          config.clone().with_streaming_lookups().with_streaming_quotient(),
          &traces,
          preprocessing,
          prefetch,
        )?
        .prove(&claims)?;
        assert_eq!(result.bytes, expected);
        assert_eq!(result.system.config.transcript_kind(), kind);
        reference
          .verify_multiple_claims(&refs, &result.proof)
          .map_err(|error| format!("reference verification: {error:?}"))?;
      }
    }
    Ok(compiled.num_circuits())
  }

  #[test]
  fn streamed_fixed_commit_matches_dense_commitments_and_checkpoint_bytes()
  -> Result<()> {
    let mut builder = CircuitBuilder::new();
    let table =
      builder.fixed_table("small", vec![vec![Scalar::ONE], vec![Scalar::TWO]]);
    let input = builder.public_input("input");
    for _ in 0..50 {
      builder.lookup(table, &[input]);
    }
    let square = builder.mul(input, input);
    builder.expose_public(square);
    let compiled = builder
      .finish()
      .lower_to_multi_stark_sharded(Scalar::ONE, 32)?
      .merge_table_traces(32)?;
    let srs = Arc::new(Srs::unsafe_dev_setup(64, b"streamed-fixed-parity"));
    let config = KzgConfig::new(srs, 2);
    let scratch = crate::test_support::TempDir::new("streamed-fixed");
    let streamed_dir = scratch.join("streamed");
    fs::create_dir_all(&streamed_dir)?;

    let setup_streamed = fixed_setup(&config, &compiled)?;
    let setup_in_streamed = fixed_setup_in(&config, &compiled, &streamed_dir)?;
    let encode_setup = |parts: &[FixedSetup]| -> Result<Vec<u8>> {
      Ok(bincode::serde::encode_to_vec(parts, bincode::config::standard())?)
    };
    assert_eq!(
      encode_setup(&setup_streamed)?,
      encode_setup(&setup_in_streamed)?
    );

    for i in 0..compiled.num_circuits() {
      let definition = compiled.kzg_circuit_input(i, 64, 2)?.unwrap();
      let (mut reference, key) =
        System::new_without_preprocessed(config.clone(), [definition]);
      let mut ref_circuit = reference.circuits.remove(0);
      ref_circuit.preprocessed = None;
      let ref_commitment = reference.preprocessed_commit.unwrap();
      let ref_data = key.preprocessed_data.unwrap();

      let mut expected_fixed = Vec::new();
      ref_data.write_checkpoint(&mut expected_fixed)?;
      let actual_fixed = fs::read(streamed_dir.join(format!("fixed-{i}.bin")))?;
      assert_eq!(
        actual_fixed, expected_fixed,
        "fixed-{i}.bin bytes differ between streamed and dense commit"
      );

      let expected_setup = bincode::serde::encode_to_vec(
        (&ref_circuit, &ref_commitment),
        bincode::config::standard(),
      )?;
      let actual_setup = fs::read(streamed_dir.join(format!("setup-{i}.bin")))?;
      assert_eq!(
        actual_setup, expected_setup,
        "setup-{i}.bin bytes differ between streamed and dense commit"
      );

      // Verify freshly streamed `fixed_partition` matches `read_checkpoint_file`
      // on evaluation and opening.
      let fresh_dir = scratch.join(format!("fresh-{i}"));
      fs::create_dir_all(&fresh_dir)?;
      let (_, streamed_data) =
        fixed_partition(&config, &compiled, i, Some(&fresh_dir))?;
      assert_eq!(
        fs::read(fresh_dir.join(format!("fixed-{i}.bin")))?,
        expected_fixed
      );
      let reopened = KzgProverData::read_checkpoint_file(
        fresh_dir.join(format!("fixed-{i}.bin")),
      )?;
      let domain = streamed_data.matrices[0].domain();
      assert_eq!(
        config.pcs().get_evaluations_on_domain(&streamed_data, 0, domain),
        config.pcs().get_evaluations_on_domain(&reopened, 0, domain)
      );
      let points = vec![vec![Scalar::from_u8(11), Scalar::from_u8(17)]];
      assert_eq!(
        config.pcs().open(
          vec![(&streamed_data, points.clone())],
          &mut crate::kzg::KzgTranscript::default()
        ),
        config.pcs().open(
          vec![(&reopened, points)],
          &mut crate::kzg::KzgTranscript::default()
        )
      );
    }
    Ok(())
  }

  #[test]
  fn disk_spilled_stage1_stage2_and_quotient_preserve_proof_bytes_and_cleanup()
  -> Result<()> {
    let mut builder = CircuitBuilder::new();
    let table =
      builder.fixed_table("small", vec![vec![Scalar::ONE], vec![Scalar::TWO]]);
    let input = builder.public_input("input");
    for _ in 0..50 {
      builder.lookup(table, &[input]);
    }
    let square = builder.mul(input, input);
    builder.expose_public(square);
    let compiled = builder
      .finish()
      .lower_to_multi_stark_sharded(Scalar::ONE, 32)?
      .merge_table_traces(32)?;
    let mut witness = compiled.witness();
    witness.set(input, Scalar::TWO)?;
    let assignment = witness.generate()?;
    let claims = compiled.claims(assignment.public_values())?;
    let refs = claims.iter().map(Vec::as_slice).collect::<Vec<_>>();
    let srs = Arc::new(Srs::unsafe_dev_setup(64, b"disk-spill-prover"));
    let traces = compiled.trace_shards(&assignment)?;
    let scratch = crate::test_support::TempDir::new("kzg-disk-spill");
    let spill_dir = scratch.join("spill");
    let prep_dir = scratch.join("preprocessing");
    for kind in [TranscriptKind::Blake3, TranscriptKind::Keccak256] {
      let resident = KzgConfig::new(srs.clone(), 2)
        .with_transcript(kind)
        .with_streaming_lookups()
        .with_streaming_quotient();
      let expected = Committed::prepare(resident.clone(), &traces, None, 0)?
        .prove(&claims)?;
      let spilled = resident.with_disk_spill(&spill_dir);
      let actual = Committed::prepare(spilled, &traces, Some(&prep_dir), 0)?
        .prove(&claims)?;
      assert_eq!(actual.bytes, expected.bytes);
      expected
        .system
        .verify_multiple_claims(&refs, &actual.proof)
        .map_err(|error| format!("resident verification: {error:?}"))?;
    }
    // Every temporary spill file must be cleaned up once the proof finishes.
    if spill_dir.exists() {
      assert!(
        fs::read_dir(&spill_dir)?.next().is_none(),
        "temporary spill files remained in {}",
        spill_dir.display()
      );
    }
    Ok(())
  }
}
