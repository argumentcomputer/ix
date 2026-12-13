//! `fri-verifier`: packed CompressGL over the normalized wrap proof
//! (`compress_gl_packed_chain --gl-only --streaming --wrap-package ...
//! --gl-rom ...`).
//!
//! Manifest fields: `artifact`, `gl_rom`, `wrap_package`, `wrap_layout`,
//! `key` (the pinned key file; the key produced must equal it byte for
//! byte), all products; `log_cap`, `quotient_degree`, `lookup_budget`,
//! `gl_shards`, `streaming`; optional `entry` (overrides `CompressGL::verify_root`),
//! optional `advice` (product `.ixa` bound via `ixcc::register_advice_program`),
//! optional `field` (`"bn254"` default or `"bls12-381"`).
use super::{
  Error, Handoff, Stage,
  exports::{Field, Kind, WideSource, parse_optional_entry, parse_stage_field},
};
use crate::{
  aiur_backend::{
    AiurCurve, AiurField, Bls12381, Bn254,
    compress_bn::{PackedCapacity, PackedGlProver, decompose, plan_copies_of},
    compress_gl,
    kzg::{Compiler, check_shape},
    kzg_advice as wire, kzg_packed_advice as packed_wire, wide,
  },
  kzg::setup::{SetupClass, SetupConfig},
  kzg::{
    Curve, CurveScalar, KzgCurve,
    packed_shplonk::{PackedShplonkConfig, config::bind_packed_system_key},
  },
};
use aiur::{
  Execution,
  artifact::WidePackage,
  bytecode::{CheckedProgram, Type},
  hints::{HintChannels, PreparedHints},
  library::{advice::Advice, io::StreamAdvice},
  maps::MapOverrides,
  trace::TracePlan,
};
use multi_stark::{
  config::ProofConfig,
  lookup::{LookupValues, logup_max_degree},
  system::{System, SystemWitness, extension_params},
  traits::Algebra,
};
use p3_matrix::{Matrix, dense::RowMajorMatrix};
use serde_json::{Value, json};
use std::{sync::Arc, time::Instant};

fn number(spec: &Value, key: &str) -> Result<usize, Error> {
  spec[key]
    .as_u64()
    .and_then(|v| usize::try_from(v).ok())
    .ok_or_else(|| format!("compress-gl {key}"))
}

/// Optional manifest-pinned sharding schedule (`gl_copies`: `[[name, count], ...]`).
/// Pinning the copy counts makes `gl-key.bin` execution-independent across
/// roots whose per-circuit row counts sit near `plan_copies_of`'s threshold.
fn pinned_copies(
  spec: &Value,
  names: &[String],
  functions: usize,
) -> Result<Option<Vec<usize>>, Error> {
  let Some(value) = spec.get("gl_copies") else {
    return Ok(None);
  };
  if value.is_null() {
    return Ok(None);
  }
  let entries: Vec<(String, usize)> = serde_json::from_value(value.clone())
    .map_err(|e| format!("compress-gl gl_copies: {e}"))?;
  let mut copies = vec![1usize; names.len()];
  let mut seen = std::collections::BTreeSet::new();
  for (name, count) in entries {
    if count == 0 {
      return Err(format!("compress-gl gl_copies {name}: count must be >= 1"));
    }
    if !seen.insert(name.clone()) {
      return Err(format!("compress-gl gl_copies duplicate circuit {name}"));
    }
    let idx = names[..functions]
      .iter()
      .position(|candidate| candidate == &name)
      .ok_or_else(|| {
        format!("compress-gl gl_copies unknown function circuit {name}")
      })?;
    copies[idx] = count;
  }
  Ok(Some(copies))
}

fn prepare_custom_gl_hints<'a, F: AiurField>(
  program: &'a CheckedProgram<F>,
  advice: &Advice<F>,
  advice_program: Option<CheckedProgram<F>>,
) -> Result<PreparedHints<'a, F>, String> {
  let field = F::default();
  let mut channels = HintChannels::new();
  aiur::library::u32::register(&mut channels, field)?;
  aiur::library::u64::register(&mut channels, field)?;
  aiur::library::goldilocks::register(&mut channels, field)?;
  aiur::library::ixcc::register(&mut channels, field)?;
  if let Some(advice_program) = advice_program {
    aiur::library::ixcc::register_advice_program(
      &mut channels,
      program,
      advice_program,
    )?;
  }
  advice.register_read::<1>("stark.io.read1", false, &mut channels)?;
  advice.register_read::<8>("stark.io.read8", false, &mut channels)?;
  advice.register_read::<64>("stark.io.read64", false, &mut channels)?;
  let mut data = advice.metadata(
    "stark.io.info",
    &Type::Tuple { items: vec![Type::Field; 2] },
    None,
    |_, key| key.len() == 1,
    false,
  )?;
  data.extend(advice.metadata(
    "stark.io.address",
    &Type::Tuple {
      items: vec![Type::Field, Type::Tuple { items: vec![Type::Field; 32] }],
    },
    None,
    |_, key| key.len() == 32,
    false,
  )?);
  data.extend(advice.metadata(
    "stark.io.digest",
    &Type::Tuple { items: vec![Type::Field; 8] },
    Some(4),
    |channel, key| channel == 4 && key.len() == 8,
    false,
  )?);
  let prepared = program.prepare_hint_channels(&data, &channels)?;
  let mut maps = MapOverrides::new();
  aiur::library::u8::register_maps(program, &mut maps)?;
  prepared.with_map_overrides(&maps)
}

#[allow(clippy::type_complexity)]
fn shard_traces<C: AiurCurve>(
  traces: Vec<RowMajorMatrix<CurveScalar<C>>>,
  copies: &[usize],
  raw_rows: &[usize],
) -> Result<
  (Vec<RowMajorMatrix<CurveScalar<C>>>, Vec<(usize, Vec<usize>)>),
  String,
> {
  let mut out = Vec::with_capacity(copies.iter().sum());
  let mut shards = vec![];
  for (index, ((trace, &k), &rows)) in
    traces.into_iter().zip(copies).zip(raw_rows).enumerate()
  {
    if k == 1 {
      out.push(trace);
      continue;
    }
    let width = trace.width;
    if rows > trace.height() {
      return Err("sharded circuit has fewer trace rows than executed".into());
    }
    let heights = decompose(rows, k);
    let Some(&first) = heights.first() else {
      out.extend((0..k).map(|_| RowMajorMatrix::new(vec![], width)));
      shards.push((index, heights));
      continue;
    };
    let mut values = trace.values;
    let mut start = first.min(rows);
    let mut rest = Vec::with_capacity(heights.len() - 1);
    for &height in &heights[1..] {
      let end = (start + height).min(rows);
      let mut piece: Vec<CurveScalar<C>> =
        values[start * width..end * width].to_vec();
      piece.resize(height * width, CurveScalar::<C>::ZERO);
      rest.push(RowMajorMatrix::new(piece, width));
      start = end;
    }
    if values.len() > first * width {
      values.truncate(first * width);
    }
    if rows < first {
      values[rows * width..].fill(CurveScalar::<C>::ZERO);
    }
    out.push(RowMajorMatrix::new(values, width));
    out.extend(rest);
    for _ in heights.len()..k {
      out.push(RowMajorMatrix::new(vec![], width));
    }
    shards.push((index, heights));
  }
  Ok((out, shards))
}

#[allow(clippy::type_complexity)]
fn build_packed_system<C: AiurCurve>(
  inputs: Vec<multi_stark::system::CircuitInputs<CurveScalar<C>>>,
  functions: usize,
  capacity: PackedCapacity,
  config: PackedShplonkConfig<C>,
  copies: Option<Vec<usize>>,
) -> Result<
  (
    System<PackedShplonkConfig<C>>,
    multi_stark::system::ProverKey<PackedShplonkConfig<C>>,
    Vec<u8>,
    Vec<usize>,
  ),
  String,
> {
  if config.pcs().parameters().max_trace_len() != capacity.cap_for::<C>()?
    || config.max_quotient_degree() != capacity.quotient_degree
  {
    return Err("packed configuration differs from its capacity".into());
  }
  let params = extension_params::<PackedShplonkConfig<C>>();
  for input in &inputs {
    let graph = input
      .compile_graph(&params)
      .map_err(|error| format!("invalid compiler circuit: {error:?}"))?;
    let degree = graph
      .max_constraint_degree
      .max(logup_max_degree(&graph, input.lookup_group_size))
      as usize;
    let quotient = (degree.max(2) - 1)
      .checked_next_power_of_two()
      .ok_or("quotient degree overflow")?;
    if quotient > capacity.quotient_degree {
      return Err(format!(
        "circuit quotient degree {quotient} exceeds the packed capacity {}",
        capacity.quotient_degree
      ));
    }
    if let Some(fixed) = &input.preprocessed {
      let height = fixed.values.len() / fixed.width;
      if height > capacity.cap_for::<C>()? {
        return Err("fixed table exceeds the packed capacity".into());
      }
    }
  }
  let copies = copies.unwrap_or_else(|| vec![1; inputs.len()]);
  if copies.len() != inputs.len()
    || copies.contains(&0)
    || copies.iter().enumerate().any(|(i, &k)| k > 1 && i >= functions)
  {
    return Err("packed copies must cover every circuit, and only function circuits may have several".into());
  }
  let expanded: Vec<_> = inputs
    .into_iter()
    .zip(&copies)
    .flat_map(|(input, &k)| std::iter::repeat_n(input, k))
    .collect();
  let (mut system, key) = System::new(config, expanded);
  bind_packed_system_key::<C>(&mut system);
  let key_bytes =
    packed_wire::key_bytes_with_copies_for::<C>(&system, &copies)?;
  Ok((system, key, key_bytes, copies))
}

#[allow(clippy::too_many_lines)]
fn run_custom_for<F: AiurField>(
  stage: &Stage<'_>,
  entry: &str,
  advice_bytes: Option<&[u8]>,
) -> Result<Handoff, Error> {
  let field = F::default();
  let spec = &stage.spec.spec;
  let started = Instant::now();
  let capacity = PackedCapacity {
    log_cap: u8::try_from(number(spec, "log_cap")?)
      .map_err(|e| e.to_string())?,
    quotient_degree: number(spec, "quotient_degree")?,
    lookup_quotient_budget: Some(number(spec, "lookup_budget")?),
  };
  let shards = number(spec, "gl_shards")?;
  let (min_saving, column_cost, node_cost) = (1usize << 20, 3600, 600);
  let setup = SetupConfig::from_env_for_curve(F::Curve::CURVE, false)
    .map_err(|e| e.to_string())?;
  let mut config = capacity.config_for::<F::Curve>(&setup)?;
  if spec["streaming"].as_bool() == Some(true) {
    config = config.with_streaming_lookups().with_streaming_quotient();
  }
  let setup_class = SetupClass::of(config.pcs().parameters());
  let srs_seconds = started.elapsed().as_secs_f64();

  let gl_file = stage.product("artifact")?;
  let gl_hash = blake3::hash(&gl_file.bytes);
  let package = WidePackage::decode(&gl_file.bytes)?;
  let trace =
    package.trace.ok_or("CompressGL needs a compiler trace artifact")?;
  let mut program = package.program.check_with(field)?;
  program.track_depth(&trace)?;
  program.entry(entry)?;
  let program = Arc::new(program);
  let plan = TracePlan::new(Arc::clone(&program), trace)?;
  let rom_file = stage.product("gl_rom")?;
  let rom_json: Value =
    serde_json::from_slice(&rom_file.bytes).map_err(|e| e.to_string())?;
  if rom_json["format"] != "ix-compress-gl-rom-1" {
    return Err("gl_rom is not an ix-compress-gl-rom-1 file".into());
  }
  let rom: Vec<(usize, usize)> =
    serde_json::from_value(rom_json["rom"].clone())
      .map_err(|e| e.to_string())?;
  let input = wide::grouped_input(
    &plan,
    capacity.cap_for::<F::Curve>()?,
    &rom,
    &gl_file.path,
    gl_hash.to_hex().as_str(),
    entry,
  )?;
  let input_bytes =
    serde_json::to_vec_pretty(&input).map_err(|e| e.to_string())?;
  let export_field = match F::Curve::CURVE {
    Curve::Bn254 => Some(Field::Bn254),
    Curve::Bls12381 => Some(Field::Bls12381),
  };
  let exported = stage.stages.exports.export_with_field(
    Kind::Wide,
    export_field,
    &input_bytes,
  )?;
  let layout =
    wide::Layout::<F::Curve>::load_for(&exported.layout(), &exported.fixed())?;

  let package_file = stage.product("wrap_package")?;
  let layout_file = stage.product("wrap_layout")?;
  let wrap_pkg = aiur::artifact::Package::decode(&package_file.bytes)?;
  let wrap_config: stark_verifier::compress_wrap::LayoutConfig =
    serde_json::from_slice(&layout_file.bytes).map_err(|e| e.to_string())?;
  let wrapper = stark_verifier::compress_wrap::Wrapper::for_layout_with(
    wrap_pkg,
    aiur::trace::stark::Parameters::default(),
    None,
    &wrap_config.layout,
    &WideSource(&stage.stages.exports),
  )?;
  wrap_config.check(&wrapper)?;
  let policy = compress_gl::WrapPolicy::new(&wrapper, &wrap_config.layout)?;
  *stage
    .stages
    .wrap_policy
    .lock()
    .unwrap_or_else(std::sync::PoisonError::into_inner) = Some(policy.clone());
  let ready_seconds = (super::unix_now() - stage.started).max(0.0);
  stage.reserve(1);

  let (wrapped, wait_seconds) = stage.input()?;
  stage.cancelled()?;
  let started = Instant::now();
  let root = &stage.stages.root;
  let (key, claims, proof) = (&wrapped.key, &wrapped.claims, &wrapped.proof);
  let gl_input = policy.admit(
    &wrapper,
    &wrap_config.layout,
    root.statement(),
    key,
    claims,
    proof,
  )?;
  let mut changed = claims.clone();
  *changed.last_mut().ok_or("empty wrapper claims")? ^= 1;
  let mut other = wrap_config.layout.clone();
  other.log_heights[1] += 1;
  let rejects = policy
    .admit(
      &wrapper,
      &wrap_config.layout,
      root.statement(),
      key,
      &changed,
      proof,
    )
    .is_err()
    && policy
      .admit(&wrapper, &other, root.statement(), key, claims, proof)
      .is_err();
  stage
    .stages
    .checks
    .set("gl_admission_rejects_changed_claim_and_layout", rejects);
  if !rejects {
    return Err("wrap admission accepted a changed claim or layout".into());
  }
  let wrap_report = json!({
    "config": layout_file.path,
    "grouping": wrap_config.grouping,
    "version": wrap_config.version,
    "policy": policy,
    "policy_blake3": blake3::Hash::from_bytes(policy.digest()?).to_hex().as_str(),
    "proof_wire_bytes": proof.len(),
    "proof_blake3": blake3::hash(proof).to_hex().as_str(),
    "admission_seconds": started.elapsed().as_secs_f64(),
    "admission_rejects_changed_claim_and_layout": true,
  });
  drop(wrapper);

  let started = Instant::now();
  let advice = stark_verifier::advice(
    field,
    gl_input.key_bytes(),
    gl_input.claims_bytes(),
    gl_input.proof_bytes(),
  )?;
  let advice_program = match advice_bytes {
    Some(bytes) => {
      let pkg = WidePackage::decode(bytes)?;
      let mut prog = pkg.program.check_with(field)?;
      if let Some(t) = &pkg.trace {
        prog.track_depth(t)?;
      }
      Some(prog)
    },
    None => None,
  };
  let prepared = prepare_custom_gl_hints(&program, &advice, advice_program)?;
  let args: Vec<CurveScalar<F::Curve>> = gl_input
    .statement()
    .arguments()
    .into_iter()
    .map(|word| field.from_u64(word))
    .collect();
  let record: Execution<F> =
    prepared.execute(entry, args.clone()).map_err(|e| e.to_string())?;
  let gl_execution_seconds = started.elapsed().as_secs_f64();

  stage.reserve(2);
  let gl_compiler =
    Compiler::with_lookup_budget(&plan, capacity.lookup_quotient_budget)?;
  let gl_raw = gl_compiler.raw_row_counts(&record)?;
  let started = Instant::now();
  let dummy_claim = plan.public_claim(
    entry,
    &vec![field.zero(); args.len()],
    &vec![field.zero(); record.output.len()],
  )?;
  let wide_stage = wide::Stage::<F::Curve>::new(
    layout,
    &gl_compiler,
    &plan,
    &dummy_claim,
    capacity.lookup_quotient_budget,
  )?;
  if wide_stage.rom != rom {
    return Err(
      "the exported ROM tables differ from the requested capacities".into(),
    );
  }
  wide_stage.check_rom(&gl_raw)?;
  let wide_report = json!({
    "exporter": "stages",
    "exporter_blake3": stage.stages.exports.exporter_id(Kind::Wide),
    "export_dir": exported.dir,
    "cached": exported.cached,
    "seconds": exported.seconds,
    "rom": rom,
    "units_and_groups": wide_stage.function_circuits,
    "exported_graph_nodes": wide_stage.graph_nodes,
  });
  let copies =
    match pinned_copies(spec, &wide_stage.names, wide_stage.function_circuits)?
    {
      Some(pinned) => Some(pinned),
      None => Some(plan_copies_of(
        &wide_stage.inputs,
        wide_stage.function_circuits,
        &wide_stage.rows(&gl_raw),
        shards,
        min_saving,
        column_cost,
        node_cost,
      )),
    };
  let (system, pk, key_bytes, copies) = stage.gpu(|| {
    build_packed_system::<F::Curve>(
      wide_stage.inputs.clone(),
      wide_stage.function_circuits,
      capacity,
      config.clone(),
      copies,
    )
  })?;
  let gl_key_seconds = started.elapsed().as_secs_f64();
  stage.write("gl-key.bin", &key_bytes)?;
  let names = wide_stage.names.clone();
  let gl_heights = wide_stage.rows(&gl_compiler.row_counts(&record)?);
  let gl_stage_raw = wide_stage.rows(&gl_raw);
  let gl_cells = |rows: &[usize]| -> usize {
    wide_stage.inputs.iter().zip(rows).map(|(i, &r)| i.main_width * r).sum()
  };

  let claim = plan.public_claim(entry, &args, &record.output)?;
  let timings = system.config.pcs().timings();
  let (commit0, open0) = (timings.commit_seconds(), timings.open_seconds());
  let trace_started = Instant::now();
  let traces =
    wide_stage.traces(gl_compiler.generate(&record, entry, &args)?)?;
  let (traces, shard_info) = if copies.iter().all(|&k| k == 1) {
    (traces, vec![])
  } else {
    shard_traces::<F::Curve>(traces, &copies, &gl_stage_raw)?
  };
  let main_cells: usize = traces.iter().map(|t| t.height() * t.width()).sum();
  let lookups = if system.config.uses_streaming_lookups() {
    traces
      .iter()
      .zip(&system.circuits)
      .map(|(trace, circuit)| {
        let widths: Vec<usize> =
          circuit.graph.lookups.iter().map(|l| l.args.len()).collect();
        LookupValues::shape_only(trace.height(), &widths)
      })
      .collect()
  } else {
    SystemWitness::from_stage_1(traces.clone(), &system).lookups
  };
  let trace_seconds = trace_started.elapsed().as_secs_f64();
  let prove_started = Instant::now();
  let gl_proof =
    stage.gpu(|| system.prove(&pk, &claim, SystemWitness { traces, lookups }));
  let proving_seconds = prove_started.elapsed().as_secs_f64();
  let (gl_commit, gl_open) =
    (timings.commit_seconds() - commit0, timings.open_seconds() - open0);
  let verify_started = Instant::now();
  check_shape(&system, &gl_proof.active, &gl_proof.log_degrees)?;
  system
    .verify(&claim, &gl_proof)
    .map_err(|e| format!("packed CompressGL verification failed: {e:?}"))?;
  let verification_seconds = verify_started.elapsed().as_secs_f64();

  let mut changed = claim.clone();
  *changed.last_mut().ok_or("empty claim")? += field.one();
  let rejected = system.verify(&changed, &gl_proof).is_err();
  stage.stages.checks.set("gl_native_rejects_changed_output", rejected);
  if !rejected {
    return Err("packed CompressGL accepted a changed output".into());
  }
  let source_proof = packed_wire::proof_bytes_for::<F::Curve>(&gl_proof)?;
  let source_claims =
    wire::claims_bytes_for::<F::Curve>(std::slice::from_ref(&claim))?;
  let (gl_peak, _) = super::rss();
  let gl_report = json!({
    "program": entry,
    "curve": F::Curve::NAME,
    "artifact": gl_file.path,
    "artifact_blake3": gl_hash.to_hex().as_str(),
    "root_key_blake3": blake3::hash(&stage.stages.root_bytes[0]).to_hex().as_str(),
    "root_claims_blake3": blake3::hash(&stage.stages.root_bytes[1]).to_hex().as_str(),
    "root_proof_blake3": blake3::hash(&stage.stages.root_bytes[2]).to_hex().as_str(),
    "predecessor": "normalized CompressWrap proof",
    "wrap": wrap_report,
    "key_wire_bytes": key_bytes.len(),
    "key_blake3": blake3::hash(&key_bytes).to_hex().as_str(),
    "circuits": system.circuits.len(),
    "circuit_source": "wide_export",
    "wide_export": wide_report,
    "copies": copies.iter().enumerate().filter(|&(_, &k)| k > 1)
      .map(|(i, &k)| json!([names[i], k])).collect::<Vec<_>>(),
    "shards": shard_info.iter().map(|(c, h)| json!([names[*c], h])).collect::<Vec<_>>(),
    "proof_wire_bytes": source_proof.len(),
    "proof_blake3": blake3::hash(&source_proof).to_hex().as_str(),
    "native_accepts": true,
    "native_rejects_changed_output": true,
    "cells": {
      "main_cells_padded": gl_cells(&gl_heights),
      "main_cells_unpadded": gl_cells(&gl_stage_raw),
      "main_cells_padded_sharded": main_cells,
      "instructions": record.instructions,
    },
    "seconds": {
      "execution": gl_execution_seconds,
      "key": gl_key_seconds,
      "trace": trace_seconds,
      "prove": proving_seconds,
      "pcs_commit": gl_commit,
      "pcs_open": gl_open,
      "verify": verification_seconds,
    },
    "peak_rss_bytes": gl_peak,
  });
  stage.write("gl/proof.bin", &source_proof)?;
  stage.write("gl/claims.bin", &source_claims)?;
  stage.write_json("gl/report.json", &gl_report)?;
  stage.write_json(
    "summary.json",
    &json!({
      "format": "ix-aiur-compress-gl-packed-chain-v1",
      "curve": F::Curve::NAME,
      "setup": setup_class.label(),
      "capacity": capacity,
      "streaming": spec["streaming"],
      "backend": if cfg!(feature = "cuda") { "cuda" } else { "cpu" },
      "seconds": {"srs": srs_seconds, "ready": ready_seconds, "wait": wait_seconds},
      "gl": gl_report,
    }),
  )?;
  stage.check_key("key", &key_bytes)?;
  Ok(Handoff {
    key: key_bytes,
    claims: source_claims,
    proof: source_proof,
    ..Handoff::default()
  })
}

fn resolve_gl_curve(stage: &Stage<'_>) -> Result<Curve, Error> {
  let manifest_curve = stage.stages.manifest.curve()?;
  let has_manifest_curve =
    stage.stages.manifest.value.get("curve").is_some_and(|v| !v.is_null());
  let spec = &stage.spec.spec;
  if spec["field"].is_null() {
    return Ok(manifest_curve);
  }
  let stage_curve = match parse_stage_field(spec)? {
    Field::Bn254 => Curve::Bn254,
    Field::Bls12381 => Curve::Bls12381,
    Field::Goldilocks => {
      return Err(
        "fri-verifier stage field must be \"bn254\" or \"bls12-381\"".into(),
      );
    },
  };
  if has_manifest_curve && stage_curve != manifest_curve {
    return Err(format!(
      "fri-verifier stage field {:?} differs from manifest curve {:?}",
      stage_curve.as_str(),
      manifest_curve.as_str()
    ));
  }
  Ok(stage_curve)
}

pub(super) fn run(stage: &Stage<'_>) -> Result<Handoff, Error> {
  let spec = &stage.spec.spec;
  let curve = resolve_gl_curve(stage)?;
  let entry_override = parse_optional_entry(spec)?;
  let advice_file = if spec["advice"].is_null() {
    None
  } else {
    Some(stage.product("advice")?)
  };
  let entry = entry_override.unwrap_or(compress_gl::ENTRY);
  if entry_override.is_some() || advice_file.is_some() {
    return match curve {
      Curve::Bn254 => run_custom_for::<Bn254>(
        stage,
        entry,
        advice_file.as_ref().map(|p| p.bytes.as_slice()),
      ),
      Curve::Bls12381 => run_custom_for::<Bls12381>(
        stage,
        entry,
        advice_file.as_ref().map(|p| p.bytes.as_slice()),
      ),
    };
  }
  match curve {
    Curve::Bn254 => run_for::<Bn254>(stage),
    Curve::Bls12381 => run_for::<Bls12381>(stage),
  }
}

#[allow(clippy::too_many_lines)]
fn run_for<F: AiurField>(stage: &Stage<'_>) -> Result<Handoff, Error> {
  let field = F::default();
  let spec = &stage.spec.spec;
  let started = Instant::now();
  let capacity = PackedCapacity {
    log_cap: u8::try_from(number(spec, "log_cap")?)
      .map_err(|e| e.to_string())?,
    quotient_degree: number(spec, "quotient_degree")?,
    lookup_quotient_budget: Some(number(spec, "lookup_budget")?),
  };
  let shards = number(spec, "gl_shards")?;
  let (min_saving, column_cost, node_cost) = (1usize << 20, 3600, 600);
  let setup = SetupConfig::from_env_for_curve(F::Curve::CURVE, false)
    .map_err(|e| e.to_string())?;
  let mut config = capacity.config_for::<F::Curve>(&setup)?;
  if spec["streaming"].as_bool() == Some(true) {
    config = config.with_streaming_lookups().with_streaming_quotient();
  }
  let setup_class = SetupClass::of(config.pcs().parameters());
  let srs_seconds = started.elapsed().as_secs_f64();

  let gl_file = stage.product("artifact")?;
  let gl_hash = blake3::hash(&gl_file.bytes);
  let gl_wrapper = compress_gl::Wrapper::<F>::from_bytes_for(
    &gl_file.bytes,
    gl_hash.as_bytes(),
  )?;
  let rom_file = stage.product("gl_rom")?;
  let rom_json: Value =
    serde_json::from_slice(&rom_file.bytes).map_err(|e| e.to_string())?;
  if rom_json["format"] != "ix-compress-gl-rom-1" {
    return Err("gl_rom is not an ix-compress-gl-rom-1 file".into());
  }
  let rom: Vec<(usize, usize)> =
    serde_json::from_value(rom_json["rom"].clone())
      .map_err(|e| e.to_string())?;
  // The pinned ROM capacities make the export execution-independent.
  let input = wide::grouped_input(
    gl_wrapper.plan(),
    capacity.cap_for::<F::Curve>()?,
    &rom,
    &gl_file.path,
    gl_hash.to_hex().as_str(),
    compress_gl::ENTRY,
  )?;
  let input_bytes =
    serde_json::to_vec_pretty(&input).map_err(|e| e.to_string())?;
  let export_field = match F::Curve::CURVE {
    Curve::Bn254 => None,
    Curve::Bls12381 => Some(Field::Bls12381),
  };
  let exported = stage.stages.exports.export_with_field(
    Kind::Wide,
    export_field,
    &input_bytes,
  )?;
  let layout =
    wide::Layout::<F::Curve>::load_for(&exported.layout(), &exported.fixed())?;

  let package_file = stage.product("wrap_package")?;
  let layout_file = stage.product("wrap_layout")?;
  let package = aiur::artifact::Package::decode(&package_file.bytes)?;
  let wrap_config: stark_verifier::compress_wrap::LayoutConfig =
    serde_json::from_slice(&layout_file.bytes).map_err(|e| e.to_string())?;
  let wrapper = stark_verifier::compress_wrap::Wrapper::for_layout_with(
    package,
    aiur::trace::stark::Parameters::default(),
    None,
    &wrap_config.layout,
    &WideSource(&stage.stages.exports),
  )?;
  wrap_config.check(&wrapper)?;
  let policy = compress_gl::WrapPolicy::new(&wrapper, &wrap_config.layout)?;
  *stage
    .stages
    .wrap_policy
    .lock()
    .unwrap_or_else(std::sync::PoisonError::into_inner) = Some(policy.clone());
  let ready_seconds = (super::unix_now() - stage.started).max(0.0);
  stage.reserve(1);

  let (wrapped, wait_seconds) = stage.input()?;
  stage.cancelled()?;
  let started = Instant::now();
  let root = &stage.stages.root;
  let (key, claims, proof) = (&wrapped.key, &wrapped.claims, &wrapped.proof);
  let gl_input = policy.admit(
    &wrapper,
    &wrap_config.layout,
    root.statement(),
    key,
    claims,
    proof,
  )?;
  let mut changed = claims.clone();
  *changed.last_mut().ok_or("empty wrapper claims")? ^= 1;
  let mut other = wrap_config.layout.clone();
  other.log_heights[1] += 1;
  let rejects = policy
    .admit(
      &wrapper,
      &wrap_config.layout,
      root.statement(),
      key,
      &changed,
      proof,
    )
    .is_err()
    && policy
      .admit(&wrapper, &other, root.statement(), key, claims, proof)
      .is_err();
  stage
    .stages
    .checks
    .set("gl_admission_rejects_changed_claim_and_layout", rejects);
  if !rejects {
    return Err("wrap admission accepted a changed claim or layout".into());
  }
  let wrap_report = json!({
    "config": layout_file.path,
    "grouping": wrap_config.grouping,
    "version": wrap_config.version,
    "policy": policy,
    "policy_blake3": blake3::Hash::from_bytes(policy.digest()?).to_hex().as_str(),
    "proof_wire_bytes": proof.len(),
    "proof_blake3": blake3::hash(proof).to_hex().as_str(),
    "admission_seconds": started.elapsed().as_secs_f64(),
    "admission_rejects_changed_claim_and_layout": true,
  });
  drop(wrapper);

  let started = Instant::now();
  let gl_execution = gl_wrapper.execute(&gl_input)?;
  let gl_execution_seconds = started.elapsed().as_secs_f64();
  stage.reserve(2);
  let gl_compiler = Compiler::with_lookup_budget(
    gl_wrapper.plan(),
    capacity.lookup_quotient_budget,
  )?;
  let gl_raw = gl_compiler.raw_row_counts(gl_execution.record())?;
  let started = Instant::now();
  let claim = gl_wrapper.plan().public_claim(
    compress_gl::ENTRY,
    &[field.zero(); 16],
    &[],
  )?;
  let wide_stage = wide::Stage::<F::Curve>::new(
    layout,
    &gl_compiler,
    gl_wrapper.plan(),
    &claim,
    capacity.lookup_quotient_budget,
  )?;
  if wide_stage.rom != rom {
    return Err(
      "the exported ROM tables differ from the requested capacities".into(),
    );
  }
  wide_stage.check_rom(&gl_raw)?;
  let wide_report = json!({
    "exporter": "stages",
    "exporter_blake3": stage.stages.exports.exporter_id(Kind::Wide),
    "export_dir": exported.dir,
    "cached": exported.cached,
    "seconds": exported.seconds,
    "rom": rom,
    "units_and_groups": wide_stage.function_circuits,
    "exported_graph_nodes": wide_stage.graph_nodes,
  });
  let copies =
    match pinned_copies(spec, &wide_stage.names, wide_stage.function_circuits)?
    {
      Some(pinned) => Some(pinned),
      None => Some(plan_copies_of(
        &wide_stage.inputs,
        wide_stage.function_circuits,
        &wide_stage.rows(&gl_raw),
        shards,
        min_saving,
        column_cost,
        node_cost,
      )),
    };
  let gl_prover = stage.gpu(|| {
    PackedGlProver::from_wide(
      &gl_wrapper,
      capacity,
      config.clone(),
      wide_stage,
      copies,
    )
  })?;
  let gl_key_seconds = started.elapsed().as_secs_f64();
  stage.write("gl-key.bin", gl_prover.key_bytes())?;
  let (names, gl_inputs, gl_heights, gl_raw) = match gl_prover.stage() {
    Some(s) => (
      s.names.clone(),
      s.inputs.as_slice(),
      s.rows(&gl_compiler.row_counts(gl_execution.record())?),
      s.rows(&gl_raw),
    ),
    None => return Err("the CompressGL prover lost its exported stage".into()),
  };
  let gl_cells = |rows: &[usize]| -> usize {
    gl_inputs.iter().zip(rows).map(|(i, &r)| i.main_width * r).sum()
  };
  let timings = gl_prover.system().config.pcs().timings();
  let (commit0, open0) = (timings.commit_seconds(), timings.open_seconds());
  let gl_proven = stage.gpu(|| gl_prover.prove(&gl_execution))?;
  let (gl_commit, gl_open) =
    (timings.commit_seconds() - commit0, timings.open_seconds() - open0);
  let mut changed = gl_proven.claim.clone();
  *changed.last_mut().ok_or("empty claim")? += field.one();
  let rejected = gl_prover.verify(&changed, &gl_proven.proof).is_err();
  stage.stages.checks.set("gl_native_rejects_changed_output", rejected);
  if !rejected {
    return Err("packed CompressGL accepted a changed output".into());
  }
  let (gl_peak, _) = super::rss();
  let gl_report = json!({
    "program": compress_gl::ENTRY,
    "curve": F::Curve::NAME,
    "artifact": gl_file.path,
    "artifact_blake3": gl_hash.to_hex().as_str(),
    "root_key_blake3": blake3::hash(&stage.stages.root_bytes[0]).to_hex().as_str(),
    "root_claims_blake3": blake3::hash(&stage.stages.root_bytes[1]).to_hex().as_str(),
    "root_proof_blake3": blake3::hash(&stage.stages.root_bytes[2]).to_hex().as_str(),
    "predecessor": "normalized CompressWrap proof",
    "wrap": wrap_report,
    "key_wire_bytes": gl_prover.key_bytes().len(),
    "key_blake3": blake3::hash(gl_prover.key_bytes()).to_hex().as_str(),
    "circuits": gl_prover.system().circuits.len(),
    "circuit_source": "wide_export",
    "wide_export": wide_report,
    "copies": gl_prover.copies().iter().enumerate().filter(|&(_, &k)| k > 1)
      .map(|(i, &k)| json!([names[i], k])).collect::<Vec<_>>(),
    "shards": gl_proven.shards.iter().map(|(c, h)| json!([names[*c], h])).collect::<Vec<_>>(),
    "proof_wire_bytes": gl_proven.source_proof.len(),
    "proof_blake3": blake3::hash(&gl_proven.source_proof).to_hex().as_str(),
    "native_accepts": true,
    "native_rejects_changed_output": true,
    "cells": {
      "main_cells_padded": gl_cells(&gl_heights),
      "main_cells_unpadded": gl_cells(&gl_raw),
      "main_cells_padded_sharded": gl_proven.main_cells,
      "instructions": gl_execution.record().instructions,
    },
    "seconds": {
      "execution": gl_execution_seconds,
      "key": gl_key_seconds,
      "trace": gl_proven.trace_seconds,
      "prove": gl_proven.proving_seconds,
      "pcs_commit": gl_commit,
      "pcs_open": gl_open,
      "verify": gl_proven.verification_seconds,
    },
    "peak_rss_bytes": gl_peak,
  });
  stage.write("gl/proof.bin", &gl_proven.source_proof)?;
  stage.write("gl/claims.bin", &gl_proven.source_claims)?;
  stage.write_json("gl/report.json", &gl_report)?;
  stage.write_json(
    "summary.json",
    &json!({
      "format": "ix-aiur-compress-gl-packed-chain-v1",
      "curve": F::Curve::NAME,
      "setup": setup_class.label(),
      "capacity": capacity,
      "streaming": spec["streaming"],
      "backend": if cfg!(feature = "cuda") { "cuda" } else { "cpu" },
      "seconds": {"srs": srs_seconds, "ready": ready_seconds, "wait": wait_seconds},
      "gl": gl_report,
    }),
  )?;
  stage.check_key("key", gl_prover.key_bytes())?;
  let handoff = Handoff {
    key: gl_prover.key_bytes().to_vec(),
    claims: gl_proven.source_claims,
    proof: gl_proven.source_proof,
    ..Handoff::default()
  };
  drop(gl_prover);
  drop(gl_execution);
  Ok(handoff)
}

#[cfg(test)]
mod tests {
  use super::{build_packed_system, pinned_copies};
  use crate::{
    aiur_backend::{
      AiurCurve, compress_bn::PackedCapacity, kzg_packed_advice as packed_wire,
    },
    kzg::{
      CurveScalar, Srs,
      curve::{Bls12381 as Bls12381Curve, Bn254 as Bn254Curve},
      packed_shplonk::PackedShplonkConfig,
    },
  };
  use ark_serialize::CanonicalSerialize;
  use multi_stark::{
    expr::Expr,
    lookup::Lookup,
    system::{CircuitInputs, System},
    traits::Field,
  };
  use p3_matrix::dense::RowMajorMatrix;
  use serde_json::json;
  use std::sync::Arc;

  fn canonical_packed_seed_suffix<C: AiurCurve>(
    system: &System<PackedShplonkConfig<C>>,
  ) -> ([u8; 32], [u8; 32], Vec<u8>) {
    let vk_digest = multi_stark::system::compute_vk_digest::<
      CurveScalar<C>,
      CurveScalar<C>,
    >(&system.circuits);
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"ix/packed-shplonk/system-key/v1\0");
    hasher.update(&vk_digest);
    hasher.update(&(system.preprocessed_indices.len() as u64).to_le_bytes());
    for idx in &system.preprocessed_indices {
      match idx {
        Some(i) => {
          hasher.update(&[1u8]);
          hasher.update(&(*i as u64).to_le_bytes());
        },
        None => {
          hasher.update(&[0u8]);
        },
      }
    }
    match &system.preprocessed_commit {
      Some(commit) => {
        hasher.update(&[1u8]);
        hasher.update(&(commit.matrices.len() as u64).to_le_bytes());
        for shape in &commit.matrices {
          hasher.update(&[shape.log_size, u8::from(shape.next_row)]);
          hasher.update(&shape.width.to_le_bytes());
        }
        hasher.update(&(commit.packs.len() as u64).to_le_bytes());
        for point in &commit.packs {
          let mut buf = Vec::with_capacity(C::G1_COMPRESSED_BYTES);
          point.serialize_compressed(&mut buf).unwrap();
          hasher.update(&buf);
        }
      },
      None => {
        hasher.update(&[0u8]);
      },
    }
    let key_digest = *hasher.finalize().as_bytes();
    let mut suffix = Vec::with_capacity(19 + 32 + 33);
    suffix.extend_from_slice(b"ix/aiur/kzg-key/v1\0");
    suffix.extend_from_slice(&key_digest);
    suffix.extend_from_slice(b"ix/multi-stark/packed-shplonk/v1\0");
    (vk_digest, key_digest, suffix)
  }

  fn check_build_packed_system_canonical_seed<C: AiurCurve>(with_fixed: bool) {
    let cap = 8usize;
    let srs = Arc::new(Srs::<C>::unsafe_dev_setup(cap, b"gl-build-packed"));
    let capacity = PackedCapacity {
      log_cap: 3,
      quotient_degree: 4,
      lookup_quotient_budget: None,
    };
    let config = PackedShplonkConfig::<C>::with_max_trace_len(srs, cap, 4);
    let func_circuit = CircuitInputs {
      main_width: 2,
      constraints: vec![
        Expr::main(0)
          * (Expr::main(0) - Expr::constant(CurveScalar::<C>::from_u64(1))),
      ],
      lookups: vec![Lookup::pull(
        Expr::main(0),
        vec![Expr::main(1), Expr::constant(CurveScalar::<C>::from_u64(11))],
      )],
      ..Default::default()
    };
    let table_circuit = CircuitInputs {
      main_width: 1,
      preprocessed: with_fixed.then(|| {
        RowMajorMatrix::new_col(vec![
          CurveScalar::<C>::from_u64(2),
          CurveScalar::<C>::from_u64(4),
        ])
      }),
      constraints: vec![
        Expr::main(0) - Expr::constant(CurveScalar::<C>::from_u64(7)),
      ],
      ..Default::default()
    };
    let inputs = vec![func_circuit, table_circuit];
    let copies = vec![2, 1];
    let (system, _pk, key_bytes, out_copies) = build_packed_system::<C>(
      inputs.clone(),
      1,
      capacity,
      config.clone(),
      Some(copies.clone()),
    )
    .unwrap();
    assert_eq!(out_copies, copies);
    let (vk_digest, key_digest, suffix) =
      canonical_packed_seed_suffix::<C>(&system);
    assert_eq!(system.vk_digest, vk_digest);
    assert_eq!(system.config.key_digest(), Some(&key_digest));
    assert!(system.config.transcript_seed().ends_with(&suffix));

    assert_eq!(&key_bytes[..8], packed_wire::KEY_MAGIC);
    let seed_len =
      u32::from_le_bytes(key_bytes[8..12].try_into().unwrap()) as usize;
    let embedded_seed = &key_bytes[12..12 + seed_len];
    assert_eq!(embedded_seed, system.config.transcript_seed());
    assert!(embedded_seed.ends_with(&suffix));

    let expanded: Vec<_> = inputs
      .into_iter()
      .zip(&copies)
      .flat_map(|(input, &k)| std::iter::repeat_n(input, k))
      .collect();
    let (unbound_sys, _) = System::new(config, expanded);
    let unbound_bytes =
      packed_wire::key_bytes_with_copies_for::<C>(&unbound_sys, &copies)
        .unwrap();
    assert_ne!(key_digest, *blake3::hash(&unbound_bytes).as_bytes());
  }

  #[test]
  fn build_packed_system_uses_canonical_bind_packed_system_key_suffix() {
    check_build_packed_system_canonical_seed::<Bn254Curve>(false);
    check_build_packed_system_canonical_seed::<Bn254Curve>(true);
    check_build_packed_system_canonical_seed::<Bls12381Curve>(false);
    check_build_packed_system_canonical_seed::<Bls12381Curve>(true);
  }

  #[test]
  fn gl_copies_pins_function_circuit_sharding_and_rejects_invalid_entries() {
    let names =
      vec!["fn_a".to_string(), "fn_b".to_string(), "rom_0".to_string()];
    assert_eq!(pinned_copies(&json!({}), &names, 2).unwrap(), None);
    assert_eq!(
      pinned_copies(&json!({"gl_copies": [["fn_b", 2]]}), &names, 2).unwrap(),
      Some(vec![1, 2, 1])
    );
    // Rejects unknown, non-function (ROM), duplicate, and zero counts.
    assert!(
      pinned_copies(&json!({"gl_copies": [["rom_0", 2]]}), &names, 2).is_err()
    );
    assert!(
      pinned_copies(&json!({"gl_copies": [["missing", 2]]}), &names, 2)
        .is_err()
    );
    assert!(
      pinned_copies(
        &json!({"gl_copies": [["fn_a", 2], ["fn_a", 2]]}),
        &names,
        2
      )
      .is_err()
    );
    assert!(
      pinned_copies(&json!({"gl_copies": [["fn_a", 0]]}), &names, 2).is_err()
    );
  }
}
