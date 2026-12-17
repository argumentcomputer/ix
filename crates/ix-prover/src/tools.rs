//! Stateless prover operations on program and system handles: proof
//! verification, verifying-key identity, execution-only checks and plans,
//! single-claim proving, and recursive range advice.
use crate::{
  PrepFailure,
  protocol::{Kind, Request},
  request::{
    IXVM_ENTRY, LazyAssumedCache, Leaf, LeafAdvice, RECURSIVE_ENTRIES,
    Uncharged, bind_advice, bind_advice_with_blobs, leaf_advice,
  },
  system::{Program, System},
};
use aiur::trace::stark::{BatchProof, planning};
use ix_common::address::Address;
use ixon::witness::WitnessRequest;
use serde_json::{Value, json};
use std::{path::Path, sync::Arc, time::Instant};

/// The prefix of a formal IxVM proof as stored in an `Ixon.Proof`.
pub const IXVM_MAGIC: &[u8] = b"IXAIUR2\0";

/// The default host budget in bytes ([`planning::default_budget`]), when
/// known, logical cores, and GPUs ([`planning::gpu_count`]).
pub fn resources() -> (Option<u64>, usize, usize) {
  (
    planning::default_budget(),
    std::thread::available_parallelism().map_or(1, usize::from),
    planning::gpu_count(),
  )
}

/// What a check or proof decided: whether its plan fits the budget, and how
/// a caller that splits claims should split this one.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Planned {
  pub fits: bool,
  /// Whether splitting the claim can help; false when the fixed tables
  /// alone exceed the budget.
  pub can_split: bool,
  pub suggested_parts: usize,
  pub generation_peak_bytes: u64,
  pub proving_peak_bytes: u64,
}

impl Planned {
  fn of(plan: &planning::BatchPlan, can_split: bool) -> Self {
    Self {
      fits: plan.fits,
      can_split,
      suggested_parts: plan.suggested_parts,
      generation_peak_bytes: plan.generation_peak_bytes,
      proving_peak_bytes: plan.proving_peak_bytes,
    }
  }
}

/// The result of one stateless job: its status (0, or 75 when no plan fits
/// the budget), what its plan decided (none for execution alone), and a
/// diagnostic report that callers render only when asked to.
pub struct Outcome {
  pub status: u32,
  pub plan: Option<Planned>,
  pub report: Value,
}

/// Verify `proof` of `entry(args)` against the system's circuits on the
/// CPU. An IxVM proof carries [`IXVM_MAGIC`]; a recursive proof is raw.
/// Returns the number of trace shards.
pub fn verify(
  system: &System,
  entry: &str,
  args: &[u64],
  proof: &[u8],
) -> Result<usize, String> {
  let (resolved_entry, bytes) = if ixvm::is_ixvm_entry(entry) {
    if args.len() != 8 {
      return Err("expected eight digest words".into());
    }
    let resolved =
      ixvm::resolve_invocation_entry(system.program().checked(), entry)?;
    (resolved, proof.strip_prefix(IXVM_MAGIC).ok_or("not a formal Aiur proof")?)
  } else if RECURSIVE_ENTRIES.contains(&entry) {
    if args.len() != 16 {
      return Err(
        "expected a recursive entrypoint with sixteen public digest words"
          .into(),
      );
    }
    (entry, proof)
  } else {
    return Err(format!("unknown verification entrypoint `{entry}`"));
  };
  system.verify(resolved_entry, args, bytes)
}

pub use crate::system::Identity;

/// The verifying key of a system and how its claims address it: the IxVM
/// claim entry, or the recursive program's first entry.
pub fn identity(system: &System, kind: Kind) -> Result<Identity, String> {
  match kind {
    Kind::Ixvm => {
      let entry = ixvm::resolve_entry(system.program().checked())?;
      system.identity(entry, 8)
    },
    Kind::Recursion => system.identity(system.program().first_entry()?, 16),
  }
}

fn decode_proof(bytes: &[u8]) -> Result<BatchProof, String> {
  let proof =
    aiur::trace::stark::decode_batch_proof(bytes).map_err(|e| e.to_string())?;
  if proof.to_bytes().map_err(|e| e.to_string())? != bytes
    || proof.proofs.is_empty()
  {
    return Err("noncanonical, empty or trailing proof bytes".into());
  }
  Ok(proof)
}

/// The number of trace shards of a raw (unprefixed) proof.
pub fn proof_shards(bytes: &[u8]) -> Result<usize, String> {
  Ok(decode_proof(bytes)?.proofs.len())
}

/// One node of a range plan. Leaves cover consecutive shards and carry
/// their proofs; inner nodes join two earlier nodes.
pub struct Range {
  pub lo: usize,
  pub hi: usize,
  pub children: Vec<usize>,
  pub statement: Vec<u8>,
  pub proofs: Vec<u8>,
}

/// Range advice for a raw proof: its preamble and a balanced plan of
/// ranges of at most `size` shards, children before parents. This produces
/// advice, never a verification result; the caller verifies the proof
/// first and the Aiur range circuit checks every statement again.
pub fn ranges(
  bytes: &[u8],
  size: usize,
) -> Result<(Vec<u8>, Vec<Range>), String> {
  use stark_key::range::{
    preamble_bytes, proofs_slice_bytes, range_residual, range_statement,
  };
  if size == 0 {
    return Err("range size must be positive".into());
  }
  let proof = decode_proof(bytes)?;
  let preamble = preamble_bytes(&proof)?;
  let digest = blake3::hash(&preamble);
  let mut nodes = Vec::new();
  let mut layer = Vec::new();
  for lo in (0..proof.proofs.len()).step_by(size) {
    let hi = lo.saturating_add(size).min(proof.proofs.len());
    layer.push((nodes.len(), lo, hi));
    nodes.push(Range {
      lo,
      hi,
      children: Vec::new(),
      statement: Vec::new(),
      proofs: proofs_slice_bytes(&proof, lo, hi)?,
    });
  }
  while layer.len() > 1 {
    let mut next = Vec::new();
    for pair in layer.chunks(2) {
      let [(left, lo, _), (right, _, hi)] = pair else {
        next.push(pair[0]);
        continue;
      };
      next.push((nodes.len(), *lo, *hi));
      nodes.push(Range {
        lo: *lo,
        hi: *hi,
        children: vec![*left, *right],
        statement: Vec::new(),
        proofs: Vec::new(),
      });
    }
    layer = next;
  }
  for node in &mut nodes {
    if proof.proofs[node.lo..node.hi]
      .iter()
      .any(|p| p.intermediate_accumulators.is_empty())
    {
      return Err("range contains a shard without accumulators".into());
    }
    node.statement = range_statement(
      digest.as_bytes(),
      node.lo,
      node.hi,
      range_residual(&proof, node.lo, node.hi),
    );
  }
  Ok((preamble, nodes))
}

fn bind_error(failure: PrepFailure) -> String {
  match failure {
    PrepFailure::Other(error) => error,
    PrepFailure::Resource(error) => error.to_string(),
  }
}

struct ExecutedRequest {
  entry: String,
  args: Vec<<crate::Field as aiur::field::FieldBackend>::Element>,
  report: serde_json::Map<String, Value>,
  record: aiur::Execution<crate::Field>,
  ran: &'static str,
}

/// Bind and execute `request`, applying optional `IX_LAZY_ASSUMED_CACHE` or
/// self-contained Channel-8 demand extraction (`FinalTrieLocator`) for compiled
/// `IxVM` leaf/sub-shard requests.
fn bind_and_run(
  program: &Program,
  kind: Kind,
  request: &Request,
) -> Result<ExecutedRequest, String> {
  if kind == Kind::Ixvm
    && let Request::Leaf { env, leaf, expected } = request
  {
    let cached_assumed = match std::env::var("IX_LAZY_ASSUMED_CACHE") {
      Ok(path) if !path.is_empty() => {
        let mut claim_bytes = Vec::new();
        expected.put(&mut claim_bytes);
        LazyAssumedCache::load(Path::new(&path))?
          .get(Address::hash(&claim_bytes).as_bytes())
      },
      Ok(_) | Err(std::env::VarError::NotPresent) => None,
      Err(error) => return Err(format!("IX_LAZY_ASSUMED_CACHE: {error}")),
    };
    let uses_params = ixvm::uses_params_channels(program.checked());
    let auto_locator = if cached_assumed.is_none()
      && crate::lazy_assumed::auto_lazy_assumed_enabled()
    {
      program.final_trie_locator()
    } else {
      None
    };
    if cached_assumed.is_some()
      || auto_locator.is_some()
      || (uses_params && crate::lazy_assumed::auto_lazy_assumed_enabled())
    {
      let mut report = serde_json::Map::new();
      let assume_binding =
        expected.context().is_some_and(|c| c.binding_assumed);
      let owned = match leaf {
        Leaf::Check(target) => env.owned(std::slice::from_ref(target))?,
        Leaf::Shard(blocks) => {
          let owned = env.owned(blocks)?;
          report.insert("owned_constants".into(), json!(owned.len()));
          owned
        },
      };
      let witness_req = match leaf {
        Leaf::Check(target) => WitnessRequest::Check { target, assume_binding },
        Leaf::Shard(_) => WitnessRequest::ShardCheckEnv {
          owned: &owned,
          inert: env.inert(),
          assume_binding,
        },
      };
      let LeafAdvice { args, advice, scope_constants } = leaf_advice(
        env.env(),
        witness_req,
        expected,
        program.checked().field(),
        &Uncharged,
        &mut report,
      )
      .map_err(bind_error)?;
      let cached_roles: std::cell::OnceCell<crate::lazy_assumed::RoleMaps> =
        std::cell::OnceCell::new();
      let role_maps = || {
        cached_roles
          .get_or_init(|| crate::lazy_assumed::RoleMaps::extract(env.env()))
      };
      if let Some(needed) = cached_assumed {
        let (consts, blobs) = if uses_params {
          let roles = role_maps();
          let (c, b) = crate::lazy_assumed::expand_params_filter_with_roles(
            env.env(),
            roles,
            (*needed).clone(),
          );
          (Arc::new(c), Some(b))
        } else {
          (needed, None)
        };
        let bound = bind_advice_with_blobs(
          program.checked(),
          program.prepared_advice(),
          Some(consts),
          blobs.as_ref(),
          Kind::Ixvm,
          IXVM_ENTRY.to_owned(),
          &args,
          &advice,
          &Uncharged,
          report,
        )
        .map_err(bind_error)?;
        let (record, ran) = run(program, &bound)?;
        return Ok(ExecutedRequest {
          entry: bound.entry,
          args: bound.args,
          report: bound.report,
          record,
          ran,
        });
      }
      // For `--params-entry` compiled IxVM (`PureVerify`), compute the static
      // maximal `(consts, blobs)` scope reachable from the claim's roots so
      // unrelated `binding_roots` and `primitive_addresses` are never loaded
      // upfront into `VerifyParams`. Self-contained `Check` claims have no
      // assumptions to prune further and run in a single sound pass.
      let mut static_scope = if uses_params {
        let roles = role_maps();
        let (sc, sb) = match leaf {
          Leaf::Check(target) => crate::lazy_assumed::pure_verify_static_scope(
            env.env(),
            roles,
            std::slice::from_ref(target),
          ),
          Leaf::Shard(_) => {
            crate::lazy_assumed::pure_verify_shard_static_scope(
              env.env(),
              roles,
              &owned,
            )
          },
        };
        Some((Arc::new(sc), sb))
      } else {
        None
      };
      if uses_params && matches!(leaf, Leaf::Check(_)) {
        if let Some((ref sc, ref sb)) = static_scope {
          let bound = bind_advice_with_blobs(
            program.checked(),
            program.prepared_advice(),
            Some(Arc::clone(sc)),
            Some(sb),
            Kind::Ixvm,
            IXVM_ENTRY.to_owned(),
            &args,
            &advice,
            &Uncharged,
            report.clone(),
          )
          .map_err(bind_error)?;
          if let Ok((record, ran)) = run(program, &bound)
            && record.output.is_empty()
          {
            return Ok(ExecutedRequest {
              entry: bound.entry,
              args: bound.args,
              report: bound.report,
              record,
              ran,
            });
          }
        }
        let bound = bind_advice(
          program.checked(),
          program.prepared_advice(),
          None,
          Kind::Ixvm,
          IXVM_ENTRY.to_owned(),
          &args,
          &advice,
          &Uncharged,
          report,
        )
        .map_err(bind_error)?;
        let (record, ran) = run(program, &bound)?;
        return Ok(ExecutedRequest {
          entry: bound.entry,
          args: bound.args,
          report: bound.report,
          record,
          ran,
        });
      }
      let Some(locator) = auto_locator else {
        let (sc, sb) = match &static_scope {
          Some((c, b)) => (Some(Arc::clone(c)), Some(b)),
          None => (None, None),
        };
        let bound = bind_advice_with_blobs(
          program.checked(),
          program.prepared_advice(),
          sc,
          sb,
          Kind::Ixvm,
          IXVM_ENTRY.to_owned(),
          &args,
          &advice,
          &Uncharged,
          report.clone(),
        )
        .map_err(bind_error)?;
        if let Ok((record, ran)) = run(program, &bound)
          && record.output.is_empty()
        {
          return Ok(ExecutedRequest {
            entry: bound.entry,
            args: bound.args,
            report: bound.report,
            record,
            ran,
          });
        }
        let bound = bind_advice(
          program.checked(),
          program.prepared_advice(),
          None,
          Kind::Ixvm,
          IXVM_ENTRY.to_owned(),
          &args,
          &advice,
          &Uncharged,
          report,
        )
        .map_err(bind_error)?;
        let (record, ran) = run(program, &bound)?;
        return Ok(ExecutedRequest {
          entry: bound.entry,
          args: bound.args,
          report: bound.report,
          record,
          ran,
        });
      };
      let (eager_consts, eager_blobs) = match &static_scope {
        Some((c, b)) => (Some(Arc::clone(c)), Some(b)),
        None => (None, None),
      };
      let mut bound_eager = bind_advice_with_blobs(
        program.checked(),
        program.prepared_advice(),
        eager_consts,
        eager_blobs,
        Kind::Ixvm,
        IXVM_ENTRY.to_owned(),
        &args,
        &advice,
        &Uncharged,
        report.clone(),
      )
      .map_err(bind_error)?;
      let mut effective_scope = static_scope
        .as_ref()
        .map_or(scope_constants, |(c, _)| scope_constants.min(c.len()));
      let use_fast_demand = crate::lazy_assumed::fast_demand_for_claim(
        program.executor().is_native(),
        owned.len(),
        effective_scope,
      );
      if use_fast_demand {
        let t_demand = Instant::now();
        let demand_attempt =
          run_demand(program, &bound_eager, locator.demand_plan());
        let demand_exec_ms = t_demand.elapsed().as_secs_f64() * 1_000.0;
        let hit_frame_depth = demand_attempt
          .as_ref()
          .err()
          .is_some_and(|err| is_demand_frame_depth_error(err));
        let needs_full_retry = !hit_frame_depth
          && match &demand_attempt {
            Ok((rec, _)) => !rec.output.is_empty(),
            Err(_) => true,
          };
        let (demand_attempt, demand_exec_ms) = if needs_full_retry
          && uses_params
          && matches!(leaf, Leaf::Shard(_))
        {
          let reason = match &demand_attempt {
            Ok(_) => "verifier returned a value".to_owned(),
            Err(err) => err.clone(),
          };
          drop(demand_attempt);
          drop(bound_eager);
          eprintln!(
            "[ix-prover] shard static scope rejected in fast-demand (owned={}, scope={effective_scope}): {reason}; retrying with full static scope",
            owned.len(),
          );
          let roles = role_maps();
          let (full_c, full_b) = crate::lazy_assumed::pure_verify_static_scope(
            env.env(),
            roles,
            &owned,
          );
          let full_c = Arc::new(full_c);
          effective_scope = scope_constants.min(full_c.len());
          bound_eager = bind_advice_with_blobs(
            program.checked(),
            program.prepared_advice(),
            Some(Arc::clone(&full_c)),
            Some(&full_b),
            Kind::Ixvm,
            IXVM_ENTRY.to_owned(),
            &args,
            &advice,
            &Uncharged,
            report.clone(),
          )
          .map_err(bind_error)?;
          static_scope = Some((full_c, full_b));
          let t_full = Instant::now();
          let full_attempt =
            run_demand(program, &bound_eager, locator.demand_plan());
          let full_exec_ms = t_full.elapsed().as_secs_f64() * 1_000.0;
          (full_attempt, demand_exec_ms + full_exec_ms)
        } else {
          (demand_attempt, demand_exec_ms)
        };
        let demand_rec = match demand_attempt {
          Ok((rec, _)) if rec.output.is_empty() => rec,
          Ok((rec, _)) => {
            // Never hand a DemandExecution to callers expecting a sound Execution:
            // run the sound eager execution directly to return its exact record.
            drop(rec);
            let (eager_rec, eager_ran) = run(program, &bound_eager)?;
            bound_eager
              .report
              .insert("ch8_demand_exec_ms".into(), json!(demand_exec_ms));
            return Ok(ExecutedRequest {
              entry: bound_eager.entry,
              args: bound_eager.args,
              report: bound_eager.report,
              record: eager_rec,
              ran: eager_ran,
            });
          },
          Err(err) if is_demand_frame_depth_error(&err) => {
            eprintln!(
              "[ix-prover] fast-demand hit frame-depth cap ({err}); falling back to sound eager execution"
            );
            let (eager_rec, eager_ran) = run(program, &bound_eager)?;
            bound_eager
              .report
              .insert("ch8_demand_exec_ms".into(), json!(demand_exec_ms));
            return Ok(ExecutedRequest {
              entry: bound_eager.entry,
              args: bound_eager.args,
              report: bound_eager.report,
              record: eager_rec,
              ran: eager_ran,
            });
          },
          Err(err) => {
            return Err(format!("fast demand execution failed: {err}"));
          },
        };
        let roles = role_maps();
        let extracted = locator.extract_needed_assumed_demand(
          program.checked().field(),
          env.env(),
          roles,
          &owned,
          &demand_rec,
        );
        drop(demand_rec);
        if crate::lazy_assumed::verify_fast_demand_enabled() {
          let (eager_rec, _) = run(program, &bound_eager)?;
          let eager_extracted = locator.extract_needed_assumed(
            program.checked().field(),
            env.env(),
            roles,
            &owned,
            &eager_rec,
          );
          drop(eager_rec);
          crate::lazy_assumed::verify_demand_parity(
            &extracted,
            &eager_extracted,
          )?;
        }
        let demanded_raw = extracted.demanded_raw;
        let installed_count = extracted.installed_count;
        let (lean_consts, lean_blobs) = if uses_params {
          let (c, b) = crate::lazy_assumed::expand_params_filter_with_roles(
            env.env(),
            roles,
            extracted.needed,
          );
          (c, Some(b))
        } else {
          (extracted.needed, None)
        };
        let closed_count = lean_consts.len();
        let prune_base = if uses_params {
          effective_scope.max(installed_count)
        } else {
          installed_count
        };
        let use_lazy = prune_base > 0
          && closed_count.saturating_mul(100) < prune_base.saturating_mul(95);
        drop(bound_eager);

        // Pass 2 ALWAYS runs full sound execution.
        let (pass2_consts, pass2_blobs) = if use_lazy {
          (Some(Arc::new(lean_consts)), lean_blobs.as_ref())
        } else {
          match &static_scope {
            Some((c, b)) => (Some(Arc::clone(c)), Some(b)),
            None => (None, None),
          }
        };
        let mut bound_lean = bind_advice_with_blobs(
          program.checked(),
          program.prepared_advice(),
          pass2_consts,
          pass2_blobs,
          Kind::Ixvm,
          IXVM_ENTRY.to_owned(),
          &args,
          &advice,
          &Uncharged,
          report.clone(),
        )
        .map_err(bind_error)?;
        let t_lean = Instant::now();
        let lean_res = run(program, &bound_lean);
        let lean_exec_ms = t_lean.elapsed().as_secs_f64() * 1_000.0;
        let total_exec_ms = demand_exec_ms + lean_exec_ms;
        match lean_res {
          Ok((lean_rec, lean_ran)) if lean_rec.output.is_empty() => {
            let mode =
              if use_lazy { "fast-demand" } else { "fast-demand->eager" };
            eprintln!(
              "[ix-prover] self-contained ch8 ({mode}): demanded {demanded_raw}/{installed_count} installed -> {closed_count} closed (demand={demand_exec_ms:.1}ms, lean={lean_exec_ms:.1}ms, total={total_exec_ms:.1}ms)"
            );
            bound_lean
              .report
              .insert("ch8_demand_exec_ms".into(), json!(demand_exec_ms));
            bound_lean
              .report
              .insert("ch8_lean_exec_ms".into(), json!(lean_exec_ms));
            bound_lean
              .report
              .insert("ch8_total_exec_ms".into(), json!(total_exec_ms));
            bound_lean
              .report
              .insert("ch8_demanded_raw".into(), json!(demanded_raw));
            bound_lean
              .report
              .insert("ch8_installed_count".into(), json!(installed_count));
            bound_lean
              .report
              .insert("ch8_closed_count".into(), json!(closed_count));
            return Ok(ExecutedRequest {
              entry: bound_lean.entry,
              args: bound_lean.args,
              report: bound_lean.report,
              record: lean_rec,
              ran: lean_ran,
            });
          },
          other => {
            let msg = match other {
              Ok(_) => "claim verifier returned a value".to_owned(),
              Err(e) => e,
            };
            if use_lazy {
              eprintln!(
                "[ix-prover] self-contained ch8 lean retry -> eager (demand={demand_exec_ms:.1}ms, lean={lean_exec_ms:.1}ms): {msg}"
              );
              let (retry_consts, retry_blobs) = match &static_scope {
                Some((c, b)) => (Some(Arc::clone(c)), Some(b)),
                None => (None, None),
              };
              let bound_retry = bind_advice_with_blobs(
                program.checked(),
                program.prepared_advice(),
                retry_consts,
                retry_blobs,
                Kind::Ixvm,
                IXVM_ENTRY.to_owned(),
                &args,
                &advice,
                &Uncharged,
                report,
              )
              .map_err(bind_error)?;
              let (rec, ran) = run(program, &bound_retry)?;
              return Ok(ExecutedRequest {
                entry: bound_retry.entry,
                args: bound_retry.args,
                report: bound_retry.report,
                record: rec,
                ran,
              });
            }
            return Err(format!(
              "self-contained ch8 lean re-exec failed (demand={demand_exec_ms:.1}ms, lean={lean_exec_ms:.1}ms, total={total_exec_ms:.1}ms): {msg}"
            ));
          },
        }
      }
      let t_demand = Instant::now();
      let eager_attempt = run(program, &bound_eager);
      let demand_exec_ms = t_demand.elapsed().as_secs_f64() * 1_000.0;
      let needs_full_retry = match &eager_attempt {
        Ok((rec, _)) => !rec.output.is_empty(),
        Err(_) => true,
      };
      let (
        mut bound_eager,
        eager_rec,
        eager_ran,
        demand_exec_ms,
        effective_scope,
      ) = if needs_full_retry && uses_params && matches!(leaf, Leaf::Shard(_)) {
        let reason = match &eager_attempt {
          Ok(_) => "verifier returned a value".to_owned(),
          Err(err) => err.clone(),
        };
        drop(eager_attempt);
        eprintln!(
          "[ix-prover] shard static scope rejected (owned={}, scope={effective_scope}): {reason}; retrying with full static scope",
          owned.len(),
        );
        drop(bound_eager);
        let roles = role_maps();
        let (full_c, full_b) = crate::lazy_assumed::pure_verify_static_scope(
          env.env(),
          roles,
          &owned,
        );
        let full_scope = scope_constants.min(full_c.len());
        let bound_full = bind_advice_with_blobs(
          program.checked(),
          program.prepared_advice(),
          Some(Arc::new(full_c)),
          Some(&full_b),
          Kind::Ixvm,
          IXVM_ENTRY.to_owned(),
          &args,
          &advice,
          &Uncharged,
          report.clone(),
        )
        .map_err(bind_error)?;
        let t_full = Instant::now();
        let (full_rec, full_ran) = run(program, &bound_full)?;
        let full_exec_ms = t_full.elapsed().as_secs_f64() * 1_000.0;
        (
          bound_full,
          full_rec,
          full_ran,
          demand_exec_ms + full_exec_ms,
          full_scope,
        )
      } else {
        let (eager_rec, eager_ran) = eager_attempt?;
        (bound_eager, eager_rec, eager_ran, demand_exec_ms, effective_scope)
      };
      if !eager_rec.output.is_empty() {
        bound_eager
          .report
          .insert("ch8_demand_exec_ms".into(), json!(demand_exec_ms));
        return Ok(ExecutedRequest {
          entry: bound_eager.entry,
          args: bound_eager.args,
          report: bound_eager.report,
          record: eager_rec,
          ran: eager_ran,
        });
      }
      let skip_extract = effective_scope > 0
        && owned.len().saturating_mul(100)
          >= effective_scope
            .saturating_mul(crate::lazy_assumed::EAGER_REEXEC_MAX_CLOSED_PCT)
        && {
          let unique_owned: std::collections::HashSet<&[u8; 32]> =
            owned.iter().map(Address::as_bytes).collect();
          unique_owned.len().saturating_mul(100)
            >= effective_scope
              .saturating_mul(crate::lazy_assumed::EAGER_REEXEC_MAX_CLOSED_PCT)
        };
      if skip_extract {
        eprintln!(
          "[ix-prover] self-contained ch8: kept eager (skipped extract, owned={}/{effective_scope}, demand={demand_exec_ms:.1}ms, total={demand_exec_ms:.1}ms)",
          owned.len(),
        );
        bound_eager
          .report
          .insert("ch8_demand_exec_ms".into(), json!(demand_exec_ms));
        bound_eager.report.insert("ch8_lean_exec_ms".into(), json!(0.0));
        bound_eager
          .report
          .insert("ch8_total_exec_ms".into(), json!(demand_exec_ms));
        return Ok(ExecutedRequest {
          entry: bound_eager.entry,
          args: bound_eager.args,
          report: bound_eager.report,
          record: eager_rec,
          ran: eager_ran,
        });
      }
      let roles = role_maps();
      let extracted = match locator.extract_needed_assumed_if_prunable(
        program.checked().field(),
        env.env(),
        roles,
        &owned,
        &eager_rec,
        crate::lazy_assumed::EAGER_REEXEC_MAX_CLOSED_PCT,
      ) {
        crate::lazy_assumed::EagerExtractOutcome::KeepEager {
          demanded_raw,
          installed_count,
          lower_bound_closed,
        } => {
          eprintln!(
            "[ix-prover] self-contained ch8: demanded {demanded_raw}/{installed_count} installed -> >={lower_bound_closed} closed (kept eager fast-exit, demand={demand_exec_ms:.1}ms, total={demand_exec_ms:.1}ms)",
          );
          bound_eager
            .report
            .insert("ch8_demand_exec_ms".into(), json!(demand_exec_ms));
          bound_eager.report.insert("ch8_lean_exec_ms".into(), json!(0.0));
          bound_eager
            .report
            .insert("ch8_total_exec_ms".into(), json!(demand_exec_ms));
          bound_eager
            .report
            .insert("ch8_demanded_raw".into(), json!(demanded_raw));
          bound_eager
            .report
            .insert("ch8_installed_count".into(), json!(installed_count));
          bound_eager
            .report
            .insert("ch8_closed_count".into(), json!(lower_bound_closed));
          return Ok(ExecutedRequest {
            entry: bound_eager.entry,
            args: bound_eager.args,
            report: bound_eager.report,
            record: eager_rec,
            ran: eager_ran,
          });
        },
        crate::lazy_assumed::EagerExtractOutcome::Prunable(e) => e,
      };
      let (lean_consts, lean_blobs) = if uses_params {
        let (c, b) = crate::lazy_assumed::expand_params_filter_with_roles(
          env.env(),
          roles,
          extracted.needed,
        );
        (c, Some(b))
      } else {
        (extracted.needed, None)
      };
      let closed_count = lean_consts.len();
      let prune_base = extracted.installed_count;
      if prune_base > 0
        && closed_count.saturating_mul(100)
          < prune_base
            .saturating_mul(crate::lazy_assumed::EAGER_REEXEC_MAX_CLOSED_PCT)
      {
        let demanded_raw = extracted.demanded_raw;
        let installed_count = extracted.installed_count;
        drop(eager_rec);
        drop(bound_eager);
        let mut bound_lean = bind_advice_with_blobs(
          program.checked(),
          program.prepared_advice(),
          Some(Arc::new(lean_consts)),
          lean_blobs.as_ref(),
          Kind::Ixvm,
          IXVM_ENTRY.to_owned(),
          &args,
          &advice,
          &Uncharged,
          report.clone(),
        )
        .map_err(bind_error)?;
        let t_lean = Instant::now();
        let lean_res = run(program, &bound_lean);
        let lean_exec_ms = t_lean.elapsed().as_secs_f64() * 1_000.0;
        let total_exec_ms = demand_exec_ms + lean_exec_ms;
        match lean_res {
          Ok((lean_rec, lean_ran)) if lean_rec.output.is_empty() => {
            eprintln!(
              "[ix-prover] self-contained ch8: demanded {demanded_raw}/{installed_count} installed -> {closed_count} closed (demand={demand_exec_ms:.1}ms, lean={lean_exec_ms:.1}ms, total={total_exec_ms:.1}ms)"
            );
            bound_lean
              .report
              .insert("ch8_demand_exec_ms".into(), json!(demand_exec_ms));
            bound_lean
              .report
              .insert("ch8_lean_exec_ms".into(), json!(lean_exec_ms));
            bound_lean
              .report
              .insert("ch8_total_exec_ms".into(), json!(total_exec_ms));
            bound_lean
              .report
              .insert("ch8_demanded_raw".into(), json!(demanded_raw));
            bound_lean
              .report
              .insert("ch8_installed_count".into(), json!(installed_count));
            bound_lean
              .report
              .insert("ch8_closed_count".into(), json!(closed_count));
            return Ok(ExecutedRequest {
              entry: bound_lean.entry,
              args: bound_lean.args,
              report: bound_lean.report,
              record: lean_rec,
              ran: lean_ran,
            });
          },
          other => {
            let msg = match other {
              Ok(_) => "claim verifier returned a value".to_owned(),
              Err(e) => e,
            };
            eprintln!(
              "[ix-prover] self-contained ch8 lean retry -> eager (demand={demand_exec_ms:.1}ms, lean={lean_exec_ms:.1}ms): {msg}"
            );
            let (retry_consts, retry_blobs) = match &static_scope {
              Some((c, b)) => (Some(Arc::clone(c)), Some(b)),
              None => (None, None),
            };
            let bound_retry = bind_advice_with_blobs(
              program.checked(),
              program.prepared_advice(),
              retry_consts,
              retry_blobs,
              Kind::Ixvm,
              IXVM_ENTRY.to_owned(),
              &args,
              &advice,
              &Uncharged,
              report,
            )
            .map_err(bind_error)?;
            let (rec, ran) = run(program, &bound_retry)?;
            return Ok(ExecutedRequest {
              entry: bound_retry.entry,
              args: bound_retry.args,
              report: bound_retry.report,
              record: rec,
              ran,
            });
          },
        }
      }
      eprintln!(
        "[ix-prover] self-contained ch8: demanded {}/{} installed -> {} closed (kept eager, demand={demand_exec_ms:.1}ms, total={demand_exec_ms:.1}ms)",
        extracted.demanded_raw, extracted.installed_count, closed_count,
      );
      bound_eager
        .report
        .insert("ch8_demand_exec_ms".into(), json!(demand_exec_ms));
      bound_eager.report.insert("ch8_lean_exec_ms".into(), json!(0.0));
      bound_eager
        .report
        .insert("ch8_total_exec_ms".into(), json!(demand_exec_ms));
      bound_eager
        .report
        .insert("ch8_demanded_raw".into(), json!(extracted.demanded_raw));
      bound_eager
        .report
        .insert("ch8_installed_count".into(), json!(extracted.installed_count));
      bound_eager.report.insert("ch8_closed_count".into(), json!(closed_count));
      return Ok(ExecutedRequest {
        entry: bound_eager.entry,
        args: bound_eager.args,
        report: bound_eager.report,
        record: eager_rec,
        ran: eager_ran,
      });
    }
  }
  let bound = crate::request::bind(
    program.checked(),
    program.prepared_advice(),
    kind,
    request,
    &Uncharged,
  )
  .map_err(bind_error)?;
  let (record, ran) = run(program, &bound)?;
  Ok(ExecutedRequest {
    entry: bound.entry,
    args: bound.args,
    report: bound.report,
    record,
    ran,
  })
}

/// Execute an IxVM claim on the system's program without proving it.
/// Returns the job status (0) and a report with the record's circuit
/// statistics; a rejected claim is an error.
pub fn execute(system: &System, request: &Request) -> Result<Outcome, String> {
  let program = system.program();
  let start = Instant::now();
  // The span also closes when binding or execution fails, so a rejected
  // claim still records its time; a check that fails before reaching this
  // call records no `aiur/execute` span at all.
  let kind =
    if program.first_entry().is_ok_and(|e| RECURSIVE_ENTRIES.contains(&e)) {
      Kind::Recursion
    } else {
      Kind::Ixvm
    };
  let ExecutedRequest { report: bound_report, record: result, ran, .. } =
    tracing_texray::examine(tracing::info_span!("aiur/execute"))
      .in_scope(|| bind_and_run(program, kind, request))?;
  if !result.output.is_empty() {
    return Err("claim verifier returned a value".into());
  }
  let seconds = start.elapsed().as_secs_f64();
  println!(
    "executed claim in {seconds:.3}s ({} queries, {} instructions; {})",
    result.queries.len(),
    result.instructions,
    if program.deferred_checks().is_some() {
      "deferred assertions enforced"
    } else {
      "runtime_check: false assertions skipped"
    }
  );
  let mut report = json!({"deferred_checks":program.deferred_checks(), "execution_seconds":seconds, "queries":result.queries.len(),
    "instructions":result.instructions, "executor":ran,
    "execution_statistics":system.verifier().execution_statistics(&result)});
  for (key, value) in bound_report {
    report[key] = value;
  }
  Ok(Outcome { status: 0, plan: None, report })
}

/// Execute an IxVM claim and plan its proof within the RAM budget, without
/// proving. Returns the job status (0, or 75 when the fixed tables alone
/// exceed the budget) and a report; a rejected claim is an error.
pub fn plan(
  system: &System,
  request: &Request,
  options: &planning::Options,
) -> Result<Outcome, String> {
  options.validate()?;
  let program = system.program();
  crate::register_compiled_traces();
  let backend = system.prover(options.device)?;
  // The resident program, system and proving setup all count against the
  // budget's static floor.
  let static_resident = planning::resident_memory();
  let fixed = backend.plan_fixed(options, static_resident)?;
  if !fixed.fits {
    let report = json!({"plan":fixed, "can_split":false, "verified":false,
      "error":"budget is below the estimated artifact and fixed-table floor"});
    println!("{report}");
    return Ok(Outcome {
      status: 0,
      plan: Some(Planned::of(&fixed, false)),
      report,
    });
  }
  let start = Instant::now();
  let ExecutedRequest { report: bound_report, record, ran, .. } =
    bind_and_run(program, Kind::Ixvm, request)?;
  let execute = start.elapsed().as_secs_f64();
  if !record.output.is_empty() {
    return Err("claim verifier returned a value".into());
  }
  let batch = backend.plan_batch(&record, options)?;
  #[cfg(feature = "cuda")]
  if std::env::var_os("AIUR_SHARD_IMAGE_REPORT").is_some() {
    let layout = batch.layout.as_ref().ok_or("plan has no shard layout")?;
    eprintln!(
      "[aiur] shard images {}",
      backend.shard_image_report(&record, layout)?
    );
  }
  let mut report = json!({"deferred_checks":program.deferred_checks(), "plan":batch, "execution_seconds":execute,
    "storage":record.storage_usage(),
    "execution_statistics":backend.execution_statistics(&record),
    "queries":record.queries.len(), "instructions":record.instructions,
    "executor":ran, "verified":false});
  for (key, value) in bound_report {
    report[key] = value;
  }
  if let Some(path) = std::env::var_os("AIUR_INDEX_SIZES_OUT") {
    std::fs::write(path, record.index_sizes())
      .map_err(|e| format!("cannot write index sizes: {e}"))?;
  }
  if std::env::var_os("AIUR_RECORD_DIGEST").is_some() {
    report["record_digest"] =
      aiur::native::record_digest(&record).to_string().into();
  }
  println!("{report}");
  Ok(Outcome { status: 0, plan: Some(Planned::of(&batch, true)), report })
}

/// Prove one IxVM claim with no controller: execute it, plan its proof
/// within `options` (device and RAM budget), prove it on `threads` threads
/// (0: the current pool) and write the proof next to `output`. Returns the
/// status (0, or 75 when no trace-shard plan fits) and a report; a rejected
/// claim is an error.
pub fn prove(
  system: &System,
  request: &Request,
  options: &planning::Options,
  output: &Path,
  threads: usize,
) -> Result<Outcome, String> {
  options.validate()?;
  let program = system.program();
  crate::register_compiled_traces();
  let mut backend = system.prover(options.device)?;
  backend.set_host_workspace_bytes(options.max_ram_bytes.map(|b| b / 4));
  backend.set_host_ram_limit_bytes(options.max_ram_bytes);
  if let Some(dir) = crate::aggregate::resolve_prover_spill_dir()? {
    backend.set_spill_dir(Some(dir));
  }
  let start = Instant::now();
  let ExecutedRequest { entry, args, report: bound_report, record, ran } =
    bind_and_run(program, Kind::Ixvm, request)?;
  if !record.output.is_empty() {
    return Err("claim verifier returned a value".into());
  }
  let mut report = json!({"execution_seconds":start.elapsed().as_secs_f64(),
    "executor":ran, "instructions":record.instructions,
    "execution_statistics":backend.execution_statistics(&record),
    "parameters":backend.parameters(),
    "conjectured_security_bits":backend.parameters().conjectured_bits(),
    "queries":record.queries.len(), "verified":false});
  for (key, value) in &bound_report {
    report[key] = value.clone();
  }
  let batch = backend.plan_batch(&record, options)?;
  report["plan"] = serde_json::to_value(&batch).map_err(|e| e.to_string())?;
  let planned = Planned::of(&batch, true);
  if !batch.fits {
    report["can_split"] = true.into();
    crate::output::report(output, Kind::Ixvm, &report)?;
    return Ok(Outcome { status: 75, plan: Some(planned), report });
  }
  let layout = batch
    .layout
    .as_ref()
    .ok_or("the proving plan has no incremental layout")?;
  let prove = || {
    backend.prove_incremental_timed(
      &record,
      &entry,
      &args,
      &[],
      layout,
      batch.retention(),
      batch.pipelined,
    )
  };
  let run = if threads == 0 {
    prove()?
  } else {
    rayon::ThreadPoolBuilder::new()
      .num_threads(threads)
      .build()
      .map_err(|e| e.to_string())?
      .install(prove)?
  };
  report["trace_seconds"] = run.trace_seconds.into();
  report["proving_seconds"] = run.proving_seconds.into();
  system.check_proof_row_cap(&run.proof)?;
  let report = crate::output::proof(
    output,
    false,
    Kind::Ixvm,
    system,
    &entry,
    &args,
    &run.proof,
    report,
  )?;
  Ok(Outcome { status: 0, plan: Some(planned), report })
}

/// Execute on the executor selected for this program: its
/// native kernel when one is linked for exactly this program and binds,
/// otherwise the interpreter. A stateless check has no record budget.
fn run(
  program: &Program,
  bound: &crate::request::Bound<'_>,
) -> Result<(aiur::Execution<crate::Field>, &'static str), String> {
  let executor = program.executor();
  let pool = record_pool::RecordPool::new(usize::MAX / 2, 16 << 20);
  let reservation = pool
    .try_admit()
    .map_err(|e| e.to_string())?
    .ok_or("record pool refused admission")?;
  let (record, ran) = executor.execute(
    &bound.hints,
    &bound.entry,
    bound.args.clone(),
    &reservation,
  );
  Ok((record.map_err(|e| e.to_string())?, ran))
}

fn run_demand(
  program: &Program,
  bound: &crate::request::Bound<'_>,
  plan: &aiur::DemandPlan,
) -> Result<(aiur::DemandExecution<crate::Field>, &'static str), String> {
  let executor = program.executor();
  let pool = record_pool::RecordPool::new(usize::MAX / 2, 16 << 20);
  let reservation = pool
    .try_admit()
    .map_err(|e| e.to_string())?
    .ok_or("record pool refused admission")?;
  let (record, ran) = executor.execute_demand(
    &bound.hints,
    &bound.entry,
    bound.args.clone(),
    plan,
    &reservation,
  );
  Ok((record.map_err(|e| e.to_string())?, ran))
}

pub(crate) fn is_demand_frame_depth_error(err: &str) -> bool {
  err.contains("demand frame depth limit exceeded")
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn malformed_inputs_are_errors() {
    assert!(proof_shards(&[]).is_err());
    assert!(ranges(&[1, 2, 3], 1).is_err());
    assert!(ranges(&[], 0).is_err());
  }

  #[test]
  fn detects_demand_frame_depth_error() {
    assert!(is_demand_frame_depth_error(
      "Prog::f756 at instruction 34: demand frame depth limit exceeded"
    ));
    assert!(!is_demand_frame_depth_error("verifier returned a value"));
  }
}
