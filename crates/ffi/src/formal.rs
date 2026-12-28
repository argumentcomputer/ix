//! Lean adapter for the formal Aiur prover library (`ix-prover`), executing
//! exclusively on Pure Protocol `v7` (`Fp^5` + `BLAKE2b-512` 128-bit PQ QROM,
//! contractive `mla=4, lfp=8` `CDHZ25` + `CertiWHIR` ZK).
//!
//! Registries, programs, systems, environments and requests are opaque
//! Rust-owned handles. Lean byte arrays are borrowed only for the duration
//! of a call; work that outlives a call holds the handles' shared data.
//!
//! Errors become Lean `IO` errors. The workspace profiles abort on panic,
//! so a panic never unwinds into Lean.
//!
//! Lean declarations: `Ix/Prover/FormalProver.lean`.
use std::{
  collections::HashMap,
  path::Path,
  sync::{Arc, LazyLock, Mutex},
};

mod records;

use aiur::trace::stark::V7Parameters;
use ix_prover::{
  aggregate::{FormalV7Config, LaneResult},
  protocol::Kind,
  request::{Environment, Request},
  system::{Program, Registry},
  tools,
  v7::{V7System, V7ZkSystem},
};
use lean_ffi::object::{
  ExternalClass, LeanArray, LeanBorrowed, LeanByteArray, LeanExternal,
  LeanIOResult, LeanNat, LeanOption, LeanOwned, LeanProd, LeanRef, LeanString,
};
use records::{
  LeanAggregateConfig, LeanCatalogConfig, LeanJobOptions, LeanLaneConfig,
  LeanLaneResult, LeanProtocolParameters,
};

type V7SystemKey = ([u8; 32], [usize; 6], Option<u64>);
type V7SystemSlot = Arc<Mutex<Option<V7System>>>;

fn v7_params_key(p: V7Parameters) -> [usize; 6] {
  [
    p.log_blowup,
    p.max_log_arity,
    p.log_final_poly_len,
    p.num_queries,
    p.commit_proof_of_work_bits,
    p.query_proof_of_work_bits,
  ]
}

struct FormalEnvironment(Arc<Environment>);
struct FormalRequest(Request);
struct FormalRegistry {
  inner: Registry,
  v7_systems: Mutex<HashMap<V7SystemKey, V7SystemSlot>>,
}
struct FormalProgram(Program);
pub(crate) struct FormalSystem(pub(crate) V7System);

impl FormalRegistry {
  fn new() -> Self {
    Self { inner: Registry::default(), v7_systems: Mutex::default() }
  }

  fn v7_system(
    &self,
    program: &Program,
    params: V7Parameters,
  ) -> Result<V7System, String> {
    let slot = {
      let mut map = self
        .v7_systems
        .lock()
        .map_err(|e| format!("v7 registry lock poisoned: {e}"))?;
      Arc::clone(
        map
          .entry((*program.identity(), v7_params_key(params), program.row_cap()))
          .or_default(),
      )
    };
    let mut guard = slot
      .lock()
      .map_err(|e| format!("v7 registry entry lock poisoned: {e}"))?;
    if let Some(sys) = &*guard {
      return Ok(sys.clone());
    }
    let sys = V7System::prepare_batch(program, params)?;
    *guard = Some(sys.clone());
    Ok(sys)
  }
}

static ENVIRONMENT_CLASS: LazyLock<ExternalClass> =
  LazyLock::new(crate::register_external::<FormalEnvironment>);
static REQUEST_CLASS: LazyLock<ExternalClass> =
  LazyLock::new(crate::register_external::<FormalRequest>);
static REGISTRY_CLASS: LazyLock<ExternalClass> =
  LazyLock::new(crate::register_external::<FormalRegistry>);
static PROGRAM_CLASS: LazyLock<ExternalClass> =
  LazyLock::new(crate::register_external::<FormalProgram>);
static SYSTEM_CLASS: LazyLock<ExternalClass> =
  LazyLock::new(crate::register_external::<FormalSystem>);

type Borrowed<'a, T> = LeanExternal<T, LeanBorrowed<'a>>;

fn io<T: Into<LeanOwned>>(
  f: impl FnOnce() -> Result<T, String>,
) -> LeanIOResult<LeanOwned> {
  match f() {
    Ok(value) => LeanIOResult::ok(value),
    Err(error) => LeanIOResult::error_string(&error),
  }
}

fn small_nat(n: LeanNat<LeanBorrowed<'_>>) -> Result<usize, String> {
  records::nat(*n.inner())
}

/// Run `f` on a pool of `threads` threads, or on the global pool for zero.
fn with_threads<T: Send>(
  threads: usize,
  f: impl FnOnce() -> T + Send,
) -> Result<T, String> {
  if threads == 0 {
    return Ok(f());
  }
  let pool = rayon::ThreadPoolBuilder::new()
    .num_threads(threads)
    .build()
    .map_err(|e| e.to_string())?;
  Ok(pool.install(f))
}

/// `Ix.FormalProver.Env.ofHandle : @& Aiur.EnvHandle → IO Env`: a copy of
/// the environment Lean loaded, normalized or compiled; constant bytes are
/// shared.
#[unsafe(no_mangle)]
extern "C" fn rs_formal_env_of_handle(
  handle: LeanExternal<crate::lean_ixon::EnvHandle, LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  io(|| {
    let env = Environment::new(handle.get().env.clone());
    Ok(LeanExternal::alloc(
      &ENVIRONMENT_CLASS,
      FormalEnvironment(Arc::new(env)),
    ))
  })
}

fn request(
  request: Result<Request, String>,
) -> Result<LeanExternal<FormalRequest, LeanOwned>, String> {
  Ok(LeanExternal::alloc(&REQUEST_CLASS, FormalRequest(request?)))
}

/// `Ix.FormalProver.Request.check : @& Env → (target claim : @& ByteArray)
/// → IO Request`
#[unsafe(no_mangle)]
extern "C" fn rs_formal_request_check(
  env: LeanExternal<FormalEnvironment, LeanBorrowed<'_>>,
  target: LeanByteArray<LeanBorrowed<'_>>,
  claim: LeanByteArray<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  io(|| {
    request(Request::check(
      env.get().0.clone(),
      target.as_bytes(),
      claim.as_bytes(),
    ))
  })
}

/// `Ix.FormalProver.Request.shard : @& Env → (blocks claim : @& ByteArray)
/// → IO Request`, with the blocks as concatenated addresses.
#[unsafe(no_mangle)]
extern "C" fn rs_formal_request_shard(
  env: LeanExternal<FormalEnvironment, LeanBorrowed<'_>>,
  blocks: LeanByteArray<LeanBorrowed<'_>>,
  claim: LeanByteArray<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  io(|| {
    request(Request::shard(
      env.get().0.clone(),
      blocks.as_bytes(),
      claim.as_bytes(),
    ))
  })
}

/// `Ix.FormalProver.Request.buffers : (entry : @& String) →
/// (args : @& Array UInt64) → (meta bytes words : @& ByteArray) →
/// IO Request`: an existing witness, copied once into compact advice.
#[unsafe(no_mangle)]
extern "C" fn rs_formal_request_buffers(
  entry: LeanString<LeanBorrowed<'_>>,
  args: LeanArray<LeanBorrowed<'_>>,
  meta: LeanByteArray<LeanBorrowed<'_>>,
  bytes: LeanByteArray<LeanBorrowed<'_>>,
  words: LeanByteArray<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  io(|| {
    request(Request::buffers(
      entry.as_str().to_owned(),
      args.map(|word| word.unbox_u64()),
      meta.as_bytes(),
      bytes.as_bytes(),
      words.as_bytes(),
    ))
  })
}

/// `Ix.FormalProver.resources : IO Resources`: the default host budget in
/// bytes, when known, logical cores and GPUs.
#[unsafe(no_mangle)]
extern "C" fn rs_formal_resources() -> LeanIOResult<LeanOwned> {
  io(|| {
    let (budget, cores, gpus) = tools::resources();
    Ok(records::resources(budget, cores, gpus))
  })
}

/// `Ix.FormalProver.executors : IO (Array String)`
#[unsafe(no_mangle)]
extern "C" fn rs_formal_executors() -> LeanIOResult<LeanOwned> {
  io(|| {
    Ok(records::lean_array(
      ix_prover::executors().iter().map(|name| LeanString::new(name)),
    ))
  })
}

/// `Ix.FormalProver.Registry.new : IO Registry`
#[unsafe(no_mangle)]
extern "C" fn rs_formal_registry_new() -> LeanIOResult<LeanOwned> {
  io(|| {
    Ok(LeanExternal::alloc(&REGISTRY_CLASS, FormalRegistry::new()))
  })
}

/// `Ix.FormalProver.Registry.load : @& Registry → (path : @& String) →
/// IO Program`: the compiled package at `path`, decoded and checked once per
/// registry.
#[unsafe(no_mangle)]
extern "C" fn rs_formal_registry_load(
  registry: Borrowed<'_, FormalRegistry>,
  path: LeanString<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  io(|| {
    let path = Path::new(path.as_str());
    let canonical = std::fs::canonicalize(path)
      .map_err(|e| format!("{}: {e}", path.display()))?;
    let key = canonical.to_str().ok_or("artifact path is not UTF-8")?;
    let program = registry
      .get()
      .inner
      .program(key, || ix_prover::load_program(&canonical))?;
    Ok(LeanExternal::alloc(&PROGRAM_CLASS, FormalProgram(program)))
  })
}

/// `Ix.FormalProver.Registry.loadWithRowCap : @& Registry → (path : @& String) →
/// (rowCap : @& Option Nat) → IO Program`: the compiled package at `path`,
/// decoded and checked once per registry, with an optional validated `S8-04`
/// compiled-IxVM row cap (`1..=2^39`) attached to the returned program handle.
/// When both `IX_AIUR_PIN` and `rowCap` specify a cap, the tighter bound is
/// enforced.
#[unsafe(no_mangle)]
extern "C" fn rs_formal_registry_load_with_row_cap(
  registry: Borrowed<'_, FormalRegistry>,
  path: LeanString<LeanBorrowed<'_>>,
  row_cap: LeanOption<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  io(|| {
    let requested_cap = records::option(*row_cap.inner(), |n| {
      u64::try_from(records::nat(n)?).map_err(|e| e.to_string())
    })?;
    let path = Path::new(path.as_str());
    let canonical = std::fs::canonicalize(path)
      .map_err(|e| format!("{}: {e}", path.display()))?;
    let key = canonical.to_str().ok_or("artifact path is not UTF-8")?;
    let program = registry
      .get()
      .inner
      .program(key, || ix_prover::load_program(&canonical))?;
    let program = program.with_tighter_row_cap(requested_cap)?;
    Ok(LeanExternal::alloc(&PROGRAM_CLASS, FormalProgram(program)))
  })
}

/// `Ix.FormalProver.Program.rowCap : @& Program → IO (Option Nat)`
#[unsafe(no_mangle)]
extern "C" fn rs_formal_program_row_cap(
  program: Borrowed<'_, FormalProgram>,
) -> LeanIOResult<LeanOwned> {
  io(|| {
    Ok(records::some_or_none(program.get().0.row_cap().map(records::lean_nat)))
  })
}

/// `Ix.FormalProver.Program.identity : @& Program → IO ByteArray`
#[unsafe(no_mangle)]
extern "C" fn rs_formal_program_identity(
  program: Borrowed<'_, FormalProgram>,
) -> LeanIOResult<LeanOwned> {
  io(|| Ok(LeanByteArray::from_bytes(program.get().0.identity())))
}

/// `Ix.FormalProver.Program.fixedIxvmKey : @& Program → IO (Option ByteArray)`:
/// the 64-byte `B2M16` digest of the fixed `kind = 0` IxVM verifying key baked
/// into `program` (`MultiStark.FixedIxvmKeyV7`), or `none` for dynamic-VK
/// aggregation and other programs.
#[unsafe(no_mangle)]
extern "C" fn rs_formal_program_fixed_ixvm_key(
  program: Borrowed<'_, FormalProgram>,
) -> LeanIOResult<LeanOwned> {
  io(|| {
    Ok(records::some_or_none(
      program
        .get()
        .0
        .fixed_ixvm_key()
        .map(|info| LeanByteArray::from_bytes(&info.vk_digest)),
    ))
  })
}

/// `Ix.FormalProver.Program.executor : @& Program → IO (String × String × Bool)`:
/// the executor the program runs on, its native fingerprint, and whether it
/// records call heights for depth circuits.
#[unsafe(no_mangle)]
extern "C" fn rs_formal_program_executor(
  program: Borrowed<'_, FormalProgram>,
) -> LeanIOResult<LeanOwned> {
  io(|| {
    let program = &program.get().0;
    Ok(LeanProd::new(
      LeanString::new(program.executor_name()),
      LeanProd::new(
        LeanString::new(program.native_fingerprint()),
        LeanOwned::box_usize(usize::from(program.checked().records_depth())),
      ),
    ))
  })
}

/// `Ix.FormalProver.Program.codegen : @& Program → (name : @& String) →
/// (cuda : Bool) → IO (Array (String × String))`: the generated files of the
/// formal program `name` (`ix_prover::codegen`), as paths relative to the
/// generated directory with their contents.
#[unsafe(no_mangle)]
extern "C" fn rs_formal_program_codegen(
  program: Borrowed<'_, FormalProgram>,
  name: LeanString<LeanBorrowed<'_>>,
  cuda: bool,
) -> LeanIOResult<LeanOwned> {
  io(|| {
    let files =
      ix_prover::codegen::sources(&program.get().0, name.as_str(), cuda)?;
    Ok(records::lean_array(files.iter().map(|(path, contents)| {
      LeanProd::new(LeanString::new(path), LeanString::new(contents))
    })))
  })
}

fn resolve_v7_params_with_env(
  req: ix_prover::system::ProtocolParameters,
  has_params_env: bool,
  has_arity_env: bool,
) -> Result<V7Parameters, String> {
  if has_params_env || has_arity_env {
    return Err(
      "IX_V7_PARAMS / IX_V7_ARITY environment overrides are rejected \
       fail-closed in ix-ffi; pass ProtocolParameters explicitly from Lean"
        .into(),
    );
  }
  let mut v7_params = V7Parameters::INNER_ARITY16_DEFAULT;
  v7_params.log_blowup = req.log_blowup;
  v7_params.num_queries = req.num_queries;
  v7_params.commit_proof_of_work_bits = req.commit_proof_of_work_bits;
  v7_params.query_proof_of_work_bits = req.query_proof_of_work_bits;
  v7_params.check()?;
  Ok(v7_params)
}

fn resolve_v7_params(
  params: LeanProtocolParameters<LeanBorrowed<'_>>,
) -> Result<V7Parameters, String> {
  let req = records::parameters(params)?;
  let has_params_env =
    std::env::var_os("IX_V7_PARAMS").is_some_and(|v| !v.is_empty());
  let has_arity_env =
    std::env::var_os("IX_V7_ARITY").is_some_and(|v| !v.is_empty());
  resolve_v7_params_with_env(req, has_params_env, has_arity_env)
}

/// `Ix.FormalProver.Registry.system : @& Registry → @& Program →
/// @& ProtocolParameters → IO System`: the program's Pure Protocol `v7`
/// (`mla=4, lfp=8` contractive `CDHZ25`) verifying system, prepared once per
/// registry.
#[unsafe(no_mangle)]
extern "C" fn rs_formal_registry_system(
  registry: Borrowed<'_, FormalRegistry>,
  program: Borrowed<'_, FormalProgram>,
  params: LeanProtocolParameters<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  io(|| {
    let v7_params = resolve_v7_params(params)?;
    let system = registry.get().v7_system(&program.get().0, v7_params)?;
    Ok(LeanExternal::alloc(&SYSTEM_CLASS, FormalSystem(system)))
  })
}

/// `Ix.FormalProver.Registry.systemFriAware : @& Registry → @& Program →
/// @& ProtocolParameters → IO System`: prepares the program's Pure Protocol
/// `v7` verifying system once per registry.
#[unsafe(no_mangle)]
extern "C" fn rs_formal_registry_system_fri_aware(
  registry: Borrowed<'_, FormalRegistry>,
  program: Borrowed<'_, FormalProgram>,
  params: LeanProtocolParameters<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  io(|| {
    let v7_params = resolve_v7_params(params)?;
    let system = registry.get().v7_system(&program.get().0, v7_params)?;
    Ok(LeanExternal::alloc(&SYSTEM_CLASS, FormalSystem(system)))
  })
}

/// `Ix.FormalProver.counters : IO (Nat × Nat × Nat × Nat)`: programs, plans,
/// systems and proving backends constructed by this process.
#[unsafe(no_mangle)]
extern "C" fn rs_formal_counters() -> LeanIOResult<LeanOwned> {
  io(|| {
    let c = ix_prover::system::counters();
    let n = |x: usize| records::lean_nat(x as u64);
    Ok(LeanProd::new(
      n(c.programs),
      LeanProd::new(n(c.plans), LeanProd::new(n(c.systems), n(c.provers))),
    ))
  })
}

/// `Ix.FormalProver.System.verify : @& System → (entry : @& String) →
/// (args : @& Array UInt64) → (proof : @& ByteArray) → IO Nat`: verify a
/// Pure Protocol `v7` proof (rejecting retired Protocol `v6` fail-closed) and
/// return its trace shard count.
#[unsafe(no_mangle)]
extern "C" fn rs_formal_system_verify(
  system: Borrowed<'_, FormalSystem>,
  entry: LeanString<LeanBorrowed<'_>>,
  args: LeanArray<LeanBorrowed<'_>>,
  proof: LeanByteArray<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  io(|| {
    let args = args.map(|word| word.unbox_u64());
    let shards = system.get().0.verify_cli_proof(
      entry.as_str(),
      &args,
      proof.as_bytes(),
    )?;
    Ok(records::lean_nat(shards as u64))
  })
}

/// `Ix.FormalProver.System.fixedSource : @& System → IO ByteArray`: the fixed
/// data of the system's program, from which its fixed traces are built, as
/// little-endian `u64`s: the table count; per table its row count, row width
/// and rows; the map count; per map its input and output table.
#[unsafe(no_mangle)]
extern "C" fn rs_formal_system_fixed_source(
  system: Borrowed<'_, FormalSystem>,
) -> LeanIOResult<LeanOwned> {
  fn push(out: &mut Vec<u8>, v: u64) {
    out.extend_from_slice(&v.to_le_bytes());
  }
  io(|| {
    let program = system.get().0.program().checked().program();
    let mut out = Vec::new();
    push(&mut out, program.tables.len() as u64);
    for table in &program.tables {
      let width = table.rows.first().map_or(0, Vec::len);
      push(&mut out, table.rows.len() as u64);
      push(&mut out, width as u64);
      for row in &table.rows {
        if row.len() != width {
          return Err(format!(
            "table {} has rows of several widths",
            table.name
          ));
        }
        for &value in row {
          push(&mut out, value);
        }
      }
    }
    push(&mut out, program.maps.len() as u64);
    for map in &program.maps {
      push(&mut out, map.input as u64);
      push(&mut out, map.output as u64);
    }
    Ok(LeanByteArray::from_bytes(&out))
  })
}

/// `Ix.FormalProver.System.key : @& System → IO ByteArray`: Pure Protocol `v7`
/// dense verifying key bytes (layout version 8, `mla=4, lfp=8`).
#[unsafe(no_mangle)]
extern "C" fn rs_formal_system_key(
  system: Borrowed<'_, FormalSystem>,
) -> LeanIOResult<LeanOwned> {
  io(|| {
    let vk = system.get().0.vk_bytes()?;
    Ok(LeanByteArray::from_bytes(&vk))
  })
}

/// `Ix.FormalProver.System.zkKey : @& System → IO ByteArray`: Pure Protocol
/// `v7-zk` dense verifying key bytes (layout version 9, `W_R = 8`,
/// `fixed_outer_shape = 1`, `mla=4, lfp=8`).
#[unsafe(no_mangle)]
extern "C" fn rs_formal_system_zk_key(
  system: Borrowed<'_, FormalSystem>,
) -> LeanIOResult<LeanOwned> {
  io(|| {
    let inner = &system.get().0;
    let zk = V7ZkSystem::prepare(inner.program(), inner.parameters())?;
    let vk = zk.vk_bytes()?;
    Ok(LeanByteArray::from_bytes(&vk))
  })
}

/// `Ix.FormalProver.System.identity : @& System → (recursive : Bool) →
/// IO (ByteArray × Nat × Nat)`: Pure Protocol `v7` layout-8 verifying key,
/// function index and call channel.
#[unsafe(no_mangle)]
extern "C" fn rs_formal_system_identity(
  system: Borrowed<'_, FormalSystem>,
  recursive: bool,
) -> LeanIOResult<LeanOwned> {
  io(|| {
    let kind = if recursive { Kind::Recursion } else { Kind::Ixvm };
    let identity = system.get().0.identity(kind)?;
    Ok(LeanProd::new(
      LeanByteArray::from_bytes(&identity.key),
      LeanProd::new(
        records::lean_nat(identity.function_index),
        records::lean_nat(identity.call_channel),
      ),
    ))
  })
}

/// `Ix.FormalProver.System.prove : @& System → @& Request →
/// (output : @& String) → @& JobOptions → (threads : @& Nat) →
/// (report : Bool) → IO Outcome`: prove one IxVM claim under Pure Protocol
/// `v7` (`F9 00`), writing the framed envelope next to `output`.
#[unsafe(no_mangle)]
extern "C" fn rs_formal_system_prove(
  system: Borrowed<'_, FormalSystem>,
  job_request: Borrowed<'_, FormalRequest>,
  output: LeanString<LeanBorrowed<'_>>,
  job_options: LeanJobOptions<LeanBorrowed<'_>>,
  threads: LeanNat<LeanBorrowed<'_>>,
  report: bool,
) -> LeanIOResult<LeanOwned> {
  io(|| {
    let options = records::options(*job_options.inner())?;
    let outcome = system.get().0.prove_outcome(
      &job_request.get().0,
      &options,
      Path::new(output.as_str()),
      small_nat(threads)?,
    )?;
    Ok(records::outcome(&outcome, report))
  })
}

/// `Ix.FormalProver.System.check : @& System → @& Request →
/// (threads : @& Nat) → (report : Bool) → IO Outcome`: execute an IxVM
/// claim on the system's program without proving.
#[unsafe(no_mangle)]
extern "C" fn rs_formal_system_check(
  system: Borrowed<'_, FormalSystem>,
  job_request: Borrowed<'_, FormalRequest>,
  threads: LeanNat<LeanBorrowed<'_>>,
  report: bool,
) -> LeanIOResult<LeanOwned> {
  io(|| {
    let system = &system.get().0;
    let job_request = &job_request.get().0;
    let outcome = with_threads(small_nat(threads)?, || {
      system.execute_outcome(job_request)
    })??;
    Ok(records::outcome(&outcome, report))
  })
}

/// `Ix.FormalProver.System.plan : @& System → @& Request → @& JobOptions →
/// (threads : @& Nat) → (report : Bool) → IO Outcome`: execute an IxVM
/// claim and plan its Pure Protocol `v7` proof without proving.
#[unsafe(no_mangle)]
extern "C" fn rs_formal_system_plan(
  system: Borrowed<'_, FormalSystem>,
  job_request: Borrowed<'_, FormalRequest>,
  job_options: LeanJobOptions<LeanBorrowed<'_>>,
  threads: LeanNat<LeanBorrowed<'_>>,
  report: bool,
) -> LeanIOResult<LeanOwned> {
  io(|| {
    let options = records::options(*job_options.inner())?;
    let system = &system.get().0;
    let job_request = &job_request.get().0;
    let outcome = with_threads(small_nat(threads)?, || {
      system.plan_outcome(job_request, &options)
    })??;
    Ok(records::outcome(&outcome, report))
  })
}

/// `Ix.FormalProver.proveLanes : (ixvm aggr : @& System) →
/// @& Aiur.EnvHandle → @& LaneConfig → IO LaneResult`: the whole lane run
/// over the handle's environment on the Pure Protocol `v7` aggregate
/// controller (`FormalV7`).
#[unsafe(no_mangle)]
extern "C" fn rs_formal_prove_lanes(
  ixvm: Borrowed<'_, FormalSystem>,
  aggr: Borrowed<'_, FormalSystem>,
  env: LeanExternal<crate::lean_ixon::EnvHandle, LeanBorrowed<'_>>,
  config: LeanLaneConfig<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  io(|| {
    let config = records::lane_config(config)?;
    let v7_config = FormalV7Config::from_env(config.device)?;
    let result = ix_prover::aggregate::prove_lanes_v7_lane_result(
      &config,
      v7_config,
      &env.get().env,
      ixvm.get().0.program(),
      aggr.get().0.program(),
    )?;
    Ok(match result {
      LaneResult::Root(address, claim_trace_shards) => {
        let root = LeanLaneResult::alloc(0);
        root.set_obj(0, records::lean_address(&address));
        root.set_obj(1, LeanOwned::box_usize(claim_trace_shards));
        root
      },
      LaneResult::Claims(claims) => {
        let proven = LeanLaneResult::alloc(1);
        proven.set_obj(
          0,
          records::lean_array(claims.iter().map(|(id, address)| {
            LeanProd::new(
              records::lean_nat(u64::from(*id)),
              records::lean_address(address),
            )
          })),
        );
        proven
      },
    })
  })
}

/// `Ix.FormalProver.aggregate : (ixvm aggr : @& System) →
/// @& Aiur.EnvHandle → @& AggregateConfig →
/// (bindingProof : @& Option ByteArray) → IO (Option (ByteArray × ByteArray))`:
/// `ix aggregate` over the handle's environment under Pure Protocol `v7`
/// (`FormalV7`).
#[unsafe(no_mangle)]
extern "C" fn rs_formal_aggregate(
  ixvm: Borrowed<'_, FormalSystem>,
  aggr: Borrowed<'_, FormalSystem>,
  env: LeanExternal<crate::lean_ixon::EnvHandle, LeanBorrowed<'_>>,
  config: LeanAggregateConfig<LeanBorrowed<'_>>,
  binding_proof: LeanOption<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  io(|| {
    let config = records::aggregate_config(config)?;
    let v7_config = FormalV7Config::from_env(config.device)?;
    let binding = records::option(*binding_proof.inner(), |bytes| {
      Ok(bytes.as_byte_array().as_bytes().to_vec())
    })?;
    let output = ix_prover::aggregate::aggregate_v7(
      &config,
      v7_config,
      &env.get().env,
      ixvm.get().0.program(),
      aggr.get().0.program(),
      binding,
    )?;
    Ok(records::some_or_none(output.map(|(output, _)| {
      LeanProd::new(
        records::lean_address(&output.address),
        LeanByteArray::from_bytes(&output.wrapper.unwrap_or_default()),
      )
    })))
  })
}

/// `Ix.FormalProver.aggregateCatalog : (ixvm aggr : @& System) →
/// @& CatalogConfig → IO ByteArray`: `ix aggregate --ixc` under Pure Protocol
/// `v7` (`FormalV7`), returning the address of the catalog root's proof wrapper.
#[unsafe(no_mangle)]
extern "C" fn rs_formal_aggregate_catalog(
  ixvm: Borrowed<'_, FormalSystem>,
  aggr: Borrowed<'_, FormalSystem>,
  config: LeanCatalogConfig<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  io(|| {
    let config = records::catalog_config(config)?;
    let v7_config = FormalV7Config::from_env(config.device)?;
    let root = ix_prover::aggregate::aggregate_catalog_v7(
      &config,
      v7_config,
      ixvm.get().0.program(),
      aggr.get().0.program(),
    )?;
    Ok(records::lean_address(&root))
  })
}

#[cfg(test)]
mod tests {
  use super::*;
  use ix_prover::system::ProtocolParameters;

  #[test]
  fn resolve_v7_params_respects_lean_and_rejects_env_overrides() {
    let req = ProtocolParameters {
      log_blowup: 3,
      num_queries: 187,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 28,
    };
    let ok = resolve_v7_params_with_env(req, false, false)
      .expect("valid Lean V7 parameters must pass");
    assert_eq!(ok, V7Parameters::INNER_ARITY16_DEFAULT);

    let err_params = resolve_v7_params_with_env(req, true, false)
      .expect_err("IX_V7_PARAMS override must fail closed");
    assert!(err_params.contains("IX_V7_PARAMS"), "{err_params}");

    let err_arity = resolve_v7_params_with_env(req, false, true)
      .expect_err("IX_V7_ARITY override must fail closed");
    assert!(err_arity.contains("IX_V7_ARITY"), "{err_arity}");
  }
}
