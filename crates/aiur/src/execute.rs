//! Memoized evaluation. A query is (callable ID, flat arguments); its first
//! completed output is reused. Counts are integers, never field elements.
use crate::bytecode::{Binary as BinOp, CheckedProgram, Instruction, Type};
use crate::field::{FieldBackend, PrimeField};
use crate::hints::{BoundHints, HintEntry, HintSite, PreparedHints};
use crate::memory::{InternBumpError, LoadError, Memory};
use crate::query::{MutableQueryLog, QueryMap};
use crate::ram::RamStore;
use crate::value::Value;
use serde::Serialize;
use std::fmt;

pub(crate) mod demand;
pub(crate) mod dispatch;

pub use demand::{DemandExecution, DemandPlan, DemandStats};

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize)]
pub struct QueryInput<F = u64> {
  pub function: usize,
  pub args: Vec<F>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct QueryOutput<F = u64> {
  pub output: Vec<F>,
  pub multiplicity: u64,
}
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize)]
pub struct Cell<F = u64> {
  pub r#type: Type,
  pub value: Vec<F>,
}
#[derive(Clone, Debug, Serialize)]
pub struct MemoryEntry<F = u64> {
  pub address: usize,
  pub cell: Cell<F>,
  pub multiplicity: u64,
}
#[derive(Clone, Debug)]
pub struct Execution<B: FieldBackend = PrimeField> {
  pub output: Vec<B::Element>,
  pub(crate) hints: std::sync::Arc<BoundHints<B::Element, B::Word>>,
  pub queries: QueryMap<B>,
  /// Pointers are local to each payload width; record indices are separate.
  pub memory: Memory<B::Element>,
  /// Append-only width-bucketed mutable RAM store and chronological access log.
  pub ram: RamStore<B::Element>,
  /// Append-only call records for mutable functions (zero hashing / memoization).
  pub mutable_queries: MutableQueryLog<B::Element>,
  /// Final logical clock value after execution (0 for pure entry points).
  pub final_clock: u64,
  pub instructions: u64,
  /// Stack a generated native executor touched on its execution thread,
  /// including any heap segments at their full size; zero for the
  /// interpreter, whose frames are heap allocations charged to the record.
  pub native_stack_bytes: usize,
  /// Set by the planner when this record's trace stays on the host although
  /// device population is enabled, or when only some device circuits fit.
  /// Only CUDA builds populate on the device.
  #[cfg_attr(not(feature = "cuda"), allow(dead_code))]
  pub(crate) host_population: HostPopulation,
}

/// How a device record is uploaded for a multi-shard proof.
#[cfg_attr(not(feature = "cuda"), allow(dead_code))]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum ShardedMode {
  /// Upload the whole device record once.
  #[default]
  Off = 0,
  /// Upload one shard image at a time, prefetching the next shard's image
  /// while the current shard proves (up to two shard images resident at once).
  Prefetch = 1,
  /// Upload one shard image at a time without prefetching (at most one shard
  /// image resident at once; reuses unchanged tables across shards after
  /// freeing stale ones first).
  SingleImage = 2,
}

#[cfg_attr(not(feature = "cuda"), allow(dead_code))]
impl ShardedMode {
  fn from_u8(value: u8) -> Self {
    match value {
      1 => Self::Prefetch,
      2 => Self::SingleImage,
      _ => Self::Off,
    }
  }
}

/// A record's population override, kept by value through clones: whether
/// the whole trace stays on the host, and otherwise, when set, which
/// function circuits the device may populate.
#[derive(Debug, Default)]
pub(crate) struct HostPopulation {
  host: std::sync::atomic::AtomicBool,
  circuits: std::sync::RwLock<Option<std::sync::Arc<Vec<bool>>>>,
  /// The device circuits a planner's search admitted, with the identity of
  /// the planning inputs it searched under, so that planning the record
  /// again under the same inputs reuses it.
  admitted: std::sync::Mutex<Option<(String, std::sync::Arc<Admission>)>>,
  /// How the device record is uploaded for multi-shard proofs
  /// ([`ShardedMode`]), which the planner upgrades only when the whole
  /// record does not fit.
  sharded: std::sync::atomic::AtomicU8,
}

/// What a planner's population search decided.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Admission {
  /// The device circuits admitted.
  pub(crate) circuits: Vec<bool>,
  /// Upload mode chosen for the admitted circuits.
  #[cfg_attr(not(feature = "cuda"), allow(dead_code))]
  pub(crate) sharded: ShardedMode,
}

#[cfg_attr(not(feature = "cuda"), allow(dead_code))]
impl HostPopulation {
  pub(crate) fn get(&self) -> bool {
    self.host.load(std::sync::atomic::Ordering::Acquire)
  }
  pub(crate) fn set(&self, host: bool) {
    self.host.store(host, std::sync::atomic::Ordering::Release);
  }
  /// The device circuits this record admits, or `None` for all.
  pub(crate) fn circuits(&self) -> Option<std::sync::Arc<Vec<bool>>> {
    self
      .circuits
      .read()
      .unwrap_or_else(std::sync::PoisonError::into_inner)
      .clone()
  }
  pub(crate) fn set_circuits(&self, circuits: Option<Vec<bool>>) {
    *self.circuits.write().unwrap_or_else(std::sync::PoisonError::into_inner) =
      circuits.map(std::sync::Arc::new);
  }
  /// What a search under inputs `key` decided, if one ran.
  pub(crate) fn admitted(&self, key: &str) -> Option<Admission> {
    let admitted =
      self.admitted.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    admitted.as_ref().filter(|(k, _)| k == key).map(|(_, a)| (**a).clone())
  }
  pub(crate) fn set_admitted(&self, key: String, admission: Admission) {
    *self.admitted.lock().unwrap_or_else(std::sync::PoisonError::into_inner) =
      Some((key, std::sync::Arc::new(admission)));
  }
  pub(crate) fn sharded_mode(&self) -> ShardedMode {
    ShardedMode::from_u8(
      self.sharded.load(std::sync::atomic::Ordering::Acquire),
    )
  }
  pub(crate) fn set_sharded_mode(&self, mode: ShardedMode) {
    self.sharded.store(mode as u8, std::sync::atomic::Ordering::Release);
  }
  pub(crate) fn sharded(&self) -> bool {
    self.sharded_mode() != ShardedMode::Off
  }
  #[cfg(all(test, feature = "cuda"))]
  pub(crate) fn set_sharded(&self, sharded: bool) {
    self.set_sharded_mode(if sharded {
      ShardedMode::Prefetch
    } else {
      ShardedMode::Off
    });
  }
  /// Whether the device may populate function circuit `ci`.
  pub(crate) fn admits(&self, ci: usize) -> bool {
    self.circuits().is_none_or(|c| c.get(ci).copied().unwrap_or(false))
  }
}

impl Clone for HostPopulation {
  fn clone(&self) -> Self {
    Self {
      host: std::sync::atomic::AtomicBool::new(self.get()),
      circuits: std::sync::RwLock::new(self.circuits()),
      admitted: std::sync::Mutex::new(
        self
          .admitted
          .lock()
          .unwrap_or_else(std::sync::PoisonError::into_inner)
          .clone(),
      ),
      sharded: std::sync::atomic::AtomicU8::new(self.sharded_mode() as u8),
    }
  }
}

/// Query and ROM storage excludes shared program data, hint closures and
/// allocator-retained pages. Hash-table capacity includes control bytes.
#[derive(Clone, Debug, Default, Serialize)]
pub struct RecordStorage {
  pub query_payload_bytes: usize,
  pub query_vector_capacity_bytes: usize,
  pub query_index_estimate_bytes: usize,
  pub rom_payload_bytes: usize,
  pub rom_vector_capacity_bytes: usize,
  pub rom_index_estimate_bytes: usize,
  /// Recorded row references ([`crate::refs`]), as charged.
  pub query_refs_bytes: usize,
}

impl<B: FieldBackend> Execution<B> {
  /// The recorded height of a query of `function` in a finished record: the
  /// longest call path below it within its SCC (zero without a depth word).
  pub fn query_depth(
    &self,
    function: usize,
    args: &[B::Element],
  ) -> Option<u64> {
    let table = self.queries.table(function)?;
    if table.static_map.is_some() {
      return None;
    }
    table.lookup(args).1.map(|row| table.depth(row))
  }

  /// Rows of each query table (zero for fixed tables), then ROM cells per
  /// width bucket, as whitespace-separated text: the `AIUR_INDEX_SIZES` file
  /// that sizes a later execution's indexes.
  pub fn index_sizes(&self) -> String {
    let skipped = std::iter::repeat_n(0usize, self.queries.table_offset);
    let rows =
      skipped.chain(
        self.queries.tables.iter().map(|table| {
          if table.static_map.is_some() { 0 } else { table.len() }
        }),
      );
    rows
      .chain(self.memory.width_counts().map(|(_, n)| n))
      .map(|n| n.to_string())
      .collect::<Vec<_>>()
      .join(" ")
  }

  pub fn storage_usage(&self) -> RecordStorage {
    let mut usage = RecordStorage::default();
    for table in &self.queries.tables {
      let (payload, capacity, index) = table.storage_usage();
      usage.query_payload_bytes += payload;
      usage.query_vector_capacity_bytes += capacity;
      usage.query_index_estimate_bytes += index;
      usage.query_refs_bytes +=
        table.refs.as_ref().map_or(0, crate::refs::TableRefs::bytes);
    }
    (
      usage.rom_payload_bytes,
      usage.rom_vector_capacity_bytes,
      usage.rom_index_estimate_bytes,
    ) = self.memory.storage_usage();
    usage
  }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ExecutionError {
  pub function: String,
  pub instruction: usize,
  pub message: String,
  #[serde(skip)]
  pub resource: Option<crate::budget::BudgetError>,
}
impl fmt::Display for ExecutionError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    write!(
      f,
      "{} at instruction {}: {}",
      self.function, self.instruction, self.message
    )
  }
}
impl std::error::Error for ExecutionError {}
impl From<crate::budget::BudgetError> for ExecutionError {
  fn from(error: crate::budget::BudgetError) -> Self {
    Self {
      function: "<storage>".into(),
      instruction: 0,
      message: error.to_string(),
      resource: Some(error),
    }
  }
}

#[derive(Clone, Copy)]
enum FrameDest<'a> {
  Compact(&'a [u32]),
  Wide(&'a [usize]),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum FrameKind {
  /// Pure memoized function stored in `QueryMap`.
  Memoized,
  /// Pure `no_memoize` function stored in the append-only push log (no clock/RAM).
  PushPure,
  /// Mutable function stored in the append-only push log with logical clock & RAM.
  Mutable,
}

impl FrameKind {
  #[inline(always)]
  fn uses_push_log(self) -> bool {
    !matches!(self, Self::Memoized)
  }
}

struct Frame<'a> {
  function: usize,
  query: usize,
  reg_base: usize,
  reg_end: usize,
  pc: usize,
  cursor: usize,
  destination: FrameDest<'a>,
  // The query's height so far: one more than its highest callee in its SCC.
  depth: u64,
  // Where this query's references start among the pending ones.
  refs: usize,
  // Its function's reference sites, when it records references.
  records: Option<&'a crate::refs::FunctionRefs>,
  // Execution / recording mode for this frame.
  kind: FrameKind,
  // Mark into `Machine::pending_ram` for this mutable frame's direct RAM events.
  ram_mark: usize,
  // Mark into `Machine::pending_subcalls` for this push-log frame's direct push-log subcalls.
  subcall_mark: usize,
}
struct Machine<'a, 'p, B: FieldBackend> {
  #[cfg(feature = "function-profile")]
  profile: Option<&'p mut crate::function_profile::FunctionProfiler>,
  _profile_lifetime: std::marker::PhantomData<&'p ()>,
  program: &'a CheckedProgram<B>,
  frames: Vec<Frame<'a>>,
  reg_stack: Vec<B::Element>,
  arguments: Vec<B::Element>,
  output_buffer: Vec<B::Element>,
  record: Execution<B>,
  hints: &'a [Vec<Option<HintSite<B::Element>>>],
  dispatch: &'a dispatch::DispatchProgram<B::Element>,
  // Function SCCs of the depth circuits, when heights are recorded.
  sccs: Option<&'a [u32]>,
  // Which functions record row references, when any do.
  refs: Option<&'a crate::refs::RefPlan>,
  pending: crate::refs::Pending,
  // Monotonic logical clock threaded through mutable functions and RAM ops.
  clock: u64,
  // LIFO stack of direct RAM event indices for active mutable frames.
  pending_ram: Vec<usize>,
  // LIFO stack of direct mutable subcall `(callee, record_idx)` pairs.
  pending_subcalls: Vec<(usize, usize)>,
}

enum Request {
  Started,
  Cached(usize),
}

#[inline(always)]
fn write_wide<F: Copy>(regs: &mut [F], dest: &[usize], values: &[F]) {
  debug_assert_eq!(dest.len(), values.len());
  if let ([reg], [value]) = (dest, values) {
    regs[*reg] = *value;
    return;
  }
  for (reg, value) in dest.iter().zip(values) {
    regs[*reg] = *value;
  }
}

#[inline(always)]
fn write_compact<F: Copy>(regs: &mut [F], dest: &[u32], values: &[F]) {
  debug_assert_eq!(dest.len(), values.len());
  if let ([reg], [value]) = (dest, values) {
    regs[*reg as usize] = *value;
    return;
  }
  for (&reg, &value) in dest.iter().zip(values) {
    regs[reg as usize] = value;
  }
}

#[inline(always)]
fn write_dest<F: Copy>(regs: &mut [F], dest: FrameDest<'_>, values: &[F]) {
  match dest {
    FrameDest::Compact(dest) => write_compact(regs, dest, values),
    FrameDest::Wide(dest) => write_wide(regs, dest, values),
  }
}

fn format_field_value<B: FieldBackend>(field: B, value: B::Element) -> String {
  if let Ok(n) = field.try_to_u64(value) {
    format!("0x{n:x} ({n})")
  } else {
    field.to_word(value).to_string()
  }
}

#[cold]
#[inline(never)]
fn format_assert_eq_mismatch<B: FieldBackend>(
  field: B,
  message: &str,
  left: B::Element,
  right: B::Element,
  word_index: Option<usize>,
) -> String {
  let got = format_field_value(field, left);
  let expected = format_field_value(field, right);
  match word_index {
    None => format!("{message} (got={got}, expected={expected})"),
    Some(index) => {
      format!("{message} (word {index}: got={got}, expected={expected})")
    },
  }
}
impl<B: FieldBackend> CheckedProgram<B> {
  /// A fresh execution session. No cache or pointer can leak across sessions.
  pub fn execute(
    &self,
    entry: &str,
    args: Vec<B::Element>,
  ) -> Result<Execution<B>, ExecutionError> {
    self.execute_with_hints(entry, args, &[])
  }

  /// Witness data and query caches belong to this invocation alone. Supplied
  /// data is validated before execution, including unused rows and conflicts.
  pub fn execute_with_hints(
    &self,
    entry: &str,
    args: Vec<B::Element>,
    hints: &[HintEntry],
  ) -> Result<Execution<B>, ExecutionError> {
    let error = |message| ExecutionError {
      function: entry.into(),
      instruction: 0,
      resource: None,
      message,
    };
    let selected = self.entry(entry).map_err(error)?;
    self.inputs[selected.function]
      .validate(&args, self.field)
      .map_err(error)?;
    let hints = self.prepare_hints(hints).map_err(error)?;
    hints.execute(entry, args)
  }

  pub fn execute_values(
    &self,
    entry: &str,
    args: &[Value],
  ) -> Result<Execution<B>, ExecutionError> {
    self.execute_values_with_hints(entry, args, &[])
  }

  pub fn execute_values_with_hints(
    &self,
    entry: &str,
    args: &[Value],
    hints: &[HintEntry],
  ) -> Result<Execution<B>, ExecutionError> {
    let error = |message| ExecutionError {
      function: entry.into(),
      instruction: 0,
      resource: None,
      message,
    };
    let selected = self.entry(entry).map_err(error)?;
    if args.len() != selected.inputs.len() {
      return Err(error("entry argument count mismatch".into()));
    }
    let mut flat = vec![];
    for (value, ty) in args.iter().zip(&selected.inputs) {
      flat.extend(ty.flatten(value, self.field).map_err(error)?);
    }
    self.execute_with_hints(entry, flat, hints)
  }

  pub fn output_value(
    &self,
    entry: &str,
    result: &Execution<B>,
  ) -> Result<Value, String> {
    let ty = self
      .entry(entry)?
      .output
      .as_ref()
      .ok_or("entry result contains opaque types or pointers")?;
    ty.unflatten(&result.output, self.field)
  }
}

impl<B: FieldBackend> PreparedHints<'_, B> {
  /// Execute with previously validated hints and a fresh query record/ROM.
  pub fn execute(
    &self,
    entry: &str,
    args: Vec<B::Element>,
  ) -> Result<Execution<B>, ExecutionError> {
    self.execute_inner(
      entry,
      args,
      None,
      #[cfg(feature = "function-profile")]
      None,
    )
  }

  /// Execute under a shared record reservation. Its storage keeps the charge
  /// alive after the worker hands the record to a prover on another thread.
  pub fn execute_reserved(
    &self,
    entry: &str,
    args: Vec<B::Element>,
    reservation: &crate::budget::RecordReservation,
  ) -> Result<Execution<B>, ExecutionError> {
    self.execute_inner(
      entry,
      args,
      Some(reservation),
      #[cfg(feature = "function-profile")]
      None,
    )
  }

  /// Untrusted Pass-1 demand-extraction execution.
  ///
  /// Uses native BLAKE3 / IO byte-stream fast paths, omits proving metadata
  /// (depths, row references, static-map and ROM multiplicity counts), and
  /// elides / evicts non-locator query tables while preserving exact
  /// memoization and multiplicities for every function in `plan`'s retained
  /// closure. Returns [`DemandExecution`], which cannot be passed to STARK
  /// proving.
  pub fn execute_demand(
    &self,
    entry: &str,
    args: Vec<B::Element>,
    plan: &DemandPlan,
  ) -> Result<DemandExecution<B>, ExecutionError> {
    demand::execute_demand_inner(self, entry, args, plan, None)
  }

  /// Like [`Self::execute_demand`], charging live storage to `reservation`.
  pub fn execute_demand_reserved(
    &self,
    entry: &str,
    args: Vec<B::Element>,
    plan: &DemandPlan,
    reservation: &crate::budget::RecordReservation,
  ) -> Result<DemandExecution<B>, ExecutionError> {
    demand::execute_demand_inner(self, entry, args, plan, Some(reservation))
  }

  #[cfg(feature = "function-profile")]
  pub fn execute_profiled(
    &self,
    entry: &str,
    args: Vec<B::Element>,
    profile: &mut crate::function_profile::FunctionProfiler,
  ) -> Result<Execution<B>, ExecutionError> {
    self.execute_inner(entry, args, None, Some(profile))
  }

  /// Execute for pure host-advice evaluation, returning only the output words.
  /// Skips allocating static-map multiplicity buffers (`~5 MiB` across all U8
  /// maps), depth tracking, row-reference recording, and index-size hints.
  pub fn execute_advice_only(
    &self,
    entry: &str,
    args: Vec<B::Element>,
  ) -> Result<Vec<B::Element>, ExecutionError> {
    let error = |message| ExecutionError {
      function: entry.into(),
      instruction: 0,
      resource: None,
      message,
    };
    let selected = self.program.entry(entry).map_err(error)?;
    self.program.inputs[selected.function]
      .validate(&args, self.program.field)
      .map_err(error)?;
    let root = QueryInput { function: selected.function, args };
    let mut queries = if self.program.program.no_memoize {
      let num_fns = self.program.program.functions.len();
      QueryMap::from_maps_only(
        num_fns,
        &self.program.query_templates[num_fns..],
        self.program.field,
      )
    } else {
      QueryMap::from_templates(
        &self.program.query_templates,
        self.program.field,
      )
    };
    queries.bind_maps_uncounted(&self.maps);
    let memory = Memory::from_layout(self.program.memory_layout.clone());
    let ram = RamStore::with_widths(self.program.ram_widths.iter().copied());
    let mutable_queries = MutableQueryLog::from_widths(
      (0..self.program.program.functions.len()).map(|i| {
        (self.program.inputs[i].width(), self.program.outputs[i].width())
      }),
    );
    let mut machine = Machine {
      #[cfg(feature = "function-profile")]
      profile: None,
      _profile_lifetime: std::marker::PhantomData,
      program: self.program,
      frames: vec![],
      reg_stack: vec![],
      arguments: vec![],
      output_buffer: vec![],
      hints: &self.bindings.sites,
      dispatch: self.dispatch(),
      sccs: None,
      refs: None,
      pending: crate::refs::Pending::default(),
      clock: 0,
      pending_ram: vec![],
      pending_subcalls: vec![],
      record: Execution {
        hints: self.bindings.clone(),
        output: vec![],
        queries,
        memory,
        ram,
        mutable_queries,
        final_clock: 0,
        instructions: 0,
        native_stack_bytes: 0,
        host_population: Default::default(),
      },
    };
    machine.run_query(root).inspect_err(|e| machine.print_backtrace(e))?;
    Ok(machine.record.output)
  }

  /// Empty query tables and ROM for one session, charged to `reservation`.
  pub(crate) fn fresh_storage(
    &self,
    reservation: Option<&crate::budget::RecordReservation>,
  ) -> Result<(QueryMap<B>, Memory<B::Element>), ExecutionError> {
    let no_memoize = self.program.program.no_memoize;
    let mut queries = if no_memoize {
      let num_fns = self.program.program.functions.len();
      QueryMap::from_maps_only(
        num_fns,
        &self.program.query_templates[num_fns..],
        self.program.field,
      )
    } else {
      QueryMap::from_templates(
        &self.program.query_templates,
        self.program.field,
      )
    };
    queries.reserve_with(reservation);
    if !no_memoize {
      if let Some(sccs) = &self.program.depth {
        queries.track_depth(sccs);
      }
      if let Some(refs) = &self.program.refs {
        queries.record_refs(refs);
      }
    }
    for map in &self.maps {
      queries.budget.reserve(map.rows().saturating_mul(size_of::<u64>()))?;
    }
    queries.bind_maps(&self.maps);
    let mut memory = Memory::from_layout(self.program.memory_layout.clone());
    memory.budget = queries.budget.clone();
    // Index sizes of an earlier record of the same claim
    // ([`Execution::index_sizes`]): sizing every index up front avoids the
    // rehashes of growing to them and their transient old-and-new peak.
    if !no_memoize && let Some(path) = std::env::var_os("AIUR_INDEX_SIZES") {
      match std::fs::read_to_string(&path).map(|text| {
        text
          .split_whitespace()
          .map(str::parse)
          .collect::<Result<Vec<usize>, _>>()
      }) {
        Ok(Ok(sizes))
          if sizes.len() == queries.tables.len() + memory.bucket_count() =>
        {
          memory.reserve_bucket_indexes(&sizes[queries.tables.len()..])?;
          for (table, &rows) in queries.tables.iter_mut().zip(&sizes) {
            table.reserve_index(rows)?;
          }
        },
        Ok(Ok(sizes)) if sizes.len() == queries.tables.len() + 1 => {
          for (table, &rows) in queries.tables.iter_mut().zip(&sizes) {
            table.reserve_index(rows)?;
          }
        },
        _ => eprintln!(
          "[aiur] ignoring AIUR_INDEX_SIZES={}: not index sizes for this program",
          path.display()
        ),
      }
    } else if !no_memoize
      && std::env::var("AIUR_AUTO_INDEX_SIZES").as_deref() != Ok("0")
      && let Some((table_hints, rom_hints)) =
        self.program.auto_index_size_hints()
    {
      // Soft-capped adaptive cross-shard/cross-join index pre-sizing:
      // eliminates doubling rehashes without ever failing tight-budget runs.
      const MAX_AUTO_PRESIZE_BYTES: usize = 512 << 20;
      let mut budgeted = 0usize;
      for (bucket_id, &rows) in rom_hints.iter().enumerate() {
        if rows == 0 {
          continue;
        }
        let est = memory.bucket_index_reservation_bytes(bucket_id, rows);
        if budgeted.saturating_add(est) > MAX_AUTO_PRESIZE_BYTES {
          continue;
        }
        if memory.reserve_bucket_index(bucket_id, rows).is_err() {
          break;
        }
        budgeted += est;
      }
      for (table, &rows) in queries.tables.iter_mut().zip(&table_hints) {
        if rows == 0 {
          continue;
        }
        let est = table.index_reservation_bytes(rows);
        if budgeted.saturating_add(est) > MAX_AUTO_PRESIZE_BYTES {
          continue;
        }
        if table.reserve_index(rows).is_err() {
          break;
        }
        budgeted += est;
      }
    }
    Ok((queries, memory))
  }

  fn execute_inner(
    &self,
    entry: &str,
    args: Vec<B::Element>,
    reservation: Option<&crate::budget::RecordReservation>,
    #[cfg(feature = "function-profile")] profile: Option<
      &mut crate::function_profile::FunctionProfiler,
    >,
  ) -> Result<Execution<B>, ExecutionError> {
    let error = |message| ExecutionError {
      function: entry.into(),
      instruction: 0,
      resource: None,
      message,
    };
    let selected = self.program.entry(entry).map_err(error)?;
    self.program.inputs[selected.function]
      .validate(&args, self.program.field)
      .map_err(error)?;
    let root = QueryInput { function: selected.function, args };
    let (queries, memory) = self.fresh_storage(reservation)?;
    let ram = RamStore::with_widths(self.program.ram_widths.iter().copied());
    let mutable_queries = MutableQueryLog::from_widths(
      (0..self.program.program.functions.len()).map(|i| {
        (self.program.inputs[i].width(), self.program.outputs[i].width())
      }),
    );
    let mut machine = Machine {
      #[cfg(feature = "function-profile")]
      profile,
      _profile_lifetime: std::marker::PhantomData,
      program: self.program,
      frames: vec![],
      reg_stack: vec![],
      arguments: vec![],
      output_buffer: vec![],
      hints: &self.bindings.sites,
      dispatch: self.dispatch(),
      sccs: self.program.depth.as_deref(),
      refs: self.program.refs.as_deref(),
      pending: crate::refs::Pending::default(),
      clock: 0,
      pending_ram: vec![],
      pending_subcalls: vec![],
      record: Execution {
        hints: self.bindings.clone(),
        output: vec![],
        queries,
        memory,
        ram,
        mutable_queries,
        final_clock: 0,
        instructions: 0,
        native_stack_bytes: 0,
        host_population: Default::default(),
      },
    };
    machine.run_query(root).inspect_err(|e| machine.print_backtrace(e))?;
    machine.record.queries.drop_prefetched();
    machine.record.memory.drop_prefetched();
    self
      .program
      .record_index_sizes(&machine.record.queries, &machine.record.memory);
    if self.program.refs.is_some() {
      machine.record.queries.compact_refs()?;
    }
    Ok(machine.record)
  }
}
impl<'a, B: FieldBackend> Machine<'a, '_, B> {
  #[inline(always)]
  fn finish_return(&mut self) -> Result<(), ExecutionError> {
    let frame = self.frames.last().unwrap();
    if self.program.output_needs_check[frame.function] {
      self.program.outputs[frame.function]
        .validate_registers(&self.arguments, self.program.field)
        .map_err(|e| self.error(e))?;
    }
    let frame = self.frames.pop().unwrap();
    let intra = self
      .frames
      .last()
      .is_some_and(|parent| self.intra(parent.function, frame.function));
    if let Some(parent) = self.frames.last_mut() {
      write_dest(
        &mut self.reg_stack[parent.reg_base..parent.reg_end],
        frame.destination,
        &self.arguments,
      );
      if intra {
        parent.depth = parent.depth.max(frame.depth.saturating_add(1));
      }
    } else {
      self.record.output = self.arguments.clone();
      if frame.kind == FrameKind::Mutable {
        self.record.final_clock = self.clock;
      }
    }
    match frame.kind {
      FrameKind::Mutable => {
        let t_out = self.clock;
        let ram_event_end = self.record.ram.log().len();
        let direct_ram = &self.pending_ram[frame.ram_mark..];
        let subcalls = &self.pending_subcalls[frame.subcall_mark..];
        self.record.mutable_queries.table_mut(frame.function).unwrap().finish(
          frame.query,
          t_out,
          &self.arguments,
          ram_event_end,
          direct_ram,
          subcalls,
        );
        self.pending_ram.truncate(frame.ram_mark);
        self.pending_subcalls.truncate(frame.subcall_mark);
      },
      FrameKind::PushPure => {
        let subcalls = &self.pending_subcalls[frame.subcall_mark..];
        self.record.mutable_queries.table_mut(frame.function).unwrap().finish(
          frame.query,
          0,
          &self.arguments,
          0,
          &[],
          subcalls,
        );
        self.pending_subcalls.truncate(frame.subcall_mark);
      },
      FrameKind::Memoized => {
        let finished = self.record.queries.tables[frame.function]
          .finish(frame.query, &self.arguments);
        finished.map_err(|e| self.storage_error(&e))?;
        let table = &mut self.record.queries.tables[frame.function];
        table.set_depth(frame.query, frame.depth);
        if let Some(refs) = &mut table.refs {
          let budget = &table.budget;
          self.pending.take(frame.refs, |pending| {
            refs.finish(frame.query, pending, budget)
          })?;
        }
      },
    }
    #[cfg(feature = "function-profile")]
    if let Some(profile) = &mut self.profile {
      profile.exit(false);
    }
    Ok(())
  }

  fn storage_error(
    &self,
    error: &crate::budget::StorageError,
  ) -> ExecutionError {
    match *error {
      crate::budget::StorageError::Resource(e) => e.into(),
      crate::budget::StorageError::Invalid(e) => self.error(e),
    }
  }

  #[cold]
  fn print_backtrace(&self, error: &ExecutionError) {
    if std::env::var_os("AIUR_BACKTRACE").is_none() {
      return;
    }
    for (index, frame) in self.frames.iter().rev().enumerate() {
      let name = self.program.callable_name(frame.function).unwrap_or("?");
      let pc = if index == 0 && name == error.function {
        error.instruction
      } else {
        frame.pc.saturating_sub(1)
      };
      let args: Vec<_> = if frame.kind.uses_push_log() {
        self
          .record
          .mutable_queries
          .table(frame.function)
          .and_then(|t| t.get(frame.query))
          .map(|r| {
            r.args.iter().map(|v| self.program.field.to_word(*v)).collect()
          })
          .unwrap_or_default()
      } else {
        self.record.queries.tables[frame.function]
          .input(frame.query)
          .iter()
          .map(|v| self.program.field.to_word(*v))
          .collect()
      };
      eprintln!("  at {name} pc {pc} query {} args {args:?}", frame.query);
    }
  }

  fn error(&self, message: impl Into<String>) -> ExecutionError {
    let (function, instruction) =
      self.frames.last().map_or(("<entry>".into(), 0), |f| {
        (
          self
            .program
            .callable_name(f.function)
            .unwrap_or("<unknown>")
            .to_owned(),
          f.pc,
        )
      });
    ExecutionError {
      function,
      instruction,
      message: message.into(),
      resource: None,
    }
  }

  /// Whether a call from `caller` to `callee` stays within an SCC of the
  /// depth circuits, so that the callee's height bounds the caller's.
  #[inline(always)]
  fn intra(&self, caller: usize, callee: usize) -> bool {
    self.sccs.is_some_and(|s| {
      let scc = s.get(callee).copied().unwrap_or(crate::trace::depth::NO_SCC);
      scc != crate::trace::depth::NO_SCC && s.get(caller) == Some(&scc)
    })
  }

  /// Hit: return the existing output and increment only this query's count.
  /// Miss: reserve a stable query ID, then start a function frame.
  /// Multiplicity zero marks an in-progress query, whose output cannot be used.
  #[inline(always)]
  fn request(
    &mut self,
    function_id: usize,
    destination: FrameDest<'a>,
  ) -> Result<Request, ExecutionError> {
    debug_assert!(function_id < self.program.program.functions.len());
    #[cfg(feature = "function-profile")]
    if let Some(profile) = &mut self.profile {
      profile.enter(function_id);
    }
    if self.program.is_mutable[function_id] {
      self.start_push_frame(function_id, FrameKind::Mutable, destination)?;
      return Ok(Request::Started);
    }
    if self.program.program.no_memoize {
      self.start_push_frame(function_id, FrameKind::PushPure, destination)?;
      return Ok(Request::Started);
    }
    let intra = self
      .frames
      .last()
      .is_some_and(|parent| self.intra(parent.function, function_id));
    let table = &mut self.record.queries.tables[function_id];
    let (hash, found) = table.lookup(&self.arguments);
    if let Some(id) = found {
      if table.count(id) == 0 {
        return Err(self.error("recursive query is already being evaluated"));
      }
      table.bump(id).ok_or_else(|| ExecutionError {
        function: "<query>".into(),
        instruction: 0,
        resource: None,
        message: "query multiplicity overflow".into(),
      })?;
      if intra {
        let height = table.depth(id);
        let parent = self.frames.last_mut().unwrap();
        parent.depth = parent.depth.max(height.saturating_add(1));
      }
      self.note(id)?;
      return Ok(Request::Cached(id));
    }
    self.start_frame(function_id, hash, destination)?;
    Ok(Request::Started)
  }

  #[inline(always)]
  fn start_frame(
    &mut self,
    function_id: usize,
    hash: u64,
    destination: FrameDest<'a>,
  ) -> Result<(), ExecutionError> {
    let budget = &self.record.queries.budget;
    let table = &mut self.record.queries.tables[function_id];
    let num_regs = self.program.function_registers[function_id];
    let reg_base = self.frames.last().map_or(0, |f| f.reg_end);
    let reg_end = reg_base + num_regs;
    // The checked bytecode initializes every register before reading it.
    // Keep already initialized high-water slots across nested calls.
    // Static definite-assignment checking prevents stale slots being read.
    if reg_end > self.reg_stack.len() {
      let extra = reg_end - self.reg_stack.len();
      budget.vector(&mut self.reg_stack, extra)?;
      self.reg_stack.resize(reg_end, self.program.field.zero());
    }
    let registers = &mut self.reg_stack[reg_base..reg_end];
    for &(reg, value) in &self.program.initial_registers[function_id] {
      registers[reg] = value;
    }
    registers[..self.arguments.len()].copy_from_slice(&self.arguments);
    let outputs = table.widths().1;
    let started = table.start(&self.arguments, outputs, hash);
    let query = started.map_err(|e| self.storage_error(&e))?;
    self.note(query)?;
    let budget = &self.record.queries.budget;
    budget.vector(&mut self.frames, 1)?;
    self.frames.push(Frame {
      function: function_id,
      query,
      reg_base,
      reg_end,
      pc: 0,
      cursor: 0,
      destination,
      depth: 0,
      refs: self.pending.mark(),
      records: self.refs.and_then(|plan| plan.functions[function_id].as_ref()),
      kind: FrameKind::Memoized,
      ram_mark: 0,
      subcall_mark: 0,
    });
    Ok(())
  }

  /// Start a push-log function frame (`FrameKind::Mutable` or `FrameKind::PushPure`):
  /// bypasses `QueryMap` memoization completely and reserves an append-only slot
  /// in `mutable_queries`. Mutable frames also record `t_in = clock` and perform
  /// the mandatory entry bump (`clock += 1`); pure `no_memoize` frames leave
  /// `clock` and RAM state completely untouched (`t_in = t_out = 0`).
  #[inline(always)]
  fn start_push_frame(
    &mut self,
    function_id: usize,
    kind: FrameKind,
    destination: FrameDest<'a>,
  ) -> Result<(), ExecutionError> {
    let (t_in, ram_event_start) = match kind {
      FrameKind::Mutable => {
        let t_in = self.clock;
        self.clock = self
          .clock
          .checked_add(1)
          .ok_or_else(|| self.error("logical clock overflow"))?;
        (t_in, self.record.ram.log().len())
      },
      FrameKind::PushPure => (0, 0),
      FrameKind::Memoized => unreachable!(),
    };
    let record_id = self
      .record
      .mutable_queries
      .table_mut(function_id)
      .unwrap()
      .start(t_in, &self.arguments, self.program.field.zero(), ram_event_start);
    if self.frames.last().is_some_and(|parent| parent.kind.uses_push_log()) {
      self.pending_subcalls.push((function_id, record_id));
    }
    let ram_mark = self.pending_ram.len();
    let subcall_mark = self.pending_subcalls.len();
    let budget = &self.record.queries.budget;
    let num_regs = self.program.function_registers[function_id];
    let reg_base = self.frames.last().map_or(0, |f| f.reg_end);
    let reg_end = reg_base + num_regs;
    if reg_end > self.reg_stack.len() {
      let extra = reg_end - self.reg_stack.len();
      budget.vector(&mut self.reg_stack, extra)?;
      self.reg_stack.resize(reg_end, self.program.field.zero());
    }
    let registers = &mut self.reg_stack[reg_base..reg_end];
    for &(reg, value) in &self.program.initial_registers[function_id] {
      registers[reg] = value;
    }
    registers[..self.arguments.len()].copy_from_slice(&self.arguments);
    budget.vector(&mut self.frames, 1)?;
    self.frames.push(Frame {
      function: function_id,
      query: record_id,
      reg_base,
      reg_end,
      pc: 0,
      cursor: 0,
      destination,
      depth: 0,
      refs: self.pending.mark(),
      records: None,
      kind,
      ram_mark,
      subcall_mark,
    });
    Ok(())
  }

  /// Records that the innermost query read row or address `value` at its
  /// current instruction, when its function records references.
  #[inline(always)]
  fn note(&mut self, value: usize) -> Result<(), ExecutionError> {
    let Some(frame) = self.frames.last() else { return Ok(()) };
    let Some(refs) = frame.records else { return Ok(()) };
    let site = refs.site(frame.pc);
    match refs.encode(site, value) {
      Some(reference) => self.pending.push(reference),
      None => {
        let table = &mut self.record.queries.tables[frame.function];
        if let Some(recorded) = &mut table.refs {
          recorded.wide(frame.query, site, value, &table.budget)?;
        }
      },
    }
    Ok(())
  }

  fn run_query(
    &mut self,
    root: QueryInput<B::Element>,
  ) -> Result<(), ExecutionError> {
    if root.function >= self.program.program.functions.len() {
      #[cfg(feature = "function-profile")]
      if let Some(profile) = &mut self.profile {
        profile.enter(root.function);
      }
      self.record.output.resize(
        self.program.outputs[root.function].width(),
        self.program.field.zero(),
      );
      self
        .record
        .queries
        .table_mut(root.function)
        .unwrap()
        .static_map
        .as_mut()
        .unwrap()
        .call(&root.args, &mut self.record.output)
        .map_err(|e| self.error(e))?;
      #[cfg(feature = "function-profile")]
      if let Some(profile) = &mut self.profile {
        profile.exit(false);
      }
      return Ok(());
    }
    self.arguments = root.args;
    let request = self.request(root.function, FrameDest::Wide(&[]))?;
    if !matches!(request, Request::Started) {
      self.record.output = if let Request::Cached(id) = request {
        self.record.queries.tables[root.function].output(id).output.into_owned()
      } else {
        vec![]
      };
      #[cfg(feature = "function-profile")]
      if let Some(profile) = &mut self.profile {
        profile.exit(true);
      }
      return Ok(());
    }
    // Row references are recorded per instruction site by `request`,
    // `start_frame` and the bytecode ROM arms, so recording takes those
    // paths instead of the inline ones.
    let recording = self.refs.is_some();
    let simple_memo = !recording && !self.program.has_push_log_functions;
    let program = self.program;
    let field = program.field;
    let dispatch_fns = &self.dispatch.functions;
    let reg_lists = &self.dispatch.reg_lists;
    let tests_arena = &self.dispatch.tests;
    let initial_registers = &program.initial_registers;
    let function_registers = &program.function_registers;
    let output_needs_check = &program.output_needs_check;
    let memory_needs_check = &program.memory_needs_check;
    let ram_needs_check = &program.ram_needs_check;
    let sccs = self.sccs;

    enum StepExit<'a> {
      Done,
      Return,
      CallFull {
        callee: usize,
        dest: &'a [u32],
        pc: usize,
        next: usize,
      },
      Bytecode {
        pc: usize,
        next: usize,
        memory_type: usize,
        ram_type: usize,
        branch: usize,
      },
    }

    #[inline(always)]
    fn site_error<B: FieldBackend>(
      program: &CheckedProgram<B>,
      function: usize,
      instruction: usize,
      message: impl Into<String>,
    ) -> ExecutionError {
      ExecutionError {
        function: program
          .callable_name(function)
          .unwrap_or("<unknown>")
          .to_owned(),
        instruction,
        resource: None,
        message: message.into(),
      }
    }

    while !self.frames.is_empty() {
      let exit = {
        let frames = &mut self.frames;
        let reg_stack = &mut self.reg_stack;
        let table_offset = self.record.queries.table_offset;
        let tables = &mut self.record.queries.tables;
        let budget = &self.record.queries.budget;
        let memory = &mut self.record.memory;
        let instructions = &mut self.record.instructions;
        let arguments = &mut self.arguments;
        let record_output = &mut self.record.output;
        #[cfg(feature = "function-profile")]
        let profile = &mut self.profile;

        let mut frame_idx = frames.len() - 1;
        let mut cur_fn = frames[frame_idx].function;
        let mut cur_reg_base = frames[frame_idx].reg_base;
        let mut cur_reg_end = frames[frame_idx].reg_end;
        let mut cursor = frames[frame_idx].cursor;
        let mut code = dispatch_fns[cur_fn].as_slice();

        loop {
          let step = &code[cursor];
          let Some(next_ins) = instructions.checked_add(step.instructions)
          else {
            return Err(site_error(
              program,
              cur_fn,
              step.pc,
              "instruction counter overflow",
            ));
          };
          *instructions = next_ins;
          let regs = &mut reg_stack[cur_reg_base..cur_reg_end];
          match &step.action {
            dispatch::Action::Literal { dest, value } => {
              #[cfg(feature = "function-profile-ops")]
              if let Some(profile) = profile.as_deref_mut() {
                profile.operation("literal");
              }
              regs[*dest as usize] = *value;
              cursor = step.next;
            },
            dispatch::Action::Copy1 { dest, src } => {
              #[cfg(feature = "function-profile-ops")]
              if let Some(profile) = profile.as_deref_mut() {
                profile.operation("copy");
              }
              regs[*dest as usize] = regs[*src as usize];
              cursor = step.next;
            },
            dispatch::Action::CopyDisjoint { dest_off, src_off, len } => {
              #[cfg(feature = "function-profile-ops")]
              if let Some(profile) = profile.as_deref_mut() {
                profile.operation("copy");
              }
              let len = *len as usize;
              let dsts =
                &reg_lists[*dest_off as usize..*dest_off as usize + len];
              let srcs = &reg_lists[*src_off as usize..*src_off as usize + len];
              for (&d, &s) in dsts.iter().zip(srcs) {
                regs[d as usize] = regs[s as usize];
              }
              cursor = step.next;
            },
            dispatch::Action::Neg { dest, src } => {
              #[cfg(feature = "function-profile-ops")]
              if let Some(profile) = profile.as_deref_mut() {
                profile.operation("neg");
              }
              regs[*dest as usize] = field.neg(regs[*src as usize]);
              cursor = step.next;
            },
            dispatch::Action::Add { dest, left, right } => {
              #[cfg(feature = "function-profile-ops")]
              if let Some(profile) = profile.as_deref_mut() {
                profile.operation("add");
              }
              regs[*dest as usize] =
                field.add(regs[*left as usize], regs[*right as usize]);
              cursor = step.next;
            },
            dispatch::Action::Sub { dest, left, right } => {
              #[cfg(feature = "function-profile-ops")]
              if let Some(profile) = profile.as_deref_mut() {
                profile.operation("sub");
              }
              regs[*dest as usize] =
                field.sub(regs[*left as usize], regs[*right as usize]);
              cursor = step.next;
            },
            dispatch::Action::Mul { dest, left, right } => {
              #[cfg(feature = "function-profile-ops")]
              if let Some(profile) = profile.as_deref_mut() {
                profile.operation("mul");
              }
              regs[*dest as usize] =
                field.mul(regs[*left as usize], regs[*right as usize]);
              cursor = step.next;
            },
            dispatch::Action::DivConst { dest, left, inv } => {
              #[cfg(feature = "function-profile-ops")]
              if let Some(profile) = profile.as_deref_mut() {
                profile.operation("div");
              }
              regs[*dest as usize] = field.mul(regs[*left as usize], *inv);
              cursor = step.next;
            },
            dispatch::Action::DivDyn { dest, left, right } => {
              #[cfg(feature = "function-profile-ops")]
              if let Some(profile) = profile.as_deref_mut() {
                profile.operation("div");
              }
              let Some(inv) = field.inverse(regs[*right as usize]) else {
                return Err(site_error(
                  program,
                  cur_fn,
                  step.pc,
                  "division by zero",
                ));
              };
              regs[*dest as usize] = field.mul(regs[*left as usize], inv);
              cursor = step.next;
            },
            dispatch::Action::PtrEq { dest, left, right } => {
              #[cfg(feature = "function-profile-ops")]
              if let Some(profile) = profile.as_deref_mut() {
                profile.operation("ptr_eq");
              }
              regs[*dest as usize] = field.from_u64(u64::from(
                regs[*left as usize] == regs[*right as usize],
              ));
              cursor = step.next;
            },
            dispatch::Action::BranchEq1 { reg, otherwise_cursor, value } => {
              #[cfg(feature = "function-profile-ops")]
              if let Some(profile) = profile.as_deref_mut() {
                profile.operation("branch");
              }
              if regs[*reg as usize] == *value {
                cursor = step.next;
              } else {
                cursor = *otherwise_cursor as usize;
              }
            },
            dispatch::Action::BranchEqN {
              tests_off,
              tests_len,
              otherwise_cursor,
            } => {
              #[cfg(feature = "function-profile-ops")]
              if let Some(profile) = profile.as_deref_mut() {
                profile.operation("branch");
              }
              let slice = &tests_arena[*tests_off as usize
                ..*tests_off as usize + *tests_len as usize];
              if slice.iter().all(|&(reg, value)| regs[reg as usize] == value) {
                cursor = step.next;
              } else {
                cursor = *otherwise_cursor as usize;
              }
            },
            dispatch::Action::GuardEq1 { reg, value } => {
              #[cfg(feature = "function-profile-ops")]
              if let Some(profile) = profile.as_deref_mut() {
                profile.operation("guard");
              }
              if regs[*reg as usize] != *value {
                let message =
                  match &program.execution_functions[cur_fn].code[step.pc] {
                    Instruction::Guard { message, .. } => message.as_str(),
                    _ => "guard failed",
                  };
                return Err(site_error(program, cur_fn, step.pc, message));
              }
              cursor = step.next;
            },
            dispatch::Action::GuardEqN { tests_off, tests_len } => {
              #[cfg(feature = "function-profile-ops")]
              if let Some(profile) = profile.as_deref_mut() {
                profile.operation("guard");
              }
              let slice = &tests_arena[*tests_off as usize
                ..*tests_off as usize + *tests_len as usize];
              if !slice.iter().all(|&(reg, value)| regs[reg as usize] == value)
              {
                let message =
                  match &program.execution_functions[cur_fn].code[step.pc] {
                    Instruction::Guard { message, .. } => message.as_str(),
                    _ => "guard failed",
                  };
                return Err(site_error(program, cur_fn, step.pc, message));
              }
              cursor = step.next;
            },
            dispatch::Action::AssertEq1 { left, right } => {
              #[cfg(feature = "function-profile-ops")]
              if let Some(profile) = profile.as_deref_mut() {
                profile.operation("assert_eq");
              }
              let lhs = regs[*left as usize];
              let rhs = regs[*right as usize];
              if lhs != rhs {
                let message =
                  match &program.execution_functions[cur_fn].code[step.pc] {
                    Instruction::AssertEq { message, .. } => {
                      message.as_deref().unwrap_or("equality assertion failed")
                    },
                    _ => "equality assertion failed",
                  };
                return Err(site_error(
                  program,
                  cur_fn,
                  step.pc,
                  format_assert_eq_mismatch(field, message, lhs, rhs, None),
                ));
              }
              cursor = step.next;
            },
            dispatch::Action::AssertEqSlice { left_off, right_off, len } => {
              #[cfg(feature = "function-profile-ops")]
              if let Some(profile) = profile.as_deref_mut() {
                profile.operation("assert_eq");
              }
              let len = *len as usize;
              let lhs =
                &reg_lists[*left_off as usize..*left_off as usize + len];
              let rhs =
                &reg_lists[*right_off as usize..*right_off as usize + len];
              if let Some((idx, (&l, &r))) = lhs
                .iter()
                .zip(rhs)
                .enumerate()
                .find(|&(_, (&l, &r))| regs[l as usize] != regs[r as usize])
              {
                let message =
                  match &program.execution_functions[cur_fn].code[step.pc] {
                    Instruction::AssertEq { message, .. } => {
                      message.as_deref().unwrap_or("equality assertion failed")
                    },
                    _ => "equality assertion failed",
                  };
                return Err(site_error(
                  program,
                  cur_fn,
                  step.pc,
                  format_assert_eq_mismatch(
                    field,
                    message,
                    regs[l as usize],
                    regs[r as usize],
                    (len > 1).then_some(idx),
                  ),
                ));
              }
              cursor = step.next;
            },
            dispatch::Action::Jump { target_cursor } => {
              #[cfg(feature = "function-profile-ops")]
              if let Some(profile) = profile.as_deref_mut() {
                profile.operation("jump");
              }
              cursor = *target_cursor as usize;
            },
            dispatch::Action::Load {
              pointer,
              memory_type,
              dest_off,
              dest_len,
            } => {
              if recording {
                frames[frame_idx].pc = step.pc;
                frames[frame_idx].cursor = cursor;
                break StepExit::Bytecode {
                  pc: step.pc,
                  next: step.next,
                  memory_type: *memory_type as usize,
                  ram_type: usize::MAX,
                  branch: step.next,
                };
              }
              #[cfg(feature = "function-profile-ops")]
              if let Some(profile) = profile.as_deref_mut() {
                profile.operation("load");
              }
              let Some(address) = field
                .try_to_u64(regs[*pointer as usize])
                .ok()
                .and_then(|address| usize::try_from(address).ok())
              else {
                return Err(site_error(
                  program,
                  cur_fn,
                  step.pc,
                  "ROM address overflow",
                ));
              };
              let value =
                match memory.load_and_bump(*memory_type as usize, address) {
                  Ok(value) => value,
                  Err(LoadError::Dangling) => {
                    return Err(site_error(
                      program,
                      cur_fn,
                      step.pc,
                      "dangling pointer",
                    ));
                  },
                  Err(LoadError::MultiplicityOverflow) => {
                    return Err(ExecutionError {
                      function: "<ROM>".into(),
                      instruction: 0,
                      resource: None,
                      message: "ROM multiplicity overflow".into(),
                    });
                  },
                };
              let dest_regs = &reg_lists
                [*dest_off as usize..*dest_off as usize + *dest_len as usize];
              write_compact(regs, dest_regs, value);
              cursor = step.next;
            },
            dispatch::Action::Store {
              dest,
              memory_type,
              value_off,
              value_len,
            } => {
              let memory_type = *memory_type as usize;
              if recording {
                frames[frame_idx].pc = step.pc;
                frames[frame_idx].cursor = cursor;
                break StepExit::Bytecode {
                  pc: step.pc,
                  next: step.next,
                  memory_type,
                  ram_type: usize::MAX,
                  branch: step.next,
                };
              }
              #[cfg(feature = "function-profile-ops")]
              if let Some(profile) = profile.as_deref_mut() {
                profile.operation("store");
              }
              let value_off = *value_off as usize;
              let value_len = *value_len as usize;
              let mut stack_vals = [field.zero(); 8];
              let store_vals: &[B::Element] = if value_len <= 8 {
                let src = &reg_lists[value_off..value_off + value_len];
                for (dst, &r) in stack_vals[..value_len].iter_mut().zip(src) {
                  *dst = regs[r as usize];
                }
                &stack_vals[..value_len]
              } else {
                arguments.clear();
                for &r in &reg_lists[value_off..value_off + value_len] {
                  arguments.push(regs[r as usize]);
                }
                arguments.as_slice()
              };
              if memory_needs_check[memory_type]
                && let Err(e) = program.memory_types[memory_type]
                  .1
                  .validate_registers(store_vals, field)
              {
                return Err(site_error(program, cur_fn, step.pc, e));
              }
              let address = match memory.intern_and_bump(
                memory_type,
                store_vals,
                field.modulus(),
              ) {
                Ok(address) => address,
                Err(InternBumpError::Storage(
                  crate::budget::StorageError::Resource(e),
                )) => {
                  return Err(ExecutionError::from(e));
                },
                Err(InternBumpError::Storage(
                  crate::budget::StorageError::Invalid(e),
                )) => {
                  return Err(site_error(program, cur_fn, step.pc, e));
                },
                Err(InternBumpError::MultiplicityOverflow) => {
                  return Err(ExecutionError {
                    function: "<ROM>".into(),
                    instruction: 0,
                    resource: None,
                    message: "ROM multiplicity overflow".into(),
                  });
                },
              };
              regs[*dest as usize] = field.from_u64(address);
              cursor = step.next;
            },
            dispatch::Action::DirectMap { function, op } => {
              #[cfg(feature = "function-profile-ops")]
              if let Some(profile) = profile.as_deref_mut() {
                profile.operation("table");
              }
              let map = tables[*function as usize - table_offset]
                .static_map
                .as_mut()
                .unwrap();
              if let Err(message) =
                op.eval(field, regs, reg_lists, map.counts_mut())
              {
                return Err(site_error(program, cur_fn, step.pc, message));
              }
              cursor = step.next;
            },
            dispatch::Action::DirectHint { kind, regs_off } => {
              #[cfg(feature = "function-profile-ops")]
              if let Some(profile) = profile.as_deref_mut() {
                profile.operation("hint");
              }
              if let Err(message) = dispatch::eval_direct_hint(
                *kind,
                field,
                regs,
                &reg_lists[*regs_off as usize..],
              ) {
                return Err(site_error(program, cur_fn, step.pc, message));
              }
              cursor = step.next;
            },
            dispatch::Action::Map { function, call } => {
              #[cfg(feature = "function-profile-ops")]
              if let Some(profile) = profile.as_deref_mut() {
                profile.operation("table");
              }
              let map =
                tables[*function - table_offset].static_map.as_mut().unwrap();
              if let Err(message) = call(regs, map.counts_mut()) {
                return Err(site_error(program, cur_fn, step.pc, message));
              }
              cursor = step.next;
            },
            dispatch::Action::Hint { call } => {
              #[cfg(feature = "function-profile-ops")]
              if let Some(profile) = profile.as_deref_mut() {
                profile.operation("hint");
              }
              if let Err(message) = call(regs) {
                return Err(site_error(program, cur_fn, step.pc, message));
              }
              cursor = step.next;
            },
            dispatch::Action::Call {
              callee,
              args_off,
              args_len,
              dest_off,
              dest_len,
            } => {
              #[cfg(feature = "function-profile-ops")]
              if let Some(profile) = profile.as_deref_mut() {
                profile.operation("call");
              }
              let callee = *callee as usize;
              let args_off = *args_off as usize;
              let args_len = *args_len as usize;
              let dest_regs = &reg_lists
                [*dest_off as usize..*dest_off as usize + *dest_len as usize];
              if simple_memo {
                #[cfg(feature = "function-profile")]
                if let Some(profile) = profile.as_deref_mut() {
                  profile.enter(callee);
                }
                let mut stack_args = [field.zero(); 8];
                let call_args: &[B::Element] = if args_len <= 8 {
                  let src = &reg_lists[args_off..args_off + args_len];
                  for (dst, &r) in stack_args[..args_len].iter_mut().zip(src) {
                    *dst = regs[r as usize];
                  }
                  &stack_args[..args_len]
                } else {
                  arguments.clear();
                  for &r in &reg_lists[args_off..args_off + args_len] {
                    arguments.push(regs[r as usize]);
                  }
                  arguments.as_slice()
                };
                let table = &mut tables[callee];
                let (hash, found) = table.lookup(call_args);
                if let Some(id) = found {
                  if table.count(id) == 0 {
                    return Err(site_error(
                      program,
                      cur_fn,
                      step.pc,
                      "recursive query is already being evaluated",
                    ));
                  }
                  if table.bump(id).is_none() {
                    return Err(ExecutionError {
                      function: "<query>".into(),
                      instruction: 0,
                      resource: None,
                      message: "query multiplicity overflow".into(),
                    });
                  }
                  if sccs.is_some_and(|s| {
                    let scc = s
                      .get(callee)
                      .copied()
                      .unwrap_or(crate::trace::depth::NO_SCC);
                    scc != crate::trace::depth::NO_SCC
                      && s.get(cur_fn) == Some(&scc)
                  }) {
                    let height = table.depth(id);
                    frames[frame_idx].depth =
                      frames[frame_idx].depth.max(height.saturating_add(1));
                  }
                  table.write_output_to_regs(id, dest_regs, regs);
                  #[cfg(feature = "function-profile")]
                  if let Some(profile) = profile.as_deref_mut() {
                    profile.exit(true);
                  }
                  cursor = step.next;
                  continue;
                }
                let outputs = table.widths().1;
                let query = match table.start(call_args, outputs, hash) {
                  Ok(query) => query,
                  Err(crate::budget::StorageError::Resource(e)) => {
                    return Err(ExecutionError::from(e));
                  },
                  Err(crate::budget::StorageError::Invalid(e)) => {
                    return Err(site_error(program, cur_fn, step.pc, e));
                  },
                };
                frames[frame_idx].pc = step.pc + 1;
                frames[frame_idx].cursor = step.next;
                let callee_regs = function_registers[callee];
                let callee_base = cur_reg_end;
                let callee_end = callee_base + callee_regs;
                if callee_end > reg_stack.len() {
                  let extra = callee_end - reg_stack.len();
                  budget.vector(reg_stack, extra)?;
                  reg_stack.resize(callee_end, field.zero());
                }
                let child_regs = &mut reg_stack[callee_base..callee_end];
                for &(reg, value) in &initial_registers[callee] {
                  child_regs[reg] = value;
                }
                child_regs[..call_args.len()].copy_from_slice(call_args);
                budget.vector(frames, 1)?;
                frames.push(Frame {
                  function: callee,
                  query,
                  reg_base: callee_base,
                  reg_end: callee_end,
                  pc: 0,
                  cursor: 0,
                  destination: FrameDest::Compact(dest_regs),
                  depth: 0,
                  refs: 0,
                  records: None,
                  kind: FrameKind::Memoized,
                  ram_mark: 0,
                  subcall_mark: 0,
                });
                frame_idx += 1;
                cur_fn = callee;
                cur_reg_base = callee_base;
                cur_reg_end = callee_end;
                cursor = 0;
                code = dispatch_fns[callee].as_slice();
                continue;
              }
              arguments.clear();
              for &r in &reg_lists[args_off..args_off + args_len] {
                arguments.push(regs[r as usize]);
              }
              frames[frame_idx].pc = step.pc;
              frames[frame_idx].cursor = cursor;
              break StepExit::CallFull {
                callee,
                dest: dest_regs,
                pc: step.pc,
                next: step.next,
              };
            },
            dispatch::Action::Return { vals_off, vals_len } => {
              #[cfg(feature = "function-profile-ops")]
              if let Some(profile) = profile.as_deref_mut() {
                profile.operation("return");
              }
              let vals_off = *vals_off as usize;
              let vals_len = *vals_len as usize;
              if simple_memo {
                let mut stack_rets = [field.zero(); 8];
                let ret_vals: &[B::Element] = if vals_len <= 8 {
                  let src = &reg_lists[vals_off..vals_off + vals_len];
                  for (dst, &r) in stack_rets[..vals_len].iter_mut().zip(src) {
                    *dst = regs[r as usize];
                  }
                  &stack_rets[..vals_len]
                } else {
                  arguments.clear();
                  for &r in &reg_lists[vals_off..vals_off + vals_len] {
                    arguments.push(regs[r as usize]);
                  }
                  arguments.as_slice()
                };
                if output_needs_check[cur_fn]
                  && let Err(e) =
                    program.outputs[cur_fn].validate_registers(ret_vals, field)
                {
                  return Err(site_error(program, cur_fn, step.pc, e));
                }
                let frame = frames.pop().unwrap();
                let table = &mut tables[cur_fn];
                match table.finish(frame.query, ret_vals) {
                  Ok(()) => {},
                  Err(crate::budget::StorageError::Resource(e)) => {
                    return Err(ExecutionError::from(e));
                  },
                  Err(crate::budget::StorageError::Invalid(e)) => {
                    return Err(site_error(program, cur_fn, step.pc, e));
                  },
                }
                table.set_depth(frame.query, frame.depth);
                #[cfg(feature = "function-profile")]
                if let Some(profile) = profile.as_deref_mut() {
                  profile.exit(false);
                }
                if let Some(parent) = frames.last_mut() {
                  let parent_regs =
                    &mut reg_stack[parent.reg_base..parent.reg_end];
                  write_dest(parent_regs, frame.destination, ret_vals);
                  if sccs.is_some_and(|s| {
                    let scc = s
                      .get(cur_fn)
                      .copied()
                      .unwrap_or(crate::trace::depth::NO_SCC);
                    scc != crate::trace::depth::NO_SCC
                      && s.get(parent.function) == Some(&scc)
                  }) {
                    parent.depth =
                      parent.depth.max(frame.depth.saturating_add(1));
                  }
                  frame_idx -= 1;
                  cur_fn = parent.function;
                  cur_reg_base = parent.reg_base;
                  cur_reg_end = parent.reg_end;
                  cursor = parent.cursor;
                  code = dispatch_fns[cur_fn].as_slice();
                  continue;
                }
                record_output.clear();
                record_output.extend_from_slice(ret_vals);
                break StepExit::Done;
              }
              arguments.clear();
              for &r in &reg_lists[vals_off..vals_off + vals_len] {
                arguments.push(regs[r as usize]);
              }
              frames[frame_idx].pc = step.pc;
              frames[frame_idx].cursor = cursor;
              break StepExit::Return;
            },
            dispatch::Action::ReturnPlan { plan } => {
              #[cfg(feature = "function-profile-ops")]
              if let Some(profile) = profile.as_deref_mut() {
                profile.operation("return");
              }
              let ret = program.returns[cur_fn][*plan].as_ref().unwrap();
              arguments.clear();
              arguments.extend(ret.values.iter().map(|r| regs[*r]));
              frames[frame_idx].pc = step.pc;
              frames[frame_idx].cursor = cursor;
              break StepExit::Return;
            },
            dispatch::Action::Bytecode { memory_type, ram_type, branch } => {
              frames[frame_idx].pc = step.pc;
              frames[frame_idx].cursor = cursor;
              break StepExit::Bytecode {
                pc: step.pc,
                next: step.next,
                memory_type: *memory_type,
                ram_type: *ram_type,
                branch: *branch,
              };
            },
          }
        }
      };

      match exit {
        StepExit::Done => break,
        StepExit::Return => {
          self.finish_return()?;
        },
        StepExit::CallFull { callee, dest, pc, next } => {
          let frame_idx = self.frames.len() - 1;
          let output = self.request(callee, FrameDest::Compact(dest))?;
          self.frames[frame_idx].pc = pc + 1;
          self.frames[frame_idx].cursor = next;
          if !matches!(output, Request::Started) {
            if let Request::Cached(id) = output {
              let output = self.record.queries.tables[callee]
                .output_in(id, &mut self.arguments);
              let frame = &self.frames[frame_idx];
              write_compact(
                &mut self.reg_stack[frame.reg_base..frame.reg_end],
                dest,
                output,
              );
            }
            #[cfg(feature = "function-profile")]
            if let Some(profile) = &mut self.profile {
              profile.exit(true);
            }
          }
        },
        StepExit::Bytecode { pc, next, memory_type, ram_type, branch } => {
          let frame_idx = self.frames.len() - 1;
          let cur_fn = self.frames[frame_idx].function;
          let reg_base = self.frames[frame_idx].reg_base;
          let reg_end = self.frames[frame_idx].reg_end;
          let instruction = &program.execution_functions[cur_fn].code[pc];
          use Instruction::{
            Alloc, AllocSlice, AssertEq, Binary, Branch, Call, Copy, Fail,
            Guard, Hint, Jump, Literal, Load, MutPtrEq, Neg, PtrEq, Read, Ret,
            SliceLen, SliceRead, SliceSub, SliceWrite, Store, Write,
          };
          #[cfg(feature = "function-profile-ops")]
          if let Some(profile) = &mut self.profile {
            profile.operation(match instruction {
              Literal { .. } => "literal",
              Copy { .. } => "copy",
              Neg { .. } => "neg",
              Binary { operator, .. } => match operator {
                BinOp::Add => "add",
                BinOp::Sub => "sub",
                BinOp::Mul => "mul",
                BinOp::Div => "div",
              },
              Guard { .. } => "guard",
              Branch { .. } => "branch",
              Jump { .. } => "jump",
              Call { function, .. }
                if *function >= program.program.functions.len() =>
              {
                "table"
              },
              Call { .. } => "call",
              Store { .. } => "store",
              Load { .. } => "load",
              Alloc { .. } => "alloc",
              Read { .. } => "read",
              Write { .. } => "write",
              AllocSlice { .. } => "alloc_slice",
              SliceLen { .. } => "slice_len",
              SliceRead { .. } => "slice_read",
              SliceWrite { .. } => "slice_write",
              SliceSub { .. } => "slice_sub",
              Hint { .. } => "hint",
              AssertEq { .. } => "assert_eq",
              Ret { .. } => "return",
              Fail { .. } => "fail",
              PtrEq { .. } => "ptr_eq",
              MutPtrEq { .. } => "mut_ptr_eq",
            });
          }
          match instruction {
            Literal { dest, value } => {
              self.reg_stack[reg_base + *dest] = *value;
            },
            Copy { dest, source } => {
              let regs = &mut self.reg_stack[reg_base..reg_end];
              self.arguments.clear();
              self.arguments.extend(source.iter().map(|r| regs[*r]));
              write_wide(regs, dest, &self.arguments);
            },
            Neg { dest, source } => {
              let regs = &mut self.reg_stack[reg_base..reg_end];
              regs[*dest] = field.neg(regs[*source]);
            },
            Binary { dest, operator, left, right } => {
              let (a, b) = (
                self.reg_stack[reg_base + *left],
                self.reg_stack[reg_base + *right],
              );
              let result = match operator {
                BinOp::Add => field.add(a, b),
                BinOp::Sub => field.sub(a, b),
                BinOp::Mul => field.mul(a, b),
                BinOp::Div => match program.division_inverses[cur_fn][pc]
                  .or_else(|| field.inverse(b))
                {
                  Some(inv) => field.mul(a, inv),
                  None => return Err(self.error("division by zero")),
                },
              };
              self.reg_stack[reg_base + *dest] = result;
            },
            Guard { tests, message } => {
              let regs = &self.reg_stack[reg_base..reg_end];
              if !tests.iter().all(|(reg, value)| regs[*reg] == *value) {
                return Err(self.error(message));
              }
            },
            Branch { tests, otherwise } => {
              let regs = &self.reg_stack[reg_base..reg_end];
              if !tests.iter().all(|(reg, value)| regs[*reg] == *value) {
                self.frames[frame_idx].pc = *otherwise;
                self.frames[frame_idx].cursor = branch;
                continue;
              }
            },
            Jump { target } => {
              self.frames[frame_idx].pc = *target;
              self.frames[frame_idx].cursor = branch;
              continue;
            },
            Call { function, args, dest } => {
              if let Some(map) = self
                .record
                .queries
                .table_mut(*function)
                .and_then(|t| t.static_map.as_mut())
              {
                let regs = &mut self.reg_stack[reg_base..reg_end];
                self.arguments.clear();
                self.arguments.extend(args.iter().map(|r| regs[*r]));
                self.output_buffer.resize(dest.len(), field.zero());
                let result = map
                  .call(&self.arguments, &mut self.output_buffer)
                  .map(|()| {
                    write_wide(regs, dest, &self.output_buffer);
                  });
                result.map_err(|message| {
                  site_error(program, cur_fn, pc, message)
                })?;
                self.frames[frame_idx].pc = pc + 1;
                self.frames[frame_idx].cursor = next;
                continue;
              }
              let regs = &self.reg_stack[reg_base..reg_end];
              self.arguments.clear();
              self.arguments.extend(args.iter().map(|r| regs[*r]));
              let output = self.request(*function, FrameDest::Wide(dest))?;
              self.frames[frame_idx].pc = pc + 1;
              self.frames[frame_idx].cursor = next;
              if !matches!(output, Request::Started) {
                if let Request::Cached(id) = output {
                  let output = self.record.queries.tables[*function]
                    .output_in(id, &mut self.arguments);
                  write_wide(
                    &mut self.reg_stack[reg_base..reg_end],
                    dest,
                    output,
                  );
                }
                #[cfg(feature = "function-profile")]
                if let Some(profile) = &mut self.profile {
                  profile.exit(true);
                }
              }
              continue;
            },
            Store { value, dest, .. } => {
              let regs = &self.reg_stack[reg_base..reg_end];
              self.arguments.clear();
              self.arguments.extend(value.iter().map(|r| regs[*r]));
              if memory_needs_check[memory_type] {
                program.memory_types[memory_type]
                  .1
                  .validate_registers(&self.arguments, field)
                  .map_err(|e| self.error(e))?;
              }
              let address = match self.record.memory.intern_and_bump(
                memory_type,
                &self.arguments,
                field.modulus(),
              ) {
                Ok(address) => address,
                Err(InternBumpError::Storage(
                  crate::budget::StorageError::Resource(e),
                )) => return Err(ExecutionError::from(e)),
                Err(InternBumpError::Storage(
                  crate::budget::StorageError::Invalid(e),
                )) => return Err(self.error(e)),
                Err(InternBumpError::MultiplicityOverflow) => {
                  return Err(ExecutionError {
                    function: "<ROM>".into(),
                    instruction: 0,
                    resource: None,
                    message: "ROM multiplicity overflow".into(),
                  });
                },
              };
              let address_usize = usize::try_from(address)
                .map_err(|_err| self.error("ROM address overflow"))?;
              self.note(address_usize)?;
              self.reg_stack[reg_base + *dest] = field.from_u64(address);
            },
            Load { pointer, dest, .. } => {
              let address = usize::try_from(
                field.try_to_u64(self.reg_stack[reg_base + *pointer]).map_err(
                  |error| self.error(format!("ROM address overflow: {error}")),
                )?,
              )
              .ok()
              .ok_or_else(|| self.error("ROM address overflow"))?;
              let value =
                match self.record.memory.load_and_bump(memory_type, address) {
                  Ok(value) => value,
                  Err(LoadError::Dangling) => {
                    return Err(self.error("dangling pointer"));
                  },
                  Err(LoadError::MultiplicityOverflow) => {
                    return Err(ExecutionError {
                      function: "<ROM>".into(),
                      instruction: 0,
                      resource: None,
                      message: "ROM multiplicity overflow".into(),
                    });
                  },
                };
              write_wide(&mut self.reg_stack[reg_base..reg_end], dest, value);
              self.note(address)?;
            },
            Hint { key, dest, .. } => {
              let site = self.hints[cur_fn][pc].as_ref().unwrap();
              let regs = &mut self.reg_stack[reg_base..reg_end];
              self.arguments.clear();
              self.arguments.extend(key.iter().map(|r| regs[*r]));
              self.output_buffer.resize(dest.len(), field.zero());
              let result = site
                .evaluate(&self.arguments, &mut self.output_buffer, field)
                .map(|()| {
                  write_wide(regs, dest, &self.output_buffer);
                });
              result
                .map_err(|message| site_error(program, cur_fn, pc, message))?;
            },
            AssertEq { left, right, message, runtime_check } => {
              let regs = &self.reg_stack[reg_base..reg_end];
              if *runtime_check
                && let Some((idx, (&a, &b))) = left
                  .iter()
                  .zip(right)
                  .enumerate()
                  .find(|&(_, (&a, &b))| regs[a] != regs[b])
              {
                let base =
                  message.as_deref().unwrap_or("equality assertion failed");
                let detail = format_assert_eq_mismatch(
                  field,
                  base,
                  regs[a],
                  regs[b],
                  (left.len() > 1).then_some(idx),
                );
                return Err(self.error(detail));
              }
            },
            Ret { value } => {
              let regs = &self.reg_stack[reg_base..reg_end];
              self.arguments.clear();
              self.arguments.extend(value.iter().map(|r| regs[*r]));
              self.finish_return()?;
              continue;
            },
            Fail { message } => return Err(self.error(message)),
            PtrEq { dest, left, right } | MutPtrEq { dest, left, right } => {
              let regs = &mut self.reg_stack[reg_base..reg_end];
              regs[*dest] =
                field.from_u64(u64::from(regs[*left] == regs[*right]));
            },
            Alloc { values, dest, .. } => {
              let regs = &self.reg_stack[reg_base..reg_end];
              self.arguments.clear();
              self.arguments.extend(values.iter().map(|r| regs[*r]));
              if ram_needs_check[ram_type] {
                program.ram_types[ram_type]
                  .1
                  .validate_registers(&self.arguments, field)
                  .map_err(|e| self.error(e))?;
              }
              let width = program.ram_types[ram_type].1.width();
              let cur_ts = self.clock;
              let ev_idx = self.record.ram.log().len();
              let addr = self
                .record
                .ram
                .try_alloc(width, &self.arguments, cur_ts)
                .map_err(|e| self.error(e.to_string()))?;
              let addr_u64 = u64::try_from(addr)
                .map_err(|_err| self.error("RAM address overflow"))?;
              if B::Word::from(addr_u64) >= field.modulus() {
                return Err(self.error("RAM exceeds field capacity"));
              }
              self.pending_ram.push(ev_idx);
              self.clock = self
                .clock
                .checked_add(1)
                .ok_or_else(|| self.error("logical clock overflow"))?;
              self.reg_stack[reg_base + *dest] = field.from_u64(addr_u64);
            },
            Read { pointer, dest, .. } => {
              let addr = usize::try_from(
                field.try_to_u64(self.reg_stack[reg_base + *pointer]).map_err(
                  |error| self.error(format!("RAM address overflow: {error}")),
                )?,
              )
              .ok()
              .ok_or_else(|| self.error("RAM address overflow"))?;
              let width = program.ram_types[ram_type].1.width();
              let cur_ts = self.clock;
              let ev_idx = self.record.ram.log().len();
              let (words, _prev_ts) =
                match self.record.ram.read(width, addr, cur_ts) {
                  Ok(res) => res,
                  Err(e) => return Err(self.error(e.to_string())),
                };
              write_wide(&mut self.reg_stack[reg_base..reg_end], dest, words);
              self.pending_ram.push(ev_idx);
              self.clock = self
                .clock
                .checked_add(1)
                .ok_or_else(|| self.error("logical clock overflow"))?;
            },
            Write { pointer, values, .. } => {
              let addr = usize::try_from(
                field.try_to_u64(self.reg_stack[reg_base + *pointer]).map_err(
                  |error| self.error(format!("RAM address overflow: {error}")),
                )?,
              )
              .ok()
              .ok_or_else(|| self.error("RAM address overflow"))?;
              let regs = &self.reg_stack[reg_base..reg_end];
              self.arguments.clear();
              self.arguments.extend(values.iter().map(|r| regs[*r]));
              if ram_needs_check[ram_type] {
                program.ram_types[ram_type]
                  .1
                  .validate_registers(&self.arguments, field)
                  .map_err(|e| self.error(e))?;
              }
              let width = program.ram_types[ram_type].1.width();
              let cur_ts = self.clock;
              let ev_idx = self.record.ram.log().len();
              self
                .record
                .ram
                .write_in_place(width, addr, &self.arguments, cur_ts)
                .map_err(|e| self.error(e.to_string()))?;
              self.pending_ram.push(ev_idx);
              self.clock = self
                .clock
                .checked_add(1)
                .ok_or_else(|| self.error("logical clock overflow"))?;
            },
            AllocSlice { init, len, dest, .. } => {
              let len_u64 =
                field.try_to_u64(self.reg_stack[reg_base + *len]).map_err(
                  |error| self.error(format!("slice length overflow: {error}")),
                )?;
              if len_u64 >= (1u64 << 48) {
                return Err(self.error("slice length exceeds 48-bit bound"));
              }
              let len_usize = usize::try_from(len_u64)
                .map_err(|_err| self.error("slice length overflow"))?;
              let regs = &self.reg_stack[reg_base..reg_end];
              self.arguments.clear();
              self.arguments.extend(init.iter().map(|r| regs[*r]));
              if ram_needs_check[ram_type] {
                program.ram_types[ram_type]
                  .1
                  .validate_registers(&self.arguments, field)
                  .map_err(|e| self.error(e))?;
              }
              let width = program.ram_types[ram_type].1.width();
              let cur_ts = self.clock;
              let ev_start = self.record.ram.log().len();
              let (base, end_ts) = self
                .record
                .ram
                .alloc_slice(width, &self.arguments, len_usize, cur_ts)
                .map_err(|e| self.error(e.to_string()))?;
              let base_u64 = u64::try_from(base)
                .map_err(|_err| self.error("RAM address overflow"))?;
              if len_usize > 0 {
                let last_addr = base_u64
                  .checked_add(len_u64 - 1)
                  .ok_or_else(|| self.error("RAM address overflow"))?;
                if B::Word::from(last_addr) >= field.modulus() {
                  return Err(self.error("RAM exceeds field capacity"));
                }
                self.pending_ram.push(ev_start);
              }
              self.clock = end_ts;
              self.reg_stack[reg_base + dest[0]] = field.from_u64(base_u64);
              self.reg_stack[reg_base + dest[1]] = field.from_u64(len_u64);
            },
            SliceLen { slice, dest, .. } => {
              let len_val = self.reg_stack[reg_base + slice[1]];
              self.reg_stack[reg_base + *dest] = len_val;
            },
            SliceRead { slice, index, dest, .. } => {
              let base_u64 =
                field.try_to_u64(self.reg_stack[reg_base + slice[0]]).map_err(
                  |error| self.error(format!("slice base overflow: {error}")),
                )?;
              let len_u64 =
                field.try_to_u64(self.reg_stack[reg_base + slice[1]]).map_err(
                  |error| self.error(format!("slice length overflow: {error}")),
                )?;
              let idx_u64 =
                field.try_to_u64(self.reg_stack[reg_base + *index]).map_err(
                  |error| self.error(format!("slice index overflow: {error}")),
                )?;
              if idx_u64 >= len_u64 {
                return Err(self.error(format!(
                  "slice index {idx_u64} out of bounds for slice length {len_u64}"
                )));
              }
              if idx_u64 >= (1u64 << 48)
                || (len_u64 - 1 - idx_u64) >= (1u64 << 48)
              {
                return Err(
                  self.error("slice index or length exceeds 48-bit bound"),
                );
              }
              let addr_u64 = base_u64
                .checked_add(idx_u64)
                .ok_or_else(|| self.error("RAM address overflow"))?;
              let addr = usize::try_from(addr_u64)
                .map_err(|_err| self.error("RAM address overflow"))?;
              let width = program.ram_types[ram_type].1.width();
              let cur_ts = self.clock;
              let ev_idx = self.record.ram.log().len();
              let (words, _prev_ts) =
                match self.record.ram.read(width, addr, cur_ts) {
                  Ok(res) => res,
                  Err(e) => return Err(self.error(e.to_string())),
                };
              write_wide(&mut self.reg_stack[reg_base..reg_end], dest, words);
              self.pending_ram.push(ev_idx);
              self.clock = self
                .clock
                .checked_add(1)
                .ok_or_else(|| self.error("logical clock overflow"))?;
            },
            SliceWrite { slice, index, values, .. } => {
              let base_u64 =
                field.try_to_u64(self.reg_stack[reg_base + slice[0]]).map_err(
                  |error| self.error(format!("slice base overflow: {error}")),
                )?;
              let len_u64 =
                field.try_to_u64(self.reg_stack[reg_base + slice[1]]).map_err(
                  |error| self.error(format!("slice length overflow: {error}")),
                )?;
              let idx_u64 =
                field.try_to_u64(self.reg_stack[reg_base + *index]).map_err(
                  |error| self.error(format!("slice index overflow: {error}")),
                )?;
              if idx_u64 >= len_u64 {
                return Err(self.error(format!(
                  "slice index {idx_u64} out of bounds for slice length {len_u64}"
                )));
              }
              if idx_u64 >= (1u64 << 48)
                || (len_u64 - 1 - idx_u64) >= (1u64 << 48)
              {
                return Err(
                  self.error("slice index or length exceeds 48-bit bound"),
                );
              }
              let addr_u64 = base_u64
                .checked_add(idx_u64)
                .ok_or_else(|| self.error("RAM address overflow"))?;
              let addr = usize::try_from(addr_u64)
                .map_err(|_err| self.error("RAM address overflow"))?;
              let regs = &self.reg_stack[reg_base..reg_end];
              self.arguments.clear();
              self.arguments.extend(values.iter().map(|r| regs[*r]));
              if ram_needs_check[ram_type] {
                program.ram_types[ram_type]
                  .1
                  .validate_registers(&self.arguments, field)
                  .map_err(|e| self.error(e))?;
              }
              let width = program.ram_types[ram_type].1.width();
              let cur_ts = self.clock;
              let ev_idx = self.record.ram.log().len();
              self
                .record
                .ram
                .write_in_place(width, addr, &self.arguments, cur_ts)
                .map_err(|e| self.error(e.to_string()))?;
              self.pending_ram.push(ev_idx);
              self.clock = self
                .clock
                .checked_add(1)
                .ok_or_else(|| self.error("logical clock overflow"))?;
            },
            SliceSub { slice, start, len, dest, .. } => {
              let base_u64 =
                field.try_to_u64(self.reg_stack[reg_base + slice[0]]).map_err(
                  |error| self.error(format!("slice base overflow: {error}")),
                )?;
              let slice_len_u64 =
                field.try_to_u64(self.reg_stack[reg_base + slice[1]]).map_err(
                  |error| self.error(format!("slice length overflow: {error}")),
                )?;
              let start_u64 = field
                .try_to_u64(self.reg_stack[reg_base + *start])
                .map_err(|error| {
                  self.error(format!("slice_sub start overflow: {error}"))
                })?;
              let new_len_u64 = field
                .try_to_u64(self.reg_stack[reg_base + *len])
                .map_err(|error| {
                  self.error(format!("slice_sub len overflow: {error}"))
                })?;
              let end_u128 = u128::from(start_u64) + u128::from(new_len_u64);
              if end_u128 > u128::from(slice_len_u64) {
                return Err(self.error(format!(
                  "slice_sub [{start_u64}..+{new_len_u64}) out of bounds for slice length {slice_len_u64}"
                )));
              }
              let rem_u64 = slice_len_u64 - start_u64 - new_len_u64;
              if start_u64 >= (1u64 << 48)
                || new_len_u64 >= (1u64 << 48)
                || rem_u64 >= (1u64 << 48)
              {
                return Err(self.error("slice_sub bounds exceed 48-bit bound"));
              }
              let out_base_u64 = if new_len_u64 == 0 {
                0
              } else {
                base_u64
                  .checked_add(start_u64)
                  .ok_or_else(|| self.error("slice_sub address overflow"))?
              };
              self.reg_stack[reg_base + dest[0]] = field.from_u64(out_base_u64);
              self.reg_stack[reg_base + dest[1]] = field.from_u64(new_len_u64);
            },
          }
          self.frames[frame_idx].pc = pc + 1;
          self.frames[frame_idx].cursor = next;
        },
      }
    }
    Ok(())
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::{
    bytecode::{Entry, Function, Program, VERSION},
    value::IoType,
  };

  const GOLDILOCKS: u64 = 0xffff_ffff_0000_0001;

  #[test]
  fn assert_eq_single_word_mismatch_reports_hex_and_decimal_values() {
    let prog = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      no_memoize: false,
      functions: vec![
        Function {
          name: "check_code".into(),
          params: vec![Type::Field, Type::Field],
          result: Type::Field,
          registers: 2,
          code: vec![
            Instruction::AssertEq {
              left: vec![0],
              right: vec![1],
              message: Some("verifier returned non-1".into()),
              runtime_check: true,
            },
            Instruction::Ret { value: vec![0] },
          ],
          is_mutable: false,
        },
        Function {
          name: "check_default".into(),
          params: vec![Type::Field, Type::Field],
          result: Type::Field,
          registers: 2,
          code: vec![
            Instruction::AssertEq {
              left: vec![0],
              right: vec![1],
              message: None,
              runtime_check: true,
            },
            Instruction::Ret { value: vec![0] },
          ],
          is_mutable: false,
        },
      ],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![
        Entry {
          name: "check_code".into(),
          function: 0,
          inputs: vec![IoType::Field, IoType::Field],
          output: Some(IoType::Field),
        },
        Entry {
          name: "check_default".into(),
          function: 1,
          inputs: vec![IoType::Field, IoType::Field],
          output: Some(IoType::Field),
        },
      ],
    }
    .check()
    .unwrap();

    let err = prog.execute("check_code", vec![0x1020_0042, 1]).unwrap_err();
    assert_eq!(
      err.message,
      "verifier returned non-1 (got=0x10200042 (270532674), expected=0x1 (1))"
    );

    let err = prog.execute("check_default", vec![42, 7]).unwrap_err();
    assert_eq!(
      err.message,
      "equality assertion failed (got=0x2a (42), expected=0x7 (7))"
    );
  }

  #[test]
  fn assert_eq_slice_mismatch_reports_first_differing_word() {
    let pair = Type::Tuple { items: vec![Type::Field; 2] };
    let io_pair = IoType::Tuple { items: vec![IoType::Field; 2] };
    let prog = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      no_memoize: false,
      functions: vec![Function {
        name: "check_pair".into(),
        params: vec![pair.clone(), pair],
        result: Type::Field,
        registers: 4,
        code: vec![
          Instruction::AssertEq {
            left: vec![0, 1],
            right: vec![2, 3],
            message: Some("pair mismatch".into()),
            runtime_check: true,
          },
          Instruction::Ret { value: vec![0] },
        ],
        is_mutable: false,
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "check_pair".into(),
        function: 0,
        inputs: vec![io_pair.clone(), io_pair],
        output: Some(IoType::Field),
      }],
    }
    .check()
    .unwrap();

    let err = prog.execute("check_pair", vec![7, 0x1a, 7, 0x2b]).unwrap_err();
    assert_eq!(
      err.message,
      "pair mismatch (word 1: got=0x1a (26), expected=0x2b (43))"
    );
  }
}
