//! Static DAG hypergraph sharder and sub-environment extraction.

#![allow(
  clippy::cast_possible_truncation,
  clippy::cast_precision_loss,
  clippy::cast_sign_loss,
  clippy::map_err_ignore,
  clippy::needless_range_loop
)]

use rustc_hash::{FxHashMap, FxHashSet};
use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::sync::atomic::{AtomicU32, AtomicUsize, Ordering};
use std::time::Instant;

use crate::constant::ConstantInfo as IxonCI;
use crate::env::Env as IxonEnv;
use crate::lazy::ConstVariantTag;
use ix_common::address::Address;

/// Recurse the two halves of a bisection in parallel (rayon) when the parent
/// sub-problem is at least this large; below it the join overhead isn't worth
/// it. The two halves own disjoint block sets, so their writes to the shared
/// (atomic) assignment buffer never alias.
const PARALLEL_THRESHOLD: usize = 4_000;

/// Target vertex count for the coarsest graph in the multilevel V-cycle. We
/// coarsen down to roughly this many supervertices, decide the global cut there
/// (cheaply, at high quality), then uncoarsen and locally refine. Small enough
/// that greedy + full FM on it is instant; large enough to still admit a
/// balanced bisection.
const COARSEST_TARGET: usize = 256;

/// Stop coarsening if a matching pass fails to shrink the graph by at least
/// `1 − COARSEN_STALL_RATIO` (here 10%). Guards against spinning on graphs with
/// few matchable pairs (very sparse or hub-dominated subs); [`bisect`] then
/// falls back to refining whatever level was reached.
const COARSEN_STALL_RATIO: f64 = 0.90;

/// Nets larger than this are skipped when rating vertices for heavy-edge
/// matching: a co-pin of an `m`-pin net earns only `weight/(m−1)` toward a
/// match, so large nets carry negligible clustering signal while costing `O(m)`
/// to scan. Keeping the matching rating near-linear bounds coarsening time.
const MATCH_NET_CAP: usize = 100;

/// FM passes per level during uncoarsening. The projected partition is already
/// globally good, so a single boundary-refinement pass suffices to clean up each
/// level's cut frontier (passes also stop early once one yields no improvement).
const REFINE_PASSES: u32 = 1;

/// Initial-partition restarts on the (tiny) coarsest graph: greedy graph-growing
/// from this many diverse deterministic seeds, each FM-refined, keeping the
/// lowest-cut result. Graph-growing from a single seed can "leak" across a thin
/// bridge between two clusters; diverse seeds (one of which starts far from the
/// bridge) recover the clean cut. Cheap — the coarsest graph is ≈
/// [`COARSEST_TARGET`] vertices and this runs once per bisection.
const INITIAL_RESTARTS: usize = 4;

/// Bisections of at least this many vertices are logged by [`PartitionProgress`]
/// (purely an observability threshold — a slow run should never look stuck).
const PROGRESS_BISECT_LOG: usize = 50_000;

/// Nets with more pins than this are "hubs" (e.g. a core lemma delta-unfolded by
/// thousands of blocks). They are cut in essentially any balanced partition, so
/// they carry no useful refinement gradient, and visiting all their pins per
/// move would make FM O(pins-of-hub) per step. Refinement (greedy growth + FM)
/// therefore ignores them; the reported [`Hypergraph::connectivity_objective`]
/// still counts every net in full. After cut-net splitting a former hub may
/// shrink below the cap at deeper recursion levels and become active again.
const FM_NET_CAP: usize = 400;

/// Maximum FM passes per bisection (a safety bound against pathological
/// oscillation; passes normally converge well before this).
const MAX_FM_PASSES: u32 = 10;

// ===========================================================================
// Cost model
// ===========================================================================

/// Calibrated instruction weight per substitution step.
pub const COST_PER_SUBST: u64 = 196_600;
/// Calibrated instruction weight per WHNF step.
pub const COST_PER_WHNF: u64 = 1_797_600;
/// Calibrated instruction weight per definitional-equality step.
pub const COST_PER_DEF_EQ: u64 = 567_100;
/// Calibrated instruction weight per arena-interning step.
pub const COST_PER_INTERN: u64 = 28_400;
/// Calibrated instruction weight per limb-weighted native Nat-arithmetic step
/// (spreads multi-limb `Nat` reduction outliers across shards).
pub const COST_PER_NAT_ARITH: u64 = 120_000;

/// Compute the weighted cycle estimate for a single [`BlockEntry`].
pub fn block_step_cost(b: &BlockEntry) -> u64 {
  COST_PER_SUBST
    .saturating_mul(b.subst)
    .saturating_add(COST_PER_WHNF.saturating_mul(b.whnf))
    .saturating_add(COST_PER_DEF_EQ.saturating_mul(b.def_eq))
    .saturating_add(COST_PER_INTERN.saturating_mul(b.intern))
    .saturating_add(COST_PER_NAT_ARITH.saturating_mul(b.nat_arith))
}

#[derive(Default, Debug, Clone, Copy)]
pub struct OpCounts {
  pub subst_nodes: u64,
  pub whnf_calls: u64,
  pub def_eq_calls: u64,
  pub nat_arith: u64,
  pub intern_nodes: u64,
}

impl OpCounts {
  /// Saturating field-wise accumulation.
  pub fn add(&mut self, o: &OpCounts) {
    self.subst_nodes = self.subst_nodes.saturating_add(o.subst_nodes);
    self.whnf_calls = self.whnf_calls.saturating_add(o.whnf_calls);
    self.def_eq_calls = self.def_eq_calls.saturating_add(o.def_eq_calls);
    self.nat_arith = self.nat_arith.saturating_add(o.nat_arith);
    self.intern_nodes = self.intern_nodes.saturating_add(o.intern_nodes);
  }
}

/// Magic bytes at the head of every `.ixprof` file.
const MAGIC: &[u8; 8] = b"IXPROF\0\0";
/// On-disk format version. Bump on any incompatible layout change.
const VERSION: u32 = 2;

/// Per-block recorded statistics.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlockEntry {
  /// Content address of the block (a `Muts` block or a standalone constant).
  pub addr: Address,
  /// Total recursive fuel (heartbeats) consumed checking this block's members.
  pub heartbeats: u64,
  /// Serialized byte length of the block (ingress cost / net weight).
  pub serialized_size: u32,
  /// Number of constants in the block (1 for standalone constants).
  pub const_count: u32,
  /// Substitution-node visits (`instantiate_rev`) checking this block — the
  /// dominant reduction-volume cost driver. Recorded when profiled with op
  /// counters enabled; 0 otherwise.
  pub subst: u64,
  /// `whnf` entries checking this block (counted before cache probes).
  pub whnf: u64,
  /// `is_def_eq` entries checking this block.
  pub def_eq: u64,
  /// Limb-weighted native Nat-arithmetic work checking this block.
  pub nat_arith: u64,
  /// Intern-table node visits checking this block (term-construction volume).
  pub intern: u64,
}

/// Multi-signal static cost profile of one block (`dag_nodes`, `max_nat_limbs`,
/// `est_trace_log2`, plus `log2_tree_size` and `has_reduce`).
/// Unhashed advisory metadata used for trace-cell-aware sharding and 1-block
/// mega-declaration auto-isolation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BlockCostSignals {
  pub dag_nodes: u32,
  pub max_nat_limbs: u32,
  pub log2_tree_size: u8,
  pub est_trace_log2: u8,
  pub has_reduce: bool,
}

/// Default target trace-cell budget per shard for static mega-declaration
/// isolation (`1 Gi` cells).
pub const DEFAULT_TARGET_TRACE_CELLS: u64 = 1u64 << 30;

/// Minimum DAG node count required before `log2_tree_size` can trigger static
/// mega-declaration auto-isolation. Small shared DAGs are compressed by Ixon
/// sharing and memoized by the kernel, so unshared tree depth alone must not
/// isolate them.
pub const MEGA_DECL_MIN_DAG_NODES: u32 = 65_536;

/// Estimated trace cells derived from `sig.est_trace_log2` (clamped at `2^62`
/// so cost weights never saturate to `u64::MAX`).
pub fn estimated_trace_cells(sig: BlockCostSignals) -> u64 {
  1u64 << sig.est_trace_log2.min(62)
}

/// Auto-isolate a block into a 1-block singleton shard when any DAG-gated
/// mega-decl trigger fires:
/// - `est_trace_cells > 25%` of `target_cells`,
/// - `max_nat_bits >= 1024 && has_reduce` (`max_nat_limbs >= 16`), or
/// - `dag_nodes >= MEGA_DECL_MIN_DAG_NODES && log2_tree_size >= 28`.
pub fn is_mega_decl_isolated(
  sig: BlockCostSignals,
  est_trace_cells: u64,
  target_cells: u64,
) -> bool {
  (target_cells > 0 && est_trace_cells.saturating_mul(4) > target_cells)
    || (sig.max_nat_limbs >= 16 && sig.has_reduce)
    || (sig.dag_nodes >= MEGA_DECL_MIN_DAG_NODES && sig.log2_tree_size >= 28)
}

/// A recorded kernel profile over an environment.
///
/// Blocks are indexed by stable id `0..num_blocks`. The delta graph is stored
/// in CSR form: `producers(c)` are the block ids whose definition bodies block
/// `c` delta-unfolds (the "consumer → producer" direction). Self-edges are
/// dropped; producer lists are sorted and deduplicated.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlockProfile {
  blocks: Vec<BlockEntry>,
  /// CSR row offsets into `delta_col`, length `blocks.len() + 1`.
  delta_row: Vec<usize>,
  /// CSR column indices: producer block ids, grouped by consumer.
  delta_col: Vec<u32>,
  /// Multi-signal static cost annotations (populated by `static_block_profile`;
  /// omitted from `.ixprof` v2 wire bytes for backward compatibility).
  cost_signals: Vec<BlockCostSignals>,
  /// Per-block flag indicating every member constant of the block is outside
  /// Lean's logic (unsafe, partial, or uses an inert axiom) and therefore
  /// skipped by IxVM (omitted from `.ixprof` v2 wire bytes).
  outside_logic: Vec<bool>,
}

impl BlockProfile {
  /// Number of blocks (vertices).
  pub fn num_blocks(&self) -> usize {
    self.blocks.len()
  }

  /// Number of delta edges (consumer → producer pairs).
  pub fn num_edges(&self) -> usize {
    self.delta_col.len()
  }

  /// The block entries, indexed by block id.
  pub fn blocks(&self) -> &[BlockEntry] {
    &self.blocks
  }

  /// The entry for block id `i`.
  pub fn block(&self, i: u32) -> &BlockEntry {
    &self.blocks[i as usize]
  }

  /// Multi-signal static cost vector for block id `i`.
  pub fn cost_signals(&self, i: u32) -> BlockCostSignals {
    self.cost_signals.get(i as usize).copied().unwrap_or_default()
  }

  /// Whether every member constant of block id `i` is outside Lean's logic
  /// (unsafe, partial, or uses an inert axiom) and therefore skipped by IxVM.
  pub fn is_outside_logic(&self, i: u32) -> bool {
    self.outside_logic.get(i as usize).copied().unwrap_or(false)
  }

  /// Whether block id `i` triggers 1-block mega-declaration auto-isolation
  /// against `target_cells`. Blocks outside Lean's logic are never isolated.
  pub fn is_mega_isolated(&self, i: u32, target_cells: u64) -> bool {
    if self.is_outside_logic(i) {
      return false;
    }
    let sig = self.cost_signals(i);
    is_mega_decl_isolated(sig, estimated_trace_cells(sig), target_cells)
  }

  /// Whether this profile carries empirical kernel op counts (e.g. loaded or
  /// overlaid from an `.ixprof` v2 file) rather than static byte/DAG weights.
  pub fn has_empirical_ops(&self) -> bool {
    self
      .blocks
      .iter()
      .any(|b| b.whnf != 0 || b.def_eq != 0 || b.intern != 0)
  }

  /// Overlay empirical per-block telemetry from an `.ixprof` v2 [`BlockProfile`]
  /// onto `self` (matched by block content address), preserving `self`'s full
  /// static claim-walk edges, serialized sizes, `cost_signals`, and
  /// `outside_logic` flags. Returns the number of matched blocks updated.
  pub fn overlay_ixprof(&mut self, empirical: &BlockProfile) -> usize {
    let by_addr: FxHashMap<&Address, &BlockEntry> =
      empirical.blocks.iter().map(|b| (&b.addr, b)).collect();
    let mut matched = 0usize;
    for (idx, block) in self.blocks.iter_mut().enumerate() {
      let Some(&emp) = by_addr.get(&block.addr) else {
        continue;
      };
      matched += 1;
      if self.outside_logic.get(idx).copied().unwrap_or(false) {
        continue;
      }
      if emp.heartbeats != 0 {
        block.heartbeats = emp.heartbeats;
      }
      if emp.subst != 0 || emp.whnf != 0 || emp.def_eq != 0 || emp.intern != 0 {
        block.subst = emp.subst;
        block.whnf = emp.whnf;
        block.def_eq = emp.def_eq;
        block.nat_arith = emp.nat_arith;
        block.intern = emp.intern;
      }
    }
    matched
  }

  /// Clone `self` and overlay empirical `.ixprof` v2 bytes onto matching blocks.
  pub fn with_ixprof_bytes(&self, bytes: &[u8]) -> Result<Self, ProfileError> {
    let empirical = BlockProfile::from_bytes(bytes)?;
    let mut merged = self.clone();
    merged.overlay_ixprof(&empirical);
    Ok(merged)
  }

  /// Producer block ids unfolded by consumer block `c` (sorted, deduped, no
  /// self-edges).
  pub fn producers(&self, c: u32) -> &[u32] {
    let lo = self.delta_row[c as usize];
    let hi = self.delta_row[c as usize + 1];
    &self.delta_col[lo..hi]
  }

  /// Build the reverse delta adjacency: for each producer block, the sorted set
  /// of consumer blocks that unfold it. This is the natural form for the
  /// partition hypergraph, where `net(p) = {p} ∪ consumers_of(p)`.
  pub fn consumers_csr(&self) -> (Vec<usize>, Vec<u32>) {
    let n = self.num_blocks();
    let mut counts = vec![0usize; n + 1];
    for &p in &self.delta_col {
      counts[p as usize + 1] += 1;
    }
    for i in 0..n {
      counts[i + 1] += counts[i];
    }
    let row = counts.clone();
    let mut col = vec![0u32; self.delta_col.len()];
    let mut cursor = counts;
    for c in 0..n as u32 {
      for &p in self.producers(c) {
        let slot = cursor[p as usize];
        col[slot] = c;
        cursor[p as usize] += 1;
      }
    }
    (row, col)
  }

  /// Serialize to the `.ixprof` binary format.
  pub fn to_bytes(&self) -> Vec<u8> {
    let n = self.blocks.len();
    let mut out = Vec::with_capacity(
      8 + 4 + 4 + n * 80 + 8 + (n + 1) * 8 + self.delta_col.len() * 4,
    );
    out.extend_from_slice(MAGIC);
    out.extend_from_slice(&VERSION.to_le_bytes());
    out.extend_from_slice(&(n as u32).to_le_bytes());
    for b in &self.blocks {
      out.extend_from_slice(b.addr.as_bytes());
      out.extend_from_slice(&b.heartbeats.to_le_bytes());
      out.extend_from_slice(&b.serialized_size.to_le_bytes());
      out.extend_from_slice(&b.const_count.to_le_bytes());
      out.extend_from_slice(&b.subst.to_le_bytes());
      out.extend_from_slice(&b.whnf.to_le_bytes());
      out.extend_from_slice(&b.def_eq.to_le_bytes());
      out.extend_from_slice(&b.nat_arith.to_le_bytes());
      out.extend_from_slice(&b.intern.to_le_bytes());
    }
    out.extend_from_slice(&(self.delta_col.len() as u64).to_le_bytes());
    // CSR row offsets (n+1 entries) as u64.
    for &off in &self.delta_row {
      out.extend_from_slice(&(off as u64).to_le_bytes());
    }
    for &p in &self.delta_col {
      out.extend_from_slice(&p.to_le_bytes());
    }
    out
  }

  /// Deserialize from the `.ixprof` binary format.
  pub fn from_bytes(bytes: &[u8]) -> Result<Self, ProfileError> {
    let mut r = Reader::new(bytes);
    let magic = r.take(8)?;
    if magic != MAGIC {
      return Err(ProfileError::BadMagic);
    }
    let version = r.u32()?;
    if version != VERSION {
      return Err(ProfileError::BadVersion(version));
    }
    let n = r.u32()? as usize;
    let mut blocks = Vec::with_capacity(n);
    for _ in 0..n {
      let addr = Address::from_slice(r.take(64)?)
        .map_err(|_| ProfileError::Truncated)?;
      let heartbeats = r.u64()?;
      let serialized_size = r.u32()?;
      let const_count = r.u32()?;
      let subst = r.u64()?;
      let whnf = r.u64()?;
      let def_eq = r.u64()?;
      let nat_arith = r.u64()?;
      let intern = r.u64()?;
      blocks.push(BlockEntry {
        addr,
        heartbeats,
        serialized_size,
        const_count,
        subst,
        whnf,
        def_eq,
        nat_arith,
        intern,
      });
    }
    let num_edges = r.u64()? as usize;
    let mut delta_row = Vec::with_capacity(n + 1);
    for _ in 0..n + 1 {
      delta_row.push(r.u64()? as usize);
    }
    let mut delta_col = Vec::with_capacity(num_edges);
    for _ in 0..num_edges {
      delta_col.push(r.u32()?);
    }
    // Structural validation: monotone offsets bounded by edge count, in-range ids.
    if delta_row.len() != n + 1
      || delta_row.first() != Some(&0)
      || delta_row.last() != Some(&num_edges)
    {
      return Err(ProfileError::Corrupt);
    }
    for w in delta_row.windows(2) {
      if w[0] > w[1] {
        return Err(ProfileError::Corrupt);
      }
    }
    for &p in &delta_col {
      if p as usize >= n {
        return Err(ProfileError::Corrupt);
      }
    }
    Ok(BlockProfile {
      blocks,
      delta_row,
      delta_col,
      cost_signals: Vec::new(),
      outside_logic: Vec::new(),
    })
  }
}

/// Errors from decoding a `.ixprof` file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProfileError {
  BadMagic,
  BadVersion(u32),
  Truncated,
  Corrupt,
}

impl std::fmt::Display for ProfileError {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    match self {
      ProfileError::BadMagic => write!(f, "not an .ixprof file (bad magic)"),
      ProfileError::BadVersion(v) => {
        write!(f, "unsupported .ixprof version {v}")
      },
      ProfileError::Truncated => write!(f, "truncated .ixprof file"),
      ProfileError::Corrupt => write!(f, "corrupt .ixprof file"),
    }
  }
}

impl std::error::Error for ProfileError {}

/// Minimal little-endian byte reader with bounds checking.
struct Reader<'a> {
  buf: &'a [u8],
  pos: usize,
}

impl<'a> Reader<'a> {
  fn new(buf: &'a [u8]) -> Self {
    Reader { buf, pos: 0 }
  }
  fn take(&mut self, n: usize) -> Result<&'a [u8], ProfileError> {
    let end = self.pos.checked_add(n).ok_or(ProfileError::Truncated)?;
    if end > self.buf.len() {
      return Err(ProfileError::Truncated);
    }
    let s = &self.buf[self.pos..end];
    self.pos = end;
    Ok(s)
  }
  fn u32(&mut self) -> Result<u32, ProfileError> {
    Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
  }
  fn u64(&mut self) -> Result<u64, ProfileError> {
    Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
  }
}

/// Accumulates block-level statistics and delta edges (keyed by address), then
/// freezes into a [`BlockProfile`] with stable, address-sorted block ids.
///
/// Phase A (the kernel recorder) feeds this with one `block(..)` per checked
/// block and one `delta_edge(consumer, producer)` per recorded cross-block
/// unfold. The builder is the merge point for per-worker accumulators: calling
/// `block`/`delta_edge` is commutative and idempotent w.r.t. edge sets, so
/// merge order does not affect the result.
#[derive(Default)]
pub struct ProfileBuilder {
  blocks: FxHashMap<Address, Accum>,
}

#[derive(Default)]
struct Accum {
  heartbeats: u64,
  serialized_size: u32,
  const_count: u32,
  ops: OpCounts,
  producers: FxHashSet<Address>,
}

impl ProfileBuilder {
  pub fn new() -> Self {
    Self::default()
  }

  /// Record (or accumulate into) a block's statistics. Heartbeats,
  /// const_count, and the op counters accumulate additively; serialized_size
  /// is set (idempotent for a fixed block).
  pub fn block(
    &mut self,
    addr: Address,
    heartbeats: u64,
    serialized_size: u32,
    const_count: u32,
    ops: OpCounts,
  ) {
    let e = self.blocks.entry(addr).or_default();
    e.heartbeats = e.heartbeats.saturating_add(heartbeats);
    e.serialized_size = serialized_size;
    e.const_count = e.const_count.saturating_add(const_count);
    e.ops.add(&ops);
  }

  /// Record that `consumer` delta-unfolds the body of `producer`. Self-edges
  /// are ignored. Ensures both endpoints exist as blocks (with zeroed stats if
  /// not yet seen) so the graph is well-formed even if a producer is only ever
  /// referenced, never directly checked.
  pub fn delta_edge(&mut self, consumer: Address, producer: Address) {
    if consumer == producer {
      return;
    }
    self.blocks.entry(producer.clone()).or_default();
    self.blocks.entry(consumer).or_default().producers.insert(producer);
  }

  /// Freeze into an immutable [`BlockProfile`]. Block ids are assigned by
  /// sorting addresses, so the result is deterministic regardless of insertion
  /// order.
  pub fn finish(self) -> BlockProfile {
    let mut addrs: Vec<Address> = self.blocks.keys().cloned().collect();
    addrs.sort();
    let id_of: FxHashMap<Address, u32> =
      addrs.iter().enumerate().map(|(i, a)| (a.clone(), i as u32)).collect();

    let mut blocks = Vec::with_capacity(addrs.len());
    let mut delta_row = Vec::with_capacity(addrs.len() + 1);
    let mut delta_col = Vec::new();
    delta_row.push(0usize);

    for addr in &addrs {
      let a = &self.blocks[addr];
      blocks.push(BlockEntry {
        addr: addr.clone(),
        heartbeats: a.heartbeats,
        serialized_size: a.serialized_size,
        const_count: a.const_count,
        subst: a.ops.subst_nodes,
        whnf: a.ops.whnf_calls,
        def_eq: a.ops.def_eq_calls,
        nat_arith: a.ops.nat_arith,
        intern: a.ops.intern_nodes,
      });
      let mut prods: Vec<u32> = a.producers.iter().map(|p| id_of[p]).collect();
      prods.sort_unstable();
      prods.dedup();
      delta_col.extend_from_slice(&prods);
      delta_row.push(delta_col.len());
    }

    BlockProfile {
      blocks,
      delta_row,
      delta_col,
      cost_signals: Vec::new(),
      outside_logic: Vec::new(),
    }
  }
}

#[derive(Clone, Debug)]
pub enum AnonWorkItem {
  /// A standalone (Defn/Recr/Axio/Quot) constant. `addr` is both the
  /// kernel-checked target and the only address this item covers.
  Standalone { addr: Address },
  /// A Muts block. Checking `primary` (the first member's projection
  /// address) drives the kernel's block coordination, which in turn
  /// typechecks every entry in `targets`. `targets[0] == primary`.
  /// `block_addr` is the block's own `env.consts` key (the `Tag::Muts`
  /// entry) — distinct from the projection `targets`, and the address
  /// other constants' `refs` use to reference the block. Carried so the
  /// set of `consts` keys a checked item certifies ([`proven_targets`])
  /// is in the same address space as `Constant.refs`.
  ///
  /// [`proven_targets`]: AnonWorkItem::proven_targets
  Block { block_addr: Address, primary: Address, targets: Vec<Address> },
}

impl AnonWorkItem {
  /// The address to pass to the Ixon whole-unit checking entry.
  pub fn primary(&self) -> &Address {
    match self {
      AnonWorkItem::Standalone { addr } => addr,
      AnonWorkItem::Block { primary, .. } => primary,
    }
  }

  /// Every kernel-checked target this item covers (one for
  /// `Standalone`, `targets.len()` for `Block`).
  pub fn targets(&self) -> &[Address] {
    match self {
      AnonWorkItem::Standalone { addr } => core::slice::from_ref(addr),
      AnonWorkItem::Block { targets, .. } => targets,
    }
  }

  /// Every `env.consts` key this item certifies (proves) well-typed when
  /// its `primary` is checked — the *proven targets*, in the same address
  /// space as `Constant.refs`, so a dependency ref can be matched against
  /// the union of `proven_targets()` over all checked items: refs in that
  /// union are already certified, the rest are the claim's open assumptions
  /// (resolved later against other proofs). Unlike
  /// [`targets`](Self::targets) (the addresses the kernel actually walks),
  /// a `Block`'s proven set also includes the block's own `consts` key:
  /// for a `Standalone` it's just its address; for a `Block` it's
  /// `block_addr` plus every projection target (members + ctors). The
  /// set includes synthesized semantic members whose projection records the
  /// input may omit. It is not a physical-record coverage set; a host checks
  /// carried records separately and does not add synthetic bytes to its input.
  pub fn proven_targets(&self) -> Vec<Address> {
    match self {
      AnonWorkItem::Standalone { addr } => vec![addr.clone()],
      AnonWorkItem::Block { block_addr, targets, .. } => {
        let mut v = Vec::with_capacity(1 + targets.len());
        v.push(block_addr.clone());
        v.extend(targets.iter().cloned());
        v
      },
    }
  }
}

fn mutual_work(
  address: &Address,
  members: &[crate::constant::MutConst],
) -> Result<AnonWorkItem, String> {
  use crate::constant::MutConst;
  if members.is_empty() {
    return Err("empty mutual block".into());
  }
  let has_defn = members.iter().any(|m| matches!(m, MutConst::Defn(_)));
  let has_indc = members.iter().any(|m| matches!(m, MutConst::Indc(_)));
  let has_recr = members.iter().any(|m| matches!(m, MutConst::Recr(_)));
  if has_defn && (has_indc || has_recr) {
    return Err("mixed mutual block".into());
  }
  let mut targets = Vec::new();
  for (index, member) in members.iter().enumerate() {
    let index = u64::try_from(index).map_err(|error| error.to_string())?;
    targets.push(match member {
      MutConst::Defn(_) => crate::constant::defn_proj_address(index, address),
      MutConst::Indc(_) => crate::constant::indc_proj_address(index, address),
      MutConst::Recr(_) => crate::constant::recr_proj_address(index, address),
    });
    if let MutConst::Indc(inductive) = member {
      for constructor in 0..inductive.ctors.len() {
        targets.push(crate::constant::ctor_proj_address(
          index,
          u64::try_from(constructor).map_err(|error| error.to_string())?,
          address,
        ));
      }
    }
  }
  Ok(AnonWorkItem::Block {
    block_addr: address.clone(),
    primary: targets[0].clone(),
    targets,
  })
}

/// Enumerate the anon-mode kernel work set from `env.consts`.
///
/// Returns one `AnonWorkItem` per kernel-checkable group of
/// constants. The total number of checked target addresses is
/// `work.iter().map(|w| w.targets().len()).sum()`.
///
/// Refuses corrupted entries and unsupported serialized mutual shapes before
/// promising coverage for their member targets.
pub fn build_anon_work(env: &IxonEnv) -> Result<Vec<AnonWorkItem>, String> {
  use crate::constant::ConstantInfo as CI;
  use ConstVariantTag as Tag;

  let mut work: Vec<AnonWorkItem> = Vec::new();

  // Sort keys for deterministic ordering across runs.
  let mut keys: Vec<Address> =
    env.consts.iter().map(|e| e.key().clone()).collect();
  keys.sort_unstable();

  for addr in keys {
    let lc = env.consts.get(&addr).ok_or_else(|| {
      format!("build_anon_work: missing const at {}", addr.hex())
    })?;
    let tag = lc.value().peek_variant().map_err(|e| {
      format!("build_anon_work: peek_variant {}: {e}", addr.hex())
    })?;
    match tag {
      Tag::IPrj | Tag::CPrj | Tag::RPrj | Tag::DPrj => {
        // Skip — covered by parent block.
      },
      Tag::Defn | Tag::Recr | Tag::Axio | Tag::Quot => {
        work.push(AnonWorkItem::Standalone { addr: addr.clone() });
      },
      Tag::Muts => {
        // Materialize once to enumerate members; the `Arc<Constant>`
        // drops at the end of this arm — no cache retention.
        let constant = lc.value().get().map_err(|e| {
          format!("build_anon_work: materialize Muts {}: {e}", addr.hex())
        })?;
        let CI::Muts(members) = &constant.info else {
          return Err(format!(
            "build_anon_work: Tag::Muts but ConstantInfo is {:?} at {}",
            constant.info.variant(),
            addr.hex()
          ));
        };
        work.push(mutual_work(&addr, members)?);
      },
    }
  }

  Ok(work)
}

/// The full dependency-closure address set of `roots`: their transitive Expr
/// `refs` PLUS each projection's structural `block: Address`. A refs-only walk
/// misses the block — projections (IPrj/CPrj/RPrj/DPrj) point at their Muts
/// block via a struct field, not the Expr ref table — so the kernel couldn't
/// resolve the projection and would spuriously fail. The returned set includes
/// constant AND referenced-blob addresses (external refs absent from `source`
/// are included as addresses but have no bytes to copy).
pub fn closure_addrs(
  source: &IxonEnv,
  roots: &[Address],
) -> std::collections::HashSet<Address> {
  // The traversal lives in `ixon` (`Env::bfs_closure`) so bundle
  // pruning/validation and the shard sub-env share one edge
  // definition; this wrapper keeps the kernel-side std-HashSet
  // signature.
  source.bfs_closure(roots).into_iter().collect()
}

/// Build a closure sub-env: serialize only the BFS dependency closure of
/// `roots` (their transitive `Constant.refs` plus referenced literal blobs),
/// copying each constant's GENUINE bytes via `store_const_lazy` so the guest's
/// per-const integrity check (`hash(bytes) == addr`) and the env merkle root
/// still hold. The guest decodes this instead of the whole env, so it pays only
/// its closure's decode, bounding memory use for large environments.
/// Missing hints are
/// performance-only: ingress falls back to `Regular(0)`, so the typecheck
/// result — and thus the committed claim — is unchanged.
/// External refs (not in `source`) are omitted and remain open assumptions,
/// exactly as in whole-env.
///
/// Host-only: builds an `Env` via the `store_*` helpers, which are gated to
/// non-riscv64 (see `Env::store_blob`). The guest receives an already-built
/// sub-env from the host and only enumerates it via `build_anon_work`.
#[cfg(not(target_arch = "riscv64"))]
pub fn build_sub_env(
  source: &IxonEnv,
  roots: &[Address],
) -> Result<Vec<u8>, String> {
  let sub = sub_env_of(source, roots);
  let mut buf = Vec::new();
  sub.put(&mut buf).map_err(|e| format!("sub-env serialize: {e}"))?;
  Ok(buf)
}

#[cfg(not(target_arch = "riscv64"))]
fn unshare_expr<'a>(
  c: &'a crate::constant::Constant,
  mut e: &'a crate::expr::Expr,
) -> &'a crate::expr::Expr {
  for _ in 0..256 {
    if let crate::expr::Expr::Share(i) = e
      && let Some(shared) = c.sharing.get(*i as usize)
    {
      e = shared.as_ref();
    } else {
      break;
    }
  }
  e
}

#[cfg(not(target_arch = "riscv64"))]
fn app_head_ref<'a>(
  c: &'a crate::constant::Constant,
  mut e: &'a crate::expr::Expr,
) -> Option<usize> {
  for _ in 0..1024 {
    e = unshare_expr(c, e);
    match e {
      crate::expr::Expr::App(f, _) => e = f.as_ref(),
      crate::expr::Expr::Let(_, _, _, _, body) => e = body.as_ref(),
      crate::expr::Expr::Ref(j, _) => return Some(*j as usize),
      _ => return None,
    }
  }
  None
}

#[cfg(not(target_arch = "riscv64"))]
fn resolve_inductive_block(
  source: &IxonEnv,
  c: &crate::constant::Constant,
  ref_idx: usize,
) -> Option<Address> {
  let pa = c.refs.get(ref_idx)?;
  let pc = source.get_const(pa)?;
  match &pc.info {
    IxonCI::IPrj(p) => Some(p.block.clone()),
    _ => None,
  }
}

/// The inductive block (`Muts` address) that `r` eliminates, read from motive
/// 0's carrier (or, as fallback, the major premise's head).
#[cfg(not(target_arch = "riscv64"))]
fn recursor_target_block(
  source: &IxonEnv,
  c: &crate::constant::Constant,
  r: &crate::constant::Recursor,
) -> Option<Address> {
  let mut e = r.typ.as_ref();
  for _ in 0..r.params {
    loop {
      e = unshare_expr(c, e);
      match e {
        crate::expr::Expr::All(_, body) => {
          e = body.as_ref();
          break;
        },
        crate::expr::Expr::Let(_, _, _, _, body) => e = body.as_ref(),
        _ => return None,
      }
    }
  }
  if r.motives > 0 {
    let mut me = e;
    let dom0 = loop {
      me = unshare_expr(c, me);
      match me {
        crate::expr::Expr::All(dom, _) => break Some(dom.as_ref()),
        crate::expr::Expr::Let(_, _, _, _, body) => me = body.as_ref(),
        _ => break None,
      }
    };
    if let Some(mut de) = dom0 {
      let mut last_dom = None;
      for _ in 0..1024 {
        de = unshare_expr(c, de);
        match de {
          crate::expr::Expr::All(d, b) => {
            last_dom = Some(d.as_ref());
            de = b.as_ref();
          },
          crate::expr::Expr::Let(_, _, _, _, b) => de = b.as_ref(),
          _ => break,
        }
      }
      if let Some(ld) = last_dom
        && let Some(j) = app_head_ref(c, ld)
        && let Some(block) = resolve_inductive_block(source, c, j)
      {
        return Some(block);
      }
    }
  }
  // Fallback: major premise after params + motives + minors + indices binders.
  let skip = r.motives.saturating_add(r.minors).saturating_add(r.indices);
  for _ in 0..skip {
    loop {
      e = unshare_expr(c, e);
      match e {
        crate::expr::Expr::All(_, body) => {
          e = body.as_ref();
          break;
        },
        crate::expr::Expr::Let(_, _, _, _, body) => e = body.as_ref(),
        _ => return None,
      }
    }
  }
  let major_dom = loop {
    e = unshare_expr(c, e);
    match e {
      crate::expr::Expr::All(dom, _) => break Some(dom.as_ref()),
      crate::expr::Expr::Let(_, _, _, _, body) => e = body.as_ref(),
      _ => break None,
    }
  }?;
  let j = app_head_ref(c, major_dom)?;
  resolve_inductive_block(source, c, j)
}

/// If `c` is a `Muts` block with inductive members, return `(ind_count, any_unsafe)`.
#[cfg(not(target_arch = "riscv64"))]
fn inductive_block_arity(
  c: &crate::constant::Constant,
) -> Option<(usize, bool)> {
  let IxonCI::Muts(ms) = &c.info else { return None };
  let mut ind_count = 0usize;
  let mut any_unsafe = false;
  for m in ms {
    if let crate::constant::MutConst::Indc(ind) = m {
      ind_count += 1;
      if ind.is_unsafe {
        any_unsafe = true;
      }
    }
  }
  if ind_count > 0 { Some((ind_count, any_unsafe)) } else { None }
}

/// Index every safe recursor record in `source` (standalone `Recr` and `Muts`
/// recursor families) by the inductive block address it eliminates.
/// Each value is `(recursor_record_addr, is_family_block)`.
#[cfg(not(target_arch = "riscv64"))]
fn collect_recursors_by_block(
  source: &IxonEnv,
) -> FxHashMap<Address, Vec<(Address, bool)>> {
  let mut by_block: FxHashMap<Address, Vec<(Address, bool)>> =
    FxHashMap::default();
  for entry in source.consts.iter() {
    let Ok(tag) = entry.value().peek_variant() else { continue };
    if tag != ConstVariantTag::Recr && tag != ConstVariantTag::Muts {
      continue;
    }
    let addr = entry.key().clone();
    let Ok(c) = entry.value().get() else { continue };
    match &c.info {
      IxonCI::Recr(r) if !r.is_unsafe => {
        if let Some(block) = recursor_target_block(source, &c, r) {
          by_block.entry(block).or_default().push((addr, false));
        }
      },
      IxonCI::Muts(ms)
        if ms
          .iter()
          .any(|m| matches!(m, crate::constant::MutConst::Recr(_))) =>
      {
        if ms.iter().any(
          |m| matches!(m, crate::constant::MutConst::Recr(r) if r.is_unsafe),
        ) {
          continue;
        }
        for m in ms {
          if let crate::constant::MutConst::Recr(r) = m
            && let Some(block) = recursor_target_block(source, &c, r)
          {
            by_block.entry(block).or_default().push((addr, true));
            break;
          }
        }
      },
      _ => {},
    }
  }
  by_block
}

/// Expand `closure` so every safe mutual or nested (modeled) inductive block
/// reached in `closure` carries its recursor family record and the recursors
/// of all safe inductive blocks (including containers such as `Array`, `List`,
/// `Option`, `Prod`, or nested/mutual containers) in its transitive support.
///
/// Direct `Constant.refs` walks drop these recursors whenever a seed mentions a
/// modeled inductive type (e.g. via `autoParam` → `Lean.Syntax`) without naming
/// its recursor, leaving downstream `IxVM.Model` unable to generate advice.
/// Pure native extractions (no modeled inductive block in `closure`) are
/// returned untouched.
#[cfg(not(target_arch = "riscv64"))]
fn expand_modeled_closure(
  source: &IxonEnv,
  closure: &mut std::collections::HashSet<Address>,
) {
  let has_safe_ind_block = closure.iter().any(|addr| {
    source.consts.get(addr).is_some_and(|lc| {
      lc.value().peek_variant() == Ok(ConstVariantTag::Muts)
        && lc
          .value()
          .get()
          .ok()
          .and_then(|c| inductive_block_arity(&c))
          .is_some_and(|(_, is_unsafe)| !is_unsafe)
    })
  });
  if !has_safe_ind_block {
    return;
  }

  let recs_by_block = collect_recursors_by_block(source);
  let mut queue: std::collections::VecDeque<Address> =
    std::collections::VecDeque::new();
  let mut visited_support: FxHashSet<Address> = FxHashSet::default();
  for addr in closure.iter() {
    let Some(lc) = source.consts.get(addr) else { continue };
    if lc.value().peek_variant() != Ok(ConstVariantTag::Muts) {
      continue;
    }
    let Ok(c) = lc.value().get() else { continue };
    let Some((ind_count, false)) = inductive_block_arity(&c) else { continue };
    let is_modeled = ind_count > 1
      || recs_by_block.get(addr).is_some_and(|rs| {
        rs.iter().any(|(_, is_fam)| *is_fam) || rs.len() > ind_count
      });
    if is_modeled && visited_support.insert(addr.clone()) {
      queue.push_back(addr.clone());
    }
  }
  if queue.is_empty() {
    return;
  }

  while let Some(addr) = queue.pop_front() {
    closure.insert(addr.clone());
    let Some(c) = source.get_const(&addr) else { continue };
    let mut edges: Vec<Address> = Vec::new();
    IxonEnv::closure_edges(&addr, &c, &mut edges);
    if let Some((_, false)) = inductive_block_arity(&c)
      && let Some(rs) = recs_by_block.get(&addr)
    {
      for (rec_addr, _) in rs {
        edges.push(rec_addr.clone());
      }
    }
    for e in edges {
      if visited_support.insert(e.clone()) {
        queue.push_back(e);
      }
    }
  }
}

/// The in-memory closure sub-env behind [`build_sub_env`]: copy the BFS
/// dependency closure of `roots` (genuine bytes + blobs + reducibility
/// hints), no Named section. A bound source's binding is copied with the
/// closure of the records it names, so the sub-env carries every record its
/// role admission reads and every unit a verdict on `roots` rests on (see
/// [`verdict_work`]). Every safe modeled (mutual/nested) inductive block in
/// the closure is expanded with its recursor family and transitive container
/// recursors so extracted `.ixe` files remain self-contained for `IxVM.Model`
/// and `ix check`. A binding that does not decode is copied as is, and the
/// sub-env's reader refuses it.
#[cfg(not(target_arch = "riscv64"))]
fn sub_env_of(source: &IxonEnv, roots: &[Address]) -> IxonEnv {
  let mut roots = roots.to_vec();
  if let Some(binding) = &source.role_binding
    && let Ok(table) = crate::role_table::RoleTable::from_bytes(&binding.bytes)
  {
    roots.extend(table.records().cloned());
  }
  let mut closure = closure_addrs(source, &roots);
  expand_modeled_closure(source, &mut closure);
  let mut sub = IxonEnv::new();
  sub.role_binding = source.role_binding.clone();
  for addr in &closure {
    if let Some(bytes) = source.get_const_bytes(addr) {
      sub.store_const_lazy(addr.clone(), bytes);
    } else if let Some(blob) = source.get_blob(addr) {
      sub.store_blob(blob);
    }
    // else: external ref absent from `source` — omit; stays an open assumption.
    // Carry the constant's reducibility hint so the guest reproduces vanilla
    // kernel behavior; without hints the kernel forces `Regular(0)` and does
    // extra def-eq work (the ~30% check overhead).
    if let Some(h) = source.anon_hints.get(addr) {
      sub.anon_hints.insert(addr.clone(), *h);
    }
  }
  sub
}

/// [`build_sub_env`] plus a name→address entry for every closure constant
/// named in the FULL view of the same env — a standalone `.ixe` whose names
/// still resolve (for `--consts`-style tools), extracted without recompiling
/// from source.
///
/// METADATA IS DROPPED: each copied entry is `Named::with_addr` (empty
/// `ConstantMeta`), because real metadata references name addresses
/// throughout its tree and carrying it would require the full env's
/// hash-consed name index. The extract serves the ANON pipeline
/// (the zkVM hosts, `ix profile`/`ix shard`), where metadata is never read
/// and reducibility hints travel in the `anon_hints` section instead.
/// Meta-mode tools need the source env.
#[cfg(not(target_arch = "riscv64"))]
pub fn build_sub_env_named(
  source: &IxonEnv,
  full: &IxonEnv,
  roots: &[Address],
) -> Result<Vec<u8>, String> {
  use ix_common::env::NameData;

  let sub = sub_env_of(source, roots);
  // The Named section serializes keys as name HASHES resolved through the
  // names section, so each key's component chain must be interned too.
  fn intern_chain(sub: &IxonEnv, name: &ix_common::env::Name) {
    let addr = *name.get_hash();
    if sub.get_name(&addr).is_some() {
      return;
    }
    match name.as_data() {
      NameData::Anonymous(_) => {},
      NameData::Str(parent, _, _) | NameData::Num(parent, _, _) => {
        intern_chain(sub, parent);
      },
    }
    sub.store_name(addr, name.clone());
  }
  for e in full.named.iter() {
    if sub.get_const(&e.value().addr).is_some() {
      intern_chain(&sub, e.key());
      sub.register_name(
        e.key().clone(),
        crate::env::Named::with_addr(e.value().addr.clone()),
      );
    }
  }
  let mut buf = Vec::new();
  sub.put(&mut buf).map_err(|e| format!("sub-env serialize: {e}"))?;
  Ok(buf)
}

/// The ingress-block address that owns `addr`: a projection (IPrj/CPrj/RPrj/
/// DPrj) maps to its Muts `block`; anything else is its own block. Used to map
/// a resolved constant address to the `build_anon_work` item that covers it
/// (standalone → itself; a mutual-block member → the whole block).
pub fn block_of_addr(env: &IxonEnv, addr: &Address) -> Address {
  use crate::constant::ConstantInfo as CI;
  match env.get_const(addr) {
    Some(c) => match &c.info {
      CI::IPrj(p) => p.block.clone(),
      CI::CPrj(p) => p.block.clone(),
      CI::RPrj(p) => p.block.clone(),
      CI::DPrj(p) => p.block.clone(),
      _ => addr.clone(),
    },
    None => addr.clone(),
  }
}

/// The ingress-block address of a work item's `primary` — the key for matching
/// a resolved target constant to the work item that covers it.
pub fn work_block_addr(env: &IxonEnv, item: &AnonWorkItem) -> Address {
  block_of_addr(env, item.primary())
}

/// Collect all root expressions of a constant without recursing into children.
fn push_const_root_exprs<'a>(
  c: &'a crate::constant::Constant,
  out: &mut Vec<&'a crate::expr::Expr>,
) {
  match &c.info {
    IxonCI::Defn(d) => {
      out.push(d.typ.as_ref());
      out.push(d.value.as_ref());
    },
    IxonCI::Recr(r) => {
      out.push(r.typ.as_ref());
      for rl in &r.rules {
        out.push(rl.rhs.as_ref());
      }
    },
    IxonCI::Axio(a) => out.push(a.typ.as_ref()),
    IxonCI::Quot(q) => out.push(q.typ.as_ref()),
    IxonCI::Muts(ms) => {
      for m in ms {
        match m {
          crate::constant::MutConst::Defn(d) => {
            out.push(d.typ.as_ref());
            out.push(d.value.as_ref());
          },
          crate::constant::MutConst::Indc(ind) => {
            out.push(ind.typ.as_ref());
            for ctor in &ind.ctors {
              out.push(ctor.typ.as_ref());
            }
          },
          crate::constant::MutConst::Recr(r) => {
            out.push(r.typ.as_ref());
            for rl in &r.rules {
              out.push(rl.rhs.as_ref());
            }
          },
        }
      }
    },
    IxonCI::IPrj(_) | IxonCI::CPrj(_) | IxonCI::RPrj(_) | IxonCI::DPrj(_) => {},
  }
}

fn log2_sum(a: f64, b: f64) -> f64 {
  let (hi, lo) = if a >= b { (a, b) } else { (b, a) };
  if hi - lo > 40.0 {
    hi
  } else {
    hi + (1.0 + 2.0_f64.powf(lo - hi)).log2()
  }
}

fn expr_cost_iter(
  env: &IxonEnv,
  c: &crate::constant::Constant,
  root: &crate::expr::Expr,
  share_log2: &[f64],
  dag_nodes: &mut u64,
  max_nat_limbs: &mut u32,
) -> f64 {
  use crate::expr::Expr;
  enum Frame<'a> {
    Enter(&'a Expr),
    Combine(u8),
  }
  let mut work: Vec<Frame<'_>> = vec![Frame::Enter(root)];
  let mut vals: Vec<f64> = Vec::new();
  while let Some(frame) = work.pop() {
    match frame {
      Frame::Enter(e) => {
        *dag_nodes = dag_nodes.saturating_add(1);
        match e {
          Expr::Nat(idx) => {
            if let Some(addr) = c.refs.get(*idx as usize)
              && let Some(blob) = env.blobs.get(addr)
            {
              let limbs = ((blob.len().saturating_add(7)) / 8).min(u32::MAX as usize) as u32;
              if limbs > *max_nat_limbs {
                *max_nat_limbs = limbs;
              }
            }
            vals.push(0.0);
          },
          Expr::Share(idx) => {
            let l2 = share_log2.get(*idx as usize).copied().unwrap_or(0.0);
            vals.push(l2);
          },
          Expr::Prj(_, _, inner) => {
            work.push(Frame::Combine(1));
            work.push(Frame::Enter(inner.as_ref()));
          },
          Expr::App(a, b) | Expr::Lam(a, b) | Expr::All(a, b) => {
            work.push(Frame::Combine(2));
            work.push(Frame::Enter(b.as_ref()));
            work.push(Frame::Enter(a.as_ref()));
          },
          Expr::Let(_, _, t, v, b) => {
            work.push(Frame::Combine(3));
            work.push(Frame::Enter(b.as_ref()));
            work.push(Frame::Enter(v.as_ref()));
            work.push(Frame::Enter(t.as_ref()));
          },
          Expr::Sort(_)
          | Expr::Var(_)
          | Expr::Ref(_, _)
          | Expr::Rec(_, _)
          | Expr::Str(_) => vals.push(0.0),
        }
      },
      Frame::Combine(arity) => {
        let mut acc = 0.0_f64;
        for _ in 0..arity {
          if let Some(v) = vals.pop() {
            acc = log2_sum(acc, v);
          }
        }
        vals.push(acc);
      },
    }
  }
  vals.pop().unwrap_or(0.0)
}

fn reduce_role_addrs(env: &IxonEnv) -> FxHashSet<Address> {
  use crate::role_table::Role;
  let mut out = FxHashSet::default();
  let Some(binding) = env.role_binding.as_ref() else {
    return out;
  };
  let Ok(table) = crate::role_table::RoleTable::from_bytes(&binding.bytes) else {
    return out;
  };
  for (role, addr) in table.bound {
    if matches!(
      role,
      Role::NatAdd
        | Role::NatSub
        | Role::NatMul
        | Role::NatPow
        | Role::NatBeq
        | Role::NatBle
        | Role::NatDiv
        | Role::NatMod
        | Role::NatGcd
        | Role::NatLand
        | Role::NatLor
        | Role::NatXor
        | Role::NatShiftLeft
        | Role::NatShiftRight
        | Role::NatDecEq
        | Role::NatDecLe
        | Role::NatDecLt
        | Role::DecidableDecide
        | Role::OfDecideEqTrue
        | Role::OfDecideEqFalse
        | Role::IntAdd
        | Role::IntSub
        | Role::IntMul
        | Role::IntEdiv
        | Role::IntEmod
        | Role::IntPow
        | Role::BitVecOfNat
        | Role::BitVecToNat
        | Role::BitVecUlt
    ) {
      out.insert(addr);
    }
  }
  out
}

fn analyze_constant_cost(
  env: &IxonEnv,
  c: &crate::constant::Constant,
  reduce_addrs: &FxHashSet<Address>,
) -> BlockCostSignals {
  let mut dag_nodes = 0u64;
  let mut max_nat_limbs = 0u32;
  let mut share_log2 = vec![0.0_f64; c.sharing.len()];
  // Compute DAG-expanded log2 tree size in O(|sharing|) (iterate backward/forward
  // bounded passes to handle both ascending and descending sharing tables without
  // exponential blowup).
  let mut tmp_nodes = 0u64;
  for _pass in 0..4 {
    let mut changed = false;
    for i in 0..c.sharing.len() {
      let l2 = expr_cost_iter(
        env,
        c,
        c.sharing[i].as_ref(),
        &share_log2,
        &mut tmp_nodes,
        &mut max_nat_limbs,
      )
      .min(254.0);
      if l2 > share_log2[i] + 0.01 {
        share_log2[i] = l2;
        changed = true;
      }
    }
    if dag_nodes == 0 {
      dag_nodes = tmp_nodes;
    }
    if !changed {
      break;
    }
  }
  let mut roots = Vec::new();
  push_const_root_exprs(c, &mut roots);
  let mut max_tree_l2 = share_log2.iter().copied().fold(0.0_f64, f64::max);
  for root in roots {
    let l2 = expr_cost_iter(
      env,
      c,
      root,
      &share_log2,
      &mut dag_nodes,
      &mut max_nat_limbs,
    );
    if l2 > max_tree_l2 {
      max_tree_l2 = l2;
    }
  }
  let has_reduce = c.refs.iter().any(|a| reduce_addrs.contains(a));
  let log2_tree_size = max_tree_l2.ceil().clamp(0.0, 255.0) as u8;
  // DAG-gated trace-cell estimate: Ixon sharing + kernel memoization bound
  // cost by DAG node count (not exponential unshared `max_tree_l2`) plus
  // quadratic big-Nat reduction work. Clamped to <= 62 so `1 << est_trace_log2`
  // never saturates to `u64::MAX`.
  let dag_cells_l2 = if dag_nodes <= 1 {
    0.0
  } else {
    (dag_nodes as f64).log2() + 10.0
  };
  let nat_l2 = if max_nat_limbs == 0 {
    0.0
  } else {
    let bits = (f64::from(max_nat_limbs) * 64.0).max(64.0);
    (2.0 * bits.log2() - 6.0).max(0.0) + if has_reduce { 6.0 } else { 0.0 }
  };
  let est_trace_log2 = dag_cells_l2
    .max(nat_l2)
    .ceil()
    .clamp(0.0, 62.0) as u8;
  BlockCostSignals {
    dag_nodes: dag_nodes.min(u32::MAX as u64) as u32,
    max_nat_limbs,
    log2_tree_size,
    est_trace_log2,
    has_reduce,
  }
}

/// Build the STATIC block profile of an env — derived from
/// the serialized constants alone, no kernel run.
///
/// - Vertices: ingress units (a Muts block or a standalone constant),
///   `serialized_size` real, `const_count` = member constants,
///   `heartbeats` := size (report-only).
/// - Balance weight: DAG-gated multi-signal `(dag_nodes, max_nat_limbs,
///   est_trace_log2)` combining byte size, DAG node count, quadratic big-Nat
///   limb weight, and bounded mega-declaration isolation triggers. Blocks
///   outside Lean's logic (unsafe/partial/inert) carry zero balance weight and
///   are never isolated.
/// - Edges: the claim-walk relation (`crate::shard_claim::walk_edges` —
///   positively-used refs + projection block pointers) at block
///   granularity, deduped, self-edges dropped. These are exactly the
///   edges that generate a shard's thin frontier, i.e. its ingress.
#[allow(clippy::cast_possible_truncation)] // block sizes clamped to u32::MAX
pub fn static_block_profile(env: &IxonEnv) -> BlockProfile {
  use rayon::prelude::*;
  let addrs: Vec<Address> =
    env.consts.iter().map(|e| e.key().clone()).collect();
  // Phase 1 (parallel): parse each constant exactly ONCE. Lazy mmap
  // entries re-parse on every `get()` (see `LazyConstant`'s cache
  // policy), so the home block is derived from the constant we already
  // hold instead of `profile_block_of` (which would parse again), and
  // edge targets are kept as raw addresses to be resolved in phase 2
  // through the addr→home table this pass produces.
  struct ConstRow {
    addr: Address,
    home: Address,
    targets: Vec<Address>,
    cost: BlockCostSignals,
    outside_logic: bool,
  }
  let lit_index = crate::shard_claim::LitRoleIndex::of_env(env);
  let reduce_addrs = reduce_role_addrs(env);
  let inert = crate::shard_claim::inert_users(env);
  let rows: Vec<ConstRow> = addrs
    .par_iter()
    .filter_map(|addr| {
      let c = env.get_const(addr)?;
      let home = match &c.info {
        IxonCI::IPrj(p) => p.block.clone(),
        IxonCI::CPrj(p) => p.block.clone(),
        IxonCI::RPrj(p) => p.block.clone(),
        IxonCI::DPrj(p) => p.block.clone(),
        _ => addr.clone(),
      };
      let outside_logic = inert.contains(addr)
        || if home == *addr {
          crate::shard_claim::record_outside_logic(&c)
        } else {
          crate::shard_claim::outside_logic_at(env, addr)
        };
      let mut targets = Vec::new();
      crate::shard_claim::walk_edges_with_lits(
        addr,
        &c,
        &lit_index,
        &mut targets,
      );
      let cost = analyze_constant_cost(env, &c, &reduce_addrs);
      Some(ConstRow { addr: addr.clone(), home, targets, cost, outside_logic })
    })
    .collect();
  // Phase 2 (serial, no parsing): addr→home table, per-block member
  // counts, multi-signal costs, and block-level edges. A target absent from
  // the table is a blob payload (or an unparseable constant) — skipped,
  // matching the claim walk's blob sentinel.
  let home_of: FxHashMap<&Address, &Address> =
    rows.iter().map(|r| (&r.addr, &r.home)).collect();
  let mut counts: FxHashMap<&Address, u32> = FxHashMap::default();
  let mut claimable_counts: FxHashMap<&Address, u32> = FxHashMap::default();
  let mut costs: FxHashMap<&Address, BlockCostSignals> = FxHashMap::default();
  for r in &rows {
    *counts.entry(&r.home).or_insert(0) += 1;
    if !r.outside_logic {
      *claimable_counts.entry(&r.home).or_insert(0) += 1;
    }
    let entry = costs.entry(&r.home).or_default();
    entry.dag_nodes = entry.dag_nodes.saturating_add(r.cost.dag_nodes);
    entry.max_nat_limbs = entry.max_nat_limbs.max(r.cost.max_nat_limbs);
    entry.log2_tree_size = entry.log2_tree_size.max(r.cost.log2_tree_size);
    entry.est_trace_log2 = entry.est_trace_log2.max(r.cost.est_trace_log2);
    entry.has_reduce |= r.cost.has_reduce;
  }
  let mut builder = ProfileBuilder::new();
  for r in &rows {
    for t in &r.targets {
      if let Some(&pb) = home_of.get(t)
        && *pb != r.home
      {
        builder.delta_edge(r.home.clone(), pb.clone());
      }
    }
  }
  let mut outside_map: FxHashMap<&Address, bool> = FxHashMap::default();
  for (home, cnt) in counts {
    // Size without materializing: `raw_bytes().len()` on the lazy entry
    // (`profile_block_size` would copy the bytes into a fresh Arc).
    let size = env
      .consts
      .get(home)
      .map_or(0, |e| e.value().raw_bytes().len().min(u32::MAX as usize))
      as u32;
    let is_outside = claimable_counts.get(home).copied().unwrap_or(0) == 0;
    outside_map.insert(home, is_outside);
    let sig = costs.get(home).copied().unwrap_or_default();
    let ops = if is_outside {
      // Blocks outside Lean's logic are never typechecked by IxVM; give them
      // zero balance weight so they never claim a shard of their own.
      OpCounts::default()
    } else {
      let nat_arith = u64::from(sig.max_nat_limbs).saturating_mul(
        if sig.has_reduce { u64::from(sig.max_nat_limbs) } else { 1 },
      );
      // Keep static weights strictly proportional to DAG/wire size (never
      // forging `whnf_calls = u64::MAX`, which poisoned `cap` and
      // `rec_dag_bisect`). Genuine mega-declarations are isolated via
      // water-filling in `Hypergraph::partition_with_tree` using `cost_signals`.
      let subst_nodes = u64::from(size.max(sig.dag_nodes));
      OpCounts {
        subst_nodes,
        whnf_calls: 0,
        nat_arith,
        ..OpCounts::default()
      }
    };
    builder.block(home.clone(), u64::from(size), size, cnt, ops);
  }
  let mut profile = builder.finish();
  profile.cost_signals = profile
    .blocks
    .iter()
    .map(|b| costs.get(&b.addr).copied().unwrap_or_default())
    .collect();
  profile.outside_logic = profile
    .blocks
    .iter()
    .map(|b| outside_map.get(&b.addr).copied().unwrap_or(false))
    .collect();
  profile
}

/// A weighted hypergraph derived from a [`BlockProfile`]. Vertex ids are block
/// ids (identical to the profile's). Nets are stored with global pins.
pub struct Hypergraph {
  /// Vertex (block) weights = estimated guest cost ([`block_step_cost`]:
  /// reduction `heartbeats` + own ingress bytes), so the balanced partition
  /// equalizes predicted per-shard *cycles* (the prover-RAM driver) rather than
  /// heartbeats alone — which underweighted ingress-heavy shards.
  vweight: Vec<u64>,
  /// Per-block DAG-gated mega-declaration isolation flag (never set for blocks
  /// outside Lean's logic).
  mega_isolated: Vec<bool>,
  /// Per-block serialized byte size (exact Channel-8 frontier cut weight).
  serialized_size: Vec<u32>,
  /// Reverse directed consumer CSR: `cons_col[cons_row[p]..cons_row[p + 1]]`
  /// are the consumer block ids referencing producer `p`.
  cons_row: Vec<usize>,
  cons_col: Vec<u32>,
  /// Net weights = serialized_size of the unfolded block.
  net_weight: Vec<u64>,
  /// Net pins (global block ids). `pins[i]` are the pins of net `i`.
  net_pins: Vec<Vec<u32>>,
}

impl Hypergraph {
  /// Build the partition hypergraph from a profile. A net is created for every
  /// block that has at least one *external* consumer (i.e. is delta-unfolded by
  /// some other block); singleton nets are omitted as they can never be cut.
  pub fn from_profile(profile: &BlockProfile) -> Hypergraph {
    let n = profile.num_blocks();
    let (cons_row, cons_col) = profile.consumers_csr();
    let has_empirical = profile.has_empirical_ops();
    let has_static_signals = !profile.cost_signals.is_empty();
    let vweight: Vec<u64> = (0..n as u32)
      .map(|i| {
        let base = block_step_cost(profile.block(i));
        if has_empirical
          || !has_static_signals
          || profile.is_outside_logic(i)
          || base == 0
        {
          return base;
        }
        // Static cross-boundary weighting: live 64-byte `B2M16` `IxVM-A`
        // telemetry shows `r(cross_MB, rec_GB) = +0.605` vs `r(own_MB, rec_GB)
        // = -0.016` (`shards ≈ 3.35 + 0.129*own_MB + 0.204*cross_MB`). Only
        // shared producers (`deg >= 2` consumers) can cross shard boundaries;
        // weight each vertex by its amortized shared incoming producer bytes
        // (`size(p) / (1 + log2(deg))`) so recursive bisection allocates
        // smaller `own_MB` to late cross-heavy shards BEFORE F52 cuts freeze,
        // without distorting private 1-to-1 dependency chains.
        let mut cross_bytes_est = 0u64;
        for &p in profile.producers(i) {
          let deg =
            cons_row[p as usize + 1].saturating_sub(cons_row[p as usize]);
          if deg < 2 {
            continue;
          }
          let discount = u64::from(deg.ilog2()) + 1;
          cross_bytes_est = cross_bytes_est
            .saturating_add(u64::from(profile.block(p).serialized_size) / discount);
        }
        let cross_weight = COST_PER_SUBST
          .saturating_mul(cross_bytes_est)
          .min(base.saturating_mul(2));
        base.saturating_add(cross_weight)
      })
      .collect();
    let mega_isolated: Vec<bool> = (0..n as u32)
      .map(|i| profile.is_mega_isolated(i, DEFAULT_TARGET_TRACE_CELLS))
      .collect();
    let serialized_size: Vec<u32> =
      (0..n as u32).map(|i| profile.block(i).serialized_size).collect();
    let mut net_weight = Vec::new();
    let mut net_pins = Vec::new();
    for p in 0..n {
      let consumers = &cons_col[cons_row[p]..cons_row[p + 1]];
      if consumers.is_empty() {
        continue;
      }
      let mut pins = Vec::with_capacity(consumers.len() + 1);
      pins.push(p as u32); // home pin
      pins.extend_from_slice(consumers);
      net_weight.push(u64::from(profile.block(p as u32).serialized_size));
      net_pins.push(pins);
    }
    Hypergraph {
      vweight,
      mega_isolated,
      serialized_size,
      cons_row,
      cons_col,
      net_weight,
      net_pins,
    }
  }

  pub fn num_vertices(&self) -> usize {
    self.vweight.len()
  }

  pub fn num_nets(&self) -> usize {
    self.net_pins.len()
  }

  /// The connectivity-1 (km1) objective for a given shard assignment:
  /// `Σ_net  weight · (λ − 1)`, where `λ` is the number of distinct shards the
  /// net's pins fall into. This is the total cross-shard ingress in bytes.
  pub fn connectivity_objective(&self, shard_of: &[u32]) -> u128 {
    let mut total: u128 = 0;
    let mut seen: FxHashSet<u32> = FxHashSet::default();
    for (i, pins) in self.net_pins.iter().enumerate() {
      seen.clear();
      for &v in pins {
        seen.insert(shard_of[v as usize]);
      }
      let lambda = seen.len() as u128;
      if lambda > 1 {
        total += u128::from(self.net_weight[i]) * (lambda - 1);
      }
    }
    total
  }

  /// Partition the blocks into `num_shards` shards via recursive bisection.
  /// Returns the shard id (in `0..num_shards`) for every block id. `epsilon` is
  /// the per-bisection balance tolerance (e.g. `0.05` for ±5%). `num_shards`
  /// need not be a power of two.
  pub fn partition(&self, num_shards: usize, epsilon: f64) -> Vec<u32> {
    self.partition_with_tree(num_shards, epsilon).0
  }

  /// Compute outlier-proof water-filling per-shard cap and clamped per-vertex
  /// balance weights `bw[v] <= cap` for partitioning `vertices` into
  /// `num_shards` shards.
  ///
  /// Genuine mega-declarations (`mega_isolated`) and natural heavy outliers
  /// (`vweight[v] > remaining_sum / remaining_shards`) are peeled (up to
  /// `max_peels`, preventing outlier cascades from starving normal blocks),
  /// assigned effective weight `cap` (1 full shard slot), and every remaining
  /// vertex is clamped to `vweight[v].min(cap)`. Passing the resulting `bw`
  /// into BOTH `InducedDag::build` and `rec_dag_bisect` keeps every bisection
  /// ratio `k_left : k_right` immune to `u64::MAX` or heavy-tail weight
  /// poisoning.
  fn compute_waterfill_weights(
    &self,
    vertices: &[u32],
    num_shards: usize,
  ) -> (u64, Vec<u64>) {
    let n = self.num_vertices();
    if vertices.is_empty() || num_shards <= 1 {
      return (1, self.vweight.clone());
    }
    let max_peels = if num_shards <= 16 {
      (num_shards / 4).max(usize::from(num_shards >= 2 && vertices.len() >= 2))
    } else {
      num_shards / 8
    }
    .min(num_shards.saturating_sub(1))
    .min(vertices.len().saturating_sub(1));

    // Pre-pass: promote genuinely mega-isolated blocks (heaviest first, capped
    // at `max_peels`) to dedicated 1-shard balance slots.
    let mut mega_verts: Vec<u32> = vertices
      .iter()
      .copied()
      .filter(|&v| self.mega_isolated.get(v as usize).copied().unwrap_or(false))
      .collect();
    mega_verts
      .sort_unstable_by_key(|&v| (Reverse(self.vweight[v as usize]), v));
    mega_verts.truncate(max_peels);
    let mut pinned = vec![false; n];
    let mut num_pinned = 0usize;
    for v in mega_verts {
      pinned[v as usize] = true;
      num_pinned += 1;
    }

    // Remaining vertices sorted descending for iterative water-filling over
    // natural heavy outliers (e.g. empirical `.ixprof` hotspots or huge blocks).
    let mut rest: Vec<(u64, u32)> = vertices
      .iter()
      .copied()
      .filter(|&v| !pinned[v as usize])
      .map(|v| (self.vweight[v as usize], v))
      .collect();
    rest.sort_unstable_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
    let rem_sum: u128 = rest.iter().map(|&(w, _)| u128::from(w)).sum();
    let rem_k = num_shards.saturating_sub(num_pinned).max(1);

    // Robust bulk scale from the 75th-percentile non-zero weight (index `len/4`
    // in descending order): immune to up to 24% extreme outliers while never
    // false-triggering on bimodal 50/50 workloads. Combined with the saturated
    // arithmetic guard (`w >= u64::MAX / 4`) and exact water-filling
    // (`w * eff_k > bulk_sum`), this catches both single heavy blocks AND
    // clusters of >num_shards extreme outliers.
    let nz_count = rest.iter().filter(|&&(w, _)| w > 0).count();
    let p75_w = if nz_count > 0 { rest[nz_count / 4].0 } else { 0 };
    let p75_shard_cap = u128::from(p75_w)
      .saturating_mul((nz_count as u128 / rem_k.max(1) as u128).max(1));

    let mut natural_outliers: Vec<u32> = Vec::new();
    let mut bulk_sum = rem_sum;
    let mut bulk_count = rest.len();
    for &(w, v) in &rest {
      if bulk_count <= 1 {
        break;
      }
      let eff_k = rem_k
        .saturating_sub(natural_outliers.len().min(max_peels.saturating_sub(num_pinned)))
        .max(1);
      let is_saturated = w >= u64::MAX / 4;
      let is_super_shard =
        p75_shard_cap > 0 && u128::from(w) > p75_shard_cap.saturating_mul(16);
      let is_waterfill = u128::from(w).saturating_mul(eff_k as u128) > bulk_sum;
      if is_saturated || is_super_shard || is_waterfill {
        natural_outliers.push(v);
        bulk_sum = bulk_sum.saturating_sub(u128::from(w));
        bulk_count -= 1;
      } else {
        break;
      }
    }

    let total_outliers = num_pinned + natural_outliers.len();
    let cap_u128 = if bulk_sum > 0 {
      let bulk_shards = num_shards
        .saturating_sub(total_outliers.min(max_peels))
        .max(1);
      bulk_sum / bulk_shards as u128
    } else {
      let total: u128 =
        vertices.iter().map(|&v| u128::from(self.vweight[v as usize])).sum();
      total / num_shards as u128
    };
    let cap = cap_u128.clamp(1, u128::from(u64::MAX)) as u64;

    let outlier_bw = if total_outliers == 0 || total_outliers <= max_peels {
      cap
    } else {
      // Spread `max_peels` shards of balance weight evenly across all outliers
      // so even 100+ `u64::MAX` outliers cannot starve normal blocks.
      ((u128::from(cap).saturating_mul(max_peels.max(1) as u128))
        / total_outliers as u128)
        .clamp(1, u128::from(cap)) as u64
    };
    for v in natural_outliers {
      pinned[v as usize] = true;
    }

    let mut bw = vec![0u64; n];
    for &v in vertices {
      let vu = v as usize;
      bw[vu] = if pinned[vu] {
        outlier_bw
      } else {
        self.vweight[vu].min(cap)
      };
    }
    (cap, bw)
  }

  /// Like [`Self::partition`], but also returns the **DAG-ordered bisection
  /// tree** — the binary tree of downward-closed min-cut splits whose leaves
  /// are the shard ids in left-to-right topological order (`0..num_shards`).
  ///
  /// Every internal node `Internal(l, r)` places producers in `l` and
  /// dependents in `r` (`0` backward edges `l -> r` on any acyclic block graph),
  /// satisfying the F52 unidirectional DAG assumption-discharge invariant
  /// (`AL ⊆ Aout`, `AR \ Aout ⊆ SL`) enforced by `MultiStark::ix_aggr`.
  pub fn partition_with_tree(
    &self,
    num_shards: usize,
    epsilon: f64,
  ) -> (Vec<u32>, AggNode) {
    let n = self.num_vertices();
    if num_shards <= 1 || n == 0 {
      return (vec![0u32; n], AggNode::Leaf(0)); // everything in shard 0
    }
    let vertices: Vec<u32> = (0..n as u32).collect();
    let (cap, bw) = self.compute_waterfill_weights(&vertices, num_shards);
    let shard_of: Vec<AtomicU32> = (0..n).map(|_| AtomicU32::new(0)).collect();
    let prog = PartitionProgress::new(num_shards);
    let tree = rec_dag_bisect(
      self, &vertices, num_shards, 0, cap, &bw, epsilon, &shard_of, &prog,
    );
    prog.done();
    let assignment = shard_of.into_iter().map(AtomicU32::into_inner).collect();
    (assignment, tree)
  }

  /// DAG-ordered bisection of an arbitrary block subset `vertices`: part `0`
  /// (left child) is a downward-closed prefix and part `1` (right child) is the
  /// complement suffix, both emitted in topological order so `bisect_leaves`
  /// preserves the F52 unidirectional discharge invariant.
  fn bisect_subset(&self, vertices: &[u32], epsilon: f64) -> [Vec<u32>; 2] {
    let (cap, bw) = self.compute_waterfill_weights(vertices, 2);
    dag_bisect_vertices(self, vertices, 1, 1, cap, &bw, epsilon)
  }

  /// Undirected multilevel FM bisection fallback used ONLY when a synthetic
  /// cyclic graph condenses to a single SCC (`num_sccs == 1`) that still must
  /// be divided into two non-empty parts. Never reached on acyclic Lean `.ixe`
  /// block graphs.
  fn bisect_cyclic_scc(
    &self,
    vertices: &[u32],
    cap: u64,
    epsilon: f64,
  ) -> [Vec<u32>; 2] {
    let mut local = vec![u32::MAX; self.num_vertices()];
    let mut weights = Vec::with_capacity(vertices.len());
    for (index, &vertex) in vertices.iter().enumerate() {
      local[vertex as usize] = index as u32;
      weights.push(self.vweight[vertex as usize]);
    }
    let nets = self
      .net_pins
      .iter()
      .zip(&self.net_weight)
      .filter_map(|(pins, &weight)| {
        let pins: Vec<_> = pins
          .iter()
          .map(|&v| local[v as usize])
          .filter(|&v| v != u32::MAX)
          .collect();
        (pins.len() >= 2).then_some((weight, pins))
      })
      .collect();
    let sub = SubHyper::assemble(vertices.to_vec(), weights, nets, cap);
    let side = bisect(&sub, epsilon);
    let mut parts = [Vec::new(), Vec::new()];
    for (&vertex, side) in vertices.iter().zip(side) {
      parts[side as usize].push(vertex);
    }
    parts
  }
}

// ============================================================================
// Bisection / aggregation tree
// ============================================================================

/// The bisection tree produced by recursive min-cut partitioning: leaves are
/// shard ids, internal nodes are the two halves of a min-cut split. Reused as
/// the proof-aggregation tree so cross-shard assumptions discharge at the lowest
/// common ancestor of the shards that share them (see module docs and
/// [`agg_plan`]). Serialized into the `.ixes` manifest so the prover can fold
/// along it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AggNode {
  /// A single shard, identified by its id.
  Leaf(u32),
  /// A min-cut split into a left and right subtree.
  Internal(Box<AggNode>, Box<AggNode>),
}

impl AggNode {
  /// Number of shard leaves under this node.
  pub fn num_leaves(&self) -> usize {
    match self {
      AggNode::Leaf(_) => 1,
      AggNode::Internal(l, r) => l.num_leaves() + r.num_leaves(),
    }
  }

  /// Append every leaf's shard id (left-to-right).
  pub fn collect_leaves(&self, out: &mut Vec<u32>) {
    match self {
      AggNode::Leaf(id) => out.push(*id),
      AggNode::Internal(l, r) => {
        l.collect_leaves(out);
        r.collect_leaves(out);
      },
    }
  }

  /// The smallest shard id under this node — its left-to-right position. Used to
  /// keep aggregation children in shard order (so the subject merkle-fold stays
  /// the left-associative order the agg guest reproduces).
  pub fn min_leaf(&self) -> u32 {
    match self {
      AggNode::Leaf(id) => *id,
      AggNode::Internal(l, _) => l.min_leaf(),
    }
  }

  /// Prune to the leaves selected by `keep`: dropped leaves disappear and an
  /// internal node that loses one child collapses to the survivor. Returns
  /// `None` when nothing remains. Lets a prover fold along the tree even when
  /// only a subset of shards was proven (empty shards, `--only-shard`).
  pub fn prune(&self, keep: &impl Fn(u32) -> bool) -> Option<AggNode> {
    self.filter_map_leaves(&|id| keep(id).then_some(id))
  }

  /// Generalized pruning used when a manifest writer drops empty shards and
  /// densely renumbers the retained leaves.
  fn filter_map_leaves(
    &self,
    map: &impl Fn(u32) -> Option<u32>,
  ) -> Option<AggNode> {
    match self {
      AggNode::Leaf(id) => map(*id).map(AggNode::Leaf),
      AggNode::Internal(l, r) => {
        match (l.filter_map_leaves(map), r.filter_map_leaves(map)) {
          (Some(a), Some(b)) => {
            Some(AggNode::Internal(Box::new(a), Box::new(b)))
          },
          (Some(a), None) | (None, Some(a)) => Some(a),
          (None, None) => None,
        }
      },
    }
  }

  /// A balanced binary tree over `ids`, left to right: the left half takes
  /// `len / 2` leaves, exactly the shape the Lean consumer builds with
  /// `AggregationTree.balancedRange` for manifests that carry no tree.
  /// `None` for an empty slice.
  pub fn balanced(ids: &[u32]) -> Option<AggNode> {
    match ids {
      [] => None,
      [id] => Some(AggNode::Leaf(*id)),
      _ => {
        let (l, r) = ids.split_at(ids.len() / 2);
        Some(AggNode::Internal(
          Box::new(AggNode::balanced(l)?),
          Box::new(AggNode::balanced(r)?),
        ))
      },
    }
  }

  /// The tree with `Leaf(id)` replaced by a copy of `subtree`. Every other
  /// node is unchanged, so an untouched sibling subtree still folds to the
  /// same slot statements — and the same aggregate cache keys — as before.
  pub fn replace_leaf(&self, id: u32, subtree: &AggNode) -> AggNode {
    match self {
      AggNode::Leaf(x) if *x == id => subtree.clone(),
      AggNode::Leaf(x) => AggNode::Leaf(*x),
      AggNode::Internal(l, r) => AggNode::Internal(
        Box::new(l.replace_leaf(id, subtree)),
        Box::new(r.replace_leaf(id, subtree)),
      ),
    }
  }

  /// Preorder serialization: `0u8, id(4)` for a leaf; `1u8, <left>, <right>` for
  /// an internal node.
  fn put(&self, out: &mut Vec<u8>) {
    match self {
      AggNode::Leaf(id) => {
        out.push(0);
        out.extend_from_slice(&id.to_le_bytes());
      },
      AggNode::Internal(l, r) => {
        out.push(1);
        l.put(out);
        r.put(out);
      },
    }
  }

  /// Inverse of [`Self::put`], reading from a cursor, with at most `depth`
  /// internal nodes on any path (see [`AGG_TREE_MAX_DEPTH`]).
  fn get(c: &mut Cur<'_>, depth: usize) -> Result<AggNode, String> {
    match c.u8()? {
      0 => Ok(AggNode::Leaf(c.u32()?)),
      1 => {
        let depth = depth.checked_sub(1).ok_or_else(|| {
          format!(
            "ixes: aggregation tree is deeper than {AGG_TREE_MAX_DEPTH} levels"
          )
        })?;
        let l = AggNode::get(c, depth)?;
        let r = AggNode::get(c, depth)?;
        Ok(AggNode::Internal(Box::new(l), Box::new(r)))
      },
      t => Err(format!("ixes: invalid aggregation-tree tag {t}")),
    }
  }
}

/// One step of an aggregation fold plan, in post order: every `Agg`'s child
/// indices refer to *earlier* entries in the plan, and the last entry is the
/// root. The prover materializes a slot per entry — `Leaf(id)` is shard `id`'s
/// leaf proof; `Agg(children)` folds those slots' proofs in one agg call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FoldOp {
  Leaf(u32),
  Agg(Vec<usize>),
}

/// Lower the bisection tree to an arity-bounded fold plan. The binary tree is
/// *collapsed* so each agg call folds up to `arity` whole subtrees (never
/// splitting a subtree across calls), keeping the agg-proof count ~`N/(arity-1)`
/// — a strict binary fold would be ~`N` agg proofs, dominating cost. Children of
/// each agg are emitted in shard order so the subject merkle-fold matches the
/// guest's left-associative join.
pub fn agg_plan(tree: &AggNode, arity: usize) -> Vec<FoldOp> {
  let arity = arity.max(2);
  let mut ops: Vec<FoldOp> = Vec::new();
  build_plan(tree, arity, &mut ops);
  ops
}

/// Emit `node`'s plan entries; return the index of the entry representing it.
fn build_plan(node: &AggNode, arity: usize, ops: &mut Vec<FoldOp>) -> usize {
  match node {
    AggNode::Leaf(id) => {
      ops.push(FoldOp::Leaf(*id));
      ops.len() - 1
    },
    AggNode::Internal(l, r) => {
      // Collapse the binary subtree into up to `arity` child subtrees: start
      // from the two halves and repeatedly split the *largest* still-internal
      // frontier node until we have `arity` children or all are leaves. This
      // keeps tightly-coupled siblings together while bounding the fan-in.
      let mut frontier: Vec<&AggNode> = vec![l, r];
      while frontier.len() < arity {
        let largest = frontier
          .iter()
          .enumerate()
          .filter(|(_, nd)| matches!(nd, AggNode::Internal(_, _)))
          .max_by_key(|(_, nd)| nd.num_leaves())
          .map(|(i, _)| i);
        let Some(i) = largest else { break }; // all leaves: cannot expand
        let AggNode::Internal(l, r) = frontier[i] else { unreachable!() };
        // Splice in place to preserve the exact left-to-right leaf order of the
        // aggregation tree (F52 unidirectional DAG discharge), even after
        // `bisect_leaves` assigns higher shard IDs to split earlier leaves.
        frontier.splice(i..=i, [l.as_ref(), r.as_ref()]);
      }
      let child_idxs: Vec<usize> =
        frontier.iter().map(|c| build_plan(c, arity, ops)).collect();
      ops.push(FoldOp::Agg(child_idxs));
      ops.len() - 1
    },
  }
}

/// A borrowed, cut-relevant view of one hypergraph level — either a top-level
/// [`SubHyper`] or a coarsened [`CoarseLevel`]. The greedy / FM machinery is
/// written against this view so it runs unchanged at every level of the
/// multilevel hierarchy. `Copy` (four slice references), so it is passed by
/// value freely.
#[derive(Clone, Copy)]
struct Level<'a> {
  /// vertex weights (heartbeats)
  vw: &'a [u64],
  /// balance weights (capped heartbeats)
  bw: &'a [u64],
  /// nets: (weight, pins)
  nets: &'a [(u64, Vec<u32>)],
  /// vertex -> incident net indices
  vnets: &'a [Vec<u32>],
}

impl<'a> Level<'a> {
  fn num_vertices(&self) -> usize {
    self.vw.len()
  }
}

/// A sub-hypergraph used by the single-SCC cyclic fallback and multilevel unit
/// tests, with vertices re-indexed locally and nets restricted to the vertices
/// it contains.
struct SubHyper {
  /// local vertex weights (heartbeats)
  vw: Vec<u64>,
  /// balance weights: each block's heartbeats capped at `cap` (or all 1 if every
  /// capped weight is zero in this sub)
  bw: Vec<u64>,
  /// restricted nets: (weight, local pins)
  nets: Vec<(u64, Vec<u32>)>,
  /// local vertex -> incident net indices
  vnets: Vec<Vec<u32>>,
}

impl SubHyper {
  fn assemble(
    _global: Vec<u32>,
    vw: Vec<u64>,
    nets: Vec<(u64, Vec<u32>)>,
    cap: u64,
  ) -> SubHyper {
    let n = vw.len();
    let mut bw: Vec<u64> = vw.iter().map(|&w| w.min(cap)).collect();
    let total: u128 = bw.iter().map(|&w| u128::from(w)).sum();
    if total == 0 {
      bw = vec![1; n];
    }
    let mut vnets = vec![Vec::new(); n];
    for (i, (_, pins)) in nets.iter().enumerate() {
      for &v in pins {
        vnets[v as usize].push(i as u32);
      }
    }
    SubHyper { vw, bw, nets, vnets }
  }

  fn num_vertices(&self) -> usize {
    self.vw.len()
  }

  /// Borrow this sub-hypergraph as a [`Level`] for the greedy / FM machinery.
  fn level(&self) -> Level<'_> {
    Level { vw: &self.vw, bw: &self.bw, nets: &self.nets, vnets: &self.vnets }
  }
}

/// Iterative Tarjan SCC condensation returning `(scc_of, num_sccs)` in
/// topological order: for every directed edge `u -> v` (`u` must precede `v`)
/// crossing SCCs, `scc_of[u] < scc_of[v]`.
fn tarjan_sccs_topo(
  n: usize,
  out_row: &[usize],
  out_col: &[u32],
) -> (Vec<u32>, usize) {
  if n == 0 {
    return (Vec::new(), 0);
  }
  const UNVISITED: u32 = u32::MAX;
  let mut index_of = vec![UNVISITED; n];
  let mut lowlink = vec![0u32; n];
  let mut on_stack = vec![false; n];
  let mut tarjan_stack: Vec<u32> = Vec::with_capacity(n);
  let mut raw_scc = vec![0u32; n];
  let mut next_index = 0u32;
  let mut num_sccs = 0u32;
  let mut call_stack: Vec<(u32, usize)> = Vec::new();

  for start in 0..n as u32 {
    if index_of[start as usize] != UNVISITED {
      continue;
    }
    index_of[start as usize] = next_index;
    lowlink[start as usize] = next_index;
    next_index += 1;
    tarjan_stack.push(start);
    on_stack[start as usize] = true;
    call_stack.push((start, out_row[start as usize]));

    while let Some((v, ei)) = call_stack.last_mut() {
      let v_u = *v as usize;
      let end = out_row[v_u + 1];
      if *ei < end {
        let w = out_col[*ei];
        *ei += 1;
        let w_u = w as usize;
        if index_of[w_u] == UNVISITED {
          index_of[w_u] = next_index;
          lowlink[w_u] = next_index;
          next_index += 1;
          tarjan_stack.push(w);
          on_stack[w_u] = true;
          call_stack.push((w, out_row[w_u]));
        } else if on_stack[w_u] && index_of[w_u] < lowlink[v_u] {
          lowlink[v_u] = index_of[w_u];
        }
      } else {
        let v_done = *v;
        let v_low = lowlink[v_u];
        call_stack.pop();
        if let Some((parent, _)) = call_stack.last() {
          let p_u = *parent as usize;
          if v_low < lowlink[p_u] {
            lowlink[p_u] = v_low;
          }
        }
        if v_low == index_of[v_u] {
          let cid = num_sccs;
          num_sccs += 1;
          while let Some(w) = tarjan_stack.pop() {
            on_stack[w as usize] = false;
            raw_scc[w as usize] = cid;
            if w == v_done {
              break;
            }
          }
        }
      }
    }
  }

  let count = num_sccs as usize;
  for cid in &mut raw_scc {
    *cid = (num_sccs - 1) - *cid;
  }
  (raw_scc, count)
}

/// Global topological rank of every block in `profile`: for every acyclic
/// dependency `p ∈ profile.producers(c)`, `rank[p] < rank[c]`.
fn topo_ranks_of_profile(profile: &BlockProfile) -> Vec<u32> {
  let n = profile.num_blocks();
  if n == 0 {
    return Vec::new();
  }
  let (cons_row, cons_col) = profile.consumers_csr();
  let (scc_of, _) = tarjan_sccs_topo(n, &cons_row, &cons_col);
  scc_of
}

/// Condensed induced DAG on a subset of blocks (`vertices`), with edges
/// directed `producer_scc -> consumer_scc`.
struct InducedDag {
  num_sccs: usize,
  /// Original global block ids belonging to each SCC.
  members: Vec<Vec<u32>>,
  /// Capped balance weight per SCC.
  bw: Vec<u64>,
  /// Summed serialized bytes per SCC (exact Channel-8 frontier cut weight).
  bytes: Vec<u64>,
  /// Deduplicated consumer SCCs for each producer SCC (`t > s`).
  dag_out: Vec<Vec<u32>>,
  /// Deduplicated producer SCCs for each consumer SCC (`p < s`).
  dag_in: Vec<Vec<u32>>,
}

impl InducedDag {
  fn build(h: &Hypergraph, vertices: &[u32], vertex_bw: &[u64]) -> InducedDag {
    let m = vertices.len();
    let n_global = h.num_vertices();

    // Map global block id -> local index in 0..m. Use a flat array only when
    // the subset is a large fraction of the full graph so deep recursion stays
    // O(|vertices|) memory.
    let use_dense = m * 8 >= n_global;
    let mut dense_local =
      if use_dense { vec![u32::MAX; n_global] } else { Vec::new() };
    let mut sparse_local = if use_dense {
      FxHashMap::default()
    } else {
      FxHashMap::with_capacity_and_hasher(m, Default::default())
    };
    for (i, &g) in vertices.iter().enumerate() {
      if use_dense {
        dense_local[g as usize] = i as u32;
      } else {
        sparse_local.insert(g, i as u32);
      }
    }
    let lookup_local = |g: u32| -> Option<u32> {
      if use_dense {
        let idx = dense_local[g as usize];
        (idx != u32::MAX).then_some(idx)
      } else {
        sparse_local.get(&g).copied()
      }
    };

    // Build local directed adjacency `producer -> consumer`.
    let mut out_row = Vec::with_capacity(m + 1);
    let mut out_col = Vec::new();
    out_row.push(0);
    for &g in vertices {
      let lo = h.cons_row[g as usize];
      let hi = h.cons_row[g as usize + 1];
      for &cons_g in &h.cons_col[lo..hi] {
        if let Some(c_local) = lookup_local(cons_g)
          && cons_g != g
        {
          out_col.push(c_local);
        }
      }
      out_row.push(out_col.len());
    }

    let (scc_of, num_sccs) = tarjan_sccs_topo(m, &out_row, &out_col);
    let mut members = vec![Vec::new(); num_sccs];
    let mut raw_bw = vec![0u64; num_sccs];
    let mut bytes = vec![0u64; num_sccs];
    for (local_i, &g) in vertices.iter().enumerate() {
      let sid = scc_of[local_i] as usize;
      members[sid].push(g);
      raw_bw[sid] = raw_bw[sid].saturating_add(vertex_bw[g as usize]);
      bytes[sid] =
        bytes[sid].saturating_add(u64::from(h.serialized_size[g as usize]));
    }
    let total_raw_bw: u128 = raw_bw.iter().map(|&w| u128::from(w)).sum();
    let bw = if total_raw_bw == 0 {
      members.iter().map(|ms| ms.len().max(1) as u64).collect()
    } else {
      raw_bw
    };

    let mut dag_out = vec![Vec::new(); num_sccs];
    for u in 0..m {
      let su = scc_of[u] as usize;
      for &v in &out_col[out_row[u]..out_row[u + 1]] {
        let sv = scc_of[v as usize];
        if sv as usize != su {
          dag_out[su].push(sv);
        }
      }
    }
    let mut dag_in = vec![Vec::new(); num_sccs];
    for su in 0..num_sccs {
      dag_out[su].sort_unstable();
      dag_out[su].dedup();
      for &sv in &dag_out[su] {
        dag_in[sv as usize].push(su as u32);
      }
    }
    for sv in 0..num_sccs {
      dag_in[sv].sort_unstable();
    }

    InducedDag { num_sccs, members, bw, bytes, dag_out, dag_in }
  }
}

/// Evaluate every downward-closed prefix `order[0..split]` of a topological
/// ordering of `dag` and return `(split, live_cut, in_window, dist)`.
fn best_prefix_split(
  dag: &InducedDag,
  order: &[u32],
  target: u64,
  lo_w: u64,
  hi_w: u64,
  min_lv: usize,
  max_lv: usize,
) -> (usize, u64, bool, u64) {
  let s_n = dag.num_sccs;
  let mut rem_out: Vec<usize> = dag.dag_out.iter().map(Vec::len).collect();
  let mut left_bw: u64 = 0;
  let mut left_verts: usize = 0;
  let mut live_cut: u64 = 0;
  let mut best_feasible: Option<(bool, u64, u64, usize)> = None;
  let mut best_any: Option<(u64, u64, usize)> = None;

  for (idx, &sid_u32) in order.iter().enumerate() {
    let s = sid_u32 as usize;
    left_bw = left_bw.saturating_add(dag.bw[s]);
    left_verts += dag.members[s].len();
    if !dag.dag_out[s].is_empty() {
      live_cut = live_cut.saturating_add(dag.bytes[s]);
    }
    for &p in &dag.dag_in[s] {
      let pu = p as usize;
      rem_out[pu] -= 1;
      if rem_out[pu] == 0 {
        live_cut = live_cut.saturating_sub(dag.bytes[pu]);
      }
    }
    let split = idx + 1;
    if split >= s_n {
      break;
    }
    let dist = left_bw.abs_diff(target);
    let in_win = left_bw >= lo_w && left_bw <= hi_w;
    if best_any
      .is_none_or(|(bd, bc, _)| dist < bd || (dist == bd && live_cut < bc))
    {
      best_any = Some((dist, live_cut, split));
    }
    if left_verts >= min_lv && left_verts <= max_lv {
      let better = match best_feasible {
        None => true,
        Some((bw_ok, bc, bd, _)) => match (in_win, bw_ok) {
          (true, false) => true,
          (false, true) => false,
          (true, true) => live_cut < bc || (live_cut == bc && dist < bd),
          (false, false) => dist < bd || (dist == bd && live_cut < bc),
        },
      };
      if better {
        best_feasible = Some((in_win, live_cut, dist, split));
      }
    }
  }

  if let Some((in_win, cut, dist, split)) = best_feasible {
    (split, cut, in_win, dist)
  } else {
    let (dist, cut, split) = best_any.expect("dag has >= 2 SCCs");
    (split, cut, false, dist)
  }
}

/// Sweep 1: closure-first LIFO-DFS Kahn ordering (absorbs ready sinks
/// immediately to close frontier producers, then stays inside the most
/// recently unlocked module/cone).
fn topo_sweep_closure_lifo(dag: &InducedDag) -> Vec<u32> {
  let n = dag.num_sccs;
  let mut rem_in: Vec<usize> = dag.dag_in.iter().map(Vec::len).collect();
  // Key: (is_sink, activation_seq, Reverse(bytes), Reverse(scc_id))
  let mut heap: BinaryHeap<(bool, u32, Reverse<u64>, Reverse<u32>)> =
    BinaryHeap::with_capacity(n);
  for s in 0..n {
    if rem_in[s] == 0 {
      heap.push((
        dag.dag_out[s].is_empty(),
        0,
        Reverse(dag.bytes[s]),
        Reverse(s as u32),
      ));
    }
  }
  let mut order = Vec::with_capacity(n);
  let mut step = 0u32;
  while let Some((_, _, _, Reverse(s))) = heap.pop() {
    step += 1;
    order.push(s);
    for &c in &dag.dag_out[s as usize] {
      let cu = c as usize;
      rem_in[cu] -= 1;
      if rem_in[cu] == 0 {
        heap.push((
          dag.dag_out[cu].is_empty(),
          step,
          Reverse(dag.bytes[cu]),
          Reverse(c),
        ));
      }
    }
  }
  order
}

/// Sweep 2: low-fanout closure-first Kahn ordering (sinks first, then 1-consumer
/// chains, then narrow helpers, breaking ties by LIFO locality).
fn topo_sweep_low_fanout(dag: &InducedDag) -> Vec<u32> {
  let n = dag.num_sccs;
  let mut rem_in: Vec<usize> = dag.dag_in.iter().map(Vec::len).collect();
  // Key: (Reverse(out_deg), activation_seq, Reverse(bytes), Reverse(scc_id))
  let mut heap: BinaryHeap<(Reverse<usize>, u32, Reverse<u64>, Reverse<u32>)> =
    BinaryHeap::with_capacity(n);
  for s in 0..n {
    if rem_in[s] == 0 {
      heap.push((
        Reverse(dag.dag_out[s].len()),
        0,
        Reverse(dag.bytes[s]),
        Reverse(s as u32),
      ));
    }
  }
  let mut order = Vec::with_capacity(n);
  let mut step = 0u32;
  while let Some((_, _, _, Reverse(s))) = heap.pop() {
    step += 1;
    order.push(s);
    for &c in &dag.dag_out[s as usize] {
      let cu = c as usize;
      rem_in[cu] -= 1;
      if rem_in[cu] == 0 {
        heap.push((
          Reverse(dag.dag_out[cu].len()),
          step,
          Reverse(dag.bytes[cu]),
          Reverse(c),
        ));
      }
    }
  }
  order
}

/// Sweep 3: cone-grouped iterative postorder DFS from sinks, emitting each
/// sink's full unvisited dependency cone contiguously before moving to the
/// next sink.
fn topo_sweep_sink_cones(dag: &InducedDag) -> Vec<u32> {
  let n = dag.num_sccs;
  let mut visited = vec![false; n];
  let mut order = Vec::with_capacity(n);
  let mut stack: Vec<(u32, usize)> = Vec::new();
  for start in 0..n as u32 {
    if !dag.dag_out[start as usize].is_empty() || visited[start as usize] {
      continue;
    }
    visited[start as usize] = true;
    stack.push((start, 0));
    while let Some((v, ei)) = stack.last_mut() {
      let vu = *v as usize;
      if *ei < dag.dag_in[vu].len() {
        let p = dag.dag_in[vu][*ei];
        *ei += 1;
        if !visited[p as usize] {
          visited[p as usize] = true;
          stack.push((p, 0));
        }
      } else {
        order.push(*v);
        stack.pop();
      }
    }
  }
  // Defensive catch-all (in a finite DAG every node reaches a sink).
  for s in 0..n as u32 {
    if !visited[s as usize] {
      order.push(s);
    }
  }
  order
}

/// DAG-preserving greedy boundary refinement: moves frontier SCCs `L -> R`
/// (with `0` consumers in `L`) or `R -> L` (with `0` producers in `R`) whenever
/// a move stays inside the balance/vertex window and strictly lowers Channel-8
/// cut bytes. Preserves `0` backward (`L -> R`) edges by invariant.
fn refine_dag_bisection(
  dag: &InducedDag,
  in_left: &mut [bool],
  lo_w: u64,
  hi_w: u64,
  min_lv: usize,
  max_lv: usize,
) {
  let n = dag.num_sccs;
  let mut in_l_cons = vec![0usize; n];
  let mut in_r_cons = vec![0usize; n];
  let mut in_r_prod = vec![0usize; n];
  let mut left_bw: u64 = 0;
  let mut left_verts: usize = 0;

  for s in 0..n {
    if in_left[s] {
      left_bw = left_bw.saturating_add(dag.bw[s]);
      left_verts += dag.members[s].len();
    }
    for &c in &dag.dag_out[s] {
      let cu = c as usize;
      if in_left[cu] {
        in_l_cons[s] += 1;
      } else {
        in_r_cons[s] += 1;
      }
      if !in_left[s] {
        in_r_prod[cu] += 1;
      }
    }
  }

  let mut border_l: Vec<u32> = Vec::new();
  let mut border_r: Vec<u32> = Vec::new();
  let mut in_bl = vec![false; n];
  let mut in_br = vec![false; n];
  for s in 0..n {
    if in_left[s] && in_l_cons[s] == 0 {
      border_l.push(s as u32);
      in_bl[s] = true;
    } else if !in_left[s] && in_r_prod[s] == 0 {
      border_r.push(s as u32);
      in_br[s] = true;
    }
  }

  const MAX_REFINE_MOVES: usize = 256;
  for _ in 0..MAX_REFINE_MOVES {
    let mut best: Option<(i128, bool, usize)> = None; // (delta_cut, move_l_to_r, scc)

    for &su32 in &border_l {
      let s = su32 as usize;
      if !in_left[s] || in_l_cons[s] != 0 {
        continue;
      }
      let new_lv = left_verts - dag.members[s].len();
      let new_bw = left_bw.saturating_sub(dag.bw[s]);
      if new_lv < min_lv || new_bw < lo_w {
        continue;
      }
      let mut delta: i128 = 0;
      if in_r_cons[s] > 0 {
        delta -= i128::from(dag.bytes[s]);
      }
      for &p in &dag.dag_in[s] {
        if in_r_cons[p as usize] == 0 {
          delta += i128::from(dag.bytes[p as usize]);
        }
      }
      if delta < 0
        && best.is_none_or(|(bd, _, bs)| delta < bd || (delta == bd && s < bs))
      {
        best = Some((delta, true, s));
      }
    }

    for &su32 in &border_r {
      let s = su32 as usize;
      if in_left[s] || in_r_prod[s] != 0 {
        continue;
      }
      let new_lv = left_verts + dag.members[s].len();
      let new_bw = left_bw.saturating_add(dag.bw[s]);
      if new_lv > max_lv || new_bw > hi_w {
        continue;
      }
      let mut delta: i128 = 0;
      if in_r_cons[s] > 0 {
        delta += i128::from(dag.bytes[s]);
      }
      for &p in &dag.dag_in[s] {
        if in_r_cons[p as usize] == 1 {
          delta -= i128::from(dag.bytes[p as usize]);
        }
      }
      if delta < 0
        && best.is_none_or(|(bd, _, bs)| delta < bd || (delta == bd && s < bs))
      {
        best = Some((delta, false, s));
      }
    }

    let Some((_, l_to_r, s)) = best else { break };
    if l_to_r {
      in_left[s] = false;
      left_bw = left_bw.saturating_sub(dag.bw[s]);
      left_verts -= dag.members[s].len();
      for &p in &dag.dag_in[s] {
        let pu = p as usize;
        in_l_cons[pu] -= 1;
        in_r_cons[pu] += 1;
        if in_left[pu] && in_l_cons[pu] == 0 && !in_bl[pu] {
          border_l.push(p);
          in_bl[pu] = true;
        }
      }
      for &c in &dag.dag_out[s] {
        in_r_prod[c as usize] += 1;
      }
      if !in_br[s] {
        border_r.push(s as u32);
        in_br[s] = true;
      }
    } else {
      in_left[s] = true;
      left_bw = left_bw.saturating_add(dag.bw[s]);
      left_verts += dag.members[s].len();
      for &p in &dag.dag_in[s] {
        let pu = p as usize;
        in_r_cons[pu] -= 1;
        in_l_cons[pu] += 1;
      }
      for &c in &dag.dag_out[s] {
        let cu = c as usize;
        in_r_prod[cu] -= 1;
        if !in_left[cu] && in_r_prod[cu] == 0 && !in_br[cu] {
          border_r.push(c);
          in_br[cu] = true;
        }
      }
      if in_l_cons[s] == 0 && !in_bl[s] {
        border_l.push(s as u32);
        in_bl[s] = true;
      }
    }
  }
}

/// DAG-ordered bisection of `vertices` into `[left, right]` with target shard
/// ratio `k_left : k_right`. Both output vectors are emitted in topological
/// order, and when the induced graph has >= 2 SCCs (always true for acyclic
/// Lean `.ixe` graphs of >= 2 blocks) there are ZERO edges from `left` to
/// `right`.
fn dag_bisect_vertices(
  h: &Hypergraph,
  vertices: &[u32],
  k_left: usize,
  k_right: usize,
  cap: u64,
  vertex_bw: &[u64],
  epsilon: f64,
) -> [Vec<u32>; 2] {
  let m = vertices.len();
  if m <= 1 {
    return [vertices.to_vec(), Vec::new()];
  }
  let dag = InducedDag::build(h, vertices, vertex_bw);
  if dag.num_sccs <= 1 {
    // Synthetic cyclic graph condensed to one SCC: fall back to undirected FM
    // bisection so every split of >= 2 vertices still progresses.
    return h.bisect_cyclic_scc(vertices, cap, epsilon);
  }

  let k = (k_left + k_right).max(2);
  let total_bw: u64 = dag.bw.iter().copied().fold(0u64, u64::saturating_add);
  let target = ((total_bw as f64) * (k_left as f64 / k as f64)).round() as u64;
  let lo_w = ((target as f64) * (1.0 - epsilon).max(0.0)).floor() as u64;
  let hi_w = ((target as f64) * (1.0 + epsilon)).ceil() as u64;
  let (min_lv, max_lv) =
    if m >= k { (k_left, m - k_right) } else { (1, m - 1) };

  let sweeps = [
    topo_sweep_closure_lifo(&dag),
    topo_sweep_low_fanout(&dag),
    topo_sweep_sink_cones(&dag),
  ];
  let mut best_idx = 0usize;
  let mut best_eval =
    best_prefix_split(&dag, &sweeps[0], target, lo_w, hi_w, min_lv, max_lv);
  for i in 1..sweeps.len() {
    let eval =
      best_prefix_split(&dag, &sweeps[i], target, lo_w, hi_w, min_lv, max_lv);
    let better = match (eval.2, best_eval.2) {
      (true, false) => true,
      (false, true) => false,
      (true, true) => {
        eval.1 < best_eval.1 || (eval.1 == best_eval.1 && eval.3 < best_eval.3)
      },
      (false, false) => {
        eval.3 < best_eval.3 || (eval.3 == best_eval.3 && eval.1 < best_eval.1)
      },
    };
    if better {
      best_idx = i;
      best_eval = eval;
    }
  }

  let best_order = &sweeps[best_idx];
  let split = best_eval.0;
  let mut in_left = vec![false; dag.num_sccs];
  for &s in &best_order[..split] {
    in_left[s as usize] = true;
  }
  if best_eval.2 {
    refine_dag_bisection(&dag, &mut in_left, lo_w, hi_w, min_lv, max_lv);
  }

  // Emit vertices in SCC topological order (`0..num_sccs` is already topo-sorted).
  let mut left = Vec::new();
  let mut right = Vec::new();
  for s in 0..dag.num_sccs {
    if in_left[s] {
      left.extend_from_slice(&dag.members[s]);
    } else {
      right.extend_from_slice(&dag.members[s]);
    }
  }
  [left, right]
}

/// Recursively partition `vertices` into `k` F52 DAG-ordered shards with
/// contiguous ids `base..base+k` (left-to-right tree order = topological
/// order). Every `Internal(l, r)` puts producers in `l` and consumers in `r`.
#[allow(clippy::too_many_arguments)]
fn rec_dag_bisect(
  h: &Hypergraph,
  vertices: &[u32],
  k: usize,
  base: u32,
  cap: u64,
  vertex_bw: &[u64],
  epsilon: f64,
  shard_of: &[AtomicU32],
  prog: &PartitionProgress,
) -> AggNode {
  if k <= 1 || vertices.len() <= 1 {
    for &g in vertices {
      shard_of[g as usize].store(base, Ordering::Relaxed);
    }
    prog.leaf();
    return AggNode::Leaf(base);
  }
  prog.bisecting(vertices.len(), k);
  let target_k_left = k / 2;
  let target_k_right = k - target_k_left;
  let [left, right] = dag_bisect_vertices(
    h,
    vertices,
    target_k_left,
    target_k_right,
    cap,
    vertex_bw,
    epsilon,
  );
  let nl = left.len();
  let nr = right.len();
  if nl == 0 || nr == 0 {
    for &g in vertices {
      shard_of[g as usize].store(base, Ordering::Relaxed);
    }
    prog.leaf();
    return AggNode::Leaf(base);
  }

  // Use the SAME water-filled, capped balance weights (`vertex_bw`) that
  // `dag_bisect_vertices` balanced against, never raw uncapped `h.vweight`
  // (where a single outlier could otherwise starve an entire subtree to 1 shard).
  let raw_wl: u128 =
    left.iter().map(|&g| u128::from(vertex_bw[g as usize])).sum();
  let raw_wr: u128 =
    right.iter().map(|&g| u128::from(vertex_bw[g as usize])).sum();
  let (wl, wr) =
    if raw_wl + raw_wr == 0 { (nl as u128, nr as u128) } else { (raw_wl, raw_wr) };
  let wsum = (wl + wr).max(1);
  let ideal = ((k as u128 * wl + wsum / 2) / wsum) as usize;
  let lo = 1.max(k.saturating_sub(nr));
  let hi = (k - 1).min(nl);
  let k_left = ideal.clamp(lo, hi);
  let rbase = base + k_left as u32;

  let (ln, rn) = if nl + nr >= PARALLEL_THRESHOLD {
    rayon::join(
      || {
        rec_dag_bisect(
          h, &left, k_left, base, cap, vertex_bw, epsilon, shard_of, prog,
        )
      },
      || {
        rec_dag_bisect(
          h,
          &right,
          k - k_left,
          rbase,
          cap,
          vertex_bw,
          epsilon,
          shard_of,
          prog,
        )
      },
    )
  } else {
    (
      rec_dag_bisect(
        h, &left, k_left, base, cap, vertex_bw, epsilon, shard_of, prog,
      ),
      rec_dag_bisect(
        h,
        &right,
        k - k_left,
        rbase,
        cap,
        vertex_bw,
        epsilon,
        shard_of,
        prog,
      ),
    )
  };
  AggNode::Internal(Box::new(ln), Box::new(rn))
}

/// Progress reporter for [`Hypergraph::partition`]. The partitioner is silent
/// otherwise (it only writes its output at the end), which makes a slow run
/// indistinguishable from a stuck one; this logs each large bisection and the
/// running shards-finalized count (to stderr, unless `IX_SHARD_QUIET` is set).
struct PartitionProgress {
  total: usize,
  finalized: AtomicUsize,
  start: Instant,
  enabled: bool,
}

impl PartitionProgress {
  fn new(total: usize) -> Self {
    PartitionProgress {
      total,
      finalized: AtomicUsize::new(0),
      start: Instant::now(),
      enabled: std::env::var("IX_SHARD_QUIET").is_err(),
    }
  }

  /// Log a large bisection about to run (the slow steps). `&self` so it can be
  /// shared across the parallel recursion.
  fn bisecting(&self, n: usize, k: usize) {
    if self.enabled && n >= PROGRESS_BISECT_LOG {
      eprintln!(
        "[shard] bisecting {n} vertices → {k} shards  ({:.1?} elapsed, {}/{} shards done)",
        self.start.elapsed(),
        self.finalized.load(Ordering::Relaxed),
        self.total
      );
    }
  }

  /// A shard leaf was finalized; log roughly every 1/16 of the shards. Uses an
  /// atomic counter so concurrent subtrees report coherently.
  fn leaf(&self) {
    let done = self.finalized.fetch_add(1, Ordering::Relaxed) + 1;
    let step = (self.total / 16).max(1);
    if self.enabled && (done.is_multiple_of(step) || done == self.total) {
      eprintln!(
        "[shard] {}/{} shards finalized  ({:.1?} elapsed)",
        done,
        self.total,
        self.start.elapsed()
      );
    }
  }

  fn done(&self) {
    if self.enabled {
      eprintln!(
        "[shard] partitioned into {} shards in {:.1?}",
        self.finalized.load(Ordering::Relaxed),
        self.start.elapsed()
      );
    }
  }
}

/// Bisect `sub` into two balanced parts minimizing cut weight. Returns a side
/// (0/1) per local vertex.
///
/// Multilevel V-cycle: coarsen `sub` into a hierarchy, decide the cut on the
/// tiny coarsest graph (greedy graph-growing + FM to convergence), then
/// uncoarsen — projecting the cut back down and boundary-refining each level.
/// When `sub` is small or won't coarsen, `levels` is empty and we partition it
/// directly, so the worst case is never worse than a flat bisection.
fn bisect(sub: &SubHyper, epsilon: f64) -> Vec<u8> {
  let n = sub.num_vertices();
  if n == 0 {
    return Vec::new();
  }
  if n == 1 {
    return vec![0];
  }
  let total_bw: u64 = sub.bw.iter().sum();
  // Balance bounds for side weights (invariant across levels — coarsening sums
  // balance weight, so the total is preserved at every level).
  let wmax = ((0.5 + epsilon) * total_bw as f64).ceil() as u64;
  let wmin = ((0.5 - epsilon) * total_bw as f64).floor() as u64;

  let levels = coarsen(sub);
  let coarsest = levels.last().map_or_else(|| sub.level(), |l| l.level());
  let side = initial_partition(coarsest, wmin, wmax);
  uncoarsen_refine(sub, &levels, side, wmin, wmax)
}

/// Greedy graph-growing: start from `seed` and repeatedly absorb the boundary
/// vertex most strongly connected (by net weight) to side 0 until side 0 reaches
/// ~half the balance weight. Remaining vertices go to side 1.
fn greedy_grow(lv: Level<'_>, total_bw: u64, seed: usize) -> Vec<u8> {
  let n = lv.num_vertices();
  let mut side = vec![1u8; n];

  // connection[v] = total weight of nets that already touch side 0 and include v.
  let mut connection = vec![0u64; n];
  let mut in_side0 = vec![false; n];
  // Whether a net already contributes to side 0. A net bumps its pins exactly
  // once (on first connection), so growth is O(Σ net_size), not O(Σ net_size²)
  // — essential on dense graphs (and it also stops over-counting connection).
  let mut net_touched = vec![false; lv.nets.len()];
  let mut heap: BinaryHeap<(u64, Reverse<u32>)> = BinaryHeap::new();
  let mut side0_bw = 0u64;
  let target = total_bw / 2;
  // Forward cursor for the disconnected-fallback path (amortized O(n) total,
  // vs. an O(n) max-scan per fallback which is O(n²) on delta-sparse envs).
  let mut fallback_cursor = 0usize;

  let mut add = |v: usize,
                 side: &mut [u8],
                 in_side0: &mut [bool],
                 connection: &mut [u64],
                 heap: &mut BinaryHeap<(u64, Reverse<u32>)>,
                 side0_bw: &mut u64| {
    side[v] = 0;
    in_side0[v] = true;
    *side0_bw += lv.bw[v];
    for &ni in &lv.vnets[v] {
      let nis = ni as usize;
      let (w, pins) = &lv.nets[nis];
      // Skip hub nets, and nets already counted toward side 0.
      if pins.len() > FM_NET_CAP || net_touched[nis] {
        continue;
      }
      net_touched[nis] = true;
      for &u in pins {
        let u = u as usize;
        if !in_side0[u] {
          connection[u] += *w;
          heap.push((connection[u], Reverse(u as u32)));
        }
      }
    }
  };

  add(
    seed,
    &mut side,
    &mut in_side0,
    &mut connection,
    &mut heap,
    &mut side0_bw,
  );

  while side0_bw < target {
    // Pop the best-connected vertex not yet in side 0 (lazy-validated).
    let mut next = None;
    while let Some((c, Reverse(v))) = heap.pop() {
      let v = v as usize;
      if !in_side0[v] && c == connection[v] {
        next = Some(v);
        break;
      }
    }
    match next {
      Some(v) => {
        add(
          v,
          &mut side,
          &mut in_side0,
          &mut connection,
          &mut heap,
          &mut side0_bw,
        );
      },
      None => {
        // No connected frontier left (graph is disconnected here); fill toward
        // balance with the next unassigned vertex by id. Disconnected vertices
        // have no incident (non-hub) nets, so their placement order is
        // cut-neutral.
        while fallback_cursor < n && in_side0[fallback_cursor] {
          fallback_cursor += 1;
        }
        if fallback_cursor < n {
          add(
            fallback_cursor,
            &mut side,
            &mut in_side0,
            &mut connection,
            &mut heap,
            &mut side0_bw,
          );
        } else {
          break;
        }
      },
    }
  }
  side
}

/// Per-net pin counts on each side, for incremental cut maintenance.
struct NetState {
  cnt: Vec<[u32; 2]>,
}

impl NetState {
  fn new(lv: Level<'_>, side: &[u8]) -> (NetState, u128) {
    let mut cnt = vec![[0u32; 2]; lv.nets.len()];
    let mut cut: u128 = 0;
    for (i, (w, pins)) in lv.nets.iter().enumerate() {
      if pins.len() > FM_NET_CAP {
        continue; // hub net: invisible to FM (counts stay zero)
      }
      for &v in pins {
        cnt[i][side[v as usize] as usize] += 1;
      }
      if cnt[i][0] > 0 && cnt[i][1] > 0 {
        cut += u128::from(*w);
      }
    }
    (NetState { cnt }, cut)
  }
}

/// FM gain of moving local vertex `v` from its side to the other.
/// `+w` for each net where `v`'s side has exactly one pin (the move uncuts it);
/// `−w` for each net fully on `v`'s side with ≥2 pins (the move newly cuts it).
fn fm_gain(lv: Level<'_>, ns: &NetState, side: &[u8], v: usize) -> i128 {
  let a = side[v] as usize;
  let b = 1 - a;
  let mut g: i128 = 0;
  for &ni in &lv.vnets[v] {
    let (w, pins) = &lv.nets[ni as usize];
    if pins.len() > FM_NET_CAP {
      continue; // hub net: ignored by FM
    }
    let ca = ns.cnt[ni as usize][a];
    let cb = ns.cnt[ni as usize][b];
    if cb >= 1 && ca == 1 {
      g += i128::from(*w);
    } else if cb == 0 && ca >= 2 {
      g -= i128::from(*w);
    }
  }
  g
}

/// Fiduccia–Mattheyses refinement (boundary variant): up to `max_passes` passes,
/// each moving every vertex at most once in decreasing-gain order subject to the
/// balance window, tracking the lowest-cut prefix and rolling back to it. Stops
/// when a pass yields no improvement.
///
/// Only **boundary** vertices (incident to a cut net) are seeded into the gain
/// heap: an interior vertex has non-positive gain (moving it can only newly-cut
/// nets), so it never improves the cut; vertices exposed to the boundary by an
/// applied move are added as that move's neighbors. This bounds a pass at
/// roughly `O(boundary + moves·degree)` rather than `O(V·degree)`, which is what
/// makes full refinement affordable even on the finest (≈`V`-sized) level.
fn fm_refine(
  lv: Level<'_>,
  side: &mut [u8],
  wmin: u64,
  wmax: u64,
  max_passes: u32,
) {
  let n = lv.num_vertices();
  if n <= 1 {
    return;
  }
  // Contribution of one net (counts `ca` on the vertex's side, `cb` on the
  // other, weight `w`) to the gain of moving that vertex: `+w` if it is the last
  // pin on its side (the move uncuts the net), `−w` if its side is full with ≥2
  // pins (the move newly cuts it), else 0.
  let contrib = |ca: u32, cb: u32, w: i128| -> i128 {
    if cb >= 1 && ca == 1 {
      w
    } else if cb == 0 && ca >= 2 {
      -w
    } else {
      0
    }
  };
  // Buffers reused across passes (no per-move allocation).
  let mut gain = vec![0i128; n];
  let mut queued = vec![false; n];
  let mut locked = vec![false; n];
  let mut heap: BinaryHeap<(i128, Reverse<u32>)> = BinaryHeap::new();
  let mut moves: Vec<usize> = Vec::new();
  let mut pass = 0u32;
  loop {
    let (mut ns, mut cut) = NetState::new(lv, side);
    let mut side0_bw: u64 =
      (0..n).filter(|&v| side[v] == 0).map(|v| lv.bw[v]).sum();

    // Full gain initialization (O(pins), cheap) so the incremental neighbor
    // updates below — which only adjust the changed net's contribution — stay
    // exact for interior vertices that later reach the boundary.
    for (v, g) in gain.iter_mut().enumerate() {
      *g = fm_gain(lv, &ns, side, v);
    }
    heap.clear();
    moves.clear();
    queued.fill(false);
    locked.fill(false);
    // Seed the cut frontier only (interior vertices have non-positive gain).
    for (i, (_, pins)) in lv.nets.iter().enumerate() {
      if pins.len() > FM_NET_CAP {
        continue; // hub net: invisible to FM
      }
      if ns.cnt[i][0] > 0 && ns.cnt[i][1] > 0 {
        for &v in pins {
          let v = v as usize;
          if !queued[v] {
            queued[v] = true;
            heap.push((gain[v], Reverse(v as u32)));
          }
        }
      }
    }

    let mut best_cut = cut;
    let mut best_prefix = 0usize; // number of moves to keep

    while let Some((g, Reverse(v))) = heap.pop() {
      let v = v as usize;
      if locked[v] || g != gain[v] {
        continue; // stale entry
      }
      // Balance check: moving v shifts bw[v] across the cut.
      let (s0_after, ok) = if side[v] == 0 {
        let s0 = side0_bw - lv.bw[v];
        (s0, s0 >= wmin)
      } else {
        let s0 = side0_bw + lv.bw[v];
        (s0, s0 <= wmax)
      };
      if !ok {
        // Infeasible right now; lock it out of this pass.
        locked[v] = true;
        continue;
      }
      // Apply the move, updating the cut and the gains of co-pins incrementally:
      // only this net's contribution to each pin changes, so a move costs
      // O(Σ pins of v's nets), not O(Σ neighbour degrees).
      let a = side[v] as usize;
      for &ni in &lv.vnets[v] {
        let nis = ni as usize;
        let (w, pins) = &lv.nets[nis];
        if pins.len() > FM_NET_CAP {
          continue; // hub net: not tracked
        }
        let wi = i128::from(*w);
        let c0 = ns.cnt[nis][0];
        let c1 = ns.cnt[nis][1];
        let (d0, d1) = if a == 0 { (c0 - 1, c1 + 1) } else { (c0 + 1, c1 - 1) };
        ns.cnt[nis][0] = d0;
        ns.cnt[nis][1] = d1;
        let before_cut = c0 > 0 && c1 > 0;
        let after_cut = d0 > 0 && d1 > 0;
        if before_cut && !after_cut {
          cut -= u128::from(*w);
        } else if !before_cut && after_cut {
          cut += u128::from(*w);
        }
        for &uu in pins {
          let u = uu as usize;
          if u == v || locked[u] {
            continue;
          }
          let su = side[u] as usize;
          let (ca, cb) = if su == 0 { (c0, c1) } else { (c1, c0) };
          let (ca2, cb2) = if su == 0 { (d0, d1) } else { (d1, d0) };
          let delta = contrib(ca2, cb2, wi) - contrib(ca, cb, wi);
          if delta != 0 {
            gain[u] += delta;
            queued[u] = true;
            heap.push((gain[u], Reverse(uu)));
          }
        }
      }
      side[v] = (1 - a) as u8;
      side0_bw = s0_after;
      locked[v] = true;
      moves.push(v);

      if cut < best_cut {
        best_cut = cut;
        best_prefix = moves.len();
      }
    }

    // Roll back moves after the best prefix.
    for &v in moves.iter().skip(best_prefix) {
      side[v] ^= 1;
    }

    pass += 1;
    if best_prefix == 0 || pass >= max_passes {
      break; // converged, or hit the pass bound
    }
  }
}

// ============================================================================
// Multilevel coarsening
// ============================================================================

/// One coarser level of a single bisection's multilevel hierarchy. Mirrors the
/// cut-relevant fields of [`SubHyper`] (`vw`/`bw`/`nets`/`vnets`) plus the
/// `match_map` that records, for each vertex of the *next-finer* level, which
/// supervertex here it was merged into — the inverse map used to project a
/// coarse partition back down during uncoarsening.
struct CoarseLevel {
  vw: Vec<u64>,
  bw: Vec<u64>,
  nets: Vec<(u64, Vec<u32>)>,
  vnets: Vec<Vec<u32>>,
  match_map: Vec<u32>,
}

impl CoarseLevel {
  fn level(&self) -> Level<'_> {
    Level { vw: &self.vw, bw: &self.bw, nets: &self.nets, vnets: &self.vnets }
  }
}

/// Build the coarsening hierarchy for one bisection: `levels[0]` is the first
/// contraction of `sub`, `levels.last()` is the coarsest graph (≈
/// [`COARSEST_TARGET`] vertices). The finest level (`sub` itself) is *not*
/// duplicated into the vector — it is supplied separately during uncoarsening.
/// Returns an empty vector when `sub` is already small or can't be coarsened, in
/// which case [`bisect`] partitions `sub` directly.
fn coarsen(sub: &SubHyper) -> Vec<CoarseLevel> {
  let total_bw: u64 = sub.bw.iter().sum();
  // Cap a supervertex's balance weight so the coarsest graph keeps at least
  // ~COARSEST_TARGET pieces and stays balanceable; never merge past it.
  let max_cluster = (total_bw / COARSEST_TARGET as u64).max(1);
  let mut levels: Vec<CoarseLevel> = Vec::new();
  loop {
    let cur: Level<'_> = match levels.last() {
      Some(l) => l.level(),
      None => sub.level(),
    };
    let n = cur.num_vertices();
    if n <= COARSEST_TARGET {
      break;
    }
    let (super_id, next) = match_vertices(cur, max_cluster);
    if (next as f64) > COARSEN_STALL_RATIO * n as f64 {
      break; // stalled: too few matchable pairs to make progress
    }
    let level = contract(cur, &super_id, next);
    levels.push(level);
    if next <= COARSEST_TARGET {
      break;
    }
  }
  levels
}

/// Heavy-edge matching pass: pair each still-unmatched vertex (visited in id
/// order) with the unmatched neighbor it co-occurs with in the heaviest small
/// nets, subject to the cluster-weight cap. A vertex with no such neighbor
/// (delta-sparse, or only in hub nets) is instead paired with the next
/// unmatched vertex — a cut-neutral merge (they share no tracked net) that keeps
/// the graph shrinking ~2× per pass so coarsening reaches [`COARSEST_TARGET`]
/// instead of stalling far above it (which would make the initial partition
/// expensive). Returns `(super_id, num_super)` where `super_id[v]` is `v`'s
/// supervertex in the next-coarser level. Deterministic — ties break to lowest
/// id.
fn match_vertices(lv: Level<'_>, max_cluster: u64) -> (Vec<u32>, usize) {
  let n = lv.num_vertices();
  let mut super_id = vec![u32::MAX; n];
  let mut next: u32 = 0;
  // Dense score accumulator, reset per vertex via the `touched` list.
  let mut score = vec![0u64; n];
  let mut touched: Vec<u32> = Vec::new();
  // Forward cursor over still-unmatched vertices for the fallback pairing
  // (advances monotonically → amortized O(n) over the whole pass).
  let mut fb = 0usize;
  for v in 0..n {
    if super_id[v] != u32::MAX {
      continue; // already claimed as an earlier vertex's partner
    }
    for &ni in &lv.vnets[v] {
      let (w, pins) = &lv.nets[ni as usize];
      let deg = pins.len();
      if !(2..=MATCH_NET_CAP).contains(&deg) {
        continue; // singleton or hub: no clustering signal worth scanning
      }
      let contrib = w / (deg as u64 - 1);
      if contrib == 0 {
        continue;
      }
      for &u in pins {
        let u = u as usize;
        if u == v || super_id[u] != u32::MAX {
          continue; // self, or already-matched vertex
        }
        if score[u] == 0 {
          touched.push(u as u32);
        }
        score[u] = score[u].saturating_add(contrib);
      }
    }
    // Pick the best-scoring partner that fits the cluster-weight cap. The
    // explicit `u < best_u` tie-break makes the result independent of the
    // (net/pin) iteration order.
    let mut best_u = usize::MAX;
    let mut best_score = 0u64;
    for &ut in &touched {
      let u = ut as usize;
      let s = score[u];
      let fits = lv.bw[v].saturating_add(lv.bw[u]) <= max_cluster;
      if fits && (s > best_score || (s == best_score && u < best_u)) {
        best_score = s;
        best_u = u;
      }
    }
    for &ut in &touched {
      score[ut as usize] = 0;
    }
    touched.clear();
    // Fallback: no heavy-edge partner — pair with the next unmatched vertex so
    // coarsening keeps making progress. Cut-neutral (no shared tracked net).
    // The cursor skips matched vertices and everything ≤ v (so never v itself).
    if best_u == usize::MAX {
      while fb < n && (super_id[fb] != u32::MAX || fb <= v) {
        fb += 1;
      }
      if fb < n && lv.bw[v].saturating_add(lv.bw[fb]) <= max_cluster {
        best_u = fb;
      }
    }
    super_id[v] = next;
    if best_u != usize::MAX {
      super_id[best_u] = next; // matched pair shares a supervertex
    }
    next += 1;
  }
  (super_id, next as usize)
}

/// Contract `lv` by `super_id` (which maps each vertex to one of `next`
/// supervertices) into the next coarser [`CoarseLevel`]. Supervertex weights are
/// member sums; each net's pins are remapped, sorted, and deduplicated, and the
/// net is dropped if it has fewer than two distinct coarse pins (it became
/// internal to a supervertex). Net weights are preserved. `super_id` is stored
/// as the level's `match_map` for the uncoarsening projection.
fn contract(lv: Level<'_>, super_id: &[u32], next: usize) -> CoarseLevel {
  let mut vw = vec![0u64; next];
  let mut bw = vec![0u64; next];
  for v in 0..lv.num_vertices() {
    let s = super_id[v] as usize;
    vw[s] = vw[s].saturating_add(lv.vw[v]);
    bw[s] = bw[s].saturating_add(lv.bw[v]);
  }
  let mut nets: Vec<(u64, Vec<u32>)> = Vec::with_capacity(lv.nets.len());
  for (w, pins) in lv.nets {
    let mut cp: Vec<u32> = pins.iter().map(|&p| super_id[p as usize]).collect();
    cp.sort_unstable();
    cp.dedup();
    if cp.len() >= 2 {
      nets.push((*w, cp));
    }
  }
  let mut vnets = vec![Vec::new(); next];
  for (i, (_, pins)) in nets.iter().enumerate() {
    for &v in pins {
      vnets[v as usize].push(i as u32);
    }
  }
  CoarseLevel { vw, bw, nets, vnets, match_map: super_id.to_vec() }
}

/// Decide the bisection on the coarsest graph: greedy graph-growing for a
/// locality-aware initial cut, then FM to (capped) convergence. The graph is
/// tiny (≈[`COARSEST_TARGET`] vertices), so this is where we spend on quality —
/// the *global* cut is decided here and only locally refined while uncoarsening.
/// We restart from several diverse seeds (see [`INITIAL_RESTARTS`]) and keep the
/// lowest-cut partition, which makes graph-growing robust to "leaking" across a
/// thin bridge between two clusters.
fn initial_partition(lv: Level<'_>, wmin: u64, wmax: u64) -> Vec<u8> {
  let n = lv.num_vertices();
  if n == 0 {
    return Vec::new();
  }
  if n == 1 {
    return vec![0];
  }
  let total_bw: u64 = lv.bw.iter().sum();
  // Diverse deterministic seeds: the heaviest vertex plus points spread evenly
  // across the id range (one tends to start far from any inter-cluster bridge).
  let heaviest = (0..n)
    .max_by(|&a, &b| lv.vw[a].cmp(&lv.vw[b]).then(Reverse(a).cmp(&Reverse(b))))
    .unwrap();
  let mut seeds = vec![heaviest];
  for i in 0..INITIAL_RESTARTS {
    let s = (i * n) / INITIAL_RESTARTS;
    if !seeds.contains(&s) {
      seeds.push(s);
    }
  }
  // Select the lowest-cut candidate, but *only* among non-degenerate splits
  // (both sides non-empty) and preferring those within the balance window. A
  // graph-growing run seeded at a light vertex can sweep an entire sub onto one
  // side (cut 0) when a single atomic block holds more than half the balance
  // weight; such a split is both unbalanced and degenerate, and accepting it
  // would leave a shard empty downstream. Key: (unbalanced?, cut), minimized.
  let mut best: Option<((u8, u128), Vec<u8>)> = None;
  for &seed in &seeds {
    let mut side = greedy_grow(lv, total_bw, seed);
    fm_refine(lv, &mut side, wmin, wmax, MAX_FM_PASSES);
    let s0 = (0..n).filter(|&v| side[v] == 0).count();
    if s0 == 0 || s0 == n {
      continue; // degenerate (one side empty) — never select
    }
    let side0_bw: u64 =
      (0..n).filter(|&v| side[v] == 0).map(|v| lv.bw[v]).sum();
    let unbalanced = u8::from(side0_bw < wmin || side0_bw > wmax);
    let (_, cut) = NetState::new(lv, &side);
    let key = (unbalanced, cut);
    if best.as_ref().is_none_or(|(bk, _)| key < *bk) {
      best = Some((key, side));
    }
  }
  // Fallback (no non-degenerate candidate — pathological): split by id so both
  // sides are non-empty and recursion can still realize every shard.
  best
    .map_or_else(|| (0..n).map(|v| u8::from(v >= n / 2)).collect(), |(_, s)| s)
}

/// Project the coarse partition down to the finest level, boundary-refining at
/// each step. `side` enters indexed by coarsest supervertex; each finer level
/// inherits its supervertex's side (`side[fine] = coarse[match_map[fine]]`) and
/// is FM-refined ([`REFINE_PASSES`] passes) to fix only its cut frontier. The
/// returned `side` is indexed by `sub` vertex — the same contract a flat
/// bisection returns.
fn uncoarsen_refine(
  sub: &SubHyper,
  levels: &[CoarseLevel],
  mut side: Vec<u8>,
  wmin: u64,
  wmax: u64,
) -> Vec<u8> {
  for i in (0..levels.len()).rev() {
    // The level finer than `levels[i]` is `levels[i-1]`, or `sub` at the bottom.
    let (finer_n, finer_lv) = if i == 0 {
      (sub.num_vertices(), sub.level())
    } else {
      (levels[i - 1].vw.len(), levels[i - 1].level())
    };
    let mm = &levels[i].match_map; // finer vertex -> levels[i] supervertex
    let mut finer_side = vec![0u8; finer_n];
    for v in 0..finer_n {
      finer_side[v] = side[mm[v] as usize];
    }
    fm_refine(finer_lv, &mut finer_side, wmin, wmax, REFINE_PASSES);
    side = finer_side;
  }
  side
}

// ============================================================================
// Manifest
// ============================================================================

/// Per-shard summary in a [`ShardManifest`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShardInfo {
  /// Shard id (an `n`-bit path through the bisection tree).
  pub id: u32,
  /// Member block addresses.
  pub blocks: Vec<Address>,
  /// Sum of member heartbeats (balance metric).
  pub heartbeats: u64,
  /// Sum of member serialized sizes (the shard's own ingress).
  pub own_size: u64,
  /// Foreign blocks delta-unfolded by members but proven in other shards.
  pub foreign_blocks: Vec<Address>,
  /// Sum of `serialized_size` over `foreign_blocks` (this shard's share of the
  /// cross-shard ingress objective).
  pub cross_ingress: u64,
  /// Sound assumption-tree root for this shard's conditional proof: the Merkle
  /// root over the foreign part of the shard's static reference closure. `None`
  /// until populated by the env-aware layer (the pure partitioner has no `Env`).
  pub assumption_root: Option<Address>,
  /// Measured projected prover peak of this shard's executed record
  /// (`AiurSystem::peak_prove_bytes`), recorded when the manifest was
  /// emitted from a run that executed the shard; 0 = unmeasured (planner
  /// output). The scheduling signal: STARK prove wall is ~linear in it.
  pub measured_peak_bytes: u64,
  /// Counted bytes of this shard's claim execution record, as the aggregate
  /// controller measured it when it last executed the claim; 0 =
  /// unmeasured. The controller admits a claim with a measured size by that
  /// size instead of [`predicted_record_bytes`].
  pub measured_record_bytes: u64,
}

/// The sharding manifest: the partition plus its cost metrics. Assumption-tree
/// roots (which require the static reference closure from the `Env`) are filled
/// in by the env-aware CLI layer, not here.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShardManifest {
  /// Number of shards (the partition target == `shards.len()`).
  pub num_shards: u32,
  pub shards: Vec<ShardInfo>,
  /// Total cross-shard ingress bytes (the km1 objective).
  pub total_cross_ingress: u128,
  /// The bisection tree over the shard ids, for proof aggregation. `None` on
  /// manifests written before this section existed (the prover then falls back
  /// to a flat tree-fold). Set by [`Self::with_tree`].
  pub tree: Option<AggNode>,
}

impl ShardManifest {
  /// Build the manifest from a profile and a shard assignment (shard id in
  /// `0..num_shards` per block id).
  pub fn build(
    profile: &BlockProfile,
    shard_of: &[u32],
    num_shards: usize,
  ) -> ShardManifest {
    let topo_rank = topo_ranks_of_profile(profile);
    let mut members: Vec<Vec<u32>> = vec![Vec::new(); num_shards];
    for (b, &s) in shard_of.iter().enumerate() {
      members[s as usize].push(b as u32);
    }
    // Keep each shard's blocks in topological order (producers before
    // consumers) so contiguous prefix/suffix cuts (`cutBlocks`) stay F52
    // DAG-ordered too.
    for ms in &mut members {
      ms.sort_unstable_by_key(|&b| (topo_rank[b as usize], b));
    }
    // Distinct foreign blocks per shard.
    let mut foreign: Vec<FxHashSet<u32>> =
      vec![FxHashSet::default(); num_shards];
    for b in 0..profile.num_blocks() as u32 {
      let s = shard_of[b as usize] as usize;
      for &p in profile.producers(b) {
        if shard_of[p as usize] as usize != s {
          foreign[s].insert(p);
        }
      }
    }
    let mut shards = Vec::with_capacity(num_shards);
    let mut total_cross: u128 = 0;
    for s in 0..num_shards {
      let blocks: Vec<Address> =
        members[s].iter().map(|&b| profile.block(b).addr.clone()).collect();
      let heartbeats: u64 =
        members[s].iter().map(|&b| profile.block(b).heartbeats).sum();
      let own_size: u64 = members[s]
        .iter()
        .map(|&b| u64::from(profile.block(b).serialized_size))
        .sum();
      let mut fb: Vec<u32> = foreign[s].iter().copied().collect();
      fb.sort_unstable();
      let cross_ingress: u64 =
        fb.iter().map(|&p| u64::from(profile.block(p).serialized_size)).sum();
      total_cross += u128::from(cross_ingress);
      let foreign_blocks: Vec<Address> =
        fb.iter().map(|&p| profile.block(p).addr.clone()).collect();
      shards.push(ShardInfo {
        id: s as u32,
        blocks,
        heartbeats,
        own_size,
        foreign_blocks,
        cross_ingress,
        assumption_root: None,
        measured_peak_bytes: 0,
        measured_record_bytes: 0,
      });
    }
    ShardManifest {
      num_shards: num_shards as u32,
      shards,
      total_cross_ingress: total_cross,
      tree: None,
    }
  }

  /// Attach the bisection tree (from [`Hypergraph::partition_with_tree`]) for
  /// tree-aligned aggregation.
  #[must_use]
  pub fn with_tree(mut self, tree: AggNode) -> Self {
    self.tree = Some(tree);
    self
  }

  /// Execution-work proxy for a single shard: measured record bytes when
  /// present, else measured prover peak bytes, else
  /// [`predicted_record_bytes`] scaled by [`RECORD_STORAGE_FACTOR`] so all
  /// branches share the same byte scale as `measured_record_bytes`.
  #[must_use]
  #[allow(clippy::cast_precision_loss, clippy::cast_possible_truncation)]
  #[allow(clippy::cast_sign_loss)] // non-negative; `as` saturates
  pub fn shard_work_estimate(shard: &ShardInfo) -> u64 {
    if shard.measured_record_bytes != 0 {
      shard.measured_record_bytes
    } else if shard.measured_peak_bytes != 0 {
      shard.measured_peak_bytes
    } else {
      (predicted_record_bytes(shard.own_size, shard.cross_ingress) as f64
        * RECORD_STORAGE_FACTOR)
        .round() as u64
    }
  }

  /// Reorder shard IDs so the globally lightest non-empty claim is placed at
  /// shard `0` (minimizing cold-start latency before GPU proving starts) while
  /// preserving the exact min-cut aggregation tree topology whenever `tree` is
  /// present.
  ///
  /// When `self.tree` is `Some`, every internal node is oriented bottom-up so
  /// the subtree containing the lighter minimum leaf goes left, then leaves
  /// and `self.shards` are densely renumbered `0..num_shards` in left-to-right
  /// DFS order. When `self.tree` is `None`, shards are sorted ascending by
  /// work estimate and densely renumbered.
  ///
  /// Returns the old shard ID for each new shard ID (`perm[new_id] = old_id`).
  pub fn order_smallest_first(&mut self) -> Vec<u32> {
    if self.shards.len() <= 1 {
      if let Some(first) = self.shards.first_mut() {
        let old = first.id;
        first.id = 0;
        if let Some(tree) = &mut self.tree {
          *tree = AggNode::Leaf(0);
        }
        return vec![old];
      }
      return Vec::new();
    }

    let key_for_shard = |s: &ShardInfo| {
      (
        u8::from(s.blocks.is_empty()),
        Self::shard_work_estimate(s),
        s.own_size,
        s.heartbeats,
        s.id,
      )
    };
    let by_id: FxHashMap<u32, usize> =
      self.shards.iter().enumerate().map(|(i, s)| (s.id, i)).collect();

    if let Some(tree) = &mut self.tree {
      let mut leaf_ids = Vec::with_capacity(self.shards.len());
      tree.collect_leaves(&mut leaf_ids);
      let unique: FxHashSet<u32> = leaf_ids.iter().copied().collect();
      if leaf_ids.len() == self.shards.len()
        && unique.len() == self.shards.len()
        && leaf_ids.iter().all(|id| by_id.contains_key(id))
      {
        let key_of = |id: u32| key_for_shard(&self.shards[by_id[&id]]);
        let owned_of = |id: u32| -> FxHashSet<Address> {
          self.shards[by_id[&id]].blocks.iter().cloned().collect()
        };
        let foreign_of = |id: u32| -> FxHashSet<Address> {
          self.shards[by_id[&id]].foreign_blocks.iter().cloned().collect()
        };
        let _ =
          orient_smallest_first_dag(tree, &key_of, &owned_of, &foreign_of);
        let mut old_ids = Vec::with_capacity(self.shards.len());
        tree.collect_leaves(&mut old_ids);
        let remap: FxHashMap<u32, u32> = old_ids
          .iter()
          .enumerate()
          .map(|(new_id, &old_id)| (old_id, new_id as u32))
          .collect();
        *tree = tree
          .filter_map_leaves(&|id| remap.get(&id).copied())
          .expect("oriented tree retains every leaf");
        let mut slots: Vec<Option<ShardInfo>> =
          self.shards.drain(..).map(Some).collect();
        for (new_id, &old_id) in old_ids.iter().enumerate() {
          let mut sh =
            slots[by_id[&old_id]].take().expect("every shard ID appears once");
          sh.id = new_id as u32;
          self.shards.push(sh);
        }
        return old_ids;
      }
    }

    // Tree-less fallback: priority-Kahn topological sort by `key_for_shard`
    // over shard-level dependencies so independent shards sort lightest-first
    // while DAG-dependent shards NEVER violate F52 left-to-right order.
    let n = self.shards.len();
    let mut owner_of: FxHashMap<Address, usize> = FxHashMap::default();
    for (idx, sh) in self.shards.iter().enumerate() {
      for b in &sh.blocks {
        owner_of.insert(b.clone(), idx);
      }
    }
    let mut dep_out = vec![Vec::<usize>::new(); n];
    let mut in_deg = vec![0usize; n];
    for (idx, sh) in self.shards.iter().enumerate() {
      let mut deps = FxHashSet::default();
      for f in &sh.foreign_blocks {
        if let Some(&owner) = owner_of.get(f)
          && owner != idx
          && deps.insert(owner)
        {
          dep_out[owner].push(idx);
          in_deg[idx] += 1;
        }
      }
    }
    let mut ready: BinaryHeap<Reverse<((u8, u64, u64, u64, u32), usize)>> =
      BinaryHeap::new();
    for idx in 0..n {
      if in_deg[idx] == 0 {
        ready.push(Reverse((key_for_shard(&self.shards[idx]), idx)));
      }
    }
    let mut order = Vec::with_capacity(n);
    while let Some(Reverse((_, idx))) = ready.pop() {
      order.push(idx);
      for &next in &dep_out[idx] {
        in_deg[next] -= 1;
        if in_deg[next] == 0 {
          ready.push(Reverse((key_for_shard(&self.shards[next]), next)));
        }
      }
    }
    // If the shard-level graph had a cycle, preserve existing shard order.
    if order.len() != n {
      order = (0..n).collect();
    }
    let mut slots: Vec<Option<ShardInfo>> =
      self.shards.drain(..).map(Some).collect();
    let mut old_ids = Vec::with_capacity(n);
    for (new_id, idx) in order.into_iter().enumerate() {
      let mut sh = slots[idx].take().expect("every shard index appears once");
      old_ids.push(sh.id);
      sh.id = new_id as u32;
      self.shards.push(sh);
    }
    old_ids
  }

  /// Consuming variant of [`Self::order_smallest_first`].
  #[must_use]
  pub fn into_smallest_first(mut self) -> Self {
    let _ = self.order_smallest_first();
    self
  }

  /// A human-readable what-if summary line.
  pub fn summary(&self) -> String {
    let hbs: Vec<u64> = self.shards.iter().map(|s| s.heartbeats).collect();
    let nonempty: Vec<u64> = self
      .shards
      .iter()
      .filter(|s| !s.blocks.is_empty())
      .map(|s| s.heartbeats)
      .collect();
    let max = hbs.iter().copied().max().unwrap_or(0);
    let min = nonempty.iter().copied().min().unwrap_or(0);
    let total: u128 = hbs.iter().map(|&h| u128::from(h)).sum();
    let mean = if self.shards.is_empty() {
      0
    } else {
      (total / self.shards.len() as u128) as u64
    };
    let empty = self.shards.iter().filter(|s| s.blocks.is_empty()).count();
    let max_cross =
      self.shards.iter().map(|s| s.cross_ingress).max().unwrap_or(0);
    let peaks: Vec<u64> = self
      .shards
      .iter()
      .map(|s| s.measured_peak_bytes)
      .filter(|&p| p != 0)
      .collect();
    #[allow(clippy::cast_precision_loss)]
    let measured = if peaks.is_empty() {
      String::new()
    } else {
      let gib = |b: u64| b as f64 / (1u64 << 30) as f64;
      format!(
        " measured-peaks[{}/{} shards, min={:.1} max={:.1} GiB]",
        peaks.len(),
        self.shards.len(),
        gib(peaks.iter().copied().min().unwrap_or(0)),
        gib(peaks.iter().copied().max().unwrap_or(0)),
      )
    };
    format!(
      "shards={} (empty={}) heartbeats[min={} mean={} max={}] imbalance={:.2}x \
       cross_ingress_total={} max_shard_cross={}{measured}",
      self.shards.len(),
      empty,
      min,
      mean,
      max,
      if mean == 0 { 0.0 } else { max as f64 / mean as f64 },
      self.total_cross_ingress,
      max_cross,
    )
  }

  /// Serialize to the `.ixes` binary format.
  pub fn to_bytes(&self) -> Vec<u8> {
    use rustc_hash::FxHashMap;

    // Older/fixed-count planners can leave block-empty shard records when the
    // requested count exceeds the realizable partition. Never persist those
    // leaves: omit them, contract the aggregation tree, and densely renumber
    // the survivors. The Lean consumer additionally prunes zero-*constant*
    // legacy leaves after validating them against the environment.
    let retained: Vec<&ShardInfo> =
      self.shards.iter().filter(|shard| !shard.blocks.is_empty()).collect();
    let remap: FxHashMap<u32, u32> = retained
      .iter()
      .enumerate()
      .map(|(new_id, shard)| (shard.id, new_id as u32))
      .collect();
    let tree = self
      .tree
      .as_ref()
      .and_then(|tree| tree.filter_map_leaves(&|id| remap.get(&id).copied()));
    let total_cross_ingress = retained
      .iter()
      .map(|shard| u128::from(shard.cross_ingress))
      .sum::<u128>();

    let mut out = Vec::new();
    out.extend_from_slice(SHARD_MAGIC);
    out.extend_from_slice(&total_cross_ingress.to_le_bytes());
    out.extend_from_slice(&(retained.len() as u32).to_le_bytes());
    let put_addrs = |out: &mut Vec<u8>, addrs: &[Address]| {
      out.extend_from_slice(&(addrs.len() as u32).to_le_bytes());
      for a in addrs {
        out.extend_from_slice(a.as_bytes());
      }
    };
    for (new_id, sh) in retained.iter().enumerate() {
      out.extend_from_slice(&(new_id as u32).to_le_bytes());
      out.extend_from_slice(&sh.heartbeats.to_le_bytes());
      out.extend_from_slice(&sh.own_size.to_le_bytes());
      out.extend_from_slice(&sh.cross_ingress.to_le_bytes());
      match &sh.assumption_root {
        Some(a) => {
          out.push(1);
          out.extend_from_slice(a.as_bytes());
        },
        None => out.push(0),
      }
      put_addrs(&mut out, &sh.blocks);
      put_addrs(&mut out, &sh.foreign_blocks);
    }
    // Trailing optional bisection-tree section: presence byte then preorder
    // tree. Appended after the shards so older readers that stop at the shard
    // count simply ignore it, and `from_bytes` treats end-of-input as `None`.
    match &tree {
      Some(t) => {
        out.push(1);
        t.put(&mut out);
      },
      None => out.push(0),
    }
    // Trailing measured-peaks section (same older-readers-ignore contract
    // as the tree): presence byte, then one u64 LE per shard in order.
    // Absent when nothing was measured, so planner manifests stay
    // byte-identical to the pre-peaks format. The peaks follow the shard
    // section, so they are written for the retained shards only.
    if retained.iter().any(|s| s.measured_peak_bytes != 0) {
      out.push(1);
      for sh in &retained {
        out.extend_from_slice(&sh.measured_peak_bytes.to_le_bytes());
      }
    } else {
      out.push(0);
    }
    // Trailing measured-records section, after the peaks: presence byte, then
    // one u64 LE per retained shard. Written only when some claim's record
    // was measured, so manifests without measurements keep the earlier
    // layout byte for byte.
    if retained.iter().any(|s| s.measured_record_bytes != 0) {
      out.push(1);
      for sh in &retained {
        out.extend_from_slice(&sh.measured_record_bytes.to_le_bytes());
      }
    }
    out
  }

  /// Deserialize from the `.ixes` binary format, exactly as the Lean parser
  /// (`parseIxesManifest`) does: at least one shard, each shard's id its
  /// position, presence bytes 0 or 1, a tree whose leaves are the shard ids
  /// once each, and nothing after the last section. No count allocates more
  /// than the remaining input could fill, and the tree is read without
  /// recursion.
  pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
    let mut c = Cur { buf: bytes, pos: 0 };
    if c.take(8)? != SHARD_MAGIC {
      return Err("not an .ixes file (bad magic)".into());
    }
    let total_cross_ingress = c.u128()?;
    let num_shards = c.u32()? as usize;
    if num_shards == 0 {
      return Err("ixes: manifest contains no shards".into());
    }
    // A shard entry is at least its id, three counters, a presence byte and
    // two address counts.
    if num_shards > c.remaining() / SHARD_ENTRY_MIN_BYTES {
      return Err(format!(
        "ixes: shard count {num_shards} exceeds the remaining input"
      ));
    }
    let mut shards = Vec::with_capacity(num_shards);
    for index in 0..num_shards {
      let id = c.u32()?;
      if id as usize != index {
        return Err(format!("ixes: shard entry {index} has id {id}"));
      }
      let heartbeats = c.u64()?;
      let own_size = c.u64()?;
      let cross_ingress = c.u64()?;
      let assumption_root = match c.u8()? {
        0 => None,
        1 => Some(c.addr()?),
        tag => {
          return Err(format!(
            "ixes: invalid assumption-root presence tag {tag}"
          ));
        },
      };
      let blocks = c.addrs()?;
      let foreign_blocks = c.addrs()?;
      shards.push(ShardInfo {
        id,
        blocks,
        heartbeats,
        own_size,
        foreign_blocks,
        cross_ingress,
        assumption_root,
        measured_peak_bytes: 0,
        measured_record_bytes: 0,
      });
    }
    // Optional trailing tree section. Absent (end-of-input) on pre-tree
    // manifests, or an explicit `0` presence byte.
    let tree = if c.remaining() > 0 {
      match c.u8()? {
        0 => None,
        1 => Some(AggNode::get(&mut c, AGG_TREE_MAX_DEPTH)?),
        tag => {
          return Err(format!(
            "ixes: invalid aggregation-tree presence tag {tag}"
          ));
        },
      }
    } else {
      None
    };
    // Optional trailing measured-peaks section; absent on older manifests.
    if c.remaining() > 0 {
      match c.u8()? {
        0 => {},
        1 => {
          for sh in &mut shards {
            sh.measured_peak_bytes = c.u64()?;
          }
        },
        tag => {
          return Err(format!(
            "ixes: invalid measured-peaks presence tag {tag}"
          ));
        },
      }
    }
    // Optional trailing measured-records section; absent on manifests no
    // run has measured, and on those written before it existed.
    if c.remaining() > 0 {
      match c.u8()? {
        0 => {},
        1 => {
          for sh in &mut shards {
            sh.measured_record_bytes = c.u64()?;
          }
        },
        tag => {
          return Err(format!(
            "ixes: invalid measured-records presence tag {tag}"
          ));
        },
      }
    }
    if c.remaining() > 0 {
      return Err(format!(
        "ixes: {} trailing bytes after the measured-records section",
        c.remaining()
      ));
    }
    // The tree is the aggregation plan: a leaf set that is not exactly the
    // shard id set (each id once) would silently drop or duplicate proven
    // shards in the fold, so a manifest carrying such a tree is invalid.
    if let Some(t) = &tree {
      let mut leaf_ids = Vec::with_capacity(num_shards);
      t.collect_leaves(&mut leaf_ids);
      leaf_ids.sort_unstable();
      let mut shard_ids: Vec<u32> = shards.iter().map(|s| s.id).collect();
      shard_ids.sort_unstable();
      if leaf_ids != shard_ids {
        return Err(format!(
          "bisection tree leaves ({} ids) do not match the manifest's shard \
           id set ({num_shards} shards)",
          leaf_ids.len()
        ));
      }
    }
    Ok(ShardManifest {
      num_shards: num_shards as u32,
      shards,
      total_cross_ingress,
      tree,
    })
  }
}

/// Magic bytes at the head of every `.ixes` file.
const SHARD_MAGIC: &[u8; 8] = b"IXES\0\0\0\0";

/// The fewest bytes a shard entry takes: id (4), heartbeats, own size and
/// cross ingress (8 each), the assumption-root presence byte, and the two
/// address counts (4 each).
const SHARD_ENTRY_MIN_BYTES: usize = 4 + 3 * 8 + 1 + 2 * 4;

/// The deepest aggregation tree a manifest may carry, in internal nodes on a
/// path. A planner tree comes from recursive bisection, so its depth stays
/// far below this; the bound keeps every recursive walk of a parsed tree (and
/// its drop) shallow. The Lean parser (`ixesTreeMaxDepth`) uses the same.
pub const AGG_TREE_MAX_DEPTH: usize = 4096;

/// Minimal little-endian cursor for manifest decoding.
struct Cur<'a> {
  buf: &'a [u8],
  pos: usize,
}

impl<'a> Cur<'a> {
  fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
    let end = self.pos.checked_add(n).ok_or("truncated .ixes")?;
    if end > self.buf.len() {
      return Err("truncated .ixes".into());
    }
    let s = &self.buf[self.pos..end];
    self.pos = end;
    Ok(s)
  }
  fn u8(&mut self) -> Result<u8, String> {
    Ok(self.take(1)?[0])
  }
  fn u32(&mut self) -> Result<u32, String> {
    Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
  }
  fn u64(&mut self) -> Result<u64, String> {
    Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
  }
  fn u128(&mut self) -> Result<u128, String> {
    Ok(u128::from_le_bytes(self.take(16)?.try_into().unwrap()))
  }
  fn addr(&mut self) -> Result<Address, String> {
    Address::from_slice(self.take(64)?).map_err(|_| "bad address".into())
  }
  fn remaining(&self) -> usize {
    self.buf.len() - self.pos
  }
  fn addrs(&mut self) -> Result<Vec<Address>, String> {
    let n = self.u32()? as usize;
    if n > self.remaining() / 64 {
      return Err("truncated .ixes".into());
    }
    let mut v = Vec::with_capacity(n);
    for _ in 0..n {
      v.push(self.addr()?);
    }
    Ok(v)
  }
}

// ============================================================================
// Static (profile-free) sharding — the `ix shard <env.ixe>` path
// ============================================================================

/// Fitted per-shard Aiur FFT cost model driving the static strategy:
///
/// ```text
///   cost(S) ≈ STATIC_OWNED_PER_BYTE      · owned_bytes(S)
///           + STATIC_OWNED_SUPERLINEAR   · Σ_{b∈S} size(b)^1.5
///           + STATIC_FRONTIER_PER_BYTE   · frontier_bytes(S)
/// ```
///
/// where `size(b)` is a block's serialized byte length and
/// `frontier_bytes(S)` sums the sizes of foreign producer blocks referenced
/// by S's members (the thin frontier the kernel ingresses). A frontier byte
/// pays ingress only (blake3 + parse); an owned byte additionally pays
/// typechecking, which concentrates superlinearly in large proof bodies —
/// hence the per-block `^1.5` term (NOT `(Σ size)^1.5`: how bytes are
/// packaged into constants is exactly what it measures).
///
/// Fit: least squares over 56 measured shards from 7 different 8-shard
/// partitions of Init (native IxVM, real blake3, `Total FFT cost` from
/// `ix check --stats-out`), mean |err| 4.7% on shards ≥ 3e11. Validated
/// without refit on Std at 24 shards (4.5% aggregate bias) — the constants
/// are Aiur-kernel physics, not env-specific. The fit's intercept
/// (−2.3e10) cancels in balance comparisons and is omitted.
pub const STATIC_OWNED_PER_BYTE: f64 = 28_201.0;
/// See [`STATIC_OWNED_PER_BYTE`].
pub const STATIC_OWNED_SUPERLINEAR: f64 = 681.08;
/// See [`STATIC_OWNED_PER_BYTE`]. Raised from `38_000.0` → `62_000.0` (`+63%`,
/// exceeding typical `~58_600/B` owned weight on 2 KiB Mathlib blocks) based on
/// live 64-byte `B2M16` `IxVM-A` `Mathlib-128` telemetry (`shards = 3.351 +
/// 0.129·own_MB + 0.204·cross_MB`, `r(cross_MB, rec_GB) = +0.605` vs
/// `r(own_MB, rec_GB) = -0.016`) so `rebalance_static` actively balances
/// cross-shard frontier ingress bytes alongside owned bytes.
pub const STATIC_FRONTIER_PER_BYTE: f64 = 62_000.0;

/// Reference point for the profile-free shard-count seed: Mathlib's static
/// owned-side score under this model. At a 400 GiB prover budget, 233 seed
/// shards gave the established Mathlib-class behavior (a small number of
/// heavy-tail splits, corrected by the execution gate).
pub const STATIC_SEED_REFERENCE_SCORE: f64 = 1.254e14;
/// Mathlib seed count at [`STATIC_SEED_REFERENCE_RAM_GIB`].
pub const STATIC_SEED_REFERENCE_SHARDS: f64 = 233.0;
/// Prover-RAM budget of the reference calibration.
pub const STATIC_SEED_REFERENCE_RAM_GIB: f64 = 400.0;
/// Mild superlinear scale correction over the static owned-side score.
///
/// A linear score model still over-counted the small environments: cross-shard
/// duplication and the heavy-tail risk both grow with library scale. The 1.10
/// exponent preserves the Mathlib reference while fitting the measured knees
/// at Init (8 shards) and ISLB (23) at the 400 GiB reference budget.
pub const STATIC_SEED_SCORE_EXPONENT: f64 = 1.10;
/// Superlinear correction when scaling the seed away from 400 GiB.
///
/// Fitted on the 2026-08-28 100 GiB calibration: linear scaling caused broad
/// correction (Init 32→48 leaves; ISLB 93→123), while 1.20 seeded Init at 43
/// (42 measured clean) and ISLB at 122 (four initial misses, 128 leaves).
/// Out-of-sample Batteries seeded 74 with one initial miss and 79 leaves. The
/// discarded 1.36 candidate over-seeded ISLB at 152→156. Unlike the score
/// exponent, this changes no reference-budget prediction.
pub const STATIC_SEED_BUDGET_EXPONENT: f64 = 1.20;

/// Reference point for the shard-count seed of the trace-shard prover
/// (the CUDA build): Mathlib's serialized block bytes and its 78-way cut
/// proven on four RTX PRO 6000 on 2026-09-15 (`--max-ram 230`, three
/// executions ahead of each prover, 1.5e9 cells: a 41.4 GiB record
/// share). 78 is the p90-scaled candidate of the 111-shard seed, and its
/// own run confirmed it: claim records mean 29.3 GiB, p90 33.9 GiB at a
/// 36.5 GiB initial reservation, no growth waits.
pub const GPU_SEED_REFERENCE_BYTES: f64 = 1_468_041_216.0;
/// Shards of the reference cut.
pub const GPU_SEED_REFERENCE_SHARDS: f64 = 78.0;
/// Record share of the reference calibration, GiB.
pub const GPU_SEED_REFERENCE_SHARE_GIB: f64 = 41.4;

/// Record bytes a claim's execution holds per serialized byte its shard
/// owns, as the trace-shard seed is calibrated: the reference share spread
/// over the reference shard's owned bytes,
/// `41.4 GiB × 78 / 1,468,041,216 B ≈ 2,362`. At this slope a shard owning
/// the reference's bytes per shard is predicted at exactly the share it was
/// sized for.
pub const RECORD_BYTES_PER_OWNED_BYTE: f64 = GPU_SEED_REFERENCE_SHARE_GIB
  * (1u64 << 30) as f64
  * GPU_SEED_REFERENCE_SHARDS
  / GPU_SEED_REFERENCE_BYTES;

/// Record bytes per serialized byte of a claim's frontier (the foreign
/// blocks its members reference, `ShardInfo::cross_ingress`): a third of
/// [`RECORD_BYTES_PER_OWNED_BYTE`]. Fitted with the owned slope held at the
/// seed's: least squares of `record − 2,362 · owned` against frontier bytes
/// over the 74 claims of two measured Mathlib runs (55 claims on 2026-11-04,
/// 19 on 2026-11-16, 1 GPU, 1.5e9 cells) gives 786 bytes per byte (889 and
/// 463 per run). Frontier blocks are ingested (hashed and parsed) but not
/// typechecked, so they cost less record than owned bytes. On those claims
/// the owned-only model under-predicts (actual/predicted median 1.12, p90
/// 1.38, max 2.04); with this term the median is 0.97, p90 1.24, max 1.72.
pub const RECORD_BYTES_PER_FRONTIER_BYTE: f64 =
  RECORD_BYTES_PER_OWNED_BYTE / 3.0;

/// Records relative to the ones [`predicted_record_bytes`] was fitted on,
/// calibrated for 64-byte `B2M16` compiled `IxVM-C` (`actual / unscaled_pred`
/// measured at `2.4–4.1×`, median `~2.8–3.0×` across `Init-32` (`22–38 GiB`
/// for `~3.7 MB` owned + `1.5 MB` frontier) and `Init-64` (`11–14 GiB` for
/// `~1.9 MB` owned)). Previously `0.36` (fitted for 32-byte BLAKE3) underpredicted
/// 64-byte `B2M16` `IxVM-C` by `7.8–10.2×`, triggering opening-wave RSS bursts.
pub const RECORD_STORAGE_FACTOR: f64 = 2.80;

/// Execution-record storage factor for the isolated independent-TCB
/// Aiur-authored `IxVM-A` backend (`--ixvm-a`) under 64-byte `B2M16`
/// (`~1.7×` over legacy 32-byte BLAKE3 `0.36`).
pub const IXVM_A_RECORD_STORAGE_FACTOR: f64 = 0.65;

/// Select the execution-record storage factor for the requested IxVM backend:
/// [`IXVM_A_RECORD_STORAGE_FACTOR`] (`0.65`) for `--ixvm-a`, or
/// [`RECORD_STORAGE_FACTOR`] (`2.80`) for default compiled `IxVM-C`.
#[must_use]
pub const fn record_storage_factor(ixvm_a: bool) -> f64 {
  if ixvm_a { IXVM_A_RECORD_STORAGE_FACTOR } else { RECORD_STORAGE_FACTOR }
}

/// The predicted execution record of a claim owning `owned` serialized
/// bytes with a frontier of `frontier` bytes. The one record model: the
/// trace-shard seed sizes shards with it ([`gpu_seed_shards`]) and the
/// aggregate controller admits executions by it.
#[allow(clippy::cast_precision_loss, clippy::cast_possible_truncation)]
#[allow(clippy::cast_sign_loss)] // both terms are non-negative; `as` saturates
pub fn predicted_record_bytes(owned: u64, frontier: u64) -> u64 {
  (RECORD_BYTES_PER_OWNED_BYTE * owned as f64
    + RECORD_BYTES_PER_FRONTIER_BYTE * frontier as f64) as u64
}

/// Executions per GPU the record share is sized for: the one tuning
/// constant of the joint sizing (`docs/prover-resource-defaults.md` §4).
///
/// Claim and join executions together take about twice as long as their
/// proofs (Init, one GPU: claims 105 s against 52 s, joins 50 s against
/// 30 s), so about 1.9 executions keep a GPU busy; executions running
/// together are 12–18% slower than alone, and three leave that headroom.
/// When `--exec-jobs` is omitted (`0`), `aggregate-controller` also caps the
/// default per-GPU executor thread count (`default_exec_jobs_per_lane`) at
/// `EXECUTIONS_PER_GPU` (`3`), while predicted record admission and the live
/// OS `VmRSS` guard further bound concurrency (explicit `--exec-jobs N`
/// overrides the thread cap).
pub const EXECUTIONS_PER_GPU: usize = 3;

/// The record share `s` of a process budget, and the records it is divided
/// among.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecordShare {
  /// Bytes of one record share.
  pub share: usize,
  /// Records held at once that the budget is divided among.
  pub records: usize,
}

/// The share of a `budget`-byte process budget one claim's record is sized
/// for, with `gpus` lanes (one CPU lane when `gpus` is 0) each proving
/// within `lane_workspace` bytes: every lane's workspace comes first, and
/// the rest is divided among [`EXECUTIONS_PER_GPU`] executing records per
/// GPU (one on a CPU host) plus one queued and one being proven per lane.
/// `ix shard` seeds with this share and `ix prove` admits against it, so
/// both derive the same `s` from the same inputs.
pub fn record_share(
  budget: usize,
  lane_workspace: usize,
  gpus: usize,
) -> RecordShare {
  let lanes = gpus.max(1);
  let executing = if gpus == 0 { 1 } else { EXECUTIONS_PER_GPU * gpus };
  let records = executing + 2 * lanes;
  let workspace = lane_workspace.saturating_mul(lanes);
  RecordShare { share: budget.saturating_sub(workspace) / records, records }
}

/// Seed count for the trace-shard prover: enough shards that a shard
/// owning an equal part of the environment's serialized bytes is predicted
/// ([`predicted_record_bytes`] at the current storage layout,
/// [`RECORD_STORAGE_FACTOR`], before a cut has a frontier) at the record
/// share `share` in bytes, the prediction admission charges. At the
/// reference share it cuts Mathlib into 28 shards: the reference's 78 at
/// the storage layout the slope was fitted on.
///
/// A claim's execution record is close to linear in the bytes its shard
/// owns, from Mathlib's ordinary shards (18.8 MB, 29.3 GiB) to Anthropic
/// FLT's single-constant outliers (58.5 MB, 89.5 GiB), so matching bytes
/// per shard reproduces the reference's record distribution. The static
/// score's per-block `size^1.5` term is deliberately left out: it dominates
/// environments with multi-megabyte proof bodies (93% of FLT's score) while
/// their measured records stay linear, and would seed them several times
/// too fine. Like [`static_seed_shards`] it is a seed, not a bound; the
/// record cap names any shard whose record exceeds its share, and atomic
/// blocks above the share are isolated by the balance-weight cap.
#[allow(clippy::cast_precision_loss, clippy::cast_possible_truncation)]
#[allow(clippy::cast_sign_loss)] // a positive ratio, rounded
pub fn gpu_seed_shards(profile: &BlockProfile, share: usize) -> usize {
  gpu_seed_shards_with_factor(profile, share, RECORD_STORAGE_FACTOR)
}

/// Like [`gpu_seed_shards`], using an explicit backend-calibrated
/// `storage_factor` (see [`record_storage_factor`]).
#[allow(clippy::cast_precision_loss, clippy::cast_possible_truncation)]
#[allow(clippy::cast_sign_loss)] // a positive ratio, rounded
pub fn gpu_seed_shards_with_factor(
  profile: &BlockProfile,
  share: usize,
  storage_factor: f64,
) -> usize {
  let predicted = predicted_record_bytes(static_env_bytes(profile) as u64, 0)
    as f64
    * storage_factor;
  let scaled = predicted / share.max(1) as f64;
  (scaled.round().max(1.0) as usize).min(profile.num_blocks().max(1))
}

/// Serialized bytes over every block: what the trace-shard seed scales
/// with, and the balance weight the static cut distributes.
pub fn static_env_bytes(profile: &BlockProfile) -> f64 {
  profile.blocks().iter().map(|b| f64::from(b.serialized_size)).sum()
}

/// Predicted owned-side cost of one block under the static model.
fn static_owned_weight(size: u32) -> f64 {
  let s = f64::from(size);
  STATIC_OWNED_PER_BYTE * s + STATIC_OWNED_SUPERLINEAR * s * s.sqrt()
}

/// Complexity- and logic-aware owned-side weight for block `b` in `profile`:
/// - Blocks outside Lean's logic (unsafe/partial/inert) are skipped by IxVM
///   and receive zero owned weight so they never skew rebalancing.
/// - Effective size incorporates `dag_nodes * 2` when DAG complexity exceeds
///   compact wire bytes.
/// - Reduction-heavy and multi-limb `Nat` reduction blocks receive a bounded
///   multiplier so heavy proof outliers are spread across separate shards.
fn static_block_owned_weight(profile: &BlockProfile, b: u32) -> f64 {
  if profile.is_outside_logic(b) {
    return 0.0;
  }
  let entry = profile.block(b);
  let sig = profile.cost_signals(b);
  let eff_size = entry.serialized_size.max(sig.dag_nodes.saturating_mul(2));
  let mut w = static_owned_weight(eff_size);
  if sig.has_reduce {
    if sig.max_nat_limbs >= 4 {
      let limbs = f64::from(sig.max_nat_limbs.min(64));
      w *= 1.0 + 0.5 * limbs;
    } else if sig.dag_nodes >= 16_384 {
      w *= 1.25;
    }
  }
  w
}

/// Whole-environment owned-side score used only to seed a shard count.
///
/// There is no frontier when the environment is viewed as one set, so this is
/// just the sum of [`static_block_owned_weight`] over blocks. Unlike raw `.ixe`
/// file bytes, it sees how bytes are packaged: the superlinear term
/// distinguishes a large reduction-heavy proof body from the same bytes spread
/// over many small declarations. The actual partition still includes frontier
/// cost and is always checked by the execution-time prover-RAM gate.
pub fn static_env_score(profile: &BlockProfile) -> f64 {
  (0..profile.num_blocks() as u32)
    .map(|b| static_block_owned_weight(profile, b))
    .sum()
}

/// Score/budget model for the profile-free shard-count seed.
///
/// This deliberately rounds to the nearest shard instead of always rounding
/// upward: it is a seed, not a safety boundary, and the prove/check execution
/// gate measures and splits every over-budget shard before a STARK starts.
/// Avoiding an unconditional upward bias matters most for small environments.
fn static_seed_shards_for_score(score: f64, ram_gib: u64) -> usize {
  let budget = ram_gib.max(1) as f64;
  let scaled = STATIC_SEED_REFERENCE_SHARDS
    * (score / STATIC_SEED_REFERENCE_SCORE).powf(STATIC_SEED_SCORE_EXPONENT)
    * (STATIC_SEED_REFERENCE_RAM_GIB / budget)
      .powf(STATIC_SEED_BUDGET_EXPONENT);
  scaled.round().max(1.0) as usize
}

/// Suggested static seed count for `profile` at a per-shard prover-RAM budget.
/// The result is capped at one shard per atomic block; finer partitioning could
/// only create empty shards and cannot make an oversized block splittable.
pub fn static_seed_shards(profile: &BlockProfile, ram_gib: u64) -> usize {
  static_seed_shards_for_score(static_env_score(profile), ram_gib)
    .min(profile.num_blocks().max(1))
}

/// Greedy global rebalance toward equal predicted per-shard cost under the
/// static model. Repeatedly moves the best block from the most expensive
/// shard to the cheapest until the hot/cold gap is within 1% of the mean
/// or no single move lowers the pair's max. Returns the move count.
///
/// Why a post-pass at all: recursive bisection enforces balance only per
/// cut (±ε), which compounds to ~1.6–1.9× max/min over log₂(N) levels of
/// proportional integer budget splits; and no vertex-weight balance can
/// see the frontier term, which depends on the cut itself. Measured on the
/// 8-shard Init harness this pass took realized FFT stddev 14.7% → 7.1%
/// and the max shard down 6% on top of the byte-balanced min-cut.
///
/// Move evaluation is exact under the model: moving `b` from `src` to
/// `dst` shifts its owned weight and updates both shards' frontiers —
/// producers of `b` may enter `dst`'s frontier or leave `src`'s (when `b`
/// was their only consumer there), and `b` itself may enter `src`'s
/// frontier (if consumers remain) or leave `dst`'s. Other shards are
/// unaffected: their view of `b` depends only on `b` being outside them.
pub fn rebalance_static(
  profile: &BlockProfile,
  shard_of: &mut [u32],
  num_shards: usize,
) -> usize {
  use rustc_hash::FxHashMap;
  let n = profile.num_blocks();
  if num_shards <= 1 || n == 0 {
    return 0;
  }
  let size = |b: u32| profile.block(b).serialized_size;
  let weights: Vec<f64> = (0..n as u32)
    .map(|b| static_block_owned_weight(profile, b))
    .collect();
  let (crow, ccol) = profile.consumers_csr();
  let consumers = |b: u32| &ccol[crow[b as usize]..crow[b as usize + 1]];

  let mut owned = vec![0.0f64; num_shards];
  let mut members: Vec<Vec<u32>> = vec![Vec::new(); num_shards];
  let mut claimable = vec![0usize; num_shards];
  let mut pos_in_shard = vec![0usize; n];
  for b in 0..n {
    let k = shard_of[b] as usize;
    owned[k] += weights[b];
    if !profile.is_outside_logic(b as u32) {
      claimable[k] += 1;
    }
    pos_in_shard[b] = members[k].len();
    members[k].push(b as u32);
  }
  // fcnt[k][p] = number of k-owned consumers of foreign producer p;
  // fbytes[k] = Σ size(p) over k's frontier (fcnt keys).
  let mut fcnt: Vec<FxHashMap<u32, u32>> =
    vec![FxHashMap::default(); num_shards];
  let mut fbytes = vec![0.0f64; num_shards];
  for c in 0..n as u32 {
    let kc = shard_of[c as usize];
    for &p in profile.producers(c) {
      if shard_of[p as usize] != kc {
        let e = fcnt[kc as usize].entry(p).or_insert(0);
        if *e == 0 {
          fbytes[kc as usize] += f64::from(size(p));
        }
        *e += 1;
      }
    }
  }

  let mut moves = 0usize;
  loop {
    let costs: Vec<f64> = (0..num_shards)
      .map(|k| owned[k] + STATIC_FRONTIER_PER_BYTE * fbytes[k])
      .collect();
    let hot =
      (0..num_shards).max_by(|&a, &b| costs[a].total_cmp(&costs[b])).unwrap();
    // Break exact ties on `cold` toward the shard furthest from `hot` so
    // initial cascades from shard 0 into empty shards fill from the far end
    // without blocking F52 DAG order.
    let cold = (0..num_shards)
      .min_by(|&a, &b| {
        costs[a]
          .total_cmp(&costs[b])
          .then_with(|| b.abs_diff(hot).cmp(&a.abs_diff(hot)))
      })
      .unwrap();
    let gap = costs[hot] - costs[cold];
    let mean = costs.iter().sum::<f64>() / num_shards as f64;
    if gap <= 0.01 * mean {
      break;
    }

    // Evaluate best F52 DAG-legal move `src -> dst` given precomputed
    // `(b, lo, hi)` legal target intervals for movable blocks in `src`:
    //   - `lo <= dst <= hi` preserves F52 DAG order in O(1)
    //   - `src` keeps at least 1 block and at least 1 claimable block
    // Lexicographically minimizes (new max(src', dst'), total cost increase, b).
    let legal_bounds_for_src = |src: usize| -> Vec<(u32, u32, u32)> {
      if members[src].len() <= 1 {
        return Vec::new();
      }
      let max_shard = (num_shards - 1) as u32;
      let mut out = Vec::with_capacity(members[src].len());
      for &b in &members[src] {
        if !profile.is_outside_logic(b) && claimable[src] <= 1 {
          continue;
        }
        let mut lo = 0u32;
        for &p in profile.producers(b) {
          if p != b {
            lo = lo.max(shard_of[p as usize]);
          }
        }
        let mut hi = max_shard;
        for &c in consumers(b) {
          if c != b {
            hi = hi.min(shard_of[c as usize]);
          }
        }
        if lo <= hi && !(lo == src as u32 && hi == src as u32) {
          out.push((b, lo, hi));
        }
      }
      out
    };

    let best_legal_move_with =
      |src: usize,
       dst: usize,
       bounds: &[(u32, u32, u32)]|
       -> Option<(u32, f64, f64)> {
        if src == dst || members[src].len() <= 1 || bounds.is_empty() {
          return None;
        }
        // Preserve isolated mega-declaration singletons: never bundle neighbors
        // into a dedicated mega-decl shard.
        if members[dst].len() == 1
          && profile
            .is_mega_isolated(members[dst][0], DEFAULT_TARGET_TRACE_CELLS)
        {
          return None;
        }
        let pair_gap = costs[src] - costs[dst];
        if pair_gap <= 0.0 {
          return None;
        }
        let dst_u32 = dst as u32;
        let src_u32 = src as u32;
        let mut best: Option<(u32, f64, f64)> = None;
        for &(b, lo, hi) in bounds {
          if dst_u32 < lo || dst_u32 > hi {
            continue;
          }
          let w = weights[b as usize];
          if w > pair_gap {
            continue; // moving it would overshoot the pair gap
          }
          // Δcost(src): lose w(b); b's producers leave the frontier when b was
          // their only src consumer; b enters it if src still consumes it.
          let mut df_src = 0.0f64;
          for &p in profile.producers(b) {
            if shard_of[p as usize] != src_u32
              && fcnt[src].get(&p) == Some(&1)
            {
              df_src -= f64::from(size(p));
            }
          }
          if consumers(b)
            .iter()
            .any(|&c| c != b && shard_of[c as usize] == src_u32)
          {
            df_src += f64::from(size(b));
          }
          // Δcost(dst): gain w(b); b leaves dst's frontier if present; b's
          // foreign producers enter it if not already there.
          let mut df_dst = 0.0f64;
          if fcnt[dst].contains_key(&b) {
            df_dst -= f64::from(size(b));
          }
          for &p in profile.producers(b) {
            if shard_of[p as usize] != dst_u32 && !fcnt[dst].contains_key(&p) {
              df_dst += f64::from(size(p));
            }
          }
          let ds = -w + STATIC_FRONTIER_PER_BYTE * df_src;
          let dd = w + STATIC_FRONTIER_PER_BYTE * df_dst;
          let new_max = (costs[src] + ds).max(costs[dst] + dd);
          if new_max >= costs[src] {
            continue;
          }
          let key = (new_max, ds + dd);
          if best.is_none_or(|(best_b, k0, k1)| {
            key.0 < k0
              || (key.0 == k0 && (key.1 < k1 || (key.1 == k1 && b < best_b)))
          }) {
            best = Some((b, key.0, key.1));
          }
        }
        best
      };

    // First try direct `(hot, cold)`. If F52 DAG dependencies block moving from
    // `hot` straight to `cold`, scan all other shards `dst != hot` in ascending
    // cost order (`costs[hot] - costs[dst] > 1% mean`) using precomputed O(1)
    // F52 bounds so `hot` can shed load to any legal cool target. If `hot` has
    // no legal load-shedding move at all, pull load into `cold` from warmer
    // shards (starting with adjacent neighbors, then up to 32 warmest legal
    // donors) without raising `costs[hot]`.
    let hot_bounds = legal_bounds_for_src(hot);
    let mut chosen: Option<(usize, usize, u32)> =
      best_legal_move_with(hot, cold, &hot_bounds).map(|(b, _, _)| (hot, cold, b));
    if chosen.is_none() && !hot_bounds.is_empty() {
      let mut targets: Vec<usize> = (0..num_shards)
        .filter(|&dst| {
          dst != hot && dst != cold && costs[hot] - costs[dst] > 0.01 * mean
        })
        .collect();
      targets.sort_by(|&a, &b| costs[a].total_cmp(&costs[b]).then(a.cmp(&b)));
      for dst in targets {
        if let Some((b, _, _)) = best_legal_move_with(hot, dst, &hot_bounds) {
          chosen = Some((hot, dst, b));
          break;
        }
      }
    }
    if chosen.is_none() {
      let mut cold_srcs: Vec<usize> = (0..num_shards)
        .filter(|&src| {
          src != cold && src != hot && costs[src] - costs[cold] > 0.01 * mean
        })
        .collect();
      // Prefer adjacent donors first (lowest frontier churn), then warmest donors.
      cold_srcs.sort_by(|&a, &b| {
        let a_adj = a.abs_diff(cold) == 1;
        let b_adj = b.abs_diff(cold) == 1;
        b_adj
          .cmp(&a_adj)
          .then_with(|| costs[b].total_cmp(&costs[a]))
          .then(a.cmp(&b))
      });
      for src in cold_srcs.into_iter().take(32) {
        let src_bounds = legal_bounds_for_src(src);
        if let Some((b, new_max, _)) =
          best_legal_move_with(src, cold, &src_bounds)
          && new_max <= costs[hot]
        {
          chosen = Some((src, cold, b));
          break;
        }
      }
    }
    let Some((src, dst, b)) = chosen else { break };
    // Apply: owned weights, shard membership, then frontier bookkeeping for
    // src and dst.
    shard_of[b as usize] = dst as u32;
    let idx = pos_in_shard[b as usize];
    members[src].swap_remove(idx);
    if let Some(&moved) = members[src].get(idx) {
      pos_in_shard[moved as usize] = idx;
    }
    pos_in_shard[b as usize] = members[dst].len();
    members[dst].push(b);
    let wb = weights[b as usize];
    owned[src] -= wb;
    owned[dst] += wb;
    if !profile.is_outside_logic(b) {
      claimable[src] = claimable[src].saturating_sub(1);
      claimable[dst] += 1;
    }
    for &p in profile.producers(b) {
      if shard_of[p as usize] != src as u32
        && let Some(e) = fcnt[src].get_mut(&p)
      {
        *e -= 1;
        if *e == 0 {
          fcnt[src].remove(&p);
          fbytes[src] -= f64::from(size(p));
        }
      }
      if shard_of[p as usize] != dst as u32 {
        let e = fcnt[dst].entry(p).or_insert(0);
        if *e == 0 {
          fbytes[dst] += f64::from(size(p));
        }
        *e += 1;
      }
    }
    let src_consumers = consumers(b)
      .iter()
      .filter(|&&c| c != b && shard_of[c as usize] == src as u32)
      .count() as u32;
    if src_consumers > 0 {
      let e = fcnt[src].entry(b).or_insert(0);
      if *e == 0 {
        fbytes[src] += f64::from(size(b));
      }
      *e = src_consumers;
    }
    if fcnt[dst].remove(&b).is_some() {
      fbytes[dst] -= f64::from(size(b));
    }
    moves += 1;
  }
  moves
}

/// Predicted per-shard costs under the static model for a given assignment
/// (fresh recomputation — used for reports and tests).
pub fn static_predicted_costs(
  profile: &BlockProfile,
  shard_of: &[u32],
  num_shards: usize,
) -> Vec<f64> {
  use rustc_hash::FxHashMap;
  let mut owned = vec![0.0f64; num_shards];
  let mut fr: Vec<FxHashMap<u32, ()>> = vec![FxHashMap::default(); num_shards];
  for b in 0..profile.num_blocks() as u32 {
    let k = shard_of[b as usize] as usize;
    owned[k] += static_block_owned_weight(profile, b);
    for &p in profile.producers(b) {
      if shard_of[p as usize] != k as u32 {
        fr[k].insert(p, ());
      }
    }
  }
  (0..num_shards)
    .map(|k| {
      let fb: f64 = fr[k]
        .keys()
        .map(|&p| f64::from(profile.block(p).serialized_size))
        .sum();
      owned[k] + STATIC_FRONTIER_PER_BYTE * fb
    })
    .collect()
}

/// Partition a STATIC block profile (reference graph + sizes, no kernel
/// run — see `ix shard graph` / the FFI static-profile builder) into
/// `num_shards` shards: byte-balanced min-cut over the walk-edge nets,
/// then the [`rebalance_static`] post-pass toward equal predicted cost.
/// Writes the same `.ixes` manifest as [`shard_esp`]. This is the
/// `ix shard <env.ixe>` (no `--profile`) strategy; measured against the
/// profiled strategy it cut mean shard FFT ~30% and the max shard
/// 44–51% on the Init(8)/Std(24) harnesses.
pub fn shard_static(
  profile: &BlockProfile,
  num_shards: usize,
  balance: f64,
  out_path: Option<&str>,
) -> Result<String, String> {
  let t0 = Instant::now();
  let h = Hypergraph::from_profile(profile);
  let t_graph = t0.elapsed();
  let t1 = Instant::now();
  let (mut shard_of, mut tree) = h.partition_with_tree(num_shards, balance);
  let t_part = t1.elapsed();
  let t2 = Instant::now();
  let moves = if profile.has_empirical_ops() {
    0
  } else {
    rebalance_static(profile, &mut shard_of, num_shards)
  };
  let final_shards =
    merge_outside_logic_only_shards(profile, &mut shard_of, &mut tree, num_shards);
  eprintln!(
    "[shard_static] hypergraph {t_graph:.1?}, partition {t_part:.1?}, rebalance {:.1?} ({moves} moves)",
    t2.elapsed()
  );
  let mut manifest =
    ShardManifest::build(profile, &shard_of, final_shards).with_tree(tree);
  seal_and_write(&mut manifest, out_path)?;
  let costs = static_predicted_costs(profile, &shard_of, num_shards);
  let (mut lo, mut hi, mut sum) = (f64::INFINITY, 0.0f64, 0.0f64);
  for &c in &costs {
    lo = lo.min(c);
    hi = hi.max(c);
    sum += c;
  }
  Ok(format!(
    "blocks={} static_edges={} nets={}\n{}\nrebalance moves={}  predicted FFT/shard mean={:.3e} min={:.3e} max={:.3e} spread={:.2}x",
    profile.num_blocks(),
    profile.num_edges(),
    h.num_nets(),
    manifest.summary(),
    moves,
    sum / num_shards as f64,
    lo,
    hi,
    hi / lo.max(1.0),
  ))
}

/// Seal every shard's assumption root (the canonical merkle root over
/// its foreign blocks).
fn seal_assumption_roots(manifest: &mut ShardManifest) {
  for shard in &mut manifest.shards {
    shard.assumption_root =
      crate::merkle::merkle_root_canonical(&shard.foreign_blocks);
  }
}

/// Seal every shard's assumption root (the canonical merkle root over
/// its foreign blocks) and write the manifest when a path is given.
/// Shared tail of every manifest-producing entry point.
fn seal_and_write(
  manifest: &mut ShardManifest,
  out_path: Option<&str>,
) -> Result<(), String> {
  seal_assumption_roots(manifest);
  if let Some(op) = out_path {
    std::fs::write(op, manifest.to_bytes())
      .map_err(|e| format!("write {op}: {e}"))?;
  }
  Ok(())
}

/// Env-var selecting the default claim ordering policy for `ix shard`
/// (`"smallest-first"` default, or `"bisection"` for legacy bisection order).
pub const SHARD_ORDER_ENV: &str = "IX_SHARD_ORDER";

/// Env-var overriding the auto-seeded shard count when `--shards` is not passed
/// explicitly to `ix shard`.
pub const TARGET_SHARDS_ENV: &str = "IX_TARGET_SHARDS";

/// Ordering policy for shard IDs in a [`ShardManifest`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ShardOrder {
  /// Preserve the recursive bisection leaf order (legacy default).
  #[default]
  Bisection,
  /// Orient the aggregation tree bottom-up so the lightest subtree is always
  /// placed left, guaranteeing that shard `0` is the globally lightest claim
  /// (so GPU proving starts as early as possible) while preserving the exact
  /// min-cut tree topology and join assumption-discharge boundaries.
  SmallestFirst,
}

impl ShardOrder {
  /// Parse [`SHARD_ORDER_ENV`]: unset or empty defaults to
  /// [`ShardOrder::SmallestFirst`] so Claim 0 is the globally lightest claim;
  /// `"bisection"` / `"legacy"` selects [`ShardOrder::Bisection`].
  pub fn parse(raw: Option<&str>) -> Result<Self, String> {
    match raw.map(str::trim).filter(|s| !s.is_empty()) {
      None => Ok(Self::SmallestFirst),
      Some(value)
        if value.eq_ignore_ascii_case("smallest-first")
          || value.eq_ignore_ascii_case("smallest_first")
          || value.eq_ignore_ascii_case("smallest") =>
      {
        Ok(Self::SmallestFirst)
      },
      Some(value)
        if value.eq_ignore_ascii_case("bisection")
          || value.eq_ignore_ascii_case("legacy") =>
      {
        Ok(Self::Bisection)
      },
      Some(other) => Err(format!(
        "invalid {SHARD_ORDER_ENV} value {other:?}; expected 'smallest-first' or 'bisection'"
      )),
    }
  }
}

/// Active [`SHARD_ORDER_ENV`] policy from the process environment (defaults to
/// [`ShardOrder::SmallestFirst`]).
pub fn shard_order_from_env() -> Result<ShardOrder, String> {
  match std::env::var(SHARD_ORDER_ENV) {
    Ok(value) => ShardOrder::parse(Some(&value)),
    Err(std::env::VarError::NotPresent) => ShardOrder::parse(None),
    Err(e) => Err(format!("{SHARD_ORDER_ENV}: {e}")),
  }
}

/// Parse an optional [`TARGET_SHARDS_ENV`] string as a positive shard count.
pub fn parse_target_shards(raw: Option<&str>) -> Result<Option<usize>, String> {
  match raw.map(str::trim).filter(|s| !s.is_empty()) {
    None => Ok(None),
    Some(value) => value
      .parse::<usize>()
      .ok()
      .filter(|&n| n > 0)
      .map(Some)
      .ok_or_else(|| {
        format!(
          "invalid {TARGET_SHARDS_ENV} value {value:?}; expected a positive integer"
        )
      }),
  }
}

/// Optional target shard count from [`TARGET_SHARDS_ENV`].
pub fn target_shards_from_env() -> Result<Option<usize>, String> {
  match std::env::var(TARGET_SHARDS_ENV) {
    Ok(value) => parse_target_shards(Some(&value)),
    Err(std::env::VarError::NotPresent) => Ok(None),
    Err(e) => Err(format!("{TARGET_SHARDS_ENV}: {e}")),
  }
}

/// Configuration for static claim partitioning and claim ordering.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ShardPlanConfig {
  /// Explicit target shard count. When `Some(n)`, partitions into `n.max(1)`
  /// shards (capped at `profile.num_blocks().max(1)`).
  pub target_shards: Option<usize>,
  /// Target maximum owned serialized bytes per shard when `target_shards` is
  /// `None`. Resolves to `ceil(env_bytes / max_owned_bytes_per_shard)`.
  pub max_owned_bytes_per_shard: Option<u64>,
  /// Target maximum predicted record bytes per shard (after
  /// `storage_factor`) when `target_shards` and
  /// `max_owned_bytes_per_shard` are `None` — uses
  /// [`gpu_seed_shards_with_factor`].
  pub max_record_bytes_per_shard: Option<u64>,
  /// Execution-record storage factor for the target IxVM backend (defaults to
  /// [`RECORD_STORAGE_FACTOR`]; use [`record_storage_factor`] for `--ixvm-a`).
  pub storage_factor: f64,
  /// Recursive-bisection balance tolerance `epsilon` (default `0.05`).
  pub balance: f64,
  /// Whether to run the [`rebalance_static`] post-pass (default `true`).
  pub rebalance: bool,
  /// Claim ID ordering policy (default [`ShardOrder::Bisection`]).
  pub order: ShardOrder,
}

impl Default for ShardPlanConfig {
  fn default() -> Self {
    Self {
      target_shards: None,
      max_owned_bytes_per_shard: None,
      max_record_bytes_per_shard: None,
      storage_factor: RECORD_STORAGE_FACTOR,
      balance: 0.05,
      rebalance: true,
      order: ShardOrder::Bisection,
    }
  }
}

impl ShardPlanConfig {
  /// Partition into an explicit shard count.
  #[must_use]
  pub fn with_target_shards(num_shards: usize) -> Self {
    Self { target_shards: Some(num_shards.max(1)), ..Self::default() }
  }

  /// Partition so each shard averages at most `max_owned_bytes` of owned
  /// serialized declarations.
  #[must_use]
  pub fn with_max_owned_bytes(max_owned_bytes: u64) -> Self {
    Self {
      max_owned_bytes_per_shard: Some(max_owned_bytes.max(1)),
      ..Self::default()
    }
  }

  /// Partition so each shard is seeded for at most `max_record_bytes` of
  /// predicted execution record bytes under [`gpu_seed_shards`].
  #[must_use]
  pub fn with_max_record_bytes(max_record_bytes: u64) -> Self {
    Self {
      max_record_bytes_per_shard: Some(max_record_bytes.max(1)),
      ..Self::default()
    }
  }

  /// Set the recursive-bisection balance tolerance `epsilon`.
  #[must_use]
  pub fn with_balance(mut self, balance: f64) -> Self {
    self.balance = balance;
    self
  }

  /// Enable or disable the [`rebalance_static`] post-pass.
  #[must_use]
  pub fn with_rebalance(mut self, rebalance: bool) -> Self {
    self.rebalance = rebalance;
    self
  }

  /// Set the shard ID ordering policy.
  #[must_use]
  pub fn with_order(mut self, order: ShardOrder) -> Self {
    self.order = order;
    self
  }

  /// Select the backend-calibrated execution-record storage factor
  /// (`--ixvm-a` vs compiled `IxVM-C`).
  #[must_use]
  pub fn with_ixvm_a(mut self, ixvm_a: bool) -> Self {
    self.storage_factor = record_storage_factor(ixvm_a);
    self
  }

  /// Resolve the concrete shard count for `profile`, bounded to
  /// `1..=profile.num_blocks().max(1)`.
  #[must_use]
  pub fn resolve_num_shards(&self, profile: &BlockProfile) -> usize {
    let max_shards = profile.num_blocks().max(1);
    let raw = if let Some(n) = self.target_shards {
      n.max(1)
    } else if let Some(max_owned) = self.max_owned_bytes_per_shard {
      let env_bytes = static_env_bytes(profile);
      (env_bytes / max_owned.max(1) as f64).ceil().max(1.0) as usize
    } else if let Some(max_record) = self.max_record_bytes_per_shard {
      let share = usize::try_from(max_record.max(1)).unwrap_or(usize::MAX);
      gpu_seed_shards_with_factor(profile, share, self.storage_factor)
    } else {
      1
    };
    raw.min(max_shards)
  }
}

/// Recursive helper for [`ShardManifest::order_smallest_first`]: orients every
/// internal node bottom-up while strictly preserving the F52 unidirectional
/// DAG discharge invariant (`r` may depend on `l`, NEVER `l` on `r`).
///
/// Swaps `(l, r)` ONLY when:
/// - `l` depends on `r` and `r` does not depend on `l` (repairing F52), OR
/// - neither subtree depends on the other (independent subtrees) and `r` has
///   the lighter `(min_leaf_key, subtree_work_sum)`.
#[allow(clippy::type_complexity)]
fn orient_smallest_first_dag(
  node: &mut AggNode,
  key_of: &impl Fn(u32) -> (u8, u64, u64, u64, u32),
  owned_of: &impl Fn(u32) -> FxHashSet<Address>,
  foreign_of: &impl Fn(u32) -> FxHashSet<Address>,
) -> (FxHashSet<Address>, FxHashSet<Address>, (u8, u64, u64, u64, u32), u128) {
  match node {
    AggNode::Leaf(id) => {
      let key = key_of(*id);
      (owned_of(*id), foreign_of(*id), key, u128::from(key.1))
    },
    AggNode::Internal(l, r) => {
      let (mut l_owned, mut l_foreign, l_min, l_sum) =
        orient_smallest_first_dag(l, key_of, owned_of, foreign_of);
      let (r_owned, r_foreign, r_min, r_sum) =
        orient_smallest_first_dag(r, key_of, owned_of, foreign_of);
      let r_dep_l = r_foreign.iter().any(|b| l_owned.contains(b));
      let l_dep_r = l_foreign.iter().any(|b| r_owned.contains(b));
      let should_swap = if l_dep_r && !r_dep_l {
        true
      } else if !r_dep_l && !l_dep_r {
        (r_min, r_sum) < (l_min, l_sum)
      } else {
        false
      };
      if should_swap {
        core::mem::swap(l, r);
      }
      l_owned.extend(r_owned);
      l_foreign.extend(r_foreign);
      l_foreign.retain(|b| !l_owned.contains(b));
      (l_owned, l_foreign, l_min.min(r_min), l_sum.saturating_add(r_sum))
    },
  }
}

/// Offline cost and Channel-8 cross-claim boundary cut metrics for a
/// [`ShardManifest`] evaluated against its [`BlockProfile`].
#[derive(Clone, Debug, PartialEq)]
pub struct PartitionMetrics {
  /// Total shard entries in the manifest (`manifest.shards.len()`).
  pub num_shards: usize,
  /// Shards containing at least one block.
  pub nonempty_shards: usize,
  /// Total blocks in the profile.
  pub total_blocks: usize,
  /// Total constants across all blocks in the profile.
  pub total_consts: u64,
  /// Total serialized bytes owned across all shards.
  pub total_own_bytes: u64,
  /// Claim-0 owned serialized bytes.
  pub claim0_own_bytes: u64,
  /// Claim-0 cross-shard assumed bytes (Channel-8 frontier).
  pub claim0_cross_bytes: u64,
  /// Claim-0 predicted execution record bytes (`predicted_record_bytes`).
  pub claim0_predicted_record_bytes: u64,
  /// Claim-0 share of summed predicted record bytes across all shards.
  pub claim0_record_share: f64,
  /// Minimum non-empty shard predicted record bytes.
  pub min_predicted_record_bytes: u64,
  /// Mean non-empty shard predicted record bytes.
  pub mean_predicted_record_bytes: f64,
  /// Maximum shard predicted record bytes.
  pub max_predicted_record_bytes: u64,
  /// Ratio `max / min` of predicted record bytes across non-empty shards.
  pub record_spread: f64,
  /// Sum of `shard.foreign_blocks.len()` across all shards (Channel-8 assumed
  /// block copies across claim boundaries).
  pub total_assumed_block_copies: u64,
  /// Sum of `const_count` over every shard's `foreign_blocks` (Channel-8
  /// assumed constant copies across claim boundaries).
  pub total_assumed_const_copies: u64,
  /// Sum of `shard.cross_ingress` across all shards (duplicated assumed
  /// serialized bytes across claims).
  pub total_cross_ingress_bytes: u64,
  /// Distinct blocks appearing in at least one shard's `foreign_blocks`.
  pub distinct_boundary_blocks: usize,
  /// Distinct constants in `distinct_boundary_blocks`.
  pub distinct_boundary_consts: u64,
  /// Distinct serialized bytes of `distinct_boundary_blocks`.
  pub distinct_boundary_bytes: u64,
  /// Cross-claim assumed byte overhead ratio:
  /// `total_cross_ingress_bytes / total_own_bytes`.
  pub cross_byte_overhead_ratio: f64,
  /// Cross-claim assumed constant duplication ratio:
  /// `total_assumed_const_copies / total_consts`.
  pub cross_const_duplication_ratio: f64,
  /// Mean number of foreign shards assuming each boundary block
  /// (`total_assumed_block_copies / distinct_boundary_blocks`).
  pub mean_boundary_replication: f64,
  /// Maximum assumed blocks on any single claim.
  pub max_shard_assumed_blocks: usize,
  /// Maximum assumed constants on any single claim.
  pub max_shard_assumed_consts: u64,
  /// Maximum assumed serialized bytes on any single claim.
  pub max_shard_cross_bytes: u64,
  /// Number of internal binary joins in the aggregation tree.
  pub agg_join_count: usize,
  /// Sum of `|assumed(left)| + |assumed(right)|` across all binary joins in
  /// the aggregation tree (join assumption-merge input volume in blocks).
  pub agg_join_assumed_block_inputs: u64,
  /// Sum of assumed serialized bytes across all binary join inputs.
  pub agg_join_assumed_byte_inputs: u64,
  /// Sum of assumed blocks discharged at internal joins.
  pub agg_join_discharged_blocks: u64,
  /// Static predicted FFT cost spread (`max / min`) across non-empty shards.
  pub static_cost_spread: f64,
}

/// Monotone F52-preserving post-pass ensuring ZERO shards own exclusively
/// outside-logic (unsafe/partial/inert) blocks whenever `profile` contains at
/// least one claimable block. Merges any outside-logic-only shard into its
/// lighter adjacent claimable neighbor in left-to-right `tree` leaf order
/// (a monotone bucket collapse, mathematically guaranteed to introduce `0` F52
/// backward edges), contracts `tree`, and densely renumbers surviving shards.
fn merge_outside_logic_only_shards(
  profile: &BlockProfile,
  shard_of: &mut [u32],
  tree: &mut AggNode,
  num_shards: usize,
) -> usize {
  let n = profile.num_blocks();
  if num_shards <= 1 || n == 0 {
    return num_shards;
  }
  let mut total_blocks = vec![0usize; num_shards];
  let mut claimable = vec![0usize; num_shards];
  let mut own_bytes = vec![0u64; num_shards];
  for b in 0..n {
    let s = shard_of[b] as usize;
    if s < num_shards {
      total_blocks[s] += 1;
      own_bytes[s] =
        own_bytes[s].saturating_add(u64::from(profile.block(b as u32).serialized_size));
      if !profile.is_outside_logic(b as u32) {
        claimable[s] += 1;
      }
    }
  }
  let has_any_claimable = claimable.iter().any(|&c| c > 0);
  let has_unsafe_only =
    (0..num_shards).any(|s| total_blocks[s] > 0 && claimable[s] == 0);
  if !has_any_claimable || !has_unsafe_only {
    return num_shards;
  }

  let mut leaves = Vec::with_capacity(num_shards);
  tree.collect_leaves(&mut leaves);
  if leaves.len() != num_shards {
    leaves = (0..num_shards as u32).collect();
  }
  let mut merge_into: Vec<u32> = (0..num_shards as u32).collect();
  for (pos, &sid) in leaves.iter().enumerate() {
    let s = sid as usize;
    if total_blocks[s] == 0 || claimable[s] > 0 {
      continue;
    }
    let left = (0..pos).rev().find_map(|p| {
      let id = leaves[p] as usize;
      (claimable[id] > 0).then_some(leaves[p])
    });
    let right = ((pos + 1)..leaves.len()).find_map(|p| {
      let id = leaves[p] as usize;
      (claimable[id] > 0).then_some(leaves[p])
    });
    let target = match (left, right) {
      (Some(l), Some(r)) => {
        if own_bytes[l as usize] <= own_bytes[r as usize] { l } else { r }
      },
      (Some(l), None) => l,
      (None, Some(r)) => r,
      (None, None) => sid,
    };
    merge_into[s] = target;
    if target != sid {
      own_bytes[target as usize] =
        own_bytes[target as usize].saturating_add(own_bytes[s]);
    }
  }

  // Build dense renumbering over surviving (claimable or empty-if-kept) leaves.
  let mut new_id_of = vec![None::<u32>; num_shards];
  let mut next_id = 0u32;
  for &sid in &leaves {
    let s = sid as usize;
    if merge_into[s] == sid && total_blocks[s] > 0 {
      new_id_of[s] = Some(next_id);
      next_id += 1;
    }
  }
  if next_id == 0 {
    return num_shards;
  }
  for s in shard_of.iter_mut() {
    let mapped = merge_into[*s as usize] as usize;
    *s = new_id_of[mapped].expect("merge target is retained");
  }
  if let Some(contracted) =
    tree.filter_map_leaves(&|id| new_id_of.get(id as usize).copied().flatten())
  {
    *tree = contracted;
  }
  next_id as usize
}

/// Partition `profile` according to `config`, optionally overlaying empirical
/// `.ixprof` v2 telemetry, sealing assumption roots, guaranteeing zero
/// outside-logic-only shards, and applying [`ShardPlanConfig::order`].
#[must_use]
pub fn build_manifest_with_ixprof(
  profile: &BlockProfile,
  empirical_ixprof: Option<&BlockProfile>,
  config: &ShardPlanConfig,
) -> (ShardManifest, usize) {
  let overlaid;
  let active = if let Some(emp) = empirical_ixprof {
    let mut p = profile.clone();
    p.overlay_ixprof(emp);
    overlaid = p;
    &overlaid
  } else {
    profile
  };
  let num_shards = config.resolve_num_shards(active);
  let h = Hypergraph::from_profile(active);
  let (mut shard_of, mut tree) =
    h.partition_with_tree(num_shards, config.balance);
  let moves = if config.rebalance && !active.has_empirical_ops() {
    rebalance_static(active, &mut shard_of, num_shards)
  } else {
    0
  };
  let final_shards =
    merge_outside_logic_only_shards(active, &mut shard_of, &mut tree, num_shards);
  let mut manifest =
    ShardManifest::build(active, &shard_of, final_shards).with_tree(tree);
  seal_assumption_roots(&mut manifest);
  if config.order == ShardOrder::SmallestFirst {
    manifest.order_smallest_first();
  }
  (manifest, moves)
}

/// Partition `profile` according to `config`, sealing assumption roots and
/// applying [`ShardPlanConfig::order`]. Returns the sealed [`ShardManifest`]
/// and the number of [`rebalance_static`] moves performed.
#[must_use]
pub fn build_static_manifest(
  profile: &BlockProfile,
  config: &ShardPlanConfig,
) -> (ShardManifest, usize) {
  build_manifest_with_ixprof(profile, None, config)
}

/// Configurable version of [`shard_static`]: resolves the shard count from
/// `config` (explicit count or owned/record size threshold), optionally runs
/// [`rebalance_static`], applies [`ShardPlanConfig::order`], seals assumption
/// roots, writes `out_path` if given, and returns the manifest plus a summary
/// report including Claim-0 and Channel-8 cut overhead metrics.
pub fn shard_static_with_config(
  profile: &BlockProfile,
  config: &ShardPlanConfig,
  out_path: Option<&str>,
) -> Result<(ShardManifest, String), String> {
  let t0 = Instant::now();
  let (manifest, moves) = build_static_manifest(profile, config);
  let elapsed = t0.elapsed();
  if let Some(op) = out_path {
    std::fs::write(op, manifest.to_bytes())
      .map_err(|e| format!("write {op}: {e}"))?;
  }
  let m = measure_partition_overhead(profile, &manifest);
  let report = format!(
    "blocks={} consts={} static_edges={} elapsed={elapsed:.1?} order={:?}\n{}\n\
     rebalance moves={}  claim0: own={:.2} MB cross={:.2} MB pred_rec={:.2} GiB ({:.1}% of total)  \
     spread={:.2}x (fft={:.2}x)\n\
     channel8: assumed_blocks={} assumed_consts={} ({:.1}% dup) distinct_boundary={} ({:.2} MB) \
     cross_bytes={:.2} MB ({:.1}% of own) joins={} join_in_blocks={}",
    m.total_blocks,
    m.total_consts,
    profile.num_edges(),
    config.order,
    manifest.summary(),
    moves,
    m.claim0_own_bytes as f64 / 1e6,
    m.claim0_cross_bytes as f64 / 1e6,
    m.claim0_predicted_record_bytes as f64 / (1u64 << 30) as f64,
    m.claim0_record_share * 100.0,
    m.record_spread,
    m.static_cost_spread,
    m.total_assumed_block_copies,
    m.total_assumed_const_copies,
    m.cross_const_duplication_ratio * 100.0,
    m.distinct_boundary_blocks,
    m.distinct_boundary_bytes as f64 / 1e6,
    m.total_cross_ingress_bytes as f64 / 1e6,
    m.cross_byte_overhead_ratio * 100.0,
    m.agg_join_count,
    m.agg_join_assumed_block_inputs,
  );
  Ok((manifest, report))
}

#[derive(Default)]
struct JoinSimStats {
  join_count: usize,
  assumed_block_inputs: u64,
  assumed_byte_inputs: u64,
  discharged_blocks: u64,
}

fn simulate_agg_joins(
  node: &AggNode,
  leaf_sets: &FxHashMap<u32, (FxHashSet<u32>, FxHashSet<u32>)>,
  profile: &BlockProfile,
  stats: &mut JoinSimStats,
) -> (FxHashSet<u32>, FxHashSet<u32>) {
  match node {
    AggNode::Leaf(id) => leaf_sets.get(id).cloned().unwrap_or_default(),
    AggNode::Internal(l, r) => {
      let (mut l_proven, l_assumed) =
        simulate_agg_joins(l, leaf_sets, profile, stats);
      let (r_proven, r_assumed) =
        simulate_agg_joins(r, leaf_sets, profile, stats);
      stats.join_count += 1;
      stats.assumed_block_inputs = stats
        .assumed_block_inputs
        .saturating_add((l_assumed.len() + r_assumed.len()) as u64);
      let l_bytes: u64 = l_assumed
        .iter()
        .map(|&b| u64::from(profile.block(b).serialized_size))
        .sum();
      let r_bytes: u64 = r_assumed
        .iter()
        .map(|&b| u64::from(profile.block(b).serialized_size))
        .sum();
      stats.assumed_byte_inputs =
        stats.assumed_byte_inputs.saturating_add(l_bytes + r_bytes);
      // F52 unidirectional DAG discharge: left assumptions are preserved
      // (`AL ⊆ Aout`); only right-only assumptions owned by left are discharged.
      let discharged_r = r_assumed
        .iter()
        .filter(|b| !l_assumed.contains(b) && l_proven.contains(b))
        .count() as u64;
      stats.discharged_blocks =
        stats.discharged_blocks.saturating_add(discharged_r);
      let mut parent_assumed = l_assumed;
      for b in r_assumed {
        if !l_proven.contains(&b) {
          parent_assumed.insert(b);
        }
      }
      l_proven.extend(r_proven);
      (l_proven, parent_assumed)
    },
  }
}

/// Count cross-shard dependency edges (`p ∈ profile.producers(c)`) that violate
/// F52 unidirectional DAG-ordered discharge (`leaf_pos(shard(p)) > leaf_pos(shard(c))`
/// in the aggregation tree's left-to-right leaf order). Returns `0` iff every
/// `AggNode::Internal(l, r)` has zero edges from `l` to `r` (`AL ∩ SR = ∅`).
#[must_use]
pub fn count_f52_backward_edges(
  profile: &BlockProfile,
  manifest: &ShardManifest,
) -> usize {
  let mut leaf_order = Vec::with_capacity(manifest.shards.len());
  if let Some(tree) = &manifest.tree {
    tree.collect_leaves(&mut leaf_order);
  } else {
    leaf_order.extend(manifest.shards.iter().map(|s| s.id));
  }
  let pos_of_shard: FxHashMap<u32, usize> =
    leaf_order.iter().enumerate().map(|(pos, &id)| (id, pos)).collect();
  let mut block_pos: FxHashMap<&Address, usize> = FxHashMap::default();
  for sh in &manifest.shards {
    if let Some(&pos) = pos_of_shard.get(&sh.id) {
      for addr in &sh.blocks {
        block_pos.insert(addr, pos);
      }
    }
  }
  let mut back = 0usize;
  for c in 0..profile.num_blocks() as u32 {
    let Some(&c_pos) = block_pos.get(&profile.block(c).addr) else {
      continue;
    };
    for &p in profile.producers(c) {
      let Some(&p_pos) = block_pos.get(&profile.block(p).addr) else {
        continue;
      };
      if p_pos > c_pos {
        back += 1;
      }
    }
  }
  back
}

/// Count intra-shard dependency edges (`p ∈ profile.producers(c)` within the
/// same shard) where `p` appears AFTER `c` in `shard.blocks`. Returns `0` iff
/// every shard's `blocks` vector is in topological order (so contiguous prefix/
/// suffix splits such as `Ix.Shard.Check.cutBlocks` preserve F52 DAG order).
#[must_use]
pub fn count_intra_shard_backward_edges(
  profile: &BlockProfile,
  manifest: &ShardManifest,
) -> usize {
  let mut block_slot: FxHashMap<&Address, (u32, usize)> = FxHashMap::default();
  for sh in &manifest.shards {
    for (idx, addr) in sh.blocks.iter().enumerate() {
      block_slot.insert(addr, (sh.id, idx));
    }
  }
  let mut back = 0usize;
  for c in 0..profile.num_blocks() as u32 {
    let Some(&(c_sh, c_idx)) = block_slot.get(&profile.block(c).addr) else {
      continue;
    };
    for &p in profile.producers(c) {
      let Some(&(p_sh, p_idx)) = block_slot.get(&profile.block(p).addr) else {
        continue;
      };
      if p_sh == c_sh && p_idx > c_idx {
        back += 1;
      }
    }
  }
  back
}

/// Quantify per-claim cold-start size, record spread, Channel-8 cross-claim
/// assumed-constant duplication overhead, and aggregation-tree join merge
/// volume for `manifest` over `profile`.
#[must_use]
pub fn measure_partition_overhead(
  profile: &BlockProfile,
  manifest: &ShardManifest,
) -> PartitionMetrics {
  let block_id_of: FxHashMap<&Address, u32> = profile
    .blocks()
    .iter()
    .enumerate()
    .map(|(i, b)| (&b.addr, i as u32))
    .collect();
  let total_blocks = profile.num_blocks();
  let total_consts: u64 =
    profile.blocks().iter().map(|b| u64::from(b.const_count)).sum();

  let mut total_own_bytes = 0u64;
  let mut total_cross_ingress_bytes = 0u64;
  let mut total_assumed_block_copies = 0u64;
  let mut total_assumed_const_copies = 0u64;
  let mut distinct_boundary = FxHashSet::<u32>::default();
  let mut max_shard_assumed_blocks = 0usize;
  let mut max_shard_assumed_consts = 0u64;
  let mut max_shard_cross_bytes = 0u64;
  let mut nonempty_shards = 0usize;
  let mut min_pred = u64::MAX;
  let mut max_pred = 0u64;
  let mut sum_pred = 0u128;

  let mut shard_of = vec![0u32; total_blocks];
  let mut assigned_blocks = 0usize;
  let mut leaf_sets: FxHashMap<u32, (FxHashSet<u32>, FxHashSet<u32>)> =
    FxHashMap::default();

  for (idx, sh) in manifest.shards.iter().enumerate() {
    total_own_bytes = total_own_bytes.saturating_add(sh.own_size);
    total_cross_ingress_bytes =
      total_cross_ingress_bytes.saturating_add(sh.cross_ingress);
    total_assumed_block_copies =
      total_assumed_block_copies.saturating_add(sh.foreign_blocks.len() as u64);
    max_shard_assumed_blocks =
      max_shard_assumed_blocks.max(sh.foreign_blocks.len());
    max_shard_cross_bytes = max_shard_cross_bytes.max(sh.cross_ingress);

    let mut owned_set = FxHashSet::default();
    for addr in &sh.blocks {
      if let Some(&bid) = block_id_of.get(addr) {
        shard_of[bid as usize] = idx as u32;
        assigned_blocks += 1;
        owned_set.insert(bid);
      }
    }
    let mut shard_foreign_consts = 0u64;
    let mut assumed_set = FxHashSet::default();
    for addr in &sh.foreign_blocks {
      if let Some(&bid) = block_id_of.get(addr) {
        shard_foreign_consts = shard_foreign_consts
          .saturating_add(u64::from(profile.block(bid).const_count));
        distinct_boundary.insert(bid);
        assumed_set.insert(bid);
      }
    }
    total_assumed_const_copies =
      total_assumed_const_copies.saturating_add(shard_foreign_consts);
    max_shard_assumed_consts =
      max_shard_assumed_consts.max(shard_foreign_consts);
    leaf_sets.insert(sh.id, (owned_set, assumed_set));

    if !sh.blocks.is_empty() {
      nonempty_shards += 1;
      let pred = ShardManifest::shard_work_estimate(sh);
      min_pred = min_pred.min(pred);
      max_pred = max_pred.max(pred);
      sum_pred += u128::from(pred);
    }
  }

  let (claim0_own_bytes, claim0_cross_bytes, claim0_predicted_record_bytes) =
    manifest.shards.first().map_or((0, 0, 0), |s0| {
      (s0.own_size, s0.cross_ingress, ShardManifest::shard_work_estimate(s0))
    });
  let claim0_record_share = if sum_pred == 0 {
    0.0
  } else {
    claim0_predicted_record_bytes as f64 / sum_pred as f64
  };
  if min_pred == u64::MAX {
    min_pred = 0;
  }
  let mean_predicted_record_bytes = if nonempty_shards == 0 {
    0.0
  } else {
    sum_pred as f64 / nonempty_shards as f64
  };
  let record_spread =
    if min_pred == 0 { 0.0 } else { max_pred as f64 / min_pred as f64 };

  let distinct_boundary_blocks = distinct_boundary.len();
  let distinct_boundary_consts: u64 = distinct_boundary
    .iter()
    .map(|&b| u64::from(profile.block(b).const_count))
    .sum();
  let distinct_boundary_bytes: u64 = distinct_boundary
    .iter()
    .map(|&b| u64::from(profile.block(b).serialized_size))
    .sum();
  let cross_byte_overhead_ratio = if total_own_bytes == 0 {
    0.0
  } else {
    total_cross_ingress_bytes as f64 / total_own_bytes as f64
  };
  let cross_const_duplication_ratio = if total_consts == 0 {
    0.0
  } else {
    total_assumed_const_copies as f64 / total_consts as f64
  };
  let mean_boundary_replication = if distinct_boundary_blocks == 0 {
    0.0
  } else {
    total_assumed_block_copies as f64 / distinct_boundary_blocks as f64
  };

  let mut join_stats = JoinSimStats::default();
  let tree = manifest.tree.clone().or_else(|| {
    let ids: Vec<u32> = manifest.shards.iter().map(|s| s.id).collect();
    AggNode::balanced(&ids)
  });
  if let Some(tree) = &tree {
    let _ = simulate_agg_joins(tree, &leaf_sets, profile, &mut join_stats);
  }

  let static_cost_spread =
    if assigned_blocks == total_blocks && !manifest.shards.is_empty() {
      let costs =
        static_predicted_costs(profile, &shard_of, manifest.shards.len());
      let mut lo = f64::INFINITY;
      let mut hi = 0.0f64;
      for (sh, &c) in manifest.shards.iter().zip(&costs) {
        if !sh.blocks.is_empty() {
          lo = lo.min(c);
          hi = hi.max(c);
        }
      }
      if lo.is_finite() && lo > 0.0 { hi / lo } else { 0.0 }
    } else {
      0.0
    };

  PartitionMetrics {
    num_shards: manifest.shards.len(),
    nonempty_shards,
    total_blocks,
    total_consts,
    total_own_bytes,
    claim0_own_bytes,
    claim0_cross_bytes,
    claim0_predicted_record_bytes,
    claim0_record_share,
    min_predicted_record_bytes: min_pred,
    mean_predicted_record_bytes,
    max_predicted_record_bytes: max_pred,
    record_spread,
    total_assumed_block_copies,
    total_assumed_const_copies,
    total_cross_ingress_bytes,
    distinct_boundary_blocks,
    distinct_boundary_consts,
    distinct_boundary_bytes,
    cross_byte_overhead_ratio,
    cross_const_duplication_ratio,
    mean_boundary_replication,
    max_shard_assumed_blocks,
    max_shard_assumed_consts,
    max_shard_cross_bytes,
    agg_join_count: join_stats.join_count,
    agg_join_assumed_block_inputs: join_stats.assumed_block_inputs,
    agg_join_assumed_byte_inputs: join_stats.assumed_byte_inputs,
    agg_join_discharged_blocks: join_stats.discharged_blocks,
    static_cost_spread,
  }
}

/// Partition `profile` across each target shard count in `counts` under
/// `base_config` (overriding `target_shards` per entry) and measure Channel-8
/// boundary overhead and Claim-0 startup size for every configuration.
#[must_use]
pub fn sweep_shard_counts(
  profile: &BlockProfile,
  counts: &[usize],
  base_config: &ShardPlanConfig,
) -> Vec<(ShardManifest, PartitionMetrics)> {
  counts
    .iter()
    .map(|&n| {
      let mut cfg = *base_config;
      cfg.target_shards = Some(n.max(1));
      let (manifest, _) = build_static_manifest(profile, &cfg);
      let metrics = measure_partition_overhead(profile, &manifest);
      (manifest, metrics)
    })
    .collect()
}

/// Render a human-readable comparison table for a shard-count sweep.
#[must_use]
pub fn format_partition_sweep(metrics: &[PartitionMetrics]) -> String {
  use std::fmt::Write as _;
  let mut out = String::new();
  let _ = writeln!(
    out,
    "{:>6} | {:>12} | {:>8} | {:>12} | {:>6} | {:>10} | {:>10} | {:>8} | {:>12} | {:>8} | {:>5} | {:>12}",
    "shards",
    "c0_rec(GiB)",
    "c0_share",
    "max_rec(GiB)",
    "spread",
    "ch8_blocks",
    "ch8_consts",
    "ch8_dup%",
    "ch8_MB",
    "byte_oh%",
    "joins",
    "join_in_blks"
  );
  let _ = writeln!(
    out,
    "{:-<6}-+-{:-<12}-+-{:-<8}-+-{:-<12}-+-{:-<6}-+-{:-<10}-+-{:-<10}-+-{:-<8}-+-{:-<12}-+-{:-<8}-+-{:-<5}-+-{:-<12}",
    "", "", "", "", "", "", "", "", "", "", "", ""
  );
  let gib = (1u64 << 30) as f64;
  for m in metrics {
    let _ = writeln!(
      out,
      "{:>6} | {:>12.2} | {:>7.1}% | {:>12.2} | {:>5.2}x | {:>10} | {:>10} | {:>7.1}% | {:>12.2} | {:>7.1}% | {:>5} | {:>12}",
      m.nonempty_shards,
      m.claim0_predicted_record_bytes as f64 / gib,
      m.claim0_record_share * 100.0,
      m.max_predicted_record_bytes as f64 / gib,
      m.record_spread,
      m.total_assumed_block_copies,
      m.total_assumed_const_copies,
      m.cross_const_duplication_ratio * 100.0,
      m.total_cross_ingress_bytes as f64 / 1e6,
      m.cross_byte_overhead_ratio * 100.0,
      m.agg_join_count,
      m.agg_join_assumed_block_inputs,
    );
  }
  out
}

/// One leaf of a source manifest cut into parts: the parts' block lists in
/// order (each a nonempty subset of the leaf's blocks) and, per part, the
/// measured prover peak (`0` = unmeasured).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeafRefinement {
  pub id: u32,
  pub parts: Vec<Vec<Address>>,
  pub part_peaks: Vec<u64>,
}

impl ShardManifest {
  /// Bisect selected leaves along their internal dependency edges. Every
  /// block remains atomic, and unaffected leaves keep their IDs and tree
  /// positions so their claim and aggregate proofs remain reusable.
  pub fn bisect_leaves(
    &self,
    profile: &BlockProfile,
    ids: &[u32],
  ) -> Result<(ShardManifest, Vec<Vec<u32>>), String> {
    let block_ids: FxHashMap<_, _> = profile
      .blocks()
      .iter()
      .enumerate()
      .map(|(i, b)| (&b.addr, i as u32))
      .collect();
    let graph = Hypergraph::from_profile(profile);
    let mut refinements = Vec::with_capacity(ids.len());
    for &id in ids {
      let shard = self
        .shards
        .iter()
        .find(|shard| shard.id == id)
        .ok_or_else(|| format!("cannot split missing shard {id}"))?;
      if shard.blocks.len() < 2 {
        return Err(format!(
          "shard {id} contains {} atomic block(s) and cannot be split further",
          shard.blocks.len()
        ));
      }
      let vertices = shard
        .blocks
        .iter()
        .map(|block| {
          block_ids.get(block).copied().ok_or_else(|| {
            format!(
              "shard {id}: block {} is absent from the profile",
              block.hex()
            )
          })
        })
        .collect::<Result<Vec<_>, _>>()?;
      let parts = graph
        .bisect_subset(&vertices, 0.05)
        .into_iter()
        .map(|part| {
          part.into_iter().map(|b| profile.block(b).addr.clone()).collect()
        })
        .collect();
      refinements.push(LeafRefinement { id, parts, part_peaks: vec![0, 0] });
    }
    let (mut refined, part_ids) = self.refine(profile, &refinements, &[])?;
    seal_and_write(&mut refined, None)?;
    Ok((refined, part_ids))
  }

  /// Refine this manifest by cutting some of its leaves into parts, leaving
  /// every other leaf — block list, record, and place in the aggregation
  /// tree — exactly as it was.
  ///
  /// Id policy: part 0 of a refined leaf keeps the leaf's id; the remaining
  /// parts take fresh ids after the last existing one (ascending by refined
  /// leaf id, then part order), so ids stay dense and untouched shards keep
  /// their numbers. Each refined leaf's place in the tree becomes a balanced
  /// subtree over its parts; a source without a tree first gets the balanced
  /// tree its Lean consumer would have used. `measured` (empty, or one value
  /// per source shard) overrides the carried-forward peak of unsplit shards
  /// where nonzero. Unsplit shards keep their measured record size; parts
  /// start unmeasured.
  ///
  /// The whole new partition is validated as an exact, disjoint cover of the
  /// profile's blocks. Returns the refined manifest (unsealed: the caller
  /// fills assumption roots) and, per refinement, its parts' new ids.
  pub fn refine(
    &self,
    profile: &BlockProfile,
    refinements: &[LeafRefinement],
    measured: &[u64],
  ) -> Result<(ShardManifest, Vec<Vec<u32>>), String> {
    use rustc_hash::FxHashMap;

    let n = self.shards.len();
    if n == 0 {
      return Err("refine: source manifest has no shards".into());
    }
    for (i, sh) in self.shards.iter().enumerate() {
      if sh.id as usize != i {
        return Err(format!(
          "refine: source shard ids are not dense (entry {i} has id {})",
          sh.id
        ));
      }
    }
    if !measured.is_empty() && measured.len() != n {
      return Err(format!(
        "refine: measured peaks: {} values for {n} shards",
        measured.len()
      ));
    }
    let mut by_id: FxHashMap<u32, usize> = FxHashMap::default();
    for (i, r) in refinements.iter().enumerate() {
      if r.id as usize >= n {
        return Err(format!(
          "refine: shard {} is out of range ({n} shards)",
          r.id
        ));
      }
      if r.parts.len() < 2 {
        return Err(format!(
          "refine: shard {} needs at least two parts, got {}",
          r.id,
          r.parts.len()
        ));
      }
      if r.part_peaks.len() != r.parts.len() {
        return Err(format!(
          "refine: shard {}: {} peaks for {} parts",
          r.id,
          r.part_peaks.len(),
          r.parts.len()
        ));
      }
      if let Some(k) = r.parts.iter().position(Vec::is_empty) {
        return Err(format!("refine: shard {} part {k} is empty", r.id));
      }
      if by_id.insert(r.id, i).is_some() {
        return Err(format!("refine: shard {} listed twice", r.id));
      }
    }

    // The new shard list in id order: slots 0..n keep their ids (part 0 of a
    // refined leaf inherits the leaf's), then the extra parts are appended.
    let mut new_shards: Vec<(&[Address], u64, u64)> = Vec::with_capacity(n);
    let mut part_ids: Vec<Vec<u32>> = vec![Vec::new(); refinements.len()];
    for sh in &self.shards {
      match by_id.get(&sh.id) {
        None => {
          let carried = measured
            .get(sh.id as usize)
            .copied()
            .filter(|&p| p != 0)
            .unwrap_or(sh.measured_peak_bytes);
          new_shards.push((&sh.blocks, carried, sh.measured_record_bytes));
        },
        Some(&i) => {
          let r = &refinements[i];
          new_shards.push((&r.parts[0], r.part_peaks[0], 0));
          part_ids[i].push(sh.id);
        },
      }
    }
    let mut refined_ids: Vec<u32> = by_id.keys().copied().collect();
    refined_ids.sort_unstable();
    for id in refined_ids {
      let i = by_id[&id];
      let r = &refinements[i];
      for (part, &peak) in r.parts.iter().zip(&r.part_peaks).skip(1) {
        let new_id = u32::try_from(new_shards.len())
          .map_err(|_| "refine: too many shards".to_string())?;
        new_shards.push((part, peak, 0));
        part_ids[i].push(new_id);
      }
    }

    // Exact cover over the profile's blocks.
    let block_id: FxHashMap<&Address, u32> = profile
      .blocks()
      .iter()
      .enumerate()
      .map(|(i, b)| (&b.addr, i as u32))
      .collect();
    let mut shard_of = vec![u32::MAX; profile.num_blocks()];
    for (k, (blocks, ..)) in new_shards.iter().enumerate() {
      for a in *blocks {
        let Some(&b) = block_id.get(a) else {
          return Err(format!(
            "refine: shard {k}: block {} not in the env's block profile",
            a.hex()
          ));
        };
        if shard_of[b as usize] != u32::MAX {
          return Err(format!(
            "refine: block {} appears in shards {} and {k}",
            a.hex(),
            shard_of[b as usize]
          ));
        }
        shard_of[b as usize] = k as u32;
      }
    }
    let uncovered = shard_of.iter().filter(|&&s| s == u32::MAX).count();
    if uncovered > 0 {
      return Err(format!(
        "refine: partition covers {} of {} blocks ({uncovered} missing)",
        profile.num_blocks() - uncovered,
        profile.num_blocks()
      ));
    }

    let mut manifest =
      ShardManifest::build(profile, &shard_of, new_shards.len());
    for (sh, (_, peak, record)) in manifest.shards.iter_mut().zip(&new_shards) {
      sh.measured_peak_bytes = *peak;
      sh.measured_record_bytes = *record;
    }
    let all_ids: Vec<u32> = (0..n as u32).collect();
    let mut tree = self
      .tree
      .clone()
      .unwrap_or_else(|| AggNode::balanced(&all_ids).expect("n > 0 leaves"));
    for (r, ids) in refinements.iter().zip(&part_ids) {
      let sub = AggNode::balanced(ids).expect("at least two parts");
      tree = tree.replace_leaf(r.id, &sub);
    }
    manifest.tree = Some(tree);
    Ok((manifest, part_ids))
  }
}

/// Refine a source manifest ([`ShardManifest::refine`]), seal the result and
/// write it to `out_path`. Returns the manifest summary and, per refinement,
/// its parts' new ids.
pub fn shard_manifest_refine(
  profile: &BlockProfile,
  source: &ShardManifest,
  refinements: &[LeafRefinement],
  measured: &[u64],
  out_path: &str,
) -> Result<(String, Vec<Vec<u32>>), String> {
  let (mut manifest, part_ids) =
    source.refine(profile, refinements, measured)?;
  seal_and_write(&mut manifest, Some(out_path))?;
  Ok((manifest.summary(), part_ids))
}

#[cfg(test)]
mod tests {
  use super::*;

  fn addr(byte: u8) -> Address {
    Address::from_slice(&[byte; 64]).unwrap()
  }

  fn ops(subst: u64) -> OpCounts {
    OpCounts { subst_nodes: subst, ..OpCounts::default() }
  }

  /// A distinct address for each `n` (more than the 256 `addr(u8)` affords),
  /// for fixtures large enough to exercise the multilevel coarsening path.
  /// Big-endian so that address-sort order (which fixes block ids) matches
  /// numeric order, keeping cluster members id-contiguous in the fixtures below.
  fn addr_u32(n: u32) -> Address {
    let mut b = [0u8; 64];
    b[..4].copy_from_slice(&n.to_be_bytes());
    Address::from_slice(&b).unwrap()
  }

  /// Two tight clusters {1,2,3} and {4,5,6} with heavy intra-cluster delta and a
  /// single thin cross edge. A good bisection cuts only the thin edge.
  fn two_clusters() -> BlockProfile {
    let mut b = ProfileBuilder::new();
    for i in 1..=6u8 {
      b.block(addr(i), 100, 1000, 1, ops(100));
    }
    // intra cluster A
    b.delta_edge(addr(1), addr(2));
    b.delta_edge(addr(2), addr(3));
    b.delta_edge(addr(3), addr(1));
    // intra cluster B
    b.delta_edge(addr(4), addr(5));
    b.delta_edge(addr(5), addr(6));
    b.delta_edge(addr(6), addr(4));
    // thin cross edge A->B
    b.delta_edge(addr(3), addr(4));
    b.finish()
  }

  #[test]
  fn bisect_separates_clusters() {
    let p = two_clusters();
    let h = Hypergraph::from_profile(&p);
    let shard_of = h.partition(2, 0.10);
    // Blocks 0,1,2 (addr 1,2,3) should share a shard; 3,4,5 (addr 4,5,6) the other.
    assert_eq!(shard_of[0], shard_of[1]);
    assert_eq!(shard_of[1], shard_of[2]);
    assert_eq!(shard_of[3], shard_of[4]);
    assert_eq!(shard_of[4], shard_of[5]);
    assert_ne!(shard_of[0], shard_of[3]);
    // Objective: only the cross net (addr 4, size 1000) is cut, λ=2 → 1000.
    assert_eq!(h.connectivity_objective(&shard_of), 1000);
  }

  /// `rebalance_static` must (a) keep its incremental owned/frontier
  /// bookkeeping consistent with a from-scratch recomputation (the greedy
  /// loop trusts those numbers for every move decision) and (b) actually
  /// close the hot/cold gap on a skewed assignment.
  #[test]
  fn rebalance_static_balances_and_bookkeeping_is_exact() {
    // 12 blocks, sizes 1000..12000, a producer chain i -> i+1, all
    // initially dumped into shard 0 of 3.
    let mut b = ProfileBuilder::new();
    for i in 1..=12u8 {
      b.block(addr(i), 0, 1000 * u32::from(i), 1, OpCounts::default());
    }
    for i in 1..12u8 {
      b.delta_edge(addr(i), addr(i + 1));
    }
    let p = b.finish();
    let mut shard_of = vec![0u32; 12];
    let moves = rebalance_static(&p, &mut shard_of, 3);
    assert!(moves > 0, "skewed assignment must produce moves");
    let costs = static_predicted_costs(&p, &shard_of, 3);
    let mean = costs.iter().sum::<f64>() / 3.0;
    let gap = costs.iter().fold(0.0f64, |m, &c| m.max(c))
      - costs.iter().fold(f64::INFINITY, |m, &c| m.min(c));
    // The loop exits either within 1% of the mean or when no single move
    // helps; on this fixture the largest block (12000 bytes) bounds the
    // achievable gap — assert we got under that, not stuck near the start.
    assert!(
      gap <= static_owned_weight(12000) + STATIC_FRONTIER_PER_BYTE * 12000.0,
      "gap {gap} vs mean {mean}: rebalance made no progress"
    );
    // Every shard non-empty (nothing collapsed to zero).
    for k in 0..3u32 {
      assert!(shard_of.contains(&k), "shard {k} emptied");
    }
    // Bookkeeping exactness via idempotence: a second pass rebuilds its
    // owned/frontier state from scratch, so if the first pass's incremental
    // accounting was truthful, its stopping condition also holds on fresh
    // state and the second pass has nothing to do. Drifted bookkeeping
    // would leave the second pass a real gap to close.
    let again = rebalance_static(&p, &mut shard_of, 3);
    assert_eq!(
      again, 0,
      "second pass moved {again} blocks — bookkeeping drift"
    );
  }

  #[test]
  fn rebalance_static_sheds_hot_load_to_other_direction_and_stays_dag_legal() {
    // 4 shards where shard 1 is hot, shard 3 is cold, shard 2 is pinned by a
    // chain into shard 3 and warmer than shard 0, while shard 0 is cool and
    // legally reachable from shard 1 (opposite direction from cold!).
    let mut b = ProfileBuilder::new();
    // Block 0 (shard 0): small anchor
    b.block(addr(1), 0, 1000, 1, OpCounts::default());
    // Blocks 1..=5 (shard 1): movable backward to shard 0 (depend only on
    // block 0; consumed by block 6 in shard 2, so blocked from cold shard 3).
    for i in 2..=6u8 {
      b.block(addr(i), 0, 8000, 1, OpCounts::default());
      b.delta_edge(addr(i), addr(1));
    }
    // Block 6 (shard 2): anchor warmer than shard 0 but cooler than shard 1
    b.block(addr(7), 0, 10000, 1, OpCounts::default());
    for i in 2..=6u8 {
      b.delta_edge(addr(7), addr(i));
    }
    // Block 7 (shard 3): tiny cold anchor
    b.block(addr(8), 0, 500, 1, OpCounts::default());
    b.delta_edge(addr(8), addr(7));
    let p = b.finish();
    let mut shard_of = vec![0, 1, 1, 1, 1, 1, 2, 3];
    let before = static_predicted_costs(&p, &shard_of, 4);
    let max_before = before.iter().copied().fold(0.0f64, f64::max);
    let moves = rebalance_static(&p, &mut shard_of, 4);
    assert!(moves > 0, "expected hot shard 1 to shed blocks to shard 0");
    assert!(
      shard_of[1..=5].contains(&0),
      "expected at least one block from hot shard 1 to move to cool shard 0: {shard_of:?}"
    );
    let after = static_predicted_costs(&p, &shard_of, 4);
    let max_after = after.iter().copied().fold(0.0f64, f64::max);
    assert!(
      max_after < max_before,
      "max cost should decrease: {max_before} -> {max_after}"
    );
    // Strict F52 DAG order preserved on every edge.
    for c in 0..p.num_blocks() as u32 {
      for &prod in p.producers(c) {
        assert!(
          shard_of[prod as usize] <= shard_of[c as usize],
          "DAG edge {prod} -> {c} violated"
        );
      }
    }
    // Idempotent fixed point.
    assert_eq!(rebalance_static(&p, &mut shard_of, 4), 0);
  }

  #[test]
  fn static_seed_model_scales_by_score_and_budget() {
    // 400 GiB calibration points from the 2026-08-28 sweep. Init and ISLB
    // are the small/mid-size knees; Mathlib is the normalization point. FLT
    // records the large-env extrapolation, not an optimum (its old corrected
    // leaf count depended on the previous seed). These are scores, not raw
    // env bytes.
    assert_eq!(static_seed_shards_for_score(6.010e12, 400), 8); // Init
    assert_eq!(static_seed_shards_for_score(1.536e13, 400), 23); // ISLB
    assert_eq!(
      static_seed_shards_for_score(STATIC_SEED_REFERENCE_SCORE, 400),
      233
    );
    assert_eq!(static_seed_shards_for_score(1.316e14, 400), 246); // FLT

    // The 100 GiB calibration keeps broad split correction out of Init and
    // ISLB without the 1.36 experiment's over-sharding.
    assert_eq!(static_seed_shards_for_score(6.010e12, 100), 43); // Init
    assert_eq!(static_seed_shards_for_score(1.536e13, 100), 122); // ISLB
    assert_eq!(
      static_seed_shards_for_score(STATIC_SEED_REFERENCE_SCORE, 100),
      1230
    );

    // An empty or vanishingly small score still produces a usable one-shard
    // seed.
    assert_eq!(static_seed_shards_for_score(0.0, 400), 1);
  }

  #[test]
  fn static_env_score_distinguishes_block_shape() {
    let mut concentrated = ProfileBuilder::new();
    concentrated.block(addr(1), 0, 4000, 1, OpCounts::default());

    let mut spread = ProfileBuilder::new();
    for i in 1..=4u8 {
      spread.block(addr(i), 0, 1000, 1, OpCounts::default());
    }

    assert!(
      static_env_score(&concentrated.finish())
        > static_env_score(&spread.finish())
    );
  }

  #[test]
  fn static_seed_count_never_exceeds_atomic_blocks() {
    let mut b = ProfileBuilder::new();
    for i in 1..=6u8 {
      // Force the uncapped estimate far above six shards.
      b.block(addr(i), 0, u32::MAX, 1, OpCounts::default());
    }
    let p = b.finish();
    assert_eq!(static_seed_shards(&p, 1), p.num_blocks());
  }

  #[test]
  fn objective_matches_manifest_cross_ingress() {
    let p = two_clusters();
    let h = Hypergraph::from_profile(&p);
    let shard_of = h.partition(2, 0.10);
    let m = ShardManifest::build(&p, &shard_of, 2);
    // Σ per-shard cross-ingress must equal the km1 objective.
    assert_eq!(m.total_cross_ingress, h.connectivity_objective(&shard_of));
  }

  #[test]
  fn balanced_partition() {
    let p = two_clusters();
    let h = Hypergraph::from_profile(&p);
    let shard_of = h.partition(2, 0.10);
    let m = ShardManifest::build(&p, &shard_of, 2);
    assert_eq!(m.shards.len(), 2);
    // Each cluster has 3 blocks × 100 heartbeats = 300; perfectly balanced.
    assert_eq!(m.shards[0].heartbeats, 300);
    assert_eq!(m.shards[1].heartbeats, 300);
  }

  #[test]
  fn four_shards_perfect_split() {
    // Four clusters of 4 blocks each, heavy intra, no cross: perfect 4-way split.
    let mut b = ProfileBuilder::new();
    for c in 0..4u8 {
      let base = c * 4 + 1;
      for k in 0..4u8 {
        b.block(addr(base + k), 100, 500, 1, ops(100));
      }
      b.delta_edge(addr(base), addr(base + 1));
      b.delta_edge(addr(base + 1), addr(base + 2));
      b.delta_edge(addr(base + 2), addr(base + 3));
      b.delta_edge(addr(base + 3), addr(base));
    }
    let p = b.finish();
    let h = Hypergraph::from_profile(&p);
    let shard_of = h.partition(4, 0.10);
    let m = ShardManifest::build(&p, &shard_of, 4);
    assert_eq!(m.shards.len(), 4);
    // No cross-cluster edges → zero cross ingress achievable.
    assert_eq!(m.total_cross_ingress, 0);
    // Each non-empty shard should hold exactly one cluster (4×100).
    for s in &m.shards {
      assert_eq!(s.heartbeats, 400);
    }
  }

  #[test]
  fn manifest_roundtrip_serialization() {
    let p = two_clusters();
    let h = Hypergraph::from_profile(&p);
    let shard_of = h.partition(2, 0.10);
    let mut m = ShardManifest::build(&p, &shard_of, 2);
    // Simulate the env layer filling in an assumption root on one shard.
    m.shards[0].assumption_root = Some(addr(42));
    let bytes = m.to_bytes();
    let q = ShardManifest::from_bytes(&bytes).unwrap();
    assert_eq!(m, q);
    assert_eq!(q.shards[0].assumption_root, Some(addr(42)));
    assert_eq!(q.shards[1].assumption_root, None);
  }

  #[test]
  fn cap_keeps_shards_non_empty_under_skew() {
    // A heavy atomic block among many light ones. Capping the balance weight at
    // total/num_shards (plus leaf-count allocation) must keep every shard
    // non-empty (parallelism is the goal), even though heartbeat balance is
    // impossible.
    let mut b = ProfileBuilder::new();
    b.block(addr(1), 30_000, 100, 1, ops(30_000)); // ~30x a light block
    for i in 2..=65u8 {
      b.block(addr(i), 1000, 100, 1, ops(1000));
    }
    for i in 2..=64u8 {
      b.delta_edge(addr(i), addr(i + 1));
    }
    let p = b.finish();
    let h = Hypergraph::from_profile(&p);
    let shard_of = h.partition(8, 0.20); // 8 shards from 65 blocks
    let m = ShardManifest::build(&p, &shard_of, 8);
    assert_eq!(m.shards.len(), 8);
    assert_eq!(
      m.shards.iter().filter(|s| s.blocks.is_empty()).count(),
      0,
      "capping must keep all shards non-empty"
    );
  }

  #[test]
  fn contract_sums_weights_and_drops_internal_nets() {
    // 4 vertices, 3 nets. Merge {0,1}->super0 and {2,3}->super1.
    let global = vec![0u32, 1, 2, 3];
    let vw = vec![10u64, 20, 30, 40];
    let nets = vec![
      (100u64, vec![0u32, 1]), // becomes internal to super0 -> dropped
      (200u64, vec![0u32, 2]), // crosses -> kept
      (300u64, vec![2u32, 3]), // becomes internal to super1 -> dropped
    ];
    let sub = SubHyper::assemble(global, vw, nets, 1_000_000);
    let super_id = vec![0u32, 0, 1, 1];
    let cl = contract(sub.level(), &super_id, 2);

    assert_eq!(cl.vw, vec![30, 70], "supervertex weights are member sums");
    assert_eq!(cl.bw, vec![30, 70]);
    assert_eq!(cl.match_map, super_id);
    // Only the crossing net survives, with its weight preserved.
    assert_eq!(cl.nets.len(), 1);
    assert_eq!(cl.nets[0].0, 200);
    assert_eq!(cl.nets[0].1, vec![0u32, 1]);
    // vnets rebuilt to reference the surviving net.
    assert_eq!(cl.vnets, vec![vec![0u32], vec![0u32]]);
  }

  #[test]
  fn match_respects_cluster_weight_cap() {
    // 0 and 1 share a heavy net; 2 is isolated. bw is each 10.
    let sub = SubHyper::assemble(
      vec![0u32, 1, 2],
      vec![10u64, 10, 10],
      vec![(100u64, vec![0u32, 1])],
      1_000_000,
    );
    // Generous cap: 0 and 1 merge, 2 stays singleton -> 2 supervertices.
    let (sid, k) = match_vertices(sub.level(), 100);
    assert_eq!(sid[0], sid[1]);
    assert_ne!(sid[0], sid[2]);
    assert_eq!(k, 2);
    // Cap below the combined weight (10+10=20): no merge -> 3 supervertices.
    let (sid2, k2) = match_vertices(sub.level(), 19);
    assert_ne!(sid2[0], sid2[1]);
    assert_eq!(k2, 3);
  }

  /// Two tight clusters of `m` blocks each (intra-cluster delta cycles) joined by
  /// a single thin cross edge — large enough (`2m > COARSEST_TARGET`) to drive
  /// the full coarsen → uncoarsen path.
  fn two_big_clusters(m: u32) -> BlockProfile {
    let mut b = ProfileBuilder::new();
    for i in 0..2 * m {
      b.block(addr_u32(i + 1), 100, 1000, 1, ops(100));
    }
    for i in 0..m {
      // cluster A cycle over addrs 1..=m
      b.delta_edge(addr_u32(1 + i), addr_u32(1 + (i + 1) % m));
      // cluster B cycle over addrs m+1..=2m
      b.delta_edge(addr_u32(1 + m + i), addr_u32(1 + m + (i + 1) % m));
    }
    // single thin cross edge: A_0 unfolds B_0
    b.delta_edge(addr_u32(1), addr_u32(1 + m));
    b.finish()
  }

  #[test]
  fn multilevel_separates_large_clusters() {
    // 1024 blocks: past the cap "dead-zone" (n < 2·COARSEST_TARGET), so heavy-
    // edge matching contracts the graph across multiple levels.
    let m = 512u32;
    let p = two_big_clusters(m);
    let h = Hypergraph::from_profile(&p);
    let shard_of = h.partition(2, 0.10);

    // Optimal cut is exactly the single cross net (size 1000). Any split that
    // also breaks a cluster cycle would cut an intra net (also 1000), so this
    // equality certifies clean cluster separation.
    assert_eq!(h.connectivity_objective(&shard_of), 1000);

    // Cluster coherence, mapping addresses to (sorted) block ids.
    let id_of: std::collections::HashMap<Address, u32> = (0..p.num_blocks()
      as u32)
      .map(|i| (p.block(i).addr.clone(), i))
      .collect();
    let sid = |n: u32| shard_of[id_of[&addr_u32(n)] as usize];
    let shard_a = sid(1);
    let shard_b = sid(1 + m);
    assert_ne!(shard_a, shard_b);
    for i in 0..m {
      assert_eq!(sid(1 + i), shard_a, "cluster A must be coherent");
      assert_eq!(sid(1 + m + i), shard_b, "cluster B must be coherent");
    }
  }

  #[test]
  fn multilevel_partition_is_deterministic() {
    // 360 blocks > COARSEST_TARGET, partitioned into 4 (exercises recursion +
    // coarsening). The partition must be byte-for-byte reproducible.
    let p = two_big_clusters(180);
    let h = Hypergraph::from_profile(&p);
    let a = h.partition(4, 0.10);
    let b = h.partition(4, 0.10);
    assert_eq!(a, b);
  }

  #[test]
  fn multilevel_no_empty_shards_with_dominant_block() {
    // One block far heavier than all others, among enough light blocks to drive
    // coarsening. During recursion a sub can be dominated by the giant; a
    // restart seeded at a light block then sweeps the whole sub onto one side
    // (cut 0). The initial-partition selection must reject such degenerate
    // candidates, or a shard ends up empty. (Regression guard.)
    let mut b = ProfileBuilder::new();
    let m = 800u32;
    b.block(addr_u32(1), 5_000_000, 100, 1, ops(5_000_000)); // the giant
    for i in 2..=m {
      b.block(addr_u32(i), 1000, 100, 1, ops(1000));
    }
    for i in 1..m {
      b.delta_edge(addr_u32(i), addr_u32(i + 1)); // a chain (incl. the giant)
    }
    let p = b.finish();
    let h = Hypergraph::from_profile(&p);
    for n in [16usize, 64, 200] {
      let shard_of = h.partition(n, 0.05);
      let mani = ShardManifest::build(&p, &shard_of, n);
      assert_eq!(
        mani.shards.iter().filter(|s| s.blocks.is_empty()).count(),
        0,
        "n={n}: every shard must be non-empty despite the dominant block"
      );
    }
  }

  // ---- Bisection / aggregation tree ----

  fn leaf(id: u32) -> AggNode {
    AggNode::Leaf(id)
  }
  fn node(l: AggNode, r: AggNode) -> AggNode {
    AggNode::Internal(Box::new(l), Box::new(r))
  }

  #[test]
  fn partition_with_tree_leaves_match_shards() {
    // 360 blocks → 4 shards. The tree's leaves must be exactly shard ids 0..4.
    let p = two_big_clusters(180);
    let h = Hypergraph::from_profile(&p);
    let (shard_of, tree) = h.partition_with_tree(4, 0.10);
    assert_eq!(tree.num_leaves(), 4);
    let mut ids = Vec::new();
    fn collect(n: &AggNode, out: &mut Vec<u32>) {
      match n {
        AggNode::Leaf(id) => out.push(*id),
        AggNode::Internal(l, r) => {
          collect(l, out);
          collect(r, out);
        },
      }
    }
    collect(&tree, &mut ids);
    ids.sort_unstable();
    assert_eq!(ids, vec![0, 1, 2, 3]);
    // Every shard id assigned to some block must appear as a leaf.
    let used: std::collections::BTreeSet<u32> =
      shard_of.iter().copied().collect();
    assert!(used.iter().all(|s| ids.contains(s)));
  }

  #[test]
  fn agg_plan_arity_and_coverage() {
    // Balanced 8-leaf tree: ((0 1)(2 3)) ((4 5)(6 7)).
    let t = node(
      node(node(leaf(0), leaf(1)), node(leaf(2), leaf(3))),
      node(node(leaf(4), leaf(5)), node(leaf(6), leaf(7))),
    );
    for arity in [2usize, 3, 4, 8] {
      let plan = agg_plan(&t, arity);
      // Every Agg has 2..=arity children; the last op is the root Agg.
      let mut seen_leaves: Vec<u32> = Vec::new();
      for op in &plan {
        match op {
          FoldOp::Leaf(id) => seen_leaves.push(*id),
          FoldOp::Agg(ch) => {
            assert!(
              ch.len() >= 2 && ch.len() <= arity,
              "arity {arity}: {ch:?}"
            );
            // children reference earlier entries (post order)
            assert!(ch.iter().all(|&i| i < plan.len()));
          },
        }
      }
      assert!(matches!(plan.last(), Some(FoldOp::Agg(_))));
      seen_leaves.sort_unstable();
      assert_eq!(seen_leaves, (0..8).collect::<Vec<_>>(), "arity {arity}");
    }
  }

  #[test]
  fn agg_plan_children_in_shard_order() {
    // Children of each agg must be emitted in increasing min-leaf order so the
    // subject merkle-fold stays left-associative.
    let t = node(node(leaf(0), leaf(1)), node(leaf(2), leaf(3)));
    let plan = agg_plan(&t, 2);
    // Root folds two subtrees; the left subtree's leaves precede the right's.
    if let Some(FoldOp::Agg(ch)) = plan.last() {
      // Map each child slot to its min leaf and assert ascending.
      let mins: Vec<u32> = ch
        .iter()
        .map(|&i| match &plan[i] {
          FoldOp::Leaf(id) => *id,
          FoldOp::Agg(g) => g
            .iter()
            .map(
              |&j| if let FoldOp::Leaf(x) = &plan[j] { *x } else { u32::MAX },
            )
            .min()
            .unwrap_or(u32::MAX),
        })
        .collect();
      let mut sorted = mins.clone();
      sorted.sort_unstable();
      assert_eq!(mins, sorted);
    } else {
      panic!("root must be an Agg");
    }
  }

  #[test]
  fn prune_collapses_and_preserves() {
    // ((0 1)(2 3)): pruning leaf 1 collapses its parent to leaf 0; pruning a
    // whole side collapses the root; keep-all is identity; keep-none is None.
    let t = node(node(leaf(0), leaf(1)), node(leaf(2), leaf(3)));
    assert_eq!(t.prune(&|_| true), Some(t.clone()));
    assert_eq!(t.prune(&|_| false), None);
    assert_eq!(
      t.prune(&|id| id != 1),
      Some(node(leaf(0), node(leaf(2), leaf(3))))
    );
    assert_eq!(t.prune(&|id| id >= 2), Some(node(leaf(2), leaf(3))));
    assert_eq!(t.prune(&|id| id == 3), Some(leaf(3)));
  }

  #[test]
  fn manifest_tree_roundtrip() {
    let p = two_clusters();
    let h = Hypergraph::from_profile(&p);
    let (shard_of, tree) = h.partition_with_tree(2, 0.10);
    let m = ShardManifest::build(&p, &shard_of, 2).with_tree(tree.clone());
    let bytes = m.to_bytes();
    let q = ShardManifest::from_bytes(&bytes).unwrap();
    assert_eq!(q.tree, Some(tree));
    // A pre-tree manifest (tree = None) still roundtrips.
    let m0 = ShardManifest::build(&p, &shard_of, 2);
    let q0 = ShardManifest::from_bytes(&m0.to_bytes()).unwrap();
    assert_eq!(q0.tree, None);
  }

  #[test]
  fn manifest_writer_prunes_empty_shards_and_contracts_tree() {
    let p = two_clusters();
    // Keep the two clusters in old shards 0 and 2, deliberately leaving shard
    // 1 empty. Serialization must emit dense ids 0/1 and contract leaf 1.
    let shard_of = vec![0, 0, 0, 2, 2, 2];
    let tree = node(leaf(0), node(leaf(1), leaf(2)));
    let m = ShardManifest::build(&p, &shard_of, 3).with_tree(tree);
    assert!(m.shards[1].blocks.is_empty());

    let q = ShardManifest::from_bytes(&m.to_bytes()).unwrap();
    assert_eq!(q.num_shards, 2);
    assert_eq!(q.shards.len(), 2);
    assert_eq!(
      q.shards.iter().map(|shard| shard.id).collect::<Vec<_>>(),
      vec![0, 1]
    );
    assert!(q.shards.iter().all(|shard| !shard.blocks.is_empty()));
    assert_eq!(q.tree, Some(node(leaf(0), leaf(1))));
  }

  fn three_way() -> (BlockProfile, ShardManifest) {
    let p = two_clusters();
    let shard_of = vec![0, 0, 1, 1, 2, 2];
    let tree = node(leaf(0), node(leaf(1), leaf(2)));
    let mut m = ShardManifest::build(&p, &shard_of, 3).with_tree(tree);
    for sh in &mut m.shards {
      sh.assumption_root =
        crate::merkle::merkle_root_canonical(&sh.foreign_blocks);
    }
    (p, m)
  }

  fn halves(blocks: &[Address]) -> Vec<Vec<Address>> {
    let (a, b) = blocks.split_at(blocks.len() / 2);
    vec![a.to_vec(), b.to_vec()]
  }

  #[test]
  fn balanced_matches_lean_balanced_range() {
    fn check(t: &AggNode, ids: &[u32]) {
      let mut leaves = Vec::new();
      t.collect_leaves(&mut leaves);
      assert_eq!(leaves, ids);
      if let AggNode::Internal(l, r) = t {
        assert_eq!(l.num_leaves(), ids.len() / 2);
        check(l, &ids[..ids.len() / 2]);
        check(r, &ids[ids.len() / 2..]);
      } else {
        assert_eq!(ids.len(), 1);
      }
    }
    assert_eq!(AggNode::balanced(&[]), None);
    for n in 1..=9u32 {
      let ids: Vec<u32> = (10..10 + n).collect();
      check(&AggNode::balanced(&ids).unwrap(), &ids);
    }
  }

  #[test]
  fn replace_leaf_keeps_siblings() {
    let t = node(leaf(0), node(leaf(1), leaf(2)));
    let sub = node(leaf(1), leaf(3));
    assert_eq!(
      t.replace_leaf(1, &sub),
      node(leaf(0), node(node(leaf(1), leaf(3)), leaf(2)))
    );
    assert_eq!(t.replace_leaf(7, &sub), t);
  }

  #[test]
  fn refine_replaces_one_leaf_keeps_others_identical() {
    let (p, m) = three_way();
    let parts = halves(&m.shards[1].blocks);
    let r = LeafRefinement { id: 1, parts, part_peaks: vec![10, 20] };
    let (q, ids) = m.refine(&p, &[r], &[]).unwrap();
    assert_eq!(ids, vec![vec![1, 3]]);
    assert_eq!(q.num_shards, 4);
    assert_eq!(q.shards.iter().map(|s| s.id).collect::<Vec<_>>(), [0, 1, 2, 3]);
    // Untouched leaves: same record, sealed the same way.
    let mut sealed = q.clone();
    for sh in &mut sealed.shards {
      sh.assumption_root =
        crate::merkle::merkle_root_canonical(&sh.foreign_blocks);
    }
    assert_eq!(sealed.shards[0], m.shards[0]);
    assert_eq!(sealed.shards[2], m.shards[2]);
    // The split leaf: part 0 keeps id 1, part 1 is appended as id 3.
    assert_eq!(q.shards[1].blocks, m.shards[1].blocks[..1]);
    assert_eq!(q.shards[3].blocks, m.shards[1].blocks[1..]);
    assert_eq!(q.shards[1].measured_peak_bytes, 10);
    assert_eq!(q.shards[3].measured_peak_bytes, 20);
    assert_eq!(
      q.tree,
      Some(node(leaf(0), node(node(leaf(1), leaf(3)), leaf(2))))
    );
    // Round trip keeps the tree and the peaks.
    let back = ShardManifest::from_bytes(&sealed.to_bytes()).unwrap();
    assert_eq!(back, sealed);
  }

  #[test]
  fn bisect_leaves_preserves_other_claims_and_repeated_splits_progress() {
    let (profile, original) = three_way();
    let (refined, ids) = original.bisect_leaves(&profile, &[1]).unwrap();
    assert_eq!(ids, vec![vec![1, 3]]);
    assert_eq!(refined.shards[0], original.shards[0]);
    assert_eq!(refined.shards[2], original.shards[2]);
    let mut before = original.shards[1].blocks.clone();
    before.sort_unstable();
    let mut after = refined.shards[1].blocks.clone();
    after.extend_from_slice(&refined.shards[3].blocks);
    after.sort_unstable();
    assert_eq!(before, after);
    assert!(refined.shards[1].blocks.len() < before.len());
    assert!(refined.shards[3].blocks.len() < before.len());
    assert_eq!(
      refined.tree,
      original
        .tree
        .as_ref()
        .map(|tree| tree.replace_leaf(1, &node(leaf(1), leaf(3))))
    );
    assert_eq!(
      ShardManifest::from_bytes(&refined.to_bytes()).unwrap(),
      refined
    );
    assert!(
      refined
        .bisect_leaves(&profile, &[1])
        .unwrap_err()
        .contains("atomic block")
    );
    assert!(
      original
        .bisect_leaves(&profile, &[99])
        .unwrap_err()
        .contains("missing shard")
    );
    assert!(
      original
        .bisect_leaves(&profile, &[1, 1])
        .unwrap_err()
        .contains("listed twice")
    );
  }

  #[test]
  fn bisect_leaves_handles_several_oversized_claims_in_one_pass() {
    let (profile, original) = three_way();
    let (refined, ids) = original.bisect_leaves(&profile, &[0, 2]).unwrap();
    assert_eq!(ids, vec![vec![0, 3], vec![2, 4]]);
    assert_eq!(refined.shards[1], original.shards[1]);
    let mut blocks: Vec<_> =
      refined.shards.iter().flat_map(|s| s.blocks.clone()).collect();
    blocks.sort_unstable();
    let mut expected: Vec<_> =
      profile.blocks().iter().map(|b| b.addr.clone()).collect();
    expected.sort_unstable();
    assert_eq!(blocks, expected);
    assert_eq!(refined.num_shards, original.num_shards + 2);
  }

  #[test]
  fn refine_id_policy_reuse_then_append() {
    let (p, m) = three_way();
    let r0 = LeafRefinement {
      id: 0,
      parts: halves(&m.shards[0].blocks),
      part_peaks: vec![0, 0],
    };
    let r2 = LeafRefinement {
      id: 2,
      parts: halves(&m.shards[2].blocks),
      part_peaks: vec![0, 0],
    };
    // Order of the refinement list does not matter: fresh ids ascend by
    // refined leaf id.
    let (q, ids) = m.refine(&p, &[r2.clone(), r0.clone()], &[]).unwrap();
    assert_eq!(ids, vec![vec![2, 4], vec![0, 3]]);
    assert_eq!(q.shards[0].blocks, r0.parts[0]);
    assert_eq!(q.shards[3].blocks, r0.parts[1]);
    assert_eq!(q.shards[2].blocks, r2.parts[0]);
    assert_eq!(q.shards[4].blocks, r2.parts[1]);
    let mut sealed = q.clone();
    for sh in &mut sealed.shards {
      sh.assumption_root =
        crate::merkle::merkle_root_canonical(&sh.foreign_blocks);
    }
    assert_eq!(sealed.shards[1], m.shards[1]);
    assert_eq!(
      q.tree,
      Some(node(node(leaf(0), leaf(3)), node(leaf(1), node(leaf(2), leaf(4)))))
    );
  }

  #[test]
  fn refine_empty_is_fixed_point_and_carries_peaks() {
    let (p, mut m) = three_way();
    m.shards[1].measured_peak_bytes = 7;
    let (q, ids) = m.refine(&p, &[], &[]).unwrap();
    assert!(ids.is_empty());
    let mut sealed = q;
    for sh in &mut sealed.shards {
      sh.assumption_root =
        crate::merkle::merkle_root_canonical(&sh.foreign_blocks);
    }
    assert_eq!(sealed.to_bytes(), m.to_bytes());
    // A nonzero measurement overrides a carried peak; zero keeps it.
    let (q2, _) = m.refine(&p, &[], &[5, 0, 9]).unwrap();
    assert_eq!(
      q2.shards.iter().map(|s| s.measured_peak_bytes).collect::<Vec<_>>(),
      [5, 7, 9]
    );
  }

  #[test]
  fn measured_records_roundtrip_and_follow_unsplit_shards() {
    let (p, mut m) = three_way();
    let planner = m.to_bytes();
    assert_eq!(ShardManifest::from_bytes(&planner).unwrap(), m);
    m.shards[0].measured_record_bytes = 40 << 30;
    m.shards[2].measured_record_bytes = 3;
    let measured = m.to_bytes();
    assert_eq!(measured.len(), planner.len() + 1 + 3 * 8);
    assert_eq!(measured[..planner.len()], planner[..]);
    assert_eq!(ShardManifest::from_bytes(&measured).unwrap(), m);
    let mut bad = measured.clone();
    bad[planner.len()] = 2;
    assert!(ShardManifest::from_bytes(&bad).is_err());
    bad = measured.clone();
    bad.push(0);
    assert!(ShardManifest::from_bytes(&bad).is_err());
    let explicit_zero = [planner.as_slice(), &[0]].concat();
    assert_eq!(ShardManifest::from_bytes(&explicit_zero).unwrap().shards, {
      let mut unmeasured = m.shards.clone();
      for shard in &mut unmeasured {
        shard.measured_record_bytes = 0;
      }
      unmeasured
    });
    let split = LeafRefinement {
      id: 0,
      parts: halves(&m.shards[0].blocks),
      part_peaks: vec![0, 0],
    };
    let (q, ids) = m.refine(&p, &[split], &[]).unwrap();
    assert_eq!(ids, vec![vec![0, 3]]);
    assert_eq!(
      q.shards.iter().map(|s| s.measured_record_bytes).collect::<Vec<_>>(),
      [0, 0, 3, 0]
    );
  }

  #[test]
  fn seed_and_admission_share_one_record_model() {
    let gib = 1usize << 30;
    // The reference calibration: 78 shards of the reference bytes at a
    // 41.4 GiB share, each predicted at that share.
    let per_shard =
      (GPU_SEED_REFERENCE_BYTES / GPU_SEED_REFERENCE_SHARDS) as u64;
    let reference_share = (GPU_SEED_REFERENCE_SHARE_GIB * gib as f64) as u64;
    let predicted = predicted_record_bytes(per_shard, 0);
    assert!(predicted.abs_diff(reference_share) < 1 << 20);
    let mut b = ProfileBuilder::new();
    let blocks = 1024u32;
    let size = (GPU_SEED_REFERENCE_BYTES / f64::from(blocks)) as u32;
    for i in 0..blocks {
      b.block(addr_u32(i), 1, size, 1, ops(1));
    }
    let profile = b.finish();
    assert_eq!(
      gpu_seed_shards(&profile, reference_share as usize),
      (GPU_SEED_REFERENCE_SHARDS * RECORD_STORAGE_FACTOR).round() as usize
    );
    // Whatever share the seed is given, a shard owning an equal part of the
    // environment is predicted within half a shard's worth of that share.
    for share_gib in [20usize, 40, 72] {
      let share = share_gib * gib;
      let n = gpu_seed_shards(&profile, share);
      let owned = (static_env_bytes(&profile) / n as f64) as u64;
      let predicted =
        predicted_record_bytes(owned, 0) as f64 * RECORD_STORAGE_FACTOR;
      let tolerance = share as f64 * (0.5 / n as f64) / (1.0 - 0.5 / n as f64);
      assert!(
        (predicted - share as f64).abs() <= tolerance + 1.0,
        "{share_gib} GiB: {n} shards, predicted {predicted}"
      );
    }
    // The frontier is charged at a third of an owned byte.
    assert_eq!(
      predicted_record_bytes(3_000_000, 3_000_000),
      predicted_record_bytes(4_000_000, 0)
    );
  }

  #[test]
  fn record_share_divides_the_budget_after_workspaces() {
    let gib = 1usize << 30;
    let workspace = 26_088_568_116usize;
    let one = record_share(249 * gib, workspace, 1);
    assert_eq!(one.records, EXECUTIONS_PER_GPU + 2);
    assert_eq!(one.share, (249 * gib - workspace) / one.records);
    let four = record_share(980 * gib, workspace, 4);
    assert_eq!(four.records, 4 * EXECUTIONS_PER_GPU + 8);
    assert_eq!(four.share, (980 * gib - 4 * workspace) / four.records);
    let cpu = record_share(480 * gib, workspace, 0);
    assert_eq!(cpu.records, 3);
    assert_eq!(cpu.share, (480 * gib - workspace) / 3);
    assert_eq!(record_share(gib, workspace, 1).share, 0);
  }

  #[test]
  fn refine_without_source_tree_uses_balanced_range() {
    let (p, mut m) = three_way();
    m.tree = None;
    let r = LeafRefinement {
      id: 2,
      parts: halves(&m.shards[2].blocks),
      part_peaks: vec![0, 0],
    };
    let (q, _) = m.refine(&p, &[r], &[]).unwrap();
    // balancedRange 0 3 = node(leaf 0, node(leaf 1, leaf 2)), then leaf 2 →
    // node(leaf 2, leaf 3).
    assert_eq!(
      q.tree,
      Some(node(leaf(0), node(leaf(1), node(leaf(2), leaf(3)))))
    );
  }

  #[test]
  fn refine_rejects_bad_partitions() {
    let (p, m) = three_way();
    let blocks = m.shards[1].blocks.clone();
    let err = |r: LeafRefinement, measured: &[u64]| {
      m.refine(&p, &[r], measured).unwrap_err()
    };
    let one = LeafRefinement {
      id: 1,
      parts: vec![blocks.clone()],
      part_peaks: vec![0],
    };
    assert!(err(one, &[]).contains("at least two parts"));
    let oor =
      LeafRefinement { id: 9, parts: halves(&blocks), part_peaks: vec![0, 0] };
    assert!(err(oor, &[]).contains("out of range"));
    let foreign = LeafRefinement {
      id: 1,
      parts: vec![vec![blocks[0].clone()], vec![addr(200)]],
      part_peaks: vec![0, 0],
    };
    assert!(err(foreign, &[]).contains("not in the env's block profile"));
    let dup = LeafRefinement {
      id: 1,
      parts: vec![vec![blocks[0].clone()], vec![blocks[0].clone()]],
      part_peaks: vec![0, 0],
    };
    assert!(err(dup, &[]).contains("appears in shards"));
    let missing = LeafRefinement {
      id: 1,
      parts: vec![vec![blocks[0].clone()], vec![m.shards[0].blocks[0].clone()]],
      part_peaks: vec![0, 0],
    };
    let e = err(missing, &[]);
    assert!(e.contains("appears in shards") || e.contains("missing"), "{e}");
    let peaks =
      LeafRefinement { id: 1, parts: halves(&blocks), part_peaks: vec![0] };
    assert!(err(peaks, &[]).contains("peaks for"));
    let ok =
      LeafRefinement { id: 1, parts: halves(&blocks), part_peaks: vec![0, 0] };
    assert!(err(ok, &[1, 2]).contains("measured peaks"));
  }

  #[test]
  fn manifest_rejects_tree_shard_mismatch() {
    let p = two_clusters();
    let h = Hypergraph::from_profile(&p);
    let (shard_of, _) = h.partition_with_tree(2, 0.10);
    let m = ShardManifest::build(&p, &shard_of, 2);
    // Tree missing shard 1: that shard's proof would be silently dropped
    // from the fold.
    let err =
      ShardManifest::from_bytes(&m.clone().with_tree(leaf(0)).to_bytes())
        .unwrap_err();
    assert!(err.contains("do not match"), "got: {err}");
    // Tree duplicating a shard id is equally invalid.
    let err = ShardManifest::from_bytes(
      &m.clone().with_tree(node(leaf(0), leaf(0))).to_bytes(),
    )
    .unwrap_err();
    assert!(err.contains("do not match"), "got: {err}");
    // Tree naming a shard id outside the manifest is invalid.
    let err = ShardManifest::from_bytes(
      &m.with_tree(node(leaf(0), leaf(7))).to_bytes(),
    )
    .unwrap_err();
    assert!(err.contains("do not match"), "got: {err}");
  }

  #[test]
  fn sub_env_expands_modeled_family_and_container_recursors() {
    use crate::constant::{
      Constant, ConstantInfo, Constructor, DefKind, Definition, Inductive,
      InductiveProj, MutConst, Recursor, RecursorProj,
    };
    use crate::expr::Expr;
    use crate::modes::{DefAsserts, FieldModes};
    use crate::univ::Univ;
    use ix_common::env::DefinitionSafety;

    let mut env = IxonEnv::new();
    let store = |env: &mut IxonEnv, c: Constant| -> Address {
      let mut bytes = Vec::new();
      c.put(&mut bytes);
      let a = Address::hash(&bytes);
      env.store_const(a.clone(), c);
      a
    };

    let mk_ind_block = |env: &mut IxonEnv,
                        ctors: Vec<Constructor>,
                        refs: Vec<Address>|
     -> (Address, Address) {
      let block = store(
        env,
        Constant {
          info: ConstantInfo::Muts(vec![MutConst::Indc(Inductive {
            is_unsafe: false,
            lvls: 0,
            params: 0,
            indices: 0,
            typ: Expr::sort(0),
            ctors,
          })]),
          sharing: vec![],
          refs,
          univs: vec![Univ::zero()],
          binders: vec![],
        },
      );
      let iprj = store(
        env,
        Constant {
          info: ConstantInfo::IPrj(InductiveProj {
            idx: 0,
            block: block.clone(),
          }),
          sharing: vec![],
          refs: vec![],
          univs: vec![],
          binders: vec![],
        },
      );
      (block, iprj)
    };

    // Container inductive `Cont` (1-type native) + its standalone `Cont.rec`.
    let (cont_block, cont_iprj) = mk_ind_block(&mut env, vec![], vec![]);
    let cont_rec = store(
      &mut env,
      Constant {
        info: ConstantInfo::Recr(Recursor {
          k: false,
          is_unsafe: false,
          lvls: 0,
          params: 0,
          indices: 0,
          motives: 1,
          minors: 0,
          // motive 0 : Cont → Sort 0; major : Cont → Sort 0
          typ: Expr::all(
            Expr::all(Expr::reference(0, vec![]), Expr::sort(0)),
            Expr::all(Expr::reference(0, vec![]), Expr::sort(0)),
          ),
          rules: vec![],
        }),
        sharing: vec![],
        refs: vec![cont_iprj.clone()],
        univs: vec![Univ::zero()],
        binders: vec![],
      },
    );

    // Unrelated plain native inductive `Plain` (distinct content from `Cont`)
    // + its standalone `Plain.rec`.
    let (plain_block, plain_iprj) = mk_ind_block(
      &mut env,
      vec![Constructor {
        is_unsafe: false,
        lvls: 0,
        cidx: 0,
        params: 0,
        fields: 0,
        field_modes: FieldModes::default(),
        typ: Expr::rec(0, vec![]),
      }],
      vec![],
    );
    assert_ne!(cont_block, plain_block);
    let plain_rec = store(
      &mut env,
      Constant {
        info: ConstantInfo::Recr(Recursor {
          k: false,
          is_unsafe: false,
          lvls: 0,
          params: 0,
          indices: 0,
          motives: 1,
          minors: 0,
          typ: Expr::all(
            Expr::all(Expr::reference(0, vec![]), Expr::sort(0)),
            Expr::all(Expr::reference(0, vec![]), Expr::sort(0)),
          ),
          rules: vec![],
        }),
        sharing: vec![],
        refs: vec![plain_iprj.clone()],
        univs: vec![Univ::zero()],
        binders: vec![],
      },
    );

    // Nested inductive `Tree` referencing `Cont`, with a 2-member recursor
    // family block `Tree.rec` / `Tree.rec_1` (neither referenced by `seed`).
    let (tree_block, tree_iprj) = mk_ind_block(
      &mut env,
      vec![Constructor {
        is_unsafe: false,
        lvls: 0,
        cidx: 0,
        params: 0,
        fields: 1,
        field_modes: FieldModes::default(),
        typ: Expr::all(Expr::reference(0, vec![]), Expr::rec(0, vec![])),
      }],
      vec![cont_iprj.clone()],
    );
    let tree_rec_fam = store(
      &mut env,
      Constant {
        info: ConstantInfo::Muts(vec![
          MutConst::Recr(Recursor {
            k: false,
            is_unsafe: false,
            lvls: 0,
            params: 0,
            indices: 0,
            motives: 2,
            minors: 0,
            // motive 0 : Tree → Sort 0; motive 1 : Cont → Sort 0; major : Tree → Sort 0
            typ: Expr::all(
              Expr::all(Expr::reference(0, vec![]), Expr::sort(0)),
              Expr::all(
                Expr::all(Expr::reference(1, vec![]), Expr::sort(0)),
                Expr::all(Expr::reference(0, vec![]), Expr::sort(0)),
              ),
            ),
            rules: vec![],
          }),
          MutConst::Recr(Recursor {
            k: false,
            is_unsafe: false,
            lvls: 0,
            params: 0,
            indices: 0,
            motives: 2,
            minors: 0,
            // motive 0 : Tree → Sort 0; motive 1 : Cont → Sort 0; major : Cont → Sort 0
            typ: Expr::all(
              Expr::all(Expr::reference(0, vec![]), Expr::sort(0)),
              Expr::all(
                Expr::all(Expr::reference(1, vec![]), Expr::sort(0)),
                Expr::all(Expr::reference(1, vec![]), Expr::sort(0)),
              ),
            ),
            rules: vec![],
          }),
        ]),
        sharing: vec![],
        refs: vec![tree_iprj.clone(), cont_iprj.clone()],
        univs: vec![Univ::zero()],
        binders: vec![],
      },
    );
    let tree_rec_rprj0 = store(
      &mut env,
      Constant {
        info: ConstantInfo::RPrj(RecursorProj {
          idx: 0,
          block: tree_rec_fam.clone(),
        }),
        sharing: vec![],
        refs: vec![],
        univs: vec![],
        binders: vec![],
      },
    );
    let tree_rec_rprj1 = store(
      &mut env,
      Constant {
        info: ConstantInfo::RPrj(RecursorProj {
          idx: 1,
          block: tree_rec_fam.clone(),
        }),
        sharing: vec![],
        refs: vec![],
        univs: vec![],
        binders: vec![],
      },
    );

    // Seed touching `Tree` (like `autoParam → Lean.Syntax`) and `Plain`,
    // without naming any recursor.
    let seed_modeled = store(
      &mut env,
      Constant {
        info: ConstantInfo::Defn(Definition {
          kind: DefKind::Definition,
          safety: DefinitionSafety::Safe,
          asserts: DefAsserts::default(),
          lvls: 0,
          typ: Expr::all(
            Expr::reference(0, vec![]),
            Expr::reference(1, vec![]),
          ),
          value: Expr::lam(Expr::reference(0, vec![]), Expr::var(0)),
        }),
        sharing: vec![],
        refs: vec![tree_iprj.clone(), plain_iprj.clone()],
        univs: vec![],
        binders: vec![],
      },
    );
    let sub_modeled = sub_env_of(&env, std::slice::from_ref(&seed_modeled));
    assert!(sub_modeled.consts.contains_key(&tree_block));
    assert!(sub_modeled.consts.contains_key(&tree_rec_fam));
    assert!(sub_modeled.consts.contains_key(&tree_rec_rprj0));
    assert!(sub_modeled.consts.contains_key(&tree_rec_rprj1));
    assert!(sub_modeled.consts.contains_key(&cont_block));
    assert!(sub_modeled.consts.contains_key(&cont_rec));
    // `Plain` is outside `Tree`'s modeled support cone, so `Plain.rec` is not pulled.
    assert!(sub_modeled.consts.contains_key(&plain_block));
    assert!(!sub_modeled.consts.contains_key(&plain_rec));

    // Seed touching ONLY native `Plain` pulls no recursors at all.
    let seed_native = store(
      &mut env,
      Constant {
        info: ConstantInfo::Defn(Definition {
          kind: DefKind::Definition,
          safety: DefinitionSafety::Safe,
          asserts: DefAsserts::default(),
          lvls: 0,
          typ: Expr::all(
            Expr::reference(0, vec![]),
            Expr::reference(0, vec![]),
          ),
          value: Expr::lam(Expr::reference(0, vec![]), Expr::var(0)),
        }),
        sharing: vec![],
        refs: vec![plain_iprj],
        univs: vec![],
        binders: vec![],
      },
    );
    let sub_native = sub_env_of(&env, std::slice::from_ref(&seed_native));
    assert!(sub_native.consts.contains_key(&plain_block));
    assert!(!sub_native.consts.contains_key(&plain_rec));
    assert!(!sub_native.consts.contains_key(&tree_rec_fam));
  }

  /// Build a synthetic layered environment with `n_blocks` blocks:
  /// - blocks `0..8` are shared core/base declarations (referenced widely);
  /// - remaining blocks form `clusters` uneven modules with heavy intra-module
  ///   edges and sparse cross-module references, mimicking Init+Std.
  fn layered_modules_profile(n_blocks: u32, clusters: u32) -> BlockProfile {
    let mut b = ProfileBuilder::new();
    let core_n = 8u32.min(n_blocks);
    for i in 0..n_blocks {
      let cluster = if i < core_n { 0 } else { (i - core_n) % clusters };
      // Deliberately skewed sizes across clusters so Claim 0 ordering matters.
      let size = if i < core_n {
        2_000 + i * 250
      } else {
        1_000 * (cluster + 1) + (i % 7) * 300
      };
      let consts = 1 + (i % 4);
      let hb = u64::from(size) * 10;
      b.block(addr_u32(i), hb, size, consts, ops(hb / 2));
    }
    // Core chain
    for i in 1..core_n {
      b.delta_edge(addr_u32(i), addr_u32(i - 1));
    }
    // Intra-cluster chains + references into shared core + sparse cross-module
    for i in core_n..n_blocks {
      let c = (i - core_n) % clusters;
      // Reference a couple of shared core blocks (Channel-8 boundary hubs)
      b.delta_edge(addr_u32(i), addr_u32(i % core_n));
      b.delta_edge(addr_u32(i), addr_u32((i + 3) % core_n));
      // Dense intra-cluster dependency on previous member of same cluster
      if i >= core_n + clusters {
        b.delta_edge(addr_u32(i), addr_u32(i - clusters));
      }
      // Sparse dependency on adjacent cluster
      if c > 0 && i % 5 == 0 {
        b.delta_edge(addr_u32(i), addr_u32(i - 1));
      }
    }
    b.finish()
  }

  #[test]
  fn order_smallest_first_places_lightest_claim_zero_and_preserves_tree() {
    // 1. On a layered dependency DAG, `order_smallest_first` MUST preserve F52
    // unidirectional DAG order (0 backward edges, exact cut/join volumes,
    // idempotent round-trip) rather than swapping dependent subtrees before
    // their dependencies.
    let profile = layered_modules_profile(48, 4);
    let bisection_cfg =
      ShardPlanConfig::with_target_shards(4).with_rebalance(false);
    let (base, _) = build_static_manifest(&profile, &bisection_cfg);
    assert_eq!(count_f52_backward_edges(&profile, &base), 0);
    let base_metrics = measure_partition_overhead(&profile, &base);

    let mut ordered = base.clone();
    let perm = ordered.order_smallest_first();
    assert_eq!(perm.len(), base.shards.len());
    assert_eq!(
      count_f52_backward_edges(&profile, &ordered),
      0,
      "order_smallest_first must preserve F52 DAG order"
    );

    // Exact bijection of shard payloads & preserved cross-ingress / join cost.
    assert_eq!(ordered.total_cross_ingress, base.total_cross_ingress);
    for (new_id, &old_id) in perm.iter().enumerate() {
      let sh_new = &ordered.shards[new_id];
      let sh_old = &base.shards[old_id as usize];
      assert_eq!(sh_new.id, new_id as u32);
      assert_eq!(sh_new.blocks, sh_old.blocks);
      assert_eq!(sh_new.foreign_blocks, sh_old.foreign_blocks);
      assert_eq!(sh_new.own_size, sh_old.own_size);
      assert_eq!(sh_new.cross_ingress, sh_old.cross_ingress);
      assert_eq!(sh_new.assumption_root, sh_old.assumption_root);
    }

    // Tree orientation preserves exact boundary cut and join merge volumes.
    let ord_metrics = measure_partition_overhead(&profile, &ordered);
    assert_eq!(
      ord_metrics.total_assumed_block_copies,
      base_metrics.total_assumed_block_copies
    );
    assert_eq!(
      ord_metrics.total_assumed_const_copies,
      base_metrics.total_assumed_const_copies
    );
    assert_eq!(
      ord_metrics.total_cross_ingress_bytes,
      base_metrics.total_cross_ingress_bytes
    );
    assert_eq!(ord_metrics.agg_join_count, base_metrics.agg_join_count);
    assert_eq!(
      ord_metrics.agg_join_assumed_block_inputs,
      base_metrics.agg_join_assumed_block_inputs
    );
    assert_eq!(
      ord_metrics.agg_join_assumed_byte_inputs,
      base_metrics.agg_join_assumed_byte_inputs
    );
    assert_eq!(
      ord_metrics.agg_join_discharged_blocks,
      base_metrics.agg_join_discharged_blocks
    );

    // Valid `.ixes` binary round-trip and idempotence.
    let decoded = ShardManifest::from_bytes(&ordered.to_bytes()).unwrap();
    assert_eq!(decoded, ordered);
    let second_perm = ordered.order_smallest_first();
    assert_eq!(
      second_perm,
      (0..ordered.shards.len() as u32).collect::<Vec<_>>()
    );

    // Tree-less fallback on a dependent DAG preserves F52 DAG order.
    let mut no_tree_dag = base.clone();
    no_tree_dag.tree = None;
    no_tree_dag.shards[2].measured_record_bytes = 10;
    no_tree_dag.shards[0].measured_record_bytes = 500;
    no_tree_dag.shards[1].measured_record_bytes = 200;
    no_tree_dag.shards[3].measured_record_bytes = 50;
    let no_tree_dag = no_tree_dag.into_smallest_first();
    assert_eq!(
      count_f52_backward_edges(&profile, &no_tree_dag),
      0,
      "tree-less order_smallest_first must preserve F52 DAG order"
    );

    // 2. On independent (disconnected) skewed clusters, `order_smallest_first`
    // places the globally lightest shard at Claim 0 (both with tree and in the
    // tree-less fallback).
    let mut indep_b = ProfileBuilder::new();
    for c in 0..4u32 {
      let sz = [4_000u32, 2_000, 500, 1_000][c as usize];
      for k in 0..4u32 {
        let idx = c * 4 + k;
        indep_b.block(
          addr_u32(idx),
          u64::from(sz) * 10,
          sz,
          1,
          ops(u64::from(sz) * 5),
        );
        if k > 0 {
          indep_b.delta_edge(addr_u32(idx), addr_u32(idx - 1));
        }
      }
    }
    let indep_profile = indep_b.finish();
    let (mut indep, _) = build_static_manifest(&indep_profile, &bisection_cfg);
    indep.order_smallest_first();
    assert_eq!(count_f52_backward_edges(&indep_profile, &indep), 0);
    let indep_c0 = ShardManifest::shard_work_estimate(&indep.shards[0]);
    for sh in &indep.shards {
      assert!(indep_c0 <= ShardManifest::shard_work_estimate(sh));
    }
    let mut indep_no_tree = indep.clone();
    indep_no_tree.tree = None;
    indep_no_tree.shards[2].measured_record_bytes = 10;
    indep_no_tree.shards[0].measured_record_bytes = 500;
    indep_no_tree.shards[1].measured_record_bytes = 200;
    indep_no_tree.shards[3].measured_record_bytes = 50;
    let indep_no_tree = indep_no_tree.into_smallest_first();
    assert_eq!(
      indep_no_tree
        .shards
        .iter()
        .map(ShardManifest::shard_work_estimate)
        .collect::<Vec<_>>(),
      vec![10, 50, 200, 500]
    );

    // Unmeasured shards apply RECORD_STORAGE_FACTOR so predicted work is on
    // the same byte scale as measured_record_bytes.
    let mut unmeasured = base.shards[0].clone();
    unmeasured.measured_record_bytes = 0;
    unmeasured.measured_peak_bytes = 0;
    let expected_scaled =
      (predicted_record_bytes(unmeasured.own_size, unmeasured.cross_ingress)
        as f64
        * RECORD_STORAGE_FACTOR)
        .round() as u64;
    assert_eq!(
      ShardManifest::shard_work_estimate(&unmeasured),
      expected_scaled
    );
  }

  #[test]
  fn f52_dag_order_holds_across_partition_rebalance_smallest_first_and_bisect_leaves()
   {
    let profile = layered_modules_profile(120, 6);
    for num_shards in [2usize, 3, 4, 8, 13] {
      for order in [ShardOrder::Bisection, ShardOrder::SmallestFirst] {
        let cfg = ShardPlanConfig::with_target_shards(num_shards)
          .with_balance(0.05)
          .with_rebalance(true)
          .with_order(order);
        let (manifest, _) = build_static_manifest(&profile, &cfg);
        assert_eq!(
          count_f52_backward_edges(&profile, &manifest),
          0,
          "num_shards={num_shards} order={order:?}: backward cross-shard edges"
        );
        assert_eq!(
          count_intra_shard_backward_edges(&profile, &manifest),
          0,
          "num_shards={num_shards} order={order:?}: intra-shard blocks not topo-ordered"
        );
        // Simulate F52 unidirectional join discharge to the root: root MUST have
        // ZERO remaining assumptions!
        let metrics = measure_partition_overhead(&profile, &manifest);
        assert_eq!(metrics.agg_join_count, num_shards - 1);
        let tree =
          manifest.tree.as_ref().expect("static manifest carries tree");
        let block_id_of: FxHashMap<&Address, u32> = profile
          .blocks()
          .iter()
          .enumerate()
          .map(|(i, b)| (&b.addr, i as u32))
          .collect();
        let leaf_sets: FxHashMap<u32, (FxHashSet<u32>, FxHashSet<u32>)> =
          manifest
            .shards
            .iter()
            .map(|sh| {
              let owned: FxHashSet<u32> =
                sh.blocks.iter().map(|a| block_id_of[a]).collect();
              let assumed: FxHashSet<u32> =
                sh.foreign_blocks.iter().map(|a| block_id_of[a]).collect();
              (sh.id, (owned, assumed))
            })
            .collect();
        let mut stats = JoinSimStats::default();
        let (_, root_assumed) =
          simulate_agg_joins(tree, &leaf_sets, &profile, &mut stats);
        assert!(
          root_assumed.is_empty(),
          "num_shards={num_shards} order={order:?}: root retained {} undischarged assumptions",
          root_assumed.len()
        );
      }
    }

    // Dynamic mid-run leaf bisection (`lanes.rs:1310`) + multi-arity `agg_plan`
    // MUST also preserve exact F52 DAG order (including splitting leaf 0, which
    // assigns a higher shard id to the right half of leaf 0 before leaf 1!).
    let cfg = ShardPlanConfig::with_target_shards(4)
      .with_rebalance(true)
      .with_order(ShardOrder::SmallestFirst);
    let (m0, _) = build_static_manifest(&profile, &cfg);
    let (m1, _) = m0.bisect_leaves(&profile, &[0, 2]).unwrap();
    assert_eq!(count_f52_backward_edges(&profile, &m1), 0);
    assert_eq!(count_intra_shard_backward_edges(&profile, &m1), 0);
    let (m2, _) = m1.bisect_leaves(&profile, &[0]).unwrap();
    assert_eq!(count_f52_backward_edges(&profile, &m2), 0);
    assert_eq!(count_intra_shard_backward_edges(&profile, &m2), 0);

    // Verify `agg_plan` preserves the tree's exact left-to-right leaf order
    // (even when leaf 0's new right sibling has shard ID > leaf 1).
    let tree = m2.tree.as_ref().unwrap();
    let mut expected_leaves = Vec::new();
    tree.collect_leaves(&mut expected_leaves);
    for arity in [2usize, 3, 4] {
      let plan = agg_plan(tree, arity);
      fn collect_plan_leaves(plan: &[FoldOp], idx: usize, out: &mut Vec<u32>) {
        match &plan[idx] {
          FoldOp::Leaf(id) => out.push(*id),
          FoldOp::Agg(ch) => {
            for &c in ch {
              collect_plan_leaves(plan, c, out);
            }
          },
        }
      }
      let mut got_leaves = Vec::new();
      collect_plan_leaves(&plan, plan.len() - 1, &mut got_leaves);
      assert_eq!(
        got_leaves, expected_leaves,
        "agg_plan(arity={arity}) scrambled F52 left-to-right leaf order"
      );
    }
  }

  #[test]
  fn shard_plan_config_resolves_count_and_size_thresholds() {
    let profile = layered_modules_profile(48, 4);
    let env_bytes = static_env_bytes(&profile) as u64;

    assert_eq!(
      ShardPlanConfig::with_target_shards(6).resolve_num_shards(&profile),
      6
    );
    // Caps at profile.num_blocks()
    assert_eq!(
      ShardPlanConfig::with_target_shards(500).resolve_num_shards(&profile),
      profile.num_blocks()
    );
    // Owned-byte threshold resolves via ceil(env_bytes / threshold)
    let quarter = (env_bytes / 4).max(1);
    let by_owned = ShardPlanConfig::with_max_owned_bytes(quarter)
      .resolve_num_shards(&profile);
    assert!((4..=5).contains(&by_owned), "got {by_owned}");
    // Record-byte threshold matches gpu_seed_shards
    let share = 1usize << 24;
    assert_eq!(
      ShardPlanConfig::with_max_record_bytes(share as u64)
        .resolve_num_shards(&profile),
      gpu_seed_shards(&profile, share)
    );

    // End-to-end report with SmallestFirst ordering
    let cfg = ShardPlanConfig::with_target_shards(6)
      .with_balance(0.05)
      .with_order(ShardOrder::SmallestFirst);
    let (manifest, report) =
      shard_static_with_config(&profile, &cfg, None).unwrap();
    assert_eq!(manifest.shards.len(), 6);
    assert!(report.contains("order=SmallestFirst"));
    assert!(report.contains("channel8:"));
    let m = measure_partition_overhead(&profile, &manifest);
    assert_eq!(count_f52_backward_edges(&profile, &manifest), 0);
    assert_eq!(count_intra_shard_backward_edges(&profile, &manifest), 0);
    assert!(manifest.shards[0].foreign_blocks.is_empty());
    assert!(
      m.claim0_predicted_record_bytes >= m.min_predicted_record_bytes
        && m.claim0_predicted_record_bytes <= m.max_predicted_record_bytes
    );
  }

  #[test]
  fn partition_overhead_sweep_quantifies_3_6_9_12_channel8_cut() {
    let profile = layered_modules_profile(60, 6);
    let cfg = ShardPlanConfig::default()
      .with_balance(0.05)
      .with_order(ShardOrder::SmallestFirst);
    let counts = [3usize, 6, 9, 12];
    let results = sweep_shard_counts(&profile, &counts, &cfg);
    assert_eq!(results.len(), 4);

    let total_consts: u64 =
      profile.blocks().iter().map(|b| u64::from(b.const_count)).sum();
    let total_bytes: u64 =
      profile.blocks().iter().map(|b| u64::from(b.serialized_size)).sum();

    let mut all_metrics = Vec::with_capacity(results.len());
    for (&k, (manifest, m)) in counts.iter().zip(results) {
      assert_eq!(manifest.shards.len(), k);
      assert_eq!(m.nonempty_shards, k);
      assert_eq!(m.total_blocks, profile.num_blocks());
      assert_eq!(m.total_consts, total_consts);
      assert_eq!(m.total_own_bytes, total_bytes);
      assert_eq!(count_f52_backward_edges(&profile, &manifest), 0);
      assert_eq!(count_intra_shard_backward_edges(&profile, &manifest), 0);
      assert!(manifest.shards[0].foreign_blocks.is_empty());
      assert!(
        m.claim0_predicted_record_bytes >= m.min_predicted_record_bytes
          && m.claim0_predicted_record_bytes <= m.max_predicted_record_bytes
      );
      assert_eq!(m.agg_join_count, k - 1);
      assert!(m.distinct_boundary_blocks <= m.total_blocks);
      assert!(
        m.total_assumed_block_copies >= m.distinct_boundary_blocks as u64
      );
      assert!(m.total_assumed_const_copies >= m.distinct_boundary_consts);
      assert!(m.total_cross_ingress_bytes >= m.distinct_boundary_bytes);
      assert!(m.cross_byte_overhead_ratio >= 0.0);
      assert!(m.cross_const_duplication_ratio >= 0.0);
      assert!(m.agg_join_assumed_block_inputs >= m.total_assumed_block_copies);
      // Every sealed manifest round-trips cleanly.
      assert_eq!(
        ShardManifest::from_bytes(&manifest.to_bytes()).unwrap(),
        manifest
      );
      all_metrics.push(m);
    }

    // Finer partitioning shrinks Claim-0 startup work while increasing joins.
    assert!(
      all_metrics[3].claim0_predicted_record_bytes
        < all_metrics[0].claim0_predicted_record_bytes,
      "12-shard Claim 0 ({}) should be smaller than 3-shard Claim 0 ({})",
      all_metrics[3].claim0_predicted_record_bytes,
      all_metrics[0].claim0_predicted_record_bytes,
    );
    assert!(
      all_metrics[3].total_assumed_const_copies
        >= all_metrics[0].total_assumed_const_copies
    );

    let table = format_partition_sweep(&all_metrics);
    assert!(table.contains("c0_rec(GiB)"));
    assert!(table.contains("ch8_consts"));
    for k in counts {
      assert!(
        table.contains(&format!("{k:>6} |")),
        "missing row for {k}:\n{table}"
      );
    }
  }

  #[test]
  fn shard_order_and_target_shards_env_parsers() {
    assert_eq!(ShardOrder::parse(None).unwrap(), ShardOrder::SmallestFirst);
    assert_eq!(ShardOrder::parse(Some("")).unwrap(), ShardOrder::SmallestFirst);
    assert_eq!(
      ShardOrder::parse(Some(" smallest-first ")).unwrap(),
      ShardOrder::SmallestFirst
    );
    assert_eq!(
      ShardOrder::parse(Some("SMALLEST_FIRST")).unwrap(),
      ShardOrder::SmallestFirst
    );
    assert_eq!(
      ShardOrder::parse(Some("smallest")).unwrap(),
      ShardOrder::SmallestFirst
    );
    assert_eq!(
      ShardOrder::parse(Some("bisection")).unwrap(),
      ShardOrder::Bisection
    );
    assert_eq!(
      ShardOrder::parse(Some("LEGACY")).unwrap(),
      ShardOrder::Bisection
    );
    assert!(ShardOrder::parse(Some("random")).is_err());

    assert_eq!(parse_target_shards(None).unwrap(), None);
    assert_eq!(parse_target_shards(Some("  ")).unwrap(), None);
    assert_eq!(parse_target_shards(Some("6")).unwrap(), Some(6));
    assert_eq!(parse_target_shards(Some(" 9 ")).unwrap(), Some(9));
    assert!(parse_target_shards(Some("0")).is_err());
    assert!(parse_target_shards(Some("-3")).is_err());
    assert!(parse_target_shards(Some("abc")).is_err());
  }

  #[test]
  fn record_storage_factor_is_backend_aware_for_ixvm_a_vs_ixvm_c() {
    assert!(
      (record_storage_factor(false) - RECORD_STORAGE_FACTOR).abs() < 1e-12
    );
    assert!(
      (record_storage_factor(true) - IXVM_A_RECORD_STORAGE_FACTOR).abs()
        < 1e-12
    );
    assert!((RECORD_STORAGE_FACTOR - 2.80).abs() < 1e-12);
    assert!((IXVM_A_RECORD_STORAGE_FACTOR - 0.65).abs() < 1e-12);
    assert!(RECORD_STORAGE_FACTOR > IXVM_A_RECORD_STORAGE_FACTOR);

    let gib = 1usize << 30;
    let workspace = 26_088_568_116usize;
    let RecordShare { share, .. } = record_share(180 * gib, workspace, 1);
    let target_env_bytes =
      ((9.0 * share as f64) / RECORD_BYTES_PER_OWNED_BYTE).round() as u32;
    let per_block = (target_env_bytes / 100).max(1);
    let mut builder = ProfileBuilder::new();
    for i in 0..100u32 {
      builder.block(
        addr_u32(i),
        u64::from(per_block) * 10,
        per_block,
        1,
        ops(0),
      );
    }
    let profile = builder.finish();

    let c_shards = gpu_seed_shards_with_factor(
      &profile,
      share,
      record_storage_factor(false),
    );
    let a_shards =
      gpu_seed_shards_with_factor(&profile, share, record_storage_factor(true));
    assert!(
      c_shards > a_shards,
      "64B B2M16 IxVM-C ({c_shards}) should seed finer than compact IxVM-A ({a_shards})"
    );
    assert!((24..=27).contains(&c_shards), "got {c_shards}");
    assert!((5..=7).contains(&a_shards), "got {a_shards}");

    let cfg_c =
      ShardPlanConfig::with_max_record_bytes(share as u64).with_ixvm_a(false);
    let cfg_a =
      ShardPlanConfig::with_max_record_bytes(share as u64).with_ixvm_a(true);
    assert_eq!(cfg_c.resolve_num_shards(&profile), c_shards);
    assert_eq!(cfg_a.resolve_num_shards(&profile), a_shards);
  }

  #[test]
  fn static_block_profile_includes_lit_implicit_role_edges() {
    use crate::constant::{Axiom, Constant};
    use crate::env::RoleBinding;
    use crate::expr::Expr;
    use crate::role_table::{Role, RoleTable};
    use std::sync::Arc;

    let mut env = IxonEnv::new();
    let string_mk = Address::hash(b"shard-lit-string-mk");
    let str_user = Address::hash(b"shard-lit-str-user");
    let str_blob = Address::hash(b"shard-lit-str-blob");

    env.store_const(
      string_mk.clone(),
      Constant::with_tables(
        IxonCI::Axio(Axiom {
          is_unsafe: false,
          lvls: 0,
          typ: Arc::new(Expr::Sort(0)),
        }),
        vec![],
        vec![],
        vec![],
      ),
    );
    env.store_const(
      str_user.clone(),
      Constant::with_tables(
        IxonCI::Axio(Axiom {
          is_unsafe: false,
          lvls: 0,
          typ: Arc::new(Expr::Str(0)),
        }),
        vec![],
        vec![str_blob],
        vec![],
      ),
    );
    let table_bytes = RoleTable {
      version: 0,
      bound: vec![(Role::StringOfList, string_mk.clone())],
      evidence: vec![],
    }
    .to_bytes()
    .expect("encode role table");
    env.role_binding = Some(RoleBinding {
      address: Address::hash(&table_bytes),
      bytes: table_bytes.into(),
    });

    let profile = static_block_profile(&env);
    let idx_of = |a: &Address| -> u32 {
      (0..profile.num_blocks() as u32)
        .find(|&i| profile.block(i).addr == *a)
        .expect("block present")
    };
    let u_id = idx_of(&str_user);
    let smk_id = idx_of(&string_mk);
    assert!(
      profile.producers(u_id).contains(&smk_id),
      "Expr::Str block must depend on String.mk block in static_block_profile"
    );
  }

  #[test]
  fn static_block_profile_multi_signal_and_mega_decl_isolation() {
    use crate::constant::{Axiom, Constant, DefKind, Definition};
    use crate::env::RoleBinding;
    use crate::expr::Expr;
    use crate::role_table::{Role, RoleTable};
    use ix_common::env::DefinitionSafety;
    use std::sync::Arc;

    let mut env = IxonEnv::new();
    let nat_mul = Address::hash(b"mega-nat-mul");
    env.store_const(
      nat_mul.clone(),
      Constant::with_tables(
        IxonCI::Axio(Axiom {
          is_unsafe: false,
          lvls: 0,
          typ: Arc::new(Expr::Sort(0)),
        }),
        vec![],
        vec![],
        vec![],
      ),
    );
    let table_bytes = RoleTable {
      version: 0,
      bound: vec![(Role::NatMul, nat_mul.clone())],
      evidence: vec![],
    }
    .to_bytes()
    .expect("encode role table");
    env.role_binding = Some(RoleBinding {
      address: Address::hash(&table_bytes),
      bytes: table_bytes.into(),
    });

    // 256-byte (32-limb, 2048-bit) Nat literal combined with Nat.mul head.
    let big_blob = vec![0xFFu8; 256];
    let blob_addr = env.store_blob(big_blob);
    let big_decl = Address::hash(b"mega-nat-decl");
    env.store_const(
      big_decl.clone(),
      Constant::with_tables(
        IxonCI::Defn(Definition {
          kind: DefKind::Definition,
          safety: DefinitionSafety::Safe,
          asserts: Default::default(),
          lvls: 0,
          typ: Arc::new(Expr::Sort(0)),
          value: Arc::new(Expr::App(
            Arc::new(Expr::Ref(1, vec![])),
            Arc::new(Expr::Nat(0)),
          )),
        }),
        vec![],
        vec![blob_addr, nat_mul],
        vec![],
      ),
    );

    // Sharing chain doubling 30 times => log2_tree_size >= 30 >= 28.
    let mut sharing = vec![Arc::new(Expr::Var(0))];
    for i in 0..30u64 {
      sharing.push(Arc::new(Expr::App(
        Arc::new(Expr::Share(i)),
        Arc::new(Expr::Share(i)),
      )));
    }
    let deep_decl = Address::hash(b"mega-dag-decl");
    env.store_const(
      deep_decl.clone(),
      Constant::with_tables(
        IxonCI::Axio(Axiom {
          is_unsafe: false,
          lvls: 0,
          typ: Arc::new(Expr::Share(30)),
        }),
        sharing,
        vec![],
        vec![],
      ),
    );

    let profile = static_block_profile(&env);
    let idx_of = |a: &Address| -> u32 {
      (0..profile.num_blocks() as u32)
        .find(|&i| profile.block(i).addr == *a)
        .expect("block present")
    };
    let big_id = idx_of(&big_decl);
    let deep_id = idx_of(&deep_decl);
    let big_sig = profile.cost_signals(big_id);
    let deep_sig = profile.cost_signals(deep_id);
    // 2048-bit Nat literal with reduction head is a genuine mega-declaration.
    assert!(big_sig.max_nat_limbs >= 32);
    assert!(big_sig.has_reduce);
    assert!(profile.is_mega_isolated(big_id, DEFAULT_TARGET_TRACE_CELLS));
    assert!(profile.block(big_id).nat_arith >= 32 * 32);
    // A tiny 31-node DAG with unshared log2_tree_size >= 30 MUST NOT trigger
    // mega-decl isolation or forge `whnf >= 1 << 28` / `u64::MAX` weights!
    assert!(deep_sig.log2_tree_size >= 28);
    assert!(deep_sig.dag_nodes < MEGA_DECL_MIN_DAG_NODES);
    assert!(!profile.is_mega_isolated(deep_id, DEFAULT_TARGET_TRACE_CELLS));
    assert_eq!(profile.block(deep_id).whnf, 0);
    // Explicit DAG-gated check: only when dag_nodes >= MEGA_DECL_MIN_DAG_NODES
    // does log2_tree_size >= 28 trigger isolation.
    let huge_dag_sig = BlockCostSignals {
      dag_nodes: MEGA_DECL_MIN_DAG_NODES,
      max_nat_limbs: 0,
      log2_tree_size: 30,
      est_trace_log2: 26,
      has_reduce: false,
    };
    assert!(is_mega_decl_isolated(
      huge_dag_sig,
      estimated_trace_cells(huge_dag_sig),
      DEFAULT_TARGET_TRACE_CELLS,
    ));
  }

  #[test]
  fn waterfill_prevents_u64_max_outliers_from_collapsing_shards() {
    // Adversarial reproduction of the Mathlib-512 / InitStd-96 bug:
    // 640 normal blocks + 120 extreme outlier blocks (`whnf = u64::MAX` ->
    // `vweight = u64::MAX`) partitioned into 32 shards. Water-filling +
    // clamped weights in `rec_dag_bisect` MUST keep shard sizes balanced
    // (never collapsing normal blocks into 1-3 monster shards) and preserve
    // 0 F52 backward edges.
    let mut b = ProfileBuilder::new();
    let total_blocks = 760u32;
    for i in 0..total_blocks {
      let is_outlier = i % 6 == 0 && i < 720;
      let o = if is_outlier {
        OpCounts {
          subst_nodes: 2_000,
          whnf_calls: u64::MAX / 2,
          ..OpCounts::default()
        }
      } else {
        ops(2_000)
      };
      b.block(addr_u32(i), 2_000, 2_000, 1, o);
      if i > 0 {
        b.delta_edge(addr_u32(i), addr_u32(i - 1));
      }
    }
    let profile = b.finish();
    let h = Hypergraph::from_profile(&profile);
    let (shard_of, tree) = h.partition_with_tree(32, 0.05);
    let manifest = ShardManifest::build(&profile, &shard_of, 32).with_tree(tree);
    assert_eq!(count_f52_backward_edges(&profile, &manifest), 0);
    let mut sizes: Vec<u64> =
      manifest.shards.iter().map(|s| s.own_size).collect();
    sizes.sort_unstable();
    let p50 = sizes[sizes.len() / 2].max(1);
    let max = *sizes.last().unwrap();
    let ratio = max as f64 / p50 as f64;
    assert!(
      ratio < 2.5,
      "outlier weights collapsed shards: min={} p50={p50} max={max} ratio={ratio:.2}x",
      sizes[0]
    );
  }

  #[test]
  fn merge_outside_logic_only_shards_guarantees_zero_unsafe_shards_and_f52() {
    use crate::constant::{Axiom, Constant};
    use crate::expr::Expr;
    use std::sync::Arc;

    let env = IxonEnv::new();
    // 16 safe blocks + 16 unsafe blocks in a DAG chain.
    let mut prev: Option<Address> = None;
    for i in 0..32u32 {
      let a = Address::hash(&format!("unsafe-shard-test-{i}").into_bytes());
      let is_unsafe = i >= 16;
      let refs = prev.iter().cloned().collect();
      let typ = if prev.is_some() {
        Arc::new(Expr::App(Arc::new(Expr::Ref(0, vec![])), Arc::new(Expr::Sort(0))))
      } else {
        Arc::new(Expr::Sort(0))
      };
      env.store_const(
        a.clone(),
        Constant::with_tables(
          IxonCI::Axio(Axiom { is_unsafe, lvls: 0, typ }),
          vec![],
          refs,
          vec![],
        ),
      );
      prev = Some(a);
    }
    let profile = static_block_profile(&env);
    let cfg = ShardPlanConfig::with_target_shards(8)
      .with_rebalance(true)
      .with_order(ShardOrder::SmallestFirst);
    let (manifest, _) = build_static_manifest(&profile, &cfg);
    assert!(manifest.tree.is_some());
    assert_eq!(count_f52_backward_edges(&profile, &manifest), 0);
    let id_of: FxHashMap<&Address, u32> = profile
      .blocks()
      .iter()
      .enumerate()
      .map(|(i, b)| (&b.addr, i as u32))
      .collect();
    for sh in &manifest.shards {
      assert!(!sh.blocks.is_empty());
      let safe_count = sh
        .blocks
        .iter()
        .filter(|a| !profile.is_outside_logic(id_of[*a]))
        .count();
      assert!(
        safe_count > 0,
        "shard {} had 0 claimable blocks ({} total)",
        sh.id,
        sh.blocks.len()
      );
    }
  }

  #[test]
  fn ixprof_v2_overlay_drives_balanced_dag_sharding() {
    let base = layered_modules_profile(64, 4);
    // Build an empirical `.ixprof` v2 where the second half of blocks are 4x
    // heavier in real WHNF steps, round-trip through `.ixprof` v2 bytes, and
    // verify `build_manifest_with_ixprof` balances empirical work cleanly.
    let mut emp_b = ProfileBuilder::new();
    for i in 0..base.num_blocks() as u32 {
      let b = base.block(i);
      let whnf = if i >= 32 { 400 } else { 100 };
      emp_b.block(
        b.addr.clone(),
        whnf * 10,
        b.serialized_size,
        b.const_count,
        OpCounts { subst_nodes: 50, whnf_calls: whnf, ..OpCounts::default() },
      );
    }
    let emp_bytes = emp_b.finish().to_bytes();
    let overlaid = base.with_ixprof_bytes(&emp_bytes).unwrap();
    assert!(overlaid.has_empirical_ops());
    assert_eq!(overlaid.num_edges(), base.num_edges());
    let emp = BlockProfile::from_bytes(&emp_bytes).unwrap();
    let cfg = ShardPlanConfig::with_target_shards(4)
      .with_rebalance(true)
      .with_order(ShardOrder::Bisection);
    let (manifest, moves) =
      build_manifest_with_ixprof(&base, Some(&emp), &cfg);
    assert_eq!(moves, 0, "empirical profile skips byte-only static rebalance");
    assert_eq!(manifest.shards.len(), 4);
    assert_eq!(count_f52_backward_edges(&base, &manifest), 0);
    // Heavier second half (32..64) should receive more shards / fewer blocks per shard.
    assert!(manifest.shards[0].blocks.len() > manifest.shards[3].blocks.len());
  }

  #[test]
  fn rebalance_static_ignores_outside_logic_blocks_and_balances_claimable_work() {
    let mut b = ProfileBuilder::new();
    // 10 claimable blocks of 10 KB each, plus 1 giant 500 KB outside-logic block.
    for i in 0..10u8 {
      b.block(
        addr(100 + i),
        10_000,
        10_000,
        1,
        OpCounts { subst_nodes: 10_000, ..OpCounts::default() },
      );
    }
    b.block(addr(200), 500_000, 500_000, 1, OpCounts::default());
    let mut p = b.finish();
    p.outside_logic = vec![false; 11];
    p.outside_logic[10] = true;

    // Place the giant outside-logic block on shard 0 alongside only 1 claimable block,
    // and dump 9 claimable blocks onto shard 1.
    let mut shard_of = vec![1u32; 11];
    shard_of[0] = 0;
    shard_of[10] = 0;
    assert_eq!(static_block_owned_weight(&p, 10), 0.0);

    let moves = rebalance_static(&p, &mut shard_of, 2);
    assert!(moves >= 3, "expected rebalance to move claimable blocks into shard 0, got {moves}");
    let s0_claimable = (0..10).filter(|&i| shard_of[i] == 0).count();
    let s1_claimable = (0..10).filter(|&i| shard_of[i] == 1).count();
    assert!(
      s0_claimable.abs_diff(s1_claimable) <= 1,
      "outside-logic block must not skew claimable balance: s0={s0_claimable}, s1={s1_claimable}"
    );
  }

  #[test]
  fn rebalance_static_pulls_across_non_adjacent_shards_into_cold() {
    let mut b = ProfileBuilder::new();
    // Shard 0 (hot, unmovable): 1 giant block (len==1 so hot cannot shed).
    b.block(addr(1), 120_000, 120_000, 1, OpCounts::default());
    // Shard 1 (warm donor, non-adjacent to cold shard 3): 6 blocks of 10 KB.
    for i in 0..6u8 {
      b.block(addr(10 + i), 10_000, 10_000, 1, OpCounts::default());
    }
    // Shard 2 (adjacent to cold, unmovable len==1): 1 block of 35 KB.
    b.block(addr(20), 35_000, 35_000, 1, OpCounts::default());
    // Shard 3 (cold): 1 block of 10 KB.
    b.block(addr(30), 10_000, 10_000, 1, OpCounts::default());
    let p = b.finish();
    let mut shard_of = vec![0, 1, 1, 1, 1, 1, 1, 2, 3];
    let before = static_predicted_costs(&p, &shard_of, 4);
    let moves = rebalance_static(&p, &mut shard_of, 4);
    let after = static_predicted_costs(&p, &shard_of, 4);
    assert!(moves >= 2, "expected non-adjacent donor moves into shard 3, got {moves}");
    assert!(
      after[3] > before[3],
      "cold shard 3 should receive work from non-adjacent shard 1: before={before:?} after={after:?}"
    );
    let manifest = ShardManifest::build(&p, &shard_of, 4);
    assert_eq!(count_f52_backward_edges(&p, &manifest), 0);
  }

  #[test]
  fn static_block_owned_weight_penalizes_reduce_nat_and_dag_outliers() {
    let mut b = ProfileBuilder::new();
    b.block(addr(1), 10_000, 10_000, 1, OpCounts::default());
    b.block(addr(2), 10_000, 10_000, 1, OpCounts::default());
    b.block(addr(3), 10_000, 10_000, 1, OpCounts::default());
    let mut p = b.finish();
    p.cost_signals = vec![
      BlockCostSignals {
        dag_nodes: 2_000,
        max_nat_limbs: 1,
        log2_tree_size: 12,
        est_trace_log2: 20,
        has_reduce: false,
      },
      BlockCostSignals {
        dag_nodes: 20_000,
        max_nat_limbs: 1,
        log2_tree_size: 18,
        est_trace_log2: 24,
        has_reduce: true,
      },
      BlockCostSignals {
        dag_nodes: 2_000,
        max_nat_limbs: 16,
        log2_tree_size: 12,
        est_trace_log2: 25,
        has_reduce: true,
      },
    ];
    let w_plain = static_block_owned_weight(&p, 0);
    let w_dag_reduce = static_block_owned_weight(&p, 1);
    let w_nat_reduce = static_block_owned_weight(&p, 2);
    assert!(w_dag_reduce > w_plain * 4.0, "w_dag_reduce={w_dag_reduce} w_plain={w_plain}");
    assert!(w_nat_reduce > w_plain * 5.0, "w_nat_reduce={w_nat_reduce} w_plain={w_plain}");
    // `block_step_cost` also accounts for `nat_arith`.
    let e0 = BlockEntry {
      addr: addr(10),
      heartbeats: 0,
      serialized_size: 100,
      const_count: 1,
      subst: 100,
      whnf: 0,
      def_eq: 0,
      nat_arith: 0,
      intern: 0,
    };
    let mut e1 = e0.clone();
    e1.nat_arith = 256;
    assert_eq!(block_step_cost(&e1) - block_step_cost(&e0), 256 * COST_PER_NAT_ARITH);
  }
}
