//! Aggregation plan and machine-derived resource sizing defaults.
//!
//! ### Resource-Sizing Principles
//! - **Detect, then derive:** effective host RAM `H` is `min(MemTotal, cgroup limit)`
//!   (`crates/record-pool/src/host.rs`, ignoring fluctuating `MemAvailable`); usable
//!   cores `C` come from `sched_getaffinity`; visible GPUs `G` and free VRAM `D`
//!   come from CUDA (`G = 0` on CPU-only hosts).
//! - **Joint host/device budget:** host budget is `B = 0.8 * H - R` (one 20% OS/allocator
//!   reserve after resident program/key bytes `R`); GPU cell ceiling is
//!   `c_dev = max{c : Dev(c) <= 0.85 * D}` (`∞` on CPU). Record memory is enforced at
//!   runtime via `RecordPool` reservations plus the live OS `VmRSS` guard in `lanes.rs`;
//!   prover workspaces and device peaks follow calibrated monotone models.
//! - **Lanes & executor cap:** `L = G` (or `1` on CPU), defaulting to
//!   `min(max(C / L, 1), EXECUTIONS_PER_GPU)` (`EXECUTIONS_PER_GPU = 3`) concurrent
//!   CPU executors per GPU lane so many-core hosts do not thrash `RecordPool`.
//! - Explicit CLI flags (`--max-ram`, `--exec-jobs`, `--lanes`, `--jobs`,
//!   `--shard-rows`) always override derived defaults.

use crate::{
  GIB,
  backend::Identity,
  prepare::PreparedRun,
  protocol::{ChildKind, quad_shape_code, shape_code, structural_shape_code},
  statement::Statement,
};
use ix_common::address::Address;
use ixon::shard::AggNode;
use rustc_hash::FxHashMap;
use std::{ops::Deref, sync::Arc};

pub const WRAP_RAM_BYTES: usize = 195 * GIB;

pub const STRUCTURAL_RAM_BYTES: usize = 195 * GIB;

pub const RAW_SHARD_RAM_BYTES: usize = 4 * GIB;

pub const DIRECT_RAM_BYTES: usize = 390 * GIB;

pub const MIXED_RAM_BYTES: usize = 340 * GIB;

pub const FLAT_RAM_PER_SUBJECT: usize = 1024 * 1024;

/// How 2-level binary subtrees `Join(Join(c0, c1), Join(c2, c3))` are
/// collapsed into 4-child [`PlanOp::QuadJoin`] operations (Shapes `19` flat /
/// `20` structural).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum QuadJoinMode {
  /// Binary 2-child joins only (Shapes `2..9`).
  Off,
  /// 4-child quad joins at bottom layers `D1..D2` while keeping top levels
  /// binary so the root proof stays compact (`9–14` trace shards for fast
  /// `< 500 KiB` `CertiWHIR` shrink).
  #[default]
  Hybrid,
  /// 4-child quad joins all the way to the root whenever a complete 2-level
  /// binary subtree exists.
  Full,
  /// Top-aligned 4-child quad joins (`depth_from_root % 2 == 0`): on an
  /// 8-leaf odd-depth tree, keeps level-1 joins binary (compact host records)
  /// and collapses the top 2 levels into a single 4-child quad root join!
  Top,
}

impl QuadJoinMode {
  pub fn parse(raw: &str) -> Result<Self, String> {
    match raw.trim().to_ascii_lowercase().as_str() {
      "off" | "none" | "0" | "binary" => Ok(Self::Off),
      "hybrid" => Ok(Self::Hybrid),
      "full" | "all" => Ok(Self::Full),
      "top" => Ok(Self::Top),
      other => Err(format!(
        "invalid quad-joins mode {other:?} (expected off, hybrid, full, or top)"
      )),
    }
  }

  pub const fn as_str(self) -> &'static str {
    match self {
      Self::Off => "off",
      Self::Hybrid => "hybrid",
      Self::Full => "full",
      Self::Top => "top",
    }
  }
}

/// Resolve an optional quad-join mode against backend capability.
///
/// - `None` (default): enables [`QuadJoinMode::Hybrid`] when the backend
///   exports Shapes `19`/`20`, otherwise falls back cleanly to
///   [`QuadJoinMode::Off`].
/// - `Some(QuadJoinMode::Off)`: always binary.
/// - `Some(QuadJoinMode::Hybrid | QuadJoinMode::Full)`: fails closed if the
///   backend lacks Shapes `19`/`20`.
pub fn resolve_quad_joins(
  requested: Option<QuadJoinMode>,
  supports_quad_joins: bool,
) -> Result<QuadJoinMode, String> {
  match (requested, supports_quad_joins) {
    (Some(QuadJoinMode::Off), _) => Ok(QuadJoinMode::Off),
    (Some(mode), true) => Ok(mode),
    (Some(mode), false) => Err(format!(
      "quad-arity joins (--quad-joins {}) requested, but the loaded aggregation artifact does not export Shapes 19/20 (AggregationV7::aggr_quad_v7 / aggr_quad_structural_v7)",
      mode.as_str()
    )),
    (None, true) => Ok(QuadJoinMode::Hybrid),
    (None, false) => Ok(QuadJoinMode::Off),
  }
}

/// Stack-backed child slot list of a [`PlanOp`] (0 for leaves, 2 for binary
/// joins, 4 for quad joins).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PlanChildren {
  slots: [usize; 4],
  len: usize,
}

impl PlanChildren {
  pub const fn empty() -> Self {
    Self { slots: [0; 4], len: 0 }
  }

  pub const fn pair(left: usize, right: usize) -> Self {
    Self { slots: [left, right, 0, 0], len: 2 }
  }

  pub const fn quad(children: [usize; 4]) -> Self {
    Self { slots: children, len: 4 }
  }

  pub fn from_slice(slice: &[usize]) -> Self {
    debug_assert!(slice.len() <= 4);
    let mut slots = [0usize; 4];
    let len = slice.len().min(4);
    slots[..len].copy_from_slice(&slice[..len]);
    Self { slots, len }
  }

  pub fn as_slice(&self) -> &[usize] {
    &self.slots[..self.len]
  }
}

impl Deref for PlanChildren {
  type Target = [usize];

  fn deref(&self) -> &Self::Target {
    self.as_slice()
  }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlanOp {
  Leaf(usize),
  Join(usize, usize),
  QuadJoin([usize; 4]),
}

impl PlanOp {
  pub const fn is_join(self) -> bool {
    !matches!(self, Self::Leaf(_))
  }

  pub const fn children(self) -> PlanChildren {
    match self {
      Self::Leaf(_) => PlanChildren::empty(),
      Self::Join(left, right) => PlanChildren::pair(left, right),
      Self::QuadJoin(children) => PlanChildren::quad(children),
    }
  }
}

#[derive(Debug)]
pub struct StatementSpec {
  pub op: PlanOp,
  pub statement: Arc<Statement>,
  pub subject_count: usize,
  pub structural: bool,
}

#[derive(Debug)]
pub struct SlotSpec<C> {
  pub op: PlanOp,
  pub statement: Arc<Statement>,
  pub subject_count: usize,
  pub structural: bool,
  pub kind: ChildKind,
  pub shape: Option<u8>,
  pub outer_claim: C,
  pub cache_key: Address,
  pub ram_bytes: usize,
}

pub fn build_plan(
  tree: &AggNode,
  shard_by_id: &FxHashMap<u32, usize>,
  out: &mut Vec<PlanOp>,
) -> Result<usize, String> {
  match tree {
    AggNode::Leaf(id) => {
      let shard = shard_by_id.get(id).copied().ok_or_else(|| {
        format!("aggregate tree references missing shard {id}")
      })?;
      let index = out.len();
      out.push(PlanOp::Leaf(shard));
      Ok(index)
    },
    AggNode::Internal(left, right) => {
      let left_index = build_plan(left, shard_by_id, out)?;
      let right_index = build_plan(right, shard_by_id, out)?;
      let index = out.len();
      out.push(PlanOp::Join(left_index, right_index));
      Ok(index)
    },
  }
}

enum CollapsedNode {
  Finalized { slot: usize, subject_count: usize, quad_layers: usize },
  PendingBinary {
    left: usize,
    right: usize,
    subject_count: usize,
    structural: bool,
    quad_layers: usize,
  },
}

fn flush_collapsed(
  node: CollapsedNode,
  out: &mut Vec<PlanOp>,
) -> (usize, usize, usize) {
  match node {
    CollapsedNode::Finalized { slot, subject_count, quad_layers } => {
      (slot, subject_count, quad_layers)
    },
    CollapsedNode::PendingBinary {
      left,
      right,
      subject_count,
      quad_layers,
      ..
    } => {
      let slot = out.len();
      out.push(PlanOp::Join(left, right));
      (slot, subject_count, quad_layers)
    },
  }
}

/// Build a post-order aggregation plan, collapsing complete 2-level binary
/// subtrees `Join(Join(c0, c1), Join(c2, c3))` into `PlanOp::QuadJoin`
/// according to `mode` while preserving bit-exact root-claim parity across
/// `structural_above`.
pub fn build_plan_with_quad(
  tree: &AggNode,
  shard_by_id: &FxHashMap<u32, usize>,
  subject_count_by_shard: Option<&[usize]>,
  structural_above: usize,
  mode: QuadJoinMode,
  out: &mut Vec<PlanOp>,
) -> Result<usize, String> {
  if mode == QuadJoinMode::Off {
    return build_plan(tree, shard_by_id, out);
  }
  #[allow(clippy::too_many_arguments)]
  fn go(
    tree: &AggNode,
    depth_from_root: usize,
    shard_by_id: &FxHashMap<u32, usize>,
    subject_count_by_shard: Option<&[usize]>,
    structural_above: usize,
    mode: QuadJoinMode,
    out: &mut Vec<PlanOp>,
  ) -> Result<CollapsedNode, String> {
    match tree {
      AggNode::Leaf(id) => {
        let shard = shard_by_id.get(id).copied().ok_or_else(|| {
          format!("aggregate tree references missing shard {id}")
        })?;
        let slot = out.len();
        out.push(PlanOp::Leaf(shard));
        let subject_count = subject_count_by_shard.map_or(1, |s| s[shard]);
        Ok(CollapsedNode::Finalized { slot, subject_count, quad_layers: 0 })
      },
      AggNode::Internal(left, right) => {
        let l = go(
          left,
          depth_from_root + 1,
          shard_by_id,
          subject_count_by_shard,
          structural_above,
          mode,
          out,
        )?;
        let r = go(
          right,
          depth_from_root + 1,
          shard_by_id,
          subject_count_by_shard,
          structural_above,
          mode,
          out,
        )?;
        if let (
          CollapsedNode::PendingBinary {
            left: c0,
            right: c1,
            subject_count: lc,
            structural: ls,
            quad_layers: lq,
          },
          CollapsedNode::PendingBinary {
            left: c2,
            right: c3,
            subject_count: rc,
            structural: rs,
            quad_layers: rq,
          },
        ) = (&l, &r)
        {
          let subject_count = lc.saturating_add(*rc);
          let structural = subject_count > structural_above;
          let cand_quad_layer = 1 + (*lq).max(*rq);
          let mode_allows = match mode {
            QuadJoinMode::Off => false,
            QuadJoinMode::Full => true,
            QuadJoinMode::Top => depth_from_root.is_multiple_of(2),
            QuadJoinMode::Hybrid => {
              cand_quad_layer <= 2 && depth_from_root >= cand_quad_layer
            },
          };
          // Only collapse when both inner joins and the outer join agree on
          // `structural`, preserving bit-exact root-claim parity across any
          // `structural_above` boundary.
          if mode_allows && *ls == structural && *rs == structural {
            let slot = out.len();
            out.push(PlanOp::QuadJoin([*c0, *c1, *c2, *c3]));
            return Ok(CollapsedNode::Finalized {
              slot,
              subject_count,
              quad_layers: cand_quad_layer,
            });
          }
        }
        let (left_slot, lc, lq) = flush_collapsed(l, out);
        let (right_slot, rc, rq) = flush_collapsed(r, out);
        let subject_count = lc.saturating_add(rc);
        let structural = subject_count > structural_above;
        Ok(CollapsedNode::PendingBinary {
          left: left_slot,
          right: right_slot,
          subject_count,
          structural,
          quad_layers: lq.max(rq),
        })
      },
    }
  }
  let root = go(
    tree,
    0,
    shard_by_id,
    subject_count_by_shard,
    structural_above,
    mode,
    out,
  )?;
  let (root_slot, _, _) = flush_collapsed(root, out);
  Ok(root_slot)
}

pub fn shape_ram_bytes(shape: u8, subject_count: usize) -> usize {
  match shape {
    0 | 1 => WRAP_RAM_BYTES,
    3 | 4 | 7 | 8 => MIXED_RAM_BYTES,
    5 => STRUCTURAL_RAM_BYTES
      .saturating_add(subject_count.saturating_mul(FLAT_RAM_PER_SUBJECT)),
    9 => STRUCTURAL_RAM_BYTES,
    19 => DIRECT_RAM_BYTES
      .saturating_add(subject_count.saturating_mul(FLAT_RAM_PER_SUBJECT)),
    20 => DIRECT_RAM_BYTES,
    // Shapes 2/6 are direct pairs; unknown shapes retain the conservative
    // direct-pair fallback used by the Lean reference scheduler.
    _ => DIRECT_RAM_BYTES,
  }
}

/// Build the claim-bearing statement at every aggregate slot. This is the
/// shared source of truth for proving and manifest-bound verification: the
/// verifier must not reconstruct the same DAG independently in Lean.
pub fn build_statement_specs(
  prepared: &PreparedRun,
  structural_above: usize,
) -> Result<Vec<StatementSpec>, String> {
  build_statement_specs_with_quad(prepared, structural_above, QuadJoinMode::Off)
}

/// Like [`build_statement_specs`], applying `quad_joins` collapsing.
pub fn build_statement_specs_with_quad(
  prepared: &PreparedRun,
  structural_above: usize,
  quad_joins: QuadJoinMode,
) -> Result<Vec<StatementSpec>, String> {
  let shard_by_id: FxHashMap<u32, usize> = prepared
    .shards
    .iter()
    .enumerate()
    .map(|(index, shard)| (shard.original_id, index))
    .collect();
  let subject_counts: Vec<usize> =
    prepared.shards.iter().map(|s| s.statement.subjects.count).collect();
  let mut ops = Vec::new();
  build_plan_with_quad(
    &prepared.tree,
    &shard_by_id,
    Some(&subject_counts),
    structural_above,
    quad_joins,
    &mut ops,
  )?;
  let mut specs: Vec<StatementSpec> = Vec::with_capacity(ops.len());
  for op in ops {
    match op {
      PlanOp::Leaf(shard) => {
        let prepared_shard = &prepared.shards[shard];
        specs.push(StatementSpec {
          op,
          statement: prepared_shard.statement.clone(),
          subject_count: prepared_shard.statement.subjects.count,
          structural: false,
        });
      },
      PlanOp::Join(left_index, right_index) => {
        let left = specs
          .get(left_index)
          .ok_or("aggregate plan has a missing left child")?;
        let right = specs
          .get(right_index)
          .ok_or("aggregate plan has a missing right child")?;
        let subject_count =
          left.subject_count.saturating_add(right.subject_count);
        let structural = subject_count > structural_above;
        let statement = Statement::join(
          &left.statement,
          &right.statement,
          structural,
          &prepared.owner_by_address,
        )?;
        if statement.subjects.count != subject_count {
          return Err("aggregate plan has inconsistent subject counts".into());
        }
        specs.push(StatementSpec { op, statement, subject_count, structural });
      },
      PlanOp::QuadJoin([i0, i1, i2, i3]) => {
        let c0 = specs
          .get(i0)
          .ok_or("quad aggregate plan has a missing child 0")?;
        let c1 = specs
          .get(i1)
          .ok_or("quad aggregate plan has a missing child 1")?;
        let c2 = specs
          .get(i2)
          .ok_or("quad aggregate plan has a missing child 2")?;
        let c3 = specs
          .get(i3)
          .ok_or("quad aggregate plan has a missing child 3")?;
        let subject_count = c0
          .subject_count
          .saturating_add(c1.subject_count)
          .saturating_add(c2.subject_count)
          .saturating_add(c3.subject_count);
        let structural = subject_count > structural_above;
        let statement = Statement::join_quad(
          [&c0.statement, &c1.statement, &c2.statement, &c3.statement],
          structural,
          &prepared.owner_by_address,
        )?;
        if statement.subjects.count != subject_count {
          return Err(
            "quad aggregate plan has inconsistent subject counts".into(),
          );
        }
        specs.push(StatementSpec { op, statement, subject_count, structural });
      },
    }
  }
  Ok(specs)
}

/// Host folding choices; none changes the statement's public meaning.
#[derive(Clone, Copy, Debug)]
pub struct FoldPolicy {
  pub structural_above: usize,
  pub direct_joins: bool,
  /// Optional quad-join mode (`None` = auto `Hybrid` if backend supports
  /// Shapes 19/20, else `Off`; `Some(mode)` = explicit override).
  pub quad_joins: Option<QuadJoinMode>,
}

impl FoldPolicy {
  pub fn resolve(self, supports_quad_joins: bool) -> Result<Self, String> {
    let mode = resolve_quad_joins(self.quad_joins, supports_quad_joins)?;
    Ok(Self { quad_joins: Some(mode), ..self })
  }
}

pub fn build_specs<I: Identity>(
  prepared: &PreparedRun,
  identity: &I,
  policy: FoldPolicy,
) -> Result<Vec<SlotSpec<I::Claim>>, String> {
  let FoldPolicy { structural_above, direct_joins, quad_joins } = policy;
  let statement_specs = build_statement_specs_with_quad(
    prepared,
    structural_above,
    quad_joins.unwrap_or(QuadJoinMode::Off),
  )?;
  let raw_leaves = direct_joins && statement_specs.len() > 1;
  let mut specs: Vec<SlotSpec<I::Claim>> =
    Vec::with_capacity(statement_specs.len());
  for statement_spec in statement_specs {
    let StatementSpec { op, statement, subject_count, structural } =
      statement_spec;
    match op {
      PlanOp::Leaf(_) => {
        let kind = if raw_leaves { ChildKind::Ixvm } else { ChildKind::Aggr };
        let shape = (!raw_leaves).then_some(shape_code(ChildKind::Ixvm, None));
        let outer_claim = identity.outer_claim(kind, &statement.claim_bytes);
        let key = identity.cache_key(&outer_claim);
        specs.push(SlotSpec {
          op,
          statement,
          subject_count,
          structural,
          kind,
          shape,
          outer_claim,
          cache_key: key,
          ram_bytes: shape.map_or(RAW_SHARD_RAM_BYTES, |value| {
            shape_ram_bytes(value, subject_count)
          }),
        });
      },
      PlanOp::Join(left_index, right_index) => {
        let left = specs
          .get(left_index)
          .ok_or("aggregate plan has a missing left child")?;
        let right = specs
          .get(right_index)
          .ok_or("aggregate plan has a missing right child")?;
        let shape = if structural {
          structural_shape_code(left.kind, right.kind)
        } else {
          shape_code(left.kind, Some(right.kind))
        };
        let outer_claim =
          identity.outer_claim(ChildKind::Aggr, &statement.claim_bytes);
        let key = identity.cache_key(&outer_claim);
        specs.push(SlotSpec {
          op,
          statement,
          subject_count,
          structural,
          kind: ChildKind::Aggr,
          shape: Some(shape),
          outer_claim,
          cache_key: key,
          ram_bytes: shape_ram_bytes(shape, subject_count),
        });
      },
      PlanOp::QuadJoin(indices) => {
        for &child_index in &indices {
          if specs.get(child_index).is_none() {
            return Err("quad aggregate plan has a missing child".into());
          }
        }
        let shape = quad_shape_code(structural);
        let outer_claim =
          identity.outer_claim(ChildKind::Aggr, &statement.claim_bytes);
        let key = identity.cache_key(&outer_claim);
        specs.push(SlotSpec {
          op,
          statement,
          subject_count,
          structural,
          kind: ChildKind::Aggr,
          shape: Some(shape),
          outer_claim,
          cache_key: key,
          ram_bytes: shape_ram_bytes(shape, subject_count),
        });
      },
    }
  }
  Ok(specs)
}

#[derive(Debug, PartialEq, Eq)]
pub struct ReplayPlan {
  pub children: Vec<usize>,
  pub needs_input_proofs: bool,
}

pub fn plan_replay<C>(
  specs: &[SlotSpec<C>],
  target: usize,
) -> Result<ReplayPlan, String> {
  let spec = specs.get(target).ok_or_else(|| {
    format!(
      "--reprove-slot {target} is out of range; the plan has slots 0..{}",
      specs.len().saturating_sub(1)
    )
  })?;
  if spec.kind == ChildKind::Ixvm {
    return Err(format!(
      "--reprove-slot {target} selects a raw IxVM leaf, not a Stage 2 proof"
    ));
  }
  let children = spec.op.children().to_vec();
  let needs_input_proofs = children.is_empty()
    || children.iter().any(|index| specs[*index].kind == ChildKind::Ixvm);
  Ok(ReplayPlan { children, needs_input_proofs })
}

/// Leaves under every slot of a post-order plan.
pub fn leaves_under(ops: &[PlanOp]) -> Vec<usize> {
  let mut leaves = vec![0usize; ops.len()];
  for (index, op) in ops.iter().enumerate() {
    leaves[index] = match *op {
      PlanOp::Leaf(_) => 1,
      other => other.children().iter().map(|&child| leaves[child]).sum(),
    };
  }
  leaves
}

/// Splits frontier node `at` into its children when it is a join. A child
/// that is a raw leaf becomes a one-leaf subtree: its claim proof is its
/// published proof, and the join above it verifies that raw leaf beside
/// its cached sibling. Returns whether it split.
fn split_frontier(
  ops: &[PlanOp],
  frontier: &mut Vec<usize>,
  at: usize,
) -> bool {
  let children = ops[frontier[at]].children();
  if children.is_empty() {
    return false;
  }
  frontier.swap_remove(at);
  frontier.extend_from_slice(&children);
  true
}

/// The plan cut into subtrees for dynamic scheduling: the tree is split from
/// the root while any frontier node holds more leaves than
/// `ceil(leaves / subtrees)`. Returns the frontier (the subtrees, post-order;
/// a subtree may be a single raw leaf) and every join above it (post-order,
/// so each appears after its children). A subtree of several leaves is
/// proven as one `--subtree` task once its leaves' claims exist; a
/// one-leaf subtree is published by its claim proof alone; an upper join
/// once all children are published; whichever device is free takes the
/// next ready task, so no packing is decided ahead of time.
pub fn subtree_plan(
  ops: &[PlanOp],
  max_leaves: usize,
) -> (Vec<usize>, Vec<usize>) {
  let Some(root) = ops.len().checked_sub(1) else {
    return (Vec::new(), Vec::new());
  };
  let leaves = leaves_under(ops);
  let target = max_leaves.max(1);
  let mut frontier = vec![root];
  while let Some(at) = (0..frontier.len())
    .filter(|&at| leaves[frontier[at]] > target)
    .max_by_key(|&at| leaves[frontier[at]])
  {
    if !split_frontier(ops, &mut frontier, at) {
      break;
    }
  }
  frontier.sort_unstable();
  // Everything above the frontier: the ancestors of frontier nodes.
  let mut above = vec![false; ops.len()];
  let mut in_frontier = vec![false; ops.len()];
  for &slot in &frontier {
    in_frontier[slot] = true;
  }
  for index in 0..ops.len() {
    let children = ops[index].children();
    if !children.is_empty()
      && children.iter().any(|&c| in_frontier[c] || above[c])
    {
      above[index] = true;
    }
  }
  let upper: Vec<usize> = (0..ops.len()).filter(|&i| above[i]).collect();
  (frontier, upper)
}

fn node_height(tree: &AggNode) -> usize {
  match tree {
    AggNode::Leaf(_) => 0,
    AggNode::Internal(left, right) => {
      1 + node_height(left).max(node_height(right))
    },
  }
}

fn subtree_stats(
  tree: &AggNode,
  leaf_cost: &FxHashMap<u32, u64>,
) -> (u64, u32) {
  match tree {
    AggNode::Leaf(id) => (leaf_cost.get(id).copied().unwrap_or(1).max(1), *id),
    AggNode::Internal(left, right) => {
      let (lc, lmin) = subtree_stats(left, leaf_cost);
      let (rc, rmin) = subtree_stats(right, leaf_cost);
      (lc.saturating_add(rc), lmin.min(rmin))
    },
  }
}

fn collect_bottom_subtrees(
  tree: &AggNode,
  keep_bottom_levels: usize,
  out: &mut Vec<AggNode>,
) {
  if node_height(tree) <= keep_bottom_levels {
    out.push(tree.clone());
    return;
  }
  match tree {
    AggNode::Leaf(_) => out.push(tree.clone()),
    AggNode::Internal(left, right) => {
      collect_bottom_subtrees(left, keep_bottom_levels, out);
      collect_bottom_subtrees(right, keep_bottom_levels, out);
    },
  }
}

/// Reshapes only the top levels of `tree` above `keep_bottom_levels` by
/// predicted leaf cost using order-preserving adjacent pair merging, keeping
/// every bottom subtree of height `<= keep_bottom_levels` intact and preserving
/// the exact left-to-right leaf order required by F52 unidirectional DAG
/// assumption discharge (`AL ⊆ Aout`, `AR \ Aout ⊆ SL`). The heaviest / slowest
/// subtree still rises toward the root to shorten the serial top-of-tree tail.
///
/// Deterministic: ties break by leftmost adjacent pair index. Note that
/// changing the tree shape changes structural root statement bytes, so callers
/// must opt in explicitly and persist the reshaped manifest for verification.
pub fn reshape_top_levels_by_cost(
  tree: &AggNode,
  leaf_cost: &FxHashMap<u32, u64>,
  keep_bottom_levels: usize,
) -> AggNode {
  let mut subtrees = Vec::new();
  collect_bottom_subtrees(tree, keep_bottom_levels, &mut subtrees);
  if subtrees.len() <= 2 {
    return tree.clone();
  }
  let mut items: Vec<(u64, AggNode)> = subtrees
    .into_iter()
    .map(|node| {
      let (cost, _) = subtree_stats(&node, leaf_cost);
      (cost, node)
    })
    .collect();
  while items.len() > 1 {
    let mut best_i = 0usize;
    let mut best_cost = items[0].0.saturating_add(items[1].0);
    for i in 1..(items.len() - 1) {
      let c = items[i].0.saturating_add(items[i + 1].0);
      if c < best_cost {
        best_cost = c;
        best_i = i;
      }
    }
    let (rc, right) = items.remove(best_i + 1);
    let (lc, left) =
      std::mem::replace(&mut items[best_i], (0, AggNode::Leaf(0)));
    items[best_i] = (
      lc.saturating_add(rc),
      AggNode::Internal(Box::new(left), Box::new(right)),
    );
  }
  items.pop().unwrap().1
}

#[cfg(test)]
mod tests {
  use super::*;

  fn balanced(ids: &[u32]) -> AggNode {
    if ids.len() == 1 {
      return AggNode::Leaf(ids[0]);
    }
    let (l, r) = ids.split_at(ids.len() / 2);
    AggNode::Internal(Box::new(balanced(l)), Box::new(balanced(r)))
  }

  fn leaves(tree: &AggNode, out: &mut Vec<u32>) {
    match tree {
      AggNode::Leaf(id) => out.push(*id),
      AggNode::Internal(l, r) => {
        leaves(l, out);
        leaves(r, out);
      },
    }
  }

  #[test]
  fn reshape_top_levels_preserves_bottom_subtrees_and_lifts_straggler() {
    let ids: Vec<u32> = (0..16).collect();
    let tree = balanced(&ids);
    let mut costs: FxHashMap<u32, u64> =
      ids.iter().map(|&id| (id, 10u64)).collect();
    // Make the last 2-leaf bottom subtree (14, 15) a heavy straggler.
    costs.insert(14, 500);
    costs.insert(15, 500);

    // Keep bottom 1 level (each 2-leaf min-cut pair intact), reshape above.
    let reshaped = reshape_top_levels_by_cost(&tree, &costs, 1);

    // Exact same leaf sequence in left-to-right F52 DAG order.
    let mut got = Vec::new();
    leaves(&reshaped, &mut got);
    assert_eq!(got, ids);

    // The heavy bottom pair (14, 15) must sit directly as a child of the root
    // (depth 1 instead of depth 3), cutting serial top-of-tree tail depth.
    let AggNode::Internal(left, right) = &reshaped else {
      panic!("expected internal root");
    };
    let expected_heavy = AggNode::Internal(
      Box::new(AggNode::Leaf(14)),
      Box::new(AggNode::Leaf(15)),
    );
    assert!(
      left.as_ref() == &expected_heavy || right.as_ref() == &expected_heavy,
      "heavy bottom pair should join directly at the root: {reshaped:?}"
    );
  }

  #[test]
  fn quad_join_plan_counts_match_hybrid_and_full_specs() {
    let counts = |n: u32, mode: QuadJoinMode| -> (usize, usize, usize) {
      let ids: Vec<u32> = (0..n).collect();
      let tree = balanced(&ids);
      let shard_by_id: FxHashMap<u32, usize> =
        ids.iter().enumerate().map(|(i, &id)| (id, i)).collect();
      let mut ops = Vec::new();
      let root =
        build_plan_with_quad(&tree, &shard_by_id, None, 0, mode, &mut ops)
          .unwrap();
      assert_eq!(root, ops.len() - 1);
      // Every join appears strictly after all its children in post-order.
      for (slot, op) in ops.iter().enumerate() {
        for &child in op.children().iter() {
          assert!(child < slot, "slot {slot} child {child} not post-order");
        }
      }
      assert_eq!(leaves_under(&ops)[root], n as usize);
      let leaves =
        ops.iter().filter(|op| matches!(op, PlanOp::Leaf(_))).count();
      let bin =
        ops.iter().filter(|op| matches!(op, PlanOp::Join(..))).count();
      let quad =
        ops.iter().filter(|op| matches!(op, PlanOp::QuadJoin(_))).count();
      (leaves, bin, quad)
    };

    // Binary off: n leaves, n - 1 binary joins, 0 quads.
    assert_eq!(counts(4, QuadJoinMode::Off), (4, 3, 0));
    assert_eq!(counts(32, QuadJoinMode::Off), (32, 31, 0));
    assert_eq!(counts(128, QuadJoinMode::Off), (128, 127, 0));

    // Hybrid (default): 4-ary at D1..D2, 2-ary at top (`Init-32` = 8 quad + 7 bin = 15;
    // `Mathlib-128` = 40 quad + 7 bin = 47).
    assert_eq!(counts(4, QuadJoinMode::Hybrid), (4, 3, 0));
    assert_eq!(counts(8, QuadJoinMode::Hybrid), (8, 1, 2));
    assert_eq!(counts(16, QuadJoinMode::Hybrid), (16, 3, 4));
    assert_eq!(counts(32, QuadJoinMode::Hybrid), (32, 7, 8));
    assert_eq!(counts(64, QuadJoinMode::Hybrid), (64, 3, 20));
    assert_eq!(counts(128, QuadJoinMode::Hybrid), (128, 7, 40));

    // Full: 4-ary all the way to the root.
    assert_eq!(counts(4, QuadJoinMode::Full), (4, 0, 1));
    assert_eq!(counts(8, QuadJoinMode::Full), (8, 1, 2));
    assert_eq!(counts(16, QuadJoinMode::Full), (16, 0, 5));
    assert_eq!(counts(32, QuadJoinMode::Full), (32, 1, 10));
    assert_eq!(counts(64, QuadJoinMode::Full), (64, 0, 21));
    assert_eq!(counts(128, QuadJoinMode::Full), (128, 1, 42));

    // Top: top-aligned 4-ary (`depth_from_root % 2 == 0`), keeping level-1
    // binary on odd-depth 8-leaf trees (4 binary L1 + 1 quad root).
    assert_eq!(counts(4, QuadJoinMode::Top), (4, 0, 1));
    assert_eq!(counts(8, QuadJoinMode::Top), (8, 4, 1));
    assert_eq!(counts(16, QuadJoinMode::Top), (16, 0, 5));

    // Balanced non-power-of-two trees: `balanced(5)` = `(2, (1, 2))`,
    // `balanced(6)` = `((1, 2), (1, 2))` have their quad candidate at root
    // (`depth_from_root = 0`), so Hybrid keeps them binary while Full collapses
    // the root (`QuadJoin([0, 1, 2, Join(3,4)])`, `QuadJoin([0, J12, 3, J45])`).
    assert_eq!(counts(5, QuadJoinMode::Hybrid), (5, 4, 0));
    assert_eq!(counts(6, QuadJoinMode::Hybrid), (6, 5, 0));
    assert_eq!(counts(5, QuadJoinMode::Full), (5, 1, 1));
    assert_eq!(counts(6, QuadJoinMode::Full), (6, 2, 1));

    // Explicit unbalanced subtrees `(4, 1)` and `(4, 2)` place a complete
    // 4-leaf subtree at `depth_from_root = 1`, collapsing in BOTH Hybrid & Full.
    let counts_tree = |tree: &AggNode, n: usize, mode: QuadJoinMode| {
      let shard_by_id: FxHashMap<u32, usize> =
        (0..n).map(|i| (i as u32, i)).collect();
      let mut ops = Vec::new();
      let root =
        build_plan_with_quad(tree, &shard_by_id, None, 0, mode, &mut ops)
          .unwrap();
      assert_eq!(root, ops.len() - 1);
      assert_eq!(leaves_under(&ops)[root], n);
      (
        ops.iter().filter(|op| matches!(op, PlanOp::Leaf(_))).count(),
        ops.iter().filter(|op| matches!(op, PlanOp::Join(..))).count(),
        ops.iter().filter(|op| matches!(op, PlanOp::QuadJoin(_))).count(),
      )
    };
    let tree_4_1 =
      AggNode::Internal(Box::new(balanced(&[0, 1, 2, 3])), Box::new(AggNode::Leaf(4)));
    let tree_4_2 = AggNode::Internal(
      Box::new(balanced(&[0, 1, 2, 3])),
      Box::new(balanced(&[4, 5])),
    );
    assert_eq!(counts_tree(&tree_4_1, 5, QuadJoinMode::Hybrid), (5, 1, 1));
    assert_eq!(counts_tree(&tree_4_1, 5, QuadJoinMode::Full), (5, 1, 1));
    assert_eq!(counts_tree(&tree_4_2, 6, QuadJoinMode::Hybrid), (6, 2, 1));
    assert_eq!(counts_tree(&tree_4_2, 6, QuadJoinMode::Full), (6, 2, 1));
  }

  #[test]
  fn quad_join_respects_structural_above_boundary() {
    // 4 leaves with 1 subject each: `structural_above = 2` makes inner pairs
    // flat (count=2 <= 2) and root structural (count=4 > 2). Collapsing would
    // replace `node(canon(s0 u s1), canon(s2 u s3))` with `node(node(r0,r1),
    // node(r2,r3))`, so `build_plan_with_quad` MUST keep them binary!
    let ids: Vec<u32> = (0..4).collect();
    let tree = balanced(&ids);
    let shard_by_id: FxHashMap<u32, usize> =
      ids.iter().enumerate().map(|(i, &id)| (id, i)).collect();
    let counts = [1usize; 4];
    let mut ops = Vec::new();
    build_plan_with_quad(
      &tree,
      &shard_by_id,
      Some(&counts),
      2,
      QuadJoinMode::Full,
      &mut ops,
    )
    .unwrap();
    assert!(
      ops.iter().all(|op| !matches!(op, PlanOp::QuadJoin(_))),
      "must not collapse across flat->structural boundary: {ops:?}"
    );

    // With `structural_above = 10` (all flat) or `0` (all structural), collapse fires!
    for threshold in [0usize, 10] {
      let mut ops = Vec::new();
      build_plan_with_quad(
        &tree,
        &shard_by_id,
        Some(&counts),
        threshold,
        QuadJoinMode::Full,
        &mut ops,
      )
      .unwrap();
      assert_eq!(
        ops.iter().filter(|op| matches!(op, PlanOp::QuadJoin(_))).count(),
        1,
        "threshold={threshold}: expected 1 quad join: {ops:?}"
      );
    }
  }

  #[test]
  fn resolve_quad_joins_fails_closed_when_explicit_and_unsupported() {
    assert_eq!(resolve_quad_joins(None, true).unwrap(), QuadJoinMode::Hybrid);
    assert_eq!(resolve_quad_joins(None, false).unwrap(), QuadJoinMode::Off);
    assert_eq!(
      resolve_quad_joins(Some(QuadJoinMode::Off), false).unwrap(),
      QuadJoinMode::Off
    );
    assert_eq!(
      resolve_quad_joins(Some(QuadJoinMode::Full), true).unwrap(),
      QuadJoinMode::Full
    );
    assert!(resolve_quad_joins(Some(QuadJoinMode::Hybrid), false).is_err());
    assert!(resolve_quad_joins(Some(QuadJoinMode::Full), false).is_err());
  }
}
