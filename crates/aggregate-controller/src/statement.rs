//! Aggregation statement.

use ix_common::address::Address;
use ixon::{
  Claim, ClaimContext,
  assumption_tree::AssumptionTree,
  merkle::{
    MerklePath, leaf_hash, merkle_root_canonical_sorted, node_hash,
    zero_address,
  },
};
use rustc_hash::FxHashMap;
use std::{
  cmp::Ordering,
  sync::{Arc, OnceLock},
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShardSet(pub Vec<u64>);

impl ShardSet {
  pub fn singleton(index: usize, shard_count: usize) -> Self {
    let mut words = vec![0; shard_count.div_ceil(64)];
    words[index / 64] |= 1u64 << (index % 64);
    Self(words)
  }

  pub fn union(&self, other: &Self) -> Self {
    debug_assert_eq!(self.0.len(), other.0.len());
    Self(self.0.iter().zip(&other.0).map(|(a, b)| a | b).collect())
  }

  pub fn contains(&self, index: usize) -> bool {
    self
      .0
      .get(index / 64)
      .is_some_and(|word| word & (1u64 << (index % 64)) != 0)
  }

  pub fn is_disjoint(&self, other: &Self) -> bool {
    debug_assert_eq!(self.0.len(), other.0.len());
    self.0.iter().zip(&other.0).all(|(a, b)| a & b == 0)
  }
}

/// Canonical sorted tree whose expensive derivative representations are built
/// once, on demand. The root is computed once at construction.
#[derive(Debug)]
pub struct CanonicalTree {
  pub leaves: Arc<[Address]>,
  pub root: Address,
  pub serialized: OnceLock<Vec<u8>>,
  pub levels: OnceLock<Vec<Vec<Address>>>,
}

impl CanonicalTree {
  pub fn from_sorted(
    leaves: Vec<Address>,
  ) -> Result<Option<Arc<Self>>, String> {
    if leaves.is_empty() {
      return Ok(None);
    }
    if !leaves.windows(2).all(|w| w[0] < w[1]) {
      return Err("canonical tree leaves are not strictly sorted".into());
    }
    let root = merkle_root_canonical_sorted(&leaves)
      .ok_or("nonempty canonical tree did not produce a root")?;
    Ok(Some(Arc::new(Self {
      leaves: leaves.into(),
      root,
      serialized: OnceLock::new(),
      levels: OnceLock::new(),
    })))
  }

  pub fn serialized(&self) -> &[u8] {
    self.serialized.get_or_init(|| {
      let tree = AssumptionTree::canonical(&self.leaves)
        .expect("a nonempty canonical leaf list has a tree");
      debug_assert_eq!(tree.root(), self.root);
      tree.ser()
    })
  }

  pub fn levels(&self) -> &[Vec<Address>] {
    self.levels.get_or_init(|| {
      let mut levels: Vec<Vec<Address>> =
        vec![self.leaves.iter().map(leaf_hash).collect()];
      let zero = zero_address();
      while levels.last().is_some_and(|level| level.len() > 1) {
        let previous = levels.last().expect("one level exists");
        let mut next = Vec::with_capacity(previous.len().div_ceil(2));
        for pair in previous.chunks(2) {
          next.push(node_hash(&pair[0], pair.get(1).unwrap_or(&zero)));
        }
        levels.push(next);
      }
      levels
    })
  }

  pub fn merkle_proof(&self, target: &Address) -> Option<MerklePath> {
    let mut position = self.leaves.binary_search(target).ok()?;
    let levels = self.levels();
    let zero = zero_address();
    let mut path = Vec::with_capacity(levels.len().saturating_sub(1));
    for level in levels.iter().take(levels.len().saturating_sub(1)) {
      let sibling =
        level.get(position ^ 1).cloned().unwrap_or_else(|| zero.clone());
      path.push((sibling, position & 1 == 1));
      position /= 2;
    }
    Some(path)
  }
}

#[derive(Debug)]
pub enum SubjectRepr {
  Canonical(Arc<CanonicalTree>),
  Structural { left: Arc<SubjectTree>, right: Arc<SubjectTree> },
}

#[derive(Debug)]
pub struct SubjectTree {
  pub root: Address,
  pub count: usize,
  pub shards: ShardSet,
  pub repr: SubjectRepr,
}

impl SubjectTree {
  pub fn canonical(
    leaves: Vec<Address>,
    shards: ShardSet,
  ) -> Result<Arc<Self>, String> {
    let count = leaves.len();
    let canonical = CanonicalTree::from_sorted(leaves)?
      .ok_or("a shard cannot have an empty subject tree")?;
    Ok(Arc::new(Self {
      root: canonical.root.clone(),
      count,
      shards,
      repr: SubjectRepr::Canonical(canonical),
    }))
  }

  pub fn flat(
    left: &Arc<Self>,
    right: &Arc<Self>,
  ) -> Result<Arc<Self>, String> {
    let SubjectRepr::Canonical(left_tree) = &left.repr else {
      return Err("flat aggregate has a structural left child".into());
    };
    let SubjectRepr::Canonical(right_tree) = &right.repr else {
      return Err("flat aggregate has a structural right child".into());
    };
    let leaves = merge_sorted(&left_tree.leaves, &right_tree.leaves);
    if leaves.len() != left.count.saturating_add(right.count) {
      return Err("aggregate subject sets overlap".into());
    }
    Self::canonical(leaves, left.shards.union(&right.shards))
  }

  pub fn structural(left: Arc<Self>, right: Arc<Self>) -> Arc<Self> {
    Arc::new(Self {
      root: node_hash(&left.root, &right.root),
      count: left.count.saturating_add(right.count),
      shards: left.shards.union(&right.shards),
      repr: SubjectRepr::Structural { left, right },
    })
  }

  /// Flat 4-child subject tree matching `flat(flat(c0, c1), flat(c2, c3))`
  /// and `AggregationV7::aggr_quad_v7` (Shape 19).
  pub fn flat_quad(children: [&Arc<Self>; 4]) -> Result<Arc<Self>, String> {
    let mut canonical_trees = Vec::with_capacity(4);
    for (idx, child) in children.iter().enumerate() {
      let SubjectRepr::Canonical(tree) = &child.repr else {
        return Err(format!("flat quad aggregate has structural child {idx}"));
      };
      canonical_trees.push(tree);
    }
    let left_leaves =
      merge_sorted(&canonical_trees[0].leaves, &canonical_trees[1].leaves);
    let right_leaves =
      merge_sorted(&canonical_trees[2].leaves, &canonical_trees[3].leaves);
    let leaves = merge_sorted(&left_leaves, &right_leaves);
    let expected_count = children
      .iter()
      .fold(0usize, |acc, child| acc.saturating_add(child.count));
    if leaves.len() != expected_count {
      return Err("quad aggregate subject sets overlap".into());
    }
    let shards = children[0]
      .shards
      .union(&children[1].shards)
      .union(&children[2].shards)
      .union(&children[3].shards);
    Self::canonical(leaves, shards)
  }

  /// Structural 4-child subject tree matching
  /// `structural(structural(c0, c1), structural(c2, c3))` and
  /// `AggregationV7::aggr_quad_structural_v7` (Shape 20).
  pub fn structural_quad(children: [Arc<Self>; 4]) -> Arc<Self> {
    let [c0, c1, c2, c3] = children;
    Self::structural(Self::structural(c0, c1), Self::structural(c2, c3))
  }

  pub fn canonical_tree(&self) -> Option<&CanonicalTree> {
    match &self.repr {
      SubjectRepr::Canonical(tree) => Some(tree),
      SubjectRepr::Structural { .. } => None,
    }
  }

  pub fn merkle_proof(
    &self,
    target: &Address,
    owner: usize,
  ) -> Option<MerklePath> {
    if !self.shards.contains(owner) {
      return None;
    }
    match &self.repr {
      SubjectRepr::Canonical(tree) => tree.merkle_proof(target),
      SubjectRepr::Structural { left, right } => {
        if left.shards.contains(owner) {
          let mut path = left.merkle_proof(target, owner)?;
          path.push((right.root.clone(), false));
          Some(path)
        } else {
          let mut path = right.merkle_proof(target, owner)?;
          path.push((left.root.clone(), true));
          Some(path)
        }
      },
    }
  }

  pub fn collect_leaves(&self, out: &mut Vec<Address>) {
    match &self.repr {
      SubjectRepr::Canonical(tree) => out.extend_from_slice(&tree.leaves),
      SubjectRepr::Structural { left, right } => {
        left.collect_leaves(out);
        right.collect_leaves(out);
      },
    }
  }
}

#[derive(Debug)]
pub struct Statement {
  pub ctx: ClaimContext,
  pub subjects: Arc<SubjectTree>,
  pub assumptions: Option<Arc<CanonicalTree>>,
  pub axioms: Option<Arc<CanonicalTree>>,
  pub claim: Claim,
  pub claim_bytes: Vec<u8>,
}

/// A7 canonical union of two optional user-axiom sets (`aggr_assert_axioms_merge`).
///
/// Fast path (no Channel-5 trees opened): at least one side has `None`, or both
/// carry identical roots. Slow path: both carry distinct `Some` roots, in which
/// case both canonical trees must be supplied and their strictly sorted union is
/// computed.
pub fn merge_axiom_trees(
  left_root: Option<&Address>,
  left_tree: Option<&Arc<CanonicalTree>>,
  right_root: Option<&Address>,
  right_tree: Option<&Arc<CanonicalTree>>,
) -> Result<(Option<Address>, Option<Arc<CanonicalTree>>), String> {
  match (left_root, right_root) {
    (None, None) => Ok((None, None)),
    (None, Some(ra)) => Ok((Some(ra.clone()), right_tree.cloned())),
    (Some(la), None) => Ok((Some(la.clone()), left_tree.cloned())),
    (Some(la), Some(ra)) if la == ra => {
      Ok((Some(la.clone()), left_tree.cloned().or_else(|| right_tree.cloned())))
    },
    (Some(la), Some(ra)) => {
      let (Some(lt), Some(rt)) = (left_tree, right_tree) else {
        return Err(
          "aggregate children have distinct user-axiom roots without canonical axiom trees"
            .into(),
        );
      };
      if lt.root != *la {
        return Err(
          "left user-axiom tree root does not match claim context".into(),
        );
      }
      if rt.root != *ra {
        return Err(
          "right user-axiom tree root does not match claim context".into(),
        );
      }
      let leaves = merge_sorted(&lt.leaves, &rt.leaves);
      let merged = CanonicalTree::from_sorted(leaves)?
        .ok_or("merged user-axiom tree is empty")?;
      Ok((Some(merged.root.clone()), Some(merged)))
    },
  }
}

/// A7 canonical union of four optional user-axiom sets
/// (`AggregationV7::aggr_assert_axioms_merge_4`).
///
/// Fast path (no Channel-5 trees opened): all four children carry identical
/// `Option<Address>` roots (`ax0 == ax1 == ax2 == ax3`). Slow path: at least
/// one child differs, in which case the circuit loads every present child's
/// canonical axiom tree plus the merged output axiom tree from Channel 5, so
/// every `Some` child must carry its matching [`CanonicalTree`].
pub fn merge_axiom_trees_4(
  roots: [Option<&Address>; 4],
  trees: [Option<&Arc<CanonicalTree>>; 4],
) -> Result<(Option<Address>, Option<Arc<CanonicalTree>>), String> {
  if roots[0] == roots[1] && roots[0] == roots[2] && roots[0] == roots[3] {
    return Ok((
      roots[0].cloned(),
      trees.into_iter().flatten().next().cloned(),
    ));
  }
  let mut present: Vec<&Arc<CanonicalTree>> = Vec::with_capacity(4);
  for i in 0..4 {
    if let Some(root) = roots[i] {
      let Some(tree) = trees[i] else {
        return Err(format!(
          "quad aggregate child {i} has user-axiom root without a canonical axiom tree"
        ));
      };
      if tree.root != *root {
        return Err(format!(
          "quad aggregate child {i} user-axiom tree root does not match claim context"
        ));
      }
      present.push(tree);
    }
  }
  let mut leaves: Vec<Address> = Vec::new();
  for tree in present {
    leaves = merge_sorted(&leaves, &tree.leaves);
  }
  let merged = CanonicalTree::from_sorted(leaves)?;
  Ok((merged.as_ref().map(|t| t.root.clone()), merged))
}

impl Statement {
  pub fn new(
    ctx: ClaimContext,
    subjects: Arc<SubjectTree>,
    assumptions: Option<Arc<CanonicalTree>>,
  ) -> Arc<Self> {
    Self::build(ctx, subjects, assumptions, None)
  }

  pub fn with_axioms(
    ctx: ClaimContext,
    subjects: Arc<SubjectTree>,
    assumptions: Option<Arc<CanonicalTree>>,
    axioms: Option<Arc<CanonicalTree>>,
  ) -> Result<Arc<Self>, String> {
    if let Some(tree) = &axioms
      && Some(&tree.root) != ctx.axioms.as_ref()
    {
      return Err(
        "statement user-axiom tree root does not match claim context".into(),
      );
    }
    Ok(Self::build(ctx, subjects, assumptions, axioms))
  }

  fn build(
    ctx: ClaimContext,
    subjects: Arc<SubjectTree>,
    assumptions: Option<Arc<CanonicalTree>>,
    axioms: Option<Arc<CanonicalTree>>,
  ) -> Arc<Self> {
    let claim = Claim::CheckEnv {
      ctx: ctx.clone(),
      root: subjects.root.clone(),
      assumptions: assumptions.as_ref().map(|tree| tree.root.clone()),
    };
    let mut claim_bytes = Vec::new();
    claim.put(&mut claim_bytes);
    Arc::new(Self { ctx, subjects, assumptions, axioms, claim, claim_bytes })
  }

  pub fn join(
    left: &Arc<Self>,
    right: &Arc<Self>,
    structural: bool,
    owner_by_address: &FxHashMap<Address, usize>,
  ) -> Result<Arc<Self>, String> {
    // Joined children share base context (spec, binding, validator mode);
    // user-axiom sets merge by A7 canonical union (`aggr_assert_axioms_merge`).
    if left.ctx.spec != right.ctx.spec
      || left.ctx.binding != right.ctx.binding
      || left.ctx.binding_assumed != right.ctx.binding_assumed
      || left.ctx.literal_class != right.ctx.literal_class
    {
      return Err("aggregate children have different claim contexts".into());
    }
    let (merged_axioms_root, merged_axioms_tree) = merge_axiom_trees(
      left.ctx.axioms.as_ref(),
      left.axioms.as_ref(),
      right.ctx.axioms.as_ref(),
      right.axioms.as_ref(),
    )?;
    if !left.subjects.shards.is_disjoint(&right.subjects.shards)
      || left.subjects.root == right.subjects.root
    {
      return Err("aggregate subject sets overlap".into());
    }
    let subjects = if structural {
      SubjectTree::structural(left.subjects.clone(), right.subjects.clone())
    } else {
      SubjectTree::flat(&left.subjects, &right.subjects)?
    };
    let candidates = merge_optional_sets(
      left.assumptions.as_deref(),
      right.assumptions.as_deref(),
    );
    let mut remaining = Vec::with_capacity(candidates.len());
    for candidate in candidates {
      let owner = owner_by_address.get(&candidate).ok_or_else(|| {
        format!("aggregate assumption {} has no owning shard", candidate.hex())
      })?;
      // With disjoint subjects, rejecting self-assumption leaves exactly the
      // cross-child discharges `ix_aggr` accepts: a shared assumption owned
      // by either child is that child assuming its own subject.
      let in_left_asm = left
        .assumptions
        .as_ref()
        .is_some_and(|tree| tree.leaves.binary_search(&candidate).is_ok());
      let in_right_asm = right
        .assumptions
        .as_ref()
        .is_some_and(|tree| tree.leaves.binary_search(&candidate).is_ok());
      if (in_left_asm && left.subjects.shards.contains(*owner))
        || (in_right_asm && right.subjects.shards.contains(*owner))
      {
        return Err(format!(
          "aggregate child assumes its own subject {}",
          candidate.hex()
        ));
      }
      // Unidirectional DAG-ordered discharge (F52): left assumptions are NEVER
      // discharged against right subjects (`AL ⊆ Aout`); only right-only
      // assumptions owned by the left subtree are discharged (`AR \ Aout ⊆ SL`).
      let discharged =
        !in_left_asm && in_right_asm && left.subjects.shards.contains(*owner);
      if !discharged {
        remaining.push(candidate);
      }
    }
    let assumptions = CanonicalTree::from_sorted(remaining)?;
    let out_ctx =
      ClaimContext { axioms: merged_axioms_root, ..left.ctx.clone() };
    Self::with_axioms(out_ctx, subjects, assumptions, merged_axioms_tree)
  }

  /// Four-child join matching `AggregationV7::aggr_quad_v7` (Shape 19, flat)
  /// and `AggregationV7::aggr_quad_structural_v7` (Shape 20, structural),
  /// bit-exact with `Statement::join(&Statement::join(c0, c1), &Statement::join(c2, c3))`.
  pub fn join_quad(
    children: [&Arc<Self>; 4],
    structural: bool,
    owner_by_address: &FxHashMap<Address, usize>,
  ) -> Result<Arc<Self>, String> {
    let base = &children[0].ctx;
    for child in &children[1..] {
      if child.ctx.spec != base.spec
        || child.ctx.binding != base.binding
        || child.ctx.binding_assumed != base.binding_assumed
        || child.ctx.literal_class != base.literal_class
      {
        return Err(
          "quad aggregate children have different claim contexts".into(),
        );
      }
    }
    let (merged_axioms_root, merged_axioms_tree) = merge_axiom_trees_4(
      children.map(|c| c.ctx.axioms.as_ref()),
      children.map(|c| c.axioms.as_ref()),
    )?;
    for i in 0..4 {
      for j in (i + 1)..4 {
        if !children[i].subjects.shards.is_disjoint(&children[j].subjects.shards)
          || children[i].subjects.root == children[j].subjects.root
        {
          return Err("quad aggregate subject sets overlap".into());
        }
      }
    }
    let r01 = node_hash(&children[0].subjects.root, &children[1].subjects.root);
    let r23 = node_hash(&children[2].subjects.root, &children[3].subjects.root);
    if r01 == r23 {
      return Err("quad aggregate pair subject roots collide".into());
    }
    let subjects = if structural {
      SubjectTree::structural_quad(children.map(|c| c.subjects.clone()))
    } else {
      SubjectTree::flat_quad(children.map(|c| &c.subjects))?
    };
    let candidates =
      merge_optional_sets_4(children.map(|c| c.assumptions.as_deref()));
    let mut remaining = Vec::with_capacity(candidates.len());
    for candidate in candidates {
      let owner = owner_by_address.get(&candidate).ok_or_else(|| {
        format!("aggregate assumption {} has no owning shard", candidate.hex())
      })?;
      let in_asm = children.map(|child| {
        child
          .assumptions
          .as_ref()
          .is_some_and(|tree| tree.leaves.binary_search(&candidate).is_ok())
      });
      // Reject self-assumptions on each child AND within each left/right pair
      // `(c0, c1)` and `(c2, c3)` so `join_quad` agrees with both binary
      // `join(join(c0, c1), join(c2, c3))` and flat `aggr_quad_v7`'s
      // `aggr_assert_disjoint(s01, a01)` / `aggr_assert_disjoint(s23, a23)`.
      let self_assuming = (0..4)
        .any(|i| in_asm[i] && children[i].subjects.shards.contains(*owner))
        || (in_asm[0] && children[1].subjects.shards.contains(*owner))
        || (in_asm[2] && children[3].subjects.shards.contains(*owner));
      if self_assuming {
        return Err(format!(
          "aggregate child assumes its own subject {}",
          candidate.hex()
        ));
      }
      // Unidirectional DAG-ordered discharge (F52): discharged iff owned by
      // some child strictly preceding the earliest assuming child `first_idx`.
      let first_idx = (0..4)
        .find(|&i| in_asm[i])
        .expect("candidate came from at least one child assumption set");
      let discharged = (0..first_idx)
        .any(|target| children[target].subjects.shards.contains(*owner));
      if !discharged {
        remaining.push(candidate);
      }
    }
    let assumptions = CanonicalTree::from_sorted(remaining)?;
    let out_ctx = ClaimContext { axioms: merged_axioms_root, ..base.clone() };
    Self::with_axioms(out_ctx, subjects, assumptions, merged_axioms_tree)
  }

  /// The output of a binding discharge (`ix_aggr` shapes 13 and 14): the
  /// same subjects and assumptions under the same context, now validating
  /// the role binding instead of assuming it.
  pub fn discharged(&self) -> Result<Arc<Self>, String> {
    let ctx = discharged_context(&self.ctx)?;
    Self::with_axioms(
      ctx,
      self.subjects.clone(),
      self.assumptions.clone(),
      self.axioms.clone(),
    )
  }
}

/// The context of a discharge's output: the child's, with
/// `binding_assumed` cleared. The child must assume its binding.
pub fn discharged_context(ctx: &ClaimContext) -> Result<ClaimContext, String> {
  if !ctx.binding_assumed {
    return Err(
      "binding discharge: the aggregate already validates its role binding"
        .into(),
    );
  }
  Ok(ClaimContext { binding_assumed: false, ..ctx.clone() })
}

/// [`Statement::discharged`] on a bare `CheckEnv` claim.
pub fn discharged_claim(claim: &Claim) -> Result<Claim, String> {
  match claim {
    Claim::CheckEnv { ctx, root, assumptions } => Ok(Claim::CheckEnv {
      ctx: discharged_context(ctx)?,
      root: root.clone(),
      assumptions: assumptions.clone(),
    }),
    _ => Err("binding discharge: the child is not a CheckEnv claim".into()),
  }
}

pub fn merge_sorted(left: &[Address], right: &[Address]) -> Vec<Address> {
  let mut out = Vec::with_capacity(left.len().saturating_add(right.len()));
  let (mut i, mut j) = (0, 0);
  while i < left.len() && j < right.len() {
    match left[i].cmp(&right[j]) {
      Ordering::Less => {
        out.push(left[i].clone());
        i += 1;
      },
      Ordering::Greater => {
        out.push(right[j].clone());
        j += 1;
      },
      Ordering::Equal => {
        out.push(left[i].clone());
        i += 1;
        j += 1;
      },
    }
  }
  out.extend_from_slice(&left[i..]);
  out.extend_from_slice(&right[j..]);
  out
}

pub fn merge_optional_sets(
  left: Option<&CanonicalTree>,
  right: Option<&CanonicalTree>,
) -> Vec<Address> {
  match (left, right) {
    (None, None) => Vec::new(),
    (Some(tree), None) | (None, Some(tree)) => tree.leaves.to_vec(),
    (Some(left), Some(right)) => merge_sorted(&left.leaves, &right.leaves),
  }
}

pub fn merge_optional_sets_4(sets: [Option<&CanonicalTree>; 4]) -> Vec<Address> {
  let left = merge_optional_sets(sets[0], sets[1]);
  let right = merge_optional_sets(sets[2], sets[3]);
  merge_sorted(&left, &right)
}
