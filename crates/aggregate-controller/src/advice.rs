//! The backend-neutral parts of a join's advice: the trees the circuit
//! re-hashes and the Merkle paths of discharged assumptions.

use crate::statement::{
  CanonicalTree, Statement, merge_optional_sets, merge_optional_sets_4,
};
use ix_common::address::Address;
use ixon::merkle::MerklePath;
use rustc_hash::FxHashMap;

pub struct OwnedTreeAdvice {
  pub root: [u8; 64],
  pub bytes: Vec<u8>,
}

pub fn push_canonical_tree(
  out: &mut Vec<OwnedTreeAdvice>,
  tree: &CanonicalTree,
) {
  out.push(OwnedTreeAdvice {
    root: *tree.root.as_bytes(),
    bytes: tree.serialized().to_vec(),
  });
}
pub fn path_payload(path: Option<&MerklePath>) -> Result<Vec<u8>, String> {
  let Some(path) = path else {
    return Ok(vec![0]);
  };
  let length = u8::try_from(path.len()).map_err(|_overflow| {
    format!("aggregate Merkle path has {} steps", path.len())
  })?;
  if length > 64 {
    return Err(format!(
      "aggregate Merkle path has {length} steps (maximum 64)"
    ));
  }
  let mut out = Vec::with_capacity(2 + path.len() * 65);
  out.extend([1, length]);
  for (sibling, is_left) in path {
    out.push(if *is_left { 0 } else { 1 });
    out.extend_from_slice(sibling.as_bytes());
  }
  Ok(out)
}

/// Channel-6 payload for a Shape 20 (`aggr_quad_structural_v7`) candidate
/// assumption: `[0]` when kept, or
/// `[1, target_child, path.len(), (side_i, sib_i)...]` when discharged against
/// `children[target_child]` (`target_child ∈ {0, 1, 2}`, `0 <= path.len() <= 64`).
pub fn quad_path_payload(
  discharge: Option<(u8, &MerklePath)>,
) -> Result<Vec<u8>, String> {
  let Some((target_child, path)) = discharge else {
    return Ok(vec![0]);
  };
  if target_child >= 3 {
    return Err(format!(
      "quad aggregate discharge target child {target_child} out of range 0..3"
    ));
  }
  let length = u8::try_from(path.len()).map_err(|_overflow| {
    format!("quad aggregate Merkle path has {} steps", path.len())
  })?;
  if length > 64 {
    return Err(format!(
      "quad aggregate Merkle path has {length} steps (maximum 64)"
    ));
  }
  let mut out = Vec::with_capacity(3 + path.len() * 65);
  out.extend([1, target_child, length]);
  for (sibling, is_left) in path {
    out.push(if *is_left { 0 } else { 1 });
    out.extend_from_slice(sibling.as_bytes());
  }
  Ok(out)
}

/// Channel-5 trees needed when `A7` axiom merging (`aggr_assert_axioms_merge`)
/// combines two distinct non-empty user-axiom trees. Empty on the fast path
/// (identical roots or at least one `None`).
pub fn axiom_merge_advice_trees<'a>(
  left_root: Option<&Address>,
  left_tree: Option<&'a CanonicalTree>,
  right_root: Option<&Address>,
  right_tree: Option<&'a CanonicalTree>,
  output_root: Option<&Address>,
  output_tree: Option<&'a CanonicalTree>,
) -> Result<Vec<&'a CanonicalTree>, String> {
  match (left_root, right_root) {
    (Some(la), Some(ra)) if la != ra => {
      let (Some(oa), Some(lt), Some(rt), Some(ot)) =
        (output_root, left_tree, right_tree, output_tree)
      else {
        return Err(
          "distinct user-axiom merge requires canonical axiom trees for left, right, and output"
            .into(),
        );
      };
      if lt.root != *la || rt.root != *ra || ot.root != *oa {
        return Err(
          "user-axiom merge advice tree root does not match claim context"
            .into(),
        );
      }
      Ok(vec![lt, rt, ot])
    },
    _ => Ok(Vec::new()),
  }
}

/// Channel-5 trees needed when `A7` 4-child axiom merging
/// (`AggregationV7::aggr_assert_axioms_merge_4`) runs its slow path. Empty
/// ONLY when all four child axiom roots are identical (`ax0 == ax1 == ax2 == ax3`).
pub fn axiom_merge_advice_trees_quad<'a>(
  roots: [Option<&Address>; 4],
  trees: [Option<&'a CanonicalTree>; 4],
  output_root: Option<&Address>,
  output_tree: Option<&'a CanonicalTree>,
) -> Result<Vec<&'a CanonicalTree>, String> {
  if roots[0] == roots[1] && roots[0] == roots[2] && roots[0] == roots[3] {
    return Ok(Vec::new());
  }
  let mut out = Vec::with_capacity(5);
  for i in 0..4 {
    if let Some(root) = roots[i] {
      let Some(tree) = trees[i] else {
        return Err(format!(
          "quad user-axiom merge requires canonical axiom tree for child {i}"
        ));
      };
      if tree.root != *root {
        return Err(format!(
          "quad user-axiom merge child {i} tree root does not match claim context"
        ));
      }
      out.push(tree);
    }
  }
  if let Some(oa) = output_root {
    let Some(ot) = output_tree else {
      return Err(
        "quad user-axiom merge requires canonical axiom tree for output".into(),
      );
    };
    if ot.root != *oa {
      return Err(
        "quad user-axiom merge output tree root does not match claim context"
          .into(),
      );
    }
    out.push(ot);
  }
  Ok(out)
}

/// The trees a join's circuit re-hashes, in the order it reads them: any A7
/// axiom-merge trees first (empty on the fast path), then for a flat join
/// every subject and assumption tree (left, right, output), or for a
/// structural join only the assumption trees.
pub fn advice_trees<'a>(
  left: &'a Statement,
  right: &'a Statement,
  output: &'a Statement,
  structural: bool,
) -> Result<Vec<&'a CanonicalTree>, String> {
  let mut trees = axiom_merge_advice_trees(
    left.ctx.axioms.as_ref(),
    left.axioms.as_deref(),
    right.ctx.axioms.as_ref(),
    right.axioms.as_deref(),
    output.ctx.axioms.as_ref(),
    output.axioms.as_deref(),
  )?;
  for (statement, side) in
    [(left, "left"), (right, "right"), (output, "output")]
  {
    if !structural {
      trees.push(
        statement
          .subjects
          .canonical_tree()
          .ok_or_else(|| format!("flat join has structural {side} subjects"))?,
      );
    }
    if let Some(tree) = &statement.assumptions {
      trees.push(tree);
    }
  }
  Ok(trees)
}

/// The Channel-5 trees a 4-child quad join (Shape 19 flat or Shape 20
/// structural) re-hashes, in the exact order `AggregationV7::aggr_quad_v7` /
/// `aggr_quad_structural_v7` loads them.
pub fn advice_trees_quad<'a>(
  children: [&'a Statement; 4],
  output: &'a Statement,
  structural: bool,
) -> Result<Vec<&'a CanonicalTree>, String> {
  let mut trees = axiom_merge_advice_trees_quad(
    children.map(|c| c.ctx.axioms.as_ref()),
    children.map(|c| c.axioms.as_deref()),
    output.ctx.axioms.as_ref(),
    output.axioms.as_deref(),
  )?;
  if !structural {
    for (idx, child) in children.iter().enumerate() {
      trees.push(child.subjects.canonical_tree().ok_or_else(|| {
        format!("flat quad join has structural child {idx} subjects")
      })?);
    }
  }
  for child in children {
    if let Some(tree) = &child.assumptions {
      trees.push(tree);
    }
  }
  if !structural {
    trees.push(
      output
        .subjects
        .canonical_tree()
        .ok_or("flat quad join has structural output subjects")?,
    );
  }
  if let Some(tree) = &output.assumptions {
    trees.push(tree);
  }
  Ok(trees)
}

pub fn tree_advice(
  left: &Statement,
  right: &Statement,
  output: &Statement,
  structural: bool,
) -> Result<Vec<OwnedTreeAdvice>, String> {
  let mut trees = Vec::new();
  for tree in advice_trees(left, right, output, structural)? {
    push_canonical_tree(&mut trees, tree);
  }
  Ok(trees)
}

pub fn structural_path_advice(
  left: &Statement,
  right: &Statement,
  output: &Statement,
  owner_by_address: &FxHashMap<Address, usize>,
) -> Result<Vec<(Address, Vec<u8>)>, String> {
  let candidates = merge_optional_sets(
    left.assumptions.as_deref(),
    right.assumptions.as_deref(),
  );
  let mut paths = Vec::with_capacity(candidates.len());
  for candidate in candidates {
    let owner = owner_by_address.get(&candidate).ok_or_else(|| {
      format!("aggregate assumption {} has no owning shard", candidate.hex())
    })?;
    let in_left_asm = left
      .assumptions
      .as_ref()
      .is_some_and(|tree| tree.leaves.binary_search(&candidate).is_ok());
    let in_right_asm = right
      .assumptions
      .as_ref()
      .is_some_and(|tree| tree.leaves.binary_search(&candidate).is_ok());
    let path = if !in_left_asm
      && in_right_asm
      && left.subjects.shards.contains(*owner)
    {
      output.subjects.merkle_proof(&candidate, *owner)
    } else {
      None
    };
    paths.push((candidate, path_payload(path.as_ref())?));
  }
  Ok(paths)
}

/// Channel-6 discharge advice for Shape 20 (`aggr_quad_structural_v7`):
/// for every unique candidate across `children[0..4]`'s assumption sets,
/// proves membership directly in `children[target_child].subjects` when
/// `target_child < first_idx`, else emits `[0]`.
pub fn quad_structural_path_advice(
  children: [&Statement; 4],
  owner_by_address: &FxHashMap<Address, usize>,
) -> Result<Vec<(Address, Vec<u8>)>, String> {
  let candidates =
    merge_optional_sets_4(children.map(|c| c.assumptions.as_deref()));
  let mut paths = Vec::with_capacity(candidates.len());
  for candidate in candidates {
    let owner = owner_by_address.get(&candidate).ok_or_else(|| {
      format!("aggregate assumption {} has no owning shard", candidate.hex())
    })?;
    let first_idx = (0..4)
      .find(|&i| {
        children[i]
          .assumptions
          .as_ref()
          .is_some_and(|tree| tree.leaves.binary_search(&candidate).is_ok())
      })
      .expect("candidate came from at least one child assumption set");
    let target = (0..first_idx)
      .find(|&i| children[i].subjects.shards.contains(*owner));
    let payload = match target {
      Some(target_idx) => {
        let path = children[target_idx]
          .subjects
          .merkle_proof(&candidate, *owner)
          .ok_or_else(|| {
            format!(
              "quad aggregate assumption {} missing Merkle proof in target child {target_idx}",
              candidate.hex()
            )
          })?;
        let target_byte =
          u8::try_from(target_idx).expect("quad target_idx < 3");
        quad_path_payload(Some((target_byte, &path)))?
      },
      None => quad_path_payload(None)?,
    };
    paths.push((candidate, payload));
  }
  Ok(paths)
}

pub fn assumption_count(statement: &Statement) -> usize {
  statement.assumptions.as_ref().map_or(0, |tree| tree.leaves.len())
}
