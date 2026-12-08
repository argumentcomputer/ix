//! Private advice selection for evaluation-assumption discharge (shape 18).

use super::dynamic::{Link, array, optional_address};
use super::{Ordinary, Witness, leaf_addresses};
use ixon::proof::Claim;

struct ClaimRoots {
  tag: u8,
  validator: u8,
  binding: [u8; 32],
  axioms: Option<[u8; 32]>,
  eval: Option<[u8; 32]>,
  linked: Option<[u8; 32]>,
}

impl ClaimRoots {
  /// The wire layouts are putEvalAssumedClaim, putLinkedClaim and
  /// putEvalDischargedClaim from Ix.DynamicLink. Only their roots select advice.
  fn read(mut rest: &[u8]) -> Result<Self, String> {
    let [tag, format, validator] = array(&mut rest)?;
    if !matches!(tag, 0xe4 | 0xe5) || format != 4 {
      return Err("invalid evaluation claim header".into());
    }
    let _spec = array::<32>(&mut rest)?;
    let binding = array(&mut rest)?;
    let axioms = optional_address(&mut rest)?;
    let _target = array::<32>(&mut rest)?;
    let _assumptions = optional_address(&mut rest)?;
    let (eval, linked) = match validator {
      10 | 11 => (Some(array(&mut rest)?), None),
      12 | 13 => (optional_address(&mut rest)?, Some(array(&mut rest)?)),
      14 | 15 => (None, None),
      _ => return Err("unsupported evaluation claim validator".into()),
    };
    if !rest.is_empty() {
      return Err("trailing evaluation claim bytes".into());
    }
    Ok(Self { tag, validator, binding, axioms, eval, linked })
  }

  fn accepts_output(&self, out: &Self) -> bool {
    self.tag == out.tag
      && match self.validator {
        10 | 11 => [self.validator, self.validator + 2, self.validator + 4]
          .contains(&out.validator),
        12 | 13 => self.validator == out.validator,
        _ => false,
      }
  }
}

fn removed_leaf(
  before: &[[u8; 32]],
  after: &[[u8; 32]],
) -> Result<[u8; 32], String> {
  let mut remaining = after.iter().peekable();
  let mut removed = None;
  for leaf in before {
    if remaining.peek() == Some(&leaf) {
      remaining.next();
    } else if removed.replace(*leaf).is_some() {
      return Err("evaluation trees must differ by exactly one leaf".into());
    }
  }
  if remaining.next().is_some() {
    return Err("evaluation output added an unexpected leaf".into());
  }
  removed.ok_or_else(|| "no evaluation assumption was removed".into())
}

fn circuit_leaf_type(bytes: &[u8]) -> Result<[u8; 32], String> {
  let mut rest = bytes
    .strip_prefix(&[0xe8, 0x0e])
    .ok_or("invalid evaluation assumption preimage")?;
  let _lhs = array::<32>(&mut rest)?;
  let _rhs = array::<32>(&mut rest)?;
  let typ = array(&mut rest)?;
  if rest.len() != 41 || rest[0] != 1 {
    return Err("linked discharge requires a circuit reference".into());
  }
  Ok(typ)
}

pub(super) fn project(
  slots: &Ordinary<'_>,
  w: &mut Witness,
) -> Result<(), String> {
  let roles = slots.bytes(6, 1)?;
  let [first @ 0..=1, second @ 0..=1] = roles.as_slice() else {
    return Err(
      "evaluation discharge requires exactly two child-kind bits".into(),
    );
  };
  w.aux_kinds = [*first, *second];
  slots.attach_proved_children(w, &[u64::from(*first), u64::from(*second)])?;
  w.output = slots.bytes(2, 2)?;
  let c = ClaimRoots::read(&w.child_preimages[0])?;
  let out = ClaimRoots::read(&w.output)?;
  if !c.accepts_output(&out) {
    return Err("unsupported evaluation output transition".into());
  }
  let root = c.eval.ok_or("child has no evaluation assumptions")?;
  w.subject_trees[0] = slots.tree(root)?;
  let before = leaf_addresses(&w.subject_trees[0])?;
  let after = if let Some(root) = out.eval {
    w.subject_trees[1] = slots.tree(root)?;
    leaf_addresses(&w.subject_trees[1])?
  } else {
    Vec::new()
  };
  w.extra_preimages[0] =
    slots.address_preimage(removed_leaf(&before, &after)?)?;
  match w.child_preimages[1].first() {
    Some(0xe4) => {
      let Claim::Check { ctx, const_addr, assumptions: None } =
        Claim::from_bytes(&w.child_preimages[1])?
      else {
        return Err("expected an equality-check child".into());
      };
      if ctx.binding_assumed || ctx.literal_class {
        return Err("equality discharge requires a validator-3 Check".into());
      }
      w.extra_preimages[1] = slots.address_preimage(c.binding)?;
      w.extra_preimages[2] = slots.address_preimage(*const_addr.as_bytes())?;
      w.axiom_trees = slots.axiom_merge(
        c.axioms,
        ctx.axioms.map(|a| *a.as_bytes()),
        out.axioms,
      )?;
    },
    Some(0xe8) if *second == 1 => {
      let link = Link::read(&w.child_preimages[1])?;
      let typ = circuit_leaf_type(&w.extra_preimages[0])?;
      let added = link.linked_address(&typ)?;
      let output =
        out.linked.ok_or("dynamic discharge requires a linked output")?;
      if let Some(previous) = c.linked {
        let mut h = blake3::Hasher::new();
        h.update(&[0]);
        h.update(&added);
        if previous != *h.finalize().as_bytes() {
          w.assumption_trees[0] = slots.tree(previous)?;
          w.assumption_trees[1] = slots.tree(output)?;
        }
      }
    },
    _ => {
      return Err(
        "unsupported evaluation discharger (Mode 1 is disabled)".into(),
      );
    },
  }
  Ok(())
}

#[cfg(test)]
mod tests {
  use super::*;
  #[test]
  fn eval_selectors_distinguish_assumed_linked_and_discharged_claims() {
    let claim = |validator: u8, tag: u8| {
      let mut bytes = vec![tag, 4, validator];
      bytes.extend([1; 32]);
      bytes.extend([2; 32]);
      bytes.push(0);
      bytes.extend([3; 32]);
      bytes.push(0);
      match validator {
        10 | 11 => bytes.extend([4; 32]),
        12 | 13 => {
          bytes.push(1);
          bytes.extend([4; 32]);
          bytes.extend([5; 32]);
        },
        _ => {},
      }
      bytes
    };
    for v in [10, 11, 12, 13] {
      let src = ClaimRoots::read(&claim(v, 0xe5)).unwrap();
      for o in [10, 11, 12, 13, 14, 15] {
        let dest = ClaimRoots::read(&claim(o, 0xe5)).unwrap();
        assert_eq!(
          src.accepts_output(&dest),
          if v < 12 { o == v || o == v + 2 || o == v + 4 } else { o == v }
        );
      }
      assert!(!src.accepts_output(&ClaimRoots::read(&claim(v, 0xe4)).unwrap()));
    }
    let mut trailing = claim(14, 0xe4);
    trailing.push(0);
    assert!(ClaimRoots::read(&trailing).is_err());
    assert!(ClaimRoots::read(&claim(3, 0xe5)).is_err());
  }

  #[test]
  fn removed_leaf_is_unique_and_output_is_a_subset() {
    let a = [1; 32];
    let b = [2; 32];
    let c = [3; 32];
    assert_eq!(removed_leaf(&[a, b, c], &[a, c]).unwrap(), b);
    assert!(removed_leaf(&[a, b], &[a, b]).is_err());
    assert!(removed_leaf(&[a, b, c], &[a]).is_err());
    assert!(removed_leaf(&[a, b], &[a, c]).is_err());
  }
}
