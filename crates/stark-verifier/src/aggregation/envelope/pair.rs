//! Lookup of the two children's committed CheckEnv preimages and canonical
//! trees and structural Merkle choices for the pair aggregation shapes.

use super::{Ordinary, Witness, leaf_addresses};
use ixon::proof::Claim;
use std::collections::BTreeSet;

struct Roots {
  subject: [u8; 64],
  assumptions: Option<[u8; 64]>,
  axioms: Option<[u8; 64]>,
  binding: [u8; 64],
  binding_assumed: bool,
  literal_class: bool,
}

impl Roots {
  fn read(bytes: &[u8]) -> Result<Self, String> {
    let Claim::CheckEnv { ctx, root, assumptions } = Claim::from_bytes(bytes)?
    else {
      return Err("pair aggregation requires a CheckEnv claim".into());
    };
    Ok(Self {
      subject: *root.as_bytes(),
      assumptions: assumptions.map(|a| *a.as_bytes()),
      axioms: ctx.axioms.map(|a| *a.as_bytes()),
      binding: *ctx.binding.as_bytes(),
      binding_assumed: ctx.binding_assumed,
      literal_class: ctx.literal_class,
    })
  }
}

pub(super) fn project(
  slots: &Ordinary<'_>,
  witness: &mut Witness,
) -> Result<(), String> {
  let structural = witness.shape >= 6;
  let n = u64::from((witness.shape - 2) % 4);
  let kinds = if witness.shape == 15 { [1, 1] } else { [n / 2, n % 2] };
  slots.attach_proved_children(witness, &kinds)?;
  witness.output = slots.bytes(2, 2)?;
  let roots = [
    Roots::read(&witness.child_preimages[0])?,
    Roots::read(&witness.child_preimages[1])?,
    Roots::read(&witness.output)?,
  ];
  if witness.shape == 15 {
    for (side, r) in ["left", "right", "output"].iter().zip(&roots) {
      if r.assumptions.is_some() {
        return Err(format!(
          "cross-binding join requires closed assumptions ({side} has assumptions)"
        ));
      }
    }
    for (i, r) in roots[..2].iter().enumerate() {
      if r.binding_assumed {
        return Err(
          "cross-binding join requires a validated binding or literal class"
            .into(),
        );
      }
      if !r.literal_class {
        witness.extra_preimages[i] = slots.address_preimage(r.binding)?;
      }
    }
  }
  for (i, r) in roots.iter().enumerate() {
    if !structural {
      witness.subject_trees[i] = slots.tree(r.subject)?;
    }
    if witness.shape != 15
      && let Some(a) = r.assumptions
    {
      witness.assumption_trees[i] = slots.tree(a)?;
    }
  }
  if structural && witness.shape != 15 {
    let left_asm: BTreeSet<[u8; 64]> = if roots[0].assumptions.is_some() {
      leaf_addresses(&witness.assumption_trees[0])?.into_iter().collect()
    } else {
      BTreeSet::new()
    };
    let right_asm: BTreeSet<[u8; 64]> = if roots[1].assumptions.is_some() {
      leaf_addresses(&witness.assumption_trees[1])?.into_iter().collect()
    } else {
      BTreeSet::new()
    };
    let out_asm: BTreeSet<[u8; 64]> = if roots[2].assumptions.is_some() {
      leaf_addresses(&witness.assumption_trees[2])?.into_iter().collect()
    } else {
      BTreeSet::new()
    };
    let mut candidates = left_asm.clone();
    candidates.extend(&right_asm);
    for candidate in candidates {
      let in_left = left_asm.contains(&candidate);
      let in_right = right_asm.contains(&candidate);
      let in_out = out_asm.contains(&candidate);
      let payload = slots.keyed(6, &candidate.map(u64::from))?;
      let Some(&choice) = payload.first() else {
        return Err("structural join: empty discharge choice payload".into());
      };
      if in_left {
        if !in_out {
          return Err(
            "structural join: left assumption cannot be discharged".into(),
          );
        }
        if choice != 0 || payload.len() != 1 {
          return Err(
            "structural join: left assumption must keep choice 0".into(),
          );
        }
      } else {
        debug_assert!(in_right);
        match choice {
          0 => {
            if !in_out || payload.len() != 1 {
              return Err(
                "structural join: choice 0 requires candidate in output assumptions"
                  .into(),
              );
            }
          },
          1 => {
            if in_out {
              return Err(
                "structural join: choice 1 discharged assumption still in output"
                  .into(),
              );
            }
          },
          _ => {
            return Err(
              "structural join: discharge choice must be 0 or 1".into(),
            );
          },
        }
      }
      witness.paths.push((candidate, payload));
    }
  }
  witness.axiom_trees =
    slots.axiom_merge(roots[0].axioms, roots[1].axioms, roots[2].axioms)?;
  Ok(())
}

pub(super) fn catalog(
  slots: &Ordinary<'_>,
  witness: &mut Witness,
) -> Result<(), String> {
  slots.attach_proved_children(witness, &[1, 1])?;
  witness.output = slots.bytes(2, 2)?;
  for (i, preimage) in witness.child_preimages.iter().enumerate() {
    match Claim::from_bytes(preimage)? {
      Claim::CheckEnv { ctx, assumptions: None, .. }
        if !ctx.binding_assumed => {},
      Claim::Catalog { members } => {
        witness.subject_trees[i] = slots.tree(*members.as_bytes())?
      },
      _ => {
        return Err(
          "a catalog child must be an unconditional CheckEnv or a Catalog"
            .into(),
        );
      },
    }
  }
  let Claim::Catalog { members } = Claim::from_bytes(&witness.output)? else {
    return Err("catalog output must be a Catalog".into());
  };
  witness.subject_trees[2] = slots.tree(*members.as_bytes())?;
  Ok(())
}

#[cfg(test)]
mod tests {
  use super::*;
  use aiur::library::io::{Stream, Streams};

  fn claim(
    subject: u8,
    assumptions: Option<u8>,
    axioms: Option<u8>,
  ) -> Vec<u8> {
    let mut c = vec![0xe5, 4, 3];
    c.extend([31; 64]);
    c.extend([61; 64]);
    let optional = |out: &mut Vec<u8>, v: Option<u8>| {
      out.push(u8::from(v.is_some()));
      if let Some(x) = v {
        out.extend([x; 64]);
      }
    };
    optional(&mut c, axioms);
    c.extend([subject; 64]);
    optional(&mut c, assumptions);
    c
  }

  fn stream(channel: u64, key: Vec<u64>, bytes: &[u8]) -> Stream {
    Stream {
      channel,
      key,
      values: bytes.iter().copied().map(u64::from).collect(),
    }
  }

  fn outer_claim(kind: u8, preimage: &[u8]) -> Vec<u8> {
    let mut words = vec![1, if kind == 0 { 10 } else { 18 }, 1, 0];
    if kind == 1 {
      words.extend([31; 8]);
    }
    words.extend(crate::digest_words(preimage));
    words.into_iter().flat_map(u64::to_le_bytes).collect()
  }

  #[test]
  fn all_pair_kinds_select_children_and_all_nine_distinct_trees() {
    let left = claim(1, Some(4), Some(7));
    let right = claim(2, Some(5), Some(8));
    let out = claim(3, Some(6), Some(9));
    for shape in 2..=5u8 {
      let l = (shape - 2) / 2;
      let r = (shape - 2) % 2;
      let mut data = vec![
        stream(1, vec![0], &[10]),
        stream(1, vec![1], &[11]),
        stream(0, vec![0], &[20]),
        stream(0, vec![1], &[21]),
        stream(2, vec![0], &outer_claim(l, &left)),
        stream(2, vec![1], &outer_claim(r, &right)),
        stream(2, vec![2], &out),
        stream(4, crate::digest_words(&left), &left),
        stream(4, crate::digest_words(&right), &right),
      ];
      for i in 1..=9 {
        data.push(stream(5, vec![u64::from(i); 64], &[i]));
      }
      let streams = Streams(data);
      let slots = Ordinary::new(&streams).unwrap();
      let mut witness = Witness { shape, ..Default::default() };
      project(&slots, &mut witness).unwrap();
      assert_eq!(witness.output, out);
      assert_eq!(witness.child_preimages, [left.clone(), right.clone()]);
      assert_eq!(witness.children[0].vk, [10 + l]);
      assert_eq!(witness.children[1].vk, [10 + r]);
      assert_eq!(witness.children[0].proof, [20]);
      assert_eq!(witness.children[1].proof, [21]);
      assert_eq!(witness.subject_trees, [vec![1], vec![2], vec![3]]);
      assert_eq!(witness.assumption_trees, [vec![4], vec![5], vec![6]]);
      assert_eq!(witness.axiom_trees, [vec![7], vec![8], vec![9]]);
    }
  }

  #[test]
  fn class_and_catalog_members_read_only_their_selected_extra_inputs() {
    let standard = claim(1, None, None);
    let mut class = claim(2, None, None);
    class[2] = 5;
    let mut class_output = claim(3, None, None);
    class_output[2] = 5;
    let catalog_claim = |root: u8| {
      let mut bytes = vec![0xe8, 0, 4, 3];
      bytes.extend([root; 64]);
      bytes
    };
    let member_catalog = catalog_claim(18);
    let output_catalog = catalog_claim(19);
    for (shape, left, output) in [
      (15u8, &standard, &class_output),
      (16u8, &member_catalog, &output_catalog),
    ] {
      let mut data = Streams(vec![
        stream(1, vec![1], &[11]),
        stream(0, vec![0], &[20]),
        stream(0, vec![1], &[21]),
        stream(2, vec![0], &outer_claim(1, left)),
        stream(2, vec![1], &outer_claim(1, &class)),
        stream(2, vec![2], output),
        stream(4, crate::digest_words(left), left),
        stream(4, crate::digest_words(&class), &class),
      ]);
      let mut w = Witness { shape, ..Default::default() };
      if shape == 15 {
        // The standard child's binding address is [61; 64], packed as sixteen little-endian words.
        data.0.push(stream(4, vec![0x3d3d3d3d; 16], &[88]));
        project(&Ordinary::new(&data).unwrap(), &mut w).unwrap();
        assert_eq!(w.extra_preimages, [vec![88], vec![], vec![]]);
        assert!(w.subject_trees.iter().all(Vec::is_empty));
      } else {
        data.0.extend([
          stream(5, vec![18; 64], &[77]),
          stream(5, vec![19; 64], &[78]),
        ]);
        catalog(&Ordinary::new(&data).unwrap(), &mut w).unwrap();
        assert_eq!(w.subject_trees, [vec![77], vec![], vec![78]]);
      }
    }
  }

  #[test]
  fn structural_pairs_open_only_the_candidate_paths_and_no_subject_trees() {
    let left = claim(1, Some(4), None);
    let right = claim(2, Some(5), None);
    let out = claim(3, Some(6), None);
    let leaf = |key: u8| {
      let mut bytes = vec![0xe2, 0];
      bytes.extend([key; 64]);
      bytes
    };
    for shape in 6..=9u8 {
      let l = (shape - 6) / 2;
      let r = (shape - 6) % 2;
      let data = Streams(vec![
        stream(1, vec![0], &[10]),
        stream(1, vec![1], &[11]),
        stream(0, vec![0], &[20]),
        stream(0, vec![1], &[21]),
        stream(2, vec![0], &outer_claim(l, &left)),
        stream(2, vec![1], &outer_claim(r, &right)),
        stream(2, vec![2], &out),
        stream(4, crate::digest_words(&left), &left),
        stream(4, crate::digest_words(&right), &right),
        stream(5, vec![4; 64], &leaf(21)),
        stream(5, vec![5; 64], &leaf(77)),
        stream(5, vec![6; 64], &leaf(21)),
        stream(6, vec![66; 64], &[1]),
        stream(6, vec![77; 64], &[1, 99]),
        stream(6, vec![21; 64], &[0]),
      ]);
      let mut witness = Witness { shape, ..Default::default() };
      project(&Ordinary::new(&data).unwrap(), &mut witness).unwrap();
      assert!(witness.subject_trees.iter().all(Vec::is_empty));
      assert_eq!(
        witness.paths,
        vec![([21; 64], vec![0]), ([77; 64], vec![1, 99])]
      );
      let mut missing = data;
      missing.0.pop();
      assert!(
        project(
          &Ordinary::new(&missing).unwrap(),
          &mut Witness { shape, ..Default::default() }
        )
        .is_err()
      );
    }
  }

  #[test]
  fn structural_pairs_reject_left_assumption_discharge() {
    let left = claim(1, Some(4), None);
    let right = claim(2, Some(5), None);
    let out_drops_left = claim(3, Some(6), None);
    let leaf = |key: u8| {
      let mut bytes = vec![0xe2, 0];
      bytes.extend([key; 64]);
      bytes
    };
    // Case 1: source == 0 (left-only leaf 77) dropped from output assumptions.
    let dropped = Streams(vec![
      stream(1, vec![0], &[10]),
      stream(1, vec![1], &[11]),
      stream(0, vec![0], &[20]),
      stream(0, vec![1], &[21]),
      stream(2, vec![0], &outer_claim(0, &left)),
      stream(2, vec![1], &outer_claim(0, &right)),
      stream(2, vec![2], &out_drops_left),
      stream(4, crate::digest_words(&left), &left),
      stream(4, crate::digest_words(&right), &right),
      stream(5, vec![4; 64], &leaf(77)),
      stream(5, vec![5; 64], &leaf(21)),
      stream(5, vec![6; 64], &leaf(21)),
      stream(6, vec![77; 64], &[1, 99]),
      stream(6, vec![21; 64], &[0]),
    ]);
    assert!(
      project(
        &Ordinary::new(&dropped).unwrap(),
        &mut Witness { shape: 6, ..Default::default() }
      )
      .is_err()
    );

    // Case 2: source == 1 (shared leaf 21 in both left and right) dropped from output.
    let out_empty = claim(3, None, None);
    let shared_dropped = Streams(vec![
      stream(1, vec![0], &[10]),
      stream(1, vec![1], &[11]),
      stream(0, vec![0], &[20]),
      stream(0, vec![1], &[21]),
      stream(2, vec![0], &outer_claim(0, &left)),
      stream(2, vec![1], &outer_claim(0, &right)),
      stream(2, vec![2], &out_empty),
      stream(4, crate::digest_words(&left), &left),
      stream(4, crate::digest_words(&right), &right),
      stream(5, vec![4; 64], &leaf(21)),
      stream(5, vec![5; 64], &leaf(21)),
      stream(6, vec![21; 64], &[1, 99]),
    ]);
    assert!(
      project(
        &Ordinary::new(&shared_dropped).unwrap(),
        &mut Witness { shape: 6, ..Default::default() }
      )
      .is_err()
    );

    // Case 3: source == 0 kept in output, but channel-6 payload claims choice == 1.
    let out_keeps_left = claim(3, Some(6), None);
    let bad_choice = Streams(vec![
      stream(1, vec![0], &[10]),
      stream(1, vec![1], &[11]),
      stream(0, vec![0], &[20]),
      stream(0, vec![1], &[21]),
      stream(2, vec![0], &outer_claim(0, &left)),
      stream(2, vec![1], &outer_claim(0, &right)),
      stream(2, vec![2], &out_keeps_left),
      stream(4, crate::digest_words(&left), &left),
      stream(4, crate::digest_words(&right), &right),
      stream(5, vec![4; 64], &leaf(21)),
      stream(5, vec![5; 64], &leaf(77)),
      stream(5, vec![6; 64], &leaf(21)),
      stream(6, vec![21; 64], &[1, 99]),
      stream(6, vec![77; 64], &[1, 99]),
    ]);
    assert!(
      project(
        &Ordinary::new(&bad_choice).unwrap(),
        &mut Witness { shape: 6, ..Default::default() }
      )
      .is_err()
    );
  }

  #[test]
  fn cross_binding_rejects_open_assumptions_on_any_side() {
    let mk_class = |subject: u8, asm: Option<u8>| {
      let mut c = claim(subject, asm, None);
      c[2] = 5;
      c
    };
    let cases = [
      (claim(1, Some(4), None), mk_class(2, None), mk_class(3, None)),
      (claim(1, None, None), mk_class(2, Some(5)), mk_class(3, None)),
      (claim(1, None, None), mk_class(2, None), mk_class(3, Some(6))),
    ];
    for (left, right, output) in cases {
      let data = Streams(vec![
        stream(1, vec![1], &[11]),
        stream(0, vec![0], &[20]),
        stream(0, vec![1], &[21]),
        stream(2, vec![0], &outer_claim(1, &left)),
        stream(2, vec![1], &outer_claim(1, &right)),
        stream(2, vec![2], &output),
        stream(4, crate::digest_words(&left), &left),
        stream(4, crate::digest_words(&right), &right),
        stream(4, vec![0x3d3d3d3d; 16], &[88]),
      ]);
      assert!(
        project(
          &Ordinary::new(&data).unwrap(),
          &mut Witness { shape: 15, ..Default::default() }
        )
        .is_err()
      );
    }
  }

  #[test]
  fn identical_axioms_and_absent_assumptions_do_not_require_tree_streams() {
    let left = claim(1, None, Some(7));
    let right = claim(2, None, Some(7));
    let out = claim(3, None, Some(7));
    let mut streams = Streams(vec![
      stream(1, vec![0], &[10]),
      stream(0, vec![0], &[20]),
      stream(0, vec![1], &[21]),
      stream(2, vec![0], &outer_claim(0, &left)),
      stream(2, vec![1], &outer_claim(0, &right)),
      stream(2, vec![2], &out),
      stream(4, crate::digest_words(&left), &left),
      stream(4, crate::digest_words(&right), &right),
      stream(5, vec![1; 64], &[1]),
      stream(5, vec![2; 64], &[2]),
      stream(5, vec![3; 64], &[3]),
    ]);
    let mut w = Witness { shape: 2, ..Default::default() };
    project(&Ordinary::new(&streams).unwrap(), &mut w).unwrap();
    assert!(w.axiom_trees.iter().chain(&w.assumption_trees).all(Vec::is_empty));
    streams.0.pop();
    assert!(project(&Ordinary::new(&streams).unwrap(), &mut w).is_err());
  }

  #[test]
  fn widened_512bit_pair_claims_select_16_word_preimages() {
    let left = claim(1, None, None);
    let right = claim(2, None, None);
    let out = claim(3, None, None);
    let outer_v7 = |kind: u8, preimage: &[u8]| -> Vec<u8> {
      let mut words = vec![1, if kind == 0 { 18 } else { 34 }, 1, 0];
      if kind == 1 {
        words.extend([31; 16]);
      }
      words.extend(crate::v7::b2m16_digest_words(preimage));
      words.into_iter().flat_map(u64::to_le_bytes).collect()
    };
    for shape in 2..=5u8 {
      let l = (shape - 2) / 2;
      let r = (shape - 2) % 2;
      let streams = Streams(vec![
        stream(1, vec![0], &[10]),
        stream(1, vec![1], &[11]),
        stream(0, vec![0], &[20]),
        stream(0, vec![1], &[21]),
        stream(2, vec![0], &outer_v7(l, &left)),
        stream(2, vec![1], &outer_v7(r, &right)),
        stream(2, vec![2], &out),
        stream(4, crate::v7::b2m16_digest_words(&left).to_vec(), &left),
        stream(4, crate::v7::b2m16_digest_words(&right).to_vec(), &right),
        stream(5, vec![1; 64], &[1]),
        stream(5, vec![2; 64], &[2]),
        stream(5, vec![3; 64], &[3]),
      ]);
      let mut w = Witness { shape, ..Default::default() };
      project(&Ordinary::new(&streams).unwrap(), &mut w).unwrap();
      assert_eq!(w.output, out);
      assert_eq!(w.child_preimages, [left.clone(), right.clone()]);
    }
  }
}
