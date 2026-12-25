//! The `ix_aggr` advice of the formal recursive verifier as ordered byte
//! streams (`Ix.Aggr.Protocol` channels):
//!
//! | Channel | Key | Payload |
//! |---|---|---|
//! | 0 | child slot | the child's raw proof |
//! | 1 | child kind | the verifying key of that kind |
//! | 2 | child slot, or 2 | the child's serialized claims, or the output claim |
//! | 3 | 0 | the identity blob |
//! | 4 | packed digest | a claim preimage |
//! | 5 | tree root | a serialized canonical tree |
//! | 6 | 0, or a candidate | the shape byte, or a structural path |
//!
//! Streams keep the order in which they are first added, and adding a key
//! again replaces its payload in place: the advice layout, and therefore the
//! trace and the proof, depend on that order. A witness is checked again by
//! the circuit; nothing here is trusted.

use std::borrow::Cow;

use ix_common::address::Address;
use rustc_hash::FxHashMap;

use crate::{
  advice::{advice_trees, path_payload},
  protocol::{ChildKind, discharge_shape_code},
  statement::{CanonicalTree, Statement, merge_optional_sets},
};

/// One stream: channel, key words and payload.
pub type Entry<'a> = (u64, Vec<u64>, Cow<'a, [u8]>);

#[derive(Default)]
pub struct Streams<'a> {
  entries: Vec<Entry<'a>>,
  position: FxHashMap<(u64, Vec<u64>), usize>,
}

/// A 64-byte address as a key: one word per byte.
pub fn address_key(address: &Address) -> Vec<u64> {
  address.as_bytes().iter().map(|&byte| u64::from(byte)).collect()
}

/// The packed `B2M16` digest of `bytes` as a key: the first eight
/// little-endian `u32` words (`MultiStark.digestGs`,
/// `ixon::witness::packed_digest_words`).
pub fn digest_key(bytes: &[u8]) -> Vec<u64> {
  Address::hash(bytes).as_bytes()[..32]
    .as_chunks::<4>()
    .0
    .iter()
    .map(|word| u64::from(u32::from_le_bytes(*word)))
    .collect()
}

impl<'a> Streams<'a> {
  pub fn extend(
    &mut self,
    channel: u64,
    key: Vec<u64>,
    payload: impl Into<Cow<'a, [u8]>>,
  ) {
    let payload = payload.into();
    match self.position.get(&(channel, key.clone())) {
      Some(&at) => self.entries[at].2 = payload,
      None => {
        self.position.insert((channel, key.clone()), self.entries.len());
        self.entries.push((channel, key, payload));
      },
    }
  }

  pub fn entries(&self) -> &[Entry<'a>] {
    &self.entries
  }

  /// The verifying key of one child kind.
  pub fn vk(&mut self, kind: ChildKind, key: &'a [u8]) {
    self.extend(1, vec![u64::from(kind.code())], key);
  }

  /// One child slot's proof transport and claims.
  pub fn child(
    &mut self,
    slot: u64,
    proof: impl Into<Cow<'a, [u8]>>,
    claims: impl Into<Cow<'a, [u8]>>,
  ) {
    self.extend(0, vec![slot], proof);
    self.extend(2, vec![slot], claims);
  }

  /// The identity blob and the shape byte.
  pub fn identity(&mut self, allowed: &'a [u8], shape: u8) {
    self.extend(3, vec![0], allowed);
    self.extend(6, vec![0], vec![shape]);
  }

  /// A pair fold's output claim.
  pub fn output_claim(&mut self, bytes: &'a [u8]) {
    self.extend(2, vec![2], bytes);
  }

  /// A preimage keyed by its packed digest.
  pub fn preimage(&mut self, bytes: &'a [u8]) {
    self.extend(4, digest_key(bytes), bytes);
  }
}

/// The verifying keys and identity blob every node binds.
#[derive(Clone, Copy)]
pub struct Keys<'a> {
  pub allowed: &'a [u8],
  pub ixvm: &'a [u8],
  pub aggr: &'a [u8],
}

impl<'a> Keys<'a> {
  fn key(&self, kind: ChildKind) -> &'a [u8] {
    match kind {
      ChildKind::Ixvm => self.ixvm,
      ChildKind::Aggr => self.aggr,
    }
  }
}

/// A proven child of a wrap or pair.
#[derive(Clone, Copy)]
pub struct Child<'a> {
  pub kind: ChildKind,
  pub statement: &'a Statement,
  /// The raw proof, without its backend prefix.
  pub proof: &'a [u8],
  /// The serialized claim list of the child's outer claim.
  pub claims: &'a [u8],
}

impl<'a> Child<'a> {
  pub fn transport(&self) -> Transport<'a> {
    Transport { kind: self.kind, proof: self.proof, claims: self.claims }
  }
}

/// What a parent's advice carries for one child proof: its kind, its raw
/// proof and the serialized claim list of its outer claim.
#[derive(Clone, Copy)]
pub struct Transport<'a> {
  pub kind: ChildKind,
  /// The raw proof, without its backend prefix.
  pub proof: &'a [u8],
  pub claims: &'a [u8],
}

/// How `kind = 0` (`ChildKind::Ixvm`) verifying keys are supplied to `ix_aggr`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum IxvmVkMode {
  /// Dynamic-VK `ix_aggr`: stream raw `IxVM` VK bytes on IO channel 1 key 0
  /// whenever a `kind = 0` child is verified.
  #[default]
  Dynamic,
  /// Fixed-`IxVM`-VK `ix_aggr` (`MultiStark.FixedIxvmKey`): the `IxVM` VK is
  /// baked into `FixedIxvmKey`'s tables; omit channel 1 key 0 while still
  /// streaming `kind = 1` (`aggr`) VK bytes on channel 1 key 1.
  FixedInCircuit,
}

fn child_with_mode<'a>(
  streams: &mut Streams<'a>,
  keys: Keys<'a>,
  mode: IxvmVkMode,
  slot: u64,
  c: Transport<'a>,
) {
  if !(mode == IxvmVkMode::FixedInCircuit && c.kind == ChildKind::Ixvm) {
    streams.vk(c.kind, keys.key(c.kind));
  }
  streams.child(slot, c.proof, c.claims);
}

/// Shape 0 or 1: one child, passed through (dynamic-VK channel-1 layout).
pub fn wrap<'a>(keys: Keys<'a>, shape: u8, left: Transport<'a>) -> Streams<'a> {
  wrap_with_mode(keys, IxvmVkMode::Dynamic, shape, left)
}

/// Shape 0 or 1: one child, passed through with explicit `kind = 0` VK mode.
/// Under [`IxvmVkMode::FixedInCircuit`], channel 1 key 0 is omitted while
/// `kind = 1` (`ChildKind::Aggr`) still streams channel 1 key 1.
pub fn wrap_with_mode<'a>(
  keys: Keys<'a>,
  mode: IxvmVkMode,
  shape: u8,
  left: Transport<'a>,
) -> Streams<'a> {
  let mut streams = Streams::default();
  streams.identity(keys.allowed, shape);
  child_with_mode(&mut streams, keys, mode, 0, left);
  streams
}

/// Shapes 2 to 9: two children folded into `output`. A structural fold
/// carries, for each candidate assumption of either child, its Merkle path
/// into the output subjects when the output discharges it.
pub fn pair<'a>(
  keys: Keys<'a>,
  shape: u8,
  left: Child<'a>,
  right: Child<'a>,
  output: &'a Statement,
  structural: bool,
  owner_by_address: &FxHashMap<Address, usize>,
) -> Result<Streams<'a>, String> {
  pair_with_mode(
    keys,
    IxvmVkMode::Dynamic,
    shape,
    left,
    right,
    output,
    structural,
    owner_by_address,
  )
}

/// Shapes 2 to 9 with explicit `kind = 0` VK mode.
pub fn pair_with_mode<'a>(
  keys: Keys<'a>,
  mode: IxvmVkMode,
  shape: u8,
  left: Child<'a>,
  right: Child<'a>,
  output: &'a Statement,
  structural: bool,
  owner_by_address: &FxHashMap<Address, usize>,
) -> Result<Streams<'a>, String> {
  let mut streams = Streams::default();
  streams.identity(keys.allowed, shape);
  child_with_mode(&mut streams, keys, mode, 0, left.transport());
  child_with_mode(&mut streams, keys, mode, 1, right.transport());
  streams.output_claim(&output.claim_bytes);
  streams.preimage(&left.statement.claim_bytes);
  streams.preimage(&right.statement.claim_bytes);
  for tree in advice_trees(left.statement, right.statement, output, structural)?
  {
    streams.extend(5, address_key(&tree.root), tree.serialized());
  }
  if structural {
    let candidates = merge_optional_sets(
      left.statement.assumptions.as_deref(),
      right.statement.assumptions.as_deref(),
    );
    for candidate in candidates {
      let owner = owner_by_address.get(&candidate).ok_or_else(|| {
        format!("aggregate assumption {} has no owning shard", candidate.hex())
      })?;
      let in_left_asm = left
        .statement
        .assumptions
        .as_ref()
        .is_some_and(|tree| tree.leaves.binary_search(&candidate).is_ok());
      let in_right_asm = right
        .statement
        .assumptions
        .as_ref()
        .is_some_and(|tree| tree.leaves.binary_search(&candidate).is_ok());
      let path = if !in_left_asm
        && in_right_asm
        && left.statement.subjects.shards.contains(*owner)
      {
        output.subjects.merkle_proof(&candidate, *owner)
      } else {
        None
      };
      streams.extend(6, address_key(&candidate), path_payload(path.as_ref())?);
    }
  }
  Ok(streams)
}

/// Shapes 13 and 14 (`FormalAdvice.streamsDischarge`): the child that assumes its role
/// binding in slot 0, the IxVM proof of the `Binding` claim in slot 1, the
/// output claim, and the preimages of both children's claims. The IxVM key
/// is added again after the child's; for an IxVM child that replaces its
/// own entry in place.
pub fn discharge<'a>(
  keys: Keys<'a>,
  child_proof: Transport<'a>,
  child_claim: &'a [u8],
  binding: Transport<'a>,
  binding_claim: &'a [u8],
  output: &'a [u8],
) -> Result<Streams<'a>, String> {
  discharge_with_mode(
    keys,
    IxvmVkMode::Dynamic,
    child_proof,
    child_claim,
    binding,
    binding_claim,
    output,
  )
}

/// Shapes 13 and 14 with explicit `kind = 0` VK mode.
pub fn discharge_with_mode<'a>(
  keys: Keys<'a>,
  mode: IxvmVkMode,
  child_proof: Transport<'a>,
  child_claim: &'a [u8],
  binding: Transport<'a>,
  binding_claim: &'a [u8],
  output: &'a [u8],
) -> Result<Streams<'a>, String> {
  if binding.kind != ChildKind::Ixvm {
    return Err("a binding proof is an IxVM proof".into());
  }
  let mut streams = Streams::default();
  streams.identity(keys.allowed, discharge_shape_code(child_proof.kind));
  child_with_mode(&mut streams, keys, mode, 0, child_proof);
  child_with_mode(&mut streams, keys, mode, 1, binding);
  streams.output_claim(output);
  streams.preimage(child_claim);
  streams.preimage(binding_claim);
  Ok(streams)
}

/// Shapes 15 and 16 (`FormalAdvice.streamsCatalog`): both children,
/// the output claim, then the node's preimages and trees in the order
/// [`crate::catalog::Plan::advice`] lists them.
pub fn catalog<'a>(
  keys: Keys<'a>,
  shape: u8,
  children: [Transport<'a>; 2],
  output: &'a [u8],
  preimages: &'a [Vec<u8>],
  trees: &[&'a CanonicalTree],
) -> Streams<'a> {
  let mut streams = Streams::default();
  streams.identity(keys.allowed, shape);
  for (slot, c) in (0u64..).zip(children) {
    child_with_mode(&mut streams, keys, IxvmVkMode::Dynamic, slot, c);
  }
  streams.output_claim(output);
  for preimage in preimages {
    streams.preimage(preimage);
  }
  for tree in trees {
    streams.extend(5, address_key(&tree.root), tree.serialized());
  }
  streams
}

#[cfg(test)]
mod tests {
  use super::*;

  /// A repeated key keeps its first position and takes the last payload.
  #[test]
  fn repeated_keys_replace_in_place() {
    let mut streams = Streams::default();
    streams.extend(1, vec![1], vec![1]);
    streams.extend(0, vec![0], vec![2]);
    streams.extend(1, vec![1], vec![3]);
    streams.extend(1, vec![0], vec![4]);
    let entries: Vec<_> = streams
      .entries()
      .iter()
      .map(|(c, k, p)| (*c, k.clone(), p.to_vec()))
      .collect();
    assert_eq!(
      entries,
      vec![(1, vec![1], vec![3]), (0, vec![0], vec![2]), (1, vec![0], vec![4])]
    );
  }

  #[test]
  fn keys_widen_bytes_and_digest_words() {
    let address = Address::hash(b"key");
    let key = address_key(&address);
    assert_eq!(key.len(), 64);
    assert_eq!(key[0], u64::from(address.as_bytes()[0]));
    let digest = digest_key(b"preimage");
    assert_eq!(digest.len(), 8);
    let hash = Address::hash(b"preimage");
    assert_eq!(
      digest[1],
      u64::from(u32::from_le_bytes(hash.as_bytes()[4..8].try_into().unwrap()))
    );
  }

  /// Equal assumption trees on both children and the output are one tree
  /// stream, at the position of its first use.
  #[test]
  fn repeated_trees_are_one_stream() {
    use crate::statement::{CanonicalTree, ShardSet, SubjectTree};
    let address = |label: &str| Address::hash(label.as_bytes());
    let (a, b, c) = (address("a"), address("b"), address("c"));
    let owners: FxHashMap<Address, usize> =
      [(a.clone(), 0), (b.clone(), 1), (c.clone(), 2)].into_iter().collect();
    let statement = |leaf: &Address, shard: usize| {
      Statement::new(
        crate::tests::ctx(),
        SubjectTree::canonical(
          vec![leaf.clone()],
          ShardSet::singleton(shard, 3),
        )
        .unwrap(),
        CanonicalTree::from_sorted(vec![c.clone()]).unwrap(),
      )
    };
    let (left, right) = (statement(&a, 0), statement(&b, 1));
    let c_root = left.assumptions.as_ref().unwrap().root.clone();
    let keys = Keys { allowed: b"allowed", ixvm: b"ixvm", aggr: b"aggr" };
    let child = |statement| Child {
      kind: ChildKind::Aggr,
      statement,
      proof: b"proof",
      claims: b"claims",
    };
    for structural in [false, true] {
      let output = Statement::join(&left, &right, structural, &owners).unwrap();
      assert_eq!(
        output.assumptions.as_ref().map(|t| t.root.clone()),
        Some(c_root.clone())
      );
      let streams = pair(
        keys,
        5,
        child(&left),
        child(&right),
        &output,
        structural,
        &owners,
      )
      .unwrap();
      let trees: Vec<Vec<u64>> = streams
        .entries()
        .iter()
        .filter(|(channel, _, _)| *channel == 5)
        .map(|(_, key, _)| key.clone())
        .collect();
      let root = |statement: &Statement| {
        address_key(&statement.subjects.canonical_tree().unwrap().root)
      };
      let assumptions = address_key(&left.assumptions.as_ref().unwrap().root);
      if structural {
        assert_eq!(trees, vec![assumptions]);
      } else {
        assert_eq!(
          trees,
          vec![root(&left), assumptions, root(&right), root(&output)]
        );
      }
      let keys: Vec<u64> =
        streams.entries().iter().filter(|e| e.0 == 1).map(|e| e.1[0]).collect();
      assert_eq!(keys, vec![1]);
    }
  }

  /// A7 axiom merging: fast path emits no extra channel-5 trees; distinct
  /// non-empty user-axiom trees prepend `[left, right, output]` on channel 5.
  #[test]
  fn a7_axiom_merge_streams_match_circuit_order() {
    use crate::statement::{CanonicalTree, ShardSet, SubjectTree};
    let address = |label: &str| Address::hash(label.as_bytes());
    let (a, b, ax1, ax2) =
      (address("subj-a"), address("subj-b"), address("ax1"), address("ax2"));
    let owners: FxHashMap<Address, usize> =
      [(a.clone(), 0), (b.clone(), 1)].into_iter().collect();
    let ax1_tree =
      CanonicalTree::from_sorted(vec![ax1.clone()]).unwrap().unwrap();
    let ax2_tree =
      CanonicalTree::from_sorted(vec![ax2.clone()]).unwrap().unwrap();
    let mut union_leaves = vec![ax1.clone(), ax2.clone()];
    union_leaves.sort_unstable();
    let union_tree = CanonicalTree::from_sorted(union_leaves).unwrap().unwrap();

    let mk = |leaf: &Address,
              shard: usize,
              ax: Option<std::sync::Arc<CanonicalTree>>| {
      let mut ctx = crate::tests::ctx();
      ctx.axioms = ax.as_ref().map(|t| t.root.clone());
      Statement::with_axioms(
        ctx,
        SubjectTree::canonical(
          vec![leaf.clone()],
          ShardSet::singleton(shard, 2),
        )
        .unwrap(),
        None,
        ax,
      )
      .unwrap()
    };

    let keys = Keys { allowed: b"allowed", ixvm: b"ixvm", aggr: b"aggr" };
    let child = |statement| Child {
      kind: ChildKind::Aggr,
      statement,
      proof: b"proof",
      claims: b"claims",
    };

    // Fast path: single-sided axioms (Some, None) -> inherits left, zero channel-5 axiom trees.
    let left_ax1 = mk(&a, 0, Some(ax1_tree.clone()));
    let right_none = mk(&b, 1, None);
    let out_fast =
      Statement::join(&left_ax1, &right_none, true, &owners).unwrap();
    assert_eq!(out_fast.ctx.axioms, Some(ax1_tree.root.clone()));
    let s_fast = pair(
      keys,
      9,
      child(&left_ax1),
      child(&right_none),
      &out_fast,
      true,
      &owners,
    )
    .unwrap();
    assert!(s_fast.entries().iter().all(|(c, _, _)| *c != 5));

    // Fast path: identical axioms -> zero channel-5 axiom trees.
    let right_ax1 = mk(&b, 1, Some(ax1_tree.clone()));
    let out_same =
      Statement::join(&left_ax1, &right_ax1, true, &owners).unwrap();
    assert_eq!(out_same.ctx.axioms, Some(ax1_tree.root.clone()));
    let s_same = pair(
      keys,
      9,
      child(&left_ax1),
      child(&right_ax1),
      &out_same,
      true,
      &owners,
    )
    .unwrap();
    assert!(s_same.entries().iter().all(|(c, _, _)| *c != 5));

    // Slow path: distinct non-empty axioms -> merges union & emits [left, right, output] on ch 5.
    let right_ax2 = mk(&b, 1, Some(ax2_tree.clone()));
    for structural in [false, true] {
      let out =
        Statement::join(&left_ax1, &right_ax2, structural, &owners).unwrap();
      assert_eq!(out.ctx.axioms, Some(union_tree.root.clone()));
      assert_eq!(
        out.axioms.as_ref().map(|t| t.root.clone()),
        Some(union_tree.root.clone())
      );
      let streams = pair(
        keys,
        if structural { 9 } else { 5 },
        child(&left_ax1),
        child(&right_ax2),
        &out,
        structural,
        &owners,
      )
      .unwrap();
      let trees: Vec<Vec<u64>> = streams
        .entries()
        .iter()
        .filter(|(c, _, _)| *c == 5)
        .map(|(_, k, _)| k.clone())
        .collect();
      if structural {
        assert_eq!(
          trees,
          vec![
            address_key(&ax1_tree.root),
            address_key(&ax2_tree.root),
            address_key(&union_tree.root),
          ]
        );
      } else {
        assert_eq!(
          trees,
          vec![
            address_key(&ax1_tree.root),
            address_key(&ax2_tree.root),
            address_key(&union_tree.root),
            address_key(&left_ax1.subjects.root),
            address_key(&right_ax2.subjects.root),
            address_key(&out.subjects.root),
          ]
        );
      }
    }

    // Distinct axiom roots without canonical trees must fail closed.
    let mut bare_ctx_l = crate::tests::ctx();
    bare_ctx_l.axioms = Some(ax1_tree.root.clone());
    let mut bare_ctx_r = crate::tests::ctx();
    bare_ctx_r.axioms = Some(ax2_tree.root.clone());
    let bare_l = Statement::new(
      bare_ctx_l,
      SubjectTree::canonical(vec![a], ShardSet::singleton(0, 2)).unwrap(),
      None,
    );
    let bare_r = Statement::new(
      bare_ctx_r,
      SubjectTree::canonical(vec![b], ShardSet::singleton(1, 2)).unwrap(),
      None,
    );
    assert!(Statement::join(&bare_l, &bare_r, true, &owners).is_err());
  }

  #[test]
  fn fixed_ixvm_vk_mode_omits_channel_1_key_0_and_keeps_key_1() {
    use crate::statement::{ShardSet, SubjectTree};
    let address = |label: &str| Address::hash(label.as_bytes());
    let (a, b) = (address("left-a"), address("right-b"));
    let owners: FxHashMap<Address, usize> =
      [(a.clone(), 0), (b.clone(), 1)].into_iter().collect();
    let left = Statement::new(
      crate::tests::ctx(),
      SubjectTree::canonical(vec![a], ShardSet::singleton(0, 2)).unwrap(),
      None,
    );
    let right = Statement::new(
      crate::tests::ctx(),
      SubjectTree::canonical(vec![b], ShardSet::singleton(1, 2)).unwrap(),
      None,
    );
    let output = Statement::join(&left, &right, true, &owners).unwrap();
    let keys = Keys { allowed: b"allowed", ixvm: b"ixvm-vk", aggr: b"aggr-vk" };
    let vk_keys = |streams: &Streams<'_>| -> Vec<u64> {
      streams
        .entries()
        .iter()
        .filter(|(c, _, _)| *c == 1)
        .map(|(_, k, _)| k[0])
        .collect()
    };
    let non_vk_entries =
      |streams: &Streams<'_>| -> Vec<(u64, Vec<u64>, Vec<u8>)> {
        streams
          .entries()
          .iter()
          .filter(|(c, _, _)| *c != 1)
          .map(|(c, k, p)| (*c, k.clone(), p.to_vec()))
          .collect()
      };

    // Wrap shape 0 (Ixvm): FixedInCircuit omits channel 1 key 0; Dynamic keeps it.
    let ixvm_t =
      Transport { kind: ChildKind::Ixvm, proof: b"p0", claims: b"c0" };
    let aggr_t =
      Transport { kind: ChildKind::Aggr, proof: b"p1", claims: b"c1" };
    let dyn_w0 = wrap_with_mode(keys, IxvmVkMode::Dynamic, 0, ixvm_t);
    let fix_w0 = wrap_with_mode(keys, IxvmVkMode::FixedInCircuit, 0, ixvm_t);
    assert_eq!(vk_keys(&dyn_w0), vec![0]);
    assert_eq!(vk_keys(&fix_w0), Vec::<u64>::new());
    assert_eq!(non_vk_entries(&dyn_w0), non_vk_entries(&fix_w0));

    // Wrap shape 1 (Aggr): channel 1 key 1 is required in BOTH modes.
    let dyn_w1 = wrap_with_mode(keys, IxvmVkMode::Dynamic, 1, aggr_t);
    let fix_w1 = wrap_with_mode(keys, IxvmVkMode::FixedInCircuit, 1, aggr_t);
    assert_eq!(vk_keys(&dyn_w1), vec![1]);
    assert_eq!(vk_keys(&fix_w1), vec![1]);
    assert_eq!(non_vk_entries(&dyn_w1), non_vk_entries(&fix_w1));

    // Pair joins across all 4 (left_kind, right_kind) combinations.
    for (lk, rk, expected_dyn, expected_fix) in [
      (ChildKind::Ixvm, ChildKind::Ixvm, vec![0], vec![]),
      (ChildKind::Ixvm, ChildKind::Aggr, vec![0, 1], vec![1]),
      (ChildKind::Aggr, ChildKind::Ixvm, vec![1, 0], vec![1]),
      (ChildKind::Aggr, ChildKind::Aggr, vec![1], vec![1]),
    ] {
      let shape = crate::protocol::structural_shape_code(lk, rk);
      let lc =
        Child { kind: lk, statement: &left, proof: b"lp", claims: b"lc" };
      let rc =
        Child { kind: rk, statement: &right, proof: b"rp", claims: b"rc" };
      let dyn_p = pair_with_mode(
        keys,
        IxvmVkMode::Dynamic,
        shape,
        lc,
        rc,
        &output,
        true,
        &owners,
      )
      .unwrap();
      let fix_p = pair_with_mode(
        keys,
        IxvmVkMode::FixedInCircuit,
        shape,
        lc,
        rc,
        &output,
        true,
        &owners,
      )
      .unwrap();
      assert_eq!(vk_keys(&dyn_p), expected_dyn);
      assert_eq!(vk_keys(&fix_p), expected_fix);
      assert_eq!(non_vk_entries(&dyn_p), non_vk_entries(&fix_p));
    }

    // Discharge shapes 13 (Ixvm + Ixvm binding) & 14 (Aggr + Ixvm binding).
    let dyn_d13 = discharge_with_mode(
      keys,
      IxvmVkMode::Dynamic,
      ixvm_t,
      b"child",
      ixvm_t,
      b"bind",
      b"out",
    )
    .unwrap();
    let fix_d13 = discharge_with_mode(
      keys,
      IxvmVkMode::FixedInCircuit,
      ixvm_t,
      b"child",
      ixvm_t,
      b"bind",
      b"out",
    )
    .unwrap();
    assert_eq!(vk_keys(&dyn_d13), vec![0]);
    assert_eq!(vk_keys(&fix_d13), Vec::<u64>::new());
    assert_eq!(non_vk_entries(&dyn_d13), non_vk_entries(&fix_d13));

    let dyn_d14 = discharge_with_mode(
      keys,
      IxvmVkMode::Dynamic,
      aggr_t,
      b"child",
      ixvm_t,
      b"bind",
      b"out",
    )
    .unwrap();
    let fix_d14 = discharge_with_mode(
      keys,
      IxvmVkMode::FixedInCircuit,
      aggr_t,
      b"child",
      ixvm_t,
      b"bind",
      b"out",
    )
    .unwrap();
    assert_eq!(vk_keys(&dyn_d14), vec![1, 0]);
    assert_eq!(vk_keys(&fix_d14), vec![1]);
    assert_eq!(non_vk_entries(&dyn_d14), non_vk_entries(&fix_d14));
  }

  #[test]
  fn unidirectional_dag_discharge_keeps_left_assumptions() {
    use crate::advice::structural_path_advice;
    use crate::statement::{CanonicalTree, ShardSet, SubjectTree};
    let address = |label: &str| Address::hash(label.as_bytes());
    let (a, b) = (address("left-subj"), address("right-subj"));
    let owners: FxHashMap<Address, usize> =
      [(a.clone(), 0), (b.clone(), 1)].into_iter().collect();
    // Right depends on left (`a`): discharged! Left depends on right (`b`): NOT discharged!
    let left = Statement::new(
      crate::tests::ctx(),
      SubjectTree::canonical(vec![a.clone()], ShardSet::singleton(0, 2))
        .unwrap(),
      CanonicalTree::from_sorted(vec![b.clone()]).unwrap(),
    );
    let right = Statement::new(
      crate::tests::ctx(),
      SubjectTree::canonical(vec![b.clone()], ShardSet::singleton(1, 2))
        .unwrap(),
      CanonicalTree::from_sorted(vec![a.clone()]).unwrap(),
    );
    for structural in [false, true] {
      let out = Statement::join(&left, &right, structural, &owners).unwrap();
      let rem: Vec<Address> =
        out.assumptions.as_ref().map(|t| t.leaves.to_vec()).unwrap_or_default();
      assert_eq!(
        rem,
        vec![b.clone()],
        "left assumption b must survive; right assumption a must discharge"
      );
      if structural {
        let paths =
          structural_path_advice(&left, &right, &out, &owners).unwrap();
        let by_addr: FxHashMap<Address, Vec<u8>> = paths.into_iter().collect();
        assert_eq!(by_addr[&b], vec![0], "left assumption must get choice 0");
        assert_eq!(
          by_addr[&a].first(),
          Some(&1),
          "right assumption owned by left must get choice 1"
        );
      }
    }
  }
}
