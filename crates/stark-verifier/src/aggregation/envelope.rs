//! Canonical byte representation of an aggregation step witness.

mod dynamic;
mod eval_discharge;
mod pair;

use super::{RANGE_LEAF_ENTRY, WRAP_AGGREGATE_ENTRY, WRAP_IXVM_ENTRY};
use aiur::library::advice::{Entry, Payload};
use aiur::library::io::{Invocation, Stream, Streams};
use multi_stark::{p3_field::PrimeField64, types::Val};
use std::collections::BTreeMap;

pub const ENTRY: &str = "MultiStark::ix_aggr";
const VERSION: u8 = 1;
const LIMIT: u64 = 1 << 40;
const BLOB_COUNT: usize = 25;

#[derive(Default)]
pub struct Child {
  pub vk: Vec<u8>,
  pub claims: Vec<u8>,
  pub proof: Vec<u8>,
}

#[derive(Default)]
pub struct Range {
  pub vk: Vec<u8>,
  pub preamble: Vec<u8>,
  pub proofs: Vec<u8>,
}

/// The triples of tree preimages are in left, right, output order.
#[derive(Default)]
pub struct Witness {
  pub shape: u8,
  pub aux_kinds: [u8; 2],
  pub allowed: Vec<u8>,
  pub children: [Child; 2],
  pub output: Vec<u8>,
  pub child_preimages: [Vec<u8>; 2],
  pub extra_preimages: [Vec<u8>; 3],
  pub subject_trees: [Vec<u8>; 3],
  pub assumption_trees: [Vec<u8>; 3],
  pub axiom_trees: [Vec<u8>; 3],
  pub range: Range,
  pub paths: Vec<([u8; 32], Vec<u8>)>,
}

fn length(value: usize) -> Result<u64, String> {
  let n = u64::try_from(value)
    .map_err(|e| format!("aggregation length exceeds u64: {e}"))?;
  if n >= LIMIT {
    return Err("aggregation length must be below 2^40".into());
  }
  Ok(n)
}

impl Witness {
  fn blobs(&self) -> [&[u8]; BLOB_COUNT] {
    [
      &self.allowed,
      &self.children[0].vk,
      &self.children[0].claims,
      &self.children[0].proof,
      &self.children[1].vk,
      &self.children[1].claims,
      &self.children[1].proof,
      &self.output,
      &self.child_preimages[0],
      &self.child_preimages[1],
      &self.extra_preimages[0],
      &self.extra_preimages[1],
      &self.extra_preimages[2],
      &self.subject_trees[0],
      &self.subject_trees[1],
      &self.subject_trees[2],
      &self.assumption_trees[0],
      &self.assumption_trees[1],
      &self.assumption_trees[2],
      &self.axiom_trees[0],
      &self.axiom_trees[1],
      &self.axiom_trees[2],
      &self.range.vk,
      &self.range.preamble,
      &self.range.proofs,
    ]
  }

  /// Encode v1, sorting structural paths by raw address. Each candidate has
  /// exactly one nonempty choice. The count and lengths are little-endian.
  pub fn encode(&self) -> Result<Vec<u8>, String> {
    if self.shape > 18 {
      return Err(format!("unknown aggregation shape {}", self.shape));
    }
    let count = length(self.paths.len())?;
    let mut paths: Vec<_> = self.paths.iter().collect();
    paths.sort_unstable_by_key(|p| p.0);
    if paths.windows(2).any(|pair| pair[0].0 == pair[1].0) {
      return Err("duplicate aggregation path candidate".into());
    }
    let blobs = self.blobs();
    let mut size = 4 + 8 * (BLOB_COUNT + 1);
    for blob in blobs {
      length(blob.len())?;
      size =
        size.checked_add(blob.len()).ok_or("aggregation envelope too large")?;
    }
    for (_, payload) in &paths {
      if payload.is_empty() {
        return Err("empty aggregation path choice".into());
      }
      length(payload.len())?;
      size = size
        .checked_add(40)
        .and_then(|n| n.checked_add(payload.len()))
        .ok_or("aggregation envelope too large")?;
    }
    length(size)?;
    let mut out = Vec::new();
    out
      .try_reserve_exact(size)
      .map_err(|e| format!("cannot allocate aggregation envelope: {e}"))?;
    out.extend([VERSION, self.shape, self.aux_kinds[0], self.aux_kinds[1]]);
    for blob in blobs {
      out.extend((blob.len() as u64).to_le_bytes());
      out.extend_from_slice(blob);
    }
    out.extend(count.to_le_bytes());
    for (candidate, payload) in paths {
      out.extend_from_slice(candidate);
      out.extend((payload.len() as u64).to_le_bytes());
      out.extend_from_slice(payload);
    }
    Ok(out)
  }
}

fn claim_digest(bytes: &[u8], kind: u64) -> Result<[u64; 8], String> {
  let rows = crate::compress_wrap::decode_claims(bytes)?;
  let [claim] = rows.as_slice() else {
    return Err("aggregation child needs exactly one claim".into());
  };
  let start = if kind == 0 { 2 } else { 10 };
  if claim.len() != start + 8 {
    return Err(format!(
      "invalid kind-{kind} child claim width {}",
      claim.len()
    ));
  }
  let mut digest = [0; 8];
  for (word, value) in digest.iter_mut().zip(&claim[start..]) {
    *word = value.as_canonical_u64();
    if *word > u64::from(u32::MAX) {
      return Err("non-u32 aggregation child claim digest".into());
    }
  }
  Ok(digest)
}

fn leaf_addresses(bytes: &[u8]) -> Result<Vec<[u8; 32]>, String> {
  let mut rest = bytes;
  let parsed = ixon::assumption_tree::AssumptionTree::get(&mut rest)?;
  if !rest.is_empty() {
    return Err("trailing bytes after aggregation assumption tree".into());
  }
  let leaves: Vec<_> = parsed.leaves().iter().map(|a| *a.as_bytes()).collect();
  if leaves.is_empty() || leaves.windows(2).any(|w| w[0] >= w[1]) {
    return Err(
      "expected a nonempty, strictly ordered canonical assumption tree".into(),
    );
  }
  Ok(leaves)
}

struct Ordinary<'a> {
  slots: BTreeMap<(u64, &'a [u64]), Payload<'a>>,
  fixed_ixvm: bool,
}

impl<'a> Ordinary<'a> {
  fn new(streams: &'a Streams) -> Result<Self, String> {
    Self::from_entries(streams.0.iter().map(|s| Entry {
      channel: s.channel,
      key: &s.key,
      payload: Payload::Words(&s.values),
    }))
  }

  fn from_entries(
    entries: impl IntoIterator<Item = Entry<'a>>,
  ) -> Result<Self, String> {
    let mut slots = BTreeMap::new();
    for stream in entries {
      // The ordinary Goldilocks host loads all arenas before reading any slot.
      if stream.channel >= 256 {
        return Err(
          "ordinary aggregation channel exceeds the host range".into(),
        );
      }
      if stream.key.iter().any(|&word| word >= Val::ORDER_U64)
        || matches!(stream.payload, Payload::Words(words) if words.iter().any(|&w| w >= Val::ORDER_U64))
      {
        return Err("noncanonical ordinary aggregation field element".into());
      }
      if slots.insert((stream.channel, stream.key), stream.payload).is_some() {
        return Err("duplicate ordinary aggregation stream key".into());
      }
    }
    Ok(Self { slots, fixed_ixvm: false })
  }

  fn with_fixed_ixvm(mut self, fixed_ixvm: bool) -> Self {
    self.fixed_ixvm = fixed_ixvm;
    self
  }

  fn bytes(&self, channel: u64, key: u64) -> Result<Vec<u8>, String> {
    self.keyed(channel, &[key])
  }

  fn vk_bytes(&self, kind: u64) -> Result<Vec<u8>, String> {
    if self.fixed_ixvm && kind == 0 {
      return Ok(Vec::new());
    }
    self.bytes(1, kind)
  }

  fn child(&self, slot: u64, kind: u64) -> Result<Child, String> {
    Ok(Child {
      vk: self.vk_bytes(kind)?,
      claims: self.bytes(2, slot)?,
      proof: self.bytes(0, slot)?,
    })
  }

  fn attach_proved_child(
    &self,
    witness: &mut Witness,
    slot: usize,
    kind: u64,
  ) -> Result<(), String> {
    let child = self.child(slot as u64, kind)?;
    let digest = claim_digest(&child.claims, kind)?;
    witness.child_preimages[slot] = self.keyed(4, &digest)?;
    witness.children[slot] = child;
    Ok(())
  }

  fn attach_proved_children(
    &self,
    witness: &mut Witness,
    kinds: &[u64],
  ) -> Result<(), String> {
    for (slot, &kind) in kinds.iter().enumerate() {
      self.attach_proved_child(witness, slot, kind)?;
    }
    Ok(())
  }

  fn tree(&self, address: [u8; 32]) -> Result<Vec<u8>, String> {
    self.keyed(5, &address.map(u64::from))
  }

  fn address_preimage(&self, address: [u8; 32]) -> Result<Vec<u8>, String> {
    let mut digest = [0u64; 8];
    for (out, bytes) in digest.iter_mut().zip(address.as_chunks::<4>().0) {
      *out = u64::from(u32::from_le_bytes(*bytes));
    }
    self.keyed(4, &digest)
  }

  fn axiom_merge(
    &self,
    left: Option<[u8; 32]>,
    right: Option<[u8; 32]>,
    output: Option<[u8; 32]>,
  ) -> Result<[Vec<u8>; 3], String> {
    // Only two distinct nonempty axiom sets require opening any tree.
    if let (Some(l), Some(r)) = (left, right)
      && l != r
    {
      let out =
        output.ok_or("two distinct axiom sets require an output axiom set")?;
      return Ok([self.tree(l)?, self.tree(r)?, self.tree(out)?]);
    }
    Ok(Default::default())
  }

  fn keyed(&self, channel: u64, key: &[u64]) -> Result<Vec<u8>, String> {
    let values = self.slots.get(&(channel, key)).copied().ok_or_else(|| {
      format!("missing ordinary aggregation stream ({channel}, {key:?})")
    })?;
    match values {
      Payload::Bytes(bytes) => {
        length(bytes.len())?;
        Ok(bytes.to_vec())
      },
      Payload::Words(words) => {
        length(words.len())?;
        words.iter().copied().map(|v| u8::try_from(v).map_err(|e| {
          format!("non-byte value {v} in ordinary aggregation stream ({channel}, {key:?}): {e}")
        })).collect()
      },
    }
  }
}

/// Translate the private inputs of an ordinary aggregation invocation to a
/// single envelope stream. The public digest words are copied unchanged.
/// Each ordinary aggregation shape has its own checked private-slot selection.
pub fn project(input: &Invocation) -> Result<Invocation, String> {
  check_public_words(&input.args)?;
  let bytes = encode_slots(&input.entry, Ordinary::new(&input.streams)?)?;
  Ok(Invocation {
    entry: ENTRY.into(),
    args: input.args.clone(),
    streams: Streams(vec![Stream {
      channel: 0,
      key: vec![0],
      values: bytes.into_iter().map(u64::from).collect(),
    }]),
  })
}

/// Encode the private envelope directly from the controller's byte streams.
pub fn project_bytes<'a>(
  args: &[u64],
  streams: impl IntoIterator<Item = (u64, &'a [u64], &'a [u8])>,
) -> Result<Vec<u8>, String> {
  check_public_words(args)?;
  let entries = streams.into_iter().map(|(channel, key, bytes)| Entry {
    channel,
    key,
    payload: Payload::Bytes(bytes),
  });
  encode_slots(ENTRY, Ordinary::from_entries(entries)?)
}

/// Encode the split private witness directly from the controller's byte streams:
/// slot 0 is the envelope with both children's sections empty, and slots 1..=6 are
/// `[child0.vk, child0.claims, child0.proof, child1.vk, child1.claims, child1.proof]`.
/// When `fixed_ixvm` is true, `kind = 0` verifying-key reads omit channel `(1, 0)`
/// and produce empty `vk` bytes (leaving `kind = 1` verifying-key reads unchanged).
/// When child 1 carries the exact same nonempty verifying key as child 0, slot 4 is
/// left empty and `AggrSplit.verify` aliases child 1's verifying key to slot 1.
pub fn project_split_bytes_with_mode<'a>(
  args: &[u64],
  streams: impl IntoIterator<Item = (u64, &'a [u64], &'a [u8])>,
  fixed_ixvm: bool,
) -> Result<[Vec<u8>; 7], String> {
  check_public_words(args)?;
  let entries = streams.into_iter().map(|(channel, key, bytes)| Entry {
    channel,
    key,
    payload: Payload::Bytes(bytes),
  });
  let slots = Ordinary::from_entries(entries)?.with_fixed_ixvm(fixed_ixvm);
  let mut witness = build_witness(ENTRY, slots)?;
  let [c0, mut c1] = std::mem::take(&mut witness.children);
  if !c0.vk.is_empty() && c1.vk == c0.vk {
    c1.vk.clear();
  }
  let emptied = witness.encode()?;
  Ok([emptied, c0.vk, c0.claims, c0.proof, c1.vk, c1.claims, c1.proof])
}

/// Encode the split private witness in dynamic-VK mode (`fixed_ixvm = false`).
pub fn project_split_bytes<'a>(
  args: &[u64],
  streams: impl IntoIterator<Item = (u64, &'a [u64], &'a [u8])>,
) -> Result<[Vec<u8>; 7], String> {
  project_split_bytes_with_mode(args, streams, false)
}

fn check_public_words(args: &[u64]) -> Result<(), String> {
  if args.len() != 16 || args.iter().any(|&v| v > u64::from(u32::MAX)) {
    return Err("expected sixteen public u32 digest words".into());
  }
  Ok(())
}

fn encode_slots(entry: &str, slots: Ordinary<'_>) -> Result<Vec<u8>, String> {
  build_witness(entry, slots)?.encode()
}

fn build_witness(entry: &str, slots: Ordinary<'_>) -> Result<Witness, String> {
  let shape = slots.bytes(6, 0)?;
  let [shape] = shape.as_slice() else {
    return Err("ordinary aggregation shape must be one byte".into());
  };
  let specialized = match entry {
    ENTRY => None,
    WRAP_IXVM_ENTRY => Some(0),
    WRAP_AGGREGATE_ENTRY => Some(1),
    RANGE_LEAF_ENTRY => Some(10),
    _ => return Err("expected an ordinary aggregation entry".into()),
  };
  if specialized.is_some_and(|kind| kind != *shape) {
    return Err(
      "ordinary aggregation entry name disagrees with its shape".into(),
    );
  }
  let mut witness = Witness { shape: *shape, ..Default::default() };
  match *shape {
    0 | 1 => witness.children[0] = slots.child(0, u64::from(*shape))?,
    2..=9 | 15 => pair::project(&slots, &mut witness)?,
    16 => pair::catalog(&slots, &mut witness)?,
    17 => dynamic::project(&slots, &mut witness)?,
    18 => eval_discharge::project(&slots, &mut witness)?,
    10 => {
      witness.output = slots.bytes(2, 2)?;
      witness.range = Range {
        vk: slots.vk_bytes(0)?,
        preamble: slots.bytes(0, 0)?,
        proofs: slots.bytes(0, 1)?,
      };
    },
    11 => {
      slots.attach_proved_children(&mut witness, &[1, 1])?;
      witness.output = slots.bytes(2, 2)?;
    },
    12 => {
      slots.attach_proved_children(&mut witness, &[1])?;
      witness.range.vk = slots.vk_bytes(0)?;
      witness.range.preamble = slots.bytes(0, 1)?;
    },
    13 | 14 => {
      slots
        .attach_proved_children(&mut witness, &[u64::from(*shape - 13), 0])?;
      witness.output = slots.bytes(2, 2)?;
    },
    _ => {
      return Err(format!("unknown ordinary aggregation shape {shape}"));
    },
  }
  witness.allowed = slots.bytes(3, 0)?;
  Ok(witness)
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::aggregation::{
    WrappedChild, child_wrap_invocation, range_leaf_invocation,
  };

  fn expected(
    shape: u8,
    aux: [u8; 2],
    blobs: &[Vec<u8>],
    paths: &[([u8; 32], Vec<u8>)],
  ) -> Vec<u8> {
    assert_eq!(blobs.len(), 25);
    let mut bytes = vec![1, shape, aux[0], aux[1]];
    for v in blobs {
      bytes.extend_from_slice(&(v.len() as u64).to_le_bytes());
      bytes.extend(v);
    }
    bytes.extend((paths.len() as u64).to_le_bytes());
    for (key, value) in paths {
      bytes.extend(key);
      bytes.extend((value.len() as u64).to_le_bytes());
      bytes.extend(value);
    }
    bytes
  }

  #[test]
  fn all_blob_positions_and_path_order_match_the_v1_wire_layout() {
    let field = |n: u8| vec![n, n + 1];
    let lo = ([0u8; 32], vec![0]);
    let hi = ([255u8; 32], vec![1, 9]);
    let mut w = Witness {
      shape: 18,
      aux_kinds: [3, 4],
      allowed: field(1),
      children: [
        Child { vk: field(2), claims: field(3), proof: field(4) },
        Child { vk: field(5), claims: field(6), proof: field(7) },
      ],
      output: field(8),
      child_preimages: [field(9), field(10)],
      extra_preimages: [field(11), field(12), field(13)],
      subject_trees: [field(14), field(15), field(16)],
      assumption_trees: [field(17), field(18), field(19)],
      axiom_trees: [field(20), field(21), field(22)],
      range: Range { vk: field(23), preamble: field(24), proofs: field(25) },
      paths: vec![hi.clone(), lo.clone()],
    };
    assert_eq!(
      w.encode().unwrap(),
      expected(
        18,
        [3, 4],
        &(1..=25).map(field).collect::<Vec<_>>(),
        &[lo.clone(), hi]
      )
    );
    w.paths.push(lo);
    assert!(w.encode().unwrap_err().contains("duplicate"));
    w.paths = vec![([9; 32], vec![])];
    assert!(w.encode().unwrap_err().contains("empty"));
    w.shape = 19;
    assert!(w.encode().unwrap_err().contains("unknown"));
    assert_eq!(length(0).unwrap(), 0);
    #[cfg(target_pointer_width = "64")]
    assert!(length(1usize << 40).is_err());
  }

  #[test]
  fn projection_preserves_public_inputs_and_selects_the_exact_slots() {
    let allowed = vec![11, 12];
    for (shape, mut input) in [
      (
        0,
        child_wrap_invocation(
          WrappedChild::Ixvm,
          &allowed,
          &[13],
          &[14],
          &[15],
          &[16],
        ),
      ),
      (
        1,
        child_wrap_invocation(
          WrappedChild::Aggregate,
          &allowed,
          &[13],
          &[14],
          &[15],
          &[16],
        ),
      ),
      (10, range_leaf_invocation(&allowed, &[13], &[14], &[15], &[16])),
    ] {
      let original_name = input.entry.clone();
      for name in [original_name.as_str(), ENTRY] {
        input.entry = name.into();
        let got = project(&input).unwrap();
        assert_eq!(got.entry, ENTRY);
        assert_eq!(got.args, input.args);
        let [private] = got.streams.0.as_slice() else {
          panic!("expected one private stream")
        };
        assert_eq!((private.channel, private.key.as_slice()), (0, &[0][..]));
        let byte_slots = input
          .streams
          .0
          .iter()
          .map(|stream| {
            let bytes = stream
              .values
              .iter()
              .map(|&w| u8::try_from(w).unwrap())
              .collect::<Vec<_>>();
            (stream.channel, stream.key.as_slice(), bytes)
          })
          .collect::<Vec<_>>();
        let bytes = project_bytes(
          &input.args,
          byte_slots
            .iter()
            .map(|(channel, key, bytes)| (*channel, *key, bytes.as_slice())),
        )
        .unwrap();
        let mut fields = vec![Vec::new(); 25];
        fields[0] = allowed.clone();
        if shape == 10 {
          fields[7] = vec![14];
          fields[22] = vec![13];
          fields[23] = vec![15];
          fields[24] = vec![16];
        } else {
          fields[1] = vec![13];
          fields[2] = vec![15];
          fields[3] = vec![16];
        }
        assert_eq!(bytes, expected(shape, [0, 0], &fields, &[]));
        assert_eq!(
          private.values,
          bytes.into_iter().map(u64::from).collect::<Vec<_>>()
        );
      }
    }
  }

  #[test]
  fn projection_rejects_ambiguous_or_malformed_inputs() {
    let input = range_leaf_invocation(&[1], &[2], &[3], &[4], &[5]);
    let mut x = input.clone();
    x.args[0] = 1u64 << 32;
    assert!(project(&x).is_err());
    let mut x = input.clone();
    x.streams.0.push(x.streams.0[0].clone());
    assert!(project(&x).is_err());
    let mut x = input.clone();
    x.streams.0.iter_mut().find(|s| s.channel == 6).unwrap().values =
      vec![10, 0];
    assert!(project(&x).is_err());
    let mut x = input.clone();
    x.streams.0.iter_mut().find(|s| s.channel == 6).unwrap().values = vec![11];
    assert!(project(&x).is_err());
    let mut x = input.clone();
    x.streams.0.iter_mut().find(|s| s.channel == 3).unwrap().values = vec![300];
    assert!(project(&x).is_err());
    let mut x = input.clone();
    x.streams.0.pop();
    assert!(project(&x).is_err());
    let mut x = input.clone();
    x.streams.0.push(Stream { channel: 256, key: vec![0], values: vec![] });
    assert!(project(&x).is_err());
    let mut x = input.clone();
    x.streams.0.push(Stream {
      channel: 7,
      key: vec![Val::ORDER_U64],
      values: vec![],
    });
    assert!(project(&x).is_err());
    let mut x = input.clone();
    x.entry = ENTRY.into();
    x.streams.0.iter_mut().find(|s| s.channel == 6).unwrap().values = vec![19];
    assert!(
      project(&x).unwrap_err().contains("unknown ordinary aggregation shape")
    );
    let mut x = input;
    x.entry = WRAP_IXVM_ENTRY.into();
    assert!(project(&x).is_err());
  }

  #[test]
  fn split_projection_omits_duplicate_child1_vk_only_when_equal() {
    let encode_single_claim = |words: &[u64]| -> Vec<u8> {
      let mut out = Vec::with_capacity((2 + words.len()) * 8);
      out.extend_from_slice(&1u64.to_le_bytes());
      out.extend_from_slice(&(words.len() as u64).to_le_bytes());
      for &w in words {
        out.extend_from_slice(&w.to_le_bytes());
      }
      out
    };
    let args = [0u64; 16];
    let allowed = vec![11u8, 12];
    let vk0 = vec![0xAAu8, 0xBB, 0xCC];
    let vk1 = vec![0xDDu8, 0xEE];
    let dig0 = [1u64, 2, 3, 4, 5, 6, 7, 8];
    let dig1 = [9u64, 10, 11, 12, 13, 14, 15, 16];
    let mut k0_claim_words = vec![1u64, 0];
    k0_claim_words.extend_from_slice(&dig0);
    let mut k1_claim_words = vec![1u64, 0];
    k1_claim_words.extend_from_slice(&[0u64; 8]);
    k1_claim_words.extend_from_slice(&dig1);
    let c0_k0 = encode_single_claim(&k0_claim_words);
    let c0_k1 = encode_single_claim(&k1_claim_words);
    let p0 = vec![0x10u8, 0x11];
    let p1 = vec![0x20u8, 0x21];
    let pre0 = vec![0x30u8];
    let pre1 = vec![0x31u8];
    let out_claim = vec![0x40u8];

    // Shape 13 (`kinds = [0, 0]`): child 0 and child 1 share `vk0` -> slot 4 omitted.
    let same_slots = project_split_bytes(
      &args,
      [
        (6u64, &[0u64][..], &[13u8][..]),
        (3, &[0], allowed.as_slice()),
        (1, &[0], vk0.as_slice()),
        (2, &[0], c0_k0.as_slice()),
        (0, &[0], p0.as_slice()),
        (2, &[1], c0_k0.as_slice()),
        (0, &[1], p1.as_slice()),
        (4, &dig0, pre0.as_slice()),
        (2, &[2], out_claim.as_slice()),
      ],
    )
    .unwrap();
    assert_eq!(same_slots[1], vk0);
    assert!(same_slots[4].is_empty());
    assert_eq!(same_slots[2], c0_k0);
    assert_eq!(same_slots[3], p0);
    assert_eq!(same_slots[5], c0_k0);
    assert_eq!(same_slots[6], p1);

    // Shape 14 (`kinds = [1, 0]`): child 0 uses `vk1` and child 1 uses `vk0` -> both preserved.
    let diff_slots = project_split_bytes(
      &args,
      [
        (6u64, &[0u64][..], &[14u8][..]),
        (3, &[0], allowed.as_slice()),
        (1, &[0], vk0.as_slice()),
        (1, &[1], vk1.as_slice()),
        (2, &[0], c0_k1.as_slice()),
        (0, &[0], p0.as_slice()),
        (2, &[1], c0_k0.as_slice()),
        (0, &[1], p1.as_slice()),
        (4, &dig1, pre0.as_slice()),
        (4, &dig0, pre1.as_slice()),
        (2, &[2], out_claim.as_slice()),
      ],
    )
    .unwrap();
    assert_eq!(diff_slots[1], vk1);
    assert_eq!(diff_slots[4], vk0);
  }

  #[test]
  fn split_projection_with_fixed_ixvm_omits_kind0_vk_channel() {
    let encode_single_claim = |words: &[u64]| -> Vec<u8> {
      let mut out = Vec::with_capacity((2 + words.len()) * 8);
      out.extend_from_slice(&1u64.to_le_bytes());
      out.extend_from_slice(&(words.len() as u64).to_le_bytes());
      for &w in words {
        out.extend_from_slice(&w.to_le_bytes());
      }
      out
    };
    let args = [0u64; 16];
    let allowed = vec![11u8, 12];
    let vk1 = vec![0xDDu8, 0xEE];
    let dig0 = [1u64, 2, 3, 4, 5, 6, 7, 8];
    let dig1 = [9u64, 10, 11, 12, 13, 14, 15, 16];
    let mut k0_claim_words = vec![1u64, 0];
    k0_claim_words.extend_from_slice(&dig0);
    let mut k1_claim_words = vec![1u64, 0];
    k1_claim_words.extend_from_slice(&[0u64; 8]);
    k1_claim_words.extend_from_slice(&dig1);
    let c0_k0 = encode_single_claim(&k0_claim_words);
    let c0_k1 = encode_single_claim(&k1_claim_words);
    let p0 = vec![0x10u8, 0x11];
    let p1 = vec![0x20u8, 0x21];
    let pre0 = vec![0x30u8];
    let pre1 = vec![0x31u8];
    let out_claim = vec![0x40u8];

    // Shape 13 (`kinds = [0, 0]`) without channel `(1, 0)`:
    let shape13 = [
      (6u64, &[0u64][..], &[13u8][..]),
      (3, &[0], allowed.as_slice()),
      (2, &[0], c0_k0.as_slice()),
      (0, &[0], p0.as_slice()),
      (2, &[1], c0_k0.as_slice()),
      (0, &[1], p1.as_slice()),
      (4, &dig0, pre0.as_slice()),
      (2, &[2], out_claim.as_slice()),
    ];
    assert!(project_split_bytes_with_mode(&args, shape13, false).is_err());
    let fixed13 = project_split_bytes_with_mode(&args, shape13, true).unwrap();
    assert!(fixed13[1].is_empty());
    assert!(fixed13[4].is_empty());
    assert_eq!(fixed13[2], c0_k0);
    assert_eq!(fixed13[3], p0);
    assert_eq!(fixed13[5], c0_k0);
    assert_eq!(fixed13[6], p1);

    // Shape 14 (`kinds = [1, 0]`) with only `(1, 1)` present:
    let shape14 = [
      (6u64, &[0u64][..], &[14u8][..]),
      (3, &[0], allowed.as_slice()),
      (1, &[1], vk1.as_slice()),
      (2, &[0], c0_k1.as_slice()),
      (0, &[0], p0.as_slice()),
      (2, &[1], c0_k0.as_slice()),
      (0, &[1], p1.as_slice()),
      (4, &dig1, pre0.as_slice()),
      (4, &dig0, pre1.as_slice()),
      (2, &[2], out_claim.as_slice()),
    ];
    assert!(project_split_bytes_with_mode(&args, shape14, false).is_err());
    let fixed14 = project_split_bytes_with_mode(&args, shape14, true).unwrap();
    assert_eq!(fixed14[1], vk1);
    assert!(fixed14[4].is_empty());

    // Shape 10 (range leaf) without channel `(1, 0)`:
    let shape10 = [
      (6u64, &[0u64][..], &[10u8][..]),
      (3, &[0], allowed.as_slice()),
      (0, &[0], p0.as_slice()),
      (0, &[1], p1.as_slice()),
      (2, &[2], out_claim.as_slice()),
    ];
    assert!(project_split_bytes_with_mode(&args, shape10, false).is_err());
    let fixed10 = project_split_bytes_with_mode(&args, shape10, true).unwrap();
    assert!(fixed10[1].is_empty());
    assert!(fixed10[4].is_empty());
  }
}
