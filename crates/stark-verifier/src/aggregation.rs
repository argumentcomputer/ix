//! Production witness channels for specialized compiled Lean aggregation steps.

pub mod envelope;

use aiur::library::io::{Invocation, Stream, Streams};

pub const RANGE_LEAF_ENTRY: &str = "MultiStark::ix_aggr_range_leaf";

pub const WRAP_IXVM_ENTRY: &str = "MultiStark::ix_aggr_wrap_ixvm";
pub const WRAP_AGGREGATE_ENTRY: &str = "MultiStark::ix_aggr_wrap_aggregate";

#[derive(Clone, Copy)]
pub enum WrappedChild {
  Ixvm,
  Aggregate,
}

impl WrappedChild {
  pub fn parse(name: &str) -> Option<Self> {
    match name {
      "ixvm" => Some(Self::Ixvm),
      "aggregate" => Some(Self::Aggregate),
      _ => None,
    }
  }

  fn shape(self) -> u8 {
    match self {
      Self::Ixvm => 0,
      Self::Aggregate => 1,
    }
  }

  fn entry(self) -> &'static str {
    match self {
      Self::Ixvm => WRAP_IXVM_ENTRY,
      Self::Aggregate => WRAP_AGGREGATE_ENTRY,
    }
  }
}

/// A wrap takes the claim digest from the inner proof. Its preimage sets the
/// public output and is never sent on a private advice channel.
/// `proof` is the raw Multi-STARK child proof from channel zero. The Ix host
/// extracts this payload from an Ixon proof container before building advice.
pub fn child_wrap_invocation(
  kind: WrappedChild,
  allowed: &[u8],
  key: &[u8],
  output: &[u8],
  claims: &[u8],
  proof: &[u8],
) -> Invocation {
  let shape = [kind.shape()];
  step_invocation(
    kind.entry(),
    allowed,
    output,
    [
      (3, 0, allowed),
      (6, 0, &shape),
      (1, u64::from(shape[0]), key),
      (2, 0, claims),
      (0, 0, proof),
    ],
  )
}

/// Feed an existing range output, batch preamble and shard-proof slice to
/// the specialized range-leaf entry. The public arguments are the same
/// sixteen digest words that the full aggregator receives.
pub fn range_leaf_invocation(
  allowed: &[u8],
  key: &[u8],
  output: &[u8],
  preamble: &[u8],
  proofs: &[u8],
) -> Invocation {
  step_invocation(
    RANGE_LEAF_ENTRY,
    allowed,
    output,
    [
      (3, 0, allowed),
      (6, 0, &[10]),
      (1, 0, key),
      (2, 2, output),
      (0, 0, preamble),
      (0, 1, proofs),
    ],
  )
}

fn step_invocation<const N: usize>(
  entry: &str,
  allowed: &[u8],
  output: &[u8],
  slots: [(u64, u64, &[u8]); N],
) -> Invocation {
  let mut args = crate::digest_words(allowed);
  args.extend(crate::digest_words(output));
  Invocation {
    entry: entry.into(),
    args,
    streams: Streams(
      slots
        .into_iter()
        .map(|(channel, key, data)| Stream {
          channel,
          key: vec![key],
          values: data.iter().copied().map(u64::from).collect(),
        })
        .collect(),
    ),
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn wraps_select_the_child_key_and_bind_the_only_claim() {
    for (kind, shape, name) in [
      (WrappedChild::Ixvm, 0, WRAP_IXVM_ENTRY),
      (WrappedChild::Aggregate, 1, WRAP_AGGREGATE_ENTRY),
    ] {
      let inv = child_wrap_invocation(kind, &[11], &[22], &[33], &[44], &[55]);
      let received = Invocation::decode(&inv.encode()).unwrap();
      assert_eq!(received.entry, name);
      assert_eq!(&received.args[..8], crate::digest_words(&[11]));
      assert_eq!(&received.args[8..], crate::digest_words(&[33]));
      let keys: Vec<_> = received
        .streams
        .0
        .iter()
        .map(|s| (s.channel, s.key[0], s.values[0]))
        .collect();
      assert_eq!(
        keys,
        [(3, 0, 11), (6, 0, shape), (1, shape, 22), (2, 0, 44), (0, 0, 55)]
      );
    }
  }

  #[test]
  fn range_invocation_binds_the_two_proof_slots_and_public_digests() {
    let invocation = range_leaf_invocation(&[1], &[2], &[3], &[4], &[5]);
    let decoded = Invocation::decode(&invocation.encode()).unwrap();
    let slot = |c, k| {
      decoded
        .streams
        .0
        .iter()
        .find(|s| s.channel == c && s.key == [k])
        .unwrap()
        .values
        .as_slice()
    };
    assert_eq!(slot(0, 0), [4]);
    assert_eq!(slot(0, 1), [5]);
    assert_eq!(slot(2, 2), [3]);
    assert_eq!(slot(6, 0), [10]);
    assert_eq!(slot(3, 0), [1]);
    assert_eq!(slot(1, 0), [2]);
    assert_eq!(&decoded.args[..8], crate::digest_words(&[1]));
    assert_eq!(&decoded.args[8..], crate::digest_words(&[3]));
    assert_eq!(decoded.entry, "MultiStark::ix_aggr_range_leaf");
  }
}
