//! The public statement of an aggregate root proof: eighteen Goldilocks
//! words, the Aiur claim row of the `ix_aggr` entrypoint, bound to the claim
//! it belongs to by its last eight words, the packed BLAKE3 digest of the
//! claim bytes.

use p3_field::PrimeField64;

pub type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

pub const WORDS: usize = 18;
pub type Statement = [u64; WORDS];

/// Serialized aggregation backend key of this release: the formal aggregation
/// program under `aiur::trace::stark::Parameters::DEFAULT`.
pub const RELEASE_ROOT_VK_BLAKE3: &str =
  "e28ef326f80704567ddd29fd1367f21318335626c1b692b9588ee3ae7605175d";

/// Backend and entrypoint words of the aggregation program, the statement
/// prefix every compressed claim of this release carries
/// ([`backend_prefix`] of the IxVM and aggregation keys).
pub const RELEASE_STATEMENT_PREFIX: [u64; 10] = [
  1, 0, 1356735494, 692968066, 1454347276, 1702626110, 2840773149, 3210035201,
  3362587675, 2485232118,
];

/// Where the packed claim digest sits in the statement.
const CLAIM_DIGEST: std::ops::Range<usize> = 10..18;

/// The packed form of a 32-byte digest: eight little-endian `u32` words.
fn packed(digest: &[u8; 32]) -> [u64; 8] {
  let mut words = [0; 8];
  for (word, bytes) in words.iter_mut().zip(digest.as_chunks::<4>().0) {
    *word = u64::from(u32::from_le_bytes(*bytes));
  }
  words
}

fn usize_u64(value: usize) -> u64 {
  u64::try_from(value).expect("statement length fits in u64")
}

/// Parse a statement in the batch claims layout, one claim of 18 words, as
/// produced by `MultiStark.serializeClaims`.
pub fn from_claims_bytes(bytes: &[u8]) -> Result<Statement> {
  let (words, remainder) = bytes.as_chunks::<8>();
  if !remainder.is_empty() || words.len() != 2 + WORDS {
    return Err("statement must hold one claim of 18 words".into());
  }
  let words: Vec<_> = words.iter().map(|w| u64::from_le_bytes(*w)).collect();
  if words[0] != 1 || words[1] != usize_u64(WORDS) {
    return Err("statement must hold one claim of 18 words".into());
  }
  let mut statement = [0; WORDS];
  for (slot, &word) in statement.iter_mut().zip(&words[2..]) {
    if word >= multi_stark::types::Val::ORDER_U64 {
      return Err("statement word is not a canonical field element".into());
    }
    *slot = word;
  }
  Ok(statement)
}

/// The batch claims layout of `statement`, the inverse of
/// [`from_claims_bytes`].
pub fn to_claims_bytes(statement: &Statement) -> Vec<u8> {
  let mut bytes = Vec::with_capacity(8 * (2 + WORDS));
  for word in [1, usize_u64(WORDS)].into_iter().chain(statement.iter().copied())
  {
    bytes.extend(word.to_le_bytes());
  }
  bytes
}

/// A statement belongs to `claim` only if it ends in the claim's packed
/// digest; the leading words name the backend and entrypoint it was proved by.
pub fn bind_claim(claim: &[u8], statement: &Statement) -> Result<()> {
  if statement[CLAIM_DIGEST] != packed(blake3::hash(claim).as_bytes()) {
    return Err("statement does not end in the digest of this claim".into());
  }
  Ok(())
}

/// The statement a compressed proof of `claim` exposes, as the caller
/// derived it from its aggregation backend, checked to end in the packed
/// digest of the claim itself.
pub fn check_claim(claim: &[u8], statement: &[u8]) -> Result<Statement> {
  let words = from_claims_bytes(statement)?;
  bind_claim(claim, &words)?;
  Ok(words)
}

/// The ten words every statement of an aggregation backend begins with, as
/// `Aiur.buildClaim` and `Aggr.pubInput` lay them out: the call channel (1),
/// the `ix_aggr` function index, and the packed digest of the backend
/// identity `Aggr.allowedBlob`. That blob is the BLAKE3 digest of the IxVM
/// key, the `verify_claim` index as a little-endian `u64`, the BLAKE3 digest
/// of the aggregation key and the `ix_aggr` index.
pub fn backend_prefix(
  ixvm_key: &[u8],
  ixvm_index: u64,
  aggr_key: &[u8],
  aggr_index: u64,
) -> [u64; 10] {
  let mut blob = Vec::with_capacity(80);
  blob.extend_from_slice(blake3::hash(ixvm_key).as_bytes());
  blob.extend_from_slice(&ixvm_index.to_le_bytes());
  blob.extend_from_slice(blake3::hash(aggr_key).as_bytes());
  blob.extend_from_slice(&aggr_index.to_le_bytes());
  let mut prefix = [0; 10];
  prefix[0] = 1;
  prefix[1] = aggr_index;
  prefix[2..].copy_from_slice(&packed(blake3::hash(&blob).as_bytes()));
  prefix
}

/// A statement for `claim` behind the given backend and entrypoint words.
pub fn with_claim(prefix: &[u64; 10], claim: &[u8]) -> Statement {
  let mut statement = [0; WORDS];
  statement[..10].copy_from_slice(prefix);
  statement[CLAIM_DIGEST]
    .copy_from_slice(&packed(blake3::hash(claim).as_bytes()));
  statement
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn claims_layout_round_trips_and_binds_the_claim() {
    let statement = with_claim(&[0, 293, 1, 2, 3, 4, 5, 6, 7, 8], b"claim");
    let bytes = to_claims_bytes(&statement);
    assert_eq!(bytes.len(), 8 * 20);
    assert_eq!(from_claims_bytes(&bytes).unwrap(), statement);
    bind_claim(b"claim", &statement).unwrap();
    assert!(bind_claim(b"other", &statement).is_err());
    assert_eq!(check_claim(b"claim", &bytes).unwrap(), statement);
    assert!(check_claim(b"other", &bytes).is_err());
    assert!(from_claims_bytes(&bytes[..bytes.len() - 8]).is_err());
    let mut wrong_count = bytes.clone();
    wrong_count[0] = 2;
    assert!(from_claims_bytes(&wrong_count).is_err());
    let mut noncanonical = bytes.clone();
    noncanonical[16..24].copy_from_slice(&u64::MAX.to_le_bytes());
    assert!(from_claims_bytes(&noncanonical).is_err());
  }

  #[test]
  fn backend_prefix_leads_with_the_call_channel_and_entrypoint() {
    let prefix = backend_prefix(b"ixvm", 3, b"aggr", 293);
    assert_eq!(prefix[..2], [1, 293]);
    assert_ne!(prefix, backend_prefix(b"ixvm", 4, b"aggr", 293));
    assert_ne!(prefix, backend_prefix(b"ixvm", 3, b"other", 293));
    assert!(prefix[2..].iter().all(|&word| u32::try_from(word).is_ok()));
  }
}
