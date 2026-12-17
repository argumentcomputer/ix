//! The public statement of an aggregate root proof: eighteen Goldilocks
//! words, the Aiur claim row of the `ix_aggr` entrypoint, bound to the claim
//! it belongs to by its last eight words, the packed BLAKE3 digest of the
//! claim bytes.

use p3_field::PrimeField64;

pub type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

pub const WORDS: usize = 18;
pub type Statement = [u64; WORDS];

// `RELEASE_KEYS_ROOT`, `RELEASE_ROOT_VK_BLAKE3` (the serialized aggregation
// backend key of this release), `RELEASE_STATEMENT_PREFIX` (the backend and
// entrypoint words for the default certified compiled IxVM-C `ixvm-c` plus
// aggregation), and `IXVM_A_STATEMENT_PREFIX` (the backend and entrypoint
// words for the Aiur-authored IxVM-A `ixvm` plus aggregation) are generated at
// build time by `build.rs` from `tools/formal-aiur.keys`, so the Rust verifier
// shares one source of truth with Lean's `FormalKeys`.
include!(concat!(env!("OUT_DIR"), "/release_pins.rs"));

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
  backend_prefix_with_self_adm(ixvm_key, ixvm_index, aggr_key, aggr_index, None)
}

/// [`backend_prefix`] with an optional `self_vk_adm` trailer appended after
/// the 80-byte `Aggr.allowedBlob` header.
pub fn backend_prefix_with_self_adm(
  ixvm_key: &[u8],
  ixvm_index: u64,
  aggr_key: &[u8],
  aggr_index: u64,
  self_vk_adm: Option<&[u8]>,
) -> [u64; 10] {
  backend_prefix_from_digests_with_self_adm(
    blake3::hash(ixvm_key).as_bytes(),
    ixvm_index,
    blake3::hash(aggr_key).as_bytes(),
    aggr_index,
    self_vk_adm,
  )
}

/// [`backend_prefix`] from the BLAKE3 digests of the IxVM and aggregation
/// verifying keys (as `tools/formal-aiur.keys` pins them) and their entry
/// indices.
pub fn backend_prefix_from_digests(
  ixvm_key_digest: &[u8; 32],
  ixvm_index: u64,
  aggr_key_digest: &[u8; 32],
  aggr_index: u64,
) -> [u64; 10] {
  backend_prefix_from_digests_with_self_adm(
    ixvm_key_digest,
    ixvm_index,
    aggr_key_digest,
    aggr_index,
    None,
  )
}

/// [`backend_prefix_from_digests`] with an optional `self_vk_adm` trailer
/// appended after the 80-byte `Aggr.allowedBlob` header.
pub fn backend_prefix_from_digests_with_self_adm(
  ixvm_key_digest: &[u8; 32],
  ixvm_index: u64,
  aggr_key_digest: &[u8; 32],
  aggr_index: u64,
  self_vk_adm: Option<&[u8]>,
) -> [u64; 10] {
  let trailer_len = self_vk_adm.map_or(0, <[u8]>::len);
  let mut blob = Vec::with_capacity(80 + trailer_len);
  blob.extend_from_slice(ixvm_key_digest);
  blob.extend_from_slice(&ixvm_index.to_le_bytes());
  blob.extend_from_slice(aggr_key_digest);
  blob.extend_from_slice(&aggr_index.to_le_bytes());
  if let Some(trailer) = self_vk_adm {
    blob.extend_from_slice(trailer);
  }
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

    // Zero claim count, wrong word count (17/19), trailing byte, and exact
    // Goldilocks modulus ORDER_U64 at every statement word must fail closed
    // (base `b39b66cc3b`).
    let mut zero_count = bytes.clone();
    zero_count[0..8].copy_from_slice(&0u64.to_le_bytes());
    assert!(from_claims_bytes(&zero_count).is_err());

    for bad_words in [17u64, 19u64] {
      let mut bad_len = bytes.clone();
      bad_len[8..16].copy_from_slice(&bad_words.to_le_bytes());
      assert!(from_claims_bytes(&bad_len).is_err());
    }

    let mut trailing = bytes.clone();
    trailing.push(0);
    assert!(from_claims_bytes(&trailing).is_err());

    for word_idx in 0..WORDS {
      let mut boundary = bytes.clone();
      let off = 16 + word_idx * 8;
      boundary[off..off + 8]
        .copy_from_slice(&multi_stark::types::Val::ORDER_U64.to_le_bytes());
      assert!(
        from_claims_bytes(&boundary).is_err(),
        "word {word_idx} == ORDER_U64 must be rejected"
      );
    }

    // Single-bit flip in the packed claim digest inside serialized statement
    // fails bind_claim.
    let mut flipped_digest = bytes;
    flipped_digest[16 + 10 * 8] ^= 1;
    let flipped_stmt = from_claims_bytes(&flipped_digest).unwrap();
    assert!(bind_claim(b"claim", &flipped_stmt).is_err());
  }

  /// Drift guard: the build-time generated `RELEASE_KEYS_ROOT`,
  /// `RELEASE_ROOT_VK_BLAKE3`, `RELEASE_STATEMENT_PREFIX` (`ixvm-c`), and
  /// `IXVM_A_STATEMENT_PREFIX` (`ixvm-a`) match `tools/formal-aiur.keys`.
  #[test]
  fn release_pins_match_formal_aiur_keys_file() {
    let keys_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
      .join("../../tools/formal-aiur.keys");
    let raw = std::fs::read(&keys_path).expect("read tools/formal-aiur.keys");
    assert_eq!(
      RELEASE_KEYS_ROOT,
      blake3::hash(&raw).to_hex().as_str(),
      "RELEASE_KEYS_ROOT drifted from tools/formal-aiur.keys"
    );

    let text = std::str::from_utf8(&raw).expect("UTF-8 formal-aiur.keys");
    let mut ixvm_c = None;
    let mut ixvm = None;
    let mut aggr = None;
    let mut aggr_a = None;
    let mut aggr_c = None;
    for raw_line in text.lines() {
      let line = raw_line.trim();
      if line.is_empty() || line.starts_with('#') {
        continue;
      }
      let parts: Vec<&str> = line.split_whitespace().collect();
      match parts.as_slice() {
        ["ixvm-c", _id, key, entry] => {
          let digest = *blake3::Hash::from_hex(key)
            .expect("valid ixvm-c key hex")
            .as_bytes();
          let idx: u64 = entry.parse().expect("valid ixvm-c entry");
          assert!(ixvm_c.replace((digest, idx)).is_none(), "duplicate ixvm-c");
        },
        ["ixvm-a", _id, key, entry] => {
          let digest = *blake3::Hash::from_hex(key)
            .expect("valid ixvm-a key hex")
            .as_bytes();
          let idx: u64 = entry.parse().expect("valid ixvm-a entry");
          assert!(ixvm.replace((digest, idx)).is_none(), "duplicate ixvm-a");
        },
        ["aggregation", _id, key, entry] => {
          let digest = *blake3::Hash::from_hex(key)
            .expect("valid aggregation key hex")
            .as_bytes();
          let idx: u64 = entry.parse().expect("valid aggregation entry");
          assert!(
            aggr.replace((*key, digest, idx)).is_none(),
            "duplicate aggregation"
          );
        },
        ["aggregation-a", _id, key, entry] => {
          let digest = *blake3::Hash::from_hex(key)
            .expect("valid aggregation-a key hex")
            .as_bytes();
          let idx: u64 = entry.parse().expect("valid aggregation-a entry");
          assert!(
            aggr_a.replace((*key, digest, idx)).is_none(),
            "duplicate aggregation-a"
          );
        },
        ["aggregation-c", _id, key, entry] => {
          let digest = *blake3::Hash::from_hex(key)
            .expect("valid aggregation-c key hex")
            .as_bytes();
          let idx: u64 = entry.parse().expect("valid aggregation-c entry");
          assert!(
            aggr_c.replace((*key, digest, idx)).is_none(),
            "duplicate aggregation-c"
          );
        },
        _ => {},
      }
    }

    let (c_key, c_idx) = ixvm_c.expect("missing ixvm-c line");
    let (ixvm_key, ixvm_idx) = ixvm.expect("missing ixvm-a line");
    let (aggr_hex, aggr_key, aggr_idx) =
      aggr.expect("missing aggregation line");
    let (rel_hex, rel_key, rel_idx) =
      aggr_c.unwrap_or((aggr_hex, aggr_key, aggr_idx));
    let (a_hex, a_key, a_idx) =
      aggr_a.unwrap_or((aggr_hex, aggr_key, aggr_idx));
    assert_eq!(
      RELEASE_ROOT_VK_BLAKE3, rel_hex,
      "RELEASE_ROOT_VK_BLAKE3 drifted from tools/formal-aiur.keys"
    );
    assert_eq!(
      IXVM_A_ROOT_VK_BLAKE3, a_hex,
      "IXVM_A_ROOT_VK_BLAKE3 drifted from tools/formal-aiur.keys"
    );
    assert_eq!(
      RELEASE_STATEMENT_PREFIX,
      backend_prefix_from_digests(&c_key, c_idx, &rel_key, rel_idx),
      "RELEASE_STATEMENT_PREFIX drifted from tools/formal-aiur.keys"
    );
    assert_eq!(RELEASE_STATEMENT_PREFIX[0], 1);
    assert_eq!(RELEASE_STATEMENT_PREFIX[1], rel_idx);
    assert!(
      RELEASE_STATEMENT_PREFIX[2..]
        .iter()
        .all(|&word| u32::try_from(word).is_ok())
    );
    assert_eq!(
      IXVM_A_STATEMENT_PREFIX,
      backend_prefix_from_digests(&ixvm_key, ixvm_idx, &a_key, a_idx),
      "IXVM_A_STATEMENT_PREFIX drifted from tools/formal-aiur.keys"
    );
    assert_eq!(IXVM_A_STATEMENT_PREFIX[0], 1);
    assert_eq!(IXVM_A_STATEMENT_PREFIX[1], a_idx);
    assert!(
      IXVM_A_STATEMENT_PREFIX[2..]
        .iter()
        .all(|&word| u32::try_from(word).is_ok())
    );
  }

  #[test]
  fn backend_prefix_leads_with_the_call_channel_and_entrypoint() {
    let prefix = backend_prefix(b"ixvm", 3, b"aggr", 293);
    assert_eq!(prefix[..2], [1, 293]);
    assert_ne!(prefix, backend_prefix(b"ixvm", 4, b"aggr", 293));
    assert_ne!(prefix, backend_prefix(b"ixvm", 3, b"other", 293));
    assert!(prefix[2..].iter().all(|&word| u32::try_from(word).is_ok()));
    assert_eq!(
      prefix,
      backend_prefix_with_self_adm(b"ixvm", 3, b"aggr", 293, None)
    );
    let trailer = [0x03u8, 1, 0, 0, 0, 2, 0];
    let ext =
      backend_prefix_with_self_adm(b"ixvm", 3, b"aggr", 293, Some(&trailer));
    assert_eq!(ext[..2], [1, 293]);
    assert_ne!(ext[2..], prefix[2..]);
    assert!(ext[2..].iter().all(|&word| u32::try_from(word).is_ok()));
  }
}
