//! Bounded Protocol `v6`, `v7`, and `v7-zk` batch-proof decoding for the
//! native verifier.
//! This follows multi-stark's two-part wire format. A consumer still has
//! to check canonical re-encoding and verify against its pinned key.

use bincode::{error::DecodeError, serde::decode_from_slice};
use multi_stark::{
  batch::{BatchPreamble, BatchProof},
  prover::Proof,
  types::{GoldilocksBlake2b512V7Config, GoldilocksBlake2b512V7ZkConfig},
};

use crate::AiurConfig;

/// Match the pure Lean pinned verifier's serialized-proof admission cap.
/// This limits external wire bytes; bincode's internal allocation budget allows
/// a bounded 4× factor over `MAX` for Rust `Vec`/struct metadata expansion so a
/// valid `<= MAX` wire proof never spuriously trips `DecodeError::LimitExceeded`.
pub const MAX_BATCH_PROOF_BYTES: usize = 256 * 1024 * 1024;

/// Deserialization wire-byte cap (`2 GiB`) for internal multi-shard
/// intermediate proofs (e.g., 59-shard `aggr-v7-c` depth-1 quad-joins cached
/// inside `aggregate-controller` before shrinking to a 1-shard final root).
pub const MAX_INTERMEDIATE_BATCH_PROOF_BYTES: usize = 2 * 1024 * 1024 * 1024;

const BINCODE_ALLOC_MULTIPLIER: usize = 4;

macro_rules! impl_decode_bounded {
  ($fn_name:ident, $cfg:ty, $require_pins:expr) => {
    fn $fn_name<const MAX: usize, const ALLOC_MAX: usize>(
      bytes: &[u8],
    ) -> Result<BatchProof<$cfg>, DecodeError> {
      if bytes.len() > MAX {
        return Err(DecodeError::LimitExceeded);
      }
      let config = bincode::config::standard()
        .with_little_endian()
        .with_fixed_int_encoding()
        .with_limit::<ALLOC_MAX>();
      type Body = (BatchPreamble<$cfg>, Vec<Proof<$cfg>>);
      let ((preamble, proofs), used): (Body, _) =
        decode_from_slice(bytes, config)?;
      let mut batch = BatchProof { preamble, proofs, pinned: Vec::new() };
      let suffix = &bytes[used..];
      if !suffix.is_empty() {
        let (pins, n) = decode_from_slice(suffix, config)?;
        batch.pinned = pins;
        if n != suffix.len() || batch.pinned.is_empty() {
          return Err(DecodeError::Other("noncanonical batch pin suffix"));
        }
      } else if $require_pins {
        return Err(DecodeError::Other(
          "Protocol v7/v7-zk batch proof missing mandatory stage-1 pin suffix",
        ));
      }
      Ok(batch)
    }
  };
}

impl_decode_bounded!(decode_bounded, AiurConfig, false);
impl_decode_bounded!(decode_bounded_v7, GoldilocksBlake2b512V7Config, true);
impl_decode_bounded!(
  decode_bounded_v7_zk,
  GoldilocksBlake2b512V7ZkConfig,
  true
);

const MAX_BATCH_ALLOC_BYTES: usize =
  MAX_BATCH_PROOF_BYTES * BINCODE_ALLOC_MULTIPLIER;
const MAX_INTERMEDIATE_ALLOC_BYTES: usize =
  MAX_INTERMEDIATE_BATCH_PROOF_BYTES * BINCODE_ALLOC_MULTIPLIER;

/// Decode both the Protocol `v6` proof and optional nonempty stage-1 pin suffix.
pub fn decode_batch_proof(
  bytes: &[u8],
) -> Result<BatchProof<AiurConfig>, DecodeError> {
  decode_bounded::<MAX_BATCH_PROOF_BYTES, MAX_BATCH_ALLOC_BYTES>(bytes)
}

/// Decode a Protocol `v7` (`F9 00`, `Goldilocks^5` + `BLAKE2b-512`) pinned
/// batch proof, rejecting missing/empty stage-1 pin suffixes and trailing bytes.
pub fn decode_v7_batch_proof(
  bytes: &[u8],
) -> Result<BatchProof<GoldilocksBlake2b512V7Config>, DecodeError> {
  decode_bounded_v7::<MAX_BATCH_PROOF_BYTES, MAX_BATCH_ALLOC_BYTES>(bytes)
}

/// Decode an internal multi-shard Protocol `v7` (`F9 00`) intermediate batch
/// proof up to [`MAX_INTERMEDIATE_BATCH_PROOF_BYTES`] (`2 GiB`), still
/// requiring mandatory stage-1 pin suffixes and canonical non-trailing framing.
pub fn decode_v7_intermediate_batch_proof(
  bytes: &[u8],
) -> Result<BatchProof<GoldilocksBlake2b512V7Config>, DecodeError> {
  decode_bounded_v7::<
    MAX_INTERMEDIATE_BATCH_PROOF_BYTES,
    MAX_INTERMEDIATE_ALLOC_BYTES,
  >(bytes)
}

/// Decode a Protocol `v7-zk` (`F9 02`, `Goldilocks^5` + `64 B` salted
/// `BLAKE2b-512`) pinned batch proof, rejecting missing/empty stage-1 pin
/// suffixes and trailing bytes.
pub fn decode_v7_zk_batch_proof(
  bytes: &[u8],
) -> Result<BatchProof<GoldilocksBlake2b512V7ZkConfig>, DecodeError> {
  decode_bounded_v7_zk::<MAX_BATCH_PROOF_BYTES, MAX_BATCH_ALLOC_BYTES>(bytes)
}

/// Decode an internal multi-shard Protocol `v7-zk` (`F9 02`) intermediate batch
/// proof up to [`MAX_INTERMEDIATE_BATCH_PROOF_BYTES`] (`2 GiB`).
pub fn decode_v7_zk_intermediate_batch_proof(
  bytes: &[u8],
) -> Result<BatchProof<GoldilocksBlake2b512V7ZkConfig>, DecodeError> {
  decode_bounded_v7_zk::<
    MAX_INTERMEDIATE_BATCH_PROOF_BYTES,
    MAX_INTERMEDIATE_ALLOC_BYTES,
  >(bytes)
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn batch_budget_and_suffix() {
    let mut batch = BatchProof::<AiurConfig> {
      preamble: BatchPreamble { headers: vec![], messages: vec![] },
      proofs: vec![],
      pinned: vec![],
    };
    let mut bytes = batch.to_bytes().unwrap();
    assert_eq!(
      decode_bounded::<24, 96>(&bytes).unwrap().to_bytes().unwrap(),
      bytes
    );
    assert!(matches!(
      decode_bounded::<23, 92>(&bytes),
      Err(DecodeError::LimitExceeded)
    ));
    bytes.extend_from_slice(&0u64.to_le_bytes());
    assert!(decode_batch_proof(&bytes).is_err());
    batch.pinned.push(vec![]);
    let mut pinned = batch.to_bytes().unwrap();
    assert_eq!(
      decode_batch_proof(&pinned).unwrap().to_bytes().unwrap(),
      pinned
    );
    pinned.push(0);
    assert!(decode_batch_proof(&pinned).is_err());
  }

  #[test]
  fn v7_and_v7_zk_batch_decoders_require_pins_and_reject_trailing() {
    // Protocol v7 transparent
    let mut v7_batch = BatchProof::<GoldilocksBlake2b512V7Config> {
      preamble: BatchPreamble { headers: vec![], messages: vec![] },
      proofs: vec![],
      pinned: vec![],
    };
    let unpinned = v7_batch.to_bytes().unwrap();
    assert!(decode_v7_batch_proof(&unpinned).is_err());
    assert!(decode_v7_intermediate_batch_proof(&unpinned).is_err());
    v7_batch.pinned.push(vec![]);
    let mut pinned = v7_batch.to_bytes().unwrap();
    assert_eq!(
      decode_v7_batch_proof(&pinned).unwrap().to_bytes().unwrap(),
      pinned
    );
    assert_eq!(
      decode_v7_intermediate_batch_proof(&pinned)
        .unwrap()
        .to_bytes()
        .unwrap(),
      pinned
    );
    assert!(matches!(
      decode_bounded_v7::<16, 64>(&pinned),
      Err(DecodeError::LimitExceeded)
    ));
    pinned.push(0);
    assert!(decode_v7_batch_proof(&pinned).is_err());
    assert!(decode_v7_intermediate_batch_proof(&pinned).is_err());

    // Nested Vec metadata expansion: 64 empty pin vectors serialize to ~552 B
    // on wire, whereas Rust's 24 B Vec header per inner Vec expands > 1.5 KiB
    // in bincode's in-memory limit counter; wire-cap == exact wire length must
    // still decode cleanly without spurious LimitExceeded.
    let mut nested_v7 = BatchProof::<GoldilocksBlake2b512V7Config> {
      preamble: BatchPreamble { headers: vec![], messages: vec![] },
      proofs: vec![],
      pinned: vec![vec![]; 64],
    };
    let nested_bytes = nested_v7.to_bytes().unwrap();
    assert!(nested_bytes.len() <= 600);
    assert_eq!(
      decode_bounded_v7::<600, 2400>(&nested_bytes)
        .unwrap()
        .to_bytes()
        .unwrap(),
      nested_bytes
    );
    nested_v7.pinned.clear();
    assert!(decode_v7_intermediate_batch_proof(&nested_v7.to_bytes().unwrap()).is_err());

    // Protocol v7-zk hiding
    let mut v7zk_batch = BatchProof::<GoldilocksBlake2b512V7ZkConfig> {
      preamble: BatchPreamble { headers: vec![], messages: vec![] },
      proofs: vec![],
      pinned: vec![],
    };
    let unpinned_zk = v7zk_batch.to_bytes().unwrap();
    assert!(decode_v7_zk_batch_proof(&unpinned_zk).is_err());
    assert!(decode_v7_zk_intermediate_batch_proof(&unpinned_zk).is_err());
    v7zk_batch.pinned.push(vec![]);
    let mut pinned_zk = v7zk_batch.to_bytes().unwrap();
    assert_eq!(
      decode_v7_zk_batch_proof(&pinned_zk).unwrap().to_bytes().unwrap(),
      pinned_zk
    );
    assert_eq!(
      decode_v7_zk_intermediate_batch_proof(&pinned_zk)
        .unwrap()
        .to_bytes()
        .unwrap(),
      pinned_zk
    );
    pinned_zk.push(0);
    assert!(decode_v7_zk_batch_proof(&pinned_zk).is_err());
    assert!(decode_v7_zk_intermediate_batch_proof(&pinned_zk).is_err());
  }
}
