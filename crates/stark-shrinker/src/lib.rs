//! Endpoint 1: native `Fp^3` STARK shrinkers supporting transparent
//! `--stark` (Protocol `v6`) and hiding `--stark-zk` (Protocol `v6-zk`). Both
//! wrap a valid Protocol `v6` inner proof (such as an `IXAGGR2` aggregate root)
//! in an outer STARK proof produced by executing a Lean-compiled Aiur recursive
//! verifier.
//!
//! - `IXSTARK6\0` v3 ([`AiurStarkShrinker`], [`AiurTiling2Shrinker`],
//!   [`aiur_shrinker`]): a `1`- to `8`-hop (`1..=MAX_AIUR_HOPS`) pipeline whose
//!   outer proof uses [`OuterFriParams`] (8-ary FRI folding, `LeanWideV1`,
//!   `CompiledTraceV1`, or `LeanTiling2V1` with compact pinned outer VK
//!   verification, streaming `prove_stage_1_streaming`, and disk-backed LDE
//!   spilling via `--spill-dir` / `IX_SHRINK_SPILL_DIR`).
//!
//! Common properties:
//! - Zero trusted setup (transparent).
//! - Hash-based (BLAKE3 `derive_key`, 32-byte digests: `<= 127.71`-bit
//!   ideal-sponge classical ceiling / `124`-bit proved byte-ROM outer check,
//!   `~85`-bit BHT quantum collision resistance / `~61.7–64.0`-bit concrete
//!   standard-QRO) + `Fp^3` FRI.
//! - Fail-closed Protocol `v6` / `Fp^3` / `FriBatching::Tensor` enforcement;
//!   `v5` and `Fp^2` are retired and rejected.

pub mod aiur_shrinker;
pub mod breakdown;
pub mod compact_codec;
pub mod envelope;
pub mod params;
pub mod tiling2_backend;
pub mod tiling2_v7_backend;
pub mod v7;

use multi_stark::{p3_field::PrimeCharacteristicRing, types::Val};

pub use aiur_shrinker::{
  AIUR_ALL_PROFILES, AIUR_CODEC_COMPACT_V1, AIUR_COMPACT_PARAMS,
  AIUR_DEFAULT_PARAMS, AIUR_FAST_PARAMS, AIUR_LB5_COMPACT_PARAMS,
  AIUR_LB5_DEFAULT_PARAMS, AIUR_LB5_FAST_PARAMS, AIUR_PROFILE_NAMES,
  AIUR_PROFILES, AIUR_TILING2_PROFILES, AIUR_WIDE_HEADER_LEN, AiurEntrypoint,
  AiurKeyPolicy, AiurKeys, AiurPackages, AiurPin, AiurPins, AiurProveConfig,
  AiurShrinkEnvelope, AiurShrinkHeader, AiurShrinkOutput,
  AiurShrinkVerifyReport, AiurShrinkerOptions, AiurStarkShrinker,
  AiurStarkShrinkerVerifier, AiurTiling2Shrinker, AiurTiling2Verifier,
  AiurVkPreimage, FIXED_HOP_PINNED_ENTRYPOINT, FIXED_HOP_ROOT_ENTRYPOINT,
  Hop1Layout, Hop1Pin, HopPin, InnerProof, IntermediateHopSpec,
  IntermediateTiling2Spec, LazyIntermediateHopSpec, MAX_AIUR_HOPS,
  NativeExecuteHook, OuterProofInputs, PIN_UPDATE_COMMAND, PINNED_CONFIGS,
  PINNED_HOPS, PINNED_LOWERING, PINNED_TILING2_HOPS, PINNED_TILING2_LOWERING,
  Tiling2ArtifactSet, Tiling2ChainArtifacts, Tiling2HopFiles,
  Tiling2PinnedVkArtifact, WideExportTool, admitted_aiur_profile,
  aiur_profile_name, chain_hop_statements, chain_hop_statements_checked,
  compute_aiur_shrinker_vk_digest, compute_aiur_shrinker_vk_digest_with_hops,
  default_wide_capacities_log, derive_aiur_pins, derive_hop1_pin,
  derive_tiling2_chain_artifacts, derive_tiling2_chain_artifacts_lazy,
  is_pinned_configuration, peek_aiur_header, read_package,
  shrink_aiur_1hop_with_package, shrink_aiur_2hop_with_packages,
  shrink_aiur_nhop_tiling2, shrink_aiur_nhop_tiling2_lazy, shrink_aiur_tiling2,
  verify_aiur_tiling2_pinned, verify_aiur_tiling2_pinned_inputs,
  verify_aiur_with_package, verify_aiur_with_package_inputs,
};
pub use envelope::{
  AIUR_WIDE_ENVELOPE_VERSION, AiurLowering, COMPRESS_WRAP_ENTRYPOINT,
  ENVELOPE_MAGIC, envelope_version, is_shrunk,
};
pub use params::{OUTER_SHAPE_LIMITS, OuterFriParams};
pub use tiling2_backend::{
  DEFAULT_TILING2_LOOKUP_GROUP_SIZE, FIXED_MAGIC, TILING_V2_LAYOUT_FORMAT,
  Tiling2ClaimShape, Tiling2FixedMatrices, Tiling2Layout, Tiling2OuterBackend,
  Tiling2OuterConfig, Tiling2PinnedVkVerifier, decode_outer_vk_v6,
  decode_outer_vk_v6_zk, pack_tiling2_witness_parallel, read_fixed_blocks,
  read_single_fixed_block,
};
pub use tiling2_v7_backend::{
  HOP3_MAX_CIRC, HOP3_MAX_CLAIM_VALS, HOP3_MAX_CLAIMED, HOP3_MAX_CLAIMS,
  HOP3_MAX_CONSTS, HOP3_MAX_DAG_NODES, HOP3_MAX_FINAL_POLY,
  HOP3_MAX_FRI_ROUNDS, HOP3_MAX_LEAF_VALS, HOP3_MAX_LKP_ARGS, HOP3_MAX_LOOKUPS,
  HOP3_MAX_MATS, HOP3_MAX_NODES, HOP3_MAX_OPEN, HOP3_MAX_PINNED,
  HOP3_MAX_QUERIES, HOP3_MAX_WIDTH, HOP3_MAX_ZEROS, TILING2_V7_DEFAULT_PARAMS,
  Tiling2V7Config, Tiling2V7Prover, Tiling2V7VkStats, Tiling2V7Witness,
  decode_v7_claims_bytes, encode_v7_claims_bytes, v7_claim_digest_64,
  verify_v7_f900_envelope_from_vk_bytes, verify_v7_pinned_from_vk_bytes,
};

/// Convert a 32-byte BLAKE3 digest into the 8 canonical Goldilocks `u32` limb
/// field elements expected by `MultiStark::verify_multi_stark_proof`.
pub fn digest_to_vals(digest: &[u8; 32]) -> [Val; 8] {
  let mut out = [Val::from_u64(0); 8];
  for (slot, chunk) in out.iter_mut().zip(digest.as_chunks::<4>().0) {
    *slot = Val::from_u64(u64::from(u32::from_le_bytes(*chunk)));
  }
  out
}

/// Build the 16 public Goldilocks arguments `[inner_vk_digest_words[0..8],
/// claim_digest_words[0..8]]` for `MultiStark::verify_multi_stark_proof`.
pub fn public_args(
  inner_vk_digest: &[u8; 32],
  claim_digest: &[u8; 32],
) -> Vec<Val> {
  let mut args = Vec::with_capacity(16);
  args.extend_from_slice(&digest_to_vals(inner_vk_digest));
  args.extend_from_slice(&digest_to_vals(claim_digest));
  args
}
