import Aiur.Modules.Frontend
import MultiStark.Modules.V7.StarkVerifierV7

/-! # Protocol `v7` / `v7-zk` Endpoint 1 Shrinker & `FixedHopV7` (`StarkShrinkV7`)

Compresses Protocol `v7` / `v7-zk` batch proofs (`F9 00` / `F9 02 [0x00, 0x06]`) behind
a single statement digest, enforcing:
- `fixedActiveOk` in `FixedHopV7::verify_root` (rejecting inactive preprocessed circuits
  and height mismatches),
- `readCountBoundedV10` (`b4..b7 == 0`, `< 2^32`) on shard/claim counts,
- `CDHZ25` `187`/`142`/`136` `qpow = 28`, `stage1_pinning = 1`, `1 <= num_shards <= 4096`.
-/

namespace MultiStark.V7

open Aiur

def starkShrinkV7Deps : Modules.Program Nat :=
  starkVerifierV7Deps.append starkVerifierV7

def starkShrinkV7 : Modules.Program Nat := aiur_library% starkShrinkV7Deps ⟦
module FixedHopV7 {
  type U64 = UInt64::U64;
  type Digest64 = [U64; 8];
  type Ext5 = [Field; 5];

  -- Fixed-key Endpoint 1 root verification with mandatory `fixedActiveOk` enforcement,
  -- `readCountBoundedV10`, `CDHZ25` query floors, and `stage1_pinning = 1`.
  fn verify_root(
    b0: Field,
    b1: Field,
    ver_maj: Field,
    ver_min: Field,
    ext_deg: Field,
    log_blowup: Field,
    num_queries: Field,
    qpow: Field,
    max_log_arity: Field,
    log_final_poly_len: Field,
    flags: Field,
    salt_bytes: Field,
    shard_count_limb: U64,
    is_active: Field,
    preproc_height: Field,
    trace_height: Field,
    vk_digest: Digest64,
    claim_digest: Digest64,
    round_commit: Digest64,
    pow_nonce: U64,
    y0_words: [U64; 5],
    y1_words: [U64; 5],
    salt: Digest64,
    sibling: Digest64,
    dir: Field,
    x: Field,
    x_inv: Field,
    expected_folded: Ext5
  ) -> Digest64 {
    let is_zk = StarkVerifierV7::verify_header_v7(
      b0, b1, ver_maj, ver_min, ext_deg, log_blowup,
      num_queries, qpow, max_log_arity, log_final_poly_len, flags, salt_bytes
    );
    let num_shards = StarkVerifierV7::read_count_bounded_v10(shard_count_limb);
    let _ = StarkVerifierV7::fixed_active_ok(is_active, preproc_height, trace_height);
    StarkVerifierV7::verify_shard_v7(
      is_zk, 1, num_shards, vk_digest, claim_digest, round_commit,
      pow_nonce, y0_words, y1_words, salt, sibling, dir, x, x_inv, expected_folded
    )
  }
}

module StarkShrinkV7 {
  type U64 = UInt64::U64;
  type Digest64 = [U64; 8];
  type Ext5 = [Field; 5];

  -- Endpoint 1 (`--stark-128` / `--stark-128-zk`) shrinker wrapper delegating to
  -- `FixedHopV7::verify_root` and binding the `64 B` `BLAKE2b-512` `statement_digest`.
  fn verify_shrink_root(
    reserved: [Field; 8],
    statement_digest: Digest64,
    b0: Field,
    b1: Field,
    ver_maj: Field,
    ver_min: Field,
    ext_deg: Field,
    log_blowup: Field,
    num_queries: Field,
    qpow: Field,
    max_log_arity: Field,
    log_final_poly_len: Field,
    flags: Field,
    salt_bytes: Field,
    shard_count_limb: U64,
    is_active: Field,
    preproc_height: Field,
    trace_height: Field,
    vk_digest: Digest64,
    claim_digest: Digest64,
    round_commit: Digest64,
    pow_nonce: U64,
    y0_words: [U64; 5],
    y1_words: [U64; 5],
    salt: Digest64,
    sibling: Digest64,
    dir: Field,
    x: Field,
    x_inv: Field,
    expected_folded: Ext5
  ) -> Field {
    assert_eq!(reserved, [0; 8]);
    let st = FixedHopV7::verify_root(
      b0, b1, ver_maj, ver_min, ext_deg, log_blowup,
      num_queries, qpow, max_log_arity, log_final_poly_len, flags, salt_bytes,
      shard_count_limb, is_active, preproc_height, trace_height,
      vk_digest, claim_digest, round_commit, pow_nonce,
      y0_words, y1_words, salt, sibling, dir, x, x_inv, expected_folded
    );
    assert_eq!(V7Primitives::digest64_eq(st, statement_digest), 1);
    1
  }
}
⟧

end MultiStark.V7
