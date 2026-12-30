import Aiur.Modules.Frontend
import MultiStark.Modules.V7.PcsFriExt5

/-! # Protocol `v7` / `v7-zk` Core STARK Verifier (`StarkVerifierV7`)

Matches `Ix.Cert.V7.{Params,Envelope,Transcript}` and `IxCC.Verifiers.CertiFriV7Verify`:
- Exact 141-byte `F9 00` / `F9 02 [0x00, 0x06]` header check (rejects legacy `IXSTARK7`,
  `F9 01`, `F9 11`, wrong `IxVersion`, unknown `extDegree`, reserved flag bits,
  `F9 02` without `fixedOuterShape = 1 && saltBytes = 64`, `F9 00` with nonzero `saltBytes`).
- Mandatory `stage1_pinning = 1`, `1 <= num_shards <= 4096`, `CDHZ25` `187`/`142`/`136` `qpow=28`.
- `read_count_bounded_v10`: strictly enforces `b4..b7 == 0` (`< 2^32`), closing the `2^35`-byte
  external claim loophole from `ProofDeserialize::read_count{,_at}`.
- `fixed_active_ok`: rejects inactive preprocessed circuits and height mismatches.
-/

namespace MultiStark.V7

open Aiur

def starkVerifierV7Deps : Modules.Program Nat :=
  pcsFriExt5Deps.append pcsFriExt5

def starkVerifierV7 : Modules.Program Nat := aiur_library% starkVerifierV7Deps ⟦
module StarkVerifierV7 {
  type U8 = UInt8::U8;
  type U64 = UInt64::U64;
  type Digest64 = [U64; 8];
  type Ext5 = [Field; 5];

  -- `Ix 0.6.0` ("Bourbaki") wire version bytes: `[0x00, 0x06]`.
  const IX_VERSION_MAJOR: Field = 0;
  const IX_VERSION_MINOR: Field = 6;
  const V7_HEADER_LEN: Field = 141;

  -- Strict `read_count{,_at} < 2^32` (`AggregationV10::readCountBoundedV10`):
  -- requires high four bytes `b4..b7` strictly zero and returns the low 32-bit count.
  fn read_count_bounded_v10(w: U64) -> Field {
    assert_eq!(UInt8::to_field(w[4]), 0);
    assert_eq!(UInt8::to_field(w[5]), 0);
    assert_eq!(UInt8::to_field(w[6]), 0);
    assert_eq!(UInt8::to_field(w[7]), 0);
    UInt8::to_field(w[0])
      + 256 * UInt8::to_field(w[1])
      + 65536 * UInt8::to_field(w[2])
      + 16777216 * UInt8::to_field(w[3])
  }

  -- Enforce `fixedActiveOk` (`Admissible.fixedActiveOk`, `rejectInactivePreprocessed = true`):
  -- whenever a circuit carries a fixed/preprocessed matrix (`preproc_height != 0`),
  -- it MUST be active (`is_active == 1`) and match `trace_height == preproc_height`.
  fn fixed_active_ok(is_active: Field, preproc_height: Field, trace_height: Field) -> Field {
    assert_eq!(is_active * (is_active - 1), 0);
    let has_preproc = 1 - Fields::is_zero(preproc_height);
    assert_eq!(has_preproc * (1 - is_active), 0);
    assert_eq!(has_preproc * (preproc_height - trace_height), 0);
    1
  }

  -- Validate the exact 141-byte `F9 00` / `F9 02 [0x00, 0x06]` envelope header.
  -- Rejects `IXSTARK7`, `F9 01`, `F9 11`, wrong `IxVersion`, unknown `extDegree`,
  -- reserved flag bits, mismatched `saltBytes`/`fixedOuterShape`, and sub-`CDHZ25` params.
  fn verify_header_v7(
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
    salt_bytes: Field
  ) -> Field {
    assert_eq!(b0, 249); -- 0xF9
    let is_v7 = Fields::is_zero(b1);
    let is_v7zk = Fields::is_zero(b1 - 2);
    assert_eq!(is_v7 + is_v7zk, 1);
    assert_eq!(ver_maj, IX_VERSION_MAJOR);
    assert_eq!(ver_min, IX_VERSION_MINOR);
    -- Strict `P1-2.3` policy: Protocol `v7` implements quintic `Goldilocks^5` (`ext_deg == 5`) only.
    assert_eq!(ext_deg, 5);
    -- Only bit 0 (`fixedOuterShape`) may be set in `flags`.
    assert_eq!(flags * (flags - 1), 0);
    -- `F9 02` requires `fixedOuterShape = 1 && salt_bytes = 64`; `F9 00` requires `salt_bytes = 0`.
    assert_eq!(is_v7zk * (1 - flags), 0);
    assert_eq!(is_v7zk * (salt_bytes - 64), 0);
    assert_eq!(is_v7 * salt_bytes, 0);
    let _ = PcsFriExt5::assert_cdhz25_params(
      log_blowup, num_queries, 0, qpow, max_log_arity, log_final_poly_len, 0
    );
    is_v7zk
  }

  -- Verify one Protocol `v7` / `v7-zk` shard step: checks `stage1_pinning = 1`,
  -- absorbs `vk_digest`, samples fold challenge `beta`, checks PoW-28 grinding witness,
  -- opens one salted/unsalted pair leaf and verifies one Merkle step + binary FRI fold.
  fn verify_shard_v7(
    is_zk: Field,
    stage1_pinning: Field,
    num_shards: Field,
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
    assert_eq!(stage1_pinning, 1);
    let _ = PcsFriExt5::assert_max_shards_v7(num_shards);
    let st0 = TranscriptV7::init_state_from_digest(claim_digest, is_zk, 1);
    let (r1, st1) = TranscriptV7::absorb_digest64(UInt64::ZERO, st0, vk_digest, is_zk, 1);
    let (r2, st2) = TranscriptV7::absorb_digest64(r1, st1, round_commit, is_zk, 1);
    let (beta, _) = TranscriptV7::ch_sample_ext5(r2, st2, UInt64::ZERO, is_zk, 1);
    let (_, st3) = TranscriptV7::check_witness_pow28(r2, st2, pow_nonce, is_zk, 1);
    let leaf = PcsFriExt5::leaf_hash_at(y0_words, y1_words, salt, is_zk);
    let parent = MmcsV7::mmcs_step(leaf, sibling, dir, is_zk);
    let y0 = PcsFriExt5::ext5_from_words(y0_words);
    let y1 = PcsFriExt5::ext5_from_words(y1_words);
    let folded = PcsFriExt5::fri_fold2_ext5(y0, y1, x, x_inv, beta);
    assert_eq!(GoldilocksExt5::eg5_eq(folded, expected_folded), 1);
    assert_eq!(V7Primitives::digest64_eq(parent, round_commit), 1);
    st3
  }
}
⟧

end MultiStark.V7
