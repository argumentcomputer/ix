import Aiur.Modules.Frontend
import MultiStark.Modules.V7.Primitives

/-! # Protocol `v7` / `v7-zk` In-Circuit Fiat-Shamir Transcript (`TranscriptV7`)

Bit-for-bit Aiur mirror of `Ix.Cert.V7.Transcript` and `IxCC.Verifiers.CertiFriV7Verify`:
- All 15 frozen `V7Domain` 16-byte RFC 7693 `personal` initial chaining states (`Digest64`),
  including dedicated `init_v7_claim` (`personal = "ix/v7/claim/dig\0"`).
- Chained-absorb / counter-mode-squeeze `V7Challenger` (`init`, `absorb_round`, `squeeze_block`,
  `ch_sample8`, `ch_sample_field`, `ch_sample_ext5`, `ch_sample_bits`, `check_witness`).
- Canonical Goldilocks (`< p = 2^64 - 2^32 + 1`) rejection-sampling enforcement on every word.
-/

namespace MultiStark.V7

open Aiur

def transcriptV7 : Modules.Program Nat := aiur_library% (dependencies.append primitives) ⟦
module TranscriptV7 {
  type U8 = UInt8::U8;
  type U64 = UInt64::U64;
  type Digest64 = [U64; 8];
  type Block128 = [U64; 16];
  type Ext5 = [Field; 5];

  inline fn base_w0() -> U64 { [UInt8::BYTE_72, UInt8::BYTE_201, UInt8::BYTE_189, UInt8::BYTE_242, UInt8::BYTE_103, UInt8::BYTE_230, UInt8::BYTE_9, UInt8::BYTE_106] }
  inline fn base_w1() -> U64 { [UInt8::BYTE_59, UInt8::BYTE_167, UInt8::BYTE_202, UInt8::BYTE_132, UInt8::BYTE_133, UInt8::BYTE_174, UInt8::BYTE_103, UInt8::BYTE_187] }
  inline fn base_w2() -> U64 { [UInt8::BYTE_43, UInt8::BYTE_248, UInt8::BYTE_148, UInt8::BYTE_254, UInt8::BYTE_114, UInt8::BYTE_243, UInt8::BYTE_110, UInt8::BYTE_60] }
  inline fn base_w3() -> U64 { [UInt8::BYTE_241, UInt8::BYTE_54, UInt8::BYTE_29, UInt8::BYTE_95, UInt8::BYTE_58, UInt8::BYTE_245, UInt8::BYTE_79, UInt8::BYTE_165] }
  inline fn base_w4() -> U64 { [UInt8::BYTE_209, UInt8::BYTE_130, UInt8::BYTE_230, UInt8::BYTE_173, UInt8::BYTE_127, UInt8::BYTE_82, UInt8::BYTE_14, UInt8::BYTE_81] }
  inline fn base_w5() -> U64 { [UInt8::BYTE_31, UInt8::BYTE_108, UInt8::BYTE_62, UInt8::BYTE_43, UInt8::BYTE_140, UInt8::BYTE_104, UInt8::BYTE_5, UInt8::BYTE_155] }

  inline fn mk_init(w6: U64, w7: U64) -> Digest64 {
    [base_w0(), base_w1(), base_w2(), base_w3(), base_w4(), base_w5(), w6, w7]
  }

  -- All 15 frozen `V7Domain` RFC 7693 `BLAKE2b-512` `personal` initial states:
  inline fn init_v7_merkle_leaf() -> Digest64 {
    mk_init([UInt8::BYTE_2, UInt8::BYTE_197, UInt8::BYTE_110, UInt8::BYTE_141, UInt8::BYTE_156, UInt8::BYTE_246, UInt8::BYTE_238, UInt8::BYTE_122],
            [UInt8::BYTE_11, UInt8::BYTE_74, UInt8::BYTE_18, UInt8::BYTE_118, UInt8::BYTE_54, UInt8::BYTE_161, UInt8::BYTE_134, UInt8::BYTE_91])
  }
  inline fn init_v7_merkle_compress() -> Digest64 {
    mk_init([UInt8::BYTE_2, UInt8::BYTE_197, UInt8::BYTE_110, UInt8::BYTE_141, UInt8::BYTE_156, UInt8::BYTE_246, UInt8::BYTE_238, UInt8::BYTE_122],
            [UInt8::BYTE_11, UInt8::BYTE_74, UInt8::BYTE_18, UInt8::BYTE_118, UInt8::BYTE_54, UInt8::BYTE_163, UInt8::BYTE_132, UInt8::BYTE_91])
  }
  inline fn init_v7_abs_single() -> Digest64 {
    mk_init([UInt8::BYTE_2, UInt8::BYTE_197, UInt8::BYTE_110, UInt8::BYTE_141, UInt8::BYTE_156, UInt8::BYTE_246, UInt8::BYTE_229, UInt8::BYTE_108],
            [UInt8::BYTE_86, UInt8::BYTE_64, UInt8::BYTE_28, UInt8::BYTE_96, UInt8::BYTE_54, UInt8::BYTE_190, UInt8::BYTE_135, UInt8::BYTE_91])
  }
  inline fn init_v7_sqz_single() -> Digest64 {
    mk_init([UInt8::BYTE_2, UInt8::BYTE_197, UInt8::BYTE_110, UInt8::BYTE_141, UInt8::BYTE_156, UInt8::BYTE_246, UInt8::BYTE_229, UInt8::BYTE_108],
            [UInt8::BYTE_86, UInt8::BYTE_82, UInt8::BYTE_15, UInt8::BYTE_105, UInt8::BYTE_54, UInt8::BYTE_190, UInt8::BYTE_135, UInt8::BYTE_91])
  }
  inline fn init_v7_abs_batch() -> Digest64 {
    mk_init([UInt8::BYTE_2, UInt8::BYTE_197, UInt8::BYTE_110, UInt8::BYTE_141, UInt8::BYTE_156, UInt8::BYTE_246, UInt8::BYTE_229, UInt8::BYTE_108],
            [UInt8::BYTE_86, UInt8::BYTE_64, UInt8::BYTE_28, UInt8::BYTE_96, UInt8::BYTE_54, UInt8::BYTE_175, UInt8::BYTE_148, UInt8::BYTE_91])
  }
  inline fn init_v7_sqz_batch() -> Digest64 {
    mk_init([UInt8::BYTE_2, UInt8::BYTE_197, UInt8::BYTE_110, UInt8::BYTE_141, UInt8::BYTE_156, UInt8::BYTE_246, UInt8::BYTE_229, UInt8::BYTE_108],
            [UInt8::BYTE_86, UInt8::BYTE_82, UInt8::BYTE_15, UInt8::BYTE_105, UInt8::BYTE_54, UInt8::BYTE_175, UInt8::BYTE_148, UInt8::BYTE_91])
  }
  inline fn init_v7_vk() -> Digest64 {
    mk_init([UInt8::BYTE_2, UInt8::BYTE_197, UInt8::BYTE_110, UInt8::BYTE_141, UInt8::BYTE_156, UInt8::BYTE_246, UInt8::BYTE_245, UInt8::BYTE_116],
            [UInt8::BYTE_86, UInt8::BYTE_69, UInt8::BYTE_23, UInt8::BYTE_116, UInt8::BYTE_124, UInt8::BYTE_190, UInt8::BYTE_148, UInt8::BYTE_91])
  }
  -- Dedicated Protocol `v7` canonical claim-digest domain (`personal = "ix/v7/claim/dig\0"`).
  inline fn init_v7_claim() -> Digest64 {
    mk_init([UInt8::BYTE_2, UInt8::BYTE_197, UInt8::BYTE_110, UInt8::BYTE_141, UInt8::BYTE_156, UInt8::BYTE_246, UInt8::BYTE_224, UInt8::BYTE_115],
            [UInt8::BYTE_24, UInt8::BYTE_72, UInt8::BYTE_19, UInt8::BYTE_60, UInt8::BYTE_125, UInt8::BYTE_164, UInt8::BYTE_135, UInt8::BYTE_91])
  }
  inline fn init_v7zk_merkle_leaf() -> Digest64 {
    mk_init([UInt8::BYTE_2, UInt8::BYTE_197, UInt8::BYTE_110, UInt8::BYTE_141, UInt8::BYTE_156, UInt8::BYTE_163, UInt8::BYTE_232, UInt8::BYTE_48],
            [UInt8::BYTE_20, UInt8::BYTE_83, UInt8::BYTE_21, UInt8::BYTE_60, UInt8::BYTE_117, UInt8::BYTE_171, UInt8::BYTE_224, UInt8::BYTE_91])
  }
  inline fn init_v7zk_merkle_compress() -> Digest64 {
    mk_init([UInt8::BYTE_2, UInt8::BYTE_197, UInt8::BYTE_110, UInt8::BYTE_141, UInt8::BYTE_156, UInt8::BYTE_163, UInt8::BYTE_232, UInt8::BYTE_48],
            [UInt8::BYTE_20, UInt8::BYTE_83, UInt8::BYTE_21, UInt8::BYTE_60, UInt8::BYTE_119, UInt8::BYTE_169, UInt8::BYTE_224, UInt8::BYTE_91])
  }
  inline fn init_v7zk_abs_single() -> Digest64 {
    mk_init([UInt8::BYTE_2, UInt8::BYTE_197, UInt8::BYTE_110, UInt8::BYTE_141, UInt8::BYTE_156, UInt8::BYTE_163, UInt8::BYTE_232, UInt8::BYTE_48],
            [UInt8::BYTE_24, UInt8::BYTE_67, UInt8::BYTE_13, UInt8::BYTE_60, UInt8::BYTE_106, UInt8::BYTE_170, UInt8::BYTE_224, UInt8::BYTE_91])
  }
  inline fn init_v7zk_sqz_single() -> Digest64 {
    mk_init([UInt8::BYTE_2, UInt8::BYTE_197, UInt8::BYTE_110, UInt8::BYTE_141, UInt8::BYTE_156, UInt8::BYTE_163, UInt8::BYTE_232, UInt8::BYTE_48],
            [UInt8::BYTE_10, UInt8::BYTE_80, UInt8::BYTE_4, UInt8::BYTE_60, UInt8::BYTE_106, UInt8::BYTE_170, UInt8::BYTE_224, UInt8::BYTE_91])
  }
  inline fn init_v7zk_abs_batch() -> Digest64 {
    mk_init([UInt8::BYTE_2, UInt8::BYTE_197, UInt8::BYTE_110, UInt8::BYTE_141, UInt8::BYTE_156, UInt8::BYTE_163, UInt8::BYTE_232, UInt8::BYTE_48],
            [UInt8::BYTE_24, UInt8::BYTE_67, UInt8::BYTE_13, UInt8::BYTE_60, UInt8::BYTE_123, UInt8::BYTE_185, UInt8::BYTE_224, UInt8::BYTE_91])
  }
  inline fn init_v7zk_sqz_batch() -> Digest64 {
    mk_init([UInt8::BYTE_2, UInt8::BYTE_197, UInt8::BYTE_110, UInt8::BYTE_141, UInt8::BYTE_156, UInt8::BYTE_163, UInt8::BYTE_232, UInt8::BYTE_48],
            [UInt8::BYTE_10, UInt8::BYTE_80, UInt8::BYTE_4, UInt8::BYTE_60, UInt8::BYTE_123, UInt8::BYTE_185, UInt8::BYTE_224, UInt8::BYTE_91])
  }
  inline fn init_v7zk_vk() -> Digest64 {
    mk_init([UInt8::BYTE_2, UInt8::BYTE_197, UInt8::BYTE_110, UInt8::BYTE_141, UInt8::BYTE_156, UInt8::BYTE_163, UInt8::BYTE_232, UInt8::BYTE_48],
            [UInt8::BYTE_15, UInt8::BYTE_74, UInt8::BYTE_81, UInt8::BYTE_119, UInt8::BYTE_112, UInt8::BYTE_170, UInt8::BYTE_147, UInt8::BYTE_91])
  }

  inline fn digest64_zero() -> Digest64 {
    [UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO,
     UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO]
  }

  -- Select absorb init state for `(is_zk, is_batch)`.
  inline fn select_abs_init(is_zk: Field, is_batch: Field) -> Digest64 {
    match is_zk {
      0 => { match is_batch { 0 => { init_v7_abs_single() }, _ => { init_v7_abs_batch() }, } },
      _ => { match is_batch { 0 => { init_v7zk_abs_single() }, _ => { init_v7zk_abs_batch() }, } },
    }
  }

  -- Select squeeze init state for `(is_zk, is_batch)`.
  inline fn select_sqz_init(is_zk: Field, is_batch: Field) -> Digest64 {
    match is_zk {
      0 => { match is_batch { 0 => { init_v7_sqz_single() }, _ => { init_v7_sqz_batch() }, } },
      _ => { match is_batch { 0 => { init_v7zk_sqz_single() }, _ => { init_v7zk_sqz_batch() }, } },
    }
  }

  -- Initialize `V7Challenger`: `H_abs(0_u64_le || 0^64 || seed)` (72 + seed_len bytes).
  fn init_state_from_digest(seed: Digest64, is_zk: Field, is_batch: Field) -> Digest64 {
    let abs_init = select_abs_init(is_zk, is_batch);
    let blk0: Block128 = [
      UInt64::ZERO,
      UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO,
      UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO,
      seed[0], seed[1], seed[2], seed[3], seed[4], seed[5], seed[6]
    ];
    let t128: U64 = [UInt8::BYTE_128, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                     UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
    let h1 = Blake2b512::compress(abs_init, blk0, t128, UInt64::ZERO, 0);
    let blk1: Block128 = [
      seed[7],
      UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO,
      UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO,
      UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO,
      UInt64::ZERO, UInt64::ZERO, UInt64::ZERO
    ];
    let t136: U64 = [UInt8::BYTE_136, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                     UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
    Blake2b512::compress(h1, blk1, t136, UInt64::ZERO, 1)
  }

  -- Absorb one 64-byte digest into `state`: `round' = round + 1`,
  -- `state' = H_abs(round'_le || state || d)` (136 bytes = 128 + 8).
  fn absorb_digest64(round_w: U64, state: Digest64, d: Digest64, is_zk: Field, is_batch: Field) -> (U64, Digest64) {
    let next_round = Blake2b512::u64_inc(round_w);
    let abs_init = select_abs_init(is_zk, is_batch);
    let blk0: Block128 = [
      next_round,
      state[0], state[1], state[2], state[3], state[4], state[5], state[6], state[7],
      d[0], d[1], d[2], d[3], d[4], d[5], d[6]
    ];
    let t128: U64 = [UInt8::BYTE_128, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                     UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
    let h1 = Blake2b512::compress(abs_init, blk0, t128, UInt64::ZERO, 0);
    let blk1: Block128 = [
      d[7],
      UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO,
      UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO,
      UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO,
      UInt64::ZERO, UInt64::ZERO, UInt64::ZERO
    ];
    let t136: U64 = [UInt8::BYTE_136, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                     UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
    (next_round, Blake2b512::compress(h1, blk1, t136, UInt64::ZERO, 1))
  }

  -- Absorb one 64-bit Goldilocks word (e.g. PoW grinding nonce):
  -- `round' = round + 1`, `state' = H_abs(round'_le || state || w)` (80 bytes, single block).
  fn absorb_u64(round_w: U64, state: Digest64, w: U64, is_zk: Field, is_batch: Field) -> (U64, Digest64) {
    let next_round = Blake2b512::u64_inc(round_w);
    let abs_init = select_abs_init(is_zk, is_batch);
    (next_round, Blake2b512::v7_squeeze_block(abs_init, next_round, state, w))
  }

  -- Counter-mode squeeze block (`TranscriptV7::ch_sample8` oracle entry point):
  -- `H_sqz(round_w || state || ctr_w)` (80 bytes, single block), returning `(words, ctr_w + 1)`.
  fn ch_sample8(round_w: U64, state: Digest64, ctr_w: U64, is_zk: Field, is_batch: Field) -> (Digest64, U64) {
    let sqz_init = select_sqz_init(is_zk, is_batch);
    let words = Blake2b512::v7_squeeze_block(sqz_init, round_w, state, ctr_w);
    (words, Blake2b512::u64_inc(ctr_w))
  }

  -- Sample one canonical Goldilocks field element (`< p`) from squeezed `words[pos]`.
  fn ch_sample_field(words: Digest64, pos: Field) -> Field {
    let (ok, val) = V7Primitives::v7_sample_canonical_base_step(pos, words);
    assert_eq!(ok, 1);
    val
  }

  -- Sample one canonical Goldilocks element (`< p = 2^64 - 2^32 + 1`) by exact
  -- rejection sampling across `words[pos..7]` and subsequent counter blocks
  -- `ctr_w, ctr_w + 1, ...`, matching `Ix.Cert.V7.V7Challenger.sampleBaseAux` and
  -- Rust `Blake2b512V7Challenger::sample` (zero modulo bias, zero completeness failure).
  fn ch_sample_base_rej(
    round_w: U64,
    state: Digest64,
    ctr_w: U64,
    words: Digest64,
    pos: Field,
    is_zk: Field,
    is_batch: Field
  ) -> (Field, Digest64, Field, U64) {
    match pos {
      8 => {
        let (next_words, next_ctr) = ch_sample8(round_w, state, ctr_w, is_zk, is_batch);
        ch_sample_base_rej(round_w, state, next_ctr, next_words, 0, is_zk, is_batch)
      },
      _ => {
        let (ok, val) = V7Primitives::v7_sample_canonical_base_step(pos, words);
        match ok {
          1 => { (val, words, pos + 1, ctr_w) },
          _ => { ch_sample_base_rej(round_w, state, ctr_w, words, pos + 1, is_zk, is_batch) },
        }
      },
    }
  }

  -- Sample one `GoldilocksExt5` challenge via exact canonical (`< p`) rejection
  -- sampling over counter-mode squeeze blocks (`words[0..7]`, spilling to `ctr_w + 1, ...`
  -- whenever non-canonical words `>= p` are encountered), matching `V7Challenger.sampleExt5`.
  fn ch_sample_ext5(round_w: U64, state: Digest64, ctr_w: U64, is_zk: Field, is_batch: Field) -> (Ext5, U64) {
    let (w0, c0) = ch_sample8(round_w, state, ctr_w, is_zk, is_batch);
    let (x0, w1, p1, c1) = ch_sample_base_rej(round_w, state, c0, w0, 0, is_zk, is_batch);
    let (x1, w2, p2, c2) = ch_sample_base_rej(round_w, state, c1, w1, p1, is_zk, is_batch);
    let (x2, w3, p3, c3) = ch_sample_base_rej(round_w, state, c2, w2, p2, is_zk, is_batch);
    let (x3, w4, p4, c4) = ch_sample_base_rej(round_w, state, c3, w3, p3, is_zk, is_batch);
    let (x4, _, _, c5) = ch_sample_base_rej(round_w, state, c4, w4, p4, is_zk, is_batch);
    ([x0, x1, x2, x3, x4], c5)
  }

  -- Check a PoW grinding witness (`observeU64(nonce); low_bits == 0`).
  fn check_witness_pow28(round_w: U64, state: Digest64, nonce: U64, is_zk: Field, is_batch: Field) -> (U64, Digest64) {
    let (r1, s1) = absorb_u64(round_w, state, nonce, is_zk, is_batch);
    let (words, _) = ch_sample8(r1, s1, UInt64::ZERO, is_zk, is_batch);
    let w0 = words[0];
    -- Low 28 bits of `w0` must be zero: `w0[0] == 0, w0[1] == 0, w0[2] == 0`,
    -- and `(w0[3] & 0x0F) == 0` (checked via `UInt8::and`, avoiding tautological field division).
    assert_eq!(UInt8::to_field(w0[0]), 0);
    assert_eq!(UInt8::to_field(w0[1]), 0);
    assert_eq!(UInt8::to_field(w0[2]), 0);
    let low4 = UInt8::and(w0[3], UInt8::BYTE_15);
    assert_eq!(UInt8::to_field(low4), 0);
    (r1, s1)
  }
}
⟧

end MultiStark.V7
