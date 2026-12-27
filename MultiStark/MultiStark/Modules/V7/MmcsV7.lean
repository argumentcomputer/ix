import Aiur.Modules.Frontend
import MultiStark.Modules.V7.TranscriptV7

/-! # Protocol `v7` / `v7-zk` Packed `BLAKE2b-512` & Merkle Module (`MmcsV7`)

Provides:
- Packed 1-round (`7.75`-G minus 1 byte) RFC 7693 `BLAKE2b-512` compression (`b2_round1_m1`,
  `b2_half_lo`, `b2_half_hi`, `b2_compress_p`, `b2_compress_pair`, `b2_squeeze_block`) using
  `(lo32, hi32)` message/state packing and `u32.bytes` hints (100% reusing `UInt8::pair_inputs`):
  - `b2_round1_m1` runs `248 = 31*8` lookups (`mw=656 = 41*16`, `s2w=155`, `q5=40` → `tot_w=851`,
    `2^20` rows = `892M <= 920M` = `87,381` comp/shard AND `41` BLAKE2b blocks/query!).
  - Standalone `b2_half_lo`/`b2_half_hi` compile at `856` cols (fitting `2^20` @ `920M`), and
    `b2_compress_p` drops to `578` cols (so NO circuit in `ix-aggr-v7` exceeds `856` columns!).
- `UInt8::pair_inputs`-only `u8_from_field`, `u8_bits`, `u64_add`, `u64_wrapping_succ`,
  `u64_sub_with_borrow` enabling `stripUnusedU8Tables` to drop `<table:UInt8::byte_inputs>`
  (`h=9`) and `<table:UInt8::sum_inputs>` (`h=10`).
- Single-block `128 B` 2-to-1 compression (`left[64] || right[64]`) under
  `init_v7_merkle_compress` (`F9 00`) or `init_v7zk_merkle_compress` (`F9 02`).
- Transparent `F9 00` leaf hashing (`saltBytes = 0`, single `80 B` block) and
  ZK `F9 02` leaf hashing (`saltBytes = 64`, exact 2-block `144 B` RFC 7693 absorption). -/

namespace MultiStark.V7

open Aiur

def mmcsV7Deps : Modules.Program Nat :=
  dependencies.append primitives |>.append transcriptV7

set_option maxRecDepth 16384 in
def mmcsV7 : Modules.Program Nat := aiur_library% mmcsV7Deps ⟦
module MmcsV7 {
  type U8 = UInt8::U8;
  type U64 = UInt64::U64;
  type Digest64 = [U64; 8];
  type Block128 = [U64; 16];
  type Ext5 = [Field; 5];
  -- Packed 64-bit word `[lo32, hi32]` with `0 <= lo32, hi32 < 2^32`.
  type WordP = [Field; 2];
  -- Packed 128-byte BLAKE2b message block (`32` fields instead of `128` bytes).
  type Block128P = [WordP; 16];

  -- Packed 1-round (`7.75`-G minus 1 byte) RFC 7693 `BLAKE2b-512` compression (`b2_round1_m1`,
  -- `b2_half_lo`, `b2_half_hi`, `b2_compress_p`, `b2_compress_pair`, `b2_squeeze_block`) using
  -- `(lo32, hi32)` message/state packing and `u32.bytes` hints (100% reusing `UInt8::pair_inputs`):
  -- - `b2_round1_m1` runs `248 = 31*8` lookups (`mw=656 = 41*16`, `s2w=155`, `q5=40` -> `tot_w=851`,
  --   fitting `2^20` rows = `892M <= 920M` = `87,381` comp/shard AND saving 1 full BLAKE2b block/query!).
  -- - Standalone `b2_half_lo`/`b2_half_hi` compile at `k=8` (`~816` cols, fitting `2^20` @ `920M`),
  --   and `b2_compress_p` stays `578` cols (NO circuit exceeds `851` columns!).
  inline fn u8_from_field(x: Field) -> U8 {
    let (b, _) = UInt8::from_fields(x, 0);
    b
  }

  -- `UInt8::pair_inputs`-only 8-bit decomposition (`[b0 .. b7]` LSB-first) via `xor_split7`,
  -- eliminating `<table:UInt8::byte_inputs>` (`h = 9`) from `ix-aggr-v7`.
  fn u8_bits(b: U8) -> [Field; 8] {
    let z = UInt8::xor_split7(UInt8::BYTE_0, UInt8::BYTE_0);
    let p7 = UInt8::xor_split7(b, UInt8::BYTE_0);
    let b7 = UInt8::to_field(UInt8::join7(p7, z));
    let r7 = UInt8::join7(z, p7);
    let p6 = UInt8::xor_split7(r7, UInt8::BYTE_0);
    let b6 = UInt8::to_field(UInt8::join7(p6, z));
    let r6 = UInt8::join7(z, p6);
    let p5 = UInt8::xor_split7(r6, UInt8::BYTE_0);
    let b5 = UInt8::to_field(UInt8::join7(p5, z));
    let r5 = UInt8::join7(z, p5);
    let p4 = UInt8::xor_split7(r5, UInt8::BYTE_0);
    let b4 = UInt8::to_field(UInt8::join7(p4, z));
    let r4 = UInt8::join7(z, p4);
    let p3 = UInt8::xor_split7(r4, UInt8::BYTE_0);
    let b3 = UInt8::to_field(UInt8::join7(p3, z));
    let r3 = UInt8::join7(z, p3);
    let p2 = UInt8::xor_split7(r3, UInt8::BYTE_0);
    let b2 = UInt8::to_field(UInt8::join7(p2, z));
    let r2 = UInt8::join7(z, p2);
    let p1 = UInt8::xor_split7(r2, UInt8::BYTE_0);
    let b1 = UInt8::to_field(UInt8::join7(p1, z));
    let r1 = UInt8::join7(z, p1);
    let b0 = UInt8::to_field(r1) / 128;
    constrain_eq!(b0 * (b0 - 1), 0, "u8_bits b0");
    constrain_eq!(b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6 + 128 * b7,
      UInt8::to_field(b), "u8_bits recompose");
    [b0, b1, b2, b3, b4, b5, b6, b7]
  }

  -- `UInt8::pair_inputs`-only 64-bit addition with carry (eliminates `<table:UInt8::sum_inputs>`).
  fn u64_add(a: U64, b: U64) -> (U64, U8) {
    let sum_lo = Blake2b512::lo32(a) + Blake2b512::lo32(b);
    let raw_lo = hint::<[Field; 4]>("u32.bytes", sum_lo);
    let (r0, r1) = UInt8::from_fields(raw_lo[0], raw_lo[1]);
    let (r2, r3) = UInt8::from_fields(raw_lo[2], raw_lo[3]);
    let res_lo = UInt8::to_field(r0) + 256 * UInt8::to_field(r1)
      + 65536 * UInt8::to_field(r2) + 16777216 * UInt8::to_field(r3);
    let c_lo = (sum_lo - res_lo) / 4294967296;
    constrain_eq!(c_lo * (c_lo - 1), 0, "v7 u64_add c_lo");
    let sum_hi = Blake2b512::hi32(a) + Blake2b512::hi32(b) + c_lo;
    let raw_hi = hint::<[Field; 4]>("u32.bytes", sum_hi);
    let (r4, r5) = UInt8::from_fields(raw_hi[0], raw_hi[1]);
    let (r6, r7) = UInt8::from_fields(raw_hi[2], raw_hi[3]);
    let res_hi = UInt8::to_field(r4) + 256 * UInt8::to_field(r5)
      + 65536 * UInt8::to_field(r6) + 16777216 * UInt8::to_field(r7);
    let c_hi = (sum_hi - res_hi) / 4294967296;
    constrain_eq!(c_hi * (c_hi - 1), 0, "v7 u64_add c_hi");
    ([r0, r1, r2, r3, r4, r5, r6, r7], u8_from_field(c_hi))
  }

  -- `UInt8::pair_inputs`-only 64-bit wrapping increment (eliminates `UInt8::byte_inputs`).
  fn u64_wrapping_succ(a: U64) -> U64 {
    let (s, _) = u64_add(a, UInt64::ONE);
    s
  }

  -- `UInt8::pair_inputs`-only 64-bit subtraction with borrow (eliminates `<table:UInt8::sum_inputs>`).
  fn u64_sub_with_borrow(a: U64, b: U64) -> (U64, Field) {
    let a_lo = Blake2b512::lo32(a);
    let b_lo = Blake2b512::lo32(b);
    let raw_lo = hint::<[Field; 4]>("u32.sub", (a_lo, b_lo));
    let (r0, r1) = UInt8::from_fields(raw_lo[0], raw_lo[1]);
    let (r2, r3) = UInt8::from_fields(raw_lo[2], raw_lo[3]);
    let res_lo = UInt8::to_field(r0) + 256 * UInt8::to_field(r1)
      + 65536 * UInt8::to_field(r2) + 16777216 * UInt8::to_field(r3);
    let brw_lo = (res_lo + b_lo - a_lo) / 4294967296;
    constrain_eq!(brw_lo * (brw_lo - 1), 0, "v7 u64_sub brw_lo");
    let diff_hi_shifted = 4294967296 + Blake2b512::hi32(a) - Blake2b512::hi32(b) - brw_lo;
    let raw_hi = hint::<[Field; 4]>("u32.bytes", diff_hi_shifted);
    let (r4, r5) = UInt8::from_fields(raw_hi[0], raw_hi[1]);
    let (r6, r7) = UInt8::from_fields(raw_hi[2], raw_hi[3]);
    let res_hi = UInt8::to_field(r4) + 256 * UInt8::to_field(r5)
      + 65536 * UInt8::to_field(r6) + 16777216 * UInt8::to_field(r7);
    let q_hi = (diff_hi_shifted - res_hi) / 4294967296;
    constrain_eq!(q_hi * (q_hi - 1), 0, "v7 u64_sub q_hi");
    ([r0, r1, r2, r3, r4, r5, r6, r7], 1 - q_hi)
  }

  inline fn u64_to_wordp(w: U64) -> WordP {
    [Blake2b512::lo32(w), Blake2b512::hi32(w)]
  }

  inline fn wordp_zero() -> WordP { [0, 0] }

  -- Fused `a' = (a + b + x) mod 2^64`, `d' = rotr32(d ^ a')` on packed `(lo32, hi32)` `a, x`.
  -- `xor_check_right` range-checks all 8 hinted bytes of `a'`; 32-bit carries in `{0, 1, 2}`
  -- have zero wrap-around over Goldilocks (`3 * 2^32 << p`).
  inline fn add3_p_xor_rotr32(a: WordP, b: U64, x: WordP, d: U64) -> (WordP, U64) {
    let sum_lo = a[0] + Blake2b512::lo32(b) + x[0];
    let raw_lo = hint::<[Field; 4]>("u32.bytes", sum_lo);
    let (x0, r0) = UInt8::xor_check_right(d[0], raw_lo[0]);
    let (x1, r1) = UInt8::xor_check_right(d[1], raw_lo[1]);
    let (x2, r2) = UInt8::xor_check_right(d[2], raw_lo[2]);
    let (x3, r3) = UInt8::xor_check_right(d[3], raw_lo[3]);
    let res_lo = UInt8::to_field(r0) + 256 * UInt8::to_field(r1)
      + 65536 * UInt8::to_field(r2) + 16777216 * UInt8::to_field(r3);
    let c_lo = (sum_lo - res_lo) / 4294967296;
    constrain_eq!(c_lo * (c_lo - 1) * (c_lo - 2), 0, "b2v7 add3 c_lo");
    let sum_hi = a[1] + Blake2b512::hi32(b) + x[1] + c_lo;
    let raw_hi = hint::<[Field; 4]>("u32.bytes", sum_hi);
    let (x4, r4) = UInt8::xor_check_right(d[4], raw_hi[0]);
    let (x5, r5) = UInt8::xor_check_right(d[5], raw_hi[1]);
    let (x6, r6) = UInt8::xor_check_right(d[6], raw_hi[2]);
    let (x7, r7) = UInt8::xor_check_right(d[7], raw_hi[3]);
    let res_hi = UInt8::to_field(r4) + 256 * UInt8::to_field(r5)
      + 65536 * UInt8::to_field(r6) + 16777216 * UInt8::to_field(r7);
    let c_hi = (sum_hi - res_hi) / 4294967296;
    constrain_eq!(c_hi * (c_hi - 1) * (c_hi - 2), 0, "b2v7 add3 c_hi");
    ([res_lo, res_hi], [x4, x5, x6, x7, x0, x1, x2, x3])
  }

  -- Fused `a' = (am + b) mod 2^64` where caller pre-summed `am = [a_lo + x_lo, a_hi + x_hi]`,
  -- `d' = rotr32(d ^ a')`.
  inline fn add_fused_p_xor_rotr32(am: WordP, b: U64, d: U64) -> (WordP, U64) {
    let sum_lo = am[0] + Blake2b512::lo32(b);
    let raw_lo = hint::<[Field; 4]>("u32.bytes", sum_lo);
    let (x0, r0) = UInt8::xor_check_right(d[0], raw_lo[0]);
    let (x1, r1) = UInt8::xor_check_right(d[1], raw_lo[1]);
    let (x2, r2) = UInt8::xor_check_right(d[2], raw_lo[2]);
    let (x3, r3) = UInt8::xor_check_right(d[3], raw_lo[3]);
    let res_lo = UInt8::to_field(r0) + 256 * UInt8::to_field(r1)
      + 65536 * UInt8::to_field(r2) + 16777216 * UInt8::to_field(r3);
    let c_lo = (sum_lo - res_lo) / 4294967296;
    constrain_eq!(c_lo * (c_lo - 1) * (c_lo - 2), 0, "b2v7 addf c_lo");
    let sum_hi = am[1] + Blake2b512::hi32(b) + c_lo;
    let raw_hi = hint::<[Field; 4]>("u32.bytes", sum_hi);
    let (x4, r4) = UInt8::xor_check_right(d[4], raw_hi[0]);
    let (x5, r5) = UInt8::xor_check_right(d[5], raw_hi[1]);
    let (x6, r6) = UInt8::xor_check_right(d[6], raw_hi[2]);
    let (x7, r7) = UInt8::xor_check_right(d[7], raw_hi[3]);
    let res_hi = UInt8::to_field(r4) + 256 * UInt8::to_field(r5)
      + 65536 * UInt8::to_field(r6) + 16777216 * UInt8::to_field(r7);
    let c_hi = (sum_hi - res_hi) / 4294967296;
    constrain_eq!(c_hi * (c_hi - 1) * (c_hi - 2), 0, "b2v7 addf c_hi");
    ([res_lo, res_hi], [x4, x5, x6, x7, x0, x1, x2, x3])
  }

  -- Fused `c' = (c + d) mod 2^64`, `b' = rotr24(b ^ c')`.
  inline fn add2_p_xor_rotr24(c: WordP, d: U64, b: U64) -> (WordP, U64) {
    let sum_lo = c[0] + Blake2b512::lo32(d);
    let raw_lo = hint::<[Field; 4]>("u32.bytes", sum_lo);
    let (x0, r0) = UInt8::xor_check_right(b[0], raw_lo[0]);
    let (x1, r1) = UInt8::xor_check_right(b[1], raw_lo[1]);
    let (x2, r2) = UInt8::xor_check_right(b[2], raw_lo[2]);
    let (x3, r3) = UInt8::xor_check_right(b[3], raw_lo[3]);
    let res_lo = UInt8::to_field(r0) + 256 * UInt8::to_field(r1)
      + 65536 * UInt8::to_field(r2) + 16777216 * UInt8::to_field(r3);
    let c_lo = (sum_lo - res_lo) / 4294967296;
    constrain_eq!(c_lo * (c_lo - 1), 0, "b2v7 add2 c_lo");
    let sum_hi = c[1] + Blake2b512::hi32(d) + c_lo;
    let raw_hi = hint::<[Field; 4]>("u32.bytes", sum_hi);
    let (x4, r4) = UInt8::xor_check_right(b[4], raw_hi[0]);
    let (x5, r5) = UInt8::xor_check_right(b[5], raw_hi[1]);
    let (x6, r6) = UInt8::xor_check_right(b[6], raw_hi[2]);
    let (x7, r7) = UInt8::xor_check_right(b[7], raw_hi[3]);
    let res_hi = UInt8::to_field(r4) + 256 * UInt8::to_field(r5)
      + 65536 * UInt8::to_field(r6) + 16777216 * UInt8::to_field(r7);
    let c_hi = (sum_hi - res_hi) / 4294967296;
    constrain_eq!(c_hi * (c_hi - 1), 0, "b2v7 add2 c_hi");
    ([res_lo, res_hi], [x3, x4, x5, x6, x7, x0, x1, x2])
  }

  -- Fused `a' = (a + b + y) mod 2^64`, `d' = rotr16(d ^ a')`.
  inline fn add3_p_xor_rotr16(a: WordP, b: U64, y: WordP, d: U64) -> (WordP, U64) {
    let sum_lo = a[0] + Blake2b512::lo32(b) + y[0];
    let raw_lo = hint::<[Field; 4]>("u32.bytes", sum_lo);
    let (x0, r0) = UInt8::xor_check_right(d[0], raw_lo[0]);
    let (x1, r1) = UInt8::xor_check_right(d[1], raw_lo[1]);
    let (x2, r2) = UInt8::xor_check_right(d[2], raw_lo[2]);
    let (x3, r3) = UInt8::xor_check_right(d[3], raw_lo[3]);
    let res_lo = UInt8::to_field(r0) + 256 * UInt8::to_field(r1)
      + 65536 * UInt8::to_field(r2) + 16777216 * UInt8::to_field(r3);
    let c_lo = (sum_lo - res_lo) / 4294967296;
    constrain_eq!(c_lo * (c_lo - 1) * (c_lo - 2), 0, "b2v7 add3b c_lo");
    let sum_hi = a[1] + Blake2b512::hi32(b) + y[1] + c_lo;
    let raw_hi = hint::<[Field; 4]>("u32.bytes", sum_hi);
    let (x4, r4) = UInt8::xor_check_right(d[4], raw_hi[0]);
    let (x5, r5) = UInt8::xor_check_right(d[5], raw_hi[1]);
    let (x6, r6) = UInt8::xor_check_right(d[6], raw_hi[2]);
    let (x7, r7) = UInt8::xor_check_right(d[7], raw_hi[3]);
    let res_hi = UInt8::to_field(r4) + 256 * UInt8::to_field(r5)
      + 65536 * UInt8::to_field(r6) + 16777216 * UInt8::to_field(r7);
    let c_hi = (sum_hi - res_hi) / 4294967296;
    constrain_eq!(c_hi * (c_hi - 1) * (c_hi - 2), 0, "b2v7 add3b c_hi");
    ([res_lo, res_hi], [x2, x3, x4, x5, x6, x7, x0, x1])
  }

  -- Fused `c' = (c + d) mod 2^64`, `b' = rotr63(b ^ c') = rotl1(b ^ c')`.
  inline fn add2_p_xor_rotr63(c: WordP, d: U64, b: U64) -> (WordP, U64) {
    let sum_lo = c[0] + Blake2b512::lo32(d);
    let raw_lo = hint::<[Field; 4]>("u32.bytes", sum_lo);
    let (p0, r0) = UInt8::xor_split7_check_right(b[0], raw_lo[0]);
    let (p1, r1) = UInt8::xor_split7_check_right(b[1], raw_lo[1]);
    let (p2, r2) = UInt8::xor_split7_check_right(b[2], raw_lo[2]);
    let (p3, r3) = UInt8::xor_split7_check_right(b[3], raw_lo[3]);
    let res_lo = UInt8::to_field(r0) + 256 * UInt8::to_field(r1)
      + 65536 * UInt8::to_field(r2) + 16777216 * UInt8::to_field(r3);
    let c_lo = (sum_lo - res_lo) / 4294967296;
    constrain_eq!(c_lo * (c_lo - 1), 0, "b2v7 add2b c_lo");
    let sum_hi = c[1] + Blake2b512::hi32(d) + c_lo;
    let raw_hi = hint::<[Field; 4]>("u32.bytes", sum_hi);
    let (p4, r4) = UInt8::xor_split7_check_right(b[4], raw_hi[0]);
    let (p5, r5) = UInt8::xor_split7_check_right(b[5], raw_hi[1]);
    let (p6, r6) = UInt8::xor_split7_check_right(b[6], raw_hi[2]);
    let (p7, r7) = UInt8::xor_split7_check_right(b[7], raw_hi[3]);
    let res_hi = UInt8::to_field(r4) + 256 * UInt8::to_field(r5)
      + 65536 * UInt8::to_field(r6) + 16777216 * UInt8::to_field(r7);
    let c_hi = (sum_hi - res_hi) / 4294967296;
    constrain_eq!(c_hi * (c_hi - 1), 0, "b2v7 add2b c_hi");
    let rot = [
      UInt8::join7(p7, p0), UInt8::join7(p0, p1), UInt8::join7(p1, p2), UInt8::join7(p2, p3),
      UInt8::join7(p3, p4), UInt8::join7(p4, p5), UInt8::join7(p5, p6), UInt8::join7(p6, p7)
    ];
    ([res_lo, res_hi], rot)
  }

  inline fn g_fn_p(a: WordP, b: U64, c: WordP, d: U64, x: WordP, y: WordP) -> (WordP, U64, WordP, U64) {
    let (a, d) = add3_p_xor_rotr32(a, b, x, d);
    let (c, b) = add2_p_xor_rotr24(c, d, b);
    let (a, d) = add3_p_xor_rotr16(a, b, y, d);
    let (c, b) = add2_p_xor_rotr63(c, d, b);
    (a, b, c, d)
  }

  inline fn g_fn_p_fused(am: WordP, b: U64, c: WordP, d: U64, y: WordP) -> (WordP, U64, WordP, U64) {
    let (a, d) = add_fused_p_xor_rotr32(am, b, d);
    let (c, b) = add2_p_xor_rotr24(c, d, b);
    let (a, d) = add3_p_xor_rotr16(a, b, y, d);
    let (c, b) = add2_p_xor_rotr63(c, d, b);
    (a, b, c, d)
  }

  -- Same as `add3_p_xor_rotr16` for bytes `0..6`, deferring byte 7 (`hi_rem = r7 + 256*c_hi`,
  -- `d[7]` stored at slot 5) to the caller so `b2_round1_m1` hits `248 = 31*8` lookups and
  -- `mw = 656 = 41*16` (`s2w = 155`, `tot_w = 851`, saving 1 full BLAKE2b block/query!).
  inline fn add3_p_xor_rotr16_m1(a: WordP, b: U64, y: WordP, d: U64) -> (WordP, U64, Field) {
    let sum_lo = a[0] + Blake2b512::lo32(b) + y[0];
    let raw_lo = hint::<[Field; 4]>("u32.bytes", sum_lo);
    let (x0, r0) = UInt8::xor_check_right(d[0], raw_lo[0]);
    let (x1, r1) = UInt8::xor_check_right(d[1], raw_lo[1]);
    let (x2, r2) = UInt8::xor_check_right(d[2], raw_lo[2]);
    let (x3, r3) = UInt8::xor_check_right(d[3], raw_lo[3]);
    let res_lo = UInt8::to_field(r0) + 256 * UInt8::to_field(r1)
      + 65536 * UInt8::to_field(r2) + 16777216 * UInt8::to_field(r3);
    let c_lo = (sum_lo - res_lo) / 4294967296;
    constrain_eq!(c_lo * (c_lo - 1) * (c_lo - 2), 0, "b2v7 add3m c_lo");
    let sum_hi = a[1] + Blake2b512::hi32(b) + y[1] + c_lo;
    let raw_hi = hint::<[Field; 4]>("u32.bytes", sum_hi);
    let (x4, r4) = UInt8::xor_check_right(d[4], raw_hi[0]);
    let (x5, r5) = UInt8::xor_check_right(d[5], raw_hi[1]);
    let (x6, r6) = UInt8::xor_check_right(d[6], raw_hi[2]);
    let res_hi_lo3 = UInt8::to_field(r4) + 256 * UInt8::to_field(r5)
      + 65536 * UInt8::to_field(r6);
    let hi_rem = (sum_hi - res_hi_lo3) / 16777216;
    ([res_lo, res_hi_lo3], [x2, x3, x4, x5, x6, d[7], x0, x1], hi_rem)
  }

  inline fn g_fn_p_no63_m1(a: WordP, b: U64, c: WordP, d: U64, x: WordP, y: WordP)
      -> (WordP, U64, WordP, U64, Field) {
    let (a, d) = add3_p_xor_rotr32(a, b, x, d);
    let (c, b) = add2_p_xor_rotr24(c, d, b);
    let (a, d, hi_rem) = add3_p_xor_rotr16_m1(a, b, y, d);
    (a, b, c, d, hi_rem)
  }

  -- Packed 1-round BLAKE2b (`248 = 31*8` lookups, `mw=656 = 41*16`, `s2w=155`, `q5=40` ->
  -- `tot_w=851`, `2^20` rows = `892M <= 920M` = `87,381` comp/shard AND 41 blocks/query!).
  -- Caller completes `G7`'s deferred byte 7 of `rotr16` and final `rotr63`.
  fn b2_round1_m1(
    am: [WordP; 4],
    vb: [U64; 4],
    vc: [WordP; 4],
    vd: [U64; 4],
    m0r: [WordP; 12]
  ) -> ([WordP; 4], [U64; 4], [WordP; 4], [U64; 4], Field) {
    -- Column half
    let (v0, v4, v8, v12) = g_fn_p_fused(am[0], vb[0], vc[0], vd[0], m0r[0]);
    let (v1, v5, v9, v13) = g_fn_p_fused(am[1], vb[1], vc[1], vd[1], m0r[1]);
    let (v2, v6, v10, v14) = g_fn_p_fused(am[2], vb[2], vc[2], vd[2], m0r[2]);
    let (v3, v7, v11, v15) = g_fn_p_fused(am[3], vb[3], vc[3], vd[3], m0r[3]);
    -- Diagonal half (`G7` defers byte 7 of `rotr16` and `rotr63`)
    let (v0, v5, v10, v15) = g_fn_p(v0, v5, v10, v15, m0r[4], m0r[5]);
    let (v1, v6, v11, v12) = g_fn_p(v1, v6, v11, v12, m0r[6], m0r[7]);
    let (v2, v7, v8, v13) = g_fn_p(v2, v7, v8, v13, m0r[8], m0r[9]);
    let (v3, v4, v9, v14, hi_rem) = g_fn_p_no63_m1(v3, v4, v9, v14, m0r[10], m0r[11]);
    ([v0, v1, v2, v3], [v4, v5, v6, v7], [v8, v9, v10, v11], [v12, v13, v14, v15], hi_rem)
  }

  inline fn b2_r1_complete(
    va: [WordP; 4], vb: [U64; 4], vc: [WordP; 4], vd: [U64; 4],
    x0: WordP, x1: WordP, x2: WordP, x3: WordP, m0r: [WordP; 12]
  ) -> ([WordP; 4], [U64; 4], [WordP; 4], [U64; 4]) {
    let (va, vb, vc, vd, hi_rem) = b2_round1_m1(fuse_am(va, x0, x1, x2, x3), vb, vc, vd, m0r);
    let raw7 = hint::<[Field; 4]>("u32.bytes", hi_rem);
    let v14p = vd[2];
    let (x7, r7) = UInt8::xor_check_right(v14p[5], raw7[0]);
    let c_hi = (hi_rem - UInt8::to_field(r7)) / 256;
    constrain_eq!(c_hi * (c_hi - 1) * (c_hi - 2), 0, "b2v7 g7 c_hi");
    let v3_full: WordP = [va[3][0], va[3][1] + 16777216 * UInt8::to_field(r7)];
    let v14_full: U64 = [v14p[0], v14p[1], v14p[2], v14p[3], v14p[4], x7, v14p[6], v14p[7]];
    let (v9, v4) = add2_p_xor_rotr63(vc[1], v14_full, vb[0]);
    ([va[0], va[1], va[2], v3_full], [v4, vb[1], vb[2], vb[3]],
     [vc[0], v9, vc[2], vc[3]], [vd[0], vd[1], v14_full, vd[3]])
  }

  -- Rounds 0..5 (`6` calls to `b2_round1_m1`, grouped with `b2_half_hi` so max circuit width <= 858).
  fn b2_half_lo(
    va: [WordP; 4], vb: [U64; 4], vc: [WordP; 4], vd: [U64; 4], m: Block128P
  ) -> ([WordP; 4], [U64; 4], [WordP; 4], [U64; 4]) {
    let (va, vb, vc, vd) = b2_r1_complete(va, vb, vc, vd, m[0], m[2], m[4], m[6],
      [m[1], m[3], m[5], m[7], m[8], m[9], m[10], m[11], m[12], m[13], m[14], m[15]]);
    let (va, vb, vc, vd) = b2_r1_complete(va, vb, vc, vd, m[14], m[4], m[9], m[13],
      [m[10], m[8], m[15], m[6], m[1], m[12], m[0], m[2], m[11], m[7], m[5], m[3]]);
    let (va, vb, vc, vd) = b2_r1_complete(va, vb, vc, vd, m[11], m[12], m[5], m[15],
      [m[8], m[0], m[2], m[13], m[10], m[14], m[3], m[6], m[7], m[1], m[9], m[4]]);
    let (va, vb, vc, vd) = b2_r1_complete(va, vb, vc, vd, m[7], m[3], m[13], m[11],
      [m[9], m[1], m[12], m[14], m[2], m[6], m[5], m[10], m[4], m[0], m[15], m[8]]);
    let (va, vb, vc, vd) = b2_r1_complete(va, vb, vc, vd, m[9], m[5], m[2], m[10],
      [m[0], m[7], m[4], m[15], m[14], m[1], m[11], m[12], m[6], m[8], m[3], m[13]]);
    b2_r1_complete(va, vb, vc, vd, m[2], m[6], m[0], m[8],
      [m[12], m[10], m[11], m[3], m[4], m[13], m[7], m[5], m[15], m[14], m[1], m[9]])
  }

  -- Rounds 6..11 (`6` calls to `b2_round1_m1`, grouped with `b2_half_lo`).
  fn b2_half_hi(
    va: [WordP; 4], vb: [U64; 4], vc: [WordP; 4], vd: [U64; 4], m: Block128P
  ) -> ([WordP; 4], [U64; 4], [WordP; 4], [U64; 4]) {
    let (va, vb, vc, vd) = b2_r1_complete(va, vb, vc, vd, m[12], m[1], m[14], m[4],
      [m[5], m[15], m[13], m[10], m[0], m[7], m[6], m[3], m[9], m[2], m[8], m[11]]);
    let (va, vb, vc, vd) = b2_r1_complete(va, vb, vc, vd, m[13], m[7], m[12], m[3],
      [m[11], m[14], m[1], m[9], m[5], m[0], m[15], m[4], m[8], m[6], m[2], m[10]]);
    let (va, vb, vc, vd) = b2_r1_complete(va, vb, vc, vd, m[6], m[14], m[11], m[0],
      [m[15], m[9], m[3], m[8], m[12], m[2], m[13], m[7], m[1], m[4], m[10], m[5]]);
    let (va, vb, vc, vd) = b2_r1_complete(va, vb, vc, vd, m[10], m[8], m[7], m[1],
      [m[2], m[4], m[6], m[5], m[15], m[11], m[9], m[14], m[3], m[12], m[13], m[0]]);
    let (va, vb, vc, vd) = b2_r1_complete(va, vb, vc, vd, m[0], m[2], m[4], m[6],
      [m[1], m[3], m[5], m[7], m[8], m[9], m[10], m[11], m[12], m[13], m[14], m[15]]);
    b2_r1_complete(va, vb, vc, vd, m[14], m[4], m[9], m[13],
      [m[10], m[8], m[15], m[6], m[1], m[12], m[0], m[2], m[11], m[7], m[5], m[3]])
  }

  inline fn fuse_am(va: [WordP; 4], x0: WordP, x1: WordP, x2: WordP, x3: WordP) -> [WordP; 4] {
    [[va[0][0] + x0[0], va[0][1] + x0[1]],
     [va[1][0] + x1[0], va[1][1] + x1[1]],
     [va[2][0] + x2[0], va[2][1] + x2[1]],
     [va[3][0] + x3[0], va[3][1] + x3[1]]]
  }

  -- Compute `h ^ a ^ c` where `a, c` are packed `(lo32, hi32)` words (`< 2^32` per limb),
  -- simultaneously range-checking the unpacked bytes via `xor_check_right` (0 extra lookups).
  inline fn xor_wordp_u64(h: U64, a: WordP, c: WordP) -> U64 {
    let alo = hint::<[Field; 4]>("u32.bytes", a[0]);
    let (x0, r0) = UInt8::xor_check_right(h[0], alo[0]);
    let (x1, r1) = UInt8::xor_check_right(h[1], alo[1]);
    let (x2, r2) = UInt8::xor_check_right(h[2], alo[2]);
    let (x3, r3) = UInt8::xor_check_right(h[3], alo[3]);
    assert_eq!(UInt8::to_field(r0) + 256 * UInt8::to_field(r1)
      + 65536 * UInt8::to_field(r2) + 16777216 * UInt8::to_field(r3), a[0]);
    let ahi = hint::<[Field; 4]>("u32.bytes", a[1]);
    let (x4, r4) = UInt8::xor_check_right(h[4], ahi[0]);
    let (x5, r5) = UInt8::xor_check_right(h[5], ahi[1]);
    let (x6, r6) = UInt8::xor_check_right(h[6], ahi[2]);
    let (x7, r7) = UInt8::xor_check_right(h[7], ahi[3]);
    assert_eq!(UInt8::to_field(r4) + 256 * UInt8::to_field(r5)
      + 65536 * UInt8::to_field(r6) + 16777216 * UInt8::to_field(r7), a[1]);
    let clo = hint::<[Field; 4]>("u32.bytes", c[0]);
    let (y0, s0) = UInt8::xor_check_right(x0, clo[0]);
    let (y1, s1) = UInt8::xor_check_right(x1, clo[1]);
    let (y2, s2) = UInt8::xor_check_right(x2, clo[2]);
    let (y3, s3) = UInt8::xor_check_right(x3, clo[3]);
    assert_eq!(UInt8::to_field(s0) + 256 * UInt8::to_field(s1)
      + 65536 * UInt8::to_field(s2) + 16777216 * UInt8::to_field(s3), c[0]);
    let chi = hint::<[Field; 4]>("u32.bytes", c[1]);
    let (y4, s4) = UInt8::xor_check_right(x4, chi[0]);
    let (y5, s5) = UInt8::xor_check_right(x5, chi[1]);
    let (y6, s6) = UInt8::xor_check_right(x6, chi[2]);
    let (y7, s7) = UInt8::xor_check_right(x7, chi[3]);
    assert_eq!(UInt8::to_field(s4) + 256 * UInt8::to_field(s5)
      + 65536 * UInt8::to_field(s6) + 16777216 * UInt8::to_field(s7), c[1]);
    [y0, y1, y2, y3, y4, y5, y6, y7]
  }

  -- Full RFC 7693 Section 3.2 `BLAKE2b-512` compression `F(h, m, t_lo, t_hi = 0, is_last)`
  -- over packed `Block128P` (`t_lo < 2^32` proven in-circuit via 4-byte `xor_check_right`).
  fn b2_compress_p(h: Digest64, m: Block128P, t_lo: Field, is_last: Field) -> Digest64 {
    let iv_w = Blake2b512::iv();
    let raw_t = hint::<[Field; 4]>("u32.bytes", t_lo);
    let (tx0, tr0) = UInt8::xor_check_right(iv_w[4][0], raw_t[0]);
    let (tx1, tr1) = UInt8::xor_check_right(iv_w[4][1], raw_t[1]);
    let (tx2, tr2) = UInt8::xor_check_right(iv_w[4][2], raw_t[2]);
    let (tx3, tr3) = UInt8::xor_check_right(iv_w[4][3], raw_t[3]);
    assert_eq!(UInt8::to_field(tr0) + 256 * UInt8::to_field(tr1)
      + 65536 * UInt8::to_field(tr2) + 16777216 * UInt8::to_field(tr3), t_lo);
    let v12: U64 = [tx0, tx1, tx2, tx3, iv_w[4][4], iv_w[4][5], iv_w[4][6], iv_w[4][7]];
    let not_iv6: U64 = [UInt8::BYTE_148, UInt8::BYTE_66, UInt8::BYTE_190, UInt8::BYTE_4,
                        UInt8::BYTE_84, UInt8::BYTE_38, UInt8::BYTE_124, UInt8::BYTE_224];
    let v14 = match is_last {
      0 => { iv_w[6] },
      _ => { not_iv6 },
    };
    let va = [u64_to_wordp(h[0]), u64_to_wordp(h[1]), u64_to_wordp(h[2]), u64_to_wordp(h[3])];
    let vb = [h[4], h[5], h[6], h[7]];
    let vc = [u64_to_wordp(iv_w[0]), u64_to_wordp(iv_w[1]), u64_to_wordp(iv_w[2]), u64_to_wordp(iv_w[3])];
    let vd = [v12, iv_w[5], v14, iv_w[7]];
    let (va, vb, vc, vd) = b2_half_lo(va, vb, vc, vd, m);
    let (va, vb, vc, vd) = b2_half_hi(va, vb, vc, vd, m);
    [
      xor_wordp_u64(h[0], va[0], vc[0]),
      xor_wordp_u64(h[1], va[1], vc[1]),
      xor_wordp_u64(h[2], va[2], vc[2]),
      xor_wordp_u64(h[3], va[3], vc[3]),
      Blake2b512::u64_xor(h[4], Blake2b512::u64_xor(vb[0], vd[0])),
      Blake2b512::u64_xor(h[5], Blake2b512::u64_xor(vb[1], vd[1])),
      Blake2b512::u64_xor(h[6], Blake2b512::u64_xor(vb[2], vd[2])),
      Blake2b512::u64_xor(h[7], Blake2b512::u64_xor(vb[3], vd[3]))
    ]
  }

  -- Packed single-block 2-to-1 Merkle node compression (`128` bytes = `left || right`).
  -- Inlined so `MmcsMultiV7::mmcs_compress_p` calls `b2_compress_p` directly (zero wrapper rows).
  inline fn b2_compress_pair(init_h: Digest64, left: Digest64, right: Digest64) -> Digest64 {
    let blk: Block128P = [
      u64_to_wordp(left[0]), u64_to_wordp(left[1]), u64_to_wordp(left[2]), u64_to_wordp(left[3]),
      u64_to_wordp(left[4]), u64_to_wordp(left[5]), u64_to_wordp(left[6]), u64_to_wordp(left[7]),
      u64_to_wordp(right[0]), u64_to_wordp(right[1]), u64_to_wordp(right[2]), u64_to_wordp(right[3]),
      u64_to_wordp(right[4]), u64_to_wordp(right[5]), u64_to_wordp(right[6]), u64_to_wordp(right[7])
    ];
    b2_compress_p(init_h, blk, 128, 1)
  }

  -- Packed single-block 80-byte Protocol `v7` squeeze compression (`round || state || ctr`).
  fn b2_squeeze_block(sqz_init: Digest64, round_w: U64, state: Digest64, ctr_w: U64) -> Digest64 {
    let z = wordp_zero();
    let blk: Block128P = [
      u64_to_wordp(round_w),
      u64_to_wordp(state[0]), u64_to_wordp(state[1]), u64_to_wordp(state[2]), u64_to_wordp(state[3]),
      u64_to_wordp(state[4]), u64_to_wordp(state[5]), u64_to_wordp(state[6]), u64_to_wordp(state[7]),
      u64_to_wordp(ctr_w),
      z, z, z, z, z, z
    ];
    b2_compress_p(sqz_init, blk, 80, 1)
  }

  -- Single-block `128 B` `BLAKE2b-512` Merkle node compression (`MmcsV7::mmcs_compress` oracle gate).
  fn mmcs_compress(left: Digest64, right: Digest64, is_zk: Field) -> Digest64 {
    let init_h = match is_zk {
      0 => { TranscriptV7::init_v7_merkle_compress() },
      _ => { TranscriptV7::init_v7zk_merkle_compress() },
    };
    b2_compress_pair(init_h, left, right)
  }

  -- Transparent `F9 00` pair leaf hash (`y0[40] || y1[40]`, 80 bytes, single compression).
  fn leaf_hash_pair(y0: [U64; 5], y1: [U64; 5]) -> Digest64 {
    let z = wordp_zero();
    let blk: Block128P = [
      u64_to_wordp(y0[0]), u64_to_wordp(y0[1]), u64_to_wordp(y0[2]), u64_to_wordp(y0[3]), u64_to_wordp(y0[4]),
      u64_to_wordp(y1[0]), u64_to_wordp(y1[1]), u64_to_wordp(y1[2]), u64_to_wordp(y1[3]), u64_to_wordp(y1[4]),
      z, z, z, z, z, z
    ];
    b2_compress_p(TranscriptV7::init_v7_merkle_leaf(), blk, 80, 1)
  }

  -- ZK `F9 02` salted pair leaf hash (`y0[40] || y1[40] || salt[64]`, 144 bytes = 128 + 16).
  fn leaf_hash_pair_zk(y0: [U64; 5], y1: [U64; 5], salt: Digest64) -> Digest64 {
    let z = wordp_zero();
    let blk0: Block128P = [
      u64_to_wordp(y0[0]), u64_to_wordp(y0[1]), u64_to_wordp(y0[2]), u64_to_wordp(y0[3]), u64_to_wordp(y0[4]),
      u64_to_wordp(y1[0]), u64_to_wordp(y1[1]), u64_to_wordp(y1[2]), u64_to_wordp(y1[3]), u64_to_wordp(y1[4]),
      u64_to_wordp(salt[0]), u64_to_wordp(salt[1]), u64_to_wordp(salt[2]), u64_to_wordp(salt[3]), u64_to_wordp(salt[4]), u64_to_wordp(salt[5])
    ];
    let h1 = b2_compress_p(TranscriptV7::init_v7zk_merkle_leaf(), blk0, 128, 0);
    let blk1: Block128P = [
      u64_to_wordp(salt[6]), u64_to_wordp(salt[7]),
      z, z, z, z, z, z, z, z, z, z, z, z, z, z
    ];
    b2_compress_p(h1, blk1, 144, 1)
  }

  -- Step one level up a binary `BLAKE2b-512` Merkle path (`dir ∈ {0, 1}`).
  fn mmcs_step(curr: Digest64, sibling: Digest64, dir: Field, is_zk: Field) -> Digest64 {
    assert_eq!(dir * (dir - 1), 0);
    match dir {
      0 => { mmcs_compress(curr, sibling, is_zk) },
      _ => { mmcs_compress(sibling, curr, is_zk) },
    }
  }

  -- Assert two `Digest64` values are equal word-for-word.
  fn assert_digest64_eq(a: Digest64, b: Digest64) -> Field {
    assert_eq!(V7Primitives::digest64_eq(a, b), 1);
    1
  }
}
⟧

end MultiStark.V7
