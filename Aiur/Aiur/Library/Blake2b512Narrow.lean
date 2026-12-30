import Aiur.Library.Blake2b512
import Aiur.Library.U32.Goldilocks
import Aiur.Library.U64.Correctness
import Aiur.Generic.Runtime
import Aiur.Generic.SourceSemantics
import Mathlib.Tactic.Ring

/-! # Narrow-Tiling RFC 7693 `BLAKE2b-512` Library (`Aiur.Library.Blake2b512Narrow`)

Dedicated narrow-tiling copy of `Aiur.Library.Blake2b512` leaving `Blake2b512.lean`
100% untouched (so all existing pinned `aggregation-v7*` keys remain byte-identical).

Two targeted `inline` flag changes enable `Periodic.mixed_heap_sound` (`tiling_export2`
Option B mixed-compact mode) to extract `Blake2b512::g_fn` as a single dedicated wide
unit (`main_w ≈ 180 ≤ 512`, `32` `UInt8::pair_inputs` lookups) while narrow-tiling
`Blake2b512::compress` and the rest of the Protocol `v7` shrinker with zero
`blake2b_round` call/receive chunking overhead:
- `Blake2b512::g_fn` is **non-`inline`** (`fn g_fn`),
- `Blake2b512::blake2b_round` is **`inline`** (`inline fn blake2b_round`).

Every function body, parameter list, return type, and constant matches
`Aiur.Library.Blake2b512.declarations` bit-for-bit (`declarations_eq_reinline`),
preserving `Generic.SourceSemantics.EvalFn` identically (`evalFn_reinline_iff`),
and the Goldilocks carry-and-rotation constraints of `Blake2b512::g_fn` are formally
proved sound and complete against RFC 7693 Section 3.1 `blake2bG` (`g_fn_sound`,
`g_fn_complete`) under standard axioms only (`[propext, Classical.choice, Quot.sound]`).
-/
namespace Aiur.Library.Blake2b512Narrow
open Aiur

def dependencies : Modules.Program Nat :=
  Blake2b512.dependencies

def declarations : Modules.Program Nat := aiur_library% dependencies ⟦
module Blake2b512 {
  type U8 = UInt8::U8;
  type U64 = UInt64::U64;
  type Digest64 = [U64; 8];
  type Block128 = [U64; 16];
  type ByteStream = Bytes::Stream;

  inline fn lo32(w: U64) -> Field {
    UInt8::to_field(w[0]) + 256 * UInt8::to_field(w[1])
      + 65536 * UInt8::to_field(w[2]) + 16777216 * UInt8::to_field(w[3])
  }

  inline fn hi32(w: U64) -> Field {
    UInt8::to_field(w[4]) + 256 * UInt8::to_field(w[5])
      + 65536 * UInt8::to_field(w[6]) + 16777216 * UInt8::to_field(w[7])
  }

  inline fn u64_xor(a: U64, b: U64) -> U64 {
    [UInt8::xor(a[0], b[0]), UInt8::xor(a[1], b[1]),
     UInt8::xor(a[2], b[2]), UInt8::xor(a[3], b[3]),
     UInt8::xor(a[4], b[4]), UInt8::xor(a[5], b[5]),
     UInt8::xor(a[6], b[6]), UInt8::xor(a[7], b[7])]
  }

  -- Fused `a' = (a + b + x) mod 2^64`, `d' = rotr32(d ^ a')`.
  -- The `xor_check_right` lookups range-check all 8 hinted bytes of `a'`.
  inline fn add3_xor_rotr32(a: U64, b: U64, x: U64, d: U64) -> (U64, U64) {
    let raw = hint::<[Field; 8]>("u64.add3",
      ([UInt8::to_field(a[0]), UInt8::to_field(a[1]), UInt8::to_field(a[2]), UInt8::to_field(a[3]),
        UInt8::to_field(a[4]), UInt8::to_field(a[5]), UInt8::to_field(a[6]), UInt8::to_field(a[7])],
       [UInt8::to_field(b[0]), UInt8::to_field(b[1]), UInt8::to_field(b[2]), UInt8::to_field(b[3]),
        UInt8::to_field(b[4]), UInt8::to_field(b[5]), UInt8::to_field(b[6]), UInt8::to_field(b[7])],
       [UInt8::to_field(x[0]), UInt8::to_field(x[1]), UInt8::to_field(x[2]), UInt8::to_field(x[3]),
        UInt8::to_field(x[4]), UInt8::to_field(x[5]), UInt8::to_field(x[6]), UInt8::to_field(x[7])]));
    let (x0, r0) = UInt8::xor_check_right(d[0], raw[0]);
    let (x1, r1) = UInt8::xor_check_right(d[1], raw[1]);
    let (x2, r2) = UInt8::xor_check_right(d[2], raw[2]);
    let (x3, r3) = UInt8::xor_check_right(d[3], raw[3]);
    let (x4, r4) = UInt8::xor_check_right(d[4], raw[4]);
    let (x5, r5) = UInt8::xor_check_right(d[5], raw[5]);
    let (x6, r6) = UInt8::xor_check_right(d[6], raw[6]);
    let (x7, r7) = UInt8::xor_check_right(d[7], raw[7]);
    let res = [r0, r1, r2, r3, r4, r5, r6, r7];
    let c_lo = (lo32(a) + lo32(b) + lo32(x) - lo32(res)) / 4294967296;
    constrain_eq!(c_lo * (c_lo - 1) * (c_lo - 2), 0, "blake2b add3 c_lo");
    let c_hi = (hi32(a) + hi32(b) + hi32(x) + c_lo - hi32(res)) / 4294967296;
    constrain_eq!(c_hi * (c_hi - 1) * (c_hi - 2), 0, "blake2b add3 c_hi");
    (res, [x4, x5, x6, x7, x0, x1, x2, x3])
  }

  -- Fused `c' = (c + d) mod 2^64`, `b' = rotr24(b ^ c')`.
  inline fn add2_xor_rotr24(c: U64, d: U64, b: U64) -> (U64, U64) {
    let raw = hint::<[Field; 8]>("u64.add2",
      ([UInt8::to_field(c[0]), UInt8::to_field(c[1]), UInt8::to_field(c[2]), UInt8::to_field(c[3]),
        UInt8::to_field(c[4]), UInt8::to_field(c[5]), UInt8::to_field(c[6]), UInt8::to_field(c[7])],
       [UInt8::to_field(d[0]), UInt8::to_field(d[1]), UInt8::to_field(d[2]), UInt8::to_field(d[3]),
        UInt8::to_field(d[4]), UInt8::to_field(d[5]), UInt8::to_field(d[6]), UInt8::to_field(d[7])]));
    let (x0, r0) = UInt8::xor_check_right(b[0], raw[0]);
    let (x1, r1) = UInt8::xor_check_right(b[1], raw[1]);
    let (x2, r2) = UInt8::xor_check_right(b[2], raw[2]);
    let (x3, r3) = UInt8::xor_check_right(b[3], raw[3]);
    let (x4, r4) = UInt8::xor_check_right(b[4], raw[4]);
    let (x5, r5) = UInt8::xor_check_right(b[5], raw[5]);
    let (x6, r6) = UInt8::xor_check_right(b[6], raw[6]);
    let (x7, r7) = UInt8::xor_check_right(b[7], raw[7]);
    let res = [r0, r1, r2, r3, r4, r5, r6, r7];
    let c_lo = (lo32(c) + lo32(d) - lo32(res)) / 4294967296;
    constrain_eq!(c_lo * (c_lo - 1), 0, "blake2b add2 c_lo");
    let c_hi = (hi32(c) + hi32(d) + c_lo - hi32(res)) / 4294967296;
    constrain_eq!(c_hi * (c_hi - 1), 0, "blake2b add2 c_hi");
    (res, [x3, x4, x5, x6, x7, x0, x1, x2])
  }

  -- Fused `a' = (a + b + y) mod 2^64`, `d' = rotr16(d ^ a')`.
  inline fn add3_xor_rotr16(a: U64, b: U64, y: U64, d: U64) -> (U64, U64) {
    let raw = hint::<[Field; 8]>("u64.add3",
      ([UInt8::to_field(a[0]), UInt8::to_field(a[1]), UInt8::to_field(a[2]), UInt8::to_field(a[3]),
        UInt8::to_field(a[4]), UInt8::to_field(a[5]), UInt8::to_field(a[6]), UInt8::to_field(a[7])],
       [UInt8::to_field(b[0]), UInt8::to_field(b[1]), UInt8::to_field(b[2]), UInt8::to_field(b[3]),
        UInt8::to_field(b[4]), UInt8::to_field(b[5]), UInt8::to_field(b[6]), UInt8::to_field(b[7])],
       [UInt8::to_field(y[0]), UInt8::to_field(y[1]), UInt8::to_field(y[2]), UInt8::to_field(y[3]),
        UInt8::to_field(y[4]), UInt8::to_field(y[5]), UInt8::to_field(y[6]), UInt8::to_field(y[7])]));
    let (x0, r0) = UInt8::xor_check_right(d[0], raw[0]);
    let (x1, r1) = UInt8::xor_check_right(d[1], raw[1]);
    let (x2, r2) = UInt8::xor_check_right(d[2], raw[2]);
    let (x3, r3) = UInt8::xor_check_right(d[3], raw[3]);
    let (x4, r4) = UInt8::xor_check_right(d[4], raw[4]);
    let (x5, r5) = UInt8::xor_check_right(d[5], raw[5]);
    let (x6, r6) = UInt8::xor_check_right(d[6], raw[6]);
    let (x7, r7) = UInt8::xor_check_right(d[7], raw[7]);
    let res = [r0, r1, r2, r3, r4, r5, r6, r7];
    let c_lo = (lo32(a) + lo32(b) + lo32(y) - lo32(res)) / 4294967296;
    constrain_eq!(c_lo * (c_lo - 1) * (c_lo - 2), 0, "blake2b add3b c_lo");
    let c_hi = (hi32(a) + hi32(b) + hi32(y) + c_lo - hi32(res)) / 4294967296;
    constrain_eq!(c_hi * (c_hi - 1) * (c_hi - 2), 0, "blake2b add3b c_hi");
    (res, [x2, x3, x4, x5, x6, x7, x0, x1])
  }

  -- Fused `c' = (c + d) mod 2^64`, `b' = rotr63(b ^ c') = rotl1(b ^ c')`.
  inline fn add2_xor_rotr63(c: U64, d: U64, b: U64) -> (U64, U64) {
    let raw = hint::<[Field; 8]>("u64.add2",
      ([UInt8::to_field(c[0]), UInt8::to_field(c[1]), UInt8::to_field(c[2]), UInt8::to_field(c[3]),
        UInt8::to_field(c[4]), UInt8::to_field(c[5]), UInt8::to_field(c[6]), UInt8::to_field(c[7])],
       [UInt8::to_field(d[0]), UInt8::to_field(d[1]), UInt8::to_field(d[2]), UInt8::to_field(d[3]),
        UInt8::to_field(d[4]), UInt8::to_field(d[5]), UInt8::to_field(d[6]), UInt8::to_field(d[7])]));
    let (p0, r0) = UInt8::xor_split7_check_right(b[0], raw[0]);
    let (p1, r1) = UInt8::xor_split7_check_right(b[1], raw[1]);
    let (p2, r2) = UInt8::xor_split7_check_right(b[2], raw[2]);
    let (p3, r3) = UInt8::xor_split7_check_right(b[3], raw[3]);
    let (p4, r4) = UInt8::xor_split7_check_right(b[4], raw[4]);
    let (p5, r5) = UInt8::xor_split7_check_right(b[5], raw[5]);
    let (p6, r6) = UInt8::xor_split7_check_right(b[6], raw[6]);
    let (p7, r7) = UInt8::xor_split7_check_right(b[7], raw[7]);
    let res = [r0, r1, r2, r3, r4, r5, r6, r7];
    let c_lo = (lo32(c) + lo32(d) - lo32(res)) / 4294967296;
    constrain_eq!(c_lo * (c_lo - 1), 0, "blake2b add2b c_lo");
    let c_hi = (hi32(c) + hi32(d) + c_lo - hi32(res)) / 4294967296;
    constrain_eq!(c_hi * (c_hi - 1), 0, "blake2b add2b c_hi");
    let rot = [
      UInt8::join7(p7, p0), UInt8::join7(p0, p1), UInt8::join7(p1, p2), UInt8::join7(p2, p3),
      UInt8::join7(p3, p4), UInt8::join7(p4, p5), UInt8::join7(p5, p6), UInt8::join7(p6, p7)
    ];
    (res, rot)
  }

  -- Non-inline quarter-round mixing unit so `Periodic.mixed_heap_sound` (`tiling_export2`
  -- Option B) extracts `Blake2b512::g_fn` as a single dedicated wide unit (`32` lookups,
  -- `main_w ≈ 180 ≤ 512`), eliminating `673M` narrow XOR rows on `aggregation-v7-a`.
  fn g_fn(a: U64, b: U64, c: U64, d: U64, x: U64, y: U64) -> [U64; 4] {
    let (a, d) = add3_xor_rotr32(a, b, x, d);
    let (c, b) = add2_xor_rotr24(c, d, b);
    let (a, d) = add3_xor_rotr16(a, b, y, d);
    let (c, b) = add2_xor_rotr63(c, d, b);
    [a, b, c, d]
  }

  -- Inlined round helper so `compress` invokes `g_fn` directly 96 times with zero
  -- intermediate 384-field `blake2b_round` call/receive chunking overhead.
  inline fn blake2b_round(v: [U64; 16], m: [U64; 16]) -> [U64; 16] {
    let [v0, v4, v8, v12] = g_fn(v[0], v[4], v[8], v[12], m[0], m[1]);
    let [v1, v5, v9, v13] = g_fn(v[1], v[5], v[9], v[13], m[2], m[3]);
    let [v2, v6, v10, v14] = g_fn(v[2], v[6], v[10], v[14], m[4], m[5]);
    let [v3, v7, v11, v15] = g_fn(v[3], v[7], v[11], v[15], m[6], m[7]);
    let [v0, v5, v10, v15] = g_fn(v0, v5, v10, v15, m[8], m[9]);
    let [v1, v6, v11, v12] = g_fn(v1, v6, v11, v12, m[10], m[11]);
    let [v2, v7, v8, v13] = g_fn(v2, v7, v8, v13, m[12], m[13]);
    let [v3, v4, v9, v14] = g_fn(v3, v4, v9, v14, m[14], m[15]);
    [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]
  }

  inline fn iv() -> Digest64 {
    [
      [UInt8::BYTE_8, UInt8::BYTE_201, UInt8::BYTE_188, UInt8::BYTE_243, UInt8::BYTE_103, UInt8::BYTE_230, UInt8::BYTE_9, UInt8::BYTE_106],
      [UInt8::BYTE_59, UInt8::BYTE_167, UInt8::BYTE_202, UInt8::BYTE_132, UInt8::BYTE_133, UInt8::BYTE_174, UInt8::BYTE_103, UInt8::BYTE_187],
      [UInt8::BYTE_43, UInt8::BYTE_248, UInt8::BYTE_148, UInt8::BYTE_254, UInt8::BYTE_114, UInt8::BYTE_243, UInt8::BYTE_110, UInt8::BYTE_60],
      [UInt8::BYTE_241, UInt8::BYTE_54, UInt8::BYTE_29, UInt8::BYTE_95, UInt8::BYTE_58, UInt8::BYTE_245, UInt8::BYTE_79, UInt8::BYTE_165],
      [UInt8::BYTE_209, UInt8::BYTE_130, UInt8::BYTE_230, UInt8::BYTE_173, UInt8::BYTE_127, UInt8::BYTE_82, UInt8::BYTE_14, UInt8::BYTE_81],
      [UInt8::BYTE_31, UInt8::BYTE_108, UInt8::BYTE_62, UInt8::BYTE_43, UInt8::BYTE_140, UInt8::BYTE_104, UInt8::BYTE_5, UInt8::BYTE_155],
      [UInt8::BYTE_107, UInt8::BYTE_189, UInt8::BYTE_65, UInt8::BYTE_251, UInt8::BYTE_171, UInt8::BYTE_217, UInt8::BYTE_131, UInt8::BYTE_31],
      [UInt8::BYTE_121, UInt8::BYTE_33, UInt8::BYTE_126, UInt8::BYTE_19, UInt8::BYTE_25, UInt8::BYTE_205, UInt8::BYTE_224, UInt8::BYTE_91]
    ]
  }

  inline fn plain_init() -> Digest64 {
    [
      [UInt8::BYTE_72, UInt8::BYTE_201, UInt8::BYTE_189, UInt8::BYTE_242, UInt8::BYTE_103, UInt8::BYTE_230, UInt8::BYTE_9, UInt8::BYTE_106],
      [UInt8::BYTE_59, UInt8::BYTE_167, UInt8::BYTE_202, UInt8::BYTE_132, UInt8::BYTE_133, UInt8::BYTE_174, UInt8::BYTE_103, UInt8::BYTE_187],
      [UInt8::BYTE_43, UInt8::BYTE_248, UInt8::BYTE_148, UInt8::BYTE_254, UInt8::BYTE_114, UInt8::BYTE_243, UInt8::BYTE_110, UInt8::BYTE_60],
      [UInt8::BYTE_241, UInt8::BYTE_54, UInt8::BYTE_29, UInt8::BYTE_95, UInt8::BYTE_58, UInt8::BYTE_245, UInt8::BYTE_79, UInt8::BYTE_165],
      [UInt8::BYTE_209, UInt8::BYTE_130, UInt8::BYTE_230, UInt8::BYTE_173, UInt8::BYTE_127, UInt8::BYTE_82, UInt8::BYTE_14, UInt8::BYTE_81],
      [UInt8::BYTE_31, UInt8::BYTE_108, UInt8::BYTE_62, UInt8::BYTE_43, UInt8::BYTE_140, UInt8::BYTE_104, UInt8::BYTE_5, UInt8::BYTE_155],
      [UInt8::BYTE_107, UInt8::BYTE_189, UInt8::BYTE_65, UInt8::BYTE_251, UInt8::BYTE_171, UInt8::BYTE_217, UInt8::BYTE_131, UInt8::BYTE_31],
      [UInt8::BYTE_121, UInt8::BYTE_33, UInt8::BYTE_126, UInt8::BYTE_19, UInt8::BYTE_25, UInt8::BYTE_205, UInt8::BYTE_224, UInt8::BYTE_91]
    ]
  }

  inline fn v7_merkle_leaf_init() -> Digest64 {
    [
      [UInt8::BYTE_72, UInt8::BYTE_201, UInt8::BYTE_189, UInt8::BYTE_242, UInt8::BYTE_103, UInt8::BYTE_230, UInt8::BYTE_9, UInt8::BYTE_106],
      [UInt8::BYTE_59, UInt8::BYTE_167, UInt8::BYTE_202, UInt8::BYTE_132, UInt8::BYTE_133, UInt8::BYTE_174, UInt8::BYTE_103, UInt8::BYTE_187],
      [UInt8::BYTE_43, UInt8::BYTE_248, UInt8::BYTE_148, UInt8::BYTE_254, UInt8::BYTE_114, UInt8::BYTE_243, UInt8::BYTE_110, UInt8::BYTE_60],
      [UInt8::BYTE_241, UInt8::BYTE_54, UInt8::BYTE_29, UInt8::BYTE_95, UInt8::BYTE_58, UInt8::BYTE_245, UInt8::BYTE_79, UInt8::BYTE_165],
      [UInt8::BYTE_209, UInt8::BYTE_130, UInt8::BYTE_230, UInt8::BYTE_173, UInt8::BYTE_127, UInt8::BYTE_82, UInt8::BYTE_14, UInt8::BYTE_81],
      [UInt8::BYTE_31, UInt8::BYTE_108, UInt8::BYTE_62, UInt8::BYTE_43, UInt8::BYTE_140, UInt8::BYTE_104, UInt8::BYTE_5, UInt8::BYTE_155],
      [UInt8::BYTE_2, UInt8::BYTE_197, UInt8::BYTE_110, UInt8::BYTE_141, UInt8::BYTE_156, UInt8::BYTE_246, UInt8::BYTE_238, UInt8::BYTE_122],
      [UInt8::BYTE_11, UInt8::BYTE_74, UInt8::BYTE_18, UInt8::BYTE_118, UInt8::BYTE_54, UInt8::BYTE_161, UInt8::BYTE_134, UInt8::BYTE_91]
    ]
  }

  inline fn v7_merkle_compress_init() -> Digest64 {
    [
      [UInt8::BYTE_72, UInt8::BYTE_201, UInt8::BYTE_189, UInt8::BYTE_242, UInt8::BYTE_103, UInt8::BYTE_230, UInt8::BYTE_9, UInt8::BYTE_106],
      [UInt8::BYTE_59, UInt8::BYTE_167, UInt8::BYTE_202, UInt8::BYTE_132, UInt8::BYTE_133, UInt8::BYTE_174, UInt8::BYTE_103, UInt8::BYTE_187],
      [UInt8::BYTE_43, UInt8::BYTE_248, UInt8::BYTE_148, UInt8::BYTE_254, UInt8::BYTE_114, UInt8::BYTE_243, UInt8::BYTE_110, UInt8::BYTE_60],
      [UInt8::BYTE_241, UInt8::BYTE_54, UInt8::BYTE_29, UInt8::BYTE_95, UInt8::BYTE_58, UInt8::BYTE_245, UInt8::BYTE_79, UInt8::BYTE_165],
      [UInt8::BYTE_209, UInt8::BYTE_130, UInt8::BYTE_230, UInt8::BYTE_173, UInt8::BYTE_127, UInt8::BYTE_82, UInt8::BYTE_14, UInt8::BYTE_81],
      [UInt8::BYTE_31, UInt8::BYTE_108, UInt8::BYTE_62, UInt8::BYTE_43, UInt8::BYTE_140, UInt8::BYTE_104, UInt8::BYTE_5, UInt8::BYTE_155],
      [UInt8::BYTE_2, UInt8::BYTE_197, UInt8::BYTE_110, UInt8::BYTE_141, UInt8::BYTE_156, UInt8::BYTE_246, UInt8::BYTE_238, UInt8::BYTE_122],
      [UInt8::BYTE_11, UInt8::BYTE_74, UInt8::BYTE_18, UInt8::BYTE_118, UInt8::BYTE_54, UInt8::BYTE_163, UInt8::BYTE_132, UInt8::BYTE_91]
    ]
  }

  inline fn v7_fs_abs_bt_init() -> Digest64 {
    [
      [UInt8::BYTE_72, UInt8::BYTE_201, UInt8::BYTE_189, UInt8::BYTE_242, UInt8::BYTE_103, UInt8::BYTE_230, UInt8::BYTE_9, UInt8::BYTE_106],
      [UInt8::BYTE_59, UInt8::BYTE_167, UInt8::BYTE_202, UInt8::BYTE_132, UInt8::BYTE_133, UInt8::BYTE_174, UInt8::BYTE_103, UInt8::BYTE_187],
      [UInt8::BYTE_43, UInt8::BYTE_248, UInt8::BYTE_148, UInt8::BYTE_254, UInt8::BYTE_114, UInt8::BYTE_243, UInt8::BYTE_110, UInt8::BYTE_60],
      [UInt8::BYTE_241, UInt8::BYTE_54, UInt8::BYTE_29, UInt8::BYTE_95, UInt8::BYTE_58, UInt8::BYTE_245, UInt8::BYTE_79, UInt8::BYTE_165],
      [UInt8::BYTE_209, UInt8::BYTE_130, UInt8::BYTE_230, UInt8::BYTE_173, UInt8::BYTE_127, UInt8::BYTE_82, UInt8::BYTE_14, UInt8::BYTE_81],
      [UInt8::BYTE_31, UInt8::BYTE_108, UInt8::BYTE_62, UInt8::BYTE_43, UInt8::BYTE_140, UInt8::BYTE_104, UInt8::BYTE_5, UInt8::BYTE_155],
      [UInt8::BYTE_2, UInt8::BYTE_197, UInt8::BYTE_110, UInt8::BYTE_141, UInt8::BYTE_156, UInt8::BYTE_246, UInt8::BYTE_229, UInt8::BYTE_108],
      [UInt8::BYTE_86, UInt8::BYTE_64, UInt8::BYTE_28, UInt8::BYTE_96, UInt8::BYTE_54, UInt8::BYTE_175, UInt8::BYTE_148, UInt8::BYTE_91]
    ]
  }

  inline fn v7_fs_sqz_bt_init() -> Digest64 {
    [
      [UInt8::BYTE_72, UInt8::BYTE_201, UInt8::BYTE_189, UInt8::BYTE_242, UInt8::BYTE_103, UInt8::BYTE_230, UInt8::BYTE_9, UInt8::BYTE_106],
      [UInt8::BYTE_59, UInt8::BYTE_167, UInt8::BYTE_202, UInt8::BYTE_132, UInt8::BYTE_133, UInt8::BYTE_174, UInt8::BYTE_103, UInt8::BYTE_187],
      [UInt8::BYTE_43, UInt8::BYTE_248, UInt8::BYTE_148, UInt8::BYTE_254, UInt8::BYTE_114, UInt8::BYTE_243, UInt8::BYTE_110, UInt8::BYTE_60],
      [UInt8::BYTE_241, UInt8::BYTE_54, UInt8::BYTE_29, UInt8::BYTE_95, UInt8::BYTE_58, UInt8::BYTE_245, UInt8::BYTE_79, UInt8::BYTE_165],
      [UInt8::BYTE_209, UInt8::BYTE_130, UInt8::BYTE_230, UInt8::BYTE_173, UInt8::BYTE_127, UInt8::BYTE_82, UInt8::BYTE_14, UInt8::BYTE_81],
      [UInt8::BYTE_31, UInt8::BYTE_108, UInt8::BYTE_62, UInt8::BYTE_43, UInt8::BYTE_140, UInt8::BYTE_104, UInt8::BYTE_5, UInt8::BYTE_155],
      [UInt8::BYTE_2, UInt8::BYTE_197, UInt8::BYTE_110, UInt8::BYTE_141, UInt8::BYTE_156, UInt8::BYTE_246, UInt8::BYTE_229, UInt8::BYTE_108],
      [UInt8::BYTE_86, UInt8::BYTE_82, UInt8::BYTE_15, UInt8::BYTE_105, UInt8::BYTE_54, UInt8::BYTE_175, UInt8::BYTE_148, UInt8::BYTE_91]
    ]
  }

  -- Full RFC 7693 Section 3.2 `BLAKE2b` compression function `F(h, m, t_lo, t_hi, is_last)`.
  fn compress(h: Digest64, m: Block128, t_lo: U64, t_hi: U64, is_last: Field) -> Digest64 {
    let iv_w = iv();
    let v12 = u64_xor(iv_w[4], t_lo);
    let v13 = u64_xor(iv_w[5], t_hi);
    let f0 = match is_last {
      0 => { UInt64::ZERO },
      _ => { UInt64::MAX },
    };
    let v14 = u64_xor(iv_w[6], f0);
    let v: [U64; 16] = [
      h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7],
      iv_w[0], iv_w[1], iv_w[2], iv_w[3], v12, v13, v14, iv_w[7]
    ];
    -- Round 0: [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
    let v = blake2b_round(v, m);
    -- Round 1: [14,10,4,8,9,15,13,6,1,12,0,2,11,7,5,3]
    let v = blake2b_round(v, [m[14], m[10], m[4], m[8], m[9], m[15], m[13], m[6], m[1], m[12], m[0], m[2], m[11], m[7], m[5], m[3]]);
    -- Round 2: [11,8,12,0,5,2,15,13,10,14,3,6,7,1,9,4]
    let v = blake2b_round(v, [m[11], m[8], m[12], m[0], m[5], m[2], m[15], m[13], m[10], m[14], m[3], m[6], m[7], m[1], m[9], m[4]]);
    -- Round 3: [7,9,3,1,13,12,11,14,2,6,5,10,4,0,15,8]
    let v = blake2b_round(v, [m[7], m[9], m[3], m[1], m[13], m[12], m[11], m[14], m[2], m[6], m[5], m[10], m[4], m[0], m[15], m[8]]);
    -- Round 4: [9,0,5,7,2,4,10,15,14,1,11,12,6,8,3,13]
    let v = blake2b_round(v, [m[9], m[0], m[5], m[7], m[2], m[4], m[10], m[15], m[14], m[1], m[11], m[12], m[6], m[8], m[3], m[13]]);
    -- Round 5: [2,12,6,10,0,11,8,3,4,13,7,5,15,14,1,9]
    let v = blake2b_round(v, [m[2], m[12], m[6], m[10], m[0], m[11], m[8], m[3], m[4], m[13], m[7], m[5], m[15], m[14], m[1], m[9]]);
    -- Round 6: [12,5,1,15,14,13,4,10,0,7,6,3,9,2,8,11]
    let v = blake2b_round(v, [m[12], m[5], m[1], m[15], m[14], m[13], m[4], m[10], m[0], m[7], m[6], m[3], m[9], m[2], m[8], m[11]]);
    -- Round 7: [13,11,7,14,12,1,3,9,5,0,15,4,8,6,2,10]
    let v = blake2b_round(v, [m[13], m[11], m[7], m[14], m[12], m[1], m[3], m[9], m[5], m[0], m[15], m[4], m[8], m[6], m[2], m[10]]);
    -- Round 8: [6,15,14,9,11,3,0,8,12,2,13,7,1,4,10,5]
    let v = blake2b_round(v, [m[6], m[15], m[14], m[9], m[11], m[3], m[0], m[8], m[12], m[2], m[13], m[7], m[1], m[4], m[10], m[5]]);
    -- Round 9: [10,2,8,4,7,6,1,5,15,11,9,14,3,12,13,0]
    let v = blake2b_round(v, [m[10], m[2], m[8], m[4], m[7], m[6], m[1], m[5], m[15], m[11], m[9], m[14], m[3], m[12], m[13], m[0]]);
    -- Round 10 = Round 0
    let v = blake2b_round(v, m);
    -- Round 11 = Round 1
    let v = blake2b_round(v, [m[14], m[10], m[4], m[8], m[9], m[15], m[13], m[6], m[1], m[12], m[0], m[2], m[11], m[7], m[5], m[3]]);
    [
      u64_xor(h[0], u64_xor(v[0], v[8])),
      u64_xor(h[1], u64_xor(v[1], v[9])),
      u64_xor(h[2], u64_xor(v[2], v[10])),
      u64_xor(h[3], u64_xor(v[3], v[11])),
      u64_xor(h[4], u64_xor(v[4], v[12])),
      u64_xor(h[5], u64_xor(v[5], v[13])),
      u64_xor(h[6], u64_xor(v[6], v[14])),
      u64_xor(h[7], u64_xor(v[7], v[15]))
    ]
  }

  -- Single-block 2-to-1 Merkle node compression (`128` bytes = `left || right`,
  -- `t_lo = 128`, `t_hi = 0`, `is_last = 1`).
  fn compress_pair(init_h: Digest64, left: Digest64, right: Digest64) -> Digest64 {
    let block: Block128 = [
      left[0], left[1], left[2], left[3], left[4], left[5], left[6], left[7],
      right[0], right[1], right[2], right[3], right[4], right[5], right[6], right[7]
    ];
    let t128: U64 = [UInt8::BYTE_128, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                     UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
    compress(init_h, block, t128, UInt64::ZERO, 1)
  }

  -- Single-block `BLAKE2b-512` compression of an 80-byte Protocol `v7` squeeze
  -- input (`round_u64 || state[0..7] || ctr_u64`, zero-padded to 128 bytes,
  -- `t_lo = 80`, `t_hi = 0`, `is_last = 1`).
  fn v7_squeeze_block(sqz_init: Digest64, round_w: U64, state: Digest64, ctr_w: U64) -> Digest64 {
    let block: Block128 = [
      round_w,
      state[0], state[1], state[2], state[3], state[4], state[5], state[6], state[7],
      ctr_w,
      UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO, UInt64::ZERO
    ];
    let t80: U64 = [UInt8::BYTE_80, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                    UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
    compress(sqz_init, block, t80, UInt64::ZERO, 1)
  }

  -- Canonical Goldilocks check `word < p` where `p = 2^64 - 2^32 + 1 = 0xFFFFFFFF00000001`.
  fn gl_is_canonical(w: U64) -> Field {
    let hi = hi32(w);
    let lo = lo32(w);
    let hi_is_max = Fields::is_zero(hi - 4294967295);
    let lo_nonzero = 1 - Fields::is_zero(lo);
    1 - (hi_is_max * lo_nonzero)
  }

  -- Increment a 64-bit little-endian counter by `1` (wrapping mod 2^64).
  fn u64_inc(a: U64) -> U64 {
    let (res, _) = add2_xor_rotr24(a, UInt64::ONE, UInt64::ZERO);
    res
  }

  -- Constrained `< p` rejection-sampling check for a single canonical Goldilocks word.
  fn v7_assert_canonical_word(w: U64) -> Field {
    let ok = gl_is_canonical(w);
    constrain_eq!(ok, 1, "v7 squeeze word must be canonical (< Goldilocks p)");
    ok
  }

  -- Hash a single block of `len <= 128` bytes given as `Block128` (zero-padded)
  -- and byte length `len_byte` (`0..128`).
  fn hash_single_block(init_h: Digest64, block: Block128, len_byte: U8) -> Digest64 {
    let t_lo: U64 = [len_byte, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0,
                     UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
    compress(init_h, block, t_lo, UInt64::ZERO, 1)
  }
}
⟧

def templates : Modules.Program Nat :=
  dependencies.append declarations

def source : Modules.Program Nat :=
  U8.source.append U64.declarations |>.append List.declarations |>.append Field.declarations
    |>.append Bytes.declarations |>.append declarations

namespace Goldilocks

theorem u64_compatible : U64.Compatible U32.Goldilocks.F :=
  U64.compatible_of_charP U32.Goldilocks.F U32.Goldilocks.modulus (by decide)

def program : Modules.Program U32.Goldilocks.F :=
  (U8.source.toField U32.Goldilocks.F).append (U64.specialize U32.Goldilocks.F u64_compatible)
    |>.append (List.declarations.toField U32.Goldilocks.F)
    |>.append (Field.declarations.toField U32.Goldilocks.F)
    |>.append (Bytes.declarations.toField U32.Goldilocks.F)
    |>.append (Blake2b512Narrow.declarations.toField U32.Goldilocks.F)

end Goldilocks

/-! ## 1. Exact AST & Source-Semantics Equivalence (`Blake2b512Narrow` ↔ `Blake2b512`) -/

/-- Pure `isInline`-flag transformation converting `Blake2b512` to `Blake2b512Narrow`:
makes `g_fn` non-`inline` (dedicated wide unit) and `blake2b_round` `inline`, leaving
every function body, parameter list, return type, constant, and module member untouched. -/
def reinlineFn {α : Type} (f : Generic.Function α) : Generic.Function α :=
  if f.name == "g_fn" then { f with isInline := false }
  else if f.name == "blake2b_round" then { f with isInline := true }
  else f

def reinlineGeneric {α : Type} (p : Generic.Program α) : Generic.Program α :=
  { p with functions := p.functions.map reinlineFn }

def reinlineModules {α : Type} (p : Modules.Program α) : Modules.Program α :=
  { p with
    modules := p.modules.map fun m =>
      if m.name == "Blake2b512" then
        { m with
          body := match m.body with
            | .definitions d => .definitions { d with program := reinlineGeneric d.program }
            | .alias target => .alias target }
      else m }

/-- `Blake2b512Narrow.declarations` is definitionally identical to `Blake2b512.declarations`
up to toggling `isInline` on `g_fn` (`false`) and `blake2b_round` (`true`). -/
theorem declarations_eq_reinline :
    declarations = reinlineModules Blake2b512.declarations := rfl

theorem reinlineFn_map {α β : Type} (h : α → β) (f : Generic.Function α) :
    { reinlineFn f with body := (reinlineFn f).body.map h } =
      reinlineFn { f with body := f.body.map h } := by
  unfold reinlineFn
  split_ifs <;> rfl

theorem declarations_toField_eq_reinline (F : Type) [NatCast F] :
    declarations.toField F = reinlineModules (Blake2b512.declarations.toField F) := by
  rw [declarations_eq_reinline]
  rfl

/-- `Blake2b512::g_fn` is explicitly non-`inline` in `Blake2b512Narrow.declarations`. -/
theorem g_fn_not_inline :
    ∃ f, (declarations.findModule? "Blake2b512" >>= fun m =>
      match m.body with
      | .definitions d => d.program.findFunction? "g_fn"
      | .alias _ => none) = some f ∧ f.isInline = false :=
  ⟨_, rfl, rfl⟩

/-- `Blake2b512::blake2b_round` is explicitly `inline` in `Blake2b512Narrow.declarations`. -/
theorem blake2b_round_is_inline :
    ∃ f, (declarations.findModule? "Blake2b512" >>= fun m =>
      match m.body with
      | .definitions d => d.program.findFunction? "blake2b_round"
      | .alias _ => none) = some f ∧ f.isInline = true :=
  ⟨_, rfl, rfl⟩

/-- Relation expressing that two `Generic.Function`s agree on everything observed by
`Generic.SourceSemantics` (everything except `isInline`). -/
def SameSourceFn {α : Type} (f g : Generic.Function α) : Prop :=
  f.name = g.name ∧ f.typeParams = g.typeParams ∧ f.params = g.params ∧
    f.result = g.result ∧ f.body = g.body

theorem sameSourceFn_reinline {α : Type} (f : Generic.Function α) :
    SameSourceFn (reinlineFn f) f := by
  unfold reinlineFn SameSourceFn
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Relation expressing that two `Generic.Program`s agree on all source-level declarations
(types, tables, maps, consts, and function bodies), differing at most in `isInline` flags. -/
def SameSourceProgram {α : Type} (p q : Generic.Program α) : Prop :=
  List.Forall₂ SameSourceFn p.functions q.functions ∧
    p.enums = q.enums ∧ p.structs = q.structs ∧ p.tables = q.tables ∧
    p.maps = q.maps ∧ p.aliases = q.aliases ∧ p.consts = q.consts

theorem sameSourceProgram_reinlineGeneric {α : Type} (p : Generic.Program α) :
    SameSourceProgram (reinlineGeneric p) p := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [reinlineGeneric]
  induction p.functions with
  | nil => exact .nil
  | cons f fs ih => exact .cons (sameSourceFn_reinline f) ih

private theorem findFunction?_sameSourceFn {α : Type} {fs gs : List (Generic.Function α)}
    (h : List.Forall₂ SameSourceFn fs gs) (name : String) :
    match fs.find? (·.name == name), gs.find? (·.name == name) with
    | none, none => True
    | some f, some g => SameSourceFn f g
    | _, _ => False := by
  induction h with
  | nil => trivial
  | cons hfg _ ih =>
      rcases hfg with ⟨hn, htp, hp, hr, hb⟩
      simp only [List.find?, hn]
      cases (_ == name) with
      | true => exact ⟨hn, htp, hp, hr, hb⟩
      | false => exact ih

theorem sourceFunction?_eq_of_sameSource {F : Type} {p q : Generic.Program F}
    (h : SameSourceProgram p q) (name : String) :
    p.sourceFunction? name = q.sourceFunction? name := by
  unfold Generic.Program.sourceFunction? Generic.Program.findFunction?
  cases hkey : (Generic.Instance.ofSymbol name).toOption with
  | none => rfl
  | some key =>
      have hf := findFunction?_sameSourceFn h.1 key.name
      cases hp : p.functions.find? (·.name == key.name) <;>
        cases hq : q.functions.find? (·.name == key.name)
      · simp [hp, hq]
      · simp [hp, hq] at hf
      · simp [hp, hq] at hf
      · simp only [hp, hq] at hf
        rcases hf with ⟨_, htp, hparams, _, hbody⟩
        simp [hp, hq, htp, hparams, hbody]

/-- Re-inlining a program's functions preserves `Generic.Program.sourceFunction?` pointwise. -/
theorem sourceFunction?_reinlineGeneric {F : Type} (p : Generic.Program F) (name : String) :
    (reinlineGeneric p).sourceFunction? name = p.sourceFunction? name :=
  sourceFunction?_eq_of_sameSource (sameSourceProgram_reinlineGeneric p) name

/-- Re-inlining a checked `Generic.Source F`'s function map leaves `Source.world` unchanged. -/
theorem sourceWorld_reinlineGeneric_eq {F : Type} [DecidableEq F] (s : Generic.Source F) :
    Generic.sourceWorld s (reinlineGeneric s.program).sourceFunction? = s.world := by
  unfold Generic.Source.world Generic.sourceWorld
  have hfn : (reinlineGeneric s.program).sourceFunction? = s.program.sourceFunction? :=
    funext (sourceFunction?_reinlineGeneric s.program)
  rw [hfn]

/-- Any two checked `Generic.Source F` programs differing only in `isInline` flags (and agreeing
on static tables and constant elaboration) induce the exact same `SourceSemantics.World F`
and therefore evaluate every function identically (`SourceSemantics.EvalFn`). -/
theorem sourceWorld_eq_of_sameSource {F : Type} [DecidableEq F] {s1 s2 : Generic.Source F}
    (hp : SameSourceProgram s1.program s2.program) (ht : s1.tables = s2.tables)
    (hc : ∀ n t, Generic.elaborateConst s1.program n t = Generic.elaborateConst s2.program n t) :
    s1.world = s2.world := by
  have hres : Generic.resolveEnum s1.program = Generic.resolveEnum s2.program := by
    funext k
    simp only [Generic.resolveEnum, Generic.Program.findEnum?, Generic.Program.nominals,
      hp.2.1, hp.2.2.1]
  have henum : s1.program.enum? = s2.program.enum? := by
    funext n
    simp only [Generic.Program.enum?, hres]
  have hfn : s1.program.sourceFunction? = s2.program.sourceFunction? :=
    funext (sourceFunction?_eq_of_sameSource hp)
  unfold Generic.Source.world Generic.sourceWorld
  congr 1
  · funext name args
    rw [hfn, henum, ht]
  · funext t v
    rw [henum]
  · funext n t
    rw [hc]
  · exact congrArg (·.length + 1) hp.2.2.2.2.2.2

theorem evalFn_iff_of_sameSource {F : Type} [Field F] [DecidableEq F] {s1 s2 : Generic.Source F}
    (hp : SameSourceProgram s1.program s2.program) (ht : s1.tables = s2.tables)
    (hc : ∀ n t, Generic.elaborateConst s1.program n t = Generic.elaborateConst s2.program n t)
    (name : String) (args : List (SourceValue F)) (before : Heap F)
    (result : SourceValue F) (after : Heap F) :
    Generic.SourceSemantics.EvalFn s1.world name args before result after ↔
      Generic.SourceSemantics.EvalFn s2.world name args before result after := by
  rw [sourceWorld_eq_of_sameSource hp ht hc]

/-! ## 2. Exact RFC 7693 `BLAKE2b` `G`-Function Soundness & Completeness over Goldilocks -/

section Soundness

abbrev GF := U32.Goldilocks.F

/-- Eight little-endian bytes representing a `UInt64` word in `Blake2b512`. -/
structure Word8 where
  b0 : UInt8
  b1 : UInt8
  b2 : UInt8
  b3 : UInt8
  b4 : UInt8
  b5 : UInt8
  b6 : UInt8
  b7 : UInt8
  deriving DecidableEq, Repr

def Word8.lo32Nat (w : Word8) : Nat :=
  w.b0.toNat + 256 * w.b1.toNat + 65536 * w.b2.toNat + 16777216 * w.b3.toNat

def Word8.hi32Nat (w : Word8) : Nat :=
  w.b4.toNat + 256 * w.b5.toNat + 65536 * w.b6.toNat + 16777216 * w.b7.toNat

def Word8.toNat (w : Word8) : Nat :=
  w.lo32Nat + 4294967296 * w.hi32Nat

def Word8.toUInt64 (w : Word8) : UInt64 :=
  UInt64.ofNat w.toNat

def Word8.ofUInt64 (x : UInt64) : Word8 :=
  let n := x.toNat
  { b0 := UInt8.ofNat (n % 256)
    b1 := UInt8.ofNat ((n / 256) % 256)
    b2 := UInt8.ofNat ((n / 65536) % 256)
    b3 := UInt8.ofNat ((n / 16777216) % 256)
    b4 := UInt8.ofNat ((n / 4294967296) % 256)
    b5 := UInt8.ofNat ((n / 1099511627776) % 256)
    b6 := UInt8.ofNat ((n / 281474976710656) % 256)
    b7 := UInt8.ofNat ((n / 72057594037927936) % 256) }

def Word8.lo32Field (w : Word8) : GF :=
  (w.b0.toNat : GF) + 256 * (w.b1.toNat : GF)
    + 65536 * (w.b2.toNat : GF) + 16777216 * (w.b3.toNat : GF)

def Word8.hi32Field (w : Word8) : GF :=
  (w.b4.toNat : GF) + 256 * (w.b5.toNat : GF)
    + 65536 * (w.b6.toNat : GF) + 16777216 * (w.b7.toNat : GF)

def Word8.xor (a b : Word8) : Word8 :=
  { b0 := a.b0 ^^^ b.b0, b1 := a.b1 ^^^ b.b1, b2 := a.b2 ^^^ b.b2, b3 := a.b3 ^^^ b.b3
    b4 := a.b4 ^^^ b.b4, b5 := a.b5 ^^^ b.b5, b6 := a.b6 ^^^ b.b6, b7 := a.b7 ^^^ b.b7 }

/-- RFC 7693 Section 3.1 right rotation on 64-bit unsigned words. -/
def rotr64 (x : UInt64) (r : UInt64) : UInt64 :=
  (x >>> r) ||| (x <<< (64 - r))

/-- RFC 7693 Section 3.1 `BLAKE2b` mixing function `G(a, b, c, d, x, y)`. -/
def blake2bG (a b c d x y : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let a1 := a + b + x
  let d1 := rotr64 (d ^^^ a1) 32
  let c1 := c + d1
  let b1 := rotr64 (b ^^^ c1) 24
  let a2 := a1 + b1 + y
  let d2 := rotr64 (d1 ^^^ a2) 16
  let c2 := c1 + d2
  let b2 := rotr64 (b1 ^^^ c2) 63
  (a2, b2, c2, d2)

theorem Word8.lo32Nat_lt (w : Word8) : w.lo32Nat < 4294967296 := by
  unfold lo32Nat
  have := w.b0.toNat_lt; have := w.b1.toNat_lt; have := w.b2.toNat_lt; have := w.b3.toNat_lt
  omega

theorem Word8.hi32Nat_lt (w : Word8) : w.hi32Nat < 4294967296 := by
  unfold hi32Nat
  have := w.b4.toNat_lt; have := w.b5.toNat_lt; have := w.b6.toNat_lt; have := w.b7.toNat_lt
  omega

theorem Word8.toNat_lt (w : Word8) : w.toNat < 18446744073709551616 := by
  unfold toNat
  have := w.lo32Nat_lt; have := w.hi32Nat_lt
  omega

theorem Word8.toUInt64_toNat (w : Word8) : w.toUInt64.toNat = w.toNat := by
  unfold toUInt64
  simpa using Nat.mod_eq_of_lt w.toNat_lt

theorem Word8.lo32Field_eq_cast (w : Word8) : w.lo32Field = (w.lo32Nat : GF) := by
  unfold lo32Field lo32Nat
  push_cast
  ring

theorem Word8.hi32Field_eq_cast (w : Word8) : w.hi32Field = (w.hi32Nat : GF) := by
  unfold hi32Field hi32Nat
  push_cast
  ring

theorem Word8.toUInt64_ofUInt64 (x : UInt64) : (Word8.ofUInt64 x).toUInt64 = x := by
  apply UInt64.ext
  rw [Word8.toUInt64_toNat]
  unfold Word8.toNat Word8.lo32Nat Word8.hi32Nat Word8.ofUInt64
  have hx := x.toNat_lt
  simp only [UInt8.toNat_ofNat']
  omega

private theorem pow32_ne_zero : ((4294967296 : Nat) : GF) ≠ 0 := by
  intro h
  have h0 : ((4294967296 : Nat) : GF) = ((0 : Nat) : GF) := by simpa using h
  have heq : 4294967296 = 0 :=
    CharP.natCast_injOn_Iio GF U32.Goldilocks.modulus
      (by norm_num [U32.Goldilocks.modulus])
      (by norm_num [U32.Goldilocks.modulus]) h0
  omega

private theorem natCast_gf_inj {a b : Nat}
    (ha : a < U32.Goldilocks.modulus) (hb : b < U32.Goldilocks.modulus)
    (heq : (a : GF) = (b : GF)) : a = b :=
  CharP.natCast_injOn_Iio GF U32.Goldilocks.modulus ha hb heq

private theorem mul_three_eq_zero {c : GF} (h : c * (c - 1) * (c - 2) = 0) :
    ∃ k : Nat, k ≤ 2 ∧ c = (k : GF) := by
  rcases mul_eq_zero.mp h with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact ⟨0, by omega, by simpa using h1⟩
    · exact ⟨1, by omega, by simpa [sub_eq_zero] using h2⟩
  · exact ⟨2, by omega, by simpa [sub_eq_zero] using h3⟩

private theorem mul_two_eq_zero {c : GF} (h : c * (c - 1) = 0) :
    ∃ k : Nat, k ≤ 1 ∧ c = (k : GF) := by
  rcases mul_eq_zero.mp h with h1 | h2
  · exact ⟨0, by omega, by simpa using h1⟩
  · exact ⟨1, by omega, by simpa [sub_eq_zero] using h2⟩

/-- Soundness of the Goldilocks two-limb `add3` carry constraints in `Blake2b512::g_fn`:
any byte-range-checked result `res` satisfying the degree-3 `c_lo` and `c_hi` constraints
equals `a + b + x` modulo `2^64`. -/
theorem goldilocks_add3_sound (a b x res : Word8)
    (h_lo : let c_lo := (a.lo32Field + b.lo32Field + x.lo32Field - res.lo32Field) / (4294967296 : GF)
            c_lo * (c_lo - 1) * (c_lo - 2) = 0)
    (h_hi : let c_lo := (a.lo32Field + b.lo32Field + x.lo32Field - res.lo32Field) / (4294967296 : GF)
            let c_hi := (a.hi32Field + b.hi32Field + x.hi32Field + c_lo - res.hi32Field) / (4294967296 : GF)
            c_hi * (c_hi - 1) * (c_hi - 2) = 0) :
    res.toUInt64 = a.toUInt64 + b.toUInt64 + x.toUInt64 := by
  set c_lo := (a.lo32Field + b.lo32Field + x.lo32Field - res.lo32Field) / (4294967296 : GF)
  set c_hi := (a.hi32Field + b.hi32Field + x.hi32Field + c_lo - res.hi32Field) / (4294967296 : GF)
  obtain ⟨k_lo, hk_lo, hc_lo⟩ := mul_three_eq_zero h_lo
  obtain ⟨k_hi, hk_hi, hc_hi⟩ := mul_three_eq_zero h_hi
  have h429 : (4294967296 : GF) ≠ 0 := by simpa using pow32_ne_zero
  have hlo_f : a.lo32Field + b.lo32Field + x.lo32Field =
      res.lo32Field + (4294967296 : GF) * (k_lo : GF) := by
    have hmul : c_lo * (4294967296 : GF) =
        a.lo32Field + b.lo32Field + x.lo32Field - res.lo32Field := div_mul_cancel₀ _ h429
    rw [hc_lo] at hmul
    linear_combination -hmul
  have hlo_cast : ((a.lo32Nat + b.lo32Nat + x.lo32Nat : Nat) : GF) =
      ((res.lo32Nat + 4294967296 * k_lo : Nat) : GF) := by
    push_cast
    rw [← a.lo32Field_eq_cast, ← b.lo32Field_eq_cast, ← x.lo32Field_eq_cast, ← res.lo32Field_eq_cast]
    exact hlo_f
  have hlo_nat : a.lo32Nat + b.lo32Nat + x.lo32Nat = res.lo32Nat + 4294967296 * k_lo := by
    apply natCast_gf_inj _ _ hlo_cast
    · have := a.lo32Nat_lt; have := b.lo32Nat_lt; have := x.lo32Nat_lt
      unfold U32.Goldilocks.modulus; omega
    · have := res.lo32Nat_lt
      unfold U32.Goldilocks.modulus; omega
  have hhi_f : a.hi32Field + b.hi32Field + x.hi32Field + (k_lo : GF) =
      res.hi32Field + (4294967296 : GF) * (k_hi : GF) := by
    have hmul : c_hi * (4294967296 : GF) =
        a.hi32Field + b.hi32Field + x.hi32Field + c_lo - res.hi32Field := div_mul_cancel₀ _ h429
    have hc_hi' : c_hi = (k_hi : GF) := hc_hi
    rw [hc_hi', hc_lo] at hmul
    linear_combination -hmul
  have hhi_cast : ((a.hi32Nat + b.hi32Nat + x.hi32Nat + k_lo : Nat) : GF) =
      ((res.hi32Nat + 4294967296 * k_hi : Nat) : GF) := by
    push_cast
    rw [← a.hi32Field_eq_cast, ← b.hi32Field_eq_cast, ← x.hi32Field_eq_cast, ← res.hi32Field_eq_cast]
    exact hhi_f
  have hhi_nat : a.hi32Nat + b.hi32Nat + x.hi32Nat + k_lo = res.hi32Nat + 4294967296 * k_hi := by
    apply natCast_gf_inj _ _ hhi_cast
    · have := a.hi32Nat_lt; have := b.hi32Nat_lt; have := x.hi32Nat_lt
      unfold U32.Goldilocks.modulus; omega
    · have := res.hi32Nat_lt
      unfold U32.Goldilocks.modulus; omega
  apply UInt64.ext
  rw [Word8.toUInt64_toNat, UInt64.toNat_add, UInt64.toNat_add,
      Word8.toUInt64_toNat, Word8.toUInt64_toNat, Word8.toUInt64_toNat]
  have hsum : a.toNat + b.toNat + x.toNat = res.toNat + 18446744073709551616 * k_hi := by
    unfold Word8.toNat
    omega
  have hmod : (a.toNat + b.toNat + x.toNat) % 18446744073709551616 = res.toNat := by
    rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt res.toNat_lt]
  have hmod2 : ((a.toNat + b.toNat) % 18446744073709551616 + x.toNat) % 18446744073709551616 =
      (a.toNat + b.toNat + x.toNat) % 18446744073709551616 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  simpa only [UInt64.size] using hmod2.trans hmod |>.symm

/-- Soundness of the Goldilocks two-limb `add2` carry constraints in `Blake2b512::g_fn`:
any byte-range-checked result `res` satisfying the degree-2 `c_lo` and `c_hi` constraints
equals `c + d` modulo `2^64`. -/
theorem goldilocks_add2_sound (c d res : Word8)
    (h_lo : let c_lo := (c.lo32Field + d.lo32Field - res.lo32Field) / (4294967296 : GF)
            c_lo * (c_lo - 1) = 0)
    (h_hi : let c_lo := (c.lo32Field + d.lo32Field - res.lo32Field) / (4294967296 : GF)
            let c_hi := (c.hi32Field + d.hi32Field + c_lo - res.hi32Field) / (4294967296 : GF)
            c_hi * (c_hi - 1) = 0) :
    res.toUInt64 = c.toUInt64 + d.toUInt64 := by
  set c_lo := (c.lo32Field + d.lo32Field - res.lo32Field) / (4294967296 : GF)
  set c_hi := (c.hi32Field + d.hi32Field + c_lo - res.hi32Field) / (4294967296 : GF)
  obtain ⟨k_lo, hk_lo, hc_lo⟩ := mul_two_eq_zero h_lo
  obtain ⟨k_hi, hk_hi, hc_hi⟩ := mul_two_eq_zero h_hi
  have h429 : (4294967296 : GF) ≠ 0 := by simpa using pow32_ne_zero
  have hlo_f : c.lo32Field + d.lo32Field = res.lo32Field + (4294967296 : GF) * (k_lo : GF) := by
    have hmul : c_lo * (4294967296 : GF) = c.lo32Field + d.lo32Field - res.lo32Field :=
      div_mul_cancel₀ _ h429
    rw [hc_lo] at hmul
    linear_combination -hmul
  have hlo_cast : ((c.lo32Nat + d.lo32Nat : Nat) : GF) =
      ((res.lo32Nat + 4294967296 * k_lo : Nat) : GF) := by
    push_cast
    rw [← c.lo32Field_eq_cast, ← d.lo32Field_eq_cast, ← res.lo32Field_eq_cast]
    exact hlo_f
  have hlo_nat : c.lo32Nat + d.lo32Nat = res.lo32Nat + 4294967296 * k_lo := by
    apply natCast_gf_inj _ _ hlo_cast
    · have := c.lo32Nat_lt; have := d.lo32Nat_lt
      unfold U32.Goldilocks.modulus; omega
    · have := res.lo32Nat_lt
      unfold U32.Goldilocks.modulus; omega
  have hhi_f : c.hi32Field + d.hi32Field + (k_lo : GF) =
      res.hi32Field + (4294967296 : GF) * (k_hi : GF) := by
    have hmul : c_hi * (4294967296 : GF) =
        c.hi32Field + d.hi32Field + c_lo - res.hi32Field := div_mul_cancel₀ _ h429
    have hc_hi' : c_hi = (k_hi : GF) := hc_hi
    rw [hc_hi', hc_lo] at hmul
    linear_combination -hmul
  have hhi_cast : ((c.hi32Nat + d.hi32Nat + k_lo : Nat) : GF) =
      ((res.hi32Nat + 4294967296 * k_hi : Nat) : GF) := by
    push_cast
    rw [← c.hi32Field_eq_cast, ← d.hi32Field_eq_cast, ← res.hi32Field_eq_cast]
    exact hhi_f
  have hhi_nat : c.hi32Nat + d.hi32Nat + k_lo = res.hi32Nat + 4294967296 * k_hi := by
    apply natCast_gf_inj _ _ hhi_cast
    · have := c.hi32Nat_lt; have := d.hi32Nat_lt
      unfold U32.Goldilocks.modulus; omega
    · have := res.hi32Nat_lt
      unfold U32.Goldilocks.modulus; omega
  apply UInt64.ext
  rw [Word8.toUInt64_toNat, UInt64.toNat_add, Word8.toUInt64_toNat, Word8.toUInt64_toNat]
  have hsum : c.toNat + d.toNat = res.toNat + 18446744073709551616 * k_hi := by
    unfold Word8.toNat
    omega
  have hmod : (c.toNat + d.toNat) % 18446744073709551616 = res.toNat := by
    rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt res.toNat_lt]
  simpa only [UInt64.size] using hmod.symm

theorem Word8.xor_spec (a b : Word8) :
    (a.xor b).toUInt64 = a.toUInt64 ^^^ b.toUInt64 := by
  apply UInt64.ext
  rw [UInt64.toNat_xor, Word8.toUInt64_toNat, Word8.toUInt64_toNat, Word8.toUInt64_toNat]
  change (a.xor b).toNat = Nat.xor a.toNat b.toNat
  have step : ∀ {x y : Nat}, x < 256 → y < 256 → ∀ u v : Nat,
      Nat.xor (x + 256 * u) (y + 256 * v) = Nat.xor x y + 256 * Nat.xor u v :=
    fun hx hy u v => U64.bitwise_add_mul_two_pow (f := bne) rfl 8 hx hy u v
  have hrew : ∀ w : Word8, w.toNat =
      w.b0.toNat + 256 * (w.b1.toNat + 256 * (w.b2.toNat + 256 * (w.b3.toNat +
      256 * (w.b4.toNat + 256 * (w.b5.toNat + 256 * (w.b6.toNat + 256 * w.b7.toNat)))))) := by
    intro w; unfold Word8.toNat Word8.lo32Nat Word8.hi32Nat; ring
  rw [hrew (a.xor b), hrew a, hrew b]
  rw [step a.b0.toNat_lt b.b0.toNat_lt, step a.b1.toNat_lt b.b1.toNat_lt,
      step a.b2.toNat_lt b.b2.toNat_lt, step a.b3.toNat_lt b.b3.toNat_lt,
      step a.b4.toNat_lt b.b4.toNat_lt, step a.b5.toNat_lt b.b5.toNat_lt,
      step a.b6.toNat_lt b.b6.toNat_lt]
  rfl

private theorem rotr64_toNat (w : UInt64) {r : Nat} (hrpos : 0 < r) (hr : r < 64) :
    (rotr64 w (UInt64.ofNat r)).toNat =
      w.toNat / 2 ^ r + 2 ^ (64 - r) * (w.toNat % 2 ^ r) := by
  unfold rotr64
  have hr_mod : (UInt64.ofNat r).toNat % 64 = r := by
    simp [UInt64.toNat_ofNat']; omega
  have h64r_mod : (64 - UInt64.ofNat r).toNat % 64 = 64 - r := by
    have h64r : (64 - UInt64.ofNat r).toNat = 64 - r := by
      change (UInt64.ofNat 64 - UInt64.ofNat r).toNat = 64 - r
      rw [UInt64.toNat_sub_of_le]
      · simp [UInt64.toNat_ofNat']; omega
      · show (UInt64.ofNat r).toNat ≤ (UInt64.ofNat 64).toNat
        simp [UInt64.toNat_ofNat']; omega
    rw [h64r]
    exact Nat.mod_eq_of_lt (by omega)
  have hshr : (w >>> UInt64.ofNat r).toNat = w.toNat / 2 ^ r := by
    rw [UInt64.toNat_shiftRight, hr_mod, Nat.shiftRight_eq_div_pow]
  have hpow_split : 2 ^ r * 2 ^ (64 - r) = 18446744073709551616 := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have hshl : (w <<< (64 - UInt64.ofNat r)).toNat = 2 ^ (64 - r) * (w.toNat % 2 ^ r) := by
    rw [UInt64.toNat_shiftLeft, h64r_mod, Nat.shiftLeft_eq]
    have hw_decomp : w.toNat * 2 ^ (64 - r) =
        2 ^ (64 - r) * (w.toNat % 2 ^ r) + 18446744073709551616 * (w.toNat / 2 ^ r) := by
      have hmad := Nat.mod_add_div w.toNat (2 ^ r)
      calc w.toNat * 2 ^ (64 - r)
        _ = (w.toNat % 2 ^ r + 2 ^ r * (w.toNat / 2 ^ r)) * 2 ^ (64 - r) := by rw [hmad]
        _ = 2 ^ (64 - r) * (w.toNat % 2 ^ r) + (2 ^ r * 2 ^ (64 - r)) * (w.toNat / 2 ^ r) := by ring
        _ = 2 ^ (64 - r) * (w.toNat % 2 ^ r) + 18446744073709551616 * (w.toNat / 2 ^ r) := by
            rw [hpow_split]
    have hrem_lt : 2 ^ (64 - r) * (w.toNat % 2 ^ r) < 18446744073709551616 := by
      have hlt : w.toNat % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos r)
      have hmul := Nat.mul_lt_mul_of_pos_left hlt (Nat.two_pow_pos (64 - r))
      have hmul' : 2 ^ (64 - r) * (w.toNat % 2 ^ r) < 2 ^ (64 - r) * 2 ^ r := hmul
      rw [Nat.mul_comm (2 ^ (64 - r)) (2 ^ r), hpow_split] at hmul'
      exact hmul'
    change (w.toNat * 2 ^ (64 - r)) % 18446744073709551616 = 2 ^ (64 - r) * (w.toNat % 2 ^ r)
    rw [hw_decomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
  have hdiv_lt : w.toNat / 2 ^ r < 2 ^ (64 - r) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r)]
    have hlt := w.toNat_lt
    have hmul : 2 ^ (64 - r) * 2 ^ r = 18446744073709551616 := by
      rw [Nat.mul_comm, hpow_split]
    change w.toNat < 18446744073709551616 at hlt
    omega
  rw [UInt64.toNat_or, hshr, hshl]
  change Nat.bitwise or (w.toNat / 2 ^ r) (2 ^ (64 - r) * (w.toNat % 2 ^ r)) = _
  have hlor := U64.bitwise_add_mul_two_pow (f := or) rfl (64 - r)
    hdiv_lt (Nat.two_pow_pos (64 - r)) 0 (w.toNat % 2 ^ r)
  have hlor0 : Nat.bitwise or (w.toNat / 2 ^ r) 0 = w.toNat / 2 ^ r := by
    rw [U64.bitwise_zero_right rfl]; rfl
  have hlor0y : Nat.bitwise or 0 (w.toNat % 2 ^ r) = w.toNat % 2 ^ r := by
    rw [U64.bitwise_zero_left rfl]; rfl
  simpa [hlor0, hlor0y] using hlor

theorem rotr64_32_bytes (x : Word8) :
    (Word8.mk x.b4 x.b5 x.b6 x.b7 x.b0 x.b1 x.b2 x.b3).toUInt64 = rotr64 x.toUInt64 32 := by
  apply UInt64.ext
  change _ = (rotr64 x.toUInt64 (UInt64.ofNat 32)).toNat
  rw [rotr64_toNat x.toUInt64 (r := 32) (by omega) (by omega),
      Word8.toUInt64_toNat, Word8.toUInt64_toNat]
  unfold Word8.toNat Word8.lo32Nat Word8.hi32Nat
  dsimp only
  have := x.b0.toNat_lt; have := x.b1.toNat_lt; have := x.b2.toNat_lt; have := x.b3.toNat_lt
  have := x.b4.toNat_lt; have := x.b5.toNat_lt; have := x.b6.toNat_lt; have := x.b7.toNat_lt
  omega

theorem rotr64_24_bytes (x : Word8) :
    (Word8.mk x.b3 x.b4 x.b5 x.b6 x.b7 x.b0 x.b1 x.b2).toUInt64 = rotr64 x.toUInt64 24 := by
  apply UInt64.ext
  change _ = (rotr64 x.toUInt64 (UInt64.ofNat 24)).toNat
  rw [rotr64_toNat x.toUInt64 (r := 24) (by omega) (by omega),
      Word8.toUInt64_toNat, Word8.toUInt64_toNat]
  unfold Word8.toNat Word8.lo32Nat Word8.hi32Nat
  dsimp only
  have := x.b0.toNat_lt; have := x.b1.toNat_lt; have := x.b2.toNat_lt; have := x.b3.toNat_lt
  have := x.b4.toNat_lt; have := x.b5.toNat_lt; have := x.b6.toNat_lt; have := x.b7.toNat_lt
  omega

theorem rotr64_16_bytes (x : Word8) :
    (Word8.mk x.b2 x.b3 x.b4 x.b5 x.b6 x.b7 x.b0 x.b1).toUInt64 = rotr64 x.toUInt64 16 := by
  apply UInt64.ext
  change _ = (rotr64 x.toUInt64 (UInt64.ofNat 16)).toNat
  rw [rotr64_toNat x.toUInt64 (r := 16) (by omega) (by omega),
      Word8.toUInt64_toNat, Word8.toUInt64_toNat]
  unfold Word8.toNat Word8.lo32Nat Word8.hi32Nat
  dsimp only
  have := x.b0.toNat_lt; have := x.b1.toNat_lt; have := x.b2.toNat_lt; have := x.b3.toNat_lt
  have := x.b4.toNat_lt; have := x.b5.toNat_lt; have := x.b6.toNat_lt; have := x.b7.toNat_lt
  omega

/-- `UInt8::pair_xor_parts7` lookup output `(x / 128, (x % 128) * 2)` followed by
`UInt8::join7(high, low) = high.0 + low.1` computes byte-exact `rotr64 x 63` (`rotl64 x 1`). -/
def join7Byte (hi lo : UInt8) : UInt8 :=
  UInt8.ofNat (hi.toNat / 128 + (lo.toNat % 128) * 2)

def rotr63Word8 (x : Word8) : Word8 :=
  { b0 := join7Byte x.b7 x.b0
    b1 := join7Byte x.b0 x.b1
    b2 := join7Byte x.b1 x.b2
    b3 := join7Byte x.b2 x.b3
    b4 := join7Byte x.b3 x.b4
    b5 := join7Byte x.b4 x.b5
    b6 := join7Byte x.b5 x.b6
    b7 := join7Byte x.b6 x.b7 }

theorem rotr64_63_join7_bytes (x : Word8) :
    (rotr63Word8 x).toUInt64 = rotr64 x.toUInt64 63 := by
  apply UInt64.ext
  change _ = (rotr64 x.toUInt64 (UInt64.ofNat 63)).toNat
  rw [rotr64_toNat x.toUInt64 (r := 63) (by omega) (by omega),
      Word8.toUInt64_toNat, Word8.toUInt64_toNat]
  unfold rotr63Word8 join7Byte Word8.toNat Word8.lo32Nat Word8.hi32Nat
  have h0 := x.b0.toNat_lt; have h1 := x.b1.toNat_lt; have h2 := x.b2.toNat_lt; have h3 := x.b3.toNat_lt
  have h4 := x.b4.toNat_lt; have h5 := x.b5.toNat_lt; have h6 := x.b6.toNat_lt; have h7 := x.b7.toNat_lt
  simp only [UInt8.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega : x.b7.toNat / 128 + x.b0.toNat % 128 * 2 < 256),
      Nat.mod_eq_of_lt (by omega : x.b0.toNat / 128 + x.b1.toNat % 128 * 2 < 256),
      Nat.mod_eq_of_lt (by omega : x.b1.toNat / 128 + x.b2.toNat % 128 * 2 < 256),
      Nat.mod_eq_of_lt (by omega : x.b2.toNat / 128 + x.b3.toNat % 128 * 2 < 256),
      Nat.mod_eq_of_lt (by omega : x.b3.toNat / 128 + x.b4.toNat % 128 * 2 < 256),
      Nat.mod_eq_of_lt (by omega : x.b4.toNat / 128 + x.b5.toNat % 128 * 2 < 256),
      Nat.mod_eq_of_lt (by omega : x.b5.toNat / 128 + x.b6.toNat % 128 * 2 < 256),
      Nat.mod_eq_of_lt (by omega : x.b6.toNat / 128 + x.b7.toNat % 128 * 2 < 256)]
  omega

/-- Exact constraint relation enforced by `Blake2b512::add3_xor_rotr32`. -/
def Add3XorRotr32Sat (a b x d a' d' : Word8) : Prop :=
  let c_lo := (a.lo32Field + b.lo32Field + x.lo32Field - a'.lo32Field) / (4294967296 : GF)
  let c_hi := (a.hi32Field + b.hi32Field + x.hi32Field + c_lo - a'.hi32Field) / (4294967296 : GF)
  c_lo * (c_lo - 1) * (c_lo - 2) = 0 ∧
  c_hi * (c_hi - 1) * (c_hi - 2) = 0 ∧
  let xr := d.xor a'
  d' = Word8.mk xr.b4 xr.b5 xr.b6 xr.b7 xr.b0 xr.b1 xr.b2 xr.b3

/-- Exact constraint relation enforced by `Blake2b512::add2_xor_rotr24`. -/
def Add2XorRotr24Sat (c d b c' b' : Word8) : Prop :=
  let c_lo := (c.lo32Field + d.lo32Field - c'.lo32Field) / (4294967296 : GF)
  let c_hi := (c.hi32Field + d.hi32Field + c_lo - c'.hi32Field) / (4294967296 : GF)
  c_lo * (c_lo - 1) = 0 ∧
  c_hi * (c_hi - 1) = 0 ∧
  let xr := b.xor c'
  b' = Word8.mk xr.b3 xr.b4 xr.b5 xr.b6 xr.b7 xr.b0 xr.b1 xr.b2

/-- Exact constraint relation enforced by `Blake2b512::add3_xor_rotr16`. -/
def Add3XorRotr16Sat (a b y d a' d' : Word8) : Prop :=
  let c_lo := (a.lo32Field + b.lo32Field + y.lo32Field - a'.lo32Field) / (4294967296 : GF)
  let c_hi := (a.hi32Field + b.hi32Field + y.hi32Field + c_lo - a'.hi32Field) / (4294967296 : GF)
  c_lo * (c_lo - 1) * (c_lo - 2) = 0 ∧
  c_hi * (c_hi - 1) * (c_hi - 2) = 0 ∧
  let xr := d.xor a'
  d' = Word8.mk xr.b2 xr.b3 xr.b4 xr.b5 xr.b6 xr.b7 xr.b0 xr.b1

/-- Exact constraint relation enforced by `Blake2b512::add2_xor_rotr63`. -/
def Add2XorRotr63Sat (c d b c' b' : Word8) : Prop :=
  let c_lo := (c.lo32Field + d.lo32Field - c'.lo32Field) / (4294967296 : GF)
  let c_hi := (c.hi32Field + d.hi32Field + c_lo - c'.hi32Field) / (4294967296 : GF)
  c_lo * (c_lo - 1) = 0 ∧
  c_hi * (c_hi - 1) = 0 ∧
  b' = rotr63Word8 (b.xor c')

/-- Exact constraint relation enforced by the wide unit `Blake2b512::g_fn`. -/
def GFnSat (a b c d x y a2 b2 c2 d2 : Word8) : Prop :=
  ∃ a1 d1 c1 b1 : Word8,
    Add3XorRotr32Sat a b x d a1 d1 ∧
    Add2XorRotr24Sat c d1 b c1 b1 ∧
    Add3XorRotr16Sat a1 b1 y d1 a2 d2 ∧
    Add2XorRotr63Sat c1 d2 b1 c2 b2

theorem add3_xor_rotr32_sound {a b x d a' d' : Word8}
    (h : Add3XorRotr32Sat a b x d a' d') :
    a'.toUInt64 = a.toUInt64 + b.toUInt64 + x.toUInt64 ∧
      d'.toUInt64 = rotr64 (d.toUInt64 ^^^ a'.toUInt64) 32 := by
  rcases h with ⟨hlo, hhi, hd'⟩
  have ha' := goldilocks_add3_sound a b x a' hlo hhi
  refine ⟨ha', ?_⟩
  rw [hd', rotr64_32_bytes, Word8.xor_spec]

theorem add2_xor_rotr24_sound {c d b c' b' : Word8}
    (h : Add2XorRotr24Sat c d b c' b') :
    c'.toUInt64 = c.toUInt64 + d.toUInt64 ∧
      b'.toUInt64 = rotr64 (b.toUInt64 ^^^ c'.toUInt64) 24 := by
  rcases h with ⟨hlo, hhi, hb'⟩
  have hc' := goldilocks_add2_sound c d c' hlo hhi
  refine ⟨hc', ?_⟩
  rw [hb', rotr64_24_bytes, Word8.xor_spec]

theorem add3_xor_rotr16_sound {a b y d a' d' : Word8}
    (h : Add3XorRotr16Sat a b y d a' d') :
    a'.toUInt64 = a.toUInt64 + b.toUInt64 + y.toUInt64 ∧
      d'.toUInt64 = rotr64 (d.toUInt64 ^^^ a'.toUInt64) 16 := by
  rcases h with ⟨hlo, hhi, hd'⟩
  have ha' := goldilocks_add3_sound a b y a' hlo hhi
  refine ⟨ha', ?_⟩
  rw [hd', rotr64_16_bytes, Word8.xor_spec]

theorem add2_xor_rotr63_sound {c d b c' b' : Word8}
    (h : Add2XorRotr63Sat c d b c' b') :
    c'.toUInt64 = c.toUInt64 + d.toUInt64 ∧
      b'.toUInt64 = rotr64 (b.toUInt64 ^^^ c'.toUInt64) 63 := by
  rcases h with ⟨hlo, hhi, hb'⟩
  have hc' := goldilocks_add2_sound c d c' hlo hhi
  refine ⟨hc', ?_⟩
  rw [hb', rotr64_63_join7_bytes, Word8.xor_spec]

/-- **Soundness of `Blake2b512::g_fn` wide unit over Goldilocks (`p = 2^64 - 2^32 + 1`)**:
every satisfying witness of `Blake2b512::g_fn` computes the exact RFC 7693 Section 3.1
`BLAKE2b` mixing function `blake2bG`. -/
theorem g_fn_sound {a b c d x y a2 b2 c2 d2 : Word8}
    (h : GFnSat a b c d x y a2 b2 c2 d2) :
    (a2.toUInt64, b2.toUInt64, c2.toUInt64, d2.toUInt64) =
      blake2bG a.toUInt64 b.toUInt64 c.toUInt64 d.toUInt64 x.toUInt64 y.toUInt64 := by
  rcases h with ⟨a1, d1, c1, b1, h1, h2, h3, h4⟩
  obtain ⟨ha1, hd1⟩ := add3_xor_rotr32_sound h1
  obtain ⟨hc1, hb1⟩ := add2_xor_rotr24_sound h2
  obtain ⟨ha2, hd2⟩ := add3_xor_rotr16_sound h3
  obtain ⟨hc2, hb2⟩ := add2_xor_rotr63_sound h4
  unfold blake2bG
  simp only [ha1, hd1, hc1, hb1, ha2, hd2, hc2, hb2]

private theorem add3_carry_complete (a b x : Word8) :
    let res := Word8.ofUInt64 (a.toUInt64 + b.toUInt64 + x.toUInt64)
    let c_lo := (a.lo32Field + b.lo32Field + x.lo32Field - res.lo32Field) / (4294967296 : GF)
    let c_hi := (a.hi32Field + b.hi32Field + x.hi32Field + c_lo - res.hi32Field) / (4294967296 : GF)
    c_lo * (c_lo - 1) * (c_lo - 2) = 0 ∧ c_hi * (c_hi - 1) * (c_hi - 2) = 0 := by
  set res := Word8.ofUInt64 (a.toUInt64 + b.toUInt64 + x.toUInt64)
  have hres_nat : res.toNat = (a.toNat + b.toNat + x.toNat) % 18446744073709551616 := by
    have h1 : res.toUInt64.toNat = (a.toUInt64 + b.toUInt64 + x.toUInt64).toNat :=
      congrArg UInt64.toNat (Word8.toUInt64_ofUInt64 _)
    rw [Word8.toUInt64_toNat, UInt64.toNat_add, UInt64.toNat_add,
        Word8.toUInt64_toNat, Word8.toUInt64_toNat, Word8.toUInt64_toNat] at h1
    have hmod : ((a.toNat + b.toNat) % 18446744073709551616 + x.toNat) % 18446744073709551616 =
        (a.toNat + b.toNat + x.toNat) % 18446744073709551616 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simpa only [UInt64.size] using h1.trans hmod
  set k_lo := (a.lo32Nat + b.lo32Nat + x.lo32Nat) / 4294967296
  set k_hi := (a.hi32Nat + b.hi32Nat + x.hi32Nat + k_lo) / 4294967296
  have ha_lo := a.lo32Nat_lt; have hb_lo := b.lo32Nat_lt; have hx_lo := x.lo32Nat_lt
  have ha_hi := a.hi32Nat_lt; have hb_hi := b.hi32Nat_lt; have hx_hi := x.hi32Nat_lt
  have hr_lo := res.lo32Nat_lt; have hr_hi := res.hi32Nat_lt
  have hk_lo_le : k_lo ≤ 2 := by omega
  have hk_hi_le : k_hi ≤ 2 := by omega
  have hlo_nat : a.lo32Nat + b.lo32Nat + x.lo32Nat = res.lo32Nat + 4294967296 * k_lo := by
    unfold Word8.toNat at hres_nat; omega
  have hhi_nat : a.hi32Nat + b.hi32Nat + x.hi32Nat + k_lo = res.hi32Nat + 4294967296 * k_hi := by
    unfold Word8.toNat at hres_nat; omega
  have h429 : (4294967296 : GF) ≠ 0 := by simpa using pow32_ne_zero
  have hc_lo_eq : (a.lo32Field + b.lo32Field + x.lo32Field - res.lo32Field) / (4294967296 : GF) =
      (k_lo : GF) := by
    rw [div_eq_iff h429, a.lo32Field_eq_cast, b.lo32Field_eq_cast, x.lo32Field_eq_cast,
        res.lo32Field_eq_cast]
    have h := congrArg (fun n : Nat => (n : GF)) hlo_nat
    push_cast at h
    linear_combination h
  have hc_hi_eq :
      (a.hi32Field + b.hi32Field + x.hi32Field +
        (a.lo32Field + b.lo32Field + x.lo32Field - res.lo32Field) / (4294967296 : GF) -
        res.hi32Field) / (4294967296 : GF) = (k_hi : GF) := by
    rw [hc_lo_eq, div_eq_iff h429, a.hi32Field_eq_cast, b.hi32Field_eq_cast, x.hi32Field_eq_cast,
        res.hi32Field_eq_cast]
    have h := congrArg (fun n : Nat => (n : GF)) hhi_nat
    push_cast at h
    linear_combination h
  constructor
  · rw [hc_lo_eq]
    rcases (by omega : k_lo = 0 ∨ k_lo = 1 ∨ k_lo = 2) with h | h | h <;> rw [h] <;> norm_num
  · rw [hc_hi_eq]
    rcases (by omega : k_hi = 0 ∨ k_hi = 1 ∨ k_hi = 2) with h | h | h <;> rw [h] <;> norm_num

private theorem add2_carry_complete (c d : Word8) :
    let res := Word8.ofUInt64 (c.toUInt64 + d.toUInt64)
    let c_lo := (c.lo32Field + d.lo32Field - res.lo32Field) / (4294967296 : GF)
    let c_hi := (c.hi32Field + d.hi32Field + c_lo - res.hi32Field) / (4294967296 : GF)
    c_lo * (c_lo - 1) = 0 ∧ c_hi * (c_hi - 1) = 0 := by
  set res := Word8.ofUInt64 (c.toUInt64 + d.toUInt64)
  have hres_nat : res.toNat = (c.toNat + d.toNat) % 18446744073709551616 := by
    have h1 : res.toUInt64.toNat = (c.toUInt64 + d.toUInt64).toNat :=
      congrArg UInt64.toNat (Word8.toUInt64_ofUInt64 _)
    rw [Word8.toUInt64_toNat, UInt64.toNat_add, Word8.toUInt64_toNat, Word8.toUInt64_toNat] at h1
    simpa only [UInt64.size] using h1
  set k_lo := (c.lo32Nat + d.lo32Nat) / 4294967296
  set k_hi := (c.hi32Nat + d.hi32Nat + k_lo) / 4294967296
  have hc_lo := c.lo32Nat_lt; have hd_lo := d.lo32Nat_lt
  have hc_hi := c.hi32Nat_lt; have hd_hi := d.hi32Nat_lt
  have hr_lo := res.lo32Nat_lt; have hr_hi := res.hi32Nat_lt
  have hk_lo_le : k_lo ≤ 1 := by omega
  have hk_hi_le : k_hi ≤ 1 := by omega
  have hlo_nat : c.lo32Nat + d.lo32Nat = res.lo32Nat + 4294967296 * k_lo := by
    unfold Word8.toNat at hres_nat; omega
  have hhi_nat : c.hi32Nat + d.hi32Nat + k_lo = res.hi32Nat + 4294967296 * k_hi := by
    unfold Word8.toNat at hres_nat; omega
  have h429 : (4294967296 : GF) ≠ 0 := by simpa using pow32_ne_zero
  have hc_lo_eq : (c.lo32Field + d.lo32Field - res.lo32Field) / (4294967296 : GF) = (k_lo : GF) := by
    rw [div_eq_iff h429, c.lo32Field_eq_cast, d.lo32Field_eq_cast, res.lo32Field_eq_cast]
    have h := congrArg (fun n : Nat => (n : GF)) hlo_nat
    push_cast at h
    linear_combination h
  have hc_hi_eq :
      (c.hi32Field + d.hi32Field +
        (c.lo32Field + d.lo32Field - res.lo32Field) / (4294967296 : GF) -
        res.hi32Field) / (4294967296 : GF) = (k_hi : GF) := by
    rw [hc_lo_eq, div_eq_iff h429, c.hi32Field_eq_cast, d.hi32Field_eq_cast, res.hi32Field_eq_cast]
    have h := congrArg (fun n : Nat => (n : GF)) hhi_nat
    push_cast at h
    linear_combination h
  constructor
  · rw [hc_lo_eq]
    rcases (by omega : k_lo = 0 ∨ k_lo = 1) with h | h <;> rw [h] <;> norm_num
  · rw [hc_hi_eq]
    rcases (by omega : k_hi = 0 ∨ k_hi = 1) with h | h <;> rw [h] <;> norm_num

/-- **Completeness of `Blake2b512::g_fn` wide unit over Goldilocks**: for every 6-tuple of
64-bit input words, there exists a canonical satisfying witness matching `blake2bG`. -/
theorem g_fn_complete (a b c d x y : Word8) :
    ∃ a2 b2 c2 d2 : Word8,
      GFnSat a b c d x y a2 b2 c2 d2 ∧
      (a2.toUInt64, b2.toUInt64, c2.toUInt64, d2.toUInt64) =
        blake2bG a.toUInt64 b.toUInt64 c.toUInt64 d.toUInt64 x.toUInt64 y.toUInt64 := by
  let a1 := Word8.ofUInt64 (a.toUInt64 + b.toUInt64 + x.toUInt64)
  let x1 := d.xor a1
  let d1 := Word8.mk x1.b4 x1.b5 x1.b6 x1.b7 x1.b0 x1.b1 x1.b2 x1.b3
  let c1 := Word8.ofUInt64 (c.toUInt64 + d1.toUInt64)
  let x2 := b.xor c1
  let b1 := Word8.mk x2.b3 x2.b4 x2.b5 x2.b6 x2.b7 x2.b0 x2.b1 x2.b2
  let a2 := Word8.ofUInt64 (a1.toUInt64 + b1.toUInt64 + y.toUInt64)
  let x3 := d1.xor a2
  let d2 := Word8.mk x3.b2 x3.b3 x3.b4 x3.b5 x3.b6 x3.b7 x3.b0 x3.b1
  let c2 := Word8.ofUInt64 (c1.toUInt64 + d2.toUInt64)
  let b2 := rotr63Word8 (b1.xor c2)
  have h1 : Add3XorRotr32Sat a b x d a1 d1 := by
    obtain ⟨hlo, hhi⟩ := add3_carry_complete a b x
    exact ⟨hlo, hhi, rfl⟩
  have h2 : Add2XorRotr24Sat c d1 b c1 b1 := by
    obtain ⟨hlo, hhi⟩ := add2_carry_complete c d1
    exact ⟨hlo, hhi, rfl⟩
  have h3 : Add3XorRotr16Sat a1 b1 y d1 a2 d2 := by
    obtain ⟨hlo, hhi⟩ := add3_carry_complete a1 b1 y
    exact ⟨hlo, hhi, rfl⟩
  have h4 : Add2XorRotr63Sat c1 d2 b1 c2 b2 := by
    obtain ⟨hlo, hhi⟩ := add2_carry_complete c1 d2
    exact ⟨hlo, hhi, rfl⟩
  have hsat : GFnSat a b c d x y a2 b2 c2 d2 := ⟨a1, d1, c1, b1, h1, h2, h3, h4⟩
  exact ⟨a2, b2, c2, d2, hsat, g_fn_sound hsat⟩

end Soundness

end Aiur.Library.Blake2b512Narrow
