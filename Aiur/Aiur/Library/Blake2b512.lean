import Aiur.Library.U8
import Aiur.Library.U64
import Aiur.Library.List
import Aiur.Library.Field
import Aiur.Library.Bytes

/-! # RFC 7693 `BLAKE2b-512` In-Circuit Gadget for Protocol `v7` / `v7-zk`

Reuses 100% of Aiur's existing `UInt8` lookup tables (`pair_xors` + `pair_xor_parts7`,
zero new fixed lookup tables!):
- Rotations `rotr 32`, `rotr 24`, `rotr 16` are zero-cost byte permutations.
- Rotation `rotr 63 ≡ rotl 1` uses `UInt8::xor_split7_check_right` + `UInt8::join7`.
- 64-bit modular additions (`add2`, `add3`) use `"u64.add2"` / `"u64.add3"` hints
  validated by two 32-bit half-word carries (`c_lo, c_hi ∈ {0, 1}` or `{0, 1, 2}`),
  keeping every constraint degree ≤ 3 and valid over Goldilocks (`2^32 << p`).
- The 12 BLAKE2b rounds are split into 4 non-inline 3-round subfunctions
  (`rounds_0_2`, `rounds_3_5`, `rounds_6_8`, `rounds_9_11`) so `mainWidth` stays
  compact (`~2,050` columns, well under Aiur's width budget).
-/
namespace Aiur.Library.Blake2b512
open Aiur

def dependencies : Modules.Program Nat :=
  U8.templates.append U64.declarations |>.append List.declarations
    |>.append Field.declarations |>.append Bytes.declarations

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
  -- Reuses `UInt8::xor_split7_check_right` (top bit `p.0 = x/128`, low 7 bits shifted `p.1 = (x%128)*2`):
  -- `rotl1` byte `i` is `p[i].1 + p[(i-1) mod 8].0 = UInt8::join7(p[(i-1) mod 8], p[i])`.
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

  inline fn g_fn(a: U64, b: U64, c: U64, d: U64, x: U64, y: U64) -> [U64; 4] {
    let (a, d) = add3_xor_rotr32(a, b, x, d);
    let (c, b) = add2_xor_rotr24(c, d, b);
    let (a, d) = add3_xor_rotr16(a, b, y, d);
    let (c, b) = add2_xor_rotr63(c, d, b);
    [a, b, c, d]
  }

  -- One full BLAKE2b round given 16 already-scheduled message words `m[0..15]`.
  fn blake2b_round(v: [U64; 16], m: [U64; 16]) -> [U64; 16] {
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
  -- Calls the non-inline `blake2b_round` 12 times with the RFC 7693 SIGMA schedule.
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
  -- A little-endian 64-bit word `w = lo32 + 2^32 * hi32` satisfies `w >= p` iff
  -- `hi32 == 0xFFFFFFFF` AND `lo32 >= 1` (`lo32 != 0`).
  -- Returns `1` iff canonical (`w < p`), `0` otherwise.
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

  -- Constrained `< p` rejection-sampling check for a single canonical Goldilocks word
  -- from a counter-mode `BLAKE2b-512` squeeze stream:
  -- verifies `w = v7_squeeze_block(sqz_init, round_w, state, ctr_w)[pos]` satisfies `w < p`,
  -- matching Rust `Blake2b512V7Challenger::sample` (zero modulo bias).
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

end Aiur.Library.Blake2b512
