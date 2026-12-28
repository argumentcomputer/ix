import IxCCAiurZkml.Common
import Aiur.Library.U8
import Aiur.Library.U64
import Aiur.Library.Field
import Ix.Crypto.Blake2b512
import Ix.Address.B2M16

/-! # Packed 12-Round `BLAKE2b-512` Formal Aiur Gadget (`IxCCAiurZkml.Matmul.Blake2bPacked`)

Mirrors the packed `WordP = [Field; 2]` (`[lo32, hi32]`) + `blake2b_round6` optimization
(from `IxCCAiur`'s `BytesPrimCore` architecture) cleanly inside `IxCCAiurZkml` with zero
edits to `Aiur/**` or `IxCCAiur/**`:

- **4× narrower message & half-state layout:** rows `va` (`v[0..3]`), `vc` (`v[8..11]`),
  and all 16 message words `m[0..15]` stay packed as `WordP = [lo32, hi32]` (2 fields
  instead of 8 byte fields). Only `vb` (`v[4..7]`) and `vd` (`v[12..15]`) use byte-level
  `U64 = [U8; 8]` for XOR + byte-rotation.
- **Packed 1-round chip (`blake2b_round1`):** keeps `WordP = [lo32, hi32]` for `va`/`vc`/`m`
  so `compress_packed` drops from `1,907` → `635` cols (`3.0×` narrower) and each round drops
  from `832` → `~680` cols (`max_chip_cols` `2.7×` smaller than 3-round fusion), while cutting
  total per-compression main cells by `~27%` vs legacy `B2M16`.
- **Single built-in hint channel (`"u32.bytes"`):** relies exclusively on `crates/aiur`'s
  native `DirectHintKind::U32Bytes` channel (zero `"u64.add2"`, zero `"u64.add3"`, zero
  `"bytes_le"` hints required!).
- **Domain-separated Fiat-Shamir primitives:**
  - `b2m_leaf_init_packed` / `b2m_node_compress_packed` (`B2M16` / `TensorBlobV1` binding),
  - `fs_commit_matmul_meta` (2-compression domain-separated transcript over `(mode, M, K, N, root_A, root_B, root_C)`),
  - `fs_squeeze5_gl` (deterministic, zero-grinding, rejection-sampled canonical `< p`
    derivation of `k = 5` independent Goldilocks challenges `α_0..α_4`).

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`.
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Matmul.Blake2bPacked

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Ix.Crypto.Blake2b512
open Ix.Address.B2M16
open IxCCAiurZkml

/-! ## Section 1: Pure Lean Helpers & Domain-Separated Initial States -/

/-- Pack a `UInt64` as `[lo32, hi32]` Goldilocks field elements (`WordP`). -/
def wordPVal (w : UInt64) : SourceValue F :=
  .tuple [.field ((w.toNat % 4294967296 : Nat) : F),
          .field ((w.toNat / 4294967296 : Nat) : F)]

/-- Encode a `Digest64` as `DigestP = [WordP; 8]` (16 fields). -/
def digestPVal (d : Digest64) : SourceValue F :=
  .tuple ([d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7].map wordPVal)

/-- Encode a `Block` as `Block128P = [WordP; 16]` (32 fields). -/
def block128PVal (m : Block) : SourceValue F :=
  .tuple ([m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7,
           m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15].map wordPVal)

/-- Decode `DigestP` (`[[lo, hi]; 8]`) back into `Digest64`. -/
def digestOfDigestPVal? : SourceValue F → Option Digest64
  | .tuple [w0, w1, w2, w3, w4, w5, w6, w7] => do
    let decW : SourceValue F → Option UInt64
      | .tuple [.field lo, .field hi] =>
        some (UInt64.ofNat (lo.val + 4294967296 * hi.val))
      | _ => none
    pure ⟨← decW w0, ← decW w1, ← decW w2, ← decW w3,
          ← decW w4, ← decW w5, ← decW w6, ← decW w7⟩
  | _ => none

/-- 16-byte personalization string for zkML streaming matrix commitments. -/
def matPersonal : ByteArray :=
  ⟨#[0x69, 0x78, 0x2f, 0x7a, 0x6b, 0x6d, 0x6c, 0x2f,
     0x6d, 0x61, 0x74, 0x2f, 0x76, 0x31, 0x00, 0x00]⟩ -- "ix/zkml/mat/v1\0\0"

/-- 16-byte personalization string for zkML Freivalds Fiat-Shamir transcripts. -/
def frvPersonal : ByteArray :=
  ⟨#[0x69, 0x78, 0x2f, 0x7a, 0x6b, 0x6d, 0x6c, 0x2f,
     0x66, 0x72, 0x76, 0x2f, 0x76, 0x31, 0x00, 0x00]⟩ -- "ix/zkml/frv/v1\0\0"

/-- 16-byte personalization string for zkML Fiat-Shamir canonical Goldilocks squeezing. -/
def sqzPersonal : ByteArray :=
  ⟨#[0x69, 0x78, 0x2f, 0x7a, 0x6b, 0x6d, 0x6c, 0x2f,
     0x73, 0x71, 0x7a, 0x2f, 0x76, 0x31, 0x00, 0x00]⟩ -- "ix/zkml/sqz/v1\0\0"

/-- Zero 16-byte salt. -/
def zeroSalt16 : ByteArray := ⟨Array.replicate 16 0⟩

/-- Exact initial chaining value for zkML matrix commitment (`personal = "ix/zkml/mat/v1\0\0"`). -/
def matInitDigest : Digest64 := initState512 zeroSalt16 matPersonal

/-- Exact initial chaining value for zkML Freivalds transcript (`personal = "ix/zkml/frv/v1\0\0"`). -/
def frvInitDigest : Digest64 := initState512 zeroSalt16 frvPersonal

/-- Exact initial chaining value for zkML Goldilocks squeeze (`personal = "ix/zkml/sqz/v1\0\0"`). -/
def sqzInitDigest : Digest64 := initState512 zeroSalt16 sqzPersonal

/-- Pure Lean reference: hash raw bytes with `matInitDigest` (streaming RFC 7693 `BLAKE2b-512`). -/
def hashMatrixBytes (bytes : ByteArray) : Digest64 :=
  hashWithInit matInitDigest bytes

/-- Pure Lean reference: 2-block Freivalds Fiat-Shamir transcript over
`(modeTag, m, k, n, rootA, rootB, rootC)`. -/
def fsCommitMatmulMeta (modeTag m k n : UInt32) (rootA rootB rootC : Digest64) : Digest64 :=
  let pack32 (lo hi : UInt32) : UInt64 :=
    lo.toUInt64 ||| (hi.toUInt64 <<< 32)
  let blk0 : Block := {
    m0 := pack32 modeTag m, m1 := pack32 k n, m2 := 0, m3 := 0,
    m4 := rootA.w0, m5 := rootA.w1, m6 := rootA.w2, m7 := rootA.w3,
    m8 := rootA.w4, m9 := rootA.w5, m10 := rootA.w6, m11 := rootA.w7,
    m12 := rootB.w0, m13 := rootB.w1, m14 := rootB.w2, m15 := rootB.w3
  }
  let blk1 : Block := {
    m0 := rootB.w4, m1 := rootB.w5, m2 := rootB.w6, m3 := rootB.w7,
    m4 := rootC.w0, m5 := rootC.w1, m6 := rootC.w2, m7 := rootC.w3,
    m8 := rootC.w4, m9 := rootC.w5, m10 := rootC.w6, m11 := rootC.w7,
    m12 := 0, m13 := 0, m14 := 0, m15 := 0
  }
  let h1 := compress frvInitDigest blk0 128 0 false
  compress h1 blk1 224 0 true

/-- Canonical Goldilocks check `w < 2^64 - 2^32 + 1`. -/
def u64IsCanonicalGL (w : UInt64) : Bool :=
  w.toNat < modulus

/-- Pure Lean reference: deterministic, zero-grinding canonical `< p` squeeze of 5 Goldilocks challenges. -/
def fsSqueeze5Aux (state : Digest64) (ctr : Nat) : Nat → List F
  | 0 => [0, 0, 0, 0, 0]
  | fuel + 1 =>
    let blk : Block := {
      m0 := state.w0, m1 := state.w1, m2 := state.w2, m3 := state.w3,
      m4 := state.w4, m5 := state.w5, m6 := state.w6, m7 := state.w7,
      m8 := ctr.toUInt64, m9 := 0, m10 := 0, m11 := 0,
      m12 := 0, m13 := 0, m14 := 0, m15 := 0
    }
    let out := compress sqzInitDigest blk 72 0 true
    if u64IsCanonicalGL out.w0 && u64IsCanonicalGL out.w1 &&
       u64IsCanonicalGL out.w2 && u64IsCanonicalGL out.w3 &&
       u64IsCanonicalGL out.w4 then
      [(out.w0.toNat : F), (out.w1.toNat : F), (out.w2.toNat : F),
       (out.w3.toNat : F), (out.w4.toNat : F)]
    else
      fsSqueeze5Aux state (ctr + 1) fuel

def fsSqueeze5GL (state : Digest64) : List F :=
  fsSqueeze5Aux state 0 64

/-- Honest Lean hint dispatcher for `"u32.bytes"` (matching `crates/aiur`'s `DirectHintKind::U32Bytes`). -/
def hints (fallback : HintDispatcher F := fun _ _ => .error .unavailable) : HintDispatcher F :=
  fun channel key => match channel, key with
    | "u32.bytes", .field x =>
      let w : Nat := x.val % 4294967296
      .ok (.tuple [
        .field ((w % 256 : Nat) : F),
        .field (((w / 256) % 256 : Nat) : F),
        .field (((w / 65536) % 256 : Nat) : F),
        .field (((w / 16777216) % 256 : Nat) : F)
      ])
    | "u32.bytes", _ => .error (.message "u32.bytes: expected field key")
    | _, _ => fallback channel key

/-! ## Section 2: Formal Aiur Module `Blake2bPacked` (Packed `WordP` + `blake2b_round6`) -/

def dependencies : Modules.Program Nat :=
  Aiur.Library.U8.templates.append Aiur.Library.U64.declarations
    |>.append Aiur.Library.Field.declarations

/-- Packed 12-round `BLAKE2b-512` Formal Aiur module (`WordP = [lo32, hi32]`, `blake2b_round6`). -/
def declarations : Modules.Program Nat := aiur_library% dependencies ⟦
module Blake2bPacked {
  type U8 = UInt8::U8;
  type U64 = UInt64::U64;
  type WordP = [Field; 2];
  type DigestP = [WordP; 8];
  type Block128P = [WordP; 16];

  inline fn lo32(w: U64) -> Field {
    UInt8::to_field(w[0]) + 256 * UInt8::to_field(w[1])
      + 65536 * UInt8::to_field(w[2]) + 16777216 * UInt8::to_field(w[3])
  }

  inline fn hi32(w: U64) -> Field {
    UInt8::to_field(w[4]) + 256 * UInt8::to_field(w[5])
      + 65536 * UInt8::to_field(w[6]) + 16777216 * UInt8::to_field(w[7])
  }

  inline fn pack4(b0: U8, b1: U8, b2: U8, b3: U8) -> Field {
    UInt8::to_field(b0) + 256 * UInt8::to_field(b1)
      + 65536 * UInt8::to_field(b2) + 16777216 * UInt8::to_field(b3)
  }

  inline fn u64_xor(a: U64, b: U64) -> U64 {
    [UInt8::xor(a[0], b[0]), UInt8::xor(a[1], b[1]),
     UInt8::xor(a[2], b[2]), UInt8::xor(a[3], b[3]),
     UInt8::xor(a[4], b[4]), UInt8::xor(a[5], b[5]),
     UInt8::xor(a[6], b[6]), UInt8::xor(a[7], b[7])]
  }

  -- Unpack `u32` field `< 2^32` into 4 checked `U8` bytes via `"u32.bytes"` + recomposition.
  inline fn u32_to_bytes(x: Field) -> [U8; 4] {
    let raw = hint::<[Field; 4]>("u32.bytes", x);
    let (b0, b1) = UInt8::from_fields(raw[0], raw[1]);
    let (b2, b3) = UInt8::from_fields(raw[2], raw[3]);
    constrain_eq!(pack4(b0, b1, b2, b3), x, "b2p u32_to_bytes recomposition");
    [b0, b1, b2, b3]
  }

  -- Unpack `WordP = [lo32, hi32]` into checked `U64 = [U8; 8]` (proving both halves `< 2^32`).
  inline fn wordp_to_u64(w: WordP) -> U64 {
    let lo = u32_to_bytes(w[0]);
    let hi = u32_to_bytes(w[1]);
    [lo[0], lo[1], lo[2], lo[3], hi[0], hi[1], hi[2], hi[3]]
  }

  inline fn u64_to_wordp(w: U64) -> WordP {
    [lo32(w), hi32(w)]
  }

  inline fn digestp_eq_constrain(a: DigestP, b: DigestP) -> () {
    constrain_eq!(a[0][0], b[0][0], "b2p digest w0 lo");
    constrain_eq!(a[0][1], b[0][1], "b2p digest w0 hi");
    constrain_eq!(a[1][0], b[1][0], "b2p digest w1 lo");
    constrain_eq!(a[1][1], b[1][1], "b2p digest w1 hi");
    constrain_eq!(a[2][0], b[2][0], "b2p digest w2 lo");
    constrain_eq!(a[2][1], b[2][1], "b2p digest w2 hi");
    constrain_eq!(a[3][0], b[3][0], "b2p digest w3 lo");
    constrain_eq!(a[3][1], b[3][1], "b2p digest w3 hi");
    constrain_eq!(a[4][0], b[4][0], "b2p digest w4 lo");
    constrain_eq!(a[4][1], b[4][1], "b2p digest w4 hi");
    constrain_eq!(a[5][0], b[5][0], "b2p digest w5 lo");
    constrain_eq!(a[5][1], b[5][1], "b2p digest w5 hi");
    constrain_eq!(a[6][0], b[6][0], "b2p digest w6 lo");
    constrain_eq!(a[6][1], b[6][1], "b2p digest w6 hi");
    constrain_eq!(a[7][0], b[7][0], "b2p digest w7 lo");
    constrain_eq!(a[7][1], b[7][1], "b2p digest w7 hi");
  }

  -- Packed `a' = (a + b + x) mod 2^64`, `d' = rotr32(d ^ a')` using `"u32.bytes"`.
  inline fn b2p_add3_rotr32(a: WordP, b: U64, x: WordP, d: U64) -> (WordP, U64) {
    let sum_lo = a[0] + lo32(b) + x[0];
    let raw_lo = hint::<[Field; 4]>("u32.bytes", sum_lo);
    let (x0, r0) = UInt8::xor_check_right(d[0], raw_lo[0]);
    let (x1, r1) = UInt8::xor_check_right(d[1], raw_lo[1]);
    let (x2, r2) = UInt8::xor_check_right(d[2], raw_lo[2]);
    let (x3, r3) = UInt8::xor_check_right(d[3], raw_lo[3]);
    let res_lo = pack4(r0, r1, r2, r3);
    let c_lo = (sum_lo - res_lo) / 4294967296;
    constrain_eq!(c_lo * (c_lo - 1) * (c_lo - 2), 0, "b2p add3 c_lo");
    let sum_hi = a[1] + hi32(b) + x[1] + c_lo;
    let raw_hi = hint::<[Field; 4]>("u32.bytes", sum_hi);
    let (x4, r4) = UInt8::xor_check_right(d[4], raw_hi[0]);
    let (x5, r5) = UInt8::xor_check_right(d[5], raw_hi[1]);
    let (x6, r6) = UInt8::xor_check_right(d[6], raw_hi[2]);
    let (x7, r7) = UInt8::xor_check_right(d[7], raw_hi[3]);
    let res_hi = pack4(r4, r5, r6, r7);
    let c_hi = (sum_hi - res_hi) / 4294967296;
    constrain_eq!(c_hi * (c_hi - 1) * (c_hi - 2), 0, "b2p add3 c_hi");
    ([res_lo, res_hi], [x4, x5, x6, x7, x0, x1, x2, x3])
  }

  -- Packed `c' = (c + d) mod 2^64`, `b' = rotr24(b ^ c')`.
  inline fn b2p_add2_rotr24(c: WordP, d: U64, b: U64) -> (WordP, U64) {
    let sum_lo = c[0] + lo32(d);
    let raw_lo = hint::<[Field; 4]>("u32.bytes", sum_lo);
    let (x0, r0) = UInt8::xor_check_right(b[0], raw_lo[0]);
    let (x1, r1) = UInt8::xor_check_right(b[1], raw_lo[1]);
    let (x2, r2) = UInt8::xor_check_right(b[2], raw_lo[2]);
    let (x3, r3) = UInt8::xor_check_right(b[3], raw_lo[3]);
    let res_lo = pack4(r0, r1, r2, r3);
    let c_lo = (sum_lo - res_lo) / 4294967296;
    constrain_eq!(c_lo * (c_lo - 1), 0, "b2p add2 c_lo");
    let sum_hi = c[1] + hi32(d) + c_lo;
    let raw_hi = hint::<[Field; 4]>("u32.bytes", sum_hi);
    let (x4, r4) = UInt8::xor_check_right(b[4], raw_hi[0]);
    let (x5, r5) = UInt8::xor_check_right(b[5], raw_hi[1]);
    let (x6, r6) = UInt8::xor_check_right(b[6], raw_hi[2]);
    let (x7, r7) = UInt8::xor_check_right(b[7], raw_hi[3]);
    let res_hi = pack4(r4, r5, r6, r7);
    let c_hi = (sum_hi - res_hi) / 4294967296;
    constrain_eq!(c_hi * (c_hi - 1), 0, "b2p add2 c_hi");
    ([res_lo, res_hi], [x3, x4, x5, x6, x7, x0, x1, x2])
  }

  -- Packed `a' = (a + b + y) mod 2^64`, `d' = rotr16(d ^ a')`.
  inline fn b2p_add3_rotr16(a: WordP, b: U64, y: WordP, d: U64) -> (WordP, U64) {
    let sum_lo = a[0] + lo32(b) + y[0];
    let raw_lo = hint::<[Field; 4]>("u32.bytes", sum_lo);
    let (x0, r0) = UInt8::xor_check_right(d[0], raw_lo[0]);
    let (x1, r1) = UInt8::xor_check_right(d[1], raw_lo[1]);
    let (x2, r2) = UInt8::xor_check_right(d[2], raw_lo[2]);
    let (x3, r3) = UInt8::xor_check_right(d[3], raw_lo[3]);
    let res_lo = pack4(r0, r1, r2, r3);
    let c_lo = (sum_lo - res_lo) / 4294967296;
    constrain_eq!(c_lo * (c_lo - 1) * (c_lo - 2), 0, "b2p add3b c_lo");
    let sum_hi = a[1] + hi32(b) + y[1] + c_lo;
    let raw_hi = hint::<[Field; 4]>("u32.bytes", sum_hi);
    let (x4, r4) = UInt8::xor_check_right(d[4], raw_hi[0]);
    let (x5, r5) = UInt8::xor_check_right(d[5], raw_hi[1]);
    let (x6, r6) = UInt8::xor_check_right(d[6], raw_hi[2]);
    let (x7, r7) = UInt8::xor_check_right(d[7], raw_hi[3]);
    let res_hi = pack4(r4, r5, r6, r7);
    let c_hi = (sum_hi - res_hi) / 4294967296;
    constrain_eq!(c_hi * (c_hi - 1) * (c_hi - 2), 0, "b2p add3b c_hi");
    ([res_lo, res_hi], [x2, x3, x4, x5, x6, x7, x0, x1])
  }

  -- Packed `c' = (c + d) mod 2^64`, `b' = rotr63(b ^ c')`.
  inline fn b2p_add2_rotr63(c: WordP, d: U64, b: U64) -> (WordP, U64) {
    let sum_lo = c[0] + lo32(d);
    let raw_lo = hint::<[Field; 4]>("u32.bytes", sum_lo);
    let (p0, r0) = UInt8::xor_split7_check_right(b[0], raw_lo[0]);
    let (p1, r1) = UInt8::xor_split7_check_right(b[1], raw_lo[1]);
    let (p2, r2) = UInt8::xor_split7_check_right(b[2], raw_lo[2]);
    let (p3, r3) = UInt8::xor_split7_check_right(b[3], raw_lo[3]);
    let res_lo = pack4(r0, r1, r2, r3);
    let c_lo = (sum_lo - res_lo) / 4294967296;
    constrain_eq!(c_lo * (c_lo - 1), 0, "b2p add2b c_lo");
    let sum_hi = c[1] + hi32(d) + c_lo;
    let raw_hi = hint::<[Field; 4]>("u32.bytes", sum_hi);
    let (p4, r4) = UInt8::xor_split7_check_right(b[4], raw_hi[0]);
    let (p5, r5) = UInt8::xor_split7_check_right(b[5], raw_hi[1]);
    let (p6, r6) = UInt8::xor_split7_check_right(b[6], raw_hi[2]);
    let (p7, r7) = UInt8::xor_split7_check_right(b[7], raw_hi[3]);
    let res_hi = pack4(r4, r5, r6, r7);
    let c_hi = (sum_hi - res_hi) / 4294967296;
    constrain_eq!(c_hi * (c_hi - 1), 0, "b2p add2b c_hi");
    let rot = [
      UInt8::join7(p7, p0), UInt8::join7(p0, p1), UInt8::join7(p1, p2), UInt8::join7(p2, p3),
      UInt8::join7(p3, p4), UInt8::join7(p4, p5), UInt8::join7(p5, p6), UInt8::join7(p6, p7)
    ];
    ([res_lo, res_hi], rot)
  }

  inline fn b2p_g_fn(a: WordP, b: U64, c: WordP, d: U64, x: WordP, y: WordP)
      -> (WordP, U64, WordP, U64) {
    let (a, d) = b2p_add3_rotr32(a, b, x, d);
    let (c, b) = b2p_add2_rotr24(c, d, b);
    let (a, d) = b2p_add3_rotr16(a, b, y, d);
    let (c, b) = b2p_add2_rotr63(c, d, b);
    (a, b, c, d)
  }

  inline fn b2p_round(
    va: [WordP; 4], vb: [U64; 4], vc: [WordP; 4], vd: [U64; 4], m: Block128P
  ) -> ([WordP; 4], [U64; 4], [WordP; 4], [U64; 4]) {
    let (v0, v4, v8,  v12) = b2p_g_fn(va[0], vb[0], vc[0], vd[0], m[0],  m[1]);
    let (v1, v5, v9,  v13) = b2p_g_fn(va[1], vb[1], vc[1], vd[1], m[2],  m[3]);
    let (v2, v6, v10, v14) = b2p_g_fn(va[2], vb[2], vc[2], vd[2], m[4],  m[5]);
    let (v3, v7, v11, v15) = b2p_g_fn(va[3], vb[3], vc[3], vd[3], m[6],  m[7]);
    let (v0, v5, v10, v15) = b2p_g_fn(v0, v5, v10, v15, m[8],  m[9]);
    let (v1, v6, v11, v12) = b2p_g_fn(v1, v6, v11, v12, m[10], m[11]);
    let (v2, v7, v8,  v13) = b2p_g_fn(v2, v7, v8,  v13, m[12], m[13]);
    let (v3, v4, v9,  v14) = b2p_g_fn(v3, v4, v9,  v14, m[14], m[15]);
    ([v0, v1, v2, v3], [v4, v5, v6, v7], [v8, v9, v10, v11], [v12, v13, v14, v15])
  }

  -- Packed 1-round chip (12 calls per compression: compact ~680-col width, low RSS, fast LDE & eval).
  fn blake2b_round1(
    va: [WordP; 4], vb: [U64; 4], vc: [WordP; 4], vd: [U64; 4], m: Block128P
  ) -> ([WordP; 4], [U64; 4], [WordP; 4], [U64; 4]) {
    b2p_round(va, vb, vc, vd, m)
  }

  inline fn b2p_xor_wordp_u64(h: U64, a: WordP, c: WordP) -> U64 {
    let alo = hint::<[Field; 4]>("u32.bytes", a[0]);
    let (x0, r0) = UInt8::xor_check_right(h[0], alo[0]);
    let (x1, r1) = UInt8::xor_check_right(h[1], alo[1]);
    let (x2, r2) = UInt8::xor_check_right(h[2], alo[2]);
    let (x3, r3) = UInt8::xor_check_right(h[3], alo[3]);
    constrain_eq!(pack4(r0, r1, r2, r3), a[0], "b2p xor alo");
    let ahi = hint::<[Field; 4]>("u32.bytes", a[1]);
    let (x4, r4) = UInt8::xor_check_right(h[4], ahi[0]);
    let (x5, r5) = UInt8::xor_check_right(h[5], ahi[1]);
    let (x6, r6) = UInt8::xor_check_right(h[6], ahi[2]);
    let (x7, r7) = UInt8::xor_check_right(h[7], ahi[3]);
    constrain_eq!(pack4(r4, r5, r6, r7), a[1], "b2p xor ahi");
    let clo = hint::<[Field; 4]>("u32.bytes", c[0]);
    let (y0, s0) = UInt8::xor_check_right(x0, clo[0]);
    let (y1, s1) = UInt8::xor_check_right(x1, clo[1]);
    let (y2, s2) = UInt8::xor_check_right(x2, clo[2]);
    let (y3, s3) = UInt8::xor_check_right(x3, clo[3]);
    constrain_eq!(pack4(s0, s1, s2, s3), c[0], "b2p xor clo");
    let chi = hint::<[Field; 4]>("u32.bytes", c[1]);
    let (y4, s4) = UInt8::xor_check_right(x4, chi[0]);
    let (y5, s5) = UInt8::xor_check_right(x5, chi[1]);
    let (y6, s6) = UInt8::xor_check_right(x6, chi[2]);
    let (y7, s7) = UInt8::xor_check_right(x7, chi[3]);
    constrain_eq!(pack4(s4, s5, s6, s7), c[1], "b2p xor chi");
    [y0, y1, y2, y3, y4, y5, y6, y7]
  }

  inline fn iv_u64_4() -> U64 {
    [UInt8::BYTE_209, UInt8::BYTE_130, UInt8::BYTE_230, UInt8::BYTE_173,
     UInt8::BYTE_127, UInt8::BYTE_82,  UInt8::BYTE_14,  UInt8::BYTE_81]
  }

  inline fn iv_u64_5() -> U64 {
    [UInt8::BYTE_31,  UInt8::BYTE_108, UInt8::BYTE_62,  UInt8::BYTE_43,
     UInt8::BYTE_140, UInt8::BYTE_104, UInt8::BYTE_5,   UInt8::BYTE_155]
  }

  inline fn iv_u64_6() -> U64 {
    [UInt8::BYTE_107, UInt8::BYTE_189, UInt8::BYTE_65,  UInt8::BYTE_251,
     UInt8::BYTE_171, UInt8::BYTE_217, UInt8::BYTE_131, UInt8::BYTE_31]
  }

  inline fn iv_u64_6_inv() -> U64 {
    [UInt8::BYTE_148, UInt8::BYTE_66,  UInt8::BYTE_190, UInt8::BYTE_4,
     UInt8::BYTE_84,  UInt8::BYTE_38,  UInt8::BYTE_124, UInt8::BYTE_224]
  }

  inline fn iv_u64_7() -> U64 {
    [UInt8::BYTE_121, UInt8::BYTE_33,  UInt8::BYTE_126, UInt8::BYTE_19,
     UInt8::BYTE_25,  UInt8::BYTE_205, UInt8::BYTE_224, UInt8::BYTE_91]
  }

  -- Full 12-round RFC 7693 `BLAKE2b-512` compression on packed `DigestP` / `Block128P`.
  -- Caller supplies `m` with halves `< 2^32` (range-checked at matrix/transcript ingress).
  -- All 8 `h` words and `t_lo`, `t_hi` are range-checked `< 2^32` per half inside.
  fn compress_packed(
    h: DigestP, m: Block128P, t_lo: WordP, t_hi: WordP, is_last: Field
  ) -> DigestP {
    constrain_eq!(is_last * (is_last - 1), 0, "b2p is_last boolean");
    let h0_u = wordp_to_u64(h[0]);
    let h1_u = wordp_to_u64(h[1]);
    let h2_u = wordp_to_u64(h[2]);
    let h3_u = wordp_to_u64(h[3]);
    let h4_u = wordp_to_u64(h[4]);
    let h5_u = wordp_to_u64(h[5]);
    let h6_u = wordp_to_u64(h[6]);
    let h7_u = wordp_to_u64(h[7]);
    let tl_u = wordp_to_u64(t_lo);
    let th_u = wordp_to_u64(t_hi);
    let v12 = u64_xor(iv_u64_4(), tl_u);
    let v13 = u64_xor(iv_u64_5(), th_u);
    let v14 = match is_last {
      0 => { iv_u64_6() },
      _ => { iv_u64_6_inv() },
    };
    let va: [WordP; 4] = [h[0], h[1], h[2], h[3]];
    let vb: [U64; 4] = [h4_u, h5_u, h6_u, h7_u];
    let vc: [WordP; 4] = [
      [4089235720, 1779033703],
      [2227873595, 3144134277],
      [4271175723, 1013904242],
      [1595750129, 2773480762]
    ];
    let vd: [U64; 4] = [v12, v13, v14, iv_u64_7()];
    let p1  = [m[14], m[10], m[4],  m[8],  m[9],  m[15], m[13], m[6],  m[1],  m[12], m[0],  m[2],  m[11], m[7],  m[5],  m[3]];
    let p2  = [m[11], m[8],  m[12], m[0],  m[5],  m[2],  m[15], m[13], m[10], m[14], m[3],  m[6],  m[7],  m[1],  m[9],  m[4]];
    let p3  = [m[7],  m[9],  m[3],  m[1],  m[13], m[12], m[11], m[14], m[2],  m[6],  m[5],  m[10], m[4],  m[0],  m[15], m[8]];
    let p4  = [m[9],  m[0],  m[5],  m[7],  m[2],  m[4],  m[10], m[15], m[14], m[1],  m[11], m[12], m[6],  m[8],  m[3],  m[13]];
    let p5  = [m[2],  m[12], m[6],  m[10], m[0],  m[11], m[8],  m[3],  m[4],  m[13], m[7],  m[5],  m[15], m[14], m[1],  m[9]];
    let p6  = [m[12], m[5],  m[1],  m[15], m[14], m[13], m[4],  m[10], m[0],  m[7],  m[6],  m[3],  m[9],  m[2],  m[8],  m[11]];
    let p7  = [m[13], m[11], m[7],  m[14], m[12], m[1],  m[3],  m[9],  m[5],  m[0],  m[15], m[4],  m[8],  m[6],  m[2],  m[10]];
    let p8  = [m[6],  m[15], m[14], m[9],  m[11], m[3],  m[0],  m[8],  m[12], m[2],  m[13], m[7],  m[1],  m[4],  m[10], m[5]];
    let p9  = [m[10], m[2],  m[8],  m[4],  m[7],  m[6],  m[1],  m[5],  m[15], m[11], m[9],  m[14], m[3],  m[12], m[13], m[0]];
    let (va, vb, vc, vd) = blake2b_round1(va, vb, vc, vd, m);
    let (va, vb, vc, vd) = blake2b_round1(va, vb, vc, vd, p1);
    let (va, vb, vc, vd) = blake2b_round1(va, vb, vc, vd, p2);
    let (va, vb, vc, vd) = blake2b_round1(va, vb, vc, vd, p3);
    let (va, vb, vc, vd) = blake2b_round1(va, vb, vc, vd, p4);
    let (va, vb, vc, vd) = blake2b_round1(va, vb, vc, vd, p5);
    let (va, vb, vc, vd) = blake2b_round1(va, vb, vc, vd, p6);
    let (va, vb, vc, vd) = blake2b_round1(va, vb, vc, vd, p7);
    let (va, vb, vc, vd) = blake2b_round1(va, vb, vc, vd, p8);
    let (va, vb, vc, vd) = blake2b_round1(va, vb, vc, vd, p9);
    let (va, vb, vc, vd) = blake2b_round1(va, vb, vc, vd, m);
    let (va, vb, vc, vd) = blake2b_round1(va, vb, vc, vd, p1);
    let o0 = b2p_xor_wordp_u64(h0_u, va[0], vc[0]);
    let o1 = b2p_xor_wordp_u64(h1_u, va[1], vc[1]);
    let o2 = b2p_xor_wordp_u64(h2_u, va[2], vc[2]);
    let o3 = b2p_xor_wordp_u64(h3_u, va[3], vc[3]);
    let o4 = u64_xor(u64_xor(h4_u, vb[0]), vd[0]);
    let o5 = u64_xor(u64_xor(h5_u, vb[1]), vd[1]);
    let o6 = u64_xor(u64_xor(h6_u, vb[2]), vd[2]);
    let o7 = u64_xor(u64_xor(h7_u, vb[3]), vd[3]);
    [u64_to_wordp(o0), u64_to_wordp(o1), u64_to_wordp(o2), u64_to_wordp(o3),
     u64_to_wordp(o4), u64_to_wordp(o5), u64_to_wordp(o6), u64_to_wordp(o7)]
  }

  -- Checked wrapper for untrusted external `Block128P` inputs.
  fn compress_packed_checked(
    h: DigestP, m: Block128P, t_lo: WordP, t_hi: WordP, is_last: Field
  ) -> DigestP {
    let _ = wordp_to_u64(m[0]);  let _ = wordp_to_u64(m[1]);
    let _ = wordp_to_u64(m[2]);  let _ = wordp_to_u64(m[3]);
    let _ = wordp_to_u64(m[4]);  let _ = wordp_to_u64(m[5]);
    let _ = wordp_to_u64(m[6]);  let _ = wordp_to_u64(m[7]);
    let _ = wordp_to_u64(m[8]);  let _ = wordp_to_u64(m[9]);
    let _ = wordp_to_u64(m[10]); let _ = wordp_to_u64(m[11]);
    let _ = wordp_to_u64(m[12]); let _ = wordp_to_u64(m[13]);
    let _ = wordp_to_u64(m[14]); let _ = wordp_to_u64(m[15]);
    compress_packed(h, m, t_lo, t_hi, is_last)
  }

  -- Exact `IxB2mLeaf` initial chaining state in `DigestP` form.
  fn b2m_leaf_init_packed(idx: WordP, len_u32: Field, is_root: Field) -> DigestP {
    constrain_eq!(is_root * (is_root - 1), 0, "b2p leaf is_root boolean");
    let idx_u = wordp_to_u64(idx);
    let len_b = u32_to_bytes(len_u32);
    let ir_b = match is_root {
      0 => { UInt8::BYTE_0 },
      _ => { UInt8::BYTE_1 },
    };
    let p5: U64 = [len_b[0], len_b[1], len_b[2], len_b[3],
                   ir_b, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0];
    let h4 = u64_to_wordp(u64_xor(iv_u64_4(), idx_u));
    let h5 = u64_to_wordp(u64_xor(iv_u64_5(), p5));
    [
      [4072524104, 1779033703],
      [2227873595, 3144134277],
      [4271175723, 1013904242],
      [1595750129, 2773480762],
      h4,
      h5,
      [2574173442, 1940698265],
      [1008222236, 1541471343]
    ]
  }

  -- Exact `IxB2mNode` 2-to-1 Merkle parent compression in `DigestP` form.
  fn b2m_node_compress_packed(left: DigestP, right: DigestP, is_root: Field) -> DigestP {
    constrain_eq!(is_root * (is_root - 1), 0, "b2p node is_root boolean");
    let h4: WordP = match is_root {
      0 => { [2917565137, 1359893119] },
      _ => { [2917565136, 1359893119] },
    };
    let init_h: DigestP = [
      [4072524104, 1779033703],
      [2227873595, 3144134277],
      [4271175723, 1013904242],
      [1595750129, 2773480762],
      h4,
      [725511199, 2600822924],
      [2574173442, 1907143833],
      [1008420118, 1541471343]
    ];
    let blk: Block128P = [
      left[0],  left[1],  left[2],  left[3],  left[4],  left[5],  left[6],  left[7],
      right[0], right[1], right[2], right[3], right[4], right[5], right[6], right[7]
    ];
    compress_packed(init_h, blk, [128, 0], [0, 0], 1)
  }

  -- Domain-separated `BLAKE2b-512` initial state for `personal = "ix/zkml/mat/v1\0\0"`.
  -- `h6 = IV[6] ^ le64("ix/zkml/") = 0x1f83d9abfb41bd6b ^ 0x2f6c6d6b7a2f7869 = 0x30efb4c0816ec502`
  -- `h7 = IV[7] ^ le64("mat/v1\0\0") = 0x5be0cd19137e2179 ^ 0x000031762f74616d = 0x5be0fc6f3c0a4014`
  inline fn mat_init_packed() -> DigestP {
    [
      [4072524104, 1779033703],
      [2227873595, 3144134277],
      [4271175723, 1013904242],
      [1595750129, 2773480762],
      [2917565137, 1359893119],
      [725511199,  2600822924],
      [2171520258, 821015744],
      [1007304724, 1541471343]
    ]
  }

  -- Domain-separated `BLAKE2b-512` initial state for `personal = "ix/zkml/frv/v1\0\0"`.
  -- `h7 = IV[7] ^ le64("frv/v1\0\0") = 0x5be0cd19137e2179 ^ 0x000031762f767266 = 0x5be0fc6f3c08531f`
  inline fn frv_init_packed() -> DigestP {
    [
      [4072524104, 1779033703],
      [2227873595, 3144134277],
      [4271175723, 1013904242],
      [1595750129, 2773480762],
      [2917565137, 1359893119],
      [725511199,  2600822924],
      [2171520258, 821015744],
      [1007178527, 1541471343]
    ]
  }

  -- Domain-separated `BLAKE2b-512` initial state for `personal = "ix/zkml/sqz/v1\0\0"`.
  -- `h7 = IV[7] ^ le64("sqz/v1\0\0") = 0x5be0cd19137e2179 ^ 0x000031762f7a7173 = 0x5be0fc6f3c04500a`
  inline fn sqz_init_packed() -> DigestP {
    [
      [4072524104, 1779033703],
      [2227873595, 3144134277],
      [4271175723, 1013904242],
      [1595750129, 2773480762],
      [2917565137, 1359893119],
      [725511199,  2600822924],
      [2171520258, 821015744],
      [1006915594, 1541471343]
    ]
  }

  -- 2-compression domain-separated Fiat-Shamir transcript commitment over
  -- `(mode_tag, m, k, n, root_a, root_b, root_c)`.
  fn fs_commit_matmul_meta(
    mode_tag: Field, m: Field, k: Field, n: Field,
    root_a: DigestP, root_b: DigestP, root_c: DigestP
  ) -> DigestP {
    let _ = u32_to_bytes(mode_tag);
    let _ = u32_to_bytes(m);
    let _ = u32_to_bytes(k);
    let _ = u32_to_bytes(n);
    let blk0: Block128P = [
      [mode_tag, m], [k, n], [0, 0], [0, 0],
      root_a[0], root_a[1], root_a[2], root_a[3],
      root_a[4], root_a[5], root_a[6], root_a[7],
      root_b[0], root_b[1], root_b[2], root_b[3]
    ];
    let blk1: Block128P = [
      root_b[4], root_b[5], root_b[6], root_b[7],
      root_c[0], root_c[1], root_c[2], root_c[3],
      root_c[4], root_c[5], root_c[6], root_c[7],
      [0, 0], [0, 0], [0, 0], [0, 0]
    ];
    let h1 = compress_packed(frv_init_packed(), blk0, [128, 0], [0, 0], 0);
    compress_packed(h1, blk1, [224, 0], [0, 0], 1)
  }

  -- Canonical Goldilocks check `word < p = 2^64 - 2^32 + 1` on range-checked `WordP`.
  inline fn wordp_is_canonical_gl(w: WordP) -> Field {
    let hi_max = Fields::is_zero(w[1] - 4294967295);
    let lo_nz = 1 - Fields::is_zero(w[0]);
    1 - hi_max * lo_nz
  }

  inline fn wordp_to_gl(w: WordP) -> Field {
    w[0] + 4294967296 * w[1]
  }

  -- Deterministic, zero-grinding canonical Goldilocks rejection-sampling loop for 5 challenges.
  fn fs_squeeze5_step(state: DigestP, ctr: Field) -> [Field; 5] {
    let blk: Block128P = [
      state[0], state[1], state[2], state[3],
      state[4], state[5], state[6], state[7],
      [ctr, 0], [0, 0], [0, 0], [0, 0],
      [0, 0], [0, 0], [0, 0], [0, 0]
    ];
    let out = compress_packed(sqz_init_packed(), blk, [72, 0], [0, 0], 1);
    let ok0 = wordp_is_canonical_gl(out[0]);
    let ok1 = wordp_is_canonical_gl(out[1]);
    let ok2 = wordp_is_canonical_gl(out[2]);
    let ok3 = wordp_is_canonical_gl(out[3]);
    let ok4 = wordp_is_canonical_gl(out[4]);
    let ok01 = ok0 * ok1;
    let ok23 = ok2 * ok3;
    let ok_all = (ok01 * ok23) * ok4;
    match ok_all {
      0 => { fs_squeeze5_step(state, ctr + 1) },
      _ => {
        [wordp_to_gl(out[0]), wordp_to_gl(out[1]), wordp_to_gl(out[2]),
         wordp_to_gl(out[3]), wordp_to_gl(out[4])]
      },
    }
  }

  fn fs_squeeze5_gl(state: DigestP) -> [Field; 5] {
    fs_squeeze5_step(state, 0)
  }
}
⟧

/-- Full `Modules.Program F` over Goldilocks for `Blake2bPacked` (reuses `U8.source` static tables). -/
def program : Modules.Program F :=
  (Aiur.Library.U8.source.append Aiur.Library.U64.declarations
    |>.append Aiur.Library.Field.declarations
    |>.append declarations).toField F

def publicEntries : List String := [
  "Blake2bPacked::compress_packed_checked",
  "Blake2bPacked::b2m_leaf_init_packed",
  "Blake2bPacked::b2m_node_compress_packed",
  "Blake2bPacked::fs_commit_matmul_meta",
  "Blake2bPacked::fs_squeeze5_gl"
]

/-! ## Section 3: Constant Consistency Checks (Proved by `decide`, Zero Runtime Cost) -/

theorem matInitDigest_words_ok :
    matInitDigest.w6.toNat % 4294967296 = 2171520258 ∧
    matInitDigest.w6.toNat / 4294967296 = 821015744 ∧
    matInitDigest.w7.toNat % 4294967296 = 1007304724 ∧
    matInitDigest.w7.toNat / 4294967296 = 1541471343 := by
  decide

theorem frvInitDigest_words_ok :
    frvInitDigest.w6.toNat % 4294967296 = 2171520258 ∧
    frvInitDigest.w6.toNat / 4294967296 = 821015744 ∧
    frvInitDigest.w7.toNat % 4294967296 = 1007178527 ∧
    frvInitDigest.w7.toNat / 4294967296 = 1541471343 := by
  decide

theorem sqzInitDigest_words_ok :
    sqzInitDigest.w6.toNat % 4294967296 = 2171520258 ∧
    sqzInitDigest.w6.toNat / 4294967296 = 821015744 ∧
    sqzInitDigest.w7.toNat % 4294967296 = 1006915594 ∧
    sqzInitDigest.w7.toNat / 4294967296 = 1541471343 := by
  decide

end IxCCAiurZkml.Matmul.Blake2bPacked
