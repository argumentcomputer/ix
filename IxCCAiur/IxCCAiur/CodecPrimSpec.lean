import IxCCAiur.WitnessIO
import IxCCAiur.World
import Aiur.Library.U8
import Aiur.Library.List
import Aiur.Library.Bytes
import Aiur.Library.Field.BN254
import Aiur.Library.Field.BLS12381.Prime

/-! # Standalone Operational `EvalFn` Contracts for Generic Binary Stream & Varint Codec Chips (`IxCCAiur.CodecPrimSpec`)

Certified zero-TCB compiler-intrinsic contracts for the generic binary stream and TagN varint
codec precompile chips (`IxCodec::*`) directly over `Aiur.Generic.SourceSemantics.EvalFn` and
`WitnessIO.ByteStreamRel`, with zero dependency on `IxVM`, `IxVMRefinement`, or `IxCK`, and
zero new fixed lookup tables (reusing only existing `UInt8::{from_field, from_fields, to_field,
bit_decomposition, raw_lt, raw_add}` and `Bytes::Stream`).

Every decoding chip returns native 1-column `Field` scalars (`lo56 < 2^56`, `hi8 < 256`,
representing `val = lo56 + 2^56 * hi8 < 2^64`) rather than multi-column `UInt64` arrays:

1. **Pure Lean Reference Codec Specifications & Algebraic Lemmas**:
   - `split56`, `packU32LE`, `packLE`, `tagR1`..`tagR5`, `decodeU64LE`, `decodeTagNWide`,
     `decodeTagNTail`, `decodeTagN0`, `decodeTagN2`, `decodeTagN4`, `decodeAddr32`,
     `takeBytesSlice`, `skipBytesN`, `encodeU32LE`, `encodeTagN`, `encodeTagN0`, `encodeTagN4`.
   - Exact bit-decomposition, 8-byte carry-chain addition (`R5 + x < 2^64`), 8-byte unrolled
     slice/skip, and encode/decode roundtrip lemmas.
2. **Standalone Formal Aiur Module `IxCodec` (`codecPrimModule : Aiur.Modules.Program Nat`)**:
   - Strictly plain (`Lower.isPlainExpr = true`, zero `.global`, zero `.control`), low-width
     (`W1 ≤ 48`, max degree ≤ 4), reusing only existing `UInt8` maps and `Bytes::Stream`:
     - `IxCodec::read_tag0` (`ixvm.codec.read_tag0`): fast-path `b < 128` in 1 row
     - `IxCodec::read_tag2` (`ixvm.codec.read_tag2`): single `UInt8::bit_decomposition` lookup
     - `IxCodec::read_tag4` (`ixvm.codec.read_tag4`): single `UInt8::bit_decomposition` lookup
     - `IxCodec::read_u64_le` (`ixvm.codec.read_u64_le`): unrolled `n ∈ {2, 3, 4, 8}` LE unpack
     - `IxCodec::read_addr32` (`ixvm.codec.read_addr32`): 1-row 32-byte unrolled unpack into `[Field; 8]`
     - `IxCodec::read_bytes_slice` (`ixvm.codec.read_bytes_slice`): 8-byte unrolled take
     - `IxCodec::skip_bytes_n` (`ixvm.codec.skip_bytes_n`): 8-byte unrolled zero-alloc skip
     - `IxCodec::write_u32_le` (`ixvm.codec.write_u32_le`): 1-row 4-byte LE serializer
     - `IxCodec::write_tag0` (`ixvm.codec.write_tag0`) & `IxCodec::write_tag4` (`ixvm.codec.write_tag4`):
       1-row fast-path serializers covering the full `[0, 2^56)` range
     - `IxCodec::split_56_8_to_32_32`: exact 1-row `(lo56, hi8) → (lo32, hi32)` projection helper.
3. **Decidably Checkable World Verification (`checkCodecPrimWorld`)**:
   - Verifies existing `UInt8` tables/maps (`checkCodecPrimBaseTables`), `UInt8` inline wrappers
     (`checkCodecPrimBaseFns`), and all 17 elaborated `IxCodec::*` functions
     (`checkCodecPrimFunctions`) over any prime field satisfying `Gadgets.FieldCompatible F`.
4. **Complete Operational `EvalFn` Contracts (`CodecPrimContracts`)**:
   - Discharged directly from `checkCodecPrimWorld` (`ofCheck`, `ofCheckGoldilocks`,
     `ofCheckBN254`, `ofCheckBLS12381`), verified with `#guard smokeCheckCodecPrimElab == "ok"`
     and kernel-checked `#print axioms` fences.

Strictly pure Lean 4, total (zero `partial`), zero `sorry`, zero `admit`, zero `axiom`,
zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CodecPrimSpec

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit vE litE letE seqE matchE callE addE subE assertion
   isPlainExpr isPlainList isPlainArms isPlainExpr_map)
open IxCC.AiurBackend.Gadgets
  (FieldCompatible goldilocks_fieldCompatible WorldHasFn
   no_evalExit_of_plain evalFn_plain_inv
   evalExpr_literal_inv evalExpr_var_inv evalExpr_binary_inv
   evalExpr_call_inv evalExpr_call1_inv evalExpr_call2_inv
   evalExpr_tuple2_inv evalExpr_array8_inv evalExpr_let_wildcard_inv
   evalExpr_let_bind_inv evalExpr_let_tuple2_inv evalExpr_let_array8_inv
   evalExpr_let_tuple4_inv evalExpr_assertEq_inv evalExpr_hint_inv)
open IxCC.AiurBackend.TypedGadgets (evalExpr_call3_inv)
open IxCC.AiurBackend.World
  (checkNoFunction checkMap checkTable
   checkNoFunction_sound checkMap_sound checkTable_sound worldHasFn_of_check)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN evalFnN_plain_inv
   evalExprN_literal_inv evalExprN_var_inv evalExprN_let_bind_inv
   evalExprN_let_wildcard_inv evalExprN_call_inv evalExprN_store_inv
   evalExprN_load_inv evalExprN_binary_inv)
open IxCC.AiurBackend.Blake3Spec
  (byteStreamEnum byteStreamEnum_ctor bv bv_ofNat byte_lt toNat_ofNat_lt
   evalExpr_var_eq evalExpr_load_inv evalExpr_store_inv evalExpr_match_inv
   selectArm_nil_inv selectArm_cons_inv evalExpr_match_lit_wild_inv
   binop_add binop_sub binop_mul)
open IxCC.AiurBackend.WitnessIO
  (u8Ty byteStreamTy ByteStreamRel)

/-! ## Section 1: Pure Lean Reference Codec Specs & Algebraic Lemmas -/

/-- Full 64-bit unsigned bound `2^64`. -/
def u64Limit : Nat := 18446744073709551616

theorem u64Limit_eq : u64Limit = 2 ^ 64 := rfl

theorem natLimit_eq : natLimit = 2 ^ 56 := rfl

/-- Canonical `(lo56, hi8)` split of an unsigned integer `< 2^64` into one 56-bit `Field`
scalar `lo56 < 2^56` and one top byte `hi8 < 256`. -/
def split56 (v : Nat) : Nat × Nat :=
  (v % natLimit, v / natLimit)

theorem split56_spec {v : Nat} (hv : v < u64Limit) :
    (split56 v).1 < natLimit ∧ (split56 v).2 < 256 ∧
    (split56 v).1 + natLimit * (split56 v).2 = v := by
  unfold split56 natLimit u64Limit at *
  omega

theorem split56_of_lt {v : Nat} (hv : v < natLimit) :
    split56 v = (v, 0) := by
  unfold split56
  simp [Nat.mod_eq_of_lt hv, Nat.div_eq_of_lt hv]

/-- Pack 4 little-endian bytes into one 32-bit `Nat < 2^32`. -/
def packU32LE (b0 b1 b2 b3 : UInt8) : Nat :=
  b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat

theorem packU32LE_lt (b0 b1 b2 b3 : UInt8) : packU32LE b0 b1 b2 b3 < 4294967296 := by
  unfold packU32LE
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  omega

/-- Pack an arbitrary little-endian byte list into a `Nat`. -/
def packLE : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * packLE rest

theorem packLE_2 (b0 b1 : UInt8) : packLE [b0, b1] = b0.toNat + 256 * b1.toNat := by
  simp [packLE]

theorem packLE_3 (b0 b1 b2 : UInt8) :
    packLE [b0, b1, b2] = b0.toNat + 256 * b1.toNat + 65536 * b2.toNat := by
  simp [packLE]; omega

theorem packLE_4 (b0 b1 b2 b3 : UInt8) :
    packLE [b0, b1, b2, b3] = packU32LE b0 b1 b2 b3 := by
  simp [packLE, packU32LE]; omega

theorem packLE_8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    packLE [b0, b1, b2, b3, b4, b5, b6, b7] =
      (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat +
       4294967296 * b4.toNat + 1099511627776 * b5.toNat + 281474976710656 * b6.toNat) +
      natLimit * b7.toNat := by
  simp [packLE, natLimit]; omega

theorem packLE_7_lt (b0 b1 b2 b3 b4 b5 b6 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) :
    b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 +
    4294967296 * b4 + 1099511627776 * b5 + 281474976710656 * b6 < natLimit := by
  unfold natLimit; omega

/-- Pure reference decoder for `ixvm.codec.read_u64_le`: unrolled `n ∈ {2, 3, 4, 8}`. -/
def decodeU64LE (n : Nat) (bs : List UInt8) : Option (Nat × List UInt8) :=
  match n, bs with
  | 2, b0 :: b1 :: rest => some (packLE [b0, b1], rest)
  | 3, b0 :: b1 :: b2 :: rest => some (packLE [b0, b1, b2], rest)
  | 4, b0 :: b1 :: b2 :: b3 :: rest => some (packLE [b0, b1, b2, b3], rest)
  | 8, b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    some (packLE [b0, b1, b2, b3, b4, b5, b6, b7], rest)
  | _, _ => none

theorem decodeU64LE_lt {n : Nat} {bs : List UInt8} {v : Nat} {rest : List UInt8}
    (h : decodeU64LE n bs = some (v, rest)) : v < u64Limit := by
  unfold decodeU64LE at h
  split at h
  · next b0 b1 _ =>
    cases h
    have h0 := b0.toNat_lt; have h1 := b1.toNat_lt
    simp only [packLE_2, u64Limit]; omega
  · next b0 b1 b2 _ =>
    cases h
    have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt
    simp only [packLE_3, u64Limit]; omega
  · next b0 b1 b2 b3 _ =>
    cases h
    have h4 := packU32LE_lt b0 b1 b2 b3
    rw [packLE_4]; unfold u64Limit; omega
  · next b0 b1 b2 b3 b4 b5 b6 b7 _ =>
    cases h
    have h7 := packLE_7_lt b0.toNat b1.toNat b2.toNat b3.toNat b4.toNat b5.toNat b6.toNat
      b0.toNat_lt b1.toNat_lt b2.toNat_lt b3.toNat_lt b4.toNat_lt b5.toNat_lt b6.toNat_lt
    have hb7 := b7.toNat_lt
    rw [packLE_8]; unfold natLimit u64Limit at *; omega
  · cases h

/-- Universal TagN rung boundaries parameterized by `h = 2^(6 - f)` (`h ∈ {64, 16, 4}`). -/
def tagR1 (h : Nat) : Nat := 2 * h
def tagR2 (h : Nat) : Nat := 2 * h + 256 * h
def tagR3 (h : Nat) : Nat := tagR2 h + 65536
def tagR4 (h : Nat) : Nat := tagR3 h + 16777216
def tagR5 (h : Nat) : Nat := tagR4 h + 4294967296

theorem tagR_values :
    tagR1 64 = 128 ∧ tagR2 64 = 16512 ∧ tagR3 64 = 82048 ∧ tagR4 64 = 16859264 ∧ tagR5 64 = 4311826560 ∧
    tagR1 16 = 32 ∧ tagR2 16 = 4128 ∧ tagR3 16 = 69664 ∧ tagR4 16 = 16846880 ∧ tagR5 16 = 4311814176 ∧
    tagR1 4 = 8 ∧ tagR2 4 = 1032 ∧ tagR3 4 = 66568 ∧ tagR4 4 = 16843784 ∧ tagR5 4 = 4311811080 := by
  decide

/-- Pure reference decoder for multi-byte TagN wide rungs (`c ∈ {0, 1, 2, 3}`). -/
def decodeTagNWide (c h : Nat) (bs : List UInt8) : Option (Nat × List UInt8) :=
  match c with
  | 0 => (decodeU64LE 2 bs).map fun (x, r) => (tagR2 h + x, r)
  | 1 => (decodeU64LE 3 bs).map fun (x, r) => (tagR3 h + x, r)
  | 2 => (decodeU64LE 4 bs).map fun (x, r) => (tagR4 h + x, r)
  | 3 =>
    match decodeU64LE 8 bs with
    | some (x, r) => if tagR5 h + x < u64Limit then some (tagR5 h + x, r) else none
    | none => none
  | _ => none

/-- Pure reference decoder for TagN multi-byte tail (`q` above the inline rung). -/
def decodeTagNTail (q h : Nat) (bs : List UInt8) : Option (Nat × List UInt8) :=
  if q < h then
    match bs with
    | [] => none
    | lo :: rest => some (tagR1 h + 256 * q + lo.toNat, rest)
  else
    decodeTagNWide (q - h) h bs

/-- Pure reference decoder for `TagN(0)` (`f = 0`, `h = 64`). -/
def decodeTagN0 : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: rest =>
    if b.toNat < 128 then some (b.toNat, rest)
    else decodeTagNTail (b.toNat - 128) 64 rest

/-- Pure reference decoder for `TagN(2)` (`f = 2`, `h = 16`), returning `(flag, val, rest)`. -/
def decodeTagN2 : List UInt8 → Option (Nat × Nat × List UInt8)
  | [] => none
  | b :: rest =>
    let flag := b.toNat / 64
    let payload := b.toNat % 64
    if payload < 32 then some (flag, payload, rest)
    else (decodeTagNTail (payload - 32) 16 rest).map fun (v, r) => (flag, v, r)

/-- Pure reference decoder for `TagN(4)` (`f = 4`, `h = 4`), returning `(flag, val, rest)`. -/
def decodeTagN4 : List UInt8 → Option (Nat × Nat × List UInt8)
  | [] => none
  | b :: rest =>
    let flag := b.toNat / 16
    let payload := b.toNat % 16
    if payload < 8 then some (flag, payload, rest)
    else (decodeTagNTail (payload - 8) 4 rest).map fun (v, r) => (flag, v, r)

/-- Pure reference decoder for 32-byte address unpack into 8 LE `UInt32` words. -/
def decodeAddr32 (bs : List UInt8) : Option (List Nat × List UInt8) :=
  match bs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
    b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 ::
    b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 ::
    b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: rest =>
    some ([packU32LE b0 b1 b2 b3, packU32LE b4 b5 b6 b7,
           packU32LE b8 b9 b10 b11, packU32LE b12 b13 b14 b15,
           packU32LE b16 b17 b18 b19, packU32LE b20 b21 b22 b23,
           packU32LE b24 b25 b26 b27, packU32LE b28 b29 b30 b31], rest)
  | _ => none

/-- Pure reference `takeBytesSlice`: returns `some (bs.take n, bs.drop n)` iff `n ≤ bs.length`. -/
def takeBytesSlice (n : Nat) (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  if n ≤ bs.length then some (bs.take n, bs.drop n) else none

/-- Pure reference `skipBytesN`: returns `some (bs.drop n)` iff `n ≤ bs.length`. -/
def skipBytesN (n : Nat) (bs : List UInt8) : Option (List UInt8) :=
  if n ≤ bs.length then some (bs.drop n) else none

/-- Pure reference 4-byte little-endian `UInt32` encoder. -/
def encodeU32LE (w : Nat) : List UInt8 :=
  [UInt8.ofNat (w % 256), UInt8.ofNat ((w / 256) % 256),
   UInt8.ofNat ((w / 65536) % 256), UInt8.ofNat ((w / 16777216) % 256)]

/-- Pure reference universal `TagN` encoder for `v < 2^56`, `h ∈ {64, 4}`, `fshift = flag * 2^(8-f)`. -/
def encodeTagN (fshift h v : Nat) : List UInt8 :=
  if v < tagR1 h then
    [UInt8.ofNat (fshift + v)]
  else if v < tagR2 h then
    let d := v - tagR1 h
    [UInt8.ofNat (fshift + tagR1 h + d / 256), UInt8.ofNat (d % 256)]
  else if v < tagR3 h then
    let d := v - tagR2 h
    [UInt8.ofNat (fshift + 3 * h), UInt8.ofNat (d % 256), UInt8.ofNat ((d / 256) % 256)]
  else if v < tagR4 h then
    let d := v - tagR3 h
    [UInt8.ofNat (fshift + 3 * h + 1),
     UInt8.ofNat (d % 256), UInt8.ofNat ((d / 256) % 256), UInt8.ofNat ((d / 65536) % 256)]
  else if v < tagR5 h then
    let d := v - tagR4 h
    [UInt8.ofNat (fshift + 3 * h + 2),
     UInt8.ofNat (d % 256), UInt8.ofNat ((d / 256) % 256),
     UInt8.ofNat ((d / 65536) % 256), UInt8.ofNat ((d / 16777216) % 256)]
  else
    let d := v - tagR5 h
    [UInt8.ofNat (fshift + 3 * h + 3),
     UInt8.ofNat (d % 256), UInt8.ofNat ((d / 256) % 256),
     UInt8.ofNat ((d / 65536) % 256), UInt8.ofNat ((d / 16777216) % 256),
     UInt8.ofNat ((d / 4294967296) % 256), UInt8.ofNat ((d / 1099511627776) % 256),
     UInt8.ofNat ((d / 281474976710656) % 256), UInt8.ofNat 0]

/-- Pure reference `TagN(0)` encoder (`flag = 0`, `h = 64`). -/
def encodeTagN0 (v : Nat) : List UInt8 := encodeTagN 0 64 v

/-- Pure reference `TagN(4)` encoder (`flag < 16`, `h = 4`). -/
def encodeTagN4 (flag v : Nat) : List UInt8 := encodeTagN (16 * flag) 4 v

/-! ### Pure Algebraic Lemmas (Bit Decomposition, 8-Byte Carry Chain, Roundtrips) -/

/-- Bit-decomposition identity for `TagN(2)` header byte `b < 256`. -/
theorem bit_decomp_tag2 {b : Nat} (hb : b < 256) :
    let k (i : Nat) := (b / 2 ^ i) % 2
    k 6 + 2 * k 7 = b / 64 ∧
    k 0 + 2 * k 1 + 4 * k 2 + 8 * k 3 + 16 * k 4 = b % 32 ∧
    (k 5 = 0 ↔ b % 64 < 32) ∧
    (k 5 = 1 ↔ 32 ≤ b % 64) ∧
    (b % 64 < 32 → b % 64 = b % 32) ∧
    (32 ≤ b % 64 → b % 64 - 32 = b % 32) := by
  dsimp only
  omega

/-- Bit-decomposition identity for `TagN(4)` header byte `b < 256`. -/
theorem bit_decomp_tag4 {b : Nat} (hb : b < 256) :
    let k (i : Nat) := (b / 2 ^ i) % 2
    k 4 + 2 * k 5 + 4 * k 6 + 8 * k 7 = b / 16 ∧
    k 0 + 2 * k 1 + 4 * k 2 = b % 8 ∧
    (k 3 = 0 ↔ b % 16 < 8) ∧
    (k 3 = 1 ↔ 8 ≤ b % 16) ∧
    (b % 16 < 8 → b % 16 = b % 8) ∧
    (8 ≤ b % 16 → b % 16 - 8 = b % 8) := by
  dsimp only
  omega

private theorem carry_chain_r5_aux
    {h b0 b1 b2 b3 b4 b5 b6 b7 s0 c0 s1 c1 s2 c2 s3 c3 s4 c4 s5 c5 s6 c6 s7 c7 : Nat}
    (he0 : s0 + 256 * c0 = b0 + 2 * h)
    (he1 : s1 + 256 * c1 = b1 + (h + c0))
    (he2 : s2 + 256 * c2 = b2 + (1 + c1))
    (he3 : s3 + 256 * c3 = b3 + (1 + c2))
    (he4 : s4 + 256 * c4 = b4 + (1 + c3))
    (he5 : s5 + 256 * c5 = b5 + c4)
    (he6 : s6 + 256 * c6 = b6 + c5)
    (he7 : s7 + 256 * c7 = b7 + c6) :
    (s0 + 256 * s1 + 65536 * s2 + 16777216 * s3 +
      4294967296 * s4 + 1099511627776 * s5 + 281474976710656 * s6) +
      natLimit * s7 + u64Limit * c7 =
    tagR5 h + (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 +
      4294967296 * b4 + 1099511627776 * b5 + 281474976710656 * b6 + natLimit * b7) := by
  unfold tagR5 tagR4 tagR3 tagR2 natLimit u64Limit
  omega

/-- Exact 8-byte carry-chain addition of `packLE [b0..b7]` with `tagR5 h` for `h ≤ 64`. -/
theorem carry_chain_r5 {h b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (hh : h ≤ 64)
    (hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256) (hb3 : b3 < 256)
    (hb4 : b4 < 256) (hb5 : b5 < 256) (hb6 : b6 < 256) (hb7 : b7 < 256) :
    let s0 := (b0 + 2 * h) % 256;       let c0 := (b0 + 2 * h) / 256
    let s1 := (b1 + (h + c0)) % 256;    let c1 := (b1 + (h + c0)) / 256
    let s2 := (b2 + (1 + c1)) % 256;    let c2 := (b2 + (1 + c1)) / 256
    let s3 := (b3 + (1 + c2)) % 256;    let c3 := (b3 + (1 + c2)) / 256
    let s4 := (b4 + (1 + c3)) % 256;    let c4 := (b4 + (1 + c3)) / 256
    let s5 := (b5 + c4) % 256;          let c5 := (b5 + c4) / 256
    let s6 := (b6 + c5) % 256;          let c6 := (b6 + c5) / 256
    let s7 := (b7 + c6) % 256;          let c7 := (b7 + c6) / 256
    let lo56 := s0 + 256 * s1 + 65536 * s2 + 16777216 * s3 +
                4294967296 * s4 + 1099511627776 * s5 + 281474976710656 * s6
    let total := tagR5 h + (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 +
      4294967296 * b4 + 1099511627776 * b5 + 281474976710656 * b6 + natLimit * b7)
    lo56 < natLimit ∧ s7 < 256 ∧ c7 < 2 ∧
    lo56 + natLimit * s7 + u64Limit * c7 = total ∧
    (c7 = 0 ↔ total < u64Limit) ∧
    (c7 = 0 → lo56 = (split56 total).1 ∧ s7 = (split56 total).2) := by
  intro s0 c0 s1 c1 s2 c2 s3 c3 s4 c4 s5 c5 s6 c6 s7 c7 lo56 total
  have he0 : s0 + 256 * c0 = b0 + 2 * h := Nat.mod_add_div (b0 + 2 * h) 256
  have he1 : s1 + 256 * c1 = b1 + (h + c0) := Nat.mod_add_div (b1 + (h + c0)) 256
  have he2 : s2 + 256 * c2 = b2 + (1 + c1) := Nat.mod_add_div (b2 + (1 + c1)) 256
  have he3 : s3 + 256 * c3 = b3 + (1 + c2) := Nat.mod_add_div (b3 + (1 + c2)) 256
  have he4 : s4 + 256 * c4 = b4 + (1 + c3) := Nat.mod_add_div (b4 + (1 + c3)) 256
  have he5 : s5 + 256 * c5 = b5 + c4 := Nat.mod_add_div (b5 + c4) 256
  have he6 : s6 + 256 * c6 = b6 + c5 := Nat.mod_add_div (b6 + c5) 256
  have he7 : s7 + 256 * c7 = b7 + c6 := Nat.mod_add_div (b7 + c6) 256
  have hs0 : s0 < 256 := Nat.mod_lt _ (by omega)
  have hs1 : s1 < 256 := Nat.mod_lt _ (by omega)
  have hs2 : s2 < 256 := Nat.mod_lt _ (by omega)
  have hs3 : s3 < 256 := Nat.mod_lt _ (by omega)
  have hs4 : s4 < 256 := Nat.mod_lt _ (by omega)
  have hs5 : s5 < 256 := Nat.mod_lt _ (by omega)
  have hs6 : s6 < 256 := Nat.mod_lt _ (by omega)
  have hs7 : s7 < 256 := Nat.mod_lt _ (by omega)
  have hc0 : c0 < 2 := by omega
  have hc1 : c1 < 2 := by omega
  have hc2 : c2 < 2 := by omega
  have hc3 : c3 < 2 := by omega
  have hc4 : c4 < 2 := by omega
  have hc5 : c5 < 2 := by omega
  have hc6 : c6 < 2 := by omega
  have hc7 : c7 < 2 := by omega
  have hlo : lo56 < natLimit := packLE_7_lt s0 s1 s2 s3 s4 s5 s6 hs0 hs1 hs2 hs3 hs4 hs5 hs6
  have hsum : lo56 + natLimit * s7 + u64Limit * c7 = total :=
    carry_chain_r5_aux he0 he1 he2 he3 he4 he5 he6 he7
  refine ⟨hlo, hs7, hc7, hsum, ?_, ?_⟩
  · have hbound : lo56 + natLimit * s7 < u64Limit := by unfold natLimit u64Limit at *; omega
    constructor
    · intro h0; rw [← hsum, h0]; omega
    · intro hlt; by_contra hne; have : 1 ≤ c7 := by omega
      have : u64Limit ≤ lo56 + natLimit * s7 + u64Limit * c7 := by
        have := Nat.mul_le_mul_left u64Limit this; omega
      omega
  · intro hc7z
    have htot : total = lo56 + natLimit * s7 := by rw [← hsum, hc7z]; omega
    rw [htot]
    refine ⟨?_, ?_⟩
    · unfold split56; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
    · unfold split56
      rw [Nat.add_mul_div_left _ _ (by unfold natLimit; omega), Nat.div_eq_of_lt hlo, Nat.zero_add]

private theorem packLE_7_decomp {d : Nat} (hd : d < natLimit) :
    d % 256 + 256 * ((d / 256) % 256) + 65536 * ((d / 65536) % 256) +
    16777216 * ((d / 16777216) % 256) + 4294967296 * ((d / 4294967296) % 256) +
    1099511627776 * ((d / 1099511627776) % 256) +
    281474976710656 * ((d / 281474976710656) % 256) = d := by
  have h0 : d % 256 + 256 * (d / 256) = d := Nat.mod_add_div d 256
  have h1 : (d / 256) % 256 + 256 * (d / 65536) = d / 256 := by
    have := Nat.mod_add_div (d / 256) 256; rw [Nat.div_div_eq_div_mul] at this; exact this
  have h2 : (d / 65536) % 256 + 256 * (d / 16777216) = d / 65536 := by
    have := Nat.mod_add_div (d / 65536) 256; rw [Nat.div_div_eq_div_mul] at this; exact this
  have h3 : (d / 16777216) % 256 + 256 * (d / 4294967296) = d / 16777216 := by
    have := Nat.mod_add_div (d / 16777216) 256; rw [Nat.div_div_eq_div_mul] at this; exact this
  have h4 : (d / 4294967296) % 256 + 256 * (d / 1099511627776) = d / 4294967296 := by
    have := Nat.mod_add_div (d / 4294967296) 256; rw [Nat.div_div_eq_div_mul] at this; exact this
  have h5 : (d / 1099511627776) % 256 + 256 * (d / 281474976710656) = d / 1099511627776 := by
    have := Nat.mod_add_div (d / 1099511627776) 256; rw [Nat.div_div_eq_div_mul] at this; exact this
  have h6 : (d / 281474976710656) % 256 = d / 281474976710656 := by
    apply Nat.mod_eq_of_lt; unfold natLimit at hd; omega
  rw [h6]; omega

private theorem unpackLE_7_eq {d k0 k1 k2 k3 k4 k5 k6 : Nat}
    (hk0 : k0 < 256) (hk1 : k1 < 256) (hk2 : k2 < 256) (hk3 : k3 < 256)
    (hk4 : k4 < 256) (hk5 : k5 < 256) (hk6 : k6 < 256)
    (hd : d = k0 + 256 * k1 + 65536 * k2 + 16777216 * k3 +
      4294967296 * k4 + 1099511627776 * k5 + 281474976710656 * k6) :
    d % 256 = k0 ∧ (d / 256) % 256 = k1 ∧ (d / 65536) % 256 = k2 ∧
    (d / 16777216) % 256 = k3 ∧ (d / 4294967296) % 256 = k4 ∧
    (d / 1099511627776) % 256 = k5 ∧ (d / 281474976710656) % 256 = k6 := by
  subst hd
  have hq1 : (k0 + 256 * k1 + 65536 * k2 + 16777216 * k3 + 4294967296 * k4 +
      1099511627776 * k5 + 281474976710656 * k6) / 256 =
      k1 + 256 * k2 + 65536 * k3 + 16777216 * k4 + 4294967296 * k5 + 1099511627776 * k6 := by omega
  have hq2 : (k0 + 256 * k1 + 65536 * k2 + 16777216 * k3 + 4294967296 * k4 +
      1099511627776 * k5 + 281474976710656 * k6) / 65536 =
      k2 + 256 * k3 + 65536 * k4 + 16777216 * k5 + 4294967296 * k6 := by omega
  have hq3 : (k0 + 256 * k1 + 65536 * k2 + 16777216 * k3 + 4294967296 * k4 +
      1099511627776 * k5 + 281474976710656 * k6) / 16777216 =
      k3 + 256 * k4 + 65536 * k5 + 16777216 * k6 := by omega
  have hq4 : (k0 + 256 * k1 + 65536 * k2 + 16777216 * k3 + 4294967296 * k4 +
      1099511627776 * k5 + 281474976710656 * k6) / 4294967296 =
      k4 + 256 * k5 + 65536 * k6 := by omega
  have hq5 : (k0 + 256 * k1 + 65536 * k2 + 16777216 * k3 + 4294967296 * k4 +
      1099511627776 * k5 + 281474976710656 * k6) / 1099511627776 =
      k5 + 256 * k6 := by omega
  have hq6 : (k0 + 256 * k1 + 65536 * k2 + 16777216 * k3 + 4294967296 * k4 +
      1099511627776 * k5 + 281474976710656 * k6) / 281474976710656 = k6 := by omega
  rw [hq1, hq2, hq3, hq4, hq5, hq6]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Exact `(lo56, hi8) → (lo32, hi32)` decomposition identity. -/
theorem split56_to_32_32 {b0 b1 b2 b3 b4 b5 b6 hi8 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : hi8 < 256) :
    let lo56 := b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 +
                4294967296 * b4 + 1099511627776 * b5 + 281474976710656 * b6
    let lo32 := b0 + 256 * b1 + 65536 * b2 + 16777216 * b3
    let hi32 := b4 + 256 * b5 + 65536 * b6 + 16777216 * hi8
    let v := lo56 + natLimit * hi8
    lo32 < 4294967296 ∧ hi32 < 4294967296 ∧
    lo32 = v % 4294967296 ∧ hi32 = v / 4294967296 := by
  dsimp only
  unfold natLimit
  omega

/-- Roundtrip soundness: `encodeU32LE` followed by `decodeU64LE 4` recovers `w < 2^32`. -/
theorem decodeU64LE_encodeU32LE {w : Nat} (hw : w < 4294967296) (tail : List UInt8) :
    decodeU64LE 4 (encodeU32LE w ++ tail) = some (w, tail) := by
  unfold encodeU32LE decodeU64LE
  simp only [List.cons_append, List.nil_append, packLE_4, packU32LE,
    toNat_ofNat_lt (Nat.mod_lt _ (by omega : 0 < 256))]
  congr 2
  omega

/-- Roundtrip soundness: `encodeTagN0` followed by `decodeTagN0` recovers any `v < 2^56`. -/
theorem decodeTagN0_encodeTagN0 {v : Nat} (hv : v < natLimit) (tail : List UInt8) :
    decodeTagN0 (encodeTagN0 v ++ tail) = some (v, tail) := by
  unfold natLimit at hv
  unfold encodeTagN0 encodeTagN
  have hr1 : tagR1 64 = 128 := rfl
  have hr2 : tagR2 64 = 16512 := rfl
  have hr3 : tagR3 64 = 82048 := rfl
  have hr4 : tagR4 64 = 16859264 := rfl
  have hr5 : tagR5 64 = 4311826560 := rfl
  simp only [hr1, hr2, hr3, hr4, hr5, Nat.zero_add]
  by_cases h1 : v < 128
  · simp only [h1, ↓reduceIte, List.cons_append, List.nil_append, decodeTagN0,
      toNat_ofNat_lt (by omega : v < 256)]
  · by_cases h2 : v < 16512
    · simp only [h1, h2, ↓reduceIte, List.cons_append, List.nil_append, decodeTagN0]
      have hb0 : 128 + (v - 128) / 256 < 256 := by omega
      have hb1 : (v - 128) % 256 < 256 := Nat.mod_lt _ (by omega)
      rw [toNat_ofNat_lt hb0]
      simp only [show ¬(128 + (v - 128) / 256 < 128) by omega, ↓reduceIte, decodeTagNTail,
        show 128 + (v - 128) / 256 - 128 < 64 by omega, hr1, toNat_ofNat_lt hb1,
        Option.some.injEq, Prod.mk.injEq, and_true]
      omega
    · by_cases h3 : v < 82048
      · simp only [h1, h2, h3, ↓reduceIte, List.cons_append, List.nil_append, decodeTagN0]
        rw [toNat_ofNat_lt (by omega : 3 * 64 < 256)]
        simp only [show ¬(3 * 64 < 128) by omega, ↓reduceIte, decodeTagNTail,
          show ¬(3 * 64 - 128 < 64) by omega]
        change decodeTagNWide 0 64 _ = _
        simp only [decodeTagNWide, decodeU64LE, Option.map_some, packLE_2, hr2,
          toNat_ofNat_lt (Nat.mod_lt _ (by omega : 0 < 256)),
          Option.some.injEq, Prod.mk.injEq, and_true]
        omega
      · by_cases h4 : v < 16859264
        · simp only [h1, h2, h3, h4, ↓reduceIte, List.cons_append, List.nil_append, decodeTagN0]
          rw [toNat_ofNat_lt (by omega : 3 * 64 + 1 < 256)]
          simp only [show ¬(3 * 64 + 1 < 128) by omega, ↓reduceIte, decodeTagNTail,
            show ¬(3 * 64 + 1 - 128 < 64) by omega]
          change decodeTagNWide 1 64 _ = _
          simp only [decodeTagNWide, decodeU64LE, Option.map_some, packLE_3, hr3,
            toNat_ofNat_lt (Nat.mod_lt _ (by omega : 0 < 256)),
            Option.some.injEq, Prod.mk.injEq, and_true]
          omega
        · by_cases h5 : v < 4311826560
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte, List.cons_append, List.nil_append, decodeTagN0]
            rw [toNat_ofNat_lt (by omega : 3 * 64 + 2 < 256)]
            simp only [show ¬(3 * 64 + 2 < 128) by omega, ↓reduceIte, decodeTagNTail,
              show ¬(3 * 64 + 2 - 128 < 64) by omega]
            change decodeTagNWide 2 64 _ = _
            simp only [decodeTagNWide, decodeU64LE, Option.map_some, packLE_4, packU32LE, hr4,
              toNat_ofNat_lt (Nat.mod_lt _ (by omega : 0 < 256)),
              Option.some.injEq, Prod.mk.injEq, and_true]
            omega
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte, List.cons_append, List.nil_append, decodeTagN0]
            rw [toNat_ofNat_lt (by omega : 3 * 64 + 3 < 256)]
            simp only [show ¬(3 * 64 + 3 < 128) by omega, ↓reduceIte, decodeTagNTail,
              show ¬(3 * 64 + 3 - 128 < 64) by omega]
            change decodeTagNWide 3 64 _ = _
            simp only [decodeTagNWide, decodeU64LE, packLE_8, hr5,
              toNat_ofNat_lt (Nat.mod_lt _ (by omega : 0 < 256)),
              toNat_ofNat_lt (by omega : 0 < 256)]
            have hd := packLE_7_decomp (d := v - 4311826560) (by unfold natLimit; omega)
            rw [hd, Nat.mul_zero, Nat.add_zero]
            have hsum : 4311826560 + (v - 4311826560) = v := by omega
            rw [hsum]
            simp only [show v < u64Limit by unfold u64Limit; omega, ↓reduceIte]

/-- Roundtrip soundness: `encodeTagN4` followed by `decodeTagN4` recovers `(flag, v)` for
`flag < 16` and `v < 2^56`. -/
theorem decodeTagN4_encodeTagN4 {flag v : Nat} (hf : flag < 16) (hv : v < natLimit)
    (tail : List UInt8) :
    decodeTagN4 (encodeTagN4 flag v ++ tail) = some (flag, v, tail) := by
  unfold natLimit at hv
  unfold encodeTagN4 encodeTagN
  have hr1 : tagR1 4 = 8 := rfl
  have hr2 : tagR2 4 = 1032 := rfl
  have hr3 : tagR3 4 = 66568 := rfl
  have hr4 : tagR4 4 = 16843784 := rfl
  have hr5 : tagR5 4 = 4311811080 := rfl
  simp only [hr1, hr2, hr3, hr4, hr5]
  by_cases h1 : v < 8
  · simp only [h1, ↓reduceIte, List.cons_append, List.nil_append, decodeTagN4,
      toNat_ofNat_lt (by omega : 16 * flag + v < 256),
      show (16 * flag + v) % 16 < 8 by omega,
      Option.some.injEq, Prod.mk.injEq, and_true]
    constructor <;> omega
  · by_cases h2 : v < 1032
    · simp only [h1, h2, ↓reduceIte, List.cons_append, List.nil_append, decodeTagN4]
      have hb0 : 16 * flag + 8 + (v - 8) / 256 < 256 := by omega
      have hb1 : (v - 8) % 256 < 256 := Nat.mod_lt _ (by omega)
      rw [toNat_ofNat_lt hb0]
      simp only [show ¬((16 * flag + 8 + (v - 8) / 256) % 16 < 8) by omega, ↓reduceIte,
        decodeTagNTail, show (16 * flag + 8 + (v - 8) / 256) % 16 - 8 < 4 by omega,
        hr1, toNat_ofNat_lt hb1, Option.map_some,
        Option.some.injEq, Prod.mk.injEq, and_true]
      constructor <;> omega
    · by_cases h3 : v < 66568
      · simp only [h1, h2, h3, ↓reduceIte, List.cons_append, List.nil_append, decodeTagN4]
        rw [toNat_ofNat_lt (by omega : 16 * flag + 3 * 4 < 256)]
        have hmod : (16 * flag + 3 * 4) % 16 = 12 := by omega
        have hdiv : (16 * flag + 3 * 4) / 16 = flag := by omega
        simp only [hmod, hdiv, show ¬(12 < 8) by omega, ↓reduceIte, decodeTagNTail,
          show ¬(12 - 8 < 4) by omega]
        change (decodeTagNWide 0 4 _).map _ = _
        simp only [decodeTagNWide, decodeU64LE, Option.map_some, packLE_2, hr2,
          toNat_ofNat_lt (Nat.mod_lt _ (by omega : 0 < 256)),
          Option.some.injEq, Prod.mk.injEq, true_and, and_true]
        omega
      · by_cases h4 : v < 16843784
        · simp only [h1, h2, h3, h4, ↓reduceIte, List.cons_append, List.nil_append, decodeTagN4]
          rw [toNat_ofNat_lt (by omega : 16 * flag + 3 * 4 + 1 < 256)]
          have hmod : (16 * flag + 3 * 4 + 1) % 16 = 13 := by omega
          have hdiv : (16 * flag + 3 * 4 + 1) / 16 = flag := by omega
          simp only [hmod, hdiv, show ¬(13 < 8) by omega, ↓reduceIte, decodeTagNTail,
            show ¬(13 - 8 < 4) by omega]
          change (decodeTagNWide 1 4 _).map _ = _
          simp only [decodeTagNWide, decodeU64LE, Option.map_some, packLE_3, hr3,
            toNat_ofNat_lt (Nat.mod_lt _ (by omega : 0 < 256)),
            Option.some.injEq, Prod.mk.injEq, true_and, and_true]
          omega
        · by_cases h5 : v < 4311811080
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte, List.cons_append, List.nil_append, decodeTagN4]
            rw [toNat_ofNat_lt (by omega : 16 * flag + 3 * 4 + 2 < 256)]
            have hmod : (16 * flag + 3 * 4 + 2) % 16 = 14 := by omega
            have hdiv : (16 * flag + 3 * 4 + 2) / 16 = flag := by omega
            simp only [hmod, hdiv, show ¬(14 < 8) by omega, ↓reduceIte, decodeTagNTail,
              show ¬(14 - 8 < 4) by omega]
            change (decodeTagNWide 2 4 _).map _ = _
            simp only [decodeTagNWide, decodeU64LE, Option.map_some, packLE_4, packU32LE, hr4,
              toNat_ofNat_lt (Nat.mod_lt _ (by omega : 0 < 256)),
              Option.some.injEq, Prod.mk.injEq, true_and, and_true]
            omega
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte, List.cons_append, List.nil_append, decodeTagN4]
            rw [toNat_ofNat_lt (by omega : 16 * flag + 3 * 4 + 3 < 256)]
            have hmod : (16 * flag + 3 * 4 + 3) % 16 = 15 := by omega
            have hdiv : (16 * flag + 3 * 4 + 3) / 16 = flag := by omega
            simp only [hmod, hdiv, show ¬(15 < 8) by omega, ↓reduceIte, decodeTagNTail,
              show ¬(15 - 8 < 4) by omega]
            change (decodeTagNWide 3 4 _).map _ = _
            simp only [decodeTagNWide, decodeU64LE, packLE_8, hr5,
              toNat_ofNat_lt (Nat.mod_lt _ (by omega : 0 < 256)),
              toNat_ofNat_lt (by omega : 0 < 256)]
            have hd := packLE_7_decomp (d := v - 4311811080) (by unfold natLimit; omega)
            rw [hd, Nat.mul_zero, Nat.add_zero]
            have hsum : 4311811080 + (v - 4311811080) = v := by omega
            rw [hsum]
            simp only [show v < u64Limit by unfold u64Limit; omega, ↓reduceIte, Option.map_some]

/-! ## Section 2: Standalone Formal Aiur Module `IxCodec` (`codecPrimModule`) -/

section CodecPrimBodies

private def mulE (a b : Expr) : Expr := .binary .mul a b
private def u8ToF (e : Expr) : Expr := callE "UInt8::to_field" [e]

private def listNilE (byteTy : Lower.Ty) : Expr :=
  .store (.construct "Lists::Node" (some [byteTy]) "Nil" [])

private def listConsE (byteTy : Lower.Ty) (hd tl : Expr) : Expr :=
  .store (.construct "Lists::Node" (some [byteTy]) "Cons" [hd, tl])

private def listNilP (byteTy : Lower.Ty) : Pat :=
  .construct (.named "Lists::Node" [byteTy]) "Nil" []

private def listConsP (byteTy : Lower.Ty) (hd tl : String) : Pat :=
  .construct (.named "Lists::Node" [byteTy]) "Cons" [.bind hd, .bind tl]

/-- Chain `Cons` allocations from a list of `UInt8::U8` variable names onto `tail`. -/
private def consVarsE (byteTy : Lower.Ty) : List String → Expr → Expr
  | [], tail => tail
  | b :: more, tail => listConsE byteTy (vE b) (consVarsE byteTy more tail)

/-- Pop one byte from stream expression `cur`, jumping to `failExpr` on `Nil`. -/
private def popOneE (byteTy : Lower.Ty) (cur : Expr) (bVar rVar : String)
    (failExpr contExpr : Expr) : Expr :=
  matchE (.load cur)
    [(listNilP byteTy, failExpr),
     (listConsP byteTy bVar rVar, contExpr)]

/-- Pop `k` bytes (`bVars`) sequentially from `cur`, binding the final tail to `restVar`,
or returning `failExpr` on EOF at any position. -/
private def popBytesE (byteTy : Lower.Ty) (failExpr : Expr) :
    List String → Expr → String → Expr → Expr
  | [], cur, restVar, cont => letE restVar cur cont
  | [bVar], cur, restVar, cont =>
    popOneE byteTy cur bVar restVar failExpr cont
  | bVar :: b2 :: more, cur, restVar, cont =>
    let rTmp := bVar ++ "_r"
    popOneE byteTy cur bVar rTmp failExpr
      (popBytesE byteTy failExpr (b2 :: more) (vE rTmp) restVar cont)

/-- Linear pack of 2 `Field` expressions `b0 + 256*b1`. -/
private def pack2F (b0 b1 : Expr) : Expr :=
  addE b0 (mulE (litE 256) b1)

/-- Linear pack of 3 `Field` expressions `b0 + 256*b1 + 65536*b2`. -/
private def pack3F (b0 b1 b2 : Expr) : Expr :=
  addE (pack2F b0 b1) (mulE (litE 65536) b2)

/-- Linear pack of 4 `Field` expressions `b0 + 256*b1 + 65536*b2 + 16777216*b3`. -/
private def pack4F (b0 b1 b2 b3 : Expr) : Expr :=
  addE (pack3F b0 b1 b2) (mulE (litE 16777216) b3)

/-- Linear pack of 7 `Field` expressions into one `< 2^56` `Field`. -/
private def pack7F (b0 b1 b2 b3 b4 b5 b6 : Expr) : Expr :=
  addE (addE (addE (pack4F b0 b1 b2 b3)
    (mulE (litE 4294967296) b4))
    (mulE (litE 1099511627776) b5))
    (mulE (litE 281474976710656) b6)

/-- Sum of `Field` expressions (`0` for empty). -/
private def sumExprs : List Expr → Expr
  | [] => litE 0
  | [x] => x
  | x :: xs => addE x (sumExprs xs)

/-- Hint + range-check 7 LE bytes of `valExpr < 2^56` (binding `u0..u7 : U8` and `h0..h7 : Field`,
asserting `h7 = 0` and `pack7F h0..h6 = valExpr`). -/
private def decompose56E (valExpr : Expr) (msgZero msgRec : String) (cont : Expr) : Expr :=
  .letValue (.array [.bind "h0", .bind "h1", .bind "h2", .bind "h3",
                     .bind "h4", .bind "h5", .bind "h6", .bind "h7"])
    (.hint (.array .field 8) valExpr "bytes_le") <|
  .letValue (.tuple [.bind "u0", .bind "u1"]) (callE "UInt8::from_fields" [vE "h0", vE "h1"]) <|
  .letValue (.tuple [.bind "u2", .bind "u3"]) (callE "UInt8::from_fields" [vE "h2", vE "h3"]) <|
  .letValue (.tuple [.bind "u4", .bind "u5"]) (callE "UInt8::from_fields" [vE "h4", vE "h5"]) <|
  .letValue (.tuple [.bind "u6", .bind "u7"]) (callE "UInt8::from_fields" [vE "h6", vE "h7"]) <|
  seqE (.builtin (.assertEq (assertion msgZero)) [vE "h7", litE 0]) <|
  seqE (.builtin (.assertEq (assertion msgRec))
    [pack7F (vE "h0") (vE "h1") (vE "h2") (vE "h3") (vE "h4") (vE "h5") (vE "h6"), valExpr]) <|
  cont

/-- `IxCodec::read_u64_le(n: Field, s: Bytes::Stream) -> (Field, Field, Field, Bytes::Stream)`.
Unrolled little-endian unpack for `n ∈ {2, 3, 4, 8}` returning `(ok, lo56, hi8, rest)`. -/
def codecReadU64LeBody (byteTy : Lower.Ty) : Expr :=
  let fail : Expr := .tuple [litE 0, litE 0, litE 0, vE "s"]
  matchE (vE "n")
    [(.literal 2,
      popBytesE byteTy fail ["b0", "b1"] (vE "s") "rest" <|
      .tuple [litE 1, pack2F (u8ToF (vE "b0")) (u8ToF (vE "b1")), litE 0, vE "rest"]),
     (.literal 3,
      popBytesE byteTy fail ["b0", "b1", "b2"] (vE "s") "rest" <|
      .tuple [litE 1, pack3F (u8ToF (vE "b0")) (u8ToF (vE "b1")) (u8ToF (vE "b2")),
              litE 0, vE "rest"]),
     (.literal 4,
      popBytesE byteTy fail ["b0", "b1", "b2", "b3"] (vE "s") "rest" <|
      .tuple [litE 1,
              pack4F (u8ToF (vE "b0")) (u8ToF (vE "b1")) (u8ToF (vE "b2")) (u8ToF (vE "b3")),
              litE 0, vE "rest"]),
     (.literal 8,
      popBytesE byteTy fail ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (vE "s") "rest" <|
      .tuple [litE 1,
              pack7F (u8ToF (vE "b0")) (u8ToF (vE "b1")) (u8ToF (vE "b2")) (u8ToF (vE "b3"))
                (u8ToF (vE "b4")) (u8ToF (vE "b5")) (u8ToF (vE "b6")),
              u8ToF (vE "b7"), vE "rest"]),
     (.wildcard, fail)]

/-- Post-pop 8-step `UInt8::raw_add` carry-chain continuation of `IxCodec::read_tag_u64_add`. -/
def codecReadTagU64AddCont : Expr :=
  .letValue (.tuple [.bind "s0", .bind "c0"])
    (callE "UInt8::raw_add" [u8ToF (vE "b0"), mulE (litE 2) (vE "h")]) <|
  .letValue (.tuple [.bind "s1", .bind "c1"])
    (callE "UInt8::raw_add" [u8ToF (vE "b1"), addE (vE "h") (u8ToF (vE "c0"))]) <|
  .letValue (.tuple [.bind "s2", .bind "c2"])
    (callE "UInt8::raw_add" [u8ToF (vE "b2"), addE (litE 1) (u8ToF (vE "c1"))]) <|
  .letValue (.tuple [.bind "s3", .bind "c3"])
    (callE "UInt8::raw_add" [u8ToF (vE "b3"), addE (litE 1) (u8ToF (vE "c2"))]) <|
  .letValue (.tuple [.bind "s4", .bind "c4"])
    (callE "UInt8::raw_add" [u8ToF (vE "b4"), addE (litE 1) (u8ToF (vE "c3"))]) <|
  .letValue (.tuple [.bind "s5", .bind "c5"])
    (callE "UInt8::raw_add" [u8ToF (vE "b5"), u8ToF (vE "c4")]) <|
  .letValue (.tuple [.bind "s6", .bind "c6"])
    (callE "UInt8::raw_add" [u8ToF (vE "b6"), u8ToF (vE "c5")]) <|
  .letValue (.tuple [.bind "s7", .bind "c7"])
    (callE "UInt8::raw_add" [u8ToF (vE "b7"), u8ToF (vE "c6")]) <|
  matchE (u8ToF (vE "c7"))
    [(.literal 0,
      .tuple [litE 1,
              pack7F (u8ToF (vE "s0")) (u8ToF (vE "s1")) (u8ToF (vE "s2")) (u8ToF (vE "s3"))
                (u8ToF (vE "s4")) (u8ToF (vE "s5")) (u8ToF (vE "s6")),
              u8ToF (vE "s7"), vE "rest"]),
     (.wildcard, .tuple [litE 0, litE 0, litE 0, vE "s"])]

/-- `IxCodec::read_tag_u64_add(h: Field, s: Bytes::Stream) -> (Field, Field, Field, Bytes::Stream)`.
Pops 8 LE bytes and adds `tagR5 h = [2*h, h, 1, 1, 1, 0, 0, 0]` via an 8-step `UInt8::raw_add`
carry chain, rejecting overflow (`c7 ≠ 0`) with `(0, 0, 0, s)`. -/
def codecReadTagU64AddBody (byteTy : Lower.Ty) : Expr :=
  let fail : Expr := .tuple [litE 0, litE 0, litE 0, vE "s"]
  popBytesE byteTy fail ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (vE "s") "rest"
    codecReadTagU64AddCont

/-- `IxCodec::read_tag_wide(c: Field, h: Field, s: Bytes::Stream) -> (Field, Field, Field, Bytes::Stream)`.
Handles TagN multi-byte wide rungs `c ∈ {0, 1, 2, 3}`. -/
def codecReadTagWideBody (qual : String → String) : Expr :=
  let fail : Expr := .tuple [litE 0, litE 0, litE 0, vE "s"]
  let r2E : Expr := addE (mulE (litE 2) (vE "h")) (mulE (litE 256) (vE "h"))
  let r3E : Expr := addE r2E (litE 65536)
  let r4E : Expr := addE r3E (litE 16777216)
  matchE (vE "c")
    [(.literal 0,
      .letValue (.tuple [.bind "ok", .bind "lo", .wildcard, .bind "rest"])
        (callE (qual "read_u64_le") [litE 2, vE "s"]) <|
      matchE (vE "ok")
        [(.literal 1, .tuple [litE 1, addE r2E (vE "lo"), litE 0, vE "rest"]),
         (.wildcard, fail)]),
     (.literal 1,
      .letValue (.tuple [.bind "ok", .bind "lo", .wildcard, .bind "rest"])
        (callE (qual "read_u64_le") [litE 3, vE "s"]) <|
      matchE (vE "ok")
        [(.literal 1, .tuple [litE 1, addE r3E (vE "lo"), litE 0, vE "rest"]),
         (.wildcard, fail)]),
     (.literal 2,
      .letValue (.tuple [.bind "ok", .bind "lo", .wildcard, .bind "rest"])
        (callE (qual "read_u64_le") [litE 4, vE "s"]) <|
      matchE (vE "ok")
        [(.literal 1, .tuple [litE 1, addE r4E (vE "lo"), litE 0, vE "rest"]),
         (.wildcard, fail)]),
     (.literal 3, callE (qual "read_tag_u64_add") [vE "h", vE "s"]),
     (.wildcard, fail)]

/-- `IxCodec::read_tag_tail(q: Field, h: Field, s: Bytes::Stream) -> (Field, Field, Field, Bytes::Stream)`.
Handles the 2-byte (`q < h`) and wide (`q ≥ h`) rungs of `TagN(0/2/4)`. -/
def codecReadTagTailBody (qual : String → String) (byteTy : Lower.Ty) : Expr :=
  let fail : Expr := .tuple [litE 0, litE 0, litE 0, vE "s"]
  matchE (callE "UInt8::raw_lt" [vE "q", vE "h"])
    [(.literal 1,
      popOneE byteTy (vE "s") "lo" "rest" fail <|
      .tuple [litE 1,
              addE (addE (mulE (litE 2) (vE "h")) (mulE (litE 256) (vE "q"))) (u8ToF (vE "lo")),
              litE 0, vE "rest"]),
     (.wildcard, callE (qual "read_tag_wide") [subE (vE "q") (vE "h"), vE "h", vE "s"])]

/-- `IxCodec::read_tag0(s: Bytes::Stream) -> (Field, Field, Field, Bytes::Stream)`.
Fast-path `b < 128` completes in 1 row (`W1 ≈ 18`). -/
def codecReadTag0Body (qual : String → String) (byteTy : Lower.Ty) : Expr :=
  let fail : Expr := .tuple [litE 0, litE 0, litE 0, vE "s"]
  popOneE byteTy (vE "s") "b" "rest" fail <|
  letE "bf" (u8ToF (vE "b")) <|
  matchE (callE "UInt8::raw_lt" [vE "bf", litE 128])
    [(.literal 1, .tuple [litE 1, vE "bf", litE 0, vE "rest"]),
     (.wildcard,
      .letValue (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
        (callE (qual "read_tag_tail") [subE (vE "bf") (litE 128), litE 64, vE "rest"]) <|
      matchE (vE "ok")
        [(.literal 1, .tuple [litE 1, vE "lo", vE "hi", vE "r"]),
         (.wildcard, fail)])]

/-- `IxCodec::read_tag2(s: Bytes::Stream) -> (Field, Field, Field, Field, Bytes::Stream)`.
Single `UInt8::bit_decomposition` lookup (`W1 ≈ 22`); inline `< 32` fast-path in 1 row. -/
def codecReadTag2Body (qual : String → String) (byteTy : Lower.Ty) : Expr :=
  let fail : Expr := .tuple [litE 0, litE 0, litE 0, litE 0, vE "s"]
  popOneE byteTy (vE "s") "b" "rest" fail <|
  .letValue (.array [.bind "k0", .bind "k1", .bind "k2", .bind "k3",
                     .bind "k4", .bind "k5", .bind "k6", .bind "k7"])
    (callE "UInt8::bit_decomposition" [vE "b"]) <|
  letE "flag" (addE (vE "k6") (mulE (litE 2) (vE "k7"))) <|
  letE "low" (addE (addE (addE (addE (vE "k0") (mulE (litE 2) (vE "k1")))
                (mulE (litE 4) (vE "k2"))) (mulE (litE 8) (vE "k3")))
                (mulE (litE 16) (vE "k4"))) <|
  matchE (vE "k5")
    [(.literal 0, .tuple [litE 1, vE "flag", vE "low", litE 0, vE "rest"]),
     (.wildcard,
      .letValue (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
        (callE (qual "read_tag_tail") [vE "low", litE 16, vE "rest"]) <|
      matchE (vE "ok")
        [(.literal 1, .tuple [litE 1, vE "flag", vE "lo", vE "hi", vE "r"]),
         (.wildcard, fail)])]

/-- `IxCodec::read_tag4(s: Bytes::Stream) -> (Field, Field, Field, Field, Bytes::Stream)`.
Single `UInt8::bit_decomposition` lookup (`W1 ≈ 22`); inline `< 8` fast-path in 1 row. -/
def codecReadTag4Body (qual : String → String) (byteTy : Lower.Ty) : Expr :=
  let fail : Expr := .tuple [litE 0, litE 0, litE 0, litE 0, vE "s"]
  popOneE byteTy (vE "s") "b" "rest" fail <|
  .letValue (.array [.bind "k0", .bind "k1", .bind "k2", .bind "k3",
                     .bind "k4", .bind "k5", .bind "k6", .bind "k7"])
    (callE "UInt8::bit_decomposition" [vE "b"]) <|
  letE "flag" (addE (addE (addE (vE "k4") (mulE (litE 2) (vE "k5")))
                (mulE (litE 4) (vE "k6"))) (mulE (litE 8) (vE "k7"))) <|
  letE "low" (addE (addE (vE "k0") (mulE (litE 2) (vE "k1"))) (mulE (litE 4) (vE "k2"))) <|
  matchE (vE "k3")
    [(.literal 0, .tuple [litE 1, vE "flag", vE "low", litE 0, vE "rest"]),
     (.wildcard,
      .letValue (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
        (callE (qual "read_tag_tail") [vE "low", litE 4, vE "rest"]) <|
      matchE (vE "ok")
        [(.literal 1, .tuple [litE 1, vE "flag", vE "lo", vE "hi", vE "r"]),
         (.wildcard, fail)])]

/-- Pop 4 bytes from `cur`, collapse immediately into 1 LE `UInt32` field `wVar`, bind tail
to `restVar`, and continue with `contExpr` (jumping to `failExpr` on EOF). -/
private def popWord4E (byteTy : Lower.Ty) (cur : Expr) (wVar restVar : String)
    (failExpr contExpr : Expr) : Expr :=
  popBytesE byteTy failExpr ["_b0", "_b1", "_b2", "_b3"] cur restVar <|
  letE wVar (pack4F (u8ToF (vE "_b0")) (u8ToF (vE "_b1")) (u8ToF (vE "_b2")) (u8ToF (vE "_b3")))
    contExpr

/-- `IxCodec::read_addr32(s: Bytes::Stream) -> (Field, [Field; 8], Bytes::Stream)`.
1-row 32-byte unrolled unpack directly from `Bytes::Stream` into 8 LE `UInt32` words
(`W1 ≈ 45`, collapsing every 4 bytes immediately into one `Field` word). -/
def codecReadAddr32Body (byteTy : Lower.Ty) : Expr :=
  let fail : Expr :=
    .tuple [litE 0,
            .array [litE 0, litE 0, litE 0, litE 0, litE 0, litE 0, litE 0, litE 0],
            vE "s"]
  popWord4E byteTy (vE "s") "_w0" "_s1" fail <|
  popWord4E byteTy (vE "_s1") "_w1" "_s2" fail <|
  popWord4E byteTy (vE "_s2") "_w2" "_s3" fail <|
  popWord4E byteTy (vE "_s3") "_w3" "_s4" fail <|
  popWord4E byteTy (vE "_s4") "_w4" "_s5" fail <|
  popWord4E byteTy (vE "_s5") "_w5" "_s6" fail <|
  popWord4E byteTy (vE "_s6") "_w6" "_s7" fail <|
  popWord4E byteTy (vE "_s7") "_w7" "_s8" fail <|
  .tuple [litE 1,
          .array [vE "_w0", vE "_w1", vE "_w2", vE "_w3",
                  vE "_w4", vE "_w5", vE "_w6", vE "_w7"],
          vE "_s8"]

/-- `IxCodec::read_bytes_slice(n: Field, s: Bytes::Stream) -> (Field, Bytes::Stream, Bytes::Stream)`.
8-byte unrolled slice on `Bytes::Stream`. -/
def codecReadBytesSliceBody (qual : String → String) (byteTy : Lower.Ty) : Expr :=
  let fail : Expr := .tuple [litE 0, listNilE byteTy, vE "s"]
  let arm (bs : List String) : Expr :=
    popBytesE byteTy fail bs (vE "s") "rest" <|
    .tuple [litE 1, consVarsE byteTy bs (listNilE byteTy), vE "rest"]
  matchE (vE "n")
    [(.literal 0, .tuple [litE 1, listNilE byteTy, vE "s"]),
     (.literal 1, arm ["b0"]),
     (.literal 2, arm ["b0", "b1"]),
     (.literal 3, arm ["b0", "b1", "b2"]),
     (.literal 4, arm ["b0", "b1", "b2", "b3"]),
     (.literal 5, arm ["b0", "b1", "b2", "b3", "b4"]),
     (.literal 6, arm ["b0", "b1", "b2", "b3", "b4", "b5"]),
     (.literal 7, arm ["b0", "b1", "b2", "b3", "b4", "b5", "b6"]),
     (.wildcard,
      popBytesE byteTy fail ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (vE "s") "r8" <|
      .letValue (.tuple [.bind "ok", .bind "tl", .bind "rest"])
        (callE (qual "read_bytes_slice") [subE (vE "n") (litE 8), vE "r8"]) <|
      matchE (vE "ok")
        [(.literal 1,
          .tuple [litE 1,
                  consVarsE byteTy ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (vE "tl"),
                  vE "rest"]),
         (.wildcard, .tuple [litE 0, vE "tl", vE "s"])])]

/-- `IxCodec::skip_bytes_n(n: Field, s: Bytes::Stream) -> (Field, Bytes::Stream)`.
8-byte unrolled zero-allocation skip on `Bytes::Stream`. -/
def codecSkipBytesNBody (qual : String → String) (byteTy : Lower.Ty) : Expr :=
  let fail : Expr := .tuple [litE 0, vE "s"]
  let arm (bs : List String) : Expr :=
    popBytesE byteTy fail bs (vE "s") "rest" <| .tuple [litE 1, vE "rest"]
  matchE (vE "n")
    [(.literal 0, .tuple [litE 1, vE "s"]),
     (.literal 1, arm ["b0"]),
     (.literal 2, arm ["b0", "b1"]),
     (.literal 3, arm ["b0", "b1", "b2"]),
     (.literal 4, arm ["b0", "b1", "b2", "b3"]),
     (.literal 5, arm ["b0", "b1", "b2", "b3", "b4"]),
     (.literal 6, arm ["b0", "b1", "b2", "b3", "b4", "b5"]),
     (.literal 7, arm ["b0", "b1", "b2", "b3", "b4", "b5", "b6"]),
     (.wildcard,
      popBytesE byteTy fail ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (vE "s") "r8" <|
      .letValue (.tuple [.bind "ok", .bind "rest"])
        (callE (qual "skip_bytes_n") [subE (vE "n") (litE 8), vE "r8"]) <|
      matchE (vE "ok")
        [(.literal 1, .tuple [litE 1, vE "rest"]),
         (.wildcard, fail)])]

/-- `IxCodec::write_u32_le(w: Field, tail: Bytes::Stream) -> Bytes::Stream`.
1-row checked 4-byte LE serializer (`W1 ≈ 18`, 2 `UInt8::from_fields` lookups). -/
def codecWriteU32LeBody (byteTy : Lower.Ty) : Expr :=
  .letValue (.array [.bind "h0", .bind "h1", .bind "h2", .bind "h3",
                     .bind "h4", .bind "h5", .bind "h6", .bind "h7"])
    (.hint (.array .field 8) (vE "w") "bytes_le") <|
  .letValue (.tuple [.bind "u0", .bind "u1"]) (callE "UInt8::from_fields" [vE "h0", vE "h1"]) <|
  .letValue (.tuple [.bind "u2", .bind "u3"]) (callE "UInt8::from_fields" [vE "h2", vE "h3"]) <|
  seqE (.builtin (.assertEq (assertion "codec.write_u32_le: recompose"))
    [pack4F (vE "h0") (vE "h1") (vE "h2") (vE "h3"), vE "w"]) <|
  consVarsE byteTy ["u0", "u1", "u2", "u3"] (vE "tail")

/-- `IxCodec::write_tag_wide48(fshift: Field, h: Field, v: Field, tail: Bytes::Stream) -> Bytes::Stream`.
Serializes TagN rungs 4 (`R4 ≤ v < R5`, 5 bytes) and 5 (`R5 ≤ v < 2^56`, 9 bytes). -/
def codecWriteTagWide48Body (byteTy : Lower.Ty) : Expr :=
  let r4E : Expr := addE (addE (addE (mulE (litE 2) (vE "h")) (mulE (litE 256) (vE "h")))
    (litE 65536)) (litE 16777216)
  let r5E : Expr := addE r4E (litE 4294967296)
  let hdr4 : Expr := callE "UInt8::from_field"
    [addE (addE (vE "fshift") (mulE (litE 3) (vE "h"))) (litE 2)]
  let hdr5 : Expr := callE "UInt8::from_field"
    [addE (addE (vE "fshift") (mulE (litE 3) (vE "h"))) (litE 3)]
  decompose56E (subE (vE "v") r4E)
    "codec.write_tag_wide48: r4 hi" "codec.write_tag_wide48: r4 rec" <|
  matchE (sumExprs [vE "h4", vE "h5", vE "h6"])
    [(.literal 0, listConsE byteTy hdr4 (consVarsE byteTy ["u0", "u1", "u2", "u3"] (vE "tail"))),
     (.wildcard,
      decompose56E (subE (vE "v") r5E)
        "codec.write_tag_wide48: r5 hi" "codec.write_tag_wide48: r5 rec" <|
      listConsE byteTy hdr5
        (consVarsE byteTy ["u0", "u1", "u2", "u3", "u4", "u5", "u6", "u7"] (vE "tail")))]

/-- `IxCodec::write_tag_wide(fshift: Field, h: Field, v: Field, tail: Bytes::Stream) -> Bytes::Stream`.
Serializes TagN rungs 2 (`R2 ≤ v < R3`, 3 bytes), 3 (`R3 ≤ v < R4`, 4 bytes), or delegates
to `write_tag_wide48`. -/
def codecWriteTagWideBody (qual : String → String) (byteTy : Lower.Ty) : Expr :=
  let r2E : Expr := addE (mulE (litE 2) (vE "h")) (mulE (litE 256) (vE "h"))
  let r3E : Expr := addE r2E (litE 65536)
  let hdr2 : Expr := callE "UInt8::from_field" [addE (vE "fshift") (mulE (litE 3) (vE "h"))]
  let hdr3 : Expr := callE "UInt8::from_field"
    [addE (addE (vE "fshift") (mulE (litE 3) (vE "h"))) (litE 1)]
  decompose56E (subE (vE "v") r2E)
    "codec.write_tag_wide: r2 hi" "codec.write_tag_wide: r2 rec" <|
  matchE (sumExprs [vE "h2", vE "h3", vE "h4", vE "h5", vE "h6"])
    [(.literal 0, listConsE byteTy hdr2 (consVarsE byteTy ["u0", "u1"] (vE "tail"))),
     (.wildcard,
      decompose56E (subE (vE "v") r3E)
        "codec.write_tag_wide: r3 hi" "codec.write_tag_wide: r3 rec" <|
      matchE (sumExprs [vE "h3", vE "h4", vE "h5", vE "h6"])
        [(.literal 0, listConsE byteTy hdr3 (consVarsE byteTy ["u0", "u1", "u2"] (vE "tail"))),
         (.wildcard, callE (qual "write_tag_wide48") [vE "fshift", vE "h", vE "v", vE "tail"])])]

/-- `IxCodec::write_tag_tail(fshift: Field, h: Field, v: Field, tail: Bytes::Stream) -> Bytes::Stream`.
Serializes TagN rung 1 (`R1 ≤ v < R2`, 2 bytes) or delegates to `write_tag_wide`. -/
def codecWriteTagTailBody (qual : String → String) (byteTy : Lower.Ty) : Expr :=
  let r1E : Expr := mulE (litE 2) (vE "h")
  decompose56E (subE (vE "v") r1E)
    "codec.write_tag_tail: r1 hi" "codec.write_tag_tail: r1 rec" <|
  matchE (sumExprs [vE "h2", vE "h3", vE "h4", vE "h5", vE "h6"])
    [(.literal 0,
      matchE (callE "UInt8::raw_lt" [vE "h1", vE "h"])
        [(.literal 1,
          let hdr1 := callE "UInt8::from_field" [addE (addE (vE "fshift") r1E) (vE "h1")]
          listConsE byteTy hdr1 (listConsE byteTy (vE "u0") (vE "tail"))),
         (.wildcard, callE (qual "write_tag_wide") [vE "fshift", vE "h", vE "v", vE "tail"])]),
     (.wildcard, callE (qual "write_tag_wide") [vE "fshift", vE "h", vE "v", vE "tail"])]

/-- `IxCodec::write_tag0(v: Field, tail: Bytes::Stream) -> Bytes::Stream`.
Fast-path `v < 128` in 1 row (`W1 ≈ 24`); full `[0, 2^56)` range via `write_tag_tail`. -/
def codecWriteTag0Body (qual : String → String) (byteTy : Lower.Ty) : Expr :=
  decompose56E (vE "v") "codec.write_tag0: hi" "codec.write_tag0: rec" <|
  matchE (sumExprs [vE "h1", vE "h2", vE "h3", vE "h4", vE "h5", vE "h6"])
    [(.literal 0,
      matchE (callE "UInt8::raw_lt" [vE "h0", litE 128])
        [(.literal 1, listConsE byteTy (vE "u0") (vE "tail")),
         (.wildcard, callE (qual "write_tag_tail") [litE 0, litE 64, vE "v", vE "tail"])]),
     (.wildcard, callE (qual "write_tag_tail") [litE 0, litE 64, vE "v", vE "tail"])]

/-- `IxCodec::write_tag4(flag: Field, v: Field, tail: Bytes::Stream) -> Bytes::Stream`.
Fast-path `v < 8` in 1 row (`W1 ≈ 26`); enforces `flag < 16` and full `[0, 2^56)` range. -/
def codecWriteTag4Body (qual : String → String) (byteTy : Lower.Ty) : Expr :=
  seqE (.builtin (.assertEq (assertion "codec.write_tag4: flag < 16"))
    [callE "UInt8::raw_lt" [vE "flag", litE 16], litE 1]) <|
  letE "fshift" (mulE (litE 16) (vE "flag")) <|
  decompose56E (vE "v") "codec.write_tag4: hi" "codec.write_tag4: rec" <|
  matchE (sumExprs [vE "h1", vE "h2", vE "h3", vE "h4", vE "h5", vE "h6"])
    [(.literal 0,
      matchE (callE "UInt8::raw_lt" [vE "h0", litE 8])
        [(.literal 1,
          listConsE byteTy (callE "UInt8::from_field" [addE (vE "fshift") (vE "h0")]) (vE "tail")),
         (.wildcard, callE (qual "write_tag_tail") [vE "fshift", litE 4, vE "v", vE "tail"])]),
     (.wildcard, callE (qual "write_tag_tail") [vE "fshift", litE 4, vE "v", vE "tail"])]

/-- `IxCodec::split_56_8_to_32_32(lo56: Field, hi8: Field) -> (Field, Field)`.
1-row checked conversion from `(lo56, hi8)` (`lo56 < 2^56, hi8 < 256`) to `(lo32, hi32)`. -/
def codecSplit568To3232Body : Expr :=
  .letValue (.array [.bind "h0", .bind "h1", .bind "h2", .bind "h3",
                     .bind "h4", .bind "h5", .bind "h6", .bind "h7"])
    (.hint (.array .field 8) (vE "lo56") "bytes_le") <|
  .letValue (.tuple [.bind "u0", .bind "u1"]) (callE "UInt8::from_fields" [vE "h0", vE "h1"]) <|
  .letValue (.tuple [.bind "u2", .bind "u3"]) (callE "UInt8::from_fields" [vE "h2", vE "h3"]) <|
  .letValue (.tuple [.bind "u4", .bind "u5"]) (callE "UInt8::from_fields" [vE "h4", vE "h5"]) <|
  .letValue (.tuple [.bind "u6", .bind "u7"]) (callE "UInt8::from_fields" [vE "h6", vE "hi8"]) <|
  seqE (.builtin (.assertEq (assertion "codec.split_56_8: recompose"))
    [pack7F (vE "h0") (vE "h1") (vE "h2") (vE "h3") (vE "h4") (vE "h5") (vE "h6"), vE "lo56"]) <|
  .tuple [pack4F (vE "h0") (vE "h1") (vE "h2") (vE "h3"),
          pack4F (vE "h4") (vE "h5") (vE "h6") (vE "hi8")]

/-- All 17 functions of the standalone `IxCodec` Formal Aiur module (7 helpers + 10 public chips). -/
def codecPrimFunctions : List Fn :=
  [ { name := "read_u64_le", params := [("n", .field), ("s", byteStreamTy)],
      result := .tuple [.field, .field, .field, byteStreamTy], isInline := false,
      body := codecReadU64LeBody u8Ty }
  , { name := "read_tag_u64_add", params := [("h", .field), ("s", byteStreamTy)],
      result := .tuple [.field, .field, .field, byteStreamTy], isInline := false,
      body := codecReadTagU64AddBody u8Ty }
  , { name := "read_tag_wide", params := [("c", .field), ("h", .field), ("s", byteStreamTy)],
      result := .tuple [.field, .field, .field, byteStreamTy], isInline := false,
      body := codecReadTagWideBody id }
  , { name := "read_tag_tail", params := [("q", .field), ("h", .field), ("s", byteStreamTy)],
      result := .tuple [.field, .field, .field, byteStreamTy], isInline := false,
      body := codecReadTagTailBody id u8Ty }
  , { name := "read_tag0", params := [("s", byteStreamTy)],
      result := .tuple [.field, .field, .field, byteStreamTy], isInline := false,
      body := codecReadTag0Body id u8Ty }
  , { name := "read_tag2", params := [("s", byteStreamTy)],
      result := .tuple [.field, .field, .field, .field, byteStreamTy], isInline := false,
      body := codecReadTag2Body id u8Ty }
  , { name := "read_tag4", params := [("s", byteStreamTy)],
      result := .tuple [.field, .field, .field, .field, byteStreamTy], isInline := false,
      body := codecReadTag4Body id u8Ty }
  , { name := "read_addr32", params := [("s", byteStreamTy)],
      result := .tuple [.field, .array .field 8, byteStreamTy], isInline := false,
      body := codecReadAddr32Body u8Ty }
  , { name := "read_bytes_slice", params := [("n", .field), ("s", byteStreamTy)],
      result := .tuple [.field, byteStreamTy, byteStreamTy], isInline := false,
      body := codecReadBytesSliceBody id u8Ty }
  , { name := "skip_bytes_n", params := [("n", .field), ("s", byteStreamTy)],
      result := .tuple [.field, byteStreamTy], isInline := false,
      body := codecSkipBytesNBody id u8Ty }
  , { name := "write_u32_le", params := [("w", .field), ("tail", byteStreamTy)],
      result := byteStreamTy, isInline := false,
      body := codecWriteU32LeBody u8Ty }
  , { name := "write_tag_wide48",
      params := [("fshift", .field), ("h", .field), ("v", .field), ("tail", byteStreamTy)],
      result := byteStreamTy, isInline := false,
      body := codecWriteTagWide48Body u8Ty }
  , { name := "write_tag_wide",
      params := [("fshift", .field), ("h", .field), ("v", .field), ("tail", byteStreamTy)],
      result := byteStreamTy, isInline := false,
      body := codecWriteTagWideBody id u8Ty }
  , { name := "write_tag_tail",
      params := [("fshift", .field), ("h", .field), ("v", .field), ("tail", byteStreamTy)],
      result := byteStreamTy, isInline := false,
      body := codecWriteTagTailBody id u8Ty }
  , { name := "write_tag0", params := [("v", .field), ("tail", byteStreamTy)],
      result := byteStreamTy, isInline := false,
      body := codecWriteTag0Body id u8Ty }
  , { name := "write_tag4", params := [("flag", .field), ("v", .field), ("tail", byteStreamTy)],
      result := byteStreamTy, isInline := false,
      body := codecWriteTag4Body id u8Ty }
  , { name := "split_56_8_to_32_32", params := [("lo56", .field), ("hi8", .field)],
      result := .tuple [.field, .field], isInline := false,
      body := codecSplit568To3232Body }
  ]

/-- Standalone Formal Aiur module `IxCodec` exporting all 17 verified codec chips. -/
def codecPrimModule : Aiur.Modules.Program Nat :=
  { modules := [{
      name := "IxCodec"
      body := .definitions { program := { functions := codecPrimFunctions } }
    }] }

private theorem isPlainExpr_popOneE (byteTy : Lower.Ty) (cur : Expr) (bVar rVar : String)
    (failExpr contExpr : Expr)
    (hcur : isPlainExpr cur = true) (hf : isPlainExpr failExpr = true)
    (hc : isPlainExpr contExpr = true) :
    isPlainExpr (popOneE byteTy cur bVar rVar failExpr contExpr) = true := by
  simp [popOneE, matchE, isPlainExpr, isPlainArms, hcur, hf, hc]

private theorem isPlainExpr_popBytesE (byteTy : Lower.Ty) (failExpr : Expr)
    (hf : isPlainExpr failExpr = true) :
    ∀ (vars : List String) (cur : Expr) (restVar : String) (cont : Expr),
      isPlainExpr cur = true → isPlainExpr cont = true →
      isPlainExpr (popBytesE byteTy failExpr vars cur restVar cont) = true
  | [], cur, restVar, cont, hcur, hc => by
    simp [popBytesE, letE, isPlainExpr, hcur, hc]
  | [bVar], cur, restVar, cont, hcur, hc =>
    isPlainExpr_popOneE byteTy cur bVar restVar failExpr cont hcur hf hc
  | bVar :: b2 :: more, cur, restVar, cont, hcur, hc =>
    isPlainExpr_popOneE byteTy cur bVar (bVar ++ "_r") failExpr _ hcur hf
      (isPlainExpr_popBytesE byteTy failExpr hf (b2 :: more) (vE (bVar ++ "_r")) restVar cont
        (by simp [vE, isPlainExpr]) hc)

private theorem isPlainExpr_codecReadTagU64AddCont :
    isPlainExpr codecReadTagU64AddCont = true := rfl

private theorem isPlainExpr_codecReadTagU64AddBody (byteTy : Lower.Ty) :
    isPlainExpr (codecReadTagU64AddBody byteTy) = true :=
  isPlainExpr_popBytesE byteTy _ rfl _ _ _ _ rfl isPlainExpr_codecReadTagU64AddCont

/-- Every function emitted in `codecPrimModule` is strictly plain (`Lower.isPlainExpr = true`). -/
theorem codecPrimFunctions_plain : ∀ f ∈ codecPrimFunctions, isPlainExpr f.body = true := by
  intro f hf
  simp only [codecPrimFunctions, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact isPlainExpr_codecReadTagU64AddBody _ | rfl

end CodecPrimBodies

/-! ## Section 3: Elaborated ASTs, World Hypotheses & Executable Checkers -/

section WorldAndChecker

variable {F : Type} [Field F] [DecidableEq F]

private def codecQual (nm : String) : String := "IxCodec::" ++ nm

private abbrev elabBody (e : Expr) : Aiur.Generic.Expr F :=
  e.map (Nat.cast : Nat → F)

private abbrev byteTyF : Lower.Ty := .field

/-- Expected elaborated `UInt8::to_field` body. -/
def u8ToFieldBody : Aiur.Generic.Expr F := .var "byte"

/-- Expected elaborated `UInt8::from_fields` body. -/
def u8FromFieldsBody : Aiur.Generic.Expr F :=
  .letValue .wildcard (.call "UInt8::range_pair" (some []) [.var "a", .var "b"])
    (.tuple [.var "a", .var "b"])

/-- Expected elaborated `UInt8::bit_decomposition` body. -/
def u8BitDecompBody : Aiur.Generic.Expr F :=
  .call "UInt8::raw_bit_decomposition" (some []) [.var "x"]

/-- Expected elaborated `UInt8::raw_lt` body. -/
def u8RawLtBody : Aiur.Generic.Expr F :=
  .letValue (.tuple [.wildcard, .bind "borrow"])
    (.call "UInt8::raw_sub" (some []) [.var "a", .var "b"])
    (.var "borrow")

/-- Expected elaborated `(name, params, body)` table for all 17 `IxCodec::*` functions (over `Nat`). -/
def expectedCodecPrimFnsNat : List (String × List String × Expr) :=
  [ ("IxCodec::read_u64_le", ["n", "s"], codecReadU64LeBody byteTyF)
  , ("IxCodec::read_tag_u64_add", ["h", "s"], codecReadTagU64AddBody byteTyF)
  , ("IxCodec::read_tag_wide", ["c", "h", "s"], codecReadTagWideBody codecQual)
  , ("IxCodec::read_tag_tail", ["q", "h", "s"], codecReadTagTailBody codecQual byteTyF)
  , ("IxCodec::read_tag0", ["s"], codecReadTag0Body codecQual byteTyF)
  , ("IxCodec::read_tag2", ["s"], codecReadTag2Body codecQual byteTyF)
  , ("IxCodec::read_tag4", ["s"], codecReadTag4Body codecQual byteTyF)
  , ("IxCodec::read_addr32", ["s"], codecReadAddr32Body byteTyF)
  , ("IxCodec::read_bytes_slice", ["n", "s"], codecReadBytesSliceBody codecQual byteTyF)
  , ("IxCodec::skip_bytes_n", ["n", "s"], codecSkipBytesNBody codecQual byteTyF)
  , ("IxCodec::write_u32_le", ["w", "tail"], codecWriteU32LeBody byteTyF)
  , ("IxCodec::write_tag_wide48", ["fshift", "h", "v", "tail"], codecWriteTagWide48Body byteTyF)
  , ("IxCodec::write_tag_wide", ["fshift", "h", "v", "tail"], codecWriteTagWideBody codecQual byteTyF)
  , ("IxCodec::write_tag_tail", ["fshift", "h", "v", "tail"], codecWriteTagTailBody codecQual byteTyF)
  , ("IxCodec::write_tag0", ["v", "tail"], codecWriteTag0Body codecQual byteTyF)
  , ("IxCodec::write_tag4", ["flag", "v", "tail"], codecWriteTag4Body codecQual byteTyF)
  , ("IxCodec::split_56_8_to_32_32", ["lo56", "hi8"], codecSplit568To3232Body)
  ]

/-- Expected elaborated `(name, params, body)` table for all 17 `IxCodec::*` functions (over `F`). -/
def expectedCodecPrimFns : List (String × List String × Aiur.Generic.Expr F) :=
  expectedCodecPrimFnsNat.map fun entry => (entry.1, entry.2.1, elabBody entry.2.2)

/-- Base `UInt8` operational contracts needed by `IxCodec` (zero new lookup tables!). -/
structure CodecPrimBaseContracts (world : World F) : Prop where
  u8_to_field : ∀ v h r h', EvalFn world "UInt8::to_field" [v] h r h' → r = v ∧ h' = h
  u8_from_field : ∀ v h r h', EvalFn world "UInt8::from_field" [v] h r h' →
    r = v ∧ h' = h ∧ ∃ b : Nat, b < 256 ∧ v = .field (b : F)
  u8_from_fields : ∀ va vb h r h', EvalFn world "UInt8::from_fields" [va, vb] h r h' →
    r = .tuple [va, vb] ∧ h' = h ∧
    ∃ a b : Nat, a < 256 ∧ b < 256 ∧ va = .field (a : F) ∧ vb = .field (b : F)
  u8_bit_decomposition : ∀ v h r h', EvalFn world "UInt8::bit_decomposition" [v] h r h' →
    h' = h ∧ ∃ b : Nat, b < 256 ∧ v = .field (b : F) ∧
      r = .tuple ((List.range 8).map fun i => .field (((b / 2 ^ i) % 2 : Nat) : F))
  u8_raw_add : ∀ va vb h r h', EvalFn world "UInt8::raw_add" [va, vb] h r h' →
    h' = h ∧ ∃ a b : Nat, a < 256 ∧ b < 256 ∧ va = .field (a : F) ∧ vb = .field (b : F) ∧
      r = .tuple [.field (((a + b) % 256 : Nat) : F), .field (((a + b) / 256 : Nat) : F)]
  u8_raw_lt : ∀ va vb h r h', EvalFn world "UInt8::raw_lt" [va, vb] h r h' →
    h' = h ∧ ∃ a b : Nat, a < 256 ∧ b < 256 ∧ va = .field (a : F) ∧ vb = .field (b : F) ∧
      r = .field ((if a < b then 1 else 0 : Nat) : F)

/-- Complete world hypothesis for `IxCodec`: base `UInt8` contracts plus all 17 functions. -/
structure CodecPrimWorld (world : World F) : Prop where
  base : CodecPrimBaseContracts world
  hasFn : ∀ entry ∈ expectedCodecPrimFns (F := F),
    WorldHasFn world entry.1 entry.2.1 entry.2.2

private def checkFnBody (s : Generic.Source F) (nm : String) (ps : List String)
    (body : Aiur.Generic.Expr F) : Bool :=
  match s.program.findFunction? nm with
  | some f => f.typeParams.isEmpty && (f.params.map Prod.fst == ps) && (f.body == body)
  | none => false

private def u8Pairs : List (Nat × Nat) :=
  (List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)

/-- Check the 5 existing `UInt8` static maps and 7 backing tables used by `IxCodec`. -/
def checkCodecPrimBaseTables (s : Generic.Source F) : Bool :=
  checkNoFunction s "UInt8::from_field" &&
  checkNoFunction s "UInt8::raw_bit_decomposition" &&
  checkNoFunction s "UInt8::range_pair" &&
  checkNoFunction s "UInt8::raw_add" &&
  checkNoFunction s "UInt8::raw_sub" &&
  checkMap s "UInt8::from_field" "UInt8::byte_inputs" "UInt8::byte_values" &&
  checkMap s "UInt8::raw_bit_decomposition" "UInt8::byte_inputs" "UInt8::byte_bits" &&
  checkMap s "UInt8::range_pair" "UInt8::pair_inputs" "UInt8::pair_units" &&
  checkMap s "UInt8::raw_add" "UInt8::pair_inputs" "UInt8::pair_adds" &&
  checkMap s "UInt8::raw_sub" "UInt8::pair_inputs" "UInt8::pair_subs" &&
  checkTable s "UInt8::byte_inputs"
    ((List.range 256).map fun (x : Nat) => .tuple [.field (x : F)]) &&
  checkTable s "UInt8::byte_values"
    ((List.range 256).map fun (x : Nat) => .field (x : F)) &&
  checkTable s "UInt8::byte_bits"
    ((List.range 256).map fun (x : Nat) =>
      .tuple ((List.range 8).map fun (i : Nat) => .field (((x / 2 ^ i) % 2 : Nat) : F))) &&
  checkTable s "UInt8::pair_inputs"
    (u8Pairs.map fun (a, b) => .tuple [.field (a : F), .field (b : F)]) &&
  checkTable s "UInt8::pair_units"
    (u8Pairs.map fun _ => .tuple []) &&
  checkTable s "UInt8::pair_adds"
    (u8Pairs.map fun (a, b) =>
      .tuple [.field (((a + b) % 256 : Nat) : F), .field (((a + b) / 256 : Nat) : F)]) &&
  checkTable s "UInt8::pair_subs"
    (u8Pairs.map fun (a, b) =>
      .tuple [.field (((a + 256 - b) % 256 : Nat) : F),
              .field ((if a < b then 1 else 0 : Nat) : F)])

/-- Check the 4 `UInt8` inline wrappers used by `IxCodec`. -/
def checkCodecPrimBaseFns (s : Generic.Source F) : Bool :=
  checkFnBody s "UInt8::to_field" ["byte"] u8ToFieldBody &&
  checkFnBody s "UInt8::from_fields" ["a", "b"] u8FromFieldsBody &&
  checkFnBody s "UInt8::bit_decomposition" ["x"] u8BitDecompBody &&
  checkFnBody s "UInt8::raw_lt" ["a", "b"] u8RawLtBody

/-- Check all 17 elaborated `IxCodec::*` functions in `s`. -/
def checkCodecPrimFunctions (s : Generic.Source F) : Bool :=
  (expectedCodecPrimFns (F := F)).all fun entry =>
    decide (entry.1.toList.head? ≠ some '$') &&
    checkFnBody s entry.1 entry.2.1 entry.2.2

/-- Complete computable world check for `IxCodec`. -/
def checkCodecPrimWorld (s : Generic.Source F) : Bool :=
  checkCodecPrimBaseTables s && checkCodecPrimBaseFns s && checkCodecPrimFunctions s

/-! ### Symbolic `UInt8` Map & Wrapper Soundness Proofs -/

private theorem mem_zip_map_iff {α β γ : Type*} {f : α → β} {g : α → γ}
    {l : List α} {b : β} {c : γ} :
    (b, c) ∈ (l.map f).zip (l.map g) ↔ ∃ x ∈ l, f x = b ∧ g x = c := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨x, hx, rfl, rfl⟩)
      · exact ⟨a, .inl rfl, rfl, rfl⟩
      · exact ⟨x, .inr hx, rfl, rfl⟩
    · rintro ⟨x, rfl | hx, rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨x, hx, rfl, rfl⟩

private theorem mem_u8Pairs_iff {p : Nat × Nat} :
    p ∈ u8Pairs ↔ p.1 < 256 ∧ p.2 < 256 := by
  rcases p with ⟨a, b⟩
  simp [u8Pairs, List.mem_flatMap, List.mem_map, List.mem_range]

omit [Field F] [DecidableEq F] in
private theorem isPlainExpr_constantExpr :
    ∀ (c : Constant F), isPlainExpr (Generic.constantExpr c) = true
  | .field _ => by simp [Generic.constantExpr, isPlainExpr]
  | .tuple xs => by
    simp only [Generic.constantExpr, isPlainExpr]
    have aux : ∀ (ys : List (Constant F)),
        (∀ y ∈ ys, isPlainExpr (Generic.constantExpr y) = true) →
        isPlainList (ys.map Generic.constantExpr) = true := by
      intro ys hy
      induction ys with
      | nil => rfl
      | cons y ys' ih =>
        simp [isPlainList, hy y List.mem_cons_self, ih (fun z hz => hy z (List.mem_cons_of_mem _ hz))]
    exact aux xs (fun y _ => isPlainExpr_constantExpr y)
  | .construct _ _ xs => by
    simp only [Generic.constantExpr, isPlainExpr]
    have aux : ∀ (ys : List (Constant F)),
        (∀ y ∈ ys, isPlainExpr (Generic.constantExpr y) = true) →
        isPlainList (ys.map Generic.constantExpr) = true := by
      intro ys hy
      induction ys with
      | nil => rfl
      | cons y ys' ih =>
        simp [isPlainList, hy y List.mem_cons_self, ih (fun z hz => hy z (List.mem_cons_of_mem _ hz))]
    exact aux xs (fun y _ => isPlainExpr_constantExpr y)

private theorem evalExpr_constantExpr_inv {world : World F} {types : Types}
    {locals : Environment F Nat} :
    ∀ (c : Constant F) {h h' : Heap F} {r : SourceValue F},
      EvalExpr world types locals (Generic.constantExpr c) h r h' →
      r = c.toValue ∧ h' = h
  | .field x, _, _, _, ev => by
    simp only [Generic.constantExpr] at ev
    cases ev
    exact ⟨by simp [Constant.toValue, Value.mapAddress], rfl⟩
  | .tuple xs, h, h', r, ev => by
    simp only [Generic.constantExpr] at ev
    cases ev with
    | tuple hargs =>
      have aux : ∀ (ys : List (Constant F)) (h1 h2 : Heap F) (vs : List (SourceValue F)),
          (∀ y ∈ ys, ∀ h1 h2 r, EvalExpr world types locals (Generic.constantExpr y) h1 r h2 →
            r = y.toValue ∧ h2 = h1) →
          EvalArgs world types locals (ys.map Generic.constantExpr) h1 vs h2 →
          vs = ys.map Constant.toValue ∧ h2 = h1 := by
        intro ys
        induction ys with
        | nil =>
          intro h1 h2 vs _ ha; cases ha; exact ⟨rfl, rfl⟩
        | cons y ys' ih =>
          intro h1 h2 vs hy ha
          cases ha with
          | cons e1 e2 =>
            obtain ⟨rfl, rfl⟩ := hy y List.mem_cons_self _ _ _ e1
            obtain ⟨rfl, rfl⟩ := ih _ _ _ (fun z hz => hy z (List.mem_cons_of_mem _ hz)) e2
            exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := aux xs h h' _ (fun y _ _ _ _ => evalExpr_constantExpr_inv y) hargs
      exact ⟨by simp [Constant.toValue, Value.mapAddress], rfl⟩
  | .construct n c xs, h, h', r, ev => by
    simp only [Generic.constantExpr] at ev
    cases ev with
    | construct hargs =>
      have aux : ∀ (ys : List (Constant F)) (h1 h2 : Heap F) (vs : List (SourceValue F)),
          (∀ y ∈ ys, ∀ h1 h2 r, EvalExpr world types locals (Generic.constantExpr y) h1 r h2 →
            r = y.toValue ∧ h2 = h1) →
          EvalArgs world types locals (ys.map Generic.constantExpr) h1 vs h2 →
          vs = ys.map Constant.toValue ∧ h2 = h1 := by
        intro ys
        induction ys with
        | nil =>
          intro h1 h2 vs _ ha; cases ha; exact ⟨rfl, rfl⟩
        | cons y ys' ih =>
          intro h1 h2 vs hy ha
          cases ha with
          | cons e1 e2 =>
            obtain ⟨rfl, rfl⟩ := hy y List.mem_cons_self _ _ _ e1
            obtain ⟨rfl, rfl⟩ := ih _ _ _ (fun z hz => hy z (List.mem_cons_of_mem _ hz)) e2
            exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := aux xs h h' _ (fun y _ _ _ _ => evalExpr_constantExpr_inv y) hargs
      exact ⟨by simp [Constant.toValue, Value.mapAddress, instanceName, Instance.symbol], rfl⟩

private theorem evalFn_map_inv (s : Generic.Source F) {name : String}
    (hNoFn : s.program.sourceFunction? name = none)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn s.world name args h r h') :
    ∃ row : Constant F, lookupMap s.tables name args = .ok row ∧ r = row.toValue ∧ h' = h := by
  cases ev with
  | intro prep body =>
    simp only [Generic.Source.world, sourceWorld, hNoFn, bind, Except.bind, pure, Except.pure] at prep
    cases hlook : lookupMap s.tables name args with
    | error _ => simp [hlook] at prep
    | ok row =>
      simp only [hlook, Except.ok.injEq, Prod.mk.injEq] at prep
      obtain ⟨rfl, rfl, rfl⟩ := prep
      obtain ⟨rfl, rfl⟩ := evalExpr_constantExpr_inv row body
      exact ⟨row, rfl, rfl, rfl⟩
  | returned prep body =>
    simp only [Generic.Source.world, sourceWorld, hNoFn, bind, Except.bind, pure, Except.pure] at prep
    cases hlook : lookupMap s.tables name args with
    | error _ => simp [hlook] at prep
    | ok row =>
      simp only [hlook, Except.ok.injEq, Prod.mk.injEq] at prep
      obtain ⟨rfl, rfl, rfl⟩ := prep
      exact False.elim (no_evalExit_of_plain (isPlainExpr_constantExpr row) body)

private theorem evalExpr_let_wild_bind_inv {world : World F} {types : Types}
    {locals : Environment F Nat} {y : String} {e b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals (.letValue (.tuple [.wildcard, .bind y]) e b) h r h') :
    ∃ vx vy hm,
      EvalExpr world types locals e h (.tuple [vx, vy]) hm ∧
      EvalExpr world types ((y, vy) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨v0, v1, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

/-- Soundness of `checkCodecPrimBaseTables && checkCodecPrimBaseFns`: produces all 6 base
`UInt8` contracts symbolically without expanding any lookup table! -/
theorem codecPrimBaseContracts_of_check {s : Generic.Source F}
    (ht : checkCodecPrimBaseTables s = true) (hf : checkCodecPrimBaseFns s = true) :
    CodecPrimBaseContracts s.world := by
  simp only [checkCodecPrimBaseTables, Bool.and_eq_true, and_assoc] at ht
  obtain ⟨hnFF, hnBD, hnRP, hnAdd, hnSub,
          hmFF, hmBD, hmRP, hmAdd, hmSub,
          htBI, htBV, htBB, htPI, htPU, htPA, htPS⟩ := ht
  simp only [checkCodecPrimBaseFns, checkFnBody, Bool.and_eq_true, and_assoc] at hf
  obtain ⟨hfToF, hfFFs, hfBD, hfRLt⟩ := hf
  have hToF := worldHasFn_of_check s (by decide) hfToF
  have hFFs := worldHasFn_of_check s (by decide) hfFFs
  have hBD := worldHasFn_of_check s (by decide) hfBD
  have hRLt := worldHasFn_of_check s (by decide) hfRLt
  obtain ⟨mFF, hmFF', hinFF, houtFF⟩ := checkMap_sound hmFF
  obtain ⟨mBD, hmBD', hinBD, houtBD⟩ := checkMap_sound hmBD
  obtain ⟨mRP, hmRP', hinRP, houtRP⟩ := checkMap_sound hmRP
  obtain ⟨mAdd, hmAdd', hinAdd, houtAdd⟩ := checkMap_sound hmAdd
  obtain ⟨mSub, hmSub', hinSub, houtSub⟩ := checkMap_sound hmSub
  obtain ⟨tBI, htBI', hrBI⟩ := checkTable_sound htBI
  obtain ⟨tBV, htBV', hrBV⟩ := checkTable_sound htBV
  obtain ⟨tBB, htBB', hrBB⟩ := checkTable_sound htBB
  obtain ⟨tPI, htPI', hrPI⟩ := checkTable_sound htPI
  obtain ⟨tPU, htPU', hrPU⟩ := checkTable_sound htPU
  obtain ⟨tPA, htPA', hrPA⟩ := checkTable_sound htPA
  obtain ⟨tPS, htPS', hrPS⟩ := checkTable_sound htPS
  have hRangePair : ∀ va vb h r h', EvalFn s.world "UInt8::range_pair" [va, vb] h r h' →
      r = .tuple [] ∧ h' = h ∧ ∃ a b : Nat, a < 256 ∧ b < 256 ∧ va = .field (a : F) ∧ vb = .field (b : F) := by
    intro va vb h r h' ev
    obtain ⟨row, hlook, rfl, rfl⟩ := evalFn_map_inv s (checkNoFunction_sound hnRP) ev
    obtain ⟨map, key, hfm, _, _, hkey, hmem, _⟩ := Aiur.lookupMap_spec hlook
    rw [hmRP', Option.some.injEq] at hfm; subst hfm
    simp only [Aiur.Program.mapRows, hinRP, houtRP, htPI', htPU', hrPI, hrPU] at hmem
    obtain ⟨⟨a, b⟩, hab, hkeq, hreq⟩ := mem_zip_map_iff.mp hmem
    obtain ⟨ha, hb⟩ := mem_u8Pairs_iff.mp hab
    subst hkeq hreq
    have hv := Aiur.Value.toConstant_spec hkey
    simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
      List.cons.injEq, and_true] at hv
    exact ⟨by simp [Constant.toValue, Value.mapAddress], rfl, a, b, ha, hb, hv.1.symm, hv.2.symm⟩
  have hRawBD : ∀ v h r h', EvalFn s.world "UInt8::raw_bit_decomposition" [v] h r h' →
      h' = h ∧ ∃ b : Nat, b < 256 ∧ v = .field (b : F) ∧
        r = .tuple ((List.range 8).map fun i => .field (((b / 2 ^ i) % 2 : Nat) : F)) := by
    intro v h r h' ev
    obtain ⟨row, hlook, rfl, rfl⟩ := evalFn_map_inv s (checkNoFunction_sound hnBD) ev
    obtain ⟨map, key, hfm, _, _, hkey, hmem, _⟩ := Aiur.lookupMap_spec hlook
    rw [hmBD', Option.some.injEq] at hfm; subst hfm
    simp only [Aiur.Program.mapRows, hinBD, houtBD, htBI', htBB', hrBI, hrBB] at hmem
    obtain ⟨b, hb, hkeq, hreq⟩ := (mem_zip_map_iff (l := List.range 256)).mp hmem
    have hblt : b < 256 := List.mem_range.mp hb
    subst hkeq hreq
    have hv := Aiur.Value.toConstant_spec hkey
    simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
      List.cons.injEq, and_true] at hv
    refine ⟨rfl, b, hblt, hv.symm, ?_⟩
    simp [Constant.toValue, Value.mapAddress, List.map_map]
  have hRawSub : ∀ va vb h r h', EvalFn s.world "UInt8::raw_sub" [va, vb] h r h' →
      h' = h ∧ ∃ a b : Nat, a < 256 ∧ b < 256 ∧ va = .field (a : F) ∧ vb = .field (b : F) ∧
        r = .tuple [.field (((a + 256 - b) % 256 : Nat) : F),
                    .field ((if a < b then 1 else 0 : Nat) : F)] := by
    intro va vb h r h' ev
    obtain ⟨row, hlook, rfl, rfl⟩ := evalFn_map_inv s (checkNoFunction_sound hnSub) ev
    obtain ⟨map, key, hfm, _, _, hkey, hmem, _⟩ := Aiur.lookupMap_spec hlook
    rw [hmSub', Option.some.injEq] at hfm; subst hfm
    simp only [Aiur.Program.mapRows, hinSub, houtSub, htPI', htPS', hrPI, hrPS] at hmem
    obtain ⟨⟨a, b⟩, hab, hkeq, hreq⟩ := mem_zip_map_iff.mp hmem
    obtain ⟨ha, hb⟩ := mem_u8Pairs_iff.mp hab
    subst hkeq hreq
    have hv := Aiur.Value.toConstant_spec hkey
    simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
      List.cons.injEq, and_true] at hv
    exact ⟨rfl, a, b, ha, hb, hv.1.symm, hv.2.symm, by simp [Constant.toValue, Value.mapAddress]⟩
  exact {
    u8_to_field := fun v h r h' ev => by
      obtain ⟨_, body⟩ := evalFn_plain_inv hToF rfl ev
      obtain ⟨hl, rfl⟩ := evalExpr_var_inv body
      simp at hl; exact ⟨hl.symm, rfl⟩
    u8_from_field := fun v h r h' ev => by
      obtain ⟨row, hlook, rfl, rfl⟩ := evalFn_map_inv s (checkNoFunction_sound hnFF) ev
      obtain ⟨map, key, hfm, _, _, hkey, hmem, _⟩ := Aiur.lookupMap_spec hlook
      rw [hmFF', Option.some.injEq] at hfm; subst hfm
      simp only [Aiur.Program.mapRows, hinFF, houtFF, htBI', htBV', hrBI, hrBV] at hmem
      obtain ⟨x, hx, hkeq, hreq⟩ := (mem_zip_map_iff (l := List.range 256)).mp hmem
      have hxlt : x < 256 := List.mem_range.mp hx
      subst hkeq hreq
      have hv := Aiur.Value.toConstant_spec hkey
      simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
        List.cons.injEq, and_true] at hv
      exact ⟨by simp [Constant.toValue, Value.mapAddress, hv], rfl, x, hxlt, hv.symm⟩
    u8_from_fields := fun va vb h r h' ev => by
      obtain ⟨_, body⟩ := evalFn_plain_inv hFFs rfl ev
      obtain ⟨_, _, evRP, evTup⟩ := evalExpr_let_wildcard_inv body
      obtain ⟨va', vb', _, _, eva, evb, cal⟩ := evalExpr_call2_inv evRP
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb
      obtain ⟨_, rfl, a, b, ha, hb, rfl, rfl⟩ := hRangePair _ _ _ _ _ cal
      obtain ⟨v0, v1, _, e0, e1, rfl⟩ := evalExpr_tuple2_inv evTup
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e0
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
      exact ⟨rfl, rfl, a, b, ha, hb, rfl, rfl⟩
    u8_bit_decomposition := fun v h r h' ev => by
      obtain ⟨_, body⟩ := evalFn_plain_inv hBD rfl ev
      obtain ⟨v', _, evV, cal⟩ := evalExpr_call1_inv body
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evV
      exact hRawBD _ _ _ _ cal
    u8_raw_add := fun va vb h r h' ev => by
      obtain ⟨row, hlook, rfl, rfl⟩ := evalFn_map_inv s (checkNoFunction_sound hnAdd) ev
      obtain ⟨map, key, hfm, _, _, hkey, hmem, _⟩ := Aiur.lookupMap_spec hlook
      rw [hmAdd', Option.some.injEq] at hfm; subst hfm
      simp only [Aiur.Program.mapRows, hinAdd, houtAdd, htPI', htPA', hrPI, hrPA] at hmem
      obtain ⟨⟨a, b⟩, hab, hkeq, hreq⟩ := mem_zip_map_iff.mp hmem
      obtain ⟨ha, hb⟩ := mem_u8Pairs_iff.mp hab
      subst hkeq hreq
      have hv := Aiur.Value.toConstant_spec hkey
      simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
        List.cons.injEq, and_true] at hv
      exact ⟨rfl, a, b, ha, hb, hv.1.symm, hv.2.symm, by simp [Constant.toValue, Value.mapAddress]⟩
    u8_raw_lt := fun va vb h r h' ev => by
      obtain ⟨_, body⟩ := evalFn_plain_inv hRLt rfl ev
      obtain ⟨vx, vy, _, evSub, evVar⟩ := evalExpr_let_wild_bind_inv body
      obtain ⟨va', vb', _, _, eva, evb, cal⟩ := evalExpr_call2_inv evSub
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb
      obtain ⟨rfl, a, b, ha, hb, rfl, rfl, hsubEq⟩ := hRawSub _ _ _ _ _ cal
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hsubEq
      obtain ⟨rfl, rfl⟩ := hsubEq
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq rfl evVar
      exact ⟨rfl, a, b, ha, hb, rfl, rfl, rfl⟩
  }

/-- Soundness of `checkCodecPrimWorld`: constructs `CodecPrimWorld s.world`. -/
theorem codecPrimWorld_of_check {s : Generic.Source F}
    (h : checkCodecPrimWorld s = true) : CodecPrimWorld s.world := by
  simp only [checkCodecPrimWorld, Bool.and_eq_true] at h
  obtain ⟨⟨ht, hf⟩, hfns⟩ := h
  have hall := List.all_eq_true.mp hfns
  exact {
    base := codecPrimBaseContracts_of_check ht hf
    hasFn := fun entry hmem => by
      have he := hall entry hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq, checkFnBody] at he
      exact worldHasFn_of_check s he.1 he.2
  }

/-! ### `CodecPrimWorld` Accessors & Plainness Facts -/

private theorem codecWorld_hasFn {world : World F} (w : CodecPrimWorld world)
    (nm : String) (ps : List String) (body : Expr)
    (hmem : (nm, ps, body) ∈ expectedCodecPrimFnsNat) :
    WorldHasFn world nm ps (elabBody body) :=
  w.hasFn (nm, ps, elabBody body) (List.mem_map.mpr ⟨(nm, ps, body), hmem, rfl⟩)

omit [DecidableEq F] in
private theorem isPlainExpr_elabBody {e : Expr} (h : isPlainExpr e = true) :
    isPlainExpr (elabBody (F := F) e) = true := by
  rw [isPlainExpr_map]; exact h

end WorldAndChecker

/-! ## Section 4: Operational `EvalFn` Soundness Theorems for All `IxCodec::*` Chips -/

section ChipSoundness

variable {F : Type} [Field F] [DecidableEq F]

/-! ### Reusable `EvalExpr` / `EvalExprN` Stream & Arithmetic Helpers -/

private theorem evalExpr_tuple3_inv {world : World F} {types : Types}
    {locals : Environment F Nat} {e0 e1 e2 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals (.tuple [e0, e1, e2]) h r h') :
    ∃ v0 v1 v2 h1 h2,
      EvalExpr world types locals e0 h v0 h1 ∧
      EvalExpr world types locals e1 h1 v1 h2 ∧
      EvalExpr world types locals e2 h2 v2 h' ∧
      r = .tuple [v0, v1, v2] := by
  cases ev with
  | tuple ha =>
    cases ha with | cons a0 t1 =>
    cases t1 with | cons a1 t2 =>
    cases t2 with | cons a2 t3 =>
    cases t3
    exact ⟨_, _, _, _, _, a0, a1, a2, rfl⟩

private theorem evalExpr_tuple4_inv {world : World F} {types : Types}
    {locals : Environment F Nat} {e0 e1 e2 e3 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals (.tuple [e0, e1, e2, e3]) h r h') :
    ∃ v0 v1 v2 v3 h1 h2 h3,
      EvalExpr world types locals e0 h v0 h1 ∧
      EvalExpr world types locals e1 h1 v1 h2 ∧
      EvalExpr world types locals e2 h2 v2 h3 ∧
      EvalExpr world types locals e3 h3 v3 h' ∧
      r = .tuple [v0, v1, v2, v3] := by
  cases ev with
  | tuple ha =>
    cases ha with | cons a0 t1 =>
    cases t1 with | cons a1 t2 =>
    cases t2 with | cons a2 t3 =>
    cases t3 with | cons a3 t4 =>
    cases t4
    exact ⟨_, _, _, _, _, _, _, a0, a1, a2, a3, rfl⟩

private theorem evalExpr_tuple5_inv {world : World F} {types : Types}
    {locals : Environment F Nat} {e0 e1 e2 e3 e4 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals (.tuple [e0, e1, e2, e3, e4]) h r h') :
    ∃ v0 v1 v2 v3 v4 h1 h2 h3 h4,
      EvalExpr world types locals e0 h v0 h1 ∧
      EvalExpr world types locals e1 h1 v1 h2 ∧
      EvalExpr world types locals e2 h2 v2 h3 ∧
      EvalExpr world types locals e3 h3 v3 h4 ∧
      EvalExpr world types locals e4 h4 v4 h' ∧
      r = .tuple [v0, v1, v2, v3, v4] := by
  cases ev with
  | tuple ha =>
    cases ha with | cons a0 t1 =>
    cases t1 with | cons a1 t2 =>
    cases t2 with | cons a2 t3 =>
    cases t3 with | cons a3 t4 =>
    cases t4 with | cons a4 t5 =>
    cases t5
    exact ⟨_, _, _, _, _, _, _, _, _, a0, a1, a2, a3, a4, rfl⟩

private theorem evalExpr_let_tuple4_wild2_inv {world : World F} {types : Types}
    {locals : Environment F Nat} {x0 x1 x3 : String} {e b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world types locals
      (.letValue (.tuple [.bind x0, .bind x1, .wildcard, .bind x3]) e b) h r h') :
    ∃ v0 v1 v2 v3 hm,
      EvalExpr world types locals e h (.tuple [v0, v1, v2, v3]) hm ∧
      EvalExpr world types ((x0, v0) :: (x1, v1) :: (x3, v3) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨v0, v1, v2, v3, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExpr_call4_inv {world : World F} {locals : Environment F Nat}
    {f : String} {e0 e1 e2 e3 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call f (some []) [e0, e1, e2, e3]) h r h') :
    ∃ v0 v1 v2 v3 h1 h2 h3 h4,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 h2 ∧
      EvalExpr world [] locals e2 h2 v2 h3 ∧
      EvalExpr world [] locals e3 h3 v3 h4 ∧
      EvalFn world f [v0, v1, v2, v3] h4 r h' := by
  obtain ⟨vs, hm, hargs, hfn⟩ := evalExpr_call_inv ev
  cases hargs with | cons a0 t1 =>
  cases t1 with | cons a1 t2 =>
  cases t2 with | cons a2 t3 =>
  cases t3 with | cons a3 t4 =>
  cases t4
  exact ⟨_, _, _, _, _, _, _, _, a0, a1, a2, a3, hfn⟩

private theorem evalExpr_u8ToF_var {world : World F} (base : CodecPrimBaseContracts world)
    {locals : Environment F Nat} {nm : String} {b : UInt8} {h h' : Heap F} {r : SourceValue F}
    (hl : locals.find? (·.1 == nm) = some (nm, .field (b.toNat : F)))
    (ev : EvalExpr world [] locals (elabBody (u8ToF (vE nm))) h r h') :
    r = .field (b.toNat : F) ∧ h' = h := by
  simp only [u8ToF, callE, vE, Aiur.Generic.Expr.map, List.map] at ev
  obtain ⟨v, _, evV, cal⟩ := evalExpr_call1_inv ev
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl evV
  exact base.u8_to_field _ _ _ _ cal

private theorem evalExpr_u8ToF_val {world : World F} (base : CodecPrimBaseContracts world)
    {locals : Environment F Nat} {nm : String} {x : F} {h h' : Heap F} {r : SourceValue F}
    (hl : locals.find? (·.1 == nm) = some (nm, .field x))
    (ev : EvalExpr world [] locals (elabBody (u8ToF (vE nm))) h r h') :
    r = .field x ∧ h' = h := by
  simp only [u8ToF, callE, vE, Aiur.Generic.Expr.map, List.map] at ev
  obtain ⟨v, _, evV, cal⟩ := evalExpr_call1_inv ev
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl evV
  exact base.u8_to_field _ _ _ _ cal

/-- Single-byte stream pop inversion (`popOneE` on a variable `varName`). -/
private theorem evalExpr_popOne_var_inv {world : World F} {locals : Environment F Nat}
    {bs : List UInt8} {ptr : SourceValue F} {varName bVar rVar : String}
    {failE contE : Expr} {h h' : Heap F} {r : SourceValue F}
    (hl : locals.find? (·.1 == varName) = some (varName, ptr))
    (hbs : ByteStreamRel h bs ptr)
    (ev : EvalExpr world [] locals
      (elabBody (popOneE byteTyF (vE varName) bVar rVar failE contE)) h r h') :
    (bs = [] ∧ EvalExpr world [] locals (elabBody failE) h r h') ∨
    (∃ (b : UInt8) (tl : List UInt8) (tailPtr : SourceValue F),
      bs = b :: tl ∧ ByteStreamRel h tl tailPtr ∧
      EvalExpr world [] ((bVar, .field (b.toNat : F)) :: (rVar, tailPtr) :: locals)
        (elabBody contE) h r h') := by
  simp only [popOneE, matchE, listNilP, listConsP, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
  obtain ⟨v, _, _, _, evLoad, hsel, evBody⟩ := evalExpr_match_inv ev
  obtain ⟨ptr', evVar, hload⟩ := evalExpr_load_inv evLoad
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl evVar
  cases hbs with
  | @nil addr hcell =>
    obtain rfl := Except.ok.inj ((Blake3Spec.load_cell hcell).symm.trans hload)
    rcases selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨hno, _⟩
    · simp [World.matchPattern, matchPatternWith, byteStreamEnum_ctor,
        matchListWith, bind, Except.bind, pure, Except.pure] at hm
      subst hm
      exact .inl ⟨rfl, by simpa using evBody⟩
    · simp [World.matchPattern, matchPatternWith, byteStreamEnum_ctor,
        matchListWith, bind, Except.bind, pure, Except.pure] at hno
  | @cons b tl addr vhd tailPtr hcell hhd htl =>
    have hhdEq : vhd = .field (b.toNat : F) := hhd
    subst hhdEq
    obtain rfl := Except.ok.inj ((Blake3Spec.load_cell hcell).symm.trans hload)
    rcases selectArm_cons_inv hsel with ⟨hm, _⟩ | ⟨_, hsel2⟩
    · simp [World.matchPattern, matchPatternWith, byteStreamEnum_ctor] at hm
    · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
      · simp [World.matchPattern, matchPatternWith, byteStreamEnum_ctor,
          matchListWith, bind, Except.bind, pure, Except.pure] at hm2
        subst hm2
        exact .inr ⟨b, tl, tailPtr, rfl, htl, by simpa using evBody⟩
      · simp [World.matchPattern, matchPatternWith, byteStreamEnum_ctor,
          matchListWith, bind, Except.bind, pure, Except.pure] at hno2

/-- Single-byte stream `listConsE` store inversion. -/
private theorem evalExpr_listConsE_inv {world : World F} {locals : Environment F Nat}
    {hd tl : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (.store (.construct "Lists::Node" (some [.field]) "Cons" [hd, tl])) h r h') :
    ∃ vhd vtl h1 hm,
      EvalExpr world [] locals hd h vhd h1 ∧
      EvalExpr world [] locals tl h1 vtl hm ∧
      r = .ptr (.enum byteStreamEnum) hm.length ∧
      h' = hm ++ [.construct byteStreamEnum "Cons" [vhd, vtl]] := by
  obtain ⟨v, hm, evc, rfl, rfl⟩ := evalExpr_store_inv ev
  cases evc with
  | construct hargs =>
    cases hargs with | cons a0 t1 =>
    cases t1 with | cons a1 t2 =>
    cases t2
    have hinst := Blake3Spec.byteStreamEnum_inst
    exact ⟨_, _, _, _, a0, a1, by simp only [Value.type]; rw [hinst], by rw [hinst]⟩

/-- Allocation soundness for `consVarsE`: prepends checked byte variables onto a `Bytes::Stream`. -/
private theorem evalExpr_consVarsE_sound {world : World F} {locals : Environment F Nat} :
    ∀ (vars : List String) (bs : List UInt8) (tailE : Expr) (tailBs : List UInt8)
      (h h' : Heap F) (r : SourceValue F) (hlen : vars.length = bs.length),
      (∀ i (hi : i < vars.length),
        locals.find? (·.1 == vars[i]) = some (vars[i], .field ((bs[i]'(by omega)).toNat : F))) →
      (∀ r1 h2, EvalExpr world [] locals (elabBody tailE) h r1 h2 →
        Heap.Extends h h2 ∧ ByteStreamRel h2 tailBs r1) →
      EvalExpr world [] locals (elabBody (consVarsE byteTyF vars tailE)) h r h' →
      Heap.Extends h h' ∧ ByteStreamRel h' (bs ++ tailBs) r
  | [], [], tailE, tailBs, h, h', r, _, _, htail, ev => by
    simp only [consVarsE, List.nil_append] at ev ⊢
    exact htail r h' ev
  | v :: vs, b :: bs', tailE, tailBs, h, h', r, hlen, hlook, htail, ev => by
    simp only [consVarsE, listConsE, vE, Aiur.Generic.Expr.map, List.map] at ev
    obtain ⟨vhd, vtl, h1, hm, evV, evTl, rfl, rfl⟩ := evalExpr_listConsE_inv ev
    have h0 := hlook 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    obtain ⟨rfl, hH1⟩ := evalExpr_var_eq h0 evV
    subst h1
    have hlook' : ∀ i (hi : i < vs.length),
        locals.find? (·.1 == vs[i]) = some (vs[i], .field ((bs'[i]'(by simp at hlen; omega)).toNat : F)) := by
      intro i hi
      have hi' := hlook (i + 1) (by simp only [List.length_cons]; omega)
      simp only [List.getElem_cons_succ] at hi'
      exact hi'
    obtain ⟨extTl, hRelTl⟩ := evalExpr_consVarsE_sound vs bs' tailE tailBs h hm vtl
      (by simp at hlen; omega) hlook' htail evTl
    exact ⟨extTl.trans (Heap.Extends.snoc hm _),
      by simpa [List.cons_append, bv] using ByteStreamRel.allocCons (b := b) hRelTl⟩

/-- Pure evaluation helper for `pack2F` on `u8ToF` variables. -/
private theorem evalExpr_pack2F_u8 {world : World F} (base : CodecPrimBaseContracts world)
    {locals : Environment F Nat} {n0 n1 : String} {b0 b1 : UInt8}
    {h h' : Heap F} {r : SourceValue F}
    (h0 : locals.find? (·.1 == n0) = some (n0, .field (b0.toNat : F)))
    (h1 : locals.find? (·.1 == n1) = some (n1, .field (b1.toNat : F)))
    (ev : EvalExpr world [] locals (elabBody (pack2F (u8ToF (vE n0)) (u8ToF (vE n1)))) h r h') :
    r = .field ((b0.toNat + 256 * b1.toNat : Nat) : F) ∧ h' = h := by
  simp only [pack2F, addE, mulE, litE, Aiur.Generic.Expr.map] at ev
  obtain ⟨v0, v1, _, e0, e1, opA⟩ := evalExpr_binary_inv ev
  obtain ⟨rfl, rfl⟩ := evalExpr_u8ToF_var base h0 e0
  obtain ⟨vc, vb1, _, ec, eb1, opM⟩ := evalExpr_binary_inv e1
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ec
  obtain ⟨rfl, rfl⟩ := evalExpr_u8ToF_var base h1 eb1
  obtain rfl := binop_mul opM
  obtain rfl := binop_add opA
  exact ⟨by congr 1; push_cast; ring, rfl⟩

/-- Pure evaluation helper for `pack3F` on `u8ToF` variables. -/
private theorem evalExpr_pack3F_u8 {world : World F} (base : CodecPrimBaseContracts world)
    {locals : Environment F Nat} {n0 n1 n2 : String} {b0 b1 b2 : UInt8}
    {h h' : Heap F} {r : SourceValue F}
    (h0 : locals.find? (·.1 == n0) = some (n0, .field (b0.toNat : F)))
    (h1 : locals.find? (·.1 == n1) = some (n1, .field (b1.toNat : F)))
    (h2 : locals.find? (·.1 == n2) = some (n2, .field (b2.toNat : F)))
    (ev : EvalExpr world [] locals
      (elabBody (pack3F (u8ToF (vE n0)) (u8ToF (vE n1)) (u8ToF (vE n2)))) h r h') :
    r = .field ((b0.toNat + 256 * b1.toNat + 65536 * b2.toNat : Nat) : F) ∧ h' = h := by
  simp only [pack3F, addE, mulE, litE, Aiur.Generic.Expr.map] at ev
  obtain ⟨v01, v2, _, e01, e2, opA⟩ := evalExpr_binary_inv ev
  obtain ⟨rfl, rfl⟩ := evalExpr_pack2F_u8 base h0 h1 e01
  obtain ⟨vc, vb2, _, ec, eb2, opM⟩ := evalExpr_binary_inv e2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ec
  obtain ⟨rfl, rfl⟩ := evalExpr_u8ToF_var base h2 eb2
  obtain rfl := binop_mul opM
  obtain rfl := binop_add opA
  exact ⟨by congr 1; push_cast; ring, rfl⟩

/-- Pure evaluation helper for `pack4F` on `u8ToF` variables. -/
private theorem evalExpr_pack4F_u8 {world : World F} (base : CodecPrimBaseContracts world)
    {locals : Environment F Nat} {n0 n1 n2 n3 : String} {b0 b1 b2 b3 : UInt8}
    {h h' : Heap F} {r : SourceValue F}
    (h0 : locals.find? (·.1 == n0) = some (n0, .field (b0.toNat : F)))
    (h1 : locals.find? (·.1 == n1) = some (n1, .field (b1.toNat : F)))
    (h2 : locals.find? (·.1 == n2) = some (n2, .field (b2.toNat : F)))
    (h3 : locals.find? (·.1 == n3) = some (n3, .field (b3.toNat : F)))
    (ev : EvalExpr world [] locals
      (elabBody (pack4F (u8ToF (vE n0)) (u8ToF (vE n1)) (u8ToF (vE n2)) (u8ToF (vE n3)))) h r h') :
    r = .field ((packU32LE b0 b1 b2 b3 : Nat) : F) ∧ h' = h := by
  simp only [pack4F, addE, mulE, litE, Aiur.Generic.Expr.map] at ev
  obtain ⟨v02, v3, _, e02, e3, opA⟩ := evalExpr_binary_inv ev
  obtain ⟨rfl, rfl⟩ := evalExpr_pack3F_u8 base h0 h1 h2 e02
  obtain ⟨vc, vb3, _, ec, eb3, opM⟩ := evalExpr_binary_inv e3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ec
  obtain ⟨rfl, rfl⟩ := evalExpr_u8ToF_var base h3 eb3
  obtain rfl := binop_mul opM
  obtain rfl := binop_add opA
  exact ⟨by unfold packU32LE; congr 1; push_cast; ring, rfl⟩

/-- Pure evaluation helper for `pack7F` on arbitrary `u8ToF` field variables. -/
private theorem evalExpr_pack7F_u8Val {world : World F} (base : CodecPrimBaseContracts world)
    {locals : Environment F Nat} {n0 n1 n2 n3 n4 n5 n6 : String}
    {x0 x1 x2 x3 x4 x5 x6 : Nat} {h h' : Heap F} {r : SourceValue F}
    (h0 : locals.find? (·.1 == n0) = some (n0, .field (x0 : F)))
    (h1 : locals.find? (·.1 == n1) = some (n1, .field (x1 : F)))
    (h2 : locals.find? (·.1 == n2) = some (n2, .field (x2 : F)))
    (h3 : locals.find? (·.1 == n3) = some (n3, .field (x3 : F)))
    (h4 : locals.find? (·.1 == n4) = some (n4, .field (x4 : F)))
    (h5 : locals.find? (·.1 == n5) = some (n5, .field (x5 : F)))
    (h6 : locals.find? (·.1 == n6) = some (n6, .field (x6 : F)))
    (ev : EvalExpr world [] locals
      (elabBody (pack7F (u8ToF (vE n0)) (u8ToF (vE n1)) (u8ToF (vE n2)) (u8ToF (vE n3))
        (u8ToF (vE n4)) (u8ToF (vE n5)) (u8ToF (vE n6)))) h r h') :
    r = .field ((x0 + 256 * x1 + 65536 * x2 + 16777216 * x3 +
      4294967296 * x4 + 1099511627776 * x5 + 281474976710656 * x6 : Nat) : F) ∧ h' = h := by
  simp only [pack7F, pack4F, pack3F, pack2F, addE, mulE, litE, Aiur.Generic.Expr.map] at ev
  obtain ⟨v5, v6, _, e5, e6, op6⟩ := evalExpr_binary_inv ev
  obtain ⟨v4, v5', _, e4, e5', op5⟩ := evalExpr_binary_inv e5
  obtain ⟨v3, v4', _, e3, e4', op4⟩ := evalExpr_binary_inv e4
  obtain ⟨v2, v3', _, e2, e3', op3⟩ := evalExpr_binary_inv e3
  obtain ⟨v1, v2', _, e1, e2', op2⟩ := evalExpr_binary_inv e2
  obtain ⟨v0, v1', _, e0, e1', op1⟩ := evalExpr_binary_inv e1
  obtain ⟨rfl, rfl⟩ := evalExpr_u8ToF_val base h0 e0
  obtain ⟨_, _, _, ec1, eb1, om1⟩ := evalExpr_binary_inv e1'
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ec1; obtain ⟨rfl, rfl⟩ := evalExpr_u8ToF_val base h1 eb1
  obtain rfl := binop_mul om1; obtain rfl := binop_add op1
  obtain ⟨_, _, _, ec2, eb2, om2⟩ := evalExpr_binary_inv e2'
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ec2; obtain ⟨rfl, rfl⟩ := evalExpr_u8ToF_val base h2 eb2
  obtain rfl := binop_mul om2; obtain rfl := binop_add op2
  obtain ⟨_, _, _, ec3, eb3, om3⟩ := evalExpr_binary_inv e3'
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ec3; obtain ⟨rfl, rfl⟩ := evalExpr_u8ToF_val base h3 eb3
  obtain rfl := binop_mul om3; obtain rfl := binop_add op3
  obtain ⟨_, _, _, ec4, eb4, om4⟩ := evalExpr_binary_inv e4'
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ec4; obtain ⟨rfl, rfl⟩ := evalExpr_u8ToF_val base h4 eb4
  obtain rfl := binop_mul om4; obtain rfl := binop_add op4
  obtain ⟨_, _, _, ec5, eb5, om5⟩ := evalExpr_binary_inv e5'
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ec5; obtain ⟨rfl, rfl⟩ := evalExpr_u8ToF_val base h5 eb5
  obtain rfl := binop_mul om5; obtain rfl := binop_add op5
  obtain ⟨_, _, _, ec6, eb6, om6⟩ := evalExpr_binary_inv e6
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ec6; obtain ⟨rfl, rfl⟩ := evalExpr_u8ToF_val base h6 eb6
  obtain rfl := binop_mul om6; obtain rfl := binop_add op6
  exact ⟨by congr 1; push_cast; ring, rfl⟩

/-- Pure evaluation helper for `pack4F` on raw `Field` variables. -/
private theorem evalExpr_pack4F_raw {world : World F}
    {locals : Environment F Nat} {n0 n1 n2 n3 : String} {x0 x1 x2 x3 : Nat}
    {h h' : Heap F} {r : SourceValue F}
    (h0 : locals.find? (·.1 == n0) = some (n0, .field (x0 : F)))
    (h1 : locals.find? (·.1 == n1) = some (n1, .field (x1 : F)))
    (h2 : locals.find? (·.1 == n2) = some (n2, .field (x2 : F)))
    (h3 : locals.find? (·.1 == n3) = some (n3, .field (x3 : F)))
    (ev : EvalExpr world [] locals
      (elabBody (pack4F (vE n0) (vE n1) (vE n2) (vE n3))) h r h') :
    r = .field ((x0 + 256 * x1 + 65536 * x2 + 16777216 * x3 : Nat) : F) ∧ h' = h := by
  simp only [pack4F, pack3F, pack2F, addE, mulE, litE, vE, Aiur.Generic.Expr.map] at ev
  obtain ⟨v2, v3, _, e2, e3, op3⟩ := evalExpr_binary_inv ev
  obtain ⟨v1, v2', _, e1, e2', op2⟩ := evalExpr_binary_inv e2
  obtain ⟨v0, v1', _, e0, e1', op1⟩ := evalExpr_binary_inv e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h0 e0
  obtain ⟨_, _, _, ec1, eb1, om1⟩ := evalExpr_binary_inv e1'
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ec1; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h1 eb1
  obtain rfl := binop_mul om1; obtain rfl := binop_add op1
  obtain ⟨_, _, _, ec2, eb2, om2⟩ := evalExpr_binary_inv e2'
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ec2; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h2 eb2
  obtain rfl := binop_mul om2; obtain rfl := binop_add op2
  obtain ⟨_, _, _, ec3, eb3, om3⟩ := evalExpr_binary_inv e3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ec3; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h3 eb3
  obtain rfl := binop_mul om3; obtain rfl := binop_add op3
  exact ⟨by congr 1; push_cast; ring, rfl⟩

/-- Pure evaluation helper for `pack7F` on raw `Field` variables. -/
private theorem evalExpr_pack7F_raw {world : World F}
    {locals : Environment F Nat} {n0 n1 n2 n3 n4 n5 n6 : String}
    {x0 x1 x2 x3 x4 x5 x6 : Nat} {h h' : Heap F} {r : SourceValue F}
    (h0 : locals.find? (·.1 == n0) = some (n0, .field (x0 : F)))
    (h1 : locals.find? (·.1 == n1) = some (n1, .field (x1 : F)))
    (h2 : locals.find? (·.1 == n2) = some (n2, .field (x2 : F)))
    (h3 : locals.find? (·.1 == n3) = some (n3, .field (x3 : F)))
    (h4 : locals.find? (·.1 == n4) = some (n4, .field (x4 : F)))
    (h5 : locals.find? (·.1 == n5) = some (n5, .field (x5 : F)))
    (h6 : locals.find? (·.1 == n6) = some (n6, .field (x6 : F)))
    (ev : EvalExpr world [] locals
      (elabBody (pack7F (vE n0) (vE n1) (vE n2) (vE n3) (vE n4) (vE n5) (vE n6))) h r h') :
    r = .field ((x0 + 256 * x1 + 65536 * x2 + 16777216 * x3 +
      4294967296 * x4 + 1099511627776 * x5 + 281474976710656 * x6 : Nat) : F) ∧ h' = h := by
  simp only [pack7F, addE, mulE, litE, vE, Aiur.Generic.Expr.map] at ev
  obtain ⟨v5, v6, _, e5, e6, op6⟩ := evalExpr_binary_inv ev
  obtain ⟨v4, v5', _, e4, e5', op5⟩ := evalExpr_binary_inv e5
  obtain ⟨v3, v4', _, e3, e4', op4⟩ := evalExpr_binary_inv e4
  obtain ⟨rfl, rfl⟩ := evalExpr_pack4F_raw h0 h1 h2 h3 e3
  obtain ⟨_, _, _, ec4, eb4, om4⟩ := evalExpr_binary_inv e4'
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ec4; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h4 eb4
  obtain rfl := binop_mul om4; obtain rfl := binop_add op4
  obtain ⟨_, _, _, ec5, eb5, om5⟩ := evalExpr_binary_inv e5'
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ec5; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h5 eb5
  obtain rfl := binop_mul om5; obtain rfl := binop_add op5
  obtain ⟨_, _, _, ec6, eb6, om6⟩ := evalExpr_binary_inv e6
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ec6; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h6 eb6
  obtain rfl := binop_mul om6; obtain rfl := binop_add op6
  exact ⟨by congr 1; push_cast; ring, rfl⟩

/-- Inversion for `decompose56E`: extracts checked bytes `b0..b6 < 256` summing to `val < 2^56`,
with `h7 = 0` and unchanged heap. -/
private theorem evalExpr_decompose56E_inv {world : World F}
    (fc : FieldCompatible F) (base : CodecPrimBaseContracts world)
    {locals : Environment F Nat} {valExpr cont : Expr} {msgZ msgR : String}
    {valF : F} {h h' : Heap F} {r : SourceValue F}
    (hval : ∀ (pfx : Environment F Nat),
      (∀ p ∈ pfx, p.1 ≠ "v" ∧ p.1 ≠ "h") →
      ∀ h1 rv h2, EvalExpr world [] (pfx ++ locals) (elabBody valExpr) h1 rv h2 →
        rv = .field valF ∧ h2 = h1)
    (ev : EvalExpr world [] locals (elabBody (decompose56E valExpr msgZ msgR cont)) h r h') :
    ∃ b0 b1 b2 b3 b4 b5 b6 : Nat,
      b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧ b4 < 256 ∧ b5 < 256 ∧ b6 < 256 ∧
      valF = ((b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 +
        4294967296 * b4 + 1099511627776 * b5 + 281474976710656 * b6 : Nat) : F) ∧
      EvalExpr world []
        ([("u6", .field (b6 : F)), ("u7", .field (0 : F)),
          ("u4", .field (b4 : F)), ("u5", .field (b5 : F)),
          ("u2", .field (b2 : F)), ("u3", .field (b3 : F)),
          ("u0", .field (b0 : F)), ("u1", .field (b1 : F)),
          ("h0", .field (b0 : F)), ("h1", .field (b1 : F)),
          ("h2", .field (b2 : F)), ("h3", .field (b3 : F)),
          ("h4", .field (b4 : F)), ("h5", .field (b5 : F)),
          ("h6", .field (b6 : F)), ("h7", .field (0 : F))] ++ locals)
        (elabBody cont) h r h' := by
  simp only [decompose56E, seqE, callE, vE, litE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map] at ev
  obtain ⟨vh0, vh1, vh2, vh3, vh4, vh5, vh6, vh7, _, evH, k0⟩ := evalExpr_let_array8_inv ev
  obtain ⟨_, evKey⟩ := evalExpr_hint_inv evH
  obtain ⟨_, rfl⟩ := hval [] (by simp) _ _ _ evKey
  obtain ⟨vu0, vu1, _, ev01, k1⟩ := evalExpr_let_tuple2_inv k0
  obtain ⟨a0, a1, _, _, ea0, ea1, c01⟩ := evalExpr_call2_inv ev01
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea1
  obtain ⟨ht01, rfl, b0, b1, hb0, hb1, rfl, rfl⟩ := base.u8_from_fields _ _ _ _ _ c01
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht01; obtain ⟨rfl, rfl⟩ := ht01
  obtain ⟨vu2, vu3, _, ev23, k2⟩ := evalExpr_let_tuple2_inv k1
  obtain ⟨a2, a3, _, _, ea2, ea3, c23⟩ := evalExpr_call2_inv ev23
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea3
  obtain ⟨ht23, rfl, b2, b3, hb2, hb3, rfl, rfl⟩ := base.u8_from_fields _ _ _ _ _ c23
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht23; obtain ⟨rfl, rfl⟩ := ht23
  obtain ⟨vu4, vu5, _, ev45, k3⟩ := evalExpr_let_tuple2_inv k2
  obtain ⟨a4, a5, _, _, ea4, ea5, c45⟩ := evalExpr_call2_inv ev45
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea5
  obtain ⟨ht45, rfl, b4, b5, hb4, hb5, rfl, rfl⟩ := base.u8_from_fields _ _ _ _ _ c45
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht45; obtain ⟨rfl, rfl⟩ := ht45
  obtain ⟨vu6, vu7, _, ev67, k4⟩ := evalExpr_let_tuple2_inv k3
  obtain ⟨a6, a7, _, _, ea6, ea7, c67⟩ := evalExpr_call2_inv ev67
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea6
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea7
  obtain ⟨ht67, rfl, b6, b7, hb6, hb7, rfl, rfl⟩ := base.u8_from_fields _ _ _ _ _ c67
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht67; obtain ⟨rfl, rfl⟩ := ht67
  obtain ⟨_, _, evAz, k5⟩ := evalExpr_let_wildcard_inv k4
  obtain ⟨vlz, vrz, _, elz, erz, hzeq, _⟩ := evalExpr_assertEq_inv evAz
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) elz
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv erz
  have hb7z : b7 = 0 := fc.natCast_inj (by omega) (by omega) (Value.field.inj hzeq)
  subst hb7z
  obtain ⟨_, _, evAr, k6⟩ := evalExpr_let_wildcard_inv k5
  obtain ⟨vlr, vrr, _, elr, err, hreq, _⟩ := evalExpr_assertEq_inv evAr
  obtain ⟨rfl, rfl⟩ := evalExpr_pack7F_raw (by simp; rfl) (by simp; rfl) (by simp; rfl)
    (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl) elr
  let extPfx : Environment F Nat :=
    [("u6", .field (b6 : F)), ("u7", .field (0 : F)),
     ("u4", .field (b4 : F)), ("u5", .field (b5 : F)),
     ("u2", .field (b2 : F)), ("u3", .field (b3 : F)),
     ("u0", .field (b0 : F)), ("u1", .field (b1 : F)),
     ("h0", .field (b0 : F)), ("h1", .field (b1 : F)),
     ("h2", .field (b2 : F)), ("h3", .field (b3 : F)),
     ("h4", .field (b4 : F)), ("h5", .field (b5 : F)),
     ("h6", .field (b6 : F)), ("h7", .field (0 : F))]
  have hPfxOk : ∀ p ∈ extPfx, p.1 ≠ "v" ∧ p.1 ≠ "h" := by
    intro p hp; simp only [extPfx, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  obtain ⟨rfl, rfl⟩ := hval extPfx hPfxOk _ _ _ (by simpa [extPfx] using err)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, hb0, hb1, hb2, hb3, hb4, hb5, hb6,
    (Value.field.inj hreq).symm, by simpa [extPfx] using k6⟩

omit [Field F] in
/-- Helper inverting a literal-arm match step on a field value `x : F`. -/
private theorem selectArm_lit_step {world : World F} {h : Heap F} {x k : F}
    {armBody : Aiur.Generic.Expr F} {rest : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {bs : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hsel : SourceSemantics.selectArm world [] h (.field x) ((.literal k, armBody) :: rest) =
      .ok (some (bs, body))) :
    (x = k ∧ bs = [] ∧ body = armBody) ∨
    (x ≠ k ∧ SourceSemantics.selectArm world [] h (.field x) rest = .ok (some (bs, body))) := by
  rcases selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨hno, hrest⟩
  · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm
    split at hm
    · next heq =>
      simp only [Except.ok.injEq, Option.some.injEq] at hm
      subst hm
      exact .inl ⟨heq.symm, rfl, rfl⟩
    · simp at hm
  · have hne : x ≠ k := by
      intro hEq; subst hEq
      simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hno
    exact .inr ⟨hne, hrest⟩

omit [Field F] in
private theorem selectArm_wild_only {world : World F} {h : Heap F} {v : SourceValue F}
    {armBody : Aiur.Generic.Expr F} {bs : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hsel : SourceSemantics.selectArm world [] h v [(.wildcard, armBody)] = .ok (some (bs, body))) :
    bs = [] ∧ body = armBody := by
  rcases selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨hno, hrest⟩
  · simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm
    exact ⟨hm, rfl⟩
  · exact False.elim (selectArm_nil_inv hrest)

/-- Helper: evaluating the standard 4-tuple failure expression `(0, 0, 0, s)`. -/
private theorem evalExpr_fail4_inv {world : World F} {locals : Environment F Nat}
    {sPtr : SourceValue F} {h h' : Heap F} {r : SourceValue F}
    (hs : locals.find? (·.1 == "s") = some ("s", sPtr))
    (ev : EvalExpr world [] locals
      (.tuple [.literal ((0 : Nat) : F), .literal ((0 : Nat) : F), .literal ((0 : Nat) : F), .var "s"])
      h r h') :
    h' = h ∧ r = .tuple [.field (0 : F), .field (0 : F), .field (0 : F), sPtr] := by
  obtain ⟨_, _, _, _, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_tuple4_inv ev
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e1
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e2
  obtain ⟨hEq, rfl⟩ := evalExpr_var_eq hs e3
  exact ⟨rfl, by simp [hEq]⟩

/-- Helper: evaluating the 5-tuple failure expression `(0, 0, 0, 0, s)`. -/
private theorem evalExpr_fail5_inv {world : World F} {locals : Environment F Nat}
    {sPtr : SourceValue F} {h h' : Heap F} {r : SourceValue F}
    (hs : locals.find? (·.1 == "s") = some ("s", sPtr))
    (ev : EvalExpr world [] locals
      (.tuple [.literal ((0 : Nat) : F), .literal ((0 : Nat) : F), .literal ((0 : Nat) : F),
        .literal ((0 : Nat) : F), .var "s"]) h r h') :
    h' = h ∧ r = .tuple [.field (0 : F), .field (0 : F), .field (0 : F), .field (0 : F), sPtr] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, e0, e1, e2, e3, e4, rfl⟩ := evalExpr_tuple5_inv ev
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e1
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e3
  obtain ⟨hEq, rfl⟩ := evalExpr_var_eq hs e4
  exact ⟨rfl, by simp [hEq]⟩

/-- Helper: evaluating the `elabBody`-wrapped 4-tuple failure expression `(0, 0, 0, s)`. -/
private theorem evalExpr_fail4E_inv {world : World F} {locals : Environment F Nat}
    {sPtr : SourceValue F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (elabBody (.tuple [litE 0, litE 0, litE 0, vE "s"])) h r h')
    (hs : locals.find? (·.1 == "s") = some ("s", sPtr)) :
    h' = h ∧ r = .tuple [.field (0 : F), .field (0 : F), .field (0 : F), sPtr] := by
  simp only [litE, vE, Aiur.Generic.Expr.map, List.map] at ev
  exact evalExpr_fail4_inv hs ev

/-- Helper: evaluating the `elabBody`-wrapped 5-tuple failure expression `(0, 0, 0, 0, s)`. -/
private theorem evalExpr_fail5E_inv {world : World F} {locals : Environment F Nat}
    {sPtr : SourceValue F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (elabBody (.tuple [litE 0, litE 0, litE 0, litE 0, vE "s"])) h r h')
    (hs : locals.find? (·.1 == "s") = some ("s", sPtr)) :
    h' = h ∧ r = .tuple [.field (0 : F), .field (0 : F), .field (0 : F), .field (0 : F), sPtr] := by
  simp only [litE, vE, Aiur.Generic.Expr.map, List.map] at ev
  exact evalExpr_fail5_inv hs ev

private theorem find?_cons_of_ne {α : Type} {k nm : String} {v : α} {xs : List (String × α)}
    {res : Option (String × α)} (hne : k ≠ nm) (h : xs.find? (·.1 == nm) = res) :
    ((k, v) :: xs).find? (·.1 == nm) = res := by
  simp only [List.find?_cons, beq_false_of_ne hne]; exact h

private theorem find?_append_not_mem {α : Type} {pfx locals : List (String × α)} {nm : String}
    (hnot : ∀ p ∈ pfx, p.1 ≠ nm) :
    (pfx ++ locals).find? (·.1 == nm) = locals.find? (·.1 == nm) := by
  induction pfx with
  | nil => rfl
  | cons hd tl ih =>
    have hne : hd.1 ≠ nm := hnot hd List.mem_cons_self
    have hbeq : (hd.1 == nm) = false := beq_false_of_ne hne
    simp only [List.cons_append, List.find?_cons, hbeq]
    exact ih (fun p hp => hnot p (List.mem_cons_of_mem _ hp))

/-- Side-condition predicate ensuring `bVars` and `restVar` never collide with each other or
with intermediate `"_r"` temporary stream pointers inside `popBytesE`. -/
private abbrev PopVarsOk (bVars : List String) (restVar : String) : Prop :=
  bVars.Nodup ∧ restVar ∉ bVars ∧
  (∀ x ∈ bVars, ∀ y ∈ bVars, x ≠ y ++ "_r") ∧
  (∀ y ∈ bVars, restVar ≠ y ++ "_r")

/-- Generic inversion of `popBytesE` over any non-empty `bVars` list!
Either `bs.length < bVars.length` and execution hits `failE`, or `bVars.length` bytes are
popped from `bs` and execution enters `contE` with every `bVars[i]` and `restVar` bound. -/
private theorem evalExpr_popBytesE_inv {world : World F} :
    ∀ (bVars : List String), bVars ≠ [] →
      ∀ {locals : Environment F Nat} {bs : List UInt8} {ptr : SourceValue F}
        {curVar restVar : String} {failE contE : Expr} {h h' : Heap F} {r : SourceValue F},
        PopVarsOk bVars restVar →
        locals.find? (·.1 == curVar) = some (curVar, ptr) →
        ByteStreamRel h bs ptr →
        EvalExpr world [] locals
          (elabBody (popBytesE byteTyF failE bVars (vE curVar) restVar contE)) h r h' →
        (bs.length < bVars.length ∧
          ∃ pfx : Environment F Nat,
            (∀ p ∈ pfx, p.1 ∈ bVars ∨ ∃ b ∈ bVars, p.1 = b ++ "_r") ∧
            EvalExpr world [] (pfx ++ locals) (elabBody failE) h r h') ∨
        (∃ (popped tl : List UInt8) (restPtr : SourceValue F) (pfx : Environment F Nat)
          (hlen : popped.length = bVars.length),
          bs = popped ++ tl ∧ ByteStreamRel h tl restPtr ∧
          EvalExpr world [] (pfx ++ locals) (elabBody contE) h r h' ∧
          (pfx ++ locals).find? (·.1 == restVar) = some (restVar, restPtr) ∧
          (∀ i (hi : i < bVars.length),
            (pfx ++ locals).find? (·.1 == bVars[i]) =
              some (bVars[i], .field ((popped[i]'(by omega)).toNat : F))) ∧
          (∀ p ∈ pfx, p.1 = restVar ∨ p.1 ∈ bVars ∨ ∃ b ∈ bVars, p.1 = b ++ "_r"))
  | [], hne, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => False.elim (hne rfl)
  | [b0], _, locals, bs, ptr, curVar, restVar, failE, contE, h, h', r, hok, hcur, hbs, ev => by
    simp only [popBytesE] at ev
    rcases evalExpr_popOne_var_inv hcur hbs ev with ⟨rfl, evFail⟩ | ⟨u0, tl, restPtr, rfl, htl, evCont⟩
    · exact .inl ⟨by simp, [], by simp, by simpa using evFail⟩
    · refine .inr ⟨[u0], tl, restPtr, [(b0, .field (u0.toNat : F)), (restVar, restPtr)],
        rfl, rfl, htl, by simpa using evCont, ?_, ?_, ?_⟩
      · have hne' : b0 ≠ restVar := fun heq => hok.2.1 (heq ▸ List.mem_cons_self)
        simp [beq_false_of_ne hne']
      · intro i hi
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        simp
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact .inr (.inl List.mem_cons_self)
        · exact .inl rfl
  | b0 :: b1 :: more, _, locals, bs, ptr, curVar, restVar, failE, contE, h, h', r, hok, hcur, hbs, ev => by
    simp only [popBytesE] at ev
    rcases evalExpr_popOne_var_inv hcur hbs ev with ⟨rfl, evFail⟩ | ⟨u0, tl1, ptr1, rfl, htl1, evNext⟩
    · exact .inl ⟨by simp, [], by simp, by simpa using evFail⟩
    · let stepPfx : Environment F Nat := [(b0, .field (u0.toNat : F)), (b0 ++ "_r", ptr1)]
      have hokSub : PopVarsOk (b1 :: more) restVar := by
        obtain ⟨hnd, hnr, hxr, hrr⟩ := hok
        refine ⟨(List.nodup_cons.mp hnd).2, fun hm => hnr (List.mem_cons_of_mem _ hm), ?_, ?_⟩
        · intro x hx y hy; exact hxr x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
        · intro y hy; exact hrr y (List.mem_cons_of_mem _ hy)
      have hneB0R : b0 ≠ b0 ++ "_r" := hok.2.2.1 b0 List.mem_cons_self b0 List.mem_cons_self
      have hcur1 : (stepPfx ++ locals).find? (·.1 == b0 ++ "_r") = some (b0 ++ "_r", ptr1) := by
        simp [stepPfx, beq_false_of_ne hneB0R]
      rcases evalExpr_popBytesE_inv (b1 :: more) (by simp) hokSub hcur1 htl1 (by simpa [stepPfx] using evNext) with
        ⟨hlen, pfx2, hpfx2, evFail2⟩ | ⟨pop2, tl2, restPtr, pfx2, hlen2, htlEq, htl2, evCont2, hrest2, hbytes2, hpfx2⟩
      · refine .inl ⟨by simp at hlen ⊢; omega, pfx2 ++ stepPfx, ?_, by simpa [List.append_assoc] using evFail2⟩
        intro p hp
        rcases List.mem_append.mp hp with hp2 | hps
        · rcases hpfx2 p hp2 with hm | ⟨b, hb, heq⟩
          · exact .inl (List.mem_cons_of_mem _ hm)
          · exact .inr ⟨b, List.mem_cons_of_mem _ hb, heq⟩
        · simp only [stepPfx, List.mem_cons, List.not_mem_nil, or_false] at hps
          rcases hps with rfl | rfl
          · exact .inl List.mem_cons_self
          · exact .inr ⟨b0, List.mem_cons_self, rfl⟩
      · refine .inr ⟨u0 :: pop2, tl2, restPtr, pfx2 ++ stepPfx,
          by simp [hlen2], by simp [htlEq], htl2,
          by simpa [List.append_assoc] using evCont2,
          by simpa [List.append_assoc] using hrest2, ?_, ?_⟩
        · intro i hi
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero]
            have hnot2 : ∀ p ∈ pfx2, p.1 ≠ b0 := by
              intro p hp
              rcases hpfx2 p hp with hr | hm | ⟨y, hy, heq⟩
              · rw [hr]; intro hEq; exact hok.2.1 (hEq ▸ List.mem_cons_self)
              · intro hEq; subst hEq; exact (List.nodup_cons.mp hok.1).1 hm
              · rw [heq]; exact Ne.symm (hok.2.2.1 b0 List.mem_cons_self y (List.mem_cons_of_mem _ hy))
            rw [List.append_assoc, find?_append_not_mem hnot2]
            simp [stepPfx]
          | succ j =>
            simp only [List.getElem_cons_succ]
            simpa [List.append_assoc] using hbytes2 j (by simp only [List.length_cons] at hi ⊢; omega)
        · intro p hp
          rcases List.mem_append.mp hp with hp2 | hps
          · rcases hpfx2 p hp2 with hr | hm | ⟨b, hb, heq⟩
            · exact .inl hr
            · exact .inr (.inl (List.mem_cons_of_mem _ hm))
            · exact .inr (.inr ⟨b, List.mem_cons_of_mem _ hb, heq⟩)
          · simp only [stepPfx, List.mem_cons, List.not_mem_nil, or_false] at hps
            rcases hps with rfl | rfl
            · exact .inr (.inl List.mem_cons_self)
            · exact .inr (.inr ⟨b0, List.mem_cons_self, rfl⟩)

/-- **Certified soundness of `IxCodec::read_u64_le`**: unrolled LE unpack for `n ∈ {2, 3, 4, 8}`
into native 1-column `(ok, lo56, hi8, rest)` with zero heap mutation. -/
theorem eval_read_u64_le (fc : FieldCompatible F) {world : World F} (w : CodecPrimWorld world)
    {n : Nat} (hn : n < natLimit) {bs : List UInt8} {sPtr r : SourceValue F} {h h' : Heap F}
    (hbs : ByteStreamRel h bs sPtr)
    (ev : EvalFn world "IxCodec::read_u64_le" [.field (n : F), sPtr] h r h') :
    h' = h ∧
    match decodeU64LE n bs with
    | some (v, restBs) =>
      v < u64Limit ∧
      ∃ restPtr, ByteStreamRel h restBs restPtr ∧
        r = .tuple [.field (1 : F), .field ((split56 v).1 : F), .field ((split56 v).2 : F), restPtr]
    | none =>
      r = .tuple [.field (0 : F), .field (0 : F), .field (0 : F), sPtr] := by
  have hfn := codecWorld_hasFn w "IxCodec::read_u64_le" ["n", "s"] (codecReadU64LeBody byteTyF)
    (by simp [expectedCodecPrimFnsNat])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_elabBody rfl) ev
  simp only [codecReadU64LeBody, matchE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map] at body
  obtain ⟨vn, _, _, _, evN, hsel, evArm⟩ := evalExpr_match_inv body
  simp only [vE, Aiur.Generic.Expr.map] at evN
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evN
  -- Case n = 2
  rcases selectArm_lit_step hsel with ⟨hn2F, rfl, rfl⟩ | ⟨hne2F, hsel3⟩
  · have hn2 : n = 2 := fc.natCast_inj56 hn (by unfold natLimit; omega) hn2F
    subst hn2
    rw [List.nil_append] at evArm
    have hok : PopVarsOk ["b0", "b1"] "rest" := by decide
    rcases evalExpr_popBytesE_inv ["b0", "b1"] (by simp) hok (by simp) hbs evArm with
      ⟨hlen, pfx, hpfx, evFail⟩ | ⟨pop, tl, restPtr, pfx, hlen, rfl, htl, evCont, hrest, hbytes, _⟩
    · have hs : (pfx ++ [("n", .field (2 : F)), ("s", sPtr)]).find? (·.1 == "s") = some ("s", sPtr) := by
        rw [find?_append_not_mem (fun p hp => by
          rcases hpfx p hp with hm | ⟨b, hb, heq⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with hEq | hEq <;> (rw [hEq]; decide)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> (rw [heq]; decide))]
        simp
      obtain ⟨rfl, rfl⟩ := evalExpr_fail4E_inv evFail hs
      have hnone : decodeU64LE 2 bs = none := by
        rcases bs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> first | rfl | (simp only [List.length_cons, List.length_nil] at hlen; omega)
      rw [hnone]; exact ⟨rfl, rfl⟩
    · rcases pop with _ | ⟨u0, _ | ⟨u1, _ | _⟩⟩ <;> simp at hlen
      simp only [List.cons_append, List.nil_append, decodeU64LE, packLE_2]
      have hlt : u0.toNat + 256 * u1.toNat < natLimit := by
        have := u0.toNat_lt; have := u1.toNat_lt; unfold natLimit; omega
      have hlt64 : u0.toNat + 256 * u1.toNat < u64Limit := by unfold natLimit u64Limit at *; omega
      simp only [split56_of_lt hlt, litE, vE, Aiur.Generic.Expr.map, List.map] at evCont ⊢
      obtain ⟨_, _, _, _, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_tuple4_inv evCont
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
      obtain ⟨rfl, rfl⟩ := evalExpr_pack2F_u8 w.base (hbytes 0 (by simp)) (hbytes 1 (by simp)) e1
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e2
      obtain ⟨hEqR, rfl⟩ := evalExpr_var_eq hrest e3
      exact ⟨rfl, hlt64, restPtr, htl, by simp [hEqR]⟩
  -- Case n = 3
  rcases selectArm_lit_step hsel3 with ⟨hn3F, rfl, rfl⟩ | ⟨hne3F, hsel4⟩
  · have hn3 : n = 3 := fc.natCast_inj56 hn (by unfold natLimit; omega) hn3F
    subst hn3
    rw [List.nil_append] at evArm
    have hok : PopVarsOk ["b0", "b1", "b2"] "rest" := by decide
    rcases evalExpr_popBytesE_inv ["b0", "b1", "b2"] (by simp) hok (by simp) hbs evArm with
      ⟨hlen, pfx, hpfx, evFail⟩ | ⟨pop, tl, restPtr, pfx, hlen, rfl, htl, evCont, hrest, hbytes, _⟩
    · have hs : (pfx ++ [("n", .field (3 : F)), ("s", sPtr)]).find? (·.1 == "s") = some ("s", sPtr) := by
        rw [find?_append_not_mem (fun p hp => by
          rcases hpfx p hp with hm | ⟨b, hb, heq⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with hEq | hEq | hEq <;> (rw [hEq]; decide)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> (rw [heq]; decide))]
        simp
      obtain ⟨rfl, rfl⟩ := evalExpr_fail4E_inv evFail hs
      have hnone : decodeU64LE 3 bs = none := by
        rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> first | rfl | (simp at hlen; omega)
      rw [hnone]; exact ⟨rfl, rfl⟩
    · rcases pop with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | _⟩⟩⟩ <;> simp at hlen
      simp only [List.cons_append, List.nil_append, decodeU64LE, packLE_3]
      have hlt : u0.toNat + 256 * u1.toNat + 65536 * u2.toNat < natLimit := by
        have := u0.toNat_lt; have := u1.toNat_lt; have := u2.toNat_lt; unfold natLimit; omega
      have hlt64 : u0.toNat + 256 * u1.toNat + 65536 * u2.toNat < u64Limit := by unfold natLimit u64Limit at *; omega
      simp only [split56_of_lt hlt, litE, vE, Aiur.Generic.Expr.map, List.map] at evCont ⊢
      obtain ⟨_, _, _, _, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_tuple4_inv evCont
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
      obtain ⟨rfl, rfl⟩ := evalExpr_pack3F_u8 w.base (hbytes 0 (by simp)) (hbytes 1 (by simp)) (hbytes 2 (by simp)) e1
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e2
      obtain ⟨hEqR, rfl⟩ := evalExpr_var_eq hrest e3
      exact ⟨rfl, hlt64, restPtr, htl, by simp [hEqR]⟩
  -- Case n = 4
  rcases selectArm_lit_step hsel4 with ⟨hn4F, rfl, rfl⟩ | ⟨hne4F, hsel8⟩
  · have hn4 : n = 4 := fc.natCast_inj56 hn (by unfold natLimit; omega) hn4F
    subst hn4
    rw [List.nil_append] at evArm
    have hok : PopVarsOk ["b0", "b1", "b2", "b3"] "rest" := by decide
    rcases evalExpr_popBytesE_inv ["b0", "b1", "b2", "b3"] (by simp) hok (by simp) hbs evArm with
      ⟨hlen, pfx, hpfx, evFail⟩ | ⟨pop, tl, restPtr, pfx, hlen, rfl, htl, evCont, hrest, hbytes, _⟩
    · have hs : (pfx ++ [("n", .field (4 : F)), ("s", sPtr)]).find? (·.1 == "s") = some ("s", sPtr) := by
        rw [find?_append_not_mem (fun p hp => by
          rcases hpfx p hp with hm | ⟨b, hb, heq⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with hEq | hEq | hEq | hEq <;> (rw [hEq]; decide)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> (rw [heq]; decide))]
        simp
      obtain ⟨rfl, rfl⟩ := evalExpr_fail4E_inv evFail hs
      have hnone : decodeU64LE 4 bs = none := by
        rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> first | rfl | (simp at hlen; omega)
      rw [hnone]; exact ⟨rfl, rfl⟩
    · rcases pop with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | _⟩⟩⟩⟩ <;> simp at hlen
      simp only [List.cons_append, List.nil_append, decodeU64LE, packLE_4]
      have hlt : packU32LE u0 u1 u2 u3 < natLimit := by
        have := packU32LE_lt u0 u1 u2 u3; unfold natLimit; omega
      have hlt64 : packU32LE u0 u1 u2 u3 < u64Limit := by unfold natLimit u64Limit at *; omega
      simp only [split56_of_lt hlt, litE, vE, Aiur.Generic.Expr.map, List.map] at evCont ⊢
      obtain ⟨_, _, _, _, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_tuple4_inv evCont
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
      obtain ⟨rfl, rfl⟩ := evalExpr_pack4F_u8 w.base (hbytes 0 (by simp)) (hbytes 1 (by simp))
        (hbytes 2 (by simp)) (hbytes 3 (by simp)) e1
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e2
      obtain ⟨hEqR, rfl⟩ := evalExpr_var_eq hrest e3
      exact ⟨rfl, hlt64, restPtr, htl, by simp [hEqR]⟩
  -- Case n = 8
  rcases selectArm_lit_step hsel8 with ⟨hn8F, rfl, rfl⟩ | ⟨hne8F, hselW⟩
  · have hn8 : n = 8 := fc.natCast_inj56 hn (by unfold natLimit; omega) hn8F
    subst hn8
    rw [List.nil_append] at evArm
    have hok : PopVarsOk ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] "rest" := by decide
    rcases evalExpr_popBytesE_inv ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (by simp)
      hok (by simp) hbs evArm with
      ⟨hlen, pfx, hpfx, evFail⟩ | ⟨pop, tl, restPtr, pfx, hlen, rfl, htl, evCont, hrest, hbytes, _⟩
    · have hs : (pfx ++ [("n", .field (8 : F)), ("s", sPtr)]).find? (·.1 == "s") = some ("s", sPtr) := by
        rw [find?_append_not_mem (fun p hp => by
          rcases hpfx p hp with hm | ⟨b, hb, heq⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with hEq | hEq | hEq | hEq | hEq | hEq | hEq | hEq <;> (rw [hEq]; decide)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [heq]; decide))]
        simp
      obtain ⟨rfl, rfl⟩ := evalExpr_fail4E_inv evFail hs
      have hnone : decodeU64LE 8 bs = none := by
        rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
          first | rfl | (simp at hlen; omega)
      rw [hnone]; exact ⟨rfl, rfl⟩
    · rcases pop with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        simp at hlen
      simp only [List.cons_append, List.nil_append, decodeU64LE, packLE_8]
      have h7 := packLE_7_lt u0.toNat u1.toNat u2.toNat u3.toNat u4.toNat u5.toNat u6.toNat
        u0.toNat_lt u1.toNat_lt u2.toNat_lt u3.toNat_lt u4.toNat_lt u5.toNat_lt u6.toNat_lt
      have hb7 := u7.toNat_lt
      have hlt64 : (u0.toNat + 256 * u1.toNat + 65536 * u2.toNat + 16777216 * u3.toNat +
          4294967296 * u4.toNat + 1099511627776 * u5.toNat + 281474976710656 * u6.toNat) +
          natLimit * u7.toNat < u64Limit := by unfold natLimit u64Limit at *; omega
      have hsp1 : (split56 ((u0.toNat + 256 * u1.toNat + 65536 * u2.toNat + 16777216 * u3.toNat +
          4294967296 * u4.toNat + 1099511627776 * u5.toNat + 281474976710656 * u6.toNat) +
          natLimit * u7.toNat)).1 =
          u0.toNat + 256 * u1.toNat + 65536 * u2.toNat + 16777216 * u3.toNat +
          4294967296 * u4.toNat + 1099511627776 * u5.toNat + 281474976710656 * u6.toNat := by
        unfold split56; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h7]
      have hsp2 : (split56 ((u0.toNat + 256 * u1.toNat + 65536 * u2.toNat + 16777216 * u3.toNat +
          4294967296 * u4.toNat + 1099511627776 * u5.toNat + 281474976710656 * u6.toNat) +
          natLimit * u7.toNat)).2 = u7.toNat := by
        unfold split56; rw [Nat.add_mul_div_left _ _ (by unfold natLimit; omega), Nat.div_eq_of_lt h7, Nat.zero_add]
      rw [hsp1, hsp2]
      simp only [litE, vE, Aiur.Generic.Expr.map, List.map] at evCont
      obtain ⟨_, _, _, _, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_tuple4_inv evCont
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
      obtain ⟨rfl, rfl⟩ := evalExpr_pack7F_u8Val w.base
        (hbytes 0 (by simp)) (hbytes 1 (by simp)) (hbytes 2 (by simp)) (hbytes 3 (by simp))
        (hbytes 4 (by simp)) (hbytes 5 (by simp)) (hbytes 6 (by simp)) e1
      obtain ⟨rfl, rfl⟩ := evalExpr_u8ToF_var w.base (hbytes 7 (by simp)) e2
      obtain ⟨hEqR, rfl⟩ := evalExpr_var_eq hrest e3
      exact ⟨rfl, hlt64, restPtr, htl, by simp [hEqR]⟩
  -- Wildcard: n ∉ {2, 3, 4, 8}
  obtain ⟨rfl, rfl⟩ := selectArm_wild_only hselW
  rw [List.nil_append] at evArm
  simp only [litE, vE, Aiur.Generic.Expr.map] at evArm
  obtain ⟨hEqH, hEqR⟩ := evalExpr_fail4_inv (sPtr := sPtr) (by simp) evArm
  have hne2 : n ≠ 2 := fun hEq => hne2F (by subst hEq; rfl)
  have hne3 : n ≠ 3 := fun hEq => hne3F (by subst hEq; rfl)
  have hne4 : n ≠ 4 := fun hEq => hne4F (by subst hEq; rfl)
  have hne8 : n ≠ 8 := fun hEq => hne8F (by subst hEq; rfl)
  have hnone : decodeU64LE n bs = none := by
    unfold decodeU64LE; split <;> first | rfl | omega
  rw [hnone]; exact ⟨hEqH, hEqR⟩

/-- Single-step inversion for `.letValue (.tuple [.bind sNm, .bind cNm]) (callE "UInt8::raw_add" ...) contE`,
returning an opaque post-step environment `env'` so 8 chained carry steps stay O(1) depth. -/
private theorem evalExpr_rawAdd_step (fc : FieldCompatible F) {world : World F}
    (base : CodecPrimBaseContracts world) {env : Environment F Nat}
    {bNm sNm cNm : String} {u : UInt8} {rhsE contE : Expr} {rhsN : Nat}
    {h h' : Heap F} {r : SourceValue F}
    (hsNeC : sNm ≠ cNm)
    (hrhs : rhsN < 256)
    (hbu : env.find? (·.1 == bNm) = some (bNm, .field (u.toNat : F)))
    (hevR : ∀ hA rA hB, EvalExpr world [] env (elabBody rhsE) hA rA hB →
      rA = .field (rhsN : F) ∧ hB = hA)
    (ev : EvalExpr world [] env
      (elabBody (.letValue (.tuple [.bind sNm, .bind cNm])
        (callE "UInt8::raw_add" [u8ToF (vE bNm), rhsE]) contE)) h r h') :
    ∃ env' : Environment F Nat,
      EvalExpr world [] env' (elabBody contE) h r h' ∧
      env'.find? (·.1 == sNm) = some (sNm, .field (((u.toNat + rhsN) % 256 : Nat) : F)) ∧
      env'.find? (·.1 == cNm) = some (cNm, .field (((u.toNat + rhsN) / 256 : Nat) : F)) ∧
      (∀ target v, sNm ≠ target → cNm ≠ target →
        env.find? (·.1 == target) = some (target, v) →
        env'.find? (·.1 == target) = some (target, v)) := by
  simp only [callE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
  obtain ⟨vs, vc, _, evA, evCont⟩ := evalExpr_let_tuple2_inv ev
  obtain ⟨va, vb, _, _, ea, eb, cal⟩ := evalExpr_call2_inv evA
  obtain ⟨rfl, rfl⟩ := evalExpr_u8ToF_var base hbu ea
  obtain ⟨rfl, rfl⟩ := hevR _ _ _ eb
  obtain ⟨rfl, a, b, ha, hb, haEq, hbEq, htEq⟩ := base.u8_raw_add _ _ _ _ _ cal
  have ha' : a = u.toNat := fc.natCast_inj (by omega) (by have := u.toNat_lt; omega) (Value.field.inj haEq).symm
  have hb' : b = rhsN := fc.natCast_inj (by omega) (by omega) (Value.field.inj hbEq).symm
  rw [ha', hb'] at htEq
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htEq
  obtain ⟨rfl, rfl⟩ := htEq
  refine ⟨(sNm, .field (((u.toNat + rhsN) % 256 : Nat) : F)) ::
          (cNm, .field (((u.toNat + rhsN) / 256 : Nat) : F)) :: env,
    evCont, by simp, ?_, ?_⟩
  · simp [beq_false_of_ne hsNeC]
  · intro target v hs hc hfind
    simp only [List.find?_cons, beq_false_of_ne hs, beq_false_of_ne hc]
    exact hfind

/-- Carry-chain overflow/split consequences stated over opaque `s0..s7, c0..c7` variables
satisfying the 8 byte-addition equations, avoiding deep nested arithmetic terms. -/
private theorem carry_chain_r5_of_eqs
    {h b0 b1 b2 b3 b4 b5 b6 b7 s0 c0 s1 c1 s2 c2 s3 c3 s4 c4 s5 c5 s6 c6 s7 c7 : Nat}
    (he0 : s0 + 256 * c0 = b0 + 2 * h)
    (he1 : s1 + 256 * c1 = b1 + (h + c0))
    (he2 : s2 + 256 * c2 = b2 + (1 + c1))
    (he3 : s3 + 256 * c3 = b3 + (1 + c2))
    (he4 : s4 + 256 * c4 = b4 + (1 + c3))
    (he5 : s5 + 256 * c5 = b5 + c4)
    (he6 : s6 + 256 * c6 = b6 + c5)
    (he7 : s7 + 256 * c7 = b7 + c6)
    (hs0 : s0 < 256) (hs1 : s1 < 256) (hs2 : s2 < 256) (hs3 : s3 < 256)
    (hs4 : s4 < 256) (hs5 : s5 < 256) (hs6 : s6 < 256) (hs7 : s7 < 256) :
    let lo56 := s0 + 256 * s1 + 65536 * s2 + 16777216 * s3 +
                4294967296 * s4 + 1099511627776 * s5 + 281474976710656 * s6
    let total := tagR5 h + ((b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 +
      4294967296 * b4 + 1099511627776 * b5 + 281474976710656 * b6) + natLimit * b7)
    (c7 = 0 ↔ total < u64Limit) ∧
    (c7 = 0 → lo56 = (split56 total).1 ∧ s7 = (split56 total).2) := by
  intro lo56 total
  have hlo : lo56 < natLimit := packLE_7_lt s0 s1 s2 s3 s4 s5 s6 hs0 hs1 hs2 hs3 hs4 hs5 hs6
  have hsum : lo56 + natLimit * s7 + u64Limit * c7 = total :=
    carry_chain_r5_aux he0 he1 he2 he3 he4 he5 he6 he7
  have hbound : lo56 + natLimit * s7 < u64Limit := by unfold natLimit u64Limit at *; omega
  refine ⟨?_, ?_⟩
  · constructor
    · intro h0; rw [← hsum, h0]; omega
    · intro hlt; by_contra hne; have : 1 ≤ c7 := by omega
      have : u64Limit ≤ lo56 + natLimit * s7 + u64Limit * c7 := by
        have := Nat.mul_le_mul_left u64Limit this; omega
      omega
  · intro hc7z
    have htot : total = lo56 + natLimit * s7 := by rw [← hsum, hc7z]; omega
    rw [htot]
    refine ⟨?_, ?_⟩
    · unfold split56; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
    · unfold split56
      rw [Nat.add_mul_div_left _ _ (by unfold natLimit; omega), Nat.div_eq_of_lt hlo, Nat.zero_add]

/-- Bundled post-state of the lower 4 carry-chain steps (`s0..s3, c3`) of `IxCodec::read_tag_u64_add`. -/
private structure CarryLo4 (F : Type) [Field F] [DecidableEq F]
    (world : World F) (hVal : Nat) (u0 u1 u2 u3 : UInt8)
    (contE : Expr) (h h' : Heap F) (r : SourceValue F) (env0 : Environment F Nat) where
  env4 : Environment F Nat
  s0 : Nat
  c0 : Nat
  s1 : Nat
  c1 : Nat
  s2 : Nat
  c2 : Nat
  s3 : Nat
  c3 : Nat
  he0 : s0 + 256 * c0 = u0.toNat + 2 * hVal
  he1 : s1 + 256 * c1 = u1.toNat + (hVal + c0)
  he2 : s2 + 256 * c2 = u2.toNat + (1 + c1)
  he3 : s3 + 256 * c3 = u3.toNat + (1 + c2)
  hs0Lt : s0 < 256
  hs1Lt : s1 < 256
  hs2Lt : s2 < 256
  hs3Lt : s3 < 256
  hc3Lt : c3 < 2
  ev4 : EvalExpr world [] env4 (elabBody contE) h r h'
  hs0 : env4.find? (·.1 == "s0") = some ("s0", .field (s0 : F))
  hs1 : env4.find? (·.1 == "s1") = some ("s1", .field (s1 : F))
  hs2 : env4.find? (·.1 == "s2") = some ("s2", .field (s2 : F))
  hs3 : env4.find? (·.1 == "s3") = some ("s3", .field (s3 : F))
  hc3 : env4.find? (·.1 == "c3") = some ("c3", .field (c3 : F))
  pres : ∀ target v, target ∉ ["s0", "c0", "s1", "c1", "s2", "c2", "s3", "c3"] →
    env0.find? (·.1 == target) = some (target, v) →
    env4.find? (·.1 == target) = some (target, v)

/-- Bundled post-state of the upper 4 carry-chain steps (`s4..s7, c7`) of `IxCodec::read_tag_u64_add`. -/
private structure CarryHi4 (F : Type) [Field F] [DecidableEq F]
    (world : World F) (c3 : Nat) (u4 u5 u6 u7 : UInt8)
    (contE : Expr) (h h' : Heap F) (r : SourceValue F) (env4 : Environment F Nat) where
  env8 : Environment F Nat
  s4 : Nat
  c4 : Nat
  s5 : Nat
  c5 : Nat
  s6 : Nat
  c6 : Nat
  s7 : Nat
  c7 : Nat
  he4 : s4 + 256 * c4 = u4.toNat + (1 + c3)
  he5 : s5 + 256 * c5 = u5.toNat + c4
  he6 : s6 + 256 * c6 = u6.toNat + c5
  he7 : s7 + 256 * c7 = u7.toNat + c6
  hs4Lt : s4 < 256
  hs5Lt : s5 < 256
  hs6Lt : s6 < 256
  hs7Lt : s7 < 256
  hc7Lt : c7 < 2
  ev8 : EvalExpr world [] env8 (elabBody contE) h r h'
  hs4 : env8.find? (·.1 == "s4") = some ("s4", .field (s4 : F))
  hs5 : env8.find? (·.1 == "s5") = some ("s5", .field (s5 : F))
  hs6 : env8.find? (·.1 == "s6") = some ("s6", .field (s6 : F))
  hs7 : env8.find? (·.1 == "s7") = some ("s7", .field (s7 : F))
  hc7 : env8.find? (·.1 == "c7") = some ("c7", .field (c7 : F))
  pres : ∀ target v, target ∉ ["s4", "c4", "s5", "c5", "s6", "c6", "s7", "c7"] →
    env4.find? (·.1 == target) = some (target, v) →
    env8.find? (·.1 == target) = some (target, v)

/-- Lower 4 carry-chain steps (`s0..s3, c3`) of `IxCodec::read_tag_u64_add`. -/
private theorem eval_read_tag_u64_add_lo4 (fc : FieldCompatible F) {world : World F}
    (base : CodecPrimBaseContracts world) {hVal : Nat} (hh : hVal ≤ 64)
    {u0 u1 u2 u3 : UInt8} {contE : Expr} {r : SourceValue F} {h h' : Heap F}
    {env0 : Environment F Nat}
    (hH : env0.find? (·.1 == "h") = some ("h", .field (hVal : F)))
    (hb0 : env0.find? (·.1 == "b0") = some ("b0", .field (u0.toNat : F)))
    (hb1 : env0.find? (·.1 == "b1") = some ("b1", .field (u1.toNat : F)))
    (hb2 : env0.find? (·.1 == "b2") = some ("b2", .field (u2.toNat : F)))
    (hb3 : env0.find? (·.1 == "b3") = some ("b3", .field (u3.toNat : F)))
    (ev : EvalExpr world [] env0
      (elabBody
        (.letValue (.tuple [.bind "s0", .bind "c0"])
          (callE "UInt8::raw_add" [u8ToF (vE "b0"), mulE (litE 2) (vE "h")]) <|
        .letValue (.tuple [.bind "s1", .bind "c1"])
          (callE "UInt8::raw_add" [u8ToF (vE "b1"), addE (vE "h") (u8ToF (vE "c0"))]) <|
        .letValue (.tuple [.bind "s2", .bind "c2"])
          (callE "UInt8::raw_add" [u8ToF (vE "b2"), addE (litE 1) (u8ToF (vE "c1"))]) <|
        .letValue (.tuple [.bind "s3", .bind "c3"])
          (callE "UInt8::raw_add" [u8ToF (vE "b3"), addE (litE 1) (u8ToF (vE "c2"))]) <|
        contE)) h r h') :
    Nonempty (CarryLo4 F world hVal u0 u1 u2 u3 contE h h' r env0) := by
  obtain ⟨e1, ev1, hs0_1, hc0_1, hp1⟩ := evalExpr_rawAdd_step fc base (rhsN := 2 * hVal) (by simp) (by omega) hb0
    (fun _ _ _ e => by
      simp only [mulE, litE, vE, Aiur.Generic.Expr.map] at e
      obtain ⟨_, _, _, eA, eB, op⟩ := evalExpr_binary_inv e
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv eA
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hH eB
      exact ⟨by rw [binop_mul op]; congr 1; push_cast; ring, rfl⟩) ev
  let c0 := (u0.toNat + 2 * hVal) / 256
  have hc0 : c0 < 2 := by have := u0.toNat_lt; omega
  have hH_1 := hp1 "h" _ (by simp) (by simp) hH
  have hb1_1 := hp1 "b1" _ (by simp) (by simp) hb1
  obtain ⟨e2, ev2, hs1_2, hc1_2, hp2⟩ := evalExpr_rawAdd_step fc base (rhsN := hVal + c0) (by simp) (by omega) hb1_1
    (fun _ _ _ e => by
      simp only [addE, vE, Aiur.Generic.Expr.map] at e
      obtain ⟨_, _, _, eA, eB, op⟩ := evalExpr_binary_inv e
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hH_1 eA
      obtain ⟨rfl, rfl⟩ := evalExpr_u8ToF_val base hc0_1 eB
      exact ⟨by rw [binop_add op]; congr 1; push_cast; ring, rfl⟩) ev1
  let c1 := (u1.toNat + (hVal + c0)) / 256
  have hc1 : c1 < 2 := by have := u1.toNat_lt; omega
  have hs0_2 := hp2 "s0" _ (by simp) (by simp) hs0_1
  have hb2_2 := hp2 "b2" _ (by simp) (by simp) (hp1 "b2" _ (by simp) (by simp) hb2)
  obtain ⟨e3, ev3, hs2_3, hc2_3, hp3⟩ := evalExpr_rawAdd_step fc base (rhsN := 1 + c1) (by simp) (by omega) hb2_2
    (fun _ _ _ e => by
      simp only [addE, litE, Aiur.Generic.Expr.map] at e
      obtain ⟨_, _, _, eA, eB, op⟩ := evalExpr_binary_inv e
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv eA
      obtain ⟨rfl, rfl⟩ := evalExpr_u8ToF_val base hc1_2 eB
      exact ⟨by rw [binop_add op]; congr 1; push_cast; ring, rfl⟩) ev2
  let c2 := (u2.toNat + (1 + c1)) / 256
  have hc2 : c2 < 2 := by have := u2.toNat_lt; omega
  have hs0_3 := hp3 "s0" _ (by simp) (by simp) hs0_2
  have hs1_3 := hp3 "s1" _ (by simp) (by simp) hs1_2
  have hb3_3 := hp3 "b3" _ (by simp) (by simp) (hp2 "b3" _ (by simp) (by simp) (hp1 "b3" _ (by simp) (by simp) hb3))
  obtain ⟨e4, ev4, hs3_4, hc3_4, hp4⟩ := evalExpr_rawAdd_step fc base (rhsN := 1 + c2) (by simp) (by omega) hb3_3
    (fun _ _ _ e => by
      simp only [addE, litE, Aiur.Generic.Expr.map] at e
      obtain ⟨_, _, _, eA, eB, op⟩ := evalExpr_binary_inv e
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv eA
      obtain ⟨rfl, rfl⟩ := evalExpr_u8ToF_val base hc2_3 eB
      exact ⟨by rw [binop_add op]; congr 1; push_cast; ring, rfl⟩) ev3
  exact ⟨{
    env4 := e4
    s0 := (u0.toNat + 2 * hVal) % 256, c0 := c0
    s1 := (u1.toNat + (hVal + c0)) % 256, c1 := c1
    s2 := (u2.toNat + (1 + c1)) % 256, c2 := c2
    s3 := (u3.toNat + (1 + c2)) % 256, c3 := (u3.toNat + (1 + c2)) / 256
    he0 := Nat.mod_add_div _ 256, he1 := Nat.mod_add_div _ 256
    he2 := Nat.mod_add_div _ 256, he3 := Nat.mod_add_div _ 256
    hs0Lt := Nat.mod_lt _ (by omega), hs1Lt := Nat.mod_lt _ (by omega)
    hs2Lt := Nat.mod_lt _ (by omega), hs3Lt := Nat.mod_lt _ (by omega)
    hc3Lt := by have := u3.toNat_lt; omega
    ev4 := ev4
    hs0 := hp4 "s0" _ (by simp) (by simp) hs0_3
    hs1 := hp4 "s1" _ (by simp) (by simp) hs1_3
    hs2 := hp4 "s2" _ (by simp) (by simp) hs2_3
    hs3 := hs3_4
    hc3 := hc3_4
    pres := fun target v hmem hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hmem
      obtain ⟨hs0, hc0', hs1, hc1', hs2, hc2', hs3, hc3'⟩ := hmem
      exact hp4 target v (Ne.symm hs3) (Ne.symm hc3') <| hp3 target v (Ne.symm hs2) (Ne.symm hc2') <|
        hp2 target v (Ne.symm hs1) (Ne.symm hc1') <| hp1 target v (Ne.symm hs0) (Ne.symm hc0') hf
  }⟩

/-- Upper 4 carry-chain steps (`s4..s7, c7`) of `IxCodec::read_tag_u64_add`. -/
private theorem eval_read_tag_u64_add_hi4 (fc : FieldCompatible F) {world : World F}
    (base : CodecPrimBaseContracts world) {c3 : Nat} (hc3Lt : c3 < 2)
    {u4 u5 u6 u7 : UInt8} {contE : Expr} {r : SourceValue F} {h h' : Heap F}
    {env4 : Environment F Nat}
    (hc3 : env4.find? (·.1 == "c3") = some ("c3", .field (c3 : F)))
    (hb4 : env4.find? (·.1 == "b4") = some ("b4", .field (u4.toNat : F)))
    (hb5 : env4.find? (·.1 == "b5") = some ("b5", .field (u5.toNat : F)))
    (hb6 : env4.find? (·.1 == "b6") = some ("b6", .field (u6.toNat : F)))
    (hb7 : env4.find? (·.1 == "b7") = some ("b7", .field (u7.toNat : F)))
    (ev : EvalExpr world [] env4
      (elabBody
        (.letValue (.tuple [.bind "s4", .bind "c4"])
          (callE "UInt8::raw_add" [u8ToF (vE "b4"), addE (litE 1) (u8ToF (vE "c3"))]) <|
        .letValue (.tuple [.bind "s5", .bind "c5"])
          (callE "UInt8::raw_add" [u8ToF (vE "b5"), u8ToF (vE "c4")]) <|
        .letValue (.tuple [.bind "s6", .bind "c6"])
          (callE "UInt8::raw_add" [u8ToF (vE "b6"), u8ToF (vE "c5")]) <|
        .letValue (.tuple [.bind "s7", .bind "c7"])
          (callE "UInt8::raw_add" [u8ToF (vE "b7"), u8ToF (vE "c6")]) <|
        contE)) h r h') :
    Nonempty (CarryHi4 F world c3 u4 u5 u6 u7 contE h h' r env4) := by
  obtain ⟨e5, ev5, hs4_5, hc4_5, hp5⟩ := evalExpr_rawAdd_step fc base (rhsN := 1 + c3) (by simp) (by omega) hb4
    (fun _ _ _ e => by
      simp only [addE, litE, Aiur.Generic.Expr.map] at e
      obtain ⟨_, _, _, eA, eB, op⟩ := evalExpr_binary_inv e
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv eA
      obtain ⟨rfl, rfl⟩ := evalExpr_u8ToF_val base hc3 eB
      exact ⟨by rw [binop_add op]; congr 1; push_cast; ring, rfl⟩) ev
  let c4 := (u4.toNat + (1 + c3)) / 256
  have hc4 : c4 < 2 := by have := u4.toNat_lt; omega
  have hb5_5 := hp5 "b5" _ (by simp) (by simp) hb5
  obtain ⟨e6, ev6, hs5_6, hc5_6, hp6⟩ := evalExpr_rawAdd_step fc base (rhsN := c4) (by simp) (by omega) hb5_5
    (fun _ _ _ e => evalExpr_u8ToF_val base hc4_5 e) ev5
  let c5 := (u5.toNat + c4) / 256
  have hc5 : c5 < 2 := by have := u5.toNat_lt; omega
  have hs4_6 := hp6 "s4" _ (by simp) (by simp) hs4_5
  have hb6_6 := hp6 "b6" _ (by simp) (by simp) (hp5 "b6" _ (by simp) (by simp) hb6)
  obtain ⟨e7, ev7, hs6_7, hc6_7, hp7⟩ := evalExpr_rawAdd_step fc base (rhsN := c5) (by simp) (by omega) hb6_6
    (fun _ _ _ e => evalExpr_u8ToF_val base hc5_6 e) ev6
  let c6 := (u6.toNat + c5) / 256
  have hc6 : c6 < 2 := by have := u6.toNat_lt; omega
  have hs4_7 := hp7 "s4" _ (by simp) (by simp) hs4_6
  have hs5_7 := hp7 "s5" _ (by simp) (by simp) hs5_6
  have hb7_7 := hp7 "b7" _ (by simp) (by simp) (hp6 "b7" _ (by simp) (by simp) (hp5 "b7" _ (by simp) (by simp) hb7))
  obtain ⟨e8, ev8, hs7_8, hc7_8, hp8⟩ := evalExpr_rawAdd_step fc base (rhsN := c6) (by simp) (by omega) hb7_7
    (fun _ _ _ e => evalExpr_u8ToF_val base hc6_7 e) ev7
  exact ⟨{
    env8 := e8
    s4 := (u4.toNat + (1 + c3)) % 256, c4 := c4
    s5 := (u5.toNat + c4) % 256, c5 := c5
    s6 := (u6.toNat + c5) % 256, c6 := c6
    s7 := (u7.toNat + c6) % 256, c7 := (u7.toNat + c6) / 256
    he4 := Nat.mod_add_div _ 256, he5 := Nat.mod_add_div _ 256
    he6 := Nat.mod_add_div _ 256, he7 := Nat.mod_add_div _ 256
    hs4Lt := Nat.mod_lt _ (by omega), hs5Lt := Nat.mod_lt _ (by omega)
    hs6Lt := Nat.mod_lt _ (by omega), hs7Lt := Nat.mod_lt _ (by omega)
    hc7Lt := by have := u7.toNat_lt; omega
    ev8 := ev8
    hs4 := hp8 "s4" _ (by simp) (by simp) hs4_7
    hs5 := hp8 "s5" _ (by simp) (by simp) hs5_7
    hs6 := hp8 "s6" _ (by simp) (by simp) hs6_7
    hs7 := hs7_8
    hc7 := hc7_8
    pres := fun target v hmem hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hmem
      obtain ⟨hs4, hc4', hs5, hc5', hs6, hc6', hs7, hc7'⟩ := hmem
      exact hp8 target v (Ne.symm hs7) (Ne.symm hc7') <| hp7 target v (Ne.symm hs6) (Ne.symm hc6') <|
        hp6 target v (Ne.symm hs5) (Ne.symm hc5') <| hp5 target v (Ne.symm hs4) (Ne.symm hc4') hf
  }⟩

/-- Final overflow-check match arm of `IxCodec::read_tag_u64_add`, parameterized over opaque
`s0..s7, c7, sum` with a match-free conclusion so proof-term depth is O(1). -/
private theorem eval_read_tag_u64_add_finish (fc : FieldCompatible F) {world : World F}
    (base : CodecPrimBaseContracts world) {tl : List UInt8}
    {s0 s1 s2 s3 s4 s5 s6 s7 c7 sum : Nat}
    (hc7Lt : c7 < 2)
    (hiff : c7 = 0 ↔ sum < u64Limit)
    (hsplit : c7 = 0 →
      s0 + 256 * s1 + 65536 * s2 + 16777216 * s3 +
        4294967296 * s4 + 1099511627776 * s5 + 281474976710656 * s6 = (split56 sum).1 ∧
      s7 = (split56 sum).2)
    {sPtr restPtr r : SourceValue F} {h h' : Heap F}
    {env8 : Environment F Nat}
    (htl : ByteStreamRel h tl restPtr)
    (hS_8 : env8.find? (·.1 == "s") = some ("s", sPtr))
    (hrest_8 : env8.find? (·.1 == "rest") = some ("rest", restPtr))
    (hs0_8 : env8.find? (·.1 == "s0") = some ("s0", .field (s0 : F)))
    (hs1_8 : env8.find? (·.1 == "s1") = some ("s1", .field (s1 : F)))
    (hs2_8 : env8.find? (·.1 == "s2") = some ("s2", .field (s2 : F)))
    (hs3_8 : env8.find? (·.1 == "s3") = some ("s3", .field (s3 : F)))
    (hs4_8 : env8.find? (·.1 == "s4") = some ("s4", .field (s4 : F)))
    (hs5_8 : env8.find? (·.1 == "s5") = some ("s5", .field (s5 : F)))
    (hs6_8 : env8.find? (·.1 == "s6") = some ("s6", .field (s6 : F)))
    (hs7_8 : env8.find? (·.1 == "s7") = some ("s7", .field (s7 : F)))
    (hc7_8 : env8.find? (·.1 == "c7") = some ("c7", .field (c7 : F)))
    (ev8 : EvalExpr world [] env8
      (elabBody
        (matchE (u8ToF (vE "c7"))
          [(.literal 0,
            .tuple [litE 1,
                    pack7F (u8ToF (vE "s0")) (u8ToF (vE "s1")) (u8ToF (vE "s2")) (u8ToF (vE "s3"))
                      (u8ToF (vE "s4")) (u8ToF (vE "s5")) (u8ToF (vE "s6")),
                    u8ToF (vE "s7"), vE "rest"]),
           (.wildcard, .tuple [litE 0, litE 0, litE 0, vE "s"])])) h r h') :
    h' = h ∧
    ((sum < u64Limit ∧ ∃ restPtr', ByteStreamRel h tl restPtr' ∧
        r = .tuple [.field (1 : F), .field ((split56 sum).1 : F), .field ((split56 sum).2 : F), restPtr']) ∨
     (¬(sum < u64Limit) ∧ r = .tuple [.field (0 : F), .field (0 : F), .field (0 : F), sPtr])) := by
  simp only [matchE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev8
  obtain ⟨vc, _, _, _, evC7, hsel, evArm⟩ := evalExpr_match_inv ev8
  obtain ⟨rfl, rfl⟩ := evalExpr_u8ToF_val base hc7_8 evC7
  rcases selectArm_lit_step hsel with ⟨hc7zF, rfl, rfl⟩ | ⟨hc7nzF, hselW⟩
  · have hc7z : c7 = 0 := fc.natCast_inj (by omega) (by omega) hc7zF
    have hlt64 := hiff.mp hc7z
    have hsp := hsplit hc7z
    rw [List.nil_append] at evArm
    simp only [litE, vE, Aiur.Generic.Expr.map] at evArm
    obtain ⟨_, _, _, _, _, _, _, e0, e1', e2', e3', rfl⟩ := evalExpr_tuple4_inv evArm
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
    obtain ⟨rfl, rfl⟩ := evalExpr_pack7F_u8Val base hs0_8 hs1_8 hs2_8 hs3_8 hs4_8 hs5_8 hs6_8 e1'
    obtain ⟨rfl, rfl⟩ := evalExpr_u8ToF_val base hs7_8 e2'
    obtain ⟨hEqR, rfl⟩ := evalExpr_var_eq hrest_8 e3'
    refine ⟨rfl, .inl ⟨hlt64, restPtr, htl, ?_⟩⟩
    rw [hEqR]
    congr 1
    simp only [List.cons.injEq, Value.field.injEq, Nat.cast_one, and_true, true_and]
    exact ⟨congrArg Nat.cast hsp.1, congrArg Nat.cast hsp.2⟩
  · obtain ⟨rfl, rfl⟩ := selectArm_wild_only hselW
    have hc7nz : c7 ≠ 0 := fun hEq => hc7nzF (congrArg Nat.cast hEq)
    rw [List.nil_append] at evArm
    simp only [litE, vE, Aiur.Generic.Expr.map] at evArm
    obtain ⟨rfl, rfl⟩ := evalExpr_fail4_inv hS_8 evArm
    exact ⟨rfl, .inr ⟨fun hlt => hc7nz (hiff.mpr hlt), rfl⟩⟩

/-- Post-pop carry-chain composition of `IxCodec::read_tag_u64_add`, keeping `eval_read_tag_u64_add`
shallow for the kernel. -/
private theorem eval_read_tag_u64_add_some (fc : FieldCompatible F) {world : World F}
    (base : CodecPrimBaseContracts world) {hVal : Nat} (hh : hVal ≤ 64)
    {u0 u1 u2 u3 u4 u5 u6 u7 : UInt8} {tl : List UInt8}
    {sPtr restPtr r : SourceValue F} {h h' : Heap F}
    {env0 : Environment F Nat}
    (htl : ByteStreamRel h tl restPtr)
    (hH : env0.find? (·.1 == "h") = some ("h", .field (hVal : F)))
    (hS : env0.find? (·.1 == "s") = some ("s", sPtr))
    (hrest : env0.find? (·.1 == "rest") = some ("rest", restPtr))
    (hb0 : env0.find? (·.1 == "b0") = some ("b0", .field (u0.toNat : F)))
    (hb1 : env0.find? (·.1 == "b1") = some ("b1", .field (u1.toNat : F)))
    (hb2 : env0.find? (·.1 == "b2") = some ("b2", .field (u2.toNat : F)))
    (hb3 : env0.find? (·.1 == "b3") = some ("b3", .field (u3.toNat : F)))
    (hb4 : env0.find? (·.1 == "b4") = some ("b4", .field (u4.toNat : F)))
    (hb5 : env0.find? (·.1 == "b5") = some ("b5", .field (u5.toNat : F)))
    (hb6 : env0.find? (·.1 == "b6") = some ("b6", .field (u6.toNat : F)))
    (hb7 : env0.find? (·.1 == "b7") = some ("b7", .field (u7.toNat : F)))
    (evCont : EvalExpr world [] env0 (elabBody codecReadTagU64AddCont) h r h') :
    let sum := tagR5 hVal + ((u0.toNat + 256 * u1.toNat + 65536 * u2.toNat + 16777216 * u3.toNat +
      4294967296 * u4.toNat + 1099511627776 * u5.toNat + 281474976710656 * u6.toNat) +
      natLimit * u7.toNat)
    h' = h ∧
    ((sum < u64Limit ∧ ∃ restPtr', ByteStreamRel h tl restPtr' ∧
        r = .tuple [.field (1 : F), .field ((split56 sum).1 : F), .field ((split56 sum).2 : F), restPtr']) ∨
     (¬(sum < u64Limit) ∧ r = .tuple [.field (0 : F), .field (0 : F), .field (0 : F), sPtr])) := by
  simp only [codecReadTagU64AddCont] at evCont
  obtain ⟨lo⟩ := eval_read_tag_u64_add_lo4 fc base hh hH hb0 hb1 hb2 hb3 evCont
  obtain ⟨hi⟩ := eval_read_tag_u64_add_hi4 fc base lo.hc3Lt lo.hc3
    (lo.pres "b4" _ (by decide) hb4) (lo.pres "b5" _ (by decide) hb5)
    (lo.pres "b6" _ (by decide) hb6) (lo.pres "b7" _ (by decide) hb7) lo.ev4
  obtain ⟨hiff, hsplit⟩ := carry_chain_r5_of_eqs lo.he0 lo.he1 lo.he2 lo.he3
    hi.he4 hi.he5 hi.he6 hi.he7
    lo.hs0Lt lo.hs1Lt lo.hs2Lt lo.hs3Lt hi.hs4Lt hi.hs5Lt hi.hs6Lt hi.hs7Lt
  exact eval_read_tag_u64_add_finish fc base hi.hc7Lt hiff hsplit htl
    (hi.pres "s" _ (by decide) (lo.pres "s" _ (by decide) hS))
    (hi.pres "rest" _ (by decide) (lo.pres "rest" _ (by decide) hrest))
    (hi.pres "s0" _ (by decide) lo.hs0) (hi.pres "s1" _ (by decide) lo.hs1)
    (hi.pres "s2" _ (by decide) lo.hs2) (hi.pres "s3" _ (by decide) lo.hs3)
    hi.hs4 hi.hs5 hi.hs6 hi.hs7 hi.hc7 hi.ev8

/-- Standalone 8-byte unfolding of `decodeTagNWide 3` keeping `decodeU64LE` out of `eval_read_tag_u64_add`. -/
private theorem decodeTagNWide_3_cons8 (hVal : Nat) (u0 u1 u2 u3 u4 u5 u6 u7 : UInt8) (tl : List UInt8) :
    decodeTagNWide 3 hVal ([u0, u1, u2, u3, u4, u5, u6, u7] ++ tl) =
      if tagR5 hVal + ((u0.toNat + 256 * u1.toNat + 65536 * u2.toNat + 16777216 * u3.toNat +
          4294967296 * u4.toNat + 1099511627776 * u5.toNat + 281474976710656 * u6.toNat) +
          natLimit * u7.toNat) < u64Limit
      then some (tagR5 hVal + ((u0.toNat + 256 * u1.toNat + 65536 * u2.toNat + 16777216 * u3.toNat +
          4294967296 * u4.toNat + 1099511627776 * u5.toNat + 281474976710656 * u6.toNat) +
          natLimit * u7.toNat), tl)
      else none := by
  simp only [List.cons_append, List.nil_append, decodeTagNWide, decodeU64LE, packLE_8]

/-- **Certified soundness of `IxCodec::read_tag_u64_add`**: exact 8-byte addition with `tagR5 hVal`
via 8-step `UInt8::raw_add` carry chain and exact `< 2^64` overflow rejection. -/
theorem eval_read_tag_u64_add (fc : FieldCompatible F) {world : World F} (w : CodecPrimWorld world)
    {hVal : Nat} (hh : hVal ≤ 64) {bs : List UInt8} {sPtr r : SourceValue F} {h h' : Heap F}
    (hbs : ByteStreamRel h bs sPtr)
    (ev : EvalFn world "IxCodec::read_tag_u64_add" [.field (hVal : F), sPtr] h r h') :
    h' = h ∧
    match decodeTagNWide 3 hVal bs with
    | some (v, restBs) =>
      v < u64Limit ∧
      ∃ restPtr, ByteStreamRel h restBs restPtr ∧
        r = .tuple [.field (1 : F), .field ((split56 v).1 : F), .field ((split56 v).2 : F), restPtr]
    | none =>
      r = .tuple [.field (0 : F), .field (0 : F), .field (0 : F), sPtr] := by
  have hfn := codecWorld_hasFn w "IxCodec::read_tag_u64_add" ["h", "s"]
    (codecReadTagU64AddBody byteTyF) (by simp [expectedCodecPrimFnsNat])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_elabBody (isPlainExpr_codecReadTagU64AddBody byteTyF)) ev
  simp only [codecReadTagU64AddBody] at body
  have hok : PopVarsOk ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] "rest" := by decide
  rcases evalExpr_popBytesE_inv ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (by simp)
    hok (by simp) hbs body with
    ⟨hlen, pfx, hpfx, evFail⟩ | ⟨pop, tl, restPtr, pfx, hlen, rfl, htl, evCont, hrest, hbytes, hpfx⟩
  · have hs : (pfx ++ [("h", .field (hVal : F)), ("s", sPtr)]).find? (·.1 == "s") = some ("s", sPtr) := by
      rw [find?_append_not_mem (fun p hp => by
        rcases hpfx p hp with hm | ⟨b, hb, heq⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with hEq | hEq | hEq | hEq | hEq | hEq | hEq | hEq <;> (rw [hEq]; decide)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [heq]; decide))]
      simp
    obtain ⟨rfl, rfl⟩ := evalExpr_fail4E_inv evFail hs
    have hnone : decodeTagNWide 3 hVal bs = none := by
      rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        first | (simp [decodeTagNWide, decodeU64LE]; done) | (simp only [List.length_cons, List.length_nil] at hlen; omega)
    rw [hnone]; exact ⟨rfl, rfl⟩
  · rcases pop with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hlen
    let env0 := pfx ++ [("h", .field (hVal : F)), ("s", sPtr)]
    have hnotHS : ∀ nm ∈ ["h", "s"], ∀ p ∈ pfx, p.1 ≠ nm := by
      intro nm hnm p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hpfx p hp with hr | hm | ⟨b, hb, heq⟩
      · rcases hnm with rfl | rfl <;> (rw [hr]; decide)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hnm with rfl | rfl <;>
          rcases hm with hEq | hEq | hEq | hEq | hEq | hEq | hEq | hEq <;> (rw [hEq]; decide)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hnm with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [heq]; decide)
    have hH : env0.find? (·.1 == "h") = some ("h", .field (hVal : F)) := by
      rw [find?_append_not_mem (hnotHS "h" (by simp))]; simp
    have hS : env0.find? (·.1 == "s") = some ("s", sPtr) := by
      rw [find?_append_not_mem (hnotHS "s" (by simp))]; simp
    have hb0 : env0.find? (·.1 == "b0") = some ("b0", .field (u0.toNat : F)) := by
      have hk := hbytes 0 (by simp); simp only [List.getElem_cons_zero] at hk; exact hk
    have hb1 : env0.find? (·.1 == "b1") = some ("b1", .field (u1.toNat : F)) := by
      have hk := hbytes 1 (by simp); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hk; exact hk
    have hb2 : env0.find? (·.1 == "b2") = some ("b2", .field (u2.toNat : F)) := by
      have hk := hbytes 2 (by simp); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hk; exact hk
    have hb3 : env0.find? (·.1 == "b3") = some ("b3", .field (u3.toNat : F)) := by
      have hk := hbytes 3 (by simp); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hk; exact hk
    have hb4 : env0.find? (·.1 == "b4") = some ("b4", .field (u4.toNat : F)) := by
      have hk := hbytes 4 (by simp); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hk; exact hk
    have hb5 : env0.find? (·.1 == "b5") = some ("b5", .field (u5.toNat : F)) := by
      have hk := hbytes 5 (by simp); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hk; exact hk
    have hb6 : env0.find? (·.1 == "b6") = some ("b6", .field (u6.toNat : F)) := by
      have hk := hbytes 6 (by simp); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hk; exact hk
    have hb7 : env0.find? (·.1 == "b7") = some ("b7", .field (u7.toNat : F)) := by
      have hk := hbytes 7 (by simp); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hk; exact hk
    obtain ⟨rfl, hres⟩ := eval_read_tag_u64_add_some fc w.base hh htl hH hS hrest
      hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 evCont
    refine ⟨rfl, ?_⟩
    rw [decodeTagNWide_3_cons8]
    generalize tagR5 hVal + ((u0.toNat + 256 * u1.toNat + 65536 * u2.toNat + 16777216 * u3.toNat +
      4294967296 * u4.toNat + 1099511627776 * u5.toNat + 281474976710656 * u6.toNat) +
      natLimit * u7.toNat) = sum at hres ⊢
    rcases hres with ⟨hlt64, restPtr', htl', hr⟩ | ⟨hge64, hr⟩
    · rw [ite_eq_left_iff.mpr fun hnot => absurd hlt64 hnot]
      exact ⟨hlt64, restPtr', htl', hr⟩
    · rw [ite_eq_right_iff.mpr fun hlt => absurd hlt hge64]
      exact hr

/-- **Certified soundness of `IxCodec::read_tag_wide`**: handles `c ∈ {0, 1, 2, 3}` (and rejects `c ≥ 4`). -/
theorem eval_read_tag_wide (fc : FieldCompatible F) {world : World F} (w : CodecPrimWorld world)
    {c hVal : Nat} (hc : c < natLimit) (hh : hVal ≤ 64)
    {bs : List UInt8} {sPtr r : SourceValue F} {h h' : Heap F}
    (hbs : ByteStreamRel h bs sPtr)
    (ev : EvalFn world "IxCodec::read_tag_wide" [.field (c : F), .field (hVal : F), sPtr] h r h') :
    h' = h ∧
    match decodeTagNWide c hVal bs with
    | some (v, restBs) =>
      v < u64Limit ∧
      ∃ restPtr, ByteStreamRel h restBs restPtr ∧
        r = .tuple [.field (1 : F), .field ((split56 v).1 : F), .field ((split56 v).2 : F), restPtr]
    | none =>
      r = .tuple [.field (0 : F), .field (0 : F), .field (0 : F), sPtr] := by
  have hfn := codecWorld_hasFn w "IxCodec::read_tag_wide" ["c", "h", "s"]
    (codecReadTagWideBody codecQual) (by simp [expectedCodecPrimFnsNat])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_elabBody rfl) ev
  simp only [codecReadTagWideBody, matchE, callE, litE, vE, addE, mulE, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨vc, _, _, _, evC, hsel, evArm⟩ := evalExpr_match_inv body
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evC
  have evalR2 : ∀ {env : Environment F Nat} {h1 h2 : Heap F} {rv : SourceValue F},
      env.find? (·.1 == "h") = some ("h", .field (hVal : F)) →
      EvalExpr world [] env
        (.binary .add (.binary .mul (.literal ((2 : Nat) : F)) (.var "h"))
          (.binary .mul (.literal ((256 : Nat) : F)) (.var "h"))) h1 rv h2 →
      rv = .field (tagR2 hVal : F) ∧ h2 = h1 := by
    intro env h1 h2 rv hH e
    obtain ⟨_, _, _, e1, e2, opA⟩ := evalExpr_binary_inv e
    obtain ⟨_, _, _, e1a, e1b, op1⟩ := evalExpr_binary_inv e1
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e1a; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hH e1b
    obtain rfl := binop_mul op1
    obtain ⟨_, _, _, e2a, e2b, op2⟩ := evalExpr_binary_inv e2
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e2a; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hH e2b
    obtain rfl := binop_mul op2; obtain rfl := binop_add opA
    exact ⟨by unfold tagR2; congr 1; push_cast; ring, rfl⟩
  -- c = 0 (2-byte LE + R2)
  rcases selectArm_lit_step hsel with ⟨hc0F, rfl, rfl⟩ | ⟨hne0F, hsel1⟩
  · have hc0 : c = 0 := fc.natCast_inj56 hc (by unfold natLimit; omega) hc0F; subst hc0
    rw [List.nil_append] at evArm
    obtain ⟨vok, vlo, vhi, vrest, _, evCall, evM⟩ := evalExpr_let_tuple4_wild2_inv evArm
    obtain ⟨_, _, _, _, eN2, eS, calU⟩ := evalExpr_call2_inv evCall
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv eN2; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eS
    obtain ⟨rfl, hdec⟩ := eval_read_u64_le fc w (n := 2) (by unfold natLimit; omega) hbs calU
    simp only [decodeTagNWide]
    cases hdu : decodeU64LE 2 bs with
    | none =>
      rw [hdu] at hdec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdec
      obtain ⟨rfl, rfl, rfl, hRestEq⟩ := hdec; subst vrest
      obtain ⟨_, _, _, _, eOk, hselOk, evA⟩ := evalExpr_match_inv evM
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eOk
      rcases selectArm_lit_step hselOk with ⟨h01, _, _⟩ | ⟨_, hselW⟩
      · rw [Nat.cast_one] at h01; exact False.elim (zero_ne_one h01)
      · obtain ⟨rfl, rfl⟩ := selectArm_wild_only hselW
        rw [List.nil_append] at evA
        exact evalExpr_fail4_inv (by simp) evA
    | some xr =>
      rcases xr with ⟨x, restBs⟩
      rw [hdu] at hdec
      obtain ⟨hx64, restPtr, hrestRel, htEq⟩ := hdec
      have hxLt : x < 65536 := by
        rcases bs with _ | ⟨b0, _ | ⟨b1, tl⟩⟩ <;> simp [decodeU64LE, packLE_2] at hdu
        obtain ⟨rfl, rfl⟩ := hdu; have := b0.toNat_lt; have := b1.toNat_lt; omega
      have hspX := split56_of_lt (show x < natLimit by unfold natLimit; omega)
      rw [hspX] at htEq
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htEq
      obtain ⟨rfl, rfl, rfl, hRestEq⟩ := htEq; subst vrest
      obtain ⟨_, _, _, _, eOk, hselOk, evA⟩ := evalExpr_match_inv evM
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eOk
      rcases selectArm_lit_step hselOk with ⟨_, rfl, rfl⟩ | ⟨h11, _⟩
      · simp only [Option.map_some]
        have hlt56 : tagR2 hVal + x < natLimit := by unfold tagR2 natLimit; omega
        have hlt64 : tagR2 hVal + x < u64Limit := by unfold natLimit u64Limit at *; omega
        rw [split56_of_lt hlt56]
        rw [List.nil_append] at evA
        obtain ⟨_, _, _, _, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_tuple4_inv evA
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
        obtain ⟨_, _, _, eR2, eLo, opA⟩ := evalExpr_binary_inv e1
        obtain ⟨rfl, rfl⟩ := evalR2 (by simp) eR2
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eLo
        obtain rfl := binop_add opA
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e2
        obtain ⟨hEqR, rfl⟩ := evalExpr_var_eq (by simp; rfl) e3
        exact ⟨rfl, hlt64, restPtr, hrestRel, by simp [Nat.cast_add, hEqR]⟩
      · exact False.elim (h11 (by simp))
  -- c = 1 (3-byte LE + R3)
  rcases selectArm_lit_step hsel1 with ⟨hc1F, rfl, rfl⟩ | ⟨hne1F, hsel2⟩
  · have hc1 : c = 1 := fc.natCast_inj56 hc (by unfold natLimit; omega) hc1F; subst hc1
    rw [List.nil_append] at evArm
    obtain ⟨vok, vlo, vhi, vrest, _, evCall, evM⟩ := evalExpr_let_tuple4_wild2_inv evArm
    obtain ⟨_, _, _, _, eN3, eS, calU⟩ := evalExpr_call2_inv evCall
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv eN3; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eS
    obtain ⟨rfl, hdec⟩ := eval_read_u64_le fc w (n := 3) (by unfold natLimit; omega) hbs calU
    simp only [decodeTagNWide]
    cases hdu : decodeU64LE 3 bs with
    | none =>
      rw [hdu] at hdec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdec
      obtain ⟨rfl, rfl, rfl, hRestEq⟩ := hdec; subst vrest
      obtain ⟨_, _, _, _, eOk, hselOk, evA⟩ := evalExpr_match_inv evM
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eOk
      rcases selectArm_lit_step hselOk with ⟨h01, _, _⟩ | ⟨_, hselW⟩
      · rw [Nat.cast_one] at h01; exact False.elim (zero_ne_one h01)
      · obtain ⟨rfl, rfl⟩ := selectArm_wild_only hselW
        rw [List.nil_append] at evA
        exact evalExpr_fail4_inv (by simp) evA
    | some xr =>
      rcases xr with ⟨x, restBs⟩
      rw [hdu] at hdec
      obtain ⟨hx64, restPtr, hrestRel, htEq⟩ := hdec
      have hxLt : x < 16777216 := by
        rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, tl⟩⟩⟩ <;> simp [decodeU64LE, packLE_3] at hdu
        obtain ⟨rfl, rfl⟩ := hdu; have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; omega
      have hspX := split56_of_lt (show x < natLimit by unfold natLimit; omega)
      rw [hspX] at htEq
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htEq
      obtain ⟨rfl, rfl, rfl, hRestEq⟩ := htEq; subst vrest
      obtain ⟨_, _, _, _, eOk, hselOk, evA⟩ := evalExpr_match_inv evM
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eOk
      rcases selectArm_lit_step hselOk with ⟨_, rfl, rfl⟩ | ⟨h11, _⟩
      · simp only [Option.map_some]
        have hlt56 : tagR3 hVal + x < natLimit := by unfold tagR3 tagR2 natLimit; omega
        have hlt64 : tagR3 hVal + x < u64Limit := by unfold natLimit u64Limit at *; omega
        rw [split56_of_lt hlt56]
        rw [List.nil_append] at evA
        obtain ⟨_, _, _, _, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_tuple4_inv evA
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
        obtain ⟨_, _, _, eR3, eLo, opA⟩ := evalExpr_binary_inv e1
        obtain ⟨_, _, _, eR2, e65, opR3⟩ := evalExpr_binary_inv eR3
        obtain ⟨rfl, rfl⟩ := evalR2 (by simp) eR2
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e65; obtain rfl := binop_add opR3
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eLo; obtain rfl := binop_add opA
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e2
        obtain ⟨hEqR, rfl⟩ := evalExpr_var_eq (by simp; rfl) e3
        exact ⟨rfl, hlt64, restPtr, hrestRel, by simp [tagR3, Nat.cast_add, hEqR]⟩
      · exact False.elim (h11 (by simp))
  -- c = 2 (4-byte LE + R4)
  rcases selectArm_lit_step hsel2 with ⟨hc2F, rfl, rfl⟩ | ⟨hne2F, hsel3⟩
  · have hc2 : c = 2 := fc.natCast_inj56 hc (by unfold natLimit; omega) hc2F; subst hc2
    rw [List.nil_append] at evArm
    obtain ⟨vok, vlo, vhi, vrest, _, evCall, evM⟩ := evalExpr_let_tuple4_wild2_inv evArm
    obtain ⟨_, _, _, _, eN4, eS, calU⟩ := evalExpr_call2_inv evCall
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv eN4; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eS
    obtain ⟨rfl, hdec⟩ := eval_read_u64_le fc w (n := 4) (by unfold natLimit; omega) hbs calU
    simp only [decodeTagNWide]
    cases hdu : decodeU64LE 4 bs with
    | none =>
      rw [hdu] at hdec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdec
      obtain ⟨rfl, rfl, rfl, hRestEq⟩ := hdec; subst vrest
      obtain ⟨_, _, _, _, eOk, hselOk, evA⟩ := evalExpr_match_inv evM
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eOk
      rcases selectArm_lit_step hselOk with ⟨h01, _, _⟩ | ⟨_, hselW⟩
      · rw [Nat.cast_one] at h01; exact False.elim (zero_ne_one h01)
      · obtain ⟨rfl, rfl⟩ := selectArm_wild_only hselW
        rw [List.nil_append] at evA
        exact evalExpr_fail4_inv (by simp) evA
    | some xr =>
      rcases xr with ⟨x, restBs⟩
      rw [hdu] at hdec
      obtain ⟨hx64, restPtr, hrestRel, htEq⟩ := hdec
      have hxLt : x < 4294967296 := by
        rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, tl⟩⟩⟩⟩ <;> simp [decodeU64LE, packLE_4] at hdu
        obtain ⟨rfl, rfl⟩ := hdu; exact packU32LE_lt b0 b1 b2 b3
      have hspX := split56_of_lt (show x < natLimit by unfold natLimit; omega)
      rw [hspX] at htEq
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htEq
      obtain ⟨rfl, rfl, rfl, hRestEq⟩ := htEq; subst vrest
      obtain ⟨_, _, _, _, eOk, hselOk, evA⟩ := evalExpr_match_inv evM
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eOk
      rcases selectArm_lit_step hselOk with ⟨_, rfl, rfl⟩ | ⟨h11, _⟩
      · simp only [Option.map_some]
        have hlt56 : tagR4 hVal + x < natLimit := by unfold tagR4 tagR3 tagR2 natLimit; omega
        have hlt64 : tagR4 hVal + x < u64Limit := by unfold natLimit u64Limit at *; omega
        rw [split56_of_lt hlt56]
        rw [List.nil_append] at evA
        obtain ⟨_, _, _, _, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_tuple4_inv evA
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
        obtain ⟨_, _, _, eR4, eLo, opA⟩ := evalExpr_binary_inv e1
        obtain ⟨_, _, _, eR3, e16, opR4⟩ := evalExpr_binary_inv eR4
        obtain ⟨_, _, _, eR2, e65, opR3⟩ := evalExpr_binary_inv eR3
        obtain ⟨rfl, rfl⟩ := evalR2 (by simp) eR2
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e65; obtain rfl := binop_add opR3
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e16; obtain rfl := binop_add opR4
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eLo; obtain rfl := binop_add opA
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e2
        obtain ⟨hEqR, rfl⟩ := evalExpr_var_eq (by simp; rfl) e3
        exact ⟨rfl, hlt64, restPtr, hrestRel, by simp [tagR4, tagR3, Nat.cast_add, hEqR]⟩
      · exact False.elim (h11 (by simp))
  -- c = 3 (8-byte LE + R5 via read_tag_u64_add)
  rcases selectArm_lit_step hsel3 with ⟨hc3F, rfl, rfl⟩ | ⟨hne3F, hselW⟩
  · have hc3 : c = 3 := fc.natCast_inj56 hc (by unfold natLimit; omega) hc3F; subst hc3
    rw [List.nil_append] at evArm
    obtain ⟨_, _, _, _, eH, eS, calAdd⟩ := evalExpr_call2_inv evArm
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eH
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eS
    exact eval_read_tag_u64_add fc w hh hbs calAdd
  -- Wildcard: c ≥ 4
  obtain ⟨rfl, rfl⟩ := selectArm_wild_only hselW
  rw [List.nil_append] at evArm
  obtain ⟨hEqH, hEqR⟩ := evalExpr_fail4_inv (sPtr := sPtr) (by simp) evArm
  have hne0 : c ≠ 0 := fun hEq => hne0F (by subst hEq; rfl)
  have hne1 : c ≠ 1 := fun hEq => hne1F (by subst hEq; rfl)
  have hne2 : c ≠ 2 := fun hEq => hne2F (by subst hEq; rfl)
  have hne3 : c ≠ 3 := fun hEq => hne3F (by subst hEq; rfl)
  have hnone : decodeTagNWide c hVal bs = none := by
    unfold decodeTagNWide; split <;> first | rfl | omega
  rw [hnone]; exact ⟨hEqH, hEqR⟩

/-- **Certified soundness of `IxCodec::read_tag_tail`**: 2-byte (`q < h`) or wide (`q ≥ h`) TagN tail. -/
theorem eval_read_tag_tail (fc : FieldCompatible F) {world : World F} (w : CodecPrimWorld world)
    {q hVal : Nat} (hq : q < 256) (hh : hVal ≤ 64)
    {bs : List UInt8} {sPtr r : SourceValue F} {h h' : Heap F}
    (hbs : ByteStreamRel h bs sPtr)
    (ev : EvalFn world "IxCodec::read_tag_tail" [.field (q : F), .field (hVal : F), sPtr] h r h') :
    h' = h ∧
    match decodeTagNTail q hVal bs with
    | some (v, restBs) =>
      v < u64Limit ∧
      ∃ restPtr, ByteStreamRel h restBs restPtr ∧
        r = .tuple [.field (1 : F), .field ((split56 v).1 : F), .field ((split56 v).2 : F), restPtr]
    | none =>
      r = .tuple [.field (0 : F), .field (0 : F), .field (0 : F), sPtr] := by
  have hfn := codecWorld_hasFn w "IxCodec::read_tag_tail" ["q", "h", "s"]
    (codecReadTagTailBody codecQual byteTyF) (by simp [expectedCodecPrimFnsNat])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_elabBody rfl) ev
  simp only [codecReadTagTailBody, matchE, callE, subE, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨vlt, _, _, _, evLt, hsel, evArm⟩ := evalExpr_match_inv body
  obtain ⟨_, _, _, _, eQ, eH, calLt⟩ := evalExpr_call2_inv evLt
  simp only [vE, Aiur.Generic.Expr.map] at eQ eH
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eQ
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eH
  obtain ⟨rfl, a, b, ha, hb, haEq, hbEq, rfl⟩ := w.base.u8_raw_lt _ _ _ _ _ calLt
  have ha' : a = q := fc.natCast_inj (by omega) (by omega) (Value.field.inj haEq).symm
  have hb' : b = hVal := fc.natCast_inj (by omega) (by omega) (Value.field.inj hbEq).symm
  subst a b
  rcases selectArm_lit_step hsel with ⟨hltF, rfl, rfl⟩ | ⟨hgeF, hselW⟩
  · have hlt : q < hVal := by
      by_contra hnot
      simp only [hnot, ↓reduceIte, Nat.cast_zero, Nat.cast_one] at hltF
      exact zero_ne_one hltF
    simp only [decodeTagNTail, hlt, ↓reduceIte]
    rw [List.nil_append] at evArm
    rcases evalExpr_popOne_var_inv (by simp) hbs evArm with
      ⟨rfl, evFail⟩ | ⟨lo, tl, restPtr, rfl, htl, evCont⟩
    · dsimp only
      exact evalExpr_fail4E_inv evFail (by simp)
    · have hlt56 : tagR1 hVal + 256 * q + lo.toNat < natLimit := by
        have := lo.toNat_lt; unfold tagR1 natLimit; omega
      have hlt64 : tagR1 hVal + 256 * q + lo.toNat < u64Limit := by unfold natLimit u64Limit at *; omega
      dsimp only
      rw [split56_of_lt hlt56]
      simp only [litE, vE, addE, mulE, Aiur.Generic.Expr.map, List.map] at evCont
      obtain ⟨_, _, _, _, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_tuple4_inv evCont
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
      obtain ⟨_, _, _, eA, eLo, op2⟩ := evalExpr_binary_inv e1
      obtain ⟨_, _, _, e2h, e256q, op1⟩ := evalExpr_binary_inv eA
      obtain ⟨_, _, _, ec2, evh, om1⟩ := evalExpr_binary_inv e2h
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ec2; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evh
      obtain rfl := binop_mul om1
      obtain ⟨_, _, _, ec256, evq, om2⟩ := evalExpr_binary_inv e256q
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ec256; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evq
      obtain rfl := binop_mul om2; obtain rfl := binop_add op1
      obtain ⟨rfl, rfl⟩ := evalExpr_u8ToF_var w.base (by simp; rfl) eLo; obtain rfl := binop_add op2
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e2
      obtain ⟨hEqR, rfl⟩ := evalExpr_var_eq (by simp; rfl) e3
      exact ⟨rfl, hlt64, restPtr, htl, by simp [tagR1, Nat.cast_add, Nat.cast_mul, hEqR]⟩
  · obtain ⟨rfl, rfl⟩ := selectArm_wild_only hselW
    have hge : ¬(q < hVal) := by
      intro hlt; simp only [hlt, ↓reduceIte, Nat.cast_one] at hgeF; exact hgeF rfl
    simp only [decodeTagNTail, hge, ↓reduceIte]
    rw [List.nil_append] at evArm
    obtain ⟨_, _, _, _, _, _, eSub, eH', eS', calWide⟩ := evalExpr_call3_inv evArm
    obtain ⟨_, _, _, eQ', eH2, opSub⟩ := evalExpr_binary_inv eSub
    simp only [vE, Aiur.Generic.Expr.map] at eQ' eH2 eH' eS'
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eQ'
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eH2
    obtain rfl := binop_sub opSub
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eH'
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eS'
    have hsubEq : (q : F) - (hVal : F) = ((q - hVal : Nat) : F) := by
      rw [Nat.cast_sub (by omega)]
    rw [hsubEq] at calWide
    exact eval_read_tag_wide fc w (by unfold natLimit; omega) hh hbs calWide

/-- Helper proving the multi-byte tail branch (`b ≥ 128`) of `IxCodec::read_tag0`.
Abstracts `q = b.toNat - 128` and `hVal = 64` so `whnf` never reduces `Nat.sub`/`Nat.ble`. -/
private theorem eval_read_tag0_tail (fc : FieldCompatible F) {world : World F}
    (w : CodecPrimWorld world) {b : UInt8} {q hVal : Nat}
    (hqEq : q = b.toNat - 128) (hhEq : hVal = 64) (hge : ¬(b.toNat < 128))
    {tl : List UInt8} {sPtr restPtr r : SourceValue F} {h h' : Heap F}
    (htl : ByteStreamRel h tl restPtr)
    (evArm : EvalExpr world []
      (("bf", .field (b.toNat : F)) :: ("b", .field (b.toNat : F)) :: ("rest", restPtr) ::
        [("s", sPtr)])
      (.letValue (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
        (.call (codecQual "read_tag_tail") (some [])
          [.binary .sub (.var "bf") (.literal ((128 : Nat) : F)),
           .literal ((64 : Nat) : F), .var "rest"])
        (.matchValue (.var "ok")
          [(.literal ((1 : Nat) : F), .tuple [.literal ((1 : Nat) : F), .var "lo", .var "hi", .var "r"]),
           (.wildcard, .tuple [.literal ((0 : Nat) : F), .literal ((0 : Nat) : F), .literal ((0 : Nat) : F), .var "s"])]))
      h r h') :
    h' = h ∧
    match decodeTagNTail q hVal tl with
    | some (v, restBs) =>
      v < u64Limit ∧
      ∃ restPtr', ByteStreamRel h restBs restPtr' ∧
        r = .tuple [.field (1 : F), .field ((split56 v).1 : F), .field ((split56 v).2 : F), restPtr']
    | none =>
      r = .tuple [.field (0 : F), .field (0 : F), .field (0 : F), sPtr] := by
  obtain ⟨vok, vlo, vhi, vr, _, evTail, evOk⟩ := evalExpr_let_tuple4_inv evArm
  obtain ⟨_, _, _, _, _, _, eSub, e64, eRest, calTail⟩ := evalExpr_call3_inv evTail
  obtain ⟨_, _, _, eBf2, e128', opSub⟩ := evalExpr_binary_inv eSub
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eBf2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e128'; obtain rfl := binop_sub opSub
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e64
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eRest
  have hqName : codecQual "read_tag_tail" = "IxCodec::read_tag_tail" := by decide
  have hsubEq : (b.toNat : F) - ((128 : Nat) : F) = (q : F) := by
    rw [hqEq, Nat.cast_sub (by omega)]
  have hhCast : ((64 : Nat) : F) = (hVal : F) := by rw [hhEq]
  rw [hqName, hsubEq, hhCast] at calTail
  obtain ⟨rfl, hdec⟩ := eval_read_tag_tail fc w (by have := b.toNat_lt; omega) (by omega) htl calTail
  cases hd : decodeTagNTail q hVal tl with
  | none =>
    rw [hd] at hdec
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdec
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hdec
    obtain ⟨_, _, _, _, eOkV, hselOk, evA⟩ := evalExpr_match_inv evOk
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eOkV
    rcases selectArm_lit_step hselOk with ⟨h01, _, _⟩ | ⟨_, hselOkW⟩
    · rw [Nat.cast_one] at h01; exact False.elim (zero_ne_one h01)
    · obtain ⟨rfl, rfl⟩ := selectArm_wild_only hselOkW
      rw [List.nil_append] at evA
      exact evalExpr_fail4_inv (by simp) evA
  | some vr' =>
    rcases vr' with ⟨v, restBs⟩
    rw [hd] at hdec
    obtain ⟨hv64, rPtr, hrRel, htEq⟩ := hdec
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htEq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := htEq
    obtain ⟨_, _, _, _, eOkV, hselOk, evA⟩ := evalExpr_match_inv evOk
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eOkV
    rcases selectArm_lit_step hselOk with ⟨_, rfl, rfl⟩ | ⟨h11, _⟩
    · rw [List.nil_append] at evA
      obtain ⟨_, _, _, _, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_tuple4_inv evA
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e2
      obtain ⟨hEqR, rfl⟩ := evalExpr_var_eq (by simp; rfl) e3
      exact ⟨rfl, hv64, vr, hrRel, by simp [hEqR]⟩
    · exact False.elim (h11 (by simp))

/-- **Certified soundness of `IxCodec::read_tag0`**: 1-row `b < 128` fast path + multi-byte tail
into native `(ok, lo56, hi8, rest)` over `WitnessIO.ByteStreamRel`. -/
theorem eval_read_tag0 (fc : FieldCompatible F) {world : World F} (w : CodecPrimWorld world)
    {bs : List UInt8} {sPtr r : SourceValue F} {h h' : Heap F}
    (hbs : ByteStreamRel h bs sPtr)
    (ev : EvalFn world "IxCodec::read_tag0" [sPtr] h r h') :
    h' = h ∧
    match decodeTagN0 bs with
    | some (v, restBs) =>
      v < u64Limit ∧
      ∃ restPtr, ByteStreamRel h restBs restPtr ∧
        r = .tuple [.field (1 : F), .field ((split56 v).1 : F), .field ((split56 v).2 : F), restPtr]
    | none =>
      r = .tuple [.field (0 : F), .field (0 : F), .field (0 : F), sPtr] := by
  have hfn := codecWorld_hasFn w "IxCodec::read_tag0" ["s"]
    (codecReadTag0Body codecQual byteTyF) (by simp [expectedCodecPrimFnsNat])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_elabBody rfl) ev
  simp only [codecReadTag0Body] at body
  rcases evalExpr_popOne_var_inv (by simp) hbs body with
    ⟨rfl, evFail⟩ | ⟨b, tl, restPtr, rfl, htl, evCont⟩
  · simp only [decodeTagN0]
    exact evalExpr_fail4E_inv evFail (by simp)
  · simp only [letE, matchE, callE, vE, litE, subE, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map] at evCont
    obtain ⟨vbf, _, evBf, evM⟩ := evalExpr_let_bind_inv evCont
    obtain ⟨rfl, rfl⟩ := evalExpr_u8ToF_var w.base (by simp; rfl) evBf
    obtain ⟨vlt, _, _, _, evLt, hsel, evArm⟩ := evalExpr_match_inv evM
    obtain ⟨_, _, _, _, eBf, e128, calLt⟩ := evalExpr_call2_inv evLt
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eBf
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e128
    obtain ⟨rfl, a, b', ha, hb', haEq, hbEq, rfl⟩ := w.base.u8_raw_lt _ _ _ _ _ calLt
    have ha' : a = b.toNat := fc.natCast_inj (by omega) (by have := b.toNat_lt; omega) (Value.field.inj haEq).symm
    have hb'' : b' = 128 := fc.natCast_inj (by omega) (by omega) (Value.field.inj hbEq).symm
    subst a b'
    rcases selectArm_lit_step hsel with ⟨hltF, rfl, rfl⟩ | ⟨hgeF, hselW⟩
    · have hlt : b.toNat < 128 := by
        by_contra hnot; simp only [hnot, ↓reduceIte, Nat.cast_zero, Nat.cast_one] at hltF; exact zero_ne_one hltF
      simp only [decodeTagN0, hlt, ↓reduceIte]
      have hlt56 : b.toNat < natLimit := by unfold natLimit; omega
      have hlt64 : b.toNat < u64Limit := by unfold u64Limit; omega
      rw [split56_of_lt hlt56]
      rw [List.nil_append] at evArm
      obtain ⟨_, _, _, _, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_tuple4_inv evArm
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e2
      obtain ⟨hEqR, rfl⟩ := evalExpr_var_eq (by simp; rfl) e3
      exact ⟨rfl, hlt64, restPtr, htl, by simp [hEqR]⟩
    · obtain ⟨rfl, rfl⟩ := selectArm_wild_only hselW
      have hge : ¬(b.toNat < 128) := by
        intro hlt; simp only [hlt, ↓reduceIte, Nat.cast_one] at hgeF; exact hgeF rfl
      simp only [decodeTagN0, hge, ↓reduceIte]
      rw [List.nil_append] at evArm
      generalize hqEq : b.toNat - 128 = q
      generalize hhEq : (64 : Nat) = hVal
      exact eval_read_tag0_tail fc w hqEq.symm hhEq.symm hge htl evArm

/-- **Certified soundness of `IxCodec::read_tag2`**: single `UInt8::bit_decomposition` lookup
returning `(ok, flag, lo56, hi8, rest)` over `WitnessIO.ByteStreamRel`. -/
theorem eval_read_tag2 (fc : FieldCompatible F) {world : World F} (w : CodecPrimWorld world)
    {bs : List UInt8} {sPtr r : SourceValue F} {h h' : Heap F}
    (hbs : ByteStreamRel h bs sPtr)
    (ev : EvalFn world "IxCodec::read_tag2" [sPtr] h r h') :
    h' = h ∧
    match decodeTagN2 bs with
    | some (flag, v, restBs) =>
      flag < 4 ∧ v < u64Limit ∧
      ∃ restPtr, ByteStreamRel h restBs restPtr ∧
        r = .tuple [.field (1 : F), .field (flag : F),
                    .field ((split56 v).1 : F), .field ((split56 v).2 : F), restPtr]
    | none =>
      r = .tuple [.field (0 : F), .field (0 : F), .field (0 : F), .field (0 : F), sPtr] := by
  have hfn := codecWorld_hasFn w "IxCodec::read_tag2" ["s"]
    (codecReadTag2Body codecQual byteTyF) (by simp [expectedCodecPrimFnsNat])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_elabBody rfl) ev
  simp only [codecReadTag2Body] at body
  rcases evalExpr_popOne_var_inv (by simp) hbs body with
    ⟨rfl, evFail⟩ | ⟨b, tl, restPtr, rfl, htl, evCont⟩
  · simp only [decodeTagN2]
    exact evalExpr_fail5E_inv evFail (by simp)
  · simp only [letE, matchE, callE, vE, litE, addE, mulE, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map] at evCont
    obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, _, evBD, kFlag⟩ := evalExpr_let_array8_inv evCont
    obtain ⟨vb', _, evB, calBD⟩ := evalExpr_call1_inv evBD
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evB
    obtain ⟨rfl, bNat, hbNat, hbEq, hbitsEq⟩ := w.base.u8_bit_decomposition _ _ _ _ calBD
    have hbId : bNat = b.toNat := fc.natCast_inj (by omega) (by have := b.toNat_lt; omega) (Value.field.inj hbEq).symm
    subst hbId
    have hbits8 : ((List.range 8).map fun i => (Value.field (((b.toNat / 2 ^ i) % 2 : Nat) : F) : SourceValue F)) =
        [.field ((b.toNat % 2 : Nat) : F), .field (((b.toNat / 2) % 2 : Nat) : F),
         .field (((b.toNat / 4) % 2 : Nat) : F), .field (((b.toNat / 8) % 2 : Nat) : F),
         .field (((b.toNat / 16) % 2 : Nat) : F), .field (((b.toNat / 32) % 2 : Nat) : F),
         .field (((b.toNat / 64) % 2 : Nat) : F), .field (((b.toNat / 128) % 2 : Nat) : F)] := by
      rw [show ((List.range 8).map fun i => (Value.field (((b.toNat / 2 ^ i) % 2 : Nat) : F) : SourceValue F)) =
          [.field (((b.toNat / 1) % 2 : Nat) : F), .field (((b.toNat / 2) % 2 : Nat) : F),
           .field (((b.toNat / 4) % 2 : Nat) : F), .field (((b.toNat / 8) % 2 : Nat) : F),
           .field (((b.toNat / 16) % 2 : Nat) : F), .field (((b.toNat / 32) % 2 : Nat) : F),
           .field (((b.toNat / 64) % 2 : Nat) : F), .field (((b.toNat / 128) % 2 : Nat) : F)] from rfl,
        Nat.div_one]
    rw [hbits8] at hbitsEq
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hbitsEq
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hbitsEq
    have hbd := bit_decomp_tag2 b.toNat_lt
    -- Evaluate flag = k6 + 2 * k7
    obtain ⟨vFlag, _, evFlag, kLow⟩ := evalExpr_let_bind_inv kFlag
    obtain ⟨_, _, _, ek6, em7, opF⟩ := evalExpr_binary_inv evFlag
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ek6
    obtain ⟨_, _, _, ec2, ek7, om7⟩ := evalExpr_binary_inv em7
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ec2; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ek7
    obtain rfl := binop_mul om7; obtain rfl := binop_add opF
    have hflagF : (((b.toNat / 64) % 2 : Nat) : F) + ((2 : Nat) : F) * (((b.toNat / 128) % 2 : Nat) : F) =
        ((b.toNat / 64 : Nat) : F) := by
      have h1 := congrArg (fun n : Nat => (n : F)) hbd.1; simpa [Nat.cast_add, Nat.cast_mul] using h1
    rw [hflagF] at kLow
    -- Evaluate low = k0 + 2*k1 + 4*k2 + 8*k3 + 16*k4
    obtain ⟨vLow, _, evLow, evM⟩ := evalExpr_let_bind_inv kLow
    obtain ⟨_, _, _, eL3, em4, op4⟩ := evalExpr_binary_inv evLow
    obtain ⟨_, _, _, eL2, em3, op3⟩ := evalExpr_binary_inv eL3
    obtain ⟨_, _, _, eL1, em2, op2⟩ := evalExpr_binary_inv eL2
    obtain ⟨_, _, _, ek0, em1, op1⟩ := evalExpr_binary_inv eL1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ek0
    obtain ⟨_, _, _, c1, ek1, o1⟩ := evalExpr_binary_inv em1
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c1; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ek1
    obtain rfl := binop_mul o1; obtain rfl := binop_add op1
    obtain ⟨_, _, _, c2, ek2, o2⟩ := evalExpr_binary_inv em2
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c2; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ek2
    obtain rfl := binop_mul o2; obtain rfl := binop_add op2
    obtain ⟨_, _, _, c3, ek3, o3⟩ := evalExpr_binary_inv em3
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c3; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ek3
    obtain rfl := binop_mul o3; obtain rfl := binop_add op3
    obtain ⟨_, _, _, c4, ek4, o4⟩ := evalExpr_binary_inv em4
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c4; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ek4
    obtain rfl := binop_mul o4; obtain rfl := binop_add op4
    have hlowF : (((b.toNat % 2 : Nat) : F) + ((2 : Nat) : F) * (((b.toNat / 2) % 2 : Nat) : F) +
        ((4 : Nat) : F) * (((b.toNat / 4) % 2 : Nat) : F) + ((8 : Nat) : F) * (((b.toNat / 8) % 2 : Nat) : F) +
        ((16 : Nat) : F) * (((b.toNat / 16) % 2 : Nat) : F)) = ((b.toNat % 32 : Nat) : F) := by
      have h2 := congrArg (fun n : Nat => (n : F)) hbd.2.1; simpa [Nat.cast_add, Nat.cast_mul] using h2
    rw [hlowF] at evM
    -- Match on k5
    obtain ⟨vk5, _, _, _, evK5, hsel, evArm⟩ := evalExpr_match_inv evM
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evK5
    have hflagLt : b.toNat / 64 < 4 := by have := b.toNat_lt; omega
    rcases selectArm_lit_step hsel with ⟨hk5zF, rfl, rfl⟩ | ⟨hk5nzF, hselW⟩
    · have hk5z : (b.toNat / 32) % 2 = 0 := fc.natCast_inj (by omega) (by omega) hk5zF
      have hlt : b.toNat % 64 < 32 := hbd.2.2.1.mp hk5z
      have hmod : b.toNat % 64 = b.toNat % 32 := hbd.2.2.2.2.1 hlt
      simp only [decodeTagN2, hlt, ↓reduceIte]
      have hlt56 : b.toNat % 64 < natLimit := by unfold natLimit; omega
      have hlt64 : b.toNat % 64 < u64Limit := by unfold u64Limit; omega
      rw [split56_of_lt hlt56, hmod]
      rw [List.nil_append] at evArm
      obtain ⟨_, _, _, _, _, _, _, _, _, e0, e1, e2, e3, e4, rfl⟩ := evalExpr_tuple5_inv evArm
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e2
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e3
      obtain ⟨hEqR, rfl⟩ := evalExpr_var_eq (by simp; rfl) e4
      exact ⟨rfl, hflagLt, hmod ▸ hlt64, restPtr, htl, by simp [hEqR]⟩
    · obtain ⟨rfl, rfl⟩ := selectArm_wild_only hselW
      have hk5nz : (b.toNat / 32) % 2 = 1 := by
        have hlt2 : (b.toNat / 32) % 2 < 2 := Nat.mod_lt _ (by omega)
        have hne0 : (b.toNat / 32) % 2 ≠ 0 := fun h0 => hk5nzF (by simp [h0])
        omega
      have hge : 32 ≤ b.toNat % 64 := hbd.2.2.2.1.mp hk5nz
      have hnotLt : ¬(b.toNat % 64 < 32) := by omega
      have hsub : b.toNat % 64 - 32 = b.toNat % 32 := hbd.2.2.2.2.2 hge
      simp only [decodeTagN2, hnotLt, ↓reduceIte, hsub]
      rw [List.nil_append] at evArm
      obtain ⟨vok, vlo, vhi, vr, _, evTail, evOk⟩ := evalExpr_let_tuple4_inv evArm
      obtain ⟨_, _, _, _, _, _, eLow, e16, eRest, calTail⟩ := evalExpr_call3_inv evTail
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eLow
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e16
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eRest
      obtain ⟨rfl, hdec⟩ := eval_read_tag_tail fc w (by omega) (by omega) htl calTail
      cases hd : decodeTagNTail (b.toNat % 32) 16 tl with
      | none =>
        rw [hd] at hdec; simp only [Option.map_none]
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdec
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hdec
        obtain ⟨_, _, _, _, eOkV, hselOk, evA⟩ := evalExpr_match_inv evOk
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eOkV
        rcases selectArm_lit_step hselOk with ⟨h01, _, _⟩ | ⟨_, hselOkW⟩
        · rw [Nat.cast_one] at h01; exact False.elim (zero_ne_one h01)
        · obtain ⟨rfl, rfl⟩ := selectArm_wild_only hselOkW
          rw [List.nil_append] at evA
          exact evalExpr_fail5_inv (by simp) evA
      | some vr' =>
        rcases vr' with ⟨v, restBs⟩
        rw [hd] at hdec; simp only [Option.map_some]
        obtain ⟨hv64, rPtr, hrRel, htEq⟩ := hdec
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htEq
        obtain ⟨rfl, rfl, rfl, hRestEq⟩ := htEq; subst vr
        obtain ⟨_, _, _, _, eOkV, hselOk, evA⟩ := evalExpr_match_inv evOk
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eOkV
        rcases selectArm_lit_step hselOk with ⟨_, rfl, rfl⟩ | ⟨h11, _⟩
        · rw [List.nil_append] at evA
          obtain ⟨_, _, _, _, _, _, _, _, _, e0, e1, e2, e3, e4, rfl⟩ := evalExpr_tuple5_inv evA
          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e2
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e3
          obtain ⟨hEqR, rfl⟩ := evalExpr_var_eq (by simp; rfl) e4
          exact ⟨rfl, hflagLt, hv64, rPtr, hrRel, by simp [hEqR]⟩
        · exact False.elim (h11 (by simp))

/-- **Certified soundness of `IxCodec::read_tag4`**: single `UInt8::bit_decomposition` lookup
returning `(ok, flag, lo56, hi8, rest)` over `WitnessIO.ByteStreamRel`. -/
theorem eval_read_tag4 (fc : FieldCompatible F) {world : World F} (w : CodecPrimWorld world)
    {bs : List UInt8} {sPtr r : SourceValue F} {h h' : Heap F}
    (hbs : ByteStreamRel h bs sPtr)
    (ev : EvalFn world "IxCodec::read_tag4" [sPtr] h r h') :
    h' = h ∧
    match decodeTagN4 bs with
    | some (flag, v, restBs) =>
      flag < 16 ∧ v < u64Limit ∧
      ∃ restPtr, ByteStreamRel h restBs restPtr ∧
        r = .tuple [.field (1 : F), .field (flag : F),
                    .field ((split56 v).1 : F), .field ((split56 v).2 : F), restPtr]
    | none =>
      r = .tuple [.field (0 : F), .field (0 : F), .field (0 : F), .field (0 : F), sPtr] := by
  have hfn := codecWorld_hasFn w "IxCodec::read_tag4" ["s"]
    (codecReadTag4Body codecQual byteTyF) (by simp [expectedCodecPrimFnsNat])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_elabBody rfl) ev
  simp only [codecReadTag4Body] at body
  rcases evalExpr_popOne_var_inv (by simp) hbs body with
    ⟨rfl, evFail⟩ | ⟨b, tl, restPtr, rfl, htl, evCont⟩
  · simp only [decodeTagN4]
    exact evalExpr_fail5E_inv evFail (by simp)
  · simp only [letE, matchE, callE, vE, litE, addE, mulE, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map] at evCont
    obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, _, evBD, kFlag⟩ := evalExpr_let_array8_inv evCont
    obtain ⟨vb', _, evB, calBD⟩ := evalExpr_call1_inv evBD
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evB
    obtain ⟨rfl, bNat, hbNat, hbEq, hbitsEq⟩ := w.base.u8_bit_decomposition _ _ _ _ calBD
    have hbId : bNat = b.toNat := fc.natCast_inj (by omega) (by have := b.toNat_lt; omega) (Value.field.inj hbEq).symm
    subst hbId
    have hbits8 : ((List.range 8).map fun i => (Value.field (((b.toNat / 2 ^ i) % 2 : Nat) : F) : SourceValue F)) =
        [.field ((b.toNat % 2 : Nat) : F), .field (((b.toNat / 2) % 2 : Nat) : F),
         .field (((b.toNat / 4) % 2 : Nat) : F), .field (((b.toNat / 8) % 2 : Nat) : F),
         .field (((b.toNat / 16) % 2 : Nat) : F), .field (((b.toNat / 32) % 2 : Nat) : F),
         .field (((b.toNat / 64) % 2 : Nat) : F), .field (((b.toNat / 128) % 2 : Nat) : F)] := by
      rw [show ((List.range 8).map fun i => (Value.field (((b.toNat / 2 ^ i) % 2 : Nat) : F) : SourceValue F)) =
          [.field (((b.toNat / 1) % 2 : Nat) : F), .field (((b.toNat / 2) % 2 : Nat) : F),
           .field (((b.toNat / 4) % 2 : Nat) : F), .field (((b.toNat / 8) % 2 : Nat) : F),
           .field (((b.toNat / 16) % 2 : Nat) : F), .field (((b.toNat / 32) % 2 : Nat) : F),
           .field (((b.toNat / 64) % 2 : Nat) : F), .field (((b.toNat / 128) % 2 : Nat) : F)] from rfl,
        Nat.div_one]
    rw [hbits8] at hbitsEq
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hbitsEq
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hbitsEq
    have hbd := bit_decomp_tag4 b.toNat_lt
    -- Evaluate flag = k4 + 2*k5 + 4*k6 + 8*k7
    obtain ⟨vFlag, _, evFlag, kLow⟩ := evalExpr_let_bind_inv kFlag
    obtain ⟨_, _, _, eF2, em7, op7⟩ := evalExpr_binary_inv evFlag
    obtain ⟨_, _, _, eF1, em6, op6⟩ := evalExpr_binary_inv eF2
    obtain ⟨_, _, _, ek4, em5, op5⟩ := evalExpr_binary_inv eF1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ek4
    obtain ⟨_, _, _, c5, ek5, o5⟩ := evalExpr_binary_inv em5
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c5; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ek5
    obtain rfl := binop_mul o5; obtain rfl := binop_add op5
    obtain ⟨_, _, _, c6, ek6, o6⟩ := evalExpr_binary_inv em6
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c6; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ek6
    obtain rfl := binop_mul o6; obtain rfl := binop_add op6
    obtain ⟨_, _, _, c7, ek7, o7⟩ := evalExpr_binary_inv em7
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c7; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ek7
    obtain rfl := binop_mul o7; obtain rfl := binop_add op7
    have hflagF : ((((b.toNat / 16) % 2 : Nat) : F) + ((2 : Nat) : F) * (((b.toNat / 32) % 2 : Nat) : F) +
        ((4 : Nat) : F) * (((b.toNat / 64) % 2 : Nat) : F) + ((8 : Nat) : F) * (((b.toNat / 128) % 2 : Nat) : F)) =
        ((b.toNat / 16 : Nat) : F) := by
      have h1 := congrArg (fun n : Nat => (n : F)) hbd.1; simpa [Nat.cast_add, Nat.cast_mul] using h1
    rw [hflagF] at kLow
    -- Evaluate low = k0 + 2*k1 + 4*k2
    obtain ⟨vLow, _, evLow, evM⟩ := evalExpr_let_bind_inv kLow
    obtain ⟨_, _, _, eL1, em2, op2⟩ := evalExpr_binary_inv evLow
    obtain ⟨_, _, _, ek0, em1, op1⟩ := evalExpr_binary_inv eL1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ek0
    obtain ⟨_, _, _, c1, ek1, o1⟩ := evalExpr_binary_inv em1
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c1; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ek1
    obtain rfl := binop_mul o1; obtain rfl := binop_add op1
    obtain ⟨_, _, _, c2, ek2, o2⟩ := evalExpr_binary_inv em2
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c2; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ek2
    obtain rfl := binop_mul o2; obtain rfl := binop_add op2
    have hlowF : (((b.toNat % 2 : Nat) : F) + ((2 : Nat) : F) * (((b.toNat / 2) % 2 : Nat) : F) +
        ((4 : Nat) : F) * (((b.toNat / 4) % 2 : Nat) : F)) = ((b.toNat % 8 : Nat) : F) := by
      have h2 := congrArg (fun n : Nat => (n : F)) hbd.2.1; simpa [Nat.cast_add, Nat.cast_mul] using h2
    rw [hlowF] at evM
    -- Match on k3
    obtain ⟨vk3, _, _, _, evK3, hsel, evArm⟩ := evalExpr_match_inv evM
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evK3
    have hflagLt : b.toNat / 16 < 16 := by have := b.toNat_lt; omega
    rcases selectArm_lit_step hsel with ⟨hk3zF, rfl, rfl⟩ | ⟨hk3nzF, hselW⟩
    · have hk3z : (b.toNat / 8) % 2 = 0 := fc.natCast_inj (by omega) (by omega) hk3zF
      have hlt : b.toNat % 16 < 8 := hbd.2.2.1.mp hk3z
      have hmod : b.toNat % 16 = b.toNat % 8 := hbd.2.2.2.2.1 hlt
      simp only [decodeTagN4, hlt, ↓reduceIte]
      have hlt56 : b.toNat % 16 < natLimit := by unfold natLimit; omega
      have hlt64 : b.toNat % 16 < u64Limit := by unfold u64Limit; omega
      rw [split56_of_lt hlt56, hmod]
      rw [List.nil_append] at evArm
      obtain ⟨_, _, _, _, _, _, _, _, _, e0, e1, e2, e3, e4, rfl⟩ := evalExpr_tuple5_inv evArm
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e2
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e3
      obtain ⟨hEqR, rfl⟩ := evalExpr_var_eq (by simp; rfl) e4
      exact ⟨rfl, hflagLt, hmod ▸ hlt64, restPtr, htl, by simp [hEqR]⟩
    · obtain ⟨rfl, rfl⟩ := selectArm_wild_only hselW
      have hk3nz : (b.toNat / 8) % 2 = 1 := by
        have hlt2 : (b.toNat / 8) % 2 < 2 := Nat.mod_lt _ (by omega)
        have hne0 : (b.toNat / 8) % 2 ≠ 0 := fun h0 => hk3nzF (by simp [h0])
        omega
      have hge : 8 ≤ b.toNat % 16 := hbd.2.2.2.1.mp hk3nz
      have hnotLt : ¬(b.toNat % 16 < 8) := by omega
      have hsub : b.toNat % 16 - 8 = b.toNat % 8 := hbd.2.2.2.2.2 hge
      simp only [decodeTagN4, hnotLt, ↓reduceIte, hsub]
      rw [List.nil_append] at evArm
      obtain ⟨vok, vlo, vhi, vr, _, evTail, evOk⟩ := evalExpr_let_tuple4_inv evArm
      obtain ⟨_, _, _, _, _, _, eLow, eH4, eRest, calTail⟩ := evalExpr_call3_inv evTail
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eLow
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv eH4
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eRest
      obtain ⟨rfl, hdec⟩ := eval_read_tag_tail fc w (by omega) (by omega) htl calTail
      cases hd : decodeTagNTail (b.toNat % 8) 4 tl with
      | none =>
        rw [hd] at hdec; simp only [Option.map_none]
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hdec
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hdec
        obtain ⟨_, _, _, _, eOkV, hselOk, evA⟩ := evalExpr_match_inv evOk
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eOkV
        rcases selectArm_lit_step hselOk with ⟨h01, _, _⟩ | ⟨_, hselOkW⟩
        · rw [Nat.cast_one] at h01; exact False.elim (zero_ne_one h01)
        · obtain ⟨rfl, rfl⟩ := selectArm_wild_only hselOkW
          rw [List.nil_append] at evA
          exact evalExpr_fail5_inv (by simp) evA
      | some vr' =>
        rcases vr' with ⟨v, restBs⟩
        rw [hd] at hdec; simp only [Option.map_some]
        obtain ⟨hv64, rPtr, hrRel, htEq⟩ := hdec
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htEq
        obtain ⟨rfl, rfl, rfl, hRestEq⟩ := htEq; subst vr
        obtain ⟨_, _, _, _, eOkV, hselOk, evA⟩ := evalExpr_match_inv evOk
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eOkV
        rcases selectArm_lit_step hselOk with ⟨_, rfl, rfl⟩ | ⟨h11, _⟩
        · rw [List.nil_append] at evA
          obtain ⟨_, _, _, _, _, _, _, _, _, e0, e1, e2, e3, e4, rfl⟩ := evalExpr_tuple5_inv evA
          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e2
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e3
          obtain ⟨hEqR, rfl⟩ := evalExpr_var_eq (by simp; rfl) e4
          exact ⟨rfl, hflagLt, hv64, rPtr, hrRel, by simp [hEqR]⟩
        · exact False.elim (h11 (by simp))

/-- Helper inverting the `read_addr32` failure tuple `(0, [0; 8], s)`. -/
private theorem evalExpr_failAddr32_inv {world : World F} {locals : Environment F Nat}
    {sPtr : SourceValue F} {h h' : Heap F} {r : SourceValue F}
    (hs : locals.find? (·.1 == "s") = some ("s", sPtr))
    (ev : EvalExpr world [] locals
      (.tuple [.literal ((0 : Nat) : F),
        .array [.literal ((0 : Nat) : F), .literal ((0 : Nat) : F), .literal ((0 : Nat) : F),
          .literal ((0 : Nat) : F), .literal ((0 : Nat) : F), .literal ((0 : Nat) : F),
          .literal ((0 : Nat) : F), .literal ((0 : Nat) : F)], .var "s"]) h r h') :
    h' = h ∧ r = .tuple [.field (0 : F), .tuple (List.replicate 8 (.field (0 : F))), sPtr] := by
  obtain ⟨_, _, _, _, _, e0, eArr, eS, rfl⟩ := evalExpr_tuple3_inv ev
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ :=
    evalExpr_array8_inv eArr
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv a0; obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv a1
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv a2; obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv a3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv a4; obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv a5
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv a6; obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv a7
  obtain ⟨hEq, rfl⟩ := evalExpr_var_eq hs eS
  exact ⟨rfl, by simp [hEq]⟩

private theorem decodeAddr32_eq_none_of_lt {bs : List UInt8} (h : bs.length < 32) :
    decodeAddr32 bs = none := by
  unfold decodeAddr32
  split
  · simp at h; omega
  · rfl

/-- Reusable 4-byte word pop step for `popWord4E` (applied 8 times in `eval_read_addr32`),
returning an opaque post-step environment `env'` so 8 chained steps elaborate in O(1) heartbeats. -/
private theorem evalExpr_popWord4E_step {world : World F} (base : CodecPrimBaseContracts world)
    {locals : Environment F Nat} {bs : List UInt8} {curPtr sPtr : SourceValue F}
    {curVar wVar restVar : String} {contE : Expr} {h h' : Heap F} {r : SourceValue F}
    (hok : PopVarsOk ["_b0", "_b1", "_b2", "_b3"] restVar)
    (hwNeR : wVar ≠ restVar)
    (hcur : locals.find? (·.1 == curVar) = some (curVar, curPtr))
    (hs : locals.find? (·.1 == "s") = some ("s", sPtr))
    (hbs : ByteStreamRel h bs curPtr)
    (ev : EvalExpr world [] locals
      (elabBody (popWord4E byteTyF (vE curVar) wVar restVar
        (.tuple [litE 0, .array [litE 0, litE 0, litE 0, litE 0, litE 0, litE 0, litE 0, litE 0], vE "s"])
        contE)) h r h') :
    (bs.length < 4 ∧ h' = h ∧
      r = .tuple [.field (0 : F), .tuple (List.replicate 8 (.field (0 : F))), sPtr]) ∨
    (∃ (b0 b1 b2 b3 : UInt8) (tl : List UInt8) (restPtr : SourceValue F) (env' : Environment F Nat),
      bs = b0 :: b1 :: b2 :: b3 :: tl ∧ ByteStreamRel h tl restPtr ∧
      EvalExpr world [] env' (elabBody contE) h r h' ∧
      env'.find? (·.1 == wVar) = some (wVar, .field (packU32LE b0 b1 b2 b3 : F)) ∧
      env'.find? (·.1 == restVar) = some (restVar, restPtr) ∧
      (∀ target v, wVar ≠ target → restVar ≠ target →
        target ∉ ["_b0", "_b1", "_b2", "_b3", "_b0_r", "_b1_r", "_b2_r", "_b3_r"] →
        locals.find? (·.1 == target) = some (target, v) →
        env'.find? (·.1 == target) = some (target, v))) := by
  simp only [popWord4E] at ev
  rcases evalExpr_popBytesE_inv ["_b0", "_b1", "_b2", "_b3"] (by simp) hok hcur hbs ev with
    ⟨hlen, pfx, hpfx, evFail⟩ | ⟨pop, tl, restPtr, pfx, hlen, rfl, htl, evLet, hrest, hbytes, hpfx⟩
  · have hs' : (pfx ++ locals).find? (·.1 == "s") = some ("s", sPtr) := by
      rw [find?_append_not_mem (fun p hp => by
        rcases hpfx p hp with hm | ⟨b, hb, heq⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with hEq | hEq | hEq | hEq <;> (rw [hEq]; decide)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl | rfl <;> (rw [heq]; decide))]
      exact hs
    simp only [litE, vE, Aiur.Generic.Expr.map, List.map] at evFail
    obtain ⟨rfl, rfl⟩ := evalExpr_failAddr32_inv hs' evFail
    exact .inl ⟨hlen, rfl, rfl⟩
  · rcases pop with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at hlen
    simp only [letE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at evLet
    obtain ⟨vw, _, evPack, evCont⟩ := evalExpr_let_bind_inv evLet
    obtain ⟨rfl, rfl⟩ := evalExpr_pack4F_u8 base
      (hbytes 0 (by simp)) (hbytes 1 (by simp)) (hbytes 2 (by simp)) (hbytes 3 (by simp)) evPack
    refine .inr ⟨b0, b1, b2, b3, tl, restPtr,
      (wVar, .field (packU32LE b0 b1 b2 b3 : F)) :: (pfx ++ locals),
      rfl, htl, evCont, by simp, ?_, ?_⟩
    · simp only [List.find?_cons, beq_false_of_ne hwNeR]; exact hrest
    · intro target v hw hr hnt hfind
      simp only [List.find?_cons, beq_false_of_ne hw]
      rw [find?_append_not_mem (fun p hp => by
        rcases hpfx p hp with heq | hm | ⟨b, hb, heq⟩
        · exact heq ▸ hr
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          intro hT; rw [hT] at hm; apply hnt
          rcases hm with hEq | hEq | hEq | hEq <;> (rw [hEq]; simp)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          intro hT; rw [hT] at heq; apply hnt
          rcases hb with rfl | rfl | rfl | rfl <;> (rw [heq]; simp))]
      exact hfind

/-- **Certified soundness of `IxCodec::read_addr32`**: 1-row 32-byte unrolled unpack directly
from `Bytes::Stream` into `(ok, [w0..w7], rest)` with zero heap mutation. -/
theorem eval_read_addr32 {world : World F} (w : CodecPrimWorld world)
    {bs : List UInt8} {sPtr r : SourceValue F} {h h' : Heap F}
    (hbs : ByteStreamRel h bs sPtr)
    (ev : EvalFn world "IxCodec::read_addr32" [sPtr] h r h') :
    h' = h ∧
    match decodeAddr32 bs with
    | some (ws, restBs) =>
      ws.length = 8 ∧ (∀ x ∈ ws, x < 4294967296) ∧
      ∃ restPtr, ByteStreamRel h restBs restPtr ∧
        r = .tuple [.field (1 : F), .tuple (ws.map fun x => .field (x : F)), restPtr]
    | none =>
      r = .tuple [.field (0 : F), .tuple (List.replicate 8 (.field (0 : F))), sPtr] := by
  have hfn := codecWorld_hasFn w "IxCodec::read_addr32" ["s"]
    (codecReadAddr32Body byteTyF) (by simp [expectedCodecPrimFnsNat])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_elabBody rfl) ev
  simp only [codecReadAddr32Body] at body
  have hs0 : ([("s", sPtr)] : Environment F Nat).find? (·.1 == "s") = some ("s", sPtr) := by simp
  -- Unpack 8 consecutive 4-byte words with opaque post-step environments
  rcases evalExpr_popWord4E_step w.base (by decide) (by decide) hs0 hs0 hbs body with
    ⟨hlen, rfl, rfl⟩ | ⟨a0, a1, a2, a3, t1, p1, e1, rfl, ht1, ev1, hw0_1, hr1, hp1⟩
  · rw [decodeAddr32_eq_none_of_lt (by omega)]; exact ⟨rfl, rfl⟩
  have hs1 := hp1 "s" sPtr (by decide) (by decide) (by decide) hs0
  rcases evalExpr_popWord4E_step w.base (by decide) (by decide) hr1 hs1 ht1 ev1 with
    ⟨hlen, rfl, rfl⟩ | ⟨a4, a5, a6, a7, t2, p2, e2, rfl, ht2, ev2, hw1_2, hr2, hp2⟩
  · rw [decodeAddr32_eq_none_of_lt (by simp; omega)]; exact ⟨rfl, rfl⟩
  have hw0_2 := hp2 "_w0" _ (by decide) (by decide) (by decide) hw0_1
  have hs2 := hp2 "s" sPtr (by decide) (by decide) (by decide) hs1
  rcases evalExpr_popWord4E_step w.base (by decide) (by decide) hr2 hs2 ht2 ev2 with
    ⟨hlen, rfl, rfl⟩ | ⟨a8, a9, a10, a11, t3, p3, e3, rfl, ht3, ev3, hw2_3, hr3, hp3⟩
  · rw [decodeAddr32_eq_none_of_lt (by simp; omega)]; exact ⟨rfl, rfl⟩
  have hw1_3 := hp3 "_w1" _ (by decide) (by decide) (by decide) hw1_2
  have hw0_3 := hp3 "_w0" _ (by decide) (by decide) (by decide) hw0_2
  have hs3 := hp3 "s" sPtr (by decide) (by decide) (by decide) hs2
  rcases evalExpr_popWord4E_step w.base (by decide) (by decide) hr3 hs3 ht3 ev3 with
    ⟨hlen, rfl, rfl⟩ | ⟨a12, a13, a14, a15, t4, p4, e4, rfl, ht4, ev4, hw3_4, hr4, hp4⟩
  · rw [decodeAddr32_eq_none_of_lt (by simp; omega)]; exact ⟨rfl, rfl⟩
  have hw2_4 := hp4 "_w2" _ (by decide) (by decide) (by decide) hw2_3
  have hw1_4 := hp4 "_w1" _ (by decide) (by decide) (by decide) hw1_3
  have hw0_4 := hp4 "_w0" _ (by decide) (by decide) (by decide) hw0_3
  have hs4 := hp4 "s" sPtr (by decide) (by decide) (by decide) hs3
  rcases evalExpr_popWord4E_step w.base (by decide) (by decide) hr4 hs4 ht4 ev4 with
    ⟨hlen, rfl, rfl⟩ | ⟨a16, a17, a18, a19, t5, p5, e5, rfl, ht5, ev5, hw4_5, hr5, hp5⟩
  · rw [decodeAddr32_eq_none_of_lt (by simp; omega)]; exact ⟨rfl, rfl⟩
  have hw3_5 := hp5 "_w3" _ (by decide) (by decide) (by decide) hw3_4
  have hw2_5 := hp5 "_w2" _ (by decide) (by decide) (by decide) hw2_4
  have hw1_5 := hp5 "_w1" _ (by decide) (by decide) (by decide) hw1_4
  have hw0_5 := hp5 "_w0" _ (by decide) (by decide) (by decide) hw0_4
  have hs5 := hp5 "s" sPtr (by decide) (by decide) (by decide) hs4
  rcases evalExpr_popWord4E_step w.base (by decide) (by decide) hr5 hs5 ht5 ev5 with
    ⟨hlen, rfl, rfl⟩ | ⟨a20, a21, a22, a23, t6, p6, e6, rfl, ht6, ev6, hw5_6, hr6, hp6⟩
  · rw [decodeAddr32_eq_none_of_lt (by simp; omega)]; exact ⟨rfl, rfl⟩
  have hw4_6 := hp6 "_w4" _ (by decide) (by decide) (by decide) hw4_5
  have hw3_6 := hp6 "_w3" _ (by decide) (by decide) (by decide) hw3_5
  have hw2_6 := hp6 "_w2" _ (by decide) (by decide) (by decide) hw2_5
  have hw1_6 := hp6 "_w1" _ (by decide) (by decide) (by decide) hw1_5
  have hw0_6 := hp6 "_w0" _ (by decide) (by decide) (by decide) hw0_5
  have hs6 := hp6 "s" sPtr (by decide) (by decide) (by decide) hs5
  rcases evalExpr_popWord4E_step w.base (by decide) (by decide) hr6 hs6 ht6 ev6 with
    ⟨hlen, rfl, rfl⟩ | ⟨a24, a25, a26, a27, t7, p7, e7, rfl, ht7, ev7, hw6_7, hr7, hp7⟩
  · rw [decodeAddr32_eq_none_of_lt (by simp; omega)]; exact ⟨rfl, rfl⟩
  have hw5_7 := hp7 "_w5" _ (by decide) (by decide) (by decide) hw5_6
  have hw4_7 := hp7 "_w4" _ (by decide) (by decide) (by decide) hw4_6
  have hw3_7 := hp7 "_w3" _ (by decide) (by decide) (by decide) hw3_6
  have hw2_7 := hp7 "_w2" _ (by decide) (by decide) (by decide) hw2_6
  have hw1_7 := hp7 "_w1" _ (by decide) (by decide) (by decide) hw1_6
  have hw0_7 := hp7 "_w0" _ (by decide) (by decide) (by decide) hw0_6
  have hs7 := hp7 "s" sPtr (by decide) (by decide) (by decide) hs6
  rcases evalExpr_popWord4E_step w.base (by decide) (by decide) hr7 hs7 ht7 ev7 with
    ⟨hlen, rfl, rfl⟩ | ⟨a28, a29, a30, a31, t8, p8, e8, rfl, ht8, ev8, hw7, hr8, hp8⟩
  · rw [decodeAddr32_eq_none_of_lt (by simp; omega)]; exact ⟨rfl, rfl⟩
  have hw6 := hp8 "_w6" _ (by decide) (by decide) (by decide) hw6_7
  have hw5 := hp8 "_w5" _ (by decide) (by decide) (by decide) hw5_7
  have hw4 := hp8 "_w4" _ (by decide) (by decide) (by decide) hw4_7
  have hw3 := hp8 "_w3" _ (by decide) (by decide) (by decide) hw3_7
  have hw2 := hp8 "_w2" _ (by decide) (by decide) (by decide) hw2_7
  have hw1 := hp8 "_w1" _ (by decide) (by decide) (by decide) hw1_7
  have hw0 := hp8 "_w0" _ (by decide) (by decide) (by decide) hw0_7
  simp only [litE, vE, Aiur.Generic.Expr.map, List.map] at ev8
  obtain ⟨_, _, _, _, _, e1, eArr, eRest, rfl⟩ := evalExpr_tuple3_inv ev8
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ew0, ew1, ew2, ew3, ew4, ew5, ew6, ew7, rfl⟩ :=
    evalExpr_array8_inv eArr
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hw0 ew0; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hw1 ew1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hw2 ew2; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hw3 ew3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hw4 ew4; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hw5 ew5
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hw6 ew6; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hw7 ew7
  obtain ⟨hEqR, rfl⟩ := evalExpr_var_eq hr8 eRest
  simp only [decodeAddr32]
  refine ⟨trivial, rfl, ?_, p8, ht8, by simp [hEqR]⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact packU32LE_lt _ _ _ _

/-! ### Depth-Indexed `EvalExprN` Helpers & Soundness for `skip_bytes_n` / `read_bytes_slice` -/

private theorem evalExprN_var_eq {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {nm : String} {v r : SourceValue F} {h h' : Heap F}
    (hl : locals.find? (·.1 == nm) = some (nm, v))
    (ev : EvalExprN world d types locals (.var nm) h r h') :
    r = v ∧ h' = h := by
  obtain ⟨hfind, rfl⟩ := evalExprN_var_inv ev
  rw [hl, Option.some.injEq, Prod.mk.injEq] at hfind
  exact ⟨hfind.2.symm, rfl⟩

private theorem evalExprN_match_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {e : Aiur.Generic.Expr F}
    {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.matchValue e arms) h r h') :
    ∃ v hm bs body,
      EvalExprN world d types locals e h v hm ∧
      SourceSemantics.selectArm world types hm v arms = .ok (some (bs, body)) ∧
      EvalExprN world d types (bs ++ locals) body hm r h' := by
  cases ev with
  | matchValue hv hs hb => exact ⟨_, _, _, _, hv, hs, hb⟩

private theorem evalExprN_tuple2_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {e0 e1 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.tuple [e0, e1]) h r h') :
    ∃ v0 v1 hm,
      EvalExprN world d types locals e0 h v0 hm ∧
      EvalExprN world d types locals e1 hm v1 h' ∧
      r = .tuple [v0, v1] := by
  cases ev with
  | tuple ha =>
    cases ha with | cons a0 t1 =>
    cases t1 with | cons a1 t2 =>
    cases t2
    exact ⟨_, _, _, a0, a1, rfl⟩

private theorem evalExprN_tuple3_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {e0 e1 e2 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.tuple [e0, e1, e2]) h r h') :
    ∃ v0 v1 v2 h1 h2,
      EvalExprN world d types locals e0 h v0 h1 ∧
      EvalExprN world d types locals e1 h1 v1 h2 ∧
      EvalExprN world d types locals e2 h2 v2 h' ∧
      r = .tuple [v0, v1, v2] := by
  cases ev with
  | tuple ha =>
    cases ha with | cons a0 t1 =>
    cases t1 with | cons a1 t2 =>
    cases t2 with | cons a2 t3 =>
    cases t3
    exact ⟨_, _, _, _, _, a0, a1, a2, rfl⟩

private theorem evalExprN_let_tuple2_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {x0 x1 : String} {e b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.letValue (.tuple [.bind x0, .bind x1]) e b) h r h') :
    ∃ v0 v1 hm,
      EvalExprN world d types locals e h (.tuple [v0, v1]) hm ∧
      EvalExprN world d types ((x0, v0) :: (x1, v1) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm; exact ⟨v0, v1, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExprN_let_tuple3_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {x0 x1 x2 : String} {e b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.letValue (.tuple [.bind x0, .bind x1, .bind x2]) e b) h r h') :
    ∃ v0 v1 v2 hm,
      EvalExprN world d types locals e h (.tuple [v0, v1, v2]) hm ∧
      EvalExprN world d types ((x0, v0) :: (x1, v1) :: (x2, v2) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm; exact ⟨v0, v1, v2, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExprN_call2_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {f : String} {e0 e1 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call f (some []) [e0, e1]) h r h') :
    ∃ d' v0 v1 h1 hm, d' < d ∧
      EvalExprN world d [] locals e0 h v0 h1 ∧
      EvalExprN world d [] locals e1 h1 v1 hm ∧
      EvalFnN world d' f [v0, v1] hm r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hfn⟩ := evalExprN_call_inv ev
  cases hargs with | cons a0 t1 =>
  cases t1 with | cons a1 t2 =>
  cases t2
  exact ⟨d', _, _, _, _, hlt, a0, a1, hfn⟩

private theorem evalExprN_listNilE_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (elabBody (listNilE byteTyF)) h r h') :
    r = .ptr (.enum byteStreamEnum) h.length ∧
    h' = h ++ [.construct byteStreamEnum "Nil" []] := by
  simp only [listNilE, Aiur.Generic.Expr.map, List.map] at ev
  obtain ⟨v, hm, evc, rfl, rfl⟩ := evalExprN_store_inv ev
  cases evc with
  | construct hargs =>
    cases hargs
    have hinst := Blake3Spec.byteStreamEnum_inst
    exact ⟨by simp only [Value.type]; rw [hinst], by rw [hinst]⟩

private theorem evalExprN_listConsE_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {hd tl : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals
      (.store (.construct "Lists::Node" (some [.field]) "Cons" [hd, tl])) h r h') :
    ∃ vhd vtl h1 hm,
      EvalExprN world d [] locals hd h vhd h1 ∧
      EvalExprN world d [] locals tl h1 vtl hm ∧
      r = .ptr (.enum byteStreamEnum) hm.length ∧
      h' = hm ++ [.construct byteStreamEnum "Cons" [vhd, vtl]] := by
  obtain ⟨v, hm, evc, rfl, rfl⟩ := evalExprN_store_inv ev
  cases evc with
  | construct hargs =>
    cases hargs with | cons a0 t1 =>
    cases t1 with | cons a1 t2 =>
    cases t2
    have hinst := Blake3Spec.byteStreamEnum_inst
    exact ⟨_, _, _, _, a0, a1, by simp only [Value.type]; rw [hinst], by rw [hinst]⟩

private theorem evalExprN_consVarsE_sound {world : World F} {d : Nat} {locals : Environment F Nat} :
    ∀ (vars : List String) (bs : List UInt8) (tailE : Expr) (tailBs : List UInt8)
      (h h' : Heap F) (r : SourceValue F) (hlen : vars.length = bs.length),
      (∀ i (hi : i < vars.length),
        locals.find? (·.1 == vars[i]) = some (vars[i], .field ((bs[i]'(by omega)).toNat : F))) →
      (∀ r1 h2, EvalExprN world d [] locals (elabBody tailE) h r1 h2 →
        Heap.Extends h h2 ∧ ByteStreamRel h2 tailBs r1) →
      EvalExprN world d [] locals (elabBody (consVarsE byteTyF vars tailE)) h r h' →
      Heap.Extends h h' ∧ ByteStreamRel h' (bs ++ tailBs) r
  | [], [], tailE, tailBs, h, h', r, _, _, htail, ev => by
    simp only [consVarsE, List.nil_append] at ev ⊢
    exact htail r h' ev
  | v :: vs, b :: bs', tailE, tailBs, h, h', r, hlen, hlook, htail, ev => by
    simp only [consVarsE, listConsE, vE, Aiur.Generic.Expr.map, List.map] at ev
    obtain ⟨vhd, vtl, h1, hm, evV, evTl, rfl, rfl⟩ := evalExprN_listConsE_inv ev
    have h0 := hlook 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    obtain ⟨rfl, hH1⟩ := evalExprN_var_eq h0 evV
    subst h1
    have hlook' : ∀ i (hi : i < vs.length),
        locals.find? (·.1 == vs[i]) = some (vs[i], .field ((bs'[i]'(by simp at hlen; omega)).toNat : F)) := by
      intro i hi
      have hi' := hlook (i + 1) (by simp only [List.length_cons]; omega)
      simp only [List.getElem_cons_succ] at hi'
      exact hi'
    obtain ⟨extTl, hRelTl⟩ := evalExprN_consVarsE_sound vs bs' tailE tailBs h hm vtl
      (by simp at hlen; omega) hlook' htail evTl
    exact ⟨extTl.trans (Heap.Extends.snoc hm _),
      by simpa [List.cons_append, bv] using ByteStreamRel.allocCons (b := b) hRelTl⟩

private theorem evalExprN_popOne_var_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {bs : List UInt8} {ptr : SourceValue F} {varName bVar rVar : String}
    {failE contE : Expr} {h h' : Heap F} {r : SourceValue F}
    (hl : locals.find? (·.1 == varName) = some (varName, ptr))
    (hbs : ByteStreamRel h bs ptr)
    (ev : EvalExprN world d [] locals
      (elabBody (popOneE byteTyF (vE varName) bVar rVar failE contE)) h r h') :
    (bs = [] ∧ EvalExprN world d [] locals (elabBody failE) h r h') ∨
    (∃ (b : UInt8) (tl : List UInt8) (tailPtr : SourceValue F),
      bs = b :: tl ∧ ByteStreamRel h tl tailPtr ∧
      EvalExprN world d [] ((bVar, .field (b.toNat : F)) :: (rVar, tailPtr) :: locals)
        (elabBody contE) h r h') := by
  simp only [popOneE, matchE, listNilP, listConsP, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
  obtain ⟨v, _, _, _, evLoad, hsel, evBody⟩ := evalExprN_match_inv ev
  obtain ⟨ptr', evVar, hload⟩ := evalExprN_load_inv evLoad
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq hl evVar
  cases hbs with
  | @nil addr hcell =>
    obtain rfl := Except.ok.inj ((Blake3Spec.load_cell hcell).symm.trans hload)
    rcases selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨hno, _⟩
    · simp [World.matchPattern, matchPatternWith, byteStreamEnum_ctor,
        matchListWith, bind, Except.bind, pure, Except.pure] at hm
      subst hm; exact .inl ⟨rfl, by simpa using evBody⟩
    · simp [World.matchPattern, matchPatternWith, byteStreamEnum_ctor,
        matchListWith, bind, Except.bind, pure, Except.pure] at hno
  | @cons b tl addr vhd tailPtr hcell hhd htl =>
    have hhdEq : vhd = .field (b.toNat : F) := hhd
    subst hhdEq
    obtain rfl := Except.ok.inj ((Blake3Spec.load_cell hcell).symm.trans hload)
    rcases selectArm_cons_inv hsel with ⟨hm, _⟩ | ⟨_, hsel2⟩
    · simp [World.matchPattern, matchPatternWith, byteStreamEnum_ctor] at hm
    · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
      · simp [World.matchPattern, matchPatternWith, byteStreamEnum_ctor,
          matchListWith, bind, Except.bind, pure, Except.pure] at hm2
        subst hm2; exact .inr ⟨b, tl, tailPtr, rfl, htl, by simpa using evBody⟩
      · simp [World.matchPattern, matchPatternWith, byteStreamEnum_ctor,
          matchListWith, bind, Except.bind, pure, Except.pure] at hno2

private theorem evalExprN_popBytesE_inv {world : World F} {d : Nat} :
    ∀ (bVars : List String), bVars ≠ [] →
      ∀ {locals : Environment F Nat} {bs : List UInt8} {ptr : SourceValue F}
        {curVar restVar : String} {failE contE : Expr} {h h' : Heap F} {r : SourceValue F},
        PopVarsOk bVars restVar →
        locals.find? (·.1 == curVar) = some (curVar, ptr) →
        ByteStreamRel h bs ptr →
        EvalExprN world d [] locals
          (elabBody (popBytesE byteTyF failE bVars (vE curVar) restVar contE)) h r h' →
        (bs.length < bVars.length ∧
          ∃ pfx : Environment F Nat,
            (∀ p ∈ pfx, p.1 ∈ bVars ∨ ∃ b ∈ bVars, p.1 = b ++ "_r") ∧
            EvalExprN world d [] (pfx ++ locals) (elabBody failE) h r h') ∨
        (∃ (popped tl : List UInt8) (restPtr : SourceValue F) (pfx : Environment F Nat)
          (hlen : popped.length = bVars.length),
          bs = popped ++ tl ∧ ByteStreamRel h tl restPtr ∧
          EvalExprN world d [] (pfx ++ locals) (elabBody contE) h r h' ∧
          (pfx ++ locals).find? (·.1 == restVar) = some (restVar, restPtr) ∧
          (∀ i (hi : i < bVars.length),
            (pfx ++ locals).find? (·.1 == bVars[i]) =
              some (bVars[i], .field ((popped[i]'(by omega)).toNat : F))) ∧
          (∀ p ∈ pfx, p.1 = restVar ∨ p.1 ∈ bVars ∨ ∃ b ∈ bVars, p.1 = b ++ "_r"))
  | [], hne, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => False.elim (hne rfl)
  | [b0], _, locals, bs, ptr, curVar, restVar, failE, contE, h, h', r, hok, hcur, hbs, ev => by
    simp only [popBytesE] at ev
    rcases evalExprN_popOne_var_inv hcur hbs ev with ⟨rfl, evFail⟩ | ⟨u0, tl, restPtr, rfl, htl, evCont⟩
    · exact .inl ⟨by simp, [], by simp, by simpa using evFail⟩
    · refine .inr ⟨[u0], tl, restPtr, [(b0, .field (u0.toNat : F)), (restVar, restPtr)],
        rfl, rfl, htl, by simpa using evCont, ?_, ?_, ?_⟩
      · have hne' : b0 ≠ restVar := fun heq => hok.2.1 (heq ▸ List.mem_cons_self)
        simp [beq_false_of_ne hne']
      · intro i hi; have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simp
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact .inr (.inl List.mem_cons_self)
        · exact .inl rfl
  | b0 :: b1 :: more, _, locals, bs, ptr, curVar, restVar, failE, contE, h, h', r, hok, hcur, hbs, ev => by
    simp only [popBytesE] at ev
    rcases evalExprN_popOne_var_inv hcur hbs ev with ⟨rfl, evFail⟩ | ⟨u0, tl1, ptr1, rfl, htl1, evNext⟩
    · exact .inl ⟨by simp, [], by simp, by simpa using evFail⟩
    · let stepPfx : Environment F Nat := [(b0, .field (u0.toNat : F)), (b0 ++ "_r", ptr1)]
      have hokSub : PopVarsOk (b1 :: more) restVar := by
        obtain ⟨hnd, hnr, hxr, hrr⟩ := hok
        refine ⟨(List.nodup_cons.mp hnd).2, fun hm => hnr (List.mem_cons_of_mem _ hm), ?_, ?_⟩
        · intro x hx y hy; exact hxr x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
        · intro y hy; exact hrr y (List.mem_cons_of_mem _ hy)
      have hneB0R : b0 ≠ b0 ++ "_r" := hok.2.2.1 b0 List.mem_cons_self b0 List.mem_cons_self
      have hcur1 : (stepPfx ++ locals).find? (·.1 == b0 ++ "_r") = some (b0 ++ "_r", ptr1) := by
        simp [stepPfx, beq_false_of_ne hneB0R]
      rcases evalExprN_popBytesE_inv (b1 :: more) (by simp) hokSub hcur1 htl1 (by simpa [stepPfx] using evNext) with
        ⟨hlen, pfx2, hpfx2, evFail2⟩ | ⟨pop2, tl2, restPtr, pfx2, hlen2, htlEq, htl2, evCont2, hrest2, hbytes2, hpfx2⟩
      · refine .inl ⟨by simp at hlen ⊢; omega, pfx2 ++ stepPfx, ?_, by simpa [List.append_assoc] using evFail2⟩
        intro p hp
        rcases List.mem_append.mp hp with hp2 | hps
        · rcases hpfx2 p hp2 with hm | ⟨b, hb, heq⟩
          · exact .inl (List.mem_cons_of_mem _ hm)
          · exact .inr ⟨b, List.mem_cons_of_mem _ hb, heq⟩
        · simp only [stepPfx, List.mem_cons, List.not_mem_nil, or_false] at hps
          rcases hps with rfl | rfl
          · exact .inl List.mem_cons_self
          · exact .inr ⟨b0, List.mem_cons_self, rfl⟩
      · refine .inr ⟨u0 :: pop2, tl2, restPtr, pfx2 ++ stepPfx,
          by simp [hlen2], by simp [htlEq], htl2,
          by simpa [List.append_assoc] using evCont2,
          by simpa [List.append_assoc] using hrest2, ?_, ?_⟩
        · intro i hi
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero]
            have hnot2 : ∀ p ∈ pfx2, p.1 ≠ b0 := by
              intro p hp
              rcases hpfx2 p hp with hr | hm | ⟨y, hy, heq⟩
              · rw [hr]; intro hEq; exact hok.2.1 (hEq ▸ List.mem_cons_self)
              · intro hEq; subst hEq; exact (List.nodup_cons.mp hok.1).1 hm
              · rw [heq]; exact Ne.symm (hok.2.2.1 b0 List.mem_cons_self y (List.mem_cons_of_mem _ hy))
            rw [List.append_assoc, find?_append_not_mem hnot2]
            simp [stepPfx]
          | succ j =>
            simp only [List.getElem_cons_succ]
            simpa [List.append_assoc] using hbytes2 j (by simp only [List.length_cons] at hi ⊢; omega)
        · intro p hp
          rcases List.mem_append.mp hp with hp2 | hps
          · rcases hpfx2 p hp2 with hr | hm | ⟨b, hb, heq⟩
            · exact .inl hr
            · exact .inr (.inl (List.mem_cons_of_mem _ hm))
            · exact .inr (.inr ⟨b, List.mem_cons_of_mem _ hb, heq⟩)
          · simp only [stepPfx, List.mem_cons, List.not_mem_nil, or_false] at hps
            rcases hps with rfl | rfl
            · exact .inr (.inl List.mem_cons_self)
            · exact .inr (.inr ⟨b0, List.mem_cons_self, rfl⟩)

/-- Shared arm soundness for `skip_bytes_n` when `n = bVars.length ∈ {1..7}`. -/
private theorem evalExprN_skipArm_sound {world : World F} {d : Nat}
    {bVars : List String} (hne : bVars ≠ []) (hok : PopVarsOk bVars "rest")
    (hnoS : "s" ∉ bVars ∧ ∀ b ∈ bVars, "s" ≠ b ++ "_r")
    {bs : List UInt8} {sPtr r : SourceValue F} {h h' : Heap F}
    (hbs : ByteStreamRel h bs sPtr)
    (ev : EvalExprN world d [] [("n", .field (bVars.length : F)), ("s", sPtr)]
      (elabBody (popBytesE byteTyF (.tuple [litE 0, vE "s"]) bVars (vE "s") "rest"
        (.tuple [litE 1, vE "rest"]))) h r h') :
    h' = h ∧
    match skipBytesN bVars.length bs with
    | some restBs => ∃ restPtr, ByteStreamRel h restBs restPtr ∧ r = .tuple [.field (1 : F), restPtr]
    | none => r = .tuple [.field (0 : F), sPtr] := by
  rcases evalExprN_popBytesE_inv bVars hne hok (by simp) hbs ev with
    ⟨hlen, pfx, hpfx, evFail⟩ | ⟨pop, tl, restPtr, pfx, hlen, rfl, htl, evCont, hrest, _, _⟩
  · have hs : (pfx ++ [("n", .field (bVars.length : F)), ("s", sPtr)]).find? (·.1 == "s") = some ("s", sPtr) := by
      rw [find?_append_not_mem (fun p hp => by
        rcases hpfx p hp with hm | ⟨b, hb, heq⟩
        · intro hEq; rw [hEq] at hm; exact hnoS.1 hm
        · rw [heq]; exact Ne.symm (hnoS.2 b hb))]
      simp
    simp only [litE, vE, Aiur.Generic.Expr.map, List.map] at evFail
    obtain ⟨_, _, _, e0, eS, rfl⟩ := evalExprN_tuple2_inv evFail
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e0
    obtain ⟨hEqS, rfl⟩ := evalExprN_var_eq hs eS
    simp [skipBytesN, show ¬(bVars.length ≤ bs.length) by omega, hEqS]
  · simp only [litE, vE, Aiur.Generic.Expr.map, List.map] at evCont
    obtain ⟨_, _, _, e1, eR, rfl⟩ := evalExprN_tuple2_inv evCont
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e1
    obtain ⟨hEqR, rfl⟩ := evalExprN_var_eq hrest eR
    have hle : bVars.length ≤ (pop ++ tl).length := by simp [hlen]
    have hdrop : (pop ++ tl).drop bVars.length = tl := by rw [← hlen, List.drop_left]
    simp only [skipBytesN, hle, ↓reduceIte, hdrop]
    exact ⟨trivial, restPtr, htl, by simp [hEqR]⟩

/-- Depth-indexed soundness of `IxCodec::skip_bytes_n`. -/
private theorem eval_skip_bytes_n_N (fc : FieldCompatible F) {world : World F} (w : CodecPrimWorld world) :
    ∀ (d : Nat) {n : Nat} (_ : n < natLimit) {bs : List UInt8} {sPtr r : SourceValue F} {h h' : Heap F},
      ByteStreamRel h bs sPtr →
      EvalFnN world d "IxCodec::skip_bytes_n" [.field (n : F), sPtr] h r h' →
      h' = h ∧
      match skipBytesN n bs with
      | some restBs => ∃ restPtr, ByteStreamRel h restBs restPtr ∧ r = .tuple [.field (1 : F), restPtr]
      | none => r = .tuple [.field (0 : F), sPtr] := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro n hn bs sPtr r h h' hbs ev
    have hfn := codecWorld_hasFn w "IxCodec::skip_bytes_n" ["n", "s"]
      (codecSkipBytesNBody codecQual byteTyF) (by simp [expectedCodecPrimFnsNat])
    obtain ⟨_, body⟩ := evalFnN_plain_inv hfn (isPlainExpr_elabBody rfl) ev
    simp only [codecSkipBytesNBody, matchE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
      List.map] at body
    obtain ⟨vn, _, _, _, evN, hsel, evArm⟩ := evalExprN_match_inv body
    simp only [vE, Aiur.Generic.Expr.map] at evN
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evN
    rcases selectArm_lit_step hsel with ⟨hn0, rfl, rfl⟩ | ⟨hne0, hsel1⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn0; subst this
      rw [List.nil_append] at evArm
      simp only [litE, vE, Aiur.Generic.Expr.map] at evArm
      obtain ⟨_, _, _, e1, eS, rfl⟩ := evalExprN_tuple2_inv evArm
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e1
      obtain ⟨hEqS, rfl⟩ := evalExprN_var_eq (by simp; rfl) eS
      simp only [skipBytesN, Nat.zero_le, ↓reduceIte, List.drop_zero]
      exact ⟨trivial, sPtr, hbs, by simp [hEqS]⟩
    rcases selectArm_lit_step hsel1 with ⟨hn1, rfl, rfl⟩ | ⟨hne1, hsel2⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn1; subst this
      rw [List.nil_append] at evArm
      exact evalExprN_skipArm_sound (bVars := ["b0"]) (by simp) (by decide) (by decide) hbs evArm
    rcases selectArm_lit_step hsel2 with ⟨hn2, rfl, rfl⟩ | ⟨hne2, hsel3⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn2; subst this
      rw [List.nil_append] at evArm
      exact evalExprN_skipArm_sound (bVars := ["b0", "b1"]) (by simp) (by decide) (by decide) hbs evArm
    rcases selectArm_lit_step hsel3 with ⟨hn3, rfl, rfl⟩ | ⟨hne3, hsel4⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn3; subst this
      rw [List.nil_append] at evArm
      exact evalExprN_skipArm_sound (bVars := ["b0", "b1", "b2"]) (by simp) (by decide) (by decide) hbs evArm
    rcases selectArm_lit_step hsel4 with ⟨hn4, rfl, rfl⟩ | ⟨hne4, hsel5⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn4; subst this
      rw [List.nil_append] at evArm
      exact evalExprN_skipArm_sound (bVars := ["b0", "b1", "b2", "b3"]) (by simp) (by decide) (by decide) hbs evArm
    rcases selectArm_lit_step hsel5 with ⟨hn5, rfl, rfl⟩ | ⟨hne5, hsel6⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn5; subst this
      rw [List.nil_append] at evArm
      exact evalExprN_skipArm_sound (bVars := ["b0", "b1", "b2", "b3", "b4"]) (by simp) (by decide) (by decide) hbs evArm
    rcases selectArm_lit_step hsel6 with ⟨hn6, rfl, rfl⟩ | ⟨hne6, hsel7⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn6; subst this
      rw [List.nil_append] at evArm
      exact evalExprN_skipArm_sound (bVars := ["b0", "b1", "b2", "b3", "b4", "b5"]) (by simp) (by decide) (by decide) hbs evArm
    rcases selectArm_lit_step hsel7 with ⟨hn7, rfl, rfl⟩ | ⟨hne7, hselW⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn7; subst this
      rw [List.nil_append] at evArm
      exact evalExprN_skipArm_sound (bVars := ["b0", "b1", "b2", "b3", "b4", "b5", "b6"]) (by simp) (by decide) (by decide) hbs evArm
    -- Wildcard: n ≥ 8
    obtain ⟨rfl, rfl⟩ := selectArm_wild_only hselW
    rw [List.nil_append] at evArm
    have hnGe8 : 8 ≤ n := by
      have : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 7 :=
        ⟨fun h => hne0 (by simp [h]), fun h => hne1 (by simp [h]), fun h => hne2 (by simp [h]),
         fun h => hne3 (by simp [h]), fun h => hne4 (by simp [h]), fun h => hne5 (by simp [h]),
         fun h => hne6 (by simp [h]), fun h => hne7 (by simp [h])⟩
      omega
    have hok8 : PopVarsOk ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] "r8" := by decide
    rcases evalExprN_popBytesE_inv ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (by simp)
      hok8 (by simp) hbs evArm with
      ⟨hlen, pfx, hpfx, evFail⟩ | ⟨pop, tl, r8Ptr, pfx, hlen, rfl, htl, evCont, hr8, _, hpfx⟩
    · have hs : (pfx ++ [("n", .field (n : F)), ("s", sPtr)]).find? (·.1 == "s") = some ("s", sPtr) := by
        rw [find?_append_not_mem (fun p hp => by
          rcases hpfx p hp with hm | ⟨b, hb, heq⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with hEq | hEq | hEq | hEq | hEq | hEq | hEq | hEq <;> (rw [hEq]; decide)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [heq]; decide))]
        simp
      simp only [litE, vE, Aiur.Generic.Expr.map, List.map] at evFail
      obtain ⟨_, _, _, e0, eS, rfl⟩ := evalExprN_tuple2_inv evFail
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e0
      obtain ⟨hEqS, rfl⟩ := evalExprN_var_eq hs eS
      simp [skipBytesN, show ¬(n ≤ bs.length) by simp at hlen; omega, hEqS]
    · have hnotNS : ∀ nm ∈ ["n", "s"], ∀ p ∈ pfx, p.1 ≠ nm := by
        intro nm hnm p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
        rcases hpfx p hp with hr | hm | ⟨b, hb, heq⟩
        · rcases hnm with rfl | rfl <;> (rw [hr]; decide)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hnm with rfl | rfl <;>
            rcases hm with hEq | hEq | hEq | hEq | hEq | hEq | hEq | hEq <;> (rw [hEq]; decide)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hnm with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [heq]; decide)
      have hN' : (pfx ++ [("n", .field (n : F)), ("s", sPtr)]).find? (·.1 == "n") = some ("n", .field (n : F)) := by
        rw [find?_append_not_mem (hnotNS "n" (by simp))]; simp
      have hS' : (pfx ++ [("n", .field (n : F)), ("s", sPtr)]).find? (·.1 == "s") = some ("s", sPtr) := by
        rw [find?_append_not_mem (hnotNS "s" (by simp))]; simp
      simp only [callE, subE, vE, litE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
        List.map] at evCont
      obtain ⟨vok, vrest, _, evRec, evOk⟩ := evalExprN_let_tuple2_inv evCont
      obtain ⟨d', vsub, vr8, _, _, hlt, eSub, eR8, calRec⟩ := evalExprN_call2_inv evRec
      obtain ⟨_, _, _, eNv, e8, opSub⟩ := evalExprN_binary_inv eSub
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq hN' eNv
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e8
      obtain rfl := binop_sub opSub
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq hr8 eR8
      have hsubEq : (n : F) - ((8 : Nat) : F) = ((n - 8 : Nat) : F) := by rw [Nat.cast_sub hnGe8]
      rw [hsubEq] at calRec
      obtain ⟨rfl, hih⟩ := ih d' hlt (n := n - 8) (by omega) htl calRec
      have hpop8 : pop.length = 8 := hlen
      have hleIff : n ≤ (pop ++ tl).length ↔ n - 8 ≤ tl.length := by simp [hpop8]; omega
      have hdropEq : (pop ++ tl).drop n = tl.drop (n - 8) := by
        rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hpop8]
      simp only [skipBytesN] at hih ⊢
      by_cases hle : n - 8 ≤ tl.length
      · simp only [hle, ↓reduceIte] at hih
        simp only [hleIff.mpr hle, ↓reduceIte, hdropEq]
        obtain ⟨restPtr, hrestRel, htEq⟩ := hih
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htEq
        obtain ⟨rfl, hRestEq⟩ := htEq; subst vrest
        obtain ⟨_, _, _, _, eOkV, hselOk, evA⟩ := evalExprN_match_inv evOk
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eOkV
        rcases selectArm_lit_step hselOk with ⟨_, rfl, rfl⟩ | ⟨h11, _⟩
        · rw [List.nil_append] at evA
          obtain ⟨_, _, _, e1, eR, rfl⟩ := evalExprN_tuple2_inv evA
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e1
          obtain ⟨hEqR, rfl⟩ := evalExprN_var_eq (by simp; rfl) eR
          exact ⟨rfl, restPtr, hrestRel, by simp [hEqR]⟩
        · exact False.elim (h11 (by simp))
      · simp only [hle, ↓reduceIte] at hih
        simp only [show ¬(n ≤ (pop ++ tl).length) from fun h => hle (hleIff.mp h), ↓reduceIte]
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hih
        obtain ⟨rfl, rfl⟩ := hih
        obtain ⟨_, _, _, _, eOkV, hselOk, evA⟩ := evalExprN_match_inv evOk
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eOkV
        rcases selectArm_lit_step hselOk with ⟨h01, _, _⟩ | ⟨_, hselOkW⟩
        · rw [Nat.cast_one] at h01; exact False.elim (zero_ne_one h01)
        · obtain ⟨rfl, rfl⟩ := selectArm_wild_only hselOkW
          rw [List.nil_append] at evA
          obtain ⟨_, _, _, e0, eS, rfl⟩ := evalExprN_tuple2_inv evA
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e0
          obtain ⟨hEqS, rfl⟩ := evalExprN_var_eq
            (find?_cons_of_ne (by simp) (find?_cons_of_ne (by simp) hS')) eS
          exact ⟨rfl, by simp [hEqS]⟩

/-- **Certified soundness of `IxCodec::skip_bytes_n`**: 8-byte unrolled zero-allocation skip. -/
theorem eval_skip_bytes_n (fc : FieldCompatible F) {world : World F} (w : CodecPrimWorld world)
    {n : Nat} (hn : n < natLimit) {bs : List UInt8} {sPtr r : SourceValue F} {h h' : Heap F}
    (hbs : ByteStreamRel h bs sPtr)
    (ev : EvalFn world "IxCodec::skip_bytes_n" [.field (n : F), sPtr] h r h') :
    h' = h ∧
    match skipBytesN n bs with
    | some restBs => ∃ restPtr, ByteStreamRel h restBs restPtr ∧ r = .tuple [.field (1 : F), restPtr]
    | none => r = .tuple [.field (0 : F), sPtr] := by
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  exact eval_skip_bytes_n_N fc w d hn hbs evN

/-- Shared arm soundness for `read_bytes_slice` when `n = bVars.length ∈ {1..7}`. -/
private theorem evalExprN_sliceArm_sound {world : World F} {d : Nat}
    {bVars : List String} (hne : bVars ≠ []) (hok : PopVarsOk bVars "rest")
    (hnoS : "s" ∉ bVars ∧ ∀ b ∈ bVars, "s" ≠ b ++ "_r")
    {bs : List UInt8} {sPtr r : SourceValue F} {h h' : Heap F}
    (hbs : ByteStreamRel h bs sPtr)
    (ev : EvalExprN world d [] [("n", .field (bVars.length : F)), ("s", sPtr)]
      (elabBody (popBytesE byteTyF (.tuple [litE 0, listNilE byteTyF, vE "s"]) bVars (vE "s") "rest"
        (.tuple [litE 1, consVarsE byteTyF bVars (listNilE byteTyF), vE "rest"]))) h r h') :
    Heap.Extends h h' ∧
    match takeBytesSlice bVars.length bs with
    | some (sliceBs, restBs) =>
      ∃ slicePtr restPtr, ByteStreamRel h' sliceBs slicePtr ∧ ByteStreamRel h' restBs restPtr ∧
        r = .tuple [.field (1 : F), slicePtr, restPtr]
    | none =>
      ∃ emptyPtr, ByteStreamRel h' [] emptyPtr ∧ r = .tuple [.field (0 : F), emptyPtr, sPtr] := by
  rcases evalExprN_popBytesE_inv bVars hne hok (by simp) hbs ev with
    ⟨hlen, pfx, hpfx, evFail⟩ | ⟨pop, tl, restPtr, pfx, hlen, rfl, htl, evCont, hrest, hbytes, _⟩
  · have hs : (pfx ++ [("n", .field (bVars.length : F)), ("s", sPtr)]).find? (·.1 == "s") = some ("s", sPtr) := by
      rw [find?_append_not_mem (fun p hp => by
        rcases hpfx p hp with hm | ⟨b, hb, heq⟩
        · intro hEq; rw [hEq] at hm; exact hnoS.1 hm
        · rw [heq]; exact Ne.symm (hnoS.2 b hb))]
      simp
    simp only [litE, vE, Aiur.Generic.Expr.map, List.map] at evFail
    obtain ⟨_, _, _, _, _, e0, eNil, eS, rfl⟩ := evalExprN_tuple3_inv evFail
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e0
    obtain ⟨rfl, rfl⟩ := evalExprN_listNilE_inv eNil
    obtain ⟨hEqS, rfl⟩ := evalExprN_var_eq hs eS
    simp only [takeBytesSlice, show ¬(bVars.length ≤ bs.length) by omega, ↓reduceIte]
    exact ⟨Heap.Extends.snoc _ _, _, ByteStreamRel.allocNil _, by simp [hEqS]⟩
  · simp only [litE, vE, Aiur.Generic.Expr.map, List.map] at evCont
    obtain ⟨_, slicePtr, _, _, _, e1, eCons, eR, rfl⟩ := evalExprN_tuple3_inv evCont
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e1
    obtain ⟨extC, hSlice⟩ := evalExprN_consVarsE_sound bVars pop (listNilE byteTyF) [] _ _ slicePtr
      hlen.symm hbytes
      (fun r1 h2 eNil => by
        obtain ⟨rfl, rfl⟩ := evalExprN_listNilE_inv eNil
        exact ⟨Heap.Extends.snoc _ _, ByteStreamRel.allocNil _⟩) eCons
    obtain ⟨hEqR, rfl⟩ := evalExprN_var_eq hrest eR
    have hle : bVars.length ≤ (pop ++ tl).length := by simp [hlen]
    have htake : (pop ++ tl).take bVars.length = pop := by rw [← hlen, List.take_left]
    have hdrop : (pop ++ tl).drop bVars.length = tl := by rw [← hlen, List.drop_left]
    simp only [takeBytesSlice, hle, ↓reduceIte, htake, hdrop]
    exact ⟨extC, slicePtr, restPtr, by simpa using hSlice, htl.mono extC, by simp [hEqR]⟩

/-- Depth-indexed soundness of `IxCodec::read_bytes_slice`. -/
private theorem eval_read_bytes_slice_N (fc : FieldCompatible F) {world : World F} (w : CodecPrimWorld world) :
    ∀ (d : Nat) {n : Nat} (_ : n < natLimit) {bs : List UInt8} {sPtr r : SourceValue F} {h h' : Heap F},
      ByteStreamRel h bs sPtr →
      EvalFnN world d "IxCodec::read_bytes_slice" [.field (n : F), sPtr] h r h' →
      Heap.Extends h h' ∧
      match takeBytesSlice n bs with
      | some (sliceBs, restBs) =>
        ∃ slicePtr restPtr, ByteStreamRel h' sliceBs slicePtr ∧ ByteStreamRel h' restBs restPtr ∧
          r = .tuple [.field (1 : F), slicePtr, restPtr]
      | none =>
        ∃ emptyPtr, ByteStreamRel h' [] emptyPtr ∧ r = .tuple [.field (0 : F), emptyPtr, sPtr] := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro n hn bs sPtr r h h' hbs ev
    have hfn := codecWorld_hasFn w "IxCodec::read_bytes_slice" ["n", "s"]
      (codecReadBytesSliceBody codecQual byteTyF) (by simp [expectedCodecPrimFnsNat])
    obtain ⟨_, body⟩ := evalFnN_plain_inv hfn (isPlainExpr_elabBody rfl) ev
    simp only [codecReadBytesSliceBody, matchE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
      List.map] at body
    obtain ⟨vn, _, _, _, evN, hsel, evArm⟩ := evalExprN_match_inv body
    simp only [vE, Aiur.Generic.Expr.map] at evN
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evN
    rcases selectArm_lit_step hsel with ⟨hn0, rfl, rfl⟩ | ⟨hne0, hsel1⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn0; subst this
      rw [List.nil_append] at evArm
      simp only [litE, vE, Aiur.Generic.Expr.map] at evArm
      obtain ⟨_, _, _, _, _, e1, eNil, eS, rfl⟩ := evalExprN_tuple3_inv evArm
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e1
      obtain ⟨rfl, rfl⟩ := evalExprN_listNilE_inv eNil
      obtain ⟨hEqS, rfl⟩ := evalExprN_var_eq (by simp; rfl) eS
      simp only [takeBytesSlice, Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero]
      exact ⟨Heap.Extends.snoc _ _, _, sPtr, ByteStreamRel.allocNil _, hbs.mono (Heap.Extends.snoc _ _), by simp [hEqS]⟩
    rcases selectArm_lit_step hsel1 with ⟨hn1, rfl, rfl⟩ | ⟨hne1, hsel2⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn1; subst this
      rw [List.nil_append] at evArm
      exact evalExprN_sliceArm_sound (bVars := ["b0"]) (by simp) (by decide) (by decide) hbs evArm
    rcases selectArm_lit_step hsel2 with ⟨hn2, rfl, rfl⟩ | ⟨hne2, hsel3⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn2; subst this
      rw [List.nil_append] at evArm
      exact evalExprN_sliceArm_sound (bVars := ["b0", "b1"]) (by simp) (by decide) (by decide) hbs evArm
    rcases selectArm_lit_step hsel3 with ⟨hn3, rfl, rfl⟩ | ⟨hne3, hsel4⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn3; subst this
      rw [List.nil_append] at evArm
      exact evalExprN_sliceArm_sound (bVars := ["b0", "b1", "b2"]) (by simp) (by decide) (by decide) hbs evArm
    rcases selectArm_lit_step hsel4 with ⟨hn4, rfl, rfl⟩ | ⟨hne4, hsel5⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn4; subst this
      rw [List.nil_append] at evArm
      exact evalExprN_sliceArm_sound (bVars := ["b0", "b1", "b2", "b3"]) (by simp) (by decide) (by decide) hbs evArm
    rcases selectArm_lit_step hsel5 with ⟨hn5, rfl, rfl⟩ | ⟨hne5, hsel6⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn5; subst this
      rw [List.nil_append] at evArm
      exact evalExprN_sliceArm_sound (bVars := ["b0", "b1", "b2", "b3", "b4"]) (by simp) (by decide) (by decide) hbs evArm
    rcases selectArm_lit_step hsel6 with ⟨hn6, rfl, rfl⟩ | ⟨hne6, hsel7⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn6; subst this
      rw [List.nil_append] at evArm
      exact evalExprN_sliceArm_sound (bVars := ["b0", "b1", "b2", "b3", "b4", "b5"]) (by simp) (by decide) (by decide) hbs evArm
    rcases selectArm_lit_step hsel7 with ⟨hn7, rfl, rfl⟩ | ⟨hne7, hselW⟩
    · have := fc.natCast_inj56 hn (by unfold natLimit; omega) hn7; subst this
      rw [List.nil_append] at evArm
      exact evalExprN_sliceArm_sound (bVars := ["b0", "b1", "b2", "b3", "b4", "b5", "b6"]) (by simp) (by decide) (by decide) hbs evArm
    -- Wildcard: n ≥ 8
    obtain ⟨rfl, rfl⟩ := selectArm_wild_only hselW
    rw [List.nil_append] at evArm
    have hnGe8 : 8 ≤ n := by
      have : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 7 :=
        ⟨fun h => hne0 (by simp [h]), fun h => hne1 (by simp [h]), fun h => hne2 (by simp [h]),
         fun h => hne3 (by simp [h]), fun h => hne4 (by simp [h]), fun h => hne5 (by simp [h]),
         fun h => hne6 (by simp [h]), fun h => hne7 (by simp [h])⟩
      omega
    have hok8 : PopVarsOk ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] "r8" := by decide
    rcases evalExprN_popBytesE_inv ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (by simp)
      hok8 (by simp) hbs evArm with
      ⟨hlen, pfx, hpfx, evFail⟩ | ⟨pop, tl, r8Ptr, pfx, hlen, rfl, htl, evCont, hr8, hbytes, hpfx⟩
    · have hs : (pfx ++ [("n", .field (n : F)), ("s", sPtr)]).find? (·.1 == "s") = some ("s", sPtr) := by
        rw [find?_append_not_mem (fun p hp => by
          rcases hpfx p hp with hm | ⟨b, hb, heq⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with hEq | hEq | hEq | hEq | hEq | hEq | hEq | hEq <;> (rw [hEq]; decide)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [heq]; decide))]
        simp
      simp only [litE, vE, Aiur.Generic.Expr.map, List.map] at evFail
      obtain ⟨_, _, _, _, _, e0, eNil, eS, rfl⟩ := evalExprN_tuple3_inv evFail
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e0
      obtain ⟨rfl, rfl⟩ := evalExprN_listNilE_inv eNil
      obtain ⟨hEqS, rfl⟩ := evalExprN_var_eq hs eS
      simp only [takeBytesSlice, show ¬(n ≤ bs.length) by simp at hlen; omega, ↓reduceIte]
      exact ⟨Heap.Extends.snoc _ _, _, ByteStreamRel.allocNil _, by simp [hEqS]⟩
    · have hnotNS : ∀ nm ∈ ["n", "s"], ∀ p ∈ pfx, p.1 ≠ nm := by
        intro nm hnm p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
        rcases hpfx p hp with hr | hm | ⟨b, hb, heq⟩
        · rcases hnm with rfl | rfl <;> (rw [hr]; decide)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hnm with rfl | rfl <;>
            rcases hm with hEq | hEq | hEq | hEq | hEq | hEq | hEq | hEq <;> (rw [hEq]; decide)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hnm with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [heq]; decide)
      have hN' : (pfx ++ [("n", .field (n : F)), ("s", sPtr)]).find? (·.1 == "n") = some ("n", .field (n : F)) := by
        rw [find?_append_not_mem (hnotNS "n" (by simp))]; simp
      have hS' : (pfx ++ [("n", .field (n : F)), ("s", sPtr)]).find? (·.1 == "s") = some ("s", sPtr) := by
        rw [find?_append_not_mem (hnotNS "s" (by simp))]; simp
      simp only [callE, subE, vE, litE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
        List.map] at evCont
      obtain ⟨vok, vtl, vrest, hRec, evRec, evOk⟩ := evalExprN_let_tuple3_inv evCont
      obtain ⟨d', vsub, vr8, _, _, hlt, eSub, eR8, calRec⟩ := evalExprN_call2_inv evRec
      obtain ⟨_, _, _, eNv, e8, opSub⟩ := evalExprN_binary_inv eSub
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq hN' eNv
      obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e8
      obtain rfl := binop_sub opSub
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq hr8 eR8
      have hsubEq : (n : F) - ((8 : Nat) : F) = ((n - 8 : Nat) : F) := by rw [Nat.cast_sub hnGe8]
      rw [hsubEq] at calRec
      obtain ⟨extRec, hih⟩ := ih d' hlt (n := n - 8) (by omega) htl calRec
      have hpop8 : pop.length = 8 := hlen
      have hleIff : n ≤ (pop ++ tl).length ↔ n - 8 ≤ tl.length := by simp [hpop8]; omega
      have htakeEq : (pop ++ tl).take n = pop ++ tl.take (n - 8) := by
        rw [List.take_append, List.take_of_length_le (by omega), hpop8]
      have hdropEq : (pop ++ tl).drop n = tl.drop (n - 8) := by
        rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hpop8]
      simp only [takeBytesSlice] at hih ⊢
      by_cases hle : n - 8 ≤ tl.length
      · simp only [hle, ↓reduceIte] at hih
        simp only [hleIff.mpr hle, ↓reduceIte, htakeEq, hdropEq]
        obtain ⟨tlPtr, restPtr, htlSlice, hrestRel, htEq⟩ := hih
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htEq
        obtain ⟨rfl, hTlEq, hRestEq⟩ := htEq; subst vtl; subst vrest
        obtain ⟨_, hmOk, _, _, eOkV, hselOk, evA⟩ := evalExprN_match_inv evOk
        obtain ⟨rfl, hHmOk⟩ := evalExprN_var_eq (by simp; rfl) eOkV
        subst hmOk
        rcases selectArm_lit_step hselOk with ⟨_, rfl, rfl⟩ | ⟨h11, _⟩
        · rw [List.nil_append] at evA
          obtain ⟨_, slicePtr, _, h1, _, e1, eCons, eR, rfl⟩ := evalExprN_tuple3_inv evA
          obtain ⟨rfl, hH1⟩ := evalExprN_literal_inv e1; subst h1
          have hbytes' : ∀ i (hi : i < (["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] : List String).length),
              (("ok", .field (1 : F)) :: ("tl", tlPtr) :: ("rest", restPtr) ::
                (pfx ++ [("n", .field (n : F)), ("s", sPtr)])).find?
                (·.1 == (["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] : List String)[i]) =
              some ((["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] : List String)[i],
                .field ((pop[i]'(by omega)).toNat : F)) := by
            intro i hi
            have hmem := List.getElem_mem hi
            have hne1 : "ok" ≠ (["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] : List String)[i] := by
              intro hEq; rw [← hEq] at hmem; simp at hmem
            have hne2 : "tl" ≠ (["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] : List String)[i] := by
              intro hEq; rw [← hEq] at hmem; simp at hmem
            have hne3 : "rest" ≠ (["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] : List String)[i] := by
              intro hEq; rw [← hEq] at hmem; simp at hmem
            simp only [List.find?_cons, beq_false_of_ne hne1, beq_false_of_ne hne2, beq_false_of_ne hne3]
            exact hbytes i hi
          obtain ⟨extC, hSlice⟩ := evalExprN_consVarsE_sound
            ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] pop (vE "tl") (tl.take (n - 8))
            _ _ slicePtr hlen.symm hbytes'
            (fun r1 h2 eTl => by
              simp only [vE, Aiur.Generic.Expr.map] at eTl
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eTl
              exact ⟨Heap.Extends.refl _, htlSlice⟩) eCons
          obtain ⟨hEqR, rfl⟩ := evalExprN_var_eq (by simp; rfl) eR
          exact ⟨extRec.trans extC, slicePtr, restPtr, hSlice, hrestRel.mono extC, by simp [hEqR]⟩
        · exact False.elim (h11 (by simp))
      · simp only [hle, ↓reduceIte] at hih
        simp only [show ¬(n ≤ (pop ++ tl).length) from fun h => hle (hleIff.mp h), ↓reduceIte]
        obtain ⟨emptyPtr, hemptyRel, htEq⟩ := hih
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htEq
        obtain ⟨rfl, hTlEq, hRestEq⟩ := htEq; subst vtl; subst vrest
        obtain ⟨_, _, _, _, eOkV, hselOk, evA⟩ := evalExprN_match_inv evOk
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eOkV
        rcases selectArm_lit_step hselOk with ⟨h01, _, _⟩ | ⟨_, hselOkW⟩
        · rw [Nat.cast_one] at h01; exact False.elim (zero_ne_one h01)
        · obtain ⟨rfl, rfl⟩ := selectArm_wild_only hselOkW
          rw [List.nil_append] at evA
          obtain ⟨_, _, _, _, _, e0, eTl, eS, rfl⟩ := evalExprN_tuple3_inv evA
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e0
          obtain ⟨hEqTl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eTl
          obtain ⟨hEqS, rfl⟩ := evalExprN_var_eq
            (find?_cons_of_ne (by simp) (find?_cons_of_ne (by simp) (find?_cons_of_ne (by simp) hS'))) eS
          exact ⟨extRec, emptyPtr, hemptyRel, by simp [hEqTl, hEqS]⟩

/-- **Certified soundness of `IxCodec::read_bytes_slice`**: 8-byte unrolled slice on `Bytes::Stream`. -/
theorem eval_read_bytes_slice (fc : FieldCompatible F) {world : World F} (w : CodecPrimWorld world)
    {n : Nat} (hn : n < natLimit) {bs : List UInt8} {sPtr r : SourceValue F} {h h' : Heap F}
    (hbs : ByteStreamRel h bs sPtr)
    (ev : EvalFn world "IxCodec::read_bytes_slice" [.field (n : F), sPtr] h r h') :
    Heap.Extends h h' ∧
    match takeBytesSlice n bs with
    | some (sliceBs, restBs) =>
      ∃ slicePtr restPtr, ByteStreamRel h' sliceBs slicePtr ∧ ByteStreamRel h' restBs restPtr ∧
        r = .tuple [.field (1 : F), slicePtr, restPtr]
    | none =>
      ∃ emptyPtr, ByteStreamRel h' [] emptyPtr ∧ r = .tuple [.field (0 : F), emptyPtr, sPtr] := by
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  exact eval_read_bytes_slice_N fc w d hn hbs evN

/-! ### Serializer & Conversion Soundness (`write_u32_le`, `write_tag0`, `write_tag4`, `split_56_8_to_32_32`) -/

/-- **Certified soundness of `IxCodec::write_u32_le`**: enforces `w < 2^32` via `UInt8::from_fields`
and prepends the exact 4 LE bytes onto `tail`. -/
theorem eval_write_u32_le {world : World F} (w : CodecPrimWorld world)
    {tailBs : List UInt8} {vw tailPtr r : SourceValue F} {h h' : Heap F}
    (htail : ByteStreamRel h tailBs tailPtr)
    (ev : EvalFn world "IxCodec::write_u32_le" [vw, tailPtr] h r h') :
    ∃ n : Nat, n < 4294967296 ∧ vw = .field (n : F) ∧
      Heap.Extends h h' ∧ ByteStreamRel h' (encodeU32LE n ++ tailBs) r := by
  have hfn := codecWorld_hasFn w "IxCodec::write_u32_le" ["w", "tail"]
    (codecWriteU32LeBody byteTyF) (by simp [expectedCodecPrimFnsNat])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_elabBody rfl) ev
  simp only [codecWriteU32LeBody, seqE, callE, vE, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨vh0, vh1, vh2, vh3, vh4, vh5, vh6, vh7, _, evH, k0⟩ := evalExpr_let_array8_inv body
  obtain ⟨_, evKey⟩ := evalExpr_hint_inv evH
  obtain ⟨_, rfl⟩ := evalExpr_var_eq (by simp; rfl) evKey
  obtain ⟨vu0, vu1, _, ev01, k1⟩ := evalExpr_let_tuple2_inv k0
  obtain ⟨_, _, _, _, ea0, ea1, c01⟩ := evalExpr_call2_inv ev01
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea1
  obtain ⟨ht01, rfl, b0, b1, hb0, hb1, rfl, rfl⟩ := w.base.u8_from_fields _ _ _ _ _ c01
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht01; obtain ⟨rfl, rfl⟩ := ht01
  obtain ⟨vu2, vu3, _, ev23, k2⟩ := evalExpr_let_tuple2_inv k1
  obtain ⟨_, _, _, _, ea2, ea3, c23⟩ := evalExpr_call2_inv ev23
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea3
  obtain ⟨ht23, rfl, b2, b3, hb2, hb3, rfl, rfl⟩ := w.base.u8_from_fields _ _ _ _ _ c23
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht23; obtain ⟨rfl, rfl⟩ := ht23
  obtain ⟨_, _, evEq, evCons⟩ := evalExpr_let_wildcard_inv k2
  obtain ⟨vl, vr, _, el, er, hveq, _⟩ := evalExpr_assertEq_inv evEq
  obtain ⟨rfl, rfl⟩ := evalExpr_pack4F_raw (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl) el
  obtain ⟨hVr, rfl⟩ := evalExpr_var_eq (by simp; rfl) er
  rw [hVr] at hveq
  let n := b0 + 256 * b1 + 65536 * b2 + 16777216 * b3
  have hnLt : n < 4294967296 := by omega
  have henc : encodeU32LE n = [UInt8.ofNat b0, UInt8.ofNat b1, UInt8.ofNat b2, UInt8.ofNat b3] := by
    unfold encodeU32LE
    have h0 : n % 256 = b0 := by omega
    have h1 : (n / 256) % 256 = b1 := by omega
    have h2 : (n / 65536) % 256 = b2 := by omega
    have h3 : (n / 16777216) % 256 = b3 := by omega
    rw [h0, h1, h2, h3]
  have hbytes : ∀ i (hi : i < (["u0", "u1", "u2", "u3"] : List String).length),
      ([("u2", .field (b2 : F)), ("u3", .field (b3 : F)),
        ("u0", .field (b0 : F)), ("u1", .field (b1 : F)),
        ("h0", .field (b0 : F)), ("h1", .field (b1 : F)),
        ("h2", .field (b2 : F)), ("h3", .field (b3 : F)),
        ("h4", vh4), ("h5", vh5), ("h6", vh6), ("h7", vh7),
        ("w", vw), ("tail", tailPtr)] : Environment F Nat).find?
        (·.1 == (["u0", "u1", "u2", "u3"] : List String)[i]) =
      some ((["u0", "u1", "u2", "u3"] : List String)[i],
        .field (([UInt8.ofNat b0, UInt8.ofNat b1, UInt8.ofNat b2, UInt8.ofNat b3][i]'(by simpa using hi)).toNat : F)) := by
    intro i hi
    rcases i with _ | _ | _ | _ | _
    · simp [toNat_ofNat_lt hb0]
    · simp [toNat_ofNat_lt hb1]
    · simp [toNat_ofNat_lt hb2]
    · simp [toNat_ofNat_lt hb3]
    · simp only [List.length_cons, List.length_nil] at hi; omega
  obtain ⟨ext, hRel⟩ := evalExpr_consVarsE_sound ["u0", "u1", "u2", "u3"]
    [UInt8.ofNat b0, UInt8.ofNat b1, UInt8.ofNat b2, UInt8.ofNat b3] (vE "tail") tailBs _ _ r rfl
    hbytes
    (fun r1 h2 eT => by
      simp only [vE, Aiur.Generic.Expr.map] at eT
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eT
      exact ⟨Heap.Extends.refl _, htail⟩) evCons
  exact ⟨n, hnLt, hveq.symm, ext, by rw [henc]; exact hRel⟩

/-- Helper evaluating `sumExprs` on a list of local `Field` variables. -/
private theorem evalExpr_sumVars_inv {world : World F} {locals : Environment F Nat} :
    ∀ (vars : List String) (vals : List Nat) {h h' : Heap F} {r : SourceValue F},
      vars ≠ [] → (hlen : vars.length = vals.length) →
      (∀ i (hi : i < vars.length),
        locals.find? (·.1 == vars[i]) = some (vars[i], .field ((vals[i]'(by omega)) : F))) →
      EvalExpr world [] locals (elabBody (sumExprs (vars.map vE))) h r h' →
      r = .field ((vals.sum : Nat) : F) ∧ h' = h
  | [], _, _, _, _, hne, _, _, _ => False.elim (hne rfl)
  | [v], [x], _, _, _, _, _, hl, ev => by
    simp only [List.map, sumExprs, vE, Aiur.Generic.Expr.map] at ev
    have h0 := hl 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h0 ev
    exact ⟨by simp, rfl⟩
  | v :: v2 :: vs, x :: x2 :: xs, _, _, _, _, hlen, hl, ev => by
    simp only [List.map_cons, sumExprs, addE, vE, Aiur.Generic.Expr.map] at ev
    obtain ⟨_, _, _, e1, e2, opA⟩ := evalExpr_binary_inv ev
    have h0 := hl 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h0 e1
    obtain ⟨rfl, rfl⟩ := evalExpr_sumVars_inv (v2 :: vs) (x2 :: xs) (by simp)
      (by simp only [List.length_cons] at hlen ⊢; omega)
      (fun i hi => by
        have hi' := hl (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
        simp only [List.getElem_cons_succ] at hi'
        exact hi') e2
    obtain rfl := binop_add opA
    exact ⟨by simp [Nat.cast_add], rfl⟩
  | [_], [], _, _, _, _, hlen, _, _
  | [_], _ :: _ :: _, _, _, _, _, hlen, _, _
  | _ :: _ :: _, [], _, _, _, _, hlen, _, _
  | _ :: _ :: _, [_], _, _, _, _, hlen, _, _ => by simp at hlen

/-- Soundness of `IxCodec::write_tag_wide48` (rungs 4 and 5: `tagR4 hVal ≤ v < 2^56`). -/
private theorem eval_write_tag_wide48 (fc : FieldCompatible F) {world : World F} (w : CodecPrimWorld world)
    {fshift hVal v : Nat} (_hh : hVal ≤ 64) (hfs : fshift + 3 * hVal + 3 < 256)
    (hvLo : tagR4 hVal ≤ v) (hvHi : v < natLimit)
    {tailBs : List UInt8} {tailPtr r : SourceValue F} {h h' : Heap F}
    (htail : ByteStreamRel h tailBs tailPtr)
    (ev : EvalFn world "IxCodec::write_tag_wide48"
      [.field (fshift : F), .field (hVal : F), .field (v : F), tailPtr] h r h') :
    Heap.Extends h h' ∧ ByteStreamRel h' (encodeTagN fshift hVal v ++ tailBs) r := by
  have hfn := codecWorld_hasFn w "IxCodec::write_tag_wide48" ["fshift", "h", "v", "tail"]
    (codecWriteTagWide48Body byteTyF) (by simp [expectedCodecPrimFnsNat])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_elabBody rfl) ev
  simp only [codecWriteTagWide48Body] at body
  have hr4Val : ∀ {env : Environment F Nat} {h1 h2 : Heap F} {rv : SourceValue F},
      env.find? (·.1 == "h") = some ("h", .field (hVal : F)) →
      EvalExpr world [] env
        (.binary .add (.binary .add (.binary .add
            (.binary .mul (.literal ((2 : Nat) : F)) (.var "h"))
            (.binary .mul (.literal ((256 : Nat) : F)) (.var "h")))
          (.literal ((65536 : Nat) : F))) (.literal ((16777216 : Nat) : F))) h1 rv h2 →
      rv = .field (tagR4 hVal : F) ∧ h2 = h1 := by
    intro env h1 h2 rv hH e
    obtain ⟨_, _, _, e3, e16, op4⟩ := evalExpr_binary_inv e
    obtain ⟨_, _, _, e2, e65, op3⟩ := evalExpr_binary_inv e3
    obtain ⟨_, _, _, eA, eB, op2⟩ := evalExpr_binary_inv e2
    obtain ⟨_, _, _, c2, eh1, om1⟩ := evalExpr_binary_inv eA
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c2; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hH eh1; obtain rfl := binop_mul om1
    obtain ⟨_, _, _, c256, eh2, om2⟩ := evalExpr_binary_inv eB
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c256; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hH eh2; obtain rfl := binop_mul om2
    obtain rfl := binop_add op2
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e65; obtain rfl := binop_add op3
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e16; obtain rfl := binop_add op4
    exact ⟨by unfold tagR4 tagR3 tagR2; congr 1; push_cast; ring, rfl⟩
  let envBase : Environment F Nat :=
    [("fshift", .field (fshift : F)), ("h", .field (hVal : F)), ("v", .field (v : F)), ("tail", tailPtr)]
  have hr4Sub : ∀ (pfx : Environment F Nat), (∀ p ∈ pfx, p.1 ≠ "v" ∧ p.1 ≠ "h") →
      ∀ h1 rv h2, EvalExpr world [] (pfx ++ envBase)
        (elabBody (subE (vE "v") (addE (addE (addE (mulE (litE 2) (vE "h")) (mulE (litE 256) (vE "h")))
          (litE 65536)) (litE 16777216)))) h1 rv h2 →
      rv = .field ((v - tagR4 hVal : Nat) : F) ∧ h2 = h1 := by
    intro pfx hpfx h1 rv h2 e
    simp only [subE, addE, mulE, litE, vE, Aiur.Generic.Expr.map] at e
    obtain ⟨_, _, _, eV, eR4, opS⟩ := evalExpr_binary_inv e
    have hV : (pfx ++ envBase).find? (·.1 == "v") = some ("v", .field (v : F)) := by
      rw [find?_append_not_mem (fun p hp => (hpfx p hp).1)]; simp [envBase]
    have hH : (pfx ++ envBase).find? (·.1 == "h") = some ("h", .field (hVal : F)) := by
      rw [find?_append_not_mem (fun p hp => (hpfx p hp).2)]; simp [envBase]
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hV eV
    obtain ⟨rfl, rfl⟩ := hr4Val hH eR4
    obtain rfl := binop_sub opS
    exact ⟨by rw [Nat.cast_sub hvLo], rfl⟩
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hEq4F, evM4⟩ :=
    evalExpr_decompose56E_inv fc w.base hr4Sub body
  have hd4Eq : v - tagR4 hVal = b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 +
      4294967296 * b4 + 1099511627776 * b5 + 281474976710656 * b6 :=
    fc.natCast_inj56 (by omega) (packLE_7_lt b0 b1 b2 b3 b4 b5 b6 hb0 hb1 hb2 hb3 hb4 hb5 hb6) hEq4F
  have hnot1 : ¬(v < tagR1 hVal) := by unfold tagR4 tagR3 tagR2 tagR1 at *; omega
  have hnot2 : ¬(v < tagR2 hVal) := by unfold tagR4 tagR3 tagR2 at *; omega
  have hnot3 : ¬(v < tagR3 hVal) := by unfold tagR4 tagR3 at *; omega
  have hnot4 : ¬(v < tagR4 hVal) := by omega
  simp only [matchE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evM4
  obtain ⟨vsum, _, _, _, evSum, hsel, evArm⟩ := evalExpr_match_inv evM4
  obtain ⟨rfl, rfl⟩ := evalExpr_sumVars_inv ["h4", "h5", "h6"] [b4, b5, b6] (by simp) rfl
    (fun i hi => by
      rcases i with _ | _ | _ | _
      · simp
      · simp
      · simp
      · simp only [List.length_cons, List.length_nil] at hi; omega) evSum
  rcases selectArm_lit_step hsel with ⟨hsum0F, rfl, rfl⟩ | ⟨hsumNzF, hselW⟩
  · have hsum0 : b4 + b5 + b6 = 0 := by
      have := fc.natCast_inj (by simp; omega) (by omega) hsum0F; simp at this; omega
    have hvLt5 : v < tagR5 hVal := by unfold tagR5; omega
    simp only [encodeTagN, hnot1, hnot2, hnot3, hnot4, hvLt5, ↓reduceIte]
    rw [List.nil_append] at evArm
    simp only [listConsE, Aiur.Generic.Expr.map, List.map] at evArm
    obtain ⟨vhdr, vtl, _, hm, evHdr, evCons, rfl, rfl⟩ := evalExpr_listConsE_inv evArm
    simp only [callE, addE, mulE, litE, vE, Aiur.Generic.Expr.map, List.map] at evHdr
    obtain ⟨varg, _, evArg, calFF⟩ := evalExpr_call1_inv evHdr
    obtain ⟨_, _, _, eA, e2, op2⟩ := evalExpr_binary_inv evArg
    obtain ⟨_, _, _, eFs, e3h, op1⟩ := evalExpr_binary_inv eA
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase]; rfl) eFs
    obtain ⟨_, _, _, ec3, eH, om3⟩ := evalExpr_binary_inv e3h
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ec3; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase]; rfl) eH
    obtain rfl := binop_mul om3; obtain rfl := binop_add op1
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e2; obtain rfl := binop_add op2
    obtain ⟨rfl, rfl, hdrN, hhdrLt, hhdrEq⟩ := w.base.u8_from_field _ _ _ _ calFF
    have hcast : ((fshift : F) + ((3 : Nat) : F) * (hVal : F)) + ((2 : Nat) : F) =
        ((fshift + 3 * hVal + 2 : Nat) : F) := by push_cast; ring
    have hhdrId : hdrN = fshift + 3 * hVal + 2 := by
      rw [hcast] at hhdrEq
      exact fc.natCast_inj (by omega) (by omega) (Value.field.inj hhdrEq).symm
    subst hhdrId
    obtain ⟨extC, hRelC⟩ := evalExpr_consVarsE_sound ["u0", "u1", "u2", "u3"]
      [UInt8.ofNat b0, UInt8.ofNat b1, UInt8.ofNat b2, UInt8.ofNat b3] (vE "tail") tailBs _ hm vtl rfl
      (fun i hi => by
        rcases i with _ | _ | _ | _ | _
        · simp [toNat_ofNat_lt hb0]
        · simp [toNat_ofNat_lt hb1]
        · simp [toNat_ofNat_lt hb2]
        · simp [toNat_ofNat_lt hb3]
        · simp only [List.length_cons, List.length_nil] at hi; omega)
      (fun r1 h2 eT => by
        simp only [vE, Aiur.Generic.Expr.map] at eT
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase]; rfl) eT
        exact ⟨Heap.Extends.refl _, htail⟩) evCons
    have hmods : (v - tagR4 hVal) % 256 = b0 ∧ ((v - tagR4 hVal) / 256) % 256 = b1 ∧
        ((v - tagR4 hVal) / 65536) % 256 = b2 ∧ ((v - tagR4 hVal) / 16777216) % 256 = b3 := by omega
    rw [hmods.1, hmods.2.1, hmods.2.2.1, hmods.2.2.2]
    refine ⟨extC.trans (Heap.Extends.snoc hm _), ?_⟩
    rw [hcast]
    have hAlloc := ByteStreamRel.allocCons (b := UInt8.ofNat (fshift + 3 * hVal + 2)) hRelC
    rw [bv_ofNat (by omega : fshift + 3 * hVal + 2 < 256)] at hAlloc
    simpa only [List.cons_append] using hAlloc
  · obtain ⟨rfl, rfl⟩ := selectArm_wild_only hselW
    have hsumNz : b4 + b5 + b6 ≠ 0 := by
      intro h0; exact hsumNzF (by rw [show [b4, b5, b6].sum = 0 by simp; omega])
    have hvGe5 : tagR5 hVal ≤ v := by unfold tagR5; omega
    have hnot5 : ¬(v < tagR5 hVal) := by omega
    simp only [encodeTagN, hnot1, hnot2, hnot3, hnot4, hnot5, ↓reduceIte]
    let envBase5 : Environment F Nat :=
      [("u6", .field (b6 : F)), ("u7", .field (0 : F)),
       ("u4", .field (b4 : F)), ("u5", .field (b5 : F)),
       ("u2", .field (b2 : F)), ("u3", .field (b3 : F)),
       ("u0", .field (b0 : F)), ("u1", .field (b1 : F)),
       ("h0", .field (b0 : F)), ("h1", .field (b1 : F)),
       ("h2", .field (b2 : F)), ("h3", .field (b3 : F)),
       ("h4", .field (b4 : F)), ("h5", .field (b5 : F)),
       ("h6", .field (b6 : F)), ("h7", .field (0 : F))] ++ envBase
    have hr5Sub : ∀ (pfx : Environment F Nat), (∀ p ∈ pfx, p.1 ≠ "v" ∧ p.1 ≠ "h") →
        ∀ h1 rv h2, EvalExpr world [] (pfx ++ envBase5)
          (elabBody (subE (vE "v") (addE (addE (addE (addE (mulE (litE 2) (vE "h")) (mulE (litE 256) (vE "h")))
            (litE 65536)) (litE 16777216)) (litE 4294967296)))) h1 rv h2 →
        rv = .field ((v - tagR5 hVal : Nat) : F) ∧ h2 = h1 := by
      intro pfx hpfx h1 rv h2 e
      simp only [subE, addE, mulE, litE, vE, Aiur.Generic.Expr.map] at e
      obtain ⟨_, _, _, eV, eR5, opS⟩ := evalExpr_binary_inv e
      have hV : (pfx ++ envBase5).find? (·.1 == "v") = some ("v", .field (v : F)) := by
        rw [find?_append_not_mem (fun p hp => (hpfx p hp).1)]; simp [envBase5, envBase]
      have hH : (pfx ++ envBase5).find? (·.1 == "h") = some ("h", .field (hVal : F)) := by
        rw [find?_append_not_mem (fun p hp => (hpfx p hp).2)]; simp [envBase5, envBase]
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hV eV
      obtain ⟨_, _, _, eR4, e42, opR5⟩ := evalExpr_binary_inv eR5
      obtain ⟨rfl, rfl⟩ := hr4Val hH eR4
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e42; obtain rfl := binop_add opR5
      obtain rfl := binop_sub opS
      have hr5Eq : (tagR4 hVal : F) + ((4294967296 : Nat) : F) = (tagR5 hVal : F) := by unfold tagR5; push_cast; rfl
      rw [hr5Eq, Nat.cast_sub hvGe5]; exact ⟨rfl, rfl⟩
    rw [List.nil_append] at evArm
    obtain ⟨k0, k1, k2, k3, k4, k5, k6, hk0, hk1, hk2, hk3, hk4, hk5, hk6, hEq5F, evOut⟩ :=
      evalExpr_decompose56E_inv fc w.base hr5Sub evArm
    have hd5Eq : v - tagR5 hVal = k0 + 256 * k1 + 65536 * k2 + 16777216 * k3 +
        4294967296 * k4 + 1099511627776 * k5 + 281474976710656 * k6 :=
      fc.natCast_inj56 (by omega) (packLE_7_lt k0 k1 k2 k3 k4 k5 k6 hk0 hk1 hk2 hk3 hk4 hk5 hk6) hEq5F
    simp only [listConsE, Aiur.Generic.Expr.map, List.map] at evOut
    obtain ⟨vhdr, vtl, _, hm, evHdr, evCons, rfl, rfl⟩ := evalExpr_listConsE_inv evOut
    simp only [callE, addE, mulE, litE, vE, Aiur.Generic.Expr.map, List.map] at evHdr
    obtain ⟨varg, _, evArg, calFF⟩ := evalExpr_call1_inv evHdr
    obtain ⟨_, _, _, eA, e3, op2⟩ := evalExpr_binary_inv evArg
    obtain ⟨_, _, _, eFs, e3h, op1⟩ := evalExpr_binary_inv eA
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase5, envBase]; rfl) eFs
    obtain ⟨_, _, _, ec3, eH, om3⟩ := evalExpr_binary_inv e3h
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ec3; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase5, envBase]; rfl) eH
    obtain rfl := binop_mul om3; obtain rfl := binop_add op1
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e3; obtain rfl := binop_add op2
    obtain ⟨rfl, rfl, hdrN, hhdrLt, hhdrEq⟩ := w.base.u8_from_field _ _ _ _ calFF
    have hcast : ((fshift : F) + ((3 : Nat) : F) * (hVal : F)) + ((3 : Nat) : F) =
        ((fshift + 3 * hVal + 3 : Nat) : F) := by push_cast; ring
    have hhdrId : hdrN = fshift + 3 * hVal + 3 := by
      rw [hcast] at hhdrEq
      exact fc.natCast_inj (by omega) (by omega) (Value.field.inj hhdrEq).symm
    subst hhdrId
    let payload8 : List UInt8 :=
      [UInt8.ofNat k0, UInt8.ofNat k1, UInt8.ofNat k2, UInt8.ofNat k3,
       UInt8.ofNat k4, UInt8.ofNat k5, UInt8.ofNat k6, UInt8.ofNat 0]
    obtain ⟨extC, hRelC⟩ := evalExpr_consVarsE_sound
      ["u0", "u1", "u2", "u3", "u4", "u5", "u6", "u7"] payload8 (vE "tail") tailBs _ hm vtl rfl
      (fun i hi => by
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _
        · simp [payload8, toNat_ofNat_lt hk0]
        · simp [payload8, toNat_ofNat_lt hk1]
        · simp [payload8, toNat_ofNat_lt hk2]
        · simp [payload8, toNat_ofNat_lt hk3]
        · simp [payload8, toNat_ofNat_lt hk4]
        · simp [payload8, toNat_ofNat_lt hk5]
        · simp [payload8, toNat_ofNat_lt hk6]
        · simp [payload8]
        · simp only [List.length_cons, List.length_nil] at hi; omega)
      (fun r1 h2 eT => by
        simp only [vE, Aiur.Generic.Expr.map] at eT
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase5, envBase]; rfl) eT
        exact ⟨Heap.Extends.refl _, htail⟩) evCons
    have hmods := unpackLE_7_eq hk0 hk1 hk2 hk3 hk4 hk5 hk6 hd5Eq
    rw [hmods.1, hmods.2.1, hmods.2.2.1, hmods.2.2.2.1, hmods.2.2.2.2.1, hmods.2.2.2.2.2.1, hmods.2.2.2.2.2.2]
    refine ⟨extC.trans (Heap.Extends.snoc hm _), ?_⟩
    rw [hcast]
    have hAlloc := ByteStreamRel.allocCons (b := UInt8.ofNat (fshift + 3 * hVal + 3)) hRelC
    rw [bv_ofNat hfs] at hAlloc
    simpa only [payload8, List.cons_append] using hAlloc

/-- Soundness of `IxCodec::write_tag_wide` (rungs 2..5: `tagR2 hVal ≤ v < 2^56`). -/
private theorem eval_write_tag_wide (fc : FieldCompatible F) {world : World F} (w : CodecPrimWorld world)
    {fshift hVal v : Nat} (hh : hVal ≤ 64) (hfs : fshift + 3 * hVal + 3 < 256)
    (hvLo : tagR2 hVal ≤ v) (hvHi : v < natLimit)
    {tailBs : List UInt8} {tailPtr r : SourceValue F} {h h' : Heap F}
    (htail : ByteStreamRel h tailBs tailPtr)
    (ev : EvalFn world "IxCodec::write_tag_wide"
      [.field (fshift : F), .field (hVal : F), .field (v : F), tailPtr] h r h') :
    Heap.Extends h h' ∧ ByteStreamRel h' (encodeTagN fshift hVal v ++ tailBs) r := by
  have hfn := codecWorld_hasFn w "IxCodec::write_tag_wide" ["fshift", "h", "v", "tail"]
    (codecWriteTagWideBody codecQual byteTyF) (by simp [expectedCodecPrimFnsNat])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_elabBody rfl) ev
  simp only [codecWriteTagWideBody] at body
  have hr2Val : ∀ {env : Environment F Nat} {h1 h2 : Heap F} {rv : SourceValue F},
      env.find? (·.1 == "h") = some ("h", .field (hVal : F)) →
      EvalExpr world [] env
        (.binary .add (.binary .mul (.literal ((2 : Nat) : F)) (.var "h"))
          (.binary .mul (.literal ((256 : Nat) : F)) (.var "h"))) h1 rv h2 →
      rv = .field (tagR2 hVal : F) ∧ h2 = h1 := by
    intro env h1 h2 rv hH e
    obtain ⟨_, _, _, eA, eB, opA⟩ := evalExpr_binary_inv e
    obtain ⟨_, _, _, c2, eh1, om1⟩ := evalExpr_binary_inv eA
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c2; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hH eh1; obtain rfl := binop_mul om1
    obtain ⟨_, _, _, c256, eh2, om2⟩ := evalExpr_binary_inv eB
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c256; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hH eh2; obtain rfl := binop_mul om2
    obtain rfl := binop_add opA
    exact ⟨by unfold tagR2; congr 1; push_cast; ring, rfl⟩
  let envBase : Environment F Nat :=
    [("fshift", .field (fshift : F)), ("h", .field (hVal : F)), ("v", .field (v : F)), ("tail", tailPtr)]
  have hr2Sub : ∀ (pfx : Environment F Nat), (∀ p ∈ pfx, p.1 ≠ "v" ∧ p.1 ≠ "h") →
      ∀ h1 rv h2, EvalExpr world [] (pfx ++ envBase)
        (elabBody (subE (vE "v") (addE (mulE (litE 2) (vE "h")) (mulE (litE 256) (vE "h"))))) h1 rv h2 →
      rv = .field ((v - tagR2 hVal : Nat) : F) ∧ h2 = h1 := by
    intro pfx hpfx h1 rv h2 e
    simp only [subE, addE, mulE, litE, vE, Aiur.Generic.Expr.map] at e
    obtain ⟨_, _, _, eV, eR2, opS⟩ := evalExpr_binary_inv e
    have hV : (pfx ++ envBase).find? (·.1 == "v") = some ("v", .field (v : F)) := by
      rw [find?_append_not_mem (fun p hp => (hpfx p hp).1)]; simp [envBase]
    have hH : (pfx ++ envBase).find? (·.1 == "h") = some ("h", .field (hVal : F)) := by
      rw [find?_append_not_mem (fun p hp => (hpfx p hp).2)]; simp [envBase]
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hV eV
    obtain ⟨rfl, rfl⟩ := hr2Val hH eR2
    obtain rfl := binop_sub opS
    exact ⟨by rw [Nat.cast_sub hvLo], rfl⟩
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hEq2F, evM2⟩ :=
    evalExpr_decompose56E_inv fc w.base hr2Sub body
  have hd2Eq : v - tagR2 hVal = b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 +
      4294967296 * b4 + 1099511627776 * b5 + 281474976710656 * b6 :=
    fc.natCast_inj56 (by omega) (packLE_7_lt b0 b1 b2 b3 b4 b5 b6 hb0 hb1 hb2 hb3 hb4 hb5 hb6) hEq2F
  have hnot1 : ¬(v < tagR1 hVal) := by unfold tagR2 tagR1 at *; omega
  have hnot2 : ¬(v < tagR2 hVal) := by omega
  simp only [matchE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evM2
  obtain ⟨vsum, _, _, _, evSum, hsel, evArm⟩ := evalExpr_match_inv evM2
  obtain ⟨rfl, rfl⟩ := evalExpr_sumVars_inv ["h2", "h3", "h4", "h5", "h6"] [b2, b3, b4, b5, b6] (by simp) rfl
    (fun i hi => by
      rcases i with _ | _ | _ | _ | _ | _
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp only [List.length_cons, List.length_nil] at hi; omega) evSum
  rcases selectArm_lit_step hsel with ⟨hsum0F, rfl, rfl⟩ | ⟨hsumNzF, hselW⟩
  · have hsum0 : b2 + b3 + b4 + b5 + b6 = 0 := by
      have := fc.natCast_inj (by simp; omega) (by omega) hsum0F; simp at this; omega
    have hvLt3 : v < tagR3 hVal := by unfold tagR3; omega
    simp only [encodeTagN, hnot1, hnot2, hvLt3, ↓reduceIte]
    rw [List.nil_append] at evArm
    simp only [listConsE, Aiur.Generic.Expr.map, List.map] at evArm
    obtain ⟨vhdr, vtl, _, hm, evHdr, evCons, rfl, rfl⟩ := evalExpr_listConsE_inv evArm
    simp only [callE, addE, mulE, litE, vE, Aiur.Generic.Expr.map, List.map] at evHdr
    obtain ⟨varg, _, evArg, calFF⟩ := evalExpr_call1_inv evHdr
    obtain ⟨_, _, _, eFs, e3h, op1⟩ := evalExpr_binary_inv evArg
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase]; rfl) eFs
    obtain ⟨_, _, _, ec3, eH, om3⟩ := evalExpr_binary_inv e3h
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ec3; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase]; rfl) eH
    obtain rfl := binop_mul om3; obtain rfl := binop_add op1
    obtain ⟨rfl, rfl, hdrN, hhdrLt, hhdrEq⟩ := w.base.u8_from_field _ _ _ _ calFF
    have hcast : (fshift : F) + ((3 : Nat) : F) * (hVal : F) = ((fshift + 3 * hVal : Nat) : F) := by
      push_cast; ring
    have hhdrId : hdrN = fshift + 3 * hVal := by
      rw [hcast] at hhdrEq
      exact fc.natCast_inj (by omega) (by omega) (Value.field.inj hhdrEq).symm
    subst hhdrId
    obtain ⟨extC, hRelC⟩ := evalExpr_consVarsE_sound ["u0", "u1"]
      [UInt8.ofNat b0, UInt8.ofNat b1] (vE "tail") tailBs _ hm vtl rfl
      (fun i hi => by
        rcases i with _ | _ | _
        · simp [toNat_ofNat_lt hb0]
        · simp [toNat_ofNat_lt hb1]
        · simp only [List.length_cons, List.length_nil] at hi; omega)
      (fun r1 h2 eT => by
        simp only [vE, Aiur.Generic.Expr.map] at eT
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase]; rfl) eT
        exact ⟨Heap.Extends.refl _, htail⟩) evCons
    have hmods : (v - tagR2 hVal) % 256 = b0 ∧ ((v - tagR2 hVal) / 256) % 256 = b1 := by omega
    rw [hmods.1, hmods.2]
    refine ⟨extC.trans (Heap.Extends.snoc hm _), ?_⟩
    rw [hcast]
    have hAlloc := ByteStreamRel.allocCons (b := UInt8.ofNat (fshift + 3 * hVal)) hRelC
    rw [bv_ofNat (by omega : fshift + 3 * hVal < 256)] at hAlloc
    simpa only [List.cons_append] using hAlloc
  · obtain ⟨rfl, rfl⟩ := selectArm_wild_only hselW
    have hsumNz : b2 + b3 + b4 + b5 + b6 ≠ 0 := by
      intro h0; exact hsumNzF (by rw [show [b2, b3, b4, b5, b6].sum = 0 by simp; omega])
    have hvGe3 : tagR3 hVal ≤ v := by unfold tagR3; omega
    have hnot3 : ¬(v < tagR3 hVal) := by omega
    let envBase3 : Environment F Nat :=
      [("u6", .field (b6 : F)), ("u7", .field (0 : F)),
       ("u4", .field (b4 : F)), ("u5", .field (b5 : F)),
       ("u2", .field (b2 : F)), ("u3", .field (b3 : F)),
       ("u0", .field (b0 : F)), ("u1", .field (b1 : F)),
       ("h0", .field (b0 : F)), ("h1", .field (b1 : F)),
       ("h2", .field (b2 : F)), ("h3", .field (b3 : F)),
       ("h4", .field (b4 : F)), ("h5", .field (b5 : F)),
       ("h6", .field (b6 : F)), ("h7", .field (0 : F))] ++ envBase
    have hr3Sub : ∀ (pfx : Environment F Nat), (∀ p ∈ pfx, p.1 ≠ "v" ∧ p.1 ≠ "h") →
        ∀ h1 rv h2, EvalExpr world [] (pfx ++ envBase3)
          (elabBody (subE (vE "v") (addE (addE (mulE (litE 2) (vE "h")) (mulE (litE 256) (vE "h")))
            (litE 65536)))) h1 rv h2 →
        rv = .field ((v - tagR3 hVal : Nat) : F) ∧ h2 = h1 := by
      intro pfx hpfx h1 rv h2 e
      simp only [subE, addE, mulE, litE, vE, Aiur.Generic.Expr.map] at e
      obtain ⟨_, _, _, eV, eR3, opS⟩ := evalExpr_binary_inv e
      have hV : (pfx ++ envBase3).find? (·.1 == "v") = some ("v", .field (v : F)) := by
        rw [find?_append_not_mem (fun p hp => (hpfx p hp).1)]; simp [envBase3, envBase]
      have hH : (pfx ++ envBase3).find? (·.1 == "h") = some ("h", .field (hVal : F)) := by
        rw [find?_append_not_mem (fun p hp => (hpfx p hp).2)]; simp [envBase3, envBase]
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hV eV
      obtain ⟨_, _, _, eR2, e65, opR3⟩ := evalExpr_binary_inv eR3
      obtain ⟨rfl, rfl⟩ := hr2Val hH eR2
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e65; obtain rfl := binop_add opR3
      obtain rfl := binop_sub opS
      have hr3Eq : (tagR2 hVal : F) + ((65536 : Nat) : F) = (tagR3 hVal : F) := by unfold tagR3; push_cast; rfl
      rw [hr3Eq, Nat.cast_sub hvGe3]; exact ⟨rfl, rfl⟩
    rw [List.nil_append] at evArm
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hEq3F, evM3⟩ :=
      evalExpr_decompose56E_inv fc w.base hr3Sub evArm
    have hd3Eq : v - tagR3 hVal = c0 + 256 * c1 + 65536 * c2 + 16777216 * c3 +
        4294967296 * c4 + 1099511627776 * c5 + 281474976710656 * c6 :=
      fc.natCast_inj56 (by omega) (packLE_7_lt c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6) hEq3F
    simp only [Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evM3
    obtain ⟨vsum3, _, _, _, evSum3, hsel3, evArm3⟩ := evalExpr_match_inv evM3
    obtain ⟨rfl, rfl⟩ := evalExpr_sumVars_inv ["h3", "h4", "h5", "h6"] [c3, c4, c5, c6] (by simp) rfl
      (fun i hi => by
        rcases i with _ | _ | _ | _ | _
        · simp
        · simp
        · simp
        · simp
        · simp only [List.length_cons, List.length_nil] at hi; omega) evSum3
    rcases selectArm_lit_step hsel3 with ⟨hsum30F, rfl, rfl⟩ | ⟨hsum3NzF, hsel3W⟩
    · have hsum30 : c3 + c4 + c5 + c6 = 0 := by
        have := fc.natCast_inj (by simp; omega) (by omega) hsum30F; simp at this; omega
      have hvLt4 : v < tagR4 hVal := by unfold tagR4; omega
      simp only [encodeTagN, hnot1, hnot2, hnot3, hvLt4, ↓reduceIte]
      rw [List.nil_append] at evArm3
      simp only [listConsE, Aiur.Generic.Expr.map, List.map] at evArm3
      obtain ⟨vhdr, vtl, _, hm, evHdr, evCons, rfl, rfl⟩ := evalExpr_listConsE_inv evArm3
      simp only [callE, addE, mulE, litE, vE, Aiur.Generic.Expr.map, List.map] at evHdr
      obtain ⟨varg, _, evArg, calFF⟩ := evalExpr_call1_inv evHdr
      obtain ⟨_, _, _, eA, e1, op2⟩ := evalExpr_binary_inv evArg
      obtain ⟨_, _, _, eFs, e3h, op1⟩ := evalExpr_binary_inv eA
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase3, envBase]; rfl) eFs
      obtain ⟨_, _, _, ec3, eH, om3⟩ := evalExpr_binary_inv e3h
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ec3; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase3, envBase]; rfl) eH
      obtain rfl := binop_mul om3; obtain rfl := binop_add op1
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e1; obtain rfl := binop_add op2
      obtain ⟨rfl, rfl, hdrN, hhdrLt, hhdrEq⟩ := w.base.u8_from_field _ _ _ _ calFF
      have hcast : ((fshift : F) + ((3 : Nat) : F) * (hVal : F)) + ((1 : Nat) : F) =
          ((fshift + 3 * hVal + 1 : Nat) : F) := by push_cast; ring
      have hhdrId : hdrN = fshift + 3 * hVal + 1 := by
        rw [hcast] at hhdrEq
        exact fc.natCast_inj (by omega) (by omega) (Value.field.inj hhdrEq).symm
      subst hhdrId
      obtain ⟨extC, hRelC⟩ := evalExpr_consVarsE_sound ["u0", "u1", "u2"]
        [UInt8.ofNat c0, UInt8.ofNat c1, UInt8.ofNat c2] (vE "tail") tailBs _ hm vtl rfl
        (fun i hi => by
          rcases i with _ | _ | _ | _
          · simp [toNat_ofNat_lt hc0]
          · simp [toNat_ofNat_lt hc1]
          · simp [toNat_ofNat_lt hc2]
          · simp only [List.length_cons, List.length_nil] at hi; omega)
        (fun r1 h2 eT => by
          simp only [vE, Aiur.Generic.Expr.map] at eT
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase3, envBase]; rfl) eT
          exact ⟨Heap.Extends.refl _, htail⟩) evCons
      have hmods : (v - tagR3 hVal) % 256 = c0 ∧ ((v - tagR3 hVal) / 256) % 256 = c1 ∧
          ((v - tagR3 hVal) / 65536) % 256 = c2 := by omega
      rw [hmods.1, hmods.2.1, hmods.2.2]
      refine ⟨extC.trans (Heap.Extends.snoc hm _), ?_⟩
      rw [hcast]
      have hAlloc := ByteStreamRel.allocCons (b := UInt8.ofNat (fshift + 3 * hVal + 1)) hRelC
      rw [bv_ofNat (by omega : fshift + 3 * hVal + 1 < 256)] at hAlloc
      simpa only [List.cons_append] using hAlloc
    · obtain ⟨rfl, rfl⟩ := selectArm_wild_only hsel3W
      have hsum3Nz : c3 + c4 + c5 + c6 ≠ 0 := by
        intro h0; exact hsum3NzF (by rw [show [c3, c4, c5, c6].sum = 0 by simp; omega])
      have hvGe4 : tagR4 hVal ≤ v := by unfold tagR4; omega
      rw [List.nil_append] at evArm3
      simp only [callE, vE, Aiur.Generic.Expr.map, List.map] at evArm3
      obtain ⟨_, _, _, _, _, _, _, _, eFs, eH, eV, eT, cal48⟩ := evalExpr_call4_inv evArm3
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase3, envBase]; rfl) eFs
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase3, envBase]; rfl) eH
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase3, envBase]; rfl) eV
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase3, envBase]; rfl) eT
      exact eval_write_tag_wide48 fc w hh hfs hvGe4 hvHi htail cal48

/-- Soundness of `IxCodec::write_tag_tail` (rungs 1..5: `tagR1 hVal ≤ v < 2^56`). -/
private theorem eval_write_tag_tail (fc : FieldCompatible F) {world : World F} (w : CodecPrimWorld world)
    {fshift hVal v : Nat} (hh : hVal ≤ 64) (hfs : fshift + 3 * hVal + 3 < 256)
    (hvLo : tagR1 hVal ≤ v) (hvHi : v < natLimit)
    {tailBs : List UInt8} {tailPtr r : SourceValue F} {h h' : Heap F}
    (htail : ByteStreamRel h tailBs tailPtr)
    (ev : EvalFn world "IxCodec::write_tag_tail"
      [.field (fshift : F), .field (hVal : F), .field (v : F), tailPtr] h r h') :
    Heap.Extends h h' ∧ ByteStreamRel h' (encodeTagN fshift hVal v ++ tailBs) r := by
  have hfn := codecWorld_hasFn w "IxCodec::write_tag_tail" ["fshift", "h", "v", "tail"]
    (codecWriteTagTailBody codecQual byteTyF) (by simp [expectedCodecPrimFnsNat])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_elabBody rfl) ev
  simp only [codecWriteTagTailBody] at body
  let envBase : Environment F Nat :=
    [("fshift", .field (fshift : F)), ("h", .field (hVal : F)), ("v", .field (v : F)), ("tail", tailPtr)]
  have hr1Sub : ∀ (pfx : Environment F Nat), (∀ p ∈ pfx, p.1 ≠ "v" ∧ p.1 ≠ "h") →
      ∀ h1 rv h2, EvalExpr world [] (pfx ++ envBase)
        (elabBody (subE (vE "v") (mulE (litE 2) (vE "h")))) h1 rv h2 →
      rv = .field ((v - tagR1 hVal : Nat) : F) ∧ h2 = h1 := by
    intro pfx hpfx h1 rv h2 e
    simp only [subE, mulE, litE, vE, Aiur.Generic.Expr.map] at e
    obtain ⟨_, _, _, eV, e2h, opS⟩ := evalExpr_binary_inv e
    have hV : (pfx ++ envBase).find? (·.1 == "v") = some ("v", .field (v : F)) := by
      rw [find?_append_not_mem (fun p hp => (hpfx p hp).1)]; simp [envBase]
    have hH : (pfx ++ envBase).find? (·.1 == "h") = some ("h", .field (hVal : F)) := by
      rw [find?_append_not_mem (fun p hp => (hpfx p hp).2)]; simp [envBase]
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hV eV
    obtain ⟨_, _, _, c2, eh, om⟩ := evalExpr_binary_inv e2h
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c2; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hH eh
    obtain rfl := binop_mul om; obtain rfl := binop_sub opS
    have hr1 : ((2 : Nat) : F) * (hVal : F) = (tagR1 hVal : F) := by unfold tagR1; push_cast; rfl
    rw [hr1, Nat.cast_sub hvLo]; exact ⟨rfl, rfl⟩
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hEq1F, evM1⟩ :=
    evalExpr_decompose56E_inv fc w.base hr1Sub body
  have hd1Eq : v - tagR1 hVal = b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 +
      4294967296 * b4 + 1099511627776 * b5 + 281474976710656 * b6 :=
    fc.natCast_inj56 (by omega) (packLE_7_lt b0 b1 b2 b3 b4 b5 b6 hb0 hb1 hb2 hb3 hb4 hb5 hb6) hEq1F
  have hnot1 : ¬(v < tagR1 hVal) := by omega
  simp only [matchE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evM1
  obtain ⟨vsum, _, _, _, evSum, hsel, evArm⟩ := evalExpr_match_inv evM1
  obtain ⟨rfl, rfl⟩ := evalExpr_sumVars_inv ["h2", "h3", "h4", "h5", "h6"] [b2, b3, b4, b5, b6] (by simp) rfl
    (fun i hi => by
      rcases i with _ | _ | _ | _ | _ | _
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp only [List.length_cons, List.length_nil] at hi; omega) evSum
  rcases selectArm_lit_step hsel with ⟨hsum0F, rfl, rfl⟩ | ⟨hsumNzF, hselW⟩
  · have hsum0 : b2 + b3 + b4 + b5 + b6 = 0 := by
      have := fc.natCast_inj (by simp; omega) (by omega) hsum0F; simp at this; omega
    rw [List.nil_append] at evArm
    obtain ⟨vlt, _, _, _, evLt, hselLt, evArmLt⟩ := evalExpr_match_inv evArm
    simp only [callE, vE, Aiur.Generic.Expr.map, List.map] at evLt
    obtain ⟨_, _, _, _, eB1, eH, calLt⟩ := evalExpr_call2_inv evLt
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eB1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase]; rfl) eH
    obtain ⟨rfl, a, b, ha, hb, haEq, hbEq, rfl⟩ := w.base.u8_raw_lt _ _ _ _ _ calLt
    have ha' : a = b1 := fc.natCast_inj (by omega) (by omega) (Value.field.inj haEq).symm
    have hb' : b = hVal := fc.natCast_inj (by omega) (by omega) (Value.field.inj hbEq).symm
    subst a b
    rcases selectArm_lit_step hselLt with ⟨hltF, rfl, rfl⟩ | ⟨hgeF, hselLtW⟩
    · have hb1Lt : b1 < hVal := by
        by_contra hnot; simp only [hnot, ↓reduceIte, Nat.cast_zero, Nat.cast_one] at hltF; exact zero_ne_one hltF
      have hvLt2 : v < tagR2 hVal := by unfold tagR2 tagR1 at *; omega
      simp only [encodeTagN, hnot1, hvLt2, ↓reduceIte]
      rw [List.nil_append] at evArmLt
      simp only [listConsE, callE, addE, mulE, litE, vE, Aiur.Generic.Expr.map, List.map] at evArmLt
      obtain ⟨vhdr, vtl1, _, hm1, evHdr, evCons1, rfl, rfl⟩ := evalExpr_listConsE_inv evArmLt
      obtain ⟨varg, _, evArg, calFF⟩ := evalExpr_call1_inv evHdr
      obtain ⟨_, _, _, eA, eB1', op2⟩ := evalExpr_binary_inv evArg
      obtain ⟨_, _, _, eFs, e2h, op1⟩ := evalExpr_binary_inv eA
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase]; rfl) eFs
      obtain ⟨_, _, _, c2, eH', om2⟩ := evalExpr_binary_inv e2h
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c2; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase]; rfl) eH'
      obtain rfl := binop_mul om2; obtain rfl := binop_add op1
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eB1'; obtain rfl := binop_add op2
      obtain ⟨rfl, rfl, hdrN, hhdrLt, hhdrEq⟩ := w.base.u8_from_field _ _ _ _ calFF
      have hcast : ((fshift : F) + ((2 : Nat) : F) * (hVal : F)) + (b1 : F) =
          ((fshift + tagR1 hVal + b1 : Nat) : F) := by unfold tagR1; push_cast; ring
      have hhdrId : hdrN = fshift + tagR1 hVal + b1 := by
        rw [hcast] at hhdrEq
        exact fc.natCast_inj (by omega) (by unfold tagR1; omega) (Value.field.inj hhdrEq).symm
      subst hhdrId
      obtain ⟨vu0, vtl2, _, hm2, evU0, evT, rfl, rfl⟩ := evalExpr_listConsE_inv evCons1
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evU0
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase]; rfl) evT
      have hdiv : (v - tagR1 hVal) / 256 = b1 := by omega
      have hmod : (v - tagR1 hVal) % 256 = b0 := by omega
      rw [hdiv, hmod]
      have hRel1 := ByteStreamRel.allocCons (b := UInt8.ofNat b0) htail
      rw [bv_ofNat hb0] at hRel1
      have hRel0 := ByteStreamRel.allocCons (b := UInt8.ofNat (fshift + tagR1 hVal + b1)) hRel1
      rw [bv_ofNat (by unfold tagR1; omega : fshift + tagR1 hVal + b1 < 256)] at hRel0
      refine ⟨(Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _), ?_⟩
      rw [hcast]
      simpa only [List.cons_append, List.nil_append] using hRel0
    · obtain ⟨rfl, rfl⟩ := selectArm_wild_only hselLtW
      have hb1Ge : hVal ≤ b1 := by
        by_contra hlt; have hlt' : b1 < hVal := by omega
        simp only [hlt', ↓reduceIte, Nat.cast_one] at hgeF; exact hgeF rfl
      have hvGe2 : tagR2 hVal ≤ v := by unfold tagR2 tagR1 at *; omega
      rw [List.nil_append] at evArmLt
      simp only [callE, vE, Aiur.Generic.Expr.map, List.map] at evArmLt
      obtain ⟨_, _, _, _, _, _, _, _, eFs, eH', eV, eT, calW⟩ := evalExpr_call4_inv evArmLt
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase]; rfl) eFs
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase]; rfl) eH'
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase]; rfl) eV
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase]; rfl) eT
      exact eval_write_tag_wide fc w hh hfs hvGe2 hvHi htail calW
  · obtain ⟨rfl, rfl⟩ := selectArm_wild_only hselW
    have hsumNz : b2 + b3 + b4 + b5 + b6 ≠ 0 := by
      intro h0; exact hsumNzF (by rw [show [b2, b3, b4, b5, b6].sum = 0 by simp; omega])
    have hvGe2 : tagR2 hVal ≤ v := by unfold tagR2 tagR1 at *; omega
    rw [List.nil_append] at evArm
    simp only [callE, vE, Aiur.Generic.Expr.map, List.map] at evArm
    obtain ⟨_, _, _, _, _, _, _, _, eFs, eH', eV, eT, calW⟩ := evalExpr_call4_inv evArm
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase]; rfl) eFs
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase]; rfl) eH'
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase]; rfl) eV
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [envBase]; rfl) eT
    exact eval_write_tag_wide fc w hh hfs hvGe2 hvHi htail calW

/-- **Certified soundness of `IxCodec::write_tag0`**: enforces `v < 2^56` and prepends the
canonical `TagN(0)` encoding onto `tail` (1 row on `v < 128`). -/
theorem eval_write_tag0 (fc : FieldCompatible F) {world : World F} (w : CodecPrimWorld world)
    {tailBs : List UInt8} {vv tailPtr r : SourceValue F} {h h' : Heap F}
    (htail : ByteStreamRel h tailBs tailPtr)
    (ev : EvalFn world "IxCodec::write_tag0" [vv, tailPtr] h r h') :
    ∃ v : Nat, v < natLimit ∧ vv = .field (v : F) ∧
      Heap.Extends h h' ∧ ByteStreamRel h' (encodeTagN0 v ++ tailBs) r := by
  have hfn := codecWorld_hasFn w "IxCodec::write_tag0" ["v", "tail"]
    (codecWriteTag0Body codecQual byteTyF) (by simp [expectedCodecPrimFnsNat])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_elabBody rfl) ev
  -- Extract field value of `vv` directly from `decompose56E`
  simp only [codecWriteTag0Body, decompose56E, seqE, callE, vE, litE, matchE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨vh0, vh1, vh2, vh3, vh4, vh5, vh6, vh7, _, evH, k0⟩ := evalExpr_let_array8_inv body
  obtain ⟨_, evKey⟩ := evalExpr_hint_inv evH
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evKey
  obtain ⟨vu0, vu1, _, ev01, k1⟩ := evalExpr_let_tuple2_inv k0
  obtain ⟨_, _, _, _, ea0, ea1, c01⟩ := evalExpr_call2_inv ev01
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea0; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea1
  obtain ⟨ht01, rfl, b0, b1, hb0, hb1, rfl, rfl⟩ := w.base.u8_from_fields _ _ _ _ _ c01
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht01; obtain ⟨rfl, rfl⟩ := ht01
  obtain ⟨vu2, vu3, _, ev23, k2⟩ := evalExpr_let_tuple2_inv k1
  obtain ⟨_, _, _, _, ea2, ea3, c23⟩ := evalExpr_call2_inv ev23
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea2; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea3
  obtain ⟨ht23, rfl, b2, b3, hb2, hb3, rfl, rfl⟩ := w.base.u8_from_fields _ _ _ _ _ c23
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht23; obtain ⟨rfl, rfl⟩ := ht23
  obtain ⟨vu4, vu5, _, ev45, k3⟩ := evalExpr_let_tuple2_inv k2
  obtain ⟨_, _, _, _, ea4, ea5, c45⟩ := evalExpr_call2_inv ev45
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea4; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea5
  obtain ⟨ht45, rfl, b4, b5, hb4, hb5, rfl, rfl⟩ := w.base.u8_from_fields _ _ _ _ _ c45
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht45; obtain ⟨rfl, rfl⟩ := ht45
  obtain ⟨vu6, vu7, _, ev67, k4⟩ := evalExpr_let_tuple2_inv k3
  obtain ⟨_, _, _, _, ea6, ea7, c67⟩ := evalExpr_call2_inv ev67
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea6; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea7
  obtain ⟨ht67, rfl, b6, b7, hb6, hb7, rfl, rfl⟩ := w.base.u8_from_fields _ _ _ _ _ c67
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht67; obtain ⟨rfl, rfl⟩ := ht67
  obtain ⟨_, _, evAz, k5⟩ := evalExpr_let_wildcard_inv k4
  obtain ⟨_, _, _, elz, erz, hzeq, _⟩ := evalExpr_assertEq_inv evAz
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) elz; obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv erz
  have hb7z : b7 = 0 := fc.natCast_inj (by omega) (by omega) (Value.field.inj hzeq); subst hb7z
  obtain ⟨_, _, evAr, evM⟩ := evalExpr_let_wildcard_inv k5
  obtain ⟨_, _, _, elr, err, hveq, _⟩ := evalExpr_assertEq_inv evAr
  obtain ⟨rfl, rfl⟩ := evalExpr_pack7F_raw (by simp; rfl) (by simp; rfl) (by simp; rfl)
    (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl) elr
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) err
  set v : Nat := b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 +
    4294967296 * b4 + 1099511627776 * b5 + 281474976710656 * b6
  have hvLt : v < natLimit := packLE_7_lt b0 b1 b2 b3 b4 b5 b6 hb0 hb1 hb2 hb3 hb4 hb5 hb6
  obtain ⟨vsum, _, _, _, evSum, hsel, evArm⟩ := evalExpr_match_inv evM
  obtain ⟨rfl, rfl⟩ := evalExpr_sumVars_inv ["h1", "h2", "h3", "h4", "h5", "h6"]
    [b1, b2, b3, b4, b5, b6] (by simp) rfl
    (fun i hi => by
      rcases i with _ | _ | _ | _ | _ | _ | _
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp only [List.length_cons, List.length_nil] at hi; omega) evSum
  rcases selectArm_lit_step hsel with ⟨hsum0F, rfl, rfl⟩ | ⟨hsumNzF, hselW⟩
  · have hsum0 : b1 + b2 + b3 + b4 + b5 + b6 = 0 := by
      have := fc.natCast_inj (by simp; omega) (by omega) hsum0F; simp at this; omega
    rw [List.nil_append] at evArm
    obtain ⟨vlt, _, _, _, evLt, hselLt, evArmLt⟩ := evalExpr_match_inv evArm
    obtain ⟨_, _, _, _, eB0, e128, calLt⟩ := evalExpr_call2_inv evLt
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eB0; obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e128
    obtain ⟨rfl, a, b, ha, hb, haEq, hbEq, rfl⟩ := w.base.u8_raw_lt _ _ _ _ _ calLt
    have ha' : a = b0 := fc.natCast_inj (by omega) (by omega) (Value.field.inj haEq).symm
    have hb' : b = 128 := fc.natCast_inj (by omega) (by omega) (Value.field.inj hbEq).symm
    subst a b
    rcases selectArm_lit_step hselLt with ⟨hltF, rfl, rfl⟩ | ⟨hgeF, hselLtW⟩
    · have hb0Lt : b0 < 128 := by
        by_contra hnot; simp only [hnot, ↓reduceIte, Nat.cast_zero, Nat.cast_one] at hltF; exact zero_ne_one hltF
      have hvEqB0 : v = b0 := by omega
      rw [List.nil_append] at evArmLt
      simp only [listConsE, Aiur.Generic.Expr.map, List.map] at evArmLt
      obtain ⟨vu0, vtl, _, hm, evU0, evT, rfl, rfl⟩ := evalExpr_listConsE_inv evArmLt
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evU0
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evT
      refine ⟨v, hvLt, hveq.symm, Heap.Extends.snoc _ _, ?_⟩
      have hRel := ByteStreamRel.allocCons (b := UInt8.ofNat b0) htail
      simpa [encodeTagN0, encodeTagN, tagR1, hvEqB0, hb0Lt, List.cons_append, bv_ofNat hb0] using hRel
    · obtain ⟨rfl, rfl⟩ := selectArm_wild_only hselLtW
      have hb0Ge : 128 ≤ b0 := by
        by_contra hlt; have hlt' : b0 < 128 := by omega
        simp only [hlt', ↓reduceIte, Nat.cast_one] at hgeF; exact hgeF rfl
      have hvGe : tagR1 64 ≤ v := by unfold tagR1; omega
      rw [List.nil_append] at evArmLt
      obtain ⟨_, _, _, _, _, _, _, _, e0, e64, eV, eT, calTail⟩ := evalExpr_call4_inv evArmLt
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0; obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e64
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eV; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eT
      rw [← hveq] at calTail
      obtain ⟨ext, hRel⟩ := eval_write_tag_tail fc w (fshift := 0) (hVal := 64) (by omega) (by omega) hvGe hvLt htail calTail
      exact ⟨v, hvLt, hveq.symm, ext, hRel⟩
  · obtain ⟨rfl, rfl⟩ := selectArm_wild_only hselW
    have hsumNz : b1 + b2 + b3 + b4 + b5 + b6 ≠ 0 := by
      intro h0; exact hsumNzF (by rw [show [b1, b2, b3, b4, b5, b6].sum = 0 by simp; omega])
    have hvGe : tagR1 64 ≤ v := by unfold tagR1; omega
    rw [List.nil_append] at evArm
    obtain ⟨_, _, _, _, _, _, _, _, e0, e64, eV, eT, calTail⟩ := evalExpr_call4_inv evArm
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0; obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e64
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eV; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eT
    rw [← hveq] at calTail
    obtain ⟨ext, hRel⟩ := eval_write_tag_tail fc w (fshift := 0) (hVal := 64) (by omega) (by omega) hvGe hvLt htail calTail
    exact ⟨v, hvLt, hveq.symm, ext, hRel⟩

/-- **Certified soundness of `IxCodec::write_tag4`**: enforces `flag < 16` and `v < 2^56` and
prepends the canonical `TagN(4)` encoding onto `tail` (1 row on `v < 8`). -/
theorem eval_write_tag4 (fc : FieldCompatible F) {world : World F} (w : CodecPrimWorld world)
    {tailBs : List UInt8} {vflag vv tailPtr r : SourceValue F} {h h' : Heap F}
    (htail : ByteStreamRel h tailBs tailPtr)
    (ev : EvalFn world "IxCodec::write_tag4" [vflag, vv, tailPtr] h r h') :
    ∃ flag v : Nat, flag < 16 ∧ v < natLimit ∧ vflag = .field (flag : F) ∧ vv = .field (v : F) ∧
      Heap.Extends h h' ∧ ByteStreamRel h' (encodeTagN4 flag v ++ tailBs) r := by
  have hfn := codecWorld_hasFn w "IxCodec::write_tag4" ["flag", "v", "tail"]
    (codecWriteTag4Body codecQual byteTyF) (by simp [expectedCodecPrimFnsNat])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_elabBody rfl) ev
  simp only [codecWriteTag4Body, seqE, letE, callE, vE, litE, mulE, addE, decompose56E, matchE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  -- Assert raw_lt(flag, 16) == 1
  obtain ⟨_, _, evAf, kFs⟩ := evalExpr_let_wildcard_inv body
  obtain ⟨vlf, vrf, _, elf, erf, hfeq, _⟩ := evalExpr_assertEq_inv evAf
  obtain ⟨_, _, _, _, eFl, e16, calLtF⟩ := evalExpr_call2_inv elf
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eFl; obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e16
  obtain ⟨rfl, flag, b16, hflagB, hb16, rfl, h16Eq, rfl⟩ := w.base.u8_raw_lt _ _ _ _ _ calLtF
  have hb16' : b16 = 16 := fc.natCast_inj (by omega) (by omega) (Value.field.inj h16Eq).symm; subst hb16'
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv erf
  have hflagLt : flag < 16 := by
    by_contra hnot; simp only [hnot, ↓reduceIte, Nat.cast_zero, Nat.cast_one] at hfeq
    exact zero_ne_one (Value.field.inj hfeq)
  -- let fshift = 16 * flag
  obtain ⟨vfs, _, evFs, kDec⟩ := evalExpr_let_bind_inv kFs
  obtain ⟨_, _, _, c16, eFl2, om16⟩ := evalExpr_binary_inv evFs
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c16; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eFl2
  obtain rfl := binop_mul om16
  have hfsCast : ((16 : Nat) : F) * (flag : F) = ((16 * flag : Nat) : F) := by push_cast; rfl
  rw [hfsCast] at kDec
  -- Decompose v < 2^56
  obtain ⟨vh0, vh1, vh2, vh3, vh4, vh5, vh6, vh7, _, evH, k0⟩ := evalExpr_let_array8_inv kDec
  obtain ⟨_, evKey⟩ := evalExpr_hint_inv evH
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evKey
  obtain ⟨vu0, vu1, _, ev01, k1⟩ := evalExpr_let_tuple2_inv k0
  obtain ⟨_, _, _, _, ea0, ea1, c01⟩ := evalExpr_call2_inv ev01
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea0; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea1
  obtain ⟨ht01, rfl, b0, b1, hb0, hb1, rfl, rfl⟩ := w.base.u8_from_fields _ _ _ _ _ c01
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht01; obtain ⟨rfl, rfl⟩ := ht01
  obtain ⟨vu2, vu3, _, ev23, k2⟩ := evalExpr_let_tuple2_inv k1
  obtain ⟨_, _, _, _, ea2, ea3, c23⟩ := evalExpr_call2_inv ev23
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea2; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea3
  obtain ⟨ht23, rfl, b2, b3, hb2, hb3, rfl, rfl⟩ := w.base.u8_from_fields _ _ _ _ _ c23
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht23; obtain ⟨rfl, rfl⟩ := ht23
  obtain ⟨vu4, vu5, _, ev45, k3⟩ := evalExpr_let_tuple2_inv k2
  obtain ⟨_, _, _, _, ea4, ea5, c45⟩ := evalExpr_call2_inv ev45
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea4; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea5
  obtain ⟨ht45, rfl, b4, b5, hb4, hb5, rfl, rfl⟩ := w.base.u8_from_fields _ _ _ _ _ c45
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht45; obtain ⟨rfl, rfl⟩ := ht45
  obtain ⟨vu6, vu7, _, ev67, k4⟩ := evalExpr_let_tuple2_inv k3
  obtain ⟨_, _, _, _, ea6, ea7, c67⟩ := evalExpr_call2_inv ev67
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea6; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea7
  obtain ⟨ht67, rfl, b6, b7, hb6, hb7, rfl, rfl⟩ := w.base.u8_from_fields _ _ _ _ _ c67
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht67; obtain ⟨rfl, rfl⟩ := ht67
  obtain ⟨_, _, evAz, k5⟩ := evalExpr_let_wildcard_inv k4
  obtain ⟨_, _, _, elz, erz, hzeq, _⟩ := evalExpr_assertEq_inv evAz
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) elz; obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv erz
  have hb7z : b7 = 0 := fc.natCast_inj (by omega) (by omega) (Value.field.inj hzeq); subst hb7z
  obtain ⟨_, _, evAr, evM⟩ := evalExpr_let_wildcard_inv k5
  obtain ⟨_, _, _, elr, err, hveq, _⟩ := evalExpr_assertEq_inv evAr
  obtain ⟨rfl, rfl⟩ := evalExpr_pack7F_raw (by simp; rfl) (by simp; rfl) (by simp; rfl)
    (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl) elr
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) err
  set v : Nat := b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 +
    4294967296 * b4 + 1099511627776 * b5 + 281474976710656 * b6
  have hvLt : v < natLimit := packLE_7_lt b0 b1 b2 b3 b4 b5 b6 hb0 hb1 hb2 hb3 hb4 hb5 hb6
  obtain ⟨vsum, _, _, _, evSum, hsel, evArm⟩ := evalExpr_match_inv evM
  obtain ⟨rfl, rfl⟩ := evalExpr_sumVars_inv ["h1", "h2", "h3", "h4", "h5", "h6"]
    [b1, b2, b3, b4, b5, b6] (by simp) rfl
    (fun i hi => by
      rcases i with _ | _ | _ | _ | _ | _ | _
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp only [List.length_cons, List.length_nil] at hi; omega) evSum
  rcases selectArm_lit_step hsel with ⟨hsum0F, rfl, rfl⟩ | ⟨hsumNzF, hselW⟩
  · have hsum0 : b1 + b2 + b3 + b4 + b5 + b6 = 0 := by
      have := fc.natCast_inj (by simp; omega) (by omega) hsum0F; simp at this; omega
    rw [List.nil_append] at evArm
    obtain ⟨vlt, _, _, _, evLt, hselLt, evArmLt⟩ := evalExpr_match_inv evArm
    obtain ⟨_, _, _, _, eB0, e8, calLt⟩ := evalExpr_call2_inv evLt
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eB0; obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e8
    obtain ⟨rfl, a, b, ha, hb, haEq, hbEq, rfl⟩ := w.base.u8_raw_lt _ _ _ _ _ calLt
    have ha' : a = b0 := fc.natCast_inj (by omega) (by omega) (Value.field.inj haEq).symm
    have hb' : b = 8 := fc.natCast_inj (by omega) (by omega) (Value.field.inj hbEq).symm
    subst a b
    rcases selectArm_lit_step hselLt with ⟨hltF, rfl, rfl⟩ | ⟨hgeF, hselLtW⟩
    · have hb0Lt : b0 < 8 := by
        by_contra hnot; simp only [hnot, ↓reduceIte, Nat.cast_zero, Nat.cast_one] at hltF; exact zero_ne_one hltF
      have hvEqB0 : v = b0 := by omega
      rw [List.nil_append] at evArmLt
      simp only [listConsE, Aiur.Generic.Expr.map, List.map] at evArmLt
      obtain ⟨vhdr, vtl, _, hm, evHdr, evT, rfl, rfl⟩ := evalExpr_listConsE_inv evArmLt
      obtain ⟨varg, _, evArg, calFF⟩ := evalExpr_call1_inv evHdr
      obtain ⟨_, _, _, eFs, eH0, opA⟩ := evalExpr_binary_inv evArg
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eFs
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eH0
      obtain rfl := binop_add opA
      obtain ⟨rfl, rfl, hdrN, hhdrLt, hhdrEq⟩ := w.base.u8_from_field _ _ _ _ calFF
      have hcast : (16 : F) * (flag : F) + (b0 : F) = ((16 * flag + b0 : Nat) : F) := by push_cast; rfl
      have hhdrId : hdrN = 16 * flag + b0 := by
        rw [hcast] at hhdrEq
        exact fc.natCast_inj (by omega) (by omega) (Value.field.inj hhdrEq).symm
      subst hhdrId
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evT
      refine ⟨flag, v, hflagLt, hvLt, rfl, hveq.symm, Heap.Extends.snoc _ _, ?_⟩
      rw [hcast]
      have hRel := ByteStreamRel.allocCons (b := UInt8.ofNat (16 * flag + b0)) htail
      rw [bv_ofNat (by omega : 16 * flag + b0 < 256)] at hRel
      simp only [encodeTagN4, encodeTagN, tagR1, hvEqB0, hb0Lt, ↓reduceIte, List.cons_append, List.nil_append]
      exact hRel
    · obtain ⟨rfl, rfl⟩ := selectArm_wild_only hselLtW
      have hb0Ge : 8 ≤ b0 := by
        by_contra hlt; have hlt' : b0 < 8 := by omega
        simp only [hlt', ↓reduceIte, Nat.cast_one] at hgeF; exact hgeF rfl
      have hvGe : tagR1 4 ≤ v := by unfold tagR1; omega
      rw [List.nil_append] at evArmLt
      obtain ⟨_, _, _, _, _, _, _, _, eFs, e4, eV, eT, calTail⟩ := evalExpr_call4_inv evArmLt
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eFs; obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e4
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eV; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eT
      rw [← hveq, show (16 : F) * (flag : F) = ((16 * flag : Nat) : F) by push_cast; rfl] at calTail
      dsimp only [codecQual] at calTail
      obtain ⟨ext, hRel⟩ := eval_write_tag_tail fc w (fshift := 16 * flag) (hVal := 4)
        (by omega) (by omega) hvGe hvLt htail calTail
      exact ⟨flag, v, hflagLt, hvLt, rfl, hveq.symm, ext, hRel⟩
  · obtain ⟨rfl, rfl⟩ := selectArm_wild_only hselW
    have hsumNz : b1 + b2 + b3 + b4 + b5 + b6 ≠ 0 := by
      intro h0; exact hsumNzF (by rw [show [b1, b2, b3, b4, b5, b6].sum = 0 by simp; omega])
    have hvGe : tagR1 4 ≤ v := by unfold tagR1; omega
    rw [List.nil_append] at evArm
    obtain ⟨_, _, _, _, _, _, _, _, eFs, e4, eV, eT, calTail⟩ := evalExpr_call4_inv evArm
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eFs; obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e4
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eV; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eT
    rw [← hveq, show (16 : F) * (flag : F) = ((16 * flag : Nat) : F) by push_cast; rfl] at calTail
    dsimp only [codecQual] at calTail
    obtain ⟨ext, hRel⟩ := eval_write_tag_tail fc w (fshift := 16 * flag) (hVal := 4)
      (by omega) (by omega) hvGe hvLt htail calTail
    exact ⟨flag, v, hflagLt, hvLt, rfl, hveq.symm, ext, hRel⟩

/-- **Certified soundness of `IxCodec::split_56_8_to_32_32`**: enforces `lo56 < 2^56` and
`hi8 < 256` and returns exact `(lo32, hi32)` with zero heap mutation. -/
theorem eval_split_56_8_to_32_32 {world : World F} (w : CodecPrimWorld world)
    {vlo vhi r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "IxCodec::split_56_8_to_32_32" [vlo, vhi] h r h') :
    h' = h ∧ ∃ lo56 hi8 : Nat, lo56 < natLimit ∧ hi8 < 256 ∧
      vlo = .field (lo56 : F) ∧ vhi = .field (hi8 : F) ∧
      r = .tuple [.field (((lo56 + natLimit * hi8) % 4294967296 : Nat) : F),
                  .field (((lo56 + natLimit * hi8) / 4294967296 : Nat) : F)] := by
  have hfn := codecWorld_hasFn w "IxCodec::split_56_8_to_32_32" ["lo56", "hi8"]
    codecSplit568To3232Body (by simp [expectedCodecPrimFnsNat])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_elabBody rfl) ev
  simp only [codecSplit568To3232Body, seqE, callE, vE, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨vh0, vh1, vh2, vh3, vh4, vh5, vh6, vh7, _, evH, k0⟩ := evalExpr_let_array8_inv body
  obtain ⟨_, evKey⟩ := evalExpr_hint_inv evH
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evKey
  obtain ⟨vu0, vu1, _, ev01, k1⟩ := evalExpr_let_tuple2_inv k0
  obtain ⟨_, _, _, _, ea0, ea1, c01⟩ := evalExpr_call2_inv ev01
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea0; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea1
  obtain ⟨ht01, rfl, b0, b1, hb0, hb1, rfl, rfl⟩ := w.base.u8_from_fields _ _ _ _ _ c01
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht01; obtain ⟨rfl, rfl⟩ := ht01
  obtain ⟨vu2, vu3, _, ev23, k2⟩ := evalExpr_let_tuple2_inv k1
  obtain ⟨_, _, _, _, ea2, ea3, c23⟩ := evalExpr_call2_inv ev23
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea2; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea3
  obtain ⟨ht23, rfl, b2, b3, hb2, hb3, rfl, rfl⟩ := w.base.u8_from_fields _ _ _ _ _ c23
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht23; obtain ⟨rfl, rfl⟩ := ht23
  obtain ⟨vu4, vu5, _, ev45, k3⟩ := evalExpr_let_tuple2_inv k2
  obtain ⟨_, _, _, _, ea4, ea5, c45⟩ := evalExpr_call2_inv ev45
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea4; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea5
  obtain ⟨ht45, rfl, b4, b5, hb4, hb5, rfl, rfl⟩ := w.base.u8_from_fields _ _ _ _ _ c45
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht45; obtain ⟨rfl, rfl⟩ := ht45
  obtain ⟨vu6, vu7, _, ev67, k4⟩ := evalExpr_let_tuple2_inv k3
  obtain ⟨_, _, _, _, ea6, eaHi, c67⟩ := evalExpr_call2_inv ev67
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea6; obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eaHi
  obtain ⟨ht67, rfl, b6, hi8, hb6, hhi8, rfl, rfl⟩ := w.base.u8_from_fields _ _ _ _ _ c67
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht67; obtain ⟨rfl, rfl⟩ := ht67
  obtain ⟨_, _, evEq, evOut⟩ := evalExpr_let_wildcard_inv k4
  obtain ⟨_, _, _, el, er, hloEq, _⟩ := evalExpr_assertEq_inv evEq
  obtain ⟨rfl, rfl⟩ := evalExpr_pack7F_raw (by simp; rfl) (by simp; rfl) (by simp; rfl)
    (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl) el
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) er
  obtain ⟨vlo32, vhi32, _, eLo, eHi, rfl⟩ := evalExpr_tuple2_inv evOut
  obtain ⟨rfl, rfl⟩ := evalExpr_pack4F_raw (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl) eLo
  obtain ⟨rfl, rfl⟩ := evalExpr_pack4F_raw (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl) eHi
  let lo56 := b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 +
    4294967296 * b4 + 1099511627776 * b5 + 281474976710656 * b6
  have hloLt : lo56 < natLimit := packLE_7_lt b0 b1 b2 b3 b4 b5 b6 hb0 hb1 hb2 hb3 hb4 hb5 hb6
  have hsp := split56_to_32_32 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hhi8
  dsimp only at hsp
  refine ⟨rfl, lo56, hi8, hloLt, hhi8, hloEq.symm, rfl, ?_⟩
  rw [hsp.2.2.1, hsp.2.2.2]

end ChipSoundness

/-! ## Section 5: Bundled `CodecPrimContracts` & Concrete Multi-Field Instantiations -/

section BundledContracts

variable {F : Type} [Field F] [DecidableEq F]

/-- Bundled operational `EvalFn` contracts for all public `IxCodec::*` codec precompile chips
over `WitnessIO.ByteStreamRel`. -/
structure CodecPrimContracts (world : World F) : Prop where
  read_tag0 : ∀ bs sPtr h r h', ByteStreamRel h bs sPtr →
    EvalFn world "IxCodec::read_tag0" [sPtr] h r h' →
    h' = h ∧
    match decodeTagN0 bs with
    | some (v, restBs) =>
      v < u64Limit ∧ ∃ restPtr, ByteStreamRel h restBs restPtr ∧
        r = .tuple [.field (1 : F), .field ((split56 v).1 : F), .field ((split56 v).2 : F), restPtr]
    | none => r = .tuple [.field (0 : F), .field (0 : F), .field (0 : F), sPtr]
  read_tag2 : ∀ bs sPtr h r h', ByteStreamRel h bs sPtr →
    EvalFn world "IxCodec::read_tag2" [sPtr] h r h' →
    h' = h ∧
    match decodeTagN2 bs with
    | some (flag, v, restBs) =>
      flag < 4 ∧ v < u64Limit ∧ ∃ restPtr, ByteStreamRel h restBs restPtr ∧
        r = .tuple [.field (1 : F), .field (flag : F),
                    .field ((split56 v).1 : F), .field ((split56 v).2 : F), restPtr]
    | none => r = .tuple [.field (0 : F), .field (0 : F), .field (0 : F), .field (0 : F), sPtr]
  read_tag4 : ∀ bs sPtr h r h', ByteStreamRel h bs sPtr →
    EvalFn world "IxCodec::read_tag4" [sPtr] h r h' →
    h' = h ∧
    match decodeTagN4 bs with
    | some (flag, v, restBs) =>
      flag < 16 ∧ v < u64Limit ∧ ∃ restPtr, ByteStreamRel h restBs restPtr ∧
        r = .tuple [.field (1 : F), .field (flag : F),
                    .field ((split56 v).1 : F), .field ((split56 v).2 : F), restPtr]
    | none => r = .tuple [.field (0 : F), .field (0 : F), .field (0 : F), .field (0 : F), sPtr]
  read_u64_le : ∀ n bs sPtr h r h', n < natLimit → ByteStreamRel h bs sPtr →
    EvalFn world "IxCodec::read_u64_le" [.field (n : F), sPtr] h r h' →
    h' = h ∧
    match decodeU64LE n bs with
    | some (v, restBs) =>
      v < u64Limit ∧ ∃ restPtr, ByteStreamRel h restBs restPtr ∧
        r = .tuple [.field (1 : F), .field ((split56 v).1 : F), .field ((split56 v).2 : F), restPtr]
    | none => r = .tuple [.field (0 : F), .field (0 : F), .field (0 : F), sPtr]
  read_addr32 : ∀ bs sPtr h r h', ByteStreamRel h bs sPtr →
    EvalFn world "IxCodec::read_addr32" [sPtr] h r h' →
    h' = h ∧
    match decodeAddr32 bs with
    | some (ws, restBs) =>
      ws.length = 8 ∧ (∀ x ∈ ws, x < 4294967296) ∧
      ∃ restPtr, ByteStreamRel h restBs restPtr ∧
        r = .tuple [.field (1 : F), .tuple (ws.map fun x => .field (x : F)), restPtr]
    | none => r = .tuple [.field (0 : F), .tuple (List.replicate 8 (.field (0 : F))), sPtr]
  read_bytes_slice : ∀ n bs sPtr h r h', n < natLimit → ByteStreamRel h bs sPtr →
    EvalFn world "IxCodec::read_bytes_slice" [.field (n : F), sPtr] h r h' →
    Heap.Extends h h' ∧
    match takeBytesSlice n bs with
    | some (sliceBs, restBs) =>
      ∃ slicePtr restPtr, ByteStreamRel h' sliceBs slicePtr ∧ ByteStreamRel h' restBs restPtr ∧
        r = .tuple [.field (1 : F), slicePtr, restPtr]
    | none =>
      ∃ emptyPtr, ByteStreamRel h' [] emptyPtr ∧ r = .tuple [.field (0 : F), emptyPtr, sPtr]
  skip_bytes_n : ∀ n bs sPtr h r h', n < natLimit → ByteStreamRel h bs sPtr →
    EvalFn world "IxCodec::skip_bytes_n" [.field (n : F), sPtr] h r h' →
    h' = h ∧
    match skipBytesN n bs with
    | some restBs => ∃ restPtr, ByteStreamRel h restBs restPtr ∧ r = .tuple [.field (1 : F), restPtr]
    | none => r = .tuple [.field (0 : F), sPtr]
  write_u32_le : ∀ tailBs vw tailPtr h r h', ByteStreamRel h tailBs tailPtr →
    EvalFn world "IxCodec::write_u32_le" [vw, tailPtr] h r h' →
    ∃ n : Nat, n < 4294967296 ∧ vw = .field (n : F) ∧
      Heap.Extends h h' ∧ ByteStreamRel h' (encodeU32LE n ++ tailBs) r
  write_tag0 : ∀ tailBs vv tailPtr h r h', ByteStreamRel h tailBs tailPtr →
    EvalFn world "IxCodec::write_tag0" [vv, tailPtr] h r h' →
    ∃ v : Nat, v < natLimit ∧ vv = .field (v : F) ∧
      Heap.Extends h h' ∧ ByteStreamRel h' (encodeTagN0 v ++ tailBs) r
  write_tag4 : ∀ tailBs vflag vv tailPtr h r h', ByteStreamRel h tailBs tailPtr →
    EvalFn world "IxCodec::write_tag4" [vflag, vv, tailPtr] h r h' →
    ∃ flag v : Nat, flag < 16 ∧ v < natLimit ∧ vflag = .field (flag : F) ∧ vv = .field (v : F) ∧
      Heap.Extends h h' ∧ ByteStreamRel h' (encodeTagN4 flag v ++ tailBs) r
  split_56_8_to_32_32 : ∀ vlo vhi h r h',
    EvalFn world "IxCodec::split_56_8_to_32_32" [vlo, vhi] h r h' →
    h' = h ∧ ∃ lo56 hi8 : Nat, lo56 < natLimit ∧ hi8 < 256 ∧
      vlo = .field (lo56 : F) ∧ vhi = .field (hi8 : F) ∧
      r = .tuple [.field (((lo56 + natLimit * hi8) % 4294967296 : Nat) : F),
                  .field (((lo56 + natLimit * hi8) / 4294967296 : Nat) : F)]

/-- Discharge `CodecPrimContracts` directly from `CodecPrimWorld` over any `FieldCompatible F`. -/
theorem CodecPrimContracts.ofWorld (fc : FieldCompatible F) {world : World F}
    (w : CodecPrimWorld world) : CodecPrimContracts world where
  read_tag0 := fun _ _ _ _ _ hbs ev => eval_read_tag0 fc w hbs ev
  read_tag2 := fun _ _ _ _ _ hbs ev => eval_read_tag2 fc w hbs ev
  read_tag4 := fun _ _ _ _ _ hbs ev => eval_read_tag4 fc w hbs ev
  read_u64_le := fun _ _ _ _ _ _ hn hbs ev => eval_read_u64_le fc w hn hbs ev
  read_addr32 := fun _ _ _ _ _ hbs ev => eval_read_addr32 w hbs ev
  read_bytes_slice := fun _ _ _ _ _ _ hn hbs ev => eval_read_bytes_slice fc w hn hbs ev
  skip_bytes_n := fun _ _ _ _ _ _ hn hbs ev => eval_skip_bytes_n fc w hn hbs ev
  write_u32_le := fun _ _ _ _ _ _ htail ev => eval_write_u32_le w htail ev
  write_tag0 := fun _ _ _ _ _ _ htail ev => eval_write_tag0 fc w htail ev
  write_tag4 := fun _ _ _ _ _ _ _ htail ev => eval_write_tag4 fc w htail ev
  split_56_8_to_32_32 := fun _ _ _ _ _ ev => eval_split_56_8_to_32_32 w ev

/-- **Top-level computable check → operational `CodecPrimContracts`** over any prime field
satisfying `FieldCompatible F`. -/
theorem CodecPrimContracts.ofCheck (fc : FieldCompatible F) {s : Generic.Source F}
    (h : checkCodecPrimWorld s = true) : CodecPrimContracts s.world :=
  CodecPrimContracts.ofWorld fc (codecPrimWorld_of_check h)

theorem fieldCompatible_bn254 : FieldCompatible Aiur.Library.Field.BN254.F :=
  FieldCompatible.of_charP Aiur.Library.Field.BN254.F Aiur.Library.Field.BN254.modulus (by decide)

theorem fieldCompatible_bls12381 : FieldCompatible Aiur.Library.Field.BLS12381.F :=
  FieldCompatible.of_charP Aiur.Library.Field.BLS12381.F Aiur.Library.Field.BLS12381.modulus (by decide)

/-- Concrete Goldilocks (`2^64 - 2^32 + 1`) instantiation of `CodecPrimContracts.ofCheck`. -/
theorem CodecPrimContracts.ofCheckGoldilocks {s : Generic.Source Aiur.Library.U32.Goldilocks.F}
    (h : checkCodecPrimWorld s = true) : CodecPrimContracts s.world :=
  CodecPrimContracts.ofCheck goldilocks_fieldCompatible h

/-- Concrete BN254 `Fr` instantiation of `CodecPrimContracts.ofCheck`. -/
theorem CodecPrimContracts.ofCheckBN254 {s : Generic.Source Aiur.Library.Field.BN254.F}
    (h : checkCodecPrimWorld s = true) : CodecPrimContracts s.world :=
  CodecPrimContracts.ofCheck fieldCompatible_bn254 h

/-- Concrete BLS12-381 `Fr` instantiation of `CodecPrimContracts.ofCheck`. -/
theorem CodecPrimContracts.ofCheckBLS12381 {s : Generic.Source Aiur.Library.Field.BLS12381.F}
    (h : checkCodecPrimWorld s = true) : CodecPrimContracts s.world :=
  CodecPrimContracts.ofCheck fieldCompatible_bls12381 h

theorem hasDoubleColon_ixCodec (suffix : String) :
    Lower.hasDoubleColon ("IxCodec::" ++ suffix).toList = true := by
  rw [String.toList_append]
  change Lower.hasDoubleColon ('I' :: 'x' :: 'C' :: 'o' :: 'd' :: 'e' :: 'c' :: ':' :: ':' :: suffix.toList) = true
  simp [Lower.hasDoubleColon]

theorem qualifyName_ixCodec (suffix : String) :
    Lower.qualifyName ("IxCodec::" ++ suffix) = "IxCodec::" ++ suffix := by
  unfold Lower.qualifyName
  rw [hasDoubleColon_ixCodec]
  rfl

end BundledContracts

/-! ## Section 6: Goldilocks Elaboration Smoke Check & Kernel-Checked Axiom Fences -/

/-- Self-contained Goldilocks elaboration smoke check assembling `UInt8` (templates) + `Lists`
+ `Bytes` + `IxCodec` + a roundtrip smoke entry and verifying `Aiur.Modules.prepare` succeeds
and passes both `checkCodecPrimBaseFns` and all 17 functions in `checkCodecPrimFunctions`. -/
def smokeCheckCodecPrimElab : String :=
  let smokeEntryMod : Aiur.Modules.Program Nat :=
    { modules := [{
        name := "CodecPrimSmoke"
        body := .definitions { program := {
          functions := [{
            name := "roundtrip"
            params := [("flag", .field), ("v", .field), ("w", .field)]
            result := .tuple [.field, .field, .field, .field]
            isInline := false
            body :=
              letE "s0" (.store (.construct "Lists::Node" (some [u8Ty]) "Nil" [])) <|
              letE "s1" (callE "IxCodec::write_u32_le" [vE "w", vE "s0"]) <|
              letE "s2" (callE "IxCodec::write_tag0" [vE "v", vE "s1"]) <|
              letE "s3" (callE "IxCodec::write_tag4" [vE "flag", vE "v", vE "s2"]) <|
              .letValue (.tuple [.bind "ok4", .bind "f4", .bind "lo4", .bind "hi4", .bind "r4"])
                (callE "IxCodec::read_tag4" [vE "s3"]) <|
              .letValue (.tuple [.bind "ok0", .bind "lo0", .bind "hi0", .bind "r0"])
                (callE "IxCodec::read_tag0" [vE "r4"]) <|
              .letValue (.tuple [.bind "okw", .bind "low", .wildcard, .wildcard])
                (callE "IxCodec::read_u64_le" [litE 4, vE "r0"]) <|
              .tuple [addE (vE "ok4") (addE (vE "ok0") (vE "okw")), vE "f4", vE "lo4", vE "low"]
          }]
        }}
      }] }
  let prog : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F :=
    ((((Aiur.Library.U8.templates.append Aiur.Library.List.declarations).append
        Aiur.Library.Bytes.declarations).append codecPrimModule).append smokeEntryMod).toField _
  match Aiur.Modules.prepare prog ["CodecPrimSmoke::roundtrip"] with
  | .error e => s!"prepare_error: {e}"
  | .ok prep =>
    let s := prep.environment.source
    if !checkFnBody s "UInt8::to_field" ["byte"] u8ToFieldBody then "fail: UInt8::to_field"
    else if !checkFnBody s "UInt8::from_fields" ["a", "b"] u8FromFieldsBody then "fail: UInt8::from_fields"
    else if !checkFnBody s "UInt8::bit_decomposition" ["x"] u8BitDecompBody then "fail: UInt8::bit_decomposition"
    else if !checkFnBody s "UInt8::raw_lt" ["a", "b"] u8RawLtBody then "fail: UInt8::raw_lt"
    else
      match (expectedCodecPrimFns (F := Aiur.Library.U32.Goldilocks.F)).find? fun entry =>
          !(decide (entry.1.toList.head? ≠ some '$') && checkFnBody s entry.1 entry.2.1 entry.2.2) with
      | some bad => s!"fail: codec fn {bad.1}"
      | none =>
        if checkCodecPrimBaseFns s && checkCodecPrimFunctions s then "ok"
        else "fail: aggregate check"

#guard smokeCheckCodecPrimElab == "ok"

/-- info: 'IxCC.AiurBackend.CodecPrimSpec.CodecPrimContracts.ofCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CodecPrimContracts.ofCheck

/-- info: 'IxCC.AiurBackend.CodecPrimSpec.CodecPrimContracts.ofCheckGoldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CodecPrimContracts.ofCheckGoldilocks

/-- info: 'IxCC.AiurBackend.CodecPrimSpec.CodecPrimContracts.ofCheckBN254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CodecPrimContracts.ofCheckBN254

/-- info: 'IxCC.AiurBackend.CodecPrimSpec.CodecPrimContracts.ofCheckBLS12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CodecPrimContracts.ofCheckBLS12381

/-- info: 'IxCC.AiurBackend.CodecPrimSpec.decodeTagN0_encodeTagN0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decodeTagN0_encodeTagN0

/-- info: 'IxCC.AiurBackend.CodecPrimSpec.decodeTagN4_encodeTagN4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decodeTagN4_encodeTagN4

end IxCC.AiurBackend.CodecPrimSpec


