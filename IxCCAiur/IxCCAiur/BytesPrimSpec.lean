import IxCCAiur.BytesPrimSpecCore
import IxCCAiur.BytesPrimSpecHash
import IxCCAiur.BytesPrimSpecB2Round
import IxCCAiur.BytesPrimSpecB2
import IxCCAiur.Blake3Spec
import Batteries.Tactic.OpenPrivate
import Aiur.Library.Field.BN254
import Aiur.Library.Field.BLS12381.Prime

/-! # Standalone Operational `EvalFn` Contracts for Bulk Bytes, Address & Fixed-Width BLAKE3 Chips (`IxCCAiur.BytesPrimSpec`)

Certified Tier-1 compiler-intrinsic contracts for general-purpose byte-stream, canonical
32-byte address (`Bytes::AddressRef`), `DigestWords` (`[Field; 8]`), 64-bit little-endian
codec, crumb decomposition, and fixed-width 1/2-block BLAKE3 chips directly over
`Aiur.Generic.SourceSemantics.EvalFn`, with zero dependency on `IxVM` or `IxVMRefinement`
and zero new fixed lookup tables.

This module provides:
1. **Pure algebraic and fixed-width BLAKE3 lemmas**:
   - `packBytesLE` & `packBytesLE_inj_of_le7`: injectivity of 7-byte little-endian Goldilocks
     limb packing under `Gadgets.FieldCompatible F`.
   - `hashModel_short` & `hashModel_65`: exact 1-block (`0 < len < 64`) and 2-block (`len = 65`)
     closed forms for `Aiur.Library.Blake3.hashModel` and `Blake3.Pure.digest`.
   - `blockWords_pad64`: exact padding equivalence between short byte lists and 64-byte
     zero-padded blocks.
2. **Standalone Formal Aiur module `BytesPrim` (`bytesPrimModule : Aiur.Modules.Program Nat`)**:
   - 23 strictly plain (`Lower.isPlainExpr = true`, `ptrEqFree = true`) chips reusing ONLY
     existing `UInt8`, `UInt32`, `UInt64`, `Lists`, `Bytes`, `Blake3`, and `IxVMIO` modules:
     - `word_to_u8s`, `cons4_u8` (memoized checked word/stream helpers).
     - `addr_eq`, `addr_eq_tail` (`Bytes::AddressRef` 7-byte Goldilocks-packed equality).
     - `digest_words_eq` (1-row 8-word `DigestWords` equality).
     - `byte_crumbs4` (single `UInt8::raw_bit_decomposition` lookup yielding 4 2-bit crumbs).
     - `digest_to_addr`, `addr_to_digest`, `prepend_digest`, `digest_to_stream`, `addr_to_stream`.
     - `take7`, `bytes_eq_8` (7-byte Goldilocks-packed `Bytes::Stream` equality).
     - `u64_to_le`, `u64_from_le`, `u64_to_stream`, `u64_from_stream`.
     - `blake3_hash_leaf33`, `blake3_hash_node65_b0`, `blake3_hash_node65`,
       `blake3_hash_proj38`, `blake3_hash_proj39`, `blake3_hash_proj`.
3. **Decidably checkable world verification (`checkBytesPrimWorld`) & contracts (`BytesPrimContracts`)**:
   - Discharged directly from `checkBytesPrimWorld` over ANY `Gadgets.FieldCompatible F`
     field (Goldilocks, BN254 `Fr`, BLS12-381 `Fr`), with Goldilocks compile-time elaboration
     smoke test `#guard smokeCheckBytesPrimElab == "ok"` and `#guard_msgs #print axioms`.

Strictly pure Lean 4, total (zero `partial`), zero `sorry`, zero `admit`, zero `axiom`,
zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.BytesPrimSpec


open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit vE litE letE seqE matchE callE addE subE
   isPlainExpr isPlainList isPlainArms isPlainExpr_map)
open IxCC.AiurBackend.Gadgets
  (FieldCompatible goldilocks_fieldCompatible isU64Val
   WorldHasFn U64Contracts checkU64Functions
   evalFn_plain_inv evalExpr_literal_inv evalExpr_var_inv evalExpr_binary_inv
   evalExpr_index_inv evalExpr_call_inv evalExpr_call1_inv evalExpr_call2_inv
   evalExpr_tuple2_inv evalExpr_let_wildcard_inv evalExpr_let_bind_inv
   evalExpr_let_tuple2_inv evalExpr_assertEq_inv evalExpr_hint_inv)
open IxCC.AiurBackend.World
  (checkNoFunction checkMap checkTable checkTables
   checkNoFunction_sound checkMap_sound checkTable_sound
   u8TablesMatch_of_check worldHasFn_of_check u64LibraryWorld_of_check)
open IxCC.AiurBackend.TypedWorld
  (isU32Word U32LibraryContracts checkU32Functions u32Contracts_of_check)
open IxCC.AiurBackend.Blake3Spec
  (byteStreamEnum bv w4 wv vecV u64v u64v_eq u64b u64b_toNat digestV byte_lt wv_wordOfBytes wv_bytes
   u64v_zero isU64Val_u64v
   Blake3LibraryWorld checkBlake3Functions checkBlake3World blake3LibraryWorld_of_check
   eval_u8_to_field eval_u8_xor_check_right eval_u8_xor_split7_check_right eval_u8_join7
   binop_add binop_sub binop_mul binop_div
   evalExpr_call0_inv evalExpr_store_inv evalExpr_match_inv
   selectArm_nil_inv selectArm_cons_inv)
open IxCC.AiurBackend.WitnessIO
  (u8Ty byteStreamTy ByteStreamRel IxVMIOWorld checkIxvmIOFunctions
   ixvmIOWorld_of_blake3 ixvmIo_address_to_stream_sound)

open IxCC.AiurBackend.Blake3Spec (Blake3Contracts)
open IxCC.AiurBackend.Blake2bSpec
  (digest64V block128V Blake2b512LibraryWorld Blake2b512Contracts
   checkBlake2b512Functions checkBlake2b512World blake2b512LibraryWorld_of_check
   eval_u64_xor eval_iv
   u64OfBytes u64OfBytes_toNat u64b_u64OfBytes u64v_ofBytes
   u64_lo32_toNat u64_hi32_toNat u64_lo_hi_decomp u64_xor_bytes
   u64_rotr32_bytes u64_rotr24_bytes u64_rotr16_bytes u64_rotr63_bytes
   join7b join7b_toNat u64_add3_sound u64_add2_sound)

open Internal
open private b2m16Compress64Body toFieldExpr checkFnBody from IxCCAiur.BytesPrimCore

section Soundness

variable {F : Type} [Field F] [DecidableEq F]

/-- Base contracts required by `BytesPrim` (all discharged from `checkBytesPrimWorld`). -/
structure BytesPrimWorld (world : World F) : Prop where
  u8_from_field : ∀ v h r h',
    EvalFn world "UInt8::from_field" [v] h r h' →
    r = v ∧ h' = h ∧ ∃ b : Nat, b < 256 ∧ v = .field (b : F)
  u8_raw_bit_decomp : ∀ v h r h',
    EvalFn world "UInt8::raw_bit_decomposition" [v] h r h' →
    h' = h ∧ ∃ b : Nat, b < 256 ∧ v = .field (b : F) ∧
      r = .tuple ((List.range 8).map fun i => .field (((b / 2 ^ i) % 2 : Nat) : F))
  u32 : U32LibraryContracts world
  u64 : U64Contracts world
  b3lib : Blake3LibraryWorld world
  b2lib : Blake2b512LibraryWorld world
  blake3 : Blake3Contracts world
  blake2b : Blake2b512Contracts world
  ixvm : IxVMIOWorld world
  hasFn : ∀ entry ∈ expectedBytesPrimFns (F := F),
    WorldHasFn world entry.1 entry.2.1 entry.2.2
  b2m16_compress64_body :
    WorldHasFn world "BytesPrim::b2m16_compress64"
      ["h_lo", "h_hi", "m0", "m1", "m2", "m3", "t_lo", "t_hi", "is_last"]
      (toFieldExpr (b2m16Compress64Body "BytesPrim::" 4)) ∨
    WorldHasFn world "BytesPrim::b2m16_compress64"
      ["h_lo", "h_hi", "m0", "m1", "m2", "m3", "t_lo", "t_hi", "is_last"]
      (toFieldExpr (b2m16Compress64Body "BytesPrim::" 3)) ∨
    WorldHasFn world "BytesPrim::b2m16_compress64"
      ["h_lo", "h_hi", "m0", "m1", "m2", "m3", "t_lo", "t_hi", "is_last"]
      (toFieldExpr (b2m16Compress64Body "BytesPrim::" 6)) ∨
    WorldHasFn world "BytesPrim::b2m16_compress64"
      ["h_lo", "h_hi", "m0", "m1", "m2", "m3", "t_lo", "t_hi", "is_last"]
      (toFieldExpr (b2m16Compress64Body "BytesPrim::" 12))


/-- Soundness of `checkBytesPrimWorld`: builds `BytesPrimWorld s.world` directly from the
computable Boolean checks. -/
theorem bytesPrimWorld_of_check (fc : FieldCompatible F) {s : Generic.Source F}
    (h : checkBytesPrimWorld s = true) : BytesPrimWorld s.world := by
  simp only [checkBytesPrimWorld, checkBytesPrimFunctions, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hTabs, hBit⟩, hU32⟩, hU64⟩, hB3⟩, hB2⟩, hIxvm⟩, ⟨hBP, hC64⟩⟩ := h
  have libB3 := blake3LibraryWorld_of_check hB3
  have libB2 := blake2b512LibraryWorld_of_check hB2
  have b3C := Blake3Contracts.ofLibraryWorld (fieldCompatible_to_u32 fc) libB3
  have b2C := Blake2b512Contracts.ofCheck (fieldCompatible_to_u32 fc) hB2
  have ixvmW := ixvmIOWorld_of_blake3 libB3 hIxvm
  have u32C := u32Contracts_of_check (fieldCompatible_to_u32 fc) hTabs hU32
  have u64C := U64Contracts.ofLibraryWorld
    (u64LibraryWorld_of_check s (u8TablesMatch_of_check hTabs) hU64) fc
  refine
    { u8_from_field := fun v h0 r h' ev => libB3.maps.from_field v h0 r h' ev
      u8_raw_bit_decomp := u8_raw_bit_decomp_of_check hBit
      u32 := u32C
      u64 := u64C
      b3lib := libB3
      b2lib := libB2
      blake3 := b3C
      blake2b := b2C
      ixvm := ixvmW
      hasFn := ?_
      b2m16_compress64_body := ?_ }
  · intro entry hmem
    have hent := (List.all_eq_true.mp hBP) entry hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, checkFnBody] at hent
    exact worldHasFn_of_check s hent.1 hent.2
  · simp only [checkB2m16Compress64, checkFnBody, Bool.or_eq_true] at hC64
    rcases hC64 with ((h4 | h3) | h6) | h12
    · exact Or.inl (worldHasFn_of_check s (by decide) h4)
    · exact Or.inr (Or.inl (worldHasFn_of_check s (by decide) h3))
    · exact Or.inr (Or.inr (Or.inl (worldHasFn_of_check s (by decide) h6)))
    · exact Or.inr (Or.inr (Or.inr (worldHasFn_of_check s (by decide) h12)))


private theorem BytesPrimWorld.toBase {world : World F} (w : BytesPrimWorld world) :
    BytesPrimBaseWorld world where
  u8_from_field := w.u8_from_field
  u8_raw_bit_decomp := w.u8_raw_bit_decomp
  u32 := w.u32
  u64 := w.u64
  b3lib := w.b3lib
  ixvm := w.ixvm
  hasFn := w.hasFn

private theorem BytesPrimWorld.toHash {world : World F} (w : BytesPrimWorld world) :
    BytesPrimHashWorld world where
  toBytesPrimBaseWorld := w.toBase
  blake3 :=
    { iv := w.blake3.iv
      compress_init := w.blake3.compress_init
      pack_digest := w.blake3.pack_digest }

private theorem BytesPrimWorld.toB2 (fc : FieldCompatible F) {world : World F}
    (w : BytesPrimWorld world) : BytesPrimB2World world where
  toBytesPrimBaseWorld := w.toBase
  b2lib := w.b2lib
  blake2b := w.blake2b
  round1 := eval_b2p_round_base fc { toBytesPrimBaseWorld := w.toBase, blake2b := w.blake2b }
  round3 := eval_blake2b_round3_base fc { toBytesPrimBaseWorld := w.toBase, blake2b := w.blake2b }
  round3Sel := eval_blake2b_round3_sel_base fc { toBytesPrimBaseWorld := w.toBase, blake2b := w.blake2b }
  round4 := eval_blake2b_round4_base fc { toBytesPrimBaseWorld := w.toBase, blake2b := w.blake2b }
  round6Sel := eval_blake2b_round6_sel_base fc { toBytesPrimBaseWorld := w.toBase, blake2b := w.blake2b }
  b2m16_compress64_body := w.b2m16_compress64_body
  words8ToU64x4 := eval_words8_to_u64x4_base w.toBase
  words8ToWordP4 := eval_words8_to_wordp4_base w.toBase

-- Preserved for downstream `open private BytesPrimSpec.evalExpr_let_tuple3_inv from IxCCAiur.BytesPrimSpec`.
private theorem evalExpr_let_tuple3_inv {world : World F} {locals : Environment F Nat}
    {x y z : String} {e b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.letValue (.tuple [.bind x, .bind y, .bind z]) e b) h r h') :
    ∃ vx vy vz hm,
      EvalExpr world [] locals e h (.tuple [vx, vy, vz]) hm ∧
      EvalExpr world [] ((x, vx) :: (y, vy) :: (z, vz) :: locals) b hm r h' :=
  Internal.evalExpr_let_tuple3_inv ev

theorem eval_word_to_u8s {world : World F} (w : BytesPrimWorld world)
    {v r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::word_to_u8s" [v] h r h') :
    h' = h ∧ ∃ u : UInt32, v = .field (u.toNat : F) ∧ r = wv u :=
  eval_word_to_u8s_base w.toBase ev

theorem eval_cons4_u8 {world : World F} (w : BytesPrimWorld world)
    {b0 b1 b2 b3 : UInt8} {tailBs : List UInt8} {tail r : SourceValue F} {h h' : Heap F}
    (htail : ByteStreamRel h tailBs tail)
    (ev : EvalFn world "BytesPrim::cons4_u8" [bv b0, bv b1, bv b2, bv b3, tail] h r h') :
    Heap.Extends h h' ∧ ByteStreamRel h' (b0 :: b1 :: b2 :: b3 :: tailBs) r :=
  eval_cons4_u8_base w.toBase htail ev

theorem eval_addr_eq_tail {world : World F} (w : BytesPrimWorld world)
    {a b : Aiur.Library.Bytes.Address} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : AddressRefRel h a pa) (hb : AddressRefRel h b pb)
    (ev : EvalFn world "BytesPrim::addr_eq_tail" [pa, pb] h r h') :
    r = .field (Aiur.Library.Bytes.addressEqTail F a b) ∧ h' = h :=
  eval_addr_eq_tail_base w.toBase ha hb ev

/-- Certified soundness of `BytesPrim::addr_eq(a, b)` reusing `Aiur.Library.Bytes.address_eq_spec`:
returns `1` iff `a = b`, `0` iff `a ≠ b`, without modifying the heap. -/
theorem eval_addr_eq (fc : FieldCompatible F) {world : World F} (w : BytesPrimWorld world)
    {a b : Aiur.Library.Bytes.Address} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : AddressRefRel h a pa) (hb : AddressRefRel h b pb)
    (ev : EvalFn world "BytesPrim::addr_eq" [pa, pb] h r h') :
    r = .field (if a = b then 1 else 0) ∧ h' = h :=
  eval_addr_eq_base fc w.toBase ha hb ev

/-- Certified soundness of `BytesPrim::digest_words_eq(a, b)` on 8 `Field` words:
returns `1` iff all 8 words match, `0` otherwise, without modifying the heap. -/
theorem eval_digest_words_eq {world : World F} (w : BytesPrimWorld world)
    {as bs : Vector F 8} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::digest_words_eq"
      [.tuple (as.toList.map .field), .tuple (bs.toList.map .field)] h r h') :
    r = .field (if as = bs then 1 else 0) ∧ h' = h :=
  eval_digest_words_eq_base w.toBase ev

/-- Certified soundness of `BytesPrim::byte_crumbs4(b)`: enforces `b < 256` via a single
`UInt8::raw_bit_decomposition` lookup and returns `(b % 4, (b/4) % 4, (b/16) % 4, (b/64) % 4)`. -/
theorem eval_byte_crumbs4 {world : World F} (w : BytesPrimWorld world)
    {v r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::byte_crumbs4" [v] h r h') :
    h' = h ∧ ∃ n : Nat, n < 256 ∧ v = .field (n : F) ∧
      r = .tuple
        [ .field ((n % 4 : Nat) : F)
        , .field (((n / 4) % 4 : Nat) : F)
        , .field (((n / 16) % 4 : Nat) : F)
        , .field (((n / 64) % 4 : Nat) : F) ] :=
  eval_byte_crumbs4_base w.toBase ev

/-- Certified soundness of `BytesPrim::digest_to_addr(d)`: converts 8 32-bit `Field` words
into a canonical heap-allocated `Bytes::AddressRef` (`&[UInt8::U8; 32]`). -/
theorem eval_digest_to_addr {world : World F} (w : BytesPrimWorld world)
    {v0 v1 v2 v3 v4 v5 v6 v7 r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::digest_to_addr" [.tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h') :
    Heap.Extends h h' ∧
    ∃ ws : Vector UInt32 8,
      .tuple [v0, v1, v2, v3, v4, v5, v6, v7] = digestWordsVal ws ∧
      AddressRefRel h' (Blake3.Pure.cvBytes ws) r :=
  eval_digest_to_addr_base w.toBase ev

/-- Certified soundness of `BytesPrim::addr_to_digest(a)`: packs canonical `Bytes::AddressRef`
into 8 little-endian 32-bit `Field` words without modifying the heap. -/
theorem eval_addr_to_digest {world : World F} (w : BytesPrimWorld world)
    {addr : Aiur.Library.Bytes.Address} {pa r : SourceValue F} {h h' : Heap F}
    (ha : AddressRefRel h addr pa)
    (ev : EvalFn world "BytesPrim::addr_to_digest" [pa] h r h') :
    r = digestWordsVal (addrToWords addr) ∧ h' = h :=
  eval_addr_to_digest_base w.toBase ha ev

/-- Certified soundness of `BytesPrim::prepend_digest(d, tail)`: prepends the 32 little-endian
bytes of `d` onto `tail` as a `Bytes::Stream`. -/
theorem eval_prepend_digest {world : World F} (w : BytesPrimWorld world)
    {v0 v1 v2 v3 v4 v5 v6 v7 tail r : SourceValue F} {tailBs : List UInt8} {h h' : Heap F}
    (htail : ByteStreamRel h tailBs tail)
    (ev : EvalFn world "BytesPrim::prepend_digest"
      [.tuple [v0, v1, v2, v3, v4, v5, v6, v7], tail] h r h') :
    Heap.Extends h h' ∧
    ∃ ws : Vector UInt32 8,
      .tuple [v0, v1, v2, v3, v4, v5, v6, v7] = digestWordsVal ws ∧
      ByteStreamRel h' ((Blake3.Pure.cvBytes ws).toList ++ tailBs) r :=
  eval_prepend_digest_base w.toBase htail ev

/-- Certified soundness of `BytesPrim::digest_to_stream(d)`: encodes 8 32-bit `Field` words
directly into a 32-byte `Bytes::Stream`. -/
theorem eval_digest_to_stream {world : World F} (w : BytesPrimWorld world)
    {v0 v1 v2 v3 v4 v5 v6 v7 r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::digest_to_stream"
      [.tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h') :
    Heap.Extends h h' ∧
    ∃ ws : Vector UInt32 8,
      .tuple [v0, v1, v2, v3, v4, v5, v6, v7] = digestWordsVal ws ∧
      ByteStreamRel h' (Blake3.Pure.cvBytes ws).toList r :=
  eval_digest_to_stream_base w.toBase ev

/-- Certified soundness of `BytesPrim::addr_to_stream(a)`: converts canonical `Bytes::AddressRef`
directly into a 32-byte `Bytes::Stream` via `IxVMIO::address_to_stream`. -/
theorem eval_addr_to_stream {world : World F} (w : BytesPrimWorld world)
    {addr : Aiur.Library.Bytes.Address} {pa r : SourceValue F} {h h' : Heap F}
    (ha : AddressRefRel h addr pa)
    (ev : EvalFn world "BytesPrim::addr_to_stream" [pa] h r h') :
    Heap.Extends h h' ∧ ByteStreamRel h' addr.toList r :=
  eval_addr_to_stream_base w.toBase ha ev

/-- Certified soundness of `BytesPrim::take7(s)`: peels up to 7 bytes from `s` into
`(min len 7, packBytesLE (bs.take 7), rest)` without modifying the heap. -/
theorem eval_take7 {world : World F} (w : BytesPrimWorld world)
    {bs : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    (hs : ByteStreamRel h bs s)
    (ev : EvalFn world "BytesPrim::take7" [s] h r h') :
    h' = h ∧ ∃ rest,
      r = .tuple
        [ .field ((min bs.length 7 : Nat) : F)
        , .field ((packBytesLE (bs.take 7) : Nat) : F)
        , rest ] ∧
      ByteStreamRel h (bs.drop 7) rest :=
  eval_take7_base w.toBase hs ev

/-- Certified soundness of `BytesPrim::bytes_eq_8(a, b)`: 7-byte Goldilocks-packed equality
on `Bytes::Stream`, returning `1` iff `as = bs` and `0` iff `as ≠ bs`, without modifying the heap. -/
theorem eval_bytes_eq_8 (fc : FieldCompatible F) {world : World F} (w : BytesPrimWorld world)
    {as bs : List UInt8} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : ByteStreamRel h as pa) (hb : ByteStreamRel h bs pb)
    (ev : EvalFn world "BytesPrim::bytes_eq_8" [pa, pb] h r h') :
    r = .field (if as = bs then 1 else 0) ∧ h' = h :=
  eval_bytes_eq_8_base fc w.toBase ha hb ev

/-- Certified soundness of `BytesPrim::u64_to_le(x)`: enforces `x < 2^56` and returns its
checked 8-byte little-endian `UInt64::U64` value without modifying the heap. -/
theorem eval_u64_to_le {world : World F} (w : BytesPrimWorld world)
    {v r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::u64_to_le" [v] h r h') :
    h' = h ∧ ∃ n : Nat, n < natLimit ∧ v = .field (n : F) ∧ r = u64v (UInt64.ofNat n) :=
  eval_u64_to_le_base w.toBase ev

/-- Certified soundness of `BytesPrim::u64_from_le(u)`: enforces `u < 2^56` and returns its
packed scalar `Field` value without modifying the heap. -/
theorem eval_u64_from_le {world : World F} (w : BytesPrimWorld world)
    {u : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::u64_from_le" [u64v u] h r h') :
    h' = h ∧ u.toNat < natLimit ∧ r = .field (u.toNat : F) :=
  eval_u64_from_le_base w.toBase ev

/-- Certified soundness of `BytesPrim::u64_to_stream(x, tail)`: enforces `x < 2^56` and
prepends its 8 little-endian bytes onto `tail`. -/
theorem eval_u64_to_stream {world : World F} (w : BytesPrimWorld world)
    {vx tail r : SourceValue F} {tailBs : List UInt8} {h h' : Heap F}
    (htail : ByteStreamRel h tailBs tail)
    (ev : EvalFn world "BytesPrim::u64_to_stream" [vx, tail] h r h') :
    Heap.Extends h h' ∧
    ∃ n : Nat, n < natLimit ∧ vx = .field (n : F) ∧
      ByteStreamRel h' (u64ToLeBytes (UInt64.ofNat n) ++ tailBs) r :=
  eval_u64_to_stream_base w.toBase htail ev

/-- Certified soundness of `BytesPrim::u64_from_stream(s)`: succeeds with `(1, val, rest)`
(`val < 2^56`) iff `s` has ≥ 8 bytes with zero top byte (`b7 = 0`), else returns `(0, 0, s)`. -/
theorem eval_u64_from_stream (fc : FieldCompatible F) {world : World F} (w : BytesPrimWorld world)
    {bs : List UInt8} {s r : SourceValue F} {h h' : Heap F} :
    ByteStreamRel h bs s →
    EvalFn world "BytesPrim::u64_from_stream" [s] h r h' →
    h' = h ∧
    match bs with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: restBs =>
      if b7 = 0 then
        ∃ restPtr, r = .tuple [.field 1, .field ((packBytesLE [b0, b1, b2, b3, b4, b5, b6] : Nat) : F), restPtr] ∧
          ByteStreamRel h restBs restPtr
      else
        r = .tuple [.field 0, .field 0, s]
    | _ => r = .tuple [.field 0, .field 0, s] :=
  eval_u64_from_stream_base fc w.toBase

/-- Certified soundness of `BytesPrim::blake3_hash_leaf33(d)`: computes exact 8-word
`BLAKE3(0x00 || d)` in a single `Blake3::compress_init` call without heap allocation. -/
theorem eval_blake3_hash_leaf33 {world : World F} (w : BytesPrimWorld world)
    {v0 v1 v2 v3 v4 v5 v6 v7 r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::blake3_hash_leaf33"
      [.tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h') :
    h' = h ∧
    ∃ ws : Vector UInt32 8,
      .tuple [v0, v1, v2, v3, v4, v5, v6, v7] = digestWordsVal ws ∧
      let bs := (0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList
      r = .tuple ((Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList.map .field) ∧
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs) = Blake3.Pure.digest bs :=
  eval_blake3_hash_leaf33_base w.toHash ev

/-- Certified soundness of `BytesPrim::blake3_hash_node65(l, r)`: computes exact 8-word
`BLAKE3(0x01 || l || r)` in two direct `Blake3::compress_init` calls without heap allocation. -/
theorem eval_blake3_hash_node65 {world : World F} (w : BytesPrimWorld world)
    {l0 l1 l2 l3 l4 l5 l6 l7 r0 r1 r2 r3 r4 r5 r6 r7 res : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::blake3_hash_node65"
      [.tuple [l0, l1, l2, l3, l4, l5, l6, l7], .tuple [r0, r1, r2, r3, r4, r5, r6, r7]] h res h') :
    h' = h ∧
    ∃ (wsL wsR : Vector UInt32 8),
      .tuple [l0, l1, l2, l3, l4, l5, l6, l7] = digestWordsVal wsL ∧
      .tuple [r0, r1, r2, r3, r4, r5, r6, r7] = digestWordsVal wsR ∧
      let bs := (1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList)
      res = .tuple ((Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList.map .field) ∧
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs) = Blake3.Pure.digest bs :=
  eval_blake3_hash_node65_base w.toHash ev

/-- Certified soundness of `BytesPrim::blake3_hash_proj(tag_byte, idx, has_cidx, cidx, blk)`:
validates `tag_byte, idx, cidx < 256` and `has_cidx ∈ {0, 1}` and computes the exact 8-word
BLAKE3 digest of `[tag_byte, idx] ++ blk ++ [0,0,0,0]` (`has_cidx = 0`) or
`[tag_byte, idx, cidx] ++ blk ++ [0,0,0,0]` (`has_cidx = 1`) in 1 compression call. -/
theorem eval_blake3_hash_proj {world : World F} (w : BytesPrimWorld world)
    {vtb vib vhc vcb v0 v1 v2 v3 v4 v5 v6 v7 r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::blake3_hash_proj"
      [vtb, vib, vhc, vcb, .tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h') :
    h' = h ∧
    ∃ (tb ib cb : UInt8) (hasCidx : Bool) (ws : Vector UInt32 8),
      vtb = bv tb ∧ vib = bv ib ∧ vcb = bv cb ∧
      vhc = .field (if hasCidx then 1 else 0) ∧
      .tuple [v0, v1, v2, v3, v4, v5, v6, v7] = digestWordsVal ws ∧
      let bs := if hasCidx
        then tb :: ib :: cb :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
        else tb :: ib :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
      r = .tuple ((Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList.map .field) ∧
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs) = Blake3.Pure.digest bs :=
  eval_blake3_hash_proj_base w.toHash ev

theorem eval_words8_to_u64x4 {world : World F} (w : BytesPrimWorld world)
    {v0 v1 v2 v3 v4 v5 v6 v7 r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::words8_to_u64x4"
      [.tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h') :
    h' = h ∧ ∃ ws : Vector UInt32 8,
      .tuple [v0, v1, v2, v3, v4, v5, v6, v7] = digestWordsVal ws ∧
      r = .tuple [ u64v (u64OfU32Pair ws[0] ws[1])
                 , u64v (u64OfU32Pair ws[2] ws[3])
                 , u64v (u64OfU32Pair ws[4] ws[5])
                 , u64v (u64OfU32Pair ws[6] ws[7]) ] :=
  eval_words8_to_u64x4_base w.toBase ev

theorem eval_words8_to_wordp4 {world : World F} (w : BytesPrimWorld world)
    {v0 v1 v2 v3 v4 v5 v6 v7 r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::words8_to_wordp4"
      [.tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h') :
    h' = h ∧ ∃ ws : Vector UInt32 8,
      .tuple [v0, v1, v2, v3, v4, v5, v6, v7] = digestWordsVal ws ∧
      r = .tuple [ Internal.wordPV (u64OfU32Pair ws[0] ws[1])
                 , Internal.wordPV (u64OfU32Pair ws[2] ws[3])
                 , Internal.wordPV (u64OfU32Pair ws[4] ws[5])
                 , Internal.wordPV (u64OfU32Pair ws[6] ws[7]) ] :=
  eval_words8_to_wordp4_base w.toBase ev

theorem eval_b2m16_compress64 (fc : FieldCompatible F) {world : World F} (w : BytesPrimWorld world)
    {hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hh0 hh1 hh2 hh3 hh4 hh5 hh6 hh7 : SourceValue F}
    {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : SourceValue F}
    {c0 c1 c2 c3 c4 c5 c6 c7 d0 d1 d2 d3 d4 d5 d6 d7 : SourceValue F}
    {vtLo vtHi : SourceValue F} {isLastF : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::b2m16_compress64"
      [ .tuple [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7]
      , .tuple [hh0, hh1, hh2, hh3, hh4, hh5, hh6, hh7]
      , .tuple [a0, a1, a2, a3, a4, a5, a6, a7]
      , .tuple [b0, b1, b2, b3, b4, b5, b6, b7]
      , .tuple [c0, c1, c2, c3, c4, c5, c6, c7]
      , .tuple [d0, d1, d2, d3, d4, d5, d6, d7]
      , vtLo, vtHi, .field isLastF ] h r h') :
    h' = h ∧ ∃ (hLo hHi m0 m1 m2 m3 : Vector UInt32 8) (tLoN tHiN : Nat),
      tLoN < natLimit ∧ tHiN < natLimit ∧
      .tuple [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7] = digestWordsVal hLo ∧
      .tuple [hh0, hh1, hh2, hh3, hh4, hh5, hh6, hh7] = digestWordsVal hHi ∧
      .tuple [a0, a1, a2, a3, a4, a5, a6, a7] = digestWordsVal m0 ∧
      .tuple [b0, b1, b2, b3, b4, b5, b6, b7] = digestWordsVal m1 ∧
      .tuple [c0, c1, c2, c3, c4, c5, c6, c7] = digestWordsVal m2 ∧
      .tuple [d0, d1, d2, d3, d4, d5, d6, d7] = digestWordsVal m3 ∧
      vtLo = .field (tLoN : F) ∧ vtHi = .field (tHiN : F) ∧
      let out := Cryptix.CertiBlake2b.compress
        (words8ToDigest64 hLo hHi) (words32ToBlock128 m0 m1 m2 m3)
        (UInt64.ofNat tLoN) (UInt64.ofNat tHiN) (decide (isLastF ≠ 0))
      r = .tuple [digestWordsVal (digest64LoWords out), digestWordsVal (digest64HiWords out)] :=
  eval_b2m16_compress64_base fc (w.toB2 fc) ev

theorem eval_pack_16bytes_mod {world : World F} (w : BytesPrimWorld world)
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::pack_16bytes_mod"
      [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] h r h') :
    h' = h ∧
    ∃ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : UInt8),
      v0 = bv b0 ∧ v1 = bv b1 ∧ v2 = bv b2 ∧ v3 = bv b3 ∧
      v4 = bv b4 ∧ v5 = bv b5 ∧ v6 = bv b6 ∧ v7 = bv b7 ∧
      v8 = bv b8 ∧ v9 = bv b9 ∧ v10 = bv b10 ∧ v11 = bv b11 ∧
      v12 = bv b12 ∧ v13 = bv b13 ∧ v14 = bv b14 ∧ v15 = bv b15 ∧
      r = .tuple
        [ .field ((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) : Nat) : F)
        , .field ((b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)) : Nat) : F)
        , .field ((b8.toNat + 256 * (b9.toNat + 256 * (b10.toNat + 256 * b11.toNat)) : Nat) : F)
        , .field ((b12.toNat + 256 * (b13.toNat + 256 * (b14.toNat + 256 * b15.toNat)) : Nat) : F) ] :=
  eval_pack_16bytes_mod_base w.toBase ev

/-! ## Section 5: Packaged `BytesPrimContracts` & Concrete 3-Field Instantiations -/

/-- Unified Tier-1 operational `EvalFn` contracts for all verified `BytesPrim` operations. -/
structure BytesPrimContracts (world : World F) : Prop where
  word_to_u8s : ∀ {v r h h'},
    EvalFn world "BytesPrim::word_to_u8s" [v] h r h' →
    h' = h ∧ ∃ u : UInt32, v = .field (u.toNat : F) ∧ r = wv u
  cons4_u8 : ∀ {b0 b1 b2 b3 : UInt8} {tailBs : List UInt8} {tail r h h'},
    ByteStreamRel h tailBs tail →
    EvalFn world "BytesPrim::cons4_u8" [bv b0, bv b1, bv b2, bv b3, tail] h r h' →
    Heap.Extends h h' ∧ ByteStreamRel h' (b0 :: b1 :: b2 :: b3 :: tailBs) r
  addr_eq : ∀ {a b : Aiur.Library.Bytes.Address} {pa pb r h h'},
    AddressRefRel h a pa → AddressRefRel h b pb →
    EvalFn world "BytesPrim::addr_eq" [pa, pb] h r h' →
    r = .field (if a = b then 1 else 0) ∧ h' = h
  digest_words_eq : ∀ {as bs : Vector F 8} {r h h'},
    EvalFn world "BytesPrim::digest_words_eq"
      [.tuple (as.toList.map .field), .tuple (bs.toList.map .field)] h r h' →
    r = .field (if as = bs then 1 else 0) ∧ h' = h
  byte_crumbs4 : ∀ {v r h h'},
    EvalFn world "BytesPrim::byte_crumbs4" [v] h r h' →
    h' = h ∧ ∃ n : Nat, n < 256 ∧ v = .field (n : F) ∧
      r = .tuple
        [ .field ((n % 4 : Nat) : F), .field (((n / 4) % 4 : Nat) : F)
        , .field (((n / 16) % 4 : Nat) : F), .field (((n / 64) % 4 : Nat) : F) ]
  digest_to_addr : ∀ {v0 v1 v2 v3 v4 v5 v6 v7 r h h'},
    EvalFn world "BytesPrim::digest_to_addr" [.tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h' →
    Heap.Extends h h' ∧
    ∃ ws : Vector UInt32 8,
      .tuple [v0, v1, v2, v3, v4, v5, v6, v7] = digestWordsVal ws ∧
      AddressRefRel h' (Blake3.Pure.cvBytes ws) r
  addr_to_digest : ∀ {addr : Aiur.Library.Bytes.Address} {pa r h h'},
    AddressRefRel h addr pa →
    EvalFn world "BytesPrim::addr_to_digest" [pa] h r h' →
    r = digestWordsVal (addrToWords addr) ∧ h' = h
  prepend_digest : ∀ {v0 v1 v2 v3 v4 v5 v6 v7 tail r h h'} {tailBs : List UInt8},
    ByteStreamRel h tailBs tail →
    EvalFn world "BytesPrim::prepend_digest"
      [.tuple [v0, v1, v2, v3, v4, v5, v6, v7], tail] h r h' →
    Heap.Extends h h' ∧
    ∃ ws : Vector UInt32 8,
      .tuple [v0, v1, v2, v3, v4, v5, v6, v7] = digestWordsVal ws ∧
      ByteStreamRel h' ((Blake3.Pure.cvBytes ws).toList ++ tailBs) r
  digest_to_stream : ∀ {v0 v1 v2 v3 v4 v5 v6 v7 r h h'},
    EvalFn world "BytesPrim::digest_to_stream"
      [.tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h' →
    Heap.Extends h h' ∧
    ∃ ws : Vector UInt32 8,
      .tuple [v0, v1, v2, v3, v4, v5, v6, v7] = digestWordsVal ws ∧
      ByteStreamRel h' (Blake3.Pure.cvBytes ws).toList r
  addr_to_stream : ∀ {addr : Aiur.Library.Bytes.Address} {pa r h h'},
    AddressRefRel h addr pa →
    EvalFn world "BytesPrim::addr_to_stream" [pa] h r h' →
    Heap.Extends h h' ∧ ByteStreamRel h' addr.toList r
  take7 : ∀ {bs : List UInt8} {s r h h'},
    ByteStreamRel h bs s →
    EvalFn world "BytesPrim::take7" [s] h r h' →
    h' = h ∧ ∃ rest,
      r = .tuple [.field ((min bs.length 7 : Nat) : F),
                  .field ((packBytesLE (bs.take 7) : Nat) : F), rest] ∧
      ByteStreamRel h (bs.drop 7) rest
  bytes_eq_8 : ∀ {as bs : List UInt8} {pa pb r h h'},
    ByteStreamRel h as pa → ByteStreamRel h bs pb →
    EvalFn world "BytesPrim::bytes_eq_8" [pa, pb] h r h' →
    r = .field (if as = bs then 1 else 0) ∧ h' = h
  u64_to_le : ∀ {v r h h'},
    EvalFn world "BytesPrim::u64_to_le" [v] h r h' →
    h' = h ∧ ∃ n : Nat, n < natLimit ∧ v = .field (n : F) ∧ r = u64v (UInt64.ofNat n)
  u64_from_le : ∀ {u : UInt64} {r h h'},
    EvalFn world "BytesPrim::u64_from_le" [u64v u] h r h' →
    h' = h ∧ u.toNat < natLimit ∧ r = .field (u.toNat : F)
  u64_to_stream : ∀ {vx tail r h h'} {tailBs : List UInt8},
    ByteStreamRel h tailBs tail →
    EvalFn world "BytesPrim::u64_to_stream" [vx, tail] h r h' →
    Heap.Extends h h' ∧
    ∃ n : Nat, n < natLimit ∧ vx = .field (n : F) ∧
      ByteStreamRel h' (u64ToLeBytes (UInt64.ofNat n) ++ tailBs) r
  u64_from_stream : ∀ {bs : List UInt8} {s r h h'},
    ByteStreamRel h bs s →
    EvalFn world "BytesPrim::u64_from_stream" [s] h r h' →
    h' = h ∧
    match bs with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: restBs =>
      if b7 = 0 then
        ∃ restPtr, r = .tuple [.field 1, .field ((packBytesLE [b0, b1, b2, b3, b4, b5, b6] : Nat) : F), restPtr] ∧
          ByteStreamRel h restBs restPtr
      else r = .tuple [.field 0, .field 0, s]
    | _ => r = .tuple [.field 0, .field 0, s]
  blake3_hash_leaf33 : ∀ {v0 v1 v2 v3 v4 v5 v6 v7 r h h'},
    EvalFn world "BytesPrim::blake3_hash_leaf33"
      [.tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h' →
    h' = h ∧
    ∃ ws : Vector UInt32 8,
      .tuple [v0, v1, v2, v3, v4, v5, v6, v7] = digestWordsVal ws ∧
      let bs := (0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList
      r = .tuple ((Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList.map .field) ∧
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs) = Blake3.Pure.digest bs
  blake3_hash_node65 : ∀ {l0 l1 l2 l3 l4 l5 l6 l7 r0 r1 r2 r3 r4 r5 r6 r7 res h h'},
    EvalFn world "BytesPrim::blake3_hash_node65"
      [.tuple [l0, l1, l2, l3, l4, l5, l6, l7], .tuple [r0, r1, r2, r3, r4, r5, r6, r7]] h res h' →
    h' = h ∧
    ∃ (wsL wsR : Vector UInt32 8),
      .tuple [l0, l1, l2, l3, l4, l5, l6, l7] = digestWordsVal wsL ∧
      .tuple [r0, r1, r2, r3, r4, r5, r6, r7] = digestWordsVal wsR ∧
      let bs := (1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList)
      res = .tuple ((Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList.map .field) ∧
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs) = Blake3.Pure.digest bs
  blake3_hash_proj : ∀ {vtb vib vhc vcb v0 v1 v2 v3 v4 v5 v6 v7 r h h'},
    EvalFn world "BytesPrim::blake3_hash_proj"
      [vtb, vib, vhc, vcb, .tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h' →
    h' = h ∧
    ∃ (tb ib cb : UInt8) (hasCidx : Bool) (ws : Vector UInt32 8),
      vtb = bv tb ∧ vib = bv ib ∧ vcb = bv cb ∧
      vhc = .field (if hasCidx then 1 else 0) ∧
      .tuple [v0, v1, v2, v3, v4, v5, v6, v7] = digestWordsVal ws ∧
      let bs := if hasCidx
        then tb :: ib :: cb :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
        else tb :: ib :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
      r = .tuple ((Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList.map .field) ∧
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs) = Blake3.Pure.digest bs
  b2m16_compress64 : ∀ {hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hh0 hh1 hh2 hh3 hh4 hh5 hh6 hh7
      a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7
      c0 c1 c2 c3 c4 c5 c6 c7 d0 d1 d2 d3 d4 d5 d6 d7
      vtLo vtHi : SourceValue F} {isLastF : F} {r : SourceValue F} {h h' : Heap F},
    EvalFn world "BytesPrim::b2m16_compress64"
      [ .tuple [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7]
      , .tuple [hh0, hh1, hh2, hh3, hh4, hh5, hh6, hh7]
      , .tuple [a0, a1, a2, a3, a4, a5, a6, a7]
      , .tuple [b0, b1, b2, b3, b4, b5, b6, b7]
      , .tuple [c0, c1, c2, c3, c4, c5, c6, c7]
      , .tuple [d0, d1, d2, d3, d4, d5, d6, d7]
      , vtLo, vtHi, .field isLastF ] h r h' →
    h' = h ∧ ∃ (hLo hHi m0 m1 m2 m3 : Vector UInt32 8) (tLoN tHiN : Nat),
      tLoN < natLimit ∧ tHiN < natLimit ∧
      .tuple [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7] = digestWordsVal hLo ∧
      .tuple [hh0, hh1, hh2, hh3, hh4, hh5, hh6, hh7] = digestWordsVal hHi ∧
      .tuple [a0, a1, a2, a3, a4, a5, a6, a7] = digestWordsVal m0 ∧
      .tuple [b0, b1, b2, b3, b4, b5, b6, b7] = digestWordsVal m1 ∧
      .tuple [c0, c1, c2, c3, c4, c5, c6, c7] = digestWordsVal m2 ∧
      .tuple [d0, d1, d2, d3, d4, d5, d6, d7] = digestWordsVal m3 ∧
      vtLo = .field (tLoN : F) ∧ vtHi = .field (tHiN : F) ∧
      let out := Cryptix.CertiBlake2b.compress
        (words8ToDigest64 hLo hHi) (words32ToBlock128 m0 m1 m2 m3)
        (UInt64.ofNat tLoN) (UInt64.ofNat tHiN) (decide (isLastF ≠ 0))
      r = .tuple [digestWordsVal (digest64LoWords out), digestWordsVal (digest64HiWords out)]
  pack_16bytes_mod : ∀ {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 r : SourceValue F}
      {h h' : Heap F},
    EvalFn world "BytesPrim::pack_16bytes_mod"
      [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] h r h' →
    h' = h ∧
    ∃ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : UInt8),
      v0 = bv b0 ∧ v1 = bv b1 ∧ v2 = bv b2 ∧ v3 = bv b3 ∧
      v4 = bv b4 ∧ v5 = bv b5 ∧ v6 = bv b6 ∧ v7 = bv b7 ∧
      v8 = bv b8 ∧ v9 = bv b9 ∧ v10 = bv b10 ∧ v11 = bv b11 ∧
      v12 = bv b12 ∧ v13 = bv b13 ∧ v14 = bv b14 ∧ v15 = bv b15 ∧
      r = .tuple
        [ .field ((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) : Nat) : F)
        , .field ((b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)) : Nat) : F)
        , .field ((b8.toNat + 256 * (b9.toNat + 256 * (b10.toNat + 256 * b11.toNat)) : Nat) : F)
        , .field ((b12.toNat + 256 * (b13.toNat + 256 * (b14.toNat + 256 * b15.toNat)) : Nat) : F) ]

/-- Build `BytesPrimContracts world` from `BytesPrimWorld world` and `FieldCompatible F`. -/
theorem BytesPrimContracts.ofWorld (fc : FieldCompatible F) {world : World F}
    (w : BytesPrimWorld world) : BytesPrimContracts world where
  word_to_u8s := eval_word_to_u8s w
  cons4_u8 := eval_cons4_u8 w
  addr_eq := eval_addr_eq fc w
  digest_words_eq := eval_digest_words_eq w
  byte_crumbs4 := eval_byte_crumbs4 w
  digest_to_addr := eval_digest_to_addr w
  addr_to_digest := eval_addr_to_digest w
  prepend_digest := eval_prepend_digest w
  digest_to_stream := eval_digest_to_stream w
  addr_to_stream := eval_addr_to_stream w
  take7 := eval_take7 w
  bytes_eq_8 := eval_bytes_eq_8 fc w
  u64_to_le := eval_u64_to_le w
  u64_from_le := eval_u64_from_le w
  u64_to_stream := eval_u64_to_stream w
  u64_from_stream := eval_u64_from_stream fc w
  blake3_hash_leaf33 := eval_blake3_hash_leaf33 w
  blake3_hash_node65 := eval_blake3_hash_node65 w
  blake3_hash_proj := eval_blake3_hash_proj w
  b2m16_compress64 := eval_b2m16_compress64 fc w
  pack_16bytes_mod := eval_pack_16bytes_mod w

/-- Build `BytesPrimContracts s.world` directly from the computable check `checkBytesPrimWorld`. -/
theorem BytesPrimContracts.ofCheck (fc : FieldCompatible F) {s : Generic.Source F}
    (h : checkBytesPrimWorld s = true) : BytesPrimContracts s.world :=
  BytesPrimContracts.ofWorld fc (bytesPrimWorld_of_check fc h)

end Soundness

/-- Concrete Goldilocks instantiation of `BytesPrimContracts.ofCheck`. -/
theorem BytesPrimContracts.ofCheckGoldilocks {s : Generic.Source Aiur.Library.U32.Goldilocks.F}
    (h : checkBytesPrimWorld s = true) : BytesPrimContracts s.world :=
  BytesPrimContracts.ofCheck goldilocks_fieldCompatible h

/-- Concrete BN254 `Fr` instantiation of `BytesPrimContracts.ofCheck`. -/
theorem BytesPrimContracts.ofCheckBN254 {s : Generic.Source Aiur.Library.Field.BN254.F}
    (h : checkBytesPrimWorld s = true) : BytesPrimContracts s.world :=
  BytesPrimContracts.ofCheck
    (FieldCompatible.of_charP Aiur.Library.Field.BN254.F Aiur.Library.Field.BN254.modulus (by decide)) h

/-- Concrete BLS12-381 `Fr` instantiation of `BytesPrimContracts.ofCheck`. -/
theorem BytesPrimContracts.ofCheckBLS12381 {s : Generic.Source Aiur.Library.Field.BLS12381.F}
    (h : checkBytesPrimWorld s = true) : BytesPrimContracts s.world :=
  BytesPrimContracts.ofCheck
    (FieldCompatible.of_charP Aiur.Library.Field.BLS12381.F Aiur.Library.Field.BLS12381.modulus (by decide)) h

/-! ## Section 6: Compile-Time Goldilocks Elaboration & World Check Smoke Test -/

/-- Lightweight `U8.templates` variant populating only the three 256-row byte tables
(`byte_inputs`, `byte_values`, `byte_bits`) so compile-time `#guard` checks run in milliseconds
while still verifying `checkU8BitDecompTable`. -/
private def u8SmokeTemplates : Aiur.Modules.Program Nat :=
  let byteTables : List (Aiur.Generic.Table Nat) :=
    [ ⟨"byte_inputs", .tuple [.field], (List.range 256).map fun x => .tuple [.literal x]⟩
    , ⟨"byte_values", .named "U8" [], (List.range 256).map .literal⟩
    , ⟨"byte_bits", .array .field 8, (List.range 256).map fun x =>
        .array ((List.range 8).map fun i => .literal ((x / 2 ^ i) % 2))⟩ ]
  { Aiur.Library.U8.templates with
    modules := Aiur.Library.U8.templates.modules.map fun m =>
      { m with body := match m.body with
        | .definitions d => .definitions { d with
            program.tables := d.program.tables.map fun t =>
              match byteTables.find? (·.name == t.name) with
              | some st => st
              | none => t }
        | body => body } }

/-- Elaborates `bytesPrimModuleWith b2Rounds` for all certified round-unroll modes
(`4`, `3`, `6`, `12`) atop `U8 + U32 + U64 + List + Field + Bytes + Blake3 + Blake2b512 + IxVMIO`
with a field-typed `BytesPrimSmoke::roundtrip` entry shim calling every `BytesPrim` chip on
Goldilocks, and verifies `checkU8BitDecompTable`, `checkU32Functions`, `checkU64Functions`,
`checkBlake3Functions`, `checkBlake2b512Functions`, `checkIxvmIOFunctions`, and
`checkBytesPrimFunctions`. -/
def smokeCheckBytesPrimElab : String :=
  let smokeEntryMod : Aiur.Modules.Program Nat :=
    { modules := [{
        name := "BytesPrimSmoke"
        body := .definitions { program := {
          functions := [{
            name := "roundtrip"
            params :=
              [ ("x", .field), ("w0", .field), ("w1", .field), ("w2", .field), ("w3", .field)
              , ("w4", .field), ("w5", .field), ("w6", .field), ("w7", .field) ]
            result := .field
            isInline := false
            body :=
              letE "dw" (.array [vE "w0", vE "w1", vE "w2", vE "w3", vE "w4", vE "w5", vE "w6", vE "w7"]) <|
              letE "a1" (callE "BytesPrim::digest_to_addr" [vE "dw"]) <|
              letE "eqA" (callE "BytesPrim::addr_eq" [vE "a1", vE "a1"]) <|
              letE "dw2" (callE "BytesPrim::addr_to_digest" [vE "a1"]) <|
              letE "eqD" (callE "BytesPrim::digest_words_eq" [vE "dw", vE "dw2"]) <|
              letE "c" (callE "BytesPrim::byte_crumbs4" [vE "x"]) <|
              letE "s1" (callE "BytesPrim::digest_to_stream" [vE "dw"]) <|
              letE "s2" (callE "BytesPrim::addr_to_stream" [vE "a1"]) <|
              letE "eqS" (callE "BytesPrim::bytes_eq_8" [vE "s1", vE "s2"]) <|
              letE "u" (callE "BytesPrim::u64_to_le" [vE "x"]) <|
              letE "ux" (callE "BytesPrim::u64_from_le" [vE "u"]) <|
              letE "s3" (callE "BytesPrim::u64_to_stream" [vE "x", vE "s1"]) <|
              .letValue (.tuple [.bind "okU", .bind "uv", .wildcard])
                (callE "BytesPrim::u64_from_stream" [vE "s3"]) <|
              letE "hL" (callE "BytesPrim::blake3_hash_leaf33" [vE "dw"]) <|
              letE "hN" (callE "BytesPrim::blake3_hash_node65" [vE "hL", vE "dw2"]) <|
              letE "hP" (callE "BytesPrim::blake3_hash_proj" [vE "x", vE "x", litE 1, vE "x", vE "hN"]) <|
              .letValue (.tuple [.bind "b2lo", .wildcard])
                (callE "BytesPrim::b2m16_compress64"
                  [vE "dw", vE "dw2", vE "dw", vE "dw2", vE "hL", vE "hN", litE 128, litE 0, litE 1]) <|
              letE "p16" (callE "BytesPrim::pack_16bytes_mod" (List.replicate 16 (vE "x"))) <|
              addE (vE "eqA") (addE (vE "eqD") (addE (vE "eqS") (addE (vE "ux")
                (addE (vE "okU") (addE (vE "uv") (addE (.project (vE "c") 0)
                  (addE (.index (vE "hP") 0) (addE (.index (vE "b2lo") 0) (.project (vE "p16") 0)))))))))
          }]
        }}
      }] }
  let checkOne (b2Rounds : Nat) : String :=
    let prog : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F :=
      ((((((((((u8SmokeTemplates.append Aiur.Library.U32.declarations).append
          Aiur.Library.U64.declarations).append
          Aiur.Library.List.declarations).append
          Aiur.Library.Field.declarations).append
          Aiur.Library.Bytes.declarations).append
          Aiur.Library.Blake3.declarations).append
          Aiur.Library.Blake2b512.declarations).append
          WitnessIO.ixvmIOModule).append
          (bytesPrimModuleWith b2Rounds)).append
          smokeEntryMod).toField _
    match Aiur.Modules.prepare prog ["BytesPrimSmoke::roundtrip"] with
    | .error e => s!"prepare_error(r={b2Rounds}): {e}"
    | .ok prep =>
      let s := prep.environment.source
      if !checkU8BitDecompTable s then s!"fail(r={b2Rounds}): checkU8BitDecompTable"
      else if !checkU32Functions s then s!"fail(r={b2Rounds}): checkU32Functions"
      else if !checkU64Functions s then s!"fail(r={b2Rounds}): checkU64Functions"
      else if !checkBlake3Functions s then s!"fail(r={b2Rounds}): checkBlake3Functions"
      else if !checkBlake2b512Functions s then s!"fail(r={b2Rounds}): checkBlake2b512Functions"
      else if !checkIxvmIOFunctions s then s!"fail(r={b2Rounds}): checkIxvmIOFunctions"
      else if !checkBytesPrimFunctions s then
        let failing := (expectedBytesPrimFns (F := Aiur.Library.U32.Goldilocks.F)).filterMap fun entry =>
          if checkFnBody s entry.1 entry.2.1 entry.2.2 then none else some entry.1
        s!"fail(r={b2Rounds}): checkBytesPrimFunctions {reprStr failing}"
      else "ok"
  ([4, 3, 6, 12].foldl (fun acc r => if acc == "ok" then checkOne r else acc) "ok")


/-! ## Section 7: Axiom Fences -/

section AxiomFences

/-- info: 'IxCC.AiurBackend.BytesPrimSpec.bytesPrimFunctions_plain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms bytesPrimFunctions_plain

/-- info: 'IxCC.AiurBackend.BytesPrimSpec.BytesPrimContracts.ofCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BytesPrimContracts.ofCheck

/-- info: 'IxCC.AiurBackend.BytesPrimSpec.BytesPrimContracts.ofCheckGoldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BytesPrimContracts.ofCheckGoldilocks

/-- info: 'IxCC.AiurBackend.BytesPrimSpec.BytesPrimContracts.ofCheckBN254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BytesPrimContracts.ofCheckBN254

/-- info: 'IxCC.AiurBackend.BytesPrimSpec.BytesPrimContracts.ofCheckBLS12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BytesPrimContracts.ofCheckBLS12381

end AxiomFences

end IxCC.AiurBackend.BytesPrimSpec


