import IxCCAiur.BytesPrimCore
import Batteries.Tactic.OpenPrivate
import IxCCAiur.Blake3Spec
import IxCCAiur.Blake2bSpec
import IxCCAiur.WitnessIO
import IxCCAiur.TypedWorld
import IxCCAiur.FieldLowerProof
import Aiur.HeapMono
import Aiur.Generic.TypeFacts
import Aiur.Library.U64
import Aiur.Library.U64.Correctness
import Aiur.Library.U32
import Aiur.Library.U32.Correctness
import Aiur.Library.List
import Aiur.Library.List.Correctness
import Aiur.Library.Bytes
import Aiur.Library.Bytes.Correctness
import Aiur.Library.Blake3.Correctness
import Aiur.Library.Blake3.BlockLoop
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
   Blake3LibraryWorld Blake3Contracts checkBlake3Functions checkBlake3World blake3LibraryWorld_of_check
   eval_u8_to_field eval_u8_xor_check_right eval_u8_xor_split7_check_right eval_u8_join7
   binop_add binop_sub binop_mul binop_div
   evalExpr_call0_inv evalExpr_store_inv evalExpr_match_inv
   selectArm_nil_inv selectArm_cons_inv)
open IxCC.AiurBackend.Blake2bSpec
  (digest64V block128V Blake2b512LibraryWorld Blake2b512Contracts
   checkBlake2b512Functions checkBlake2b512World blake2b512LibraryWorld_of_check
   eval_u64_xor eval_iv
   u64OfBytes u64OfBytes_toNat u64b_u64OfBytes u64v_ofBytes
   u64_lo32_toNat u64_hi32_toNat u64_lo_hi_decomp u64_xor_bytes
   u64_rotr32_bytes u64_rotr24_bytes u64_rotr16_bytes u64_rotr63_bytes
   join7b join7b_toNat u64_add3_sound u64_add2_sound)
open IxCC.AiurBackend.WitnessIO
  (u8Ty byteStreamTy ByteStreamRel IxVMIOWorld checkIxvmIOFunctions
   ixvmIOWorld_of_blake3 ixvmIo_address_to_stream_sound)

open private mulE divE constrainEqE pack4U8Vars listNilE listConsE listNilP listConsP u8Idx pack7Expr pack3Expr pack4WordExpr wordToU8sBody cons4U8Body addrEqTailBody addrEqBody digestWordsEqAux digestWordsEqBody byteCrumbs4Body wVar rwVar bVar sVar letUnpackDigest digestToAddrBody addrToDigestBody prependDigestBody digestToStreamBody addrToStreamBody packRevAux packRevExpr take7Aux take7Body bytesEq8Body u64ToLeBody u64FromLeBody u64ToStreamBody u64FromStreamBody u32Of4 z8Expr blake3HashLeaf33Body blake3HashNode65B0Body blake3HashNode65Body blake3HashProj38Body blake3HashProj39Body blake3HashProjBody words8ToU64x4Body words8ToWordP4Body b2pAdd3XorRotrBody b2pAdd3XorRotr32Body b2pAdd3XorRotr16Body b2pAdd2XorRotr24Body b2pAdd2XorRotr63Body b2pGFnBody b2pRoundBody blake2bRound3Body b2pXorWordPU64Body b2pPermM b2pConstU64 b2pXorConstU64 b2m16Compress64Body pack16BytesModBody toFieldExpr isPlainExpr_toFieldExpr checkFnBody from IxCCAiur.BytesPrimCore

/-! ## Section 1: Pure Types, Representations & Algebraic Lemmas -/

/-- Core `Aiur.Ty` of a 32-byte `Bytes::Address` array (`[Field; 32]`). -/
def addressCoreTy : Aiur.Ty := .tuple (List.replicate 32 .field)

/-- Canonical `SourceValue F` representation of `Bytes::AddressRef = &[UInt8::U8; 32]`. -/
abbrev AddressRefRel {F : Type} [Field F] (h : Heap F)
    (addr : Aiur.Library.Bytes.Address) (ptr : SourceValue F) : Prop :=
  Aiur.Library.Bytes.RepAddressRef addressCoreTy h addr ptr

/-- Canonical `SourceValue F` representation of packed 8-word 32-bit digests (`[Field; 8]`). -/
def digestWordsVal {F : Type} [Field F] (ws : Vector UInt32 8) : SourceValue F :=
  .tuple (ws.toList.map fun w => .field (w.toNat : F))

/-- `FieldCompatible F` (`p ≥ 2^57`) implies `U32.Compatible F` (`p ≥ 3 * 2^32`). -/
theorem fieldCompatible_to_u32 {F : Type} [NatCast F] (fc : FieldCompatible F) :
    U32.Compatible F := by
  intro a ha b hb heq
  have hlt : 3 * U32.base < 2 ^ 57 := by unfold U32.base; omega
  exact fc (lt_trans ha hlt) (lt_trans hb hlt) heq

/-- Pack a list of bytes in little-endian base-256 order into a `Nat`. -/
def packBytesLE : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * packBytesLE bs

theorem packBytesLE_lt : ∀ (bs : List UInt8), packBytesLE bs < 256 ^ bs.length
  | [] => by simp [packBytesLE]
  | b :: bs => by
    have hb := b.toNat_lt
    have ih := packBytesLE_lt bs
    simp only [packBytesLE, List.length_cons, Nat.pow_succ]
    omega

theorem packBytesLE_lt_2p56 {bs : List UInt8} (hle : bs.length ≤ 7) :
    packBytesLE bs < 2 ^ 56 := by
  have h1 := packBytesLE_lt bs
  have h2 : 256 ^ bs.length ≤ 256 ^ 7 := Nat.pow_le_pow_right (by omega) hle
  have h3 : 256 ^ 7 = 2 ^ 56 := by decide
  omega

theorem packBytesLE_inj :
    ∀ {as bs : List UInt8}, as.length = bs.length → packBytesLE as = packBytesLE bs → as = bs
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hlen, hpack => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [packBytesLE] at hpack
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have hbyte : a.toNat = b.toNat := by omega
    have htail : packBytesLE as = packBytesLE bs := by omega
    have hab : a = b := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hbyte)
    rw [hab, packBytesLE_inj hlen htail]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

theorem packBytesLE_cast_inj {F : Type} [Field F] (fc : FieldCompatible F)
    {as bs : List UInt8} (hlen : as.length = bs.length) (hle : as.length ≤ 7)
    (heq : (packBytesLE as : F) = (packBytesLE bs : F)) : as = bs := by
  have hna : packBytesLE as < 2 ^ 57 := lt_trans (packBytesLE_lt_2p56 hle) (by decide)
  have hnb : packBytesLE bs < 2 ^ 57 := lt_trans (packBytesLE_lt_2p56 (hlen ▸ hle)) (by decide)
  exact packBytesLE_inj hlen (fc.natCast_inj hna hnb heq)

/-- Exact crumb decomposition identity for `b < 256`: combining adjacent pairs of binary
bits yields `(b / 2^(2k)) % 4`. -/
theorem byte_crumb_bits (n k : Nat) :
    (n / 2 ^ (2 * k)) % 2 + 2 * ((n / 2 ^ (2 * k + 1)) % 2) = (n / 2 ^ (2 * k)) % 4 := by
  have hpow : 2 ^ (2 * k + 1) = 2 ^ (2 * k) * 2 := Nat.pow_succ _ _
  rw [hpow, ← Nat.div_div_eq_div_mul]
  omega

/-- Closed 1-block form for `Aiur.Library.Blake3.hashModel` on any non-empty input strictly
shorter than 64 bytes (`flags = 11 = CHUNK_START | CHUNK_END | ROOT`). -/
theorem hashModel_short (bs : List UInt8) (hpos : 0 < bs.length) (hlt : bs.length < 64) :
    Aiur.Library.Blake3.hashModel bs =
      Blake3.Pure.compress Blake3.Pure.iv (Blake3.Pure.blockWords bs) 0 bs.length.toUInt32 11 := by
  unfold Aiur.Library.Blake3.hashModel
  rw [Aiur.Library.Blake3.hashBlocks_short bs 0 0 Blake3.Pure.iv [] hlt,
      Aiur.Library.Blake3.compressChunks_tail 0 Blake3.Pure.iv [] bs [] 0 0 (by omega)]
  simp only [List.append_nil, Nat.zero_add]
  have hfin := Aiur.Library.Blake3.finish_tail bs 0 0 Blake3.Pure.iv [] hpos
  simp only [Nat.mul_zero, Nat.zero_add, List.nil_append] at hfin
  rw [hfin, Aiur.Library.Blake3.compress_layer_singleton]
  rfl

/-- Closed 2-block form for `Aiur.Library.Blake3.hashModel` on any 65-byte input
(Block 0: `len = 64, flags = 1`; Block 1: `len = 1, flags = 10`). -/
theorem hashModel_65 (bs : List UInt8) (hlen : bs.length = 65) :
    Aiur.Library.Blake3.hashModel bs =
      let cv1 := Blake3.Pure.compress Blake3.Pure.iv (Blake3.Pure.blockWords (bs.take 64)) 0 64 1
      Blake3.Pure.compress cv1 (Blake3.Pure.blockWords (bs.drop 64)) 0 1 10 := by
  unfold Aiur.Library.Blake3.hashModel
  rw [Aiur.Library.Blake3.hashBlocks_step bs 0 0 Blake3.Pure.iv [] (by omega) (by decide)]
  have hdropLen : (bs.drop 64).length = 1 := by simp [hlen]
  rw [Aiur.Library.Blake3.hashBlocks_short (bs.drop 64) 1 0 _ [] (by omega),
      Aiur.Library.Blake3.compressChunks_tail 0 _ [] (bs.drop 64) [] 0 64 (by omega)]
  simp only [List.append_nil, Nat.zero_add]
  have hfin := Aiur.Library.Blake3.finish_tail (bs.drop 64) 1 0
    (Blake3.Pure.compress Blake3.Pure.iv (Blake3.Pure.blockWords (bs.take 64)) 0 64
      (Aiur.Library.Blake3.blockFlags (decide (0 = 0)) false false)) [] (by omega)
  simp only [Nat.mul_one, List.nil_append] at hfin
  rw [hfin, Aiur.Library.Blake3.compress_layer_singleton, hdropLen]
  rfl

/-- Padding a byte list of length `≤ 64` with trailing zeros to length 64 leaves
`Blake3.Pure.blockWords` unchanged. -/
theorem blockWords_pad64 (bs : List UInt8) (hle : bs.length ≤ 64) :
    Blake3.Pure.blockWords bs = Blake3.Pure.blockWords (bs ++ List.replicate (64 - bs.length) 0) := by
  apply Vector.ext
  intro k hk
  simp only [Blake3.Pure.blockWords, Vector.getElem_ofFn]
  apply congrArg Blake3.Pure.bytesWord
  apply Vector.ext
  intro b hb
  simp only [Vector.getElem_ofFn, List.getElem?_toArray]
  have hlen : (bs ++ List.replicate (64 - bs.length) (0 : UInt8)).length = 64 := by
    simp; omega
  have hidx : k * 4 + b < 64 := by omega
  by_cases hlt : k * 4 + b < bs.length
  · rw [List.getElem?_eq_getElem hlt,
        List.getElem?_eq_getElem (by omega : k * 4 + b < (bs ++ List.replicate (64 - bs.length) (0 : UInt8)).length),
        List.getElem_append_left hlt]
  · rw [List.getElem?_eq_none (by omega : bs.length ≤ k * 4 + b),
        List.getElem?_eq_getElem (by omega : k * 4 + b < (bs ++ List.replicate (64 - bs.length) (0 : UInt8)).length),
        List.getElem_append_right (by omega : bs.length ≤ k * 4 + b),
        List.getElem_replicate]
    rfl

/-- Convert a 64-element byte list to its 16-word `SourceValue F` block tuple `vecV (blockWords xs)`. -/
private def blockWordsVal {F : Type} [Field F] : List UInt8 → List (SourceValue F)
  | a :: b :: c :: d :: rest => w4 a b c d :: blockWordsVal rest
  | _ => []

private theorem blockWordsVal_len {F : Type} [Field F] :
    ∀ xs : List UInt8, (blockWordsVal (F := F) xs).length = xs.length / 4
  | [] | [_] | [_, _] | [_, _, _] => by simp [blockWordsVal]
  | _ :: _ :: _ :: _ :: rest => by
    simp only [blockWordsVal, List.length_cons, blockWordsVal_len rest]
    omega

private theorem blockWordsVal_getElem {F : Type} [Field F] :
    ∀ (xs : List UInt8) (k : Nat) (hk : k * 4 + 3 < xs.length),
      ∃ hlt : k < (blockWordsVal (F := F) xs).length,
        (blockWordsVal (F := F) xs)[k]'hlt =
          w4 (xs[k * 4]'(by omega)) (xs[k * 4 + 1]'(by omega))
             (xs[k * 4 + 2]'(by omega)) (xs[k * 4 + 3]'(by omega))
  | a :: b :: c :: d :: rest, 0, _ => ⟨by simp [blockWordsVal], rfl⟩
  | a :: b :: c :: d :: rest, k + 1, hk => by
    obtain ⟨hlt, he⟩ := blockWordsVal_getElem (F := F) rest k (by simp at hk; omega)
    refine ⟨by simp [blockWordsVal]; omega, ?_⟩
    simp only [blockWordsVal, List.getElem_cons_succ, he]
    have hget : ∀ (j n : Nat) (h1 : j < rest.length) (h2 : n < (a :: b :: c :: d :: rest).length),
        n = j + 1 + 1 + 1 + 1 → rest[j]'h1 = (a :: b :: c :: d :: rest)[n]'h2 := by
      intro j n h1 h2 hn; subst hn; simp only [List.getElem_cons_succ]
    have h0 := hget (k * 4) ((k + 1) * 4) (by simp at hk; omega) (by omega) (by omega)
    have h1 := hget (k * 4 + 1) ((k + 1) * 4 + 1) (by simp at hk; omega) (by omega) (by omega)
    have h2 := hget (k * 4 + 2) ((k + 1) * 4 + 2) (by simp at hk; omega) (by omega) (by omega)
    have h3 := hget (k * 4 + 3) ((k + 1) * 4 + 3) (by simp at hk; omega) (by omega) (by omega)
    rw [h0, h1, h2, h3]
    simp only [List.getElem_cons_succ]
  | [], _, hk | [_], _, hk | [_, _], _, hk | [_, _, _], _, hk => by simp at hk

private theorem blockWordsVal_eq_vecV {F : Type} [Field F] (xs : List UInt8)
    (hx : xs.length = 64) :
    (.tuple (blockWordsVal xs) : SourceValue F) = vecV (Blake3.Pure.blockWords xs) := by
  rw [vecV]
  congr 1
  apply List.ext_getElem (by simp [blockWordsVal_len, hx])
  intro k h1 h2
  have hk : k * 4 + 3 < xs.length := by rw [blockWordsVal_len, hx] at h1; omega
  obtain ⟨_, he⟩ := blockWordsVal_getElem (F := F) xs k hk
  rw [he, List.getElem_ofFn]
  simp only [Blake3.Pure.blockWords, Vector.getElem_ofFn, Fin.getElem_fin]
  have hbw :
      Blake3.Pure.bytesWord (Vector.ofFn fun b : Fin 4 => xs.toArray[k * 4 + b.val]?.getD 0) =
        Aiur.Library.Blake3.wordOfBytes xs[k * 4] xs[k * 4 + 1] xs[k * 4 + 2] xs[k * 4 + 3] := by
    rw [← Aiur.Library.Blake3.bytesWord_eq_wordOfBytes]
    apply congrArg Blake3.Pure.bytesWord
    apply Vector.ext
    intro b hb
    simp only [Vector.getElem_ofFn, List.getElem?_toArray]
    have h0 : xs[k * 4]? = some xs[k * 4] := List.getElem?_eq_getElem (by omega)
    have h1 : xs[k * 4 + 1]? = some xs[k * 4 + 1] := List.getElem?_eq_getElem (by omega)
    have h2 : xs[k * 4 + 2]? = some xs[k * 4 + 2] := List.getElem?_eq_getElem (by omega)
    have h3 : xs[k * 4 + 3]? = some xs[k * 4 + 3] := List.getElem?_eq_getElem (by omega)
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl <;>
      simp [h0, h1, h2, h3]
  rw [hbw, wv_wordOfBytes]

theorem isU32Word_eq_wv {F : Type} [Field F] {n : Nat} {v : SourceValue F}
    (hw : isU32Word n v) :
    n < U32.base ∧ v = wv (UInt32.ofNat n) := by
  obtain ⟨b0, b1, b2, b3, h0, h1, h2, h3, rfl, rfl⟩ := hw
  have hlt : U32.pack b0 b1 b2 b3 < U32.base := U32.pack_lt h0 h1 h2 h3
  refine ⟨hlt, ?_⟩
  let c0 := UInt8.ofNat b0
  let c1 := UInt8.ofNat b1
  let c2 := UInt8.ofNat b2
  let c3 := UInt8.ofNat b3
  have hc0 : c0.toNat = b0 := by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h0]
  have hc1 : c1.toNat = b1 := by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h1]
  have hc2 : c2.toNat = b2 := by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h2]
  have hc3 : c3.toNat = b3 := by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h3]
  have hwEq : Aiur.Library.Blake3.wordOfBytes c0 c1 c2 c3 = UInt32.ofNat (U32.pack b0 b1 b2 b3) := by
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change (Aiur.Library.Blake3.wordOfBytes c0 c1 c2 c3).toNat =
      (UInt32.ofNat (U32.pack b0 b1 b2 b3)).toNat
    rw [Aiur.Library.Blake3.wordOfBytes_toNat, hc0, hc1, hc2, hc3, UInt32.toNat_ofNat']
    have hmod : U32.pack b0 b1 b2 b3 % 2 ^ 32 = U32.pack b0 b1 b2 b3 :=
      Nat.mod_eq_of_lt hlt
    rw [hmod]
  rw [← hwEq, wv_wordOfBytes]
  simp [w4, bv, hc0, hc1, hc2, hc3]

theorem isU64Val_eq_u64v {F : Type} [Field F] {n : Nat} {v : SourceValue F}
    (hw : isU64Val n v) :
    n < U64.base ∧ v = u64v (UInt64.ofNat n) := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7, rfl, rfl⟩ := hw
  have hlt : U64.pack b0 b1 b2 b3 b4 b5 b6 b7 < U64.base :=
    U64.pack_lt h0 h1 h2 h3 h4 h5 h6 h7
  refine ⟨hlt, ?_⟩
  let u := UInt64.ofNat (U64.pack b0 b1 b2 b3 b4 b5 b6 b7)
  have huNat : u.toNat = U64.pack b0 b1 b2 b3 b4 b5 b6 b7 := by
    dsimp only [u]
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by unfold U64.base at hlt; exact hlt)
  have hpack := Blake3Spec.u64_pack u
  rw [huNat] at hpack
  have heq := (U64.pack_inj h0 h1 h2 h3 h4 h5 h6 h7
    (byte_lt _) (byte_lt _) (byte_lt _) (byte_lt _)
    (byte_lt _) (byte_lt _) (byte_lt _) (byte_lt _)).mp hpack.symm
  rcases heq with ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
  change _ = u64v u
  rw [Blake3Spec.u64v_eq]
  simp [bv, e0, e1, e2, e3, e4, e5, e6, e7]

theorem u64OfU32Pair_toNat (lo hi : UInt32) :
    (u64OfU32Pair lo hi).toNat = lo.toNat + 4294967296 * hi.toNat := by
  unfold u64OfU32Pair
  have h0 : lo.toNat < 4294967296 := lo.toNat_lt
  have h1 : hi.toNat < 4294967296 := hi.toNat_lt
  simp only [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem u64v_u64OfU32Pair {F : Type} [Field F] (lo hi : UInt32) :
    (u64v (u64OfU32Pair lo hi) : SourceValue F) =
      .tuple [ bv (Blake3.Pure.wordBytes lo)[0], bv (Blake3.Pure.wordBytes lo)[1]
             , bv (Blake3.Pure.wordBytes lo)[2], bv (Blake3.Pure.wordBytes lo)[3]
             , bv (Blake3.Pure.wordBytes hi)[0], bv (Blake3.Pure.wordBytes hi)[1]
             , bv (Blake3.Pure.wordBytes hi)[2], bv (Blake3.Pure.wordBytes hi)[3] ] := by
  have hlo := congrArg UInt32.toNat (wv_bytes lo)
  have hhi := congrArg UInt32.toNat (wv_bytes hi)
  rw [Aiur.Library.Blake3.wordOfBytes_toNat] at hlo hhi
  unfold U32.pack at hlo hhi
  have h := u64OfU32Pair_toNat lo hi
  have hl0 := (Blake3.Pure.wordBytes lo)[0].toNat_lt
  have hl1 := (Blake3.Pure.wordBytes lo)[1].toNat_lt
  have hl2 := (Blake3.Pure.wordBytes lo)[2].toNat_lt
  have hl3 := (Blake3.Pure.wordBytes lo)[3].toNat_lt
  have hh0 := (Blake3.Pure.wordBytes hi)[0].toNat_lt
  have hh1 := (Blake3.Pure.wordBytes hi)[1].toNat_lt
  have hh2 := (Blake3.Pure.wordBytes hi)[2].toNat_lt
  have hh3 := (Blake3.Pure.wordBytes hi)[3].toNat_lt
  rw [Blake3Spec.u64v_eq]
  simp only [bv, Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply congrArg (fun n : Nat => (n : F))
    rw [Blake3Spec.u64b_toNat, h, ← hlo, ← hhi]
    omega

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

private theorem eval_constantExpr_tuple_fields {world : World F} {locals : Environment F Nat}
    {h h' : Heap F} {r : SourceValue F} :
    ∀ (xs : List F),
      SourceSemantics.EvalExpr world [] locals
        (Generic.constantExpr (.tuple (xs.map (Value.field : F → Constant F)))) h r h' →
      r = .tuple (xs.map Value.field) ∧ h' = h := by
  intro xs ev
  simp only [Generic.constantExpr] at ev
  cases ev with | tuple hargs =>
  have hgo : ∀ {ys : List F} {vs : List (SourceValue F)} {h1 h2 : Heap F},
      EvalArgs world [] locals
        ((ys.map (Value.field : F → Constant F)).map Generic.constantExpr) h1 vs h2 →
      vs = ys.map Value.field ∧ h2 = h1 := by
    intro ys
    induction ys with
    | nil => intro vs h1 h2 ha; cases ha; exact ⟨rfl, rfl⟩
    | cons y yt ih =>
      intro vs h1 h2 ha
      simp only [List.map_cons, Generic.constantExpr] at ha
      cases ha with | cons h0 ht =>
      cases h0
      obtain ⟨rfl, rfl⟩ := ih ht
      exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hgo hargs
  exact ⟨rfl, rfl⟩

private theorem evalExit_constantExpr_tuple_fields {world : World F} {locals : Environment F Nat}
    {h h' : Heap F} {target : ExitTarget} {r : SourceValue F} :
    ∀ (xs : List F),
      ¬ EvalExit world [] locals
          (Generic.constantExpr (.tuple (xs.map (Value.field : F → Constant F)))) h target r h' := by
  intro xs ev
  simp only [Generic.constantExpr] at ev
  cases ev with | fromTuple hargs =>
  have hgo : ∀ {ys : List F} {h1 h2 : Heap F},
      ¬ EvalArgsExit world [] locals
        ((ys.map (Value.field : F → Constant F)).map Generic.constantExpr) h1 target r h2 := by
    intro ys
    induction ys with
    | nil => intro h1 h2 ha; cases ha
    | cons y yt ih =>
      intro h1 h2 ha
      simp only [List.map_cons, Generic.constantExpr] at ha
      cases ha with
      | head he => cases he
      | tail _ ht => exact ih ht
  exact hgo hargs

private theorem u8_raw_bit_decomp_of_check {s : Generic.Source F}
    (h : checkU8BitDecompTable s = true) :
    ∀ v h0 r h',
      EvalFn s.world "UInt8::raw_bit_decomposition" [v] h0 r h' →
      h' = h0 ∧ ∃ b : Nat, b < 256 ∧ v = .field (b : F) ∧
        r = .tuple ((List.range 8).map fun i => .field (((b / 2 ^ i) % 2 : Nat) : F)) := by
  simp only [checkU8BitDecompTable, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hNoFn, hMap⟩, hIn⟩, hOut⟩ := h
  have hNoFn' := checkNoFunction_sound hNoFn
  obtain ⟨m0, hm0, hin, hout⟩ := checkMap_sound hMap
  obtain ⟨ti, hti, hti_rows⟩ := checkTable_sound hIn
  obtain ⟨to_, hto, hto_rows⟩ := checkTable_sound hOut
  intro v h0 r h' ev
  cases ev with
  | intro prep body =>
    simp only [Generic.Source.world, sourceWorld, hNoFn', bind, Except.bind, pure, Except.pure] at prep
    cases hlook : lookupMap s.tables "UInt8::raw_bit_decomposition" [v] with
    | error _ => simp [hlook] at prep
    | ok row =>
      simp only [hlook, Except.ok.injEq, Prod.mk.injEq] at prep
      obtain ⟨rfl, rfl, rfl⟩ := prep
      obtain ⟨map, key, hfm, _, _, hkey, hmem, _⟩ := Aiur.lookupMap_spec hlook
      rw [hm0, Option.some.injEq] at hfm; subst hfm
      simp only [Aiur.Program.mapRows, hin, hout, hti, hto, hti_rows, hto_rows] at hmem
      obtain ⟨x, hx, hkeq, hreq⟩ := (mem_zip_map_iff (l := List.range 256)).mp hmem
      have hxlt : x < 256 := List.mem_range.mp hx
      subst hkeq hreq
      have hmapEq :
          ((List.range 8).map fun i => (Value.field (((x / 2 ^ i) % 2 : Nat) : F) : Constant F)) =
          ((List.range 8).map fun i => (((x / 2 ^ i) % 2 : Nat) : F)).map (Value.field : F → Constant F) := by
        rw [List.map_map]; rfl
      rw [hmapEq] at body
      obtain ⟨rfl, rfl⟩ := eval_constantExpr_tuple_fields _ body
      have hv := Aiur.Value.toConstant_spec hkey
      simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
        List.cons.injEq, and_true] at hv
      refine ⟨rfl, x, hxlt, hv.symm, ?_⟩
      simp [List.map_map, Function.comp_def]
  | returned prep body =>
    simp only [Generic.Source.world, sourceWorld, hNoFn', bind, Except.bind, pure, Except.pure] at prep
    cases hlook : lookupMap s.tables "UInt8::raw_bit_decomposition" [v] with
    | error _ => simp [hlook] at prep
    | ok row =>
      simp only [hlook, Except.ok.injEq, Prod.mk.injEq] at prep
      obtain ⟨rfl, rfl, rfl⟩ := prep
      obtain ⟨map, key, hfm, _, _, _, hmem, _⟩ := Aiur.lookupMap_spec hlook
      rw [hm0, Option.some.injEq] at hfm; subst hfm
      simp only [Aiur.Program.mapRows, hin, hout, hti, hto, hti_rows, hto_rows] at hmem
      obtain ⟨x, _, _, hreq⟩ := (mem_zip_map_iff (l := List.range 256)).mp hmem
      subst hreq
      have hmapEq :
          ((List.range 8).map fun i => (Value.field (((x / 2 ^ i) % 2 : Nat) : F) : Constant F)) =
          ((List.range 8).map fun i => (((x / 2 ^ i) % 2 : Nat) : F)).map (Value.field : F → Constant F) := by
        rw [List.map_map]; rfl
      rw [hmapEq] at body
      exact absurd body (evalExit_constantExpr_tuple_fields _)

/-- Soundness of `checkBytesPrimWorld`: builds `BytesPrimWorld s.world` directly from the
computable Boolean checks. -/
theorem bytesPrimWorld_of_check (fc : FieldCompatible F) {s : Generic.Source F}
    (h : checkBytesPrimWorld s = true) : BytesPrimWorld s.world := by
  simp only [checkBytesPrimWorld, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hTabs, hBit⟩, hU32⟩, hU64⟩, hB3⟩, hB2⟩, hIxvm⟩, hBP⟩ := h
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
      hasFn := ?_ }
  intro entry hmem
  have hent := (List.all_eq_true.mp hBP) entry hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq, checkFnBody] at hent
  exact worldHasFn_of_check s hent.1 hent.2

/-! ## Section 4: Evaluation Helpers & Certified `EvalFn` Soundness Theorems -/

private theorem hasFn_of_mem {world : World F} (w : BytesPrimWorld world)
    (nm : String) (ps : List String) (body : Aiur.Generic.Expr F)
    (hmem : (nm, ps, body) ∈ expectedBytesPrimFns (F := F)) :
    WorldHasFn world nm ps body :=
  w.hasFn (nm, ps, body) hmem

private theorem evalExpr_let_tuple3_inv {world : World F} {locals : Environment F Nat}
    {x y z : String} {e b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.letValue (.tuple [.bind x, .bind y, .bind z]) e b) h r h') :
    ∃ vx vy vz hm,
      EvalExpr world [] locals e h (.tuple [vx, vy, vz]) hm ∧
      EvalExpr world [] ((x, vx) :: (y, vy) :: (z, vz) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ _
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨vx, _ | ⟨vy, _ | ⟨vz, _ | _⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨vx, vy, vz, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExpr_let_tuple2_wild_inv {world : World F} {locals : Environment F Nat}
    {x : String} {e body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (.letValue (.tuple [.bind x, .wildcard]) e body) h r h') :
    ∃ vx vy h1,
      EvalExpr world [] locals e h (.tuple [vx, vy]) h1 ∧
      EvalExpr world [] ((x, vx) :: locals) body h1 r h' := by
  cases ev with | letValue hv hm hb =>
  rename_i inp _ _
  cases inp with
  | tuple vs =>
    rcases vs with _ | ⟨vx, _ | ⟨vy, _ | _⟩⟩ <;>
      simp [World.matchPattern, matchPatternWith, matchListWith] at hm
    subst hm
    exact ⟨vx, vy, _, hv, hb⟩
  | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExpr_call5_inv {world : World F} {locals : Environment F Nat}
    {nm : String} {e0 e1 e2 e3 e4 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call nm (some []) [e0, e1, e2, e3, e4]) h r h') :
    ∃ v0 v1 v2 v3 v4 h1 h2 h3 h4 h5,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 h2 ∧
      EvalExpr world [] locals e2 h2 v2 h3 ∧
      EvalExpr world [] locals e3 h3 v3 h4 ∧
      EvalExpr world [] locals e4 h4 v4 h5 ∧
      EvalFn world nm [v0, v1, v2, v3, v4] h5 r h' := by
  obtain ⟨vs, hm, hargs, hcal⟩ := evalExpr_call_inv ev
  cases hargs with | cons ev0 t1 =>
  cases t1 with | cons ev1 t2 =>
  cases t2 with | cons ev2 t3 =>
  cases t3 with | cons ev3 t4 =>
  cases t4 with | cons ev4 t5 =>
  cases t5
  exact ⟨_, _, _, _, _, _, _, _, _, _, ev0, ev1, ev2, ev3, ev4, hcal⟩

private theorem evalExpr_call3_inv {world : World F} {locals : Environment F Nat}
    {nm : String} {e0 e1 e2 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call nm (some []) [e0, e1, e2]) h r h') :
    ∃ v0 v1 v2 h1 h2 h3,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 h2 ∧
      EvalExpr world [] locals e2 h2 v2 h3 ∧
      EvalFn world nm [v0, v1, v2] h3 r h' := by
  obtain ⟨vs, hm, hargs, hcal⟩ := evalExpr_call_inv ev
  cases hargs with | cons ev0 t1 =>
  cases t1 with | cons ev1 t2 =>
  cases t2 with | cons ev2 t3 =>
  cases t3
  exact ⟨_, _, _, _, _, _, ev0, ev1, ev2, hcal⟩

private theorem evalExpr_call4_inv {world : World F} {locals : Environment F Nat}
    {nm : String} {e0 e1 e2 e3 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call nm (some []) [e0, e1, e2, e3]) h r h') :
    ∃ v0 v1 v2 v3 h1 h2 h3 h4,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 h2 ∧
      EvalExpr world [] locals e2 h2 v2 h3 ∧
      EvalExpr world [] locals e3 h3 v3 h4 ∧
      EvalFn world nm [v0, v1, v2, v3] h4 r h' := by
  obtain ⟨vs, hm, hargs, hcal⟩ := evalExpr_call_inv ev
  cases hargs with | cons ev0 t1 =>
  cases t1 with | cons ev1 t2 =>
  cases t2 with | cons ev2 t3 =>
  cases t3 with | cons ev3 t4 =>
  cases t4
  exact ⟨_, _, _, _, _, _, _, _, ev0, ev1, ev2, ev3, hcal⟩

private theorem evalExpr_load_inv {world : World F} {locals : Environment F Nat}
    {e : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.load e) h r h') :
    ∃ v, EvalExpr world [] locals e h v h' ∧ loadValue h' v = .ok r := by
  cases ev with | load eve hl => exact ⟨_, eve, hl⟩

private theorem evalExpr_array4_inv {world : World F} {locals : Environment F Nat}
    {e0 e1 e2 e3 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.array [e0, e1, e2, e3]) h r h') :
    ∃ v0 v1 v2 v3 h1 h2 h3,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 h2 ∧
      EvalExpr world [] locals e2 h2 v2 h3 ∧
      EvalExpr world [] locals e3 h3 v3 h' ∧
      r = .tuple [v0, v1, v2, v3] := by
  cases ev with
  | array hargs =>
    cases hargs with | cons ev0 t1 =>
    cases t1 with | cons ev1 t2 =>
    cases t2 with | cons ev2 t3 =>
    cases t3 with | cons ev3 t4 =>
    cases t4
    exact ⟨_, _, _, _, _, _, _, ev0, ev1, ev2, ev3, rfl⟩

private theorem evalArgs_cons_inv {world : World F} {locals : Environment F Nat}
    {e : Aiur.Generic.Expr F} {es : List (Aiur.Generic.Expr F)}
    {h h' : Heap F} {vs : List (SourceValue F)}
    (ev : EvalArgs world [] locals (e :: es) h vs h') :
    ∃ v vs' hm, EvalExpr world [] locals e h v hm ∧ EvalArgs world [] locals es hm vs' h' ∧
      vs = v :: vs' := by
  cases ev with | cons d rest => exact ⟨_, _, _, d, rest, rfl⟩

private theorem evalArgs_nil_inv {world : World F} {locals : Environment F Nat}
    {h h' : Heap F} {vs : List (SourceValue F)}
    (ev : EvalArgs world [] locals [] h vs h') :
    vs = [] ∧ h' = h := by
  cases ev; exact ⟨rfl, rfl⟩

private theorem evalExpr_array8_inv {world : World F} {locals : Environment F Nat}
    {e0 e1 e2 e3 e4 e5 e6 e7 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.array [e0, e1, e2, e3, e4, e5, e6, e7]) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 h1 h2 h3 h4 h5 h6 h7,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 h2 ∧
      EvalExpr world [] locals e2 h2 v2 h3 ∧
      EvalExpr world [] locals e3 h3 v3 h4 ∧
      EvalExpr world [] locals e4 h4 v4 h5 ∧
      EvalExpr world [] locals e5 h5 v5 h6 ∧
      EvalExpr world [] locals e6 h6 v6 h7 ∧
      EvalExpr world [] locals e7 h7 v7 h' ∧
      r = .tuple [v0, v1, v2, v3, v4, v5, v6, v7] := by
  cases ev with | array a0 =>
  obtain ⟨v0, _, _, d0, a1, rfl⟩ := evalArgs_cons_inv a0
  obtain ⟨v1, _, _, d1, a2, rfl⟩ := evalArgs_cons_inv a1
  obtain ⟨v2, _, _, d2, a3, rfl⟩ := evalArgs_cons_inv a2
  obtain ⟨v3, _, _, d3, a4, rfl⟩ := evalArgs_cons_inv a3
  obtain ⟨v4, _, _, d4, a5, rfl⟩ := evalArgs_cons_inv a4
  obtain ⟨v5, _, _, d5, a6, rfl⟩ := evalArgs_cons_inv a5
  obtain ⟨v6, _, _, d6, a7, rfl⟩ := evalArgs_cons_inv a6
  obtain ⟨v7, _, _, d7, a8, rfl⟩ := evalArgs_cons_inv a7
  obtain ⟨rfl, rfl⟩ := evalArgs_nil_inv a8
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, d0, d1, d2, d3, d4, d5, d6, d7, rfl⟩

private theorem evalExpr_array16_inv {world : World F} {locals : Environment F Nat}
    {e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (.array [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15]) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 h2 ∧
      EvalExpr world [] locals e2 h2 v2 h3 ∧
      EvalExpr world [] locals e3 h3 v3 h4 ∧
      EvalExpr world [] locals e4 h4 v4 h5 ∧
      EvalExpr world [] locals e5 h5 v5 h6 ∧
      EvalExpr world [] locals e6 h6 v6 h7 ∧
      EvalExpr world [] locals e7 h7 v7 h8 ∧
      EvalExpr world [] locals e8 h8 v8 h9 ∧
      EvalExpr world [] locals e9 h9 v9 h10 ∧
      EvalExpr world [] locals e10 h10 v10 h11 ∧
      EvalExpr world [] locals e11 h11 v11 h12 ∧
      EvalExpr world [] locals e12 h12 v12 h13 ∧
      EvalExpr world [] locals e13 h13 v13 h14 ∧
      EvalExpr world [] locals e14 h14 v14 h15 ∧
      EvalExpr world [] locals e15 h15 v15 h' ∧
      r = .tuple [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] := by
  cases ev with | array a0 =>
  obtain ⟨v0, _, _, d0, a1, rfl⟩ := evalArgs_cons_inv a0
  obtain ⟨v1, _, _, d1, a2, rfl⟩ := evalArgs_cons_inv a1
  obtain ⟨v2, _, _, d2, a3, rfl⟩ := evalArgs_cons_inv a2
  obtain ⟨v3, _, _, d3, a4, rfl⟩ := evalArgs_cons_inv a3
  obtain ⟨v4, _, _, d4, a5, rfl⟩ := evalArgs_cons_inv a4
  obtain ⟨v5, _, _, d5, a6, rfl⟩ := evalArgs_cons_inv a5
  obtain ⟨v6, _, _, d6, a7, rfl⟩ := evalArgs_cons_inv a6
  obtain ⟨v7, _, _, d7, a8, rfl⟩ := evalArgs_cons_inv a7
  obtain ⟨v8, _, _, d8, a9, rfl⟩ := evalArgs_cons_inv a8
  obtain ⟨v9, _, _, d9, a10, rfl⟩ := evalArgs_cons_inv a9
  obtain ⟨v10, _, _, d10, a11, rfl⟩ := evalArgs_cons_inv a10
  obtain ⟨v11, _, _, d11, a12, rfl⟩ := evalArgs_cons_inv a11
  obtain ⟨v12, _, _, d12, a13, rfl⟩ := evalArgs_cons_inv a12
  obtain ⟨v13, _, _, d13, a14, rfl⟩ := evalArgs_cons_inv a13
  obtain ⟨v14, _, _, d14, a15, rfl⟩ := evalArgs_cons_inv a14
  obtain ⟨v15, _, _, d15, a16, rfl⟩ := evalArgs_cons_inv a15
  obtain ⟨rfl, rfl⟩ := evalArgs_nil_inv a16
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, rfl⟩

private theorem evalExpr_tuple3_inv {world : World F} {locals : Environment F Nat}
    {e0 e1 e2 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.tuple [e0, e1, e2]) h r h') :
    ∃ v0 v1 v2 h1 h2,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 h2 ∧
      EvalExpr world [] locals e2 h2 v2 h' ∧
      r = .tuple [v0, v1, v2] := by
  cases ev with
  | tuple hargs =>
    cases hargs with | cons ev0 t1 =>
    cases t1 with | cons ev1 t2 =>
    cases t2 with | cons ev2 t3 =>
    cases t3
    exact ⟨_, _, _, _, _, ev0, ev1, ev2, rfl⟩

private theorem evalExpr_tuple4_inv {world : World F} {locals : Environment F Nat}
    {e0 e1 e2 e3 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.tuple [e0, e1, e2, e3]) h r h') :
    ∃ v0 v1 v2 v3 h1 h2 h3,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 h2 ∧
      EvalExpr world [] locals e2 h2 v2 h3 ∧
      EvalExpr world [] locals e3 h3 v3 h' ∧
      r = .tuple [v0, v1, v2, v3] := by
  cases ev with
  | tuple hargs =>
    cases hargs with | cons ev0 t1 =>
    cases t1 with | cons ev1 t2 =>
    cases t2 with | cons ev2 t3 =>
    cases t3 with | cons ev3 t4 =>
    cases t4
    exact ⟨_, _, _, _, _, _, _, ev0, ev1, ev2, ev3, rfl⟩

private theorem eval_var_eq {world : World F} {locals : Environment F Nat}
    {nm : String} {v r : SourceValue F} {h h' : Heap F}
    (hf : locals.find? (·.1 == nm) = some (nm, v))
    (ev : EvalExpr world [] locals (.var nm) h r h') :
    r = v ∧ h' = h := by
  obtain ⟨hl, rfl⟩ := evalExpr_var_inv ev
  rw [hf] at hl; injection hl with hp; injection hp with _ hv
  exact ⟨hv.symm, rfl⟩

private theorem eval_var_symm {world : World F} {locals : Environment F Nat}
    {nm : String} {v r : SourceValue F} {h h' : Heap F}
    (hf : locals.find? (·.1 == nm) = some (nm, v))
    (ev : EvalExpr world [] locals (.var nm) h r h') :
    v = r ∧ h = h' := by
  obtain ⟨rfl, rfl⟩ := eval_var_eq hf ev; exact ⟨rfl, rfl⟩

private theorem eval_lit_symm {world : World F} {locals : Environment F Nat}
    {x : F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.literal x) h r h') :
    .field x = r ∧ h = h' := by
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev; exact ⟨rfl, rfl⟩

private theorem eval_idx_var {world : World F} {locals : Environment F Nat}
    {nm : String} {vs : List (SourceValue F)} {i : Nat} {v r : SourceValue F} {h h' : Heap F}
    (hf : locals.find? (·.1 == nm) = some (nm, .tuple vs))
    (hg : vs[i]? = some v)
    (ev : EvalExpr world [] locals (.index (.var nm) i) h r h') :
    r = v ∧ h' = h := by
  obtain ⟨vt, evt, hproj⟩ := evalExpr_index_inv ev
  obtain ⟨rfl, rfl⟩ := eval_var_eq hf evt
  simp only [projectValue, hg, pure, Except.pure, Except.ok.injEq] at hproj
  exact ⟨hproj.symm, rfl⟩

private theorem eval_u8Idx_addr {world : World F} (w : BytesPrimWorld world)
    {locals : Environment F Nat} {nm : String} {addr : Aiur.Library.Bytes.Address}
    {i : Nat} (hi : i < 32) {r : SourceValue F} {h h' : Heap F}
    (hf : locals.find? (·.1 == nm) = some (nm, .tuple (addr.toList.map fun b => .field (b.toNat : F))))
    (ev : EvalExpr world [] locals (toFieldExpr (u8Idx nm i)) h r h') :
    r = .field (addr[i].toNat : F) ∧ h' = h := by
  simp only [u8Idx, toFieldExpr, callE, vE, Aiur.Generic.Expr.map, List.map] at ev
  obtain ⟨v0, h1, ev0, hcal⟩ := evalExpr_call1_inv ev
  have hget : (addr.toList.map fun b => (Value.field (b.toNat : F) : SourceValue F))[i]? =
      some (.field (addr[i].toNat : F)) := by
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_map]
    simp
  obtain ⟨rfl, rfl⟩ := eval_idx_var hf hget ev0
  exact w.u32.u8_to_field _ _ _ _ hcal

private theorem eval_pack7_addr {world : World F} (w : BytesPrimWorld world)
    {locals : Environment F Nat} {nm : String} {addr : Aiur.Library.Bytes.Address}
    {off : Nat} (hoff : off + 6 < 32) {r : SourceValue F} {h h' : Heap F}
    (hf : locals.find? (·.1 == nm) = some (nm, .tuple (addr.toList.map fun b => .field (b.toNat : F))))
    (ev : EvalExpr world [] locals (toFieldExpr (pack7Expr nm off)) h r h') :
    r = .field (((((((addr[off + 6].toNat : F) * 256 + (addr[off + 5].toNat : F)) * 256 +
        (addr[off + 4].toNat : F)) * 256 + (addr[off + 3].toNat : F)) * 256 +
        (addr[off + 2].toNat : F)) * 256 + (addr[off + 1].toNat : F)) * 256 +
        (addr[off].toNat : F)) ∧ h' = h := by
  simp only [pack7Expr, toFieldExpr, addE, mulE, litE, Aiur.Generic.Expr.map] at ev
  obtain ⟨_, _, _, evA5, evB0, hOpA6⟩ := evalExpr_binary_inv ev
  obtain ⟨_, _, _, evM5, evL5, hOpM5⟩ := evalExpr_binary_inv evA5
  obtain ⟨_, _, _, evA4, evB1, hOpA5⟩ := evalExpr_binary_inv evM5
  obtain ⟨_, _, _, evM4, evL4, hOpM4⟩ := evalExpr_binary_inv evA4
  obtain ⟨_, _, _, evA3, evB2, hOpA4⟩ := evalExpr_binary_inv evM4
  obtain ⟨_, _, _, evM3, evL3, hOpM3⟩ := evalExpr_binary_inv evA3
  obtain ⟨_, _, _, evA2, evB3, hOpA3⟩ := evalExpr_binary_inv evM3
  obtain ⟨_, _, _, evM2, evL2, hOpM2⟩ := evalExpr_binary_inv evA2
  obtain ⟨_, _, _, evA1, evB4, hOpA2⟩ := evalExpr_binary_inv evM2
  obtain ⟨_, _, _, evM1, evL1, hOpM1⟩ := evalExpr_binary_inv evA1
  obtain ⟨_, _, _, evA0, evB5, hOpA1⟩ := evalExpr_binary_inv evM1
  obtain ⟨_, _, _, evB6, evL0, hOpM0⟩ := evalExpr_binary_inv evA0
  obtain ⟨rfl, rfl⟩ := eval_u8Idx_addr w (by omega : off + 6 < 32) hf evB6
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evL0
  simp only [evalBinOp, Except.ok.injEq] at hOpM0; subst hOpM0
  obtain ⟨rfl, rfl⟩ := eval_u8Idx_addr w (by omega : off + 5 < 32) hf evB5
  simp only [evalBinOp, Except.ok.injEq] at hOpA1; subst hOpA1
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evL1
  simp only [evalBinOp, Except.ok.injEq] at hOpM1; subst hOpM1
  obtain ⟨rfl, rfl⟩ := eval_u8Idx_addr w (by omega : off + 4 < 32) hf evB4
  simp only [evalBinOp, Except.ok.injEq] at hOpA2; subst hOpA2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evL2
  simp only [evalBinOp, Except.ok.injEq] at hOpM2; subst hOpM2
  obtain ⟨rfl, rfl⟩ := eval_u8Idx_addr w (by omega : off + 3 < 32) hf evB3
  simp only [evalBinOp, Except.ok.injEq] at hOpA3; subst hOpA3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evL3
  simp only [evalBinOp, Except.ok.injEq] at hOpM3; subst hOpM3
  obtain ⟨rfl, rfl⟩ := eval_u8Idx_addr w (by omega : off + 2 < 32) hf evB2
  simp only [evalBinOp, Except.ok.injEq] at hOpA4; subst hOpA4
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evL4
  simp only [evalBinOp, Except.ok.injEq] at hOpM4; subst hOpM4
  obtain ⟨rfl, rfl⟩ := eval_u8Idx_addr w (by omega : off + 1 < 32) hf evB1
  simp only [evalBinOp, Except.ok.injEq] at hOpA5; subst hOpA5
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evL5
  simp only [evalBinOp, Except.ok.injEq] at hOpM5; subst hOpM5
  obtain ⟨rfl, rfl⟩ := eval_u8Idx_addr w (by omega : off < 32) hf evB0
  simp only [evalBinOp, Except.ok.injEq] at hOpA6; subst hOpA6
  exact ⟨by norm_num, rfl⟩

private theorem eval_pack3_addr {world : World F} (w : BytesPrimWorld world)
    {locals : Environment F Nat} {nm : String} {addr : Aiur.Library.Bytes.Address}
    {off : Nat} (hoff : off + 2 < 32) {r : SourceValue F} {h h' : Heap F}
    (hf : locals.find? (·.1 == nm) = some (nm, .tuple (addr.toList.map fun b => .field (b.toNat : F))))
    (ev : EvalExpr world [] locals (toFieldExpr (pack3Expr nm off)) h r h') :
    r = .field (((addr[off + 2].toNat : F) * 256 + (addr[off + 1].toNat : F)) * 256 +
        (addr[off].toNat : F)) ∧ h' = h := by
  simp only [pack3Expr, toFieldExpr, addE, mulE, litE, Aiur.Generic.Expr.map] at ev
  obtain ⟨_, _, _, evM1, evB0, hOpA2⟩ := evalExpr_binary_inv ev
  obtain ⟨_, _, _, evA1, evL1, hOpM1⟩ := evalExpr_binary_inv evM1
  obtain ⟨_, _, _, evM0, evB1, hOpA1⟩ := evalExpr_binary_inv evA1
  obtain ⟨_, _, _, evB2, evL0, hOpM0⟩ := evalExpr_binary_inv evM0
  obtain ⟨rfl, rfl⟩ := eval_u8Idx_addr w (by omega : off + 2 < 32) hf evB2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evL0
  simp only [evalBinOp, Except.ok.injEq] at hOpM0; subst hOpM0
  obtain ⟨rfl, rfl⟩ := eval_u8Idx_addr w (by omega : off + 1 < 32) hf evB1
  simp only [evalBinOp, Except.ok.injEq] at hOpA1; subst hOpA1
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evL1
  simp only [evalBinOp, Except.ok.injEq] at hOpM1; subst hOpM1
  obtain ⟨rfl, rfl⟩ := eval_u8Idx_addr w (by omega : off < 32) hf evB0
  simp only [evalBinOp, Except.ok.injEq] at hOpA2; subst hOpA2
  exact ⟨by norm_num, rfl⟩

private theorem eval_match_lit_wild_inv {world : World F} {locals : Environment F Nat}
    {scrut eZero eElse : Aiur.Generic.Expr F} {x : F} {h h' : Heap F} {r : SourceValue F}
    {lit : F}
    (ev : EvalExpr world [] locals
      (.matchValue scrut [(.literal lit, eZero), (.wildcard, eElse)]) h r h')
    (hscr : ∀ {v hm}, EvalExpr world [] locals scrut h v hm → v = .field x ∧ hm = h) :
    (x = lit ∧ EvalExpr world [] locals eZero h r h') ∨
    (x ≠ lit ∧ EvalExpr world [] locals eElse h r h') := by
  obtain ⟨vs, hm, bs, body, evs, hsel, evb⟩ := evalExpr_match_inv ev
  obtain ⟨rfl, rfl⟩ := hscr evs
  simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings,
    bind, Except.bind, pure, Except.pure] at hsel
  by_cases hxl : x = lit
  · subst hxl
    simp only [ite_true, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
    obtain ⟨rfl, rfl⟩ := hsel
    exact .inl ⟨rfl, evb⟩
  · simp [Ne.symm hxl] at hsel
    obtain ⟨rfl, rfl⟩ := hsel
    exact .inr ⟨hxl, evb⟩

omit [DecidableEq F] in
private theorem load_addressRef {h : Heap F} {addr : Aiur.Library.Bytes.Address}
    {ptr : SourceValue F} (hr : AddressRefRel h addr ptr) :
    loadValue h ptr = .ok (.tuple (addr.toList.map fun b => .field (b.toNat : F))) := by
  obtain ⟨a, v, rfl, hcell, hrep⟩ := hr
  rw [hrep] at hcell
  have hty : (Value.tuple (addr.toList.map fun b => (Value.field (b.toNat : F) : SourceValue F))).type =
      addressCoreTy := by
    simp only [Blake3Spec.type_tuple, List.map_map, Function.comp_def, addressCoreTy]
    congr 1
    apply List.ext_getElem (by simp)
    intro i h1 _
    simp [Value.type]
  simp [loadValue, hcell, hty, bind, Except.bind, pure, Except.pure]

/-! ### 4.1 `BytesPrim::word_to_u8s` and `BytesPrim::cons4_u8` -/

theorem eval_word_to_u8s {world : World F} (w : BytesPrimWorld world)
    {v r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::word_to_u8s" [v] h r h') :
    h' = h ∧ ∃ u : UInt32, v = .field (u.toNat : F) ∧ r = wv u := by
  have hfn := hasFn_of_mem w "BytesPrim::word_to_u8s" ["w"] (toFieldExpr wordToU8sBody) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [wordToU8sBody, toFieldExpr, callE, vE, Aiur.Generic.Expr.map, List.map] at body
  obtain ⟨vw, h1, ev1, hcalTB⟩ := evalExpr_call1_inv body
  obtain ⟨va, h0, evVar, hcalFF⟩ := evalExpr_call1_inv ev1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evVar
  obtain ⟨n, hlt, rfl, hw, hh1⟩ := w.u32.from_field _ _ _ _ hcalFF
  subst h1
  obtain ⟨rfl, rfl⟩ := w.u32.to_bytes n _ _ _ _ hw hcalTB
  obtain ⟨_, hwv⟩ := isU32Word_eq_wv hw
  have huNat : (UInt32.ofNat n).toNat = n := by
    rw [UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by unfold U32.base at hlt; exact hlt)
  exact ⟨rfl, UInt32.ofNat n, by rw [huNat], hwv⟩

private theorem evalExpr_store_listCons_u8 {world : World F} {locals : Environment F Nat}
    {eHd eTl : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (.store (.construct "Lists::Node" (some [.field]) "Cons" [eHd, eTl])) h r h') :
    ∃ vHd vTl h1 h2,
      EvalExpr world [] locals eHd h vHd h1 ∧
      EvalExpr world [] locals eTl h1 vTl h2 ∧
      r = .ptr (.enum byteStreamEnum) h2.length ∧
      h' = h2 ++ [.construct byteStreamEnum "Cons" [vHd, vTl]] := by
  obtain ⟨vc, h2, evC, rfl, rfl⟩ := evalExpr_store_inv ev
  cases evC with
  | construct hargs =>
    cases hargs with | cons evHd t1 =>
    cases t1 with | cons evTl t2 =>
    cases t2
    have hinst : instanceName [] "Lists::Node" (some [.field]) = byteStreamEnum := by decide +kernel
    simp only [hinst, Blake3Spec.type_construct]
    exact ⟨_, _, _, _, evHd, evTl, rfl, rfl⟩

private theorem evalExpr_store_listNil_u8 {world : World F} {locals : Environment F Nat}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (.store (.construct "Lists::Node" (some [.field]) "Nil" [])) h r h') :
    r = .ptr (.enum byteStreamEnum) h.length ∧
    h' = h ++ [.construct byteStreamEnum "Nil" []] := by
  obtain ⟨vc, h2, evC, rfl, rfl⟩ := evalExpr_store_inv ev
  cases evC with
  | construct hargs =>
    cases hargs
    have hinst : instanceName [] "Lists::Node" (some [.field]) = byteStreamEnum := by decide +kernel
    simp [hinst, Blake3Spec.type_construct]

theorem eval_cons4_u8 {world : World F} (w : BytesPrimWorld world)
    {b0 b1 b2 b3 : UInt8} {tailBs : List UInt8} {tail r : SourceValue F} {h h' : Heap F}
    (htail : ByteStreamRel h tailBs tail)
    (ev : EvalFn world "BytesPrim::cons4_u8" [bv b0, bv b1, bv b2, bv b3, tail] h r h') :
    Heap.Extends h h' ∧ ByteStreamRel h' (b0 :: b1 :: b2 :: b3 :: tailBs) r := by
  have hfn := hasFn_of_mem w "BytesPrim::cons4_u8" ["b0", "b1", "b2", "b3", "tail"]
    (toFieldExpr (cons4U8Body .field)) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [cons4U8Body, listConsE, toFieldExpr, vE, Aiur.Generic.Expr.map, List.map] at body
  obtain ⟨v0, p1, h0a, h1, ev0, evC1, rfl, rfl⟩ := evalExpr_store_listCons_u8 body
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) ev0
  obtain ⟨v1, p2, h1a, h2, ev1, evC2, rfl, rfl⟩ := evalExpr_store_listCons_u8 evC1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) ev1
  obtain ⟨v2, p3, h2a, h3, ev2, evC3, rfl, rfl⟩ := evalExpr_store_listCons_u8 evC2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) ev2
  obtain ⟨v3, pt, h3a, h4, ev3, evt, rfl, rfl⟩ := evalExpr_store_listCons_u8 evC3
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) ev3
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evt
  exact
    ⟨ (((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)).trans
        (Heap.Extends.snoc _ _)).trans (Heap.Extends.snoc _ _)
    , ByteStreamRel.allocCons (ByteStreamRel.allocCons (ByteStreamRel.allocCons
        (ByteStreamRel.allocCons htail))) ⟩

/-! ### 4.2 `BytesPrim::addr_eq` and `BytesPrim::digest_words_eq` -/

theorem eval_addr_eq_tail {world : World F} (w : BytesPrimWorld world)
    {a b : Aiur.Library.Bytes.Address} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : AddressRefRel h a pa) (hb : AddressRefRel h b pb)
    (ev : EvalFn world "BytesPrim::addr_eq_tail" [pa, pb] h r h') :
    r = .field (Aiur.Library.Bytes.addressEqTail F a b) ∧ h' = h := by
  have hfn := hasFn_of_mem w "BytesPrim::addr_eq_tail" ["a", "b"]
    (toFieldExpr addrEqTailBody) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [addrEqTailBody, toFieldExpr, letE, matchE, subE, litE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, Nat.cast_zero, Nat.cast_one] at body
  obtain ⟨av, h1, evA, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨pa', evPa, hlA⟩ := evalExpr_load_inv evA
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evPa
  rw [load_addressRef ha] at hlA; injection hlA with hAv; subst hAv
  obtain ⟨bvV, h2, evB, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨pb', evPb, hlB⟩ := evalExpr_load_inv evB
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evPb
  rw [load_addressRef hb] at hlB; injection hlB with hBv; subst hBv
  let avVal : SourceValue F := .tuple (a.toList.map fun x => .field (x.toNat : F))
  let bvVal : SourceValue F := .tuple (b.toList.map fun x => .field (x.toNat : F))
  have hSub7 : ∀ (off : Nat) (hoff : off + 6 < 32) {v : SourceValue F} {hm : Heap F},
      EvalExpr world [] [("bv", bvVal), ("av", avVal), ("a", pa), ("b", pb)]
        (.binary .sub (toFieldExpr (pack7Expr "av" off)) (toFieldExpr (pack7Expr "bv" off))) h v hm →
      v = .field (((((((((a[off + 6].toNat : F) * 256 + (a[off + 5].toNat : F)) * 256 +
          (a[off + 4].toNat : F)) * 256 + (a[off + 3].toNat : F)) * 256 +
          (a[off + 2].toNat : F)) * 256 + (a[off + 1].toNat : F)) * 256 + (a[off].toNat : F))) -
        (((((((b[off + 6].toNat : F) * 256 + (b[off + 5].toNat : F)) * 256 +
          (b[off + 4].toNat : F)) * 256 + (b[off + 3].toNat : F)) * 256 +
          (b[off + 2].toNat : F)) * 256 + (b[off + 1].toNat : F)) * 256 + (b[off].toNat : F))) ∧ hm = h := by
    intro off hoff v hm evs
    obtain ⟨vL, vR, h1', evL, evR, hop⟩ := evalExpr_binary_inv evs
    obtain ⟨hvL, hh1⟩ := eval_pack7_addr w (addr := a) hoff (by simp [avVal]) evL
    subst h1'
    obtain ⟨hvR, hhm⟩ := eval_pack7_addr w (addr := b) hoff (by simp [bvVal]) evR
    subst hm
    rw [hvL, hvR] at hop
    simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
    exact ⟨rfl, rfl⟩
  have hSub3 : ∀ {v : SourceValue F} {hm : Heap F},
      EvalExpr world [] [("bv", bvVal), ("av", avVal), ("a", pa), ("b", pb)]
        (.binary .sub (toFieldExpr (pack3Expr "av" 29)) (toFieldExpr (pack3Expr "bv" 29))) h v hm →
      v = .field (Aiur.Library.Bytes.limb5 F a - Aiur.Library.Bytes.limb5 F b) ∧ hm = h := by
    intro v hm evs
    obtain ⟨vL, vR, h1', evL, evR, hop⟩ := evalExpr_binary_inv evs
    obtain ⟨hvL, hh1⟩ := eval_pack3_addr w (addr := a) (by omega) (by simp [avVal]) evL
    subst h1'
    obtain ⟨hvR, hhm⟩ := eval_pack3_addr w (addr := b) (by omega) (by simp [bvVal]) evR
    subst hm
    rw [hvL, hvR] at hop
    simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
    exact ⟨rfl, rfl⟩
  unfold Aiur.Library.Bytes.addressEqTail
  rcases eval_match_lit_wild_inv k2 (fun {_ _} e => hSub7 1 (by omega) e) with ⟨h1eq, m2⟩ | ⟨h1ne, ev0⟩
  · simp only [show Aiur.Library.Bytes.limb1 F a - Aiur.Library.Bytes.limb1 F b = 0 from h1eq, ite_true]
    rcases eval_match_lit_wild_inv m2 (fun {_ _} e => hSub7 8 (by omega) e) with ⟨h2eq, m3⟩ | ⟨h2ne, ev0⟩
    · simp only [show Aiur.Library.Bytes.limb2 F a - Aiur.Library.Bytes.limb2 F b = 0 from h2eq, ite_true]
      rcases eval_match_lit_wild_inv m3 (fun {_ _} e => hSub7 15 (by omega) e) with ⟨h3eq, m4⟩ | ⟨h3ne, ev0⟩
      · simp only [show Aiur.Library.Bytes.limb3 F a - Aiur.Library.Bytes.limb3 F b = 0 from h3eq, ite_true]
        rcases eval_match_lit_wild_inv m4 (fun {_ _} e => hSub7 22 (by omega) e) with ⟨h4eq, m5⟩ | ⟨h4ne, ev0⟩
        · simp only [show Aiur.Library.Bytes.limb4 F a - Aiur.Library.Bytes.limb4 F b = 0 from h4eq, ite_true]
          rcases eval_match_lit_wild_inv m5 hSub3 with ⟨h5eq, ev1⟩ | ⟨h5ne, ev0⟩
          · simp only [h5eq, ite_true]
            obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev1
            exact ⟨rfl, rfl⟩
          · rw [ite_eq_right_iff.mpr fun h => absurd h h5ne]
            obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev0
            exact ⟨rfl, rfl⟩
        · rw [ite_eq_right_iff.mpr fun h => absurd h (show Aiur.Library.Bytes.limb4 F a - Aiur.Library.Bytes.limb4 F b ≠ 0 from h4ne)]
          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev0
          exact ⟨rfl, rfl⟩
      · rw [ite_eq_right_iff.mpr fun h => absurd h (show Aiur.Library.Bytes.limb3 F a - Aiur.Library.Bytes.limb3 F b ≠ 0 from h3ne)]
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev0
        exact ⟨rfl, rfl⟩
    · rw [ite_eq_right_iff.mpr fun h => absurd h (show Aiur.Library.Bytes.limb2 F a - Aiur.Library.Bytes.limb2 F b ≠ 0 from h2ne)]
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev0
      exact ⟨rfl, rfl⟩
  · rw [ite_eq_right_iff.mpr fun h => absurd h (show Aiur.Library.Bytes.limb1 F a - Aiur.Library.Bytes.limb1 F b ≠ 0 from h1ne)]
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev0
    exact ⟨rfl, rfl⟩

/-- Certified soundness of `BytesPrim::addr_eq(a, b)` reusing `Aiur.Library.Bytes.address_eq_spec`:
returns `1` iff `a = b`, `0` iff `a ≠ b`, without modifying the heap. -/
theorem eval_addr_eq (fc : FieldCompatible F) {world : World F} (w : BytesPrimWorld world)
    {a b : Aiur.Library.Bytes.Address} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : AddressRefRel h a pa) (hb : AddressRefRel h b pb)
    (ev : EvalFn world "BytesPrim::addr_eq" [pa, pb] h r h') :
    r = .field (if a = b then 1 else 0) ∧ h' = h := by
  have hfn := hasFn_of_mem w "BytesPrim::addr_eq" ["a", "b"]
    (toFieldExpr (addrEqBody "BytesPrim::")) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [addrEqBody, toFieldExpr, letE, matchE, subE, callE, litE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, Nat.cast_zero] at body
  obtain ⟨av, h1, evA, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨pa', evPa, hlA⟩ := evalExpr_load_inv evA
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evPa
  rw [load_addressRef ha] at hlA; injection hlA with hAv; subst hAv
  obtain ⟨bvV, h2, evB, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨pb', evPb, hlB⟩ := evalExpr_load_inv evB
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evPb
  rw [load_addressRef hb] at hlB; injection hlB with hBv; subst hBv
  let avVal : SourceValue F := .tuple (a.toList.map fun x => .field (x.toNat : F))
  let bvVal : SourceValue F := .tuple (b.toList.map fun x => .field (x.toNat : F))
  have hSub0 : ∀ {v hm},
      EvalExpr world [] [("bv", bvVal), ("av", avVal), ("a", pa), ("b", pb)]
        (.binary .sub (toFieldExpr (u8Idx "av" 0)) (toFieldExpr (u8Idx "bv" 0))) h v hm →
      v = .field ((a[0].toNat : F) - (b[0].toNat : F)) ∧ hm = h := by
    intro v hm evs
    obtain ⟨vL, vR, h1', evL, evR, hop⟩ := evalExpr_binary_inv evs
    obtain ⟨hvL, hh1⟩ := eval_u8Idx_addr w (addr := a) (by omega : 0 < 32) (by simp [avVal]) evL
    subst h1'
    obtain ⟨hvR, hhm⟩ := eval_u8Idx_addr w (addr := b) (by omega : 0 < 32) (by simp [bvVal]) evR
    subst hm
    rw [hvL, hvR] at hop
    simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
    exact ⟨rfl, rfl⟩
  rw [← Aiur.Library.Bytes.address_eq_spec fc.u64 a b]
  unfold Aiur.Library.Bytes.addressEq
  rcases eval_match_lit_wild_inv k2 hSub0 with ⟨h0eq, evTail⟩ | ⟨h0ne, ev0⟩
  · simp only [h0eq, ite_true]
    obtain ⟨v0, v1, h1', h2', eva0, eva1, hcal⟩ := evalExpr_call2_inv evTail
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) eva0
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) eva1
    exact eval_addr_eq_tail w ha hb hcal
  · rw [ite_eq_right_iff.mpr fun h => absurd h h0ne]
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev0
    exact ⟨rfl, rfl⟩

/-- Certified soundness of `BytesPrim::digest_words_eq(a, b)` on 8 `Field` words:
returns `1` iff all 8 words match, `0` otherwise, without modifying the heap. -/
theorem eval_digest_words_eq {world : World F} (w : BytesPrimWorld world)
    {as bs : Vector F 8} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::digest_words_eq"
      [.tuple (as.toList.map .field), .tuple (bs.toList.map .field)] h r h') :
    r = .field (if as = bs then 1 else 0) ∧ h' = h := by
  have hfn := hasFn_of_mem w "BytesPrim::digest_words_eq" ["a", "b"]
    (toFieldExpr digestWordsEqBody) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  have hgo : ∀ (k : Nat) (hk : k ≤ 8) {r : SourceValue F} {h' : Heap F},
      EvalExpr world []
        [("a", .tuple (as.toList.map .field)), ("b", .tuple (bs.toList.map .field))]
        (toFieldExpr (digestWordsEqAux k)) h r h' →
      h' = h ∧
      ((∀ (i : Nat) (hi : i < 8), 8 - k ≤ i → as[i] = bs[i]) ∧ r = .field 1 ∨
       (∃ (i : Nat) (hi : i < 8), 8 - k ≤ i ∧ as[i] ≠ bs[i]) ∧ r = .field 0) := by
    intro k
    induction k with
    | zero =>
      intro _ r h' evk
      simp only [digestWordsEqAux, toFieldExpr, litE, Aiur.Generic.Expr.map] at evk
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evk
      exact ⟨rfl, .inl ⟨fun i hi hge => by omega, by simp⟩⟩
    | succ k ih =>
      intro hk r h' evk
      simp only [digestWordsEqAux, toFieldExpr, matchE, subE, litE, vE,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evk
      have hidxLt : 7 - k < 8 := by omega
      have hSub : ∀ {v hm},
          EvalExpr world []
            [("a", .tuple (as.toList.map .field)), ("b", .tuple (bs.toList.map .field))]
            (.binary .sub (.index (.var "a") (7 - k)) (.index (.var "b") (7 - k))) h v hm →
          v = .field (as[7 - k] - bs[7 - k]) ∧ hm = h := by
        intro v hm evs
        obtain ⟨_, _, _, evL, evR, hop⟩ := evalExpr_binary_inv evs
        have hga : (as.toList.map (Value.field : F → SourceValue F))[7 - k]? = some (.field as[7 - k]) := by
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_map]; simp
        have hgb : (bs.toList.map (Value.field : F → SourceValue F))[7 - k]? = some (.field bs[7 - k]) := by
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_map]; simp
        obtain ⟨rfl, rfl⟩ := eval_idx_var (by simp) hga evL
        obtain ⟨rfl, rfl⟩ := eval_idx_var (by simp) hgb evR
        simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
        exact ⟨rfl, rfl⟩
      rcases eval_match_lit_wild_inv evk hSub with ⟨heq0, evNext⟩ | ⟨hne0, ev0⟩
      · simp only [Nat.cast_zero] at heq0
        have hEqAt : as[7 - k] = bs[7 - k] := sub_eq_zero.mp heq0
        obtain ⟨rfl, hres⟩ := ih (by omega) evNext
        rcases hres with ⟨hall, rfl⟩ | ⟨⟨j, hj, hge, hne⟩, rfl⟩
        · refine ⟨rfl, .inl ⟨fun i hi hge => ?_, rfl⟩⟩
          by_cases he : i = 7 - k
          · subst he; exact hEqAt
          · exact hall i hi (by omega)
        · exact ⟨rfl, .inr ⟨⟨j, hj, by omega, hne⟩, rfl⟩⟩
      · simp only [Nat.cast_zero] at hne0
        have hNeAt : as[7 - k] ≠ bs[7 - k] := fun h => hne0 (sub_eq_zero.mpr h)
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev0
        exact ⟨rfl, .inr ⟨⟨7 - k, hidxLt, by omega, hNeAt⟩, by simp⟩⟩
  obtain ⟨rfl, hres⟩ := hgo 8 (Nat.le_refl _) body
  rcases hres with ⟨hall, rfl⟩ | ⟨⟨i, hi, _, hne⟩, rfl⟩
  · have hEq : as = bs := Vector.ext fun i hi => hall i hi (by omega)
    simp [hEq]
  · have hNe : as ≠ bs := fun h => hne (by subst h; rfl)
    simp [hNe]

/-! ### 4.3 `BytesPrim::byte_crumbs4` -/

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
        , .field (((n / 64) % 4 : Nat) : F) ] := by
  have hfn := hasFn_of_mem w "BytesPrim::byte_crumbs4" ["b"]
    (toFieldExpr byteCrumbs4Body) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [byteCrumbs4Body, toFieldExpr, letE, callE, addE, mulE, litE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨vBits, h1, evBits, evTup⟩ := evalExpr_let_bind_inv body
  obtain ⟨vb, h0, evB, hcal⟩ := evalExpr_call1_inv evBits
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evB
  obtain ⟨hh1, n, hn, rfl, rfl⟩ := w.u8_raw_bit_decomp _ _ _ _ hcal
  subst h1
  obtain ⟨c0, c1, c2, c3, ha, hb, hc, ev0, ev1, ev2, ev3, rfl⟩ := evalExpr_tuple4_inv evTup
  have hBit : ∀ (k : Nat) (hk : k < 8) {res hm},
      EvalExpr world []
        [("bits", .tuple ((List.range 8).map fun i => .field (((n / 2 ^ i) % 2 : Nat) : F))),
         ("b", .field (n : F))]
        (.index (.var "bits") k) h res hm →
      res = .field (((n / 2 ^ k) % 2 : Nat) : F) ∧ hm = h := by
    intro k hk res hm evi
    have hg : ((List.range 8).map fun i =>
        (Value.field (((n / 2 ^ i) % 2 : Nat) : F) : SourceValue F))[k]? =
        some (.field (((n / 2 ^ k) % 2 : Nat) : F)) := by
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_map]
      simp [List.getElem_range]
    exact eval_idx_var (by simp) hg evi
  have hCrumb : ∀ (k : Nat) (hk : 2 * k + 1 < 8) {res hm},
      EvalExpr world []
        [("bits", .tuple ((List.range 8).map fun i => .field (((n / 2 ^ i) % 2 : Nat) : F))),
         ("b", .field (n : F))]
        (.binary .add (.index (.var "bits") (2 * k))
          (.binary .mul (.literal (2 : F)) (.index (.var "bits") (2 * k + 1)))) h res hm →
      res = .field (((n / 2 ^ (2 * k)) % 4 : Nat) : F) ∧ hm = h := by
    intro k hk res hm evc
    obtain ⟨_, _, _, evL, evR, hopA⟩ := evalExpr_binary_inv evc
    obtain ⟨rfl, rfl⟩ := hBit (2 * k) (by omega) evL
    obtain ⟨_, _, _, ev2, evHi, hopM⟩ := evalExpr_binary_inv evR
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev2
    obtain ⟨rfl, rfl⟩ := hBit (2 * k + 1) hk evHi
    simp only [evalBinOp, Except.ok.injEq] at hopM; subst hopM
    simp only [evalBinOp, Except.ok.injEq] at hopA; subst hopA
    refine ⟨?_, rfl⟩
    congr 1
    rw [← byte_crumb_bits n k]
    push_cast; ring
  obtain ⟨rfl, rfl⟩ := hCrumb 0 (by omega) ev0
  obtain ⟨rfl, rfl⟩ := hCrumb 1 (by omega) ev1
  obtain ⟨rfl, rfl⟩ := hCrumb 2 (by omega) ev2
  obtain ⟨rfl, rfl⟩ := hCrumb 3 (by omega) ev3
  exact ⟨rfl, n, hn, rfl, by norm_num⟩

/-! ### 4.4 Digest / Address / Stream Conversion Ops -/

/-- Pack a 32-byte `Bytes::Address` into 8 little-endian 32-bit `UInt32` words. -/
def addrToWords (addr : Aiur.Library.Bytes.Address) : Vector UInt32 8 :=
  Vector.ofFn fun i : Fin 8 =>
    Aiur.Library.Blake3.wordOfBytes
      addr[4 * i.val] addr[4 * i.val + 1] addr[4 * i.val + 2] addr[4 * i.val + 3]

private theorem cvBytes_getElem (cv : Vector UInt32 8) (i : Nat) (hi : i < 32) :
    (Blake3.Pure.cvBytes cv)[i]'hi = (Blake3.Pure.wordBytes cv[i / 4])[i % 4] := by
  simpa [Fin.getElem_fin] using Aiur.Library.Blake3.digest_bytes_spec cv ⟨i, hi⟩

theorem cvBytes_addrToWords (addr : Aiur.Library.Bytes.Address) :
    Blake3.Pure.cvBytes (addrToWords addr) = addr := by
  apply Vector.ext
  intro i hi
  rw [cvBytes_getElem (addrToWords addr) i hi]
  simp only [addrToWords, Vector.getElem_ofFn, Aiur.Library.Blake3.wordBytes_wordOfBytes]
  have hmod : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · simp [h0, show 4 * (i / 4) = i by omega]
  · simp [h1, show 4 * (i / 4) + 1 = i by omega]
  · simp [h2, show 4 * (i / 4) + 2 = i by omega]
  · simp [h3, show 4 * (i / 4) + 3 = i by omega]

theorem addrToWords_cvBytes (ws : Vector UInt32 8) :
    addrToWords (Blake3.Pure.cvBytes ws) = ws := by
  apply Vector.ext
  intro i hi
  simp only [addrToWords, Vector.getElem_ofFn]
  have h0 := cvBytes_getElem ws (4 * i) (by omega)
  have h1 := cvBytes_getElem ws (4 * i + 1) (by omega)
  have h2 := cvBytes_getElem ws (4 * i + 2) (by omega)
  have h3 := cvBytes_getElem ws (4 * i + 3) (by omega)
  simp only [show (4 * i) / 4 = i by omega, show (4 * i) % 4 = 0 by omega,
             show (4 * i + 1) / 4 = i by omega, show (4 * i + 1) % 4 = 1 by omega,
             show (4 * i + 2) / 4 = i by omega, show (4 * i + 2) % 4 = 2 by omega,
             show (4 * i + 3) / 4 = i by omega, show (4 * i + 3) % 4 = 3 by omega] at h0 h1 h2 h3
  rw [h0, h1, h2, h3, wv_bytes]

private theorem cvBytes_vec8_toList (u0 u1 u2 u3 u4 u5 u6 u7 : UInt32) :
    (Blake3.Pure.cvBytes #v[u0, u1, u2, u3, u4, u5, u6, u7]).toList =
      [ (Blake3.Pure.wordBytes u0)[0], (Blake3.Pure.wordBytes u0)[1],
        (Blake3.Pure.wordBytes u0)[2], (Blake3.Pure.wordBytes u0)[3],
        (Blake3.Pure.wordBytes u1)[0], (Blake3.Pure.wordBytes u1)[1],
        (Blake3.Pure.wordBytes u1)[2], (Blake3.Pure.wordBytes u1)[3],
        (Blake3.Pure.wordBytes u2)[0], (Blake3.Pure.wordBytes u2)[1],
        (Blake3.Pure.wordBytes u2)[2], (Blake3.Pure.wordBytes u2)[3],
        (Blake3.Pure.wordBytes u3)[0], (Blake3.Pure.wordBytes u3)[1],
        (Blake3.Pure.wordBytes u3)[2], (Blake3.Pure.wordBytes u3)[3],
        (Blake3.Pure.wordBytes u4)[0], (Blake3.Pure.wordBytes u4)[1],
        (Blake3.Pure.wordBytes u4)[2], (Blake3.Pure.wordBytes u4)[3],
        (Blake3.Pure.wordBytes u5)[0], (Blake3.Pure.wordBytes u5)[1],
        (Blake3.Pure.wordBytes u5)[2], (Blake3.Pure.wordBytes u5)[3],
        (Blake3.Pure.wordBytes u6)[0], (Blake3.Pure.wordBytes u6)[1],
        (Blake3.Pure.wordBytes u6)[2], (Blake3.Pure.wordBytes u6)[3],
        (Blake3.Pure.wordBytes u7)[0], (Blake3.Pure.wordBytes u7)[1],
        (Blake3.Pure.wordBytes u7)[2], (Blake3.Pure.wordBytes u7)[3] ] := by
  apply List.ext_getElem (by simp)
  intro i hi _
  have hlen : i < 32 := by simpa using hi
  rw [Vector.getElem_toList, cvBytes_getElem _ i hlen]
  interval_cases i <;> rfl

private theorem eval_unpackDigestStep {world : World F} (w : BytesPrimWorld world)
    {locals : Environment F Nat} {arrVar bindNm : String} {i : Nat}
    {vs : List (SourceValue F)} {v : SourceValue F} {body : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (hf : locals.find? (·.1 == arrVar) = some (arrVar, .tuple vs))
    (hg : vs[i]? = some v)
    (ev : EvalExpr world [] locals
      (.letValue (.bind bindNm)
        (.call "BytesPrim::word_to_u8s" (some []) [.index (.var arrVar) i]) body) h r h') :
    ∃ u : UInt32, v = .field (u.toNat : F) ∧
      EvalExpr world [] ((bindNm, wv u) :: locals) body h r h' := by
  obtain ⟨vw, hm, evCall, evBody⟩ := evalExpr_let_bind_inv ev
  obtain ⟨va, hm0, evIdx, hcal⟩ := evalExpr_call1_inv evCall
  obtain ⟨rfl, rfl⟩ := eval_idx_var hf hg evIdx
  obtain ⟨rfl, u, hv, rfl⟩ := eval_word_to_u8s w hcal
  exact ⟨u, hv, evBody⟩

private theorem eval_unpackDigest8 {world : World F} (w : BytesPrimWorld world)
    {locals : Environment F Nat} {arrVar : String} {varFn : String → Nat → String}
    {v0 v1 v2 v3 v4 v5 v6 v7 : SourceValue F} {body : Expr} {h h' : Heap F} {r : SourceValue F}
    (hf : locals.find? (·.1 == arrVar) = some (arrVar, .tuple [v0, v1, v2, v3, v4, v5, v6, v7]))
    (hDistinct : ∀ i, i < 8 → varFn "" i ≠ arrVar)
    (ev : EvalExpr world [] locals
      (toFieldExpr (letUnpackDigest "BytesPrim::" arrVar varFn body)) h r h') :
    ∃ u0 u1 u2 u3 u4 u5 u6 u7 : UInt32,
      .tuple [v0, v1, v2, v3, v4, v5, v6, v7] =
        (digestWordsVal #v[u0, u1, u2, u3, u4, u5, u6, u7] : SourceValue F) ∧
      EvalExpr world []
        ((varFn "" 7, wv u7) :: (varFn "" 6, wv u6) :: (varFn "" 5, wv u5) ::
         (varFn "" 4, wv u4) :: (varFn "" 3, wv u3) :: (varFn "" 2, wv u2) ::
         (varFn "" 1, wv u1) :: (varFn "" 0, wv u0) :: locals)
        (toFieldExpr body) h r h' := by
  have hSkip : ∀ (i : Nat) (hi : i < 8) (val : SourceValue F) (l : Environment F Nat),
      l.find? (·.1 == arrVar) = some (arrVar, .tuple [v0, v1, v2, v3, v4, v5, v6, v7]) →
      ((varFn "" i, val) :: l).find? (·.1 == arrVar) =
        some (arrVar, .tuple [v0, v1, v2, v3, v4, v5, v6, v7]) := by
    intro i hi val l hl
    simp [beq_eq_false_iff_ne.mpr (hDistinct i hi), hl]
  simp only [letUnpackDigest, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.foldr_cons, List.foldr_nil, toFieldExpr, letE, callE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
  obtain ⟨u0, rfl, ev1⟩ := eval_unpackDigestStep w hf rfl ev
  have hf1 := hSkip 0 (by omega) (wv u0) locals hf
  obtain ⟨u1, rfl, ev2⟩ := eval_unpackDigestStep w hf1 rfl ev1
  have hf2 := hSkip 1 (by omega) (wv u1) _ hf1
  obtain ⟨u2, rfl, ev3⟩ := eval_unpackDigestStep w hf2 rfl ev2
  have hf3 := hSkip 2 (by omega) (wv u2) _ hf2
  obtain ⟨u3, rfl, ev4⟩ := eval_unpackDigestStep w hf3 rfl ev3
  have hf4 := hSkip 3 (by omega) (wv u3) _ hf3
  obtain ⟨u4, rfl, ev5⟩ := eval_unpackDigestStep w hf4 rfl ev4
  have hf5 := hSkip 4 (by omega) (wv u4) _ hf4
  obtain ⟨u5, rfl, ev6⟩ := eval_unpackDigestStep w hf5 rfl ev5
  have hf6 := hSkip 5 (by omega) (wv u5) _ hf5
  obtain ⟨u6, rfl, ev7⟩ := eval_unpackDigestStep w hf6 rfl ev6
  have hf7 := hSkip 6 (by omega) (wv u6) _ hf6
  obtain ⟨u7, rfl, ev8⟩ := eval_unpackDigestStep w hf7 rfl ev7
  exact ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl, ev8⟩

private theorem eval_idx_wv {world : World F} {locals : Environment F Nat}
    {nm : String} {u : UInt32} {j : Nat} (hj : j < 4) {r : SourceValue F} {h h' : Heap F}
    (hf : locals.find? (·.1 == nm) = some (nm, wv u))
    (ev : EvalExpr world [] locals (.index (.var nm) j) h r h') :
    r = bv (Blake3.Pure.wordBytes u)[j] ∧ h' = h := by
  have hg : [(bv (F := F) (Blake3.Pure.wordBytes u)[0] : SourceValue F),
             bv (F := F) (Blake3.Pure.wordBytes u)[1],
             bv (F := F) (Blake3.Pure.wordBytes u)[2],
             bv (F := F) (Blake3.Pure.wordBytes u)[3]][j]? =
      some (bv (F := F) (Blake3.Pure.wordBytes u)[j]) := by
    interval_cases j <;> rfl
  exact eval_idx_var hf hg ev

/-- Certified soundness of `BytesPrim::digest_to_addr(d)`: converts 8 32-bit `Field` words
into a canonical heap-allocated `Bytes::AddressRef` (`&[UInt8::U8; 32]`). -/
theorem eval_digest_to_addr {world : World F} (w : BytesPrimWorld world)
    {v0 v1 v2 v3 v4 v5 v6 v7 r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::digest_to_addr" [.tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h') :
    Heap.Extends h h' ∧
    ∃ ws : Vector UInt32 8,
      .tuple [v0, v1, v2, v3, v4, v5, v6, v7] = digestWordsVal ws ∧
      AddressRefRel h' (Blake3.Pure.cvBytes ws) r := by
  have hfn := hasFn_of_mem w "BytesPrim::digest_to_addr" ["d"]
    (toFieldExpr (digestToAddrBody "BytesPrim::")) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  have hDis : ∀ i, i < 8 → wVar i ≠ "d" := by
    intro i hi; interval_cases i <;> decide
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, hEqW, evSt⟩ :=
    eval_unpackDigest8 w (by simp; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hDis body
  simp only [toFieldExpr, Aiur.Generic.Expr.map] at evSt
  obtain ⟨vArr, hm, evArr, rfl, rfl⟩ := evalExpr_store_inv evSt
  cases evArr with | array hargs =>
  let ws : Vector UInt32 8 := #v[u0, u1, u2, u3, u4, u5, u6, u7]
  let loc : Environment F Nat :=
    (wVar 7, wv u7) :: (wVar 6, wv u6) :: (wVar 5, wv u5) :: (wVar 4, wv u4) ::
    (wVar 3, wv u3) :: (wVar 2, wv u2) :: (wVar 1, wv u1) :: (wVar 0, wv u0) ::
    [("d", .tuple [v0, v1, v2, v3, v4, v5, v6, v7])]
  have hByte : ∀ (k : Nat) (hk : k < 32) {v : SourceValue F} {h1 h2 : Heap F},
      EvalExpr world [] loc (.index (.var (wVar (k / 4))) (k % 4)) h1 v h2 →
      v = bv (Blake3.Pure.cvBytes ws)[k] ∧ h2 = h1 := by
    intro k hk v h1 h2 evi
    rw [cvBytes_getElem ws k hk]
    have hr : k % 4 < 4 := by omega
    rcases (by omega : k / 4 = 0 ∨ k / 4 = 1 ∨ k / 4 = 2 ∨ k / 4 = 3 ∨
                       k / 4 = 4 ∨ k / 4 = 5 ∨ k / 4 = 6 ∨ k / 4 = 7) with
      hq' | hq' | hq' | hq' | hq' | hq' | hq' | hq' <;>
    · simp only [hq'] at evi ⊢
      exact eval_idx_wv hr (by simp [loc, wVar]; rfl) evi
  have hEvalKs : ∀ (ks : List Nat) (hks : ∀ k ∈ ks, k < 32)
      {vs : List (SourceValue F)} {h1 h2 : Heap F},
      EvalArgs world [] loc (ks.map fun i => .index (.var (wVar (i / 4))) (i % 4)) h1 vs h2 →
      h2 = h1 ∧ vs = ks.attach.map (fun ⟨k, hk⟩ => bv ((Blake3.Pure.cvBytes ws)[k]'(hks k hk))) := by
    intro ks
    induction ks with
    | nil => intro _ _ _ _ ha; cases ha; exact ⟨rfl, rfl⟩
    | cons k rest ih =>
      intro hks vs h1 h2 ha
      simp only [List.map_cons] at ha
      cases ha with | cons evK hrest =>
      obtain ⟨rfl, rfl⟩ := hByte k (hks k List.mem_cons_self) evK
      obtain ⟨rfl, rfl⟩ := ih (fun j hj => hks j (List.mem_cons_of_mem _ hj)) hrest
      exact ⟨rfl, by simp [List.attach_cons]⟩
  have hmapEq :
      (((List.range 32).map fun i => Expr.index (vE (wVar (i / 4))) (i % 4)).map
        (Aiur.Generic.Expr.map (Nat.cast : Nat → F))) =
      ((List.range 32).map fun i => .index (.var (wVar (i / 4))) (i % 4)) := by
    simp [List.map_map, Function.comp_def, vE, Aiur.Generic.Expr.map]
  rw [hmapEq] at hargs
  obtain ⟨rfl, rfl⟩ := hEvalKs (List.range 32) (fun k hk => List.mem_range.mp hk) hargs
  have hVsEq :
      ((List.range 32).attach.map fun ⟨k, hk⟩ =>
        (bv (F := F) ((Blake3.Pure.cvBytes ws)[k]'(List.mem_range.mp hk)) : SourceValue F)) =
      (Blake3.Pure.cvBytes ws).toList.map bv := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_map, List.getElem_attach, List.getElem_range, Vector.getElem_toList]
  rw [hVsEq]
  have hty : ∀ (xs : List UInt8), xs.length = 32 →
      (Value.tuple (xs.map (bv (F := F)))).type = addressCoreTy := by
    intro xs hlen
    rw [Blake3Spec.type_tuple, List.map_map, addressCoreTy]
    refine congrArg Aiur.Ty.tuple ?_
    apply List.ext_getElem (by simp [hlen])
    intro i _ _
    simp only [List.getElem_map, Function.comp_apply, bv, Value.type, List.getElem_replicate]
  rw [hty _ (by simp only [Vector.length_toList])]
  exact ⟨Heap.Extends.snoc _ _, ws, hEqW,
    ⟨hm.length, _, rfl, by simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero], rfl⟩⟩

private theorem eval_pack4Word_addr {world : World F} (w : BytesPrimWorld world)
    {locals : Environment F Nat} {nm : String} {addr : Aiur.Library.Bytes.Address}
    {i : Nat} (hi : i < 8) {r : SourceValue F} {h h' : Heap F}
    (hf : locals.find? (·.1 == nm) = some (nm, .tuple (addr.toList.map fun b => .field (b.toNat : F))))
    (ev : EvalExpr world [] locals (toFieldExpr (pack4WordExpr nm (4 * i))) h r h') :
    .field ((addrToWords addr)[i].toNat : F) = r ∧ h = h' := by
  simp only [pack4WordExpr, toFieldExpr, addE, mulE, litE, Aiur.Generic.Expr.map] at ev
  obtain ⟨_, _, _, evA2, evM3, hopA3⟩ := evalExpr_binary_inv ev
  obtain ⟨_, _, _, evA1, evM2, hopA2⟩ := evalExpr_binary_inv evA2
  obtain ⟨_, _, _, evB0, evM1, hopA1⟩ := evalExpr_binary_inv evA1
  obtain ⟨rfl, rfl⟩ := eval_u8Idx_addr w (by omega : 4 * i < 32) hf evB0
  obtain ⟨_, _, _, evC1, evB1, hopM1⟩ := evalExpr_binary_inv evM1
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evC1
  obtain ⟨rfl, rfl⟩ := eval_u8Idx_addr w (by omega : 4 * i + 1 < 32) hf evB1
  simp only [evalBinOp, Except.ok.injEq] at hopM1; subst hopM1
  simp only [evalBinOp, Except.ok.injEq] at hopA1; subst hopA1
  obtain ⟨_, _, _, evC2, evB2, hopM2⟩ := evalExpr_binary_inv evM2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evC2
  obtain ⟨rfl, rfl⟩ := eval_u8Idx_addr w (by omega : 4 * i + 2 < 32) hf evB2
  simp only [evalBinOp, Except.ok.injEq] at hopM2; subst hopM2
  simp only [evalBinOp, Except.ok.injEq] at hopA2; subst hopA2
  obtain ⟨_, _, _, evC3, evB3, hopM3⟩ := evalExpr_binary_inv evM3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evC3
  obtain ⟨rfl, rfl⟩ := eval_u8Idx_addr w (by omega : 4 * i + 3 < 32) hf evB3
  simp only [evalBinOp, Except.ok.injEq] at hopM3; subst hopM3
  simp only [evalBinOp, Except.ok.injEq] at hopA3; subst hopA3
  refine ⟨?_, rfl⟩
  congr 1
  simp only [addrToWords, Vector.getElem_ofFn, Aiur.Library.Blake3.wordOfBytes_toNat]
  unfold U32.pack
  push_cast
  ring

/-- Certified soundness of `BytesPrim::addr_to_digest(a)`: packs canonical `Bytes::AddressRef`
into 8 little-endian 32-bit `Field` words without modifying the heap. -/
theorem eval_addr_to_digest {world : World F} (w : BytesPrimWorld world)
    {addr : Aiur.Library.Bytes.Address} {pa r : SourceValue F} {h h' : Heap F}
    (ha : AddressRefRel h addr pa)
    (ev : EvalFn world "BytesPrim::addr_to_digest" [pa] h r h') :
    r = digestWordsVal (addrToWords addr) ∧ h' = h := by
  have hfn := hasFn_of_mem w "BytesPrim::addr_to_digest" ["a"]
    (toFieldExpr addrToDigestBody) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [addrToDigestBody, toFieldExpr, letE, vE, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map] at body
  obtain ⟨av, h1, evA, evArr⟩ := evalExpr_let_bind_inv body
  obtain ⟨pa', evPa, hlA⟩ := evalExpr_load_inv evA
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evPa
  rw [load_addressRef ha] at hlA; injection hlA with hAv; subst hAv
  cases evArr with | array hargs =>
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil] at hargs
  cases hargs with | cons ev0 t1 =>
  cases t1 with | cons ev1 t2 =>
  cases t2 with | cons ev2 t3 =>
  cases t3 with | cons ev3 t4 =>
  cases t4 with | cons ev4 t5 =>
  cases t5 with | cons ev5 t6 =>
  cases t6 with | cons ev6 t7 =>
  cases t7 with | cons ev7 t8 =>
  cases t8
  obtain ⟨hv0, hh0⟩ := eval_pack4Word_addr w (addr := addr) (by omega : 0 < 8) (by simp) ev0
  subst hh0
  obtain ⟨hv1, hh1⟩ := eval_pack4Word_addr w (addr := addr) (by omega : 1 < 8) (by simp) ev1
  subst hh1
  obtain ⟨hv2, hh2⟩ := eval_pack4Word_addr w (addr := addr) (by omega : 2 < 8) (by simp) ev2
  subst hh2
  obtain ⟨hv3, hh3⟩ := eval_pack4Word_addr w (addr := addr) (by omega : 3 < 8) (by simp) ev3
  subst hh3
  obtain ⟨hv4, hh4⟩ := eval_pack4Word_addr w (addr := addr) (by omega : 4 < 8) (by simp) ev4
  subst hh4
  obtain ⟨hv5, hh5⟩ := eval_pack4Word_addr w (addr := addr) (by omega : 5 < 8) (by simp) ev5
  subst hh5
  obtain ⟨hv6, hh6⟩ := eval_pack4Word_addr w (addr := addr) (by omega : 6 < 8) (by simp) ev6
  subst hh6
  obtain ⟨hv7, hh7⟩ := eval_pack4Word_addr w (addr := addr) (by omega : 7 < 8) (by simp) ev7
  subst hh7
  rw [← hv0, ← hv1, ← hv2, ← hv3, ← hv4, ← hv5, ← hv6, ← hv7]
  exact ⟨rfl, rfl⟩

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
      ByteStreamRel h' ((Blake3.Pure.cvBytes ws).toList ++ tailBs) r := by
  have hfn := hasFn_of_mem w "BytesPrim::prepend_digest" ["d", "tail"]
    (toFieldExpr (prependDigestBody "BytesPrim::")) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  have hDis : ∀ i, i < 8 → wVar i ≠ "d" := by intro i hi; interval_cases i <;> decide
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, hEqW, evStep⟩ :=
    eval_unpackDigest8 w (by simp; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hDis body
  simp only [toFieldExpr, callE, vE, Aiur.Generic.Expr.map, List.map] at evStep
  have hConsStep : ∀ {locals : Environment F Nat} {nm : String} {u : UInt32}
      {eTail : Aiur.Generic.Expr F} {bsTail : List UInt8} {h0 h2 : Heap F} {res : SourceValue F},
      locals.find? (·.1 == nm) = some (nm, wv u) →
      (∀ {vT h1}, EvalExpr world [] locals eTail h0 vT h1 →
        Heap.Extends h0 h1 ∧ ByteStreamRel h1 bsTail vT) →
      EvalExpr world [] locals
        (.call "BytesPrim::cons4_u8" (some [])
          [.index (.var nm) 0, .index (.var nm) 1, .index (.var nm) 2, .index (.var nm) 3, eTail])
        h0 res h2 →
      Heap.Extends h0 h2 ∧
      ByteStreamRel h2
        ((Blake3.Pure.wordBytes u)[0] :: (Blake3.Pure.wordBytes u)[1] ::
         (Blake3.Pure.wordBytes u)[2] :: (Blake3.Pure.wordBytes u)[3] :: bsTail) res := by
    intro locals nm u eTail bsTail h0 h2 res hfnm htl evc
    obtain ⟨_, _, _, _, _, _, _, _, _, _, e0, e1, e2, e3, et, hcal⟩ := evalExpr_call5_inv evc
    obtain ⟨rfl, rfl⟩ := eval_idx_wv (by omega : 0 < 4) hfnm e0
    obtain ⟨rfl, rfl⟩ := eval_idx_wv (by omega : 1 < 4) hfnm e1
    obtain ⟨rfl, rfl⟩ := eval_idx_wv (by omega : 2 < 4) hfnm e2
    obtain ⟨rfl, rfl⟩ := eval_idx_wv (by omega : 3 < 4) hfnm e3
    obtain ⟨ext1, hrel1⟩ := htl et
    obtain ⟨ext2, hrel2⟩ := eval_cons4_u8 w hrel1 hcal
    exact ⟨ext1.trans ext2, hrel2⟩
  have hTailBase : ∀ {vT h1},
      EvalExpr world []
        ((wVar 7, wv u7) :: (wVar 6, wv u6) :: (wVar 5, wv u5) :: (wVar 4, wv u4) ::
         (wVar 3, wv u3) :: (wVar 2, wv u2) :: (wVar 1, wv u1) :: (wVar 0, wv u0) ::
         [("d", .tuple [v0, v1, v2, v3, v4, v5, v6, v7]), ("tail", tail)])
        (.var "tail") h vT h1 →
      Heap.Extends h h1 ∧ ByteStreamRel h1 tailBs vT := by
    intro vT h1 evt
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp [wVar]; rfl) evt
    exact ⟨Heap.Extends.refl _, htail⟩
  obtain ⟨ext, hrel⟩ :=
    hConsStep (nm := wVar 0) (u := u0) (by simp [wVar]) (fun {_ _} e1 =>
    hConsStep (nm := wVar 1) (u := u1) (by simp [wVar]) (fun {_ _} e2 =>
    hConsStep (nm := wVar 2) (u := u2) (by simp [wVar]) (fun {_ _} e3 =>
    hConsStep (nm := wVar 3) (u := u3) (by simp [wVar]) (fun {_ _} e4 =>
    hConsStep (nm := wVar 4) (u := u4) (by simp [wVar]) (fun {_ _} e5 =>
    hConsStep (nm := wVar 5) (u := u5) (by simp [wVar]) (fun {_ _} e6 =>
    hConsStep (nm := wVar 6) (u := u6) (by simp [wVar]) (fun {_ _} e7 =>
    hConsStep (nm := wVar 7) (u := u7) (by simp [wVar]) hTailBase e7) e6) e5) e4) e3) e2) e1) evStep
  refine ⟨ext, #v[u0, u1, u2, u3, u4, u5, u6, u7], hEqW, ?_⟩
  rw [cvBytes_vec8_toList]
  exact hrel

/-- Certified soundness of `BytesPrim::digest_to_stream(d)`: encodes 8 32-bit `Field` words
directly into a 32-byte `Bytes::Stream`. -/
theorem eval_digest_to_stream {world : World F} (w : BytesPrimWorld world)
    {v0 v1 v2 v3 v4 v5 v6 v7 r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::digest_to_stream"
      [.tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h') :
    Heap.Extends h h' ∧
    ∃ ws : Vector UInt32 8,
      .tuple [v0, v1, v2, v3, v4, v5, v6, v7] = digestWordsVal ws ∧
      ByteStreamRel h' (Blake3.Pure.cvBytes ws).toList r := by
  have hfn := hasFn_of_mem w "BytesPrim::digest_to_stream" ["d"]
    (toFieldExpr (digestToStreamBody "BytesPrim::" .field)) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [digestToStreamBody, listNilE, toFieldExpr, callE, vE, Aiur.Generic.Expr.map,
    List.map] at body
  obtain ⟨vd, vnil, h1, h2, evD, evNil, hcal⟩ := evalExpr_call2_inv body
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evD
  obtain ⟨rfl, rfl⟩ := evalExpr_store_listNil_u8 evNil
  obtain ⟨ext2, ws, hEqW, hrel⟩ := eval_prepend_digest w (ByteStreamRel.allocNil h) hcal
  simp only [List.append_nil] at hrel
  exact ⟨(Heap.Extends.snoc _ _).trans ext2, ws, hEqW, hrel⟩

/-- Certified soundness of `BytesPrim::addr_to_stream(a)`: converts canonical `Bytes::AddressRef`
directly into a 32-byte `Bytes::Stream` via `IxVMIO::address_to_stream`. -/
theorem eval_addr_to_stream {world : World F} (w : BytesPrimWorld world)
    {addr : Aiur.Library.Bytes.Address} {pa r : SourceValue F} {h h' : Heap F}
    (ha : AddressRefRel h addr pa)
    (ev : EvalFn world "BytesPrim::addr_to_stream" [pa] h r h') :
    Heap.Extends h h' ∧ ByteStreamRel h' addr.toList r := by
  have hfn := hasFn_of_mem w "BytesPrim::addr_to_stream" ["a"]
    (toFieldExpr addrToStreamBody) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [addrToStreamBody, toFieldExpr, callE, vE, Aiur.Generic.Expr.map, List.map] at body
  obtain ⟨va, h1, evLoad, hcal⟩ := evalExpr_call1_inv body
  obtain ⟨pa', evPa, hlA⟩ := evalExpr_load_inv evLoad
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evPa
  rw [load_addressRef ha] at hlA; injection hlA with hAv; subst hAv
  exact ixvmIo_address_to_stream_sound w.ixvm (by simp) hcal

/-! ### 4.5 `BytesPrim::take7`, `BytesPrim::bytes_eq_8`, and `u64_{to,from}_{le,stream}` -/

private def packRevVal (acc : Nat) : List UInt8 → Nat
  | [] => acc
  | b :: bs => packRevVal (b.toNat + 256 * acc) bs

private theorem packRevVal_eq (bs : List UInt8) :
    ∀ acc : Nat, packRevVal acc bs = packBytesLE bs.reverse + 256 ^ bs.length * acc := by
  induction bs with
  | nil => intro acc; simp [packRevVal, packBytesLE]
  | cons b bs ih =>
    intro acc
    simp only [packRevVal, ih, List.reverse_cons, List.length_cons, Nat.pow_succ]
    have hApp : ∀ (xs : List UInt8) (x : UInt8),
        packBytesLE (xs ++ [x]) = packBytesLE xs + 256 ^ xs.length * x.toNat := by
      intro xs x
      induction xs with
      | nil => simp [packBytesLE]
      | cons y ys ihy =>
        simp only [List.cons_append, packBytesLE, ihy, List.length_cons, Nat.pow_succ]
        ring
    rw [hApp, List.length_reverse]
    ring

private theorem eval_packRevAux {world : World F} (w : BytesPrimWorld world)
    {locals : Environment F Nat} {h : Heap F} :
    ∀ (revEs : List Expr) (revBs : List UInt8) (accE : Expr) (accN : Nat)
      {r : SourceValue F} {h' : Heap F},
      List.Forall₂ (fun e b => ∀ {v hm},
        EvalExpr world [] locals (toFieldExpr e) h v hm → v = bv b ∧ hm = h) revEs revBs →
      (∀ {v hm}, EvalExpr world [] locals (toFieldExpr accE) h v hm →
        v = .field (accN : F) ∧ hm = h) →
      EvalExpr world [] locals (toFieldExpr (packRevAux accE revEs)) h r h' →
      r = .field (packRevVal accN revBs : F) ∧ h' = h
  | [], [], accE, accN, _, _, .nil, hacc, ev => hacc ev
  | e :: es, b :: bs, accE, accN, r, h', .cons hhead htail, hacc, ev => by
    simp only [packRevAux] at ev
    apply eval_packRevAux w es bs _ (b.toNat + 256 * accN) htail _ ev
    intro v hm evStep
    simp only [toFieldExpr, addE, mulE, callE, litE, Aiur.Generic.Expr.map, List.map] at evStep
    obtain ⟨_, _, _, evU, evMul, hopA⟩ := evalExpr_binary_inv evStep
    obtain ⟨vb, h1, evB, hcalU⟩ := evalExpr_call1_inv evU
    obtain ⟨rfl, rfl⟩ := hhead evB
    obtain ⟨rfl, rfl⟩ := w.u32.u8_to_field _ _ _ _ hcalU
    obtain ⟨_, _, _, ev256, evAcc, hopM⟩ := evalExpr_binary_inv evMul
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev256
    obtain ⟨rfl, rfl⟩ := hacc evAcc
    simp only [evalBinOp, Except.ok.injEq] at hopM; subst hopM
    simp only [evalBinOp, Except.ok.injEq] at hopA; subst hopA
    refine ⟨?_, rfl⟩
    simp only [Value.field.injEq]
    push_cast; ring

omit [DecidableEq F] in
private theorem load_byteStream_nil {h : Heap F} {ptr : SourceValue F}
    (hs : ByteStreamRel h [] ptr) :
    loadValue h ptr = .ok (.construct byteStreamEnum "Nil" []) := by
  cases hs with | nil hcell =>
  simp [loadValue, hcell, Blake3Spec.type_construct, bind, Except.bind, pure, Except.pure]

omit [DecidableEq F] in
private theorem load_byteStream_cons {h : Heap F} {b : UInt8} {bs : List UInt8}
    {ptr : SourceValue F} (hs : ByteStreamRel h (b :: bs) ptr) :
    ∃ tailPtr, loadValue h ptr = .ok (.construct byteStreamEnum "Cons" [bv b, tailPtr]) ∧
      ByteStreamRel h bs tailPtr := by
  cases hs with | cons hcell hhd htl =>
  cases hhd
  refine ⟨_, ?_, htl⟩
  simp [loadValue, hcell, Blake3Spec.type_construct, bind, Except.bind, pure, Except.pure]

private theorem bName_ne_of_lt {k m : Nat} (hkm : k < m) (hm : m < 7) :
    bVar k ≠ bVar m := by
  have hk : k < 7 := by omega
  interval_cases k <;> interval_cases m <;> first | omega | decide

private theorem bName_ne_sName (k m : Nat) :
    bVar k ≠ sVar m := by
  intro h
  have hc := congrArg (fun s => s.toList.head?) h
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ <;>
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp [bVar, sVar] at hc

private theorem eval_take7Aux {world : World F} (w : BytesPrimWorld world) {h : Heap F} :
    ∀ (rem : Nat) (curE : Expr) (revEs : List Expr) (revBs : List UInt8) (bs : List UInt8)
      (locals : Environment F Nat) (curVal r : SourceValue F) (h' : Heap F),
      revEs.length + rem ≤ 7 →
      List.Forall₂ (fun e b => ∀ {v hm},
        EvalExpr world [] locals (toFieldExpr e) h v hm → v = bv b ∧ hm = h) revEs revBs →
      (∀ {v hm}, EvalExpr world [] locals (toFieldExpr curE) h v hm → v = curVal ∧ hm = h) →
      (∀ e ∈ revEs, ∃ k, k < revEs.length ∧ e = vE (bVar k)) →
      ByteStreamRel h bs curVal →
      EvalExpr world [] locals (toFieldExpr (take7Aux .field rem curE revEs)) h r h' →
      h' = h ∧ ∃ rest,
        r = .tuple
          [ .field ((revBs.length + min bs.length rem : Nat) : F)
          , .field ((packBytesLE (revBs.reverse ++ bs.take rem) : Nat) : F)
          , rest ] ∧
        ByteStreamRel h (bs.drop rem) rest
  | 0, curE, revEs, revBs, bs, locals, curVal, r, h', _, hRev, hCur, _, hBs, ev => by
    simp only [take7Aux, packRevExpr, toFieldExpr, litE, Aiur.Generic.Expr.map, List.map] at ev
    obtain ⟨v0, v1, v2, h1, h2, ev0, ev1, ev2, rfl⟩ := evalExpr_tuple3_inv ev
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev0
    obtain ⟨rfl, rfl⟩ := eval_packRevAux w revEs revBs (litE 0) 0 hRev
      (fun evL => by
        simp only [toFieldExpr, litE, Aiur.Generic.Expr.map] at evL
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evL
        exact ⟨by simp, rfl⟩) ev1
    obtain ⟨hv2, rfl⟩ := hCur ev2
    have hlen : revEs.length = revBs.length := hRev.length_eq
    rw [hv2, packRevVal_eq, Nat.mul_zero, Nat.add_zero, hlen]
    exact ⟨rfl, curVal, by simp, hBs⟩
  | rem + 1, curE, revEs, revBs, bs, locals, curVal, r, h', hLe7, hRev, hCur, hBnd, hBs, ev => by
    simp only [take7Aux, listNilP, listConsP, packRevExpr, toFieldExpr, matchE, litE, vE,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
    obtain ⟨vScr, hm, binds, armBody, evScr, hsel, evArm⟩ := evalExpr_match_inv ev
    obtain ⟨vPtr, evPtr, hlPtr⟩ := evalExpr_load_inv evScr
    obtain ⟨hvPtr, hhm⟩ := hCur evPtr
    subst hm
    rw [hvPtr] at hlPtr
    have hNodeCtor : constructorName [] (.named "Lists::Node" [.field]) = byteStreamEnum := by
      decide +kernel
    cases bs with
    | nil =>
      rw [load_byteStream_nil hBs] at hlPtr; injection hlPtr with hScr; subst hScr
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hNodeCtor,
        matchListWith, bind, Except.bind, pure, Except.pure] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      simp only [List.nil_append] at evArm
      obtain ⟨v0, v1, v2, h1, h2, ev0, ev1, ev2, rfl⟩ := evalExpr_tuple3_inv evArm
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev0
      obtain ⟨rfl, rfl⟩ := eval_packRevAux w revEs revBs (litE 0) 0 hRev
        (fun evL => by
          simp only [toFieldExpr, litE, Aiur.Generic.Expr.map] at evL
          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evL
          exact ⟨by simp, rfl⟩) ev1
      obtain ⟨hv2, rfl⟩ := hCur ev2
      have hlen : revEs.length = revBs.length := hRev.length_eq
      rw [hv2, packRevVal_eq, Nat.mul_zero, Nat.add_zero, hlen]
      exact ⟨rfl, curVal, by simp, hBs⟩
    | cons b restBs =>
      obtain ⟨tailPtr, hload, hTailBs⟩ := load_byteStream_cons hBs
      rw [hload] at hlPtr; injection hlPtr with hScr; subst hScr
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hNodeCtor,
        matchListWith, bind, Except.bind, pure, Except.pure] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      let bi := bVar revEs.length
      let si := sVar (revEs.length + 1)
      have hBiNeSi : bi ≠ si := bName_ne_sName _ _
      have hRevLift : List.Forall₂ (fun e x => ∀ {v hm},
          EvalExpr world [] ((bi, bv b) :: (si, tailPtr) :: locals) (toFieldExpr e) h v hm →
          v = bv x ∧ hm = h) revEs revBs := by
        have hgo : ∀ {es : List Expr} {xs : List UInt8},
            List.Forall₂ (fun e x => ∀ {v hm},
              EvalExpr world [] locals (toFieldExpr e) h v hm → v = bv x ∧ hm = h) es xs →
            (∀ e ∈ es, ∃ k, k < revEs.length ∧ e = vE (bVar k)) →
            List.Forall₂ (fun e x => ∀ {v hm},
              EvalExpr world [] ((bi, bv b) :: (si, tailPtr) :: locals) (toFieldExpr e) h v hm →
              v = bv x ∧ hm = h) es xs := by
          intro es xs hf2
          induction hf2 with
          | nil => intro _; exact .nil
          | @cons e x es' xs' hhd _ ih =>
            intro hbnd
            obtain ⟨k, hkl, rfl⟩ := hbnd e List.mem_cons_self
            have hne1 : bi ≠ bVar k :=
              Ne.symm (bName_ne_of_lt hkl (by omega))
            have hne2 : si ≠ bVar k :=
              Ne.symm (bName_ne_sName k (revEs.length + 1))
            refine .cons ?_ (ih fun e' he' => hbnd e' (List.mem_cons_of_mem _ he'))
            intro v hm evV
            simp only [toFieldExpr, vE, Aiur.Generic.Expr.map] at evV
            obtain ⟨hl, rfl⟩ := evalExpr_var_inv evV
            simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hne1,
              beq_eq_false_iff_ne.mpr hne2] at hl
            exact hhd (by simp only [toFieldExpr, vE, Aiur.Generic.Expr.map]; exact EvalExpr.var hl)
        exact hgo hRev hBnd
      have hRevNew : List.Forall₂ (fun e x => ∀ {v hm},
          EvalExpr world [] ((bi, bv b) :: (si, tailPtr) :: locals) (toFieldExpr e) h v hm →
          v = bv x ∧ hm = h) (vE bi :: revEs) (b :: revBs) := by
        refine .cons ?_ hRevLift
        intro v hm evBi
        simp only [toFieldExpr, vE, Aiur.Generic.Expr.map] at evBi
        exact eval_var_eq (by simp) evBi
      have hCurNew : ∀ {v hm},
          EvalExpr world [] ((bi, bv b) :: (si, tailPtr) :: locals) (toFieldExpr (vE si)) h v hm →
          v = tailPtr ∧ hm = h := by
        intro v hm evSi
        simp only [toFieldExpr, vE, Aiur.Generic.Expr.map] at evSi
        exact eval_var_eq (by simp [beq_eq_false_iff_ne.mpr hBiNeSi]) evSi
      have hBndNew : ∀ e ∈ vE bi :: revEs, ∃ k, k < (vE bi :: revEs).length ∧
          e = vE (bVar k) := by
        intro e he
        rcases List.mem_cons.mp he with rfl | hrest
        · exact ⟨revEs.length, by simp [bi], rfl⟩
        · obtain ⟨k, hkl, rfl⟩ := hBnd e hrest
          exact ⟨k, by simp; omega, rfl⟩
      obtain ⟨rfl, rest, rfl, hRestRel⟩ :=
        eval_take7Aux w rem (vE si) (vE bi :: revEs) (b :: revBs) restBs
          ((bi, bv b) :: (si, tailPtr) :: locals) tailPtr r h'
          (by simp; omega) hRevNew hCurNew hBndNew hTailBs evArm
      refine ⟨rfl, rest, ?_, hRestRel⟩
      simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.take_succ_cons]
      have hmin : revBs.length + 1 + min restBs.length rem =
          revBs.length + min (restBs.length + 1) (rem + 1) := by omega
      rw [hmin]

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
      ByteStreamRel h (bs.drop 7) rest := by
  have hfn := hasFn_of_mem w "BytesPrim::take7" ["s"]
    (toFieldExpr (take7Body .field)) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  obtain ⟨rfl, rest, rfl, hRel⟩ := eval_take7Aux w 7 (vE "s") [] [] bs [("s", s)] s r h'
    (by decide) .nil
    (fun evS => by simp only [toFieldExpr, vE, Aiur.Generic.Expr.map] at evS; exact eval_var_eq (by simp) evS)
    (fun _ h => by cases h) hs body
  exact ⟨rfl, rest, by simp, hRel⟩

/-- Certified soundness of `BytesPrim::bytes_eq_8(a, b)`: 7-byte Goldilocks-packed equality
on `Bytes::Stream`, returning `1` iff `as = bs` and `0` iff `as ≠ bs`, without modifying the heap. -/
theorem eval_bytes_eq_8 (fc : FieldCompatible F) {world : World F} (w : BytesPrimWorld world)
    {as bs : List UInt8} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : ByteStreamRel h as pa) (hb : ByteStreamRel h bs pb)
    (ev : EvalFn world "BytesPrim::bytes_eq_8" [pa, pb] h r h') :
    r = .field (if as = bs then 1 else 0) ∧ h' = h := by
  have hfn := hasFn_of_mem w "BytesPrim::bytes_eq_8" ["a", "b"]
    (toFieldExpr (bytesEq8Body "BytesPrim::")) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [bytesEq8Body, toFieldExpr, matchE, subE, callE, litE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, Nat.cast_zero] at body
  obtain ⟨ca, paV, ra, h1, evT1, k1⟩ := evalExpr_let_tuple3_inv body
  obtain ⟨va, h0, evA, hcal1⟩ := evalExpr_call1_inv evT1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evA
  obtain ⟨hh1, ra', hEq1, hRa⟩ := eval_take7 w ha hcal1
  subst h1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hEq1
  obtain ⟨hca, hpaV, hra⟩ := hEq1
  subst ca; subst paV; subst ra
  obtain ⟨cb, pbV, rb, h2, evT2, k2⟩ := evalExpr_let_tuple3_inv k1
  obtain ⟨vb, h0', evB, hcal2⟩ := evalExpr_call1_inv evT2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evB
  obtain ⟨hh2, rb', hEq2, hRb⟩ := eval_take7 w hb hcal2
  subst h2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hEq2
  obtain ⟨hcb, hpbV, hrb⟩ := hEq2
  subst cb; subst pbV; subst rb
  let loc : Environment F Nat :=
    [ ("cb", .field ((min bs.length 7 : Nat) : F))
    , ("pb", .field ((packBytesLE (bs.take 7) : Nat) : F))
    , ("rb", rb')
    , ("ca", .field ((min as.length 7 : Nat) : F))
    , ("pa", .field ((packBytesLE (as.take 7) : Nat) : F))
    , ("ra", ra')
    , ("a", pa), ("b", pb) ]
  have hSubC : ∀ {v hm},
      EvalExpr world [] loc (.binary .sub (.var "ca") (.var "cb")) h v hm →
      v = .field (((min as.length 7 : Nat) : F) - ((min bs.length 7 : Nat) : F)) ∧ hm = h := by
    intro v hm evs
    obtain ⟨vL, vR, h1', evL, evR, hop⟩ := evalExpr_binary_inv evs
    obtain ⟨hvL, hh1'⟩ := eval_var_eq (v := .field ((min as.length 7 : Nat) : F)) (by simp [loc]) evL
    subst h1'; subst vL
    obtain ⟨hvR, hhm⟩ := eval_var_eq (v := .field ((min bs.length 7 : Nat) : F)) (by simp [loc]) evR
    subst hm; subst vR
    simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
    exact ⟨rfl, rfl⟩
  rcases eval_match_lit_wild_inv k2 hSubC with ⟨hcEq, m2⟩ | ⟨hcNe, ev0⟩
  · have hMinEq : min as.length 7 = min bs.length 7 :=
      (fc.sub_eq_zero_iff (by omega) (by omega)).mp hcEq
    have hSubP : ∀ {v hm},
        EvalExpr world [] loc (.binary .sub (.var "pa") (.var "pb")) h v hm →
        v = .field (((packBytesLE (as.take 7) : Nat) : F) - ((packBytesLE (bs.take 7) : Nat) : F)) ∧
          hm = h := by
      intro v hm evs
      obtain ⟨vL, vR, h1', evL, evR, hop⟩ := evalExpr_binary_inv evs
      obtain ⟨hvL, hh1'⟩ := eval_var_eq (v := .field ((packBytesLE (as.take 7) : Nat) : F)) (by simp [loc]) evL
      subst h1'; subst vL
      obtain ⟨hvR, hhm⟩ := eval_var_eq (v := .field ((packBytesLE (bs.take 7) : Nat) : F)) (by simp [loc]) evR
      subst hm; subst vR
      simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
      exact ⟨rfl, rfl⟩
    rcases eval_match_lit_wild_inv m2 hSubP with ⟨hpEq, m3⟩ | ⟨hpNe, ev0⟩
    · have hTakeEq : as.take 7 = bs.take 7 :=
        packBytesLE_cast_inj fc (by simp; omega) (by simp) (sub_eq_zero.mp hpEq)
      have hScrCa : ∀ {v hm},
          EvalExpr world [] loc (.var "ca") h v hm →
          v = .field ((min as.length 7 : Nat) : F) ∧ hm = h := by
        intro v hm evc; exact eval_var_eq (by simp [loc]) evc
      rcases eval_match_lit_wild_inv m3 hScrCa with ⟨h7Eq, evRec⟩ | ⟨h7Ne, ev1⟩
      · have hMin7 : min as.length 7 = 7 :=
          fc.natCast_inj (by omega) (by decide) (by simpa using h7Eq)
        have hDropLt : (as.drop 7).length < as.length := by simp; omega
        obtain ⟨vr1, vr2, _, _, evR1, evR2, hcalRec⟩ := evalExpr_call2_inv evRec
        obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evR1
        obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evR2
        obtain ⟨rfl, rfl⟩ := eval_bytes_eq_8 fc w hRa hRb hcalRec
        refine ⟨?_, rfl⟩
        have hIff : as = bs ↔ as.drop 7 = bs.drop 7 := by
          constructor
          · intro h; subst h; rfl
          · intro h
            rw [← List.take_append_drop 7 as, ← List.take_append_drop 7 bs, hTakeEq, h]
        simp only [hIff]
      · have hMinLt : min as.length 7 < 7 := by
          by_contra hge
          have hEq7 : min as.length 7 = 7 := by omega
          exact h7Ne (by rw [hEq7])
        have hAsEq : as = bs := by
          rw [← List.take_of_length_le (show as.length ≤ 7 by omega),
              ← List.take_of_length_le (show bs.length ≤ 7 by omega)]
          exact hTakeEq
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev1
        simp [hAsEq]
    · have hAsNe : as ≠ bs := fun h => hpNe (by subst h; simp)
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev0
      simp [hAsNe]
  · have hAsNe : as ≠ bs := fun h => hcNe (by subst h; simp)
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev0
    simp [hAsNe]
termination_by as.length

/-- Certified soundness of `BytesPrim::u64_to_le(x)`: enforces `x < 2^56` and returns its
checked 8-byte little-endian `UInt64::U64` value without modifying the heap. -/
theorem eval_u64_to_le {world : World F} (w : BytesPrimWorld world)
    {v r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::u64_to_le" [v] h r h') :
    h' = h ∧ ∃ n : Nat, n < natLimit ∧ v = .field (n : F) ∧ r = u64v (UInt64.ofNat n) := by
  have hfn := hasFn_of_mem w "BytesPrim::u64_to_le" ["x"]
    (toFieldExpr u64ToLeBody) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [u64ToLeBody, toFieldExpr, callE, vE, Aiur.Generic.Expr.map, List.map] at body
  obtain ⟨vx, _, evX, hcal⟩ := evalExpr_call1_inv body
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evX
  obtain ⟨n, hlt, rfl, hu, rfl⟩ := w.u64.from_field _ _ _ _ hcal
  obtain ⟨_, hu64⟩ := isU64Val_eq_u64v hu
  exact ⟨rfl, n, hlt, rfl, hu64⟩

/-- Certified soundness of `BytesPrim::u64_from_le(u)`: enforces `u < 2^56` and returns its
packed scalar `Field` value without modifying the heap. -/
theorem eval_u64_from_le {world : World F} (w : BytesPrimWorld world)
    {u : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::u64_from_le" [u64v u] h r h') :
    h' = h ∧ u.toNat < natLimit ∧ r = .field (u.toNat : F) := by
  have hfn := hasFn_of_mem w "BytesPrim::u64_from_le" ["u"]
    (toFieldExpr u64FromLeBody) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [u64FromLeBody, toFieldExpr, callE, vE, Aiur.Generic.Expr.map, List.map] at body
  obtain ⟨vu, _, evU, hcal⟩ := evalExpr_call1_inv body
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evU
  obtain ⟨hlt, rfl, rfl⟩ := w.u64.to_field u.toNat (u64v u) h r h' (isU64Val_u64v u) hcal
  exact ⟨rfl, hlt, rfl⟩

/-- Exact 8 little-endian bytes of a `UInt64`. -/
def u64ToLeBytes (u : UInt64) : List UInt8 :=
  List.ofFn fun i : Fin 8 => Blake3Spec.u64b u i.val

/-- Certified soundness of `BytesPrim::u64_to_stream(x, tail)`: enforces `x < 2^56` and
prepends its 8 little-endian bytes onto `tail`. -/
theorem eval_u64_to_stream {world : World F} (w : BytesPrimWorld world)
    {vx tail r : SourceValue F} {tailBs : List UInt8} {h h' : Heap F}
    (htail : ByteStreamRel h tailBs tail)
    (ev : EvalFn world "BytesPrim::u64_to_stream" [vx, tail] h r h') :
    Heap.Extends h h' ∧
    ∃ n : Nat, n < natLimit ∧ vx = .field (n : F) ∧
      ByteStreamRel h' (u64ToLeBytes (UInt64.ofNat n) ++ tailBs) r := by
  have hfn := hasFn_of_mem w "BytesPrim::u64_to_stream" ["x", "tail"]
    (toFieldExpr (u64ToStreamBody "BytesPrim::")) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [u64ToStreamBody, toFieldExpr, letE, callE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨vu, h0, evFF, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨va, _, evX, hcalFF⟩ := evalExpr_call1_inv evFF
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evX
  obtain ⟨n, hlt, rfl, hu, hh0⟩ := w.u64.from_field _ _ _ _ hcalFF
  subst h0
  obtain ⟨_, rfl⟩ := isU64Val_eq_u64v hu
  let u := UInt64.ofNat n
  have hUIdx : ∀ (locals : Environment F Nat) (j : Nat) (hj : j < 8) {res hm hm'},
      locals.find? (·.1 == "u") = some ("u", u64v u) →
      EvalExpr world [] locals (.index (.var "u") j) hm res hm' →
      bv (Blake3Spec.u64b u j) = res ∧ hm = hm' := by
    intro locals j hj res hm hm' hfu evi
    have hg : [bv (F := F) (Blake3Spec.u64b u 0), bv (F := F) (Blake3Spec.u64b u 1),
               bv (F := F) (Blake3Spec.u64b u 2), bv (F := F) (Blake3Spec.u64b u 3),
               bv (F := F) (Blake3Spec.u64b u 4), bv (F := F) (Blake3Spec.u64b u 5),
               bv (F := F) (Blake3Spec.u64b u 6), bv (F := F) (Blake3Spec.u64b u 7)][j]? =
        some (bv (F := F) (Blake3Spec.u64b u j)) := by
      interval_cases j <;> rfl
    rw [Blake3Spec.u64v_eq] at hfu
    obtain ⟨rfl, rfl⟩ := eval_idx_var hfu hg evi
    exact ⟨rfl, rfl⟩
  obtain ⟨vt1, h1, evC1, evC2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, e4, e5, e6, e7, et, hcal1⟩ := evalExpr_call5_inv evC1
  obtain ⟨rfl, rfl⟩ := hUIdx _ 4 (by omega) (by simp [u]) e4
  obtain ⟨rfl, rfl⟩ := hUIdx _ 5 (by omega) (by simp [u]) e5
  obtain ⟨rfl, rfl⟩ := hUIdx _ 6 (by omega) (by simp [u]) e6
  obtain ⟨rfl, rfl⟩ := hUIdx _ 7 (by omega) (by simp [u]) e7
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) et
  obtain ⟨ext1, hrel1⟩ := eval_cons4_u8 w htail hcal1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, e0, e1, e2, e3, et1, hcal2⟩ := evalExpr_call5_inv evC2
  obtain ⟨rfl, rfl⟩ := hUIdx _ 0 (by omega) (by simp [u]) e0
  obtain ⟨rfl, rfl⟩ := hUIdx _ 1 (by omega) (by simp [u]) e1
  obtain ⟨rfl, rfl⟩ := hUIdx _ 2 (by omega) (by simp [u]) e2
  obtain ⟨rfl, rfl⟩ := hUIdx _ 3 (by omega) (by simp [u]) e3
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) et1
  obtain ⟨ext2, hrel2⟩ := eval_cons4_u8 w hrel1 hcal2
  refine ⟨ext1.trans ext2, n, hlt, rfl, ?_⟩
  simpa [u64ToLeBytes, List.ofFn_succ] using hrel2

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
    | _ => r = .tuple [.field 0, .field 0, s] := by
  intro hs ev
  have hfn := hasFn_of_mem w "BytesPrim::u64_from_stream" ["s"]
    (toFieldExpr (u64FromStreamBody "BytesPrim::" .field)) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [u64FromStreamBody, listConsP, listNilP, toFieldExpr, matchE, callE, litE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, Nat.cast_zero] at body
  obtain ⟨vc, vp, vr1, h1, evT, k1⟩ := evalExpr_let_tuple3_inv body
  obtain ⟨vs, _, evS, hcalT⟩ := evalExpr_call1_inv evT
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evS
  obtain ⟨hh1, r1Ptr, hEqT, hR1⟩ := eval_take7 w hs hcalT
  subst h1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hEqT
  obtain ⟨hvc, hvp, hvr1⟩ := hEqT
  subst vc; subst vp; subst vr1
  have hFailTup : ∀ {locals : Environment F Nat} {res hm},
      locals.find? (·.1 == "s") = some ("s", s) →
      EvalExpr world [] locals (.tuple [.literal (0 : F), .literal (0 : F), .var "s"]) h res hm →
      res = .tuple [.field 0, .field 0, s] ∧ hm = h := by
    intro locals res hm hfs evF
    obtain ⟨v0, v1, v2, _, _, e0, e1, e2, rfl⟩ := evalExpr_tuple3_inv evF
    obtain ⟨rfl, rfl⟩ := eval_lit_symm e0
    obtain ⟨rfl, rfl⟩ := eval_lit_symm e1
    obtain ⟨rfl, rfl⟩ := eval_var_symm hfs e2
    exact ⟨rfl, rfl⟩
  let loc1 : Environment F Nat :=
    [ ("c", .field ((min bs.length 7 : Nat) : F))
    , ("p", .field ((packBytesLE (bs.take 7) : Nat) : F))
    , ("r1", r1Ptr), ("s", s) ]
  have hScrC : ∀ {v hm},
      EvalExpr world [] loc1 (.var "c") h v hm →
      v = .field ((min bs.length 7 : Nat) : F) ∧ hm = h := by
    intro v hm evc; exact eval_var_eq (by simp [loc1]) evc
  rcases eval_match_lit_wild_inv k1 hScrC with ⟨h7Eq, evLoadMatch⟩ | ⟨h7Ne, evFail⟩
  · have hMin7 : min bs.length 7 = 7 :=
      fc.natCast_inj (by omega) (by decide) (by simpa using h7Eq)
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, tail⟩⟩⟩⟩⟩⟩⟩
    · simp at hMin7
    · simp at hMin7
    · simp at hMin7
    · simp at hMin7
    · simp at hMin7
    · simp at hMin7
    · simp at hMin7
    · simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero] at hR1 evLoadMatch ⊢
      obtain ⟨vScr, hm, binds, armBody, evScr, hsel, evArm⟩ := evalExpr_match_inv evLoadMatch
      obtain ⟨vPtr, evPtr, hlPtr⟩ := evalExpr_load_inv evScr
      obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evPtr
      have hNodeCtor : constructorName [] (.named "Lists::Node" [.field]) = byteStreamEnum := by
        decide +kernel
      cases tail with
      | nil =>
        rw [load_byteStream_nil hR1] at hlPtr; injection hlPtr with hScr; subst hScr
        simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hNodeCtor,
          matchListWith, bind, Except.bind, pure, Except.pure] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        obtain ⟨rfl, rfl⟩ := hFailTup (by simp) evArm
        exact ⟨rfl, rfl⟩
      | cons b7 restBs =>
        obtain ⟨r2Ptr, hload, hR2⟩ := load_byteStream_cons hR1
        rw [hload] at hlPtr; injection hlPtr with hScr; subst hScr
        simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hNodeCtor,
          matchListWith, bind, Except.bind, pure, Except.pure] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        let locB7 : Environment F Nat :=
          ("b7", bv b7) :: ("r2", r2Ptr) :: loc1
        have hScrB7 : ∀ {v hm},
            EvalExpr world [] locB7 (.call "UInt8::to_field" (some []) [.var "b7"]) h v hm →
            v = .field (b7.toNat : F) ∧ hm = h := by
          intro v hm evb
          obtain ⟨vb, _, evVb, hcalU⟩ := evalExpr_call1_inv evb
          obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp [locB7]; rfl) evVb
          exact w.u32.u8_to_field _ _ _ _ hcalU
        rcases eval_match_lit_wild_inv evArm hScrB7 with ⟨hb0, evOk⟩ | ⟨hbNe, evFail2⟩
        · have hb7Zero : b7 = 0 := by
            have hn0 : b7.toNat = 0 := fc.natCast_inj (by have := b7.toNat_lt; omega) (by decide) (by simpa using hb0)
            exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn0)
          obtain ⟨v0, v1, v2, _, _, e0, e1, e2, rfl⟩ := evalExpr_tuple3_inv evOk
          obtain ⟨rfl, rfl⟩ := eval_lit_symm e0
          obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) e1
          obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) e2
          refine ⟨rfl, ?_⟩
          simp only [hb7Zero, ite_true]
          exact ⟨r2Ptr, by simp, hR2⟩
        · have hb7Ne : b7 ≠ 0 := fun h => hbNe (by subst h; simp)
          obtain ⟨rfl, rfl⟩ := hFailTup (by simp) evFail2
          exact ⟨rfl, by dsimp only; simp only [hb7Ne, ↓reduceIte]⟩
  · have hLt7 : bs.length < 7 := by
      by_contra hge
      have hEq7 : min bs.length 7 = 7 := by omega
      exact h7Ne (by rw [hEq7])
    obtain ⟨rfl, rfl⟩ := hFailTup (by simp) evFail
    rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩
    all_goals first | exact ⟨rfl, rfl⟩ | (simp at hLt7; omega)

/-! ### 4.6 Fixed-Width 1/2-Block BLAKE3 (`hash_leaf33`, `hash_node65`, `hash_proj`) -/

private theorem eval_u32Of4 {world : World F} (w : BytesPrimWorld world)
    {locals : Environment F Nat} {e0 e1 e2 e3 : Aiur.Generic.Expr F}
    {c0 c1 c2 c3 : UInt8} {h h' : Heap F} {r : SourceValue F}
    (h0 : ∀ {v hm}, EvalExpr world [] locals e0 h v hm → v = bv c0 ∧ hm = h)
    (h1 : ∀ {v hm}, EvalExpr world [] locals e1 h v hm → v = bv c1 ∧ hm = h)
    (h2 : ∀ {v hm}, EvalExpr world [] locals e2 h v hm → v = bv c2 ∧ hm = h)
    (h3 : ∀ {v hm}, EvalExpr world [] locals e3 h v hm → v = bv c3 ∧ hm = h)
    (ev : EvalExpr world [] locals
      (.call "UInt32::from_bytes" (some []) [.array [e0, e1, e2, e3]]) h r h') :
    r = w4 c0 c1 c2 c3 ∧ h' = h := by
  obtain ⟨va, _, evArr, hcal⟩ := evalExpr_call1_inv ev
  obtain ⟨v0, v1, v2, v3, _, _, _, ev0, ev1, ev2, ev3, rfl⟩ := evalExpr_array4_inv evArr
  obtain ⟨rfl, rfl⟩ := h0 ev0
  obtain ⟨rfl, rfl⟩ := h1 ev1
  obtain ⟨rfl, rfl⟩ := h2 ev2
  obtain ⟨rfl, rfl⟩ := h3 ev3
  have his : isU32Word (U32.pack c0.toNat c1.toNat c2.toNat c3.toNat) (w4 (F := F) c0 c1 c2 c3) :=
    ⟨c0.toNat, c1.toNat, c2.toNat, c3.toNat, c0.toNat_lt, c1.toNat_lt, c2.toNat_lt, c3.toNat_lt,
     rfl, rfl⟩
  exact w.u32.from_bytes _ _ _ _ _ his hcal

private theorem eval_z8Expr {world : World F} {locals : Environment F Nat}
    {h h' : Heap F} {r : SourceValue F}
    (hf : locals.find? (·.1 == "z") = some ("z", bv (0 : UInt8)))
    (ev : EvalExpr world [] locals (toFieldExpr (z8Expr (vE "z"))) h r h') :
    r = u64v 0 ∧ h' = h := by
  simp only [z8Expr, List.replicate, toFieldExpr, vE, Aiur.Generic.Expr.map, List.map] at ev
  cases ev with | array hargs =>
  cases hargs with | cons e0 t1 =>
  cases t1 with | cons e1 t2 =>
  cases t2 with | cons e2 t3 =>
  cases t3 with | cons e3 t4 =>
  cases t4 with | cons e4 t5 =>
  cases t5 with | cons e5 t6 =>
  cases t6 with | cons e6 t7 =>
  cases t7 with | cons e7 t8 =>
  cases t8
  obtain ⟨rfl, rfl⟩ := eval_var_eq hf e0
  obtain ⟨rfl, rfl⟩ := eval_var_eq hf e1
  obtain ⟨rfl, rfl⟩ := eval_var_eq hf e2
  obtain ⟨rfl, rfl⟩ := eval_var_eq hf e3
  obtain ⟨rfl, rfl⟩ := eval_var_eq hf e4
  obtain ⟨rfl, rfl⟩ := eval_var_eq hf e5
  obtain ⟨rfl, rfl⟩ := eval_var_eq hf e6
  obtain ⟨rfl, rfl⟩ := eval_var_eq hf e7
  rw [u64v_zero (F := F)]; simp [bv]

private theorem find?_cons_hit {α : Type} {p : α → Bool} {a : α} {l : List α} (h : p a = true) :
    (a :: l).find? p = some a := by
  simp [h]

private theorem find?_cons_miss {α : Type} {p : α → Bool} {a : α} {l : List α} (h : p a = false) :
    (a :: l).find? p = l.find? p := by
  simp [h]

private theorem eval_var_head_zero {world : World F} {locals : Environment F Nat}
    {nm : String} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalExpr world [] ((nm, .field ((0 : Nat) : F)) :: locals) (.var nm) h r h') :
    r = bv (0 : UInt8) ∧ h' = h := by
  have h1 := eval_var_eq (find?_cons_hit (beq_self_eq_true nm)) ev
  simpa [bv] using h1

private theorem eval_u32Array16 {world : World F} {locals : Environment F Nat}
    {es : List (Aiur.Generic.Expr F)} {bs : List UInt8} {h h' : Heap F} {r : SourceValue F}
    (hLen : bs.length = 64)
    (ev : EvalExpr world [] locals (.array es) h r h')
    (hAll : List.Forall₂ (fun e w => ∀ {v hm},
      EvalExpr world [] locals e h v hm → v = w ∧ hm = h) es (blockWordsVal bs)) :
    r = vecV (Blake3.Pure.blockWords bs) ∧ h' = h := by
  cases ev with | array hargs =>
  have hgo : ∀ {es' : List (Aiur.Generic.Expr F)} {ws' : List (SourceValue F)}
      {vs' : List (SourceValue F)} {h2 : Heap F},
      List.Forall₂ (fun e w => ∀ {v hm},
        EvalExpr world [] locals e h v hm → v = w ∧ hm = h) es' ws' →
      EvalArgs world [] locals es' h vs' h2 →
      vs' = ws' ∧ h2 = h := by
    intro es' ws' vs' h2 hf2 ha
    induction hf2 generalizing vs' h2 with
    | nil => cases ha; exact ⟨rfl, rfl⟩
    | cons hhd _ ih =>
      cases ha with | cons ev0 ht =>
      obtain ⟨rfl, rfl⟩ := hhd ev0
      obtain ⟨rfl, rfl⟩ := ih ht
      exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hgo hAll hargs
  exact ⟨blockWordsVal_eq_vecV bs hLen, rfl⟩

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
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs) = Blake3.Pure.digest bs := by
  have hfn := hasFn_of_mem w "BytesPrim::blake3_hash_leaf33" ["d"]
    (toFieldExpr (blake3HashLeaf33Body "BytesPrim::")) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  have hDis : ∀ i, i < 8 → wVar i ≠ "d" := by intro i hi; interval_cases i <;> decide
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, hEqW, k0⟩ :=
    eval_unpackDigest8 w (by simp; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hDis body
  simp only [toFieldExpr, letE, callE, u32Of4, litE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at k0
  obtain ⟨vz, hz, evZ, k1⟩ := evalExpr_let_bind_inv k0
  obtain ⟨vz0, hz0, evLit0, hcalZ⟩ := evalExpr_call1_inv evZ
  obtain ⟨rfl, rfl⟩ := eval_lit_symm evLit0
  obtain ⟨rfl, hhz, _, _, _⟩ := w.u8_from_field _ _ _ _ hcalZ
  subst hz
  obtain ⟨vz4, hz4, evZ4, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨rfl, hhz4⟩ := eval_u32Of4 w (c0 := 0) (c1 := 0) (c2 := 0) (c3 := 0)
    (fun e => eval_var_head_zero e) (fun e => eval_var_head_zero e)
    (fun e => eval_var_head_zero e) (fun e => eval_var_head_zero e) evZ4
  subst hz4
  obtain ⟨vcv, hcv, evComp, evPack⟩ := evalExpr_let_bind_inv k2
  obtain ⟨viv, vblk, vcnt, vlen, vfl, hc1, hc2, hc3, hc4, hc5, evIv, evBlk, evCnt, evLen, evFl, hcalC⟩ :=
    evalExpr_call5_inv evComp
  obtain ⟨rfl, hhc1⟩ := w.blake3.iv (evalExpr_call0_inv evIv)
  subst hc1
  let ws : Vector UInt32 8 := #v[u0, u1, u2, u3, u4, u5, u6, u7]
  let bs : List UInt8 := (0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList
  have hBsLen : bs.length = 33 := by simp [bs]
  have hPadLen : (bs ++ List.replicate 31 0).length = 64 := by simp [hBsLen]
  let locL : Environment F Nat :=
    ("z4", w4 0 0 0 0) :: ("z", .field ((0 : Nat) : F)) ::
    (wVar 7, wv u7) :: (wVar 6, wv u6) :: (wVar 5, wv u5) :: (wVar 4, wv u4) ::
    (wVar 3, wv u3) :: (wVar 2, wv u2) :: (wVar 1, wv u1) :: (wVar 0, wv u0) ::
    [("d", .tuple [v0, v1, v2, v3, v4, v5, v6, v7])]
  have hB : ∀ (i : Nat) (hi : i < 32) {v hm},
      EvalExpr world [] locL (.index (.var (wVar (i / 4))) (i % 4)) h v hm →
      v = bv (Blake3.Pure.wordBytes ws[i / 4])[i % 4] ∧ hm = h := by
    intro i hi v hm evi
    have hr : i % 4 < 4 := by omega
    rcases (by omega : i / 4 = 0 ∨ i / 4 = 1 ∨ i / 4 = 2 ∨ i / 4 = 3 ∨
                       i / 4 = 4 ∨ i / 4 = 5 ∨ i / 4 = 6 ∨ i / 4 = 7) with
      hq' | hq' | hq' | hq' | hq' | hq' | hq' | hq' <;>
    · simp only [hq'] at evi ⊢; exact eval_idx_wv hr (by simp [locL, wVar]; rfl) evi
  have hZ : ∀ {v hm}, EvalExpr world [] locL (.var "z") h v hm → v = bv (0 : UInt8) ∧ hm = h :=
    fun e => eval_var_eq (by simp [locL, bv]) e
  have hZ4 : ∀ {v hm}, EvalExpr world [] locL (.var "z4") h v hm → v = w4 0 0 0 0 ∧ hm = h :=
    fun e => eval_var_eq (by simp [locL]) e
  obtain ⟨rfl, hhc2⟩ := eval_u32Array16 (locals := locL) hPadLen evBlk (by
    simp only [bs, ws, cvBytes_vec8_toList, List.replicate, List.cons_append, List.nil_append,
      blockWordsVal]
    refine .cons (eval_u32Of4 w hZ (hB 0 (by omega)) (hB 1 (by omega)) (hB 2 (by omega))) <|
      .cons (eval_u32Of4 w (hB 3 (by omega)) (hB 4 (by omega)) (hB 5 (by omega)) (hB 6 (by omega))) <|
      .cons (eval_u32Of4 w (hB 7 (by omega)) (hB 8 (by omega)) (hB 9 (by omega)) (hB 10 (by omega))) <|
      .cons (eval_u32Of4 w (hB 11 (by omega)) (hB 12 (by omega)) (hB 13 (by omega)) (hB 14 (by omega))) <|
      .cons (eval_u32Of4 w (hB 15 (by omega)) (hB 16 (by omega)) (hB 17 (by omega)) (hB 18 (by omega))) <|
      .cons (eval_u32Of4 w (hB 19 (by omega)) (hB 20 (by omega)) (hB 21 (by omega)) (hB 22 (by omega))) <|
      .cons (eval_u32Of4 w (hB 23 (by omega)) (hB 24 (by omega)) (hB 25 (by omega)) (hB 26 (by omega))) <|
      .cons (eval_u32Of4 w (hB 27 (by omega)) (hB 28 (by omega)) (hB 29 (by omega)) (hB 30 (by omega))) <|
      .cons (eval_u32Of4 w (hB 31 (by omega)) hZ hZ hZ) <|
      .cons hZ4 <| .cons hZ4 <| .cons hZ4 <| .cons hZ4 <| .cons hZ4 <| .cons hZ4 <| .cons hZ4 .nil)
  subst hc2
  obtain ⟨rfl, hhc3⟩ := eval_z8Expr (by simp [bv]) evCnt
  subst hc3
  obtain ⟨rfl, rfl⟩ := eval_lit_symm evLen
  obtain ⟨rfl, rfl⟩ := eval_lit_symm evFl
  obtain ⟨rfl, hhcv⟩ := w.blake3.compress_init (by omega : 33 < 256) (by omega : 11 < 256) hcalC
  subst hcv
  obtain ⟨vcv', _, evCvV, hcalP⟩ := evalExpr_call1_inv evPack
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evCvV
  obtain ⟨rfl, rfl⟩ := w.blake3.pack_digest hcalP
  have hMod : Aiur.Library.Blake3.hashModel bs =
      Blake3.Pure.compress Blake3.Pure.iv (Blake3.Pure.blockWords (bs ++ List.replicate 31 0)) 0 33 11 := by
    rw [hashModel_short bs (by omega) (by omega), hBsLen,
        blockWords_pad64 bs (by omega), hBsLen]
    rfl
  refine ⟨rfl, ws, hEqW, ?_, Aiur.Library.Blake3.hash_model_spec bs (by show bs.length < 2 ^ 64; omega)⟩
  rw [hMod]
  rfl

private theorem eval_blake3_hash_node65_b0 {world : World F} (w : BytesPrimWorld world)
    {l0 l1 l2 l3 l4 l5 l6 l7 r0 r1 r2 r3 r4 r5 r6 r7 res : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::blake3_hash_node65_b0"
      [.tuple [l0, l1, l2, l3, l4, l5, l6, l7], .tuple [r0, r1, r2, r3, r4, r5, r6, r7]] h res h') :
    h' = h ∧
    ∃ (wsL wsR : Vector UInt32 8),
      .tuple [l0, l1, l2, l3, l4, l5, l6, l7] = digestWordsVal wsL ∧
      .tuple [r0, r1, r2, r3, r4, r5, r6, r7] = digestWordsVal wsR ∧
      let bs := (1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList)
      res = .tuple
        [ vecV (Blake3.Pure.compress Blake3.Pure.iv (Blake3.Pure.blockWords (bs.take 64)) 0 64 1)
        , bv (Blake3.Pure.cvBytes wsR)[31] ] := by
  have hfn := hasFn_of_mem w "BytesPrim::blake3_hash_node65_b0" ["l", "r"]
    (toFieldExpr (blake3HashNode65B0Body "BytesPrim::")) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  have hDisL : ∀ i, i < 8 → wVar i ≠ "l" := by intro i hi; interval_cases i <;> decide
  have hDisR : ∀ i, i < 8 → rwVar i ≠ "r" := by intro i hi; interval_cases i <;> decide
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, hEqL, k0⟩ :=
    eval_unpackDigest8 w (by simp; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hDisL body
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hEqR, k1⟩ :=
    eval_unpackDigest8 w (by simp [wVar]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hDisR k0
  simp only [toFieldExpr, letE, callE, u32Of4, litE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at k1
  obtain ⟨vz, vone, hff, evFF, k2⟩ := evalExpr_let_tuple2_inv k1
  obtain ⟨va0, va1, _, _, ev0, ev1, hcalFF⟩ := evalExpr_call2_inv evFF
  obtain ⟨rfl, rfl⟩ := eval_lit_symm ev0
  obtain ⟨rfl, rfl⟩ := eval_lit_symm ev1
  obtain ⟨hTup, hhff, _⟩ := w.u32.u8_from_fields _ _ _ _ _ hcalFF
  subst hff
  simp only [Value.tuple.injEq, List.cons.injEq, and_true, Nat.cast_zero, Nat.cast_one] at hTup
  obtain ⟨rfl, rfl⟩ := hTup
  obtain ⟨vcv1, hcv1, evComp, evRet⟩ := evalExpr_let_bind_inv k2
  obtain ⟨viv, vblk, vcnt, vlen, vfl, hc1, hc2, hc3, hc4, hc5, evIv, evBlk, evCnt, evLen, evFl, hcalC⟩ :=
    evalExpr_call5_inv evComp
  obtain ⟨rfl, hhc1⟩ := w.blake3.iv (evalExpr_call0_inv evIv)
  subst hc1
  let wsL : Vector UInt32 8 := #v[u0, u1, u2, u3, u4, u5, u6, u7]
  let wsR : Vector UInt32 8 := #v[q0, q1, q2, q3, q4, q5, q6, q7]
  let bs : List UInt8 := (1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList)
  have hTakeLen : (bs.take 64).length = 64 := by simp [bs]
  let locB0 : Environment F Nat :=
    ("z", .field (0 : F)) :: ("one", .field (1 : F)) ::
    (rwVar 7, wv q7) :: (rwVar 6, wv q6) :: (rwVar 5, wv q5) :: (rwVar 4, wv q4) ::
    (rwVar 3, wv q3) :: (rwVar 2, wv q2) :: (rwVar 1, wv q1) :: (rwVar 0, wv q0) ::
    (wVar 7, wv u7) :: (wVar 6, wv u6) :: (wVar 5, wv u5) :: (wVar 4, wv u4) ::
    (wVar 3, wv u3) :: (wVar 2, wv u2) :: (wVar 1, wv u1) :: (wVar 0, wv u0) ::
    [("l", .tuple [l0, l1, l2, l3, l4, l5, l6, l7]),
     ("r", .tuple [r0, r1, r2, r3, r4, r5, r6, r7])]
  have hL : ∀ (i : Nat) (hi : i < 32) {v hm},
      EvalExpr world [] locB0 (.index (.var (wVar (i / 4))) (i % 4)) h v hm →
      v = bv (Blake3.Pure.wordBytes wsL[i / 4])[i % 4] ∧ hm = h := by
    intro i hi v hm evi
    have hr : i % 4 < 4 := by omega
    rcases (by omega : i / 4 = 0 ∨ i / 4 = 1 ∨ i / 4 = 2 ∨ i / 4 = 3 ∨
                       i / 4 = 4 ∨ i / 4 = 5 ∨ i / 4 = 6 ∨ i / 4 = 7) with
      hq' | hq' | hq' | hq' | hq' | hq' | hq' | hq' <;>
    · simp only [hq'] at evi ⊢; exact eval_idx_wv hr (by simp [locB0, wVar, rwVar]; rfl) evi
  have hR : ∀ (i : Nat) (hi : i < 32) {v hm},
      EvalExpr world [] locB0 (.index (.var (rwVar (i / 4))) (i % 4)) h v hm →
      v = bv (Blake3.Pure.wordBytes wsR[i / 4])[i % 4] ∧ hm = h := by
    intro i hi v hm evi
    have hr : i % 4 < 4 := by omega
    rcases (by omega : i / 4 = 0 ∨ i / 4 = 1 ∨ i / 4 = 2 ∨ i / 4 = 3 ∨
                       i / 4 = 4 ∨ i / 4 = 5 ∨ i / 4 = 6 ∨ i / 4 = 7) with
      hq' | hq' | hq' | hq' | hq' | hq' | hq' | hq' <;>
    · simp only [hq'] at evi ⊢; exact eval_idx_wv hr (by simp [locB0, rwVar]; rfl) evi
  have hOne : ∀ {v hm}, EvalExpr world [] locB0 (.var "one") h v hm → v = bv (1 : UInt8) ∧ hm = h :=
    fun e => eval_var_eq (by simp [locB0, bv]) e
  obtain ⟨rfl, hhc2⟩ := eval_u32Array16 (locals := locB0) hTakeLen evBlk (by
    simp only [bs, wsL, wsR, cvBytes_vec8_toList, List.cons_append, List.nil_append,
      List.take_succ_cons, List.take_zero, blockWordsVal]
    refine .cons (eval_u32Of4 w hOne (hL 0 (by omega)) (hL 1 (by omega)) (hL 2 (by omega))) <|
      .cons (eval_u32Of4 w (hL 3 (by omega)) (hL 4 (by omega)) (hL 5 (by omega)) (hL 6 (by omega))) <|
      .cons (eval_u32Of4 w (hL 7 (by omega)) (hL 8 (by omega)) (hL 9 (by omega)) (hL 10 (by omega))) <|
      .cons (eval_u32Of4 w (hL 11 (by omega)) (hL 12 (by omega)) (hL 13 (by omega)) (hL 14 (by omega))) <|
      .cons (eval_u32Of4 w (hL 15 (by omega)) (hL 16 (by omega)) (hL 17 (by omega)) (hL 18 (by omega))) <|
      .cons (eval_u32Of4 w (hL 19 (by omega)) (hL 20 (by omega)) (hL 21 (by omega)) (hL 22 (by omega))) <|
      .cons (eval_u32Of4 w (hL 23 (by omega)) (hL 24 (by omega)) (hL 25 (by omega)) (hL 26 (by omega))) <|
      .cons (eval_u32Of4 w (hL 27 (by omega)) (hL 28 (by omega)) (hL 29 (by omega)) (hL 30 (by omega))) <|
      .cons (eval_u32Of4 w (hL 31 (by omega)) (hR 0 (by omega)) (hR 1 (by omega)) (hR 2 (by omega))) <|
      .cons (eval_u32Of4 w (hR 3 (by omega)) (hR 4 (by omega)) (hR 5 (by omega)) (hR 6 (by omega))) <|
      .cons (eval_u32Of4 w (hR 7 (by omega)) (hR 8 (by omega)) (hR 9 (by omega)) (hR 10 (by omega))) <|
      .cons (eval_u32Of4 w (hR 11 (by omega)) (hR 12 (by omega)) (hR 13 (by omega)) (hR 14 (by omega))) <|
      .cons (eval_u32Of4 w (hR 15 (by omega)) (hR 16 (by omega)) (hR 17 (by omega)) (hR 18 (by omega))) <|
      .cons (eval_u32Of4 w (hR 19 (by omega)) (hR 20 (by omega)) (hR 21 (by omega)) (hR 22 (by omega))) <|
      .cons (eval_u32Of4 w (hR 23 (by omega)) (hR 24 (by omega)) (hR 25 (by omega)) (hR 26 (by omega))) <|
      .cons (eval_u32Of4 w (hR 27 (by omega)) (hR 28 (by omega)) (hR 29 (by omega)) (hR 30 (by omega))) .nil)
  subst hc2
  obtain ⟨rfl, hhc3⟩ := eval_z8Expr (by simp [bv]) evCnt
  subst hc3
  obtain ⟨rfl, rfl⟩ := eval_lit_symm evLen
  obtain ⟨rfl, rfl⟩ := eval_lit_symm evFl
  obtain ⟨hvcv1, hhcv1⟩ := w.blake3.compress_init (by omega : 64 < 256) (by omega : 1 < 256) hcalC
  subst hcv1
  obtain ⟨vr0, vr1, hr0, evR0, evR1, rfl⟩ := evalExpr_tuple2_inv evRet
  obtain ⟨rfl, rfl⟩ := eval_var_symm (v := vcv1) (by rw [find?_cons_hit rfl]) evR0
  obtain ⟨rfl, rfl⟩ := eval_idx_wv (u := q7) (by omega : 3 < 4)
    (by rw [find?_cons_miss rfl, find?_cons_miss rfl, find?_cons_miss rfl, find?_cons_hit rfl]) evR1
  rw [hvcv1]
  have hLast : (Blake3.Pure.cvBytes wsR)[31] = (Blake3.Pure.wordBytes q7)[3] := by
    rw [cvBytes_getElem wsR 31 (by omega)]; rfl
  refine ⟨rfl, wsL, wsR, hEqL, hEqR, ?_⟩
  rw [hLast]
  rfl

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
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs) = Blake3.Pure.digest bs := by
  have hfn := hasFn_of_mem w "BytesPrim::blake3_hash_node65" ["l", "r"]
    (toFieldExpr (blake3HashNode65Body "BytesPrim::")) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [blake3HashNode65Body, toFieldExpr, letE, callE, u32Of4, litE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨vcv1, vlb, hb0, evB0, k1⟩ := evalExpr_let_tuple2_inv body
  obtain ⟨vl, vr, _, _, evL, evR, hcalB0⟩ := evalExpr_call2_inv evB0
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evL
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evR
  obtain ⟨hhb0, wsL, wsR, hEqL, hEqR, hB0Res⟩ := eval_blake3_hash_node65_b0 w hcalB0
  subst hb0
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hB0Res
  obtain ⟨hvcv1, hvlb⟩ := hB0Res
  subst vlb
  obtain ⟨vz, hz, evZ, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨vz0, _, evLit0, hcalZ⟩ := evalExpr_call1_inv evZ
  obtain ⟨rfl, rfl⟩ := eval_lit_symm evLit0
  obtain ⟨rfl, hhz, _, _, _⟩ := w.u8_from_field _ _ _ _ hcalZ
  subst hz
  obtain ⟨vz4, hz4, evZ4, k3⟩ := evalExpr_let_bind_inv k2
  obtain ⟨rfl, hhz4⟩ := eval_u32Of4 w (c0 := 0) (c1 := 0) (c2 := 0) (c3 := 0)
    (fun e => eval_var_head_zero e) (fun e => eval_var_head_zero e)
    (fun e => eval_var_head_zero e) (fun e => eval_var_head_zero e) evZ4
  subst hz4
  obtain ⟨vcv2, hcv2, evComp2, evPack⟩ := evalExpr_let_bind_inv k3
  obtain ⟨vcvIn, vblk1, vcnt, vlen, vfl, hc1, hc2, hc3, hc4, hc5, evCvIn, evBlk1, evCnt, evLen, evFl, hcalC2⟩ :=
    evalExpr_call5_inv evComp2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (v := vcv1)
    (by rw [find?_cons_miss rfl, find?_cons_miss rfl, find?_cons_hit rfl]) evCvIn
  let bs : List UInt8 := (1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList)
  have hBsLen : bs.length = 65 := by simp [bs]
  have hDrop : bs.drop 64 = [(Blake3.Pure.cvBytes wsR)[31]] := by
    apply List.ext_getElem (by simp [hBsLen])
    intro i hi _
    have hi0 : i = 0 := by simp [hBsLen] at hi; omega
    subst hi0
    rw [List.getElem_drop]
    simp only [bs, Nat.add_zero, List.getElem_cons_succ, List.getElem_append_right (by simp : (Blake3.Pure.cvBytes wsL).toList.length ≤ 63)]
    simp
  have hPadLen : (bs.drop 64 ++ List.replicate 63 0).length = 64 := by simp [hDrop]
  let locN : Environment F Nat :=
    [ ("z4", w4 0 0 0 0)
    , ("z", .field ((0 : Nat) : F))
    , ("cv1", vcv1)
    , ("last_b", bv (Blake3.Pure.cvBytes wsR)[31])
    , ("l", .tuple [l0, l1, l2, l3, l4, l5, l6, l7])
    , ("r", .tuple [r0, r1, r2, r3, r4, r5, r6, r7]) ]
  have hLb : ∀ {v hm}, EvalExpr world [] locN (.var "last_b") h v hm →
      v = bv (Blake3.Pure.cvBytes wsR)[31] ∧ hm = h :=
    fun e => eval_var_eq (by dsimp only [locN]; rw [find?_cons_miss rfl, find?_cons_miss rfl, find?_cons_miss rfl, find?_cons_hit rfl]) e
  have hZ : ∀ {v hm}, EvalExpr world [] locN (.var "z") h v hm → v = bv (0 : UInt8) ∧ hm = h :=
    fun e => eval_var_eq (by dsimp only [locN]; rw [find?_cons_miss rfl, find?_cons_hit rfl]; simp [bv]) e
  have hZ4 : ∀ {v hm}, EvalExpr world [] locN (.var "z4") h v hm → v = w4 0 0 0 0 ∧ hm = h :=
    fun e => eval_var_eq (by dsimp only [locN]; rw [find?_cons_hit rfl]) e
  obtain ⟨rfl, hhc2⟩ := eval_u32Array16 (locals := locN) hPadLen evBlk1 (by
    rw [hDrop]
    simp only [List.replicate, List.cons_append, List.nil_append, blockWordsVal]
    refine .cons (eval_u32Of4 w hLb hZ hZ hZ) <|
      .cons hZ4 <| .cons hZ4 <| .cons hZ4 <| .cons hZ4 <| .cons hZ4 <|
      .cons hZ4 <| .cons hZ4 <| .cons hZ4 <| .cons hZ4 <| .cons hZ4 <|
      .cons hZ4 <| .cons hZ4 <| .cons hZ4 <| .cons hZ4 <| .cons hZ4 .nil)
  subst hc2
  obtain ⟨rfl, hhc3⟩ := eval_z8Expr
    (by rw [find?_cons_miss rfl, find?_cons_hit rfl]; simp [bv]) evCnt
  subst hc3
  obtain ⟨rfl, rfl⟩ := eval_lit_symm evLen
  obtain ⟨rfl, rfl⟩ := eval_lit_symm evFl
  rw [hvcv1] at hcalC2
  obtain ⟨hvcv2, hhcv2⟩ := w.blake3.compress_init (by omega : 1 < 256) (by omega : 10 < 256) hcalC2
  subst hcv2
  obtain ⟨vcv', _, evCvV, hcalP⟩ := evalExpr_call1_inv evPack
  obtain ⟨rfl, rfl⟩ := eval_var_symm (v := vcv2) (by rw [find?_cons_hit rfl]) evCvV
  rw [hvcv2] at hcalP
  obtain ⟨rfl, rfl⟩ := w.blake3.pack_digest hcalP
  have hMod : Aiur.Library.Blake3.hashModel bs =
      Blake3.Pure.compress
        (Blake3.Pure.compress Blake3.Pure.iv (Blake3.Pure.blockWords (bs.take 64)) 0 64 1)
        (Blake3.Pure.blockWords (bs.drop 64 ++ List.replicate 63 0)) 0 1 10 := by
    rw [hashModel_65 bs hBsLen, blockWords_pad64 (bs.drop 64) (by simp [hBsLen])]
    simp [hBsLen]
  refine ⟨rfl, wsL, wsR, hEqL, hEqR, ?_, Aiur.Library.Blake3.hash_model_spec bs (by show bs.length < 2 ^ 64; omega)⟩
  rw [hMod]
  rfl

private theorem eval_blake3_hash_proj38 {world : World F} (w : BytesPrimWorld world)
    {tb ib : UInt8} {v0 v1 v2 v3 v4 v5 v6 v7 r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::blake3_hash_proj38"
      [bv tb, bv ib, .tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h') :
    h' = h ∧
    ∃ ws : Vector UInt32 8,
      .tuple [v0, v1, v2, v3, v4, v5, v6, v7] = digestWordsVal ws ∧
      let bs := tb :: ib :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
      r = .tuple ((Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList.map .field) ∧
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs) = Blake3.Pure.digest bs := by
  have hfn := hasFn_of_mem w "BytesPrim::blake3_hash_proj38" ["tb", "ib", "blk"]
    (toFieldExpr (blake3HashProj38Body "BytesPrim::")) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  have hDis : ∀ i, i < 8 → wVar i ≠ "blk" := by intro i hi; interval_cases i <;> decide
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, hEqW, k0⟩ :=
    eval_unpackDigest8 w (by simp; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hDis body
  simp only [toFieldExpr, letE, callE, u32Of4, litE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at k0
  obtain ⟨vz, hz, evZ, k1⟩ := evalExpr_let_bind_inv k0
  obtain ⟨vz0, _, evLit0, hcalZ⟩ := evalExpr_call1_inv evZ
  obtain ⟨rfl, rfl⟩ := eval_lit_symm evLit0
  obtain ⟨rfl, hhz, _, _, _⟩ := w.u8_from_field _ _ _ _ hcalZ
  subst hz
  obtain ⟨vz4, hz4, evZ4, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨rfl, hhz4⟩ := eval_u32Of4 w (c0 := 0) (c1 := 0) (c2 := 0) (c3 := 0)
    (fun e => eval_var_head_zero e) (fun e => eval_var_head_zero e)
    (fun e => eval_var_head_zero e) (fun e => eval_var_head_zero e) evZ4
  subst hz4
  obtain ⟨vcv, hcv, evComp, evPack⟩ := evalExpr_let_bind_inv k2
  obtain ⟨viv, vblk, vcnt, vlen, vfl, hc1, hc2, hc3, hc4, hc5, evIv, evBlk, evCnt, evLen, evFl, hcalC⟩ :=
    evalExpr_call5_inv evComp
  obtain ⟨rfl, hhc1⟩ := w.blake3.iv (evalExpr_call0_inv evIv)
  subst hc1
  let ws : Vector UInt32 8 := #v[u0, u1, u2, u3, u4, u5, u6, u7]
  let bs : List UInt8 := tb :: ib :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
  have hBsLen : bs.length = 38 := by simp [bs]
  have hPadLen : (bs ++ List.replicate 26 0).length = 64 := by simp [hBsLen]
  let loc38 : Environment F Nat :=
    ("z4", w4 0 0 0 0) :: ("z", .field ((0 : Nat) : F)) ::
    (wVar 7, wv u7) :: (wVar 6, wv u6) :: (wVar 5, wv u5) :: (wVar 4, wv u4) ::
    (wVar 3, wv u3) :: (wVar 2, wv u2) :: (wVar 1, wv u1) :: (wVar 0, wv u0) ::
    [("tb", bv tb), ("ib", bv ib), ("blk", .tuple [v0, v1, v2, v3, v4, v5, v6, v7])]
  have hB : ∀ (i : Nat) (hi : i < 32) {v hm},
      EvalExpr world [] loc38 (.index (.var (wVar (i / 4))) (i % 4)) h v hm →
      v = bv (Blake3.Pure.wordBytes ws[i / 4])[i % 4] ∧ hm = h := by
    intro i hi v hm evi
    have hr : i % 4 < 4 := by omega
    rcases (by omega : i / 4 = 0 ∨ i / 4 = 1 ∨ i / 4 = 2 ∨ i / 4 = 3 ∨
                       i / 4 = 4 ∨ i / 4 = 5 ∨ i / 4 = 6 ∨ i / 4 = 7) with
      hq' | hq' | hq' | hq' | hq' | hq' | hq' | hq' <;>
    · simp only [hq'] at evi ⊢; exact eval_idx_wv hr (by simp [loc38, wVar]; rfl) evi
  have hTb : ∀ {v hm}, EvalExpr world [] loc38 (.var "tb") h v hm → v = bv tb ∧ hm = h :=
    fun e => eval_var_eq (by simp [loc38, wVar]) e
  have hIb : ∀ {v hm}, EvalExpr world [] loc38 (.var "ib") h v hm → v = bv ib ∧ hm = h :=
    fun e => eval_var_eq (by simp [loc38, wVar]) e
  have hZ : ∀ {v hm}, EvalExpr world [] loc38 (.var "z") h v hm → v = bv (0 : UInt8) ∧ hm = h :=
    fun e => eval_var_eq (by simp [loc38, bv]) e
  have hZ4 : ∀ {v hm}, EvalExpr world [] loc38 (.var "z4") h v hm → v = w4 0 0 0 0 ∧ hm = h :=
    fun e => eval_var_eq (by simp [loc38]) e
  obtain ⟨rfl, hhc2⟩ := eval_u32Array16 (locals := loc38) hPadLen evBlk (by
    simp only [bs, ws, cvBytes_vec8_toList, List.replicate, List.cons_append, List.nil_append,
      blockWordsVal]
    refine .cons (eval_u32Of4 w hTb hIb (hB 0 (by omega)) (hB 1 (by omega))) <|
      .cons (eval_u32Of4 w (hB 2 (by omega)) (hB 3 (by omega)) (hB 4 (by omega)) (hB 5 (by omega))) <|
      .cons (eval_u32Of4 w (hB 6 (by omega)) (hB 7 (by omega)) (hB 8 (by omega)) (hB 9 (by omega))) <|
      .cons (eval_u32Of4 w (hB 10 (by omega)) (hB 11 (by omega)) (hB 12 (by omega)) (hB 13 (by omega))) <|
      .cons (eval_u32Of4 w (hB 14 (by omega)) (hB 15 (by omega)) (hB 16 (by omega)) (hB 17 (by omega))) <|
      .cons (eval_u32Of4 w (hB 18 (by omega)) (hB 19 (by omega)) (hB 20 (by omega)) (hB 21 (by omega))) <|
      .cons (eval_u32Of4 w (hB 22 (by omega)) (hB 23 (by omega)) (hB 24 (by omega)) (hB 25 (by omega))) <|
      .cons (eval_u32Of4 w (hB 26 (by omega)) (hB 27 (by omega)) (hB 28 (by omega)) (hB 29 (by omega))) <|
      .cons (eval_u32Of4 w (hB 30 (by omega)) (hB 31 (by omega)) hZ hZ) <|
      .cons hZ4 <| .cons hZ4 <| .cons hZ4 <| .cons hZ4 <| .cons hZ4 <| .cons hZ4 <| .cons hZ4 .nil)
  subst hc2
  obtain ⟨rfl, hhc3⟩ := eval_z8Expr (by simp [bv]) evCnt
  subst hc3
  obtain ⟨rfl, rfl⟩ := eval_lit_symm evLen
  obtain ⟨rfl, rfl⟩ := eval_lit_symm evFl
  obtain ⟨rfl, hhcv⟩ := w.blake3.compress_init (by omega : 38 < 256) (by omega : 11 < 256) hcalC
  subst hcv
  obtain ⟨vcv', _, evCvV, hcalP⟩ := evalExpr_call1_inv evPack
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evCvV
  obtain ⟨rfl, rfl⟩ := w.blake3.pack_digest hcalP
  have hMod : Aiur.Library.Blake3.hashModel bs =
      Blake3.Pure.compress Blake3.Pure.iv (Blake3.Pure.blockWords (bs ++ List.replicate 26 0)) 0 38 11 := by
    rw [hashModel_short bs (by omega) (by omega), hBsLen,
        blockWords_pad64 bs (by omega), hBsLen]
    rfl
  refine ⟨rfl, ws, hEqW, ?_, Aiur.Library.Blake3.hash_model_spec bs (by show bs.length < 2 ^ 64; omega)⟩
  rw [hMod]
  rfl

private theorem eval_blake3_hash_proj39 {world : World F} (w : BytesPrimWorld world)
    {tb ib cb : UInt8} {v0 v1 v2 v3 v4 v5 v6 v7 r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::blake3_hash_proj39"
      [bv tb, bv ib, bv cb, .tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h') :
    h' = h ∧
    ∃ ws : Vector UInt32 8,
      .tuple [v0, v1, v2, v3, v4, v5, v6, v7] = digestWordsVal ws ∧
      let bs := tb :: ib :: cb :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
      r = .tuple ((Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList.map .field) ∧
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs) = Blake3.Pure.digest bs := by
  have hfn := hasFn_of_mem w "BytesPrim::blake3_hash_proj39" ["tb", "ib", "cb", "blk"]
    (toFieldExpr (blake3HashProj39Body "BytesPrim::")) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  have hDis : ∀ i, i < 8 → wVar i ≠ "blk" := by intro i hi; interval_cases i <;> decide
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, hEqW, k0⟩ :=
    eval_unpackDigest8 w (by simp; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hDis body
  simp only [toFieldExpr, letE, callE, u32Of4, litE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at k0
  obtain ⟨vz, hz, evZ, k1⟩ := evalExpr_let_bind_inv k0
  obtain ⟨vz0, _, evLit0, hcalZ⟩ := evalExpr_call1_inv evZ
  obtain ⟨rfl, rfl⟩ := eval_lit_symm evLit0
  obtain ⟨rfl, hhz, _, _, _⟩ := w.u8_from_field _ _ _ _ hcalZ
  subst hz
  obtain ⟨vz4, hz4, evZ4, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨rfl, hhz4⟩ := eval_u32Of4 w (c0 := 0) (c1 := 0) (c2 := 0) (c3 := 0)
    (fun e => eval_var_head_zero e) (fun e => eval_var_head_zero e)
    (fun e => eval_var_head_zero e) (fun e => eval_var_head_zero e) evZ4
  subst hz4
  obtain ⟨vcv, hcv, evComp, evPack⟩ := evalExpr_let_bind_inv k2
  obtain ⟨viv, vblk, vcnt, vlen, vfl, hc1, hc2, hc3, hc4, hc5, evIv, evBlk, evCnt, evLen, evFl, hcalC⟩ :=
    evalExpr_call5_inv evComp
  obtain ⟨rfl, hhc1⟩ := w.blake3.iv (evalExpr_call0_inv evIv)
  subst hc1
  let ws : Vector UInt32 8 := #v[u0, u1, u2, u3, u4, u5, u6, u7]
  let bs : List UInt8 := tb :: ib :: cb :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
  have hBsLen : bs.length = 39 := by simp [bs]
  have hPadLen : (bs ++ List.replicate 25 0).length = 64 := by simp [hBsLen]
  let loc39 : Environment F Nat :=
    ("z4", w4 0 0 0 0) :: ("z", .field ((0 : Nat) : F)) ::
    (wVar 7, wv u7) :: (wVar 6, wv u6) :: (wVar 5, wv u5) :: (wVar 4, wv u4) ::
    (wVar 3, wv u3) :: (wVar 2, wv u2) :: (wVar 1, wv u1) :: (wVar 0, wv u0) ::
    [("tb", bv tb), ("ib", bv ib), ("cb", bv cb), ("blk", .tuple [v0, v1, v2, v3, v4, v5, v6, v7])]
  have hB : ∀ (i : Nat) (hi : i < 32) {v hm},
      EvalExpr world [] loc39 (.index (.var (wVar (i / 4))) (i % 4)) h v hm →
      v = bv (Blake3.Pure.wordBytes ws[i / 4])[i % 4] ∧ hm = h := by
    intro i hi v hm evi
    have hr : i % 4 < 4 := by omega
    rcases (by omega : i / 4 = 0 ∨ i / 4 = 1 ∨ i / 4 = 2 ∨ i / 4 = 3 ∨
                       i / 4 = 4 ∨ i / 4 = 5 ∨ i / 4 = 6 ∨ i / 4 = 7) with
      hq' | hq' | hq' | hq' | hq' | hq' | hq' | hq' <;>
    · simp only [hq'] at evi ⊢; exact eval_idx_wv hr (by simp [loc39, wVar]; rfl) evi
  have hTb : ∀ {v hm}, EvalExpr world [] loc39 (.var "tb") h v hm → v = bv tb ∧ hm = h :=
    fun e => eval_var_eq (by simp [loc39, wVar]) e
  have hIb : ∀ {v hm}, EvalExpr world [] loc39 (.var "ib") h v hm → v = bv ib ∧ hm = h :=
    fun e => eval_var_eq (by simp [loc39, wVar]) e
  have hCb : ∀ {v hm}, EvalExpr world [] loc39 (.var "cb") h v hm → v = bv cb ∧ hm = h :=
    fun e => eval_var_eq (by simp [loc39, wVar]) e
  have hZ : ∀ {v hm}, EvalExpr world [] loc39 (.var "z") h v hm → v = bv (0 : UInt8) ∧ hm = h :=
    fun e => eval_var_eq (by simp [loc39, bv]) e
  have hZ4 : ∀ {v hm}, EvalExpr world [] loc39 (.var "z4") h v hm → v = w4 0 0 0 0 ∧ hm = h :=
    fun e => eval_var_eq (by simp [loc39]) e
  obtain ⟨rfl, hhc2⟩ := eval_u32Array16 (locals := loc39) hPadLen evBlk (by
    simp only [bs, ws, cvBytes_vec8_toList, List.replicate, List.cons_append, List.nil_append,
      blockWordsVal]
    refine .cons (eval_u32Of4 w hTb hIb hCb (hB 0 (by omega))) <|
      .cons (eval_u32Of4 w (hB 1 (by omega)) (hB 2 (by omega)) (hB 3 (by omega)) (hB 4 (by omega))) <|
      .cons (eval_u32Of4 w (hB 5 (by omega)) (hB 6 (by omega)) (hB 7 (by omega)) (hB 8 (by omega))) <|
      .cons (eval_u32Of4 w (hB 9 (by omega)) (hB 10 (by omega)) (hB 11 (by omega)) (hB 12 (by omega))) <|
      .cons (eval_u32Of4 w (hB 13 (by omega)) (hB 14 (by omega)) (hB 15 (by omega)) (hB 16 (by omega))) <|
      .cons (eval_u32Of4 w (hB 17 (by omega)) (hB 18 (by omega)) (hB 19 (by omega)) (hB 20 (by omega))) <|
      .cons (eval_u32Of4 w (hB 21 (by omega)) (hB 22 (by omega)) (hB 23 (by omega)) (hB 24 (by omega))) <|
      .cons (eval_u32Of4 w (hB 25 (by omega)) (hB 26 (by omega)) (hB 27 (by omega)) (hB 28 (by omega))) <|
      .cons (eval_u32Of4 w (hB 29 (by omega)) (hB 30 (by omega)) (hB 31 (by omega)) hZ) <|
      .cons hZ4 <| .cons hZ4 <| .cons hZ4 <| .cons hZ4 <| .cons hZ4 <| .cons hZ4 <| .cons hZ4 .nil)
  subst hc2
  obtain ⟨rfl, hhc3⟩ := eval_z8Expr (by simp [bv]) evCnt
  subst hc3
  obtain ⟨rfl, rfl⟩ := eval_lit_symm evLen
  obtain ⟨rfl, rfl⟩ := eval_lit_symm evFl
  obtain ⟨rfl, hhcv⟩ := w.blake3.compress_init (by omega : 39 < 256) (by omega : 11 < 256) hcalC
  subst hcv
  obtain ⟨vcv', _, evCvV, hcalP⟩ := evalExpr_call1_inv evPack
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evCvV
  obtain ⟨rfl, rfl⟩ := w.blake3.pack_digest hcalP
  have hMod : Aiur.Library.Blake3.hashModel bs =
      Blake3.Pure.compress Blake3.Pure.iv (Blake3.Pure.blockWords (bs ++ List.replicate 25 0)) 0 39 11 := by
    rw [hashModel_short bs (by omega) (by omega), hBsLen,
        blockWords_pad64 bs (by omega), hBsLen]
    rfl
  refine ⟨rfl, ws, hEqW, ?_, Aiur.Library.Blake3.hash_model_spec bs (by show bs.length < 2 ^ 64; omega)⟩
  rw [hMod]
  rfl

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
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs) = Blake3.Pure.digest bs := by
  have hfn := hasFn_of_mem w "BytesPrim::blake3_hash_proj"
    ["tag_byte", "idx", "has_cidx", "cidx", "blk"]
    (toFieldExpr (blake3HashProjBody "BytesPrim::")) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [blake3HashProjBody, toFieldExpr, matchE, callE, litE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨vtb', vib', hff1, evFF1, k1⟩ := evalExpr_let_tuple2_inv body
  obtain ⟨va0, va1, _, _, evA0, evA1, hcal1⟩ := evalExpr_call2_inv evFF1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evA0
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evA1
  obtain ⟨hT1, hhff1, ntb, nib, hntb, hnib, rfl, rfl⟩ := w.u32.u8_from_fields _ _ _ _ _ hcal1
  subst hff1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hT1
  obtain ⟨rfl, rfl⟩ := hT1
  obtain ⟨vcb', _, hff2, evFF2, k2⟩ := evalExpr_let_tuple2_wild_inv k1
  obtain ⟨vc0, vc1, _, _, evC0, evC1, hcal2⟩ := evalExpr_call2_inv evFF2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evC0
  obtain ⟨rfl, rfl⟩ := eval_lit_symm evC1
  obtain ⟨hT2, hhff2, ncb, _, hncb, _, rfl, _⟩ := w.u32.u8_from_fields _ _ _ _ _ hcal2
  subst hff2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hT2
  obtain ⟨rfl, _⟩ := hT2
  let tb := UInt8.ofNat ntb
  let ib := UInt8.ofNat nib
  let cb := UInt8.ofNat ncb
  have htb : (ntb : F) = (tb.toNat : F) := by
    rw [show tb.toNat = ntb from by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hntb]]
  have hib : (nib : F) = (ib.toNat : F) := by
    rw [show ib.toNat = nib from by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hnib]]
  have hcb : (ncb : F) = (cb.toNat : F) := by
    rw [show cb.toNat = ncb from by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hncb]]
  obtain ⟨vScr, hm, binds, armBody, evScr, hsel, evArm⟩ := evalExpr_match_inv k2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evScr
  simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
    bind, Except.bind, pure, Except.pure] at hsel
  cases vhc with
  | ptr _ _ | tuple _ | construct _ _ _ => simp [Aiur.Pattern.bindings] at hsel
  | field x =>
    simp only [Aiur.Pattern.bindings, Nat.cast_zero, Nat.cast_one] at hsel
    by_cases hx0 : x = 0
    · subst hx0
      simp only [ite_true, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨u0, u1, u2, _, _, _, e0, e1, e2, hcal38⟩ := evalExpr_call3_inv evArm
      obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) e0
      obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) e1
      obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) e2
      rw [htb, hib] at hcal38
      obtain ⟨rfl, ws, hEqW, hRes, hDig⟩ := eval_blake3_hash_proj38 w hcal38
      exact ⟨rfl, tb, ib, cb, false, ws, by simp [bv, htb], by simp [bv, hib],
        by simp [bv, hcb], rfl, hEqW, hRes, hDig⟩
    · simp only [Ne.symm hx0, ite_false] at hsel
      by_cases hx1 : x = 1
      · subst hx1
        simp only [ite_true, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        obtain ⟨u0, u1, u2, u3, _, _, _, _, e0, e1, e2, e3, hcal39⟩ := evalExpr_call4_inv evArm
        obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) e0
        obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) e1
        obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) e2
        obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) e3
        rw [htb, hib, hcb] at hcal39
        obtain ⟨rfl, ws, hEqW, hRes, hDig⟩ := eval_blake3_hash_proj39 w hcal39
        exact ⟨rfl, tb, ib, cb, true, ws, by simp [bv, htb], by simp [bv, hib],
          by simp [bv, hcb], rfl, hEqW, hRes, hDig⟩
      · simp [Ne.symm hx1] at hsel

/-! ### 4.8 `BytesPrim::{words8_to_u64x4, b2m16_compress64, pack_16bytes_mod}` -/

private theorem find?_head {α : Type} {k : String} {v : α} {rest : List (String × α)} :
    ((k, v) :: rest).find? (·.1 == k) = some (k, v) := by
  simp [List.find?]

private theorem find?_tail {α : Type} {k k' : String} {v : α} {rest : List (String × α)}
    (hne : (k' == k) = false) :
    ((k', v) :: rest).find? (·.1 == k) = rest.find? (·.1 == k) := by
  simp [List.find?, hne]

local macro "solve_find" : tactic =>
  `(tactic| (
    try simp only [List.zip_cons_cons, List.zip_nil_right, List.cons_append, List.nil_append]
    (repeat (rw [find?_tail]; swap; decide))
    exact find?_head))

private theorem eval_u32ToBytesFromIdx {world : World F} (w : BytesPrimWorld world)
    {locals : Environment F Nat} {bindNm : String} {i : Nat}
    {vs : List (SourceValue F)} {v : SourceValue F} {body : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (hf : locals.find? (·.1 == "d") = some ("d", .tuple vs))
    (hg : vs[i]? = some v)
    (ev : EvalExpr world [] locals
      (.letValue (.bind bindNm)
        (.call "UInt32::to_bytes" (some [])
          [.call "UInt32::from_field" (some []) [.index (.var "d") i]]) body) h r h') :
    ∃ u : UInt32, v = .field (u.toNat : F) ∧
      EvalExpr world [] ((bindNm, wv u) :: locals) body h r h' := by
  obtain ⟨vw, hm, evTB, evBody⟩ := evalExpr_let_bind_inv ev
  obtain ⟨vu, h1, evFF, calTB⟩ := evalExpr_call1_inv evTB
  obtain ⟨va, h0, evIdx, calFF⟩ := evalExpr_call1_inv evFF
  obtain ⟨rfl, rfl⟩ := eval_idx_var hf hg evIdx
  obtain ⟨n, hlt, rfl, hw, hh1⟩ := w.u32.from_field _ _ _ _ calFF
  subst h1
  obtain ⟨rfl, rfl⟩ := w.u32.to_bytes n _ _ _ _ hw calTB
  obtain ⟨_, hwv⟩ := isU32Word_eq_wv hw
  have huNat : (UInt32.ofNat n).toNat = n := by
    rw [UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by unfold U32.base at hlt; exact hlt)
  exact ⟨UInt32.ofNat n, by rw [huNat], hwv ▸ evBody⟩

theorem eval_words8_to_u64x4 {world : World F} (w : BytesPrimWorld world)
    {v0 v1 v2 v3 v4 v5 v6 v7 r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::words8_to_u64x4"
      [.tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h') :
    h' = h ∧ ∃ ws : Vector UInt32 8,
      .tuple [v0, v1, v2, v3, v4, v5, v6, v7] = digestWordsVal ws ∧
      r = .tuple [ u64v (u64OfU32Pair ws[0] ws[1])
                 , u64v (u64OfU32Pair ws[2] ws[3])
                 , u64v (u64OfU32Pair ws[4] ws[5])
                 , u64v (u64OfU32Pair ws[6] ws[7]) ] := by
  have hfn := hasFn_of_mem w "BytesPrim::words8_to_u64x4" ["d"]
    (toFieldExpr words8ToU64x4Body) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [words8ToU64x4Body, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.foldr_cons, List.foldr_nil, wVar, toFieldExpr, letE, callE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨u0, rfl, b1⟩ := eval_u32ToBytesFromIdx w (by simp; rfl) rfl body
  obtain ⟨u1, rfl, b2⟩ := eval_u32ToBytesFromIdx w (by simp; rfl) rfl b1
  obtain ⟨u2, rfl, b3⟩ := eval_u32ToBytesFromIdx w (by simp; rfl) rfl b2
  obtain ⟨u3, rfl, b4⟩ := eval_u32ToBytesFromIdx w (by simp; rfl) rfl b3
  obtain ⟨u4, rfl, b5⟩ := eval_u32ToBytesFromIdx w (by simp; rfl) rfl b4
  obtain ⟨u5, rfl, b6⟩ := eval_u32ToBytesFromIdx w (by simp; rfl) rfl b5
  obtain ⟨u6, rfl, b7⟩ := eval_u32ToBytesFromIdx w (by simp; rfl) rfl b6
  obtain ⟨u7, rfl, b8⟩ := eval_u32ToBytesFromIdx w (by simp; rfl) rfl b7
  obtain ⟨q0, q1, q2, q3, _, _, _, eq0, eq1, eq2, eq3, rfl⟩ := evalExpr_array4_inv b8
  have hPair : ∀ {locals : Environment F Nat} {n0 n1 : String} {lo hi : UInt32}
      {hb he : Heap F} {res : SourceValue F},
      locals.find? (·.1 == n0) = some (n0, wv lo) →
      locals.find? (·.1 == n1) = some (n1, wv hi) →
      EvalExpr world [] locals
        (.array [.index (.var n0) 0, .index (.var n0) 1, .index (.var n0) 2, .index (.var n0) 3,
                 .index (.var n1) 0, .index (.var n1) 1, .index (.var n1) 2, .index (.var n1) 3])
        hb res he →
      res = u64v (u64OfU32Pair lo hi) ∧ he = hb := by
    intro locals n0 n1 lo hi hb he res h0 h1 de
    cases de with | array args =>
    cases args with | cons d0 a1 =>
    cases a1 with | cons d1 a2 =>
    cases a2 with | cons d2 a3 =>
    cases a3 with | cons d3 a4 =>
    cases a4 with | cons d4 a5 =>
    cases a5 with | cons d5 a6 =>
    cases a6 with | cons d6 a7 =>
    cases a7 with | cons d7 a8 =>
    cases a8
    have hwv : ∀ (u : UInt32), wv (F := F) u =
        .tuple [bv (Blake3.Pure.wordBytes u)[0], bv (Blake3.Pure.wordBytes u)[1],
                bv (Blake3.Pure.wordBytes u)[2], bv (Blake3.Pure.wordBytes u)[3]] := fun _ => rfl
    rw [hwv lo] at h0; rw [hwv hi] at h1
    obtain ⟨rfl, rfl⟩ := eval_idx_var h0 rfl d0
    obtain ⟨rfl, rfl⟩ := eval_idx_var h0 rfl d1
    obtain ⟨rfl, rfl⟩ := eval_idx_var h0 rfl d2
    obtain ⟨rfl, rfl⟩ := eval_idx_var h0 rfl d3
    obtain ⟨rfl, rfl⟩ := eval_idx_var h1 rfl d4
    obtain ⟨rfl, rfl⟩ := eval_idx_var h1 rfl d5
    obtain ⟨rfl, rfl⟩ := eval_idx_var h1 rfl d6
    obtain ⟨rfl, rfl⟩ := eval_idx_var h1 rfl d7
    exact ⟨(u64v_u64OfU32Pair lo hi).symm, rfl⟩
  obtain ⟨rfl, rfl⟩ := hPair (by simp; rfl) (by simp; rfl) eq0
  obtain ⟨rfl, rfl⟩ := hPair (by simp; rfl) (by simp; rfl) eq1
  obtain ⟨rfl, rfl⟩ := hPair (by simp; rfl) (by simp; rfl) eq2
  obtain ⟨rfl, rfl⟩ := hPair (by simp; rfl) (by simp; rfl) eq3
  exact ⟨rfl, #v[u0, u1, u2, u3, u4, u5, u6, u7], rfl, rfl⟩

/-! ### Packed `WordP` 3-Round `BLAKE2b-512` (`BytesPrim::blake2b_round3` & `b2m16_compress64`) -/

/-- Packed 64-bit word representation `[lo32, hi32]` as `SourceValue F`. -/
private def wordPV {F : Type} [Field F] (w : UInt64) : SourceValue F :=
  .tuple [.field ((w.toUInt32.toNat : Nat) : F),
          .field (((w >>> 32).toUInt32.toNat : Nat) : F)]

/-- Packed 16-word `BLAKE2b` message block `[[lo32, hi32]; 16]`. -/
private def block128PV {F : Type} [Field F] (m : Cryptix.CertiBlake2b.Block) : SourceValue F :=
  .tuple [wordPV m.m0, wordPV m.m1, wordPV m.m2, wordPV m.m3,
          wordPV m.m4, wordPV m.m5, wordPV m.m6, wordPV m.m7,
          wordPV m.m8, wordPV m.m9, wordPV m.m10, wordPV m.m11,
          wordPV m.m12, wordPV m.m13, wordPV m.m14, wordPV m.m15]

/-- Packed 16-word `BLAKE2b` state split into `(va: [WordP; 4], vb: [U64; 4], vc: [WordP; 4], vd: [U64; 4])`. -/
private def state4PV {F : Type} [Field F] (s : Cryptix.CertiBlake2b.State) : SourceValue F :=
  .tuple
    [ .tuple [wordPV s.v0, wordPV s.v1, wordPV s.v2, wordPV s.v3]
    , .tuple [u64v s.v4, u64v s.v5, u64v s.v6, u64v s.v7]
    , .tuple [wordPV s.v8, wordPV s.v9, wordPV s.v10, wordPV s.v11]
    , .tuple [u64v s.v12, u64v s.v13, u64v s.v14, u64v s.v15] ]

private theorem u64OfU32Pair_toUInt32 (lo hi : UInt32) :
    (u64OfU32Pair lo hi).toUInt32 = lo := by
  apply UInt32.toNat_inj.mp
  unfold u64OfU32Pair
  have hlo := lo.toNat_lt
  have hhi := hi.toNat_lt
  simp only [UInt64.toUInt32_toNat, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega : lo.toNat + 4294967296 * hi.toNat < 2 ^ 64)]
  omega

private theorem u64OfU32Pair_hi32 (lo hi : UInt32) :
    ((u64OfU32Pair lo hi) >>> 32).toUInt32 = hi := by
  apply UInt32.toNat_inj.mp
  unfold u64OfU32Pair
  have hlo := lo.toNat_lt
  have hhi := hi.toNat_lt
  have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
  simp only [UInt64.toUInt32_toNat, UInt64.toNat_shiftRight, h32, Nat.shiftRight_eq_div_pow,
    UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega : lo.toNat + 4294967296 * hi.toNat < 2 ^ 64)]
  omega

omit [DecidableEq F] in
private theorem wordPV_u64OfU32Pair (lo hi : UInt32) :
    (wordPV (u64OfU32Pair lo hi) : SourceValue F) =
      .tuple [.field (lo.toNat : F), .field (hi.toNat : F)] := by
  simp only [wordPV, u64OfU32Pair_toUInt32, u64OfU32Pair_hi32]

private theorem evalExpr_let_tuple4_inv {world : World F} {locals : Environment F Nat}
    {x0 x1 x2 x3 : String} {e b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (.letValue (.tuple [.bind x0, .bind x1, .bind x2, .bind x3]) e b) h r h') :
    ∃ v0 v1 v2 v3 hm,
      EvalExpr world [] locals e h (.tuple [v0, v1, v2, v3]) hm ∧
      EvalExpr world [] ((x0, v0) :: (x1, v1) :: (x2, v2) :: (x3, v3) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ _
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨v0, v1, v2, v3, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExpr_call6_inv {world : World F} {locals : Environment F Nat}
    {nm : String} {e0 e1 e2 e3 e4 e5 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call nm (some []) [e0, e1, e2, e3, e4, e5]) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 h1 h2 h3 h4 h5 h6,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 h2 ∧
      EvalExpr world [] locals e2 h2 v2 h3 ∧
      EvalExpr world [] locals e3 h3 v3 h4 ∧
      EvalExpr world [] locals e4 h4 v4 h5 ∧
      EvalExpr world [] locals e5 h5 v5 h6 ∧
      EvalFn world nm [v0, v1, v2, v3, v4, v5] h6 r h' := by
  obtain ⟨vs, hm, hargs, hcal⟩ := evalExpr_call_inv ev
  cases hargs with | cons ev0 t1 =>
  cases t1 with | cons ev1 t2 =>
  cases t2 with | cons ev2 t3 =>
  cases t3 with | cons ev3 t4 =>
  cases t4 with | cons ev4 t5 =>
  cases t5 with | cons ev5 t6 =>
  cases t6
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, ev0, ev1, ev2, ev3, ev4, ev5, hcal⟩

private theorem evalExpr_call7_inv {world : World F} {locals : Environment F Nat}
    {nm : String} {e0 e1 e2 e3 e4 e5 e6 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call nm (some []) [e0, e1, e2, e3, e4, e5, e6]) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 v6 h1 h2 h3 h4 h5 h6 h7,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 h2 ∧
      EvalExpr world [] locals e2 h2 v2 h3 ∧
      EvalExpr world [] locals e3 h3 v3 h4 ∧
      EvalExpr world [] locals e4 h4 v4 h5 ∧
      EvalExpr world [] locals e5 h5 v5 h6 ∧
      EvalExpr world [] locals e6 h6 v6 h7 ∧
      EvalFn world nm [v0, v1, v2, v3, v4, v5, v6] h7 r h' := by
  obtain ⟨vs, hm, hargs, hcal⟩ := evalExpr_call_inv ev
  cases hargs with | cons ev0 t1 =>
  cases t1 with | cons ev1 t2 =>
  cases t2 with | cons ev2 t3 =>
  cases t3 with | cons ev3 t4 =>
  cases t4 with | cons ev4 t5 =>
  cases t5 with | cons ev5 t6 =>
  cases t6 with | cons ev6 t7 =>
  cases t7
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ev0, ev1, ev2, ev3, ev4, ev5, ev6, hcal⟩

private theorem evalExpr_array2_inv {world : World F} {locals : Environment F Nat}
    {e0 e1 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.array [e0, e1]) h r h') :
    ∃ v0 v1 h1,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 h' ∧
      r = .tuple [v0, v1] := by
  cases ev with | array a0 =>
  cases a0 with | cons d0 a1 =>
  cases a1 with | cons d1 a2 =>
  cases a2
  exact ⟨_, _, _, d0, d1, rfl⟩

private theorem eval_b2p_idx_u64v {world : World F} {locals : Environment F Nat}
    {nm : String} {u : UInt64} {i : Nat} (hi : i < 8) {h h' : Heap F} {r : SourceValue F}
    (hf : locals.find? (·.1 == nm) = some (nm, u64v u))
    (ev : EvalExpr world [] locals (.index (.var nm) i) h r h') :
    r = bv (u64b u i) ∧ h' = h := by
  obtain ⟨vt, evt, hproj⟩ := evalExpr_index_inv ev
  obtain ⟨rfl, rfl⟩ := eval_var_eq hf evt
  rw [u64v_eq] at hproj
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [projectValue, List.getElem?_cons_zero, List.getElem?_cons_succ, pure, Except.pure,
      Except.ok.injEq] at hproj
    exact ⟨hproj.symm, rfl⟩

private theorem eval_b2p_pack4 {world : World F} (w : BytesPrimWorld world)
    {locals : Environment F Nat} {n0 n1 n2 n3 : String} {b0 b1 b2 b3 : UInt8}
    {h h' : Heap F} {r : SourceValue F}
    (h0 : locals.find? (·.1 == n0) = some (n0, bv b0))
    (h1 : locals.find? (·.1 == n1) = some (n1, bv b1))
    (h2 : locals.find? (·.1 == n2) = some (n2, bv b2))
    (h3 : locals.find? (·.1 == n3) = some (n3, bv b3))
    (ev : EvalExpr world [] locals (toFieldExpr (pack4U8Vars n0 n1 n2 n3)) h r h') :
    r = .field ((b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat : Nat) : F) ∧
    h' = h := by
  simp only [pack4U8Vars, toFieldExpr, addE, mulE, litE, callE, vE, Aiur.Generic.Expr.map, List.map] at ev
  obtain ⟨_, _, _, da2, dm3, opa3⟩ := evalExpr_binary_inv ev
  obtain ⟨_, _, _, da1, dm2, opa2⟩ := evalExpr_binary_inv da2
  obtain ⟨_, _, _, df0, dm1, opa1⟩ := evalExpr_binary_inv da1
  obtain ⟨_, _, _, dl1, df1, opm1⟩ := evalExpr_binary_inv dm1
  obtain ⟨_, _, _, dl2, df2, opm2⟩ := evalExpr_binary_inv dm2
  obtain ⟨_, _, _, dl3, df3, opm3⟩ := evalExpr_binary_inv dm3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dl1
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dl2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dl3
  obtain ⟨_, _, dv0, c0⟩ := evalExpr_call1_inv df0
  obtain ⟨rfl, rfl⟩ := eval_var_symm h0 dv0
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field w.b3lib c0
  obtain ⟨_, _, dv1, c1⟩ := evalExpr_call1_inv df1
  obtain ⟨rfl, rfl⟩ := eval_var_symm h1 dv1
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field w.b3lib c1
  obtain ⟨_, _, dv2, c2⟩ := evalExpr_call1_inv df2
  obtain ⟨rfl, rfl⟩ := eval_var_symm h2 dv2
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field w.b3lib c2
  obtain ⟨_, _, dv3, c3⟩ := evalExpr_call1_inv df3
  obtain ⟨rfl, rfl⟩ := eval_var_symm h3 dv3
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field w.b3lib c3
  obtain rfl := binop_mul opm1; obtain rfl := binop_add opa1
  obtain rfl := binop_mul opm2; obtain rfl := binop_add opa2
  obtain rfl := binop_mul opm3; obtain rfl := binop_add opa3
  refine ⟨?_, rfl⟩
  congr 1; push_cast; ring

private theorem eval_b2p_xorStep {world : World F} (fc : FieldCompatible F) (w : BytesPrimWorld world)
    {locals : Environment F Nat} {vNm rawNm xi ri : String}
    {u : UInt64} {rawV : SourceValue F} {i j : Nat} (hi : i < 8)
    {body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hv : locals.find? (·.1 == vNm) = some (vNm, u64v u))
    (hraw : locals.find? (·.1 == rawNm) = some (rawNm, rawV))
    (ev : EvalExpr world [] locals
      (.letValue (.tuple [.bind xi, .bind ri])
        (.call "UInt8::xor_check_right" (some []) [.index (.var vNm) i, .index (.var rawNm) j])
        body) h r h') :
    ∃ b : UInt8,
      EvalExpr world [] ((xi, bv (u64b u i ^^^ b)) :: (ri, bv b) :: locals) body h r h' := by
  obtain ⟨vx, vr, hm, dc, db⟩ := evalExpr_let_tuple2_inv ev
  obtain ⟨u0, u1, h1, h2, du0, du1, evc⟩ := evalExpr_call2_inv dc
  obtain ⟨rfl, rfl⟩ := eval_b2p_idx_u64v hi hv du0
  obtain ⟨vrw, evrw, _⟩ := evalExpr_index_inv du1
  obtain ⟨rfl, rfl⟩ := eval_var_eq hraw evrw
  obtain ⟨b, -, hr, rfl⟩ := eval_u8_xor_check_right (fieldCompatible_to_u32 fc) w.b3lib evc
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
  rcases hr with ⟨rfl, rfl⟩
  exact ⟨b, db⟩

private theorem eval_b2p_xorStepVar {world : World F} (fc : FieldCompatible F) (w : BytesPrimWorld world)
    {locals : Environment F Nat} {xNm rawNm yi si : String}
    {bx : UInt8} {rawV : SourceValue F} {j : Nat}
    {body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hx : locals.find? (·.1 == xNm) = some (xNm, bv bx))
    (hraw : locals.find? (·.1 == rawNm) = some (rawNm, rawV))
    (ev : EvalExpr world [] locals
      (.letValue (.tuple [.bind yi, .bind si])
        (.call "UInt8::xor_check_right" (some []) [.var xNm, .index (.var rawNm) j])
        body) h r h') :
    ∃ b : UInt8,
      EvalExpr world [] ((yi, bv (bx ^^^ b)) :: (si, bv b) :: locals) body h r h' := by
  obtain ⟨vy, vs, hm, dc, db⟩ := evalExpr_let_tuple2_inv ev
  obtain ⟨u0, u1, h1, h2, du0, du1, evc⟩ := evalExpr_call2_inv dc
  obtain ⟨rfl, rfl⟩ := eval_var_symm hx du0
  obtain ⟨vrw, evrw, _⟩ := evalExpr_index_inv du1
  obtain ⟨rfl, rfl⟩ := eval_var_eq hraw evrw
  obtain ⟨b, -, hr, rfl⟩ := eval_u8_xor_check_right (fieldCompatible_to_u32 fc) w.b3lib evc
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
  rcases hr with ⟨rfl, rfl⟩
  exact ⟨b, db⟩

private theorem eval_b2p_xorSplit7Step {world : World F} (fc : FieldCompatible F) (w : BytesPrimWorld world)
    {locals : Environment F Nat} {vNm rawNm pi ri : String}
    {u : UInt64} {rawV : SourceValue F} {i j : Nat} (hi : i < 8)
    {body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hv : locals.find? (·.1 == vNm) = some (vNm, u64v u))
    (hraw : locals.find? (·.1 == rawNm) = some (rawNm, rawV))
    (ev : EvalExpr world [] locals
      (.letValue (.tuple [.bind pi, .bind ri])
        (.call "UInt8::xor_split7_check_right" (some []) [.index (.var vNm) i, .index (.var rawNm) j])
        body) h r h') :
    ∃ b : UInt8,
      EvalExpr world []
        ((pi, .tuple [.field (((u64b u i ^^^ b).toNat / 128 : Nat) : F),
                      .field ((((u64b u i ^^^ b).toNat % 128) * 2 : Nat) : F)]) ::
         (ri, bv b) :: locals) body h r h' := by
  obtain ⟨vp, vr, hm, dc, db⟩ := evalExpr_let_tuple2_inv ev
  obtain ⟨u0, u1, h1, h2, du0, du1, evc⟩ := evalExpr_call2_inv dc
  obtain ⟨rfl, rfl⟩ := eval_b2p_idx_u64v hi hv du0
  obtain ⟨vrw, evrw, _⟩ := evalExpr_index_inv du1
  obtain ⟨rfl, rfl⟩ := eval_var_eq hraw evrw
  obtain ⟨b, -, hr, rfl⟩ := eval_u8_xor_split7_check_right (fieldCompatible_to_u32 fc) w.b3lib evc
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
  rcases hr with ⟨rfl, rfl⟩
  exact ⟨b, db⟩

private theorem eval_b2p_carry3 {world : World F} (fc : FieldCompatible F)
    {locals : Environment F Nat} {sumNm resNm cNm msg : String} {sumF resF : F}
    {body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (.letValue (.bind cNm)
        (.binary .div (.binary .sub (.var sumNm) (.var resNm)) (.literal ((4294967296 : Nat) : F)))
        (.letValue .wildcard
          (.builtin (.assertEq { message := some msg, runtimeCheck := false })
            [ .binary .mul (.binary .mul (.var cNm) (.binary .sub (.var cNm) (.literal ((1 : Nat) : F))))
                (.binary .sub (.var cNm) (.literal ((2 : Nat) : F)))
            , .literal ((0 : Nat) : F) ])
          body)) h r h')
    (hsum : locals.find? (·.1 == sumNm) = some (sumNm, .field sumF))
    (hres : locals.find? (·.1 == resNm) = some (resNm, .field resF)) :
    let cF : F := (sumF - resF) / (4294967296 : F)
    cF * (cF - 1) * (cF - 2) = 0 ∧
    EvalExpr world [] ((cNm, .field cF) :: locals) body h r h' := by
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at ev
  obtain ⟨vc, _, dc, d1⟩ := evalExpr_let_bind_inv ev
  obtain ⟨_, _, _, dsub, dbase, opdiv⟩ := evalExpr_binary_inv dc
  obtain ⟨_, _, _, ds, dr, opsub⟩ := evalExpr_binary_inv dsub
  obtain ⟨rfl, rfl⟩ := eval_var_symm hsum ds
  obtain ⟨rfl, rfl⟩ := eval_var_symm hres dr
  obtain rfl := binop_sub opsub
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dbase
  have hbase_ne : (4294967296 : F) ≠ 0 := by
    intro h0
    have heq : (4294967296 : Nat) = 0 :=
      (fieldCompatible_to_u32 fc) (show (4294967296 : Nat) < 3 * U32.base by unfold U32.base; omega)
        (show (0 : Nat) < 3 * U32.base by unfold U32.base; omega) (by simpa using h0)
    omega
  obtain rfl := binop_div hbase_ne opdiv
  set cF : F := (sumF - resF) / (4294967296 : F)
  obtain ⟨_, _, dass, d2⟩ := evalExpr_let_wildcard_inv d1
  obtain ⟨_, _, _, dpoly, dz, heq, _⟩ := evalExpr_assertEq_inv dass
  obtain ⟨_, _, _, dm1, ds2, opm2⟩ := evalExpr_binary_inv dpoly
  obtain ⟨_, _, _, dc1, ds1, opm1⟩ := evalExpr_binary_inv dm1
  obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head dc1
  obtain ⟨_, _, _, dc2, dl1, ops1⟩ := evalExpr_binary_inv ds1
  obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head dc2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dl1
  obtain rfl := binop_sub ops1
  obtain rfl := binop_mul opm1
  obtain ⟨_, _, _, dc3, dl2, ops2⟩ := evalExpr_binary_inv ds2
  obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head dc3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dl2
  obtain rfl := binop_sub ops2
  obtain rfl := binop_mul opm2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dz
  exact ⟨Value.field.inj heq, d2⟩

private theorem eval_b2p_carry2 {world : World F} (fc : FieldCompatible F)
    {locals : Environment F Nat} {sumNm resNm cNm msg : String} {sumF resF : F}
    {body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (.letValue (.bind cNm)
        (.binary .div (.binary .sub (.var sumNm) (.var resNm)) (.literal ((4294967296 : Nat) : F)))
        (.letValue .wildcard
          (.builtin (.assertEq { message := some msg, runtimeCheck := false })
            [ .binary .mul (.var cNm) (.binary .sub (.var cNm) (.literal ((1 : Nat) : F)))
            , .literal ((0 : Nat) : F) ])
          body)) h r h')
    (hsum : locals.find? (·.1 == sumNm) = some (sumNm, .field sumF))
    (hres : locals.find? (·.1 == resNm) = some (resNm, .field resF)) :
    let cF : F := (sumF - resF) / (4294967296 : F)
    cF * (cF - 1) = 0 ∧
    EvalExpr world [] ((cNm, .field cF) :: locals) body h r h' := by
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at ev
  obtain ⟨vc, _, dc, d1⟩ := evalExpr_let_bind_inv ev
  obtain ⟨_, _, _, dsub, dbase, opdiv⟩ := evalExpr_binary_inv dc
  obtain ⟨_, _, _, ds, dr, opsub⟩ := evalExpr_binary_inv dsub
  obtain ⟨rfl, rfl⟩ := eval_var_symm hsum ds
  obtain ⟨rfl, rfl⟩ := eval_var_symm hres dr
  obtain rfl := binop_sub opsub
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dbase
  have hbase_ne : (4294967296 : F) ≠ 0 := by
    intro h0
    have heq : (4294967296 : Nat) = 0 :=
      (fieldCompatible_to_u32 fc) (show (4294967296 : Nat) < 3 * U32.base by unfold U32.base; omega)
        (show (0 : Nat) < 3 * U32.base by unfold U32.base; omega) (by simpa using h0)
    omega
  obtain rfl := binop_div hbase_ne opdiv
  set cF : F := (sumF - resF) / (4294967296 : F)
  obtain ⟨_, _, dass, d2⟩ := evalExpr_let_wildcard_inv d1
  obtain ⟨_, _, _, dpoly, dz, heq, _⟩ := evalExpr_assertEq_inv dass
  obtain ⟨_, _, _, dc1, ds1, opm1⟩ := evalExpr_binary_inv dpoly
  obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head dc1
  obtain ⟨_, _, _, dc2, dl1, ops1⟩ := evalExpr_binary_inv ds1
  obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head dc2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dl1
  obtain rfl := binop_sub ops1
  obtain rfl := binop_mul opm1
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dz
  exact ⟨Value.field.inj heq, d2⟩

theorem eval_words8_to_wordp4 {world : World F} (w : BytesPrimWorld world)
    {v0 v1 v2 v3 v4 v5 v6 v7 r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::words8_to_wordp4"
      [.tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h') :
    h' = h ∧ ∃ ws : Vector UInt32 8,
      .tuple [v0, v1, v2, v3, v4, v5, v6, v7] = digestWordsVal ws ∧
      r = .tuple [ wordPV (u64OfU32Pair ws[0] ws[1])
                 , wordPV (u64OfU32Pair ws[2] ws[3])
                 , wordPV (u64OfU32Pair ws[4] ws[5])
                 , wordPV (u64OfU32Pair ws[6] ws[7]) ] := by
  have hfn := hasFn_of_mem w "BytesPrim::words8_to_wordp4" ["d"]
    (toFieldExpr words8ToWordP4Body) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [words8ToWordP4Body, toFieldExpr, seqE, callE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  have hChk : ∀ {vs : List (SourceValue F)} {i : Nat} {v : SourceValue F}
      {bNext : Aiur.Generic.Expr F} {hb he : Heap F} {res : SourceValue F},
      vs[i]? = some v →
      EvalExpr world [] [("d", .tuple vs)]
        (.letValue .wildcard (.call "UInt32::from_field" (some []) [.index (.var "d") i]) bNext)
        hb res he →
      ∃ u : UInt32, v = .field (u.toNat : F) ∧ EvalExpr world [] [("d", .tuple vs)] bNext hb res he := by
    intro vs i v bNext hb he res hg de
    obtain ⟨_, _, evC, evB⟩ := evalExpr_let_wildcard_inv de
    obtain ⟨va, _, evI, calFF⟩ := evalExpr_call1_inv evC
    obtain ⟨rfl, rfl⟩ := eval_idx_var find?_head hg evI
    obtain ⟨n, hlt, rfl, _, rfl⟩ := w.u32.from_field _ _ _ _ calFF
    have huNat : (UInt32.ofNat n).toNat = n := by
      rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by unfold U32.base at hlt; exact hlt)
    exact ⟨UInt32.ofNat n, by rw [huNat], evB⟩
  obtain ⟨u0, rfl, b1⟩ := hChk (i := 0) rfl body
  obtain ⟨u1, rfl, b2⟩ := hChk (i := 1) rfl b1
  obtain ⟨u2, rfl, b3⟩ := hChk (i := 2) rfl b2
  obtain ⟨u3, rfl, b4⟩ := hChk (i := 3) rfl b3
  obtain ⟨u4, rfl, b5⟩ := hChk (i := 4) rfl b4
  obtain ⟨u5, rfl, b6⟩ := hChk (i := 5) rfl b5
  obtain ⟨u6, rfl, b7⟩ := hChk (i := 6) rfl b6
  obtain ⟨u7, rfl, b8⟩ := hChk (i := 7) rfl b7
  obtain ⟨p0, p1, p2, p3, _, _, _, ep0, ep1, ep2, ep3, rfl⟩ := evalExpr_array4_inv b8
  obtain ⟨_, _, _, e0, e1, rfl⟩ := evalExpr_array2_inv ep0
  obtain ⟨rfl, rfl⟩ := eval_idx_var find?_head rfl e0
  obtain ⟨rfl, rfl⟩ := eval_idx_var find?_head rfl e1
  obtain ⟨_, _, _, e2, e3, rfl⟩ := evalExpr_array2_inv ep1
  obtain ⟨rfl, rfl⟩ := eval_idx_var find?_head rfl e2
  obtain ⟨rfl, rfl⟩ := eval_idx_var find?_head rfl e3
  obtain ⟨_, _, _, e4, e5, rfl⟩ := evalExpr_array2_inv ep2
  obtain ⟨rfl, rfl⟩ := eval_idx_var find?_head rfl e4
  obtain ⟨rfl, rfl⟩ := eval_idx_var find?_head rfl e5
  obtain ⟨_, _, _, e6, e7, rfl⟩ := evalExpr_array2_inv ep3
  obtain ⟨rfl, rfl⟩ := eval_idx_var find?_head rfl e6
  obtain ⟨rfl, rfl⟩ := eval_idx_var find?_head rfl e7
  refine ⟨rfl, #v[u0, u1, u2, u3, u4, u5, u6, u7], rfl, ?_⟩
  simp only [wordPV_u64OfU32Pair, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_zero, List.getElem_cons_succ]

private theorem eval_b2p_add3_rotr_core {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimWorld world) {a b x d : UInt64}
    {xName msgLo msgHi o0 o1 o2 o3 o4 o5 o6 o7 : String}
    (hxa : ("a" == xName) = false) (hxb : ("b" == xName) = false)
    (hxd : (xName == "d") = false)
    (hxO : ∀ s ∈ ["sum_lo","raw_lo","x0","r0","x1","r1","x2","r2","x3","r3","res_lo","c_lo"],
      (s == xName) = false)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] [("a", wordPV a), ("b", u64v b), (xName, wordPV x), ("d", u64v d)]
      (toFieldExpr (b2pAdd3XorRotrBody xName msgLo msgHi o0 o1 o2 o3 o4 o5 o6 o7)) h r h') :
    ∃ (r0 r1 r2 r3 r4 r5 r6 r7 : UInt8) (v2 rawLoV rawHiV : SourceValue F)
      (sumLoF resLoF cloF sumHiF resHiF chiF : F),
      u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7 = a + b + x ∧
      r = .tuple [wordPV (a + b + x), v2] ∧
      EvalExpr world []
        (("c_hi", .field chiF) :: ("res_hi", .field resHiF) ::
         ("x7", bv (u64b d 7 ^^^ r7)) :: ("r7", bv r7) ::
         ("x6", bv (u64b d 6 ^^^ r6)) :: ("r6", bv r6) ::
         ("x5", bv (u64b d 5 ^^^ r5)) :: ("r5", bv r5) ::
         ("x4", bv (u64b d 4 ^^^ r4)) :: ("r4", bv r4) ::
         ("raw_hi", rawHiV) :: ("sum_hi", .field sumHiF) ::
         ("c_lo", .field cloF) :: ("res_lo", .field resLoF) ::
         ("x3", bv (u64b d 3 ^^^ r3)) :: ("r3", bv r3) ::
         ("x2", bv (u64b d 2 ^^^ r2)) :: ("r2", bv r2) ::
         ("x1", bv (u64b d 1 ^^^ r1)) :: ("r1", bv r1) ::
         ("x0", bv (u64b d 0 ^^^ r0)) :: ("r0", bv r0) ::
         ("raw_lo", rawLoV) :: ("sum_lo", .field sumLoF) ::
         [("a", wordPV a), ("b", u64v b), (xName, wordPV x), ("d", u64v d)])
        (.array [.var o0, .var o1, .var o2, .var o3, .var o4, .var o5, .var o6, .var o7])
        h v2 h' := by
  have hx0 : ([("a", wordPV a), ("b", u64v b), (xName, wordPV x), ("d", u64v d)] :
      Environment F Nat).find? (·.1 == xName) = some (xName, wordPV x) := by
    simp [hxa, hxb]
  have hd0 : ([("a", wordPV a), ("b", u64v b), (xName, wordPV x), ("d", u64v d)] :
      Environment F Nat).find? (·.1 == "d") = some ("d", u64v d) := by
    simp [hxd]
  have hfindD : ∀ (l : Environment F Nat), (∀ p ∈ l, (p.1 == "d") = false) →
      (l ++ [("a", wordPV a), ("b", u64v b), (xName, wordPV x), ("d", u64v d)]).find? (·.1 == "d") =
        some ("d", u64v d) := by
    intro l hl
    induction l with
    | nil => exact hd0
    | cons p tl ih =>
      rw [List.cons_append, find?_tail (hl p (List.mem_cons_self ..))]
      exact ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
  simp only [b2pAdd3XorRotrBody, toFieldExpr, letE, seqE, callE, addE, subE, mulE, divE, litE, vE,
    constrainEqE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
  -- sum_lo
  obtain ⟨vSLo, _, evSLo, k1⟩ := evalExpr_let_bind_inv ev
  obtain ⟨_, _, _, evAB, evX0, opA2⟩ := evalExpr_binary_inv evSLo
  obtain ⟨_, _, _, evA0, evBLo, opA1⟩ := evalExpr_binary_inv evAB
  obtain ⟨rfl, rfl⟩ := eval_idx_var find?_head rfl evA0
  obtain ⟨_, _, evBV, calBLo⟩ := evalExpr_call1_inv evBLo
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evBV
  obtain ⟨rfl, rfl⟩ := w.blake2b.lo32 calBLo
  obtain rfl := binop_add opA1
  obtain ⟨rfl, rfl⟩ := eval_idx_var hx0 rfl evX0
  obtain rfl := binop_add opA2
  -- raw_lo
  obtain ⟨rawLoV, _, evRLo, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨_, evHLo⟩ := evalExpr_hint_inv evRLo
  obtain ⟨_, rfl⟩ := eval_var_symm find?_head evHLo
  -- xor_check_right 0..3
  obtain ⟨r0, k3⟩ := eval_b2p_xorStep fc w (by decide) (hfindD [_, _] (by simp)) find?_head k2
  obtain ⟨r1, k4⟩ := eval_b2p_xorStep fc w (by decide) (hfindD [_, _, _, _] (by simp)) (by solve_find) k3
  obtain ⟨r2, k5⟩ := eval_b2p_xorStep fc w (by decide) (hfindD [_, _, _, _, _, _] (by simp)) (by solve_find) k4
  obtain ⟨r3, k6⟩ := eval_b2p_xorStep fc w (by decide) (hfindD [_, _, _, _, _, _, _, _] (by simp)) (by solve_find) k5
  -- res_lo
  obtain ⟨vResLo, _, evResLo, k7⟩ := evalExpr_let_bind_inv k6
  obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w (by solve_find) (by solve_find) (by solve_find) (by solve_find) evResLo
  -- c_lo
  obtain ⟨hlo_poly, k8⟩ := eval_b2p_carry3 fc k7 (by solve_find) find?_head
  -- sum_hi
  have hfindX : ∀ (l : Environment F Nat), (∀ p ∈ l, (p.1 == xName) = false) →
      (l ++ [("a", wordPV a), ("b", u64v b), (xName, wordPV x), ("d", u64v d)]).find? (·.1 == xName) =
        some (xName, wordPV x) := by
    intro l hl
    induction l with
    | nil => exact hx0
    | cons p tl ih =>
      rw [List.cons_append, find?_tail (hl p (List.mem_cons_self ..))]
      exact ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
  obtain ⟨vSHi, _, evSHi, k9⟩ := evalExpr_let_bind_inv k8
  obtain ⟨_, _, _, evABX1, evCLoV, opH3⟩ := evalExpr_binary_inv evSHi
  obtain ⟨_, _, _, evAB1, evX1, opH2⟩ := evalExpr_binary_inv evABX1
  obtain ⟨_, _, _, evA1, evBHi, opH1⟩ := evalExpr_binary_inv evAB1
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl evA1
  obtain ⟨_, _, evBV2, calBHi⟩ := evalExpr_call1_inv evBHi
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evBV2
  obtain ⟨rfl, rfl⟩ := w.blake2b.hi32 calBHi
  obtain rfl := binop_add opH1
  obtain ⟨rfl, rfl⟩ := eval_idx_var (hfindX [_, _, _, _, _, _, _, _, _, _, _, _] (by intro p hp; simp at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact hxO _ (by simp))) rfl evX1
  obtain rfl := binop_add opH2
  obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head evCLoV
  obtain rfl := binop_add opH3
  -- raw_hi
  obtain ⟨rawHiV, _, evRHi, k10⟩ := evalExpr_let_bind_inv k9
  obtain ⟨_, evHHi⟩ := evalExpr_hint_inv evRHi
  obtain ⟨_, rfl⟩ := eval_var_symm find?_head evHHi
  -- xor_check_right 4..7
  obtain ⟨r4, k11⟩ := eval_b2p_xorStep fc w (by decide)
    (hfindD [_, _, _, _, _, _, _, _, _, _, _, _, _, _] (by simp)) find?_head k10
  obtain ⟨r5, k12⟩ := eval_b2p_xorStep fc w (by decide)
    (hfindD [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] (by simp)) (by solve_find) k11
  obtain ⟨r6, k13⟩ := eval_b2p_xorStep fc w (by decide)
    (hfindD [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] (by simp)) (by solve_find) k12
  obtain ⟨r7, k14⟩ := eval_b2p_xorStep fc w (by decide)
    (hfindD [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] (by simp)) (by solve_find) k13
  -- res_hi
  obtain ⟨vResHi, _, evResHi, k15⟩ := evalExpr_let_bind_inv k14
  obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w (by solve_find) (by solve_find) (by solve_find) (by solve_find) evResHi
  -- c_hi
  obtain ⟨hhi_poly, k16⟩ := eval_b2p_carry3 fc k15 (by solve_find) find?_head
  -- resW = a + b + x
  let resW : UInt64 := u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7
  have hresLoNat : resW.toUInt32.toNat =
      r0.toNat + 256 * r1.toNat + 65536 * r2.toNat + 16777216 * r3.toNat := by
    rw [u64_lo32_toNat, u64b_u64OfBytes _ _ _ _ _ _ _ _ 0 (by decide),
      u64b_u64OfBytes _ _ _ _ _ _ _ _ 1 (by decide),
      u64b_u64OfBytes _ _ _ _ _ _ _ _ 2 (by decide),
      u64b_u64OfBytes _ _ _ _ _ _ _ _ 3 (by decide)]; rfl
  have hresHiNat : (resW >>> 32).toUInt32.toNat =
      r4.toNat + 256 * r5.toNat + 65536 * r6.toNat + 16777216 * r7.toNat := by
    rw [u64_hi32_toNat, u64b_u64OfBytes _ _ _ _ _ _ _ _ 4 (by decide),
      u64b_u64OfBytes _ _ _ _ _ _ _ _ 5 (by decide),
      u64b_u64OfBytes _ _ _ _ _ _ _ _ 6 (by decide),
      u64b_u64OfBytes _ _ _ _ _ _ _ _ 7 (by decide)]; rfl
  have hadd3 : resW = a + b + x :=
    u64_add3_sound (fieldCompatible_to_u32 fc) a b x resW _ _
      (by rw [hresLoNat]) hlo_poly (by rw [hresHiNat]) hhi_poly
  obtain ⟨v1, v2, _, ev1, ev2, rfl⟩ := evalExpr_tuple2_inv k16
  obtain ⟨_, _, _, evRL, evRH, rfl⟩ := evalExpr_array2_inv ev1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evRL
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evRH
  refine ⟨r0, r1, r2, r3, r4, r5, r6, r7, v2, rawLoV, rawHiV, _, _, _, _, _, _, hadd3, ?_, ev2⟩
  simp only [wordPV, ← hadd3, hresLoNat, hresHiNat]

private theorem eval_b2p_add3_rotr32 {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimWorld world) {a b x d : UInt64} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::b2p_add3_rotr32" [wordPV a, u64v b, wordPV x, u64v d] h r h') :
    r = .tuple [wordPV (a + b + x), u64v (Cryptix.CertiBlake2b.rotR64 (d ^^^ (a + b + x)) 32)] ∧
    h' = h := by
  have hfn := hasFn_of_mem w "BytesPrim::b2p_add3_rotr32" ["a", "b", "x", "d"]
    (toFieldExpr b2pAdd3XorRotr32Body) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, v2, _, _, _, _, _, _, _, _, hadd, rfl, ev2⟩ :=
    eval_b2p_add3_rotr_core fc w (by decide) (by decide) (by decide) (by decide) body
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    d0, d1, d2, d3, d4, d5, d6, d7, rfl⟩ := evalExpr_array8_inv ev2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d0
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d3
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d4
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d5
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d6
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d7
  have hrot : (.tuple [bv (u64b d 4 ^^^ r4), bv (u64b d 5 ^^^ r5), bv (u64b d 6 ^^^ r6), bv (u64b d 7 ^^^ r7),
      bv (u64b d 0 ^^^ r0), bv (u64b d 1 ^^^ r1), bv (u64b d 2 ^^^ r2), bv (u64b d 3 ^^^ r3)] : SourceValue F) =
      u64v (Cryptix.CertiBlake2b.rotR64 (d ^^^ (a + b + x)) 32) := by
    have hrb : ∀ k (hk : k < 8), u64b (a + b + x) k = (#[r0, r1, r2, r3, r4, r5, r6, r7])[k]'hk := by
      intro k hk; rw [← hadd]; exact u64b_u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7 k hk
    have hdx : ∀ k (hk : k < 8), u64b (d ^^^ (a + b + x)) k = u64b d k ^^^ (#[r0, r1, r2, r3, r4, r5, r6, r7])[k]'hk := by
      intro k hk
      rw [← u64_xor_bytes d (a + b + x), u64b_u64OfBytes _ _ _ _ _ _ _ _ k hk]
      interval_cases k <;> simp [hrb]
    rw [← u64_rotr32_bytes (d ^^^ (a + b + x)), u64v_ofBytes]
    simp [hdx]
  exact ⟨by rw [hrot], rfl⟩

private theorem eval_b2p_add3_rotr16 {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimWorld world) {a b y d : UInt64} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::b2p_add3_rotr16" [wordPV a, u64v b, wordPV y, u64v d] h r h') :
    r = .tuple [wordPV (a + b + y), u64v (Cryptix.CertiBlake2b.rotR64 (d ^^^ (a + b + y)) 16)] ∧
    h' = h := by
  have hfn := hasFn_of_mem w "BytesPrim::b2p_add3_rotr16" ["a", "b", "y", "d"]
    (toFieldExpr b2pAdd3XorRotr16Body) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, v2, _, _, _, _, _, _, _, _, hadd, rfl, ev2⟩ :=
    eval_b2p_add3_rotr_core fc w (by decide) (by decide) (by decide) (by decide) body
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    d0, d1, d2, d3, d4, d5, d6, d7, rfl⟩ := evalExpr_array8_inv ev2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d0
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d3
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d4
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d5
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d6
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d7
  have hrot : (.tuple [bv (u64b d 2 ^^^ r2), bv (u64b d 3 ^^^ r3), bv (u64b d 4 ^^^ r4), bv (u64b d 5 ^^^ r5),
      bv (u64b d 6 ^^^ r6), bv (u64b d 7 ^^^ r7), bv (u64b d 0 ^^^ r0), bv (u64b d 1 ^^^ r1)] : SourceValue F) =
      u64v (Cryptix.CertiBlake2b.rotR64 (d ^^^ (a + b + y)) 16) := by
    have hrb : ∀ k (hk : k < 8), u64b (a + b + y) k = (#[r0, r1, r2, r3, r4, r5, r6, r7])[k]'hk := by
      intro k hk; rw [← hadd]; exact u64b_u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7 k hk
    have hdx : ∀ k (hk : k < 8), u64b (d ^^^ (a + b + y)) k = u64b d k ^^^ (#[r0, r1, r2, r3, r4, r5, r6, r7])[k]'hk := by
      intro k hk
      rw [← u64_xor_bytes d (a + b + y), u64b_u64OfBytes _ _ _ _ _ _ _ _ k hk]
      interval_cases k <;> simp [hrb]
    rw [← u64_rotr16_bytes (d ^^^ (a + b + y)), u64v_ofBytes]
    simp [hdx]
  exact ⟨by rw [hrot], rfl⟩

private theorem eval_b2p_add2_rotr24 {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimWorld world) {c d b : UInt64} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::b2p_add2_rotr24" [wordPV c, u64v d, u64v b] h r h') :
    r = .tuple [wordPV (c + d), u64v (Cryptix.CertiBlake2b.rotR64 (b ^^^ (c + d)) 24)] ∧
    h' = h := by
  have hfn := hasFn_of_mem w "BytesPrim::b2p_add2_rotr24" ["c", "d", "b"]
    (toFieldExpr b2pAdd2XorRotr24Body) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [b2pAdd2XorRotr24Body, toFieldExpr, letE, seqE, callE, addE, subE, mulE, divE, litE, vE,
    constrainEqE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨_, _, evSLo, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨_, _, _, evC0, evDLo, opA1⟩ := evalExpr_binary_inv evSLo
  obtain ⟨rfl, rfl⟩ := eval_idx_var find?_head rfl evC0
  obtain ⟨_, _, evDV, calDLo⟩ := evalExpr_call1_inv evDLo
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evDV
  obtain ⟨rfl, rfl⟩ := w.blake2b.lo32 calDLo
  obtain rfl := binop_add opA1
  obtain ⟨_, _, evRLo, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨_, evHLo⟩ := evalExpr_hint_inv evRLo
  obtain ⟨_, rfl⟩ := eval_var_symm find?_head evHLo
  obtain ⟨r0, k3⟩ := eval_b2p_xorStep fc w (by decide) (by solve_find) find?_head k2
  obtain ⟨r1, k4⟩ := eval_b2p_xorStep fc w (by decide) (by solve_find) (by solve_find) k3
  obtain ⟨r2, k5⟩ := eval_b2p_xorStep fc w (by decide) (by solve_find) (by solve_find) k4
  obtain ⟨r3, k6⟩ := eval_b2p_xorStep fc w (by decide) (by solve_find) (by solve_find) k5
  obtain ⟨_, _, evResLo, k7⟩ := evalExpr_let_bind_inv k6
  obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w (by solve_find) (by solve_find) (by solve_find) (by solve_find) evResLo
  obtain ⟨hlo_poly, k8⟩ := eval_b2p_carry2 fc k7 (by solve_find) find?_head
  obtain ⟨_, _, evSHi, k9⟩ := evalExpr_let_bind_inv k8
  obtain ⟨_, _, _, evCD1, evCLoV, opH2⟩ := evalExpr_binary_inv evSHi
  obtain ⟨_, _, _, evC1, evDHi, opH1⟩ := evalExpr_binary_inv evCD1
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl evC1
  obtain ⟨_, _, evDV2, calDHi⟩ := evalExpr_call1_inv evDHi
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evDV2
  obtain ⟨rfl, rfl⟩ := w.blake2b.hi32 calDHi
  obtain rfl := binop_add opH1
  obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head evCLoV
  obtain rfl := binop_add opH2
  obtain ⟨_, _, evRHi, k10⟩ := evalExpr_let_bind_inv k9
  obtain ⟨_, evHHi⟩ := evalExpr_hint_inv evRHi
  obtain ⟨_, rfl⟩ := eval_var_symm find?_head evHHi
  obtain ⟨r4, k11⟩ := eval_b2p_xorStep fc w (by decide) (by solve_find) find?_head k10
  obtain ⟨r5, k12⟩ := eval_b2p_xorStep fc w (by decide) (by solve_find) (by solve_find) k11
  obtain ⟨r6, k13⟩ := eval_b2p_xorStep fc w (by decide) (by solve_find) (by solve_find) k12
  obtain ⟨r7, k14⟩ := eval_b2p_xorStep fc w (by decide) (by solve_find) (by solve_find) k13
  obtain ⟨_, _, evResHi, k15⟩ := evalExpr_let_bind_inv k14
  obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w (by solve_find) (by solve_find) (by solve_find) (by solve_find) evResHi
  obtain ⟨hhi_poly, k16⟩ := eval_b2p_carry2 fc k15 (by solve_find) find?_head
  let resW : UInt64 := u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7
  have hresLoNat : resW.toUInt32.toNat =
      r0.toNat + 256 * r1.toNat + 65536 * r2.toNat + 16777216 * r3.toNat := by
    rw [u64_lo32_toNat, u64b_u64OfBytes _ _ _ _ _ _ _ _ 0 (by decide),
      u64b_u64OfBytes _ _ _ _ _ _ _ _ 1 (by decide),
      u64b_u64OfBytes _ _ _ _ _ _ _ _ 2 (by decide),
      u64b_u64OfBytes _ _ _ _ _ _ _ _ 3 (by decide)]; rfl
  have hresHiNat : (resW >>> 32).toUInt32.toNat =
      r4.toNat + 256 * r5.toNat + 65536 * r6.toNat + 16777216 * r7.toNat := by
    rw [u64_hi32_toNat, u64b_u64OfBytes _ _ _ _ _ _ _ _ 4 (by decide),
      u64b_u64OfBytes _ _ _ _ _ _ _ _ 5 (by decide),
      u64b_u64OfBytes _ _ _ _ _ _ _ _ 6 (by decide),
      u64b_u64OfBytes _ _ _ _ _ _ _ _ 7 (by decide)]; rfl
  have hadd2 : resW = c + d :=
    u64_add2_sound (fieldCompatible_to_u32 fc) c d resW _ _
      (by rw [hresLoNat]) hlo_poly (by rw [hresHiNat]) hhi_poly
  obtain ⟨_, _, _, ev1, ev2, rfl⟩ := evalExpr_tuple2_inv k16
  obtain ⟨_, _, _, evRL, evRH, rfl⟩ := evalExpr_array2_inv ev1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evRL
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evRH
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    d0, d1, d2, d3, d4, d5, d6, d7, rfl⟩ := evalExpr_array8_inv ev2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d0
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d3
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d4
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d5
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d6
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d7
  have hrot : (.tuple [bv (u64b b 3 ^^^ r3), bv (u64b b 4 ^^^ r4), bv (u64b b 5 ^^^ r5), bv (u64b b 6 ^^^ r6),
      bv (u64b b 7 ^^^ r7), bv (u64b b 0 ^^^ r0), bv (u64b b 1 ^^^ r1), bv (u64b b 2 ^^^ r2)] : SourceValue F) =
      u64v (Cryptix.CertiBlake2b.rotR64 (b ^^^ (c + d)) 24) := by
    have hrb : ∀ k (hk : k < 8), u64b (c + d) k = (#[r0, r1, r2, r3, r4, r5, r6, r7])[k]'hk := by
      intro k hk; rw [← hadd2]; exact u64b_u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7 k hk
    have hbx : ∀ k (hk : k < 8), u64b (b ^^^ (c + d)) k = u64b b k ^^^ (#[r0, r1, r2, r3, r4, r5, r6, r7])[k]'hk := by
      intro k hk
      rw [← u64_xor_bytes b (c + d), u64b_u64OfBytes _ _ _ _ _ _ _ _ k hk]
      interval_cases k <;> simp [hrb]
    rw [← u64_rotr24_bytes (b ^^^ (c + d)), u64v_ofBytes]
    simp [hbx]
  refine ⟨?_, rfl⟩
  rw [hrot, ← hresLoNat, ← hresHiNat, hadd2]
  rfl

private theorem eval_b2p_add2_rotr63 {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimWorld world) {c d b : UInt64} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::b2p_add2_rotr63" [wordPV c, u64v d, u64v b] h r h') :
    r = .tuple [wordPV (c + d), u64v (Cryptix.CertiBlake2b.rotR64 (b ^^^ (c + d)) 63)] ∧
    h' = h := by
  have hfn := hasFn_of_mem w "BytesPrim::b2p_add2_rotr63" ["c", "d", "b"]
    (toFieldExpr b2pAdd2XorRotr63Body) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [b2pAdd2XorRotr63Body, toFieldExpr, letE, seqE, callE, addE, subE, mulE, divE, litE, vE,
    constrainEqE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨_, _, evSLo, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨_, _, _, evC0, evDLo, opA1⟩ := evalExpr_binary_inv evSLo
  obtain ⟨rfl, rfl⟩ := eval_idx_var find?_head rfl evC0
  obtain ⟨_, _, evDV, calDLo⟩ := evalExpr_call1_inv evDLo
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evDV
  obtain ⟨rfl, rfl⟩ := w.blake2b.lo32 calDLo
  obtain rfl := binop_add opA1
  obtain ⟨_, _, evRLo, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨_, evHLo⟩ := evalExpr_hint_inv evRLo
  obtain ⟨_, rfl⟩ := eval_var_symm find?_head evHLo
  obtain ⟨r0, k3⟩ := eval_b2p_xorSplit7Step fc w (by decide) (by solve_find) find?_head k2
  obtain ⟨r1, k4⟩ := eval_b2p_xorSplit7Step fc w (by decide) (by solve_find) (by solve_find) k3
  obtain ⟨r2, k5⟩ := eval_b2p_xorSplit7Step fc w (by decide) (by solve_find) (by solve_find) k4
  obtain ⟨r3, k6⟩ := eval_b2p_xorSplit7Step fc w (by decide) (by solve_find) (by solve_find) k5
  obtain ⟨_, _, evResLo, k7⟩ := evalExpr_let_bind_inv k6
  obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w (by solve_find) (by solve_find) (by solve_find) (by solve_find) evResLo
  obtain ⟨hlo_poly, k8⟩ := eval_b2p_carry2 fc k7 (by solve_find) find?_head
  obtain ⟨_, _, evSHi, k9⟩ := evalExpr_let_bind_inv k8
  obtain ⟨_, _, _, evCD1, evCLoV, opH2⟩ := evalExpr_binary_inv evSHi
  obtain ⟨_, _, _, evC1, evDHi, opH1⟩ := evalExpr_binary_inv evCD1
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl evC1
  obtain ⟨_, _, evDV2, calDHi⟩ := evalExpr_call1_inv evDHi
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evDV2
  obtain ⟨rfl, rfl⟩ := w.blake2b.hi32 calDHi
  obtain rfl := binop_add opH1
  obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head evCLoV
  obtain rfl := binop_add opH2
  obtain ⟨_, _, evRHi, k10⟩ := evalExpr_let_bind_inv k9
  obtain ⟨_, evHHi⟩ := evalExpr_hint_inv evRHi
  obtain ⟨_, rfl⟩ := eval_var_symm find?_head evHHi
  obtain ⟨r4, k11⟩ := eval_b2p_xorSplit7Step fc w (by decide) (by solve_find) find?_head k10
  obtain ⟨r5, k12⟩ := eval_b2p_xorSplit7Step fc w (by decide) (by solve_find) (by solve_find) k11
  obtain ⟨r6, k13⟩ := eval_b2p_xorSplit7Step fc w (by decide) (by solve_find) (by solve_find) k12
  obtain ⟨r7, k14⟩ := eval_b2p_xorSplit7Step fc w (by decide) (by solve_find) (by solve_find) k13
  obtain ⟨_, _, evResHi, k15⟩ := evalExpr_let_bind_inv k14
  obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w (by solve_find) (by solve_find) (by solve_find) (by solve_find) evResHi
  obtain ⟨hhi_poly, k16⟩ := eval_b2p_carry2 fc k15 (by solve_find) find?_head
  let resW : UInt64 := u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7
  have hresLoNat : resW.toUInt32.toNat =
      r0.toNat + 256 * r1.toNat + 65536 * r2.toNat + 16777216 * r3.toNat := by
    rw [u64_lo32_toNat, u64b_u64OfBytes _ _ _ _ _ _ _ _ 0 (by decide),
      u64b_u64OfBytes _ _ _ _ _ _ _ _ 1 (by decide),
      u64b_u64OfBytes _ _ _ _ _ _ _ _ 2 (by decide),
      u64b_u64OfBytes _ _ _ _ _ _ _ _ 3 (by decide)]; rfl
  have hresHiNat : (resW >>> 32).toUInt32.toNat =
      r4.toNat + 256 * r5.toNat + 65536 * r6.toNat + 16777216 * r7.toNat := by
    rw [u64_hi32_toNat, u64b_u64OfBytes _ _ _ _ _ _ _ _ 4 (by decide),
      u64b_u64OfBytes _ _ _ _ _ _ _ _ 5 (by decide),
      u64b_u64OfBytes _ _ _ _ _ _ _ _ 6 (by decide),
      u64b_u64OfBytes _ _ _ _ _ _ _ _ 7 (by decide)]; rfl
  have hadd2 : resW = c + d :=
    u64_add2_sound (fieldCompatible_to_u32 fc) c d resW _ _
      (by rw [hresLoNat]) hlo_poly (by rw [hresHiNat]) hhi_poly
  obtain ⟨vRot, _, evRot, k17⟩ := evalExpr_let_bind_inv k16
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    j0, j1, j2, j3, j4, j5, j6, j7, rfl⟩ := evalExpr_array8_inv evRot
  have hJ : ∀ {locals : Environment F Nat} {n0 n1 : String} {prev curr : UInt8}
      {hb he : Heap F} {res : SourceValue F},
      locals.find? (·.1 == n0) = some (n0, .tuple [.field ((prev.toNat / 128 : Nat) : F),
        .field (((prev.toNat % 128) * 2 : Nat) : F)]) →
      locals.find? (·.1 == n1) = some (n1, .tuple [.field ((curr.toNat / 128 : Nat) : F),
        .field (((curr.toNat % 128) * 2 : Nat) : F)]) →
      EvalExpr world [] locals (.call "UInt8::join7" (some []) [.var n0, .var n1]) hb res he →
      res = bv (join7b prev curr) ∧ he = hb := by
    intro locals n0 n1 prev curr hb he res hf0 hf1 dj
    obtain ⟨_, _, _, _, da, db, calJ⟩ := evalExpr_call2_inv dj
    obtain ⟨rfl, rfl⟩ := eval_var_symm hf0 da
    obtain ⟨rfl, rfl⟩ := eval_var_symm hf1 db
    obtain ⟨rfl, rfl⟩ := eval_u8_join7 w.b3lib calJ
    exact ⟨by simp [bv, join7b_toNat], rfl⟩
  obtain ⟨rfl, rfl⟩ := hJ (by solve_find) (by solve_find) j0
  obtain ⟨rfl, rfl⟩ := hJ (by solve_find) (by solve_find) j1
  obtain ⟨rfl, rfl⟩ := hJ (by solve_find) (by solve_find) j2
  obtain ⟨rfl, rfl⟩ := hJ (by solve_find) (by solve_find) j3
  obtain ⟨rfl, rfl⟩ := hJ (by solve_find) (by solve_find) j4
  obtain ⟨rfl, rfl⟩ := hJ (by solve_find) (by solve_find) j5
  obtain ⟨rfl, rfl⟩ := hJ (by solve_find) (by solve_find) j6
  obtain ⟨rfl, rfl⟩ := hJ (by solve_find) (by solve_find) j7
  obtain ⟨_, _, _, ev1, ev2, rfl⟩ := evalExpr_tuple2_inv k17
  obtain ⟨_, _, _, evRL, evRH, rfl⟩ := evalExpr_array2_inv ev1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evRL
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evRH
  obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head ev2
  have hrot : (.tuple
      [ bv (join7b (u64b b 7 ^^^ r7) (u64b b 0 ^^^ r0))
      , bv (join7b (u64b b 0 ^^^ r0) (u64b b 1 ^^^ r1))
      , bv (join7b (u64b b 1 ^^^ r1) (u64b b 2 ^^^ r2))
      , bv (join7b (u64b b 2 ^^^ r2) (u64b b 3 ^^^ r3))
      , bv (join7b (u64b b 3 ^^^ r3) (u64b b 4 ^^^ r4))
      , bv (join7b (u64b b 4 ^^^ r4) (u64b b 5 ^^^ r5))
      , bv (join7b (u64b b 5 ^^^ r5) (u64b b 6 ^^^ r6))
      , bv (join7b (u64b b 6 ^^^ r6) (u64b b 7 ^^^ r7)) ] : SourceValue F) =
      u64v (Cryptix.CertiBlake2b.rotR64 (b ^^^ (c + d)) 63) := by
    have hrb : ∀ k (hk : k < 8), u64b (c + d) k = (#[r0, r1, r2, r3, r4, r5, r6, r7])[k]'hk := by
      intro k hk; rw [← hadd2]; exact u64b_u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7 k hk
    have hbx : ∀ k (hk : k < 8), u64b (b ^^^ (c + d)) k = u64b b k ^^^ (#[r0, r1, r2, r3, r4, r5, r6, r7])[k]'hk := by
      intro k hk
      rw [← u64_xor_bytes b (c + d), u64b_u64OfBytes _ _ _ _ _ _ _ _ k hk]
      interval_cases k <;> simp [hrb]
    rw [← u64_rotr63_bytes (b ^^^ (c + d)), u64v_ofBytes]
    simp [hbx]
  refine ⟨?_, rfl⟩
  rw [hrot, ← hresLoNat, ← hresHiNat, hadd2]
  rfl

private theorem eval_b2p_g_fn {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimWorld world) {a b c d x y : UInt64} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::b2p_g_fn"
      [wordPV a, u64v b, wordPV c, u64v d, wordPV x, wordPV y] h r h') :
    let m := Cryptix.CertiBlake2b.mix a b c d x y
    r = .tuple [wordPV m.1, u64v m.2.1, wordPV m.2.2.1, u64v m.2.2.2] ∧ h' = h := by
  have hfn := hasFn_of_mem w "BytesPrim::b2p_g_fn" ["a", "b", "c", "d", "x", "y"]
    (toFieldExpr (b2pGFnBody "BytesPrim::")) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [b2pGFnBody, toFieldExpr, callE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨_, _, _, ev1, k1⟩ := evalExpr_let_tuple2_inv body
  obtain ⟨_, _, _, _, _, _, _, _, e1a, e1b, e1x, e1d, cal1⟩ := evalExpr_call4_inv ev1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e1a
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e1b
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e1x
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e1d
  obtain ⟨h1, rfl⟩ := eval_b2p_add3_rotr32 fc w cal1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h1
  rcases h1 with ⟨rfl, rfl⟩
  obtain ⟨_, _, _, ev2, k2⟩ := evalExpr_let_tuple2_inv k1
  obtain ⟨_, _, _, _, _, _, e2c, e2d, e2b, cal2⟩ := evalExpr_call3_inv ev2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e2c
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e2d
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e2b
  obtain ⟨h2, rfl⟩ := eval_b2p_add2_rotr24 fc w cal2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h2
  rcases h2 with ⟨rfl, rfl⟩
  obtain ⟨_, _, _, ev3, k3⟩ := evalExpr_let_tuple2_inv k2
  obtain ⟨_, _, _, _, _, _, _, _, e3a, e3b, e3y, e3d, cal3⟩ := evalExpr_call4_inv ev3
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e3a
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e3b
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e3y
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e3d
  obtain ⟨h3, rfl⟩ := eval_b2p_add3_rotr16 fc w cal3
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h3
  rcases h3 with ⟨rfl, rfl⟩
  obtain ⟨_, _, _, ev4, k4⟩ := evalExpr_let_tuple2_inv k3
  obtain ⟨_, _, _, _, _, _, e4c, e4d, e4b, cal4⟩ := evalExpr_call3_inv ev4
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e4c
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e4d
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e4b
  obtain ⟨h4, rfl⟩ := eval_b2p_add2_rotr63 fc w cal4
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h4
  rcases h4 with ⟨rfl, rfl⟩
  obtain ⟨_, _, _, _, _, _, _, ea, eb, ec, ed, rfl⟩ := evalExpr_tuple4_inv k4
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ea
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) eb
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ed
  exact ⟨rfl, rfl⟩

private theorem eval_b2p_round {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimWorld world) {s : Cryptix.CertiBlake2b.State} {m : Cryptix.CertiBlake2b.Block}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::b2p_round"
      [ .tuple [wordPV s.v0, wordPV s.v1, wordPV s.v2, wordPV s.v3]
      , .tuple [u64v s.v4, u64v s.v5, u64v s.v6, u64v s.v7]
      , .tuple [wordPV s.v8, wordPV s.v9, wordPV s.v10, wordPV s.v11]
      , .tuple [u64v s.v12, u64v s.v13, u64v s.v14, u64v s.v15]
      , block128PV m ] h r h') :
    r = state4PV (Cryptix.CertiBlake2b.roundDiag (Cryptix.CertiBlake2b.roundCol s m) m) ∧
    h' = h := by
  have hfn := hasFn_of_mem w "BytesPrim::b2p_round" ["va", "vb", "vc", "vd", "m"]
    (toFieldExpr (b2pRoundBody "BytesPrim::")) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [b2pRoundBody, toFieldExpr, callE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  have hCol : ∀ {locals : Environment F Nat} {n0 n1 n2 n3 : String}
      {i j0 j1 : Nat} {a b c d x y : UInt64} {bNext : Aiur.Generic.Expr F}
      {hb he : Heap F} {res : SourceValue F},
      locals.find? (·.1 == "va") = some ("va", .tuple [wordPV s.v0, wordPV s.v1, wordPV s.v2, wordPV s.v3]) →
      locals.find? (·.1 == "vb") = some ("vb", .tuple [u64v s.v4, u64v s.v5, u64v s.v6, u64v s.v7]) →
      locals.find? (·.1 == "vc") = some ("vc", .tuple [wordPV s.v8, wordPV s.v9, wordPV s.v10, wordPV s.v11]) →
      locals.find? (·.1 == "vd") = some ("vd", .tuple [u64v s.v12, u64v s.v13, u64v s.v14, u64v s.v15]) →
      locals.find? (·.1 == "m") = some ("m", block128PV m) →
      ([wordPV s.v0, wordPV s.v1, wordPV s.v2, wordPV s.v3] : List (SourceValue F))[i]? = some (wordPV a) →
      ([u64v s.v4, u64v s.v5, u64v s.v6, u64v s.v7] : List (SourceValue F))[i]? = some (u64v b) →
      ([wordPV s.v8, wordPV s.v9, wordPV s.v10, wordPV s.v11] : List (SourceValue F))[i]? = some (wordPV c) →
      ([u64v s.v12, u64v s.v13, u64v s.v14, u64v s.v15] : List (SourceValue F))[i]? = some (u64v d) →
      ([wordPV m.m0, wordPV m.m1, wordPV m.m2, wordPV m.m3,
        wordPV m.m4, wordPV m.m5, wordPV m.m6, wordPV m.m7,
        wordPV m.m8, wordPV m.m9, wordPV m.m10, wordPV m.m11,
        wordPV m.m12, wordPV m.m13, wordPV m.m14, wordPV m.m15] : List (SourceValue F))[j0]? = some (wordPV x) →
      ([wordPV m.m0, wordPV m.m1, wordPV m.m2, wordPV m.m3,
        wordPV m.m4, wordPV m.m5, wordPV m.m6, wordPV m.m7,
        wordPV m.m8, wordPV m.m9, wordPV m.m10, wordPV m.m11,
        wordPV m.m12, wordPV m.m13, wordPV m.m14, wordPV m.m15] : List (SourceValue F))[j1]? = some (wordPV y) →
      EvalExpr world [] locals
        (.letValue (.tuple [.bind n0, .bind n1, .bind n2, .bind n3])
          (.call "BytesPrim::b2p_g_fn" (some [])
            [.index (.var "va") i, .index (.var "vb") i, .index (.var "vc") i, .index (.var "vd") i,
             .index (.var "m") j0, .index (.var "m") j1]) bNext) hb res he →
      let g := Cryptix.CertiBlake2b.mix a b c d x y
      EvalExpr world []
        ((n0, wordPV g.1) :: (n1, u64v g.2.1) :: (n2, wordPV g.2.2.1) :: (n3, u64v g.2.2.2) :: locals)
        bNext hb res he := by
    intro locals n0 n1 n2 n3 i j0 j1 a b c d x y bNext hb he res hva hvb hvc hvd hm ga gb gc gd gx gy de
    obtain ⟨_, _, _, _, _, evC, evB⟩ := evalExpr_let_tuple4_inv de
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ea, eb, ec, ed, ex, ey, cal⟩ := evalExpr_call6_inv evC
    obtain ⟨rfl, rfl⟩ := eval_idx_var hva ga ea
    obtain ⟨rfl, rfl⟩ := eval_idx_var hvb gb eb
    obtain ⟨rfl, rfl⟩ := eval_idx_var hvc gc ec
    obtain ⟨rfl, rfl⟩ := eval_idx_var hvd gd ed
    obtain ⟨rfl, rfl⟩ := eval_idx_var hm gx ex
    obtain ⟨rfl, rfl⟩ := eval_idx_var hm gy ey
    obtain ⟨hg, rfl⟩ := eval_b2p_g_fn fc w cal
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hg
    rcases hg with ⟨rfl, rfl, rfl, rfl⟩
    exact evB
  have hDiag : ∀ {locals : Environment F Nat} {n0 n1 n2 n3 : String}
      {j0 j1 : Nat} {a b c d x y : UInt64} {bNext : Aiur.Generic.Expr F}
      {hb he : Heap F} {res : SourceValue F},
      locals.find? (·.1 == n0) = some (n0, wordPV a) →
      locals.find? (·.1 == n1) = some (n1, u64v b) →
      locals.find? (·.1 == n2) = some (n2, wordPV c) →
      locals.find? (·.1 == n3) = some (n3, u64v d) →
      locals.find? (·.1 == "m") = some ("m", block128PV m) →
      ([wordPV m.m0, wordPV m.m1, wordPV m.m2, wordPV m.m3,
        wordPV m.m4, wordPV m.m5, wordPV m.m6, wordPV m.m7,
        wordPV m.m8, wordPV m.m9, wordPV m.m10, wordPV m.m11,
        wordPV m.m12, wordPV m.m13, wordPV m.m14, wordPV m.m15] : List (SourceValue F))[j0]? = some (wordPV x) →
      ([wordPV m.m0, wordPV m.m1, wordPV m.m2, wordPV m.m3,
        wordPV m.m4, wordPV m.m5, wordPV m.m6, wordPV m.m7,
        wordPV m.m8, wordPV m.m9, wordPV m.m10, wordPV m.m11,
        wordPV m.m12, wordPV m.m13, wordPV m.m14, wordPV m.m15] : List (SourceValue F))[j1]? = some (wordPV y) →
      EvalExpr world [] locals
        (.letValue (.tuple [.bind n0, .bind n1, .bind n2, .bind n3])
          (.call "BytesPrim::b2p_g_fn" (some [])
            [.var n0, .var n1, .var n2, .var n3, .index (.var "m") j0, .index (.var "m") j1])
          bNext) hb res he →
      let g := Cryptix.CertiBlake2b.mix a b c d x y
      EvalExpr world []
        ((n0, wordPV g.1) :: (n1, u64v g.2.1) :: (n2, wordPV g.2.2.1) :: (n3, u64v g.2.2.2) :: locals)
        bNext hb res he := by
    intro locals n0 n1 n2 n3 j0 j1 a b c d x y bNext hb he res h0 h1 h2 h3 hm gx gy de
    obtain ⟨_, _, _, _, _, evC, evB⟩ := evalExpr_let_tuple4_inv de
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ea, eb, ec, ed, ex, ey, cal⟩ := evalExpr_call6_inv evC
    obtain ⟨rfl, rfl⟩ := eval_var_symm h0 ea
    obtain ⟨rfl, rfl⟩ := eval_var_symm h1 eb
    obtain ⟨rfl, rfl⟩ := eval_var_symm h2 ec
    obtain ⟨rfl, rfl⟩ := eval_var_symm h3 ed
    obtain ⟨rfl, rfl⟩ := eval_idx_var hm gx ex
    obtain ⟨rfl, rfl⟩ := eval_idx_var hm gy ey
    obtain ⟨hg, rfl⟩ := eval_b2p_g_fn fc w cal
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hg
    rcases hg with ⟨rfl, rfl, rfl, rfl⟩
    exact evB
  have k1 := hCol (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl rfl rfl rfl rfl body
  have k2 := hCol (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl rfl rfl rfl rfl k1
  have k3 := hCol (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl rfl rfl rfl rfl k2
  have k4 := hCol (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl rfl rfl rfl rfl k3
  have k5 := hDiag (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl k4
  have k6 := hDiag (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl k5
  have k7 := hDiag (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl k6
  have k8 := hDiag (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl k7
  obtain ⟨_, _, _, _, _, _, _, eA, eB, eC, eD, rfl⟩ := evalExpr_tuple4_inv k8
  obtain ⟨_, _, _, _, _, _, _, ea0, ea1, ea2, ea3, rfl⟩ := evalExpr_array4_inv eA
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ea0
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ea1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ea2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ea3
  obtain ⟨_, _, _, _, _, _, _, eb0, eb1, eb2, eb3, rfl⟩ := evalExpr_array4_inv eB
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) eb0
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) eb1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) eb2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) eb3
  obtain ⟨_, _, _, _, _, _, _, ec0, ec1, ec2, ec3, rfl⟩ := evalExpr_array4_inv eC
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec0
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec3
  obtain ⟨_, _, _, _, _, _, _, ed0, ed1, ed2, ed3, rfl⟩ := evalExpr_array4_inv eD
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ed0
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ed1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ed2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ed3
  exact ⟨rfl, rfl⟩

private theorem eval_blake2b_round3 {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimWorld world) {s : Cryptix.CertiBlake2b.State}
    {m0 m1 m2 : Cryptix.CertiBlake2b.Block} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::blake2b_round3"
      [ .tuple [wordPV s.v0, wordPV s.v1, wordPV s.v2, wordPV s.v3]
      , .tuple [u64v s.v4, u64v s.v5, u64v s.v6, u64v s.v7]
      , .tuple [wordPV s.v8, wordPV s.v9, wordPV s.v10, wordPV s.v11]
      , .tuple [u64v s.v12, u64v s.v13, u64v s.v14, u64v s.v15]
      , block128PV m0, block128PV m1, block128PV m2 ] h r h') :
    let s1 := Cryptix.CertiBlake2b.roundDiag (Cryptix.CertiBlake2b.roundCol s m0) m0
    let s2 := Cryptix.CertiBlake2b.roundDiag (Cryptix.CertiBlake2b.roundCol s1 m1) m1
    let s3 := Cryptix.CertiBlake2b.roundDiag (Cryptix.CertiBlake2b.roundCol s2 m2) m2
    r = state4PV s3 ∧ h' = h := by
  have hfn := hasFn_of_mem w "BytesPrim::blake2b_round3"
    ["va", "vb", "vc", "vd", "m0", "m1", "m2"]
    (toFieldExpr (blake2bRound3Body "BytesPrim::")) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [blake2bRound3Body, toFieldExpr, callE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨_, _, _, _, _, ev1, k1⟩ := evalExpr_let_tuple4_inv body
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ea1, eb1, ec1, ed1, em0, cal1⟩ := evalExpr_call5_inv ev1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ea1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) eb1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ed1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) em0
  obtain ⟨hs1, rfl⟩ := eval_b2p_round fc w cal1
  simp only [state4PV, Value.tuple.injEq, List.cons.injEq, and_true] at hs1
  rcases hs1 with ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨_, _, _, _, _, ev2, k2⟩ := evalExpr_let_tuple4_inv k1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ea2, eb2, ec2, ed2, em1, cal2⟩ := evalExpr_call5_inv ev2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ea2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) eb2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ed2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) em1
  obtain ⟨hs2, rfl⟩ := eval_b2p_round fc w cal2
  simp only [state4PV, Value.tuple.injEq, List.cons.injEq, and_true] at hs2
  rcases hs2 with ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ea3, eb3, ec3, ed3, em2, cal3⟩ := evalExpr_call5_inv k2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ea3
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) eb3
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec3
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ed3
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) em2
  exact eval_b2p_round fc w cal3

private theorem u32_bytes_unique {F : Type} [Field F] (fc : FieldCompatible F)
    {b0 b1 b2 b3 : UInt8} {u : UInt32}
    (heq : ((b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat : Nat) : F) =
      (u.toNat : F)) :
    b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat = u.toNat := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have hu := u.toNat_lt
  exact (fieldCompatible_to_u32 fc)
    (show b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat < 3 * U32.base by unfold U32.base; omega)
    (show u.toNat < 3 * U32.base by unfold U32.base; omega) heq

private theorem u64_of_lo_hi_bytes {a : UInt64} {r0 r1 r2 r3 r4 r5 r6 r7 : UInt8}
    (hlo : r0.toNat + 256 * r1.toNat + 65536 * r2.toNat + 16777216 * r3.toNat = a.toUInt32.toNat)
    (hhi : r4.toNat + 256 * r5.toNat + 65536 * r6.toNat + 16777216 * r7.toNat = (a >>> 32).toUInt32.toNat) :
    u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7 = a := by
  apply UInt64.toNat_inj.mp
  rw [u64OfBytes_toNat, u64_lo_hi_decomp a, ← hlo, ← hhi]
  omega

private theorem eval_b2p_xor_wordp_u64 {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimWorld world) {hv a c : UInt64} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::b2p_xor_wordp_u64" [u64v hv, wordPV a, wordPV c] h r h') :
    r = u64v ((hv ^^^ a) ^^^ c) ∧ h' = h := by
  have hfn := hasFn_of_mem w "BytesPrim::b2p_xor_wordp_u64" ["h", "a", "c"]
    (toFieldExpr b2pXorWordPU64Body) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [b2pXorWordPU64Body, toFieldExpr, letE, seqE, callE, vE, constrainEqE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  -- alo
  obtain ⟨_, _, evALo, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨_, evHALo⟩ := evalExpr_hint_inv evALo
  obtain ⟨_, rfl⟩ := eval_idx_var (by solve_find) rfl evHALo
  obtain ⟨r0, k2⟩ := eval_b2p_xorStep fc w (by decide) (by solve_find) find?_head k1
  obtain ⟨r1, k3⟩ := eval_b2p_xorStep fc w (by decide) (by solve_find) (by solve_find) k2
  obtain ⟨r2, k4⟩ := eval_b2p_xorStep fc w (by decide) (by solve_find) (by solve_find) k3
  obtain ⟨r3, k5⟩ := eval_b2p_xorStep fc w (by decide) (by solve_find) (by solve_find) k4
  obtain ⟨_, _, dass1, k6⟩ := evalExpr_let_wildcard_inv k5
  obtain ⟨_, _, _, dp1, da0, heq1, _⟩ := evalExpr_assertEq_inv dass1
  obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w (by solve_find) (by solve_find) (by solve_find) (by solve_find) dp1
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl da0
  have haLo := u32_bytes_unique fc (Value.field.inj heq1)
  -- ahi
  obtain ⟨_, _, evAHi, k7⟩ := evalExpr_let_bind_inv k6
  obtain ⟨_, evHAHi⟩ := evalExpr_hint_inv evAHi
  obtain ⟨_, rfl⟩ := eval_idx_var (by solve_find) rfl evHAHi
  obtain ⟨r4, k8⟩ := eval_b2p_xorStep fc w (by decide) (by solve_find) find?_head k7
  obtain ⟨r5, k9⟩ := eval_b2p_xorStep fc w (by decide) (by solve_find) (by solve_find) k8
  obtain ⟨r6, k10⟩ := eval_b2p_xorStep fc w (by decide) (by solve_find) (by solve_find) k9
  obtain ⟨r7, k11⟩ := eval_b2p_xorStep fc w (by decide) (by solve_find) (by solve_find) k10
  obtain ⟨_, _, dass2, k12⟩ := evalExpr_let_wildcard_inv k11
  obtain ⟨_, _, _, dp2, da1, heq2, _⟩ := evalExpr_assertEq_inv dass2
  obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w (by solve_find) (by solve_find) (by solve_find) (by solve_find) dp2
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl da1
  have haHi := u32_bytes_unique fc (Value.field.inj heq2)
  have haEq : u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7 = a := u64_of_lo_hi_bytes haLo haHi
  -- clo
  obtain ⟨_, _, evCLo, k13⟩ := evalExpr_let_bind_inv k12
  obtain ⟨_, evHCLo⟩ := evalExpr_hint_inv evCLo
  obtain ⟨_, rfl⟩ := eval_idx_var (by solve_find) rfl evHCLo
  obtain ⟨s0, k14⟩ := eval_b2p_xorStepVar fc w (by solve_find) find?_head k13
  obtain ⟨s1, k15⟩ := eval_b2p_xorStepVar fc w (by solve_find) (by solve_find) k14
  obtain ⟨s2, k16⟩ := eval_b2p_xorStepVar fc w (by solve_find) (by solve_find) k15
  obtain ⟨s3, k17⟩ := eval_b2p_xorStepVar fc w (by solve_find) (by solve_find) k16
  obtain ⟨_, _, dass3, k18⟩ := evalExpr_let_wildcard_inv k17
  obtain ⟨_, _, _, dp3, dc0, heq3, _⟩ := evalExpr_assertEq_inv dass3
  obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w (by solve_find) (by solve_find) (by solve_find) (by solve_find) dp3
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl dc0
  have hcLo := u32_bytes_unique fc (Value.field.inj heq3)
  -- chi
  obtain ⟨_, _, evCHi, k19⟩ := evalExpr_let_bind_inv k18
  obtain ⟨_, evHCHi⟩ := evalExpr_hint_inv evCHi
  obtain ⟨_, rfl⟩ := eval_idx_var (by solve_find) rfl evHCHi
  obtain ⟨s4, k20⟩ := eval_b2p_xorStepVar fc w (by solve_find) find?_head k19
  obtain ⟨s5, k21⟩ := eval_b2p_xorStepVar fc w (by solve_find) (by solve_find) k20
  obtain ⟨s6, k22⟩ := eval_b2p_xorStepVar fc w (by solve_find) (by solve_find) k21
  obtain ⟨s7, k23⟩ := eval_b2p_xorStepVar fc w (by solve_find) (by solve_find) k22
  obtain ⟨_, _, dass4, k24⟩ := evalExpr_let_wildcard_inv k23
  obtain ⟨_, _, _, dp4, dc1, heq4, _⟩ := evalExpr_assertEq_inv dass4
  obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w (by solve_find) (by solve_find) (by solve_find) (by solve_find) dp4
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl dc1
  have hcHi := u32_bytes_unique fc (Value.field.inj heq4)
  have hcEq : u64OfBytes s0 s1 s2 s3 s4 s5 s6 s7 = c := u64_of_lo_hi_bytes hcLo hcHi
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    d0, d1, d2, d3, d4, d5, d6, d7, rfl⟩ := evalExpr_array8_inv k24
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d0
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d3
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d4
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d5
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d6
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d7
  have hrb : ∀ k (hk : k < 8), u64b a k = (#[r0, r1, r2, r3, r4, r5, r6, r7])[k]'hk := by
    intro k hk; rw [← haEq]; exact u64b_u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7 k hk
  have hsb : ∀ k (hk : k < 8), u64b c k = (#[s0, s1, s2, s3, s4, s5, s6, s7])[k]'hk := by
    intro k hk; rw [← hcEq]; exact u64b_u64OfBytes s0 s1 s2 s3 s4 s5 s6 s7 k hk
  have hha : ∀ k (hk : k < 8), u64b (hv ^^^ a) k = u64b hv k ^^^ (#[r0, r1, r2, r3, r4, r5, r6, r7])[k]'hk := by
    intro k hk
    rw [← u64_xor_bytes hv a, u64b_u64OfBytes _ _ _ _ _ _ _ _ k hk]
    interval_cases k <;> simp [hrb]
  refine ⟨?_, rfl⟩
  rw [← u64_xor_bytes (hv ^^^ a) c, u64v_ofBytes]
  simp [hha, hsb]

private theorem eval_b2p_permM {world : World F} {locals : Environment F Nat}
    {m : Cryptix.CertiBlake2b.Block} {i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 : Nat}
    {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64}
    {h h' : Heap F} {r : SourceValue F}
    (hm : locals.find? (·.1 == "m") = some ("m", block128PV m))
    (g0 : ([wordPV m.m0, wordPV m.m1, wordPV m.m2, wordPV m.m3, wordPV m.m4, wordPV m.m5, wordPV m.m6, wordPV m.m7,
            wordPV m.m8, wordPV m.m9, wordPV m.m10, wordPV m.m11, wordPV m.m12, wordPV m.m13, wordPV m.m14, wordPV m.m15] : List (SourceValue F))[i0]? = some (wordPV w0))
    (g1 : ([wordPV m.m0, wordPV m.m1, wordPV m.m2, wordPV m.m3, wordPV m.m4, wordPV m.m5, wordPV m.m6, wordPV m.m7,
            wordPV m.m8, wordPV m.m9, wordPV m.m10, wordPV m.m11, wordPV m.m12, wordPV m.m13, wordPV m.m14, wordPV m.m15] : List (SourceValue F))[i1]? = some (wordPV w1))
    (g2 : ([wordPV m.m0, wordPV m.m1, wordPV m.m2, wordPV m.m3, wordPV m.m4, wordPV m.m5, wordPV m.m6, wordPV m.m7,
            wordPV m.m8, wordPV m.m9, wordPV m.m10, wordPV m.m11, wordPV m.m12, wordPV m.m13, wordPV m.m14, wordPV m.m15] : List (SourceValue F))[i2]? = some (wordPV w2))
    (g3 : ([wordPV m.m0, wordPV m.m1, wordPV m.m2, wordPV m.m3, wordPV m.m4, wordPV m.m5, wordPV m.m6, wordPV m.m7,
            wordPV m.m8, wordPV m.m9, wordPV m.m10, wordPV m.m11, wordPV m.m12, wordPV m.m13, wordPV m.m14, wordPV m.m15] : List (SourceValue F))[i3]? = some (wordPV w3))
    (g4 : ([wordPV m.m0, wordPV m.m1, wordPV m.m2, wordPV m.m3, wordPV m.m4, wordPV m.m5, wordPV m.m6, wordPV m.m7,
            wordPV m.m8, wordPV m.m9, wordPV m.m10, wordPV m.m11, wordPV m.m12, wordPV m.m13, wordPV m.m14, wordPV m.m15] : List (SourceValue F))[i4]? = some (wordPV w4))
    (g5 : ([wordPV m.m0, wordPV m.m1, wordPV m.m2, wordPV m.m3, wordPV m.m4, wordPV m.m5, wordPV m.m6, wordPV m.m7,
            wordPV m.m8, wordPV m.m9, wordPV m.m10, wordPV m.m11, wordPV m.m12, wordPV m.m13, wordPV m.m14, wordPV m.m15] : List (SourceValue F))[i5]? = some (wordPV w5))
    (g6 : ([wordPV m.m0, wordPV m.m1, wordPV m.m2, wordPV m.m3, wordPV m.m4, wordPV m.m5, wordPV m.m6, wordPV m.m7,
            wordPV m.m8, wordPV m.m9, wordPV m.m10, wordPV m.m11, wordPV m.m12, wordPV m.m13, wordPV m.m14, wordPV m.m15] : List (SourceValue F))[i6]? = some (wordPV w6))
    (g7 : ([wordPV m.m0, wordPV m.m1, wordPV m.m2, wordPV m.m3, wordPV m.m4, wordPV m.m5, wordPV m.m6, wordPV m.m7,
            wordPV m.m8, wordPV m.m9, wordPV m.m10, wordPV m.m11, wordPV m.m12, wordPV m.m13, wordPV m.m14, wordPV m.m15] : List (SourceValue F))[i7]? = some (wordPV w7))
    (g8 : ([wordPV m.m0, wordPV m.m1, wordPV m.m2, wordPV m.m3, wordPV m.m4, wordPV m.m5, wordPV m.m6, wordPV m.m7,
            wordPV m.m8, wordPV m.m9, wordPV m.m10, wordPV m.m11, wordPV m.m12, wordPV m.m13, wordPV m.m14, wordPV m.m15] : List (SourceValue F))[i8]? = some (wordPV w8))
    (g9 : ([wordPV m.m0, wordPV m.m1, wordPV m.m2, wordPV m.m3, wordPV m.m4, wordPV m.m5, wordPV m.m6, wordPV m.m7,
            wordPV m.m8, wordPV m.m9, wordPV m.m10, wordPV m.m11, wordPV m.m12, wordPV m.m13, wordPV m.m14, wordPV m.m15] : List (SourceValue F))[i9]? = some (wordPV w9))
    (g10 : ([wordPV m.m0, wordPV m.m1, wordPV m.m2, wordPV m.m3, wordPV m.m4, wordPV m.m5, wordPV m.m6, wordPV m.m7,
            wordPV m.m8, wordPV m.m9, wordPV m.m10, wordPV m.m11, wordPV m.m12, wordPV m.m13, wordPV m.m14, wordPV m.m15] : List (SourceValue F))[i10]? = some (wordPV w10))
    (g11 : ([wordPV m.m0, wordPV m.m1, wordPV m.m2, wordPV m.m3, wordPV m.m4, wordPV m.m5, wordPV m.m6, wordPV m.m7,
            wordPV m.m8, wordPV m.m9, wordPV m.m10, wordPV m.m11, wordPV m.m12, wordPV m.m13, wordPV m.m14, wordPV m.m15] : List (SourceValue F))[i11]? = some (wordPV w11))
    (g12 : ([wordPV m.m0, wordPV m.m1, wordPV m.m2, wordPV m.m3, wordPV m.m4, wordPV m.m5, wordPV m.m6, wordPV m.m7,
            wordPV m.m8, wordPV m.m9, wordPV m.m10, wordPV m.m11, wordPV m.m12, wordPV m.m13, wordPV m.m14, wordPV m.m15] : List (SourceValue F))[i12]? = some (wordPV w12))
    (g13 : ([wordPV m.m0, wordPV m.m1, wordPV m.m2, wordPV m.m3, wordPV m.m4, wordPV m.m5, wordPV m.m6, wordPV m.m7,
            wordPV m.m8, wordPV m.m9, wordPV m.m10, wordPV m.m11, wordPV m.m12, wordPV m.m13, wordPV m.m14, wordPV m.m15] : List (SourceValue F))[i13]? = some (wordPV w13))
    (g14 : ([wordPV m.m0, wordPV m.m1, wordPV m.m2, wordPV m.m3, wordPV m.m4, wordPV m.m5, wordPV m.m6, wordPV m.m7,
            wordPV m.m8, wordPV m.m9, wordPV m.m10, wordPV m.m11, wordPV m.m12, wordPV m.m13, wordPV m.m14, wordPV m.m15] : List (SourceValue F))[i14]? = some (wordPV w14))
    (g15 : ([wordPV m.m0, wordPV m.m1, wordPV m.m2, wordPV m.m3, wordPV m.m4, wordPV m.m5, wordPV m.m6, wordPV m.m7,
            wordPV m.m8, wordPV m.m9, wordPV m.m10, wordPV m.m11, wordPV m.m12, wordPV m.m13, wordPV m.m14, wordPV m.m15] : List (SourceValue F))[i15]? = some (wordPV w15))
    (ev : EvalExpr world [] locals
      (toFieldExpr (b2pPermM [i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15])) h r h') :
    r = block128PV ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩ ∧ h' = h := by
  simp only [b2pPermM, toFieldExpr, vE, Aiur.Generic.Expr.map, List.map] at ev
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, rfl⟩ := evalExpr_array16_inv ev
  obtain ⟨rfl, rfl⟩ := eval_idx_var hm g0 d0
  obtain ⟨rfl, rfl⟩ := eval_idx_var hm g1 d1
  obtain ⟨rfl, rfl⟩ := eval_idx_var hm g2 d2
  obtain ⟨rfl, rfl⟩ := eval_idx_var hm g3 d3
  obtain ⟨rfl, rfl⟩ := eval_idx_var hm g4 d4
  obtain ⟨rfl, rfl⟩ := eval_idx_var hm g5 d5
  obtain ⟨rfl, rfl⟩ := eval_idx_var hm g6 d6
  obtain ⟨rfl, rfl⟩ := eval_idx_var hm g7 d7
  obtain ⟨rfl, rfl⟩ := eval_idx_var hm g8 d8
  obtain ⟨rfl, rfl⟩ := eval_idx_var hm g9 d9
  obtain ⟨rfl, rfl⟩ := eval_idx_var hm g10 d10
  obtain ⟨rfl, rfl⟩ := eval_idx_var hm g11 d11
  obtain ⟨rfl, rfl⟩ := eval_idx_var hm g12 d12
  obtain ⟨rfl, rfl⟩ := eval_idx_var hm g13 d13
  obtain ⟨rfl, rfl⟩ := eval_idx_var hm g14 d14
  obtain ⟨rfl, rfl⟩ := eval_idx_var hm g15 d15
  exact ⟨rfl, rfl⟩

private theorem eval_b2m16_finalize_step {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimWorld world) {tail : Environment F Nat}
    {hDig : Cryptix.CertiBlake2b.Digest64} {st : Cryptix.CertiBlake2b.State}
    {h h' : Heap F} {r : SourceValue F}
    (hHL : tail.find? (·.1 == "hl") = some ("hl", .tuple [u64v hDig.w0, u64v hDig.w1, u64v hDig.w2, u64v hDig.w3]))
    (hHH : tail.find? (·.1 == "hh") = some ("hh", .tuple [u64v hDig.w4, u64v hDig.w5, u64v hDig.w6, u64v hDig.w7]))
    (ev : EvalExpr world []
      (("va", .tuple [wordPV st.v0, wordPV st.v1, wordPV st.v2, wordPV st.v3]) ::
       ("vb", .tuple [u64v st.v4, u64v st.v5, u64v st.v6, u64v st.v7]) ::
       ("vc", .tuple [wordPV st.v8, wordPV st.v9, wordPV st.v10, wordPV st.v11]) ::
       ("vd", .tuple [u64v st.v12, u64v st.v13, u64v st.v14, u64v st.v15]) :: tail)
      (toFieldExpr
        (letE "o0" (callE "BytesPrim::b2p_xor_wordp_u64" [.index (vE "hl") 0, .index (vE "va") 0, .index (vE "vc") 0]) <|
         letE "o1" (callE "BytesPrim::b2p_xor_wordp_u64" [.index (vE "hl") 1, .index (vE "va") 1, .index (vE "vc") 1]) <|
         letE "o2" (callE "BytesPrim::b2p_xor_wordp_u64" [.index (vE "hl") 2, .index (vE "va") 2, .index (vE "vc") 2]) <|
         letE "o3" (callE "BytesPrim::b2p_xor_wordp_u64" [.index (vE "hl") 3, .index (vE "va") 3, .index (vE "vc") 3]) <|
         letE "o4" (callE "Blake2b512::u64_xor" [callE "Blake2b512::u64_xor" [.index (vE "hh") 0, .index (vE "vb") 0], .index (vE "vd") 0]) <|
         letE "o5" (callE "Blake2b512::u64_xor" [callE "Blake2b512::u64_xor" [.index (vE "hh") 1, .index (vE "vb") 1], .index (vE "vd") 1]) <|
         letE "o6" (callE "Blake2b512::u64_xor" [callE "Blake2b512::u64_xor" [.index (vE "hh") 2, .index (vE "vb") 2], .index (vE "vd") 2]) <|
         letE "o7" (callE "Blake2b512::u64_xor" [callE "Blake2b512::u64_xor" [.index (vE "hh") 3, .index (vE "vb") 3], .index (vE "vd") 3]) <|
         .tuple
           [ .array
               [ callE "Blake2b512::lo32" [vE "o0"], callE "Blake2b512::hi32" [vE "o0"]
               , callE "Blake2b512::lo32" [vE "o1"], callE "Blake2b512::hi32" [vE "o1"]
               , callE "Blake2b512::lo32" [vE "o2"], callE "Blake2b512::hi32" [vE "o2"]
               , callE "Blake2b512::lo32" [vE "o3"], callE "Blake2b512::hi32" [vE "o3"] ]
           , .array
               [ callE "Blake2b512::lo32" [vE "o4"], callE "Blake2b512::hi32" [vE "o4"]
               , callE "Blake2b512::lo32" [vE "o5"], callE "Blake2b512::hi32" [vE "o5"]
               , callE "Blake2b512::lo32" [vE "o6"], callE "Blake2b512::hi32" [vE "o6"]
               , callE "Blake2b512::lo32" [vE "o7"], callE "Blake2b512::hi32" [vE "o7"] ] ])) h r h') :
    let out := Cryptix.CertiBlake2b.finalizeCompress hDig st
    h' = h ∧ r = .tuple [digestWordsVal (digest64LoWords out), digestWordsVal (digest64HiWords out)] := by
  simp only [toFieldExpr, letE, callE, vE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
  have hTail : ∀ (k : String) (v : SourceValue F) (l : Environment F Nat),
      (∀ p ∈ l, (p.1 == k) = false) → tail.find? (·.1 == k) = some (k, v) →
      (l ++ tail).find? (·.1 == k) = some (k, v) := by
    intro k v l hl ht
    induction l with
    | nil => exact ht
    | cons p rest ih =>
      rw [List.cons_append, find?_tail (hl p (List.mem_cons_self ..))]
      exact ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
  have hStepP : ∀ {locals : Environment F Nat} {oNm : String} {i : Nat} {hv av cv : UInt64}
      {bNext : Aiur.Generic.Expr F} {hb he : Heap F} {res : SourceValue F},
      locals.find? (·.1 == "hl") = some ("hl", .tuple [u64v hDig.w0, u64v hDig.w1, u64v hDig.w2, u64v hDig.w3]) →
      locals.find? (·.1 == "va") = some ("va", .tuple [wordPV st.v0, wordPV st.v1, wordPV st.v2, wordPV st.v3]) →
      locals.find? (·.1 == "vc") = some ("vc", .tuple [wordPV st.v8, wordPV st.v9, wordPV st.v10, wordPV st.v11]) →
      ([u64v hDig.w0, u64v hDig.w1, u64v hDig.w2, u64v hDig.w3] : List (SourceValue F))[i]? = some (u64v hv) →
      ([wordPV st.v0, wordPV st.v1, wordPV st.v2, wordPV st.v3] : List (SourceValue F))[i]? = some (wordPV av) →
      ([wordPV st.v8, wordPV st.v9, wordPV st.v10, wordPV st.v11] : List (SourceValue F))[i]? = some (wordPV cv) →
      EvalExpr world [] locals
        (.letValue (.bind oNm)
          (.call "BytesPrim::b2p_xor_wordp_u64" (some [])
            [.index (.var "hl") i, .index (.var "va") i, .index (.var "vc") i]) bNext) hb res he →
      EvalExpr world [] ((oNm, u64v ((hv ^^^ av) ^^^ cv)) :: locals) bNext hb res he := by
    intro locals oNm i hv av cv bNext hb he res fhl fva fvc ghl gva gvc de
    obtain ⟨_, _, evC, evB⟩ := evalExpr_let_bind_inv de
    obtain ⟨_, _, _, _, _, _, e1, e2, e3, cal⟩ := evalExpr_call3_inv evC
    obtain ⟨rfl, rfl⟩ := eval_idx_var fhl ghl e1
    obtain ⟨rfl, rfl⟩ := eval_idx_var fva gva e2
    obtain ⟨rfl, rfl⟩ := eval_idx_var fvc gvc e3
    obtain ⟨rfl, rfl⟩ := eval_b2p_xor_wordp_u64 fc w cal
    exact evB
  have hStepU : ∀ {locals : Environment F Nat} {oNm : String} {i : Nat} {hv bv dv : UInt64}
      {bNext : Aiur.Generic.Expr F} {hb he : Heap F} {res : SourceValue F},
      locals.find? (·.1 == "hh") = some ("hh", .tuple [u64v hDig.w4, u64v hDig.w5, u64v hDig.w6, u64v hDig.w7]) →
      locals.find? (·.1 == "vb") = some ("vb", .tuple [u64v st.v4, u64v st.v5, u64v st.v6, u64v st.v7]) →
      locals.find? (·.1 == "vd") = some ("vd", .tuple [u64v st.v12, u64v st.v13, u64v st.v14, u64v st.v15]) →
      ([u64v hDig.w4, u64v hDig.w5, u64v hDig.w6, u64v hDig.w7] : List (SourceValue F))[i]? = some (u64v hv) →
      ([u64v st.v4, u64v st.v5, u64v st.v6, u64v st.v7] : List (SourceValue F))[i]? = some (u64v bv) →
      ([u64v st.v12, u64v st.v13, u64v st.v14, u64v st.v15] : List (SourceValue F))[i]? = some (u64v dv) →
      EvalExpr world [] locals
        (.letValue (.bind oNm)
          (.call "Blake2b512::u64_xor" (some [])
            [.call "Blake2b512::u64_xor" (some []) [.index (.var "hh") i, .index (.var "vb") i],
             .index (.var "vd") i]) bNext) hb res he →
      EvalExpr world [] ((oNm, u64v ((hv ^^^ bv) ^^^ dv)) :: locals) bNext hb res he := by
    intro locals oNm i hv bv dv bNext hb he res fhh fvb fvd ghh gvb gvd de
    obtain ⟨_, _, evC, evB⟩ := evalExpr_let_bind_inv de
    obtain ⟨_, _, _, _, ev1, ev2, cal2⟩ := evalExpr_call2_inv evC
    obtain ⟨_, _, _, _, e1, e2, cal1⟩ := evalExpr_call2_inv ev1
    obtain ⟨rfl, rfl⟩ := eval_idx_var fhh ghh e1
    obtain ⟨rfl, rfl⟩ := eval_idx_var fvb gvb e2
    obtain ⟨rfl, rfl⟩ := eval_u64_xor (fieldCompatible_to_u32 fc) w.b2lib cal1
    obtain ⟨rfl, rfl⟩ := eval_idx_var fvd gvd ev2
    obtain ⟨rfl, rfl⟩ := eval_u64_xor (fieldCompatible_to_u32 fc) w.b2lib cal2
    exact evB
  have k1 := hStepP (hTail "hl" _ [_, _, _, _] (by simp) hHL) (by solve_find) (by solve_find) rfl rfl rfl ev
  have k2 := hStepP (hTail "hl" _ [_, _, _, _, _] (by simp) hHL) (by solve_find) (by solve_find) rfl rfl rfl k1
  have k3 := hStepP (hTail "hl" _ [_, _, _, _, _, _] (by simp) hHL) (by solve_find) (by solve_find) rfl rfl rfl k2
  have k4 := hStepP (hTail "hl" _ [_, _, _, _, _, _, _] (by simp) hHL) (by solve_find) (by solve_find) rfl rfl rfl k3
  have k5 := hStepU (hTail "hh" _ [_, _, _, _, _, _, _, _] (by simp) hHH) (by solve_find) (by solve_find) rfl rfl rfl k4
  have k6 := hStepU (hTail "hh" _ [_, _, _, _, _, _, _, _, _] (by simp) hHH) (by solve_find) (by solve_find) rfl rfl rfl k5
  have k7 := hStepU (hTail "hh" _ [_, _, _, _, _, _, _, _, _, _] (by simp) hHH) (by solve_find) (by solve_find) rfl rfl rfl k6
  have k8 := hStepU (hTail "hh" _ [_, _, _, _, _, _, _, _, _, _, _] (by simp) hHH) (by solve_find) (by solve_find) rfl rfl rfl k7
  obtain ⟨_, _, _, evLoArr, evHiArr, rfl⟩ := evalExpr_tuple2_inv k8
  have hLoV : ∀ {locals : Environment F Nat} {nm : String} {u : UInt64} {hb he : Heap F} {res : SourceValue F},
      locals.find? (·.1 == nm) = some (nm, u64v u) →
      EvalExpr world [] locals (.call "Blake2b512::lo32" (some []) [.var nm]) hb res he →
      res = .field (u.toUInt32.toNat : F) ∧ he = hb := by
    intro locals nm u hb he res hf de
    obtain ⟨_, _, evV, cal⟩ := evalExpr_call1_inv de
    obtain ⟨rfl, rfl⟩ := eval_var_symm hf evV
    exact w.blake2b.lo32 cal
  have hHiV : ∀ {locals : Environment F Nat} {nm : String} {u : UInt64} {hb he : Heap F} {res : SourceValue F},
      locals.find? (·.1 == nm) = some (nm, u64v u) →
      EvalExpr world [] locals (.call "Blake2b512::hi32" (some []) [.var nm]) hb res he →
      res = .field ((u >>> 32).toUInt32.toNat : F) ∧ he = hb := by
    intro locals nm u hb he res hf de
    obtain ⟨_, _, evV, cal⟩ := evalExpr_call1_inv de
    obtain ⟨rfl, rfl⟩ := eval_var_symm hf evV
    exact w.blake2b.hi32 cal
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    dl0, dl1, dl2, dl3, dl4, dl5, dl6, dl7, rfl⟩ := evalExpr_array8_inv evLoArr
  obtain ⟨rfl, rfl⟩ := hLoV (by solve_find) dl0
  obtain ⟨rfl, rfl⟩ := hHiV (by solve_find) dl1
  obtain ⟨rfl, rfl⟩ := hLoV (by solve_find) dl2
  obtain ⟨rfl, rfl⟩ := hHiV (by solve_find) dl3
  obtain ⟨rfl, rfl⟩ := hLoV (by solve_find) dl4
  obtain ⟨rfl, rfl⟩ := hHiV (by solve_find) dl5
  obtain ⟨rfl, rfl⟩ := hLoV (by solve_find) dl6
  obtain ⟨rfl, rfl⟩ := hHiV (by solve_find) dl7
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    dh0, dh1, dh2, dh3, dh4, dh5, dh6, dh7, rfl⟩ := evalExpr_array8_inv evHiArr
  obtain ⟨rfl, rfl⟩ := hLoV (by solve_find) dh0
  obtain ⟨rfl, rfl⟩ := hHiV (by solve_find) dh1
  obtain ⟨rfl, rfl⟩ := hLoV (by solve_find) dh2
  obtain ⟨rfl, rfl⟩ := hHiV (by solve_find) dh3
  obtain ⟨rfl, rfl⟩ := hLoV (by solve_find) dh4
  obtain ⟨rfl, rfl⟩ := hHiV (by solve_find) dh5
  obtain ⟨rfl, rfl⟩ := hLoV (by solve_find) dh6
  obtain ⟨rfl, rfl⟩ := hHiV (by solve_find) dh7
  exact ⟨rfl, rfl⟩

private theorem not_iv6_eq :
    u64OfBytes (UInt8.ofNat 148) (UInt8.ofNat 66) (UInt8.ofNat 190) (UInt8.ofNat 4)
      (UInt8.ofNat 84) (UInt8.ofNat 38) (UInt8.ofNat 124) (UInt8.ofNat 224) =
      Cryptix.CertiBlake2b.iv.w6 ^^^ 0xffffffffffffffff := by
  decide

omit [DecidableEq F] in
private theorem digestWordsVal_eq_tuple8 (ws : Vector UInt32 8) :
    digestWordsVal (F := F) ws =
      .tuple [.field (ws[0].toNat : F), .field (ws[1].toNat : F),
              .field (ws[2].toNat : F), .field (ws[3].toNat : F),
              .field (ws[4].toNat : F), .field (ws[5].toNat : F),
              .field (ws[6].toNat : F), .field (ws[7].toNat : F)] := by
  cases ws with | mk arr hsz =>
  cases arr with | mk l =>
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first | rfl | (simp at hsz)

private theorem eval_b2m16_round3_step (fc : FieldCompatible F) {world : World F}
    (w : BytesPrimWorld world) {locs : Environment F Nat}
    {s : Cryptix.CertiBlake2b.State} {mBlk : Cryptix.CertiBlake2b.Block}
    (r0 r1 r2 : Nat)
    {em0 em1 em2 body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hva : locs.find? (·.1 == "va") = some ("va", .tuple [wordPV s.v0, wordPV s.v1, wordPV s.v2, wordPV s.v3]))
    (hvb : locs.find? (·.1 == "vb") = some ("vb", .tuple [u64v s.v4, u64v s.v5, u64v s.v6, u64v s.v7]))
    (hvc : locs.find? (·.1 == "vc") = some ("vc", .tuple [wordPV s.v8, wordPV s.v9, wordPV s.v10, wordPV s.v11]))
    (hvd : locs.find? (·.1 == "vd") = some ("vd", .tuple [u64v s.v12, u64v s.v13, u64v s.v14, u64v s.v15]))
    (he0 : ∀ {v h1}, EvalExpr world [] locs em0 h v h1 →
      v = block128PV (Cryptix.CertiBlake2b.sigmaBlock r0 mBlk) ∧ h1 = h)
    (he1 : ∀ {v h1}, EvalExpr world [] locs em1 h v h1 →
      v = block128PV (Cryptix.CertiBlake2b.sigmaBlock r1 mBlk) ∧ h1 = h)
    (he2 : ∀ {v h1}, EvalExpr world [] locs em2 h v h1 →
      v = block128PV (Cryptix.CertiBlake2b.sigmaBlock r2 mBlk) ∧ h1 = h)
    (ev : EvalExpr world [] locs
      (.letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
        (.call "BytesPrim::blake2b_round3" (some [])
          [.var "va", .var "vb", .var "vc", .var "vd", em0, em1, em2])
        body) h r h') :
    ∃ s' : Cryptix.CertiBlake2b.State,
      s' = Cryptix.CertiBlake2b.round r2
        (Cryptix.CertiBlake2b.round r1 (Cryptix.CertiBlake2b.round r0 s mBlk) mBlk) mBlk ∧
      EvalExpr world []
        (("va", .tuple [wordPV s'.v0, wordPV s'.v1, wordPV s'.v2, wordPV s'.v3]) ::
         ("vb", .tuple [u64v s'.v4, u64v s'.v5, u64v s'.v6, u64v s'.v7]) ::
         ("vc", .tuple [wordPV s'.v8, wordPV s'.v9, wordPV s'.v10, wordPV s'.v11]) ::
         ("vd", .tuple [u64v s'.v12, u64v s'.v13, u64v s'.v14, u64v s'.v15]) :: locs)
        body h r h' := by
  obtain ⟨_, _, _, _, _, evR, kNext⟩ := evalExpr_let_tuple4_inv ev
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ea, eb, ec, ed, d0, d1, d2, calR⟩ :=
    evalExpr_call7_inv evR
  obtain ⟨rfl, rfl⟩ := eval_var_symm hva ea
  obtain ⟨rfl, rfl⟩ := eval_var_symm hvb eb
  obtain ⟨rfl, rfl⟩ := eval_var_symm hvc ec
  obtain ⟨rfl, rfl⟩ := eval_var_symm hvd ed
  obtain ⟨rfl, rfl⟩ := he0 d0
  obtain ⟨rfl, rfl⟩ := he1 d1
  obtain ⟨rfl, rfl⟩ := he2 d2
  obtain ⟨hs', rfl⟩ := eval_blake2b_round3 fc w calR
  simp only [state4PV, Value.tuple.injEq, List.cons.injEq, and_true] at hs'
  rcases hs' with ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨_, rfl, kNext⟩

private theorem eval_b2m16_compress64_rounds (fc : FieldCompatible F) {world : World F}
    (w : BytesPrimWorld world) {locs : Environment F Nat}
    {hDig : Cryptix.CertiBlake2b.Digest64} {mBlk : Cryptix.CertiBlake2b.Block}
    {s0 : Cryptix.CertiBlake2b.State} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world []
      (("vd", .tuple [u64v s0.v12, u64v s0.v13, u64v s0.v14, u64v s0.v15]) ::
       ("vc", .tuple [wordPV s0.v8, wordPV s0.v9, wordPV s0.v10, wordPV s0.v11]) ::
       ("vb", .tuple [u64v s0.v4, u64v s0.v5, u64v s0.v6, u64v s0.v7]) ::
       ("va", .tuple [wordPV s0.v0, wordPV s0.v1, wordPV s0.v2, wordPV s0.v3]) :: locs)
      (toFieldExpr (
        .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
          (callE "BytesPrim::blake2b_round3"
            [ vE "va", vE "vb", vE "vc", vE "vd"
            , vE "m"
            , b2pPermM [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3]
            , b2pPermM [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4] ]) <|
        .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
          (callE "BytesPrim::blake2b_round3"
            [ vE "va", vE "vb", vE "vc", vE "vd"
            , b2pPermM [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8]
            , b2pPermM [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13]
            , b2pPermM [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9] ]) <|
        .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
          (callE "BytesPrim::blake2b_round3"
            [ vE "va", vE "vb", vE "vc", vE "vd"
            , b2pPermM [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11]
            , b2pPermM [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10]
            , b2pPermM [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5] ]) <|
        .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
          (callE "BytesPrim::blake2b_round3"
            [ vE "va", vE "vb", vE "vc", vE "vd"
            , b2pPermM [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]
            , vE "m"
            , b2pPermM [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3] ]) <|
        letE "o0" (callE "BytesPrim::b2p_xor_wordp_u64" [.index (vE "hl") 0, .index (vE "va") 0, .index (vE "vc") 0]) <|
        letE "o1" (callE "BytesPrim::b2p_xor_wordp_u64" [.index (vE "hl") 1, .index (vE "va") 1, .index (vE "vc") 1]) <|
        letE "o2" (callE "BytesPrim::b2p_xor_wordp_u64" [.index (vE "hl") 2, .index (vE "va") 2, .index (vE "vc") 2]) <|
        letE "o3" (callE "BytesPrim::b2p_xor_wordp_u64" [.index (vE "hl") 3, .index (vE "va") 3, .index (vE "vc") 3]) <|
        letE "o4" (callE "Blake2b512::u64_xor" [callE "Blake2b512::u64_xor" [.index (vE "hh") 0, .index (vE "vb") 0], .index (vE "vd") 0]) <|
        letE "o5" (callE "Blake2b512::u64_xor" [callE "Blake2b512::u64_xor" [.index (vE "hh") 1, .index (vE "vb") 1], .index (vE "vd") 1]) <|
        letE "o6" (callE "Blake2b512::u64_xor" [callE "Blake2b512::u64_xor" [.index (vE "hh") 2, .index (vE "vb") 2], .index (vE "vd") 2]) <|
        letE "o7" (callE "Blake2b512::u64_xor" [callE "Blake2b512::u64_xor" [.index (vE "hh") 3, .index (vE "vb") 3], .index (vE "vd") 3]) <|
        .tuple
          [ .array
              [ callE "Blake2b512::lo32" [vE "o0"], callE "Blake2b512::hi32" [vE "o0"]
              , callE "Blake2b512::lo32" [vE "o1"], callE "Blake2b512::hi32" [vE "o1"]
              , callE "Blake2b512::lo32" [vE "o2"], callE "Blake2b512::hi32" [vE "o2"]
              , callE "Blake2b512::lo32" [vE "o3"], callE "Blake2b512::hi32" [vE "o3"] ]
          , .array
              [ callE "Blake2b512::lo32" [vE "o4"], callE "Blake2b512::hi32" [vE "o4"]
              , callE "Blake2b512::lo32" [vE "o5"], callE "Blake2b512::hi32" [vE "o5"]
              , callE "Blake2b512::lo32" [vE "o6"], callE "Blake2b512::hi32" [vE "o6"]
              , callE "Blake2b512::lo32" [vE "o7"], callE "Blake2b512::hi32" [vE "o7"] ] ])) h r h')
    (hHL : locs.find? (·.1 == "hl") =
      some ("hl", .tuple [u64v hDig.w0, u64v hDig.w1, u64v hDig.w2, u64v hDig.w3]))
    (hHH : locs.find? (·.1 == "hh") =
      some ("hh", .tuple [u64v hDig.w4, u64v hDig.w5, u64v hDig.w6, u64v hDig.w7]))
    (hM : locs.find? (·.1 == "m") = some ("m", block128PV mBlk)) :
    let s1 := Cryptix.CertiBlake2b.round 0 s0 mBlk
    let s2 := Cryptix.CertiBlake2b.round 1 s1 mBlk
    let s3 := Cryptix.CertiBlake2b.round 2 s2 mBlk
    let s4 := Cryptix.CertiBlake2b.round 3 s3 mBlk
    let s5 := Cryptix.CertiBlake2b.round 4 s4 mBlk
    let s6 := Cryptix.CertiBlake2b.round 5 s5 mBlk
    let s7 := Cryptix.CertiBlake2b.round 6 s6 mBlk
    let s8 := Cryptix.CertiBlake2b.round 7 s7 mBlk
    let s9 := Cryptix.CertiBlake2b.round 8 s8 mBlk
    let s10 := Cryptix.CertiBlake2b.round 9 s9 mBlk
    let s11 := Cryptix.CertiBlake2b.round 10 s10 mBlk
    let s12 := Cryptix.CertiBlake2b.round 11 s11 mBlk
    let out := Cryptix.CertiBlake2b.finalizeCompress hDig s12
    h' = h ∧ r = .tuple [digestWordsVal (digest64LoWords out), digestWordsVal (digest64HiWords out)] := by
  simp only [toFieldExpr, letE, callE, vE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map] at ev
  have hSkip4 : ∀ {k : String} {v a b c d : SourceValue F} {tail : Environment F Nat},
      ("va" == k) = false → ("vb" == k) = false → ("vc" == k) = false → ("vd" == k) = false →
      tail.find? (·.1 == k) = some (k, v) →
      (("va", a) :: ("vb", b) :: ("vc", c) :: ("vd", d) :: tail).find? (·.1 == k) = some (k, v) := by
    intro k v a b c d tail ha hb hc hd hk
    rw [find?_tail ha, find?_tail hb, find?_tail hc, find?_tail hd]; exact hk
  have hSkip4r : ∀ {k : String} {v a b c d : SourceValue F} {tail : Environment F Nat},
      ("vd" == k) = false → ("vc" == k) = false → ("vb" == k) = false → ("va" == k) = false →
      tail.find? (·.1 == k) = some (k, v) →
      (("vd", d) :: ("vc", c) :: ("vb", b) :: ("va", a) :: tail).find? (·.1 == k) = some (k, v) := by
    intro k v a b c d tail hd hc hb ha hk
    rw [find?_tail hd, find?_tail hc, find?_tail hb, find?_tail ha]; exact hk
  have hM0 : (("vd", .tuple [u64v s0.v12, u64v s0.v13, u64v s0.v14, u64v s0.v15]) ::
      ("vc", .tuple [wordPV s0.v8, wordPV s0.v9, wordPV s0.v10, wordPV s0.v11]) ::
      ("vb", .tuple [u64v s0.v4, u64v s0.v5, u64v s0.v6, u64v s0.v7]) ::
      ("va", .tuple [wordPV s0.v0, wordPV s0.v1, wordPV s0.v2, wordPV s0.v3]) :: locs).find? (·.1 == "m") =
      some ("m", block128PV mBlk) :=
    hSkip4r (by decide) (by decide) (by decide) (by decide) hM
  obtain ⟨s3, hs3, k18⟩ := eval_b2m16_round3_step fc w (s := s0) (mBlk := mBlk) 0 1 2
    (by solve_find) (by solve_find) (by solve_find) find?_head
    (fun d => eval_var_eq hM0 d)
    (fun d => eval_b2p_permM (m := mBlk) hM0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    (fun d => eval_b2p_permM (m := mBlk) hM0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    ev
  have hM1 := hSkip4 (a := .tuple [wordPV s3.v0, wordPV s3.v1, wordPV s3.v2, wordPV s3.v3])
    (b := .tuple [u64v s3.v4, u64v s3.v5, u64v s3.v6, u64v s3.v7])
    (c := .tuple [wordPV s3.v8, wordPV s3.v9, wordPV s3.v10, wordPV s3.v11])
    (d := .tuple [u64v s3.v12, u64v s3.v13, u64v s3.v14, u64v s3.v15])
    (by decide) (by decide) (by decide) (by decide) hM0
  obtain ⟨s6, hs6, k19⟩ := eval_b2m16_round3_step fc w (s := s3) (mBlk := mBlk) 3 4 5
    find?_head (by solve_find) (by solve_find) (by solve_find)
    (fun d => eval_b2p_permM (m := mBlk) hM1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    (fun d => eval_b2p_permM (m := mBlk) hM1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    (fun d => eval_b2p_permM (m := mBlk) hM1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    k18
  have hM2 := hSkip4 (a := .tuple [wordPV s6.v0, wordPV s6.v1, wordPV s6.v2, wordPV s6.v3])
    (b := .tuple [u64v s6.v4, u64v s6.v5, u64v s6.v6, u64v s6.v7])
    (c := .tuple [wordPV s6.v8, wordPV s6.v9, wordPV s6.v10, wordPV s6.v11])
    (d := .tuple [u64v s6.v12, u64v s6.v13, u64v s6.v14, u64v s6.v15])
    (by decide) (by decide) (by decide) (by decide) hM1
  obtain ⟨s9, hs9, k20⟩ := eval_b2m16_round3_step fc w (s := s6) (mBlk := mBlk) 6 7 8
    find?_head (by solve_find) (by solve_find) (by solve_find)
    (fun d => eval_b2p_permM (m := mBlk) hM2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    (fun d => eval_b2p_permM (m := mBlk) hM2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    (fun d => eval_b2p_permM (m := mBlk) hM2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    k19
  have hM3 := hSkip4 (a := .tuple [wordPV s9.v0, wordPV s9.v1, wordPV s9.v2, wordPV s9.v3])
    (b := .tuple [u64v s9.v4, u64v s9.v5, u64v s9.v6, u64v s9.v7])
    (c := .tuple [wordPV s9.v8, wordPV s9.v9, wordPV s9.v10, wordPV s9.v11])
    (d := .tuple [u64v s9.v12, u64v s9.v13, u64v s9.v14, u64v s9.v15])
    (by decide) (by decide) (by decide) (by decide) hM2
  obtain ⟨s12, hs12, k21⟩ := eval_b2m16_round3_step fc w (s := s9) (mBlk := mBlk) 9 10 11
    find?_head (by solve_find) (by solve_find) (by solve_find)
    (fun d => eval_b2p_permM (m := mBlk) hM3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    (fun d => eval_var_eq hM3 d)
    (fun d => eval_b2p_permM (m := mBlk) hM3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    k20
  obtain ⟨rfl, hr⟩ := eval_b2m16_finalize_step fc w (hDig := hDig)
    (hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4r (by decide) (by decide) (by decide) (by decide) hHL)
    (hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4r (by decide) (by decide) (by decide) (by decide) hHH)
    (by simpa only [toFieldExpr, letE, callE, vE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] using k21)
  subst hs12; subst hs9; subst hs6; subst hs3
  exact ⟨rfl, hr⟩

omit [Field F] [DecidableEq F] in
private theorem compress_eq_finalize_rounds
    (h : Cryptix.CertiBlake2b.Digest64) (m : Cryptix.CertiBlake2b.Block)
    (tLo tHi : UInt64) (isLast : Bool) :
    let s0 := Cryptix.CertiBlake2b.initCompressState h tLo tHi isLast
    let s1 := Cryptix.CertiBlake2b.round 0 s0 m
    let s2 := Cryptix.CertiBlake2b.round 1 s1 m
    let s3 := Cryptix.CertiBlake2b.round 2 s2 m
    let s4 := Cryptix.CertiBlake2b.round 3 s3 m
    let s5 := Cryptix.CertiBlake2b.round 4 s4 m
    let s6 := Cryptix.CertiBlake2b.round 5 s5 m
    let s7 := Cryptix.CertiBlake2b.round 6 s6 m
    let s8 := Cryptix.CertiBlake2b.round 7 s7 m
    let s9 := Cryptix.CertiBlake2b.round 8 s8 m
    let s10 := Cryptix.CertiBlake2b.round 9 s9 m
    let s11 := Cryptix.CertiBlake2b.round 10 s10 m
    let s12 := Cryptix.CertiBlake2b.round 11 s11 m
    Cryptix.CertiBlake2b.finalizeCompress h s12 =
      Cryptix.CertiBlake2b.compress h m tLo tHi isLast := rfl

private theorem eval_b2m16_build_m {world : World F} {locs : Environment F Nat}
    {m0 m1 m2 m3 : Vector UInt32 8} {hb he : Heap F} {res : SourceValue F}
    (hp0 : locs.find? (·.1 == "p0") = some ("p0", .tuple
      [wordPV (u64OfU32Pair m0[0] m0[1]), wordPV (u64OfU32Pair m0[2] m0[3]),
       wordPV (u64OfU32Pair m0[4] m0[5]), wordPV (u64OfU32Pair m0[6] m0[7])]))
    (hp1 : locs.find? (·.1 == "p1") = some ("p1", .tuple
      [wordPV (u64OfU32Pair m1[0] m1[1]), wordPV (u64OfU32Pair m1[2] m1[3]),
       wordPV (u64OfU32Pair m1[4] m1[5]), wordPV (u64OfU32Pair m1[6] m1[7])]))
    (hp2 : locs.find? (·.1 == "p2") = some ("p2", .tuple
      [wordPV (u64OfU32Pair m2[0] m2[1]), wordPV (u64OfU32Pair m2[2] m2[3]),
       wordPV (u64OfU32Pair m2[4] m2[5]), wordPV (u64OfU32Pair m2[6] m2[7])]))
    (hp3 : locs.find? (·.1 == "p3") = some ("p3", .tuple
      [wordPV (u64OfU32Pair m3[0] m3[1]), wordPV (u64OfU32Pair m3[2] m3[3]),
       wordPV (u64OfU32Pair m3[4] m3[5]), wordPV (u64OfU32Pair m3[6] m3[7])]))
    (ev : EvalExpr world [] locs
      (.array
        [ .index (.var "p0") 0, .index (.var "p0") 1, .index (.var "p0") 2, .index (.var "p0") 3
        , .index (.var "p1") 0, .index (.var "p1") 1, .index (.var "p1") 2, .index (.var "p1") 3
        , .index (.var "p2") 0, .index (.var "p2") 1, .index (.var "p2") 2, .index (.var "p2") 3
        , .index (.var "p3") 0, .index (.var "p3") 1, .index (.var "p3") 2, .index (.var "p3") 3 ])
      hb res he) :
    res = block128PV (words32ToBlock128 m0 m1 m2 m3) ∧ he = hb := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    dm0, dm1, dm2, dm3, dm4, dm5, dm6, dm7, dm8, dm9, dm10, dm11, dm12, dm13, dm14, dm15, rfl⟩ :=
    evalExpr_array16_inv ev
  obtain ⟨rfl, rfl⟩ := eval_idx_var hp0 rfl dm0
  obtain ⟨rfl, rfl⟩ := eval_idx_var hp0 rfl dm1
  obtain ⟨rfl, rfl⟩ := eval_idx_var hp0 rfl dm2
  obtain ⟨rfl, rfl⟩ := eval_idx_var hp0 rfl dm3
  obtain ⟨rfl, rfl⟩ := eval_idx_var hp1 rfl dm4
  obtain ⟨rfl, rfl⟩ := eval_idx_var hp1 rfl dm5
  obtain ⟨rfl, rfl⟩ := eval_idx_var hp1 rfl dm6
  obtain ⟨rfl, rfl⟩ := eval_idx_var hp1 rfl dm7
  obtain ⟨rfl, rfl⟩ := eval_idx_var hp2 rfl dm8
  obtain ⟨rfl, rfl⟩ := eval_idx_var hp2 rfl dm9
  obtain ⟨rfl, rfl⟩ := eval_idx_var hp2 rfl dm10
  obtain ⟨rfl, rfl⟩ := eval_idx_var hp2 rfl dm11
  obtain ⟨rfl, rfl⟩ := eval_idx_var hp3 rfl dm12
  obtain ⟨rfl, rfl⟩ := eval_idx_var hp3 rfl dm13
  obtain ⟨rfl, rfl⟩ := eval_idx_var hp3 rfl dm14
  obtain ⟨rfl, rfl⟩ := eval_idx_var hp3 rfl dm15
  exact ⟨rfl, rfl⟩

private theorem eval_b2m16_build_va {world : World F} {locs : Environment F Nat}
    {hLo : Vector UInt32 8} {hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 : SourceValue F}
    {hb he : Heap F} {res : SourceValue F}
    (hhLo : .tuple [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7] = digestWordsVal hLo)
    (hf : locs.find? (·.1 == "h_lo") = some ("h_lo", .tuple [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7]))
    (ev : EvalExpr world [] locs
      (.array
        [ .array [.index (.var "h_lo") 0, .index (.var "h_lo") 1]
        , .array [.index (.var "h_lo") 2, .index (.var "h_lo") 3]
        , .array [.index (.var "h_lo") 4, .index (.var "h_lo") 5]
        , .array [.index (.var "h_lo") 6, .index (.var "h_lo") 7] ])
      hb res he) :
    res = .tuple
      [ wordPV (u64OfU32Pair hLo[0] hLo[1]), wordPV (u64OfU32Pair hLo[2] hLo[3])
      , wordPV (u64OfU32Pair hLo[4] hLo[5]), wordPV (u64OfU32Pair hLo[6] hLo[7]) ] ∧ he = hb := by
  rw [digestWordsVal_eq_tuple8 hLo] at hhLo
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hhLo
  rcases hhLo with ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩
  obtain ⟨_, _, _, _, _, _, _, eva0, eva1, eva2, eva3, rfl⟩ := evalExpr_array4_inv ev
  obtain ⟨_, _, _, ea00, ea01, rfl⟩ := evalExpr_array2_inv eva0
  obtain ⟨rfl, rfl⟩ := eval_idx_var hf rfl ea00
  obtain ⟨rfl, rfl⟩ := eval_idx_var hf rfl ea01
  obtain ⟨_, _, _, ea10, ea11, rfl⟩ := evalExpr_array2_inv eva1
  obtain ⟨rfl, rfl⟩ := eval_idx_var hf rfl ea10
  obtain ⟨rfl, rfl⟩ := eval_idx_var hf rfl ea11
  obtain ⟨_, _, _, ea20, ea21, rfl⟩ := evalExpr_array2_inv eva2
  obtain ⟨rfl, rfl⟩ := eval_idx_var hf rfl ea20
  obtain ⟨rfl, rfl⟩ := eval_idx_var hf rfl ea21
  obtain ⟨_, _, _, ea30, ea31, rfl⟩ := evalExpr_array2_inv eva3
  obtain ⟨rfl, rfl⟩ := eval_idx_var hf rfl ea30
  obtain ⟨rfl, rfl⟩ := eval_idx_var hf rfl ea31
  rw [r0, r1, r2, r3, r4, r5, r6, r7]
  exact ⟨by simp only [wordPV_u64OfU32Pair], rfl⟩

private theorem eval_b2p_const_u64 (fc : FieldCompatible F) {world : World F} (w : BytesPrimWorld world)
    {locs : Environment F Nat} {b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (hk0 : b0 < 256) (hk1 : b1 < 256) (hk2 : b2 < 256) (hk3 : b3 < 256)
    (hk4 : b4 < 256) (hk5 : b5 < 256) (hk6 : b6 < 256) (hk7 : b7 < 256)
    {u : UInt64}
    (hu : u64OfBytes (UInt8.ofNat b0) (UInt8.ofNat b1) (UInt8.ofNat b2) (UInt8.ofNat b3)
      (UInt8.ofNat b4) (UInt8.ofNat b5) (UInt8.ofNat b6) (UInt8.ofNat b7) = u)
    {hb he : Heap F} {res : SourceValue F}
    (ev : EvalExpr world [] locs
      (.letValue (.tuple [.bind "cb0", .bind "cb1"])
        (.call "UInt8::from_fields" (some []) [.literal (b0 : F), .literal (b1 : F)]) <|
      .letValue (.tuple [.bind "cb2", .bind "cb3"])
        (.call "UInt8::from_fields" (some []) [.literal (b2 : F), .literal (b3 : F)]) <|
      .letValue (.tuple [.bind "cb4", .bind "cb5"])
        (.call "UInt8::from_fields" (some []) [.literal (b4 : F), .literal (b5 : F)]) <|
      .letValue (.tuple [.bind "cb6", .bind "cb7"])
        (.call "UInt8::from_fields" (some []) [.literal (b6 : F), .literal (b7 : F)]) <|
      .array [.var "cb0", .var "cb1", .var "cb2", .var "cb3",
              .var "cb4", .var "cb5", .var "cb6", .var "cb7"]) hb res he) :
    res = u64v u ∧ he = hb := by
  have hFF : ∀ {ls : Environment F Nat} {n0 n1 : String} {x0 x1 : Nat}
      (hx0 : x0 < 256) (hx1 : x1 < 256) {bN : Aiur.Generic.Expr F} {h0 h1 : Heap F} {r0 : SourceValue F},
      EvalExpr world [] ls
        (.letValue (.tuple [.bind n0, .bind n1])
          (.call "UInt8::from_fields" (some []) [.literal (x0 : F), .literal (x1 : F)]) bN)
        h0 r0 h1 →
      EvalExpr world []
        ((n0, bv (UInt8.ofNat x0)) :: (n1, bv (UInt8.ofNat x1)) :: ls) bN h0 r0 h1 := by
    intro ls n0 n1 x0 x1 hx0 hx1 bN h0 h1 r0 de
    obtain ⟨_, _, _, ec, eb⟩ := evalExpr_let_tuple2_inv de
    obtain ⟨_, _, _, _, e0, e1, cal⟩ := evalExpr_call2_inv ec
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e1
    obtain ⟨hpair, rfl, na, nb, hna, hnb, hfa, hfb⟩ := w.u32.u8_from_fields _ _ _ _ _ cal
    have ha : na = x0 := fc (lt_trans hna (by decide)) (lt_trans hx0 (by decide)) (Value.field.inj hfa).symm
    have hb' : nb = x1 := fc (lt_trans hnb (by decide)) (lt_trans hx1 (by decide)) (Value.field.inj hfb).symm
    rcases ha.symm with rfl; rcases hb'.symm with rfl
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    have hba : (UInt8.ofNat x0).toNat = x0 := by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hx0]
    have hbb : (UInt8.ofNat x1).toNat = x1 := by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hx1]
    simpa [bv, hba, hbb] using eb
  have e1 := hFF hk0 hk1 ev
  have e2 := hFF hk2 hk3 e1
  have e3 := hFF hk4 hk5 e2
  have e4 := hFF hk6 hk7 e3
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    d0', d1', d2', d3', d4', d5', d6', d7', rfl⟩ := evalExpr_array8_inv e4
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d0'
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d1'
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d2'
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d3'
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d4'
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d5'
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d6'
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d7'
  rw [← hu, u64v_ofBytes]; exact ⟨rfl, rfl⟩

private theorem eval_b2p_xor_const_u64 (fc : FieldCompatible F) {world : World F} (w : BytesPrimWorld world)
    {locs : Environment F Nat} {vNm : String} {u c : UInt64} {b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (hk0 : b0 < 256) (hk1 : b1 < 256) (hk2 : b2 < 256) (hk3 : b3 < 256)
    (hk4 : b4 < 256) (hk5 : b5 < 256) (hk6 : b6 < 256) (hk7 : b7 < 256)
    (hc : u64OfBytes (UInt8.ofNat b0) (UInt8.ofNat b1) (UInt8.ofNat b2) (UInt8.ofNat b3)
      (UInt8.ofNat b4) (UInt8.ofNat b5) (UInt8.ofNat b6) (UInt8.ofNat b7) = c)
    (hv : locs.find? (·.1 == vNm) = some (vNm, u64v u))
    (hne : ∀ s ∈ ["xc0","xr0","xc1","xr1","xc2","xr2","xc3","xr3","xc4","xr4","xc5","xr5","xc6","xr6"],
      (s == vNm) = false)
    {hb he : Heap F} {res : SourceValue F}
    (ev : EvalExpr world [] locs
      (.letValue (.tuple [.bind "xc0", .bind "xr0"]) (.call "UInt8::xor_check_right" (some []) [.index (.var vNm) 0, .literal (b0 : F)]) <|
      .letValue (.tuple [.bind "xc1", .bind "xr1"]) (.call "UInt8::xor_check_right" (some []) [.index (.var vNm) 1, .literal (b1 : F)]) <|
      .letValue (.tuple [.bind "xc2", .bind "xr2"]) (.call "UInt8::xor_check_right" (some []) [.index (.var vNm) 2, .literal (b2 : F)]) <|
      .letValue (.tuple [.bind "xc3", .bind "xr3"]) (.call "UInt8::xor_check_right" (some []) [.index (.var vNm) 3, .literal (b3 : F)]) <|
      .letValue (.tuple [.bind "xc4", .bind "xr4"]) (.call "UInt8::xor_check_right" (some []) [.index (.var vNm) 4, .literal (b4 : F)]) <|
      .letValue (.tuple [.bind "xc5", .bind "xr5"]) (.call "UInt8::xor_check_right" (some []) [.index (.var vNm) 5, .literal (b5 : F)]) <|
      .letValue (.tuple [.bind "xc6", .bind "xr6"]) (.call "UInt8::xor_check_right" (some []) [.index (.var vNm) 6, .literal (b6 : F)]) <|
      .letValue (.tuple [.bind "xc7", .bind "xr7"]) (.call "UInt8::xor_check_right" (some []) [.index (.var vNm) 7, .literal (b7 : F)]) <|
      .array [.var "xc0", .var "xc1", .var "xc2", .var "xc3",
              .var "xc4", .var "xc5", .var "xc6", .var "xc7"]) hb res he) :
    res = u64v (c ^^^ u) ∧ he = hb := by
  have hStep : ∀ {ls : Environment F Nat} {xi ri : String} {i k : Nat} (hi : i < 8) (hk : k < 256)
      {bN : Aiur.Generic.Expr F} {h0 h1 : Heap F} {r0 : SourceValue F},
      ls.find? (·.1 == vNm) = some (vNm, u64v u) →
      EvalExpr world [] ls
        (.letValue (.tuple [.bind xi, .bind ri])
          (.call "UInt8::xor_check_right" (some []) [.index (.var vNm) i, .literal (k : F)]) bN)
        h0 r0 h1 →
      EvalExpr world []
        ((xi, bv (u64b u i ^^^ UInt8.ofNat k)) :: (ri, bv (UInt8.ofNat k)) :: ls) bN h0 r0 h1 := by
    intro ls xi ri i k hi hk bN h0 h1 r0 hfv de
    obtain ⟨_, _, _, ec, eb⟩ := evalExpr_let_tuple2_inv de
    obtain ⟨_, _, _, _, du0, du1, cal⟩ := evalExpr_call2_inv ec
    obtain ⟨rfl, rfl⟩ := eval_b2p_idx_u64v hi hfv du0
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv du1
    obtain ⟨b, hbEq, hr, rfl⟩ := eval_u8_xor_check_right (fieldCompatible_to_u32 fc) w.b3lib cal
    have hbn : b.toNat = k :=
      fc (lt_trans b.toNat_lt (by decide)) (lt_trans hk (by decide)) (Value.field.inj hbEq).symm
    have hbu : b = UInt8.ofNat k := UInt8.toNat_inj.mp (by rw [hbn, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk])
    subst hbu
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
    rcases hr with ⟨rfl, rfl⟩
    exact eb
  have hfindV : ∀ (l : Environment F Nat), (∀ p ∈ l, (p.1 == vNm) = false) →
      (l ++ locs).find? (·.1 == vNm) = some (vNm, u64v u) := by
    intro l hl
    induction l with
    | nil => exact hv
    | cons p tl ih =>
      rw [List.cons_append, find?_tail (hl p (List.mem_cons_self ..))]
      exact ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
  have e1 := hStep (by decide) hk0 hv ev
  have e2 := hStep (by decide) hk1 (hfindV [_, _] (by intro p hp; simp at hp; rcases hp with rfl|rfl <;> exact hne _ (by simp))) e1
  have e3 := hStep (by decide) hk2 (hfindV [_, _, _, _] (by intro p hp; simp at hp; rcases hp with rfl|rfl|rfl|rfl <;> exact hne _ (by simp))) e2
  have e4 := hStep (by decide) hk3 (hfindV [_, _, _, _, _, _] (by intro p hp; simp at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> exact hne _ (by simp))) e3
  have e5 := hStep (by decide) hk4 (hfindV [_, _, _, _, _, _, _, _] (by intro p hp; simp at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact hne _ (by simp))) e4
  have e6 := hStep (by decide) hk5 (hfindV [_, _, _, _, _, _, _, _, _, _] (by intro p hp; simp at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact hne _ (by simp))) e5
  have e7 := hStep (by decide) hk6 (hfindV [_, _, _, _, _, _, _, _, _, _, _, _] (by intro p hp; simp at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact hne _ (by simp))) e6
  have e8 := hStep (by decide) hk7 (hfindV [_, _, _, _, _, _, _, _, _, _, _, _, _, _] (by intro p hp; simp at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact hne _ (by simp))) e7
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    d0', d1', d2', d3', d4', d5', d6', d7', rfl⟩ := evalExpr_array8_inv e8
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d0'
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d1'
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d2'
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d3'
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d4'
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d5'
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d6'
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d7'
  have hcb : ∀ k (hk : k < 8), u64b c k =
      (#[UInt8.ofNat b0, UInt8.ofNat b1, UInt8.ofNat b2, UInt8.ofNat b3,
         UInt8.ofNat b4, UInt8.ofNat b5, UInt8.ofNat b6, UInt8.ofNat b7])[k]'hk := by
    intro k hk; rw [← hc]; exact u64b_u64OfBytes _ _ _ _ _ _ _ _ k hk
  refine ⟨?_, rfl⟩
  rw [← u64_xor_bytes c u, u64v_ofBytes]
  simp [hcb, UInt8.xor_comm]

private theorem eval_b2m16_build_vc {world : World F}
    {locs : Environment F Nat} {hb he : Heap F} {res : SourceValue F}
    (ev : EvalExpr world [] locs
      (.array
        [ .array [.literal ((0xf3bcc908 : Nat) : F), .literal ((0x6a09e667 : Nat) : F)]
        , .array [.literal ((0x84caa73b : Nat) : F), .literal ((0xbb67ae85 : Nat) : F)]
        , .array [.literal ((0xfe94f82b : Nat) : F), .literal ((0x3c6ef372 : Nat) : F)]
        , .array [.literal ((0x5f1d36f1 : Nat) : F), .literal ((0xa54ff53a : Nat) : F)] ])
      hb res he) :
    res = .tuple
      [ wordPV Cryptix.CertiBlake2b.iv.w0, wordPV Cryptix.CertiBlake2b.iv.w1
      , wordPV Cryptix.CertiBlake2b.iv.w2, wordPV Cryptix.CertiBlake2b.iv.w3 ] ∧ he = hb := by
  obtain ⟨_, _, _, _, _, _, _, evc0, evc1, evc2, evc3, rfl⟩ := evalExpr_array4_inv ev
  obtain ⟨_, _, _, e00, e01, rfl⟩ := evalExpr_array2_inv evc0
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e00; obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e01
  obtain ⟨_, _, _, e10, e11, rfl⟩ := evalExpr_array2_inv evc1
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e10; obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e11
  obtain ⟨_, _, _, e20, e21, rfl⟩ := evalExpr_array2_inv evc2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e20; obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e21
  obtain ⟨_, _, _, e30, e31, rfl⟩ := evalExpr_array2_inv evc3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e30; obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e31
  exact ⟨rfl, rfl⟩

set_option maxHeartbeats 600000 in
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
      r = .tuple [digestWordsVal (digest64LoWords out), digestWordsVal (digest64HiWords out)] := by
  have hfn := hasFn_of_mem w "BytesPrim::b2m16_compress64"
    ["h_lo", "h_hi", "m0", "m1", "m2", "m3", "t_lo", "t_hi", "is_last"]
    (toFieldExpr (b2m16Compress64Body "BytesPrim::")) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [b2m16Compress64Body, b2pConstU64, b2pXorConstU64, toFieldExpr, letE, callE, vE, matchE, litE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map,
    List.zip_cons_cons, List.zip_nil_right] at body
  have hStepU : ∀ {locals : Environment F Nat} {bindNm argNm : String}
      {x0 x1 x2 x3 x4 x5 x6 x7 : SourceValue F} {bNext : Aiur.Generic.Expr F}
      {hb he : Heap F} {res : SourceValue F},
      locals.find? (·.1 == argNm) = some (argNm, .tuple [x0, x1, x2, x3, x4, x5, x6, x7]) →
      EvalExpr world [] locals
        (.letValue (.bind bindNm)
          (.call "BytesPrim::words8_to_u64x4" (some []) [.var argNm]) bNext) hb res he →
      ∃ ws : Vector UInt32 8,
        .tuple [x0, x1, x2, x3, x4, x5, x6, x7] = digestWordsVal ws ∧
        EvalExpr world []
          ((bindNm, .tuple [ u64v (u64OfU32Pair ws[0] ws[1])
                           , u64v (u64OfU32Pair ws[2] ws[3])
                           , u64v (u64OfU32Pair ws[4] ws[5])
                           , u64v (u64OfU32Pair ws[6] ws[7]) ]) :: locals)
          bNext hb res he := by
    intro locals bindNm argNm x0 x1 x2 x3 x4 x5 x6 x7 bNext hb he res hf de
    obtain ⟨_, _, evC, evB⟩ := evalExpr_let_bind_inv de
    obtain ⟨_, _, evV, cal⟩ := evalExpr_call1_inv evC
    obtain ⟨rfl, rfl⟩ := eval_var_symm hf evV
    obtain ⟨rfl, ws, hdw, rfl⟩ := eval_words8_to_u64x4 w cal
    exact ⟨ws, hdw, evB⟩
  have hStepP : ∀ {locals : Environment F Nat} {bindNm argNm : String}
      {x0 x1 x2 x3 x4 x5 x6 x7 : SourceValue F} {bNext : Aiur.Generic.Expr F}
      {hb he : Heap F} {res : SourceValue F},
      locals.find? (·.1 == argNm) = some (argNm, .tuple [x0, x1, x2, x3, x4, x5, x6, x7]) →
      EvalExpr world [] locals
        (.letValue (.bind bindNm)
          (.call "BytesPrim::words8_to_wordp4" (some []) [.var argNm]) bNext) hb res he →
      ∃ ws : Vector UInt32 8,
        .tuple [x0, x1, x2, x3, x4, x5, x6, x7] = digestWordsVal ws ∧
        EvalExpr world []
          ((bindNm, .tuple [ wordPV (u64OfU32Pair ws[0] ws[1])
                           , wordPV (u64OfU32Pair ws[2] ws[3])
                           , wordPV (u64OfU32Pair ws[4] ws[5])
                           , wordPV (u64OfU32Pair ws[6] ws[7]) ]) :: locals)
          bNext hb res he := by
    intro locals bindNm argNm x0 x1 x2 x3 x4 x5 x6 x7 bNext hb he res hf de
    obtain ⟨_, _, evC, evB⟩ := evalExpr_let_bind_inv de
    obtain ⟨_, _, evV, cal⟩ := evalExpr_call1_inv evC
    obtain ⟨rfl, rfl⟩ := eval_var_symm hf evV
    obtain ⟨rfl, ws, hdw, rfl⟩ := eval_words8_to_wordp4 w cal
    exact ⟨ws, hdw, evB⟩
  obtain ⟨hLo, hhLo, k1⟩ := hStepU (by solve_find) body
  obtain ⟨hHi, hhHi, k2⟩ := hStepU (by solve_find) k1
  obtain ⟨m0, hm0, k3⟩ := hStepP (by solve_find) k2
  obtain ⟨m1, hm1, k4⟩ := hStepP (by solve_find) k3
  obtain ⟨m2, hm2, k5⟩ := hStepP (by solve_find) k4
  obtain ⟨m3, hm3, k6⟩ := hStepP (by solve_find) k5
  obtain ⟨vtl, _, evTl, k7⟩ := evalExpr_let_bind_inv k6
  obtain ⟨_, _, evVarTl, calTl⟩ := evalExpr_call1_inv evTl
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evVarTl
  obtain ⟨tLoN, htLoLt, htLoEq, hU64Lo, rfl⟩ := w.u64.from_field _ _ _ _ calTl
  obtain ⟨_, hvtlEq⟩ := isU64Val_eq_u64v hU64Lo
  subst hvtlEq
  obtain ⟨vth, _, evTh, k8⟩ := evalExpr_let_bind_inv k7
  obtain ⟨_, _, evVarTh, calTh⟩ := evalExpr_call1_inv evTh
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evVarTh
  obtain ⟨tHiN, htHiLt, htHiEq, hU64Hi, rfl⟩ := w.u64.from_field _ _ _ _ calTh
  obtain ⟨_, hvthEq⟩ := isU64Val_eq_u64v hU64Hi
  subst hvthEq
  -- v12, v13
  obtain ⟨_, _, evV12, k9⟩ := evalExpr_let_bind_inv k8
  obtain ⟨rfl, rfl⟩ := eval_b2p_xor_const_u64 fc w
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (c := Cryptix.CertiBlake2b.iv.w4) (by decide) (by solve_find) (by decide) evV12
  obtain ⟨_, _, evV13, k10⟩ := evalExpr_let_bind_inv k9
  obtain ⟨rfl, rfl⟩ := eval_b2p_xor_const_u64 fc w
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (c := Cryptix.CertiBlake2b.iv.w5) (by decide) (by solve_find) (by decide) evV13
  -- v14
  let f0 : UInt64 := if decide (isLastF ≠ 0) then 0xffffffffffffffff else 0
  obtain ⟨v14, _, evV14, k11⟩ := evalExpr_let_bind_inv k10
  have hv14 : ∀ {hb hm : Heap F} {locs : Environment F Nat},
      locs.find? (·.1 == "is_last") = some ("is_last", .field isLastF) →
      EvalExpr world [] locs
        (.matchValue (.var "is_last")
          [ (.literal ((0 : Nat) : F),
              .letValue (.tuple [.bind "cb0", .bind "cb1"]) (.call "UInt8::from_fields" (some []) [.literal ((0x6b : Nat) : F), .literal ((0xbd : Nat) : F)]) <|
              .letValue (.tuple [.bind "cb2", .bind "cb3"]) (.call "UInt8::from_fields" (some []) [.literal ((0x41 : Nat) : F), .literal ((0xfb : Nat) : F)]) <|
              .letValue (.tuple [.bind "cb4", .bind "cb5"]) (.call "UInt8::from_fields" (some []) [.literal ((0xab : Nat) : F), .literal ((0xd9 : Nat) : F)]) <|
              .letValue (.tuple [.bind "cb6", .bind "cb7"]) (.call "UInt8::from_fields" (some []) [.literal ((0x83 : Nat) : F), .literal ((0x1f : Nat) : F)]) <|
              .array [.var "cb0", .var "cb1", .var "cb2", .var "cb3", .var "cb4", .var "cb5", .var "cb6", .var "cb7"])
          , (.wildcard,
              .letValue (.tuple [.bind "cb0", .bind "cb1"]) (.call "UInt8::from_fields" (some []) [.literal ((0x94 : Nat) : F), .literal ((0x42 : Nat) : F)]) <|
              .letValue (.tuple [.bind "cb2", .bind "cb3"]) (.call "UInt8::from_fields" (some []) [.literal ((0xbe : Nat) : F), .literal ((0x04 : Nat) : F)]) <|
              .letValue (.tuple [.bind "cb4", .bind "cb5"]) (.call "UInt8::from_fields" (some []) [.literal ((0x54 : Nat) : F), .literal ((0x26 : Nat) : F)]) <|
              .letValue (.tuple [.bind "cb6", .bind "cb7"]) (.call "UInt8::from_fields" (some []) [.literal ((0x7c : Nat) : F), .literal ((0xe0 : Nat) : F)]) <|
              .array [.var "cb0", .var "cb1", .var "cb2", .var "cb3", .var "cb4", .var "cb5", .var "cb6", .var "cb7"]) ])
        hb v14 hm →
      v14 = u64v (Cryptix.CertiBlake2b.iv.w6 ^^^ f0) ∧ hm = hb := by
    intro hb hm locs hfIs evM
    rcases eval_match_lit_wild_inv evM (fun e => eval_var_eq hfIs e) with
      ⟨h0, ev0⟩ | ⟨hne, ev1⟩
    · simp only [Nat.cast_zero] at h0; subst h0
      obtain ⟨rfl, rfl⟩ := eval_b2p_const_u64 fc w
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (u := Cryptix.CertiBlake2b.iv.w6) (by decide) ev0
      have hf0 : f0 = 0 := by simp [f0]
      rw [hf0, UInt64.xor_zero]; exact ⟨rfl, rfl⟩
    · simp only [Nat.cast_zero] at hne
      obtain ⟨rfl, rfl⟩ := eval_b2p_const_u64 fc w
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (u := Cryptix.CertiBlake2b.iv.w6 ^^^ 0xffffffffffffffff) (by decide) ev1
      have hf0 : f0 = 0xffffffffffffffff := by simp [f0, hne]
      rw [hf0]; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hv14 (by solve_find) evV14
  -- v15
  obtain ⟨v15, _, evV15, k12⟩ := evalExpr_let_bind_inv k11
  obtain ⟨rfl, rfl⟩ := eval_b2p_const_u64 fc w
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (u := Cryptix.CertiBlake2b.iv.w7) (by decide) evV15
  -- m
  let mBlk : Cryptix.CertiBlake2b.Block := words32ToBlock128 m0 m1 m2 m3
  obtain ⟨vm, _, evM, k13⟩ := evalExpr_let_bind_inv k12
  obtain ⟨rfl, rfl⟩ := eval_b2m16_build_m (by solve_find) (by solve_find) (by solve_find) (by solve_find) evM
  -- va
  obtain ⟨vva, _, evVA, k14⟩ := evalExpr_let_bind_inv k13
  obtain ⟨rfl, rfl⟩ := eval_b2m16_build_va hhLo (by solve_find) evVA
  -- vb
  obtain ⟨vvb, _, evVB, k15⟩ := evalExpr_let_bind_inv k14
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evVB
  -- vc
  obtain ⟨vvc, _, evVC, k16⟩ := evalExpr_let_bind_inv k15
  obtain ⟨rfl, rfl⟩ := eval_b2m16_build_vc evVC
  -- vd
  obtain ⟨vvd, _, evVD, k17⟩ := evalExpr_let_bind_inv k16
  obtain ⟨_, _, _, _, _, _, _, evd0, evd1, evd2, evd3, rfl⟩ := evalExpr_array4_inv evVD
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evd0
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evd1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evd2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evd3
  let hDig : Cryptix.CertiBlake2b.Digest64 := words8ToDigest64 hLo hHi
  let s0 : Cryptix.CertiBlake2b.State :=
    Cryptix.CertiBlake2b.initCompressState hDig (UInt64.ofNat tLoN) (UInt64.ofNat tHiN) (decide (isLastF ≠ 0))
  obtain ⟨rfl, hr⟩ := eval_b2m16_compress64_rounds fc w (hDig := hDig) (mBlk := mBlk) (s0 := s0)
    (by simp only [toFieldExpr, letE, callE, vE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map]; exact k17)
    (by solve_find) (by solve_find) find?_head
  rw [compress_eq_finalize_rounds] at hr
  exact ⟨rfl, hLo, hHi, m0, m1, m2, m3, tLoN, tHiN, htLoLt, htHiLt,
    hhLo, hhHi, hm0, hm1, hm2, hm3, htLoEq, htHiEq, hr⟩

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
        , .field ((b12.toNat + 256 * (b13.toNat + 256 * (b14.toNat + 256 * b15.toNat)) : Nat) : F) ] := by
  have hfn := hasFn_of_mem w "BytesPrim::pack_16bytes_mod"
    ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7",
     "b8", "b9", "b10", "b11", "b12", "b13", "b14", "b15"]
    (toFieldExpr pack16BytesModBody) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [pack16BytesModBody, toFieldExpr, seqE, callE, addE, mulE, litE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  have hPairCheck : ∀ {locals : Environment F Nat} {n0 n1 : String}
      {va vb : SourceValue F} {bNext : Aiur.Generic.Expr F} {hb he : Heap F} {res : SourceValue F},
      locals.find? (·.1 == n0) = some (n0, va) →
      locals.find? (·.1 == n1) = some (n1, vb) →
      EvalExpr world [] locals
        (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var n0, .var n1]) bNext)
        hb res he →
      ∃ ba bb : UInt8, va = bv ba ∧ vb = bv bb ∧ EvalExpr world [] locals bNext hb res he := by
    intro locals n0 n1 va vb bNext hb he res h0 h1 de
    obtain ⟨_, hm, evFF, evNext⟩ := evalExpr_let_wildcard_inv de
    obtain ⟨u0, u1, _, _, ev0, ev1, calFF⟩ := evalExpr_call2_inv evFF
    obtain ⟨rfl, rfl⟩ := eval_var_symm h0 ev0
    obtain ⟨rfl, rfl⟩ := eval_var_symm h1 ev1
    obtain ⟨_, hhm, na, nb, hna, hnb, rfl, rfl⟩ := w.u32.u8_from_fields _ _ _ _ _ calFF
    subst hm
    have hba : (UInt8.ofNat na).toNat = na := by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hna]
    have hbb : (UInt8.ofNat nb).toNat = nb := by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hnb]
    exact ⟨UInt8.ofNat na, UInt8.ofNat nb, by simp [bv, hba], by simp [bv, hbb], evNext⟩
  obtain ⟨b0, b1, rfl, rfl, k1⟩ := hPairCheck (by simp; rfl) (by simp; rfl) body
  obtain ⟨b2, b3, rfl, rfl, k2⟩ := hPairCheck (by simp; rfl) (by simp; rfl) k1
  obtain ⟨b4, b5, rfl, rfl, k3⟩ := hPairCheck (by simp; rfl) (by simp; rfl) k2
  obtain ⟨b6, b7, rfl, rfl, k4⟩ := hPairCheck (by simp; rfl) (by simp; rfl) k3
  obtain ⟨b8, b9, rfl, rfl, k5⟩ := hPairCheck (by simp; rfl) (by simp; rfl) k4
  obtain ⟨b10, b11, rfl, rfl, k6⟩ := hPairCheck (by simp; rfl) (by simp; rfl) k5
  obtain ⟨b12, b13, rfl, rfl, k7⟩ := hPairCheck (by simp; rfl) (by simp; rfl) k6
  obtain ⟨b14, b15, rfl, rfl, k8⟩ := hPairCheck (by simp; rfl) (by simp; rfl) k7
  have hPack4 : ∀ {locals : Environment F Nat} {n0 n1 n2 n3 : String}
      {c0 c1 c2 c3 : UInt8} {hb he : Heap F} {res : SourceValue F},
      locals.find? (·.1 == n0) = some (n0, bv c0) →
      locals.find? (·.1 == n1) = some (n1, bv c1) →
      locals.find? (·.1 == n2) = some (n2, bv c2) →
      locals.find? (·.1 == n3) = some (n3, bv c3) →
      EvalExpr world [] locals
        (.binary .add (.var n0) (.binary .mul (.literal (256 : F))
          (.binary .add (.var n1) (.binary .mul (.literal (256 : F))
            (.binary .add (.var n2) (.binary .mul (.literal (256 : F)) (.var n3)))))))
        hb res he →
      res = .field ((c0.toNat + 256 * (c1.toNat + 256 * (c2.toNat + 256 * c3.toNat)) : Nat) : F) ∧
      he = hb := by
    intro locals n0 n1 n2 n3 c0 c1 c2 c3 hb he res h0 h1 h2 h3 de
    obtain ⟨_, _, _, e0, m0, opA0⟩ := evalExpr_binary_inv de
    obtain ⟨rfl, rfl⟩ := eval_var_symm h0 e0
    obtain ⟨_, _, _, l0, a1, opM0⟩ := evalExpr_binary_inv m0
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv l0
    obtain ⟨_, _, _, e1, m1, opA1⟩ := evalExpr_binary_inv a1
    obtain ⟨rfl, rfl⟩ := eval_var_symm h1 e1
    obtain ⟨_, _, _, l1, a2, opM1⟩ := evalExpr_binary_inv m1
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv l1
    obtain ⟨_, _, _, e2, m2, opA2⟩ := evalExpr_binary_inv a2
    obtain ⟨rfl, rfl⟩ := eval_var_symm h2 e2
    obtain ⟨_, _, _, l2, e3, opM2⟩ := evalExpr_binary_inv m2
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv l2
    obtain ⟨rfl, rfl⟩ := eval_var_symm h3 e3
    simp only [evalBinOp, Except.ok.injEq] at opM2; subst opM2
    simp only [evalBinOp, Except.ok.injEq] at opA2; subst opA2
    simp only [evalBinOp, Except.ok.injEq] at opM1; subst opM1
    simp only [evalBinOp, Except.ok.injEq] at opA1; subst opA1
    simp only [evalBinOp, Except.ok.injEq] at opM0; subst opM0
    simp only [evalBinOp, Except.ok.injEq] at opA0; subst opA0
    refine ⟨?_, rfl⟩
    congr 1; push_cast; ring
  obtain ⟨w0, w1, w2, w3, _, _, _, ew0, ew1, ew2, ew3, rfl⟩ := evalExpr_tuple4_inv k8
  obtain ⟨rfl, rfl⟩ := hPack4 (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl) ew0
  obtain ⟨rfl, rfl⟩ := hPack4 (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl) ew1
  obtain ⟨rfl, rfl⟩ := hPack4 (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl) ew2
  obtain ⟨rfl, rfl⟩ := hPack4 (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl) ew3
  exact ⟨rfl, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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

/-- Elaborates `bytesPrimModule` atop `U8 + U32 + U64 + List + Field + Bytes + Blake3 + IxVMIO`
with a field-typed `BytesPrimSmoke::roundtrip` entry shim calling every `BytesPrim` chip on
Goldilocks, and verifies `checkU8BitDecompTable`, `checkU32Functions`, `checkU64Functions`,
`checkBlake3Functions`, `checkIxvmIOFunctions`, and all 23 functions in `checkBytesPrimFunctions`. -/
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
  let prog : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F :=
    ((((((((((u8SmokeTemplates.append Aiur.Library.U32.declarations).append
        Aiur.Library.U64.declarations).append
        Aiur.Library.List.declarations).append
        Aiur.Library.Field.declarations).append
        Aiur.Library.Bytes.declarations).append
        Aiur.Library.Blake3.declarations).append
        Aiur.Library.Blake2b512.declarations).append
        WitnessIO.ixvmIOModule).append
        bytesPrimModule).append
        smokeEntryMod).toField _
  match Aiur.Modules.prepare prog ["BytesPrimSmoke::roundtrip"] with
  | .error e => s!"prepare_error: {e}"
  | .ok prep =>
    let s := prep.environment.source
    if !checkU8BitDecompTable s then "fail: checkU8BitDecompTable"
    else if !checkU32Functions s then "fail: checkU32Functions"
    else if !checkU64Functions s then "fail: checkU64Functions"
    else if !checkBlake3Functions s then "fail: checkBlake3Functions"
    else if !checkBlake2b512Functions s then "fail: checkBlake2b512Functions"
    else if !checkIxvmIOFunctions s then "fail: checkIxvmIOFunctions"
    else if !checkBytesPrimFunctions s then
      let failing := (expectedBytesPrimFns (F := Aiur.Library.U32.Goldilocks.F)).filterMap fun entry =>
        if checkFnBody s entry.1 entry.2.1 entry.2.2 then none else some entry.1
      s!"fail: checkBytesPrimFunctions {reprStr failing}"
    else "ok"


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


