import IxCCAiur.WitnessIOProofs
import IxCCAiur.BytesPrimCore
import Batteries.Tactic.OpenPrivate
import IxCCAiur.BlakeU8Spec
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

/-! # Pure Types, Algebraic Lemmas & Base Evaluation Helpers for `BytesPrim` (`IxCCAiur.BytesPrimSpecBase`) -/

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

open private mulE divE constrainEqE pack4U8Vars pack7U8Vars listNilE listConsE listNilP listConsP u8Idx pack7Expr pack3Expr pack4WordExpr wordToU8sBody cons4U8Body addrEqTailBody addrEqBody digestWordsEqAux digestWordsEqBody byteCrumbs4Body wVar rwVar bVar sVar letUnpackDigest digestToAddrBody addrToDigestBody prependDigestBody digestToStreamBody addrToStreamBody packRevAux packRevExpr take7Aux take7Body bytesEq8Body u64ToLeBody u64FromLeBody u64ToStreamBody u64FromStreamBody u32Of4 z8Expr blake3HashLeaf33Body blake3HashNode65B0Body blake3HashNode65Body blake3HashProj38Body blake3HashProj39Body blake3HashProjBody words8ToU64x4Body words8ToWordP4Body b2pAdd3XorRotrBody b2pAdd3XorRotr32Body b2pAdd3XorRotr16Body b2pAdd3SelXorRotrBody b2pAdd3SelXorRotr32Body b2pAdd3SelXorRotr16Body b2pAdd2XorRotr24Body b2pAdd2XorRotr63Body b2pGFnBody b2pRoundBody b2pGSelFnBody b2pRoundSelBody blake2bRound3Body blake2bRound4Body b2pXorWordPU64Body b2pPermM b2pConstU64 b2pMuxByte b2pMuxIv6Body b2pXorIvField7Body b2pXorConstU64 b2m16Compress64Body pack16BytesModBody toFieldExpr isPlainExpr_toFieldExpr checkFnBody from IxCCAiur.BytesPrimCore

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


namespace Internal

/-- Convert a 64-element byte list to its 16-word `SourceValue F` block tuple `vecV (blockWords xs)`. -/
def blockWordsVal {F : Type} [Field F] : List UInt8 → List (SourceValue F)
  | a :: b :: c :: d :: rest => w4 a b c d :: blockWordsVal rest
  | _ => []

theorem blockWordsVal_len {F : Type} [Field F] :
    ∀ xs : List UInt8, (blockWordsVal (F := F) xs).length = xs.length / 4
  | [] | [_] | [_, _] | [_, _, _] => by simp [blockWordsVal]
  | _ :: _ :: _ :: _ :: rest => by
    simp only [blockWordsVal, List.length_cons, blockWordsVal_len rest]
    omega

theorem blockWordsVal_getElem {F : Type} [Field F] :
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

theorem blockWordsVal_eq_vecV {F : Type} [Field F] (xs : List UInt8)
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


end Internal

open Internal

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


section BaseSoundness

variable {F : Type} [Field F] [DecidableEq F]

namespace Internal

/-- Minimal world assumptions shared by all `BytesPrim` proof shards (independent of
`Blake3Spec` and `Blake2bSpec`). -/
structure BytesPrimBaseWorld (world : World F) : Prop where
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
  ixvm : IxVMIOWorld world
  hasFn : ∀ entry ∈ expectedBytesPrimFns (F := F),
    WorldHasFn world entry.1 entry.2.1 entry.2.2

/-- Minimal BLAKE3 contracts required by the fixed-width `BytesPrim::blake3_hash_*` chips. -/
structure HashB3Deps (world : World F) : Prop where
  iv : ∀ {r h h'}, EvalFn world "Blake3::iv" [] h r h' →
    r = vecV Blake3.Pure.iv ∧ h' = h
  compress_init : ∀ {cv : Blake3.Pure.CV} {m : Blake3.Pure.Block} {c : UInt64}
    {len fl : Nat}, len < 256 → fl < 256 → ∀ {r h h'},
    EvalFn world "Blake3::compress_init"
      [vecV cv, vecV m, u64v c, .field (len : F), .field (fl : F)] h r h' →
    r = vecV (Blake3.Pure.compress cv m c len.toUInt32 fl.toUInt32) ∧ h' = h
  pack_digest : ∀ {cv : Blake3.Pure.CV} {r : SourceValue F} {h h' : Heap F},
    EvalFn world "Blake3::pack_digest" [vecV cv] h r h' →
    r = .tuple ((Aiur.Library.Blake3.packDigest F cv).toList.map .field) ∧ h' = h

/-- World extension used by `BytesPrimSpecHash` (independent of `Blake3Spec` and `Blake2bSpec`). -/
structure BytesPrimHashWorld (world : World F) : Prop extends BytesPrimBaseWorld world where
  blake3 : HashB3Deps world

theorem mem_zip_map_iff {α β γ : Type*} {f : α → β} {g : α → γ}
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

theorem eval_constantExpr_tuple_fields {world : World F} {locals : Environment F Nat}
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

theorem evalExit_constantExpr_tuple_fields {world : World F} {locals : Environment F Nat}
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

theorem u8_raw_bit_decomp_of_check {s : Generic.Source F}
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


theorem hasFn_of_mem {world : World F} (w : BytesPrimBaseWorld world)
    (nm : String) (ps : List String) (body : Aiur.Generic.Expr F)
    (hmem : (nm, ps, body) ∈ expectedBytesPrimFns (F := F)) :
    WorldHasFn world nm ps body :=
  w.hasFn (nm, ps, body) hmem

theorem evalExpr_let_tuple3_inv {world : World F} {locals : Environment F Nat}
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

theorem evalExpr_let_tuple2_wild_inv {world : World F} {locals : Environment F Nat}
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

theorem evalExpr_call5_inv {world : World F} {locals : Environment F Nat}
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

theorem evalExpr_call3_inv {world : World F} {locals : Environment F Nat}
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

theorem evalExpr_call4_inv {world : World F} {locals : Environment F Nat}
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

theorem evalExpr_load_inv {world : World F} {locals : Environment F Nat}
    {e : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.load e) h r h') :
    ∃ v, EvalExpr world [] locals e h v h' ∧ loadValue h' v = .ok r := by
  cases ev with | load eve hl => exact ⟨_, eve, hl⟩

theorem evalExpr_array4_inv {world : World F} {locals : Environment F Nat}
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

theorem evalArgs_cons_inv {world : World F} {locals : Environment F Nat}
    {e : Aiur.Generic.Expr F} {es : List (Aiur.Generic.Expr F)}
    {h h' : Heap F} {vs : List (SourceValue F)}
    (ev : EvalArgs world [] locals (e :: es) h vs h') :
    ∃ v vs' hm, EvalExpr world [] locals e h v hm ∧ EvalArgs world [] locals es hm vs' h' ∧
      vs = v :: vs' := by
  cases ev with | cons d rest => exact ⟨_, _, _, d, rest, rfl⟩

theorem evalArgs_nil_inv {world : World F} {locals : Environment F Nat}
    {h h' : Heap F} {vs : List (SourceValue F)}
    (ev : EvalArgs world [] locals [] h vs h') :
    vs = [] ∧ h' = h := by
  cases ev; exact ⟨rfl, rfl⟩

theorem evalExpr_array8_inv {world : World F} {locals : Environment F Nat}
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

theorem evalExpr_array16_inv {world : World F} {locals : Environment F Nat}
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

theorem evalExpr_tuple3_inv {world : World F} {locals : Environment F Nat}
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

theorem evalExpr_tuple4_inv {world : World F} {locals : Environment F Nat}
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

theorem eval_var_eq {world : World F} {locals : Environment F Nat}
    {nm : String} {v r : SourceValue F} {h h' : Heap F}
    (hf : locals.find? (·.1 == nm) = some (nm, v))
    (ev : EvalExpr world [] locals (.var nm) h r h') :
    r = v ∧ h' = h := by
  obtain ⟨hl, rfl⟩ := evalExpr_var_inv ev
  rw [hf] at hl; injection hl with hp; injection hp with _ hv
  exact ⟨hv.symm, rfl⟩

theorem eval_var_symm {world : World F} {locals : Environment F Nat}
    {nm : String} {v r : SourceValue F} {h h' : Heap F}
    (hf : locals.find? (·.1 == nm) = some (nm, v))
    (ev : EvalExpr world [] locals (.var nm) h r h') :
    v = r ∧ h = h' := by
  obtain ⟨rfl, rfl⟩ := eval_var_eq hf ev; exact ⟨rfl, rfl⟩

theorem eval_lit_symm {world : World F} {locals : Environment F Nat}
    {x : F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.literal x) h r h') :
    .field x = r ∧ h = h' := by
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev; exact ⟨rfl, rfl⟩

theorem eval_idx_var {world : World F} {locals : Environment F Nat}
    {nm : String} {vs : List (SourceValue F)} {i : Nat} {v r : SourceValue F} {h h' : Heap F}
    (hf : locals.find? (·.1 == nm) = some (nm, .tuple vs))
    (hg : vs[i]? = some v)
    (ev : EvalExpr world [] locals (.index (.var nm) i) h r h') :
    r = v ∧ h' = h := by
  obtain ⟨vt, evt, hproj⟩ := evalExpr_index_inv ev
  obtain ⟨rfl, rfl⟩ := eval_var_eq hf evt
  simp only [projectValue, hg, pure, Except.pure, Except.ok.injEq] at hproj
  exact ⟨hproj.symm, rfl⟩

theorem eval_u8Idx_addr {world : World F} (w : BytesPrimBaseWorld world)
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

theorem eval_pack7_addr {world : World F} (w : BytesPrimBaseWorld world)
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

theorem eval_pack3_addr {world : World F} (w : BytesPrimBaseWorld world)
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

theorem eval_match_lit_wild_inv {world : World F} {locals : Environment F Nat}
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
theorem load_addressRef {h : Heap F} {addr : Aiur.Library.Bytes.Address}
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


end Internal

/-! ### 4.1 `BytesPrim::word_to_u8s` and `BytesPrim::cons4_u8` -/

theorem eval_word_to_u8s_base {world : World F} (w : BytesPrimBaseWorld world)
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


namespace Internal

theorem evalExpr_store_listCons_u8 {world : World F} {locals : Environment F Nat}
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

theorem evalExpr_store_listNil_u8 {world : World F} {locals : Environment F Nat}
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


end Internal

theorem eval_cons4_u8_base {world : World F} (w : BytesPrimBaseWorld world)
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


namespace Internal

theorem cvBytes_getElem (cv : Vector UInt32 8) (i : Nat) (hi : i < 32) :
    (Blake3.Pure.cvBytes cv)[i]'hi = (Blake3.Pure.wordBytes cv[i / 4])[i % 4] := by
  simpa [Fin.getElem_fin] using Aiur.Library.Blake3.digest_bytes_spec cv ⟨i, hi⟩


theorem cvBytes_vec8_toList (u0 u1 u2 u3 u4 u5 u6 u7 : UInt32) :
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

theorem eval_unpackDigestStep {world : World F} (w : BytesPrimBaseWorld world)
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
  obtain ⟨rfl, u, hv, rfl⟩ := eval_word_to_u8s_base w hcal
  exact ⟨u, hv, evBody⟩

theorem eval_unpackDigest8 {world : World F} (w : BytesPrimBaseWorld world)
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

theorem eval_idx_wv {world : World F} {locals : Environment F Nat}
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


theorem find?_head {α : Type} {k : String} {v : α} {rest : List (String × α)} :
    ((k, v) :: rest).find? (·.1 == k) = some (k, v) := by
  simp [List.find?]

theorem find?_tail {α : Type} {k k' : String} {v : α} {rest : List (String × α)}
    (hne : (k' == k) = false) :
    ((k', v) :: rest).find? (·.1 == k) = rest.find? (·.1 == k) := by
  simp [List.find?, hne]

local macro "solve_find" : tactic =>
  `(tactic| (
    try simp only [List.zip_cons_cons, List.zip_nil_right, List.cons_append, List.nil_append]
    first
    | rfl
    | ((repeat (rw [find?_tail]; swap; decide)); exact find?_head)))

def wordPV {F : Type} [Field F] (w : UInt64) : SourceValue F :=
  .tuple [.field ((w.toUInt32.toNat : Nat) : F),
          .field (((w >>> 32).toUInt32.toNat : Nat) : F)]

/-- Packed 16-word `BLAKE2b` message block `[[lo32, hi32]; 16]`. -/
def block128PV {F : Type} [Field F] (m : Cryptix.CertiBlake2b.Block) : SourceValue F :=
  .tuple [wordPV m.m0, wordPV m.m1, wordPV m.m2, wordPV m.m3,
          wordPV m.m4, wordPV m.m5, wordPV m.m6, wordPV m.m7,
          wordPV m.m8, wordPV m.m9, wordPV m.m10, wordPV m.m11,
          wordPV m.m12, wordPV m.m13, wordPV m.m14, wordPV m.m15]

/-- Packed 16-word `BLAKE2b` state split into `(va: [WordP; 4], vb: [U64; 4], vc: [WordP; 4], vd: [U64; 4])`. -/
def state4PV {F : Type} [Field F] (s : Cryptix.CertiBlake2b.State) : SourceValue F :=
  .tuple
    [ .tuple [wordPV s.v0, wordPV s.v1, wordPV s.v2, wordPV s.v3]
    , .tuple [u64v s.v4, u64v s.v5, u64v s.v6, u64v s.v7]
    , .tuple [wordPV s.v8, wordPV s.v9, wordPV s.v10, wordPV s.v11]
    , .tuple [u64v s.v12, u64v s.v13, u64v s.v14, u64v s.v15] ]

theorem u64OfU32Pair_toUInt32 (lo hi : UInt32) :
    (u64OfU32Pair lo hi).toUInt32 = lo := by
  apply UInt32.toNat_inj.mp
  unfold u64OfU32Pair
  have hlo := lo.toNat_lt
  have hhi := hi.toNat_lt
  simp only [UInt64.toUInt32_toNat, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega : lo.toNat + 4294967296 * hi.toNat < 2 ^ 64)]
  omega

theorem u64OfU32Pair_hi32 (lo hi : UInt32) :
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
theorem wordPV_u64OfU32Pair (lo hi : UInt32) :
    (wordPV (u64OfU32Pair lo hi) : SourceValue F) =
      .tuple [.field (lo.toNat : F), .field (hi.toNat : F)] := by
  simp only [wordPV, u64OfU32Pair_toUInt32, u64OfU32Pair_hi32]

theorem evalExpr_let_tuple4_inv {world : World F} {locals : Environment F Nat}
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

theorem evalExpr_call6_inv {world : World F} {locals : Environment F Nat}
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

theorem evalExpr_call7_inv {world : World F} {locals : Environment F Nat}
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

theorem evalExpr_call8_inv {world : World F} {locals : Environment F Nat}
    {nm : String} {e0 e1 e2 e3 e4 e5 e6 e7 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call nm (some []) [e0, e1, e2, e3, e4, e5, e6, e7]) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 h1 h2 h3 h4 h5 h6 h7 h8,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 h2 ∧
      EvalExpr world [] locals e2 h2 v2 h3 ∧
      EvalExpr world [] locals e3 h3 v3 h4 ∧
      EvalExpr world [] locals e4 h4 v4 h5 ∧
      EvalExpr world [] locals e5 h5 v5 h6 ∧
      EvalExpr world [] locals e6 h6 v6 h7 ∧
      EvalExpr world [] locals e7 h7 v7 h8 ∧
      EvalFn world nm [v0, v1, v2, v3, v4, v5, v6, v7] h8 r h' := by
  obtain ⟨vs, hm, hargs, hcal⟩ := evalExpr_call_inv ev
  cases hargs with | cons ev0 t1 =>
  cases t1 with | cons ev1 t2 =>
  cases t2 with | cons ev2 t3 =>
  cases t3 with | cons ev3 t4 =>
  cases t4 with | cons ev4 t5 =>
  cases t5 with | cons ev5 t6 =>
  cases t6 with | cons ev6 t7 =>
  cases t7 with | cons ev7 t8 =>
  cases t8
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, hcal⟩

theorem evalExpr_call9_inv {world : World F} {locals : Environment F Nat}
    {nm : String} {e0 e1 e2 e3 e4 e5 e6 e7 e8 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call nm (some []) [e0, e1, e2, e3, e4, e5, e6, e7, e8]) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 v8 h1 h2 h3 h4 h5 h6 h7 h8 h9,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 h2 ∧
      EvalExpr world [] locals e2 h2 v2 h3 ∧
      EvalExpr world [] locals e3 h3 v3 h4 ∧
      EvalExpr world [] locals e4 h4 v4 h5 ∧
      EvalExpr world [] locals e5 h5 v5 h6 ∧
      EvalExpr world [] locals e6 h6 v6 h7 ∧
      EvalExpr world [] locals e7 h7 v7 h8 ∧
      EvalExpr world [] locals e8 h8 v8 h9 ∧
      EvalFn world nm [v0, v1, v2, v3, v4, v5, v6, v7, v8] h9 r h' := by
  obtain ⟨vs, hm, hargs, hcal⟩ := evalExpr_call_inv ev
  cases hargs with | cons ev0 t1 =>
  cases t1 with | cons ev1 t2 =>
  cases t2 with | cons ev2 t3 =>
  cases t3 with | cons ev3 t4 =>
  cases t4 with | cons ev4 t5 =>
  cases t5 with | cons ev5 t6 =>
  cases t6 with | cons ev6 t7 =>
  cases t7 with | cons ev7 t8 =>
  cases t8 with | cons ev8 t9 =>
  cases t9
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, hcal⟩

theorem evalExpr_call12_inv {world : World F} {locals : Environment F Nat}
    {nm : String} {e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (.call nm (some []) [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12,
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
      EvalFn world nm [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] h12 r h' := by
  obtain ⟨vs, hm, hargs, hcal⟩ := evalExpr_call_inv ev
  cases hargs with | cons ev0 t1 =>
  cases t1 with | cons ev1 t2 =>
  cases t2 with | cons ev2 t3 =>
  cases t3 with | cons ev3 t4 =>
  cases t4 with | cons ev4 t5 =>
  cases t5 with | cons ev5 t6 =>
  cases t6 with | cons ev6 t7 =>
  cases t7 with | cons ev7 t8 =>
  cases t8 with | cons ev8 t9 =>
  cases t9 with | cons ev9 t10 =>
  cases t10 with | cons ev10 t11 =>
  cases t11 with | cons ev11 t12 =>
  cases t12
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _,
    ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9, ev10, ev11, hcal⟩

theorem eval_b2p_permM_base {world : World F} {locals : Environment F Nat}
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

theorem evalExpr_array3_inv {world : World F} {locals : Environment F Nat}
    {e0 e1 e2 : Aiur.Generic.Expr F} {h h' : Heap F} {v : SourceValue F}
    (ev : EvalExpr world [] locals (.array [e0, e1, e2]) h v h') :
    ∃ v0 v1 v2 h1 h2,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 h2 ∧
      EvalExpr world [] locals e2 h2 v2 h' ∧
      v = .tuple [v0, v1, v2] := by
  cases ev with
  | array ea =>
    cases ea with
    | cons d0 t1 => cases t1 with
      | cons d1 t2 => cases t2 with
        | cons d2 t3 => cases t3 with
          | nil => exact ⟨_, _, _, _, _, d0, d1, d2, rfl⟩

theorem evalExpr_array2_inv {world : World F} {locals : Environment F Nat}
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

theorem eval_b2p_idx_u64v {world : World F} {locals : Environment F Nat}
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

theorem eval_b2p_pack4 {world : World F} (w : BytesPrimBaseWorld world)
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

theorem eval_b2p_xorStep {world : World F} (fc : FieldCompatible F) (w : BytesPrimBaseWorld world)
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

theorem eval_b2p_xorStepVar {world : World F} (fc : FieldCompatible F) (w : BytesPrimBaseWorld world)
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

/-- Contract of `BytesPrim::b2p_round` (single packed BLAKE2b round over permuted block `m`). -/
def B2Round1Contract (world : World F) : Prop :=
  ∀ {s : Cryptix.CertiBlake2b.State} {m : Cryptix.CertiBlake2b.Block}
    {h h' : Heap F} {r : SourceValue F},
    EvalFn world "BytesPrim::b2p_round"
      [ .tuple [wordPV s.v0, wordPV s.v1, wordPV s.v2, wordPV s.v3]
      , .tuple [u64v s.v4, u64v s.v5, u64v s.v6, u64v s.v7]
      , .tuple [wordPV s.v8, wordPV s.v9, wordPV s.v10, wordPV s.v11]
      , .tuple [u64v s.v12, u64v s.v13, u64v s.v14, u64v s.v15]
      , block128PV m ] h r h' →
    r = state4PV (Cryptix.CertiBlake2b.roundDiag (Cryptix.CertiBlake2b.roundCol s m) m) ∧ h' = h

/-- Contract of `BytesPrim::blake2b_round3_sel` (3 unrolled packed BLAKE2b rounds with 4-way
one-hot phase selector `(s0, s1, s2) ∈ {(1,0,0), (0,1,0), (0,0,1), (0,0,0)}` indexing rounds
`0..2`, `3..5`, `6..8`, `9..11` over a single unpermuted message block `m`). -/
def B2Round3SelContract (world : World F) : Prop :=
  ∀ {s : Cryptix.CertiBlake2b.State} {m : Cryptix.CertiBlake2b.Block}
    {s0F s1F s2F : F} {h h' : Heap F} {r : SourceValue F},
    EvalFn world "BytesPrim::blake2b_round3_sel"
      [ .tuple [wordPV s.v0, wordPV s.v1, wordPV s.v2, wordPV s.v3]
      , .tuple [u64v s.v4, u64v s.v5, u64v s.v6, u64v s.v7]
      , .tuple [wordPV s.v8, wordPV s.v9, wordPV s.v10, wordPV s.v11]
      , .tuple [u64v s.v12, u64v s.v13, u64v s.v14, u64v s.v15]
      , block128PV m, .field s0F, .field s1F, .field s2F ] h r h' →
    h' = h ∧
    ((s0F = 1 ∧ s1F = 0 ∧ s2F = 0 ∧
      r = state4PV (Cryptix.CertiBlake2b.round 2
        (Cryptix.CertiBlake2b.round 1 (Cryptix.CertiBlake2b.round 0 s m) m) m)) ∨
     (s0F = 0 ∧ s1F = 1 ∧ s2F = 0 ∧
      r = state4PV (Cryptix.CertiBlake2b.round 5
        (Cryptix.CertiBlake2b.round 4 (Cryptix.CertiBlake2b.round 3 s m) m) m)) ∨
     (s0F = 0 ∧ s1F = 0 ∧ s2F = 1 ∧
      r = state4PV (Cryptix.CertiBlake2b.round 8
        (Cryptix.CertiBlake2b.round 7 (Cryptix.CertiBlake2b.round 6 s m) m) m)) ∨
     (s0F = 0 ∧ s1F = 0 ∧ s2F = 0 ∧
      r = state4PV (Cryptix.CertiBlake2b.round 11
        (Cryptix.CertiBlake2b.round 10 (Cryptix.CertiBlake2b.round 9 s m) m) m)))

/-- Contract of `BytesPrim::blake2b_round6_sel` (6 unrolled packed BLAKE2b rounds with 2-way
boolean phase selector `s0 ∈ {1, 0}` indexing rounds `0..5` and `6..11` over a single
unpermuted message block `m`). -/
def B2Round6SelContract (world : World F) : Prop :=
  ∀ {s : Cryptix.CertiBlake2b.State} {m : Cryptix.CertiBlake2b.Block}
    {s0F : F} {h h' : Heap F} {r : SourceValue F},
    EvalFn world "BytesPrim::blake2b_round6_sel"
      [ .tuple [wordPV s.v0, wordPV s.v1, wordPV s.v2, wordPV s.v3]
      , .tuple [u64v s.v4, u64v s.v5, u64v s.v6, u64v s.v7]
      , .tuple [wordPV s.v8, wordPV s.v9, wordPV s.v10, wordPV s.v11]
      , .tuple [u64v s.v12, u64v s.v13, u64v s.v14, u64v s.v15]
      , block128PV m, .field s0F ] h r h' →
    h' = h ∧
    ((s0F = 1 ∧
      r = state4PV (Cryptix.CertiBlake2b.round 5
        (Cryptix.CertiBlake2b.round 4
          (Cryptix.CertiBlake2b.round 3
            (Cryptix.CertiBlake2b.round 2
              (Cryptix.CertiBlake2b.round 1
                (Cryptix.CertiBlake2b.round 0 s m) m) m) m) m) m)) ∨
     (s0F = 0 ∧
      r = state4PV (Cryptix.CertiBlake2b.round 11
        (Cryptix.CertiBlake2b.round 10
          (Cryptix.CertiBlake2b.round 9
            (Cryptix.CertiBlake2b.round 8
              (Cryptix.CertiBlake2b.round 7
                (Cryptix.CertiBlake2b.round 6 s m) m) m) m) m) m)))

/-- Contract of `BytesPrim::blake2b_round3`, enabling `BytesPrimSpecB2Round` and
`BytesPrimSpecB2` to compile in parallel. -/
def B2Round3Contract (world : World F) : Prop :=
  ∀ {s : Cryptix.CertiBlake2b.State} {m0 m1 m2 : Cryptix.CertiBlake2b.Block}
    {h h' : Heap F} {r : SourceValue F},
    EvalFn world "BytesPrim::blake2b_round3"
      [ .tuple [wordPV s.v0, wordPV s.v1, wordPV s.v2, wordPV s.v3]
      , .tuple [u64v s.v4, u64v s.v5, u64v s.v6, u64v s.v7]
      , .tuple [wordPV s.v8, wordPV s.v9, wordPV s.v10, wordPV s.v11]
      , .tuple [u64v s.v12, u64v s.v13, u64v s.v14, u64v s.v15]
      , block128PV m0, block128PV m1, block128PV m2 ] h r h' →
    let s1 := Cryptix.CertiBlake2b.roundDiag (Cryptix.CertiBlake2b.roundCol s m0) m0
    let s2 := Cryptix.CertiBlake2b.roundDiag (Cryptix.CertiBlake2b.roundCol s1 m1) m1
    let s3 := Cryptix.CertiBlake2b.roundDiag (Cryptix.CertiBlake2b.roundCol s2 m2) m2
    r = state4PV s3 ∧ h' = h

/-- Contract of `BytesPrim::blake2b_round4` (4 unrolled packed BLAKE2b rounds with 3-way
one-hot phase selector `(s0, s1) ∈ {(1,0), (0,1), (0,0)}` indexing rounds `0..3`, `4..7`,
`8..11` over a single unpermuted message block `m`), enabling `BytesPrimSpecB2Round` and
`BytesPrimSpecB2` to compile in parallel. -/
def B2Round4Contract (world : World F) : Prop :=
  ∀ {s : Cryptix.CertiBlake2b.State} {m : Cryptix.CertiBlake2b.Block}
    {s0F s1F : F} {h h' : Heap F} {r : SourceValue F},
    EvalFn world "BytesPrim::blake2b_round4"
      [ .tuple [wordPV s.v0, wordPV s.v1, wordPV s.v2, wordPV s.v3]
      , .tuple [u64v s.v4, u64v s.v5, u64v s.v6, u64v s.v7]
      , .tuple [wordPV s.v8, wordPV s.v9, wordPV s.v10, wordPV s.v11]
      , .tuple [u64v s.v12, u64v s.v13, u64v s.v14, u64v s.v15]
      , block128PV m, .field s0F, .field s1F ] h r h' →
    h' = h ∧
    ((s0F = 1 ∧ s1F = 0 ∧
      r = state4PV (Cryptix.CertiBlake2b.round 3
        (Cryptix.CertiBlake2b.round 2
          (Cryptix.CertiBlake2b.round 1
            (Cryptix.CertiBlake2b.round 0 s m) m) m) m)) ∨
     (s0F = 0 ∧ s1F = 1 ∧
      r = state4PV (Cryptix.CertiBlake2b.round 7
        (Cryptix.CertiBlake2b.round 6
          (Cryptix.CertiBlake2b.round 5
            (Cryptix.CertiBlake2b.round 4 s m) m) m) m)) ∨
     (s0F = 0 ∧ s1F = 0 ∧
      r = state4PV (Cryptix.CertiBlake2b.round 11
        (Cryptix.CertiBlake2b.round 10
          (Cryptix.CertiBlake2b.round 9
            (Cryptix.CertiBlake2b.round 8 s m) m) m) m)))

/-- Contract of `BytesPrim::words8_to_u64x4`, allowing `BytesPrimSpecCore` and
`BytesPrimSpecB2` to compile in parallel. -/
def Words8ToU64x4Contract (world : World F) : Prop :=
  ∀ {v0 v1 v2 v3 v4 v5 v6 v7 r : SourceValue F} {h h' : Heap F},
    EvalFn world "BytesPrim::words8_to_u64x4"
      [.tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h' →
    h' = h ∧ ∃ ws : Vector UInt32 8,
      .tuple [v0, v1, v2, v3, v4, v5, v6, v7] = digestWordsVal ws ∧
      r = .tuple [ u64v (u64OfU32Pair ws[0] ws[1])
                 , u64v (u64OfU32Pair ws[2] ws[3])
                 , u64v (u64OfU32Pair ws[4] ws[5])
                 , u64v (u64OfU32Pair ws[6] ws[7]) ]

/-- Contract of `BytesPrim::words8_to_wordp4`, allowing `BytesPrimSpecCore` and
`BytesPrimSpecB2` to compile in parallel. -/
def Words8ToWordP4Contract (world : World F) : Prop :=
  ∀ {v0 v1 v2 v3 v4 v5 v6 v7 r : SourceValue F} {h h' : Heap F},
    EvalFn world "BytesPrim::words8_to_wordp4"
      [.tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h' →
    h' = h ∧ ∃ ws : Vector UInt32 8,
      .tuple [v0, v1, v2, v3, v4, v5, v6, v7] = digestWordsVal ws ∧
      r = .tuple [ wordPV (u64OfU32Pair ws[0] ws[1])
                 , wordPV (u64OfU32Pair ws[2] ws[3])
                 , wordPV (u64OfU32Pair ws[4] ws[5])
                 , wordPV (u64OfU32Pair ws[6] ws[7]) ]

end Internal


end BaseSoundness

end IxCC.AiurBackend.BytesPrimSpec
