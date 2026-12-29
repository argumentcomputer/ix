import IxCCAiur.BytesPrimSpecB2RoundCore
import Batteries.Tactic.OpenPrivate

/-! # Operational `EvalFn` Contracts for Packed `WordP` BLAKE2b Round Primitives Plain Rounds (`IxCCAiur.BytesPrimSpecB2RoundPlain`) -/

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

open IxCC.AiurBackend.Blake2bSpec
  (digest64V block128V Blake2b512LibraryWorld Blake2b512Contracts
   checkBlake2b512Functions checkBlake2b512World blake2b512LibraryWorld_of_check
   eval_u64_xor eval_iv
   u64OfBytes u64OfBytes_toNat u64b_u64OfBytes u64v_ofBytes
   u64_lo32_toNat u64_hi32_toNat u64_lo_hi_decomp u64_xor_bytes
   u64_rotr32_bytes u64_rotr24_bytes u64_rotr16_bytes u64_rotr63_bytes
   join7b join7b_toNat u64_add3_sound u64_add2_sound)

open Internal
open private mulE divE constrainEqE pack4U8Vars pack7U8Vars listNilE listConsE listNilP listConsP u8Idx pack7Expr pack3Expr pack4WordExpr wordToU8sBody cons4U8Body addrEqTailBody addrEqBody digestWordsEqAux digestWordsEqBody byteCrumbs4Body wVar rwVar bVar sVar letUnpackDigest digestToAddrBody addrToDigestBody prependDigestBody digestToStreamBody addrToStreamBody packRevAux packRevExpr take7Aux take7Body bytesEq8Body u64ToLeBody u64FromLeBody u64ToStreamBody u64FromStreamBody u32Of4 z8Expr blake3HashLeaf33Body blake3HashNode65B0Body blake3HashNode65Body blake3HashProj38Body blake3HashProj39Body blake3HashProjBody words8ToU64x4Body words8ToWordP4Body b2pAdd3XorRotrBody b2pAdd3XorRotr32Body b2pAdd3XorRotr16Body b2pAdd3SelXorRotrBody b2pAdd3SelXorRotr32Body b2pAdd3SelXorRotr16Body b2pAdd3Sel4XorRotrBody b2pAdd3Sel4XorRotr32Body b2pAdd3Sel4XorRotr16Body b2pAdd2XorRotr24Body b2pAdd2XorRotr63Body b2pGFnBody b2pRoundBody b2pGSelFnBody b2pRoundSelBody b2pGSel4FnBody b2pRoundSel4Body blake2bRound3Body blake2bRound4Body blake2bRound3SelBody blake2bRound6SelBody b2pXorWordPU64Body b2pPermM b2pConstU64 b2pMuxByte b2pMuxIv6Body b2pXorIvField7Body b2pXorConstU64 b2m16Compress64Body pack16BytesModBody toFieldExpr isPlainExpr_toFieldExpr checkFnBody from IxCCAiur.BytesPrimCore

section B2RoundSoundness

variable {F : Type} [Field F] [DecidableEq F]

local macro "solve_find" : tactic =>
  `(tactic| (
    try simp only [List.zip_cons_cons, List.zip_nil_right, List.cons_append, List.nil_append]
    first
    | rfl
    | ((repeat (rw [find?_tail]; swap; decide)); exact find?_head)))

private theorem eval_b2p_add3_rotr_core {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimB2RoundWorld world) {a b x d : UInt64}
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
  have k1 := evalExpr_let_bind_step ev (fun evSLo => by
    obtain ⟨_, _, _, evAB, evX0, opA2⟩ := evalExpr_binary_inv evSLo
    obtain ⟨_, _, _, evA0, evBLo, opA1⟩ := evalExpr_binary_inv evAB
    obtain ⟨rfl, rfl⟩ := eval_idx_var find?_head rfl evA0
    obtain ⟨_, _, evBV, calBLo⟩ := evalExpr_call1_inv evBLo
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evBV
    obtain ⟨rfl, rfl⟩ := w.blake2b.lo32 calBLo
    obtain rfl := binop_add opA1
    obtain ⟨rfl, rfl⟩ := eval_idx_var hx0 rfl evX0
    obtain rfl := binop_add opA2
    exact ⟨rfl, rfl⟩)
  clear ev
  -- raw_lo
  obtain ⟨rawLoV, k2⟩ := evalExpr_let_hint_step k1 (fun evHLo => by
    obtain ⟨_, rfl⟩ := eval_var_symm find?_head evHLo
    rfl)
  clear k1
  -- xor_check_right 0..3
  obtain ⟨r0, k3⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (hfindD [_, _] (by simp)) find?_head k2
  clear k2
  obtain ⟨r1, k4⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (hfindD [_, _, _, _] (by simp)) (by solve_find) k3
  clear k3
  obtain ⟨r2, k5⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (hfindD [_, _, _, _, _, _] (by simp)) (by solve_find) k4
  clear k4
  obtain ⟨r3, k6⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (hfindD [_, _, _, _, _, _, _, _] (by simp)) (by solve_find) k5
  clear k5
  -- res_lo
  have k7 := evalExpr_let_bind_step k6 (fun evResLo => by
    obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w.toBytesPrimBaseWorld (by solve_find) (by solve_find) (by solve_find) (by solve_find) evResLo
    exact ⟨rfl, rfl⟩)
  clear k6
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
  have k9 := evalExpr_let_bind_step k8 (fun evSHi => by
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
    exact ⟨rfl, rfl⟩)
  clear k8
  -- raw_hi
  obtain ⟨rawHiV, k10⟩ := evalExpr_let_hint_step k9 (fun evHHi => by
    obtain ⟨_, rfl⟩ := eval_var_symm find?_head evHHi
    rfl)
  clear k9
  -- xor_check_right 4..7
  obtain ⟨r4, k11⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide)
    (hfindD [_, _, _, _, _, _, _, _, _, _, _, _, _, _] (by simp)) find?_head k10
  obtain ⟨r5, k12⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide)
    (hfindD [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] (by simp)) (by solve_find) k11
  obtain ⟨r6, k13⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide)
    (hfindD [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] (by simp)) (by solve_find) k12
  obtain ⟨r7, k14⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide)
    (hfindD [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] (by simp)) (by solve_find) k13
  -- res_hi
  have k15 := evalExpr_let_bind_step k14 (fun evResHi => by
    obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w.toBytesPrimBaseWorld (by solve_find) (by solve_find) (by solve_find) (by solve_find) evResHi
    exact ⟨rfl, rfl⟩)
  clear k14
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
  clear k16
  obtain ⟨_, _, _, evRL, evRH, rfl⟩ := evalExpr_array2_inv ev1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evRL
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evRH
  refine ⟨r0, r1, r2, r3, r4, r5, r6, r7, v2, rawLoV, rawHiV, _, _, _, _, _, _, hadd3, ?_, ev2⟩
  simp only [wordPV, ← hadd3, hresLoNat, hresHiNat]

private theorem eval_b2p_add3_rotr32 {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimB2RoundWorld world) {a b x d : UInt64} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::b2p_add3_rotr32" [wordPV a, u64v b, wordPV x, u64v d] h r h') :
    r = .tuple [wordPV (a + b + x), u64v (Cryptix.CertiBlake2b.rotR64 (d ^^^ (a + b + x)) 32)] ∧
    h' = h := by
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::b2p_add3_rotr32" ["a", "b", "x", "d"]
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
    (w : BytesPrimB2RoundWorld world) {a b y d : UInt64} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::b2p_add3_rotr16" [wordPV a, u64v b, wordPV y, u64v d] h r h') :
    r = .tuple [wordPV (a + b + y), u64v (Cryptix.CertiBlake2b.rotR64 (d ^^^ (a + b + y)) 16)] ∧
    h' = h := by
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::b2p_add3_rotr16" ["a", "b", "y", "d"]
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


private theorem eval_b2p_g_fn {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimB2RoundWorld world) {a b c d x y : UInt64} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::b2p_g_fn"
      [wordPV a, u64v b, wordPV c, u64v d, wordPV x, wordPV y] h r h') :
    let m := Cryptix.CertiBlake2b.mix a b c d x y
    r = .tuple [wordPV m.1, u64v m.2.1, wordPV m.2.2.1, u64v m.2.2.2] ∧ h' = h := by
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::b2p_g_fn" ["a", "b", "c", "d", "x", "y"]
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
    (w : BytesPrimB2RoundWorld world) {s : Cryptix.CertiBlake2b.State} {m : Cryptix.CertiBlake2b.Block}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::b2p_round"
      [ .tuple [wordPV s.v0, wordPV s.v1, wordPV s.v2, wordPV s.v3]
      , .tuple [u64v s.v4, u64v s.v5, u64v s.v6, u64v s.v7]
      , .tuple [wordPV s.v8, wordPV s.v9, wordPV s.v10, wordPV s.v11]
      , .tuple [u64v s.v12, u64v s.v13, u64v s.v14, u64v s.v15]
      , block128PV m ] h r h') :
    r = state4PV (Cryptix.CertiBlake2b.roundDiag (Cryptix.CertiBlake2b.roundCol s m) m) ∧
    h' = h := by
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::b2p_round" ["va", "vb", "vc", "vd", "m"]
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
  clear body
  have k2 := hCol (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl rfl rfl rfl rfl k1
  clear k1
  have k3 := hCol (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl rfl rfl rfl rfl k2
  clear k2
  have k4 := hCol (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl rfl rfl rfl rfl k3
  clear k3
  have k5 := hDiag (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl k4
  clear k4
  have k6 := hDiag (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl k5
  clear k5
  have k7 := hDiag (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl k6
  clear k6
  have k8 := hDiag (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl k7
  clear k7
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

theorem eval_blake2b_round3_base {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimB2RoundWorld world) {s : Cryptix.CertiBlake2b.State}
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
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::blake2b_round3"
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


theorem eval_b2p_round_base {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimB2RoundWorld world) : B2Round1Contract world :=
  fun ev => eval_b2p_round fc w ev

end B2RoundSoundness

end IxCC.AiurBackend.BytesPrimSpec
