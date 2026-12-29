import IxCCAiur.BytesPrimSpecBase
import IxCCAiur.Blake2bSpec
import Batteries.Tactic.OpenPrivate

/-! # Operational `EvalFn` Contracts for Packed `WordP` `BytesPrim::blake2b_round3` (`IxCCAiur.BytesPrimSpecB2Round`) -/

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

namespace Internal

structure BytesPrimB2RoundWorld (world : World F) : Prop extends BytesPrimBaseWorld world where
  blake2b : Blake2b512Contracts world

end Internal

local macro "solve_find" : tactic =>
  `(tactic| (
    try simp only [List.zip_cons_cons, List.zip_nil_right, List.cons_append, List.nil_append]
    (repeat (rw [find?_tail]; swap; decide))
    exact find?_head))

private theorem eval_b2p_xorSplit7Step {world : World F} (fc : FieldCompatible F) (w : BytesPrimBaseWorld world)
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
  obtain ⟨r0, k3⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (hfindD [_, _] (by simp)) find?_head k2
  obtain ⟨r1, k4⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (hfindD [_, _, _, _] (by simp)) (by solve_find) k3
  obtain ⟨r2, k5⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (hfindD [_, _, _, _, _, _] (by simp)) (by solve_find) k4
  obtain ⟨r3, k6⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (hfindD [_, _, _, _, _, _, _, _] (by simp)) (by solve_find) k5
  -- res_lo
  obtain ⟨vResLo, _, evResLo, k7⟩ := evalExpr_let_bind_inv k6
  obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w.toBytesPrimBaseWorld (by solve_find) (by solve_find) (by solve_find) (by solve_find) evResLo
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
  obtain ⟨r4, k11⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide)
    (hfindD [_, _, _, _, _, _, _, _, _, _, _, _, _, _] (by simp)) find?_head k10
  obtain ⟨r5, k12⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide)
    (hfindD [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] (by simp)) (by solve_find) k11
  obtain ⟨r6, k13⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide)
    (hfindD [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] (by simp)) (by solve_find) k12
  obtain ⟨r7, k14⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide)
    (hfindD [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] (by simp)) (by solve_find) k13
  -- res_hi
  obtain ⟨vResHi, _, evResHi, k15⟩ := evalExpr_let_bind_inv k14
  obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w.toBytesPrimBaseWorld (by solve_find) (by solve_find) (by solve_find) (by solve_find) evResHi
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

private theorem eval_b2p_add2_rotr24 {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimB2RoundWorld world) {c d b : UInt64} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::b2p_add2_rotr24" [wordPV c, u64v d, u64v b] h r h') :
    r = .tuple [wordPV (c + d), u64v (Cryptix.CertiBlake2b.rotR64 (b ^^^ (c + d)) 24)] ∧
    h' = h := by
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::b2p_add2_rotr24" ["c", "d", "b"]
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
  obtain ⟨r0, k3⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) find?_head k2
  obtain ⟨r1, k4⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k3
  obtain ⟨r2, k5⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k4
  obtain ⟨r3, k6⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k5
  obtain ⟨_, _, evResLo, k7⟩ := evalExpr_let_bind_inv k6
  obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w.toBytesPrimBaseWorld (by solve_find) (by solve_find) (by solve_find) (by solve_find) evResLo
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
  obtain ⟨r4, k11⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) find?_head k10
  obtain ⟨r5, k12⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k11
  obtain ⟨r6, k13⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k12
  obtain ⟨r7, k14⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k13
  obtain ⟨_, _, evResHi, k15⟩ := evalExpr_let_bind_inv k14
  obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w.toBytesPrimBaseWorld (by solve_find) (by solve_find) (by solve_find) (by solve_find) evResHi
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
    (w : BytesPrimB2RoundWorld world) {c d b : UInt64} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::b2p_add2_rotr63" [wordPV c, u64v d, u64v b] h r h') :
    r = .tuple [wordPV (c + d), u64v (Cryptix.CertiBlake2b.rotR64 (b ^^^ (c + d)) 63)] ∧
    h' = h := by
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::b2p_add2_rotr63" ["c", "d", "b"]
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
  obtain ⟨r0, k3⟩ := eval_b2p_xorSplit7Step fc w.toBytesPrimBaseWorld (by decide) (by solve_find) find?_head k2
  obtain ⟨r1, k4⟩ := eval_b2p_xorSplit7Step fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k3
  obtain ⟨r2, k5⟩ := eval_b2p_xorSplit7Step fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k4
  obtain ⟨r3, k6⟩ := eval_b2p_xorSplit7Step fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k5
  obtain ⟨_, _, evResLo, k7⟩ := evalExpr_let_bind_inv k6
  obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w.toBytesPrimBaseWorld (by solve_find) (by solve_find) (by solve_find) (by solve_find) evResLo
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
  obtain ⟨r4, k11⟩ := eval_b2p_xorSplit7Step fc w.toBytesPrimBaseWorld (by decide) (by solve_find) find?_head k10
  obtain ⟨r5, k12⟩ := eval_b2p_xorSplit7Step fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k11
  obtain ⟨r6, k13⟩ := eval_b2p_xorSplit7Step fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k12
  obtain ⟨r7, k14⟩ := eval_b2p_xorSplit7Step fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k13
  obtain ⟨_, _, evResHi, k15⟩ := evalExpr_let_bind_inv k14
  obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w.toBytesPrimBaseWorld (by solve_find) (by solve_find) (by solve_find) (by solve_find) evResHi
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

private def sel3 {α : Type} (phase : Fin 3) (a b c : α) : α :=
  match phase with
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

private def selS0 (phase : Fin 3) : F :=
  match phase with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0

private def selS1 (phase : Fin 3) : F :=
  match phase with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0

private theorem eval_b2p_sel_key {world : World F} {locals : Environment F Nat}
    {n0 n1 n2 : String} {s0F s1F s2F v0F v1F v2F : F} {h h' : Heap F} {r : SourceValue F}
    (hs0 : locals.find? (·.1 == "s0") = some ("s0", .field s0F))
    (hs1 : locals.find? (·.1 == "s1") = some ("s1", .field s1F))
    (hs2 : locals.find? (·.1 == "s2") = some ("s2", .field s2F))
    (h0 : locals.find? (·.1 == n0) = some (n0, .field v0F))
    (h1 : locals.find? (·.1 == n1) = some (n1, .field v1F))
    (h2 : locals.find? (·.1 == n2) = some (n2, .field v2F))
    (ev : EvalExpr world [] locals
      (.binary .add
        (.binary .add (.binary .mul (.var "s0") (.var n0)) (.binary .mul (.var "s1") (.var n1)))
        (.binary .mul (.var "s2") (.var n2))) h r h') :
    h' = h := by
  obtain ⟨_, _, _, eA, eM2, opA2⟩ := evalExpr_binary_inv ev
  obtain ⟨_, _, _, eM0, eM1, opA1⟩ := evalExpr_binary_inv eA
  obtain ⟨_, _, _, ds0, dv0, opM0⟩ := evalExpr_binary_inv eM0
  obtain ⟨rfl, rfl⟩ := eval_var_symm hs0 ds0
  obtain ⟨rfl, rfl⟩ := eval_var_symm h0 dv0
  obtain rfl := binop_mul opM0
  obtain ⟨_, _, _, ds1, dv1, opM1⟩ := evalExpr_binary_inv eM1
  obtain ⟨rfl, rfl⟩ := eval_var_symm hs1 ds1
  obtain ⟨rfl, rfl⟩ := eval_var_symm h1 dv1
  obtain rfl := binop_mul opM1
  obtain rfl := binop_add opA1
  obtain ⟨_, _, _, ds2, dv2, opM2⟩ := evalExpr_binary_inv eM2
  obtain ⟨rfl, rfl⟩ := eval_var_symm hs2 ds2
  obtain ⟨rfl, rfl⟩ := eval_var_symm h2 dv2
  obtain rfl := binop_mul opM2
  obtain rfl := binop_add opA2
  rfl

private theorem eval_b2p_carry3_term {world : World F} {locals : Environment F Nat}
    {sNm cNm : String} {sF cF : F} {h h' : Heap F} {r : SourceValue F}
    (hs : locals.find? (·.1 == sNm) = some (sNm, .field sF))
    (hc : locals.find? (·.1 == cNm) = some (cNm, .field cF))
    (ev : EvalExpr world [] locals
      (.binary .mul (.var sNm)
        (.binary .mul (.binary .mul (.var cNm) (.binary .sub (.var cNm) (.literal (1 : F))))
          (.binary .sub (.var cNm) (.literal (2 : F))))) h r h') :
    r = .field (sF * (cF * (cF - 1) * (cF - 2))) ∧ h' = h := by
  obtain ⟨_, _, _, ds, dp, opm3⟩ := evalExpr_binary_inv ev
  obtain ⟨rfl, rfl⟩ := eval_var_symm hs ds
  obtain ⟨_, _, _, dm1, ds2, opm2⟩ := evalExpr_binary_inv dp
  obtain ⟨_, _, _, dc1, ds1, opm1⟩ := evalExpr_binary_inv dm1
  obtain ⟨rfl, rfl⟩ := eval_var_symm hc dc1
  obtain ⟨_, _, _, dc2, dl1, ops1⟩ := evalExpr_binary_inv ds1
  obtain ⟨rfl, rfl⟩ := eval_var_symm hc dc2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dl1
  obtain rfl := binop_sub ops1
  obtain rfl := binop_mul opm1
  obtain ⟨_, _, _, dc3, dl2, ops2⟩ := evalExpr_binary_inv ds2
  obtain ⟨rfl, rfl⟩ := eval_var_symm hc dc3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dl2
  obtain rfl := binop_sub ops2
  obtain rfl := binop_mul opm2
  obtain rfl := binop_mul opm3
  exact ⟨rfl, rfl⟩

private theorem eval_b2p_carry3_sel {world : World F} (fc : FieldCompatible F)
    {locals : Environment F Nat} {phase : Fin 3}
    {sum0Nm sum1Nm sum2Nm resNm c0Nm c1Nm c2Nm msg : String}
    {sum0F sum1F sum2F resF : F}
    {body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (.letValue (.bind c0Nm)
        (.binary .div (.binary .sub (.var sum0Nm) (.var resNm)) (.literal ((4294967296 : Nat) : F)))
      (.letValue (.bind c1Nm)
        (.binary .div (.binary .sub (.var sum1Nm) (.var resNm)) (.literal ((4294967296 : Nat) : F)))
      (.letValue (.bind c2Nm)
        (.binary .div (.binary .sub (.var sum2Nm) (.var resNm)) (.literal ((4294967296 : Nat) : F)))
      (.letValue .wildcard
        (.builtin (.assertEq { message := some msg, runtimeCheck := false })
          [ .binary .add (.binary .add
              (.binary .mul (.var "s0") (.binary .mul (.binary .mul (.var c0Nm) (.binary .sub (.var c0Nm) (.literal (1 : F)))) (.binary .sub (.var c0Nm) (.literal ((2 : Nat) : F)))))
              (.binary .mul (.var "s1") (.binary .mul (.binary .mul (.var c1Nm) (.binary .sub (.var c1Nm) (.literal (1 : F)))) (.binary .sub (.var c1Nm) (.literal ((2 : Nat) : F))))))
              (.binary .mul (.var "s2") (.binary .mul (.binary .mul (.var c2Nm) (.binary .sub (.var c2Nm) (.literal (1 : F)))) (.binary .sub (.var c2Nm) (.literal ((2 : Nat) : F)))))
          , .literal ((0 : Nat) : F) ])
        body)))) h r h')
    (hs0 : locals.find? (·.1 == "s0") = some ("s0", .field (selS0 phase)))
    (hs1 : locals.find? (·.1 == "s1") = some ("s1", .field (selS1 phase)))
    (hs2 : locals.find? (·.1 == "s2") = some ("s2", .field ((1 : F) - selS0 phase - selS1 phase)))
    (hsum0 : locals.find? (·.1 == sum0Nm) = some (sum0Nm, .field sum0F))
    (hsum1 : locals.find? (·.1 == sum1Nm) = some (sum1Nm, .field sum1F))
    (hsum2 : locals.find? (·.1 == sum2Nm) = some (sum2Nm, .field sum2F))
    (hres : locals.find? (·.1 == resNm) = some (resNm, .field resF))
    (hne10 : (c1Nm == c0Nm) = false) (hne20 : (c2Nm == c0Nm) = false) (hne21 : (c2Nm == c1Nm) = false)
    (hne_s : ∀ c ∈ [c0Nm, c1Nm, c2Nm], ∀ k ∈ ["s0", "s1", "s2", sum1Nm, sum2Nm, resNm], (c == k) = false) :
    let c0F : F := (sum0F - resF) / (4294967296 : F)
    let c1F : F := (sum1F - resF) / (4294967296 : F)
    let c2F : F := (sum2F - resF) / (4294967296 : F)
    let cSel : F := sel3 phase c0F c1F c2F
    cSel * (cSel - 1) * (cSel - 2) = 0 ∧
    EvalExpr world [] ((c2Nm, .field c2F) :: (c1Nm, .field c1F) :: (c0Nm, .field c0F) :: locals) body h r h' := by
  simp only [Nat.cast_zero, Nat.cast_ofNat] at ev
  have hbase_ne : (4294967296 : F) ≠ 0 := by
    intro h0
    have heq : (4294967296 : Nat) = 0 :=
      (fieldCompatible_to_u32 fc) (show (4294967296 : Nat) < 3 * U32.base by unfold U32.base; omega)
        (show (0 : Nat) < 3 * U32.base by unfold U32.base; omega) (by simpa using h0)
    omega
  have hDiv : ∀ {ls : Environment F Nat} {sN rN : String} {sF rF : F} {hb he : Heap F} {v : SourceValue F},
      ls.find? (·.1 == sN) = some (sN, .field sF) →
      ls.find? (·.1 == rN) = some (rN, .field rF) →
      EvalExpr world [] ls (.binary .div (.binary .sub (.var sN) (.var rN)) (.literal (4294967296 : F))) hb v he →
      v = .field ((sF - rF) / (4294967296 : F)) ∧ he = hb := by
    intro ls sN rN sF rF hb he v hfs hfr de
    obtain ⟨_, _, _, dsub, dbase, opdiv⟩ := evalExpr_binary_inv de
    obtain ⟨_, _, _, ds, dr, opsub⟩ := evalExpr_binary_inv dsub
    obtain ⟨rfl, rfl⟩ := eval_var_symm hfs ds
    obtain ⟨rfl, rfl⟩ := eval_var_symm hfr dr
    obtain rfl := binop_sub opsub
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dbase
    obtain rfl := binop_div hbase_ne opdiv
    exact ⟨rfl, rfl⟩
  have hne := fun c hc k hk => hne_s c hc k hk
  obtain ⟨_, _, dc0, k1⟩ := evalExpr_let_bind_inv ev
  obtain ⟨rfl, rfl⟩ := hDiv hsum0 hres dc0
  obtain ⟨_, _, dc1, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨rfl, rfl⟩ := hDiv
    (by rw [find?_tail (hne c0Nm (by simp) sum1Nm (by simp))]; exact hsum1)
    (by rw [find?_tail (hne c0Nm (by simp) resNm (by simp))]; exact hres) dc1
  obtain ⟨_, _, dc2, k3⟩ := evalExpr_let_bind_inv k2
  obtain ⟨rfl, rfl⟩ := hDiv
    (by rw [find?_tail (hne c1Nm (by simp) sum2Nm (by simp)), find?_tail (hne c0Nm (by simp) sum2Nm (by simp))]; exact hsum2)
    (by rw [find?_tail (hne c1Nm (by simp) resNm (by simp)), find?_tail (hne c0Nm (by simp) resNm (by simp))]; exact hres) dc2
  obtain ⟨_, _, dass, k4⟩ := evalExpr_let_wildcard_inv k3
  obtain ⟨_, _, _, dpoly, dz, heq, _⟩ := evalExpr_assertEq_inv dass
  obtain ⟨_, _, _, dA01, dT2, opA2⟩ := evalExpr_binary_inv dpoly
  obtain ⟨_, _, _, dT0, dT1, opA1⟩ := evalExpr_binary_inv dA01
  set c0F : F := (sum0F - resF) / (4294967296 : F)
  set c1F : F := (sum1F - resF) / (4294967296 : F)
  set c2F : F := (sum2F - resF) / (4294967296 : F)
  have hfs0 : (((c2Nm, .field c2F) :: (c1Nm, .field c1F) :: (c0Nm, .field c0F) :: locals) : Environment F Nat).find? (·.1 == "s0") =
      some ("s0", .field (selS0 phase)) := by
    rw [find?_tail (hne c2Nm (by simp) "s0" (by simp)),
        find?_tail (hne c1Nm (by simp) "s0" (by simp)),
        find?_tail (hne c0Nm (by simp) "s0" (by simp))]; exact hs0
  have hfs1 : (((c2Nm, .field c2F) :: (c1Nm, .field c1F) :: (c0Nm, .field c0F) :: locals) : Environment F Nat).find? (·.1 == "s1") =
      some ("s1", .field (selS1 phase)) := by
    rw [find?_tail (hne c2Nm (by simp) "s1" (by simp)),
        find?_tail (hne c1Nm (by simp) "s1" (by simp)),
        find?_tail (hne c0Nm (by simp) "s1" (by simp))]; exact hs1
  have hfs2 : (((c2Nm, .field c2F) :: (c1Nm, .field c1F) :: (c0Nm, .field c0F) :: locals) : Environment F Nat).find? (·.1 == "s2") =
      some ("s2", .field ((1 : F) - selS0 phase - selS1 phase)) := by
    rw [find?_tail (hne c2Nm (by simp) "s2" (by simp)),
        find?_tail (hne c1Nm (by simp) "s2" (by simp)),
        find?_tail (hne c0Nm (by simp) "s2" (by simp))]; exact hs2
  have hfc0 : (((c2Nm, .field c2F) :: (c1Nm, .field c1F) :: (c0Nm, .field c0F) :: locals) : Environment F Nat).find? (·.1 == c0Nm) =
      some (c0Nm, .field c0F) := by
    rw [find?_tail hne20, find?_tail hne10]; exact find?_head
  have hfc1 : (((c2Nm, .field c2F) :: (c1Nm, .field c1F) :: (c0Nm, .field c0F) :: locals) : Environment F Nat).find? (·.1 == c1Nm) =
      some (c1Nm, .field c1F) := by
    rw [find?_tail hne21]; exact find?_head
  obtain ⟨rfl, rfl⟩ := eval_b2p_carry3_term hfs0 hfc0 dT0
  obtain ⟨rfl, rfl⟩ := eval_b2p_carry3_term hfs1 hfc1 dT1
  obtain rfl := binop_add opA1
  obtain ⟨rfl, rfl⟩ := eval_b2p_carry3_term hfs2 find?_head dT2
  obtain rfl := binop_add opA2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dz
  have hpoly := Value.field.inj heq
  refine ⟨?_, k4⟩
  fin_cases phase <;> simp only [sel3, selS0, selS1] at hpoly ⊢ <;>
    simpa [zero_mul, one_mul, add_zero, zero_add, sub_zero, sub_self] using hpoly

private theorem eval_b2p_add3_sel_rotr_core {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimB2RoundWorld world) {a b m0 m1 m2 d : UInt64} {phase : Fin 3}
    {msgLo msgHi o0 o1 o2 o3 o4 o5 o6 o7 : String}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world []
      [("a", wordPV a), ("b", u64v b), ("m0", wordPV m0), ("m1", wordPV m1),
       ("m2", wordPV m2), ("s0", .field (selS0 phase)), ("s1", .field (selS1 phase)), ("d", u64v d)]
      (toFieldExpr (b2pAdd3SelXorRotrBody msgLo msgHi o0 o1 o2 o3 o4 o5 o6 o7)) h r h') :
    let x := sel3 phase m0 m1 m2
    ∃ (r0 r1 r2 r3 r4 r5 r6 r7 : UInt8) (v2 : SourceValue F) (envTail : Environment F Nat),
      u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7 = a + b + x ∧
      r = .tuple [wordPV (a + b + x), v2] ∧
      (envTail.find? (·.1 == "x0") = some ("x0", bv (u64b d 0 ^^^ r0)) ∧
       envTail.find? (·.1 == "x1") = some ("x1", bv (u64b d 1 ^^^ r1)) ∧
       envTail.find? (·.1 == "x2") = some ("x2", bv (u64b d 2 ^^^ r2)) ∧
       envTail.find? (·.1 == "x3") = some ("x3", bv (u64b d 3 ^^^ r3)) ∧
       envTail.find? (·.1 == "x4") = some ("x4", bv (u64b d 4 ^^^ r4)) ∧
       envTail.find? (·.1 == "x5") = some ("x5", bv (u64b d 5 ^^^ r5)) ∧
       envTail.find? (·.1 == "x6") = some ("x6", bv (u64b d 6 ^^^ r6)) ∧
       envTail.find? (·.1 == "x7") = some ("x7", bv (u64b d 7 ^^^ r7))) ∧
      EvalExpr world [] envTail
        (.array [.var o0, .var o1, .var o2, .var o3, .var o4, .var o5, .var o6, .var o7])
        h v2 h' := by
  simp only [b2pAdd3SelXorRotrBody, toFieldExpr, letE, seqE, callE, addE, subE, mulE, divE, litE, vE,
    constrainEqE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
  -- s2
  obtain ⟨_, _, evS2, k0⟩ := evalExpr_let_bind_inv ev
  obtain ⟨_, _, _, ev1s0, evS1v, opS2⟩ := evalExpr_binary_inv evS2
  obtain ⟨_, _, _, ev1l, evS0v, opS1⟩ := evalExpr_binary_inv ev1s0
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev1l
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evS0v
  obtain rfl := binop_sub opS1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evS1v
  obtain rfl := binop_sub opS2
  simp only [Nat.cast_one] at k0
  -- ab_lo
  obtain ⟨_, _, evABLo, k1⟩ := evalExpr_let_bind_inv k0
  obtain ⟨_, _, _, evA0, evBLo, opABLo⟩ := evalExpr_binary_inv evABLo
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl evA0
  obtain ⟨_, _, evBV, calBLo⟩ := evalExpr_call1_inv evBLo
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evBV
  obtain ⟨rfl, rfl⟩ := w.blake2b.lo32 calBLo
  obtain rfl := binop_add opABLo
  -- sum_lo0, sum_lo1, sum_lo2
  obtain ⟨_, _, evSL0, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨_, _, _, e1, e2, op1⟩ := evalExpr_binary_inv evSL0
  obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head e1
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl e2
  obtain rfl := binop_add op1
  obtain ⟨_, _, evSL1, k3⟩ := evalExpr_let_bind_inv k2
  obtain ⟨_, _, _, e1, e2, op1⟩ := evalExpr_binary_inv evSL1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e1
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl e2
  obtain rfl := binop_add op1
  obtain ⟨_, _, evSL2, k4⟩ := evalExpr_let_bind_inv k3
  obtain ⟨_, _, _, e1, e2, op1⟩ := evalExpr_binary_inv evSL2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e1
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl e2
  obtain rfl := binop_add op1
  -- raw_lo
  obtain ⟨_, _, evRLo, k5⟩ := evalExpr_let_bind_inv k4
  obtain ⟨_, evHLo⟩ := evalExpr_hint_inv evRLo
  obtain rfl := eval_b2p_sel_key (by solve_find) (by solve_find) (by solve_find)
    (by solve_find) (by solve_find) find?_head evHLo
  -- xor_check_right 0..3
  obtain ⟨r0, k6⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) find?_head k5
  obtain ⟨r1, k7⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k6
  obtain ⟨r2, k8⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k7
  obtain ⟨r3, k9⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k8
  -- res_lo
  obtain ⟨_, _, evResLo, k10⟩ := evalExpr_let_bind_inv k9
  obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w.toBytesPrimBaseWorld
    (by solve_find) (by solve_find) (by solve_find) (by solve_find) evResLo
  -- c_lo0, c_lo1, c_lo2 + carry constraint
  obtain ⟨hlo_poly, k11⟩ := eval_b2p_carry3_sel fc (phase := phase) k10
    (by solve_find) (by solve_find) (by solve_find)
    (by solve_find) (by solve_find) (by solve_find) find?_head
    (by decide) (by decide) (by decide) (by decide)
  -- ab_hi
  obtain ⟨_, _, evABHi, k12⟩ := evalExpr_let_bind_inv k11
  obtain ⟨_, _, _, evA1, evBHi, opABHi⟩ := evalExpr_binary_inv evABHi
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl evA1
  obtain ⟨_, _, evBV2, calBHi⟩ := evalExpr_call1_inv evBHi
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evBV2
  obtain ⟨rfl, rfl⟩ := w.blake2b.hi32 calBHi
  obtain rfl := binop_add opABHi
  -- sum_hi0, sum_hi1, sum_hi2
  obtain ⟨_, _, evSH0, k13⟩ := evalExpr_let_bind_inv k12
  obtain ⟨_, _, _, eh0, ec0, oph0b⟩ := evalExpr_binary_inv evSH0
  obtain ⟨_, _, _, eab0, em0, oph0a⟩ := evalExpr_binary_inv eh0
  obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head eab0
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl em0
  obtain rfl := binop_add oph0a
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec0
  obtain rfl := binop_add oph0b
  obtain ⟨_, _, evSH1, k14⟩ := evalExpr_let_bind_inv k13
  obtain ⟨_, _, _, eh1, ec1, oph1b⟩ := evalExpr_binary_inv evSH1
  obtain ⟨_, _, _, eab1, em1, oph1a⟩ := evalExpr_binary_inv eh1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) eab1
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl em1
  obtain rfl := binop_add oph1a
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec1
  obtain rfl := binop_add oph1b
  obtain ⟨_, _, evSH2, k15⟩ := evalExpr_let_bind_inv k14
  obtain ⟨_, _, _, eh2, ec2, oph2b⟩ := evalExpr_binary_inv evSH2
  obtain ⟨_, _, _, eab2, em2, oph2a⟩ := evalExpr_binary_inv eh2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) eab2
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl em2
  obtain rfl := binop_add oph2a
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec2
  obtain rfl := binop_add oph2b
  -- raw_hi
  obtain ⟨_, _, evRHi, k16⟩ := evalExpr_let_bind_inv k15
  obtain ⟨_, evHHi⟩ := evalExpr_hint_inv evRHi
  obtain rfl := eval_b2p_sel_key (by solve_find) (by solve_find) (by solve_find)
    (by solve_find) (by solve_find) find?_head evHHi
  -- xor_check_right 4..7
  obtain ⟨r4, k17⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) find?_head k16
  obtain ⟨r5, k18⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k17
  obtain ⟨r6, k19⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k18
  obtain ⟨r7, k20⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k19
  -- res_hi
  obtain ⟨_, _, evResHi, k21⟩ := evalExpr_let_bind_inv k20
  obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w.toBytesPrimBaseWorld
    (by solve_find) (by solve_find) (by solve_find) (by solve_find) evResHi
  -- c_hi0, c_hi1, c_hi2 + carry constraint
  obtain ⟨hhi_poly, k22⟩ := eval_b2p_carry3_sel fc (phase := phase) k21
    (by solve_find) (by solve_find) (by solve_find)
    (by solve_find) (by solve_find) (by solve_find) find?_head
    (by decide) (by decide) (by decide) (by decide)
  -- resW = a + b + sel3 phase m0 m1 m2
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
  have hadd3 : resW = a + b + sel3 phase m0 m1 m2 := by
    fin_cases phase
    · exact u64_add3_sound (fieldCompatible_to_u32 fc) a b m0 resW _ _
        (by dsimp only [sel3]; rw [hresLoNat]) hlo_poly (by dsimp only [sel3]; rw [hresHiNat]) hhi_poly
    · exact u64_add3_sound (fieldCompatible_to_u32 fc) a b m1 resW _ _
        (by dsimp only [sel3]; rw [hresLoNat]) hlo_poly (by dsimp only [sel3]; rw [hresHiNat]) hhi_poly
    · exact u64_add3_sound (fieldCompatible_to_u32 fc) a b m2 resW _ _
        (by dsimp only [sel3]; rw [hresLoNat]) hlo_poly (by dsimp only [sel3]; rw [hresHiNat]) hhi_poly
  obtain ⟨v1, v2, _, ev1, ev2, rfl⟩ := evalExpr_tuple2_inv k22
  obtain ⟨_, _, _, evRL, evRH, rfl⟩ := evalExpr_array2_inv ev1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evRL
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evRH
  refine ⟨r0, r1, r2, r3, r4, r5, r6, r7, v2, _, hadd3, ?_,
    ⟨by solve_find, by solve_find, by solve_find, by solve_find,
     by solve_find, by solve_find, by solve_find, by solve_find⟩, ev2⟩
  simp only [wordPV, ← hadd3, hresLoNat, hresHiNat]

private theorem eval_b2p_add3_sel_rotr32 {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimB2RoundWorld world) {a b m0 m1 m2 d : UInt64} {phase : Fin 3}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::b2p_add3_sel_rotr32"
      [wordPV a, u64v b, wordPV m0, wordPV m1, wordPV m2,
       .field (selS0 phase), .field (selS1 phase), u64v d] h r h') :
    let x := sel3 phase m0 m1 m2
    r = .tuple [wordPV (a + b + x), u64v (Cryptix.CertiBlake2b.rotR64 (d ^^^ (a + b + x)) 32)] ∧
    h' = h := by
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::b2p_add3_sel_rotr32"
    ["a", "b", "m0", "m1", "m2", "s0", "s1", "d"]
    (toFieldExpr b2pAdd3SelXorRotr32Body) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, v2, _, hadd, rfl,
    ⟨fx0, fx1, fx2, fx3, fx4, fx5, fx6, fx7⟩, ev2⟩ :=
    eval_b2p_add3_sel_rotr_core fc w body
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    d0, d1, d2, d3, d4, d5, d6, d7, rfl⟩ := evalExpr_array8_inv ev2
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx4 d0
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx5 d1
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx6 d2
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx7 d3
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx0 d4
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx1 d5
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx2 d6
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx3 d7
  let x := sel3 phase m0 m1 m2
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

private theorem eval_b2p_add3_sel_rotr16 {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimB2RoundWorld world) {a b m0 m1 m2 d : UInt64} {phase : Fin 3}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::b2p_add3_sel_rotr16"
      [wordPV a, u64v b, wordPV m0, wordPV m1, wordPV m2,
       .field (selS0 phase), .field (selS1 phase), u64v d] h r h') :
    let y := sel3 phase m0 m1 m2
    r = .tuple [wordPV (a + b + y), u64v (Cryptix.CertiBlake2b.rotR64 (d ^^^ (a + b + y)) 16)] ∧
    h' = h := by
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::b2p_add3_sel_rotr16"
    ["a", "b", "m0", "m1", "m2", "s0", "s1", "d"]
    (toFieldExpr b2pAdd3SelXorRotr16Body) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, v2, _, hadd, rfl,
    ⟨fx0, fx1, fx2, fx3, fx4, fx5, fx6, fx7⟩, ev2⟩ :=
    eval_b2p_add3_sel_rotr_core fc w body
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    d0, d1, d2, d3, d4, d5, d6, d7, rfl⟩ := evalExpr_array8_inv ev2
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx2 d0
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx3 d1
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx4 d2
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx5 d3
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx6 d4
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx7 d5
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx0 d6
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx1 d7
  let y := sel3 phase m0 m1 m2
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

private theorem eval_b2p_g_sel_fn {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimB2RoundWorld world) {a b c d x0 x1 x2 y0 y1 y2 : UInt64} {phase : Fin 3}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::b2p_g_sel_fn"
      [wordPV a, u64v b, wordPV c, u64v d,
       wordPV x0, wordPV x1, wordPV x2, wordPV y0, wordPV y1, wordPV y2,
       .field (selS0 phase), .field (selS1 phase)] h r h') :
    let m := Cryptix.CertiBlake2b.mix a b c d (sel3 phase x0 x1 x2) (sel3 phase y0 y1 y2)
    r = .tuple [wordPV m.1, u64v m.2.1, wordPV m.2.2.1, u64v m.2.2.2] ∧ h' = h := by
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::b2p_g_sel_fn"
    ["a", "b", "c", "d", "x0", "x1", "x2", "y0", "y1", "y2", "s0", "s1"]
    (toFieldExpr (b2pGSelFnBody "BytesPrim::")) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [b2pGSelFnBody, toFieldExpr, callE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨_, _, _, ev1, k1⟩ := evalExpr_let_tuple2_inv body
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    e1a, e1b, e1x0, e1x1, e1x2, e1s0, e1s1, e1d, cal1⟩ := evalExpr_call8_inv ev1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e1a
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e1b
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e1x0
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e1x1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e1x2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e1s0
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e1s1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e1d
  obtain ⟨h1, rfl⟩ := eval_b2p_add3_sel_rotr32 fc w cal1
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
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    e3a, e3b, e3y0, e3y1, e3y2, e3s0, e3s1, e3d, cal3⟩ := evalExpr_call8_inv ev3
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e3a
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e3b
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e3y0
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e3y1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e3y2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e3s0
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e3s1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e3d
  obtain ⟨h3, rfl⟩ := eval_b2p_add3_sel_rotr16 fc w cal3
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

private theorem eval_b2p_round_sel {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimB2RoundWorld world) {s : Cryptix.CertiBlake2b.State}
    {m0 m1 m2 : Cryptix.CertiBlake2b.Block} {phase : Fin 3}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::b2p_round_sel"
      [ .tuple [wordPV s.v0, wordPV s.v1, wordPV s.v2, wordPV s.v3]
      , .tuple [u64v s.v4, u64v s.v5, u64v s.v6, u64v s.v7]
      , .tuple [wordPV s.v8, wordPV s.v9, wordPV s.v10, wordPV s.v11]
      , .tuple [u64v s.v12, u64v s.v13, u64v s.v14, u64v s.v15]
      , block128PV m0, block128PV m1, block128PV m2
      , .field (selS0 phase), .field (selS1 phase) ] h r h') :
    let m := sel3 phase m0 m1 m2
    r = state4PV (Cryptix.CertiBlake2b.roundDiag (Cryptix.CertiBlake2b.roundCol s m) m) ∧
    h' = h := by
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::b2p_round_sel"
    ["va", "vb", "vc", "vd", "m0", "m1", "m2", "s0", "s1"]
    (toFieldExpr (b2pRoundSelBody "BytesPrim::")) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [b2pRoundSelBody, toFieldExpr, callE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  have hCol : ∀ {locals : Environment F Nat} {n0 n1 n2 n3 : String}
      {i j0 j1 : Nat} {a b c d x0 x1 x2 y0 y1 y2 : UInt64} {bNext : Aiur.Generic.Expr F}
      {hb he : Heap F} {res : SourceValue F},
      locals.find? (·.1 == "va") = some ("va", .tuple [wordPV s.v0, wordPV s.v1, wordPV s.v2, wordPV s.v3]) →
      locals.find? (·.1 == "vb") = some ("vb", .tuple [u64v s.v4, u64v s.v5, u64v s.v6, u64v s.v7]) →
      locals.find? (·.1 == "vc") = some ("vc", .tuple [wordPV s.v8, wordPV s.v9, wordPV s.v10, wordPV s.v11]) →
      locals.find? (·.1 == "vd") = some ("vd", .tuple [u64v s.v12, u64v s.v13, u64v s.v14, u64v s.v15]) →
      locals.find? (·.1 == "m0") = some ("m0", block128PV m0) →
      locals.find? (·.1 == "m1") = some ("m1", block128PV m1) →
      locals.find? (·.1 == "m2") = some ("m2", block128PV m2) →
      locals.find? (·.1 == "s0") = some ("s0", .field (selS0 phase)) →
      locals.find? (·.1 == "s1") = some ("s1", .field (selS1 phase)) →
      ([wordPV s.v0, wordPV s.v1, wordPV s.v2, wordPV s.v3] : List (SourceValue F))[i]? = some (wordPV a) →
      ([u64v s.v4, u64v s.v5, u64v s.v6, u64v s.v7] : List (SourceValue F))[i]? = some (u64v b) →
      ([wordPV s.v8, wordPV s.v9, wordPV s.v10, wordPV s.v11] : List (SourceValue F))[i]? = some (wordPV c) →
      ([u64v s.v12, u64v s.v13, u64v s.v14, u64v s.v15] : List (SourceValue F))[i]? = some (u64v d) →
      ([wordPV m0.m0, wordPV m0.m1, wordPV m0.m2, wordPV m0.m3,
        wordPV m0.m4, wordPV m0.m5, wordPV m0.m6, wordPV m0.m7,
        wordPV m0.m8, wordPV m0.m9, wordPV m0.m10, wordPV m0.m11,
        wordPV m0.m12, wordPV m0.m13, wordPV m0.m14, wordPV m0.m15] : List (SourceValue F))[j0]? = some (wordPV x0) →
      ([wordPV m1.m0, wordPV m1.m1, wordPV m1.m2, wordPV m1.m3,
        wordPV m1.m4, wordPV m1.m5, wordPV m1.m6, wordPV m1.m7,
        wordPV m1.m8, wordPV m1.m9, wordPV m1.m10, wordPV m1.m11,
        wordPV m1.m12, wordPV m1.m13, wordPV m1.m14, wordPV m1.m15] : List (SourceValue F))[j0]? = some (wordPV x1) →
      ([wordPV m2.m0, wordPV m2.m1, wordPV m2.m2, wordPV m2.m3,
        wordPV m2.m4, wordPV m2.m5, wordPV m2.m6, wordPV m2.m7,
        wordPV m2.m8, wordPV m2.m9, wordPV m2.m10, wordPV m2.m11,
        wordPV m2.m12, wordPV m2.m13, wordPV m2.m14, wordPV m2.m15] : List (SourceValue F))[j0]? = some (wordPV x2) →
      ([wordPV m0.m0, wordPV m0.m1, wordPV m0.m2, wordPV m0.m3,
        wordPV m0.m4, wordPV m0.m5, wordPV m0.m6, wordPV m0.m7,
        wordPV m0.m8, wordPV m0.m9, wordPV m0.m10, wordPV m0.m11,
        wordPV m0.m12, wordPV m0.m13, wordPV m0.m14, wordPV m0.m15] : List (SourceValue F))[j1]? = some (wordPV y0) →
      ([wordPV m1.m0, wordPV m1.m1, wordPV m1.m2, wordPV m1.m3,
        wordPV m1.m4, wordPV m1.m5, wordPV m1.m6, wordPV m1.m7,
        wordPV m1.m8, wordPV m1.m9, wordPV m1.m10, wordPV m1.m11,
        wordPV m1.m12, wordPV m1.m13, wordPV m1.m14, wordPV m1.m15] : List (SourceValue F))[j1]? = some (wordPV y1) →
      ([wordPV m2.m0, wordPV m2.m1, wordPV m2.m2, wordPV m2.m3,
        wordPV m2.m4, wordPV m2.m5, wordPV m2.m6, wordPV m2.m7,
        wordPV m2.m8, wordPV m2.m9, wordPV m2.m10, wordPV m2.m11,
        wordPV m2.m12, wordPV m2.m13, wordPV m2.m14, wordPV m2.m15] : List (SourceValue F))[j1]? = some (wordPV y2) →
      EvalExpr world [] locals
        (.letValue (.tuple [.bind n0, .bind n1, .bind n2, .bind n3])
          (.call "BytesPrim::b2p_g_sel_fn" (some [])
            [.index (.var "va") i, .index (.var "vb") i, .index (.var "vc") i, .index (.var "vd") i,
             .index (.var "m0") j0, .index (.var "m1") j0, .index (.var "m2") j0,
             .index (.var "m0") j1, .index (.var "m1") j1, .index (.var "m2") j1,
             .var "s0", .var "s1"]) bNext) hb res he →
      let g := Cryptix.CertiBlake2b.mix a b c d (sel3 phase x0 x1 x2) (sel3 phase y0 y1 y2)
      EvalExpr world []
        ((n0, wordPV g.1) :: (n1, u64v g.2.1) :: (n2, wordPV g.2.2.1) :: (n3, u64v g.2.2.2) :: locals)
        bNext hb res he := by
    intro locals n0 n1 n2 n3 i j0 j1 a b c d x0 x1 x2 y0 y1 y2 bNext hb he res
      hva hvb hvc hvd hm0 hm1 hm2 hs0 hs1 ga gb gc gd gx0 gx1 gx2 gy0 gy1 gy2 de
    obtain ⟨_, _, _, _, _, evC, evB⟩ := evalExpr_let_tuple4_inv de
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ea, eb, ec, ed, ex0, ex1, ex2, ey0, ey1, ey2, es0, es1, cal⟩ := evalExpr_call12_inv evC
    obtain ⟨rfl, rfl⟩ := eval_idx_var hva ga ea
    obtain ⟨rfl, rfl⟩ := eval_idx_var hvb gb eb
    obtain ⟨rfl, rfl⟩ := eval_idx_var hvc gc ec
    obtain ⟨rfl, rfl⟩ := eval_idx_var hvd gd ed
    obtain ⟨rfl, rfl⟩ := eval_idx_var hm0 gx0 ex0
    obtain ⟨rfl, rfl⟩ := eval_idx_var hm1 gx1 ex1
    obtain ⟨rfl, rfl⟩ := eval_idx_var hm2 gx2 ex2
    obtain ⟨rfl, rfl⟩ := eval_idx_var hm0 gy0 ey0
    obtain ⟨rfl, rfl⟩ := eval_idx_var hm1 gy1 ey1
    obtain ⟨rfl, rfl⟩ := eval_idx_var hm2 gy2 ey2
    obtain ⟨rfl, rfl⟩ := eval_var_symm hs0 es0
    obtain ⟨rfl, rfl⟩ := eval_var_symm hs1 es1
    obtain ⟨hg, rfl⟩ := eval_b2p_g_sel_fn fc w cal
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hg
    rcases hg with ⟨rfl, rfl, rfl, rfl⟩
    exact evB
  have hDiag : ∀ {locals : Environment F Nat} {n0 n1 n2 n3 : String}
      {j0 j1 : Nat} {a b c d x0 x1 x2 y0 y1 y2 : UInt64} {bNext : Aiur.Generic.Expr F}
      {hb he : Heap F} {res : SourceValue F},
      locals.find? (·.1 == n0) = some (n0, wordPV a) →
      locals.find? (·.1 == n1) = some (n1, u64v b) →
      locals.find? (·.1 == n2) = some (n2, wordPV c) →
      locals.find? (·.1 == n3) = some (n3, u64v d) →
      locals.find? (·.1 == "m0") = some ("m0", block128PV m0) →
      locals.find? (·.1 == "m1") = some ("m1", block128PV m1) →
      locals.find? (·.1 == "m2") = some ("m2", block128PV m2) →
      locals.find? (·.1 == "s0") = some ("s0", .field (selS0 phase)) →
      locals.find? (·.1 == "s1") = some ("s1", .field (selS1 phase)) →
      ([wordPV m0.m0, wordPV m0.m1, wordPV m0.m2, wordPV m0.m3,
        wordPV m0.m4, wordPV m0.m5, wordPV m0.m6, wordPV m0.m7,
        wordPV m0.m8, wordPV m0.m9, wordPV m0.m10, wordPV m0.m11,
        wordPV m0.m12, wordPV m0.m13, wordPV m0.m14, wordPV m0.m15] : List (SourceValue F))[j0]? = some (wordPV x0) →
      ([wordPV m1.m0, wordPV m1.m1, wordPV m1.m2, wordPV m1.m3,
        wordPV m1.m4, wordPV m1.m5, wordPV m1.m6, wordPV m1.m7,
        wordPV m1.m8, wordPV m1.m9, wordPV m1.m10, wordPV m1.m11,
        wordPV m1.m12, wordPV m1.m13, wordPV m1.m14, wordPV m1.m15] : List (SourceValue F))[j0]? = some (wordPV x1) →
      ([wordPV m2.m0, wordPV m2.m1, wordPV m2.m2, wordPV m2.m3,
        wordPV m2.m4, wordPV m2.m5, wordPV m2.m6, wordPV m2.m7,
        wordPV m2.m8, wordPV m2.m9, wordPV m2.m10, wordPV m2.m11,
        wordPV m2.m12, wordPV m2.m13, wordPV m2.m14, wordPV m2.m15] : List (SourceValue F))[j0]? = some (wordPV x2) →
      ([wordPV m0.m0, wordPV m0.m1, wordPV m0.m2, wordPV m0.m3,
        wordPV m0.m4, wordPV m0.m5, wordPV m0.m6, wordPV m0.m7,
        wordPV m0.m8, wordPV m0.m9, wordPV m0.m10, wordPV m0.m11,
        wordPV m0.m12, wordPV m0.m13, wordPV m0.m14, wordPV m0.m15] : List (SourceValue F))[j1]? = some (wordPV y0) →
      ([wordPV m1.m0, wordPV m1.m1, wordPV m1.m2, wordPV m1.m3,
        wordPV m1.m4, wordPV m1.m5, wordPV m1.m6, wordPV m1.m7,
        wordPV m1.m8, wordPV m1.m9, wordPV m1.m10, wordPV m1.m11,
        wordPV m1.m12, wordPV m1.m13, wordPV m1.m14, wordPV m1.m15] : List (SourceValue F))[j1]? = some (wordPV y1) →
      ([wordPV m2.m0, wordPV m2.m1, wordPV m2.m2, wordPV m2.m3,
        wordPV m2.m4, wordPV m2.m5, wordPV m2.m6, wordPV m2.m7,
        wordPV m2.m8, wordPV m2.m9, wordPV m2.m10, wordPV m2.m11,
        wordPV m2.m12, wordPV m2.m13, wordPV m2.m14, wordPV m2.m15] : List (SourceValue F))[j1]? = some (wordPV y2) →
      EvalExpr world [] locals
        (.letValue (.tuple [.bind n0, .bind n1, .bind n2, .bind n3])
          (.call "BytesPrim::b2p_g_sel_fn" (some [])
            [.var n0, .var n1, .var n2, .var n3,
             .index (.var "m0") j0, .index (.var "m1") j0, .index (.var "m2") j0,
             .index (.var "m0") j1, .index (.var "m1") j1, .index (.var "m2") j1,
             .var "s0", .var "s1"]) bNext) hb res he →
      let g := Cryptix.CertiBlake2b.mix a b c d (sel3 phase x0 x1 x2) (sel3 phase y0 y1 y2)
      EvalExpr world []
        ((n0, wordPV g.1) :: (n1, u64v g.2.1) :: (n2, wordPV g.2.2.1) :: (n3, u64v g.2.2.2) :: locals)
        bNext hb res he := by
    intro locals n0 n1 n2 n3 j0 j1 a b c d x0 x1 x2 y0 y1 y2 bNext hb he res
      h0 h1 h2 h3 hm0 hm1 hm2 hs0 hs1 gx0 gx1 gx2 gy0 gy1 gy2 de
    obtain ⟨_, _, _, _, _, evC, evB⟩ := evalExpr_let_tuple4_inv de
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ea, eb, ec, ed, ex0, ex1, ex2, ey0, ey1, ey2, es0, es1, cal⟩ := evalExpr_call12_inv evC
    obtain ⟨rfl, rfl⟩ := eval_var_symm h0 ea
    obtain ⟨rfl, rfl⟩ := eval_var_symm h1 eb
    obtain ⟨rfl, rfl⟩ := eval_var_symm h2 ec
    obtain ⟨rfl, rfl⟩ := eval_var_symm h3 ed
    obtain ⟨rfl, rfl⟩ := eval_idx_var hm0 gx0 ex0
    obtain ⟨rfl, rfl⟩ := eval_idx_var hm1 gx1 ex1
    obtain ⟨rfl, rfl⟩ := eval_idx_var hm2 gx2 ex2
    obtain ⟨rfl, rfl⟩ := eval_idx_var hm0 gy0 ey0
    obtain ⟨rfl, rfl⟩ := eval_idx_var hm1 gy1 ey1
    obtain ⟨rfl, rfl⟩ := eval_idx_var hm2 gy2 ey2
    obtain ⟨rfl, rfl⟩ := eval_var_symm hs0 es0
    obtain ⟨rfl, rfl⟩ := eval_var_symm hs1 es1
    obtain ⟨hg, rfl⟩ := eval_b2p_g_sel_fn fc w cal
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hg
    rcases hg with ⟨rfl, rfl, rfl, rfl⟩
    exact evB
  have k1 := hCol (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl body
  have k2 := hCol (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl k1
  have k3 := hCol (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl k2
  have k4 := hCol (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl k3
  have k5 := hDiag (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl rfl rfl rfl rfl k4
  have k6 := hDiag (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl rfl rfl rfl rfl k5
  have k7 := hDiag (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl rfl rfl rfl rfl k6
  have k8 := hDiag (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl rfl rfl rfl rfl k7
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
  fin_cases phase <;> exact ⟨rfl, rfl⟩

theorem eval_blake2b_round4_base {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimB2RoundWorld world) {s : Cryptix.CertiBlake2b.State}
    {m : Cryptix.CertiBlake2b.Block} {s0F s1F : F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::blake2b_round4"
      [ .tuple [wordPV s.v0, wordPV s.v1, wordPV s.v2, wordPV s.v3]
      , .tuple [u64v s.v4, u64v s.v5, u64v s.v6, u64v s.v7]
      , .tuple [wordPV s.v8, wordPV s.v9, wordPV s.v10, wordPV s.v11]
      , .tuple [u64v s.v12, u64v s.v13, u64v s.v14, u64v s.v15]
      , block128PV m, .field s0F, .field s1F ] h r h') :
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
            (Cryptix.CertiBlake2b.round 8 s m) m) m) m))) := by
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::blake2b_round4"
    ["va", "vb", "vc", "vd", "m", "s0", "s1"]
    (toFieldExpr (blake2bRound4Body "BytesPrim::")) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [blake2bRound4Body, toFieldExpr, seqE, constrainEqE, callE, mulE, subE, litE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  -- s0 * (s0 - 1) = 0
  obtain ⟨_, _, dass0, b1⟩ := evalExpr_let_wildcard_inv body
  obtain ⟨_, _, _, dm0, dz0, heq0, _⟩ := evalExpr_assertEq_inv dass0
  obtain ⟨_, _, _, dv0a, dsub0, opm0⟩ := evalExpr_binary_inv dm0
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) dv0a
  obtain ⟨_, _, _, dv0b, dl0, ops0⟩ := evalExpr_binary_inv dsub0
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) dv0b
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dl0
  obtain rfl := binop_sub ops0
  obtain rfl := binop_mul opm0
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dz0
  have hs0_bool : s0F = 0 ∨ s0F = 1 := by
    have h0 := Value.field.inj heq0
    simp only [Nat.cast_one, Nat.cast_zero, mul_eq_zero, sub_eq_zero] at h0
    exact h0
  -- s1 * (s1 - 1) = 0
  obtain ⟨_, _, dass1, b2⟩ := evalExpr_let_wildcard_inv b1
  obtain ⟨_, _, _, dm1, dz1, heq1, _⟩ := evalExpr_assertEq_inv dass1
  obtain ⟨_, _, _, dv1a, dsub1, opm1⟩ := evalExpr_binary_inv dm1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) dv1a
  obtain ⟨_, _, _, dv1b, dl1, ops1⟩ := evalExpr_binary_inv dsub1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) dv1b
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dl1
  obtain rfl := binop_sub ops1
  obtain rfl := binop_mul opm1
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dz1
  have hs1_bool : s1F = 0 ∨ s1F = 1 := by
    have h1 := Value.field.inj heq1
    simp only [Nat.cast_one, Nat.cast_zero, mul_eq_zero, sub_eq_zero] at h1
    exact h1
  -- s0 * s1 = 0
  obtain ⟨_, _, dass2, b3⟩ := evalExpr_let_wildcard_inv b2
  obtain ⟨_, _, _, dm2, dz2, heq2, _⟩ := evalExpr_assertEq_inv dass2
  obtain ⟨_, _, _, dv2a, dv2b, opm2⟩ := evalExpr_binary_inv dm2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) dv2a
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) dv2b
  obtain rfl := binop_mul opm2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dz2
  have hs01 : s0F * s1F = 0 := by simpa using Value.field.inj heq2
  have hphase : ∃ phase : Fin 3, s0F = selS0 phase ∧ s1F = selS1 phase := by
    rcases hs0_bool with rfl | rfl <;> rcases hs1_bool with rfl | rfl
    · exact ⟨2, rfl, rfl⟩
    · exact ⟨1, rfl, rfl⟩
    · exact ⟨0, rfl, rfl⟩
    · simp at hs01
  rcases hphase with ⟨phase, rfl, rfl⟩
  have hStep : ∀ {locs : Environment F Nat} {st : Cryptix.CertiBlake2b.State}
      {b0 b1 b2 : Cryptix.CertiBlake2b.Block} {e0 e1 e2 bNext : Aiur.Generic.Expr F}
      {hb he : Heap F} {res : SourceValue F},
      locs.find? (·.1 == "va") = some ("va", .tuple [wordPV st.v0, wordPV st.v1, wordPV st.v2, wordPV st.v3]) →
      locs.find? (·.1 == "vb") = some ("vb", .tuple [u64v st.v4, u64v st.v5, u64v st.v6, u64v st.v7]) →
      locs.find? (·.1 == "vc") = some ("vc", .tuple [wordPV st.v8, wordPV st.v9, wordPV st.v10, wordPV st.v11]) →
      locs.find? (·.1 == "vd") = some ("vd", .tuple [u64v st.v12, u64v st.v13, u64v st.v14, u64v st.v15]) →
      locs.find? (·.1 == "s0") = some ("s0", .field (selS0 phase)) →
      locs.find? (·.1 == "s1") = some ("s1", .field (selS1 phase)) →
      (∀ {v h1}, EvalExpr world [] locs e0 hb v h1 → v = block128PV b0 ∧ h1 = hb) →
      (∀ {v h1}, EvalExpr world [] locs e1 hb v h1 → v = block128PV b1 ∧ h1 = hb) →
      (∀ {v h1}, EvalExpr world [] locs e2 hb v h1 → v = block128PV b2 ∧ h1 = hb) →
      EvalExpr world [] locs
        (.letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
          (.call "BytesPrim::b2p_round_sel" (some [])
            [.var "va", .var "vb", .var "vc", .var "vd", e0, e1, e2, .var "s0", .var "s1"])
          bNext) hb res he →
      let mb := sel3 phase b0 b1 b2
      let st' := Cryptix.CertiBlake2b.roundDiag (Cryptix.CertiBlake2b.roundCol st mb) mb
      EvalExpr world []
        (("va", .tuple [wordPV st'.v0, wordPV st'.v1, wordPV st'.v2, wordPV st'.v3]) ::
         ("vb", .tuple [u64v st'.v4, u64v st'.v5, u64v st'.v6, u64v st'.v7]) ::
         ("vc", .tuple [wordPV st'.v8, wordPV st'.v9, wordPV st'.v10, wordPV st'.v11]) ::
         ("vd", .tuple [u64v st'.v12, u64v st'.v13, u64v st'.v14, u64v st'.v15]) :: locs)
        bNext hb res he := by
    intro locs st b0 b1 b2 e0 e1 e2 bNext hb he res hva hvb hvc hvd hs0 hs1 he0 he1 he2 de
    obtain ⟨_, _, _, _, _, evC, evB⟩ := evalExpr_let_tuple4_inv de
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ea, eb, ec, ed, d0, d1, d2, es0, es1, cal⟩ := evalExpr_call9_inv evC
    obtain ⟨rfl, rfl⟩ := eval_var_symm hva ea
    obtain ⟨rfl, rfl⟩ := eval_var_symm hvb eb
    obtain ⟨rfl, rfl⟩ := eval_var_symm hvc ec
    obtain ⟨rfl, rfl⟩ := eval_var_symm hvd ed
    obtain ⟨rfl, rfl⟩ := he0 d0
    obtain ⟨rfl, rfl⟩ := he1 d1
    obtain ⟨rfl, rfl⟩ := he2 d2
    obtain ⟨rfl, rfl⟩ := eval_var_symm hs0 es0
    obtain ⟨rfl, rfl⟩ := eval_var_symm hs1 es1
    obtain ⟨hst', rfl⟩ := eval_b2p_round_sel fc w cal
    simp only [state4PV, Value.tuple.injEq, List.cons.injEq, and_true] at hst'
    rcases hst' with ⟨rfl, rfl, rfl, rfl⟩
    exact evB
  have k1 := hStep (b0 := Cryptix.CertiBlake2b.sigmaBlock 0 m)
    (b1 := Cryptix.CertiBlake2b.sigmaBlock 4 m)
    (b2 := Cryptix.CertiBlake2b.sigmaBlock 8 m)
    (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (fun d => eval_var_eq (by solve_find) d)
    (fun d => eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    (fun d => eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    b3
  have k2 := hStep (b0 := Cryptix.CertiBlake2b.sigmaBlock 1 m)
    (b1 := Cryptix.CertiBlake2b.sigmaBlock 5 m)
    (b2 := Cryptix.CertiBlake2b.sigmaBlock 9 m)
    find?_head (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (fun d => eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    (fun d => eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    (fun d => eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    k1
  have k3 := hStep (b0 := Cryptix.CertiBlake2b.sigmaBlock 2 m)
    (b1 := Cryptix.CertiBlake2b.sigmaBlock 6 m)
    (b2 := Cryptix.CertiBlake2b.sigmaBlock 10 m)
    find?_head (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (fun d => eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    (fun d => eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    (fun d => eval_var_eq (by solve_find) d)
    k2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ea4, eb4, ec4, ed4, d40, d41, d42, es40, es41, cal4⟩ := evalExpr_call9_inv k3
  obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head ea4
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) eb4
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec4
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ed4
  obtain ⟨rfl, rfl⟩ := eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d40
  obtain ⟨rfl, rfl⟩ := eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d41
  obtain ⟨rfl, rfl⟩ := eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d42
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) es40
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) es41
  obtain ⟨hr4, rfl⟩ := eval_b2p_round_sel fc w cal4
  refine ⟨rfl, ?_⟩
  fin_cases phase
  · exact Or.inl ⟨rfl, rfl, hr4⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, hr4⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl, hr4⟩)

theorem eval_b2p_round_base {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimB2RoundWorld world) : B2Round1Contract world :=
  fun ev => eval_b2p_round fc w ev

theorem eval_blake2b_round6_sel_base {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimB2RoundWorld world) : B2Round6SelContract world := by
  intro s m s0F h h' r ev
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::blake2b_round6_sel"
    ["va", "vb", "vc", "vd", "m", "s0"]
    (toFieldExpr (blake2bRound6SelBody "BytesPrim::")) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [blake2bRound6SelBody, toFieldExpr, seqE, constrainEqE, callE, mulE, subE, litE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  -- s0 * (s0 - 1) = 0
  obtain ⟨_, _, dass0, b1⟩ := evalExpr_let_wildcard_inv body
  obtain ⟨_, _, _, dm0, dz0, heq0, _⟩ := evalExpr_assertEq_inv dass0
  obtain ⟨_, _, _, dv0a, dsub0, opm0⟩ := evalExpr_binary_inv dm0
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) dv0a
  obtain ⟨_, _, _, dv0b, dl0, ops0⟩ := evalExpr_binary_inv dsub0
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) dv0b
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dl0
  obtain rfl := binop_sub ops0
  obtain rfl := binop_mul opm0
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dz0
  have hs0_bool : s0F = 0 ∨ s0F = 1 := by
    have h0 := Value.field.inj heq0
    simp only [Nat.cast_one, Nat.cast_zero, mul_eq_zero, sub_eq_zero] at h0
    exact h0
  have hphase : ∃ phase : Fin 3, (phase = 0 ∨ phase = 2) ∧ s0F = selS0 phase ∧ (0 : F) = selS1 phase := by
    rcases hs0_bool with rfl | rfl
    · exact ⟨2, Or.inr rfl, rfl, rfl⟩
    · exact ⟨0, Or.inl rfl, rfl, rfl⟩
  rcases hphase with ⟨phase, hph02, rfl, h0s1⟩
  have hStep : ∀ {locs : Environment F Nat} {st : Cryptix.CertiBlake2b.State}
      {b0 b2 : Cryptix.CertiBlake2b.Block} {e0 e2 bNext : Aiur.Generic.Expr F}
      {hb he : Heap F} {res : SourceValue F},
      locs.find? (·.1 == "va") = some ("va", .tuple [wordPV st.v0, wordPV st.v1, wordPV st.v2, wordPV st.v3]) →
      locs.find? (·.1 == "vb") = some ("vb", .tuple [u64v st.v4, u64v st.v5, u64v st.v6, u64v st.v7]) →
      locs.find? (·.1 == "vc") = some ("vc", .tuple [wordPV st.v8, wordPV st.v9, wordPV st.v10, wordPV st.v11]) →
      locs.find? (·.1 == "vd") = some ("vd", .tuple [u64v st.v12, u64v st.v13, u64v st.v14, u64v st.v15]) →
      locs.find? (·.1 == "m") = some ("m", block128PV m) →
      locs.find? (·.1 == "s0") = some ("s0", .field (selS0 phase)) →
      (∀ {v h1}, EvalExpr world [] locs e0 hb v h1 → v = block128PV b0 ∧ h1 = hb) →
      (∀ {v h1}, EvalExpr world [] locs e2 hb v h1 → v = block128PV b2 ∧ h1 = hb) →
      EvalExpr world [] locs
        (.letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
          (.call "BytesPrim::b2p_round_sel" (some [])
            [.var "va", .var "vb", .var "vc", .var "vd", e0, .var "m", e2, .var "s0", .literal ((0 : Nat) : F)])
          bNext) hb res he →
      let mb := sel3 phase b0 m b2
      let st' := Cryptix.CertiBlake2b.roundDiag (Cryptix.CertiBlake2b.roundCol st mb) mb
      EvalExpr world []
        (("va", .tuple [wordPV st'.v0, wordPV st'.v1, wordPV st'.v2, wordPV st'.v3]) ::
         ("vb", .tuple [u64v st'.v4, u64v st'.v5, u64v st'.v6, u64v st'.v7]) ::
         ("vc", .tuple [wordPV st'.v8, wordPV st'.v9, wordPV st'.v10, wordPV st'.v11]) ::
         ("vd", .tuple [u64v st'.v12, u64v st'.v13, u64v st'.v14, u64v st'.v15]) :: locs)
        bNext hb res he := by
    intro locs st b0 b2 e0 e2 bNext hb he res hva hvb hvc hvd hm hs0 he0 he2 de
    obtain ⟨_, _, _, _, _, evC, evB⟩ := evalExpr_let_tuple4_inv de
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ea, eb, ec, ed, d0, d1, d2, es0, es1, cal⟩ := evalExpr_call9_inv evC
    obtain ⟨rfl, rfl⟩ := eval_var_symm hva ea
    obtain ⟨rfl, rfl⟩ := eval_var_symm hvb eb
    obtain ⟨rfl, rfl⟩ := eval_var_symm hvc ec
    obtain ⟨rfl, rfl⟩ := eval_var_symm hvd ed
    obtain ⟨rfl, rfl⟩ := he0 d0
    obtain ⟨rfl, rfl⟩ := eval_var_symm hm d1
    obtain ⟨rfl, rfl⟩ := he2 d2
    obtain ⟨rfl, rfl⟩ := eval_var_symm hs0 es0
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv es1
    simp only [Nat.cast_zero] at cal
    rw [h0s1] at cal
    obtain ⟨hst', rfl⟩ := eval_b2p_round_sel fc w cal
    simp only [state4PV, Value.tuple.injEq, List.cons.injEq, and_true] at hst'
    rcases hst' with ⟨rfl, rfl, rfl, rfl⟩
    exact evB
  have k1 := hStep (b0 := Cryptix.CertiBlake2b.sigmaBlock 0 m) (b2 := Cryptix.CertiBlake2b.sigmaBlock 6 m)
    (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (fun d => eval_var_eq (by solve_find) d)
    (fun d => eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    b1
  have k2 := hStep (b0 := Cryptix.CertiBlake2b.sigmaBlock 1 m) (b2 := Cryptix.CertiBlake2b.sigmaBlock 7 m)
    find?_head (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (fun d => eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    (fun d => eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    k1
  have k3 := hStep (b0 := Cryptix.CertiBlake2b.sigmaBlock 2 m) (b2 := Cryptix.CertiBlake2b.sigmaBlock 8 m)
    find?_head (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (fun d => eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    (fun d => eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    k2
  have k4 := hStep (b0 := Cryptix.CertiBlake2b.sigmaBlock 3 m) (b2 := Cryptix.CertiBlake2b.sigmaBlock 9 m)
    find?_head (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (fun d => eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    (fun d => eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    k3
  have k5 := hStep (b0 := Cryptix.CertiBlake2b.sigmaBlock 4 m) (b2 := Cryptix.CertiBlake2b.sigmaBlock 10 m)
    find?_head (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (fun d => eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    (fun d => eval_var_eq (by solve_find) d)
    k4
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ea6, eb6, ec6, ed6, d60, d61, d62, es60, es61, cal6⟩ := evalExpr_call9_inv k5
  obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head ea6
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) eb6
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec6
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ed6
  obtain ⟨rfl, rfl⟩ := eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d60
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d61
  obtain ⟨rfl, rfl⟩ := eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d62
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) es60
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv es61
  simp only [Nat.cast_zero] at cal6
  rw [h0s1] at cal6
  obtain ⟨hr6, rfl⟩ := eval_b2p_round_sel fc w cal6
  refine ⟨rfl, ?_⟩
  rcases hph02 with rfl | rfl
  · exact Or.inl ⟨rfl, hr6⟩
  · exact Or.inr ⟨rfl, hr6⟩

private def sel4 {α : Type} (phase : Fin 4) (a b c d : α) : α :=
  match phase with
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

private def sel4S0 (phase : Fin 4) : F :=
  match phase with | ⟨0, _⟩ => 1 | _ => 0

private def sel4S1 (phase : Fin 4) : F :=
  match phase with | ⟨1, _⟩ => 1 | _ => 0

private def sel4S2 (phase : Fin 4) : F :=
  match phase with | ⟨2, _⟩ => 1 | _ => 0

private theorem eval_b2p_sel4_key {world : World F} {locals : Environment F Nat}
    {n0 n1 n2 n3 : String} {s0F s1F s2F s3F v0F v1F v2F v3F : F} {h h' : Heap F} {r : SourceValue F}
    (hs0 : locals.find? (·.1 == "s0") = some ("s0", .field s0F))
    (hs1 : locals.find? (·.1 == "s1") = some ("s1", .field s1F))
    (hs2 : locals.find? (·.1 == "s2") = some ("s2", .field s2F))
    (hs3 : locals.find? (·.1 == "s3") = some ("s3", .field s3F))
    (h0 : locals.find? (·.1 == n0) = some (n0, .field v0F))
    (h1 : locals.find? (·.1 == n1) = some (n1, .field v1F))
    (h2 : locals.find? (·.1 == n2) = some (n2, .field v2F))
    (h3 : locals.find? (·.1 == n3) = some (n3, .field v3F))
    (ev : EvalExpr world [] locals
      (.binary .add
        (.binary .add
          (.binary .add (.binary .mul (.var "s0") (.var n0)) (.binary .mul (.var "s1") (.var n1)))
          (.binary .mul (.var "s2") (.var n2)))
        (.binary .mul (.var "s3") (.var n3))) h r h') :
    h' = h := by
  obtain ⟨_, _, _, eA2, eM3, opA3⟩ := evalExpr_binary_inv ev
  obtain ⟨_, _, _, eA1, eM2, opA2⟩ := evalExpr_binary_inv eA2
  obtain ⟨_, _, _, eM0, eM1, opA1⟩ := evalExpr_binary_inv eA1
  obtain ⟨_, _, _, ds0, dv0, opM0⟩ := evalExpr_binary_inv eM0
  obtain ⟨rfl, rfl⟩ := eval_var_symm hs0 ds0
  obtain ⟨rfl, rfl⟩ := eval_var_symm h0 dv0
  obtain rfl := binop_mul opM0
  obtain ⟨_, _, _, ds1, dv1, opM1⟩ := evalExpr_binary_inv eM1
  obtain ⟨rfl, rfl⟩ := eval_var_symm hs1 ds1
  obtain ⟨rfl, rfl⟩ := eval_var_symm h1 dv1
  obtain rfl := binop_mul opM1
  obtain rfl := binop_add opA1
  obtain ⟨_, _, _, ds2, dv2, opM2⟩ := evalExpr_binary_inv eM2
  obtain ⟨rfl, rfl⟩ := eval_var_symm hs2 ds2
  obtain ⟨rfl, rfl⟩ := eval_var_symm h2 dv2
  obtain rfl := binop_mul opM2
  obtain rfl := binop_add opA2
  obtain ⟨_, _, _, ds3, dv3, opM3⟩ := evalExpr_binary_inv eM3
  obtain ⟨rfl, rfl⟩ := eval_var_symm hs3 ds3
  obtain ⟨rfl, rfl⟩ := eval_var_symm h3 dv3
  obtain rfl := binop_mul opM3
  obtain rfl := binop_add opA3
  rfl

private theorem eval_b2p_carry3_sel4 {world : World F} (fc : FieldCompatible F)
    {locals : Environment F Nat} {phase : Fin 4}
    {sum0Nm sum1Nm sum2Nm sum3Nm resNm c0Nm c1Nm c2Nm c3Nm msg : String}
    {sum0F sum1F sum2F sum3F resF : F}
    {body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (.letValue (.bind c0Nm)
        (.binary .div (.binary .sub (.var sum0Nm) (.var resNm)) (.literal ((4294967296 : Nat) : F)))
      (.letValue (.bind c1Nm)
        (.binary .div (.binary .sub (.var sum1Nm) (.var resNm)) (.literal ((4294967296 : Nat) : F)))
      (.letValue (.bind c2Nm)
        (.binary .div (.binary .sub (.var sum2Nm) (.var resNm)) (.literal ((4294967296 : Nat) : F)))
      (.letValue (.bind c3Nm)
        (.binary .div (.binary .sub (.var sum3Nm) (.var resNm)) (.literal ((4294967296 : Nat) : F)))
      (.letValue .wildcard
        (.builtin (.assertEq { message := some msg, runtimeCheck := false })
          [ .binary .add (.binary .add (.binary .add
              (.binary .mul (.var "s0") (.binary .mul (.binary .mul (.var c0Nm) (.binary .sub (.var c0Nm) (.literal (1 : F)))) (.binary .sub (.var c0Nm) (.literal ((2 : Nat) : F)))))
              (.binary .mul (.var "s1") (.binary .mul (.binary .mul (.var c1Nm) (.binary .sub (.var c1Nm) (.literal (1 : F)))) (.binary .sub (.var c1Nm) (.literal ((2 : Nat) : F))))))
              (.binary .mul (.var "s2") (.binary .mul (.binary .mul (.var c2Nm) (.binary .sub (.var c2Nm) (.literal (1 : F)))) (.binary .sub (.var c2Nm) (.literal ((2 : Nat) : F))))))
              (.binary .mul (.var "s3") (.binary .mul (.binary .mul (.var c3Nm) (.binary .sub (.var c3Nm) (.literal (1 : F)))) (.binary .sub (.var c3Nm) (.literal ((2 : Nat) : F)))))
          , .literal ((0 : Nat) : F) ])
        body))))) h r h')
    (hs0 : locals.find? (·.1 == "s0") = some ("s0", .field (sel4S0 phase)))
    (hs1 : locals.find? (·.1 == "s1") = some ("s1", .field (sel4S1 phase)))
    (hs2 : locals.find? (·.1 == "s2") = some ("s2", .field (sel4S2 phase)))
    (hs3 : locals.find? (·.1 == "s3") = some ("s3", .field ((1 : F) - sel4S0 phase - sel4S1 phase - sel4S2 phase)))
    (hsum0 : locals.find? (·.1 == sum0Nm) = some (sum0Nm, .field sum0F))
    (hsum1 : locals.find? (·.1 == sum1Nm) = some (sum1Nm, .field sum1F))
    (hsum2 : locals.find? (·.1 == sum2Nm) = some (sum2Nm, .field sum2F))
    (hsum3 : locals.find? (·.1 == sum3Nm) = some (sum3Nm, .field sum3F))
    (hres : locals.find? (·.1 == resNm) = some (resNm, .field resF))
    (hne10 : (c1Nm == c0Nm) = false) (hne20 : (c2Nm == c0Nm) = false) (hne21 : (c2Nm == c1Nm) = false)
    (hne30 : (c3Nm == c0Nm) = false) (hne31 : (c3Nm == c1Nm) = false) (hne32 : (c3Nm == c2Nm) = false)
    (hne_s : ∀ c ∈ [c0Nm, c1Nm, c2Nm, c3Nm], ∀ k ∈ ["s0", "s1", "s2", "s3", sum1Nm, sum2Nm, sum3Nm, resNm], (c == k) = false) :
    let c0F : F := (sum0F - resF) / (4294967296 : F)
    let c1F : F := (sum1F - resF) / (4294967296 : F)
    let c2F : F := (sum2F - resF) / (4294967296 : F)
    let c3F : F := (sum3F - resF) / (4294967296 : F)
    let cSel : F := sel4 phase c0F c1F c2F c3F
    cSel * (cSel - 1) * (cSel - 2) = 0 ∧
    EvalExpr world [] ((c3Nm, .field c3F) :: (c2Nm, .field c2F) :: (c1Nm, .field c1F) :: (c0Nm, .field c0F) :: locals) body h r h' := by
  simp only [Nat.cast_zero, Nat.cast_ofNat] at ev
  have hbase_ne : (4294967296 : F) ≠ 0 := by
    intro h0
    have heq : (4294967296 : Nat) = 0 :=
      (fieldCompatible_to_u32 fc) (show (4294967296 : Nat) < 3 * U32.base by unfold U32.base; omega)
        (show (0 : Nat) < 3 * U32.base by unfold U32.base; omega) (by simpa using h0)
    omega
  have hDiv : ∀ {ls : Environment F Nat} {sN rN : String} {sF rF : F} {hb he : Heap F} {v : SourceValue F},
      ls.find? (·.1 == sN) = some (sN, .field sF) →
      ls.find? (·.1 == rN) = some (rN, .field rF) →
      EvalExpr world [] ls (.binary .div (.binary .sub (.var sN) (.var rN)) (.literal (4294967296 : F))) hb v he →
      v = .field ((sF - rF) / (4294967296 : F)) ∧ he = hb := by
    intro ls sN rN sF rF hb he v hfs hfr de
    obtain ⟨_, _, _, dsub, dbase, opdiv⟩ := evalExpr_binary_inv de
    obtain ⟨_, _, _, ds, dr, opsub⟩ := evalExpr_binary_inv dsub
    obtain ⟨rfl, rfl⟩ := eval_var_symm hfs ds
    obtain ⟨rfl, rfl⟩ := eval_var_symm hfr dr
    obtain rfl := binop_sub opsub
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dbase
    obtain rfl := binop_div hbase_ne opdiv
    exact ⟨rfl, rfl⟩
  have hne := fun c hc k hk => hne_s c hc k hk
  obtain ⟨_, _, dc0, k1⟩ := evalExpr_let_bind_inv ev
  obtain ⟨rfl, rfl⟩ := hDiv hsum0 hres dc0
  obtain ⟨_, _, dc1, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨rfl, rfl⟩ := hDiv
    (by rw [find?_tail (hne c0Nm (by simp) sum1Nm (by simp))]; exact hsum1)
    (by rw [find?_tail (hne c0Nm (by simp) resNm (by simp))]; exact hres) dc1
  obtain ⟨_, _, dc2, k3⟩ := evalExpr_let_bind_inv k2
  obtain ⟨rfl, rfl⟩ := hDiv
    (by rw [find?_tail (hne c1Nm (by simp) sum2Nm (by simp)), find?_tail (hne c0Nm (by simp) sum2Nm (by simp))]; exact hsum2)
    (by rw [find?_tail (hne c1Nm (by simp) resNm (by simp)), find?_tail (hne c0Nm (by simp) resNm (by simp))]; exact hres) dc2
  obtain ⟨_, _, dc3, k4⟩ := evalExpr_let_bind_inv k3
  obtain ⟨rfl, rfl⟩ := hDiv
    (by rw [find?_tail (hne c2Nm (by simp) sum3Nm (by simp)), find?_tail (hne c1Nm (by simp) sum3Nm (by simp)),
            find?_tail (hne c0Nm (by simp) sum3Nm (by simp))]; exact hsum3)
    (by rw [find?_tail (hne c2Nm (by simp) resNm (by simp)), find?_tail (hne c1Nm (by simp) resNm (by simp)),
            find?_tail (hne c0Nm (by simp) resNm (by simp))]; exact hres) dc3
  obtain ⟨_, _, dass, k5⟩ := evalExpr_let_wildcard_inv k4
  obtain ⟨_, _, _, dpoly, dz, heq, _⟩ := evalExpr_assertEq_inv dass
  obtain ⟨_, _, _, dA012, dT3, opA3⟩ := evalExpr_binary_inv dpoly
  obtain ⟨_, _, _, dA01, dT2, opA2⟩ := evalExpr_binary_inv dA012
  obtain ⟨_, _, _, dT0, dT1, opA1⟩ := evalExpr_binary_inv dA01
  set c0F : F := (sum0F - resF) / (4294967296 : F)
  set c1F : F := (sum1F - resF) / (4294967296 : F)
  set c2F : F := (sum2F - resF) / (4294967296 : F)
  set c3F : F := (sum3F - resF) / (4294967296 : F)
  let ls4 : Environment F Nat := (c3Nm, .field c3F) :: (c2Nm, .field c2F) :: (c1Nm, .field c1F) :: (c0Nm, .field c0F) :: locals
  have hfs0 : ls4.find? (·.1 == "s0") = some ("s0", .field (sel4S0 phase)) := by
    dsimp only [ls4]
    rw [find?_tail (hne c3Nm (by simp) "s0" (by simp)), find?_tail (hne c2Nm (by simp) "s0" (by simp)),
        find?_tail (hne c1Nm (by simp) "s0" (by simp)), find?_tail (hne c0Nm (by simp) "s0" (by simp))]; exact hs0
  have hfs1 : ls4.find? (·.1 == "s1") = some ("s1", .field (sel4S1 phase)) := by
    dsimp only [ls4]
    rw [find?_tail (hne c3Nm (by simp) "s1" (by simp)), find?_tail (hne c2Nm (by simp) "s1" (by simp)),
        find?_tail (hne c1Nm (by simp) "s1" (by simp)), find?_tail (hne c0Nm (by simp) "s1" (by simp))]; exact hs1
  have hfs2 : ls4.find? (·.1 == "s2") = some ("s2", .field (sel4S2 phase)) := by
    dsimp only [ls4]
    rw [find?_tail (hne c3Nm (by simp) "s2" (by simp)), find?_tail (hne c2Nm (by simp) "s2" (by simp)),
        find?_tail (hne c1Nm (by simp) "s2" (by simp)), find?_tail (hne c0Nm (by simp) "s2" (by simp))]; exact hs2
  have hfs3 : ls4.find? (·.1 == "s3") = some ("s3", .field ((1 : F) - sel4S0 phase - sel4S1 phase - sel4S2 phase)) := by
    dsimp only [ls4]
    rw [find?_tail (hne c3Nm (by simp) "s3" (by simp)), find?_tail (hne c2Nm (by simp) "s3" (by simp)),
        find?_tail (hne c1Nm (by simp) "s3" (by simp)), find?_tail (hne c0Nm (by simp) "s3" (by simp))]; exact hs3
  have hfc0 : ls4.find? (·.1 == c0Nm) = some (c0Nm, .field c0F) := by
    dsimp only [ls4]; rw [find?_tail hne30, find?_tail hne20, find?_tail hne10]; exact find?_head
  have hfc1 : ls4.find? (·.1 == c1Nm) = some (c1Nm, .field c1F) := by
    dsimp only [ls4]; rw [find?_tail hne31, find?_tail hne21]; exact find?_head
  have hfc2 : ls4.find? (·.1 == c2Nm) = some (c2Nm, .field c2F) := by
    dsimp only [ls4]; rw [find?_tail hne32]; exact find?_head
  obtain ⟨rfl, rfl⟩ := eval_b2p_carry3_term hfs0 hfc0 dT0
  obtain ⟨rfl, rfl⟩ := eval_b2p_carry3_term hfs1 hfc1 dT1
  obtain rfl := binop_add opA1
  obtain ⟨rfl, rfl⟩ := eval_b2p_carry3_term hfs2 hfc2 dT2
  obtain rfl := binop_add opA2
  obtain ⟨rfl, rfl⟩ := eval_b2p_carry3_term hfs3 find?_head dT3
  obtain rfl := binop_add opA3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dz
  have hpoly := Value.field.inj heq
  refine ⟨?_, k5⟩
  fin_cases phase <;> simp only [sel4, sel4S0, sel4S1, sel4S2] at hpoly ⊢ <;>
    simpa [zero_mul, one_mul, add_zero, zero_add, sub_zero, sub_self] using hpoly

private theorem eval_b2p_add3_sel4_rotr_core {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimB2RoundWorld world) {a b m0 m1 m2 m3 d : UInt64} {phase : Fin 4}
    {msgLo msgHi o0 o1 o2 o3 o4 o5 o6 o7 : String}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world []
      [("a", wordPV a), ("b", u64v b),
       ("ms", .tuple [wordPV m0, wordPV m1, wordPV m2, wordPV m3]),
       ("sel", .tuple [.field (sel4S0 phase), .field (sel4S1 phase), .field (sel4S2 phase)]),
       ("d", u64v d)]
      (toFieldExpr (b2pAdd3Sel4XorRotrBody msgLo msgHi o0 o1 o2 o3 o4 o5 o6 o7)) h r h') :
    let x := sel4 phase m0 m1 m2 m3
    ∃ (r0 r1 r2 r3 r4 r5 r6 r7 : UInt8) (v2 : SourceValue F) (envTail : Environment F Nat),
      u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7 = a + b + x ∧
      r = .tuple [wordPV (a + b + x), v2] ∧
      (envTail.find? (·.1 == "x0") = some ("x0", bv (u64b d 0 ^^^ r0)) ∧
       envTail.find? (·.1 == "x1") = some ("x1", bv (u64b d 1 ^^^ r1)) ∧
       envTail.find? (·.1 == "x2") = some ("x2", bv (u64b d 2 ^^^ r2)) ∧
       envTail.find? (·.1 == "x3") = some ("x3", bv (u64b d 3 ^^^ r3)) ∧
       envTail.find? (·.1 == "x4") = some ("x4", bv (u64b d 4 ^^^ r4)) ∧
       envTail.find? (·.1 == "x5") = some ("x5", bv (u64b d 5 ^^^ r5)) ∧
       envTail.find? (·.1 == "x6") = some ("x6", bv (u64b d 6 ^^^ r6)) ∧
       envTail.find? (·.1 == "x7") = some ("x7", bv (u64b d 7 ^^^ r7))) ∧
      EvalExpr world [] envTail
        (.array [.var o0, .var o1, .var o2, .var o3, .var o4, .var o5, .var o6, .var o7])
        h v2 h' := by
  simp only [b2pAdd3Sel4XorRotrBody, toFieldExpr, letE, seqE, callE, addE, subE, mulE, divE, litE, vE,
    constrainEqE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
  -- s0, s1, s2, s3
  obtain ⟨_, _, evS0, k_s0⟩ := evalExpr_let_bind_inv ev
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl evS0
  obtain ⟨_, _, evS1, k_s1⟩ := evalExpr_let_bind_inv k_s0
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl evS1
  obtain ⟨_, _, evS2, k_s2⟩ := evalExpr_let_bind_inv k_s1
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl evS2
  obtain ⟨_, _, evS3, k_s3⟩ := evalExpr_let_bind_inv k_s2
  obtain ⟨_, _, _, ev1s01, evS2v, opS3⟩ := evalExpr_binary_inv evS3
  obtain ⟨_, _, _, ev1s0, evS1v, opS2⟩ := evalExpr_binary_inv ev1s01
  obtain ⟨_, _, _, ev1l, evS0v, opS1⟩ := evalExpr_binary_inv ev1s0
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev1l
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evS0v
  obtain rfl := binop_sub opS1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evS1v
  obtain rfl := binop_sub opS2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evS2v
  obtain rfl := binop_sub opS3
  simp only [Nat.cast_one] at k_s3
  -- m0, m1, m2, m3
  obtain ⟨_, _, evM0, k_m0⟩ := evalExpr_let_bind_inv k_s3
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl evM0
  obtain ⟨_, _, evM1, k_m1⟩ := evalExpr_let_bind_inv k_m0
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl evM1
  obtain ⟨_, _, evM2, k_m2⟩ := evalExpr_let_bind_inv k_m1
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl evM2
  obtain ⟨_, _, evM3, k0⟩ := evalExpr_let_bind_inv k_m2
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl evM3
  -- ab_lo
  obtain ⟨_, _, evABLo, k1⟩ := evalExpr_let_bind_inv k0
  obtain ⟨_, _, _, evA0, evBLo, opABLo⟩ := evalExpr_binary_inv evABLo
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl evA0
  obtain ⟨_, _, evBV, calBLo⟩ := evalExpr_call1_inv evBLo
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evBV
  obtain ⟨rfl, rfl⟩ := w.blake2b.lo32 calBLo
  obtain rfl := binop_add opABLo
  -- sum_lo0..3
  obtain ⟨_, _, evSL0, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨_, _, _, e1, e2, op1⟩ := evalExpr_binary_inv evSL0
  obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head e1
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl e2
  obtain rfl := binop_add op1
  obtain ⟨_, _, evSL1, k3⟩ := evalExpr_let_bind_inv k2
  obtain ⟨_, _, _, e1, e2, op1⟩ := evalExpr_binary_inv evSL1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e1
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl e2
  obtain rfl := binop_add op1
  obtain ⟨_, _, evSL2, k4⟩ := evalExpr_let_bind_inv k3
  obtain ⟨_, _, _, e1, e2, op1⟩ := evalExpr_binary_inv evSL2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e1
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl e2
  obtain rfl := binop_add op1
  obtain ⟨_, _, evSL3, k4b⟩ := evalExpr_let_bind_inv k4
  obtain ⟨_, _, _, e1, e2, op1⟩ := evalExpr_binary_inv evSL3
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e1
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl e2
  obtain rfl := binop_add op1
  -- raw_lo
  obtain ⟨_, _, evRLo, k5⟩ := evalExpr_let_bind_inv k4b
  obtain ⟨_, evHLo⟩ := evalExpr_hint_inv evRLo
  obtain rfl := eval_b2p_sel4_key (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (by solve_find) (by solve_find) (by solve_find) find?_head evHLo
  -- xor_check_right 0..3
  obtain ⟨r0, k6⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) find?_head k5
  obtain ⟨r1, k7⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k6
  obtain ⟨r2, k8⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k7
  obtain ⟨r3, k9⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k8
  -- res_lo
  obtain ⟨_, _, evResLo, k10⟩ := evalExpr_let_bind_inv k9
  obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w.toBytesPrimBaseWorld
    (by solve_find) (by solve_find) (by solve_find) (by solve_find) evResLo
  -- c_lo0..3 + carry constraint
  obtain ⟨hlo_poly, k11⟩ := eval_b2p_carry3_sel4 fc (phase := phase) k10
    (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (by solve_find) (by solve_find) (by solve_find) (by solve_find) find?_head
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- ab_hi
  obtain ⟨_, _, evABHi, k12⟩ := evalExpr_let_bind_inv k11
  obtain ⟨_, _, _, evA1, evBHi, opABHi⟩ := evalExpr_binary_inv evABHi
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl evA1
  obtain ⟨_, _, evBV2, calBHi⟩ := evalExpr_call1_inv evBHi
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evBV2
  obtain ⟨rfl, rfl⟩ := w.blake2b.hi32 calBHi
  obtain rfl := binop_add opABHi
  -- sum_hi0..3
  obtain ⟨_, _, evSH0, k13⟩ := evalExpr_let_bind_inv k12
  obtain ⟨_, _, _, eh0, ec0, oph0b⟩ := evalExpr_binary_inv evSH0
  obtain ⟨_, _, _, eab0, em0, oph0a⟩ := evalExpr_binary_inv eh0
  obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head eab0
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl em0
  obtain rfl := binop_add oph0a
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec0
  obtain rfl := binop_add oph0b
  obtain ⟨_, _, evSH1, k14⟩ := evalExpr_let_bind_inv k13
  obtain ⟨_, _, _, eh1, ec1, oph1b⟩ := evalExpr_binary_inv evSH1
  obtain ⟨_, _, _, eab1, em1, oph1a⟩ := evalExpr_binary_inv eh1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) eab1
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl em1
  obtain rfl := binop_add oph1a
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec1
  obtain rfl := binop_add oph1b
  obtain ⟨_, _, evSH2, k15⟩ := evalExpr_let_bind_inv k14
  obtain ⟨_, _, _, eh2, ec2, oph2b⟩ := evalExpr_binary_inv evSH2
  obtain ⟨_, _, _, eab2, em2, oph2a⟩ := evalExpr_binary_inv eh2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) eab2
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl em2
  obtain rfl := binop_add oph2a
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec2
  obtain rfl := binop_add oph2b
  obtain ⟨_, _, evSH3, k15b⟩ := evalExpr_let_bind_inv k15
  obtain ⟨_, _, _, eh3, ec3, oph3b⟩ := evalExpr_binary_inv evSH3
  obtain ⟨_, _, _, eab3, em3, oph3a⟩ := evalExpr_binary_inv eh3
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) eab3
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl em3
  obtain rfl := binop_add oph3a
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec3
  obtain rfl := binop_add oph3b
  -- raw_hi
  obtain ⟨_, _, evRHi, k16⟩ := evalExpr_let_bind_inv k15b
  obtain ⟨_, evHHi⟩ := evalExpr_hint_inv evRHi
  obtain rfl := eval_b2p_sel4_key (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (by solve_find) (by solve_find) (by solve_find) find?_head evHHi
  -- xor_check_right 4..7
  obtain ⟨r4, k17⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) find?_head k16
  obtain ⟨r5, k18⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k17
  obtain ⟨r6, k19⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k18
  obtain ⟨r7, k20⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k19
  -- res_hi
  obtain ⟨_, _, evResHi, k21⟩ := evalExpr_let_bind_inv k20
  obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w.toBytesPrimBaseWorld
    (by solve_find) (by solve_find) (by solve_find) (by solve_find) evResHi
  -- c_hi0..3 + carry constraint
  obtain ⟨hhi_poly, k22⟩ := eval_b2p_carry3_sel4 fc (phase := phase) k21
    (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (by solve_find) (by solve_find) (by solve_find) (by solve_find) find?_head
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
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
  have hadd3 : resW = a + b + sel4 phase m0 m1 m2 m3 := by
    fin_cases phase
    · exact u64_add3_sound (fieldCompatible_to_u32 fc) a b m0 resW _ _
        (by dsimp only [sel4]; rw [hresLoNat]) hlo_poly (by dsimp only [sel4]; rw [hresHiNat]) hhi_poly
    · exact u64_add3_sound (fieldCompatible_to_u32 fc) a b m1 resW _ _
        (by dsimp only [sel4]; rw [hresLoNat]) hlo_poly (by dsimp only [sel4]; rw [hresHiNat]) hhi_poly
    · exact u64_add3_sound (fieldCompatible_to_u32 fc) a b m2 resW _ _
        (by dsimp only [sel4]; rw [hresLoNat]) hlo_poly (by dsimp only [sel4]; rw [hresHiNat]) hhi_poly
    · exact u64_add3_sound (fieldCompatible_to_u32 fc) a b m3 resW _ _
        (by dsimp only [sel4]; rw [hresLoNat]) hlo_poly (by dsimp only [sel4]; rw [hresHiNat]) hhi_poly
  obtain ⟨v1, v2, _, ev1, ev2, rfl⟩ := evalExpr_tuple2_inv k22
  obtain ⟨_, _, _, evRL, evRH, rfl⟩ := evalExpr_array2_inv ev1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evRL
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evRH
  refine ⟨r0, r1, r2, r3, r4, r5, r6, r7, v2, _, hadd3, ?_,
    ⟨by solve_find, by solve_find, by solve_find, by solve_find,
     by solve_find, by solve_find, by solve_find, by solve_find⟩, ev2⟩
  simp only [wordPV, ← hadd3, hresLoNat, hresHiNat]

private theorem eval_b2p_add3_sel4_rotr32 {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimB2RoundWorld world) {a b m0 m1 m2 m3 d : UInt64} {phase : Fin 4}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::b2p_add3_sel4_rotr32"
      [wordPV a, u64v b, .tuple [wordPV m0, wordPV m1, wordPV m2, wordPV m3],
       .tuple [.field (sel4S0 phase), .field (sel4S1 phase), .field (sel4S2 phase)],
       u64v d] h r h') :
    let x := sel4 phase m0 m1 m2 m3
    r = .tuple [wordPV (a + b + x), u64v (Cryptix.CertiBlake2b.rotR64 (d ^^^ (a + b + x)) 32)] ∧
    h' = h := by
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::b2p_add3_sel4_rotr32"
    ["a", "b", "ms", "sel", "d"]
    (toFieldExpr b2pAdd3Sel4XorRotr32Body) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, v2, _, hadd, rfl,
    ⟨fx0, fx1, fx2, fx3, fx4, fx5, fx6, fx7⟩, ev2⟩ :=
    eval_b2p_add3_sel4_rotr_core fc w body
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    d0, d1, d2, d3, d4, d5, d6, d7, rfl⟩ := evalExpr_array8_inv ev2
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx4 d0
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx5 d1
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx6 d2
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx7 d3
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx0 d4
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx1 d5
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx2 d6
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx3 d7
  let x := sel4 phase m0 m1 m2 m3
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

private theorem eval_b2p_add3_sel4_rotr16 {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimB2RoundWorld world) {a b m0 m1 m2 m3 d : UInt64} {phase : Fin 4}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::b2p_add3_sel4_rotr16"
      [wordPV a, u64v b, .tuple [wordPV m0, wordPV m1, wordPV m2, wordPV m3],
       .tuple [.field (sel4S0 phase), .field (sel4S1 phase), .field (sel4S2 phase)],
       u64v d] h r h') :
    let y := sel4 phase m0 m1 m2 m3
    r = .tuple [wordPV (a + b + y), u64v (Cryptix.CertiBlake2b.rotR64 (d ^^^ (a + b + y)) 16)] ∧
    h' = h := by
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::b2p_add3_sel4_rotr16"
    ["a", "b", "ms", "sel", "d"]
    (toFieldExpr b2pAdd3Sel4XorRotr16Body) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, v2, _, hadd, rfl,
    ⟨fx0, fx1, fx2, fx3, fx4, fx5, fx6, fx7⟩, ev2⟩ :=
    eval_b2p_add3_sel4_rotr_core fc w body
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    d0, d1, d2, d3, d4, d5, d6, d7, rfl⟩ := evalExpr_array8_inv ev2
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx2 d0
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx3 d1
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx4 d2
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx5 d3
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx6 d4
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx7 d5
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx0 d6
  obtain ⟨rfl, rfl⟩ := eval_var_symm fx1 d7
  let y := sel4 phase m0 m1 m2 m3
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

private theorem eval_b2p_g_sel4_fn {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimB2RoundWorld world)
    {a b c d x0 x1 x2 x3 y0 y1 y2 y3 : UInt64} {phase : Fin 4}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::b2p_g_sel4_fn"
      [wordPV a, u64v b, wordPV c, u64v d,
       .tuple [wordPV x0, wordPV x1, wordPV x2, wordPV x3],
       .tuple [wordPV y0, wordPV y1, wordPV y2, wordPV y3],
       .tuple [.field (sel4S0 phase), .field (sel4S1 phase), .field (sel4S2 phase)]] h r h') :
    let g := Cryptix.CertiBlake2b.mix a b c d (sel4 phase x0 x1 x2 x3) (sel4 phase y0 y1 y2 y3)
    r = .tuple [wordPV g.1, u64v g.2.1, wordPV g.2.2.1, u64v g.2.2.2] ∧ h' = h := by
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::b2p_g_sel4_fn"
    ["a", "b", "c", "d", "xs", "ys", "sel"]
    (toFieldExpr (b2pGSel4FnBody "BytesPrim::")) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [b2pGSel4FnBody, toFieldExpr, callE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨_, _, _, ev1, k1⟩ := evalExpr_let_tuple2_inv body
  obtain ⟨_, _, _, _, _, _, _, _, _, _, e1a, e1b, e1x, e1s, e1d, cal1⟩ := evalExpr_call5_inv ev1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e1a
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e1b
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e1x
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e1s
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e1d
  obtain ⟨hr1, rfl⟩ := eval_b2p_add3_sel4_rotr32 fc w cal1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr1
  rcases hr1 with ⟨rfl, rfl⟩
  obtain ⟨_, _, _, ev2, k2⟩ := evalExpr_let_tuple2_inv k1
  obtain ⟨_, _, _, _, _, _, e2c, e2d, e2b, cal2⟩ := evalExpr_call3_inv ev2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e2c
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e2d
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e2b
  obtain ⟨hr2, rfl⟩ := eval_b2p_add2_rotr24 fc w cal2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr2
  rcases hr2 with ⟨rfl, rfl⟩
  obtain ⟨_, _, _, ev3, k3⟩ := evalExpr_let_tuple2_inv k2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, e3a, e3b, e3y, e3s, e3d, cal3⟩ := evalExpr_call5_inv ev3
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e3a
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e3b
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e3y
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e3s
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e3d
  obtain ⟨hr3, rfl⟩ := eval_b2p_add3_sel4_rotr16 fc w cal3
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr3
  rcases hr3 with ⟨rfl, rfl⟩
  obtain ⟨_, _, _, ev4, k4⟩ := evalExpr_let_tuple2_inv k3
  obtain ⟨_, _, _, _, _, _, e4c, e4d, e4b, cal4⟩ := evalExpr_call3_inv ev4
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e4c
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e4d
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) e4b
  obtain ⟨hr4, rfl⟩ := eval_b2p_add2_rotr63 fc w cal4
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr4
  rcases hr4 with ⟨rfl, rfl⟩
  obtain ⟨_, _, _, _, _, _, _, ea, eb, ec, ed, rfl⟩ := evalExpr_tuple4_inv k4
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ea
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) eb
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ed
  exact ⟨rfl, rfl⟩

private theorem eval_b2p_round_sel4 {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimB2RoundWorld world) {s : Cryptix.CertiBlake2b.State}
    {m0 m1 m2 m3 : Cryptix.CertiBlake2b.Block} {phase : Fin 4}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::b2p_round_sel4"
      [ .tuple [wordPV s.v0, wordPV s.v1, wordPV s.v2, wordPV s.v3]
      , .tuple [u64v s.v4, u64v s.v5, u64v s.v6, u64v s.v7]
      , .tuple [wordPV s.v8, wordPV s.v9, wordPV s.v10, wordPV s.v11]
      , .tuple [u64v s.v12, u64v s.v13, u64v s.v14, u64v s.v15]
      , block128PV m0, block128PV m1, block128PV m2, block128PV m3
      , .tuple [.field (sel4S0 phase), .field (sel4S1 phase), .field (sel4S2 phase)] ] h r h') :
    let m := sel4 phase m0 m1 m2 m3
    r = state4PV (Cryptix.CertiBlake2b.roundDiag (Cryptix.CertiBlake2b.roundCol s m) m) ∧
    h' = h := by
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::b2p_round_sel4"
    ["va", "vb", "vc", "vd", "m0", "m1", "m2", "m3", "sel"]
    (toFieldExpr (b2pRoundSel4Body "BytesPrim::")) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [b2pRoundSel4Body, toFieldExpr, callE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  have hArr4 : ∀ {locals : Environment F Nat} {j : Nat} {w0 w1 w2 w3 : UInt64}
      {hb he : Heap F} {res : SourceValue F},
      locals.find? (·.1 == "m0") = some ("m0", block128PV m0) →
      locals.find? (·.1 == "m1") = some ("m1", block128PV m1) →
      locals.find? (·.1 == "m2") = some ("m2", block128PV m2) →
      locals.find? (·.1 == "m3") = some ("m3", block128PV m3) →
      ([wordPV m0.m0, wordPV m0.m1, wordPV m0.m2, wordPV m0.m3,
        wordPV m0.m4, wordPV m0.m5, wordPV m0.m6, wordPV m0.m7,
        wordPV m0.m8, wordPV m0.m9, wordPV m0.m10, wordPV m0.m11,
        wordPV m0.m12, wordPV m0.m13, wordPV m0.m14, wordPV m0.m15] : List (SourceValue F))[j]? = some (wordPV w0) →
      ([wordPV m1.m0, wordPV m1.m1, wordPV m1.m2, wordPV m1.m3,
        wordPV m1.m4, wordPV m1.m5, wordPV m1.m6, wordPV m1.m7,
        wordPV m1.m8, wordPV m1.m9, wordPV m1.m10, wordPV m1.m11,
        wordPV m1.m12, wordPV m1.m13, wordPV m1.m14, wordPV m1.m15] : List (SourceValue F))[j]? = some (wordPV w1) →
      ([wordPV m2.m0, wordPV m2.m1, wordPV m2.m2, wordPV m2.m3,
        wordPV m2.m4, wordPV m2.m5, wordPV m2.m6, wordPV m2.m7,
        wordPV m2.m8, wordPV m2.m9, wordPV m2.m10, wordPV m2.m11,
        wordPV m2.m12, wordPV m2.m13, wordPV m2.m14, wordPV m2.m15] : List (SourceValue F))[j]? = some (wordPV w2) →
      ([wordPV m3.m0, wordPV m3.m1, wordPV m3.m2, wordPV m3.m3,
        wordPV m3.m4, wordPV m3.m5, wordPV m3.m6, wordPV m3.m7,
        wordPV m3.m8, wordPV m3.m9, wordPV m3.m10, wordPV m3.m11,
        wordPV m3.m12, wordPV m3.m13, wordPV m3.m14, wordPV m3.m15] : List (SourceValue F))[j]? = some (wordPV w3) →
      EvalExpr world [] locals
        (.array [.index (.var "m0") j, .index (.var "m1") j, .index (.var "m2") j, .index (.var "m3") j])
        hb res he →
      res = .tuple [wordPV w0, wordPV w1, wordPV w2, wordPV w3] ∧ he = hb := by
    intro locals j w0 w1 w2 w3 hb he res hm0 hm1 hm2 hm3 g0 g1 g2 g3 de
    obtain ⟨_, _, _, _, _, _, _, d0, d1, d2, d3, rfl⟩ := evalExpr_array4_inv de
    obtain ⟨rfl, rfl⟩ := eval_idx_var hm0 g0 d0
    obtain ⟨rfl, rfl⟩ := eval_idx_var hm1 g1 d1
    obtain ⟨rfl, rfl⟩ := eval_idx_var hm2 g2 d2
    obtain ⟨rfl, rfl⟩ := eval_idx_var hm3 g3 d3
    exact ⟨rfl, rfl⟩
  have hCol : ∀ {locals : Environment F Nat} {n0 n1 n2 n3 : String}
      {i j0 j1 : Nat} {a b c d x0 x1 x2 x3 y0 y1 y2 y3 : UInt64} {bNext : Aiur.Generic.Expr F}
      {hb he : Heap F} {res : SourceValue F},
      locals.find? (·.1 == "va") = some ("va", .tuple [wordPV s.v0, wordPV s.v1, wordPV s.v2, wordPV s.v3]) →
      locals.find? (·.1 == "vb") = some ("vb", .tuple [u64v s.v4, u64v s.v5, u64v s.v6, u64v s.v7]) →
      locals.find? (·.1 == "vc") = some ("vc", .tuple [wordPV s.v8, wordPV s.v9, wordPV s.v10, wordPV s.v11]) →
      locals.find? (·.1 == "vd") = some ("vd", .tuple [u64v s.v12, u64v s.v13, u64v s.v14, u64v s.v15]) →
      locals.find? (·.1 == "m0") = some ("m0", block128PV m0) →
      locals.find? (·.1 == "m1") = some ("m1", block128PV m1) →
      locals.find? (·.1 == "m2") = some ("m2", block128PV m2) →
      locals.find? (·.1 == "m3") = some ("m3", block128PV m3) →
      locals.find? (·.1 == "sel") = some ("sel", .tuple [.field (sel4S0 phase), .field (sel4S1 phase), .field (sel4S2 phase)]) →
      ([wordPV s.v0, wordPV s.v1, wordPV s.v2, wordPV s.v3] : List (SourceValue F))[i]? = some (wordPV a) →
      ([u64v s.v4, u64v s.v5, u64v s.v6, u64v s.v7] : List (SourceValue F))[i]? = some (u64v b) →
      ([wordPV s.v8, wordPV s.v9, wordPV s.v10, wordPV s.v11] : List (SourceValue F))[i]? = some (wordPV c) →
      ([u64v s.v12, u64v s.v13, u64v s.v14, u64v s.v15] : List (SourceValue F))[i]? = some (u64v d) →
      ([wordPV m0.m0, wordPV m0.m1, wordPV m0.m2, wordPV m0.m3, wordPV m0.m4, wordPV m0.m5, wordPV m0.m6, wordPV m0.m7,
        wordPV m0.m8, wordPV m0.m9, wordPV m0.m10, wordPV m0.m11, wordPV m0.m12, wordPV m0.m13, wordPV m0.m14, wordPV m0.m15] : List (SourceValue F))[j0]? = some (wordPV x0) →
      ([wordPV m1.m0, wordPV m1.m1, wordPV m1.m2, wordPV m1.m3, wordPV m1.m4, wordPV m1.m5, wordPV m1.m6, wordPV m1.m7,
        wordPV m1.m8, wordPV m1.m9, wordPV m1.m10, wordPV m1.m11, wordPV m1.m12, wordPV m1.m13, wordPV m1.m14, wordPV m1.m15] : List (SourceValue F))[j0]? = some (wordPV x1) →
      ([wordPV m2.m0, wordPV m2.m1, wordPV m2.m2, wordPV m2.m3, wordPV m2.m4, wordPV m2.m5, wordPV m2.m6, wordPV m2.m7,
        wordPV m2.m8, wordPV m2.m9, wordPV m2.m10, wordPV m2.m11, wordPV m2.m12, wordPV m2.m13, wordPV m2.m14, wordPV m2.m15] : List (SourceValue F))[j0]? = some (wordPV x2) →
      ([wordPV m3.m0, wordPV m3.m1, wordPV m3.m2, wordPV m3.m3, wordPV m3.m4, wordPV m3.m5, wordPV m3.m6, wordPV m3.m7,
        wordPV m3.m8, wordPV m3.m9, wordPV m3.m10, wordPV m3.m11, wordPV m3.m12, wordPV m3.m13, wordPV m3.m14, wordPV m3.m15] : List (SourceValue F))[j0]? = some (wordPV x3) →
      ([wordPV m0.m0, wordPV m0.m1, wordPV m0.m2, wordPV m0.m3, wordPV m0.m4, wordPV m0.m5, wordPV m0.m6, wordPV m0.m7,
        wordPV m0.m8, wordPV m0.m9, wordPV m0.m10, wordPV m0.m11, wordPV m0.m12, wordPV m0.m13, wordPV m0.m14, wordPV m0.m15] : List (SourceValue F))[j1]? = some (wordPV y0) →
      ([wordPV m1.m0, wordPV m1.m1, wordPV m1.m2, wordPV m1.m3, wordPV m1.m4, wordPV m1.m5, wordPV m1.m6, wordPV m1.m7,
        wordPV m1.m8, wordPV m1.m9, wordPV m1.m10, wordPV m1.m11, wordPV m1.m12, wordPV m1.m13, wordPV m1.m14, wordPV m1.m15] : List (SourceValue F))[j1]? = some (wordPV y1) →
      ([wordPV m2.m0, wordPV m2.m1, wordPV m2.m2, wordPV m2.m3, wordPV m2.m4, wordPV m2.m5, wordPV m2.m6, wordPV m2.m7,
        wordPV m2.m8, wordPV m2.m9, wordPV m2.m10, wordPV m2.m11, wordPV m2.m12, wordPV m2.m13, wordPV m2.m14, wordPV m2.m15] : List (SourceValue F))[j1]? = some (wordPV y2) →
      ([wordPV m3.m0, wordPV m3.m1, wordPV m3.m2, wordPV m3.m3, wordPV m3.m4, wordPV m3.m5, wordPV m3.m6, wordPV m3.m7,
        wordPV m3.m8, wordPV m3.m9, wordPV m3.m10, wordPV m3.m11, wordPV m3.m12, wordPV m3.m13, wordPV m3.m14, wordPV m3.m15] : List (SourceValue F))[j1]? = some (wordPV y3) →
      EvalExpr world [] locals
        (.letValue (.tuple [.bind n0, .bind n1, .bind n2, .bind n3])
          (.call "BytesPrim::b2p_g_sel4_fn" (some [])
            [.index (.var "va") i, .index (.var "vb") i, .index (.var "vc") i, .index (.var "vd") i,
             .array [.index (.var "m0") j0, .index (.var "m1") j0, .index (.var "m2") j0, .index (.var "m3") j0],
             .array [.index (.var "m0") j1, .index (.var "m1") j1, .index (.var "m2") j1, .index (.var "m3") j1],
             .var "sel"]) bNext) hb res he →
      let g := Cryptix.CertiBlake2b.mix a b c d (sel4 phase x0 x1 x2 x3) (sel4 phase y0 y1 y2 y3)
      EvalExpr world []
        ((n0, wordPV g.1) :: (n1, u64v g.2.1) :: (n2, wordPV g.2.2.1) :: (n3, u64v g.2.2.2) :: locals)
        bNext hb res he := by
    intro locals n0 n1 n2 n3 i j0 j1 a b c d x0 x1 x2 x3 y0 y1 y2 y3 bNext hb he res
      hva hvb hvc hvd hm0 hm1 hm2 hm3 hsel ga gb gc gd gx0 gx1 gx2 gx3 gy0 gy1 gy2 gy3 de
    obtain ⟨_, _, _, _, _, evC, evB⟩ := evalExpr_let_tuple4_inv de
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ea, eb, ec, ed, exs, eys, esel, cal⟩ := evalExpr_call7_inv evC
    obtain ⟨rfl, rfl⟩ := eval_idx_var hva ga ea
    obtain ⟨rfl, rfl⟩ := eval_idx_var hvb gb eb
    obtain ⟨rfl, rfl⟩ := eval_idx_var hvc gc ec
    obtain ⟨rfl, rfl⟩ := eval_idx_var hvd gd ed
    obtain ⟨rfl, rfl⟩ := hArr4 hm0 hm1 hm2 hm3 gx0 gx1 gx2 gx3 exs
    obtain ⟨rfl, rfl⟩ := hArr4 hm0 hm1 hm2 hm3 gy0 gy1 gy2 gy3 eys
    obtain ⟨rfl, rfl⟩ := eval_var_symm hsel esel
    obtain ⟨hg, rfl⟩ := eval_b2p_g_sel4_fn fc w cal
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hg
    rcases hg with ⟨rfl, rfl, rfl, rfl⟩
    exact evB
  have hDiag : ∀ {locals : Environment F Nat} {n0 n1 n2 n3 : String}
      {j0 j1 : Nat} {a b c d x0 x1 x2 x3 y0 y1 y2 y3 : UInt64} {bNext : Aiur.Generic.Expr F}
      {hb he : Heap F} {res : SourceValue F},
      locals.find? (·.1 == n0) = some (n0, wordPV a) →
      locals.find? (·.1 == n1) = some (n1, u64v b) →
      locals.find? (·.1 == n2) = some (n2, wordPV c) →
      locals.find? (·.1 == n3) = some (n3, u64v d) →
      locals.find? (·.1 == "m0") = some ("m0", block128PV m0) →
      locals.find? (·.1 == "m1") = some ("m1", block128PV m1) →
      locals.find? (·.1 == "m2") = some ("m2", block128PV m2) →
      locals.find? (·.1 == "m3") = some ("m3", block128PV m3) →
      locals.find? (·.1 == "sel") = some ("sel", .tuple [.field (sel4S0 phase), .field (sel4S1 phase), .field (sel4S2 phase)]) →
      ([wordPV m0.m0, wordPV m0.m1, wordPV m0.m2, wordPV m0.m3, wordPV m0.m4, wordPV m0.m5, wordPV m0.m6, wordPV m0.m7,
        wordPV m0.m8, wordPV m0.m9, wordPV m0.m10, wordPV m0.m11, wordPV m0.m12, wordPV m0.m13, wordPV m0.m14, wordPV m0.m15] : List (SourceValue F))[j0]? = some (wordPV x0) →
      ([wordPV m1.m0, wordPV m1.m1, wordPV m1.m2, wordPV m1.m3, wordPV m1.m4, wordPV m1.m5, wordPV m1.m6, wordPV m1.m7,
        wordPV m1.m8, wordPV m1.m9, wordPV m1.m10, wordPV m1.m11, wordPV m1.m12, wordPV m1.m13, wordPV m1.m14, wordPV m1.m15] : List (SourceValue F))[j0]? = some (wordPV x1) →
      ([wordPV m2.m0, wordPV m2.m1, wordPV m2.m2, wordPV m2.m3, wordPV m2.m4, wordPV m2.m5, wordPV m2.m6, wordPV m2.m7,
        wordPV m2.m8, wordPV m2.m9, wordPV m2.m10, wordPV m2.m11, wordPV m2.m12, wordPV m2.m13, wordPV m2.m14, wordPV m2.m15] : List (SourceValue F))[j0]? = some (wordPV x2) →
      ([wordPV m3.m0, wordPV m3.m1, wordPV m3.m2, wordPV m3.m3, wordPV m3.m4, wordPV m3.m5, wordPV m3.m6, wordPV m3.m7,
        wordPV m3.m8, wordPV m3.m9, wordPV m3.m10, wordPV m3.m11, wordPV m3.m12, wordPV m3.m13, wordPV m3.m14, wordPV m3.m15] : List (SourceValue F))[j0]? = some (wordPV x3) →
      ([wordPV m0.m0, wordPV m0.m1, wordPV m0.m2, wordPV m0.m3, wordPV m0.m4, wordPV m0.m5, wordPV m0.m6, wordPV m0.m7,
        wordPV m0.m8, wordPV m0.m9, wordPV m0.m10, wordPV m0.m11, wordPV m0.m12, wordPV m0.m13, wordPV m0.m14, wordPV m0.m15] : List (SourceValue F))[j1]? = some (wordPV y0) →
      ([wordPV m1.m0, wordPV m1.m1, wordPV m1.m2, wordPV m1.m3, wordPV m1.m4, wordPV m1.m5, wordPV m1.m6, wordPV m1.m7,
        wordPV m1.m8, wordPV m1.m9, wordPV m1.m10, wordPV m1.m11, wordPV m1.m12, wordPV m1.m13, wordPV m1.m14, wordPV m1.m15] : List (SourceValue F))[j1]? = some (wordPV y1) →
      ([wordPV m2.m0, wordPV m2.m1, wordPV m2.m2, wordPV m2.m3, wordPV m2.m4, wordPV m2.m5, wordPV m2.m6, wordPV m2.m7,
        wordPV m2.m8, wordPV m2.m9, wordPV m2.m10, wordPV m2.m11, wordPV m2.m12, wordPV m2.m13, wordPV m2.m14, wordPV m2.m15] : List (SourceValue F))[j1]? = some (wordPV y2) →
      ([wordPV m3.m0, wordPV m3.m1, wordPV m3.m2, wordPV m3.m3, wordPV m3.m4, wordPV m3.m5, wordPV m3.m6, wordPV m3.m7,
        wordPV m3.m8, wordPV m3.m9, wordPV m3.m10, wordPV m3.m11, wordPV m3.m12, wordPV m3.m13, wordPV m3.m14, wordPV m3.m15] : List (SourceValue F))[j1]? = some (wordPV y3) →
      EvalExpr world [] locals
        (.letValue (.tuple [.bind n0, .bind n1, .bind n2, .bind n3])
          (.call "BytesPrim::b2p_g_sel4_fn" (some [])
            [.var n0, .var n1, .var n2, .var n3,
             .array [.index (.var "m0") j0, .index (.var "m1") j0, .index (.var "m2") j0, .index (.var "m3") j0],
             .array [.index (.var "m0") j1, .index (.var "m1") j1, .index (.var "m2") j1, .index (.var "m3") j1],
             .var "sel"]) bNext) hb res he →
      let g := Cryptix.CertiBlake2b.mix a b c d (sel4 phase x0 x1 x2 x3) (sel4 phase y0 y1 y2 y3)
      EvalExpr world []
        ((n0, wordPV g.1) :: (n1, u64v g.2.1) :: (n2, wordPV g.2.2.1) :: (n3, u64v g.2.2.2) :: locals)
        bNext hb res he := by
    intro locals n0 n1 n2 n3 j0 j1 a b c d x0 x1 x2 x3 y0 y1 y2 y3 bNext hb he res
      h0 h1 h2 h3 hm0 hm1 hm2 hm3 hsel gx0 gx1 gx2 gx3 gy0 gy1 gy2 gy3 de
    obtain ⟨_, _, _, _, _, evC, evB⟩ := evalExpr_let_tuple4_inv de
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ea, eb, ec, ed, exs, eys, esel, cal⟩ := evalExpr_call7_inv evC
    obtain ⟨rfl, rfl⟩ := eval_var_symm h0 ea
    obtain ⟨rfl, rfl⟩ := eval_var_symm h1 eb
    obtain ⟨rfl, rfl⟩ := eval_var_symm h2 ec
    obtain ⟨rfl, rfl⟩ := eval_var_symm h3 ed
    obtain ⟨rfl, rfl⟩ := hArr4 hm0 hm1 hm2 hm3 gx0 gx1 gx2 gx3 exs
    obtain ⟨rfl, rfl⟩ := hArr4 hm0 hm1 hm2 hm3 gy0 gy1 gy2 gy3 eys
    obtain ⟨rfl, rfl⟩ := eval_var_symm hsel esel
    obtain ⟨hg, rfl⟩ := eval_b2p_g_sel4_fn fc w cal
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hg
    rcases hg with ⟨rfl, rfl, rfl, rfl⟩
    exact evB
  have k1 := hCol (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl body
  have k2 := hCol (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl k1
  have k3 := hCol (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl k2
  have k4 := hCol (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl k3
  have k5 := hDiag (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl rfl rfl rfl rfl rfl rfl k4
  have k6 := hDiag (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl rfl rfl rfl rfl rfl rfl k5
  have k7 := hDiag (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl rfl rfl rfl rfl rfl rfl k6
  have k8 := hDiag (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (by solve_find) (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    rfl rfl rfl rfl rfl rfl rfl rfl k7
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
  fin_cases phase <;> exact ⟨rfl, rfl⟩

theorem eval_blake2b_round3_sel_base {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimB2RoundWorld world) : B2Round3SelContract world := by
  intro s m s0F s1F s2F h h' r ev
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::blake2b_round3_sel"
    ["va", "vb", "vc", "vd", "m", "s0", "s1", "s2"]
    (toFieldExpr (blake2bRound3SelBody "BytesPrim::")) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [blake2bRound3SelBody, toFieldExpr, letE, seqE, constrainEqE, callE, mulE, subE, litE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  -- s0, s1, s2 boolean & pairwise disjoint
  obtain ⟨_, _, dass0, b1⟩ := evalExpr_let_wildcard_inv body
  obtain ⟨_, _, _, dm0, dz0, heq0, _⟩ := evalExpr_assertEq_inv dass0
  obtain ⟨_, _, _, dv0a, dsub0, opm0⟩ := evalExpr_binary_inv dm0
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) dv0a
  obtain ⟨_, _, _, dv0b, dl0, ops0⟩ := evalExpr_binary_inv dsub0
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) dv0b
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dl0
  obtain rfl := binop_sub ops0; obtain rfl := binop_mul opm0
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dz0
  have hs0_bool : s0F = 0 ∨ s0F = 1 := by
    have h0 := Value.field.inj heq0
    simp only [Nat.cast_one, Nat.cast_zero, mul_eq_zero, sub_eq_zero] at h0; exact h0
  obtain ⟨_, _, dass1, b2⟩ := evalExpr_let_wildcard_inv b1
  obtain ⟨_, _, _, dm1, dz1, heq1, _⟩ := evalExpr_assertEq_inv dass1
  obtain ⟨_, _, _, dv1a, dsub1, opm1⟩ := evalExpr_binary_inv dm1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) dv1a
  obtain ⟨_, _, _, dv1b, dl1, ops1⟩ := evalExpr_binary_inv dsub1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) dv1b
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dl1
  obtain rfl := binop_sub ops1; obtain rfl := binop_mul opm1
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dz1
  have hs1_bool : s1F = 0 ∨ s1F = 1 := by
    have h1 := Value.field.inj heq1
    simp only [Nat.cast_one, Nat.cast_zero, mul_eq_zero, sub_eq_zero] at h1; exact h1
  obtain ⟨_, _, dass2, b3⟩ := evalExpr_let_wildcard_inv b2
  obtain ⟨_, _, _, dm2, dz2, heq2, _⟩ := evalExpr_assertEq_inv dass2
  obtain ⟨_, _, _, dv2a, dsub2, opm2⟩ := evalExpr_binary_inv dm2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) dv2a
  obtain ⟨_, _, _, dv2b, dl2, ops2⟩ := evalExpr_binary_inv dsub2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) dv2b
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dl2
  obtain rfl := binop_sub ops2; obtain rfl := binop_mul opm2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dz2
  have hs2_bool : s2F = 0 ∨ s2F = 1 := by
    have h2 := Value.field.inj heq2
    simp only [Nat.cast_one, Nat.cast_zero, mul_eq_zero, sub_eq_zero] at h2; exact h2
  obtain ⟨_, _, dass01, b4⟩ := evalExpr_let_wildcard_inv b3
  obtain ⟨_, _, _, dm01, dz01, heq01, _⟩ := evalExpr_assertEq_inv dass01
  obtain ⟨_, _, _, d01a, d01b, opm01⟩ := evalExpr_binary_inv dm01
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d01a
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d01b
  obtain rfl := binop_mul opm01; obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dz01
  have hs01 : s0F * s1F = 0 := by simpa using Value.field.inj heq01
  obtain ⟨_, _, dass02, b5⟩ := evalExpr_let_wildcard_inv b4
  obtain ⟨_, _, _, dm02, dz02, heq02, _⟩ := evalExpr_assertEq_inv dass02
  obtain ⟨_, _, _, d02a, d02b, opm02⟩ := evalExpr_binary_inv dm02
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d02a
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d02b
  obtain rfl := binop_mul opm02; obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dz02
  have hs02 : s0F * s2F = 0 := by simpa using Value.field.inj heq02
  obtain ⟨_, _, dass12, b6⟩ := evalExpr_let_wildcard_inv b5
  obtain ⟨_, _, _, dm12, dz12, heq12, _⟩ := evalExpr_assertEq_inv dass12
  obtain ⟨_, _, _, d12a, d12b, opm12⟩ := evalExpr_binary_inv dm12
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d12a
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d12b
  obtain rfl := binop_mul opm12; obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dz12
  have hs12 : s1F * s2F = 0 := by simpa using Value.field.inj heq12
  have hphase : ∃ phase : Fin 4, s0F = sel4S0 phase ∧ s1F = sel4S1 phase ∧ s2F = sel4S2 phase := by
    rcases hs0_bool with rfl | rfl <;> rcases hs1_bool with rfl | rfl <;> rcases hs2_bool with rfl | rfl
    · exact ⟨3, rfl, rfl, rfl⟩
    · exact ⟨2, rfl, rfl, rfl⟩
    · exact ⟨1, rfl, rfl, rfl⟩
    · simp at hs12
    · exact ⟨0, rfl, rfl, rfl⟩
    · simp at hs02
    · simp at hs01
    · simp at hs01
  rcases hphase with ⟨phase, rfl, rfl, rfl⟩
  -- let sel = [s0, s1, s2]
  obtain ⟨_, _, evSel, b7⟩ := evalExpr_let_bind_inv b6
  obtain ⟨_, _, _, _, _, ds0, ds1, ds2, rfl⟩ := evalExpr_array3_inv evSel
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ds0
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ds1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ds2
  have hStep : ∀ {locs : Environment F Nat} {st : Cryptix.CertiBlake2b.State}
      {b0 b1 b2 b3 : Cryptix.CertiBlake2b.Block} {e0 e1 e2 e3 bNext : Aiur.Generic.Expr F}
      {hb he : Heap F} {res : SourceValue F},
      locs.find? (·.1 == "va") = some ("va", .tuple [wordPV st.v0, wordPV st.v1, wordPV st.v2, wordPV st.v3]) →
      locs.find? (·.1 == "vb") = some ("vb", .tuple [u64v st.v4, u64v st.v5, u64v st.v6, u64v st.v7]) →
      locs.find? (·.1 == "vc") = some ("vc", .tuple [wordPV st.v8, wordPV st.v9, wordPV st.v10, wordPV st.v11]) →
      locs.find? (·.1 == "vd") = some ("vd", .tuple [u64v st.v12, u64v st.v13, u64v st.v14, u64v st.v15]) →
      locs.find? (·.1 == "sel") = some ("sel", .tuple [.field (sel4S0 phase), .field (sel4S1 phase), .field (sel4S2 phase)]) →
      (∀ {v h1}, EvalExpr world [] locs e0 hb v h1 → v = block128PV b0 ∧ h1 = hb) →
      (∀ {v h1}, EvalExpr world [] locs e1 hb v h1 → v = block128PV b1 ∧ h1 = hb) →
      (∀ {v h1}, EvalExpr world [] locs e2 hb v h1 → v = block128PV b2 ∧ h1 = hb) →
      (∀ {v h1}, EvalExpr world [] locs e3 hb v h1 → v = block128PV b3 ∧ h1 = hb) →
      EvalExpr world [] locs
        (.letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
          (.call "BytesPrim::b2p_round_sel4" (some [])
            [.var "va", .var "vb", .var "vc", .var "vd", e0, e1, e2, e3, .var "sel"])
          bNext) hb res he →
      let mb := sel4 phase b0 b1 b2 b3
      let st' := Cryptix.CertiBlake2b.roundDiag (Cryptix.CertiBlake2b.roundCol st mb) mb
      EvalExpr world []
        (("va", .tuple [wordPV st'.v0, wordPV st'.v1, wordPV st'.v2, wordPV st'.v3]) ::
         ("vb", .tuple [u64v st'.v4, u64v st'.v5, u64v st'.v6, u64v st'.v7]) ::
         ("vc", .tuple [wordPV st'.v8, wordPV st'.v9, wordPV st'.v10, wordPV st'.v11]) ::
         ("vd", .tuple [u64v st'.v12, u64v st'.v13, u64v st'.v14, u64v st'.v15]) :: locs)
        bNext hb res he := by
    intro locs st b0 b1 b2 b3 e0 e1 e2 e3 bNext hb he res hva hvb hvc hvd hsel he0 he1 he2 he3 de
    obtain ⟨_, _, _, _, _, evC, evB⟩ := evalExpr_let_tuple4_inv de
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ea, eb, ec, ed, d0, d1, d2, d3, esel, cal⟩ := evalExpr_call9_inv evC
    obtain ⟨rfl, rfl⟩ := eval_var_symm hva ea
    obtain ⟨rfl, rfl⟩ := eval_var_symm hvb eb
    obtain ⟨rfl, rfl⟩ := eval_var_symm hvc ec
    obtain ⟨rfl, rfl⟩ := eval_var_symm hvd ed
    obtain ⟨rfl, rfl⟩ := he0 d0
    obtain ⟨rfl, rfl⟩ := he1 d1
    obtain ⟨rfl, rfl⟩ := he2 d2
    obtain ⟨rfl, rfl⟩ := he3 d3
    obtain ⟨rfl, rfl⟩ := eval_var_symm hsel esel
    obtain ⟨hst', rfl⟩ := eval_b2p_round_sel4 fc w cal
    simp only [state4PV, Value.tuple.injEq, List.cons.injEq, and_true] at hst'
    rcases hst' with ⟨rfl, rfl, rfl, rfl⟩
    exact evB
  have k1 := hStep (b0 := Cryptix.CertiBlake2b.sigmaBlock 0 m)
    (b1 := Cryptix.CertiBlake2b.sigmaBlock 3 m)
    (b2 := Cryptix.CertiBlake2b.sigmaBlock 6 m)
    (b3 := Cryptix.CertiBlake2b.sigmaBlock 9 m)
    (by solve_find) (by solve_find) (by solve_find) (by solve_find) find?_head
    (fun d => eval_var_eq (by solve_find) d)
    (fun d => eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    (fun d => eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    (fun d => eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    b7
  have k2 := hStep (b0 := Cryptix.CertiBlake2b.sigmaBlock 1 m)
    (b1 := Cryptix.CertiBlake2b.sigmaBlock 4 m)
    (b2 := Cryptix.CertiBlake2b.sigmaBlock 7 m)
    (b3 := Cryptix.CertiBlake2b.sigmaBlock 10 m)
    find?_head (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (fun d => eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    (fun d => eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    (fun d => eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d)
    (fun d => eval_var_eq (by solve_find) d)
    k1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ea3, eb3, ec3, ed3, d30, d31, d32, d33, esel3, cal3⟩ := evalExpr_call9_inv k2
  obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head ea3
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) eb3
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec3
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ed3
  obtain ⟨rfl, rfl⟩ := eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d30
  obtain ⟨rfl, rfl⟩ := eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d31
  obtain ⟨rfl, rfl⟩ := eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d32
  obtain ⟨rfl, rfl⟩ := eval_b2p_permM_base (m := m) (by solve_find) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d33
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) esel3
  obtain ⟨hr3, rfl⟩ := eval_b2p_round_sel4 fc w cal3
  refine ⟨rfl, ?_⟩
  fin_cases phase
  · exact Or.inl ⟨rfl, rfl, rfl, hr3⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, hr3⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hr3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, hr3⟩))


end B2RoundSoundness

end IxCC.AiurBackend.BytesPrimSpec
