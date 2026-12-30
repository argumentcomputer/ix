import IxCCAiur.BytesPrimSpecBase
import Batteries.Tactic.OpenPrivate

/-! # Operational `EvalFn` Contracts for Fixed-Width 1/2-Block `BytesPrim::blake3_hash_*` (`IxCCAiur.BytesPrimSpecHash`) -/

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

open Internal
open private mulE divE constrainEqE pack4U8Vars listNilE listConsE listNilP listConsP u8Idx pack7Expr pack3Expr pack4WordExpr wordToU8sBody cons4U8Body addrEqTailBody addrEqBody digestWordsEqAux digestWordsEqBody byteCrumbs4Body wVar rwVar bVar sVar letUnpackDigest digestToAddrBody addrToDigestBody prependDigestBody digestToStreamBody addrToStreamBody packRevAux packRevExpr take7Aux take7Body bytesEq8Body u64ToLeBody u64FromLeBody u64ToStreamBody u64FromStreamBody u32Of4 z8Expr blake3HashLeaf33Body blake3HashNode65B0Body blake3HashNode65Body blake3HashProj38Body blake3HashProj39Body blake3HashProjBody words8ToU64x4Body words8ToWordP4Body b2pAdd3XorRotrBody b2pAdd3XorRotr32Body b2pAdd3XorRotr16Body b2pAdd2XorRotr24Body b2pAdd2XorRotr63Body b2pGFnBody b2pRoundBody blake2bRound3Body b2pXorWordPU64Body b2pPermM b2pConstU64 b2pXorConstU64 b2m16Compress64Body pack16BytesModBody toFieldExpr isPlainExpr_toFieldExpr checkFnBody from IxCCAiur.BytesPrimCore

section HashSoundness

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 4.6 Fixed-Width 1/2-Block BLAKE3 (`hash_leaf33`, `hash_node65`, `hash_proj`) -/

private theorem eval_u32Of4 {world : World F} (w : BytesPrimHashWorld world)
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
theorem eval_blake3_hash_leaf33_base {world : World F} (w : BytesPrimHashWorld world)
    {v0 v1 v2 v3 v4 v5 v6 v7 r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::blake3_hash_leaf33"
      [.tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h') :
    h' = h ∧
    ∃ ws : Vector UInt32 8,
      .tuple [v0, v1, v2, v3, v4, v5, v6, v7] = digestWordsVal ws ∧
      let bs := (0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList
      r = .tuple ((Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList.map .field) ∧
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs) = Blake3.Pure.digest bs := by
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::blake3_hash_leaf33" ["d"]
    (toFieldExpr (blake3HashLeaf33Body "BytesPrim::")) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  have hDis : ∀ i, i < 8 → wVar i ≠ "d" := by intro i hi; interval_cases i <;> decide
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, hEqW, k0⟩ :=
    eval_unpackDigest8 w.toBytesPrimBaseWorld (by simp; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hDis body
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

private theorem eval_blake3_hash_node65_b0 {world : World F} (w : BytesPrimHashWorld world)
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
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::blake3_hash_node65_b0" ["l", "r"]
    (toFieldExpr (blake3HashNode65B0Body "BytesPrim::")) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  have hDisL : ∀ i, i < 8 → wVar i ≠ "l" := by intro i hi; interval_cases i <;> decide
  have hDisR : ∀ i, i < 8 → rwVar i ≠ "r" := by intro i hi; interval_cases i <;> decide
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, hEqL, k0⟩ :=
    eval_unpackDigest8 w.toBytesPrimBaseWorld (by simp; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hDisL body
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hEqR, k1⟩ :=
    eval_unpackDigest8 w.toBytesPrimBaseWorld (by simp [wVar]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hDisR k0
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
theorem eval_blake3_hash_node65_base {world : World F} (w : BytesPrimHashWorld world)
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
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::blake3_hash_node65" ["l", "r"]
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

private theorem eval_blake3_hash_proj38 {world : World F} (w : BytesPrimHashWorld world)
    {tb ib : UInt8} {v0 v1 v2 v3 v4 v5 v6 v7 r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::blake3_hash_proj38"
      [bv tb, bv ib, .tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h') :
    h' = h ∧
    ∃ ws : Vector UInt32 8,
      .tuple [v0, v1, v2, v3, v4, v5, v6, v7] = digestWordsVal ws ∧
      let bs := tb :: ib :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
      r = .tuple ((Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList.map .field) ∧
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs) = Blake3.Pure.digest bs := by
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::blake3_hash_proj38" ["tb", "ib", "blk"]
    (toFieldExpr (blake3HashProj38Body "BytesPrim::")) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  have hDis : ∀ i, i < 8 → wVar i ≠ "blk" := by intro i hi; interval_cases i <;> decide
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, hEqW, k0⟩ :=
    eval_unpackDigest8 w.toBytesPrimBaseWorld (by simp; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hDis body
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

private theorem eval_blake3_hash_proj39 {world : World F} (w : BytesPrimHashWorld world)
    {tb ib cb : UInt8} {v0 v1 v2 v3 v4 v5 v6 v7 r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "BytesPrim::blake3_hash_proj39"
      [bv tb, bv ib, bv cb, .tuple [v0, v1, v2, v3, v4, v5, v6, v7]] h r h') :
    h' = h ∧
    ∃ ws : Vector UInt32 8,
      .tuple [v0, v1, v2, v3, v4, v5, v6, v7] = digestWordsVal ws ∧
      let bs := tb :: ib :: cb :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
      r = .tuple ((Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList.map .field) ∧
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs) = Blake3.Pure.digest bs := by
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::blake3_hash_proj39" ["tb", "ib", "cb", "blk"]
    (toFieldExpr (blake3HashProj39Body "BytesPrim::")) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  have hDis : ∀ i, i < 8 → wVar i ≠ "blk" := by intro i hi; interval_cases i <;> decide
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, hEqW, k0⟩ :=
    eval_unpackDigest8 w.toBytesPrimBaseWorld (by simp; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hDis body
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
theorem eval_blake3_hash_proj_base {world : World F} (w : BytesPrimHashWorld world)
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
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::blake3_hash_proj"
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


end HashSoundness

end IxCC.AiurBackend.BytesPrimSpec
