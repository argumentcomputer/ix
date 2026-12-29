import IxCCAiur.BytesPrimSpecBase
import IxCCAiur.Blake2bSpec
import Batteries.Tactic.OpenPrivate

/-! # Operational `EvalFn` Contracts for `BytesPrim::b2m16_compress64` & `pack_16bytes_mod` (`IxCCAiur.BytesPrimSpecB2`) -/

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
open private mulE divE constrainEqE pack4U8Vars pack7U8Vars listNilE listConsE listNilP listConsP u8Idx pack7Expr pack3Expr pack4WordExpr wordToU8sBody cons4U8Body addrEqTailBody addrEqBody digestWordsEqAux digestWordsEqBody byteCrumbs4Body wVar rwVar bVar sVar letUnpackDigest digestToAddrBody addrToDigestBody prependDigestBody digestToStreamBody addrToStreamBody packRevAux packRevExpr take7Aux take7Body bytesEq8Body u64ToLeBody u64FromLeBody u64ToStreamBody u64FromStreamBody u32Of4 z8Expr blake3HashLeaf33Body blake3HashNode65B0Body blake3HashNode65Body blake3HashProj38Body blake3HashProj39Body blake3HashProjBody words8ToU64x4Body words8ToWordP4Body b2pAdd3XorRotrBody b2pAdd3XorRotr32Body b2pAdd3XorRotr16Body b2pAdd3SelXorRotrBody b2pAdd3SelXorRotr32Body b2pAdd3SelXorRotr16Body b2pAdd2XorRotr24Body b2pAdd2XorRotr63Body b2pGFnBody b2pRoundBody b2pGSelFnBody b2pRoundSelBody blake2bRound3Body blake2bRound4Body blake2bRound6Body b2pXorWordPU64Body b2pPermM b2pConstU64 b2pMuxByte b2pMuxIv6Body b2pXorIvField7Body b2pXorConstU64 b2m16FinalizeExpr b2m16RoundsExpr b2m16Compress64With b2m16Compress64Body pack16BytesModBody toFieldExpr isPlainExpr_toFieldExpr checkFnBody from IxCCAiur.BytesPrimCore

section B2Soundness

variable {F : Type} [Field F] [DecidableEq F]

namespace Internal

structure BytesPrimB2World (world : World F) : Prop extends BytesPrimBaseWorld world where
  b2lib : Blake2b512LibraryWorld world
  blake2b : Blake2b512Contracts world
  round1 : B2Round1Contract world
  round3 : B2Round3Contract world
  round3Sel : B2Round3SelContract world
  round4 : B2Round4Contract world
  round6Sel : B2Round6SelContract world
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
  words8ToU64x4 : Words8ToU64x4Contract world
  words8ToWordP4 : Words8ToWordP4Contract world

end Internal

local macro "solve_find" : tactic =>
  `(tactic| (
    try simp only [List.zip_cons_cons, List.zip_nil_right, List.cons_append, List.nil_append]
    first
    | rfl
    | ((repeat (rw [find?_tail]; swap; decide)); exact find?_head)))

private theorem evalExpr_let_bind_step {world : World F} {locals : Environment F Nat}
    {nm : String} {rhs body : Aiur.Generic.Expr F} {h h' : Heap F} {r v : SourceValue F}
    (ev : EvalExpr world [] locals (.letValue (.bind nm) rhs body) h r h')
    (hrhs : ∀ {v' h1}, EvalExpr world [] locals rhs h v' h1 → v' = v ∧ h1 = h) :
    EvalExpr world [] ((nm, v) :: locals) body h r h' := by
  obtain ⟨v', h1, d1, d2⟩ := evalExpr_let_bind_inv ev
  obtain ⟨rfl, rfl⟩ := hrhs d1
  exact d2

private theorem evalExpr_let_wildcard_step {world : World F} {locals : Environment F Nat}
    {rhs body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F} {P : Prop}
    (ev : EvalExpr world [] locals (.letValue .wildcard rhs body) h r h')
    (hrhs : ∀ {v' h1}, EvalExpr world [] locals rhs h v' h1 → P ∧ h1 = h) :
    P ∧ EvalExpr world [] locals body h r h' := by
  obtain ⟨v', h1, d1, d2⟩ := evalExpr_let_wildcard_inv ev
  obtain ⟨hp, rfl⟩ := hrhs d1
  exact ⟨hp, d2⟩

private theorem evalExpr_let_hint_step {world : World F} {locals : Environment F Nat}
    {nm hint : String} {ty : Aiur.Generic.Ty} {arg body : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.letValue (.bind nm) (.hint ty arg hint) body) h r h')
    (harg : ∀ {v' h1}, EvalExpr world [] locals arg h v' h1 → h1 = h) :
    ∃ rawV : SourceValue F, EvalExpr world [] ((nm, rawV) :: locals) body h r h' := by
  obtain ⟨rawV, h1, eh, kb⟩ := evalExpr_let_bind_inv ev
  obtain ⟨_, ea⟩ := evalExpr_hint_inv eh
  obtain rfl := harg ea
  exact ⟨rawV, kb⟩

private theorem evalExpr_let_tuple4_step {world : World F} {locals : Environment F Nat}
    {n0 n1 n2 n3 : String} {rhs body : Aiur.Generic.Expr F} {h h' : Heap F}
    {r v0 v1 v2 v3 : SourceValue F}
    (ev : EvalExpr world [] locals (.letValue (.tuple [.bind n0, .bind n1, .bind n2, .bind n3]) rhs body) h r h')
    (hrhs : ∀ {v' h1}, EvalExpr world [] locals rhs h v' h1 → v' = .tuple [v0, v1, v2, v3] ∧ h1 = h) :
    EvalExpr world [] ((n0, v0) :: (n1, v1) :: (n2, v2) :: (n3, v3) :: locals) body h r h' := by
  obtain ⟨a, b, c, d, h1, d1, d2⟩ := evalExpr_let_tuple4_inv ev
  obtain ⟨hv, rfl⟩ := hrhs d1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  rcases hv with ⟨rfl, rfl, rfl, rfl⟩
  exact d2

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

private theorem eval_b2p_pack7 {world : World F} (w : BytesPrimBaseWorld world)
    {locals : Environment F Nat} {n0 n1 n2 n3 n4 n5 n6 : String} {b0 b1 b2 b3 b4 b5 b6 : UInt8}
    {h h' : Heap F} {r : SourceValue F}
    (h0 : locals.find? (·.1 == n0) = some (n0, bv b0))
    (h1 : locals.find? (·.1 == n1) = some (n1, bv b1))
    (h2 : locals.find? (·.1 == n2) = some (n2, bv b2))
    (h3 : locals.find? (·.1 == n3) = some (n3, bv b3))
    (h4 : locals.find? (·.1 == n4) = some (n4, bv b4))
    (h5 : locals.find? (·.1 == n5) = some (n5, bv b5))
    (h6 : locals.find? (·.1 == n6) = some (n6, bv b6))
    (ev : EvalExpr world [] locals (toFieldExpr (pack7U8Vars n0 n1 n2 n3 n4 n5 n6)) h r h') :
    r = .field ((b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat +
      4294967296 * b4.toNat + 1099511627776 * b5.toNat + 281474976710656 * b6.toNat : Nat) : F) ∧
    h' = h := by
  simp only [pack7U8Vars, toFieldExpr, addE, mulE, litE, callE, vE, Aiur.Generic.Expr.map, List.map] at ev
  obtain ⟨_, _, _, da5, dm6, opa6⟩ := evalExpr_binary_inv ev
  obtain ⟨_, _, _, da4, dm5, opa5⟩ := evalExpr_binary_inv da5
  obtain ⟨_, _, _, da3, dm4, opa4⟩ := evalExpr_binary_inv da4
  obtain ⟨_, _, _, da2, dm3, opa3⟩ := evalExpr_binary_inv da3
  obtain ⟨_, _, _, da1, dm2, opa2⟩ := evalExpr_binary_inv da2
  obtain ⟨_, _, _, df0, dm1, opa1⟩ := evalExpr_binary_inv da1
  obtain ⟨_, _, _, dl1, df1, opm1⟩ := evalExpr_binary_inv dm1
  obtain ⟨_, _, _, dl2, df2, opm2⟩ := evalExpr_binary_inv dm2
  obtain ⟨_, _, _, dl3, df3, opm3⟩ := evalExpr_binary_inv dm3
  obtain ⟨_, _, _, dl4, df4, opm4⟩ := evalExpr_binary_inv dm4
  obtain ⟨_, _, _, dl5, df5, opm5⟩ := evalExpr_binary_inv dm5
  obtain ⟨_, _, _, dl6, df6, opm6⟩ := evalExpr_binary_inv dm6
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dl1
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dl2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dl3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dl4
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dl5
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dl6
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
  obtain ⟨_, _, dv4, c4⟩ := evalExpr_call1_inv df4
  obtain ⟨rfl, rfl⟩ := eval_var_symm h4 dv4
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field w.b3lib c4
  obtain ⟨_, _, dv5, c5⟩ := evalExpr_call1_inv df5
  obtain ⟨rfl, rfl⟩ := eval_var_symm h5 dv5
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field w.b3lib c5
  obtain ⟨_, _, dv6, c6⟩ := evalExpr_call1_inv df6
  obtain ⟨rfl, rfl⟩ := eval_var_symm h6 dv6
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field w.b3lib c6
  obtain rfl := binop_mul opm1; obtain rfl := binop_add opa1
  obtain rfl := binop_mul opm2; obtain rfl := binop_add opa2
  obtain rfl := binop_mul opm3; obtain rfl := binop_add opa3
  obtain rfl := binop_mul opm4; obtain rfl := binop_add opa4
  obtain rfl := binop_mul opm5; obtain rfl := binop_add opa5
  obtain rfl := binop_mul opm6; obtain rfl := binop_add opa6
  refine ⟨?_, rfl⟩
  congr 1; push_cast; ring

private theorem eval_b2p_xor_iv_field7 {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimB2World world) {ivw : UInt64} {vt : SourceValue F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::b2p_xor_iv_field7" [u64v ivw, vt] h r h') :
    h' = h ∧ ∃ tN : Nat, tN < natLimit ∧ vt = .field (tN : F) ∧
      r = u64v (ivw ^^^ UInt64.ofNat tN) := by
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::b2p_xor_iv_field7" ["ivw", "t"]
    (toFieldExpr b2pXorIvField7Body) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [b2pXorIvField7Body, toFieldExpr, letE, seqE, callE, vE, constrainEqE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨_, _, evRaw, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨_, evHT⟩ := evalExpr_hint_inv evRaw
  obtain ⟨_, rfl⟩ := eval_var_symm (by solve_find) evHT
  obtain ⟨r0, k2⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) find?_head k1
  obtain ⟨r1, k3⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k2
  obtain ⟨r2, k4⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k3
  obtain ⟨r3, k5⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k4
  obtain ⟨r4, k6⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k5
  obtain ⟨r5, k7⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k6
  obtain ⟨r6, k8⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k7
  obtain ⟨_, _, dass, k9⟩ := evalExpr_let_wildcard_inv k8
  obtain ⟨_, _, _, dp, dt, heq, _⟩ := evalExpr_assertEq_inv dass
  obtain ⟨rfl, rfl⟩ := eval_b2p_pack7 w.toBytesPrimBaseWorld
    (by solve_find) (by solve_find) (by solve_find) (by solve_find)
    (by solve_find) (by solve_find) (by solve_find) dp
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) dt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    d0, d1, d2, d3, d4, d5, d6, d7, rfl⟩ := evalExpr_array8_inv k9
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d0
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d1
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d3
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d4
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d5
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) d6
  obtain ⟨rfl, rfl⟩ := eval_b2p_idx_u64v (by decide) (by solve_find) d7
  let tN : Nat := r0.toNat + 256 * r1.toNat + 65536 * r2.toNat + 16777216 * r3.toNat +
    4294967296 * r4.toNat + 1099511627776 * r5.toNat + 281474976710656 * r6.toNat
  have htLt : tN < natLimit := by
    have h0 := r0.toNat_lt; have h1 := r1.toNat_lt; have h2 := r2.toNat_lt; have h3 := r3.toNat_lt
    have h4 := r4.toNat_lt; have h5 := r5.toNat_lt; have h6 := r6.toNat_lt
    unfold natLimit; dsimp only [tN]; omega
  have htU64 : u64OfBytes r0 r1 r2 r3 r4 r5 r6 0 = UInt64.ofNat tN := by
    apply UInt64.toNat_inj.mp
    rw [u64OfBytes_toNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by unfold natLimit at htLt; omega)]
    dsimp only [tN]; simp
  have hrb : ∀ k (hk : k < 8), u64b (UInt64.ofNat tN) k = (#[r0, r1, r2, r3, r4, r5, r6, 0])[k]'hk := by
    intro k hk; rw [← htU64]; exact u64b_u64OfBytes r0 r1 r2 r3 r4 r5 r6 0 k hk
  refine ⟨rfl, tN, htLt, heq.symm, ?_⟩
  rw [← u64_xor_bytes ivw (UInt64.ofNat tN), u64v_ofBytes]
  simp [hrb, UInt8.xor_zero]

private theorem eval_b2p_xor_wordp_u64 {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimB2World world) {hv a c : UInt64} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::b2p_xor_wordp_u64" [u64v hv, wordPV a, wordPV c] h r h') :
    r = u64v ((hv ^^^ a) ^^^ c) ∧ h' = h := by
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::b2p_xor_wordp_u64" ["h", "a", "c"]
    (toFieldExpr b2pXorWordPU64Body) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [b2pXorWordPU64Body, toFieldExpr, letE, seqE, callE, vE, constrainEqE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  -- alo
  obtain ⟨_, k1⟩ := evalExpr_let_hint_step body (fun evHALo => by
    obtain ⟨_, rfl⟩ := eval_idx_var (by solve_find) rfl evHALo; rfl); clear body
  obtain ⟨r0, k2⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) find?_head k1; clear k1
  obtain ⟨r1, k3⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k2; clear k2
  obtain ⟨r2, k4⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k3; clear k3
  obtain ⟨r3, k5⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k4; clear k4
  obtain ⟨haLo, k6⟩ := evalExpr_let_wildcard_step k5 (fun dass1 => by
    obtain ⟨_, _, _, dp1, da0, heq1, _⟩ := evalExpr_assertEq_inv dass1
    obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w.toBytesPrimBaseWorld (by solve_find) (by solve_find) (by solve_find) (by solve_find) dp1
    obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl da0
    exact ⟨u32_bytes_unique fc (Value.field.inj heq1), rfl⟩); clear k5
  -- ahi
  obtain ⟨_, k7⟩ := evalExpr_let_hint_step k6 (fun evHAHi => by
    obtain ⟨_, rfl⟩ := eval_idx_var (by solve_find) rfl evHAHi; rfl); clear k6
  obtain ⟨r4, k8⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) find?_head k7; clear k7
  obtain ⟨r5, k9⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k8; clear k8
  obtain ⟨r6, k10⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k9; clear k9
  obtain ⟨r7, k11⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k10; clear k10
  obtain ⟨haHi, k12⟩ := evalExpr_let_wildcard_step k11 (fun dass2 => by
    obtain ⟨_, _, _, dp2, da1, heq2, _⟩ := evalExpr_assertEq_inv dass2
    obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w.toBytesPrimBaseWorld (by solve_find) (by solve_find) (by solve_find) (by solve_find) dp2
    obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl da1
    exact ⟨u32_bytes_unique fc (Value.field.inj heq2), rfl⟩); clear k11
  have haEq : u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7 = a := u64_of_lo_hi_bytes haLo haHi
  -- clo
  obtain ⟨_, k13⟩ := evalExpr_let_hint_step k12 (fun evHCLo => by
    obtain ⟨_, rfl⟩ := eval_idx_var (by solve_find) rfl evHCLo; rfl); clear k12
  obtain ⟨s0, k14⟩ := eval_b2p_xorStepVar fc w.toBytesPrimBaseWorld (by solve_find) find?_head k13; clear k13
  obtain ⟨s1, k15⟩ := eval_b2p_xorStepVar fc w.toBytesPrimBaseWorld (by solve_find) (by solve_find) k14; clear k14
  obtain ⟨s2, k16⟩ := eval_b2p_xorStepVar fc w.toBytesPrimBaseWorld (by solve_find) (by solve_find) k15; clear k15
  obtain ⟨s3, k17⟩ := eval_b2p_xorStepVar fc w.toBytesPrimBaseWorld (by solve_find) (by solve_find) k16; clear k16
  obtain ⟨hcLo, k18⟩ := evalExpr_let_wildcard_step k17 (fun dass3 => by
    obtain ⟨_, _, _, dp3, dc0, heq3, _⟩ := evalExpr_assertEq_inv dass3
    obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w.toBytesPrimBaseWorld (by solve_find) (by solve_find) (by solve_find) (by solve_find) dp3
    obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl dc0
    exact ⟨u32_bytes_unique fc (Value.field.inj heq3), rfl⟩); clear k17
  -- chi
  obtain ⟨_, k19⟩ := evalExpr_let_hint_step k18 (fun evHCHi => by
    obtain ⟨_, rfl⟩ := eval_idx_var (by solve_find) rfl evHCHi; rfl); clear k18
  obtain ⟨s4, k20⟩ := eval_b2p_xorStepVar fc w.toBytesPrimBaseWorld (by solve_find) find?_head k19; clear k19
  obtain ⟨s5, k21⟩ := eval_b2p_xorStepVar fc w.toBytesPrimBaseWorld (by solve_find) (by solve_find) k20; clear k20
  obtain ⟨s6, k22⟩ := eval_b2p_xorStepVar fc w.toBytesPrimBaseWorld (by solve_find) (by solve_find) k21; clear k21
  obtain ⟨s7, k23⟩ := eval_b2p_xorStepVar fc w.toBytesPrimBaseWorld (by solve_find) (by solve_find) k22; clear k22
  obtain ⟨hcHi, k24⟩ := evalExpr_let_wildcard_step k23 (fun dass4 => by
    obtain ⟨_, _, _, dp4, dc1, heq4, _⟩ := evalExpr_assertEq_inv dass4
    obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w.toBytesPrimBaseWorld (by solve_find) (by solve_find) (by solve_find) (by solve_find) dp4
    obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl dc1
    exact ⟨u32_bytes_unique fc (Value.field.inj heq4), rfl⟩); clear k23
  have hcEq : u64OfBytes s0 s1 s2 s3 s4 s5 s6 s7 = c := u64_of_lo_hi_bytes hcLo hcHi
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    d0, d1, d2, d3, d4, d5, d6, d7, rfl⟩ := evalExpr_array8_inv k24; clear k24 ev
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
    (w : BytesPrimB2World world) {tail : Environment F Nat}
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
  have k1 := hStepP (hTail "hl" _ [_, _, _, _] (by simp) hHL) (by solve_find) (by solve_find) rfl rfl rfl ev; clear ev
  have k2 := hStepP (hTail "hl" _ [_, _, _, _, _] (by simp) hHL) (by solve_find) (by solve_find) rfl rfl rfl k1; clear k1
  have k3 := hStepP (hTail "hl" _ [_, _, _, _, _, _] (by simp) hHL) (by solve_find) (by solve_find) rfl rfl rfl k2; clear k2
  have k4 := hStepP (hTail "hl" _ [_, _, _, _, _, _, _] (by simp) hHL) (by solve_find) (by solve_find) rfl rfl rfl k3; clear k3
  have k5 := hStepU (hTail "hh" _ [_, _, _, _, _, _, _, _] (by simp) hHH) (by solve_find) (by solve_find) rfl rfl rfl k4; clear k4
  have k6 := hStepU (hTail "hh" _ [_, _, _, _, _, _, _, _, _] (by simp) hHH) (by solve_find) (by solve_find) rfl rfl rfl k5; clear k5
  have k7 := hStepU (hTail "hh" _ [_, _, _, _, _, _, _, _, _, _] (by simp) hHH) (by solve_find) (by solve_find) rfl rfl rfl k6; clear k6
  have k8 := hStepU (hTail "hh" _ [_, _, _, _, _, _, _, _, _, _, _] (by simp) hHH) (by solve_find) (by solve_find) rfl rfl rfl k7; clear k7 hStepP hStepU hTail
  obtain ⟨_, _, _, evLoArr, evHiArr, rfl⟩ := evalExpr_tuple2_inv k8; clear k8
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

private theorem iv6_eq :
    u64OfBytes (UInt8.ofNat 0x6b) (UInt8.ofNat 0xbd) (UInt8.ofNat 0x41) (UInt8.ofNat 0xfb)
      (UInt8.ofNat 0xab) (UInt8.ofNat 0xd9) (UInt8.ofNat 0x83) (UInt8.ofNat 0x1f) =
      Cryptix.CertiBlake2b.iv.w6 := by
  decide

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

private theorem eval_b2m16_compress64_rounds (fc : FieldCompatible F) {world : World F}
    (w : BytesPrimB2World world) {locs : Environment F Nat}
    {hDig : Cryptix.CertiBlake2b.Digest64} {mBlk : Cryptix.CertiBlake2b.Block}
    {s0 : Cryptix.CertiBlake2b.State} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world []
      (("vd", .tuple [u64v s0.v12, u64v s0.v13, u64v s0.v14, u64v s0.v15]) ::
       ("vc", .tuple [wordPV s0.v8, wordPV s0.v9, wordPV s0.v10, wordPV s0.v11]) ::
       ("vb", .tuple [u64v s0.v4, u64v s0.v5, u64v s0.v6, u64v s0.v7]) ::
       ("va", .tuple [wordPV s0.v0, wordPV s0.v1, wordPV s0.v2, wordPV s0.v3]) :: locs)
      (toFieldExpr (
        .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
          (callE "BytesPrim::blake2b_round4"
            [vE "va", vE "vb", vE "vc", vE "vd", vE "m", litE 1, litE 0]) <|
        .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
          (callE "BytesPrim::blake2b_round4"
            [vE "va", vE "vb", vE "vc", vE "vd", vE "m", litE 0, litE 1]) <|
        .letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
          (callE "BytesPrim::blake2b_round4"
            [vE "va", vE "vb", vE "vc", vE "vd", vE "m", litE 0, litE 0]) <|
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
  simp only [toFieldExpr, letE, callE, litE, vE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map, Nat.cast_zero, Nat.cast_one] at ev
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
  -- Call 0: rounds 0..3 with (1, 0)
  let s4 := Cryptix.CertiBlake2b.round 3 (Cryptix.CertiBlake2b.round 2
    (Cryptix.CertiBlake2b.round 1 (Cryptix.CertiBlake2b.round 0 s0 mBlk) mBlk) mBlk) mBlk
  have k18 := evalExpr_let_tuple4_step ev
    (v0 := .tuple [wordPV s4.v0, wordPV s4.v1, wordPV s4.v2, wordPV s4.v3])
    (v1 := .tuple [u64v s4.v4, u64v s4.v5, u64v s4.v6, u64v s4.v7])
    (v2 := .tuple [wordPV s4.v8, wordPV s4.v9, wordPV s4.v10, wordPV s4.v11])
    (v3 := .tuple [u64v s4.v12, u64v s4.v13, u64v s4.v14, u64v s4.v15]) (fun evR0 => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ea0, eb0, ec0, ed0, em0, es00, es01, calR0⟩ := evalExpr_call7_inv evR0
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ea0
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) eb0
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec0
    obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head ed0
    obtain ⟨rfl, rfl⟩ := eval_var_symm hM0 em0
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv es00
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv es01
    obtain ⟨rfl, hDisj0⟩ := w.round4 calR0
    rcases hDisj0 with ⟨_, _, hs4Eq⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
    · exact ⟨hs4Eq, rfl⟩
    · exact absurd h0 one_ne_zero
    · exact absurd h0 one_ne_zero)
  clear ev
  have hM1 := hSkip4 (a := .tuple [wordPV s4.v0, wordPV s4.v1, wordPV s4.v2, wordPV s4.v3])
    (b := .tuple [u64v s4.v4, u64v s4.v5, u64v s4.v6, u64v s4.v7])
    (c := .tuple [wordPV s4.v8, wordPV s4.v9, wordPV s4.v10, wordPV s4.v11])
    (d := .tuple [u64v s4.v12, u64v s4.v13, u64v s4.v14, u64v s4.v15])
    (by decide) (by decide) (by decide) (by decide) hM0
  -- Call 1: rounds 4..7 with (0, 1)
  let s8 := Cryptix.CertiBlake2b.round 7 (Cryptix.CertiBlake2b.round 6
    (Cryptix.CertiBlake2b.round 5 (Cryptix.CertiBlake2b.round 4 s4 mBlk) mBlk) mBlk) mBlk
  have k19 := evalExpr_let_tuple4_step k18
    (v0 := .tuple [wordPV s8.v0, wordPV s8.v1, wordPV s8.v2, wordPV s8.v3])
    (v1 := .tuple [u64v s8.v4, u64v s8.v5, u64v s8.v6, u64v s8.v7])
    (v2 := .tuple [wordPV s8.v8, wordPV s8.v9, wordPV s8.v10, wordPV s8.v11])
    (v3 := .tuple [u64v s8.v12, u64v s8.v13, u64v s8.v14, u64v s8.v15]) (fun evR1 => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ea1, eb1, ec1, ed1, em1, es10, es11, calR1⟩ := evalExpr_call7_inv evR1
    obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head ea1
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) eb1
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec1
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ed1
    obtain ⟨rfl, rfl⟩ := eval_var_symm hM1 em1
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv es10
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv es11
    obtain ⟨rfl, hDisj1⟩ := w.round4 calR1
    rcases hDisj1 with ⟨h0, _, _⟩ | ⟨_, _, hs8Eq⟩ | ⟨_, h1, _⟩
    · exact absurd h0.symm one_ne_zero
    · exact ⟨hs8Eq, rfl⟩
    · exact absurd h1 one_ne_zero)
  clear k18
  have hM2 := hSkip4 (a := .tuple [wordPV s8.v0, wordPV s8.v1, wordPV s8.v2, wordPV s8.v3])
    (b := .tuple [u64v s8.v4, u64v s8.v5, u64v s8.v6, u64v s8.v7])
    (c := .tuple [wordPV s8.v8, wordPV s8.v9, wordPV s8.v10, wordPV s8.v11])
    (d := .tuple [u64v s8.v12, u64v s8.v13, u64v s8.v14, u64v s8.v15])
    (by decide) (by decide) (by decide) (by decide) hM1
  -- Call 2: rounds 8..11 with (0, 0)
  let s12 := Cryptix.CertiBlake2b.round 11 (Cryptix.CertiBlake2b.round 10
    (Cryptix.CertiBlake2b.round 9 (Cryptix.CertiBlake2b.round 8 s8 mBlk) mBlk) mBlk) mBlk
  have k20 := evalExpr_let_tuple4_step k19
    (v0 := .tuple [wordPV s12.v0, wordPV s12.v1, wordPV s12.v2, wordPV s12.v3])
    (v1 := .tuple [u64v s12.v4, u64v s12.v5, u64v s12.v6, u64v s12.v7])
    (v2 := .tuple [wordPV s12.v8, wordPV s12.v9, wordPV s12.v10, wordPV s12.v11])
    (v3 := .tuple [u64v s12.v12, u64v s12.v13, u64v s12.v14, u64v s12.v15]) (fun evR2 => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ea2, eb2, ec2, ed2, em2, es20, es21, calR2⟩ := evalExpr_call7_inv evR2
    obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head ea2
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) eb2
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec2
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ed2
    obtain ⟨rfl, rfl⟩ := eval_var_symm hM2 em2
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv es20
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv es21
    obtain ⟨rfl, hDisj2⟩ := w.round4 calR2
    rcases hDisj2 with ⟨h0, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, hs12Eq⟩
    · exact absurd h0.symm one_ne_zero
    · exact absurd h1.symm one_ne_zero
    · exact ⟨hs12Eq, rfl⟩)
  clear k19
  obtain ⟨rfl, hr⟩ := eval_b2m16_finalize_step fc w (hDig := hDig)
    (hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4r (by decide) (by decide) (by decide) (by decide) hHL)
    (hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4r (by decide) (by decide) (by decide) (by decide) hHH)
    (by simpa only [toFieldExpr, letE, callE, vE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] using k20)
  exact ⟨rfl, hr⟩

private theorem eval_b2m16_compress64_rounds_r3 (fc : FieldCompatible F) {world : World F}
    (w : BytesPrimB2World world) {locs : Environment F Nat}
    {hDig : Cryptix.CertiBlake2b.Digest64} {mBlk : Cryptix.CertiBlake2b.Block}
    {s0 : Cryptix.CertiBlake2b.State} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world []
      (("vd", .tuple [u64v s0.v12, u64v s0.v13, u64v s0.v14, u64v s0.v15]) ::
       ("vc", .tuple [wordPV s0.v8, wordPV s0.v9, wordPV s0.v10, wordPV s0.v11]) ::
       ("vb", .tuple [u64v s0.v4, u64v s0.v5, u64v s0.v6, u64v s0.v7]) ::
       ("va", .tuple [wordPV s0.v0, wordPV s0.v1, wordPV s0.v2, wordPV s0.v3]) :: locs)
      (toFieldExpr (b2m16RoundsExpr 3 "BytesPrim::" (b2m16FinalizeExpr "BytesPrim::"))) h r h')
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
  dsimp only [b2m16RoundsExpr, b2m16FinalizeExpr] at ev
  simp only [show ("BytesPrim::" ++ "b2p_xor_wordp_u64") = "BytesPrim::b2p_xor_wordp_u64" from rfl,
    show ("BytesPrim::" ++ "blake2b_round3_sel") = "BytesPrim::blake2b_round3_sel" from rfl,
    toFieldExpr, letE, callE, litE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, Nat.cast_zero, Nat.cast_one] at ev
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
  -- Call 0: rounds 0..2 with (1, 0, 0)
  let s3 := Cryptix.CertiBlake2b.round 2 (Cryptix.CertiBlake2b.round 1 (Cryptix.CertiBlake2b.round 0 s0 mBlk) mBlk) mBlk
  have k1 := evalExpr_let_tuple4_step ev
    (v0 := .tuple [wordPV s3.v0, wordPV s3.v1, wordPV s3.v2, wordPV s3.v3])
    (v1 := .tuple [u64v s3.v4, u64v s3.v5, u64v s3.v6, u64v s3.v7])
    (v2 := .tuple [wordPV s3.v8, wordPV s3.v9, wordPV s3.v10, wordPV s3.v11])
    (v3 := .tuple [u64v s3.v12, u64v s3.v13, u64v s3.v14, u64v s3.v15]) (fun evR0 => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ea0, eb0, ec0, ed0, em0, es00, es01, es02, calR0⟩ := evalExpr_call8_inv evR0
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ea0
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) eb0
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec0
    obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head ed0
    obtain ⟨rfl, rfl⟩ := eval_var_symm hM0 em0
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv es00
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv es01
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv es02
    obtain ⟨rfl, hD0⟩ := w.round3Sel calR0
    rcases hD0 with ⟨_, _, _, hs3Eq⟩ | ⟨h0, _, _, _⟩ | ⟨h0, _, _, _⟩ | ⟨h0, _, _, _⟩
    · exact ⟨hs3Eq, rfl⟩
    · exact absurd h0 one_ne_zero
    · exact absurd h0 one_ne_zero
    · exact absurd h0 one_ne_zero)
  clear ev
  have hM1 := hSkip4 (a := .tuple [wordPV s3.v0, wordPV s3.v1, wordPV s3.v2, wordPV s3.v3])
    (b := .tuple [u64v s3.v4, u64v s3.v5, u64v s3.v6, u64v s3.v7])
    (c := .tuple [wordPV s3.v8, wordPV s3.v9, wordPV s3.v10, wordPV s3.v11])
    (d := .tuple [u64v s3.v12, u64v s3.v13, u64v s3.v14, u64v s3.v15])
    (by decide) (by decide) (by decide) (by decide) hM0
  -- Call 1: rounds 3..5 with (0, 1, 0)
  let s6 := Cryptix.CertiBlake2b.round 5 (Cryptix.CertiBlake2b.round 4 (Cryptix.CertiBlake2b.round 3 s3 mBlk) mBlk) mBlk
  have k2 := evalExpr_let_tuple4_step k1
    (v0 := .tuple [wordPV s6.v0, wordPV s6.v1, wordPV s6.v2, wordPV s6.v3])
    (v1 := .tuple [u64v s6.v4, u64v s6.v5, u64v s6.v6, u64v s6.v7])
    (v2 := .tuple [wordPV s6.v8, wordPV s6.v9, wordPV s6.v10, wordPV s6.v11])
    (v3 := .tuple [u64v s6.v12, u64v s6.v13, u64v s6.v14, u64v s6.v15]) (fun evR1 => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ea1, eb1, ec1, ed1, em1, es10, es11, es12, calR1⟩ := evalExpr_call8_inv evR1
    obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head ea1
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) eb1
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec1
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ed1
    obtain ⟨rfl, rfl⟩ := eval_var_symm hM1 em1
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv es10
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv es11
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv es12
    obtain ⟨rfl, hD1⟩ := w.round3Sel calR1
    rcases hD1 with ⟨h0, _, _, _⟩ | ⟨_, _, _, hs6Eq⟩ | ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩
    · exact absurd h0.symm one_ne_zero
    · exact ⟨hs6Eq, rfl⟩
    · exact absurd h1 one_ne_zero
    · exact absurd h1 one_ne_zero)
  clear k1
  have hM2 := hSkip4 (a := .tuple [wordPV s6.v0, wordPV s6.v1, wordPV s6.v2, wordPV s6.v3])
    (b := .tuple [u64v s6.v4, u64v s6.v5, u64v s6.v6, u64v s6.v7])
    (c := .tuple [wordPV s6.v8, wordPV s6.v9, wordPV s6.v10, wordPV s6.v11])
    (d := .tuple [u64v s6.v12, u64v s6.v13, u64v s6.v14, u64v s6.v15])
    (by decide) (by decide) (by decide) (by decide) hM1
  -- Call 2: rounds 6..8 with (0, 0, 1)
  let s9 := Cryptix.CertiBlake2b.round 8 (Cryptix.CertiBlake2b.round 7 (Cryptix.CertiBlake2b.round 6 s6 mBlk) mBlk) mBlk
  have k3 := evalExpr_let_tuple4_step k2
    (v0 := .tuple [wordPV s9.v0, wordPV s9.v1, wordPV s9.v2, wordPV s9.v3])
    (v1 := .tuple [u64v s9.v4, u64v s9.v5, u64v s9.v6, u64v s9.v7])
    (v2 := .tuple [wordPV s9.v8, wordPV s9.v9, wordPV s9.v10, wordPV s9.v11])
    (v3 := .tuple [u64v s9.v12, u64v s9.v13, u64v s9.v14, u64v s9.v15]) (fun evR2 => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ea2, eb2, ec2, ed2, em2, es20, es21, es22, calR2⟩ := evalExpr_call8_inv evR2
    obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head ea2
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) eb2
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec2
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ed2
    obtain ⟨rfl, rfl⟩ := eval_var_symm hM2 em2
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv es20
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv es21
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv es22
    obtain ⟨rfl, hD2⟩ := w.round3Sel calR2
    rcases hD2 with ⟨h0, _, _, _⟩ | ⟨_, h1, _, _⟩ | ⟨_, _, _, hs9Eq⟩ | ⟨_, _, h2, _⟩
    · exact absurd h0.symm one_ne_zero
    · exact absurd h1.symm one_ne_zero
    · exact ⟨hs9Eq, rfl⟩
    · exact absurd h2 one_ne_zero)
  clear k2
  have hM3 := hSkip4 (a := .tuple [wordPV s9.v0, wordPV s9.v1, wordPV s9.v2, wordPV s9.v3])
    (b := .tuple [u64v s9.v4, u64v s9.v5, u64v s9.v6, u64v s9.v7])
    (c := .tuple [wordPV s9.v8, wordPV s9.v9, wordPV s9.v10, wordPV s9.v11])
    (d := .tuple [u64v s9.v12, u64v s9.v13, u64v s9.v14, u64v s9.v15])
    (by decide) (by decide) (by decide) (by decide) hM2
  -- Call 3: rounds 9..11 with (0, 0, 0)
  let s12 := Cryptix.CertiBlake2b.round 11 (Cryptix.CertiBlake2b.round 10 (Cryptix.CertiBlake2b.round 9 s9 mBlk) mBlk) mBlk
  have k4 := evalExpr_let_tuple4_step k3
    (v0 := .tuple [wordPV s12.v0, wordPV s12.v1, wordPV s12.v2, wordPV s12.v3])
    (v1 := .tuple [u64v s12.v4, u64v s12.v5, u64v s12.v6, u64v s12.v7])
    (v2 := .tuple [wordPV s12.v8, wordPV s12.v9, wordPV s12.v10, wordPV s12.v11])
    (v3 := .tuple [u64v s12.v12, u64v s12.v13, u64v s12.v14, u64v s12.v15]) (fun evR3 => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ea3, eb3, ec3, ed3, em3, es30, es31, es32, calR3⟩ := evalExpr_call8_inv evR3
    obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head ea3
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) eb3
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec3
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ed3
    obtain ⟨rfl, rfl⟩ := eval_var_symm hM3 em3
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv es30
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv es31
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv es32
    obtain ⟨rfl, hD3⟩ := w.round3Sel calR3
    rcases hD3 with ⟨h0, _, _, _⟩ | ⟨_, h1, _, _⟩ | ⟨_, _, h2, _⟩ | ⟨_, _, _, hs12Eq⟩
    · exact absurd h0.symm one_ne_zero
    · exact absurd h1.symm one_ne_zero
    · exact absurd h2.symm one_ne_zero
    · exact ⟨hs12Eq, rfl⟩)
  clear k3
  obtain ⟨rfl, hr⟩ := eval_b2m16_finalize_step fc w (hDig := hDig)
    (hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4r (by decide) (by decide) (by decide) (by decide) hHL)
    (hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4r (by decide) (by decide) (by decide) (by decide) hHH)
    (by simpa only [toFieldExpr, letE, callE, vE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] using k4)
  exact ⟨rfl, hr⟩

private theorem eval_b2m16_compress64_rounds_r6 (fc : FieldCompatible F) {world : World F}
    (w : BytesPrimB2World world) {locs : Environment F Nat}
    {hDig : Cryptix.CertiBlake2b.Digest64} {mBlk : Cryptix.CertiBlake2b.Block}
    {s0 : Cryptix.CertiBlake2b.State} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world []
      (("vd", .tuple [u64v s0.v12, u64v s0.v13, u64v s0.v14, u64v s0.v15]) ::
       ("vc", .tuple [wordPV s0.v8, wordPV s0.v9, wordPV s0.v10, wordPV s0.v11]) ::
       ("vb", .tuple [u64v s0.v4, u64v s0.v5, u64v s0.v6, u64v s0.v7]) ::
       ("va", .tuple [wordPV s0.v0, wordPV s0.v1, wordPV s0.v2, wordPV s0.v3]) :: locs)
      (toFieldExpr (b2m16RoundsExpr 6 "BytesPrim::" (b2m16FinalizeExpr "BytesPrim::"))) h r h')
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
  dsimp only [b2m16RoundsExpr, b2m16FinalizeExpr] at ev
  simp only [show ("BytesPrim::" ++ "b2p_xor_wordp_u64") = "BytesPrim::b2p_xor_wordp_u64" from rfl,
    show ("BytesPrim::" ++ "blake2b_round6_sel") = "BytesPrim::blake2b_round6_sel" from rfl,
    toFieldExpr, letE, callE, litE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, Nat.cast_zero, Nat.cast_one] at ev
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
  -- Call 0: rounds 0..5 with s0 = 1
  obtain ⟨_, _, _, _, _, evR0, k1⟩ := evalExpr_let_tuple4_inv ev
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ea0, eb0, ec0, ed0, em0, es00, calR0⟩ := evalExpr_call6_inv evR0
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ea0
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) eb0
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec0
  obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head ed0
  obtain ⟨rfl, rfl⟩ := eval_var_symm hM0 em0
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv es00
  obtain ⟨rfl, hD0⟩ := w.round6Sel calR0
  rcases hD0 with ⟨_, hs6Eq⟩ | ⟨h0, _⟩
  · simp only [state4PV, Value.tuple.injEq, List.cons.injEq, and_true] at hs6Eq
    rcases hs6Eq with ⟨rfl, rfl, rfl, rfl⟩
    let s6 := Cryptix.CertiBlake2b.round 5 (Cryptix.CertiBlake2b.round 4
      (Cryptix.CertiBlake2b.round 3 (Cryptix.CertiBlake2b.round 2
        (Cryptix.CertiBlake2b.round 1 (Cryptix.CertiBlake2b.round 0 s0 mBlk) mBlk) mBlk) mBlk) mBlk) mBlk
    have hM1 := hSkip4 (a := .tuple [wordPV s6.v0, wordPV s6.v1, wordPV s6.v2, wordPV s6.v3])
      (b := .tuple [u64v s6.v4, u64v s6.v5, u64v s6.v6, u64v s6.v7])
      (c := .tuple [wordPV s6.v8, wordPV s6.v9, wordPV s6.v10, wordPV s6.v11])
      (d := .tuple [u64v s6.v12, u64v s6.v13, u64v s6.v14, u64v s6.v15])
      (by decide) (by decide) (by decide) (by decide) hM0
    -- Call 1: rounds 6..11 with s0 = 0
    obtain ⟨_, _, _, _, _, evR1, k2⟩ := evalExpr_let_tuple4_inv k1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ea1, eb1, ec1, ed1, em1, es10, calR1⟩ := evalExpr_call6_inv evR1
    obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head ea1
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) eb1
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ec1
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) ed1
    obtain ⟨rfl, rfl⟩ := eval_var_symm hM1 em1
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv es10
    obtain ⟨rfl, hD1⟩ := w.round6Sel calR1
    rcases hD1 with ⟨h0, _⟩ | ⟨_, hs12Eq⟩
    · exact absurd h0.symm one_ne_zero
    · simp only [state4PV, Value.tuple.injEq, List.cons.injEq, and_true] at hs12Eq
      rcases hs12Eq with ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨rfl, hr⟩ := eval_b2m16_finalize_step fc w (hDig := hDig)
        (hSkip4 (by decide) (by decide) (by decide) (by decide) <|
         hSkip4r (by decide) (by decide) (by decide) (by decide) hHL)
        (hSkip4 (by decide) (by decide) (by decide) (by decide) <|
         hSkip4r (by decide) (by decide) (by decide) (by decide) hHH)
        (by simpa only [toFieldExpr, letE, callE, vE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] using k2)
      exact ⟨rfl, hr⟩
  · exact absurd h0 one_ne_zero

private theorem eval_b2m16_compress64_rounds_r12 (fc : FieldCompatible F) {world : World F}
    (w : BytesPrimB2World world) {locs : Environment F Nat}
    {hDig : Cryptix.CertiBlake2b.Digest64} {mBlk : Cryptix.CertiBlake2b.Block}
    {s0 : Cryptix.CertiBlake2b.State} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world []
      (("vd", .tuple [u64v s0.v12, u64v s0.v13, u64v s0.v14, u64v s0.v15]) ::
       ("vc", .tuple [wordPV s0.v8, wordPV s0.v9, wordPV s0.v10, wordPV s0.v11]) ::
       ("vb", .tuple [u64v s0.v4, u64v s0.v5, u64v s0.v6, u64v s0.v7]) ::
       ("va", .tuple [wordPV s0.v0, wordPV s0.v1, wordPV s0.v2, wordPV s0.v3]) :: locs)
      (toFieldExpr (b2m16RoundsExpr 12 "BytesPrim::" (b2m16FinalizeExpr "BytesPrim::"))) h r h')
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
  dsimp only [b2m16RoundsExpr] at ev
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
  have hStep : ∀ {ls : Environment F Nat} {st : Cryptix.CertiBlake2b.State}
      {mb : Cryptix.CertiBlake2b.Block} {em bNext : Aiur.Generic.Expr Nat}
      {hb he : Heap F} {res : SourceValue F},
      ls.find? (·.1 == "va") = some ("va", .tuple [wordPV st.v0, wordPV st.v1, wordPV st.v2, wordPV st.v3]) →
      ls.find? (·.1 == "vb") = some ("vb", .tuple [u64v st.v4, u64v st.v5, u64v st.v6, u64v st.v7]) →
      ls.find? (·.1 == "vc") = some ("vc", .tuple [wordPV st.v8, wordPV st.v9, wordPV st.v10, wordPV st.v11]) →
      ls.find? (·.1 == "vd") = some ("vd", .tuple [u64v st.v12, u64v st.v13, u64v st.v14, u64v st.v15]) →
      (∀ {v h1}, EvalExpr world [] ls (toFieldExpr em) hb v h1 → v = block128PV mb ∧ h1 = hb) →
      EvalExpr world [] ls
        (toFieldExpr (.letValue (.tuple [.bind "va", .bind "vb", .bind "vc", .bind "vd"])
          (callE ("BytesPrim::" ++ "b2p_round") [vE "va", vE "vb", vE "vc", vE "vd", em])
          bNext)) hb res he →
      let st' := Cryptix.CertiBlake2b.roundDiag (Cryptix.CertiBlake2b.roundCol st mb) mb
      EvalExpr world []
        (("va", .tuple [wordPV st'.v0, wordPV st'.v1, wordPV st'.v2, wordPV st'.v3]) ::
         ("vb", .tuple [u64v st'.v4, u64v st'.v5, u64v st'.v6, u64v st'.v7]) ::
         ("vc", .tuple [wordPV st'.v8, wordPV st'.v9, wordPV st'.v10, wordPV st'.v11]) ::
         ("vd", .tuple [u64v st'.v12, u64v st'.v13, u64v st'.v14, u64v st'.v15]) :: ls)
        (toFieldExpr bNext) hb res he := by
    intro ls st mb em bNext hb he res hva hvb hvc hvd hem de
    simp only [show ("BytesPrim::" ++ "b2p_round") = "BytesPrim::b2p_round" from rfl,
      toFieldExpr, callE, vE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at de
    obtain ⟨_, _, _, _, _, evC, evB⟩ := evalExpr_let_tuple4_inv de
    obtain ⟨_, _, _, _, _, _, _, _, _, _, ea, eb, ec, ed, dm, cal⟩ := evalExpr_call5_inv evC
    obtain ⟨rfl, rfl⟩ := eval_var_symm hva ea
    obtain ⟨rfl, rfl⟩ := eval_var_symm hvb eb
    obtain ⟨rfl, rfl⟩ := eval_var_symm hvc ec
    obtain ⟨rfl, rfl⟩ := eval_var_symm hvd ed
    obtain ⟨rfl, rfl⟩ := hem dm
    obtain ⟨hst', rfl⟩ := w.round1 cal
    simp only [state4PV, Value.tuple.injEq, List.cons.injEq, and_true] at hst'
    rcases hst' with ⟨rfl, rfl, rfl, rfl⟩
    exact evB
  have hSkipM : ∀ {a b c d : SourceValue F} {tail : Environment F Nat},
      tail.find? (·.1 == "m") = some ("m", block128PV mBlk) →
      (("va", a) :: ("vb", b) :: ("vc", c) :: ("vd", d) :: tail).find? (·.1 == "m") =
        some ("m", block128PV mBlk) :=
    fun hk => hSkip4 (by decide) (by decide) (by decide) (by decide) hk
  have hM0 : (("vd", .tuple [u64v s0.v12, u64v s0.v13, u64v s0.v14, u64v s0.v15]) ::
      ("vc", .tuple [wordPV s0.v8, wordPV s0.v9, wordPV s0.v10, wordPV s0.v11]) ::
      ("vb", .tuple [u64v s0.v4, u64v s0.v5, u64v s0.v6, u64v s0.v7]) ::
      ("va", .tuple [wordPV s0.v0, wordPV s0.v1, wordPV s0.v2, wordPV s0.v3]) :: locs).find? (·.1 == "m") =
      some ("m", block128PV mBlk) := hSkip4r (by decide) (by decide) (by decide) (by decide) hM
  have k1 := hStep (mb := Cryptix.CertiBlake2b.sigmaBlock 0 mBlk)
    (by solve_find) (by solve_find) (by solve_find) find?_head
    (fun d => eval_var_eq hM0 (by simpa only [toFieldExpr, vE, Aiur.Generic.Expr.map] using d)) ev
  have k2 := hStep (mb := Cryptix.CertiBlake2b.sigmaBlock 1 mBlk)
    find?_head (by solve_find) (by solve_find) (by solve_find)
    (fun d => eval_b2p_permM_base (m := mBlk) (hSkipM hM0) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d) k1
  have k3 := hStep (mb := Cryptix.CertiBlake2b.sigmaBlock 2 mBlk)
    find?_head (by solve_find) (by solve_find) (by solve_find)
    (fun d => eval_b2p_permM_base (m := mBlk) (hSkipM <| hSkipM hM0) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d) k2
  have k4 := hStep (mb := Cryptix.CertiBlake2b.sigmaBlock 3 mBlk)
    find?_head (by solve_find) (by solve_find) (by solve_find)
    (fun d => eval_b2p_permM_base (m := mBlk) (hSkipM <| hSkipM <| hSkipM hM0) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d) k3
  have k5 := hStep (mb := Cryptix.CertiBlake2b.sigmaBlock 4 mBlk)
    find?_head (by solve_find) (by solve_find) (by solve_find)
    (fun d => eval_b2p_permM_base (m := mBlk) (hSkipM <| hSkipM <| hSkipM <| hSkipM hM0) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d) k4
  have k6 := hStep (mb := Cryptix.CertiBlake2b.sigmaBlock 5 mBlk)
    find?_head (by solve_find) (by solve_find) (by solve_find)
    (fun d => eval_b2p_permM_base (m := mBlk) (hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM hM0) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d) k5
  have k7 := hStep (mb := Cryptix.CertiBlake2b.sigmaBlock 6 mBlk)
    find?_head (by solve_find) (by solve_find) (by solve_find)
    (fun d => eval_b2p_permM_base (m := mBlk) (hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM hM0) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d) k6
  have k8 := hStep (mb := Cryptix.CertiBlake2b.sigmaBlock 7 mBlk)
    find?_head (by solve_find) (by solve_find) (by solve_find)
    (fun d => eval_b2p_permM_base (m := mBlk) (hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM hM0) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d) k7
  have k9 := hStep (mb := Cryptix.CertiBlake2b.sigmaBlock 8 mBlk)
    find?_head (by solve_find) (by solve_find) (by solve_find)
    (fun d => eval_b2p_permM_base (m := mBlk) (hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM hM0) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d) k8
  have k10 := hStep (mb := Cryptix.CertiBlake2b.sigmaBlock 9 mBlk)
    find?_head (by solve_find) (by solve_find) (by solve_find)
    (fun d => eval_b2p_permM_base (m := mBlk) (hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM hM0) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d) k9
  have k11 := hStep (mb := Cryptix.CertiBlake2b.sigmaBlock 10 mBlk)
    find?_head (by solve_find) (by solve_find) (by solve_find)
    (fun d => eval_var_eq (hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM hM0)
      (by simpa only [toFieldExpr, vE, Aiur.Generic.Expr.map] using d)) k10
  have k12 := hStep (mb := Cryptix.CertiBlake2b.sigmaBlock 11 mBlk)
    find?_head (by solve_find) (by solve_find) (by solve_find)
    (fun d => eval_b2p_permM_base (m := mBlk) (hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM <| hSkipM hM0) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl d) k11
  obtain ⟨rfl, hr⟩ := eval_b2m16_finalize_step fc w (hDig := hDig)
    (hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4r (by decide) (by decide) (by decide) (by decide) hHL)
    (hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4 (by decide) (by decide) (by decide) (by decide) <|
     hSkip4r (by decide) (by decide) (by decide) (by decide) hHH)
    (by simpa only [b2m16FinalizeExpr,
      show ("BytesPrim::" ++ "b2p_xor_wordp_u64") = "BytesPrim::b2p_xor_wordp_u64" from rfl,
      toFieldExpr, letE, callE, vE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] using k12)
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

private theorem eval_b2p_const_u64 (fc : FieldCompatible F) {world : World F} (w : BytesPrimB2World world)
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

private theorem eval_b2p_xor_const_u64 (fc : FieldCompatible F) {world : World F} (w : BytesPrimB2World world)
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

private theorem eval_b2p_mux_iv6 (fc : FieldCompatible F) {world : World F}
    (w : BytesPrimB2World world) {locs : Environment F Nat} {isLastF : F}
    {hb he : Heap F} {res : SourceValue F}
    (ev : EvalExpr world [] locs (toFieldExpr b2pMuxIv6Body) hb res he)
    (his : isLastF = 0 ∨ isLastF = 1)
    (hfIs : locs.find? (·.1 == "is_last") = some ("is_last", .field isLastF)) :
    res = u64v (Cryptix.CertiBlake2b.iv.w6 ^^^ (if decide (isLastF ≠ 0) then 0xffffffffffffffff else 0)) ∧
    he = hb := by
  simp only [b2pMuxIv6Body, b2pMuxByte, toFieldExpr, callE, addE, mulE, subE, litE, vE,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
  have hMux : ∀ {ls : Environment F Nat} {b nb : Nat} {h0 h1 : Heap F} {v : SourceValue F},
      ls.find? (·.1 == "is_last") = some ("is_last", .field isLastF) →
      EvalExpr world [] ls
        (.binary .add (.literal (b : F))
          (.binary .mul (.var "is_last") (.binary .sub (.literal (nb : F)) (.literal (b : F)))))
        h0 v h1 →
      v = .field (((if isLastF = 0 then b else nb : Nat) : F)) ∧ h1 = h0 := by
    intro ls b nb h0 h1 v hf de
    obtain ⟨_, _, _, db, dm, opa⟩ := evalExpr_binary_inv de
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv db
    obtain ⟨_, _, _, di, dsub, opm⟩ := evalExpr_binary_inv dm
    obtain ⟨rfl, rfl⟩ := eval_var_symm hf di
    obtain ⟨_, _, _, dnb, db2, ops⟩ := evalExpr_binary_inv dsub
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dnb
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv db2
    obtain rfl := binop_sub ops
    obtain rfl := binop_mul opm
    obtain rfl := binop_add opa
    refine ⟨?_, rfl⟩
    rcases his with rfl | rfl
    · simp
    · simp [one_ne_zero]
  have hFF : ∀ {ls : Environment F Nat} {n0 n1 : String} {b0 nb0 b1 nb1 : Nat}
      (hb0 : b0 < 256) (hnb0 : nb0 < 256) (hb1 : b1 < 256) (hnb1 : nb1 < 256)
      {bN : Aiur.Generic.Expr F} {h0 h1 : Heap F} {r0 : SourceValue F},
      ls.find? (·.1 == "is_last") = some ("is_last", .field isLastF) →
      EvalExpr world [] ls
        (.letValue (.tuple [.bind n0, .bind n1])
          (.call "UInt8::from_fields" (some [])
            [ .binary .add (.literal (b0 : F)) (.binary .mul (.var "is_last") (.binary .sub (.literal (nb0 : F)) (.literal (b0 : F))))
            , .binary .add (.literal (b1 : F)) (.binary .mul (.var "is_last") (.binary .sub (.literal (nb1 : F)) (.literal (b1 : F)))) ])
          bN) h0 r0 h1 →
      EvalExpr world []
        ((n0, bv (UInt8.ofNat (if isLastF = 0 then b0 else nb0))) ::
         (n1, bv (UInt8.ofNat (if isLastF = 0 then b1 else nb1))) :: ls) bN h0 r0 h1 := by
    intro ls n0 n1 b0 nb0 b1 nb1 hb0 hnb0 hb1 hnb1 bN h0 h1 r0 hf de
    obtain ⟨_, _, _, ec, eb⟩ := evalExpr_let_tuple2_inv de
    obtain ⟨_, _, _, _, e0, e1, cal⟩ := evalExpr_call2_inv ec
    obtain ⟨rfl, rfl⟩ := hMux hf e0
    obtain ⟨rfl, rfl⟩ := hMux hf e1
    obtain ⟨hpair, rfl, na, nb, hna, hnb, hfa, hfb⟩ := w.u32.u8_from_fields _ _ _ _ _ cal
    have hx0 : (if isLastF = 0 then b0 else nb0) < 256 := by split <;> assumption
    have hx1 : (if isLastF = 0 then b1 else nb1) < 256 := by split <;> assumption
    have ha : na = (if isLastF = 0 then b0 else nb0) :=
      fc (lt_trans hna (by decide)) (lt_trans hx0 (by decide)) (Value.field.inj hfa).symm
    have hb' : nb = (if isLastF = 0 then b1 else nb1) :=
      fc (lt_trans hnb (by decide)) (lt_trans hx1 (by decide)) (Value.field.inj hfb).symm
    rcases ha.symm with rfl; rcases hb'.symm with rfl
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    have hba : (UInt8.ofNat (if isLastF = 0 then b0 else nb0)).toNat = (if isLastF = 0 then b0 else nb0) := by
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hx0]
    have hbb : (UInt8.ofNat (if isLastF = 0 then b1 else nb1)).toNat = (if isLastF = 0 then b1 else nb1) := by
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hx1]
    simpa [bv, hba, hbb] using eb
  have e1 := hFF (by decide) (by decide) (by decide) (by decide) hfIs ev
  have e2 := hFF (by decide) (by decide) (by decide) (by decide) (by rw [find?_tail (by decide), find?_tail (by decide)]; exact hfIs) e1
  have e3 := hFF (by decide) (by decide) (by decide) (by decide) (by rw [find?_tail (by decide), find?_tail (by decide), find?_tail (by decide), find?_tail (by decide)]; exact hfIs) e2
  have e4 := hFF (by decide) (by decide) (by decide) (by decide) (by rw [find?_tail (by decide), find?_tail (by decide), find?_tail (by decide), find?_tail (by decide), find?_tail (by decide), find?_tail (by decide)]; exact hfIs) e3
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
  rcases his with rfl | rfl
  · refine ⟨?_, rfl⟩
    simp only [ite_true, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, UInt64.xor_zero]
    rw [← iv6_eq, u64v_ofBytes]
  · refine ⟨?_, rfl⟩
    simp only [one_ne_zero, ite_false, ne_eq, not_false_eq_true, decide_true, ite_true]
    rw [← not_iv6_eq, u64v_ofBytes]

set_option maxHeartbeats 600000 in
private theorem eval_b2m16_compress64_setup (fc : FieldCompatible F) {world : World F}
    (w : BytesPrimB2World world) {roundsTail : Expr}
    {hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hh0 hh1 hh2 hh3 hh4 hh5 hh6 hh7 : SourceValue F}
    {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : SourceValue F}
    {c0 c1 c2 c3 c4 c5 c6 c7 d0 d1 d2 d3 d4 d5 d6 d7 : SourceValue F}
    {vtLo vtHi : SourceValue F} {isLastF : F} {r : SourceValue F} {h h' : Heap F}
    (hfn : WorldHasFn world "BytesPrim::b2m16_compress64"
      ["h_lo", "h_hi", "m0", "m1", "m2", "m3", "t_lo", "t_hi", "is_last"]
      (toFieldExpr (b2m16Compress64With "BytesPrim::" roundsTail)))
    (hplain : isPlainExpr (b2m16Compress64With "BytesPrim::" roundsTail) = true)
    (ev : EvalFn world "BytesPrim::b2m16_compress64"
      [ .tuple [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7]
      , .tuple [hh0, hh1, hh2, hh3, hh4, hh5, hh6, hh7]
      , .tuple [a0, a1, a2, a3, a4, a5, a6, a7]
      , .tuple [b0, b1, b2, b3, b4, b5, b6, b7]
      , .tuple [c0, c1, c2, c3, c4, c5, c6, c7]
      , .tuple [d0, d1, d2, d3, d4, d5, d6, d7]
      , vtLo, vtHi, .field isLastF ] h r h') :
    ∃ (hLo hHi m0 m1 m2 m3 : Vector UInt32 8) (tLoN tHiN : Nat) (locs : Environment F Nat),
      tLoN < natLimit ∧ tHiN < natLimit ∧
      .tuple [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7] = digestWordsVal hLo ∧
      .tuple [hh0, hh1, hh2, hh3, hh4, hh5, hh6, hh7] = digestWordsVal hHi ∧
      .tuple [a0, a1, a2, a3, a4, a5, a6, a7] = digestWordsVal m0 ∧
      .tuple [b0, b1, b2, b3, b4, b5, b6, b7] = digestWordsVal m1 ∧
      .tuple [c0, c1, c2, c3, c4, c5, c6, c7] = digestWordsVal m2 ∧
      .tuple [d0, d1, d2, d3, d4, d5, d6, d7] = digestWordsVal m3 ∧
      vtLo = .field (tLoN : F) ∧ vtHi = .field (tHiN : F) ∧
      let hDig : Cryptix.CertiBlake2b.Digest64 := words8ToDigest64 hLo hHi
      let mBlk : Cryptix.CertiBlake2b.Block := words32ToBlock128 m0 m1 m2 m3
      let s0 : Cryptix.CertiBlake2b.State :=
        Cryptix.CertiBlake2b.initCompressState hDig (UInt64.ofNat tLoN) (UInt64.ofNat tHiN) (decide (isLastF ≠ 0))
      locs.find? (·.1 == "hl") = some ("hl", .tuple [u64v hDig.w0, u64v hDig.w1, u64v hDig.w2, u64v hDig.w3]) ∧
      locs.find? (·.1 == "hh") = some ("hh", .tuple [u64v hDig.w4, u64v hDig.w5, u64v hDig.w6, u64v hDig.w7]) ∧
      locs.find? (·.1 == "m") = some ("m", block128PV mBlk) ∧
      EvalExpr world []
        (("vd", .tuple [u64v s0.v12, u64v s0.v13, u64v s0.v14, u64v s0.v15]) ::
         ("vc", .tuple [wordPV s0.v8, wordPV s0.v9, wordPV s0.v10, wordPV s0.v11]) ::
         ("vb", .tuple [u64v s0.v4, u64v s0.v5, u64v s0.v6, u64v s0.v7]) ::
         ("va", .tuple [wordPV s0.v0, wordPV s0.v1, wordPV s0.v2, wordPV s0.v3]) :: locs)
        (toFieldExpr roundsTail) h r h' := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr hplain) ev
  simp only [b2m16Compress64With, toFieldExpr, letE, seqE, constrainEqE, callE, mulE, subE, vE, litE,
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
    obtain ⟨rfl, ws, hdw, rfl⟩ := w.words8ToU64x4 cal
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
    obtain ⟨rfl, ws, hdw, rfl⟩ := w.words8ToWordP4 cal
    exact ⟨ws, hdw, evB⟩
  obtain ⟨hLo, hhLo, k1⟩ := hStepU (by solve_find) body; clear body
  obtain ⟨hHi, hhHi, k2⟩ := hStepU (by solve_find) k1; clear k1
  obtain ⟨m0, hm0, k3⟩ := hStepP (by solve_find) k2; clear k2
  obtain ⟨m1, hm1, k4⟩ := hStepP (by solve_find) k3; clear k3
  obtain ⟨m2, hm2, k5⟩ := hStepP (by solve_find) k4; clear k4
  obtain ⟨m3, hm3, k6⟩ := hStepP (by solve_find) k5; clear k5 hStepU hStepP
  -- iv, v12, v13
  have k8a := evalExpr_let_bind_step k6 (fun evIv => eval_iv (lib := w.b2lib) (evalExpr_call0_inv evIv)); clear k6
  obtain ⟨_, _, evV12, k9⟩ := evalExpr_let_bind_inv k8a; clear k8a
  obtain ⟨_, _, _, _, evIv4, evTlV, calV12⟩ := evalExpr_call2_inv evV12
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl evIv4
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evTlV
  obtain ⟨rfl, tLoN, htLoLt, htLoEq, rfl⟩ := eval_b2p_xor_iv_field7 fc w calV12
  obtain ⟨_, _, evV13, k10⟩ := evalExpr_let_bind_inv k9; clear k9
  obtain ⟨_, _, _, _, evIv5, evThV, calV13⟩ := evalExpr_call2_inv evV13
  obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl evIv5
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evThV
  obtain ⟨rfl, tHiN, htHiLt, htHiEq, rfl⟩ := eval_b2p_xor_iv_field7 fc w calV13
  -- is_last * (is_last - 1) = 0
  obtain ⟨hisBool, k10b⟩ := evalExpr_let_wildcard_step k10 (P := isLastF = 0 ∨ isLastF = 1) (fun dassIs => by
    obtain ⟨_, _, _, dmIs, dzIs, heqIs, _⟩ := evalExpr_assertEq_inv dassIs
    obtain ⟨_, _, _, dvIsa, dsubIs, opmIs⟩ := evalExpr_binary_inv dmIs
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) dvIsa
    obtain ⟨_, _, _, dvIsb, dlIs, opsIs⟩ := evalExpr_binary_inv dsubIs
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) dvIsb
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dlIs
    obtain rfl := binop_sub opsIs
    obtain rfl := binop_mul opmIs
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dzIs
    have h0 := Value.field.inj heqIs
    simp only [Nat.cast_one, Nat.cast_zero, mul_eq_zero, sub_eq_zero] at h0
    exact ⟨h0, rfl⟩); clear k10
  -- v14
  have k11 := evalExpr_let_bind_step k10b (fun evV14 =>
    eval_b2p_mux_iv6 fc w (by simpa only [toFieldExpr] using evV14) hisBool (by solve_find)); clear k10b
  -- v15
  have k12 := evalExpr_let_bind_step k11 (eval_idx_var (by solve_find) rfl); clear k11
  -- m
  let mBlk : Cryptix.CertiBlake2b.Block := words32ToBlock128 m0 m1 m2 m3
  have k13 := evalExpr_let_bind_step k12 (eval_b2m16_build_m (by solve_find) (by solve_find) (by solve_find) (by solve_find)); clear k12
  -- va
  have k14 := evalExpr_let_bind_step k13 (eval_b2m16_build_va hhLo (by solve_find)); clear k13
  -- vb
  have k15 := evalExpr_let_bind_step k14 (fun evVB => by
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evVB; exact ⟨rfl, rfl⟩); clear k14
  -- vc
  have k16 := evalExpr_let_bind_step k15 eval_b2m16_build_vc; clear k15
  -- vd
  have k17 := evalExpr_let_bind_step k16 (fun evVD => by
    obtain ⟨_, _, _, _, _, _, _, evd0, evd1, evd2, evd3, rfl⟩ := evalExpr_array4_inv evVD
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evd0
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evd1
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evd2
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evd3
    exact ⟨rfl, rfl⟩); clear k16
  exact ⟨hLo, hHi, m0, m1, m2, m3, tLoN, tHiN, _, htLoLt, htHiLt,
    hhLo, hhHi, hm0, hm1, hm2, hm3, htLoEq, htHiEq,
    by solve_find, by solve_find, find?_head, k17⟩

theorem eval_b2m16_compress64_base (fc : FieldCompatible F) {world : World F} (w : BytesPrimB2World world)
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
  rcases w.b2m16_compress64_body with h4 | h3 | h6 | h12
  · obtain ⟨hLo, hHi, m0, m1, m2, m3, tLoN, tHiN, locs, htLoLt, htHiLt,
      hhLo, hhHi, hm0, hm1, hm2, hm3, htLoEq, htHiEq, hHL, hHH, hM, k17⟩ :=
      eval_b2m16_compress64_setup fc w h4 (by decide) ev
    dsimp only [b2m16RoundsExpr, b2m16FinalizeExpr] at k17
    obtain ⟨rfl, hr⟩ := eval_b2m16_compress64_rounds fc w k17 hHL hHH hM
    rw [compress_eq_finalize_rounds] at hr
    exact ⟨rfl, hLo, hHi, m0, m1, m2, m3, tLoN, tHiN, htLoLt, htHiLt,
      hhLo, hhHi, hm0, hm1, hm2, hm3, htLoEq, htHiEq, hr⟩
  · obtain ⟨hLo, hHi, m0, m1, m2, m3, tLoN, tHiN, locs, htLoLt, htHiLt,
      hhLo, hhHi, hm0, hm1, hm2, hm3, htLoEq, htHiEq, hHL, hHH, hM, k17⟩ :=
      eval_b2m16_compress64_setup fc w h3 (by decide) ev
    obtain ⟨rfl, hr⟩ := eval_b2m16_compress64_rounds_r3 fc w k17 hHL hHH hM
    rw [compress_eq_finalize_rounds] at hr
    exact ⟨rfl, hLo, hHi, m0, m1, m2, m3, tLoN, tHiN, htLoLt, htHiLt,
      hhLo, hhHi, hm0, hm1, hm2, hm3, htLoEq, htHiEq, hr⟩
  · obtain ⟨hLo, hHi, m0, m1, m2, m3, tLoN, tHiN, locs, htLoLt, htHiLt,
      hhLo, hhHi, hm0, hm1, hm2, hm3, htLoEq, htHiEq, hHL, hHH, hM, k17⟩ :=
      eval_b2m16_compress64_setup fc w h6 (by decide) ev
    obtain ⟨rfl, hr⟩ := eval_b2m16_compress64_rounds_r6 fc w k17 hHL hHH hM
    rw [compress_eq_finalize_rounds] at hr
    exact ⟨rfl, hLo, hHi, m0, m1, m2, m3, tLoN, tHiN, htLoLt, htHiLt,
      hhLo, hhHi, hm0, hm1, hm2, hm3, htLoEq, htHiEq, hr⟩
  · obtain ⟨hLo, hHi, m0, m1, m2, m3, tLoN, tHiN, locs, htLoLt, htHiLt,
      hhLo, hhHi, hm0, hm1, hm2, hm3, htLoEq, htHiEq, hHL, hHH, hM, k17⟩ :=
      eval_b2m16_compress64_setup fc w h12 (by decide) ev
    obtain ⟨rfl, hr⟩ := eval_b2m16_compress64_rounds_r12 fc w k17 hHL hHH hM
    rw [compress_eq_finalize_rounds] at hr
    exact ⟨rfl, hLo, hHi, m0, m1, m2, m3, tLoN, tHiN, htLoLt, htHiLt,
      hhLo, hhHi, hm0, hm1, hm2, hm3, htLoEq, htHiEq, hr⟩


end B2Soundness

end IxCC.AiurBackend.BytesPrimSpec
