import IxCCAiur.BytesPrimSpecBase
import IxCCAiur.Blake2bSpec
import Batteries.Tactic.OpenPrivate

/-! # Operational `EvalFn` Contracts for Packed `WordP` BLAKE2b Round Primitives Core Helpers (`IxCCAiur.BytesPrimSpecB2RoundCore`) -/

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
    first
    | rfl
    | ((repeat (rw [find?_tail]; swap; decide)); exact find?_head)))


namespace Internal

theorem evalExpr_let_bind_step {world : World F} {locals : Environment F Nat}
    {nm : String} {rhs body : Aiur.Generic.Expr F} {h h' : Heap F} {r v : SourceValue F}
    (ev : EvalExpr world [] locals (.letValue (.bind nm) rhs body) h r h')
    (hrhs : ∀ {v' h1}, EvalExpr world [] locals rhs h v' h1 → v' = v ∧ h1 = h) :
    EvalExpr world [] ((nm, v) :: locals) body h r h' := by
  obtain ⟨v', h1, d1, d2⟩ := evalExpr_let_bind_inv ev
  obtain ⟨rfl, rfl⟩ := hrhs d1
  exact d2

theorem evalExpr_let_hint_step {world : World F} {locals : Environment F Nat}
    {nm hint : String} {ty : Aiur.Generic.Ty} {arg body : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.letValue (.bind nm) (.hint ty arg hint) body) h r h')
    (harg : ∀ {v' h1}, EvalExpr world [] locals arg h v' h1 → h1 = h) :
    ∃ rawV : SourceValue F, EvalExpr world [] ((nm, rawV) :: locals) body h r h' := by
  obtain ⟨rawV, h1, eh, kb⟩ := evalExpr_let_bind_inv ev
  obtain ⟨_, ea⟩ := evalExpr_hint_inv eh
  obtain rfl := harg ea
  exact ⟨rawV, kb⟩

end Internal

namespace Internal

theorem eval_b2p_xorSplit7Step {world : World F} (fc : FieldCompatible F) (w : BytesPrimBaseWorld world)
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

theorem eval_b2p_carry3 {world : World F} (fc : FieldCompatible F)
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

theorem eval_b2p_carry2 {world : World F} (fc : FieldCompatible F)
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



theorem eval_b2p_carry3_term {world : World F} {locals : Environment F Nat}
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


theorem eval_b2p_add2_rotr24 {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimB2RoundWorld world) {c d b : UInt64} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::b2p_add2_rotr24" [wordPV c, u64v d, u64v b] h r h') :
    r = .tuple [wordPV (c + d), u64v (Cryptix.CertiBlake2b.rotR64 (b ^^^ (c + d)) 24)] ∧
    h' = h := by
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::b2p_add2_rotr24" ["c", "d", "b"]
    (toFieldExpr b2pAdd2XorRotr24Body) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [b2pAdd2XorRotr24Body, toFieldExpr, letE, seqE, callE, addE, subE, mulE, divE, litE, vE,
    constrainEqE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  have k1 := evalExpr_let_bind_step body (fun evSLo => by
    obtain ⟨_, _, _, evC0, evDLo, opA1⟩ := evalExpr_binary_inv evSLo
    obtain ⟨rfl, rfl⟩ := eval_idx_var find?_head rfl evC0
    obtain ⟨_, _, evDV, calDLo⟩ := evalExpr_call1_inv evDLo
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evDV
    obtain ⟨rfl, rfl⟩ := w.blake2b.lo32 calDLo
    obtain rfl := binop_add opA1
    exact ⟨rfl, rfl⟩)
  clear body
  obtain ⟨_, k2⟩ := evalExpr_let_hint_step k1 (fun evHLo => by
    obtain ⟨_, rfl⟩ := eval_var_symm find?_head evHLo
    rfl)
  clear k1
  obtain ⟨r0, k3⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) find?_head k2
  clear k2
  obtain ⟨r1, k4⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k3
  clear k3
  obtain ⟨r2, k5⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k4
  clear k4
  obtain ⟨r3, k6⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k5
  clear k5
  have k7 := evalExpr_let_bind_step k6 (fun evResLo => by
    obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w.toBytesPrimBaseWorld (by solve_find) (by solve_find) (by solve_find) (by solve_find) evResLo
    exact ⟨rfl, rfl⟩)
  clear k6
  obtain ⟨hlo_poly, k8⟩ := eval_b2p_carry2 fc k7 (by solve_find) find?_head
  have k9 := evalExpr_let_bind_step k8 (fun evSHi => by
    obtain ⟨_, _, _, evCD1, evCLoV, opH2⟩ := evalExpr_binary_inv evSHi
    obtain ⟨_, _, _, evC1, evDHi, opH1⟩ := evalExpr_binary_inv evCD1
    obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl evC1
    obtain ⟨_, _, evDV2, calDHi⟩ := evalExpr_call1_inv evDHi
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evDV2
    obtain ⟨rfl, rfl⟩ := w.blake2b.hi32 calDHi
    obtain rfl := binop_add opH1
    obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head evCLoV
    obtain rfl := binop_add opH2
    exact ⟨rfl, rfl⟩)
  clear k8
  obtain ⟨_, k10⟩ := evalExpr_let_hint_step k9 (fun evHHi => by
    obtain ⟨_, rfl⟩ := eval_var_symm find?_head evHHi
    rfl)
  clear k9
  obtain ⟨r4, k11⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) find?_head k10
  clear k10
  obtain ⟨r5, k12⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k11
  clear k11
  obtain ⟨r6, k13⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k12
  clear k12
  obtain ⟨r7, k14⟩ := eval_b2p_xorStep fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k13
  clear k13
  have k15 := evalExpr_let_bind_step k14 (fun evResHi => by
    obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w.toBytesPrimBaseWorld (by solve_find) (by solve_find) (by solve_find) (by solve_find) evResHi
    exact ⟨rfl, rfl⟩)
  clear k14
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
  clear k16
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

theorem eval_b2p_add2_rotr63 {world : World F} (fc : FieldCompatible F)
    (w : BytesPrimB2RoundWorld world) {c d b : UInt64} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "BytesPrim::b2p_add2_rotr63" [wordPV c, u64v d, u64v b] h r h') :
    r = .tuple [wordPV (c + d), u64v (Cryptix.CertiBlake2b.rotR64 (b ^^^ (c + d)) 63)] ∧
    h' = h := by
  have hfn := hasFn_of_mem w.toBytesPrimBaseWorld "BytesPrim::b2p_add2_rotr63" ["c", "d", "b"]
    (toFieldExpr b2pAdd2XorRotr63Body) (by simp [expectedBytesPrimFns])
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn (isPlainExpr_toFieldExpr (by decide)) ev
  simp only [b2pAdd2XorRotr63Body, toFieldExpr, letE, seqE, callE, addE, subE, mulE, divE, litE, vE,
    constrainEqE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  have k1 := evalExpr_let_bind_step body (fun evSLo => by
    obtain ⟨_, _, _, evC0, evDLo, opA1⟩ := evalExpr_binary_inv evSLo
    obtain ⟨rfl, rfl⟩ := eval_idx_var find?_head rfl evC0
    obtain ⟨_, _, evDV, calDLo⟩ := evalExpr_call1_inv evDLo
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evDV
    obtain ⟨rfl, rfl⟩ := w.blake2b.lo32 calDLo
    obtain rfl := binop_add opA1
    exact ⟨rfl, rfl⟩)
  clear body
  obtain ⟨_, k2⟩ := evalExpr_let_hint_step k1 (fun evHLo => by
    obtain ⟨_, rfl⟩ := eval_var_symm find?_head evHLo
    rfl)
  clear k1
  obtain ⟨r0, k3⟩ := eval_b2p_xorSplit7Step fc w.toBytesPrimBaseWorld (by decide) (by solve_find) find?_head k2
  clear k2
  obtain ⟨r1, k4⟩ := eval_b2p_xorSplit7Step fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k3
  clear k3
  obtain ⟨r2, k5⟩ := eval_b2p_xorSplit7Step fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k4
  clear k4
  obtain ⟨r3, k6⟩ := eval_b2p_xorSplit7Step fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k5
  clear k5
  have k7 := evalExpr_let_bind_step k6 (fun evResLo => by
    obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w.toBytesPrimBaseWorld (by solve_find) (by solve_find) (by solve_find) (by solve_find) evResLo
    exact ⟨rfl, rfl⟩)
  clear k6
  obtain ⟨hlo_poly, k8⟩ := eval_b2p_carry2 fc k7 (by solve_find) find?_head
  have k9 := evalExpr_let_bind_step k8 (fun evSHi => by
    obtain ⟨_, _, _, evCD1, evCLoV, opH2⟩ := evalExpr_binary_inv evSHi
    obtain ⟨_, _, _, evC1, evDHi, opH1⟩ := evalExpr_binary_inv evCD1
    obtain ⟨rfl, rfl⟩ := eval_idx_var (by solve_find) rfl evC1
    obtain ⟨_, _, evDV2, calDHi⟩ := evalExpr_call1_inv evDHi
    obtain ⟨rfl, rfl⟩ := eval_var_symm (by solve_find) evDV2
    obtain ⟨rfl, rfl⟩ := w.blake2b.hi32 calDHi
    obtain rfl := binop_add opH1
    obtain ⟨rfl, rfl⟩ := eval_var_symm find?_head evCLoV
    obtain rfl := binop_add opH2
    exact ⟨rfl, rfl⟩)
  clear k8
  obtain ⟨_, k10⟩ := evalExpr_let_hint_step k9 (fun evHHi => by
    obtain ⟨_, rfl⟩ := eval_var_symm find?_head evHHi
    rfl)
  clear k9
  obtain ⟨r4, k11⟩ := eval_b2p_xorSplit7Step fc w.toBytesPrimBaseWorld (by decide) (by solve_find) find?_head k10
  clear k10
  obtain ⟨r5, k12⟩ := eval_b2p_xorSplit7Step fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k11
  clear k11
  obtain ⟨r6, k13⟩ := eval_b2p_xorSplit7Step fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k12
  clear k12
  obtain ⟨r7, k14⟩ := eval_b2p_xorSplit7Step fc w.toBytesPrimBaseWorld (by decide) (by solve_find) (by solve_find) k13
  clear k13
  have k15 := evalExpr_let_bind_step k14 (fun evResHi => by
    obtain ⟨rfl, rfl⟩ := eval_b2p_pack4 w.toBytesPrimBaseWorld (by solve_find) (by solve_find) (by solve_find) (by solve_find) evResHi
    exact ⟨rfl, rfl⟩)
  clear k14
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
  have k17 := evalExpr_let_bind_step k16 (fun evRot => by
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
    exact ⟨rfl, rfl⟩)
  clear k16
  obtain ⟨_, _, _, ev1, ev2, rfl⟩ := evalExpr_tuple2_inv k17
  clear k17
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


end Internal
end B2RoundSoundness

end IxCC.AiurBackend.BytesPrimSpec
