import IxCCAiur.BytesPrimSpecBase
import Batteries.Tactic.OpenPrivate

/-! # Operational `EvalFn` Contracts for `BytesPrim` Address, Stream & `U64` Ops (`IxCCAiur.BytesPrimSpecCore`) -/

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

section CoreSoundness

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 4.2 `BytesPrim::addr_eq` and `BytesPrim::digest_words_eq` -/

theorem eval_addr_eq_tail_base {world : World F} (w : BytesPrimBaseWorld world)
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
theorem eval_addr_eq_base (fc : FieldCompatible F) {world : World F} (w : BytesPrimBaseWorld world)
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
    exact eval_addr_eq_tail_base w ha hb hcal
  · rw [ite_eq_right_iff.mpr fun h => absurd h h0ne]
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev0
    exact ⟨rfl, rfl⟩

/-- Certified soundness of `BytesPrim::digest_words_eq(a, b)` on 8 `Field` words:
returns `1` iff all 8 words match, `0` otherwise, without modifying the heap. -/
theorem eval_digest_words_eq_base {world : World F} (w : BytesPrimBaseWorld world)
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
theorem eval_byte_crumbs4_base {world : World F} (w : BytesPrimBaseWorld world)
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


theorem eval_digest_to_addr_base {world : World F} (w : BytesPrimBaseWorld world)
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

private theorem eval_pack4Word_addr {world : World F} (w : BytesPrimBaseWorld world)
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
theorem eval_addr_to_digest_base {world : World F} (w : BytesPrimBaseWorld world)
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
theorem eval_prepend_digest_base {world : World F} (w : BytesPrimBaseWorld world)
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
    obtain ⟨ext2, hrel2⟩ := eval_cons4_u8_base w hrel1 hcal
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
theorem eval_digest_to_stream_base {world : World F} (w : BytesPrimBaseWorld world)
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
  obtain ⟨ext2, ws, hEqW, hrel⟩ := eval_prepend_digest_base w (ByteStreamRel.allocNil h) hcal
  simp only [List.append_nil] at hrel
  exact ⟨(Heap.Extends.snoc _ _).trans ext2, ws, hEqW, hrel⟩

/-- Certified soundness of `BytesPrim::addr_to_stream(a)`: converts canonical `Bytes::AddressRef`
directly into a 32-byte `Bytes::Stream` via `IxVMIO::address_to_stream`. -/
theorem eval_addr_to_stream_base {world : World F} (w : BytesPrimBaseWorld world)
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

private theorem eval_packRevAux {world : World F} (w : BytesPrimBaseWorld world)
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

private theorem eval_take7Aux {world : World F} (w : BytesPrimBaseWorld world) {h : Heap F} :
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
theorem eval_take7_base {world : World F} (w : BytesPrimBaseWorld world)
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
theorem eval_bytes_eq_8_base (fc : FieldCompatible F) {world : World F} (w : BytesPrimBaseWorld world)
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
  obtain ⟨hh1, ra', hEq1, hRa⟩ := eval_take7_base w ha hcal1
  subst h1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hEq1
  obtain ⟨hca, hpaV, hra⟩ := hEq1
  subst ca; subst paV; subst ra
  obtain ⟨cb, pbV, rb, h2, evT2, k2⟩ := evalExpr_let_tuple3_inv k1
  obtain ⟨vb, h0', evB, hcal2⟩ := evalExpr_call1_inv evT2
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) evB
  obtain ⟨hh2, rb', hEq2, hRb⟩ := eval_take7_base w hb hcal2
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
        obtain ⟨rfl, rfl⟩ := eval_bytes_eq_8_base fc w hRa hRb hcalRec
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
theorem eval_u64_to_le_base {world : World F} (w : BytesPrimBaseWorld world)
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
theorem eval_u64_from_le_base {world : World F} (w : BytesPrimBaseWorld world)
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
theorem eval_u64_to_stream_base {world : World F} (w : BytesPrimBaseWorld world)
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
  obtain ⟨ext1, hrel1⟩ := eval_cons4_u8_base w htail hcal1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, e0, e1, e2, e3, et1, hcal2⟩ := evalExpr_call5_inv evC2
  obtain ⟨rfl, rfl⟩ := hUIdx _ 0 (by omega) (by simp [u]) e0
  obtain ⟨rfl, rfl⟩ := hUIdx _ 1 (by omega) (by simp [u]) e1
  obtain ⟨rfl, rfl⟩ := hUIdx _ 2 (by omega) (by simp [u]) e2
  obtain ⟨rfl, rfl⟩ := hUIdx _ 3 (by omega) (by simp [u]) e3
  obtain ⟨rfl, rfl⟩ := eval_var_symm (by simp; rfl) et1
  obtain ⟨ext2, hrel2⟩ := eval_cons4_u8_base w hrel1 hcal2
  refine ⟨ext1.trans ext2, n, hlt, rfl, ?_⟩
  simpa [u64ToLeBytes, List.ofFn_succ] using hrel2

/-- Certified soundness of `BytesPrim::u64_from_stream(s)`: succeeds with `(1, val, rest)`
(`val < 2^56`) iff `s` has ≥ 8 bytes with zero top byte (`b7 = 0`), else returns `(0, 0, s)`. -/
theorem eval_u64_from_stream_base (fc : FieldCompatible F) {world : World F} (w : BytesPrimBaseWorld world)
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
  obtain ⟨hh1, r1Ptr, hEqT, hR1⟩ := eval_take7_base w hs hcalT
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


private theorem eval_u32ToBytesFromIdx {world : World F} (w : BytesPrimBaseWorld world)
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

theorem eval_words8_to_u64x4_base {world : World F} (w : BytesPrimBaseWorld world)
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

theorem eval_words8_to_wordp4_base {world : World F} (w : BytesPrimBaseWorld world)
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

theorem eval_pack_16bytes_mod_base {world : World F} (w : BytesPrimBaseWorld world)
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


end CoreSoundness

end IxCC.AiurBackend.BytesPrimSpec
