import Ix.IxVM_A.Refinement.Deserialize.ExprHelpers

/-! # Factored per-arm refinement of `IxonDeserialize::get_expr` and sharing vectors

Factors the 12 match arms of `deserializeExpr_refines_at` into standalone per-arm
lemmas so the main dispatcher elaborates with minimal context and memory, and
exposes `getExpr_refines_at`, `deserializeExpr_refines`, `getExpr_refines`, the
top-level telescope/let refinements, `getExprList_refines_at`, and
`getSharing_refines_at`/`getSharing_refines`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace IxVM.Refinement.Deserialize

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM_A (F)
open IxVM.Refinement.TagN

/-! ### Factored per-arm refinement lemmas for `IxonDeserialize::get_expr` -/

private abbrev ExprPost (bytes : List UInt8) (i : Nat) (h h' : Heap F) (r : SourceValue F) : Prop :=
  Heap.Extends h h' ∧
  ∃ (e : Ixon.Expr) (n : Nat) (exprPtr restPtr : SourceValue F),
    0 < n ∧
    (bytes.drop (i + n)).length < (bytes.drop i).length ∧
    (∀ fuel, (bytes.drop i).length < fuel →
      Ixon.getExprFuel fuel { idx := i, bytes := ⟨bytes.toArray⟩ } =
        .ok e { idx := i + n, bytes := ⟨bytes.toArray⟩ }) ∧
    r = .tuple [exprPtr, restPtr] ∧
    RepExpr h' e exprPtr ∧
    Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop (i + n)) restPtr

/-- Shared arm lemma for the 5 unary-store arms (`Srt`, `Var`, `Str`, `Nat`, `Share`). -/
private theorem deserializeExpr_arm_unary {bytes : List UInt8} {i n1 : Nat} {t : Ixon.TagN}
    {ctor : String} {e : Ixon.Expr}
    {locals : Environment F Nat} {restPtr1 r : SourceValue F} {m24 h' : Heap F}
    (hok1 : Ixon.getTagN 4 { idx := i, bytes := ⟨bytes.toArray⟩ } =
      .ok t { idx := i + n1, bytes := ⟨bytes.toArray⟩ })
    (hn1_pos : 0 < n1)
    (hdrop_lt1 : (bytes.drop (i + n1)).length < (bytes.drop i).length)
    (hrep1 : Aiur.Library.Bytes.RepByteStream byteStreamEnum m24 (bytes.drop (i + n1)) restPtr1)
    (hsize : locals.find? (·.1 == "size") = some ("size", u64Value t.value.toNat))
    (hs : locals.find? (·.1 == "s") = some ("s", restPtr1))
    (hrepCell : ∀ (h'' : Heap F) (addr : Nat),
      h''[addr]? = some (.construct "Ixon::Expr" ctor [u64Value t.value.toNat]) →
      RepExpr h'' e (.ptr (.enum "Ixon::Expr") addr))
    (hfromTag : ∀ fuel',
      Ixon.getExprFromTag (Ixon.getExprFuel fuel') t { idx := i + n1, bytes := ⟨bytes.toArray⟩ } =
        .ok e { idx := i + n1, bytes := ⟨bytes.toArray⟩ })
    (d29 : EvalExpr W [] locals
      (.tuple [(.store (.construct "Ixon::Expr" (some []) ctor [(.var "size")])), (.var "s")])
      m24 r h') :
    ExprPost bytes i m24 h' r := by
  obtain ⟨rfl, rfl⟩ := evalExpr_store_unary_expr hsize hs d29
  simp only [instanceName_plain_some]
  let cell : SourceValue F := .construct "Ixon::Expr" ctor [u64Value t.value.toNat]
  have ext : Heap.Extends m24 (m24 ++ [cell]) := Heap.Extends.snoc m24 cell
  refine ⟨ext, e, n1, .ptr (.enum "Ixon::Expr") m24.length, restPtr1,
    hn1_pos, hdrop_lt1, fun fuel hfuel => ?_, rfl,
    hrepCell (m24 ++ [cell]) m24.length (by simp [cell]),
    Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum ext hrep1⟩
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
  simp only [Ixon.getExprFuel, bind, EStateM.bind, hok1, hfromTag]

/-- Arm 2: `Ref`. -/
private theorem deserializeExpr_arm2_ref {bytes : List UInt8} {i n1 : Nat} {t : Ixon.TagN}
    {locals : Environment F Nat} {restPtr1 r : SourceValue F} {m24 h' : Heap F}
    (hok1 : Ixon.getTagN 4 { idx := i, bytes := ⟨bytes.toArray⟩ } =
      .ok t { idx := i + n1, bytes := ⟨bytes.toArray⟩ })
    (hflag2 : t.flag = 2)
    (hn1_pos : 0 < n1)
    (hdrop_lt1 : (bytes.drop (i + n1)).length < (bytes.drop i).length)
    (hrep1 : Aiur.Library.Bytes.RepByteStream byteStreamEnum m24 (bytes.drop (i + n1)) restPtr1)
    (hsize : locals.find? (·.1 == "size") = some ("size", u64Value t.value.toNat))
    (hs : locals.find? (·.1 == "s") = some ("s", restPtr1))
    (d29 : EvalExpr W [] locals
      (.letValue (.tuple [.bind "ref_idx", .bind "s2"])
        (.call "IxonDeserialize::get_tagn0" (some []) [.var "s"])
        (.letValue (.tuple [.bind "univ_list", .bind "s3"])
          (.call "IxonDeserialize::get_u64_list_f" (some [])
            [.var "s2", .call "UInt64::to_field" (some []) [.var "size"]])
          (.tuple
            [.store (.construct "Ixon::Expr" (some []) "Ref" [.var "ref_idx", .var "univ_list"]),
             .var "s3"]))) m24 r h') :
    ExprPost bytes i m24 h' r := by
  obtain ⟨v31, m32, bs33, d34, mt35, d36⟩ := d29.letValue_inv
  obtain ⟨vs37, m38, args39, callee40⟩ := d34.call_inv
  obtain ⟨v41, vs42, m43, rfl, d44, args45⟩ := args39.cons_inv
  obtain ⟨l46, rfl⟩ := d44.var_inv
  rw [hs, Option.some.injEq, Prod.mk.injEq] at l46; rcases l46 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args45.nil_inv
  rw [instanceName_plain_some] at callee40
  obtain ⟨rfl, tRef, n2, restPtr2, hok2_drop, _, hrep2, rfl⟩ := getTagN0_refines hrep1 callee40
  have hok2 := getTagN_drop hok2_drop
  have hdrop_lt2 : (bytes.drop (i + n1 + n2)).length < (bytes.drop (i + n1)).length := by
    rw [← List.drop_drop]
    exact drop_length_lt_of_getTagN hok2_drop
  rw [List.drop_drop] at hrep2
  obtain rfl := matchPattern_tuple2_bind rfl mt35
  obtain ⟨v47, m48, bs49, d50, mt51, d52⟩ := d36.letValue_inv
  obtain ⟨vs53, m54, args55, callee56⟩ := d50.call_inv
  obtain ⟨v57, vs58, m59, rfl, d60, args61⟩ := args55.cons_inv
  obtain ⟨l62, rfl⟩ := d60.var_inv
  simp only [List.cons_append, List.find?_cons, show ("ref_idx" == "s2") = false by decide,
    beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at l62
  rcases l62 with ⟨_, rfl⟩
  obtain ⟨v63, vs64, m65, rfl, d66, args67⟩ := args61.cons_inv
  obtain ⟨vs66, m66, args66, callee66⟩ := d66.call_inv
  obtain ⟨v66a, vs66b, m66c, rfl, d66a, args66b⟩ := args66.cons_inv
  obtain ⟨l68, rfl⟩ := d66a.var_inv
  simp only [List.cons_append, List.nil_append, List.find?_cons,
    show ("ref_idx" == "size") = false by decide,
    show ("s2" == "size") = false by decide, hsize, Option.some.injEq, Prod.mk.injEq] at l68
  rcases l68 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args66b.nil_inv
  rw [instanceName_plain_some] at callee66
  obtain ⟨hlt_sz, rfl, rfl⟩ := u64ToField_refines t.value.toNat_lt callee66
  obtain ⟨rfl, rfl⟩ := args67.nil_inv
  rw [instanceName_plain_some] at callee56
  obtain ⟨ext1, univIdxs, n3, listPtr, restPtr3, hprog3, hok3, hlen3, rfl, listRep, hrep3⟩ :=
    getU64ListF_progress t.value.toNat hlt_sz hrep2 callee56
  obtain rfl := matchPattern_tuple2_bind rfl mt51
  obtain ⟨vs69, args70, rfl⟩ := d52.tuple_inv
  obtain ⟨v71, vs72, m73, rfl, d74, args75⟩ := args70.cons_inv
  obtain ⟨v76, m77, d78, rfl, rfl⟩ := d74.store_inv
  obtain ⟨vs79, args80, rfl⟩ := d78.construct_inv
  obtain ⟨v81, vs82, m83, rfl, d84, args85⟩ := args80.cons_inv
  obtain ⟨l86, rfl⟩ := d84.var_inv
  simp only [List.cons_append, List.nil_append, List.find?_cons,
    show ("univ_list" == "ref_idx") = false by decide,
    show ("s3" == "ref_idx") = false by decide, beq_self_eq_true,
    Option.some.injEq, Prod.mk.injEq] at l86
  rcases l86 with ⟨_, rfl⟩
  obtain ⟨v87, vs88, m89, rfl, d90, args91⟩ := args85.cons_inv
  obtain ⟨l92, rfl⟩ := d90.var_inv
  simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq,
    Prod.mk.injEq] at l92
  rcases l92 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args91.nil_inv
  obtain ⟨v93, vs94, m95, rfl, d96, args97⟩ := args75.cons_inv
  obtain ⟨l98, rfl⟩ := d96.var_inv
  simp only [List.cons_append, List.find?_cons, show ("univ_list" == "s3") = false by decide,
    beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at l98
  rcases l98 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args97.nil_inv
  simp only [instanceName_plain_some, value_type_construct]
  let cell : SourceValue F := .construct "Ixon::Expr" "Ref" [u64Value tRef.value.toNat, listPtr]
  have extStore : Heap.Extends m77 (m77 ++ [cell]) := Heap.Extends.snoc m77 cell
  have refRep : RepExpr (m77 ++ [cell]) (.ref tRef.value univIdxs.toArray)
      (.ptr (.enum "Ixon::Expr") m77.length) :=
    .ref (by simp [cell]) (listRep.mono Aiur.Library.repU64_heapMono₂ extStore)
  have hrep3' := Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum extStore hrep3
  rw [show i + n1 + n2 + n3 = i + (n1 + n2 + n3) by omega] at hprog3 hrep3'
  refine ⟨ext1.trans extStore, .ref tRef.value univIdxs.toArray, n1 + n2 + n3,
    .ptr (.enum "Ixon::Expr") m77.length, restPtr3,
    by omega, by omega, fun fuel hfuel => ?_, rfl, refRep, hrep3'⟩
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
  have hchk : Ixon.checkCount t.value 1 { idx := i + n1 + n2, bytes := ⟨bytes.toArray⟩ } =
      .ok () { idx := i + n1 + n2, bytes := ⟨bytes.toArray⟩ } :=
    checkCount_ok (by omega)
  rw [show i + n1 + n2 + n3 = i + (n1 + n2 + n3) by omega] at hok3
  simp only [Ixon.getExprFuel, Ixon.getExprFromTag, bind, EStateM.bind, pure, EStateM.pure,
    hok1, hflag2, hok2, hchk, hok3]

/-- Arm 3: `Rec`. -/
private theorem deserializeExpr_arm3_rec {bytes : List UInt8} {i n1 : Nat} {t : Ixon.TagN}
    {locals : Environment F Nat} {restPtr1 r : SourceValue F} {m24 h' : Heap F}
    (hok1 : Ixon.getTagN 4 { idx := i, bytes := ⟨bytes.toArray⟩ } =
      .ok t { idx := i + n1, bytes := ⟨bytes.toArray⟩ })
    (hflag3 : t.flag = 3)
    (hn1_pos : 0 < n1)
    (hdrop_lt1 : (bytes.drop (i + n1)).length < (bytes.drop i).length)
    (hrep1 : Aiur.Library.Bytes.RepByteStream byteStreamEnum m24 (bytes.drop (i + n1)) restPtr1)
    (hsize : locals.find? (·.1 == "size") = some ("size", u64Value t.value.toNat))
    (hs : locals.find? (·.1 == "s") = some ("s", restPtr1))
    (d29 : EvalExpr W [] locals
      (.letValue (.tuple [.bind "rec_idx", .bind "s2"])
        (.call "IxonDeserialize::get_tagn0" (some []) [.var "s"])
        (.letValue (.tuple [.bind "univ_list", .bind "s3"])
          (.call "IxonDeserialize::get_u64_list_f" (some [])
            [.var "s2", .call "UInt64::to_field" (some []) [.var "size"]])
          (.tuple
            [.store (.construct "Ixon::Expr" (some []) "Rec" [.var "rec_idx", .var "univ_list"]),
             .var "s3"]))) m24 r h') :
    ExprPost bytes i m24 h' r := by
  obtain ⟨v31, m32, bs33, d34, mt35, d36⟩ := d29.letValue_inv
  obtain ⟨vs37, m38, args39, callee40⟩ := d34.call_inv
  obtain ⟨v41, vs42, m43, rfl, d44, args45⟩ := args39.cons_inv
  obtain ⟨l46, rfl⟩ := d44.var_inv
  rw [hs, Option.some.injEq, Prod.mk.injEq] at l46; rcases l46 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args45.nil_inv
  rw [instanceName_plain_some] at callee40
  obtain ⟨rfl, tRec, n2, restPtr2, hok2_drop, _, hrep2, rfl⟩ := getTagN0_refines hrep1 callee40
  have hok2 := getTagN_drop hok2_drop
  have hdrop_lt2 : (bytes.drop (i + n1 + n2)).length < (bytes.drop (i + n1)).length := by
    rw [← List.drop_drop]
    exact drop_length_lt_of_getTagN hok2_drop
  rw [List.drop_drop] at hrep2
  obtain rfl := matchPattern_tuple2_bind rfl mt35
  obtain ⟨v47, m48, bs49, d50, mt51, d52⟩ := d36.letValue_inv
  obtain ⟨vs53, m54, args55, callee56⟩ := d50.call_inv
  obtain ⟨v57, vs58, m59, rfl, d60, args61⟩ := args55.cons_inv
  obtain ⟨l62, rfl⟩ := d60.var_inv
  simp only [List.cons_append, List.find?_cons, show ("rec_idx" == "s2") = false by decide,
    beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at l62
  rcases l62 with ⟨_, rfl⟩
  obtain ⟨v63, vs64, m65, rfl, d66, args67⟩ := args61.cons_inv
  obtain ⟨vs66, m66, args66, callee66⟩ := d66.call_inv
  obtain ⟨v66a, vs66b, m66c, rfl, d66a, args66b⟩ := args66.cons_inv
  obtain ⟨l68, rfl⟩ := d66a.var_inv
  simp only [List.cons_append, List.nil_append, List.find?_cons,
    show ("rec_idx" == "size") = false by decide,
    show ("s2" == "size") = false by decide, hsize, Option.some.injEq, Prod.mk.injEq] at l68
  rcases l68 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args66b.nil_inv
  rw [instanceName_plain_some] at callee66
  obtain ⟨hlt_sz, rfl, rfl⟩ := u64ToField_refines t.value.toNat_lt callee66
  obtain ⟨rfl, rfl⟩ := args67.nil_inv
  rw [instanceName_plain_some] at callee56
  obtain ⟨ext1, univIdxs, n3, listPtr, restPtr3, hprog3, hok3, hlen3, rfl, listRep, hrep3⟩ :=
    getU64ListF_progress t.value.toNat hlt_sz hrep2 callee56
  obtain rfl := matchPattern_tuple2_bind rfl mt51
  obtain ⟨vs69, args70, rfl⟩ := d52.tuple_inv
  obtain ⟨v71, vs72, m73, rfl, d74, args75⟩ := args70.cons_inv
  obtain ⟨v76, m77, d78, rfl, rfl⟩ := d74.store_inv
  obtain ⟨vs79, args80, rfl⟩ := d78.construct_inv
  obtain ⟨v81, vs82, m83, rfl, d84, args85⟩ := args80.cons_inv
  obtain ⟨l86, rfl⟩ := d84.var_inv
  simp only [List.cons_append, List.nil_append, List.find?_cons,
    show ("univ_list" == "rec_idx") = false by decide,
    show ("s3" == "rec_idx") = false by decide, beq_self_eq_true,
    Option.some.injEq, Prod.mk.injEq] at l86
  rcases l86 with ⟨_, rfl⟩
  obtain ⟨v87, vs88, m89, rfl, d90, args91⟩ := args85.cons_inv
  obtain ⟨l92, rfl⟩ := d90.var_inv
  simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq,
    Prod.mk.injEq] at l92
  rcases l92 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args91.nil_inv
  obtain ⟨v93, vs94, m95, rfl, d96, args97⟩ := args75.cons_inv
  obtain ⟨l98, rfl⟩ := d96.var_inv
  simp only [List.cons_append, List.find?_cons, show ("univ_list" == "s3") = false by decide,
    beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at l98
  rcases l98 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args97.nil_inv
  simp only [instanceName_plain_some, value_type_construct]
  let cell : SourceValue F := .construct "Ixon::Expr" "Rec" [u64Value tRec.value.toNat, listPtr]
  have extStore : Heap.Extends m77 (m77 ++ [cell]) := Heap.Extends.snoc m77 cell
  have recRep : RepExpr (m77 ++ [cell]) (.recur tRec.value univIdxs.toArray)
      (.ptr (.enum "Ixon::Expr") m77.length) :=
    .recur (by simp [cell]) (listRep.mono Aiur.Library.repU64_heapMono₂ extStore)
  have hrep3' := Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum extStore hrep3
  rw [show i + n1 + n2 + n3 = i + (n1 + n2 + n3) by omega] at hprog3 hrep3'
  refine ⟨ext1.trans extStore, .recur tRec.value univIdxs.toArray, n1 + n2 + n3,
    .ptr (.enum "Ixon::Expr") m77.length, restPtr3,
    by omega, by omega, fun fuel hfuel => ?_, rfl, recRep, hrep3'⟩
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
  have hchk : Ixon.checkCount t.value 1 { idx := i + n1 + n2, bytes := ⟨bytes.toArray⟩ } =
      .ok () { idx := i + n1 + n2, bytes := ⟨bytes.toArray⟩ } :=
    checkCount_ok (by omega)
  rw [show i + n1 + n2 + n3 = i + (n1 + n2 + n3) by omega] at hok3
  simp only [Ixon.getExprFuel, Ixon.getExprFromTag, bind, EStateM.bind, pure, EStateM.pure,
    hok1, hflag3, hok2, hchk, hok3]

/-- Arm 4: `Prj`. -/
private theorem deserializeExpr_arm4_prj {bytes : List UInt8} {i n1 : Nat} {t : Ixon.TagN}
    {locals : Environment F Nat} {restPtr1 r : SourceValue F} {m24 h' : Heap F}
    (hok1 : Ixon.getTagN 4 { idx := i, bytes := ⟨bytes.toArray⟩ } =
      .ok t { idx := i + n1, bytes := ⟨bytes.toArray⟩ })
    (hflag4 : t.flag = 4)
    (hn1_pos : 0 < n1)
    (hdrop_lt1 : (bytes.drop (i + n1)).length < (bytes.drop i).length)
    (hrep1 : Aiur.Library.Bytes.RepByteStream byteStreamEnum m24 (bytes.drop (i + n1)) restPtr1)
    (hIH1 : ExprRefinesAtUpTo bytes ((bytes.drop (i + n1)).length + 1))
    (hsize : locals.find? (·.1 == "size") = some ("size", u64Value t.value.toNat))
    (hs : locals.find? (·.1 == "s") = some ("s", restPtr1))
    (d29 : EvalExpr W [] locals
      (.letValue (.tuple [.bind "type_ref_idx", .bind "s2"])
        (.call "IxonDeserialize::get_tagn0" (some []) [.var "s"])
        (.letValue (.tuple [.bind "val", .bind "s3"])
          (.call "IxonDeserialize::get_expr" (some []) [.var "s2"])
          (.tuple
            [.store (.construct "Ixon::Expr" (some []) "Prj"
                [.var "type_ref_idx", .var "size", .var "val"]),
             .var "s3"]))) m24 r h') :
    ExprPost bytes i m24 h' r := by
  obtain ⟨v31, m32, bs33, d34, mt35, d36⟩ := d29.letValue_inv
  obtain ⟨vs37, m38, args39, callee40⟩ := d34.call_inv
  obtain ⟨v41, vs42, m43, rfl, d44, args45⟩ := args39.cons_inv
  obtain ⟨l46, rfl⟩ := d44.var_inv
  rw [hs, Option.some.injEq, Prod.mk.injEq] at l46; rcases l46 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args45.nil_inv
  rw [instanceName_plain_some] at callee40
  obtain ⟨rfl, tTypeRef, n2, restPtr2, hok2_drop, _, hrep2, rfl⟩ := getTagN0_refines hrep1 callee40
  have hok2 := getTagN_drop hok2_drop
  have hdrop_lt2 : (bytes.drop (i + n1 + n2)).length < (bytes.drop (i + n1)).length := by
    rw [← List.drop_drop]
    exact drop_length_lt_of_getTagN hok2_drop
  rw [List.drop_drop] at hrep2
  obtain rfl := matchPattern_tuple2_bind rfl mt35
  obtain ⟨v47, m48, bs49, d50, mt51, d52⟩ := d36.letValue_inv
  obtain ⟨vs53, m54, args55, callee56⟩ := d50.call_inv
  obtain ⟨v57, vs58, m59, rfl, d60, args61⟩ := args55.cons_inv
  obtain ⟨l62, rfl⟩ := d60.var_inv
  simp only [List.cons_append, List.find?_cons, show ("type_ref_idx" == "s2") = false by decide,
    beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at l62
  rcases l62 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args61.nil_inv
  rw [instanceName_plain_some] at callee56
  obtain ⟨ext1, val, n3, valPtr, restPtr3, hn3_pos, hdrop_lt3, hfuel_val, rfl, valRep, hrep3⟩ :=
    hIH1 (by omega) hrep2 callee56
  obtain rfl := matchPattern_tuple2_bind rfl mt51
  obtain ⟨vs63, args64, rfl⟩ := d52.tuple_inv
  obtain ⟨v65, vs66, m67, rfl, d68, args69⟩ := args64.cons_inv
  obtain ⟨v70, m71, d72, rfl, rfl⟩ := d68.store_inv
  obtain ⟨vs73, args74, rfl⟩ := d72.construct_inv
  obtain ⟨v75, vs76, m77, rfl, d78, args79⟩ := args74.cons_inv
  obtain ⟨l80, rfl⟩ := d78.var_inv
  simp only [List.cons_append, List.nil_append, List.find?_cons,
    show ("val" == "type_ref_idx") = false by decide,
    show ("s3" == "type_ref_idx") = false by decide, beq_self_eq_true,
    Option.some.injEq, Prod.mk.injEq] at l80
  rcases l80 with ⟨_, rfl⟩
  obtain ⟨v81, vs82, m83, rfl, d84, args85⟩ := args79.cons_inv
  obtain ⟨l86, rfl⟩ := d84.var_inv
  simp only [List.cons_append, List.nil_append, List.find?_cons,
    show ("val" == "size") = false by decide,
    show ("s3" == "size") = false by decide, show ("type_ref_idx" == "size") = false by decide,
    show ("s2" == "size") = false by decide, hsize, Option.some.injEq, Prod.mk.injEq] at l86
  rcases l86 with ⟨_, rfl⟩
  obtain ⟨v87, vs88, m89, rfl, d90, args91⟩ := args85.cons_inv
  obtain ⟨l92, rfl⟩ := d90.var_inv
  simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq,
    Prod.mk.injEq] at l92
  rcases l92 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args91.nil_inv
  obtain ⟨v93, vs94, m95, rfl, d96, args97⟩ := args69.cons_inv
  obtain ⟨l98, rfl⟩ := d96.var_inv
  simp only [List.cons_append, List.find?_cons, show ("val" == "s3") = false by decide,
    beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at l98
  rcases l98 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args97.nil_inv
  simp only [instanceName_plain_some, value_type_construct]
  let cell : SourceValue F := .construct "Ixon::Expr" "Prj"
    [u64Value tTypeRef.value.toNat, u64Value t.value.toNat, valPtr]
  have extStore : Heap.Extends m71 (m71 ++ [cell]) := Heap.Extends.snoc m71 cell
  have prjRep : RepExpr (m71 ++ [cell]) (.prj tTypeRef.value t.value val)
      (.ptr (.enum "Ixon::Expr") m71.length) :=
    .prj (by simp [cell]) (valRep.mono extStore)
  have hrep3' := Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum extStore hrep3
  rw [show i + n1 + n2 + n3 = i + (n1 + n2 + n3) by omega] at hdrop_lt3 hrep3'
  refine ⟨ext1.trans extStore, .prj tTypeRef.value t.value val, n1 + n2 + n3,
    .ptr (.enum "Ixon::Expr") m71.length, restPtr3,
    by omega, by omega, fun fuel hfuel => ?_, rfl, prjRep, hrep3'⟩
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
  have hval_ok := hfuel_val fuel' (by omega)
  rw [show i + n1 + n2 + n3 = i + (n1 + n2 + n3) by omega] at hval_ok
  simp only [Ixon.getExprFuel, Ixon.getExprFromTag, bind, EStateM.bind, pure, EStateM.pure,
    hok1, hflag4, hok2, hval_ok]

/-- Arm 7: `App` (telescope). -/
private theorem deserializeExpr_arm7_app {bytes : List UInt8} {i n1 : Nat} {t : Ixon.TagN}
    {locals : Environment F Nat} {restPtr1 r : SourceValue F} {m24 h' : Heap F}
    (hok1 : Ixon.getTagN 4 { idx := i, bytes := ⟨bytes.toArray⟩ } =
      .ok t { idx := i + n1, bytes := ⟨bytes.toArray⟩ })
    (hflag7 : t.flag = 7)
    (hn1_pos : 0 < n1)
    (hdrop_lt1 : (bytes.drop (i + n1)).length < (bytes.drop i).length)
    (hrep1 : Aiur.Library.Bytes.RepByteStream byteStreamEnum m24 (bytes.drop (i + n1)) restPtr1)
    (hIH1 : ExprRefinesAtUpTo bytes ((bytes.drop (i + n1)).length + 1))
    (hsize : locals.find? (·.1 == "size") = some ("size", u64Value t.value.toNat))
    (hs : locals.find? (·.1 == "s") = some ("s", restPtr1))
    (d29 : EvalExpr W [] locals
      (.letValue (.bind "n") (.call "UInt64::to_field" (some []) [.var "size"])
        (.letValue .wildcard
          (.builtin (.assertEq { message := some "App with zero arguments" })
            [.call "Fields::is_zero" (some []) [.var "n"], .literal 0])
          (.letValue (.tuple [.bind "func", .bind "s2"])
            (.call "IxonDeserialize::get_expr" (some []) [.var "s"])
            (.matchValue (.load (.var "func"))
              [(.construct (.named "Ixon::Expr" []) "App" [.wildcard, .wildcard],
                .letValue .wildcard
                  (.builtin (.assertEq { message := some "non-canonical application telescope" })
                    [.literal 0, .literal 1])
                  (.call "IxonDeserialize::get_app_telescope" (some [])
                    [.var "func", .var "s2", .var "n"])),
               (.wildcard,
                .call "IxonDeserialize::get_app_telescope" (some [])
                  [.var "func", .var "s2", .var "n"])])))) m24 r h') :
    ExprPost bytes i m24 h' r := by
  obtain ⟨hlt_sz, hsz_ne0, d30⟩ := evalExpr_let_u64_to_field_nonZero t.value.toNat_lt hsize d29
  have htval_ne0 : (t.value == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    intro h0
    exact hsz_ne0 (congrArg UInt64.toNat h0)
  obtain ⟨v31, m32, bs33, d34, mt35, d36⟩ := d30.letValue_inv
  obtain ⟨vs37, m38, args39, callee40⟩ := d34.call_inv
  obtain ⟨v41, vs42, m43, rfl, d44, args45⟩ := args39.cons_inv
  obtain ⟨l46, rfl⟩ := d44.var_inv
  simp only [List.find?_cons, show ("n" == "s") = false by decide, hs, Option.some.injEq,
    Prod.mk.injEq] at l46
  rcases l46 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args45.nil_inv
  rw [instanceName_plain_some] at callee40
  obtain ⟨ext1, base, n2, basePtr, restPtr2, hn2_pos, hdrop_lt2, hfuel_base, rfl, baseRep, hrep2⟩ :=
    hIH1 (Nat.lt_succ_self _) hrep1 callee40
  obtain rfl := matchPattern_tuple2_bind rfl mt35
  obtain ⟨⟨v_load, hload, hmp⟩, d_ok⟩ := evalExpr_reject_ctor_inv
    (by simp only [List.cons_append, List.find?_cons, beq_self_eq_true]; rfl) d36
  have hne_app := repExpr_ne_app baseRep hload hmp
  obtain ⟨vs50, m51, args52, callee53⟩ := d_ok.call_inv
  obtain ⟨v54, vs55, m56, rfl, d57, args58⟩ := args52.cons_inv
  obtain ⟨l59, rfl⟩ := d57.var_inv
  simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq,
    Prod.mk.injEq] at l59
  rcases l59 with ⟨_, rfl⟩
  obtain ⟨v60, vs61, m62, rfl, d63, args64⟩ := args58.cons_inv
  obtain ⟨l65, rfl⟩ := d63.var_inv
  simp only [List.cons_append, List.find?_cons, show ("func" == "s2") = false by decide,
    beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at l65
  rcases l65 with ⟨_, rfl⟩
  obtain ⟨v66, vs67, m68, rfl, d69, args70⟩ := args64.cons_inv
  obtain ⟨l71, rfl⟩ := d69.var_inv
  simp only [List.cons_append, List.nil_append, List.find?_cons,
    show ("func" == "n") = false by decide,
    show ("s2" == "n") = false by decide, beq_self_eq_true, Option.some.injEq,
    Prod.mk.injEq] at l71
  rcases l71 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args70.nil_inv
  rw [instanceName_plain_some] at callee53
  have hIH2 : ExprRefinesAtUpTo bytes ((bytes.drop (i + n1 + n2)).length + 1) :=
    hIH1.mono (by omega)
  obtain ⟨ext2, resExpr, n3, resPtr, restPtr3, hprog3, hfuel_args, rfl, resRep, hrep3⟩ :=
    getAppTelescope_refines_at_of_ih t.value.toNat (by omega) hlt_sz hIH2 baseRep hrep2 callee53
  rw [show i + n1 + n2 + n3 = i + (n1 + n2 + n3) by omega] at hprog3 hrep3
  refine ⟨ext1.trans ext2, resExpr, n1 + n2 + n3, resPtr, restPtr3,
    by omega, by omega, fun fuel hfuel => ?_, rfl, resRep, hrep3⟩
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
  have hchk : Ixon.checkCount t.value 1 { idx := i + n1, bytes := ⟨bytes.toArray⟩ } =
      .ok () { idx := i + n1, bytes := ⟨bytes.toArray⟩ } :=
    checkCount_ok (by omega)
  have hbase_ok := hfuel_base fuel' (by omega)
  have hargs_ok := hfuel_args fuel' (by omega)
  rw [show i + n1 + n2 + n3 = i + (n1 + n2 + n3) by omega] at hargs_ok
  simp only [Ixon.getExprFuel, Ixon.getExprFromTag, bind, EStateM.bind,
    hok1, hflag7, htval_ne0, Bool.false_eq_true, ↓reduceIte, hchk, hbase_ok]
  cases base with
  | app fnE arg => exact (hne_app fnE arg rfl).elim
  | _ => exact hargs_ok

/-- Arm 8: `Lam` (telescope). -/
private theorem deserializeExpr_arm8_lam {bytes : List UInt8} {i n1 : Nat} {t : Ixon.TagN}
    {locals : Environment F Nat} {restPtr1 r : SourceValue F} {m24 h' : Heap F}
    (hok1 : Ixon.getTagN 4 { idx := i, bytes := ⟨bytes.toArray⟩ } =
      .ok t { idx := i + n1, bytes := ⟨bytes.toArray⟩ })
    (hflag8 : t.flag = 8)
    (hn1_pos : 0 < n1)
    (hdrop_lt1 : (bytes.drop (i + n1)).length < (bytes.drop i).length)
    (hrep1 : Aiur.Library.Bytes.RepByteStream byteStreamEnum m24 (bytes.drop (i + n1)) restPtr1)
    (hIH1 : ExprRefinesAtUpTo bytes ((bytes.drop (i + n1)).length + 1))
    (hsize : locals.find? (·.1 == "size") = some ("size", u64Value t.value.toNat))
    (hs : locals.find? (·.1 == "s") = some ("s", restPtr1))
    (d29 : EvalExpr W [] locals
      (.letValue (.bind "n") (.call "UInt64::to_field" (some []) [.var "size"])
        (.letValue .wildcard
          (.builtin (.assertEq { message := some "Lam with zero binders" })
            [.call "Fields::is_zero" (some []) [.var "n"], .literal 0])
          (.call "IxonDeserialize::get_lam_telescope" (some []) [.var "s", .var "n"])))
      m24 r h') :
    ExprPost bytes i m24 h' r := by
  obtain ⟨hlt_sz, hsz_ne0, d30⟩ := evalExpr_let_u64_to_field_nonZero t.value.toNat_lt hsize d29
  have htval_ne0 : (t.value == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    intro h0
    exact hsz_ne0 (congrArg UInt64.toNat h0)
  obtain ⟨vs31, m32, args33, callee34⟩ := d30.call_inv
  obtain ⟨v35, vs36, m37, rfl, d38, args39⟩ := args33.cons_inv
  obtain ⟨l40, rfl⟩ := d38.var_inv
  simp only [List.find?_cons, show ("n" == "s") = false by decide, hs, Option.some.injEq,
    Prod.mk.injEq] at l40
  rcases l40 with ⟨_, rfl⟩
  obtain ⟨v41, vs42, m43, rfl, d44, args45⟩ := args39.cons_inv
  obtain ⟨l46, rfl⟩ := d44.var_inv
  simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at l46
  rcases l46 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args45.nil_inv
  rw [instanceName_plain_some] at callee34
  obtain ⟨ext1, binders, bodyExpr, nb, n2, resPtr, restPtr2,
      hn2_pos, hprog2, hne_lam, hfuel_lam, rfl, resRep, hrep2⟩ :=
    getLamTelescope_refines_at_of_ih t.value.toNat hlt_sz hIH1 hrep1 callee34
  rw [show i + n1 + n2 = i + (n1 + n2) by omega] at hprog2 hrep2
  refine ⟨ext1, binders.foldr (fun ty result => .lam ty result) bodyExpr,
    n1 + n2, resPtr, restPtr2,
    by omega, by omega, fun fuel hfuel => ?_, rfl, resRep, hrep2⟩
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
  have hchk : Ixon.checkCount t.value 1 { idx := i + n1, bytes := ⟨bytes.toArray⟩ } =
      .ok () { idx := i + n1, bytes := ⟨bytes.toArray⟩ } :=
    checkCount_ok (by omega)
  obtain ⟨hbinders_ok, hbody_ok⟩ := hfuel_lam fuel' (by omega)
  rw [show i + n1 + n2 = i + (n1 + n2) by omega] at hbody_ok
  simp only [Ixon.getExprFuel, Ixon.getExprFromTag, bind, EStateM.bind, pure, EStateM.pure,
    hok1, hflag8, htval_ne0, Bool.false_eq_true, ↓reduceIte, hchk, hbinders_ok, hbody_ok]

/-- Arm 9: `All` (telescope). -/
private theorem deserializeExpr_arm9_all {bytes : List UInt8} {i n1 : Nat} {t : Ixon.TagN}
    {locals : Environment F Nat} {restPtr1 r : SourceValue F} {m24 h' : Heap F}
    (hok1 : Ixon.getTagN 4 { idx := i, bytes := ⟨bytes.toArray⟩ } =
      .ok t { idx := i + n1, bytes := ⟨bytes.toArray⟩ })
    (hflag9 : t.flag = 9)
    (hn1_pos : 0 < n1)
    (hdrop_lt1 : (bytes.drop (i + n1)).length < (bytes.drop i).length)
    (hrep1 : Aiur.Library.Bytes.RepByteStream byteStreamEnum m24 (bytes.drop (i + n1)) restPtr1)
    (hIH1 : ExprRefinesAtUpTo bytes ((bytes.drop (i + n1)).length + 1))
    (hsize : locals.find? (·.1 == "size") = some ("size", u64Value t.value.toNat))
    (hs : locals.find? (·.1 == "s") = some ("s", restPtr1))
    (d29 : EvalExpr W [] locals
      (.letValue (.bind "n") (.call "UInt64::to_field" (some []) [.var "size"])
        (.letValue .wildcard
          (.builtin (.assertEq { message := some "All with zero binders" })
            [.call "Fields::is_zero" (some []) [.var "n"], .literal 0])
          (.call "IxonDeserialize::get_all_telescope" (some []) [.var "s", .var "n"])))
      m24 r h') :
    ExprPost bytes i m24 h' r := by
  obtain ⟨hlt_sz, hsz_ne0, d30⟩ := evalExpr_let_u64_to_field_nonZero t.value.toNat_lt hsize d29
  have htval_ne0 : (t.value == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    intro h0
    exact hsz_ne0 (congrArg UInt64.toNat h0)
  obtain ⟨vs31, m32, args33, callee34⟩ := d30.call_inv
  obtain ⟨v35, vs36, m37, rfl, d38, args39⟩ := args33.cons_inv
  obtain ⟨l40, rfl⟩ := d38.var_inv
  simp only [List.find?_cons, show ("n" == "s") = false by decide, hs, Option.some.injEq,
    Prod.mk.injEq] at l40
  rcases l40 with ⟨_, rfl⟩
  obtain ⟨v41, vs42, m43, rfl, d44, args45⟩ := args39.cons_inv
  obtain ⟨l46, rfl⟩ := d44.var_inv
  simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at l46
  rcases l46 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args45.nil_inv
  rw [instanceName_plain_some] at callee34
  obtain ⟨ext1, binders, bodyExpr, nb, n2, resPtr, restPtr2,
      hn2_pos, hprog2, hne_all, hfuel_all, rfl, resRep, hrep2⟩ :=
    getAllTelescope_refines_at_of_ih t.value.toNat hlt_sz hIH1 hrep1 callee34
  rw [show i + n1 + n2 = i + (n1 + n2) by omega] at hprog2 hrep2
  refine ⟨ext1, binders.foldr (fun ty result => .all ty result) bodyExpr,
    n1 + n2, resPtr, restPtr2,
    by omega, by omega, fun fuel hfuel => ?_, rfl, resRep, hrep2⟩
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
  have hchk : Ixon.checkCount t.value 1 { idx := i + n1, bytes := ⟨bytes.toArray⟩ } =
      .ok () { idx := i + n1, bytes := ⟨bytes.toArray⟩ } :=
    checkCount_ok (by omega)
  obtain ⟨hbinders_ok, hbody_ok⟩ := hfuel_all fuel' (by omega)
  rw [show i + n1 + n2 = i + (n1 + n2) by omega] at hbody_ok
  simp only [Ixon.getExprFuel, Ixon.getExprFromTag, bind, EStateM.bind, pure, EStateM.pure,
    hok1, hflag9, htval_ne0, Bool.false_eq_true, ↓reduceIte, hchk, hbinders_ok, hbody_ok]

/-- Arm 10: `Let`. -/
private theorem deserializeExpr_arm10_let {bytes : List UInt8} {i n1 : Nat} {t : Ixon.TagN}
    {locals : Environment F Nat} {restPtr1 r : SourceValue F} {m24 h' : Heap F}
    (hok1 : Ixon.getTagN 4 { idx := i, bytes := ⟨bytes.toArray⟩ } =
      .ok t { idx := i + n1, bytes := ⟨bytes.toArray⟩ })
    (hflag10 : t.flag = 10)
    (hn1_pos : 0 < n1)
    (hdrop_lt1 : (bytes.drop (i + n1)).length < (bytes.drop i).length)
    (hrep1 : Aiur.Library.Bytes.RepByteStream byteStreamEnum m24 (bytes.drop (i + n1)) restPtr1)
    (hIH1 : ExprRefinesAtUpTo bytes ((bytes.drop (i + n1)).length + 1))
    (hsize : locals.find? (·.1 == "size") = some ("size", u64Value t.value.toNat))
    (hs : locals.find? (·.1 == "s") = some ("s", restPtr1))
    (d29 : EvalExpr W [] locals
      (.call "IxonDeserialize::get_expr_let" (some []) [.var "s", .var "size"])
      m24 r h') :
    ExprPost bytes i m24 h' r := by
  obtain ⟨vs31, m32, args33, callee34⟩ := d29.call_inv
  obtain ⟨v35, vs36, m37, rfl, d38, args39⟩ := args33.cons_inv
  obtain ⟨l40, rfl⟩ := d38.var_inv
  rw [hs, Option.some.injEq, Prod.mk.injEq] at l40; rcases l40 with ⟨_, rfl⟩
  obtain ⟨v41, vs42, m43, rfl, d44, args45⟩ := args39.cons_inv
  obtain ⟨l46, rfl⟩ := d44.var_inv
  rw [hsize, Option.some.injEq, Prod.mk.injEq] at l46; rcases l46 with ⟨_, rfl⟩
  obtain ⟨rfl, rfl⟩ := args45.nil_inv
  rw [instanceName_plain_some] at callee34
  obtain ⟨ext1, hsz_lt16, ty, val, bodyExpr, n2, resPtr, restPtr2,
      hn2_pos, hdrop_lt2, hfuel_let, rfl, resRep, hrep2⟩ :=
    getExprLet_refines_at_of_ih t.value hIH1 hrep1 callee34
  have hofHeader := (letMode_ofHeader?_of_lt16 hsz_lt16).1
  rw [show i + n1 + n2 = i + (n1 + n2) by omega] at hdrop_lt2 hrep2
  refine ⟨ext1, .letE (t.value.toNat % 2 == 1) (letModeOfCode (t.value.toNat / 2))
    ty val bodyExpr,
    n1 + n2, resPtr, restPtr2,
    by omega, by omega, fun fuel hfuel => ?_, rfl, resRep, hrep2⟩
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
  have hlet_ok := hfuel_let fuel' (by omega)
  rw [show i + n1 + n2 = i + (n1 + n2) by omega] at hlet_ok
  simp only [Ixon.getExprFuel, Ixon.getExprFromTag,
    bind, EStateM.bind, hok1, hflag10, hofHeader]
  simp only [bind, EStateM.bind] at hlet_ok
  exact hlet_ok

private theorem sourceFunction_prepare_of_same_params
    {enums : String → Option Aiur.EnumDecl}
    {f1 f2 : SourceFunction F} {args : List (SourceValue F)} {res}
    (h : SourceFunction.prepare enums f1 args = .ok res)
    (hp : f1.params = f2.params) :
    SourceFunction.prepare enums f2 args =
      .ok (f2.types, (f2.params.map Prod.fst).zip args, f2.body) := by
  simp only [SourceFunction.prepare, hp] at h ⊢
  split at h
  · rename_i hc; simp [hc]
  · cases h

/-- **Every terminating derivation of `IxonDeserialize::get_expr` at reader
offset `i`** refines `Ixon.getExprFuel fuel` for every `fuel > (bytes.drop i).length`,
extending the heap with a `RepExpr` pointer and advancing the stream by `n > 0`
bytes. -/
theorem deserializeExpr_refines_at {bytes : List UInt8} {i : Nat}
    {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop i) stream)
    (ev : EvalFn W "IxonDeserialize::get_expr" [stream] h r h') :
    Heap.Extends h h' ∧
    ∃ (e : Ixon.Expr) (n : Nat) (exprPtr restPtr : SourceValue F),
      0 < n ∧
      (bytes.drop (i + n)).length < (bytes.drop i).length ∧
      (∀ fuel, (bytes.drop i).length < fuel →
        Ixon.getExprFuel fuel { idx := i, bytes := ⟨bytes.toArray⟩ } =
          .ok e { idx := i + n, bytes := ⟨bytes.toArray⟩ }) ∧
      r = .tuple [exprPtr, restPtr] ∧
      RepExpr h' e exprPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop (i + n)) restPtr := by
  suffices H : ∀ m, ∀ {i : Nat} {stream r : SourceValue F} {h h' : Heap F},
      (bytes.drop i).length = m →
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop i) stream →
      EvalFn W "IxonDeserialize::get_expr" [stream] h r h' →
      ExprPost bytes i h h' r by
    exact H _ rfl rep ev
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i stream r h0 h' hm rep ev
  have body := ev.function_inv IxVM_A.IxonDeserialize.get_expr.lookup
    (by simp [IxVM_A.IxonDeserialize.get_expr, ControlLower.hasControl])
  simp only [IxVM_A.IxonDeserialize.get_expr] at body
  -- Unpack the inlined `get_tagn4` header prefix and reconstruct `EvalFn W "IxonDeserialize::get_tagn4"`
  obtain ⟨v_cell, m_c, bs_c, d_ld, mt_c, d_after_ld⟩ := body.letValue_inv
  obtain ⟨p_st, d_stvar, hld_st⟩ := d_ld.load_inv
  obtain ⟨l_st, hm_c⟩ := d_stvar.var_inv
  subst m_c
  simp at l_st; subst l_st
  obtain ⟨ys_c, hv_cell, hlen_c, ml_c⟩ := matchPattern_construct_inv mt_c
  rcases ys_c with _ | ⟨v_byte, _ | ⟨v_s0, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen_c
  simp only [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq, Option.some.injEq] at ml_c
  subst ml_c
  obtain ⟨v_bits, m_b, bs_b, d_bd, mt_b, d_after_bd⟩ := d_after_ld.letValue_inv
  obtain ⟨_, m_bd1, args_bd, callee_bd⟩ := d_bd.call_inv
  obtain ⟨_, _, m_bd0, rfl, d_bvar, args_bd1⟩ := args_bd.cons_inv
  obtain ⟨l_byte, hm_bd0⟩ := d_bvar.var_inv
  subst m_bd0
  simp only [List.cons_append, List.find?_cons, beq_self_eq_true, Option.some.injEq,
    Prod.mk.injEq] at l_byte
  rcases l_byte with ⟨_, rfl⟩
  obtain ⟨rfl, hm_bd1⟩ := args_bd1.nil_inv
  subst m_bd1
  obtain ⟨ys_b, hv_bits, hlen_b, ml_b⟩ := matchPattern_array_inv mt_b
  rcases ys_b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen_b
  simp only [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq, Option.some.injEq] at ml_b
  subst ml_b
  obtain ⟨v_flag, m_f, bs_f, d_fl, mt_f, d_after_fl⟩ := d_after_bd.letValue_inv
  obtain ⟨fl_a, fl_t3, _, d_fl2, d_flt3, op_fl3⟩ := d_fl.binary_inv
  obtain ⟨fl_b, fl_t2, _, d_fl1, d_flt2, op_fl2⟩ := d_fl2.binary_inv
  obtain ⟨fl_b4, fl_t1, _, d_flb4, d_flt1, op_fl1⟩ := d_fl1.binary_inv
  obtain ⟨l_b4, rfl⟩ := d_flb4.var_inv; simp at l_b4; subst l_b4
  obtain ⟨c2, v_b5, _, d_c2, d_b5, op_t1⟩ := d_flt1.binary_inv
  obtain ⟨rfl, rfl⟩ := d_c2.literal_inv
  obtain ⟨l_b5, rfl⟩ := d_b5.var_inv; simp at l_b5; subst l_b5
  obtain ⟨c4, v_b6, _, d_c4, d_b6, op_t2⟩ := d_flt2.binary_inv
  obtain ⟨rfl, rfl⟩ := d_c4.literal_inv
  obtain ⟨l_b6, rfl⟩ := d_b6.var_inv; simp at l_b6; subst l_b6
  obtain ⟨c8, v_b7, _, d_c8, d_b7, op_t3⟩ := d_flt3.binary_inv
  obtain ⟨rfl, rfl⟩ := d_c8.literal_inv
  obtain ⟨l_b7, rfl⟩ := d_b7.var_inv; simp at l_b7; subst l_b7
  rw [matchPattern_bind] at mt_f
  simp only [Except.ok.injEq, Option.some.injEq] at mt_f; subst mt_f
  obtain ⟨v_low, m_l, bs_l, d_lo, mt_l, d_after_lo⟩ := d_after_fl.letValue_inv
  obtain ⟨lo_a, lo_t2, _, d_lo1, d_lot2, op_lo2⟩ := d_lo.binary_inv
  obtain ⟨lo_b0, lo_t1, _, d_lob0, d_lot1, op_lo1⟩ := d_lo1.binary_inv
  obtain ⟨l_b0, rfl⟩ := d_lob0.var_inv; simp at l_b0; subst l_b0
  obtain ⟨c2', v_b1, _, d_c2', d_b1, op_lt1⟩ := d_lot1.binary_inv
  obtain ⟨rfl, rfl⟩ := d_c2'.literal_inv
  obtain ⟨l_b1, rfl⟩ := d_b1.var_inv; simp at l_b1; subst l_b1
  obtain ⟨c4', v_b2, _, d_c4', d_b2, op_lt2⟩ := d_lot2.binary_inv
  obtain ⟨rfl, rfl⟩ := d_c4'.literal_inv
  obtain ⟨l_b2, rfl⟩ := d_b2.var_inv; simp at l_b2; subst l_b2
  rw [matchPattern_bind] at mt_l
  simp only [Except.ok.injEq, Option.some.injEq] at mt_l; subst mt_l
  obtain ⟨v_sz_s, m_s, bs_s, d_szs, mt_s, d_match⟩ := d_after_lo.letValue_inv
  obtain ⟨ys_s, hv_szs, hlen_s, ml_s⟩ := matchPattern_tuple_inv mt_s
  rcases ys_s with _ | ⟨v_size, _ | ⟨v_rest, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen_s
  simp only [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq, Option.some.injEq] at ml_s
  subst ml_s
  subst hv_szs
  have htag4 : EvalFn W "IxonDeserialize::get_tagn4" [stream] h0
      (.tuple [.tuple [v_flag, v_size], v_rest]) m_s := by
    refine EvalFn.intro (types := []) (locals := [("stream", stream)])
      (expr := IxVM_A.IxonDeserialize.get_tagn4.body) ?_ ?_
    · have hpe : ∃ res, W.prepare "IxonDeserialize::get_expr" [stream] = .ok res := by
        cases ev with | intro hp _ | returned hp _ => exact ⟨_, hp⟩
      obtain ⟨_, hpe⟩ := hpe
      have hlk1 := IxVM_A.IxonDeserialize.get_expr.lookup
      have hlk2 := IxVM_A.IxonDeserialize.get_tagn4.lookup
      change IxVM_A.source.program.sourceFunction? "IxonDeserialize::get_expr" = _ at hlk1
      change IxVM_A.source.program.sourceFunction? "IxonDeserialize::get_tagn4" = _ at hlk2
      dsimp only [W, Source.world, sourceWorld] at hpe ⊢
      rw [hlk1] at hpe
      rw [hlk2]
      dsimp only at hpe ⊢
      exact sourceFunction_prepare_of_same_params hpe rfl
    · simp only [IxVM_A.IxonDeserialize.get_tagn4]
      refine EvalExpr.letValue (bindings := [("byte", v_byte), ("s", v_s0)])
        (EvalExpr.load (EvalExpr.var (by simp)) hld_st)
        (by rw [hv_cell, matchPattern_construct]; simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure]) ?_
      refine EvalExpr.letValue
        (bindings := [("b0", b0), ("b1", b1), ("b2", b2), ("b3", b3), ("b4", b4), ("b5", b5), ("b6", b6), ("b7", b7)])
        (EvalExpr.call (.cons (EvalExpr.var (by simp)) .nil) callee_bd)
        (by rw [hv_bits, matchPattern_array]; simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure]) ?_
      refine EvalExpr.letValue (bindings := [("flag", v_flag)])
        (EvalExpr.binary
          (EvalExpr.binary
            (EvalExpr.binary (EvalExpr.var (by simp))
              (EvalExpr.binary .literal (EvalExpr.var (by simp)) op_t1) op_fl1)
            (EvalExpr.binary .literal (EvalExpr.var (by simp)) op_t2) op_fl2)
          (EvalExpr.binary .literal (EvalExpr.var (by simp)) op_t3) op_fl3)
        (by simp [matchPattern_bind]) ?_
      refine EvalExpr.letValue (bindings := [("low", v_low)])
        (EvalExpr.binary
          (EvalExpr.binary (EvalExpr.var (by simp))
            (EvalExpr.binary .literal (EvalExpr.var (by simp)) op_lt1) op_lo1)
          (EvalExpr.binary .literal (EvalExpr.var (by simp)) op_lt2) op_lo2)
        (by simp [matchPattern_bind]) ?_
      obtain ⟨v_b3, m_b3, bs_b3, body_b3, d_b3, sel_b3, d_arm_b3⟩ := d_szs.matchValue_inv
      obtain ⟨l_b3, rfl⟩ := d_b3.var_inv; simp at l_b3; subst l_b3
      rcases selectArm_literal_inv sel_b3 with ⟨hc0, rfl, rfl⟩ | ⟨hne0, sel_b3'⟩
      · -- Arm `b3 = 0`
        obtain ⟨vs_a0, args_a0, hv_a0⟩ := d_arm_b3.tuple_inv
        obtain ⟨v_arr, vs_a1, m_a1, rfl, d_arr, args_a1⟩ := args_a0.cons_inv
        obtain ⟨v_s0', vs_a2, m_a2, rfl, d_s0', args_a2⟩ := args_a1.cons_inv
        obtain ⟨l_s0', rfl⟩ := d_s0'.var_inv; simp at l_s0'; subst l_s0'
        obtain ⟨rfl, rfl⟩ := args_a2.nil_inv
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv_a0
        rcases hv_a0 with ⟨rfl, rfl⟩
        obtain ⟨vs_el, args_el, rfl⟩ := d_arr.array_inv
        obtain ⟨e0, es1, m1, rfl, de0, aes1⟩ := args_el.cons_inv
        obtain ⟨_, _, a_ff, callee_ff⟩ := de0.call_inv
        obtain ⟨_, _, _, rfl, d_low, a_ff1⟩ := a_ff.cons_inv
        obtain ⟨l_low, rfl⟩ := d_low.var_inv; simp at l_low; subst l_low
        obtain ⟨rfl, rfl⟩ := a_ff1.nil_inv
        obtain ⟨e1, es2, m2, rfl, de1, aes2⟩ := aes1.cons_inv
        obtain ⟨e2, es3, m3, rfl, de2, aes3⟩ := aes2.cons_inv
        obtain ⟨e3, es4, m4, rfl, de3, aes4⟩ := aes3.cons_inv
        obtain ⟨e4, es5, m5, rfl, de4, aes5⟩ := aes4.cons_inv
        obtain ⟨e5, es6, m6, rfl, de5, aes6⟩ := aes5.cons_inv
        obtain ⟨e6, es7, m7, rfl, de6, aes7⟩ := aes6.cons_inv
        obtain ⟨e7, es8, m8, rfl, de7, aes8⟩ := aes7.cons_inv
        obtain ⟨rfl, rfl⟩ := aes8.nil_inv
        have de_glob : ∀ {locals₀ locals' : Environment F Nat} {h1 h2 : Heap F} {v : SourceValue F},
            EvalExpr W [] locals₀ (.global "UInt8::BYTE_0" (some .field)) h1 v h2 →
            EvalExpr W [] locals' (.global "UInt8::BYTE_0" (some .field)) h1 v h2 := by
          intro _ _ _ _ _ hg; cases hg with | global h1 h2 h3 => exact .global h1 h2 h3
        refine EvalExpr.matchValue (bindings := []) (EvalExpr.var (value := b3) (by simp))
          (by simp [SourceSemantics.selectArm, hc0, matchPattern_literal, bind, Except.bind, pure, Except.pure]; rfl) ?_
        exact EvalExpr.tuple (.cons
          (EvalExpr.tuple (.cons (EvalExpr.var (by simp))
            (.cons (EvalExpr.array
              (.cons (EvalExpr.call (.cons (EvalExpr.var (by simp)) .nil) callee_ff)
              (.cons (de_glob de1) (.cons (de_glob de2) (.cons (de_glob de3)
              (.cons (de_glob de4) (.cons (de_glob de5) (.cons (de_glob de6)
              (.cons (de_glob de7) .nil))))))))) .nil)))
          (.cons (EvalExpr.var (by simp)) .nil))
      · rcases selectArm_literal_inv sel_b3' with ⟨hc1, rfl, rfl⟩ | ⟨_, sel_b3''⟩
        · -- Arm `b3 = 1`
          obtain ⟨_, _, a_tl, callee_tl⟩ := d_arm_b3.call_inv
          obtain ⟨_, _, _, rfl, d_tl1, a_tl1⟩ := a_tl.cons_inv
          obtain ⟨l_tl1, rfl⟩ := d_tl1.var_inv; simp at l_tl1; subst l_tl1
          obtain ⟨_, _, _, rfl, d_tl2, a_tl2⟩ := a_tl1.cons_inv
          obtain ⟨rfl, rfl⟩ := d_tl2.literal_inv
          obtain ⟨_, _, _, rfl, d_tl3, a_tl3⟩ := a_tl2.cons_inv
          obtain ⟨l_tl3, rfl⟩ := d_tl3.var_inv; simp at l_tl3; subst l_tl3
          obtain ⟨rfl, rfl⟩ := a_tl3.nil_inv
          refine EvalExpr.matchValue (bindings := []) (EvalExpr.var (value := b3) (by simp))
            (by simp [SourceSemantics.selectArm, hc1, matchPattern_literal, bind, Except.bind, pure, Except.pure]; rfl) ?_
          refine EvalExpr.letValue (bindings := [("value", v_size), ("rest", v_rest)])
            (EvalExpr.call (.cons (EvalExpr.var (by simp)) (.cons .literal (.cons (EvalExpr.var (by simp)) .nil))) callee_tl)
            (by simp [matchPattern_tuple, matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure]) ?_
          exact EvalExpr.tuple (.cons
            (EvalExpr.tuple (.cons (EvalExpr.var (by simp)) (.cons (EvalExpr.var (by simp)) .nil)))
            (.cons (EvalExpr.var (by simp)) .nil))
        · simp only [SourceSemantics.selectArm] at sel_b3''; cases sel_b3''
  obtain ⟨rfl, t, n1, restPtr1, hok_drop, hrep1, htag_eq⟩ := getTagN4_refines rep htag4
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htag_eq
  rcases htag_eq with ⟨⟨rfl, rfl⟩, rfl⟩
  have hok1 : Ixon.getTagN 4 { idx := i, bytes := ⟨bytes.toArray⟩ } =
      .ok t { idx := i + n1, bytes := ⟨bytes.toArray⟩ } := getTagN_drop hok_drop
  obtain ⟨hn1_pos, _⟩ := getTagN_pos hok_drop
  have hdrop_lt1 : (bytes.drop (i + n1)).length < (bytes.drop i).length := by
    rw [← List.drop_drop]
    exact drop_length_lt_of_getTagN hok_drop
  rw [List.drop_drop] at hrep1
  have hIH1 : ExprRefinesAtUpTo bytes ((bytes.drop (i + n1)).length + 1) :=
    fun hlt rep' ev' => ih _ (by omega) rfl rep' ev'
  obtain ⟨v23, m24, bs25, body26, d27, sel28, d29⟩ := d_match.matchValue_inv
  obtain ⟨l30, rfl⟩ := d27.var_inv
  simp only [List.cons_append, List.find?_cons, show ("size" == "flag") = false by decide] at l30
  simp at l30; subst l30
  clear hok_drop rep hm ih
  rcases selectArm_literal_inv sel28 with ⟨hc0, rfl, rfl⟩ | ⟨hneq0, sel1⟩
  · -- Arm 0: Srt
    have hflag0 : t.flag = 0 :=
      UInt8.ext ((natCast_eq_zero_iff t.flag.toNat_lt).mp (Value.field.inj hc0))
    clear hc0 hIH1
    exact deserializeExpr_arm_unary hok1 hn1_pos hdrop_lt1 hrep1 (by simp) (by simp)
      (fun _ _ hc => .sort hc)
      (fun _ => by simp only [Ixon.getExprFromTag, hflag0, pure, EStateM.pure]) d29
  · clear hneq0
    rcases selectArm_literal_inv sel1 with ⟨hc1, rfl, rfl⟩ | ⟨hneq1, sel2⟩
    · -- Arm 1: Var
      have hflag1 : t.flag = 1 :=
        UInt8.ext ((natCast_eq_one_iff t.flag.toNat_lt).mp (Value.field.inj hc1))
      clear hc1 hIH1
      exact deserializeExpr_arm_unary hok1 hn1_pos hdrop_lt1 hrep1 (by simp) (by simp)
        (fun _ _ hc => .var hc)
        (fun _ => by simp only [Ixon.getExprFromTag, hflag1, pure, EStateM.pure]) d29
    · clear hneq1
      rcases selectArm_literal_inv sel2 with ⟨hc2, rfl, rfl⟩ | ⟨hneq2, sel3⟩
      · -- Arm 2: Ref
        have hflag2 : t.flag = 2 :=
          UInt8.ext ((natCast_eq_ofNat_iff (n := 2) t.flag.toNat_lt (by decide)).mp (Value.field.inj hc2))
        clear hc2 hIH1
        exact deserializeExpr_arm2_ref hok1 hflag2 hn1_pos hdrop_lt1 hrep1 (by simp) (by simp) d29
      · clear hneq2
        rcases selectArm_literal_inv sel3 with ⟨hc3, rfl, rfl⟩ | ⟨hneq3, sel4⟩
        · -- Arm 3: Rec
          have hflag3 : t.flag = 3 :=
            UInt8.ext ((natCast_eq_ofNat_iff (n := 3) t.flag.toNat_lt (by decide)).mp (Value.field.inj hc3))
          clear hc3 hIH1
          exact deserializeExpr_arm3_rec hok1 hflag3 hn1_pos hdrop_lt1 hrep1 (by simp) (by simp) d29
        · clear hneq3
          rcases selectArm_literal_inv sel4 with ⟨hc4, rfl, rfl⟩ | ⟨hneq4, sel5⟩
          · -- Arm 4: Prj
            have hflag4 : t.flag = 4 :=
              UInt8.ext ((natCast_eq_ofNat_iff (n := 4) t.flag.toNat_lt (by decide)).mp (Value.field.inj hc4))
            clear hc4
            exact deserializeExpr_arm4_prj hok1 hflag4 hn1_pos hdrop_lt1 hrep1 hIH1 (by simp) (by simp) d29
          · clear hneq4
            rcases selectArm_literal_inv sel5 with ⟨hc5, rfl, rfl⟩ | ⟨hneq5, sel6⟩
            · -- Arm 5: Str
              have hflag5 : t.flag = 5 :=
                UInt8.ext ((natCast_eq_ofNat_iff (n := 5) t.flag.toNat_lt (by decide)).mp (Value.field.inj hc5))
              clear hc5 hIH1
              exact deserializeExpr_arm_unary hok1 hn1_pos hdrop_lt1 hrep1 (by simp) (by simp)
                (fun _ _ hc => .str hc)
                (fun _ => by simp only [Ixon.getExprFromTag, hflag5, pure, EStateM.pure]) d29
            · clear hneq5
              rcases selectArm_literal_inv sel6 with ⟨hc6, rfl, rfl⟩ | ⟨hneq6, sel7⟩
              · -- Arm 6: Nat
                have hflag6 : t.flag = 6 :=
                  UInt8.ext ((natCast_eq_ofNat_iff (n := 6) t.flag.toNat_lt (by decide)).mp (Value.field.inj hc6))
                clear hc6 hIH1
                exact deserializeExpr_arm_unary hok1 hn1_pos hdrop_lt1 hrep1 (by simp) (by simp)
                  (fun _ _ hc => .nat hc)
                  (fun _ => by simp only [Ixon.getExprFromTag, hflag6, pure, EStateM.pure]) d29
              · clear hneq6
                rcases selectArm_literal_inv sel7 with ⟨hc7, rfl, rfl⟩ | ⟨hneq7, sel8⟩
                · -- Arm 7: App (telescope)
                  have hflag7 : t.flag = 7 :=
                    UInt8.ext ((natCast_eq_ofNat_iff (n := 7) t.flag.toNat_lt (by decide)).mp (Value.field.inj hc7))
                  clear hc7
                  exact deserializeExpr_arm7_app hok1 hflag7 hn1_pos hdrop_lt1 hrep1 hIH1 (by simp) (by simp) d29
                · clear hneq7
                  rcases selectArm_literal_inv sel8 with ⟨hc8, rfl, rfl⟩ | ⟨hneq8, sel9⟩
                  · -- Arm 8: Lam (telescope)
                    have hflag8 : t.flag = 8 :=
                      UInt8.ext ((natCast_eq_ofNat_iff (n := 8) t.flag.toNat_lt (by decide)).mp (Value.field.inj hc8))
                    clear hc8
                    exact deserializeExpr_arm8_lam hok1 hflag8 hn1_pos hdrop_lt1 hrep1 hIH1 (by simp) (by simp) d29
                  · clear hneq8
                    rcases selectArm_literal_inv sel9 with ⟨hc9, rfl, rfl⟩ | ⟨hneq9, sel10⟩
                    · -- Arm 9: All (telescope)
                      have hflag9 : t.flag = 9 :=
                        UInt8.ext ((natCast_eq_ofNat_iff (n := 9) t.flag.toNat_lt (by decide)).mp (Value.field.inj hc9))
                      clear hc9
                      exact deserializeExpr_arm9_all hok1 hflag9 hn1_pos hdrop_lt1 hrep1 hIH1 (by simp) (by simp) d29
                    · clear hneq9
                      rcases selectArm_literal_inv sel10 with ⟨hc10, rfl, rfl⟩ | ⟨hneq10, sel11⟩
                      · -- Arm 10: Let
                        have hflag10 : t.flag = 10 :=
                          UInt8.ext ((natCast_eq_ofNat_iff (n := 10) t.flag.toNat_lt (by decide)).mp (Value.field.inj hc10))
                        clear hc10
                        exact deserializeExpr_arm10_let hok1 hflag10 hn1_pos hdrop_lt1 hrep1 hIH1 (by simp) (by simp) d29
                      · clear hneq10
                        rcases selectArm_literal_inv sel11 with ⟨hc11, rfl, rfl⟩ | ⟨_, sel12⟩
                        · -- Arm 11: Share
                          have hflag11 : t.flag = 11 :=
                            UInt8.ext ((natCast_eq_ofNat_iff (n := 11) t.flag.toNat_lt (by decide)).mp (Value.field.inj hc11))
                          clear hc11 hIH1
                          exact deserializeExpr_arm_unary hok1 hn1_pos hdrop_lt1 hrep1 (by simp) (by simp)
                            (fun _ _ hc => .share hc)
                            (fun _ => by simp only [Ixon.getExprFromTag, hflag11, pure, EStateM.pure]) d29
                        · simp only [SourceSemantics.selectArm] at sel12; cases sel12

/-- **Every terminating derivation of `IxonDeserialize::get_expr` at reader
offset `i`** refines `Ixon.getExpr` at `i`, producing a `RepExpr` pointer and
the advanced stream pointer. -/
theorem getExpr_refines_at {bytes : List UInt8} {i : Nat}
    {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop i) stream)
    (ev : EvalFn W "IxonDeserialize::get_expr" [stream] h r h') :
    Heap.Extends h h' ∧
    ∃ (e : Ixon.Expr) (n : Nat) (exprPtr restPtr : SourceValue F),
      0 < n ∧
      (bytes.drop (i + n)).length < (bytes.drop i).length ∧
      Ixon.getExpr { idx := i, bytes := ⟨bytes.toArray⟩ } =
        .ok e { idx := i + n, bytes := ⟨bytes.toArray⟩ } ∧
      r = .tuple [exprPtr, restPtr] ∧
      RepExpr h' e exprPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop (i + n)) restPtr := by
  obtain ⟨ext, e, n, exprPtr, restPtr, hn, hdrop_lt, hfuel, hr, eRep, restRep⟩ :=
    deserializeExpr_refines_at rep ev
  have hok : Ixon.getExpr { idx := i, bytes := ⟨bytes.toArray⟩ } =
      .ok e { idx := i + n, bytes := ⟨bytes.toArray⟩ } := by
    unfold Ixon.getExpr
    change Ixon.getExprFuel ((ByteArray.mk bytes.toArray).size - i + 1)
      { idx := i, bytes := ⟨bytes.toArray⟩ } = _
    exact hfuel _ (by simp [ByteArray.size])
  exact ⟨ext, e, n, exprPtr, restPtr, hn, hdrop_lt, hok, hr, eRep, restRep⟩

/-- **Every terminating derivation of `IxonDeserialize::get_expr` from the
start of `bytes`** refines `Ixon.getExpr (start bytes)`, producing a `RepExpr`
pointer and a stream pointer to the remaining bytes. -/
theorem deserializeExpr_refines {bytes : List UInt8}
    {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes stream)
    (ev : EvalFn W "IxonDeserialize::get_expr" [stream] h r h') :
    Heap.Extends h h' ∧
    ∃ (e : Ixon.Expr) (n : Nat) (exprPtr restPtr : SourceValue F),
      0 < n ∧
      Ixon.getExpr (start bytes) =
        .ok e { idx := n, bytes := ⟨bytes.toArray⟩ } ∧
      r = .tuple [exprPtr, restPtr] ∧
      RepExpr h' e exprPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop n) restPtr := by
  obtain ⟨ext, e, n, exprPtr, restPtr, hn, _, hok, hr, eRep, restRep⟩ :=
    getExpr_refines_at (i := 0) (by simpa using rep) ev
  exact ⟨ext, e, n, exprPtr, restPtr, hn, by simpa [start] using hok, hr, eRep,
    by simpa using restRep⟩

/-- Alias of `deserializeExpr_refines` matching the Aiur function name
`IxonDeserialize::get_expr`. -/
theorem getExpr_refines {bytes : List UInt8}
    {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes stream)
    (ev : EvalFn W "IxonDeserialize::get_expr" [stream] h r h') :
    Heap.Extends h h' ∧
    ∃ (e : Ixon.Expr) (n : Nat) (exprPtr restPtr : SourceValue F),
      0 < n ∧
      Ixon.getExpr (start bytes) =
        .ok e { idx := n, bytes := ⟨bytes.toArray⟩ } ∧
      r = .tuple [exprPtr, restPtr] ∧
      RepExpr h' e exprPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop n) restPtr :=
  deserializeExpr_refines rep ev

/-- Top-level refinement for `IxonDeserialize::get_app_telescope` at offset `i`. -/
theorem getAppTelescope_refines_at (count : Nat) (hpos : 0 < count)
    (hcount : count < 72057594037927936)
    {bytes : List UInt8} {i : Nat} {acc : Ixon.Expr}
    {accPtr stream r : SourceValue F} {h h' : Heap F}
    (hacc : RepExpr h acc accPtr)
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop i) stream)
    (ev : EvalFn W "IxonDeserialize::get_app_telescope" [accPtr, stream, .field (count : F)] h r h') :
    Heap.Extends h h' ∧
    ∃ (res : Ixon.Expr) (n : Nat) (resPtr restPtr : SourceValue F),
      (bytes.drop (i + n)).length + count ≤ (bytes.drop i).length ∧
      (∀ fuel, (bytes.drop i).length < fuel →
        Ixon.getExprAppArgs (Ixon.getExprFuel fuel) count acc
          { idx := i, bytes := ⟨bytes.toArray⟩ } =
          .ok res { idx := i + n, bytes := ⟨bytes.toArray⟩ }) ∧
      r = .tuple [resPtr, restPtr] ∧
      RepExpr h' res resPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop (i + n)) restPtr :=
  getAppTelescope_refines_at_of_ih count hpos hcount
    (fun _ rep' ev' => deserializeExpr_refines_at rep' ev') hacc rep ev

/-- Top-level refinement for `IxonDeserialize::get_lam_telescope` at offset `i`. -/
theorem getLamTelescope_refines_at (count : Nat) (hcount : count < 72057594037927936)
    {bytes : List UInt8} {i : Nat} {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop i) stream)
    (ev : EvalFn W "IxonDeserialize::get_lam_telescope" [stream, .field (count : F)] h r h') :
    Heap.Extends h h' ∧
    ∃ (binders : List Ixon.Expr) (body : Ixon.Expr)
      (nb n : Nat) (resPtr restPtr : SourceValue F),
      0 < n ∧
      (bytes.drop (i + n)).length + (count + 1) ≤ (bytes.drop i).length ∧
      (∀ ty b, body ≠ .lam ty b) ∧
      (∀ fuel, (bytes.drop i).length < fuel →
        Ixon.getExprLamBinders (Ixon.getExprFuel fuel) count
          { idx := i, bytes := ⟨bytes.toArray⟩ } =
          .ok binders { idx := i + nb, bytes := ⟨bytes.toArray⟩ } ∧
        Ixon.getExprFuel fuel { idx := i + nb, bytes := ⟨bytes.toArray⟩ } =
          .ok body { idx := i + n, bytes := ⟨bytes.toArray⟩ }) ∧
      r = .tuple [resPtr, restPtr] ∧
      RepExpr h' (binders.foldr (fun ty result => .lam ty result) body) resPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop (i + n)) restPtr :=
  getLamTelescope_refines_at_of_ih count hcount
    (fun _ rep' ev' => deserializeExpr_refines_at rep' ev') rep ev

/-- Top-level refinement for `IxonDeserialize::get_all_telescope` at offset `i`. -/
theorem getAllTelescope_refines_at (count : Nat) (hcount : count < 72057594037927936)
    {bytes : List UInt8} {i : Nat} {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop i) stream)
    (ev : EvalFn W "IxonDeserialize::get_all_telescope" [stream, .field (count : F)] h r h') :
    Heap.Extends h h' ∧
    ∃ (binders : List Ixon.Expr) (body : Ixon.Expr)
      (nb n : Nat) (resPtr restPtr : SourceValue F),
      0 < n ∧
      (bytes.drop (i + n)).length + (count + 1) ≤ (bytes.drop i).length ∧
      (∀ ty b, body ≠ .all ty b) ∧
      (∀ fuel, (bytes.drop i).length < fuel →
        Ixon.getExprAllBinders (Ixon.getExprFuel fuel) count
          { idx := i, bytes := ⟨bytes.toArray⟩ } =
          .ok binders { idx := i + nb, bytes := ⟨bytes.toArray⟩ } ∧
        Ixon.getExprFuel fuel { idx := i + nb, bytes := ⟨bytes.toArray⟩ } =
          .ok body { idx := i + n, bytes := ⟨bytes.toArray⟩ }) ∧
      r = .tuple [resPtr, restPtr] ∧
      RepExpr h' (binders.foldr (fun ty result => .all ty result) body) resPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop (i + n)) restPtr :=
  getAllTelescope_refines_at_of_ih count hcount
    (fun _ rep' ev' => deserializeExpr_refines_at rep' ev') rep ev

/-- Top-level refinement for `IxonDeserialize::get_expr_let` at offset `i`. -/
theorem getExprLet_refines_at (sz : UInt64)
    {bytes : List UInt8} {i : Nat} {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop i) stream)
    (ev : EvalFn W "IxonDeserialize::get_expr_let" [stream, u64Value sz.toNat] h r h') :
    Heap.Extends h h' ∧
    sz.toNat < 16 ∧
    ∃ (ty val body : Ixon.Expr) (n : Nat) (resPtr restPtr : SourceValue F),
      0 < n ∧
      (bytes.drop (i + n)).length < (bytes.drop i).length ∧
      (∀ fuel, (bytes.drop i).length < fuel →
        (do
          let ty ← Ixon.getExprFuel fuel
          let val ← Ixon.getExprFuel fuel
          let body ← Ixon.getExprFuel fuel
          return Ixon.Expr.letE (sz.toNat % 2 == 1) (letModeOfCode (sz.toNat / 2)) ty val body :
            Ixon.GetM Ixon.Expr)
          { idx := i, bytes := ⟨bytes.toArray⟩ } =
          .ok (.letE (sz.toNat % 2 == 1) (letModeOfCode (sz.toNat / 2)) ty val body)
            { idx := i + n, bytes := ⟨bytes.toArray⟩ }) ∧
      r = .tuple [resPtr, restPtr] ∧
      RepExpr h' (.letE (sz.toNat % 2 == 1) (letModeOfCode (sz.toNat / 2)) ty val body) resPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop (i + n)) restPtr :=
  getExprLet_refines_at_of_ih sz
    (fun _ rep' ev' => deserializeExpr_refines_at rep' ev') rep ev

/-- Read `count` expressions in wire order using `Ixon.getExpr`. -/
def getExprChildren : Nat → Ixon.GetM (List Ixon.Expr)
  | 0 => pure []
  | count + 1 => do
    let head ← Ixon.getExpr
    let tail ← getExprChildren count
    return head :: tail

/-- **Every terminating derivation of `IxonDeserialize::get_expr_list` at
reader offset `i`** refines `getExprChildren count` at `i`, allocating a
`RepShareVec` (`RepList exprListEnum RepExpr`) of the decoded expressions and
advancing the stream pointer by the consumed bytes. -/
theorem getExprList_refines_at (count : Nat) (hcount : count < 18446744073709551616)
    {bytes : List UInt8} {i : Nat} {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop i) stream)
    (ev : EvalFn W "IxonDeserialize::get_expr_list" [stream, u64Value count] h r h') :
    Heap.Extends h h' ∧
    ∃ (exprs : List Ixon.Expr) (n : Nat) (listPtr restPtr : SourceValue F),
      getExprChildren count { idx := i, bytes := ⟨bytes.toArray⟩ } =
        .ok exprs { idx := i + n, bytes := ⟨bytes.toArray⟩ } ∧
      exprs.length = count ∧
      r = .tuple [listPtr, restPtr] ∧
      RepShareVec h' exprs listPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop (i + n)) restPtr := by
  induction count generalizing i stream r h h' with
  | zero =>
    have body := ev.function_inv IxVM_A.IxonDeserialize.get_expr_list.lookup
      (by simp [IxVM_A.IxonDeserialize.get_expr_list, ControlLower.hasControl])
    simp only [IxVM_A.IxonDeserialize.get_expr_list] at body
    obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := body.letValue_inv
    obtain ⟨vs6, m7, args8, callee9⟩ := d3.call_inv
    obtain ⟨v10, vs11, m12, rfl, d13, args14⟩ := args8.cons_inv
    obtain ⟨l15, rfl⟩ := d13.var_inv; simp at l15; subst l15
    obtain ⟨rfl, rfl⟩ := args14.nil_inv
    rw [instanceName_plain_some] at callee9
    obtain ⟨hiz, rfl⟩ := u64IsZero_refines hcount callee9
    simp only [↓reduceIte] at hiz; subst hiz
    rw [matchPattern_bind] at mt4
    simp only [Except.ok.injEq, Option.some.injEq] at mt4; subst mt4
    obtain ⟨v18, m19, bs20, body21, d22, sel23, d24⟩ := d5.matchValue_inv
    obtain ⟨l25, rfl⟩ := d22.var_inv; simp at l25; subst l25
    rcases selectArm_literal_inv sel23 with ⟨_, rfl, rfl⟩ | ⟨hc26, _⟩
    · obtain ⟨vs28, args29, rfl⟩ := d24.tuple_inv
      obtain ⟨v30, vs31, m32, rfl, d33, args34⟩ := args29.cons_inv
      obtain ⟨v35, m36, d37, rfl, rfl⟩ := d33.store_inv
      obtain ⟨vs38, args39, rfl⟩ := d37.construct_inv
      obtain ⟨rfl, rfl⟩ := args39.nil_inv
      obtain ⟨v40, vs41, m42, rfl, d43, args44⟩ := args34.cons_inv
      obtain ⟨l45, rfl⟩ := d43.var_inv; simp at l45; subst l45
      obtain ⟨rfl, rfl⟩ := args44.nil_inv
      rw [value_type_construct]
      have ext := Aiur.Library.List.allocNil_extends exprListEnum m36
      refine ⟨ext, [], 0, (Aiur.Library.List.allocNil exprListEnum m36).1, stream,
        by simp [getExprChildren, pure, EStateM.pure], rfl, rfl,
        Aiur.Library.List.allocNil_rep exprListEnum RepExpr m36,
        Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum ext rep⟩
    · exact (hc26 rfl).elim
  | succ count ih =>
    have body := ev.function_inv IxVM_A.IxonDeserialize.get_expr_list.lookup
      (by simp [IxVM_A.IxonDeserialize.get_expr_list, ControlLower.hasControl])
    simp only [IxVM_A.IxonDeserialize.get_expr_list] at body
    obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := body.letValue_inv
    obtain ⟨vs6, m7, args8, callee9⟩ := d3.call_inv
    obtain ⟨v10, vs11, m12, rfl, d13, args14⟩ := args8.cons_inv
    obtain ⟨l15, rfl⟩ := d13.var_inv; simp at l15; subst l15
    obtain ⟨rfl, rfl⟩ := args14.nil_inv
    rw [instanceName_plain_some] at callee9
    obtain ⟨hiz, rfl⟩ := u64IsZero_refines hcount callee9
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hiz; subst hiz
    rw [matchPattern_bind] at mt4
    simp only [Except.ok.injEq, Option.some.injEq] at mt4; subst mt4
    obtain ⟨v18, m19, bs20, body21, d22, sel23, d24⟩ := d5.matchValue_inv
    obtain ⟨l25, rfl⟩ := d22.var_inv; simp at l25; subst l25
    rcases selectArm_literal_inv sel23 with ⟨hc26, _, _⟩ | ⟨_, sel27⟩
    · simp at hc26
    · rcases selectArm_literal_inv sel27 with ⟨_, rfl, rfl⟩ | ⟨hc28, _⟩
      · obtain ⟨v30, m31, bs32, d33, mt34, d35⟩ := d24.letValue_inv
        obtain ⟨vs36, m37, args38, callee39⟩ := d33.call_inv
        obtain ⟨v40, vs41, m42, rfl, d43, args44⟩ := args38.cons_inv
        obtain ⟨l45, rfl⟩ := d43.var_inv; simp at l45; subst l45
        obtain ⟨rfl, rfl⟩ := args44.nil_inv
        rw [instanceName_plain_some] at callee39
        obtain ⟨ext1, e, n1, ePtr, restPtr1, _, _, hok1, rfl, eRep, hrep1⟩ :=
          getExpr_refines_at rep callee39
        obtain rfl := matchPattern_tuple2_bind rfl mt34
        obtain ⟨v54, m55, bs56, d57, mt58, d59⟩ := d35.letValue_inv
        obtain ⟨vs60, m61, args62, callee63⟩ := d57.call_inv
        obtain ⟨v64, vs65, m66, rfl, d67, args68⟩ := args62.cons_inv
        obtain ⟨l69, rfl⟩ := d67.var_inv; simp at l69; subst l69
        obtain ⟨v70, vs71, m72, rfl, d73, args74⟩ := args68.cons_inv
        obtain ⟨vs75, m76, args77, callee78⟩ := d73.call_inv
        obtain ⟨v79, vs80, m81, rfl, d82, args83⟩ := args77.cons_inv
        obtain ⟨l84, rfl⟩ := d82.var_inv; simp at l84; subst l84
        obtain ⟨rfl, rfl⟩ := args83.nil_inv
        rw [instanceName_plain_some] at callee78
        obtain ⟨hsp, rfl⟩ := u64SaturatingPred_refines hcount callee78
        simp only [Nat.add_sub_cancel] at hsp; subst hsp
        obtain ⟨rfl, rfl⟩ := args74.nil_inv
        rw [instanceName_plain_some] at callee63
        obtain ⟨ext2, tailExprs, n2, tailListPtr, restPtr2, hok2, hlen2, rfl, tailListRep, hrep2⟩ :=
          ih (by omega) hrep1 callee63
        obtain rfl := matchPattern_tuple2_bind rfl mt58
        obtain ⟨vs95, args96, rfl⟩ := d59.tuple_inv
        obtain ⟨v97, vs98, m99, rfl, d100, args101⟩ := args96.cons_inv
        obtain ⟨v102, m103, d104, rfl, rfl⟩ := d100.store_inv
        obtain ⟨vs105, args106, rfl⟩ := d104.construct_inv
        obtain ⟨v107, vs108, m109, rfl, d110, args111⟩ := args106.cons_inv
        obtain ⟨l115, rfl⟩ := d110.var_inv; simp at l115; subst l115
        obtain ⟨v116, vs117, m118, rfl, d119, args120⟩ := args111.cons_inv
        obtain ⟨l121, rfl⟩ := d119.var_inv; simp at l121; subst l121
        obtain ⟨rfl, rfl⟩ := args120.nil_inv
        obtain ⟨v122, vs123, m124, rfl, d125, args126⟩ := args101.cons_inv
        obtain ⟨l127, rfl⟩ := d125.var_inv; simp at l127; subst l127
        obtain ⟨rfl, rfl⟩ := args126.nil_inv
        rw [value_type_construct]
        have eRep' := eRep.mono ext2
        have ext3 := Aiur.Library.List.allocCons_extends exprListEnum ePtr tailListPtr m103
        refine ⟨(ext1.trans ext2).trans ext3, e :: tailExprs, n1 + n2,
          (Aiur.Library.List.allocCons exprListEnum ePtr tailListPtr m103).1, restPtr2,
          ?_, by simp [hlen2], rfl,
          Aiur.Library.List.allocCons_rep exprListEnum repExpr_heapMono₂ eRep' tailListRep,
          by rw [← Nat.add_assoc]; exact Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum ext3 hrep2⟩
        simp only [getExprChildren, bind, EStateM.bind, hok1, hok2, pure, EStateM.pure, Nat.add_assoc]
      · exact (hc28 rfl).elim

/-- **Every terminating derivation of `IxonDeserialize::get_expr_list` from the
start of `bytes`** refines `getExprChildren count (start bytes)`, allocating a
`RepShareVec` of `count` expressions and advancing the stream. -/
theorem deserializeShareVec_refines (count : Nat) (hcount : count < 18446744073709551616)
    {bytes : List UInt8} {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes stream)
    (ev : EvalFn W "IxonDeserialize::get_expr_list" [stream, u64Value count] h r h') :
    Heap.Extends h h' ∧
    ∃ (exprs : List Ixon.Expr) (n : Nat) (listPtr restPtr : SourceValue F),
      getExprChildren count (start bytes) =
        .ok exprs { idx := n, bytes := ⟨bytes.toArray⟩ } ∧
      exprs.length = count ∧
      r = .tuple [listPtr, restPtr] ∧
      RepShareVec h' exprs listPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop n) restPtr := by
  simpa [start] using getExprList_refines_at count hcount (i := 0) (by simpa using rep) ev

/-- Alias of `deserializeShareVec_refines` matching the Aiur function name
`IxonDeserialize::get_expr_list`. -/
theorem getExprList_refines (count : Nat) (hcount : count < 18446744073709551616)
    {bytes : List UInt8} {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes stream)
    (ev : EvalFn W "IxonDeserialize::get_expr_list" [stream, u64Value count] h r h') :
    Heap.Extends h h' ∧
    ∃ (exprs : List Ixon.Expr) (n : Nat) (listPtr restPtr : SourceValue F),
      getExprChildren count (start bytes) =
        .ok exprs { idx := n, bytes := ⟨bytes.toArray⟩ } ∧
      exprs.length = count ∧
      r = .tuple [listPtr, restPtr] ∧
      RepShareVec h' exprs listPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop n) restPtr :=
  deserializeShareVec_refines count hcount rep ev

/-- **Every terminating derivation of `IxonDeserialize::get_sharing` at reader
offset `i`** reads a TagN0 count `t` followed by `t.value.toNat` shared
expressions into a `RepShareVec` at `i`. -/
theorem getSharing_refines_at {bytes : List UInt8} {i : Nat}
    {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop i) stream)
    (ev : EvalFn W "IxonDeserialize::get_sharing" [stream] h r h') :
    Heap.Extends h h' ∧
    ∃ (t : Ixon.TagN) (n1 n2 : Nat) (exprs : List Ixon.Expr) (listPtr restPtr : SourceValue F),
      Ixon.getTagN 0 { idx := i, bytes := ⟨bytes.toArray⟩ } =
        .ok t { idx := i + n1, bytes := ⟨bytes.toArray⟩ } ∧
      t.flag = 0 ∧
      getExprChildren t.value.toNat { idx := i + n1, bytes := ⟨bytes.toArray⟩ } =
        .ok exprs { idx := i + n1 + n2, bytes := ⟨bytes.toArray⟩ } ∧
      exprs.length = t.value.toNat ∧
      r = .tuple [listPtr, restPtr] ∧
      RepShareVec h' exprs listPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop (i + n1 + n2)) restPtr := by
  have body := ev.function_inv IxVM_A.IxonDeserialize.get_sharing.lookup
    (by simp [IxVM_A.IxonDeserialize.get_sharing, ControlLower.hasControl])
  simp only [IxVM_A.IxonDeserialize.get_sharing] at body
  obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := body.letValue_inv
  obtain ⟨vs6, m7, args8, callee9⟩ := d3.call_inv
  obtain ⟨v10, vs11, m12, rfl, d13, args14⟩ := args8.cons_inv
  obtain ⟨l15, rfl⟩ := d13.var_inv; simp at l15; subst l15
  obtain ⟨rfl, rfl⟩ := args14.nil_inv
  rw [instanceName_plain_some] at callee9
  obtain ⟨rfl, t, n1, restPtr1, hok1, hflag, hrep1, rfl⟩ := getTagN0_refines_at rep callee9
  obtain rfl := matchPattern_tuple2_bind rfl mt4
  obtain ⟨vs24, m25, args26, callee27⟩ := d5.call_inv
  obtain ⟨v28, vs29, m30, rfl, d31, args32⟩ := args26.cons_inv
  obtain ⟨l33, rfl⟩ := d31.var_inv; simp at l33; subst l33
  obtain ⟨v34, vs35, m36, rfl, d37, args38⟩ := args32.cons_inv
  obtain ⟨l39, rfl⟩ := d37.var_inv; simp at l39; subst l39
  obtain ⟨rfl, rfl⟩ := args38.nil_inv
  rw [instanceName_plain_some] at callee27
  obtain ⟨ext, exprs, n2, listPtr, restPtr2, hok2, hlen, rfl, listRep, dropRep⟩ :=
    getExprList_refines_at t.value.toNat t.value.toNat_lt hrep1 callee27
  exact ⟨ext, t, n1, n2, exprs, listPtr, restPtr2, hok1, hflag, hok2, hlen, rfl, listRep, dropRep⟩

/-- **Every terminating derivation of `IxonDeserialize::get_sharing` on a valid
byte stream** reads a TagN0 count `t` followed by `t.value.toNat` shared
expressions into a `RepShareVec`. -/
theorem getSharing_refines {bytes : List UInt8} {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes stream)
    (ev : EvalFn W "IxonDeserialize::get_sharing" [stream] h r h') :
    Heap.Extends h h' ∧
    ∃ (t : Ixon.TagN) (n1 n2 : Nat) (exprs : List Ixon.Expr) (listPtr restPtr : SourceValue F),
      Ixon.getTagN 0 (start bytes) = .ok t { idx := n1, bytes := ⟨bytes.toArray⟩ } ∧
      t.flag = 0 ∧
      getExprChildren t.value.toNat (start (bytes.drop n1)) =
        .ok exprs { idx := n2, bytes := ⟨(bytes.drop n1).toArray⟩ } ∧
      exprs.length = t.value.toNat ∧
      r = .tuple [listPtr, restPtr] ∧
      RepShareVec h' exprs listPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' ((bytes.drop n1).drop n2) restPtr := by
  have body := ev.function_inv IxVM_A.IxonDeserialize.get_sharing.lookup
    (by simp [IxVM_A.IxonDeserialize.get_sharing, ControlLower.hasControl])
  simp only [IxVM_A.IxonDeserialize.get_sharing] at body
  obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := body.letValue_inv
  obtain ⟨vs6, m7, args8, callee9⟩ := d3.call_inv
  obtain ⟨v10, vs11, m12, rfl, d13, args14⟩ := args8.cons_inv
  obtain ⟨l15, rfl⟩ := d13.var_inv; simp at l15; subst l15
  obtain ⟨rfl, rfl⟩ := args14.nil_inv
  rw [instanceName_plain_some] at callee9
  obtain ⟨rfl, t, n1, restPtr1, hok1, hflag, hrep1, rfl⟩ := getTagN0_refines rep callee9
  obtain rfl := matchPattern_tuple2_bind rfl mt4
  obtain ⟨vs24, m25, args26, callee27⟩ := d5.call_inv
  obtain ⟨v28, vs29, m30, rfl, d31, args32⟩ := args26.cons_inv
  obtain ⟨l33, rfl⟩ := d31.var_inv; simp at l33; subst l33
  obtain ⟨v34, vs35, m36, rfl, d37, args38⟩ := args32.cons_inv
  obtain ⟨l39, rfl⟩ := d37.var_inv; simp at l39; subst l39
  obtain ⟨rfl, rfl⟩ := args38.nil_inv
  rw [instanceName_plain_some] at callee27
  obtain ⟨ext, exprs, n2, listPtr, restPtr2, hok2, hlen, rfl, listRep, dropRep⟩ :=
    deserializeShareVec_refines t.value.toNat t.value.toNat_lt hrep1 callee27
  exact ⟨ext, t, n1, n2, exprs, listPtr, restPtr2, hok1, hflag, hok2, hlen, rfl, listRep, dropRep⟩

end IxVM.Refinement.Deserialize
